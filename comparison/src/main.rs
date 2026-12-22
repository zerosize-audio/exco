//! Measures exco beside popular open-source ladder filters.
//!
//! ```sh
//! ./fetch.sh
//! RUSTFLAGS="-C target-cpu=native" cargo run --release              # tables
//! RUSTFLAGS="-C target-cpu=native" cargo run --release -- csv out   # data for the figures
//! ```
//!
//! `ONLY=FunDSP` in the environment leaves out all filters without that in their name.
//!
//! They model different circuits, so their sounds are not compared. What is measured is what no
//! circuit does: aliasing, and a cutoff that drifts from where it was set. For that they are all
//! put to the same work. The resonance is set until its peak stands 12 dB above the level at DC, and
//! the drive until a sine at a sixth of the cutoff comes out with 10 % distortion.
#![allow(clippy::cast_precision_loss, clippy::cast_possible_truncation, clippy::cast_sign_loss)]
#![allow(clippy::many_single_char_names)]

mod subjects;

use std::f64::consts::{PI, TAU};
use std::fmt::Write;
use std::time::Instant;

use subjects::{ENTRIES, Entry, Input, Subject, Takes};

const RATE: f64 = 48_000.0;
/// Samples analysed, at 48 kHz.
const N: usize = 1 << 16;
/// Multiple of the rate at which every filter is taken to do what its circuit does.
const LIMIT: usize = 64;
/// Whole periods of the saw in those samples, and the cutoff: 220 Hz, 1.76 kHz and 3.52 kHz.
const NOTES: [(usize, f64); 3] = [(301, 1_500.0), (2_403, 6_000.0), (4_807, 12_000.0)];

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let folder = (args.first().map(String::as_str) == Some("csv")).then(|| args.get(1).map_or("out", |s| s));

    let only = std::env::var("ONLY").unwrap_or_default();
    let entries: Vec<&Entry> = ENTRIES.iter().filter(|e| e.name.contains(&only)).collect();
    let thd: f64 = std::env::var("THD").ok().and_then(|t| t.parse().ok()).unwrap_or(0.1);
    println!(
        "signal: a saw into a low-pass whose resonance peaks 12 dB above DC, driven to {:.0} % THD",
        100.0 * thd
    );
    let (settings, spectra, points) = aliasing(&entries, thd);
    let distances = distances(&entries, &settings);
    let tuning = tuning(&entries);

    if let Some(folder) = folder {
        std::fs::create_dir_all(folder).unwrap();
        for (name, text) in
            [("spectra", spectra), ("aliasing", points), ("distance", distances), ("tuning", tuning)]
        {
            std::fs::write(format!("{folder}/{name}.csv"), text).unwrap();
        }
    }
}

/// Resonance and level for each note, if the filter can be set up for it.
type Settings = [Option<(f64, f64)>; NOTES.len()];

/// Prints the table of aliasing and cost. Returns the settings that were used, the spectra and the
/// table's numbers.
fn aliasing(entries: &[&Entry], thd: f64) -> (Vec<Settings>, String, String) {
    println!("aliasing: everything between the harmonics, 20 Hz to 20 kHz, in dB below the signal\n");
    println!(
        "| filter | 220 Hz at 1.5 kHz | 1.76 kHz at 6 kHz | 3.52 kHz at 12 kHz | the same, 4x oversampled | 16x | ns per voice and sample, 1x / 4x / 16x |"
    );
    println!("|---|---|---|---|---|---|---|");
    let mut settings = vec![[None; NOTES.len()]; entries.len()];
    let mut spectra = String::from("filter,hz,db\n");
    let mut points = String::from("filter,times,signal,alias_db,ns,resonance,level\n");
    for (&entry, settings) in entries.iter().zip(&mut settings) {
        let mut cells = vec![];
        let mut costs = vec![];
        for times in [1, 4, 16] {
            // exco always gets the exact waveform: more ticks only make it slower
            if times > 1 && entry.takes == Takes::Waveform {
                continue;
            }
            for (i, (periods, cutoff)) in NOTES.into_iter().enumerate() {
                let Some(run) = drive(entry, times, periods, cutoff, thd) else {
                    cells.push("oscillates".into());
                    continue;
                };
                cells.push(format!("{:.0}", run.alias));
                // those of the highest rate are the closest to the circuit's
                settings[i] = Some((run.resonance, run.level));
                writeln!(
                    points,
                    "{},{times},{periods},{:.2},{:.1},{:.5},{:.5e}",
                    entry.name, run.alias, run.ns, run.resonance, run.level
                )
                .unwrap();
                if periods == 2_403 {
                    costs.push(format!("{:.0}", run.ns));
                    if times == 1 {
                        for (k, p) in run.spectrum.iter().enumerate() {
                            writeln!(
                                spectra,
                                "{},{:.3},{:.2}",
                                entry.name,
                                k as f64 * RATE / N as f64,
                                10.0 * (p + 1e-30).log10()
                            )
                            .unwrap();
                        }
                    }
                }
            }
        }
        cells.resize(9, "—".to_string());
        let [shipped, four, sixteen] = [&cells[..3], &cells[3..6], &cells[6..]];
        let (shipped, four, sixteen) = (shipped.join(" | "), four.join(" / "), sixteen.join(" / "));
        println!("| {} | {shipped} | {four} | {sixteen} | {} |", entry.name, costs.join(" / "));
    }
    (settings, spectra, points)
}

/// Prints and returns how far each filter is from its limit.
fn distances(entries: &[&Entry], settings: &[Settings]) -> String {
    println!(
        "\ndistance: how far each is from itself at {LIMIT}x, with its knobs in the same place, in dB below the"
    );
    println!("signal, 20 Hz to 20 kHz\n");
    println!(
        "| filter | 220 Hz at 1.5 kHz | 1.76 kHz at 6 kHz | 3.52 kHz at 12 kHz | 4x oversampled | 16x |"
    );
    println!("|---|---|---|---|---|---|");
    let mut distances = String::from("filter,times,signal,db\n");
    for (&entry, settings) in entries.iter().zip(settings) {
        let cells = [1, 4, 16].map(|times| {
            if times > 1 && entry.takes == Takes::Waveform {
                return NOTES.map(|_| "—".to_string());
            }
            std::array::from_fn(|i| {
                let ((periods, cutoff), Some((resonance, level))) = (NOTES[i], settings[i]) else {
                    return "—".into();
                };
                let db = distance(entry, times, periods, cutoff, resonance, level);
                writeln!(distances, "{},{times},{periods},{db:.2}", entry.name).unwrap();
                format!("{db:.0}")
            })
        });
        let [shipped, four, sixteen] = cells;
        println!(
            "| {} | {} | {} | {} |",
            entry.name,
            shipped.join(" | "),
            four.join(" / "),
            sixteen.join(" / ")
        );
    }
    distances
}

/// Prints and returns how far each filter's resonance drifts.
fn tuning(entries: &[&Entry]) -> String {
    println!("\ntuning: how far the resonance's peak is from the cutoff, in cents, less the same at 100 Hz;");
    println!("in brackets the peak's height above DC. The resonance is set once, for 24 dB at 1 kHz\n");
    let cutoffs = [100.0, 1_000.0, 4_000.0, 8_000.0, 12_000.0, 16_000.0];
    println!("| filter | {} |", cutoffs.map(|c| format!("{c:.0} Hz")).join(" | "));
    println!("|---|{}", "---|".repeat(cutoffs.len()));
    let mut tuning = String::from("filter,cutoff_hz,cents,peak_db\n");
    for &entry in entries {
        let resonance = resonance_for(entry, RATE, 1_000.0, 24.0);
        let measure = |cutoff: f64| {
            let peak = peak(entry, RATE, cutoff, resonance);
            (1200.0 * (peak.hz / cutoff).log2(), peak.db)
        };
        let (zero, _) = measure(100.0);
        let row = cutoffs.map(|c| {
            let (cents, db) = measure(c);
            let height = if db.is_finite() { format!("{db:.0} dB") } else { "oscillates".into() };
            format!("{:+.0} ({height})", cents - zero)
        });
        println!("| {} | {} |", entry.name, row.join(" | "));
        for i in 0..=30 {
            let cutoff = 100.0 * 2f64.powf(f64::from(i) / 4.0);
            if cutoff < 17_000.0 {
                let (cents, db) = measure(cutoff);
                writeln!(tuning, "{},{cutoff:.2},{:.3},{db:.2}", entry.name, cents - zero).unwrap();
            }
        }
    }
    tuning
}

struct Run {
    /// Power from DC to 24 kHz, relative to the whole signal.
    spectrum: Vec<f64>,
    alias: f64,
    ns: f64,
    resonance: f64,
    level: f64,
}

/// One saw through one filter, with the resonance and drive set as described above.
fn drive(entry: &Entry, times: usize, periods: usize, cutoff: f64, thd: f64) -> Option<Run> {
    let rate = RATE * times as f64;
    let resonance = resonance_for(entry, rate, cutoff, 12.0);
    let level = level_for(entry, rate, cutoff, resonance, thd)?;
    let n = N * times;
    let settle = n / 4;
    // harmonics up to the original Nyquist frequency, as an ideal oversampler passes them
    let input = Input::saw(entry.takes, periods, n, n + settle, level, 0.5 / times as f64);
    let mut out = vec![0.0; n + settle];
    let mut ns = f64::INFINITY;
    for _ in 0..[25, 5, 1][times.ilog(4) as usize] {
        let mut filter = (entry.make)(rate);
        filter.set(cutoff, resonance);
        let start = Instant::now();
        filter.process(&input, &mut out);
        let each = (n + settle) * entry.voices;
        ns = ns.min(start.elapsed().as_secs_f64() * 1e9 / each as f64 * times as f64);
    }
    let mut spectrum = power(&out[settle..]);
    spectrum.truncate(N / 2);
    let band = 28..(20_000.0 / RATE * N as f64) as usize;
    let signal: f64 = band.clone().filter(|k| k % periods == 0).map(|k| spectrum[k]).sum();
    let alias: f64 = band.filter(|k| k % periods != 0).map(|k| spectrum[k]).sum();
    for p in &mut spectrum {
        *p /= signal;
    }
    Some(Run { spectrum, alias: 10.0 * (alias / signal).log10(), ns, resonance, level })
}

/// Finds where `f` crosses `target` between `low` and `high`, by bisection.
fn solve(mut low: f64, mut high: f64, target: f64, f: impl Fn(f64) -> f64) -> f64 {
    for _ in 0..20 {
        let middle = 0.5 * (low + high);
        // a filter that has blown up is past the target
        if f(middle) < target { low = middle } else { high = middle }
    }
    low
}

/// The resonance whose small-signal peak stands `db` above the gain at DC.
fn resonance_for(entry: &Entry, rate: f64, cutoff: f64, db: f64) -> f64 {
    solve(0.0, entry.most, db, |r| peak(entry, rate, cutoff, r).db)
}

/// The level at which a sine at a sixth of the cutoff comes out with the distortion `thd`. Its
/// first harmonics then lie in the pass-band. `None` if no level gives it.
fn level_for(entry: &Entry, rate: f64, cutoff: f64, resonance: f64, thd: f64) -> Option<f64> {
    let n = 1 << 14;
    let periods = (cutoff / 6.0 / rate * n as f64).round() as usize;
    let distortion = |level: f64| {
        let mut out = vec![0.0; 2 * n];
        let mut filter = (entry.make)(rate);
        filter.set(cutoff, resonance);
        filter.process(&Input::sine(entry.takes, periods, n, 2 * n, level.exp()), &mut out);
        let p = power(&out[n..]);
        let harmonics: f64 = (2..6).map(|h| p[h * periods]).sum();
        (harmonics / p[periods]).sqrt()
    };
    // upwards from a whisper, so that the first crossing is the one that is found
    let mut low = 1e-3f64.ln();
    while distortion(low + 0.7) < thd {
        low += 0.7;
        if low > 14.0 {
            return None;
        }
    }
    Some(solve(low, low + 0.7, thd, distortion).exp())
}

struct Peak {
    hz: f64,
    /// Height above DC, or infinity if the filter oscillates by itself.
    db: f64,
}

/// The resonance's peak, from the response to a small impulse. If the filter turns out to
/// oscillate, the oscillation's pitch.
fn peak(entry: &Entry, rate: f64, cutoff: f64, resonance: f64) -> Peak {
    let n = (rate / RATE) as usize * if cutoff < 400.0 { N } else { N / 4 };
    let mut out = vec![0.0; 2 * n];
    let mut filter: Box<dyn Subject> = (entry.make)(rate);
    filter.set(cutoff, resonance);
    filter.process(&Input::impulse(entry.takes, 2 * n, 1e-2), &mut out);
    if !out.iter().all(|y| y.is_finite()) {
        return Peak { hz: f64::NAN, db: f64::INFINITY };
    }
    let loudest = |part: &[f64]| part.iter().fold(0.0f64, |m, y| m.max(y.abs()));
    let oscillates = loudest(&out[2 * n - n / 8..]) > 0.5 * loudest(&out[n..n + n / 8]).max(1e-6);
    let out = if oscillates { &out[n..] } else { &out[..n] };
    let window = |i: usize| if oscillates { 0.5 - 0.5 * (TAU * i as f64 / n as f64).cos() } else { 1.0 };
    let y: Vec<f64> = out.iter().enumerate().map(|(i, y)| y * window(i)).collect();
    let gain = |hz: f64| {
        // Goertzel's recursion
        let c = 2.0 * (TAU * hz / rate).cos();
        let (mut a, mut b) = (0.0, 0.0);
        for y in &y {
            (a, b) = (y + c * a - b, a);
        }
        (a * a + b * b - c * a * b).sqrt()
    };
    let p = power(out);
    let bin = |hz: f64| (hz / rate * n as f64) as usize;
    let range = bin(0.3 * cutoff).max(1)..bin((3.0 * cutoff).min(0.49 * rate));
    let top = range.max_by(|a, b| p[*a].total_cmp(&p[*b])).unwrap();
    // golden-section search around the highest bin
    let ratio = 0.5 * (5f64.sqrt() - 1.0);
    let (mut low, mut high) = ((top as f64 - 1.0) * rate / n as f64, (top as f64 + 1.0) * rate / n as f64);
    for _ in 0..22 {
        let (a, b) = (high - ratio * (high - low), low + ratio * (high - low));
        if gain(a) > gain(b) { high = b } else { low = a }
    }
    let hz = 0.5 * (low + high);
    let dc = y.iter().sum::<f64>().abs();
    Peak { hz, db: if oscillates { f64::INFINITY } else { 20.0 * (gain(hz) / dc).log10() } }
}

/// How far a filter is from what it would do at 64 times the rate, in dB relative to the signal, from
/// 20 Hz to 20 kHz. That is its own circuit as well as it can be had, for all its knobs in the same
/// place. A delay is no error, so the best one is taken out.
fn distance(entry: &Entry, times: usize, periods: usize, cutoff: f64, resonance: f64, level: f64) -> f64 {
    let run = |times: usize| -> Vec<(f64, f64)> {
        let n = N * times;
        let settle = n / 4;
        let input = Input::saw(entry.takes, periods, n, n + settle, level, 0.5 / times as f64);
        let mut out = vec![0.0; n + settle];
        let mut filter = (entry.make)(RATE * times as f64);
        filter.set(cutoff, resonance);
        filter.process(&input, &mut out);
        let mut y = fourier(&out[settle..]);
        y.truncate((20_000.0 / RATE * N as f64) as usize);
        y.iter().map(|(a, b)| (a / times as f64, b / times as f64)).collect()
    };
    let (coarse, fine) = (run(times), run(LIMIT));
    let turn = |k: usize| TAU * k as f64 / N as f64;
    // the sum of `coarse · conj(fine)`, delayed by `d` samples, and its first two derivatives
    let agreement = |d: f64| {
        (periods..fine.len()).step_by(periods).fold([0.0; 3], |sum, k| {
            let ((a, b), (p, q)) = (coarse[k], fine[k]);
            let (re, im) = (a * p + b * q, b * p - a * q);
            let (s, c) = (turn(k) * d).sin_cos();
            let (here, slope) = (re * c - im * s, -(re * s + im * c));
            [sum[0] + here, sum[1] + turn(k) * slope, sum[2] - turn(k) * turn(k) * here]
        })
    };
    let period = N as f64 / periods as f64;
    let mut delay = (0..4_096)
        .map(|i| period * f64::from(i) / 4_096.0)
        .max_by(|a, b| agreement(*a)[0].total_cmp(&agreement(*b)[0]))
        .unwrap();
    for _ in 0..8 {
        let [_, slope, bend] = agreement(delay);
        delay -= slope / bend;
    }
    let (mut gap, mut signal) = (0.0, 0.0);
    for k in 28..fine.len() {
        let ((a, b), (p, q)) = (coarse[k], fine[k]);
        // whole periods more or less make no difference to the harmonics, and nothing else is a signal
        let (s, c) = (turn(k) * delay).sin_cos();
        gap += (a * c - b * s - p).powi(2) + (a * s + b * c - q).powi(2);
        signal += p * p + q * q;
    }
    10.0 * (gap / signal).log10()
}

/// Power spectrum of a signal whose length is a power of two.
fn power(x: &[f64]) -> Vec<f64> {
    fourier(x).iter().map(|(a, b)| a * a + b * b).collect()
}

/// The spectrum up to half the rate of a signal whose length is a power of two.
fn fourier(x: &[f64]) -> Vec<(f64, f64)> {
    let n = x.len();
    assert!(n.is_power_of_two());
    let mut y = vec![(0.0, 0.0); n];
    for (i, x) in x.iter().enumerate() {
        y[i.reverse_bits() >> (usize::BITS - n.trailing_zeros())] = (*x, 0.0);
    }
    let mut half = 1;
    while half < n {
        let turn: Vec<(f64, f64)> = (0..half).map(|i| (-PI * i as f64 / half as f64).sin_cos()).collect();
        for block in y.chunks_exact_mut(2 * half) {
            let (a, b) = block.split_at_mut(half);
            for ((p, q), (s, c)) in a.iter_mut().zip(b).zip(&turn) {
                let t = (q.0 * c - q.1 * s, q.0 * s + q.1 * c);
                (*p, *q) = ((p.0 + t.0, p.1 + t.1), (p.0 - t.0, p.1 - t.1));
            }
        }
        half *= 2;
    }
    y.truncate(n / 2);
    y
}
