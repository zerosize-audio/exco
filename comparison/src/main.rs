//! Measures exco beside popular open-source ladder filters.
//!
//! ```sh
//! ./fetch.sh
//! RUSTFLAGS="-C target-cpu=native" cargo run --release              # tables
//! RUSTFLAGS="-C target-cpu=native" cargo run --release -- csv out   # data for the figures
//! ```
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

use subjects::{ENTRIES, Entry, Input, Subject};

const RATE: f64 = 48_000.0;
/// Samples analysed, at 48 kHz.
const N: usize = 1 << 16;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let folder = (args.first().map(String::as_str) == Some("csv")).then(|| args.get(1).map_or("out", |s| s));

    let thd: f64 = std::env::var("THD").ok().and_then(|t| t.parse().ok()).unwrap_or(0.1);
    println!(
        "signal: a saw into a low-pass whose resonance peaks 12 dB above DC, driven to {:.0} % THD",
        100.0 * thd
    );
    println!("aliasing: everything between the harmonics, 20 Hz to 20 kHz, in dB below the signal\n");
    println!(
        "| filter | 220 Hz at 1.5 kHz | 1.76 kHz at 6 kHz | 3.52 kHz at 12 kHz | the same, 4x oversampled | ns per sample, 1x / 4x |"
    );
    println!("|---|---|---|---|---|---|");
    let mut spectra = String::from("filter,hz,db\n");
    let mut points = String::from("filter,times,signal,alias_db,ns,resonance,level\n");
    for entry in &ENTRIES {
        let mut cells = vec![];
        let mut costs = vec![];
        for times in [1, 4] {
            // exco always gets the exact waveform: more ticks only make it slower
            if times == 4 && entry.name == "EXCO" {
                continue;
            }
            for (periods, cutoff) in [(301, 1_500.0), (2_403, 6_000.0), (4_807, 12_000.0)] {
                let Some(run) = drive(entry, times, periods, cutoff, thd) else {
                    cells.push("oscillates".into());
                    continue;
                };
                cells.push(format!("{:.0}", run.alias));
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
        let over = if cells.len() > 3 { cells.split_off(3).join(" / ") } else { "—".into() };
        println!("| {} | {} | {over} | {} |", entry.name, cells.join(" | "), costs.join(" / "));
    }

    println!("\ntuning: how far the resonance's peak is from the cutoff, in cents, less the same at 100 Hz;");
    println!("in brackets the peak's height above DC. The resonance is set once, for 24 dB at 1 kHz\n");
    let cutoffs = [100.0, 1_000.0, 4_000.0, 8_000.0, 12_000.0, 16_000.0];
    println!("| filter | {} |", cutoffs.map(|c| format!("{c:.0} Hz")).join(" | "));
    println!("|---|{}", "---|".repeat(cutoffs.len()));
    let mut tuning = String::from("filter,cutoff_hz,cents,peak_db\n");
    for entry in &ENTRIES {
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

    if let Some(folder) = folder {
        std::fs::create_dir_all(folder).unwrap();
        for (name, text) in [("spectra", spectra), ("aliasing", points), ("tuning", tuning)] {
            std::fs::write(format!("{folder}/{name}.csv"), text).unwrap();
        }
    }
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
    let input = Input::saw(periods, n, n + settle, level, 0.5 / times as f64);
    let mut out = vec![0.0; n + settle];
    let mut ns = f64::INFINITY;
    for _ in 0..5 {
        let mut filter = (entry.make)(rate);
        filter.set(cutoff, resonance);
        let start = Instant::now();
        filter.process(&input, &mut out);
        ns = ns.min(start.elapsed().as_secs_f64() * 1e9 / (n + settle) as f64 * times as f64);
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
        filter.process(&Input::sine(periods, n, 2 * n, level.exp()), &mut out);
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
    filter.process(&Input::impulse(2 * n, 1e-2), &mut out);
    if !out.iter().all(|y| y.is_finite()) {
        return Peak { hz: f64::NAN, db: f64::INFINITY };
    }
    let loudest = |part: &[f32]| part.iter().fold(0.0f32, |m, y| m.max(y.abs()));
    let oscillates = loudest(&out[2 * n - n / 8..]) > 0.5 * loudest(&out[n..n + n / 8]).max(1e-6);
    let out = if oscillates { &out[n..] } else { &out[..n] };
    let window = |i: usize| if oscillates { 0.5 - 0.5 * (TAU * i as f64 / n as f64).cos() } else { 1.0 };
    let y: Vec<f64> = out.iter().enumerate().map(|(i, y)| f64::from(*y) * window(i)).collect();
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

/// Power spectrum of a signal whose length is a power of two.
fn power(x: &[f32]) -> Vec<f64> {
    let n = x.len();
    assert!(n.is_power_of_two());
    let mut y = vec![(0.0, 0.0); n];
    for (i, x) in x.iter().enumerate() {
        y[i.reverse_bits() >> (usize::BITS - n.trailing_zeros())] = (f64::from(*x), 0.0);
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
    y[..n / 2].iter().map(|(a, b)| a * a + b * b).collect()
}
