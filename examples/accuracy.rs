//! How far the filter is from its own circuit, how much it aliases and what it costs.
//!
//! ```sh
//! RUSTFLAGS="-C target-cpu=native" cargo run --release --example accuracy
//! ```
//!
//! The reference integrates the circuit's differential equations with classical Runge–Kutta at 256
//! steps per tick, restarted at every edge of the input: a method that shares nothing with the
//! filter's. Both signals pass the same projection kernel. That takes a few minutes; give another
//! number of steps as an argument to see what the reference itself is good for. The last column counts
//! the steps that did not pass the check of their accuracy.
#![allow(clippy::cast_precision_loss, clippy::cast_possible_truncation, clippy::cast_sign_loss)]
#![allow(clippy::many_single_char_names)]

#[allow(dead_code)] // the tests use the rest of it
#[path = "../tests/reference/mod.rs"]
mod reference;

use std::hint::black_box;
use std::time::Instant;

use exco::{
    Circuit, Controls, Edge, Excitation, Filter, MOMENTS, Mix, Pole, Projector, Quartet, Voice, per_tick,
};
use reference::Reference;

const RATE: f64 = 96_000.0;
/// Length of the analysed tail.
const N: usize = 1 << 16;
const TICKS: usize = N + 6_000;

const LP: [Pole; 4] = [Pole::Low; 4];
const HP: [Pole; 4] = [Pole::High; 4];
const BP: [Pole; 4] = [Pole::Low, Pole::Low, Pole::High, Pole::High];

struct Case {
    name: &'static str,
    /// Whole periods of the saw in the analysed tail.
    periods: usize,
    level: f64,
    poles: [Pole; 4],
    mix: Mix,
    cutoff_hz: f64,
    resonance: f64,
}

const CASES: [Case; 7] = [
    case("bass, 221 Hz into a 1 kHz low-pass", 151, 0.31, LP, Mix::LOW_PASS_24, 1_000.0, 2.0),
    case("driven, 221 Hz into a 2 kHz low-pass", 151, 1.2, LP, Mix::LOW_PASS_24, 2_000.0, 3.5),
    case("lead, 1.76 kHz into a 6 kHz low-pass", 1_201, 1.2, LP, Mix::LOW_PASS_24, 6_000.0, 3.5),
    case("top, 3.52 kHz into a 15 kHz low-pass", 2_403, 1.2, LP, Mix::LOW_PASS_24, 15_000.0, 3.0),
    case("two low, two high poles, 441 Hz at 4 kHz", 301, 0.6, BP, Mix::behind(4), 4_000.0, 3.0),
    case("four high poles, 441 Hz at 2 kHz", 301, 0.6, HP, Mix::behind(4), 2_000.0, 3.0),
    case("high-pass mix of a low-pass, 441 Hz at 2 kHz", 301, 0.6, LP, Mix::HIGH_PASS_24, 2_000.0, 3.0),
];

const fn case(
    name: &'static str,
    periods: usize,
    level: f64,
    poles: [Pole; 4],
    mix: Mix,
    cutoff_hz: f64,
    resonance: f64,
) -> Case {
    Case { name, periods, level, poles, mix, cutoff_hz, resonance }
}

fn saws(case: &Case) -> Vec<Excitation> {
    let step = case.periods as f64 / N as f64;
    (0..TICKS)
        .map(|n| {
            // whole numbers, so that the last tick is as exact as the first
            let phase = ((case.periods * n % N) as f64 / N as f64 + 0.123).fract();
            let mut x = Excitation::default();
            x.add_line(case.level * (2.0 * phase - 1.0), case.level * (2.0 * (phase + step) - 1.0));
            if phase + step >= 1.0 {
                x.add_edge(Edge { t: (1.0 - phase) / step, jump: -2.0 * case.level, bend: 0.0 });
            }
            x
        })
        .collect()
}

/// Power at whole numbers of periods in `N`, from 0 to 20 kHz.
fn spectrum(y: &[f64]) -> Vec<f64> {
    let (re, im) = fft(y.iter().map(|y| (*y, 0.0)).collect());
    (0..(20_000.0 / RATE * N as f64) as usize).map(|k| re[k] * re[k] + im[k] * im[k]).collect()
}

fn fft(x: Vec<(f64, f64)>) -> (Vec<f64>, Vec<f64>) {
    let bits = N.trailing_zeros();
    let mut y = vec![(0.0, 0.0); N];
    for (i, x) in x.into_iter().enumerate() {
        y[i.reverse_bits() >> (usize::BITS - bits)] = x;
    }
    let mut half = 1;
    while half < N {
        for i in 0..half {
            let (s, c) = (-std::f64::consts::PI * i as f64 / half as f64).sin_cos();
            for a in (i..N).step_by(2 * half) {
                let (p, q) = (y[a], y[a + half]);
                let t = (q.0 * c - q.1 * s, q.0 * s + q.1 * c);
                y[a] = (p.0 + t.0, p.1 + t.1);
                y[a + half] = (p.0 - t.0, p.1 - t.1);
            }
        }
        half *= 2;
    }
    y.into_iter().unzip()
}

/// Nanoseconds per tick for a voice alone and for one of four that are computed together.
fn cost(input: &[Excitation], circuit: Circuit, poles: [Pole; 4], controls: &Controls) -> (f64, f64) {
    // so few that they stay in the cache
    let input = &input[..TICKS.min(2_048)];
    let best = |run: &mut dyn FnMut()| {
        let times = (0..30).map(|_| {
            let start = Instant::now();
            run();
            start.elapsed().as_secs_f64() * 1e9 / input.len() as f64
        });
        times.fold(f64::INFINITY, f64::min)
    };
    let mut voice = Voice::new(circuit, poles);
    let alone = best(&mut || {
        for x in input {
            black_box(voice.process(std::array::from_ref(x), controls, &()));
        }
    });
    let mut quartet = Quartet::new([circuit; 4], [poles; 4]);
    let together = best(&mut || {
        for x in input {
            black_box(quartet.process([std::array::from_ref(x); 4], &[*controls; 4], &[(); 4]));
        }
    });
    (alone, together / 4.0)
}

fn main() {
    let fineness = std::env::args().nth(1).map_or(256.0, |s| s.parse().expect("a number of steps"));
    let circuit = Circuit { offset: [0.03, -0.02, 0.025, -0.03], ..Circuit::default() };
    println!(
        "| signal | error (dB) | aliasing (dB) | a voice's tick, alone / in a quartet (ns) | steps | passes | \
         not proved |"
    );
    println!("|---|---|---|---|---|---|---|");
    for case in &CASES {
        let input = saws(case);
        let gain = if case.poles == BP { 1.0 } else { 1.0 + 0.36 * case.resonance };
        let pole = [per_tick(case.cutoff_hz, RATE); 4];
        let controls = Controls { pole, resonance: case.resonance, gain, mix: case.mix };

        let mut filter = Filter::new(circuit, case.poles);
        let mut projector = Projector::new();
        let ours: Vec<f64> = input
            .iter()
            .map(|x| {
                let mut m = [0.0; MOMENTS];
                let wide = filter.tick(x, &controls, &controls, &(), &mut m);
                projector.push(&m, wide)
            })
            .collect();
        let steps = filter.effort().steps as f64;
        let passes = filter.effort().passes as f64 / steps;
        let (alone, together) = cost(&input, circuit, case.poles, &controls);

        let reference = Reference { circuit, poles: case.poles, controls, steps: fineness };
        let (mut projector, mut v) = (Projector::new(), [0.0; 4]);
        let exact: Vec<f64> = input
            .iter()
            .map(|x| {
                let mut m = [0.0; MOMENTS];
                reference.tick(x, &mut v, &mut m);
                projector.push(&m, true)
            })
            .collect();

        let tail = TICKS - N;
        let gap: Vec<f64> = ours[tail..].iter().zip(&exact[tail..]).map(|(a, b)| a - b).collect();
        let (signal, gap) = (spectrum(&ours[tail..]), spectrum(&gap));
        let db = |part: f64| 10.0 * (part / signal[1..].iter().sum::<f64>()).log10();
        let error = db(gap.iter().sum());
        let alias = db((1..signal.len()).filter(|k| k % case.periods != 0).map(|k| signal[k]).sum());
        let steps = steps / TICKS as f64;
        println!(
            "| {} | {error:.0} | {alias:.0} | {alone:.0} / {together:.0} | {steps:.1} | {passes:.1} | {} |",
            case.name,
            filter.effort().unproven
        );
    }
}
