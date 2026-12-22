//! The filter against the circuit itself: its transfer function in closed form, and a brute-force
//! integration of its differential equations.
#![allow(clippy::cast_precision_loss, clippy::many_single_char_names)]

mod reference;

use std::f64::consts::{PI, TAU};

use exco::{
    Circuit, Controls, Edge, Excitation, Filter, MOMENTS, Mix, Pole, Projector, Sampled, Vca, Voice, per_tick,
};
use reference::{Reference, Saw, mul, transfer};

const RATE: f64 = 96_000.0;
const LP: [Pole; 4] = [Pole::Low; 4];
const HP: [Pole; 4] = [Pole::High; 4];
const BP: [Pole; 4] = [Pole::Low, Pole::Low, Pole::High, Pole::High];

/// Every way to wire four connected poles, then some with fewer.
fn wirings() -> impl Iterator<Item = [Pole; 4]> {
    let four = (0..16).map(|n| [1, 2, 4, 8].map(|bit| if n & bit == 0 { Pole::High } else { Pole::Low }));
    let fewer = [
        [Pole::Through, Pole::Through, Pole::Low, Pole::Low],
        [Pole::Through, Pole::Low, Pole::Through, Pole::High],
        [Pole::High, Pole::Through, Pole::High, Pole::High],
        [Pole::Low, Pole::Low, Pole::Low, Pole::Through],
        [Pole::Through, Pole::Through, Pole::Through, Pole::Low],
        [Pole::Through; 4],
    ];
    four.chain(fewer)
}

fn hz(f: f64) -> f64 {
    per_tick(f, RATE)
}

/// No warping, no droop, right up to 20 kHz and for poles far beyond it.
#[test]
fn small_signals_see_the_analog_transfer_function_in_every_wiring() {
    const PERIOD: usize = 480; // 200 Hz at 96 000 ticks a second
    for poles in wirings() {
        for (mix, pole, resonance, compensation) in [
            (Mix::behind(4), [1_000.0; 4], 1.8, 0.0),
            (Mix([0.3, -1.0, 0.5, 2.0, -0.7]), [300.0, 2_000.0, 9_000.0, 700.0], 1.0, 0.5),
            (Mix::behind(2), [12_000.0; 4], 1.8, 1.0),
            (Mix::behind(4), [28_000.0; 4], 0.5, 0.0),
        ] {
            let circuit = Circuit { compensation, ..Circuit::default() };
            let controls = Controls { pole: pole.map(hz), resonance, mix, ..Controls::default() };
            let mut voice = Voice::new(circuit, poles);
            let saw = Saw { period: PERIOD as f64, level: 1e-5 };
            let mut x = [Excitation::default()];
            let mut y = vec![];
            let settle = 60 * PERIOD;
            for n in 0..settle + PERIOD {
                saw.tick(n, &mut x[0]);
                let [s] = voice.process(&x, &controls, &());
                if n >= settle {
                    y.push(s);
                }
            }
            let reference = Reference { circuit, poles, controls, steps: 64.0 };
            for harmonic in [1usize, 2, 5, 13, 40, 77, 100] {
                let w = TAU * harmonic as f64 / PERIOD as f64;
                // sample n is the output at n + 1 − 16
                let got = y.iter().enumerate().fold((0.0, 0.0), |a, (n, y)| {
                    let (s, c) = (w * (n as f64 + 1.0 - Voice::DELAY as f64)).sin_cos();
                    (a.0 + y * c * 2.0 / PERIOD as f64, a.1 - y * s * 2.0 / PERIOD as f64)
                });
                // saw = −(2/π) Σ sin(2πn t)/n, delayed by the edge's offset
                let size = -2.0 * saw.level / (PI * harmonic as f64);
                let (s, c) = (w * Saw::OFFSET).sin_cos();
                let want = mul(transfer(&reference, w), mul((0.0, -size), (c, -s)));
                let error = (got.0 - want.0).hypot(got.1 - want.1) / size.abs();
                // what remains is the cubic distortion of a 10 µV signal and the top octave's
                // discretisation error
                assert!(error < 5e-6, "{poles:?}, {mix:?}, harmonic {harmonic}: {error:.1e}");
            }
        }
    }
}

/// Root-mean-square difference: in dB below the reference's level, and in volts.
fn against_brute_force(circuit: Circuit, poles: [Pole; 4], controls: Controls, saw: Saw) -> (f64, f64) {
    const TICKS: usize = 6_000;
    let reference = Reference { circuit, poles, controls, steps: 64.0 };
    let mut filter = Filter::new(circuit, poles);
    let (mut ours, mut exact) = (Projector::new(), Projector::new());
    let mut v = [0.0; 4];
    let mut x = Excitation::default();
    let (mut error, mut level) = (0.0f64, 0.0f64);
    for n in 0..TICKS {
        saw.tick(n, &mut x);
        let (mut a, mut b) = ([0.0; MOMENTS], [0.0; MOMENTS]);
        let wide = filter.tick(&x, &controls, &controls, &(), &mut a);
        reference.tick(&x, &mut v, &mut b);
        let (a, b) = (ours.push(&a, wide), exact.push(&b, true));
        error += (a - b) * (a - b);
        level += b * b;
    }
    assert_eq!(filter.effort().unproven, 0, "{poles:?}: {controls:?}");
    (10.0 * (error / level).log10(), (error / TICKS as f64).sqrt())
}

const MISMATCHED: Circuit = Circuit {
    headroom: 2.0,
    offset: [0.03, -0.02, 0.025, -0.035],
    input_ceiling: 2.4,
    feedback_ceiling: 0.35,
    output_ceiling: 2.1,
    compensation: 0.0,
    pitch_hold: 0.0,
};

#[test]
fn driven_hard_it_follows_the_differential_equations() {
    const THREE: [Pole; 4] = [Pole::Through, Pole::Low, Pole::Low, Pole::High];
    let one_high = [Pole::Low, Pole::Low, Pole::Low, Pole::High];
    let one_low = [Pole::Low, Pole::High, Pole::High, Pole::High];
    let compensated = Circuit { compensation: 1.0, ..MISMATCHED };
    let saw = Saw { period: 218.3, level: 1.2 };
    for (circuit, poles, mix, cutoff, resonance, floor) in [
        (MISMATCHED, LP, Mix::LOW_PASS_24, 2_000.0, 3.5, -160.0),
        (MISMATCHED, LP, Mix::LOW_PASS_24, 9_000.0, 3.0, -130.0),
        (MISMATCHED, LP, Mix::HIGH_PASS_24, 3_000.0, 3.0, -125.0),
        (compensated, LP, Mix::BAND_PASS_24, 3_000.0, 3.0, -130.0),
        (compensated, HP, Mix::behind(4), 1_500.0, 3.0, -125.0),
        (MISMATCHED, BP, Mix::behind(4), 4_000.0, 3.0, -140.0),
        (MISMATCHED, BP, Mix::behind(2), 5_000.0, 3.0, -140.0),
        (MISMATCHED, one_high, Mix::behind(4), 3_000.0, 3.0, -140.0),
        (MISMATCHED, one_low, Mix::behind(4), 1_500.0, 3.0, -130.0),
        (MISMATCHED, HP, Mix::behind(4), 1_500.0, 3.0, -130.0),
        (MISMATCHED, THREE, Mix::behind(4), 2_000.0, 2.2, -140.0),
    ] {
        let controls = Controls { pole: [hz(cutoff); 4], resonance, gain: 1.3, mix };
        let (db, _) = against_brute_force(circuit, poles, controls, saw);
        println!("{poles:?} {mix:?} {cutoff} Hz, resonance {resonance}: {db:.1} dB");
        assert!(db < floor, "{poles:?}, {cutoff} Hz: {db:.1} dB");
    }
}

/// Steps are as long as the limit of their error allows, and as the poles allow without one.
#[test]
fn a_closer_limit_takes_more_steps() {
    let controls = Controls { pole: [hz(9_000.0); 4], resonance: 3.5, ..Controls::default() };
    let saw = Saw { period: 54.7, level: 1.2 };
    let steps = [f64::INFINITY, Filter::MAX_ERROR, 1e-9].map(|part| {
        let mut filter = Filter::new(MISMATCHED, LP);
        filter.set_max_error(part);
        let mut x = Excitation::default();
        for n in 0..2_000 {
            saw.tick(n, &mut x);
            filter.tick(&x, &controls, &controls, &(), &mut [0.0; MOMENTS]);
        }
        assert_eq!(filter.effort().unproven, 0);
        filter.effort().steps
    });
    assert!(steps[0] < steps[1] && steps[1] < steps[2] && steps[2] < 4 * steps[0], "{steps:?}");
}

/// Three high-passes far above a single low-pass: the loop's runaway is as slow as the low-pass, so
/// even the highest resonance needs no more steps than the poles themselves.
#[test]
fn a_slow_low_pass_makes_a_loop_cheap_and_keeps_it_exact() {
    const N: usize = 2_000;
    for low in 0..4 {
        let mut poles = [Pole::High; 4];
        poles[low] = Pole::Low;
        let mut pole = [1.3; 4];
        pole[low] = 0.12;
        let controls = Controls { pole, resonance: 7.5, ..Controls::default() };
        let circuit = Circuit::default();
        let (mut filter, mut v) = (Filter::new(circuit, poles), [0.0; 4]);
        let reference = Reference { circuit, poles, controls, steps: 64.0 };
        let saw = Saw { period: 367.3, level: 0.5 };
        let mut x = Excitation::default();
        for n in 0..N {
            saw.tick(n, &mut x);
            filter.tick(&x, &controls, &controls, &(), &mut [0.0; MOMENTS]);
            reference.tick(&x, &mut v, &mut [0.0; MOMENTS]);
            for (ours, exact) in filter.capacitors().iter().zip(v) {
                assert!((ours - exact).abs() < 1e-6, "low-pass {low}, tick {n}: {ours} vs {exact}");
            }
        }
        // Enough for the high-passes' 1.3 radians, in steps half as long since they are heard almost as
        // they are, and a few more around the edges. The runaway alone would take over four times that.
        let enough = N as f64 * (2.0 * 1.3 / Filter::MAX_ANGLE).ceil() + 100.0;
        assert!((filter.effort().steps as f64) < enough, "{:?}", filter.effort());
    }
}

/// The same circuit in units a thousand times smaller gives the same signal, to the last digits.
#[test]
fn the_unit_of_voltage_does_not_matter() {
    const SCALE: f64 = 1e-3;
    let small = Circuit {
        headroom: SCALE * MISMATCHED.headroom,
        input_ceiling: SCALE * MISMATCHED.input_ceiling,
        feedback_ceiling: SCALE * MISMATCHED.feedback_ceiling,
        output_ceiling: SCALE * MISMATCHED.output_ceiling,
        ..MISMATCHED
    };
    let controls = Controls { pole: [hz(3_000.0); 4], resonance: 3.5, ..Controls::default() };
    let (mut a, mut b) = (Voice::new(MISMATCHED, LP), Voice::new(small, LP));
    let (mut x, mut y) = ([Excitation::default()], [Excitation::default()]);
    for n in 0..5_000 {
        Saw { period: 97.3, level: 1.0 }.tick(n, &mut x[0]);
        Saw { period: 97.3, level: SCALE }.tick(n, &mut y[0]);
        let ([a], [b]) = (a.process(&x, &controls, &()), b.process(&y, &controls, &()));
        assert!((a - b / SCALE).abs() < 1e-7, "tick {n}: {a} and {b}");
    }
}

#[test]
fn edges_in_most_ticks_do_no_harm() {
    let controls =
        |cutoff| Controls { pole: [hz(cutoff); 4], resonance: 2.0, gain: 1.3, ..Controls::default() };
    // 26 kHz, above any audible oscillator
    let (db, _) = against_brute_force(MISMATCHED, LP, controls(6_000.0), Saw { period: 3.7, level: 1.0 });
    assert!(db < -110.0, "{db:.1} dB");
    // 339 kHz: whole periods inside one step. The four nodes then have to integrate `tanh` over
    // the full swing at once, which they do to a few microvolts.
    let (_, volts) =
        against_brute_force(MISMATCHED, LP, controls(3_000.0), Saw { period: 0.283, level: 1.0 });
    assert!(volts < 5e-6, "{volts:.1e} V");
}

/// Pitch of the free oscillation in cents from the cutoff, from interpolated zero crossings.
fn oscillation(circuit: Circuit, poles: [Pole; 4], cutoff: f64, resonance: f64) -> f64 {
    let controls = Controls { pole: [hz(cutoff); 4], resonance, ..Controls::default() };
    let mut voice = Voice::new(circuit, poles);
    let mut x = [Excitation::default()];
    // a kick that leaves the first capacitor near the final level
    x[0].add_edge(Edge { t: 0.5, jump: circuit.feedback_ceiling / hz(cutoff), bend: 0.0 });
    let mut y = vec![];
    for _ in 0..60_000 {
        y.extend(voice.process(&x, &controls, &()));
        x[0].clear();
    }
    let crossings: Vec<f64> = y[30_000..]
        .windows(2)
        .enumerate()
        .filter(|(_, w)| w[0] <= 0.0 && w[1] > 0.0)
        .map(|(i, w)| i as f64 - w[0] / (w[1] - w[0]))
        .collect();
    assert!(crossings.len() > 10, "{poles:?} does not oscillate");
    let measured = RATE * (crossings.len() - 1) as f64 / (crossings[crossings.len() - 1] - crossings[0]);
    1200.0 * (measured / cutoff).log2()
}

/// The circuit's own sag does not depend on the cutoff, so neither may the filter's: any drift
/// between 500 Hz and 14 kHz would be frequency warping.
#[test]
fn the_oscillation_tracks_across_the_keyboard() {
    let sag = |cutoff| oscillation(Circuit::default(), LP, cutoff, 5.0);
    let low = sag(500.0);
    assert!((-58.5..-56.5).contains(&low), "{low:.2} cents");
    for cutoff in [2_000.0, 7_000.0, 14_000.0] {
        assert!((sag(cutoff) - low).abs() < 0.2, "{cutoff} Hz: {:.2} cents, {low:.2} at 500 Hz", sag(cutoff));
    }
}

/// Linear cells and a gain just above the onset: the oscillation sits on the cutoff itself.
#[test]
fn a_clean_filter_oscillates_at_its_cutoff() {
    let clean = Circuit { feedback_ceiling: 0.35, ..Circuit::LINEAR };
    let two = [Pole::Low, Pole::Through, Pole::High, Pole::Through];
    for (poles, resonance) in [(LP, 4.1), (HP, 4.1), (BP, 4.1), (two, 2.05)] {
        for cutoff in [440.0, 5_000.0, 15_000.0] {
            let cents = oscillation(clean, poles, cutoff, resonance);
            assert!(cents.abs() < 0.5, "{poles:?} at {cutoff} Hz: {cents:.3} cents");
        }
    }
}

#[test]
fn pitch_hold_keeps_the_oscillation_in_tune_at_full_resonance() {
    for poles in [LP, HP, BP] {
        let sag = |pitch_hold| oscillation(Circuit { pitch_hold, ..Circuit::default() }, poles, 880.0, 7.5);
        let (circuit, held) = (sag(0.0), sag(1.0));
        println!("{poles:?}: {circuit:.1} cents as built, {held:.1} held");
        assert!(circuit < -200.0 && held.abs() < 40.0);
    }
}

/// An edge of no height cuts the step but not the signal.
#[test]
fn cutting_a_tick_changes_nothing() {
    let controls = Controls { pole: [0.2, 0.1, 0.3, 0.2], resonance: 3.0, ..Controls::default() };
    let mut whole = Voice::new(Circuit::default(), BP);
    let mut cut = whole.clone();
    let mut x = [Excitation::default()];
    for n in 0..4_000 {
        Saw { period: 97.3, level: 1.0 }.tick(n, &mut x[0]);
        let [a] = whole.process(&x, &controls, &());
        x[0].add_edge(Edge { t: (n as f64 * 0.618).fract(), jump: 0.0, bend: 0.0 });
        let [b] = cut.process(&x, &controls, &());
        assert!((a - b).abs() < 1e-6, "tick {n}: {:.1e}", (a - b).abs());
    }
}

/// Controls and stage ramp across a block of any length: four ticks at once are four blocks of
/// one.
#[test]
fn blocks_of_any_length_give_the_same_samples() {
    let from = Controls { pole: [0.05; 4], resonance: 1.0, ..Controls::default() };
    let to = Controls { pole: [0.4; 4], resonance: 3.5, gain: 2.0, mix: Mix::BAND_PASS_24 };
    let (mut one, mut four) = (Voice::new(MISMATCHED, LP), Voice::new(MISMATCHED, LP));
    let (mut fine, mut coarse) = (Vca::new(1.5, 1.5, 0.03), Vca::new(1.5, 1.5, 0.03));
    for block in 0..200 {
        let ticks: [Excitation; 4] = std::array::from_fn(|i| {
            let mut x = Excitation::default();
            Saw { period: 41.7, level: 1.0 }.tick(4 * block + i, &mut x);
            x
        });
        let (start, end) = if block % 2 == 0 { (from, to) } else { (to, from) };
        let (quiet, loud) = if block % 2 == 0 { (0.2, 1.1) } else { (1.1, 0.2) };
        if block == 0 {
            // both start from the same controls
            one.process(&[Excitation::default()], &from, &());
            four.process(&[Excitation::default()], &from, &());
            fine.jump_to(quiet);
            coarse.jump_to(quiet);
        }
        coarse.ramp_to(loud);
        let together = four.process(&ticks, &end, &coarse);
        for (i, sample) in together.into_iter().enumerate() {
            let part = (i + 1) as f64 / 4.0;
            fine.ramp_to(quiet + (loud - quiet) * part);
            let [alone] = one.process(std::array::from_ref(&ticks[i]), &start.toward(&end, part), &fine);
            assert!((alone - sample).abs() < 1e-9, "block {block}, tick {i}: {alone} and {sample}");
        }
    }
}

/// Full compensation holds the pass-band's level as the resonance rises.
#[test]
fn compensation_holds_the_level_of_the_pass_band() {
    let level = |compensation, resonance| {
        let mut voice = Voice::new(Circuit { compensation, ..Circuit::default() }, LP);
        let controls = Controls { pole: [hz(2_000.0); 4], resonance, ..Controls::default() };
        let mut x = [Excitation::default()];
        x[0].add_line(0.01, 0.01);
        (0..4_000).map(|_| voice.process(&x, &controls, &())[0]).last().unwrap() / 0.01
    };
    assert!((level(1.0, 3.0) - 1.0).abs() < 1e-3);
    assert!((level(0.0, 3.0) - 0.25).abs() < 1e-3);
}

/// A sampled sine drawn as a curve goes through at its own level.
#[test]
fn sampled_audio_passes() {
    let mut voice = Voice::new(Circuit::LINEAR, [Pole::Through; 4]);
    let mut source = Sampled::default();
    let w = hz(3_000.0);
    let delay = (Voice::DELAY + Sampled::DELAY) as f64;
    for n in 0..2_000 {
        let mut x = [Excitation::default()];
        source.draw((w * f64::from(n)).sin(), &mut x[0]);
        let [y] = voice.process(&x, &Controls::default(), &());
        if n > 100 {
            assert!((y - (w * (f64::from(n) - delay)).sin()).abs() < 1e-3, "{n}: {y}");
        }
    }
}

/// A saturating VCA driven 20 dB into clipping behind the filter: nothing between the harmonics.
#[test]
fn a_clipping_stage_behind_the_filter_does_not_alias() {
    const N: usize = 1 << 14;
    let periods = 611.0; // an odd number of periods in N ticks, 3.58 kHz
    let saw = Saw { period: N as f64 / periods, level: 1.0 };
    let controls = Controls { pole: [0.5; 4], resonance: 3.0, ..Controls::default() };
    let mut voice = Voice::new(Circuit::default(), LP);
    let mut vca = Vca::new(1.0, 1.0, 0.0);
    vca.jump_to(10.0);
    let mut x = [Excitation::default()];
    let mut y = vec![];
    for n in 0..2 * N {
        saw.tick(n, &mut x[0]);
        vca.ramp_to(10.0);
        y.extend(voice.process(&x, &controls, &vca));
    }
    let bin = |k: usize| {
        let (s, c) = y[N..].iter().enumerate().fold((0.0, 0.0), |(s, c), (n, y)| {
            let (a, b) = (TAU * (k * n % N) as f64 / N as f64).sin_cos();
            (s + y * a, c + y * b)
        });
        s.hypot(c)
    };
    let fundamental = bin(611);
    // the first images that fold below 20 kHz, away from the harmonics
    let worst = (0..40)
        .map(|m| (27 + m) * 611)
        .flat_map(|h| [h % N, N - h % N])
        .filter(|k| (1..N * 20 / 96).contains(k) && k % 611 != 0)
        .map(bin)
        .fold(0.0, f64::max);
    let db = 20.0 * (worst / fundamental).log10();
    println!("worst alias {db:.1} dB");
    assert!(db < -90.0, "worst alias {db:.1} dB");
}
