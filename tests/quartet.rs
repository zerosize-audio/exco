//! Four voices together sound like four voices alone.
#![allow(clippy::cast_precision_loss)]

use exco::{Circuit, Controls, Edge, Excitation, Halfband, Mix, Pole, Quartet, Vca, Voice, per_tick};

use Pole::{High, Low, Through};

/// `xorshift64*` in `0..1`.
struct Random(u64);
impl Random {
    fn next(&mut self) -> f64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        (self.0.wrapping_mul(0x2545_F491_4F6C_DD1D) >> 11) as f64 / (1u64 << 53) as f64
    }
}

/// A saw, a tick at a time.
#[derive(Clone, Copy)]
struct Saw {
    phase: f64,
    step: f64,
    level: f64,
}
impl Saw {
    fn draw(&mut self, x: &mut Excitation) {
        let end = self.phase + self.step;
        x.clear();
        x.add_line(self.level * (2.0 * self.phase - 1.0), self.level * (2.0 * end - 1.0));
        self.phase = end.fract();
        if end >= 1.0 {
            x.add_edge(Edge { t: 1.0 - self.phase / self.step, jump: -2.0 * self.level, bend: 0.0 });
        }
    }
}

/// Different circuits, switches, notes and modulation in every lane, and all of it moving.
#[test]
fn every_voice_sounds_as_it_does_alone() {
    let circuits = [
        Circuit::default(),
        Circuit { offset: [0.04, -0.03, 0.02, -0.04], pitch_hold: 1.0, ..Circuit::default() },
        Circuit { compensation: 1.0, output_ceiling: f64::INFINITY, ..Circuit::default() },
        Circuit { feedback_ceiling: 0.5, ..Circuit::LINEAR },
    ];
    for poles in [
        [[Low; 4]; 4],
        [[High; 4]; 4],
        [[Low; 4], [High; 4], [Low, Low, High, High], [Low, Through, High, Through]],
        [[High, High, High, Low], [Through; 4], [Low, High, Low, High], [Low; 4]],
    ] {
        let mut random = Random(0x9E37_79B9_7F4A_7C15);
        let mut alone: [Voice; 4] = std::array::from_fn(|l| Voice::new(circuits[l], poles[l]));
        let mut quartet = Quartet::new(circuits, poles);
        let mut saws =
            [61.3, 211.7, 17.9, 997.1].map(|period| Saw { phase: 0.3, step: 1.0 / period, level: 1.5 });
        let mut vcas = [0.0, 0.01, 0.02, 0.03].map(|offset| Vca::new(1.5, 1.5, offset));
        let mut input: [[Excitation; 2]; 4] = Default::default();
        for block in 0..3_000 {
            let controls: [Controls; 4] = std::array::from_fn(|l| Controls {
                pole: [0; 4].map(|_| 0.9 * random.next() * random.next()),
                // short of oscillation, whose phase would keep every difference
                resonance: 1.8 * random.next(),
                gain: 0.5 + random.next(),
                mix: if l == 2 { Mix([0; 5].map(|_| random.next())) } else { Mix::behind(4 - l) },
            });
            for l in 0..4 {
                saws[l].draw(&mut input[l][0]);
                saws[l].draw(&mut input[l][1]);
                vcas[l].ramp_to(random.next());
            }
            let together = quartet.process(input.each_ref(), &controls, &vcas);
            for l in 0..4 {
                let samples = alone[l].process(&input[l], &controls[l], &vcas[l]);
                // Voices that share their passes end up a little more exact, which can tip the scales
                // between one step and two. What pitch hold measures depends on that a little.
                let close = if circuits[l].pitch_hold > 0.0 { 1e-6 } else { 5e-8 };
                for (a, b) in samples.iter().zip(together[l]) {
                    assert!((a - b).abs() < close, "{:?}, block {block}: {a} and {b}", poles[l]);
                }
            }
        }
        for l in 0..4 {
            assert_eq!(quartet.effort(l).unproven, 0);
        }
    }
}

/// A sleeping voice is silent and costs its neighbours nothing; awake again, it starts at its own
/// controls, with the charge it had.
#[test]
fn voices_sleep_and_wake() {
    let mut quartet = Quartet::new([Circuit::default(); 4], [[Low; 4]; 4]);
    let mut alone = Voice::new(Circuit::default(), [Low; 4]);
    let controls = Controls { pole: [0.3; 4], resonance: 2.0, ..Controls::default() };
    let mut saw = Saw { phase: 0.0, step: 0.013, level: 1.0 };
    let mut run = |quartet: &mut Quartet, alone: &mut Voice, blocks: usize| {
        let mut x = [Excitation::default()];
        for _ in 0..blocks {
            saw.draw(&mut x[0]);
            let together = quartet.process([&x; 4], &[controls; 4], &[(); 4]);
            let [sample] = alone.process(&x, &controls, &());
            for (l, [y]) in together.into_iter().enumerate() {
                let expected = if quartet.is_awake(l) { sample } else { 0.0 };
                assert!((y - expected).abs() < 1e-9, "voice {l}");
            }
        }
    };
    run(&mut quartet, &mut alone, 500);
    quartet.sleep(1);
    quartet.sleep(3);
    let charge = quartet.capacitors(1);
    run(&mut quartet, &mut alone, 500);
    assert_eq!(quartet.capacitors(1).map(f64::to_bits), charge.map(f64::to_bits));
    let steps = quartet.effort(1).steps;
    for l in 0..4 {
        quartet.sleep(l);
    }
    let x = [Excitation::default()];
    assert_eq!(quartet.process([&x; 4], &[controls; 4], &[(); 4]), [[0.0]; 4]);
    assert_eq!(quartet.effort(1).steps, steps);
    // the two that slept have an older charge, so all start again from none
    alone.wake();
    alone.filter_mut().reset();
    for l in 0..4 {
        quartet.wake(l);
        quartet.reset(l);
    }
    run(&mut quartet, &mut alone, 500);
}

/// One or two voices are computed by themselves, three or four together. Notes that come and go make a
/// quartet change over in the middle of the others' sound, which must not be heard.
#[test]
fn nothing_is_heard_of_other_voices_coming_and_going() {
    let circuits = [
        Circuit::default(),
        Circuit { offset: [0.04, -0.03, 0.02, -0.04], pitch_hold: 1.0, ..Circuit::default() },
        Circuit { compensation: 1.0, ..Circuit::default() },
        Circuit { feedback_ceiling: 0.5, ..Circuit::LINEAR },
    ];
    let wirings = [[Low; 4], [High; 4], [Low, Low, High, High], [Low, Through, High, Through]];
    let mut poles = wirings;
    let mut random = Random(0xD1B5_4A32_D192_ED03);
    let mut alone: [Voice; 4] = std::array::from_fn(|l| Voice::new(circuits[l], poles[l]));
    let mut quartet = Quartet::new(circuits, poles);
    let mut saws =
        [61.3, 211.7, 17.9, 997.1].map(|period| Saw { phase: 0.3, step: 1.0 / period, level: 1.5 });
    let mut input: [[Excitation; 2]; 4] = Default::default();
    let mut controls = [Controls::default(); 4];
    let (mut changes, mut few) = (0, false);
    for block in 0..20_000 {
        // voice 0 plays all the time, the others come and go, often after only a few blocks
        if block % 7 == 0 && random.next() < 0.3 {
            let l = 1 + block / 7 % 3;
            if quartet.is_awake(l) {
                quartet.sleep(l);
            } else {
                quartet.wake(l);
                alone[l].wake();
            }
        }
        if block % 1_000 == 999 {
            // a switch flips while the quartet is in either state
            let l = block / 1_000 % 4;
            poles[l] = if poles[l] == wirings[l] { [Low, High, Low, Low] } else { wirings[l] };
            quartet.set_poles(l, poles[l]);
            alone[l].filter_mut().set_poles(poles[l]);
            assert_eq!((quartet.poles(l), quartet.circuit(l)), (poles[l], &circuits[l]));
        }
        let awake = (0..4).filter(|l| quartet.is_awake(*l)).count();
        changes += u32::from((awake <= 2) != few);
        few = awake <= 2;
        for l in 0..4 {
            controls[l] = Controls {
                pole: [0; 4].map(|_| 0.9 * random.next() * random.next()),
                resonance: 1.8 * random.next(),
                gain: 0.5 + random.next(),
                mix: Mix::behind(4 - l),
            };
            saws[l].draw(&mut input[l][0]);
            saws[l].draw(&mut input[l][1]);
        }
        let together = quartet.process(input.each_ref(), &controls, &[(); 4]);
        for l in 0..4 {
            if !quartet.is_awake(l) {
                assert_eq!(together[l], [0.0; 2]);
                continue;
            }
            let samples = alone[l].process(&input[l], &controls[l], &());
            let close = if circuits[l].pitch_hold > 0.0 { 1e-6 } else { 5e-8 };
            for (a, b) in samples.iter().zip(together[l]) {
                assert!((a - b).abs() < close, "voice {l}, block {block}: {a} and {b}");
            }
        }
    }
    assert!(changes > 100, "only {changes} changes");
}

/// What is not on a harmonic of a saw is 180 dB below it, however hard the filter is driven, and even if
/// the edges come through a high-pass.
#[test]
fn aliasing_stays_below_180_db() {
    const N: usize = 4_096;
    // odd numbers of periods, so that aliases fall between the harmonics
    for (poles, periods, cutoff, resonance, level) in [
        ([Low; 4], 19_u16, 1_500.0, 3.5, 10.0),
        ([Low; 4], 151, 6_000.0, 3.5, 10.0),
        ([Low; 4], 301, 12_000.0, 3.5, 10.0),
        ([Low; 4], 301, 18_000.0, 3.5, 4.0),
        ([High; 4], 87, 6_900.0, 1.7, 10.0),
        ([Low, Low, High, High], 151, 4_000.0, 1.0, 2.0),
    ] {
        let mut quartet = Quartet::new([Circuit::default(); 4], [poles; 4]);
        let mut halfband = Halfband::new();
        let controls = Controls { pole: [per_tick(cutoff, 96_000.0); 4], resonance, ..Controls::default() };
        let step = f64::from(periods) / (2 * N) as f64;
        let mut input: [Excitation; 2] = Default::default();
        let mut y = vec![0.0; 2 * N];
        for (n, y) in y.iter_mut().enumerate() {
            for (k, x) in input.iter_mut().enumerate() {
                // from integers, so that the saw repeats exactly
                let phase = (usize::from(periods) * (2 * n + k) % (2 * N)) as f64 / (2 * N) as f64;
                Saw { phase, step, level }.draw(x);
            }
            let [_, _, voice, _] = quartet.process([&input; 4], &[controls; 4], &[(); 4]);
            *y = halfband.push(voice[0], voice[1]);
        }
        let (mut harmonics, mut aliases) = (0.0, 0.0);
        for bin in 2..N * 5 / 12 {
            let (mut re, mut im) = (0.0, 0.0);
            for (n, y) in y[N..].iter().enumerate() {
                let (s, c) = (std::f64::consts::TAU * (bin * n % N) as f64 / N as f64).sin_cos();
                re += y * c;
                im += y * s;
            }
            let power = re * re + im * im;
            if bin % usize::from(periods) == 0 { harmonics += power } else { aliases += power }
        }
        let db = 10.0 * f64::log10(aliases / harmonics);
        assert!(db < -180.0, "{poles:?}, cutoff {cutoff}: {db:.1} dB");
    }
}
