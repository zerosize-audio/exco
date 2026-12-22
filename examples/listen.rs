//! Renders the demo in `docs/audio`: a few phrases that a synthesizer filter should be good at.
//!
//! ```sh
//! cargo run --release --example listen            # writes out/exco-demo.wav
//! ```
//!
//! Plain saws and pulses, a linear volume envelope, no effects.
#![allow(clippy::cast_precision_loss, clippy::cast_possible_truncation, clippy::cast_sign_loss)]

use std::f64::consts::{FRAC_PI_4, TAU};
use std::io::Write;

use exco::{Circuit, Controls, Edge, Excitation, Halfband, Mix, Pole, Stage, Voice, per_tick, simd::Simd};

const RATE: f64 = 48_000.0;
const TICK_RATE: f64 = 2.0 * RATE;
const LP: [Pole; 4] = [Pole::Low; 4];

/// A naive waveform: the filter wants its edges as they are.
enum Wave {
    Saw,
    Pulse,
}

struct Oscillator {
    wave: Wave,
    phase: f64,
}

impl Oscillator {
    fn draw(&mut self, hz: f64, level: f64, tick: &mut Excitation) {
        let step = hz / TICK_RATE;
        let (begin, end) = (self.phase, self.phase + step);
        let at = |phase: f64| (phase - begin) / step;
        match self.wave {
            Wave::Saw => {
                tick.add_line(level * (2.0 * begin - 1.0), level * (2.0 * end - 1.0));
                if end >= 1.0 {
                    tick.add_edge(Edge { t: at(1.0), jump: -2.0 * level, bend: 0.0 });
                }
            }
            Wave::Pulse => {
                let now = if begin < 0.5 { level } else { -level };
                tick.add_line(now, now);
                if begin < 0.5 && end >= 0.5 {
                    tick.add_edge(Edge { t: at(0.5), jump: -2.0 * level, bend: 0.0 });
                }
                if end >= 1.0 {
                    tick.add_edge(Edge { t: at(1.0), jump: 2.0 * level, bend: 0.0 });
                }
            }
        }
        self.phase = end.fract();
    }
}

/// A clean amplifier whose gain ramps across the block.
struct Gain(f64, f64);

impl Stage for Gain {
    #[inline(always)]
    #[allow(clippy::inline_always)]
    fn apply<S: Simd>(&self, time: S, y: S) -> S {
        y * time.mul_add(S::splat(self.1 - self.0), S::splat(self.0))
    }
}

/// What a phrase plays at one moment.
struct Moment {
    cutoff: f64,
    resonance: f64,
    drive: f64,
    mix: Mix,
    volume: f64,
}

impl Default for Moment {
    fn default() -> Self {
        Self { cutoff: 1_000.0, resonance: 0.0, drive: 1.0, mix: Mix::LOW_PASS_24, volume: 1.0 }
    }
}

impl Moment {
    fn controls(&self) -> Controls {
        Controls {
            pole: [per_tick(self.cutoff.min(20_000.0), TICK_RATE); 4],
            resonance: self.resonance,
            // makes up for the level that the resonance takes
            gain: self.drive * (1.0 + 0.36 * self.resonance),
            mix: self.mix,
        }
    }
}

/// One voice playing `seconds`. `pitch(t, i)` is the frequency and level of oscillator `i`.
fn play(
    seconds: f64,
    circuit: Circuit,
    waves: Vec<Wave>,
    pitch: impl Fn(f64, usize) -> (f64, f64),
    moment: impl Fn(f64) -> Moment,
) -> Vec<f64> {
    let mut oscillators: Vec<Oscillator> = waves
        .into_iter()
        .enumerate()
        .map(|(i, wave)| Oscillator { wave, phase: (0.123 + 0.37 * i as f64).fract() })
        .collect();
    let mut voice = Voice::new(circuit, LP);
    let mut halfband = Halfband::new();
    let mut last = 0.0;
    (0..(seconds * RATE) as usize)
        .map(|n| {
            let mut input = [Excitation::default(), Excitation::default()];
            for (k, tick) in input.iter_mut().enumerate() {
                let t = (2 * n + k) as f64 / TICK_RATE;
                for (i, oscillator) in oscillators.iter_mut().enumerate() {
                    let (hz, level) = pitch(t, i);
                    oscillator.draw(hz, level, tick);
                }
            }
            if n == 0 {
                // something for the resonance to start from
                input[0].add_edge(Edge { t: 0.5, jump: 0.01, bend: 0.0 });
            }
            let now = moment((n + 1) as f64 / RATE);
            let gain = Gain(std::mem::replace(&mut last, now.volume), now.volume);
            let [older, newer] = voice.process(&input, &now.controls(), &gain);
            halfband.push(older, newer)
        })
        .collect()
}

fn note(midi: f64) -> f64 {
    440.0 * ((midi - 69.0) / 12.0).exp2()
}

/// 1 inside `0..length`, with ramps of `attack` and `release` seconds.
fn gate(t: f64, length: f64, attack: f64, release: f64) -> f64 {
    (t / attack).min(1.0) * ((length - t) / release).clamp(0.0, 1.0)
}

type Stereo = Vec<[f64; 2]>;

fn pan(into: &mut Stereo, voice: &[f64], position: f64) {
    into.resize(into.len().max(voice.len()), [0.0; 2]);
    let (right, left) = ((position + 1.0) * FRAC_PI_4).sin_cos();
    for (out, y) in into.iter_mut().zip(voice) {
        out[0] += left * y;
        out[1] += right * y;
    }
}

fn bass() -> Stereo {
    const STEP: f64 = 0.125;
    const NOTES: [f64; 16] = [0., 0., 12., 0., 3., 0., 12., 10., 0., 0., 7., 12., 0., 15., 12., 10.];
    const ACCENTS: [f64; 16] = [1., 0.3, 0.6, 0.2, 1., 0.3, 0.8, 0.4, 1., 0.2, 0.7, 1., 0.3, 1., 0.5, 0.8];
    let step = |t: f64| (t / STEP) as usize % 16;
    let y = play(
        8.0,
        Circuit::default(),
        vec![Wave::Saw, Wave::Pulse],
        |t, i| (note(33.0 + NOTES[step(t)]) * [1.0, 0.501][i], [0.75, 0.4][i]),
        |t| {
            let (since, rise) = (t % STEP, t / 8.0);
            let sweep = 0.4 + 1.6 * rise + 4.2 * ACCENTS[step(t)] * (-since / 0.055).exp();
            Moment {
                cutoff: 130.0 * sweep.exp2(),
                resonance: 2.6 + 1.2 * rise,
                drive: 1.0 + 0.8 * rise,
                volume: gate(since, 0.93 * STEP, 0.002, 0.004),
                ..Moment::default()
            }
        },
    );
    let mut out = vec![];
    pan(&mut out, &y, 0.0);
    out
}

fn chords() -> Stereo {
    /// Four chords for each of five voices.
    const NOTES: [[f64; 4]; 5] = [
        [45., 41., 36., 43.],
        [52., 48., 48., 50.],
        [59., 55., 55., 57.],
        [60., 57., 59., 59.],
        [64., 64., 64., 62.],
    ];
    let mut out = vec![];
    for (voice, notes) in NOTES.iter().enumerate() {
        for side in [-1.0f64, 1.0] {
            let detune = (side * (4.0 + voice as f64) / 1200.0).exp2();
            let y = play(
                8.0,
                Circuit::default(),
                vec![Wave::Saw, Wave::Saw],
                |t, i| (note(notes[(t / 2.0) as usize % 4]) * detune * [1.0, 1.0023][i], 0.3),
                |t| {
                    let sweep =
                        4.3 * (0.5 - 0.5 * (TAU * t / 8.0).cos()) + 0.25 * (TAU * 0.31 * t + side).sin();
                    Moment {
                        cutoff: 260.0 * sweep.exp2(),
                        resonance: 2.2,
                        volume: gate(t % 2.0, 2.0, 0.03, 0.05),
                        ..Moment::default()
                    }
                },
            );
            pan(&mut out, &y, 0.75 * side);
        }
    }
    out
}

/// One ladder morphing from low-pass through band-pass to high-pass and back.
fn morph() -> Stereo {
    const RIFF: [f64; 8] = [45., 57., 52., 60., 45., 64., 57., 55.];
    const STOPS: [Mix; 4] = [Mix::LOW_PASS_24, Mix::BAND_PASS_24, Mix::HIGH_PASS_24, Mix::PHASER];
    let y = play(
        8.0,
        Circuit::default(),
        vec![Wave::Saw, Wave::Saw],
        |t, i| (note(RIFF[(t / 0.25) as usize % 8]) * [1.0, 1.004][i], 0.4),
        |t| {
            let place = t / 2.0;
            let stop = place as usize;
            Moment {
                cutoff: 400.0 * (3.2 * (0.5 - 0.5 * (TAU * t / 2.0).cos())).exp2(),
                resonance: 3.0,
                mix: STOPS[stop % 4].toward(STOPS[(stop + 1) % 4], place.fract()),
                volume: gate(t % 0.25, 0.235, 0.003, 0.01),
                ..Moment::default()
            }
        },
    );
    let mut out = vec![];
    pan(&mut out, &y, 0.0);
    out
}

/// The cutoff follows a sine at audio rate.
fn modulation() -> Stereo {
    const NOTES: [f64; 6] = [33., 33., 36., 31., 33., 40.];
    const RATIOS: [f64; 6] = [2.0, 3.0, 5.0, 7.0, 1.5, 4.0];
    let y = play(
        6.0,
        Circuit::default(),
        vec![Wave::Saw],
        |t, _| (note(NOTES[(t as usize).min(5)]), 0.6),
        |t| {
            let step = (t as usize).min(5);
            let since = t - step as f64;
            let depth = (0.4 + 2.4 * (-since / 0.5).exp()) * (0.4 + 0.12 * step as f64);
            let wave = (TAU * note(NOTES[step]) * RATIOS[step] * since).sin();
            Moment {
                cutoff: 700.0 * (depth * wave + 1.4 * (-since / 0.35).exp()).exp2(),
                resonance: 3.2,
                drive: 1.2,
                volume: gate(since, 0.99, 0.004, 0.02),
                ..Moment::default()
            }
        },
    );
    let mut out = vec![];
    pan(&mut out, &y, 0.0);
    out
}

/// A melody on the self-oscillating filter, over a chord that is in tune.
fn oscillation(pitch_hold: f64) -> Stereo {
    const MELODY: [f64; 8] = [69., 72., 76., 81., 79., 76., 72., 71.];
    let mut out = vec![];
    for (i, midi) in [45.0, 52.0, 57.0, 60.0].into_iter().enumerate() {
        let drone = |t| Moment {
            cutoff: 500.0,
            resonance: 0.5,
            volume: gate(t, 4.0, 0.05, 0.1),
            ..Moment::default()
        };
        let y = play(4.0, Circuit::default(), vec![Wave::Saw], |_, _| (note(midi), 0.1), drone);
        pan(&mut out, &y, 0.4 * i as f64 - 0.6);
    }
    let circuit = Circuit { pitch_hold, ..Circuit::default() };
    let y = play(
        4.0,
        circuit,
        vec![],
        |_, _| (0.0, 0.0),
        |t| {
            let since = t % 0.5;
            Moment {
                cutoff: note(MELODY[((t / 0.5) as usize).min(7)]),
                resonance: 7.0,
                volume: gate(since, 0.49, 0.008, 0.02) * (-since / 0.6).exp(),
                ..Moment::default()
            }
        },
    );
    pan(&mut out, &y, 0.0);
    out
}

fn main() -> std::io::Result<()> {
    let mut out: Stereo = vec![];
    for (name, phrase) in [
        ("bass", bass()),
        ("chords", chords()),
        ("morph", morph()),
        ("cutoff FM", modulation()),
        ("oscillation, as the circuit does it", oscillation(0.0)),
        ("oscillation, with pitch hold", oscillation(1.0)),
    ] {
        let seconds = out.len() as f64 / RATE;
        println!("{}:{:04.1}  {name}", seconds as usize / 60, seconds % 60.0);
        // equal loudness, roughly: the same mean power, within full scale
        let power = phrase.iter().flatten().map(|y| y * y).sum::<f64>() / (2 * phrase.len()) as f64;
        let peak = phrase.iter().flatten().fold(0.0f64, |m, y| m.max(y.abs()));
        let gain = (0.14 / power.sqrt()).min(0.85 / peak);
        out.extend(phrase.iter().map(|y| y.map(|y| gain * y)));
        out.resize(out.len() + (0.5 * RATE) as usize, [0.0; 2]);
    }

    std::fs::create_dir_all("out")?;
    let mut file = std::io::BufWriter::new(std::fs::File::create("out/exco-demo.wav")?);
    let bytes = 6 * out.len() as u32;
    file.write_all(b"RIFF")?;
    file.write_all(&(36 + bytes).to_le_bytes())?;
    file.write_all(b"WAVEfmt \x10\0\0\0\x01\0\x02\0")?;
    file.write_all(&(RATE as u32).to_le_bytes())?;
    file.write_all(&(6 * RATE as u32).to_le_bytes())?;
    file.write_all(b"\x06\0\x18\0data")?;
    file.write_all(&bytes.to_le_bytes())?;
    for y in out.iter().flatten() {
        file.write_all(&((y * 8_388_607.0) as i32).to_le_bytes()[..3])?;
    }
    file.flush()
}
