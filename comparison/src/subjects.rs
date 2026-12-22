//! The filters under test, behind one interface.

use std::ffi::c_void;

use exco::{Circuit, Controls, Edge, Excitation, Halfband, Pole, Quartet, Voice, per_tick};

/// A filter at some sample rate. All of them are 24 dB low-passes.
pub trait Subject {
    /// `resonance` is in the filter's own units.
    fn set(&mut self, cutoff_hz: f64, resonance: f64);
    /// Filters that work on 32-bit samples get them rounded, and their output is as exact as they give it.
    fn process(&mut self, input: &Input, out: &mut [f64]);
}

/// How a filter wants its input.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Takes {
    Samples,
    Waveform,
}

/// A signal in the form that a filter takes. The other one is empty.
#[derive(Default)]
pub struct Input {
    /// Ideally band-limited: what the best oscillator or oversampler could deliver.
    pub samples: Vec<f64>,
    /// Two ticks per sample.
    pub exact: Vec<[Excitation; 2]>,
}

impl Input {
    /// A saw with `periods` whole periods in `n` samples, repeated for `len` samples, with no
    /// harmonic above `top` cycles per sample.
    pub fn saw(takes: Takes, periods: usize, n: usize, len: usize, level: f64, top: f64) -> Self {
        if takes == Takes::Waveform {
            return Self { exact: Self::exact_saw(periods, n, len, level), ..Self::default() };
        }
        let harmonics = (top * n as f64 / periods as f64) as usize;
        let table: Vec<f64> = (0..n)
            .map(|i| {
                let wave =
                    |h: usize| (std::f64::consts::TAU * ((h * periods * i) % n) as f64 / n as f64).sin();
                -2.0 / std::f64::consts::PI * (1..=harmonics).map(|h| wave(h) / h as f64).sum::<f64>()
            })
            .collect();
        Self { samples: (0..len).map(|i| level * table[i % n]).collect(), ..Self::default() }
    }

    fn exact_saw(periods: usize, n: usize, len: usize, level: f64) -> Vec<[Excitation; 2]> {
        let step = periods as f64 / (2 * n) as f64;
        (0..len)
            .map(|i| {
                [0, 1].map(|k| {
                    let phase = (periods * (2 * i + k) % (2 * n)) as f64 / (2 * n) as f64;
                    let mut x = Excitation::default();
                    x.add_line(level * (2.0 * phase - 1.0), level * (2.0 * (phase + step) - 1.0));
                    if phase + step >= 1.0 {
                        x.add_edge(Edge { t: (1.0 - phase) / step, jump: -2.0 * level, bend: 0.0 });
                    }
                    x
                })
            })
            .collect()
    }

    /// A sine with `periods` whole periods in `n` samples.
    pub fn sine(takes: Takes, periods: usize, n: usize, len: usize, level: f64) -> Self {
        let w = std::f64::consts::TAU * periods as f64 / n as f64;
        if takes == Takes::Samples {
            let samples = (0..len).map(|i| level * (w * i as f64).sin()).collect();
            return Self { samples, ..Self::default() };
        }
        let exact = (0..len)
            .map(|i| {
                [0.0, 0.5].map(|k| {
                    // the cubic with the sine's values and slopes at both ends of the tick
                    let ((a, da), (b, db)) =
                        ((w * (i as f64 + k)).sin_cos(), (w * (i as f64 + k + 0.5)).sin_cos());
                    let (da, db) = (0.5 * w * da, 0.5 * w * db);
                    let mut x = Excitation::default();
                    x.add_smooth(
                        [a, da, 3.0 * (b - a) - 2.0 * da - db, 2.0 * (a - b) + da + db].map(|c| c * level),
                    );
                    x
                })
            })
            .collect();
        Self { exact, ..Self::default() }
    }

    /// One sample of `level`, then silence.
    pub fn impulse(takes: Takes, len: usize, level: f64) -> Self {
        if takes == Takes::Samples {
            let mut samples = vec![0.0; len];
            samples[0] = level;
            return Self { samples, ..Self::default() };
        }
        let mut exact = vec![[Excitation::default(), Excitation::default()]; len];
        // one tick of twice the level has the same area
        exact[0][0].add_line(2.0 * level, 2.0 * level);
        Self { exact, ..Self::default() }
    }
}

unsafe extern "C" {
    fn subject_set(s: *mut c_void, cutoff_hz: f64, resonance: f64);
    fn subject_process(s: *mut c_void, input: *const f64, out: *mut f64, n: usize);
    fn subject_free(s: *mut c_void);
    fn juce_new(rate: f64) -> *mut c_void;
    fn surge_ladder_new(rate: f64) -> *mut c_void;
    fn vcv_new(rate: f64) -> *mut c_void;
    fn daisysp_new(rate: f64) -> *mut c_void;
    fn huovilainen_new(rate: f64) -> *mut c_void;
    fn dangelo_new(rate: f64) -> *mut c_void;
}

struct Cpp(*mut c_void);

impl Subject for Cpp {
    fn set(&mut self, cutoff_hz: f64, resonance: f64) {
        // SAFETY: the pointer came from one of the constructors and is freed only on drop.
        unsafe { subject_set(self.0, cutoff_hz, resonance) }
    }
    fn process(&mut self, input: &Input, out: &mut [f64]) {
        assert_eq!(input.samples.len(), out.len());
        // SAFETY: as above, and both slices have the length that is passed.
        unsafe { subject_process(self.0, input.samples.as_ptr(), out.as_mut_ptr(), out.len()) }
    }
}

impl Drop for Cpp {
    fn drop(&mut self) {
        // SAFETY: the pointer came from one of the constructors and is not used again.
        unsafe { subject_free(self.0) }
    }
}

/// FunDSP's filter as `build.rs` cuts it out: the same code, but for 64-bit samples.
#[allow(clippy::all, clippy::pedantic, unexpected_cfgs)]
mod fundsp_moog {
    use fundsp::prelude::*;
    use fundsp::{DEFAULT_SR, Real};
    include!(concat!(env!("OUT_DIR"), "/fundsp_moog.rs"));
}

struct FunDsp(fundsp_moog::Moog<f64, fundsp::prelude::U1>);

impl Subject for FunDsp {
    fn set(&mut self, cutoff_hz: f64, resonance: f64) {
        self.0.set_cutoff_q(cutoff_hz, resonance);
    }
    fn process(&mut self, input: &Input, out: &mut [f64]) {
        for (x, y) in input.samples.iter().zip(out) {
            *y = self.0.tick(*x);
        }
    }
}

struct Exco {
    voice: Voice,
    halfband: Halfband,
    controls: Controls,
    tick_rate: f64,
}

impl Subject for Exco {
    fn set(&mut self, cutoff_hz: f64, resonance: f64) {
        self.controls.pole = [per_tick(cutoff_hz, self.tick_rate); 4];
        self.controls.resonance = resonance;
    }
    fn process(&mut self, input: &Input, out: &mut [f64]) {
        for (x, y) in input.exact.iter().zip(out) {
            let [older, newer] = self.voice.process(x, &self.controls, &());
            *y = self.halfband.push(older, newer);
        }
    }
}

/// Four voices with the same input, of which one is looked at.
struct ExcoQuartet {
    quartet: Quartet,
    halfbands: [Halfband; 4],
    controls: Controls,
    tick_rate: f64,
}

impl Subject for ExcoQuartet {
    fn set(&mut self, cutoff_hz: f64, resonance: f64) {
        self.controls.pole = [per_tick(cutoff_hz, self.tick_rate); 4];
        self.controls.resonance = resonance;
    }
    fn process(&mut self, input: &Input, out: &mut [f64]) {
        for (x, y) in input.exact.iter().zip(out) {
            let voices = self.quartet.process([x; 4], &[self.controls; 4], &[(); 4]);
            let mut samples = [0.0; 4];
            for (l, [older, newer]) in voices.into_iter().enumerate() {
                samples[l] = self.halfbands[l].push(older, newer);
            }
            *y = std::hint::black_box(samples)[3];
        }
    }
}

pub struct Entry {
    pub name: &'static str,
    pub takes: Takes,
    /// Voices computed in the time that is measured.
    pub voices: usize,
    /// The top of the resonance's documented range.
    pub most: f64,
    pub make: fn(f64) -> Box<dyn Subject>,
}

macro_rules! cpp {
    ($name:literal, $voices:literal, $most:literal, $new:ident) => {
        Entry {
            name: $name,
            takes: Takes::Samples,
            voices: $voices,
            most: $most,
            // SAFETY: the constructors take any positive rate.
            make: |rate| Box::new(Cpp(unsafe { $new(rate) })),
        }
    };
}

pub const ENTRIES: [Entry; 9] = [
    Entry {
        name: "EXCO",
        takes: Takes::Waveform,
        voices: 1,
        most: 20.0,
        make: |rate| {
            Box::new(Exco {
                voice: Voice::new(Circuit::default(), [Pole::Low; 4]),
                halfband: Halfband::new(),
                controls: Controls::default(),
                tick_rate: 2.0 * rate,
            })
        },
    },
    Entry {
        name: "EXCO Quartet",
        takes: Takes::Waveform,
        voices: 4,
        most: 20.0,
        make: |rate| {
            Box::new(ExcoQuartet {
                quartet: Quartet::new([Circuit::default(); 4], [[Pole::Low; 4]; 4]),
                halfbands: [0; 4].map(|_| Halfband::new()),
                controls: Controls::default(),
                tick_rate: 2.0 * rate,
            })
        },
    },
    cpp!("VCV Fundamental VCF", 4, 10.0, vcv_new),
    cpp!("Surge XT Vintage Ladder", 4, 1.0, surge_ladder_new),
    cpp!("JUCE LadderFilter", 1, 1.0, juce_new),
    cpp!("DaisySP LadderFilter", 1, 1.8, daisysp_new),
    cpp!("Huovilainen (Csound)", 1, 1.0, huovilainen_new),
    cpp!("D'Angelo & Välimäki", 1, 4.0, dangelo_new),
    Entry {
        name: "FunDSP moog",
        takes: Takes::Samples,
        voices: 1,
        most: 4.0,
        make: |rate| {
            let mut node = fundsp_moog::Moog::new(1_000.0, 0.0);
            node.set_rate(rate);
            Box::new(FunDsp(node))
        },
    },
];
