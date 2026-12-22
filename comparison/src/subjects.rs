//! The filters under test, behind one interface.

use std::ffi::c_void;

use exco::{Circuit, Controls, Edge, Excitation, Halfband, Pole, Voice, per_tick};
use fundsp::prelude::{AudioNode, U1};

/// A filter at some sample rate. All of them are 24 dB low-passes.
pub trait Subject {
    /// `resonance` is in the filter's own units.
    fn set(&mut self, cutoff_hz: f64, resonance: f64);
    fn process(&mut self, input: &Input, out: &mut [f32]);
}

/// A signal, sampled for those who need samples and exact for those who can use it.
pub struct Input {
    /// Ideally band-limited: what the best oscillator or oversampler could deliver.
    pub samples: Vec<f32>,
    /// Two ticks per sample.
    pub exact: Vec<[Excitation; 2]>,
}

impl Input {
    /// A saw with `periods` whole periods in `n` samples, repeated for `len` samples, with no
    /// harmonic above `top` cycles per sample.
    pub fn saw(periods: usize, n: usize, len: usize, level: f64, top: f64) -> Self {
        let harmonics = (top * n as f64 / periods as f64) as usize;
        let table: Vec<f64> = (0..n)
            .map(|i| {
                let wave =
                    |h: usize| (std::f64::consts::TAU * ((h * periods * i) % n) as f64 / n as f64).sin();
                -2.0 / std::f64::consts::PI * (1..=harmonics).map(|h| wave(h) / h as f64).sum::<f64>()
            })
            .collect();
        let samples = (0..len).map(|i| (level * table[i % n]) as f32).collect();
        let step = periods as f64 / (2 * n) as f64;
        let exact = (0..len)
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
            .collect();
        Self { samples, exact }
    }

    /// A sine with `periods` whole periods in `n` samples.
    pub fn sine(periods: usize, n: usize, len: usize, level: f64) -> Self {
        let w = std::f64::consts::TAU * periods as f64 / n as f64;
        let samples = (0..len).map(|i| (level * (w * i as f64).sin()) as f32).collect();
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
        Self { samples, exact }
    }

    /// One sample of `level`, then silence.
    pub fn impulse(len: usize, level: f64) -> Self {
        let mut samples = vec![0.0; len];
        samples[0] = level as f32;
        let mut exact = vec![[Excitation::default(), Excitation::default()]; len];
        // one tick of twice the level has the same area
        exact[0][0].add_line(2.0 * level, 2.0 * level);
        Self { samples, exact }
    }
}

unsafe extern "C" {
    fn subject_set(s: *mut c_void, cutoff_hz: f64, resonance: f64);
    fn subject_process(s: *mut c_void, input: *const f32, out: *mut f32, n: usize);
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
    fn process(&mut self, input: &Input, out: &mut [f32]) {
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

struct FunDsp(fundsp::moog::Moog<f64, U1>);

impl Subject for FunDsp {
    fn set(&mut self, cutoff_hz: f64, resonance: f64) {
        self.0.set_cutoff_q(cutoff_hz, resonance);
    }
    fn process(&mut self, input: &Input, out: &mut [f32]) {
        for (x, y) in input.samples.iter().zip(out) {
            *y = self.0.tick(&[*x].into())[0];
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
    fn process(&mut self, input: &Input, out: &mut [f32]) {
        for (x, y) in input.exact.iter().zip(out) {
            let [older, newer] = self.voice.process(x, &self.controls, &());
            *y = self.halfband.push(older, newer) as f32;
        }
    }
}

pub struct Entry {
    pub name: &'static str,
    /// The top of the resonance's documented range.
    pub most: f64,
    pub make: fn(f64) -> Box<dyn Subject>,
}

macro_rules! cpp {
    ($new:ident) => {
        // SAFETY: the constructors take any positive rate.
        |rate| Box::new(Cpp(unsafe { $new(rate) }))
    };
}

pub const ENTRIES: [Entry; 8] = [
    Entry {
        name: "EXCO",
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
    Entry { name: "VCV Fundamental VCF", most: 10.0, make: cpp!(vcv_new) },
    Entry { name: "Surge XT Vintage Ladder", most: 1.0, make: cpp!(surge_ladder_new) },
    Entry { name: "JUCE LadderFilter", most: 1.0, make: cpp!(juce_new) },
    Entry { name: "DaisySP LadderFilter", most: 1.8, make: cpp!(daisysp_new) },
    Entry { name: "Huovilainen (Csound)", most: 1.0, make: cpp!(huovilainen_new) },
    Entry { name: "D'Angelo & Välimäki", most: 4.0, make: cpp!(dangelo_new) },
    Entry {
        name: "FunDSP moog",
        most: 4.0,
        make: |rate| {
            let mut node = fundsp::moog::Moog::new(1_000.0, 0.0);
            node.set_sample_rate(rate);
            Box::new(FunDsp(node))
        },
    },
];
