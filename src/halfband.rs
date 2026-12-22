//! From two samples per host sample to one.

use std::f64::consts::PI;
use std::sync::OnceLock;

use crate::projector::bessel_i0;

/// Coefficients on one side of the centre that are not zero.
const PAIRS: usize = 40;
/// Slots of the delay lines: a power of two above `2 · PAIRS`.
const SLOTS: usize = 128;

static TAPS: OnceLock<[f64; PAIRS]> = OnceLock::new();

/// Halves the sample rate: a linear-phase half-band filter of 159 coefficients.
///
/// At a host rate of 48 kHz it is flat to 20 kHz, and what would fold back below 20 kHz is
/// 190 dB down.
#[derive(Debug, Clone)]
pub struct Halfband {
    taps: &'static [f64; PAIRS],
    /// The older sample of each pair, of which only the one at the centre counts.
    older: [f64; SLOTS],
    newer: [f64; SLOTS],
    pos: usize,
}

impl Default for Halfband {
    fn default() -> Self {
        Self::new()
    }
}

impl Halfband {
    /// Delay in host samples, counted from the newer sample of a pair.
    pub const DELAY: f64 = PAIRS as f64 - 0.5;

    /// The first call builds a shared table: make them outside the audio thread.
    #[must_use]
    pub fn new() -> Self {
        let taps = TAPS.get_or_init(|| {
            const BETA: f64 = 20.5;
            let reach = 2.0 * PAIRS as f64;
            let taps: [f64; PAIRS] = std::array::from_fn(|i| {
                let x = 2.0 * i as f64 + 1.0;
                let window = bessel_i0(BETA * (1.0 - (x / reach).powi(2)).sqrt()) / bessel_i0(BETA);
                (PI * x / 2.0).sin() / (PI * x) * window
            });
            let sum: f64 = taps.iter().sum();
            taps.map(|t| t * 0.25 / sum)
        });
        Self { taps, older: [0.0; SLOTS], newer: [0.0; SLOTS], pos: 0 }
    }

    /// Forgets the past.
    pub fn reset(&mut self) {
        self.older = [0.0; SLOTS];
        self.newer = [0.0; SLOTS];
    }

    /// Takes the two samples of one host sample and returns the one at the host's rate.
    #[inline]
    pub fn push(&mut self, older: f64, newer: f64) -> f64 {
        const MASK: usize = SLOTS - 1;
        self.pos = (self.pos + 1) & MASK;
        self.older[self.pos] = older;
        self.newer[self.pos] = newer;
        // The centre is the older sample of `PAIRS − 1` pairs ago. The newer samples lie at odd
        // distances to both sides of it.
        let centre = self.pos + SLOTS + 1 - PAIRS;
        let mut sum = 0.0;
        for (i, tap) in self.taps.iter().enumerate() {
            sum += tap * (self.newer[(centre + i) & MASK] + self.newer[(centre - 1 - i) & MASK]);
        }
        0.5f64.mul_add(self.older[centre & MASK], sum)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Gain for a tone of `theta` cycles per sample at the higher rate.
    fn gain(theta: f64) -> f64 {
        let (mut re, mut im) = (Halfband::new(), Halfband::new());
        let mut y = (0.0, 0.0);
        for n in 0..200 {
            let w = |k: usize| (std::f64::consts::TAU * theta * (2 * n + k) as f64).sin_cos();
            let ((s0, c0), (s1, c1)) = (w(0), w(1));
            y = (re.push(c0, c1), im.push(s0, s1));
        }
        y.0.hypot(y.1)
    }

    #[test]
    fn is_flat_in_the_band_and_stops_what_would_fold_into_it() {
        // at 96 kHz: 0 to 20 kHz, and 28 to 48 kHz
        for khz in [0.0, 1.0, 5.0, 10.0, 15.0, 18.0, 20.0] {
            let db = 20.0 * gain(khz / 96.0).log10();
            assert!(db.abs() < 1e-5, "{khz} kHz: {db:.1e} dB");
        }
        for khz in [28.0, 28.7, 30.0, 33.3, 40.0, 47.0, 48.0] {
            let db = 20.0 * gain(khz / 96.0).log10();
            assert!(db < -190.0, "{khz} kHz: {db:.1} dB");
        }
    }

    #[test]
    fn delays_as_long_as_it_says() {
        let mut h = Halfband::new();
        let step = 0.01;
        let mut y = 0.0;
        for n in 0..200 {
            // a ramp, in host samples: the newer sample of pair n lies at n
            let at = f64::from(n);
            y = h.push(step * (at - 0.5), step * at);
        }
        assert!((y - step * (199.0 - Halfband::DELAY)).abs() < 1e-12);
    }
}
