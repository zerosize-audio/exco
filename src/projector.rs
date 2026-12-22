//! From continuous time back to samples.
//!
//! The filter hands over each tick's output as Legendre moments. A sample is the integral of that
//! output against one smooth kernel, 32 ticks long, which moments turn into a dot product. This is
//! the only place where the signal is sampled, and so the only place where it could alias.
//!
//! The kernel and the moment format are those of `cb-spmp`, whose filter can be used instead.

use std::f64::consts::PI;
use std::sync::OnceLock;

use crate::filter::{MOMENTS, Moments};
use crate::verify_targets::ring_slot;

/// Ticks the kernel spans.
pub const RING_TICKS: usize = 32;

/// `∫ kernel · P_d` per lag, scaled so that a dot product with the moments is the convolution.
/// The first four moments have their own table: most ticks use no more.
struct Table {
    first: [[f64; 4]; RING_TICKS],
    rest: [[f64; MOMENTS - 4]; RING_TICKS],
}

static TABLE: OnceLock<Table> = OnceLock::new();

/// Modified Bessel function `I₀`.
pub(crate) fn bessel_i0(x: f64) -> f64 {
    let quarter = x * x / 4.0;
    let (mut sum, mut term) = (1.0, 1.0);
    for k in 1..200 {
        term *= quarter / f64::from(k * k);
        sum += term;
        if term < sum * 1e-17 {
            break;
        }
    }
    sum
}

/// Kaiser-windowed sinc, `0 ≤ tau ≤ 32` ticks, with its −6 dB point at half the tick rate.
fn kernel(tau: f64) -> f64 {
    const BETA: f64 = 21.0;
    let half = RING_TICKS as f64 / 2.0;
    let x = tau - half;
    let r = (x / half).clamp(-1.0, 1.0);
    let window = bessel_i0(BETA * (1.0 - r * r).max(0.0).sqrt()) / bessel_i0(BETA);
    let sinc = if x.abs() < 1e-12 { 1.0 } else { (PI * x).sin() / (PI * x) };
    sinc * window
}

impl Table {
    fn new() -> Self {
        // Composite 4-point Gauss over 32 slices of each tick: exact far below 1e-16 here.
        const SLICES: usize = 32;
        let mut table = [[0.0; MOMENTS]; RING_TICKS];
        let mut dc = 0.0;
        for (lag, row) in table.iter_mut().enumerate() {
            for slice in 0..SLICES {
                for (c, b) in crate::tableau::C.iter().zip(crate::tableau::B) {
                    let u = (slice as f64 + c) / SLICES as f64;
                    let h = b / SLICES as f64 * kernel(lag as f64 + 1.0 - u);
                    let x = 2.0 * u - 1.0;
                    let (mut below, mut here) = (0.0, 1.0);
                    for (d, cell) in row.iter_mut().enumerate() {
                        let n = d as f64;
                        *cell += (2.0 * n + 1.0) * h * here;
                        (below, here) = (here, ((2.0 * n + 1.0) * x * here - n * below) / (n + 1.0));
                    }
                }
            }
            dc += row[0];
        }
        let split = |row: &[f64; MOMENTS]| -> ([f64; 4], [f64; MOMENTS - 4]) {
            (std::array::from_fn(|d| row[d] / dc), std::array::from_fn(|d| row[d + 4] / dc))
        };
        Self {
            first: std::array::from_fn(|lag| split(&table[lag]).0),
            rest: std::array::from_fn(|lag| split(&table[lag]).1),
        }
    }
}

/// Turns one stream of moments into band-limited samples, one per tick, 16 ticks late.
#[derive(Clone)]
pub struct Projector {
    table: &'static Table,
    first: [[f64; 4]; RING_TICKS],
    rest: [[f64; MOMENTS - 4]; RING_TICKS],
    /// Slots whose moments from the fifth on are in use.
    wide: u32,
    pos: usize,
}

impl std::fmt::Debug for Projector {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Projector").field("pos", &self.pos).finish_non_exhaustive()
    }
}

impl Default for Projector {
    fn default() -> Self {
        Self::new()
    }
}

impl Projector {
    /// Delay in ticks.
    pub const DELAY: usize = RING_TICKS / 2;

    /// The first call builds the shared table; create projectors outside the audio thread.
    #[must_use]
    pub fn new() -> Self {
        Self {
            table: TABLE.get_or_init(Table::new),
            first: [[0.0; 4]; RING_TICKS],
            rest: [[0.0; MOMENTS - 4]; RING_TICKS],
            wide: 0,
            pos: 0,
        }
    }

    /// Forgets the past.
    pub fn reset(&mut self) {
        self.first = [[0.0; 4]; RING_TICKS];
        self.wide = 0;
    }

    /// Takes a tick's moments without producing a sample, for decimation.
    #[inline]
    pub fn feed(&mut self, moments: &Moments, wide: bool) {
        let slot = self.pos % RING_TICKS;
        self.first[slot].copy_from_slice(&moments[..4]);
        if wide {
            self.rest[slot].copy_from_slice(&moments[4..]);
        }
        self.wide = (self.wide & !(1 << slot)) | (u32::from(wide) << slot);
        self.pos = (slot + 1) % RING_TICKS;
    }

    /// The sample at the newest tick's end.
    #[inline]
    #[must_use]
    pub fn sample(&self) -> f64 {
        let mut sum = [0.0; 4];
        for (lag, weights) in self.table.first.iter().enumerate() {
            let moments = &self.first[ring_slot(self.pos, lag)];
            for ((s, w), m) in sum.iter_mut().zip(weights).zip(moments) {
                *s += w * m;
            }
        }
        let mut rest = 0.0;
        let mut wide = self.wide;
        while wide != 0 {
            let slot = wide.trailing_zeros() as usize;
            wide &= wide - 1;
            // the same relation read the other way: the slot's lag
            let weights = &self.table.rest[ring_slot(self.pos, slot)];
            rest += self.rest[slot].iter().zip(weights).map(|(m, w)| m * w).sum::<f64>();
        }
        (sum[0] + sum[1]) + (sum[2] + sum[3]) + rest
    }

    /// [`Self::feed`], then [`Self::sample`].
    #[inline]
    pub fn push(&mut self, moments: &Moments, wide: bool) -> f64 {
        self.feed(moments, wide);
        self.sample()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A complex exponential `θ` cycles per tick, projected exactly.
    fn gain(theta: f64) -> f64 {
        let mut p = Projector::new();
        let mut q = Projector::new();
        let mut peak = 0.0f64;
        for n in 0..96 {
            let mut m = [[0.0; MOMENTS]; 2];
            for slice in 0..8 {
                for (c, b) in crate::tableau::C.iter().zip(crate::tableau::B) {
                    let u = (f64::from(slice) + c) / 8.0;
                    let (s, k) = (std::f64::consts::TAU * theta * (f64::from(n) + u)).sin_cos();
                    let (mut below, mut here) = (0.0, 1.0);
                    for d in 0..MOMENTS {
                        m[0][d] += b / 8.0 * k * here;
                        m[1][d] += b / 8.0 * s * here;
                        let g = d as f64;
                        (below, here) =
                            (here, ((2.0 * g + 1.0) * (2.0 * u - 1.0) * here - g * below) / (g + 1.0));
                    }
                }
            }
            let (re, im) = (p.push(&m[0], true), q.push(&m[1], true));
            if n >= 40 {
                peak = peak.max(re.hypot(im));
            }
        }
        peak
    }

    #[test]
    fn passes_the_audio_band_and_stops_what_would_alias_into_it() {
        // At 96 000 ticks a second: flat to 20 kHz, and nothing left from 76 kHz up, which is
        // where the first image of the band 0..20 kHz begins.
        for theta in [0.0, 0.05, 0.1, 0.15, 20.0 / 96.0] {
            let db = 20.0 * gain(theta).log10();
            assert!(db.abs() < 1e-4, "{theta}: {db:.2e} dB");
        }
        for theta in [76.0 / 96.0, 0.85, 1.0, 1.21, 1.7, 2.0] {
            let db = 20.0 * gain(theta).log10();
            assert!(db < -150.0, "{theta}: {db:.1} dB");
        }
    }

    #[test]
    fn narrow_ticks_give_the_same_sample_as_wide_ones() {
        let (mut narrow, mut wide) = (Projector::new(), Projector::new());
        for n in 0..100 {
            let mut m = [0.0; MOMENTS];
            for (d, m) in m.iter_mut().take(4).enumerate() {
                *m = f64::from(n * 7 % 13) - d as f64;
            }
            assert!((narrow.push(&m, false) - wide.push(&m, true)).abs() < 1e-13);
        }
    }
}
