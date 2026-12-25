//! From continuous time back to samples.
//!
//! The filter hands over each tick's output as Legendre moments. A sample is the integral of that
//! output against one smooth kernel, 32 ticks long, which moments turn into a dot product. This is
//! the only place where the signal is sampled, and so the only place where it could alias.
//!
//! The kernel and the moment format are those of `cb-spmp`, whose filter can be used instead.

use std::f64::consts::PI;
use std::sync::OnceLock;

use crate::field::{Each, Field};
use crate::filter::{MOMENTS, Moments, Spectrum};
use crate::simd::{Job, Nodes, Simd, run};
use crate::verify_targets::ring_slot;

/// Ticks the kernel spans.
pub const RING_TICKS: usize = 32;

/// `∫ kernel · P_d` per lag, scaled so that a dot product with the moments is the convolution.
/// The first four moments have their own table: most ticks use no more.
struct Table([[Nodes; RING_TICKS]; MOMENTS / 4]);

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
        let four = |lag: usize, from: usize| std::array::from_fn(|d| table[lag][from + d] / dc);
        Self([0, 4, 8, 12].map(|from| std::array::from_fn(|lag| four(lag, from))))
    }
}

/// The last ticks' moments of `L` voices, and the way from them to samples.
#[derive(Clone)]
pub(crate) struct Ring<const L: usize> {
    table: &'static Table,
    /// Four moments together, for each slot and voice.
    fours: [[[[f64; L]; 4]; RING_TICKS]; MOMENTS / 4],
    /// Slots whose second four moments are in use, and those that use all sixteen: a bit for each.
    /// Where the second four are not in use, they are zero.
    wide: u32,
    widest: u32,
    pos: usize,
}

impl<const L: usize> std::fmt::Debug for Ring<L> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Ring").field("pos", &self.pos).finish_non_exhaustive()
    }
}

impl<const L: usize> Ring<L> {
    pub fn new() -> Self {
        Self {
            table: TABLE.get_or_init(Table::new),
            fours: [[[[0.0; L]; 4]; RING_TICKS]; MOMENTS / 4],
            wide: 0,
            widest: 0,
            pos: 0,
        }
    }

    /// Forgets one voice's past.
    pub fn reset(&mut self, voice: usize) {
        for moment in self.fours.as_flattened_mut().as_flattened_mut() {
            moment[voice] = 0.0;
        }
    }

    /// Takes over the past of one of `other`'s voices.
    pub fn take<const M: usize>(&mut self, voice: usize, other: &Ring<M>, from: usize) {
        for lag in 0..RING_TICKS {
            // `pos` is the oldest tick's slot in both
            let (slot, old) = ((self.pos + lag) % RING_TICKS, (other.pos + lag) % RING_TICKS);
            let (wide, widest) = (other.wide >> old & 1, other.widest >> old & 1);
            // the last eight moments stay where they are when a tick has none, and mean nothing
            if widest != 0 && self.widest >> slot & 1 == 0 {
                self.fours[2][slot] = [[0.0; L]; 4];
                self.fours[3][slot] = [[0.0; L]; 4];
            }
            for (four, used) in [1, wide, widest, widest].into_iter().enumerate() {
                for d in 0..4 {
                    self.fours[four][slot][d][voice] =
                        if used == 0 { 0.0 } else { other.fours[four][old][d][from] };
                }
            }
            self.wide |= wide << slot;
            self.widest |= widest << slot;
        }
    }

    /// Takes a tick's moments.
    #[cfg_attr(optimised, inline(always))]
    pub fn feed<F: Field<L>>(&mut self, spectrum: &Spectrum<L>) {
        let slot = self.pos % RING_TICKS;
        store::<F, L>(&mut self.fours[0][slot], spectrum, 0);
        if spectrum.fours > 1 {
            store::<F, L>(&mut self.fours[1][slot], spectrum, 1);
        } else if self.wide >> slot & 1 != 0 {
            self.fours[1][slot] = [[0.0; L]; 4];
        }
        if spectrum.fours > 2 {
            store::<F, L>(&mut self.fours[2][slot], spectrum, 2);
            store::<F, L>(&mut self.fours[3][slot], spectrum, 3);
        }
        self.wide = (self.wide & !(1 << slot)) | (u32::from(spectrum.fours > 1) << slot);
        self.widest = (self.widest & !(1 << slot)) | (u32::from(spectrum.fours > 2) << slot);
        self.pos = (slot + 1) % RING_TICKS;
    }

    /// Each voice's sample at the newest tick's end.
    #[cfg_attr(optimised, inline(always))]
    pub fn sample<F: Field<L>>(&self) -> [f64; L] {
        let mut sum = self.weigh::<F>(0);
        // after a few edges it is faster to look at the ticks that need it, one by one
        let mut wide = self.wide;
        if wide.count_ones() > 8 {
            sum = sum + self.weigh(1);
            wide = 0;
        }
        while wide != 0 {
            let slot = wide.trailing_zeros() as usize;
            wide &= wide - 1;
            sum = self.add_tick(sum, slot, 1);
        }
        let mut widest = self.widest;
        while widest != 0 {
            let slot = widest.trailing_zeros() as usize;
            widest &= widest - 1;
            sum = self.add_tick(self.add_tick(sum, slot, 2), slot, 3);
        }
        sum.dot(&[1.0; 4]).store()
    }

    /// The share of all ticks' moments in one of the fours.
    #[cfg_attr(optimised, inline(always))]
    fn weigh<F: Field<L>>(&self, four: usize) -> F {
        // Sums side by side, so that none has to wait for the one before. For four voices two are
        // enough, and all there is room for in the registers.
        let (mut a, mut b, mut c, mut d) = (F::splat(0.0), F::splat(0.0), F::splat(0.0), F::splat(0.0));
        if L == 1 {
            for lag in (0..RING_TICKS).step_by(4) {
                a = self.add_lag(a, lag, four);
                b = self.add_lag(b, lag + 1, four);
                c = self.add_lag(c, lag + 2, four);
                d = self.add_lag(d, lag + 3, four);
            }
            (a + b) + (c + d)
        } else {
            for lag in (0..RING_TICKS).step_by(2) {
                a = self.add_lag(a, lag, four);
                b = self.add_lag(b, lag + 1, four);
            }
            a + b
        }
    }

    /// `sum` and the share of four moments of the tick `lag` steps back.
    #[cfg_attr(optimised, inline(always))]
    fn add_lag<F: Field<L>>(&self, sum: F, lag: usize, four: usize) -> F {
        let moments = F::load(&self.fours[four][ring_slot(self.pos, lag)]);
        moments.mul_add(F::nodes(&self.table.0[four][lag]), sum)
    }

    /// The same for the tick in `slot`: the relation between slots and lags is symmetric.
    #[cfg_attr(optimised, inline(always))]
    fn add_tick<F: Field<L>>(&self, sum: F, slot: usize, four: usize) -> F {
        let moments = F::load(&self.fours[four][slot]);
        moments.mul_add(F::nodes(&self.table.0[four][ring_slot(self.pos, slot)]), sum)
    }
}

/// One slot of a ring from a tick's moments.
#[cfg_attr(optimised, inline(always))]
fn store<F: Field<L>, const L: usize>(slot: &mut [[f64; L]; 4], spectrum: &Spectrum<L>, four: usize) {
    let mut moments = [[0.0; 4]; L];
    for l in 0..L {
        moments[l] = spectrum.moments[l][four];
    }
    let moments = F::four_each(&moments);
    for d in 0..4 {
        slot[d] = moments[d].store();
    }
}

/// Turns one stream of moments into band-limited samples, one per tick, 16 ticks late.
///
/// The way back to samples is linear, so voices that are only mixed can share one projector: add
/// up their moments and push the sum.
#[derive(Debug, Clone)]
pub struct Projector {
    ring: Ring<1>,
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
        Self { ring: Ring::new() }
    }

    /// Forgets the past.
    pub fn reset(&mut self) {
        self.ring.reset(0);
    }

    /// Takes a tick's moments without producing a sample, for decimation.
    ///
    /// Those from the fifth on count only if the tick is `wide`.
    #[inline]
    pub fn feed(&mut self, moments: &Moments, wide: bool) {
        run(Feed { ring: &mut self.ring, moments, wide });
    }

    /// The sample at the newest tick's end.
    #[inline]
    #[must_use]
    pub fn sample(&self) -> f64 {
        run(Sample { ring: &self.ring })
    }

    /// [`Self::feed`], then [`Self::sample`].
    #[inline]
    pub fn push(&mut self, moments: &Moments, wide: bool) -> f64 {
        self.feed(moments, wide);
        self.sample()
    }
}

/// [`Projector::feed`].
struct Feed<'a> {
    ring: &'a mut Ring<1>,
    moments: &'a Moments,
    wide: bool,
}

impl Job for Feed<'_> {
    type Output = ();
    #[cfg_attr(optimised, inline(always))]
    fn run<S: Simd>(self) {
        let mut spectrum = Spectrum::new();
        spectrum.moments[0].as_flattened_mut().copy_from_slice(self.moments);
        spectrum.fours = if self.wide { MOMENTS / 4 } else { 1 };
        self.ring.feed::<S>(&spectrum);
    }
}

/// [`Projector::sample`].
struct Sample<'a> {
    ring: &'a Ring<1>,
}

impl Job for Sample<'_> {
    type Output = f64;
    #[cfg_attr(optimised, inline(always))]
    fn run<S: Simd>(self) -> f64 {
        let [sample] = self.ring.sample::<S>();
        sample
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
