//! The linear system of one Newton pass.
//!
//! Four poles at four nodes make 16 equations. In the eigenvectors of the Gauss matrix they fall
//! apart into two complex ladders of four poles, each closed by one scalar equation.

use crate::simd::{Nodes, Pair, Simd};
use crate::tableau::{B, FROM_EIGEN, INTO_EIGEN, LAMBDA_IM, LAMBDA_RE};

/// A complex number per eigenvalue.
#[derive(Clone, Copy)]
struct Complex<P> {
    re: P,
    im: P,
}

impl<P: Pair> Complex<P> {
    #[inline(always)]
    fn load<S: Simd<Half = P>>(x: &Nodes) -> Self {
        let (re, im) = S::new(*x).split();
        Self { re, im }
    }

    #[inline(always)]
    fn store<S: Simd<Half = P>>(self) -> Nodes {
        S::join(self.re, self.im).to_array()
    }

    #[inline(always)]
    fn times(self, b: Self) -> Self {
        Self { re: self.im.neg_mul_add(b.im, self.re * b.re), im: self.im.mul_add(b.re, self.re * b.im) }
    }

    /// `self · b + c`
    #[inline(always)]
    fn times_plus(self, b: Self, c: Self) -> Self {
        Self {
            re: self.im.neg_mul_add(b.im, self.re.mul_add(b.re, c.re)),
            im: self.im.mul_add(b.re, self.re.mul_add(b.im, c.im)),
        }
    }

    #[inline(always)]
    fn minus(self, b: Self) -> Self {
        Self { re: self.re - b.re, im: self.im - b.im }
    }

    #[inline(always)]
    fn inverse(self) -> Self {
        let size = self.re.mul_add(self.re, self.im * self.im).recip();
        Self { re: self.re * size, im: P::splat(0.0) - self.im * size }
    }

    /// `1 − self`
    #[inline(always)]
    fn complement(self) -> Self {
        Self { re: P::splat(1.0) - self.re, im: P::splat(0.0) - self.im }
    }

    #[inline(always)]
    fn scaled(self, k: P) -> Self {
        Self { re: self.re * k, im: self.im * k }
    }
}

/// Slopes of the saturators, averaged over a step.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Slopes {
    /// Of each cell, times its pole's angle.
    cell: [f64; 4],
    /// Of the resonance amplifier, times the loop gain.
    loop_: f64,
    direct: bool,
}

impl Slopes {
    #[inline(always)]
    pub fn read<S: Simd>(direct: bool, rate: &[S; 4], t: &[S; 4], loop_gain: S, loop_t: S) -> Self {
        let one = S::splat(1.0);
        let mut cell = [0.0; 4];
        for p in 0..4 {
            cell[p] = (rate[p] * (one - t[p] * t[p])).dot(&B);
        }
        let own = loop_gain * (one - loop_t * loop_t);
        // with a direct loop the feedback at each node already answers itself
        let loop_ = if direct { (own / (one - own)).dot(&B) } else { own.dot(&B) };
        Self { cell, loop_, direct }
    }

    /// Whether a matrix frozen at `other` still converges about as fast.
    #[inline(always)]
    pub fn near(&self, other: &Self) -> bool {
        const ENOUGH: f64 = 0.01;
        let mut gap = (self.loop_ - other.loop_).abs() / (1.0 + self.loop_.abs());
        for p in 0..4 {
            gap = gap.max((self.cell[p] - other.cell[p]).abs());
        }
        // `false` for the NaN of an empty matrix
        gap < ENOUGH
    }
}

/// The linearised step in eigen-coordinates. The 16 × 16 system falls apart into two complex
/// ladders of four poles, each closed by one scalar equation.
///
/// Freezing the slopes affects how fast the iteration converges, and not what it converges to.
/// So does keeping a matrix from an earlier step.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Frozen {
    pub slopes: Slopes,
    /// `1 / (1 + λ s_p)`: what remains of a cell's own error. Complex numbers are stored as two
    /// real parts, then two imaginary parts.
    pivot: [Nodes; 4],
    /// How the loop's input reaches each pole through those before it.
    reach: [Nodes; 4],
    /// Loop input per loop output, with the loop closed.
    close: Nodes,
}

impl Default for Frozen {
    fn default() -> Self {
        let slopes = Slopes { cell: [f64::NAN; 4], loop_: f64::NAN, direct: false };
        Self { slopes, pivot: [[0.0; 4]; 4], reach: [[0.0; 4]; 4], close: [0.0; 4] }
    }
}

impl Frozen {
    /// Runs through the ladder once to see how the loop's input reaches each pole, then closes it.
    ///
    /// Of a change of its input, a cell with slope `s` passes `λ s / (1 + λ s)` on as a low-pass
    /// and `1 / (1 + λ s)`, its pivot, as a high-pass. With `R` the product of all four, the loop's
    /// input answers its output by `κ / (1 − κ R)`.
    ///
    /// `κ` is the loop's slope. If the loop is direct, [`Slopes::read`] has averaged `κ / (1 − κ)`
    /// in its place, the slope with the instant feedback already in it, and `x / (1 + x)` turns
    /// that back into `κ`.
    #[inline(always)]
    pub fn new<S: Simd>(high: [bool; 4], slopes: Slopes) -> Self {
        let (lambda_re, lambda_im) = (S::Half::new(LAMBDA_RE), S::Half::new(LAMBDA_IM));
        let mut frozen = Self { slopes, ..Self::default() };
        let mut reach = Complex { re: S::Half::splat(1.0), im: S::Half::splat(0.0) };
        for p in 0..4 {
            let slope = S::Half::splat(slopes.cell[p]);
            let pivot = Complex { re: lambda_re.mul_add(slope, S::Half::splat(1.0)), im: lambda_im * slope }
                .inverse();
            frozen.pivot[p] = pivot.store::<S>();
            frozen.reach[p] = reach.store::<S>();
            reach = reach.times(if high[p] { pivot } else { pivot.complement() });
        }
        let own = slopes.loop_;
        let kappa = S::Half::splat(if slopes.direct { own / (1.0 + own) } else { own });
        frozen.close = reach.scaled(kappa).complement().inverse().scaled(kappa).store::<S>();
        frozen
    }
}

/// [`Frozen`], loaded.
pub(crate) struct Ladder<S: Simd> {
    pivot: [Complex<S::Half>; 4],
    reach: [Complex<S::Half>; 4],
    close: Complex<S::Half>,
}

impl<S: Simd> Ladder<S> {
    #[inline(always)]
    pub fn load(frozen: &Frozen) -> Self {
        let close = Complex::load::<S>(&frozen.close);
        let (mut pivot, mut reach) = ([close; 4], [close; 4]);
        for p in 0..4 {
            pivot[p] = Complex::load::<S>(&frozen.pivot[p]);
            reach[p] = Complex::load::<S>(&frozen.reach[p]);
        }
        Self { pivot, reach, close }
    }

    /// Newton correction for the voltages from the cells' errors.
    #[inline(always)]
    pub fn solve(&self, high: [bool; 4], miss: &[S; 4]) -> [S; 4] {
        let zero = Complex { re: S::Half::splat(0.0), im: S::Half::splat(0.0) };
        // Each cell's own correction, and what it does to its successors along the open ladder.
        let (mut own, mut open) = ([zero; 4], [zero; 4]);
        let mut signal = zero;
        for p in 0..4 {
            let (re, im) = miss[p].columns(&INTO_EIGEN).split();
            own[p] = Complex { re, im }.times(self.pivot[p]);
            open[p] = signal;
            signal = if high[p] {
                self.pivot[p].times(signal).minus(own[p])
            } else {
                self.pivot[p].complement().times_plus(signal, own[p])
            };
        }
        // Closing the loop adds the same input to all, as far as it reaches.
        let input = self.close.times(signal);
        let mut update = [S::splat(0.0); 4];
        for p in 0..4 {
            let signal = self.reach[p].times_plus(input, open[p]);
            let dv = self.pivot[p].complement().times_plus(signal, own[p]);
            update[p] = S::join(dv.re, dv.im).columns(&FROM_EIGEN);
        }
        update
    }
}
