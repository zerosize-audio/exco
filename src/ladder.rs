//! The linear system of one Newton pass.
//!
//! Four poles at four instants make 16 equations. In the eigenvectors of the Gauss matrix they fall
//! apart into two complex ladders of four poles, each closed by one scalar equation.

use crate::circuit::Pole;
use crate::field::{Each, Field, Mask, bits};
use crate::filter::all;
use crate::simd::{Nodes, Pair};
use crate::tableau::{B, LAMBDA_IM, LAMBDA_RE};

/// A complex number per eigenvalue.
#[derive(Clone, Copy)]
pub(crate) struct Complex<P> {
    pub re: P,
    pub im: P,
}

impl<P: Pair> Complex<P> {
    #[cfg_attr(optimised, inline(always))]
    pub fn splat(x: f64) -> Self {
        Self { re: P::splat(x), im: P::splat(0.0) }
    }

    #[cfg_attr(optimised, inline(always))]
    fn times(self, b: Self) -> Self {
        Self { re: self.im.neg_mul_add(b.im, self.re * b.re), im: self.im.mul_add(b.re, self.re * b.im) }
    }

    /// `self · b + c`
    #[cfg_attr(optimised, inline(always))]
    fn times_plus(self, b: Self, c: Self) -> Self {
        Self {
            re: self.im.neg_mul_add(b.im, self.re.mul_add(b.re, c.re)),
            im: self.im.mul_add(b.re, self.re.mul_add(b.im, c.im)),
        }
    }

    #[cfg_attr(optimised, inline(always))]
    fn plus(self, b: Self) -> Self {
        Self { re: self.re + b.re, im: self.im + b.im }
    }

    #[cfg_attr(optimised, inline(always))]
    fn minus(self, b: Self) -> Self {
        Self { re: self.re - b.re, im: self.im - b.im }
    }

    #[cfg_attr(optimised, inline(always))]
    fn inverse(self) -> Self {
        let size = self.re.mul_add(self.re, self.im * self.im).recip();
        Self { re: self.re * size, im: P::splat(0.0) - self.im * size }
    }

    #[cfg_attr(optimised, inline(always))]
    fn scaled(self, k: P) -> Self {
        Self { re: self.re * k, im: self.im * k }
    }

    #[cfg_attr(optimised, inline(always))]
    fn pick<F: Field<L, Pair = P>, const L: usize>(mask: Mask<F, L>, a: Self, b: Self) -> Self {
        Self { re: F::pick_pair(mask, a.re, b.re), im: F::pick_pair(mask, a.im, b.im) }
    }
}

/// What a pole passes on to the next one, for all voices of a field.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Kind {
    /// Its capacitor's voltage.
    Low,
    /// The rest of its input. A disconnected pole is one of these: with no current its capacitor
    /// stays at 0, and the rest of its input is all of it.
    High,
    /// Each voice its own: a bit is set for the rest of the input.
    Mixed(u32),
}

impl Kind {
    pub fn new<const L: usize>(poles: [Pole; L]) -> Self {
        match bits(poles.map(|p| p != Pole::Low)) {
            0 => Self::Low,
            high if high == all::<L>() => Self::High,
            high => Self::Mixed(high),
        }
    }

    /// The pole's output for its input and its capacitor's voltage.
    #[cfg_attr(optimised, inline(always))]
    pub fn output<F: Field<L>, const L: usize>(self, input: F, v: F) -> F {
        match self {
            Self::Low => v,
            Self::High => input - v,
            Self::Mixed(high) => F::pick(F::Each::mask(high), input - v, v),
        }
    }

    /// The same with one number for each voice.
    #[cfg_attr(optimised, inline(always))]
    pub fn pass<E: Each<L>, const L: usize>(self, input: E, v: E) -> E {
        match self {
            Self::Low => v,
            Self::High => input - v,
            Self::Mixed(high) => E::pick(E::mask(high), input - v, v),
        }
    }

    /// What errors of the input and of the voltage come to behind the pole.
    #[cfg_attr(optimised, inline(always))]
    pub fn spread<E: Each<L>, const L: usize>(self, input: E, v: E) -> E {
        match self {
            Self::Low => v,
            Self::High => input + v,
            Self::Mixed(high) => E::pick(E::mask(high), input + v, v),
        }
    }
}

/// How one voice's signals add up, as matrices: the same as going from pole to pole with [`Kind`], for
/// poles that share a vector.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(crate) struct Ways {
    /// How much of each voltage there is in front of each pole, by columns, and how much of the loop's
    /// input.
    pub across: [Nodes; 4],
    pub straight: Nodes,
    /// How much of each voltage comes out of the last pole, by columns. All rows are the same.
    pub out: [Nodes; 4],
}

impl Ways {
    pub fn new(poles: [Pole; 4]) -> Self {
        let mut ways = Self { across: [[0.0; 4]; 4], straight: [0.0; 4], out: [[0.0; 4]; 4] };
        let (mut here, mut straight) = ([0.0; 4], 1.0);
        for (p, pole) in poles.into_iter().enumerate() {
            for q in 0..4 {
                ways.across[q][p] = here[q];
            }
            ways.straight[p] = straight;
            if pole == Pole::Low {
                (here, straight) = ([0.0; 4], 0.0);
                here[p] = 1.0;
            } else {
                here[p] = -1.0;
            }
        }
        ways.out = here.map(|share| [share; 4]);
        ways
    }
}

/// Slopes of the saturators, averaged over a step: of each cell, times its pole's angle, and of the
/// resonance amplifier, times the loop gain.
#[derive(Clone, Copy)]
pub(crate) struct Slopes<E> {
    pub cell: [E; 4],
    pub loop_: E,
}

impl<E> Slopes<E> {
    /// Slopes from the values at the four instants. `direct` tells the voices whose input goes
    /// straight round the loop.
    #[cfg_attr(optimised, inline(always))]
    pub fn read<F: Field<L, Each = E>, const L: usize>(
        flow_scale: &[F; 4],
        per_headroom: F::Each,
        t: &[F; 4],
        loop_gain: F,
        loop_t: F,
        direct: Option<Mask<F, L>>,
    ) -> Self
    where
        E: Each<L>,
    {
        let one = F::splat(1.0);
        let mut cell = [E::splat(0.0); 4];
        for p in 0..4 {
            cell[p] = (flow_scale[p] * (one - t[p] * t[p])).dot(&B) * per_headroom;
        }
        let mut own = loop_gain * (one - loop_t * loop_t);
        if let Some(direct) = direct {
            // with a direct loop the feedback at each instant already answers itself
            own = F::pick(direct, own / (one - own), own);
        }
        Self { cell, loop_: own.dot(&B) }
    }

    /// Voices for which a matrix made for `other` still converges about as fast.
    #[cfg_attr(optimised, inline(always))]
    pub fn near<const L: usize>(&self, other: &Self) -> E::Mask
    where
        E: Each<L>,
    {
        let enough = E::splat(0.01);
        let mut gap = E::splat(0.0);
        for p in 0..4 {
            gap = gap.max((self.cell[p] - other.cell[p]).abs());
        }
        let loop_gap = (self.loop_ - other.loop_).abs();
        E::both(gap.below(enough), loop_gap.below(enough * (E::splat(1.0) + self.loop_.abs())))
    }
}

/// The linearised step in eigen-coordinates.
///
/// Freezing the slopes affects how fast the iteration converges, and not what it converges to. So
/// does keeping a matrix from an earlier step.
///
/// A complex number is stored as two real parts, then two imaginary parts, for each voice. `s` is a
/// cell's slope and `λ` an eigenvalue.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Frozen<const L: usize> {
    cell: [[f64; L]; 4],
    loop_: [f64; L],
    /// `1 / (1 + λs)`: what remains of a cell's own error.
    pivot: [[[f64; L]; 4]; 4],
    /// `λ / (1 + λs)`: the same for an error in its current.
    turned: [[[f64; L]; 4]; 4],
    /// What a pole passes on of its input.
    through: [[[f64; L]; 4]; 4],
    /// What reaches the output of each pole of the loop's input.
    reach: [[[f64; L]; 4]; 4],
    /// Loop input per output of the open ladder, with the loop closed.
    close: [[f64; L]; 4],
}

impl<const L: usize> Default for Frozen<L> {
    fn default() -> Self {
        // slopes that no step comes near
        const NONE: f64 = 1e9;
        let zero = [[0.0; L]; 4];
        Self {
            cell: [[NONE; L]; 4],
            loop_: [NONE; L],
            pivot: [zero; 4],
            turned: [zero; 4],
            through: [zero; 4],
            reach: [zero; 4],
            close: zero,
        }
    }
}

/// The errors of the 16 equations, in eigen-coordinates.
pub(crate) enum Miss<P> {
    /// Of each voltage.
    Voltage([Complex<P>; 4]),
    /// Of each cell's current: the method's matrix is still to be applied.
    Current([Complex<P>; 4]),
}

impl<const L: usize> Frozen<L> {
    /// The slopes it is made for.
    #[cfg_attr(optimised, inline(always))]
    pub fn slopes<F: Field<L>>(&self) -> Slopes<F::Each> {
        let mut cell = [F::Each::splat(0.0); 4];
        for p in 0..4 {
            cell[p] = F::Each::load(&self.cell[p]);
        }
        Slopes { cell, loop_: F::Each::load(&self.loop_) }
    }

    /// Makes the matrix for `slopes`.
    ///
    /// Runs through the ladder once to see how the loop's input reaches each pole, then closes it. Of
    /// a change of its input, a cell with slope `s` passes `λ s / (1 + λ s)` on as a low-pass and
    /// `1 / (1 + λ s)`, its pivot, as a high-pass. With `R` the product of all four, the loop's input
    /// answers its output by `κ / (1 − κ R)`.
    ///
    /// `κ` is the loop's slope. If the loop is direct, [`Slopes::read`] has averaged `κ / (1 − κ)`
    /// in its place, the slope with the instant feedback already in it, and `x / (1 + x)` turns
    /// that back into `κ`.
    #[cfg_attr(optimised, inline(always))]
    pub fn renew<F: Field<L>>(
        &mut self,
        kinds: [Kind; 4],
        direct: Option<Mask<F, L>>,
        slopes: Slopes<F::Each>,
    ) {
        let one = F::Each::splat(1.0);
        let lambda = Complex { re: F::Pair::new(LAMBDA_RE), im: F::Pair::new(LAMBDA_IM) };
        let mut reach = Complex::splat(1.0);
        for p in 0..4 {
            let slope = F::both(slopes.cell[p]);
            let pivot = Complex { re: lambda.re.mul_add(slope, F::Pair::splat(1.0)), im: lambda.im * slope }
                .inverse();
            let turned = lambda.times(pivot);
            let low = turned.scaled(slope);
            let through = match kinds[p] {
                Kind::Low => low,
                Kind::High => pivot,
                Kind::Mixed(high) => Complex::pick::<F, L>(F::Each::mask(high), pivot, low),
            };
            reach = if p == 0 { through } else { reach.times(through) };
            self.cell[p] = slopes.cell[p].store();
            self.pivot[p] = F::store_complex(pivot);
            self.turned[p] = F::store_complex(turned);
            self.through[p] = F::store_complex(through);
            self.reach[p] = F::store_complex(reach);
        }
        let own = slopes.loop_;
        let kappa = F::both(match direct {
            Some(direct) => F::Each::pick(direct, own / (one + own), own),
            None => own,
        });
        let close = Complex::splat(1.0).minus(reach.scaled(kappa)).inverse().scaled(kappa);
        self.loop_ = own.store();
        self.close = F::store_complex(close);
    }

    /// Newton correction for the voltages.
    #[cfg_attr(optimised, inline(always))]
    pub fn solve<F: Field<L>>(&self, kinds: [Kind; 4], miss: &Miss<F::Pair>) -> [F; 4] {
        let (miss, weight) = match miss {
            Miss::Voltage(miss) => (miss, &self.pivot),
            Miss::Current(miss) => (miss, &self.turned),
        };
        // What the errors do along the open ladder: at the output of each pole.
        let zero = Complex::splat(0.0);
        let mut open = [zero; 4];
        for p in 0..4 {
            let own = miss[p].times(F::load_complex(&weight[p]));
            // the first pole's input comes with the loop, below
            let passed = if p == 0 { zero } else { open[p - 1].times(F::load_complex(&self.through[p])) };
            open[p] = match kinds[p] {
                Kind::Low if p == 0 => own,
                Kind::Low => passed.plus(own),
                Kind::High => passed.minus(own),
                Kind::Mixed(mask) => {
                    Complex::pick::<F, L>(F::Each::mask(mask), passed.minus(own), passed.plus(own))
                }
            };
        }
        // Closing the loop adds the same input to all, as far as it reaches. A low-pass puts out its
        // capacitor's voltage, a high-pass what that leaves of its input.
        let input = open[3].times(F::load_complex(&self.close));
        let mut signal = input;
        let mut update = [F::splat(0.0); 4];
        for p in 0..4 {
            let output = input.times_plus(F::load_complex(&self.reach[p]), open[p]);
            let dv = match kinds[p] {
                Kind::Low => output,
                Kind::High => signal.minus(output),
                Kind::Mixed(mask) => Complex::pick::<F, L>(F::Each::mask(mask), signal.minus(output), output),
            };
            update[p] = F::from_eigen(dv);
            signal = output;
        }
        update
    }
}
