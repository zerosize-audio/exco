//! What follows the filter, still in continuous time.

use crate::simd::{Simd, tanh};

/// A memoryless circuit behind the filter, such as a saturating VCA or a wave shaper.
///
/// It sees the continuous output at the solver's nodes, so whatever harmonics it adds go through
/// the same anti-aliasing projection as the filter's own. It needs no oversampling and no
/// antiderivatives.
///
/// Stages chain as tuples: `(vca, folder)`. The empty stage is `()`.
///
/// ```
/// use exco::{Stage, simd::Simd};
///
/// /// A soft wave folder: `y − y³`.
/// struct Fold;
/// impl Stage for Fold {
///     #[inline(always)]
///     fn apply<S: Simd>(&self, _time: S, y: S) -> S {
///         y - y * y * y
///     }
/// }
/// ```
pub trait Stage {
    /// The stage's output for the filter's output `y` at `time`, which runs from 0 to 1 across
    /// the tick, or across the whole block in [`Voice::process`](crate::Voice::process).
    ///
    /// Four instants are computed at once. Mark it `#[inline(always)]`, or the arithmetic turns
    /// into function calls.
    fn apply<S: Simd>(&self, time: S, y: S) -> S;
}

impl Stage for () {
    #[inline(always)]
    fn apply<S: Simd>(&self, _time: S, y: S) -> S {
        y
    }
}

impl<T: Stage> Stage for &T {
    #[inline(always)]
    fn apply<S: Simd>(&self, time: S, y: S) -> S {
        (**self).apply(time, y)
    }
}

impl<A: Stage, B: Stage> Stage for (A, B) {
    #[inline(always)]
    fn apply<S: Simd>(&self, time: S, y: S) -> S {
        self.1.apply(time, self.0.apply(time, y))
    }
}

/// `stage`, for one of several equal parts of a block.
pub(crate) struct Part<'a, T> {
    pub stage: &'a T,
    pub begin: f64,
    pub length: f64,
}

impl<T: Stage> Stage for Part<'_, T> {
    #[inline(always)]
    fn apply<S: Simd>(&self, time: S, y: S) -> S {
        self.stage.apply(time.mul_add(S::splat(self.length), S::splat(self.begin)), y)
    }
}

/// A saturating voltage-controlled amplifier: a transistor pair whose current the gain scales,
/// then an output that runs out of voltage. The gain moves in straight lines.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Vca {
    per_input: f64,
    input_over_output: f64,
    output_ceiling: f64,
    offset: f64,
    tanh_offset: f64,
    from: f64,
    to: f64,
}

impl Vca {
    /// A closed amplifier. `input_ceiling` is the range of its transistor pair, `output_ceiling`
    /// that of its output, and `offset` the pair's mismatch in units of its range. Either
    /// range may be [`f64::INFINITY`].
    #[must_use]
    pub fn new(input_ceiling: f64, output_ceiling: f64, offset: f64) -> Self {
        // a range that no signal gets near stands in for an infinite one
        let (input_ceiling, output_ceiling) = (input_ceiling.min(1e6), output_ceiling.min(1e6));
        Self {
            per_input: 1.0 / input_ceiling,
            input_over_output: input_ceiling / output_ceiling,
            output_ceiling,
            offset,
            tanh_offset: offset.tanh(),
            from: 0.0,
            to: 0.0,
        }
    }

    /// Moves the gain in a straight line to `gain` over the coming block. Call it once per block.
    #[inline]
    pub fn ramp_to(&mut self, gain: f64) {
        self.from = self.to;
        self.to = gain;
    }

    /// Jumps to `gain`: the coming ramp starts there.
    #[inline]
    pub fn jump_to(&mut self, gain: f64) {
        self.from = gain;
        self.to = gain;
    }

    /// The gain at the end of the block.
    #[must_use]
    pub fn gain(&self) -> f64 {
        self.to
    }
}

impl Stage for Vca {
    #[inline(always)]
    fn apply<S: Simd>(&self, time: S, y: S) -> S {
        let pair =
            tanh(y.mul_add(S::splat(self.per_input), S::splat(self.offset))) - S::splat(self.tanh_offset);
        let gain = time.mul_add(S::splat(self.to - self.from), S::splat(self.from));
        tanh(pair * gain * S::splat(self.input_over_output)) * S::splat(self.output_ceiling)
    }
}
