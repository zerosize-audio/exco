//! `tanh`, the only transcendental function of the circuit.
//!
//! The functions here work on one vector from start to end. A field of four vectors goes through them
//! one after the other: all at once, their intermediate results would not fit into the registers.

use crate::simd::{Job, Simd, run};

/// Angles up to which [`by_quotient`] does. That covers nearly everything a filter does.
pub(crate) const REACH: f64 = 2.5;

/// `tanh` of one number. A cell at rest must see exactly what its offset is taken to be, so that
/// silence stays silent: offsets go through the same approximation as signals.
pub(crate) fn of_offset(x: f64) -> f64 {
    struct Offset(f64);
    impl Job for Offset {
        type Output = f64;
        #[cfg_attr(optimised, inline(always))]
        fn run<S: Simd>(self) -> f64 {
            crate::simd::tanh(S::splat(self.0)).to_array()[0]
        }
    }
    run(Offset(x))
}

/// The best quotient `x P(x²) / Q(x²)` with two cubics, up to [`REACH`], where it is within 5e-11 of
/// `tanh`. It takes a third of the time of the exponential.
#[cfg_attr(optimised, inline(always))]
pub(crate) fn by_quotient<S: Simd>(x: S) -> S {
    const P: [f64; 4] = [
        0.999_999_999_960_536_7,
        0.127_467_585_282_125_4,
        2.716_237_038_208_381e-3,
        6.678_188_100_829_844e-6,
    ];
    const Q: [f64; 4] =
        [1.0, 0.460_800_917_723_050_06, 2.298_321_292_219_700_3e-2, 1.958_758_601_251_019_3e-4];
    let c = S::splat;
    let s = x * x;
    let s2 = s * s;
    let top = c(P[3]).mul_add(s, c(P[2])).mul_add(s2, c(P[1]).mul_add(s, c(P[0])));
    let bottom = c(Q[3]).mul_add(s, c(Q[2])).mul_add(s2, c(Q[1]).mul_add(s, c(Q[0])));
    x * top / bottom
}

/// `tanh` over the whole range, to a few units in the last place.
#[cfg_attr(optimised, inline(always))]
pub(crate) fn by_exponential<S: Simd>(x: S) -> S {
    /// `(2^f − 1) / f` on `|f| ≤ 1/2`: Taylor coefficients `ln2^{k+1} / (k+1)!`.
    const Q: [f64; 13] = {
        let mut q = [0.0; 13];
        let mut term = 1.0;
        let mut k = 0;
        while k < 13 {
            term *= std::f64::consts::LN_2 / (k + 1) as f64;
            q[k] = term;
            k += 1;
        }
        q
    };
    /// Adding it rounds to an integer, which then sits in the low mantissa bits.
    const ROUND: f64 = 6_755_399_441_055_744.0;
    let c = S::splat;
    let y = x.max(c(-20.0)).min(c(20.0)) * c(2.0 * std::f64::consts::LOG2_E);
    let shifted = y + c(ROUND);
    let f = y - (shifted - c(ROUND));
    // Estrin's scheme: half the depth of Horner's
    let f2 = f * f;
    let f4 = f2 * f2;
    let low = f.mul_add(c(Q[3]), c(Q[2])).mul_add(f2, f.mul_add(c(Q[1]), c(Q[0])));
    let mid = f.mul_add(c(Q[7]), c(Q[6])).mul_add(f2, f.mul_add(c(Q[5]), c(Q[4])));
    let high = c(Q[12]).mul_add(f4, f.mul_add(c(Q[11]), c(Q[10])).mul_add(f2, f.mul_add(c(Q[9]), c(Q[8]))));
    let series = high.mul_add(f4, mid).mul_add(f4, low);
    let power = shifted.lanes_exp2_of_rounded();
    // e^{2x} − 1 without cancellation near zero
    let em1 = (power * f).mul_add(series, power - c(1.0));
    em1 / (em1 + c(2.0))
}

/// `tanh(x + dx) − tanh(x)` from `t = tanh(x)`: every derivative of `tanh` is a polynomial in `t`.
/// The error is below `0.2 · dx⁴`.
#[cfg_attr(optimised, inline(always))]
pub(crate) fn change<S: Simd>(t: S, dx: S) -> S {
    let one = S::splat(1.0);
    let tt = t * t;
    let series = (tt - S::splat(1.0 / 3.0)).mul_add(dx, S::splat(0.0) - t).mul_add(dx, one);
    (one - tt) * dx * series
}
