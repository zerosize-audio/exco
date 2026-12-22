//! Power series of saturators over a step, each with a bound on its error.
//!
//! Time runs from −1 at the start of a step to 1 at its end. Of a signal that has a power series, the
//! `tanh` has one too, and its terms follow one by one from `t' = (1 − t²) u'`. What the series leaves
//! out is a sum over products of terms that are at hand. `IsTanh.close` in `proofs/StepBound.lean`
//! proves that the bound holds.

use crate::simd::{Simd, tanh};

/// Terms that a series keeps: up to the 6th power. An eighth would save hardly a step.
pub(crate) const TERMS: usize = 7;

/// How far the crate's `tanh` is from the real one at most, as a part of its value. Measured: 4e-11.
pub(crate) const TANH_ERROR: f64 = 1e-10;

/// `Σ c[i] zⁱ`, and what it may be wrong by anywhere in the step.
#[derive(Clone, Copy)]
pub(crate) struct Series<T> {
    pub c: [T; TERMS],
    pub r: T,
}

/// Something that moves in a straight line: its value in the middle of the step, and half its change.
#[derive(Clone, Copy)]
pub(crate) struct Line<T> {
    pub mid: T,
    pub half: T,
}

impl<S: Simd> Series<S> {
    /// A polynomial that is exact.
    #[cfg_attr(optimised, inline(always))]
    pub fn of(terms: &[S]) -> Self {
        let mut new = Self { c: [S::splat(0.0); TERMS], r: S::splat(0.0) };
        for (new, term) in new.c.iter_mut().zip(terms) {
            *new = *term;
        }
        new
    }

    #[cfg_attr(optimised, inline(always))]
    pub fn scaled(mut self, scale: S) -> Self {
        for i in 0..TERMS {
            self.c[i] = self.c[i] * scale;
        }
        self.r = self.r * scale.abs();
        self
    }

    /// `(share · self + other) · scale`, where `other` is exact.
    #[cfg_attr(optimised, inline(always))]
    pub fn mixed(&self, share: S, other: &[S; 5], scale: S) -> Self {
        let mut c = self.c;
        for i in 0..TERMS {
            c[i] = c[i] * share;
            if i < other.len() {
                c[i] = c[i] + other[i];
            }
            c[i] = c[i] * scale;
        }
        Self { c, r: self.r * (share * scale).abs() }
    }
}

/// The series of `t = tanh u` as it grows: `q` is that of `1 − t²`, and `rate` that of `u'`.
///
/// Each term waits for the one before. Its sums therefore start with the oldest terms and take in the
/// newest one last.
struct Growing<S> {
    t: [S; TERMS],
    q: [S; TERMS],
    rate: [S; TERMS],
}

impl<S: Simd> Growing<S> {
    #[cfg_attr(optimised, inline(always))]
    fn from(first: S) -> Self {
        let zero = S::splat(0.0);
        let mut new = Self { t: [zero; TERMS], q: [zero; TERMS], rate: [zero; TERMS] };
        new.t[0] = first;
        new.q[0] = S::splat(1.0) - first * first;
        new
    }

    /// Term `I` of `t` from the terms before: term `I − 1` of `(1 − t²) u'`, over `I`. What the newest
    /// term of `u'` adds is left out if it is not `KNOWN`.
    #[cfg_attr(optimised, inline(always))]
    fn next<const I: usize, const KNOWN: bool>(&self) -> S {
        let share = S::splat(1.0 / I as f64);
        if I == 1 {
            return if KNOWN { self.rate[0] * self.q[0] } else { S::splat(0.0) };
        }
        if I == 2 && !KNOWN {
            return self.rate[0] * share * self.q[1];
        }
        let mut old = if KNOWN { self.q[0] * self.rate[I - 1] } else { self.q[1] * self.rate[I - 2] };
        for j in (1..I - if KNOWN { 1 } else { 2 }).rev() {
            old = Simd::mul_add(self.rate[j], self.q[I - 1 - j], old);
        }
        Simd::mul_add(self.rate[0] * share, self.q[I - 1], old * share)
    }

    /// Notes term `I` of `t`, and that of `q`.
    #[cfg_attr(optimised, inline(always))]
    fn grow<const I: usize>(&mut self, t: S) {
        self.t[I] = t;
        if I == TERMS - 1 {
            return; // the last one of `q` is never used
        }
        // every product but the middle one is there twice
        let twice = self.t[0] + self.t[0];
        if I == 1 {
            self.q[1] = S::splat(0.0) - twice * t;
            return;
        }
        let middle = self.t[I / 2] * self.t[I - I / 2];
        let mut old = if I.is_multiple_of(2) { middle } else { middle + middle };
        for j in 1..(I - 1) / 2 {
            old = Simd::mul_add(self.t[j] + self.t[j], self.t[I - j], old);
        }
        if I.is_multiple_of(2) && I > 2 {
            let j = I / 2 - 1;
            old = Simd::mul_add(self.t[j] + self.t[j], self.t[I - j], old);
        }
        self.q[I] = S::splat(0.0) - Simd::mul_add(twice, t, old);
    }

    /// How far `t` strays from `tanh u`: `strays` in the proofs.
    #[cfg_attr(optimised, inline(always))]
    fn strays(&self) -> S {
        let (last, zero, one) = (TERMS - 1, S::splat(0.0), S::splat(1.0));
        let (sizes, rates) = (sums_from::<S, TERMS>(&self.t), sums_from::<S, { TERMS - 1 }>(&self.rate));
        let mut over = self.t[0].abs() * sizes[last];
        for i in 1..TERMS {
            over = Simd::mul_add(self.t[i].abs(), sizes[last - i], over);
        }
        let mut rest = self.q[1].abs() * rates[last - 1];
        for i in 2..last {
            rest = Simd::mul_add(self.q[i].abs(), rates[last - i], rest);
        }
        let cut = Simd::mul_add(rates[0], over, rest) * S::splat(1.0 / TERMS as f64);
        let own = self.t[0].abs() * S::splat(TANH_ERROR);
        // Errors grow by up to `exp(8x)` with this `x`, which is below `(1 + x + x²)⁸` for `x ≤ 1`. Any
        // more is out of the question.
        let x = (one + sizes[0]) * rates[0] * S::splat(0.125);
        let growth = Simd::mul_add(x, x, one + x);
        let growth = growth * growth;
        let growth = growth * growth;
        let growth = growth * growth;
        let excess = Simd::max(x - one, zero) * S::splat(1e30);
        Simd::mul_add(own + cut, growth, excess)
    }
}

/// `Σ_{j ≥ i} |x[j]|` for every `i`, over the first `N` terms.
#[cfg_attr(optimised, inline(always))]
fn sums_from<S: Simd, const N: usize>(x: &[S; TERMS]) -> [S; N] {
    let mut sums = [x[N - 1].abs(); N];
    for i in (0..N - 1).rev() {
        sums[i] = sums[i + 1] + x[i].abs();
    }
    sums
}

/// Calls `$step` with each term but the first.
macro_rules! each_term {
    ($step:ident) => {
        $step!(1);
        $step!(2);
        $step!(3);
        $step!(4);
        $step!(5);
        $step!(6);
    };
}

/// `tanh u`
#[cfg_attr(optimised, inline(always))]
pub(crate) fn saturated<S: Simd>(u: &Series<S>) -> Series<S> {
    let mut g = Growing::from(tanh(u.c[0]));
    for j in 1..TERMS {
        g.rate[j - 1] = u.c[j] * S::splat(j as f64);
    }
    macro_rules! step {
        ($i:literal) => {
            g.grow::<$i>(g.next::<$i, true>());
        };
    }
    each_term!(step);
    Series { c: g.t, r: g.strays() + u.r }
}

/// `tanh y` where `y + k tanh y = x`, with a `k` that is never negative.
#[cfg_attr(optimised, inline(always))]
pub(crate) fn looped<S: Simd>(x: &Series<S>, Line { mid, half }: Line<S>) -> Series<S> {
    let y0 = root(x.c[0], mid);
    let mut g = Growing::from(tanh(y0));
    let miss = (Simd::mul_add(mid, g.t[0], y0) - x.c[0]).abs();
    // both sides have the next term of `y` in them
    let share = S::splat(1.0) / Simd::mul_add(mid, g.q[0], S::splat(1.0));
    macro_rules! step {
        ($i:literal) => {
            let known = g.next::<$i, false>();
            let y = (x.c[$i] - half * g.t[$i - 1] - mid * known) * share;
            g.rate[$i - 1] = y * S::splat(f64::from($i));
            g.grow::<$i>(Simd::mul_add(g.q[0], y, known));
        };
    }
    each_term!(step);
    let own = g.strays();
    let most = mid.abs() + half.abs();
    Series { c: g.t, r: own + (miss + (half * g.t[TERMS - 1]).abs() + most * own + x.r) }
}

/// Solves `y + k tanh y = x` for `k ≥ 0`, or nearly: by Newton's method from below, which does not
/// overshoot (`loop_newton_climbs` in `proofs/ExcoProofs.lean`).
#[cfg_attr(optimised, inline(always))]
fn root<S: Simd>(x: S, k: S) -> S {
    let (zero, one) = (S::splat(0.0), S::splat(1.0));
    let size = x.abs();
    let least = Simd::max(size / (one + k), size - k);
    let mut y = least;
    for _ in 0..12 {
        let t = tanh(y);
        let next = Simd::max(y + (size - y - k * t) / Simd::mul_add(k, one - t * t, one), least);
        let step = next - y;
        y = next;
        // convergence is quadratic: the next step would be a millionth of a millionth
        if step.largest() < 3e-6 {
            break;
        }
    }
    S::pick_lanes(x.lanes_below(zero), zero - y, y)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::simd::portable::Portable;

    fn at(c: &[Portable; TERMS], z: f64) -> f64 {
        c.iter().rev().fold(0.0, |sum, c| sum * z + c.to_array()[0])
    }

    fn series(c: &[f64]) -> Series<Portable> {
        let term = |i: usize| Portable::splat(c.get(i).copied().unwrap_or(0.0));
        Series { c: std::array::from_fn(term), r: Portable::splat(0.0) }
    }

    /// The bound holds, and is not much larger than it has to be.
    #[test]
    fn a_saturator_strays_no_further_than_it_says() {
        for (u, slack) in [
            (&[0.3, 0.2, -0.05, 0.01][..], 40.0),
            (&[-1.5, 0.35, 0.1], 40.0),
            (&[0.0, 0.5, 0.0, -0.1], 60.0),
            (&[2.2, -0.1, 0.02, 0.0, 0.01], 40.0),
            (&[0.7, 1e-3, 1e-4], 40.0),
        ] {
            let u = series(u);
            let t = saturated(&u);
            let bound = t.r.to_array()[0];
            let worst = (-50..=50)
                .map(|i| f64::from(i) / 50.0)
                .map(|z| (at(&t.c, z) - at(&u.c, z).tanh()).abs())
                .fold(0.0, f64::max);
            assert!(worst <= bound, "{worst:e} {bound:e}");
            assert!(bound < slack * worst.max(1e-11), "{worst:e} {bound:e}");
        }
        // hopeless ones say so
        assert!(saturated(&series(&[0.1, 5.0])).r.to_array()[0] > 1e6);
        assert!(saturated(&series(&[20.0, 5.0])).r.to_array()[0] > 1e6);
        assert!(!(saturated(&series(&[0.1, f64::NAN])).r.to_array()[0] < 1e6));
    }

    #[test]
    fn a_loop_strays_no_further_than_it_says() {
        for (x, mid, half) in
            [(&[0.3, 0.2, -0.05][..], 3.0, 0.1), (&[-4.0, 0.7, 0.1], 5.0, 0.0), (&[0.0, 0.4], 1.0, -0.3)]
        {
            let x = series(x);
            let exact = |z: f64| {
                let (k, x) = (mid + half * z, at(&x.c, z));
                let (mut low, mut high) = (-x.abs(), x.abs());
                for _ in 0..80 {
                    let y = f64::midpoint(low, high);
                    if y + k * y.tanh() < x { low = y } else { high = y }
                }
                low
            };
            let t = looped(&x, Line { mid: Portable::splat(mid), half: Portable::splat(half) });
            let bound = t.r.to_array()[0];
            let worst = (-50..=50)
                .map(|i| f64::from(i) / 50.0)
                .map(|z| (at(&t.c, z) - exact(z).tanh()).abs())
                .fold(0.0, f64::max);
            assert!(worst <= bound && bound < 200.0 * worst.max(1e-11), "{worst:e} {bound:e}");
        }
    }

    /// What the proofs take from the crate's `tanh`.
    #[test]
    fn tanh_is_as_good_as_the_bound_takes_it_for() {
        for i in 1..40_000 {
            let x = f64::from(i) * 5e-4;
            let t = tanh(Portable::splat(x)).to_array()[0];
            assert!((t - x.tanh()).abs() < 0.5 * TANH_ERROR * t, "{x}");
        }
    }
}
