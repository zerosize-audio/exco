//! One solver for one voice or for four.
//!
//! The solver looks at every quantity at four instants. A [`Field`] is one quantity at those
//! instants, for `L` voices:
//!
//! - for one voice, the four instants fill one vector;
//! - for four voices ([`Abreast`]), each instant has a vector of its own, with a voice in every lane.
//!
//! Both do the same arithmetic on each number. Four voices need less of it per voice: products with
//! the method's matrices no longer shuffle lanes, and complex numbers no longer fill half a vector.

// The operations are written out, not mapped with closures: a closure that is not inlined would lose
// the caller's target features, and every intrinsic in it would become a function call.

use std::ops::{Add, Div, Mul, Sub};

use crate::ladder::Complex;
use crate::simd::{Nodes, Pair, Simd};
use crate::tableau::{FROM_EIGEN, INTO_EIGEN};
use crate::tanh::{REACH, by_exponential, by_quotient, change};

/// Arithmetic on every number at once.
pub(crate) trait Field<const L: usize>:
    Copy + Add<Output = Self> + Sub<Output = Self> + Mul<Output = Self> + Div<Output = Self>
{
    /// One number for each voice.
    type Each: Each<L>;
    /// Two numbers for each voice, one per eigenvalue.
    type Pair: Pair;
    /// One voice's four instants.
    type Voice: Simd;

    fn splat(x: f64) -> Self;
    /// The same four numbers for every voice.
    fn nodes(x: &Nodes) -> Self;
    /// Each voice's number at all four instants.
    fn each(x: Self::Each) -> Self;
    fn load(x: &[[f64; L]; 4]) -> Self;
    /// Four numbers for each voice, the first of all voices together, and so on.
    fn four_each(x: &[[f64; 4]; L]) -> [Self::Each; 4];
    fn store(self) -> [[f64; L]; 4];
    /// A vector for each voice.
    fn apart(self) -> [Self::Voice; L];

    /// `self · b + c`
    fn mul_add(self, b: Self, c: Self) -> Self;
    fn max(self, b: Self) -> Self;
    fn abs(self) -> Self;
    /// `self`, which is not negative, with the sign of `b`.
    fn signed_like(self, b: Self) -> Self;
    /// `tanh`, to within 5e-11.
    fn tanh(self) -> Self;
    /// `tanh(x + dx) − tanh(x)` from `self = tanh(x)`, for a small `dx`.
    fn tanh_change(self, dx: Self) -> Self;
    /// Voices from `a` where the mask is set, others from `b`.
    fn pick(mask: Mask<Self, L>, a: Self, b: Self) -> Self;

    /// Largest magnitude of all.
    fn peak(self) -> f64;
    /// Sum of squares over the instants.
    fn power(self) -> Self::Each;
    /// The way from the first instant to the last, by the two between them.
    #[cfg_attr(optimised, inline(always))]
    fn way(self) -> Self::Each {
        self.dot(&[-1.0, 1.0, 0.0, 0.0]).abs()
            + self.dot(&[0.0, -1.0, 1.0, 0.0]).abs()
            + self.dot(&[0.0, 0.0, -1.0, 1.0]).abs()
    }
    /// `Σ self · weights` over the instants.
    fn dot(self, weights: &Nodes) -> Self::Each;
    /// `matrix · self`, the matrix given by columns.
    fn columns(self, matrix: &[Nodes; 4]) -> Self;
    /// To the coordinates in which the Gauss matrix is diagonal, and back.
    fn into_eigen(self) -> Complex<Self::Pair>;
    fn from_eigen(x: Complex<Self::Pair>) -> Self;

    /// Each voice's number for both eigenvalues.
    fn both(x: Self::Each) -> Self::Pair;
    fn pick_pair(mask: Mask<Self, L>, a: Self::Pair, b: Self::Pair) -> Self::Pair;
    fn load_complex(x: &[[f64; L]; 4]) -> Complex<Self::Pair>;
    fn store_complex(x: Complex<Self::Pair>) -> [[f64; L]; 4];
}

/// A yes or no for each voice of a field.
pub(crate) type Mask<F, const L: usize> = <<F as Field<L>>::Each as Each<L>>::Mask;

/// One number for each voice.
pub(crate) trait Each<const L: usize>:
    Copy + Add<Output = Self> + Sub<Output = Self> + Mul<Output = Self> + Div<Output = Self>
{
    type Mask: Copy;
    fn splat(x: f64) -> Self;
    fn load(x: &[f64; L]) -> Self;
    fn store(self) -> [f64; L];
    fn min(self, b: Self) -> Self;
    fn max(self, b: Self) -> Self;
    fn abs(self) -> Self;
    /// `self < b`; `false` for a NaN.
    fn below(self, b: Self) -> Self::Mask;
    fn pick(mask: Self::Mask, a: Self, b: Self) -> Self;
    fn both(a: Self::Mask, b: Self::Mask) -> Self::Mask;
    /// The mask with a bit for each voice, and back.
    fn mask(bits: u32) -> Self::Mask;
    fn bits(mask: Self::Mask) -> u32;
}

impl Each<1> for f64 {
    type Mask = bool;
    #[cfg_attr(optimised, inline(always))]
    fn splat(x: f64) -> Self {
        x
    }
    #[cfg_attr(optimised, inline(always))]
    fn load(x: &[f64; 1]) -> Self {
        x[0]
    }
    #[cfg_attr(optimised, inline(always))]
    fn store(self) -> [f64; 1] {
        [self]
    }
    #[cfg_attr(optimised, inline(always))]
    fn min(self, b: Self) -> Self {
        if self < b { self } else { b }
    }
    #[cfg_attr(optimised, inline(always))]
    fn max(self, b: Self) -> Self {
        if self > b { self } else { b }
    }
    #[cfg_attr(optimised, inline(always))]
    fn abs(self) -> Self {
        f64::abs(self)
    }
    #[cfg_attr(optimised, inline(always))]
    fn below(self, b: Self) -> bool {
        self < b
    }
    #[cfg_attr(optimised, inline(always))]
    fn pick(mask: bool, a: Self, b: Self) -> Self {
        if mask { a } else { b }
    }
    #[cfg_attr(optimised, inline(always))]
    fn both(a: bool, b: bool) -> bool {
        a && b
    }
    #[cfg_attr(optimised, inline(always))]
    fn mask(bits: u32) -> bool {
        bits & 1 != 0
    }
    #[cfg_attr(optimised, inline(always))]
    fn bits(mask: bool) -> u32 {
        u32::from(mask)
    }
}

/// A voice in every lane. Masks are lanes with all bits set or none.
impl<S: Simd> Each<4> for S {
    type Mask = S;
    #[cfg_attr(optimised, inline(always))]
    fn splat(x: f64) -> Self {
        <S as Simd>::splat(x)
    }
    #[cfg_attr(optimised, inline(always))]
    fn load(x: &[f64; 4]) -> Self {
        S::new(*x)
    }
    #[cfg_attr(optimised, inline(always))]
    fn store(self) -> [f64; 4] {
        self.to_array()
    }
    #[cfg_attr(optimised, inline(always))]
    fn min(self, b: Self) -> Self {
        Simd::min(self, b)
    }
    #[cfg_attr(optimised, inline(always))]
    fn max(self, b: Self) -> Self {
        Simd::max(self, b)
    }
    #[cfg_attr(optimised, inline(always))]
    fn abs(self) -> Self {
        Simd::abs(self)
    }
    #[cfg_attr(optimised, inline(always))]
    fn below(self, b: Self) -> S {
        self.lanes_below(b)
    }
    #[cfg_attr(optimised, inline(always))]
    fn pick(mask: S, a: Self, b: Self) -> Self {
        S::pick_lanes(mask, a, b)
    }
    #[cfg_attr(optimised, inline(always))]
    fn both(a: S, b: S) -> S {
        a.and(b)
    }
    #[cfg_attr(optimised, inline(always))]
    fn mask(bits: u32) -> S {
        S::new(MASKS[(bits & 15) as usize])
    }
    #[cfg_attr(optimised, inline(always))]
    fn bits(mask: S) -> u32 {
        mask.set_lanes()
    }
}

/// The lanes of every set of four voices: all bits set, or none.
const MASKS: [Nodes; 16] = {
    let mut masks = [[0.0; 4]; 16];
    let mut set = 0;
    while set < 16 {
        let mut lane = 0;
        while lane < 4 {
            if set >> lane & 1 != 0 {
                masks[set][lane] = f64::from_bits(u64::MAX);
            }
            lane += 1;
        }
        set += 1;
    }
    masks
};

/// A bit for each voice, voice 0's the lowest.
pub(crate) fn bits<const L: usize>(x: [bool; L]) -> u32 {
    x.iter().rev().fold(0, |bits, set| bits << 1 | u32::from(*set))
}

/// One voice: the instants are the lanes.
impl<S: Simd> Field<1> for S {
    type Each = f64;
    type Pair = S::Half;
    type Voice = S;

    #[cfg_attr(optimised, inline(always))]
    fn splat(x: f64) -> Self {
        <S as Simd>::splat(x)
    }
    #[cfg_attr(optimised, inline(always))]
    fn nodes(x: &Nodes) -> Self {
        S::new(*x)
    }
    #[cfg_attr(optimised, inline(always))]
    fn each(x: f64) -> Self {
        <S as Simd>::splat(x)
    }
    #[cfg_attr(optimised, inline(always))]
    fn load(x: &[[f64; 1]; 4]) -> Self {
        S::new([x[0][0], x[1][0], x[2][0], x[3][0]])
    }
    #[cfg_attr(optimised, inline(always))]
    fn four_each(x: &[[f64; 4]; 1]) -> [f64; 4] {
        x[0]
    }
    #[cfg_attr(optimised, inline(always))]
    fn store(self) -> [[f64; 1]; 4] {
        let x = self.to_array();
        [[x[0]], [x[1]], [x[2]], [x[3]]]
    }
    #[cfg_attr(optimised, inline(always))]
    fn apart(self) -> [S; 1] {
        [self]
    }
    #[cfg_attr(optimised, inline(always))]
    fn mul_add(self, b: Self, c: Self) -> Self {
        Simd::mul_add(self, b, c)
    }
    #[cfg_attr(optimised, inline(always))]
    fn max(self, b: Self) -> Self {
        Simd::max(self, b)
    }
    #[cfg_attr(optimised, inline(always))]
    fn abs(self) -> Self {
        Simd::abs(self)
    }
    #[cfg_attr(optimised, inline(always))]
    fn signed_like(self, b: Self) -> Self {
        let zero = <S as Simd>::splat(0.0);
        S::pick_lanes(b.lanes_below(zero), zero - self, self)
    }
    #[cfg_attr(optimised, inline(always))]
    fn tanh(self) -> Self {
        // a NaN takes the second branch, which returns a NaN or ±1
        if self.largest() <= REACH { by_quotient(self) } else { by_exponential(self) }
    }
    #[cfg_attr(optimised, inline(always))]
    fn tanh_change(self, dx: Self) -> Self {
        change(self, dx)
    }
    #[cfg_attr(optimised, inline(always))]
    fn pick(mask: bool, a: Self, b: Self) -> Self {
        if mask { a } else { b }
    }
    #[cfg_attr(optimised, inline(always))]
    fn peak(self) -> f64 {
        self.largest()
    }
    #[cfg_attr(optimised, inline(always))]
    fn power(self) -> f64 {
        (self * self).total()
    }
    #[cfg_attr(optimised, inline(always))]
    fn dot(self, weights: &Nodes) -> f64 {
        (self * S::new(*weights)).total()
    }
    #[cfg_attr(optimised, inline(always))]
    fn columns(self, matrix: &[Nodes; 4]) -> Self {
        self.lanes_columns(matrix)
    }
    #[cfg_attr(optimised, inline(always))]
    fn into_eigen(self) -> Complex<S::Half> {
        let (re, im) = self.lanes_columns(&INTO_EIGEN).split();
        Complex { re, im }
    }
    #[cfg_attr(optimised, inline(always))]
    fn from_eigen(x: Complex<S::Half>) -> Self {
        S::join(x.re, x.im).lanes_columns(&FROM_EIGEN)
    }
    #[cfg_attr(optimised, inline(always))]
    fn both(x: f64) -> S::Half {
        S::Half::splat(x)
    }
    #[cfg_attr(optimised, inline(always))]
    fn pick_pair(mask: bool, a: S::Half, b: S::Half) -> S::Half {
        if mask { a } else { b }
    }
    #[cfg_attr(optimised, inline(always))]
    fn load_complex(x: &[[f64; 1]; 4]) -> Complex<S::Half> {
        let (re, im) = <S as Field<1>>::load(x).split();
        Complex { re, im }
    }
    #[cfg_attr(optimised, inline(always))]
    fn store_complex(x: Complex<S::Half>) -> [[f64; 1]; 4] {
        <S as Field<1>>::store(S::join(x.re, x.im))
    }
}

/// Four voices: a vector for each instant, and in it a lane for each voice.
#[derive(Clone, Copy)]
pub(crate) struct Abreast<S>([S; 4]);

/// Two vectors, one for each eigenvalue, and in them a lane for each voice.
#[derive(Clone, Copy)]
pub(crate) struct AbreastPair<S>([S; 2]);

macro_rules! by_vector {
    ($($trait:ident $method:ident),+) => {$(
        impl<S: Simd> $trait for Abreast<S> {
            type Output = Self;
            #[cfg_attr(optimised, inline(always))]
            fn $method(self, rhs: Self) -> Self {
                let (a, b) = (self.0, rhs.0);
                Self([a[0].$method(b[0]), a[1].$method(b[1]), a[2].$method(b[2]), a[3].$method(b[3])])
            }
        }
    )+};
}
by_vector!(Add add, Sub sub, Mul mul, Div div);

macro_rules! by_eigenvalue {
    ($($trait:ident $method:ident),+) => {$(
        impl<S: Simd> $trait for AbreastPair<S> {
            type Output = Self;
            #[cfg_attr(optimised, inline(always))]
            fn $method(self, rhs: Self) -> Self {
                Self([self.0[0].$method(rhs.0[0]), self.0[1].$method(rhs.0[1])])
            }
        }
    )+};
}
by_eigenvalue!(Add add, Sub sub, Mul mul);

impl<S: Simd> Pair for AbreastPair<S> {
    #[cfg_attr(optimised, inline(always))]
    fn new(x: [f64; 2]) -> Self {
        Self([<S as Simd>::splat(x[0]), <S as Simd>::splat(x[1])])
    }
    #[cfg_attr(optimised, inline(always))]
    fn splat(x: f64) -> Self {
        Self([<S as Simd>::splat(x); 2])
    }
    #[cfg_attr(optimised, inline(always))]
    fn mul_add(self, b: Self, c: Self) -> Self {
        Self([Simd::mul_add(self.0[0], b.0[0], c.0[0]), Simd::mul_add(self.0[1], b.0[1], c.0[1])])
    }
    #[cfg_attr(optimised, inline(always))]
    fn neg_mul_add(self, b: Self, c: Self) -> Self {
        Self([self.0[0].lanes_neg_mul_add(b.0[0], c.0[0]), self.0[1].lanes_neg_mul_add(b.0[1], c.0[1])])
    }
    #[cfg_attr(optimised, inline(always))]
    fn recip(self) -> Self {
        let one = <S as Simd>::splat(1.0);
        Self([one / self.0[0], one / self.0[1]])
    }
}

impl<S: Simd> Abreast<S> {
    /// `Σ self · weights`, a vector product without shuffles.
    #[cfg_attr(optimised, inline(always))]
    fn weighted(self, [a, b, c, d]: Nodes) -> S {
        let (x, w) = (self.0, <S as Simd>::splat);
        Simd::mul_add(x[1], w(b), x[0] * w(a)) + Simd::mul_add(x[3], w(d), x[2] * w(c))
    }

    /// `row` of a matrix that is stored by columns.
    #[cfg_attr(optimised, inline(always))]
    fn row(self, matrix: &[Nodes; 4], row: usize) -> S {
        self.weighted([matrix[0][row], matrix[1][row], matrix[2][row], matrix[3][row]])
    }
}

impl<S: Simd> Field<4> for Abreast<S> {
    type Each = S;
    type Pair = AbreastPair<S>;
    type Voice = S;

    #[cfg_attr(optimised, inline(always))]
    fn splat(x: f64) -> Self {
        Self([<S as Simd>::splat(x); 4])
    }
    #[cfg_attr(optimised, inline(always))]
    fn nodes(x: &Nodes) -> Self {
        let s = <S as Simd>::splat;
        Self([s(x[0]), s(x[1]), s(x[2]), s(x[3])])
    }
    #[cfg_attr(optimised, inline(always))]
    fn each(x: S) -> Self {
        Self([x; 4])
    }
    #[cfg_attr(optimised, inline(always))]
    fn load(x: &[[f64; 4]; 4]) -> Self {
        Self([S::new(x[0]), S::new(x[1]), S::new(x[2]), S::new(x[3])])
    }
    #[cfg_attr(optimised, inline(always))]
    fn four_each(x: &[[f64; 4]; 4]) -> [S; 4] {
        S::transpose([S::new(x[0]), S::new(x[1]), S::new(x[2]), S::new(x[3])])
    }
    #[cfg_attr(optimised, inline(always))]
    fn store(self) -> [[f64; 4]; 4] {
        let x = self.0;
        [x[0].to_array(), x[1].to_array(), x[2].to_array(), x[3].to_array()]
    }
    #[cfg_attr(optimised, inline(always))]
    fn apart(self) -> [S; 4] {
        S::transpose(self.0)
    }
    #[cfg_attr(optimised, inline(always))]
    fn mul_add(self, b: Self, c: Self) -> Self {
        let (a, b, c) = (self.0, b.0, c.0);
        Self([
            Simd::mul_add(a[0], b[0], c[0]),
            Simd::mul_add(a[1], b[1], c[1]),
            Simd::mul_add(a[2], b[2], c[2]),
            Simd::mul_add(a[3], b[3], c[3]),
        ])
    }
    #[cfg_attr(optimised, inline(always))]
    fn max(self, b: Self) -> Self {
        let (a, b) = (self.0, b.0);
        Self([Simd::max(a[0], b[0]), Simd::max(a[1], b[1]), Simd::max(a[2], b[2]), Simd::max(a[3], b[3])])
    }
    #[cfg_attr(optimised, inline(always))]
    fn abs(self) -> Self {
        let a = self.0;
        Self([Simd::abs(a[0]), Simd::abs(a[1]), Simd::abs(a[2]), Simd::abs(a[3])])
    }
    #[cfg_attr(optimised, inline(always))]
    fn signed_like(self, b: Self) -> Self {
        let (a, b) = (self.0, b.0);
        Self([
            <S as Field<1>>::signed_like(a[0], b[0]),
            <S as Field<1>>::signed_like(a[1], b[1]),
            <S as Field<1>>::signed_like(a[2], b[2]),
            <S as Field<1>>::signed_like(a[3], b[3]),
        ])
    }
    #[cfg_attr(optimised, inline(always))]
    fn tanh(self) -> Self {
        let a = self.0;
        if <Self as Field<4>>::peak(self) <= REACH {
            Self([by_quotient(a[0]), by_quotient(a[1]), by_quotient(a[2]), by_quotient(a[3])])
        } else {
            Self([by_exponential(a[0]), by_exponential(a[1]), by_exponential(a[2]), by_exponential(a[3])])
        }
    }
    #[cfg_attr(optimised, inline(always))]
    fn tanh_change(self, dx: Self) -> Self {
        let (t, dx) = (self.0, dx.0);
        Self([change(t[0], dx[0]), change(t[1], dx[1]), change(t[2], dx[2]), change(t[3], dx[3])])
    }
    #[cfg_attr(optimised, inline(always))]
    fn pick(mask: S, a: Self, b: Self) -> Self {
        let (a, b) = (a.0, b.0);
        Self([
            S::pick_lanes(mask, a[0], b[0]),
            S::pick_lanes(mask, a[1], b[1]),
            S::pick_lanes(mask, a[2], b[2]),
            S::pick_lanes(mask, a[3], b[3]),
        ])
    }
    #[cfg_attr(optimised, inline(always))]
    fn peak(self) -> f64 {
        let [a, b, c, d] = <Self as Field<4>>::abs(self).0;
        Simd::max(Simd::max(a, b), Simd::max(c, d)).largest()
    }
    #[cfg_attr(optimised, inline(always))]
    fn power(self) -> S {
        let [a, b, c, d] = self.0;
        Simd::mul_add(a, a, b * b) + Simd::mul_add(c, c, d * d)
    }
    #[cfg_attr(optimised, inline(always))]
    fn dot(self, weights: &Nodes) -> S {
        self.weighted(*weights)
    }
    #[cfg_attr(optimised, inline(always))]
    fn columns(self, m: &[Nodes; 4]) -> Self {
        Self([self.row(m, 0), self.row(m, 1), self.row(m, 2), self.row(m, 3)])
    }
    #[cfg_attr(optimised, inline(always))]
    fn into_eigen(self) -> Complex<AbreastPair<S>> {
        // the first two rows add up to half the last instant
        let first = self.row(&INTO_EIGEN, 0);
        let second = Simd::mul_add(self.0[3], <S as Simd>::splat(0.5), <S as Simd>::splat(0.0) - first);
        Complex {
            re: AbreastPair([first, second]),
            im: AbreastPair([self.row(&INTO_EIGEN, 2), self.row(&INTO_EIGEN, 3)]),
        }
    }
    #[cfg_attr(optimised, inline(always))]
    fn from_eigen(x: Complex<AbreastPair<S>>) -> Self {
        let ([a, b], [c, d]) = (x.re.0, x.im.0);
        let x = Self([a, b, c, d]);
        // and the last row says the same the other way round
        let sum = a + b;
        Self([x.row(&FROM_EIGEN, 0), x.row(&FROM_EIGEN, 1), x.row(&FROM_EIGEN, 2), sum + sum])
    }
    #[cfg_attr(optimised, inline(always))]
    fn both(x: S) -> AbreastPair<S> {
        AbreastPair([x; 2])
    }
    #[cfg_attr(optimised, inline(always))]
    fn pick_pair(mask: S, a: AbreastPair<S>, b: AbreastPair<S>) -> AbreastPair<S> {
        AbreastPair([S::pick_lanes(mask, a.0[0], b.0[0]), S::pick_lanes(mask, a.0[1], b.0[1])])
    }
    #[cfg_attr(optimised, inline(always))]
    fn load_complex(x: &[[f64; 4]; 4]) -> Complex<AbreastPair<S>> {
        Complex {
            re: AbreastPair([S::new(x[0]), S::new(x[1])]),
            im: AbreastPair([S::new(x[2]), S::new(x[3])]),
        }
    }
    #[cfg_attr(optimised, inline(always))]
    fn store_complex(x: Complex<AbreastPair<S>>) -> [[f64; 4]; 4] {
        [x.re.0[0].to_array(), x.re.0[1].to_array(), x.im.0[0].to_array(), x.im.0[1].to_array()]
    }
}
