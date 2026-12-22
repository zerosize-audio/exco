//! Four numbers at a time, for writing a [`Stage`](crate::Stage).
//!
//! The solver looks at each step at four instants, and a stage computes all four at once. The type
//! behind [`Simd`] is AVX2, NEON or plain Rust, whichever the machine has.

// The solver does not use these vectors itself but `Field`s made of them (`field.rs`).

use std::ops::{Add, Div, Mul, Sub};

pub(crate) use sealed::{Lanes, Nodes, Pair};

/// Four `f64` lanes.
///
/// `+`, `-`, `*` and `/` work lane by lane. The trait is sealed: it is there to be used in
/// [`Stage::apply`](crate::Stage::apply), and only this crate implements it.
pub trait Simd:
    Lanes + Add<Output = Self> + Sub<Output = Self> + Mul<Output = Self> + Div<Output = Self>
{
    /// The four lanes of `x`.
    fn new(x: [f64; 4]) -> Self;
    /// `x` in every lane.
    fn splat(x: f64) -> Self;
    /// The lanes, for arithmetic that this trait does not have.
    fn to_array(self) -> [f64; 4];
    /// `self · b + c`
    fn mul_add(self, b: Self, c: Self) -> Self;
    /// The smaller of each lane.
    fn min(self, b: Self) -> Self;
    /// The larger of each lane.
    fn max(self, b: Self) -> Self;
    /// Magnitudes.
    fn abs(self) -> Self;
}

mod sealed {
    use std::ops::{Add, Mul, Sub};

    /// Values at the four Gauss nodes of a step, in memory.
    pub type Nodes = [f64; 4];

    /// Two lanes.
    pub trait Pair: Copy + Add<Output = Self> + Sub<Output = Self> + Mul<Output = Self> {
        fn new(x: [f64; 2]) -> Self;
        fn splat(x: f64) -> Self;
        /// `self · b + c`
        fn mul_add(self, b: Self, c: Self) -> Self;
        /// `c − self · b`
        fn neg_mul_add(self, b: Self, c: Self) -> Self;
        fn recip(self) -> Self;
    }

    /// What the solver needs beyond [`Simd`](super::Simd). The names say `lanes` where the same
    /// operation has another meaning for four voices abreast.
    pub trait Lanes: Copy {
        type Half: Pair;
        /// Whether the most common filter gets code of its own.
        const SPECIAL: bool = true;
        /// `c − self · b`
        fn lanes_neg_mul_add(self, b: Self, c: Self) -> Self;
        /// `2^n` from `n + ROUND`, whose low mantissa bits hold the integer `n`.
        fn lanes_exp2_of_rounded(self) -> Self;
        /// `matrix · self`, the matrix given by columns.
        fn lanes_columns(self, matrix: &[Nodes; 4]) -> Self;
        /// Sum of the lanes.
        fn total(self) -> f64;
        /// Largest magnitude.
        fn largest(self) -> f64;
        fn split(self) -> (Self::Half, Self::Half);
        fn join(low: Self::Half, high: Self::Half) -> Self;
        /// Lane `i` of vector `j` becomes lane `j` of vector `i`.
        fn transpose(rows: [Self; 4]) -> [Self; 4];
        /// Masks: lanes with all bits set where `self < b`, and none elsewhere.
        fn lanes_below(self, b: Self) -> Self;
        fn and(self, b: Self) -> Self;
        /// A bit for each lane of a mask.
        fn set_lanes(self) -> u32;
        /// Lanes of `a` where the mask is set, others of `b`.
        fn pick_lanes(mask: Self, a: Self, b: Self) -> Self;
    }
}

/// `tanh`, to within 5e-11.
#[inline(always)]
pub fn tanh<S: Simd>(x: S) -> S {
    <S as crate::field::Field<1>>::tanh(x)
}

/// Work for the best vectors this machine has.
///
/// `run` has to be `#[inline(always)]`, and so has everything it calls that computes: only then
/// does it become part of the function that has the vector instructions.
pub(crate) trait Job {
    type Output;
    fn run<S: Simd>(self) -> Self::Output;
}

/// Does a [`Job`]. This is the only place that chooses between the backends.
#[inline]
pub(crate) fn run<J: Job>(job: J) -> J::Output {
    #[cfg(target_arch = "x86_64")]
    if std::arch::is_x86_feature_detected!("avx2") && std::arch::is_x86_feature_detected!("fma") {
        #[target_feature(enable = "avx2,fma")]
        fn on_avx2<J: Job>(job: J) -> J::Output {
            job.run::<avx::Avx>()
        }
        /// The same instructions, but 32 registers for them instead of 16.
        #[target_feature(enable = "avx2,fma,avx512f,avx512vl")]
        fn on_avx512<J: Job>(job: J) -> J::Output {
            job.run::<avx::Avx>()
        }
        if std::arch::is_x86_feature_detected!("avx512f") && std::arch::is_x86_feature_detected!("avx512vl") {
            // SAFETY: the CPU has all four features.
            return unsafe { on_avx512(job) };
        }
        // SAFETY: the CPU has both features.
        return unsafe { on_avx2(job) };
    }
    #[cfg(target_arch = "aarch64")]
    return job.run::<neon::Neon>();
    #[cfg(not(target_arch = "aarch64"))]
    job.run::<portable::Portable>()
}

/// Portable backend. Multiply-adds are not fused: without hardware support that is a library call.
#[cfg(any(test, not(target_arch = "aarch64")))] // NEON is always there
pub(crate) mod portable {
    use super::{Add, Div, Lanes, Mul, Nodes, Pair, Simd, Sub};

    #[derive(Clone, Copy)]
    pub(crate) struct Portable([f64; 4]);
    #[derive(Clone, Copy)]
    pub(crate) struct PortablePair([f64; 2]);

    macro_rules! portable_ops {
        ($type:ident, $lanes:expr, $($trait:ident $method:ident $op:tt),+) => {$(
            impl $trait for $type {
                type Output = Self;
                #[inline(always)]
                #[allow(clippy::assign_op_pattern)] // its fix would write one operator into all three
                fn $method(mut self, rhs: Self) -> Self {
                    for i in 0..$lanes {
                        self.0[i] = self.0[i] $op rhs.0[i];
                    }
                    self
                }
            }
        )+};
    }
    portable_ops!(Portable, 4, Add add +, Sub sub -, Mul mul *);
    portable_ops!(PortablePair, 2, Add add +, Sub sub -, Mul mul *);

    impl Pair for PortablePair {
        #[inline(always)]
        fn new(x: [f64; 2]) -> Self {
            Self(x)
        }
        #[inline(always)]
        fn splat(x: f64) -> Self {
            Self([x; 2])
        }
        #[inline(always)]
        fn mul_add(self, b: Self, c: Self) -> Self {
            self * b + c
        }
        #[inline(always)]
        fn neg_mul_add(self, b: Self, c: Self) -> Self {
            c - self * b
        }
        #[inline(always)]
        fn recip(self) -> Self {
            Self(self.0.map(f64::recip))
        }
    }

    impl Simd for Portable {
        #[inline(always)]
        fn new(x: Nodes) -> Self {
            Self(x)
        }
        #[inline(always)]
        fn splat(x: f64) -> Self {
            Self([x; 4])
        }
        #[inline(always)]
        fn to_array(self) -> Nodes {
            self.0
        }
        #[inline(always)]
        fn mul_add(self, b: Self, c: Self) -> Self {
            self * b + c
        }
        #[inline(always)]
        fn min(self, b: Self) -> Self {
            Self([0, 1, 2, 3].map(|i| if self.0[i] < b.0[i] { self.0[i] } else { b.0[i] }))
        }
        #[inline(always)]
        fn max(self, b: Self) -> Self {
            Self([0, 1, 2, 3].map(|i| if self.0[i] > b.0[i] { self.0[i] } else { b.0[i] }))
        }
        #[inline(always)]
        fn abs(self) -> Self {
            Self(self.0.map(f64::abs))
        }
    }

    impl Div for Portable {
        type Output = Self;
        #[inline(always)]
        fn div(mut self, b: Self) -> Self {
            for i in 0..4 {
                self.0[i] /= b.0[i];
            }
            self
        }
    }

    impl Lanes for Portable {
        type Half = PortablePair;
        const SPECIAL: bool = false;
        #[inline(always)]
        fn lanes_neg_mul_add(self, b: Self, c: Self) -> Self {
            c - self * b
        }
        #[inline(always)]
        fn lanes_exp2_of_rounded(self) -> Self {
            Self(self.0.map(|x| f64::from_bits((x.to_bits() << 52).wrapping_add(1023 << 52))))
        }
        #[inline(always)]
        fn lanes_columns(self, m: &[Nodes; 4]) -> Self {
            Self([0, 1, 2, 3].map(|i| {
                m[0][i] * self.0[0] + m[1][i] * self.0[1] + m[2][i] * self.0[2] + m[3][i] * self.0[3]
            }))
        }
        #[inline(always)]
        fn total(self) -> f64 {
            let [a, b, c, d] = self.0;
            (a + c) + (b + d)
        }
        #[inline(always)]
        fn largest(self) -> f64 {
            let [a, b, c, d] = self.abs().0;
            a.max(b).max(c.max(d))
        }
        #[inline(always)]
        fn split(self) -> (PortablePair, PortablePair) {
            let [a, b, c, d] = self.0;
            (PortablePair([a, b]), PortablePair([c, d]))
        }
        #[inline(always)]
        fn join(low: PortablePair, high: PortablePair) -> Self {
            Self([low.0[0], low.0[1], high.0[0], high.0[1]])
        }
        #[inline(always)]
        fn transpose(rows: [Self; 4]) -> [Self; 4] {
            [0, 1, 2, 3].map(|i| Self([rows[0].0[i], rows[1].0[i], rows[2].0[i], rows[3].0[i]]))
        }
        #[inline(always)]
        fn lanes_below(self, b: Self) -> Self {
            Self([0, 1, 2, 3].map(|i| f64::from_bits(if self.0[i] < b.0[i] { u64::MAX } else { 0 })))
        }
        #[inline(always)]
        fn and(self, b: Self) -> Self {
            Self([0, 1, 2, 3].map(|i| f64::from_bits(self.0[i].to_bits() & b.0[i].to_bits())))
        }
        #[inline(always)]
        fn set_lanes(self) -> u32 {
            crate::field::bits(self.0.map(|x| x.to_bits() != 0))
        }
        #[inline(always)]
        fn pick_lanes(mask: Self, a: Self, b: Self) -> Self {
            Self([0, 1, 2, 3].map(|i| if mask.0[i].to_bits() == 0 { b.0[i] } else { a.0[i] }))
        }
    }
}

/// Implements one of the operator traits with an intrinsic.
#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
macro_rules! intrinsic_ops {
    ($type:ident, $($trait:ident $method:ident ($a:ident, $b:ident) $body:expr),+) => {$(
        impl $trait for $type {
            type Output = Self;
            #[inline(always)]
            fn $method(self, rhs: Self) -> Self {
                let ($a, $b) = (self, rhs);
                // SAFETY: values of this type exist only where its instructions do (module docs).
                unsafe { $body }
            }
        }
    )+};
}

/// AVX2 and FMA.
///
/// Its values are created only inside [`run`]'s inner function, which is called after the CPU has
/// been checked. That is what every `unsafe` block here relies on.
#[cfg(target_arch = "x86_64")]
pub(crate) mod avx {
    #[allow(clippy::wildcard_imports)]
    use std::arch::x86_64::*;

    use super::{Add, Div, Lanes, Mul, Nodes, Pair, Simd, Sub};

    #[derive(Clone, Copy)]
    pub struct Avx(__m256d);
    #[derive(Clone, Copy)]
    pub struct AvxPair(__m128d);

    intrinsic_ops!(Avx,
        Add add (a, b) Self(_mm256_add_pd(a.0, b.0)),
        Sub sub (a, b) Self(_mm256_sub_pd(a.0, b.0)),
        Mul mul (a, b) Self(_mm256_mul_pd(a.0, b.0)));
    intrinsic_ops!(AvxPair,
        Add add (a, b) Self(_mm_add_pd(a.0, b.0)),
        Sub sub (a, b) Self(_mm_sub_pd(a.0, b.0)),
        Mul mul (a, b) Self(_mm_mul_pd(a.0, b.0)));

    // SAFETY of every block below: see the module docs. No intrinsic here takes a pointer except
    // the unaligned load and store of a four-element array.
    impl Pair for AvxPair {
        #[inline(always)]
        fn new(x: [f64; 2]) -> Self {
            Self(unsafe { _mm_set_pd(x[1], x[0]) })
        }
        #[inline(always)]
        fn splat(x: f64) -> Self {
            Self(unsafe { _mm_set1_pd(x) })
        }
        #[inline(always)]
        fn mul_add(self, b: Self, c: Self) -> Self {
            Self(unsafe { _mm_fmadd_pd(self.0, b.0, c.0) })
        }
        #[inline(always)]
        fn neg_mul_add(self, b: Self, c: Self) -> Self {
            Self(unsafe { _mm_fnmadd_pd(self.0, b.0, c.0) })
        }
        #[inline(always)]
        fn recip(self) -> Self {
            Self(unsafe { _mm_div_pd(_mm_set1_pd(1.0), self.0) })
        }
    }

    impl Simd for Avx {
        #[inline(always)]
        fn new(x: Nodes) -> Self {
            Self(unsafe { _mm256_loadu_pd(x.as_ptr()) })
        }
        #[inline(always)]
        fn splat(x: f64) -> Self {
            Self(unsafe { _mm256_set1_pd(x) })
        }
        #[inline(always)]
        fn to_array(self) -> Nodes {
            let mut out = [0.0; 4];
            unsafe { _mm256_storeu_pd(out.as_mut_ptr(), self.0) };
            out
        }
        #[inline(always)]
        fn mul_add(self, b: Self, c: Self) -> Self {
            Self(unsafe { _mm256_fmadd_pd(self.0, b.0, c.0) })
        }
        #[inline(always)]
        fn min(self, b: Self) -> Self {
            Self(unsafe { _mm256_min_pd(self.0, b.0) })
        }
        #[inline(always)]
        fn max(self, b: Self) -> Self {
            Self(unsafe { _mm256_max_pd(self.0, b.0) })
        }
        #[inline(always)]
        fn abs(self) -> Self {
            Self(unsafe { _mm256_andnot_pd(_mm256_set1_pd(-0.0), self.0) })
        }
    }

    impl Div for Avx {
        type Output = Self;
        #[inline(always)]
        fn div(self, b: Self) -> Self {
            Self(unsafe { _mm256_div_pd(self.0, b.0) })
        }
    }

    impl Lanes for Avx {
        type Half = AvxPair;
        #[inline(always)]
        fn lanes_neg_mul_add(self, b: Self, c: Self) -> Self {
            Self(unsafe { _mm256_fnmadd_pd(self.0, b.0, c.0) })
        }
        #[inline(always)]
        fn lanes_exp2_of_rounded(self) -> Self {
            Self(unsafe {
                let n = _mm256_slli_epi64::<52>(_mm256_castpd_si256(self.0));
                _mm256_castsi256_pd(_mm256_add_epi64(n, _mm256_set1_epi64x(1023 << 52)))
            })
        }
        #[inline(always)]
        fn lanes_columns(self, m: &[Nodes; 4]) -> Self {
            unsafe {
                let x = self.0;
                let a = _mm256_mul_pd(Self::new(m[0]).0, _mm256_permute4x64_pd::<0b00_00_00_00>(x));
                let b = _mm256_mul_pd(Self::new(m[1]).0, _mm256_permute4x64_pd::<0b01_01_01_01>(x));
                let a = _mm256_fmadd_pd(Self::new(m[2]).0, _mm256_permute4x64_pd::<0b10_10_10_10>(x), a);
                let b = _mm256_fmadd_pd(Self::new(m[3]).0, _mm256_permute4x64_pd::<0b11_11_11_11>(x), b);
                Self(_mm256_add_pd(a, b))
            }
        }
        #[inline(always)]
        fn total(self) -> f64 {
            let (low, high) = self.split();
            let pair = low + high;
            unsafe { _mm_cvtsd_f64(_mm_add_sd(pair.0, _mm_unpackhi_pd(pair.0, pair.0))) }
        }
        #[inline(always)]
        fn largest(self) -> f64 {
            let (low, high) = self.abs().split();
            unsafe {
                let pair = _mm_max_pd(low.0, high.0);
                _mm_cvtsd_f64(_mm_max_sd(pair, _mm_unpackhi_pd(pair, pair)))
            }
        }
        #[inline(always)]
        fn split(self) -> (AvxPair, AvxPair) {
            unsafe { (AvxPair(_mm256_castpd256_pd128(self.0)), AvxPair(_mm256_extractf128_pd::<1>(self.0))) }
        }
        #[inline(always)]
        fn join(low: AvxPair, high: AvxPair) -> Self {
            Self(unsafe { _mm256_insertf128_pd::<1>(_mm256_castpd128_pd256(low.0), high.0) })
        }
        #[inline(always)]
        fn transpose([a, b, c, d]: [Self; 4]) -> [Self; 4] {
            unsafe {
                let (ab, cd) = (_mm256_unpacklo_pd(a.0, b.0), _mm256_unpacklo_pd(c.0, d.0));
                let (ba, dc) = (_mm256_unpackhi_pd(a.0, b.0), _mm256_unpackhi_pd(c.0, d.0));
                [
                    Self(_mm256_permute2f128_pd::<0x20>(ab, cd)),
                    Self(_mm256_permute2f128_pd::<0x20>(ba, dc)),
                    Self(_mm256_permute2f128_pd::<0x31>(ab, cd)),
                    Self(_mm256_permute2f128_pd::<0x31>(ba, dc)),
                ]
            }
        }
        #[inline(always)]
        fn lanes_below(self, b: Self) -> Self {
            Self(unsafe { _mm256_cmp_pd::<_CMP_LT_OQ>(self.0, b.0) })
        }
        #[inline(always)]
        fn and(self, b: Self) -> Self {
            Self(unsafe { _mm256_and_pd(self.0, b.0) })
        }
        #[inline(always)]
        fn set_lanes(self) -> u32 {
            unsafe { _mm256_movemask_pd(self.0).cast_unsigned() }
        }
        #[inline(always)]
        fn pick_lanes(mask: Self, a: Self, b: Self) -> Self {
            Self(unsafe { _mm256_blendv_pd(b.0, a.0, mask.0) })
        }
    }
}

/// NEON, part of every 64-bit Arm CPU: that is what the `unsafe` blocks here rely on.
#[cfg(target_arch = "aarch64")]
pub(crate) mod neon {
    #[allow(clippy::wildcard_imports)]
    use std::arch::aarch64::*;

    use super::{Add, Div, Lanes, Mul, Nodes, Pair, Simd, Sub};

    #[derive(Clone, Copy)]
    pub struct NeonPair(float64x2_t);
    #[derive(Clone, Copy)]
    pub struct Neon(float64x2_t, float64x2_t);

    intrinsic_ops!(NeonPair,
        Add add (a, b) Self(vaddq_f64(a.0, b.0)),
        Sub sub (a, b) Self(vsubq_f64(a.0, b.0)),
        Mul mul (a, b) Self(vmulq_f64(a.0, b.0)));
    intrinsic_ops!(Neon,
        Add add (a, b) Self(vaddq_f64(a.0, b.0), vaddq_f64(a.1, b.1)),
        Sub sub (a, b) Self(vsubq_f64(a.0, b.0), vsubq_f64(a.1, b.1)),
        Mul mul (a, b) Self(vmulq_f64(a.0, b.0), vmulq_f64(a.1, b.1)));

    impl Pair for NeonPair {
        #[inline(always)]
        fn new(x: [f64; 2]) -> Self {
            Self(unsafe { vld1q_f64(x.as_ptr()) })
        }
        #[inline(always)]
        fn splat(x: f64) -> Self {
            Self(unsafe { vdupq_n_f64(x) })
        }
        #[inline(always)]
        fn mul_add(self, b: Self, c: Self) -> Self {
            Self(unsafe { vfmaq_f64(c.0, self.0, b.0) })
        }
        #[inline(always)]
        fn neg_mul_add(self, b: Self, c: Self) -> Self {
            Self(unsafe { vfmsq_f64(c.0, self.0, b.0) })
        }
        #[inline(always)]
        fn recip(self) -> Self {
            Self(unsafe { vdivq_f64(vdupq_n_f64(1.0), self.0) })
        }
    }

    impl Simd for Neon {
        #[inline(always)]
        fn new(x: Nodes) -> Self {
            unsafe { Self(vld1q_f64(x.as_ptr()), vld1q_f64(x[2..].as_ptr())) }
        }
        #[inline(always)]
        fn splat(x: f64) -> Self {
            unsafe { Self(vdupq_n_f64(x), vdupq_n_f64(x)) }
        }
        #[inline(always)]
        fn to_array(self) -> Nodes {
            let mut out = [0.0; 4];
            unsafe {
                vst1q_f64(out.as_mut_ptr(), self.0);
                vst1q_f64(out[2..].as_mut_ptr(), self.1);
            }
            out
        }
        #[inline(always)]
        fn mul_add(self, b: Self, c: Self) -> Self {
            unsafe { Self(vfmaq_f64(c.0, self.0, b.0), vfmaq_f64(c.1, self.1, b.1)) }
        }
        #[inline(always)]
        fn min(self, b: Self) -> Self {
            unsafe { Self(vminnmq_f64(self.0, b.0), vminnmq_f64(self.1, b.1)) }
        }
        #[inline(always)]
        fn max(self, b: Self) -> Self {
            unsafe { Self(vmaxnmq_f64(self.0, b.0), vmaxnmq_f64(self.1, b.1)) }
        }
        #[inline(always)]
        fn abs(self) -> Self {
            unsafe { Self(vabsq_f64(self.0), vabsq_f64(self.1)) }
        }
    }

    impl Div for Neon {
        type Output = Self;
        #[inline(always)]
        fn div(self, b: Self) -> Self {
            unsafe { Self(vdivq_f64(self.0, b.0), vdivq_f64(self.1, b.1)) }
        }
    }

    impl Lanes for Neon {
        type Half = NeonPair;
        #[inline(always)]
        fn lanes_neg_mul_add(self, b: Self, c: Self) -> Self {
            unsafe { Self(vfmsq_f64(c.0, self.0, b.0), vfmsq_f64(c.1, self.1, b.1)) }
        }
        #[inline(always)]
        fn lanes_exp2_of_rounded(self) -> Self {
            unsafe {
                let power = |x| {
                    let n = vshlq_n_s64::<52>(vreinterpretq_s64_f64(x));
                    vreinterpretq_f64_s64(vaddq_s64(n, vdupq_n_s64(1023 << 52)))
                };
                Self(power(self.0), power(self.1))
            }
        }
        #[inline(always)]
        fn lanes_columns(self, m: &[Nodes; 4]) -> Self {
            unsafe {
                let [a, b, c, d] = [Self::new(m[0]), Self::new(m[1]), Self::new(m[2]), Self::new(m[3])];
                let half = |a, b, c, d| {
                    let s = vfmaq_laneq_f64::<0>(vmulq_laneq_f64::<0>(a, self.0), c, self.1);
                    let t = vfmaq_laneq_f64::<1>(vmulq_laneq_f64::<1>(b, self.0), d, self.1);
                    vaddq_f64(s, t)
                };
                Self(half(a.0, b.0, c.0, d.0), half(a.1, b.1, c.1, d.1))
            }
        }
        #[inline(always)]
        fn total(self) -> f64 {
            unsafe { vaddvq_f64(vaddq_f64(self.0, self.1)) }
        }
        #[inline(always)]
        fn largest(self) -> f64 {
            unsafe { vmaxnmvq_f64(vmaxnmq_f64(vabsq_f64(self.0), vabsq_f64(self.1))) }
        }
        #[inline(always)]
        fn split(self) -> (NeonPair, NeonPair) {
            (NeonPair(self.0), NeonPair(self.1))
        }
        #[inline(always)]
        fn join(low: NeonPair, high: NeonPair) -> Self {
            Self(low.0, high.0)
        }
        #[inline(always)]
        fn transpose([a, b, c, d]: [Self; 4]) -> [Self; 4] {
            unsafe {
                [
                    Self(vzip1q_f64(a.0, b.0), vzip1q_f64(c.0, d.0)),
                    Self(vzip2q_f64(a.0, b.0), vzip2q_f64(c.0, d.0)),
                    Self(vzip1q_f64(a.1, b.1), vzip1q_f64(c.1, d.1)),
                    Self(vzip2q_f64(a.1, b.1), vzip2q_f64(c.1, d.1)),
                ]
            }
        }
        #[inline(always)]
        fn lanes_below(self, b: Self) -> Self {
            unsafe {
                Self(
                    vreinterpretq_f64_u64(vcltq_f64(self.0, b.0)),
                    vreinterpretq_f64_u64(vcltq_f64(self.1, b.1)),
                )
            }
        }
        #[inline(always)]
        fn and(self, b: Self) -> Self {
            let and = |a, b| unsafe {
                vreinterpretq_f64_u64(vandq_u64(vreinterpretq_u64_f64(a), vreinterpretq_u64_f64(b)))
            };
            Self(and(self.0, b.0), and(self.1, b.1))
        }
        #[inline(always)]
        fn set_lanes(self) -> u32 {
            unsafe {
                // narrowed to 32 bits a lane, then to one
                let lanes = vcombine_u32(
                    vmovn_u64(vreinterpretq_u64_f64(self.0)),
                    vmovn_u64(vreinterpretq_u64_f64(self.1)),
                );
                vaddvq_u32(vandq_u32(lanes, vld1q_u32([1, 2, 4, 8].as_ptr())))
            }
        }
        #[inline(always)]
        fn pick_lanes(mask: Self, a: Self, b: Self) -> Self {
            unsafe {
                Self(
                    vbslq_f64(vreinterpretq_u64_f64(mask.0), a.0, b.0),
                    vbslq_f64(vreinterpretq_u64_f64(mask.1), a.1, b.1),
                )
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::portable::Portable;
    use super::*;

    /// Runs a check on every backend this machine has.
    fn on_each_backend(check: impl Fn(&str, fn(Nodes) -> Nodes, fn(Nodes, Nodes) -> Nodes)) {
        check(
            "portable",
            |x| tanh(Portable::new(x)).to_array(),
            |t, d| (Portable::new(t) + crate::tanh::change(Portable::new(t), Portable::new(d))).to_array(),
        );
        #[cfg(target_arch = "x86_64")]
        if std::arch::is_x86_feature_detected!("avx2") && std::arch::is_x86_feature_detected!("fma") {
            #[target_feature(enable = "avx2,fma")]
            fn full(x: Nodes) -> Nodes {
                tanh(avx::Avx::new(x)).to_array()
            }
            #[target_feature(enable = "avx2,fma")]
            fn shifted(t: Nodes, d: Nodes) -> Nodes {
                (avx::Avx::new(t) + crate::tanh::change(avx::Avx::new(t), avx::Avx::new(d))).to_array()
            }
            // SAFETY: the features were detected above
            check("avx2", |x| unsafe { full(x) }, |t, d| unsafe { shifted(t, d) });
        }
        #[cfg(target_arch = "aarch64")]
        check(
            "neon",
            |x| tanh(neon::Neon::new(x)).to_array(),
            |t, d| {
                (neon::Neon::new(t) + crate::tanh::change(neon::Neon::new(t), neon::Neon::new(d))).to_array()
            },
        );
    }

    #[test]
    #[allow(clippy::float_cmp)] // the limits are exact
    fn tanh_matches_std_over_its_range() {
        on_each_backend(|name, full, _| {
            for i in -100_000..=100_000 {
                let x = [0.0, 5e-5, 1e-4, 1.5e-4].map(|d| f64::from(i) * 2e-4 + d);
                for (y, x) in full(x).iter().zip(x) {
                    assert!((y - x.tanh()).abs() < 5e-11, "{name}: tanh {x} = {y:e}, not {:e}", x.tanh());
                }
            }
            assert_eq!(full([0.0, 1e3, -1e3, 1e300]), [0.0, 1.0, -1.0, 1.0], "{name}");
            assert_eq!(full([f64::INFINITY, 0.0, f64::NEG_INFINITY, 0.0]), [1.0, 0.0, -1.0, 0.0], "{name}");
        });
    }

    #[test]
    fn a_change_of_tanh_is_fourth_order() {
        on_each_backend(|name, _, shifted| {
            for i in -60..=60 {
                let x = f64::from(i) * 0.1;
                let dx = [0.02, -0.02, 0.005, -0.001];
                for (y, dx) in shifted([x.tanh(); 4], dx).iter().zip(dx) {
                    let bound = 0.2 * f64::abs(dx).powi(4) + 4e-16;
                    assert!((y - (x + dx).tanh()).abs() < bound, "{name}: x {x}, dx {dx}");
                }
            }
        });
    }

    #[test]
    fn backends_agree_on_every_lane_operation() {
        fn every<S: Simd>() -> Vec<f64> {
            let a = S::new([1.0, -2.0, 3.5, 0.25]);
            let b = S::new([0.5, 4.0, -1.0, 2.0]);
            let m =
                [[1.0, 2.0, 3.0, 4.0], [0.5, -1.0, 0.0, 2.0], [3.0, 1.0, -2.0, 1.0], [0.0, 5.0, 1.0, -1.0]];
            let (low, high) = a.split();
            let pair =
                low.mul_add(high, S::Half::splat(1.0)) + low.neg_mul_add(high, S::Half::new([2.0, 3.0]));
            let mut out: Vec<f64> = [
                a + b,
                a - b,
                a * b,
                a / b,
                a.mul_add(b, a),
                a.min(b),
                a.max(b),
                a.abs(),
                a.lanes_columns(&m),
                S::join(high, low),
                S::join(pair, high.recip()),
                (S::new([3.0, -4.0, 0.0, 10.0]) + S::splat(6_755_399_441_055_744.0)).lanes_exp2_of_rounded(),
            ]
            .iter()
            .flat_map(|x| x.to_array())
            .collect();
            out.extend([a.largest(), a.total()]);
            out
        }
        let expected = every::<Portable>();
        assert_eq!(expected[44..48], [8.0, 0.0625, 1.0, 1024.0], "powers of two");
        assert_eq!(expected[32..36], [10.5, 8.75, -3.75, 3.25], "matrix product");
        #[cfg(target_arch = "x86_64")]
        if std::arch::is_x86_feature_detected!("avx2") && std::arch::is_x86_feature_detected!("fma") {
            #[target_feature(enable = "avx2,fma")]
            fn avx() -> Vec<f64> {
                every::<avx::Avx>()
            }
            // SAFETY: the features were detected above
            assert_eq!(unsafe { avx() }, expected);
        }
        #[cfg(target_arch = "aarch64")]
        assert_eq!(every::<neon::Neon>(), expected);
    }
}
