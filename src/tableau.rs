//! The four-stage Gauss method on the unit step and the matrices derived from it.
//!
//! Generated at 50 digits; the tests re-derive every property the solver relies on. Matrices are
//! stored by columns, so that a product is four multiply-adds of whole lanes.

use crate::simd::Nodes;

/// Nodes: roots of the Legendre polynomial `P₄(2c − 1)`.
pub const C: Nodes =
    [0.069_431_844_202_973_71, 0.330_009_478_207_571_87, 0.669_990_521_792_428_1, 0.930_568_155_797_026_3];

/// Quadrature weights, exact for polynomials up to degree 7.
pub const B: Nodes =
    [0.173_927_422_568_726_93, 0.326_072_577_431_273_07, 0.326_072_577_431_273_07, 0.173_927_422_568_726_93];

/// `a_ij = ∫₀^{c_i} ℓ_j`.
pub const A: [Nodes; 4] = [
    [0.086_963_711_284_363_46, 0.188_118_117_499_868_07, 0.167_191_921_974_188_77, 0.177_482_572_254_522_6],
    [
        -0.026_604_180_084_998_794,
        0.163_036_288_715_636_53,
        0.353_953_006_033_743_97,
        0.313_445_114_741_868_35,
    ],
    [
        0.012_627_462_689_404_725,
        -0.027_880_428_602_470_895,
        0.163_036_288_715_636_53,
        0.352_676_757_516_271_86,
    ],
    [
        -0.003_555_149_685_795_683,
        0.006_735_500_594_538_155,
        -0.014_190_694_931_141_143,
        0.086_963_711_284_363_46,
    ],
];

/// The two eigenvalues of `A` in the upper half plane (the other two are their conjugates).
pub const LAMBDA_RE: [f64; 2] = [0.091_566_240_265_717_64, 0.158_433_759_734_282_36];
pub const LAMBDA_IM: [f64; 2] = [0.115_662_613_013_127_61, 0.047_441_012_571_108_437];

/// Node values to eigen-coordinates `[re₀, re₁, im₀, im₁]`.
pub const INTO_EIGEN: [Nodes; 4] = [
    [2.186_080_360_673_037, -2.186_080_360_673_037, 3.932_624_629_453_582, -14.539_670_644_948_89],
    [-2.300_602_145_994_408_6, 2.300_602_145_994_408_6, 2.215_024_987_591_394, -5.461_151_912_600_695],
    [-0.211_309_827_681_853_36, 0.211_309_827_681_853_36, -1.063_261_831_427_951, -0.826_899_993_815_279],
    [0.131_382_469_387_087_44, 0.368_617_530_612_912_6, 0.180_469_797_526_998_5, 0.128_078_970_371_048_83],
];

/// Eigen-coordinates back to node values.
pub const FROM_EIGEN: [Nodes; 4] = [
    [0.098_489_308_552_335_93, -0.244_685_642_367_975, 0.194_003_261_997_868_7, 2.0],
    [-0.024_683_519_482_727_665, 0.057_050_369_823_279_38, 0.367_018_321_893_897_5, 2.0],
    [0.012_068_122_458_522_206, 0.078_694_709_213_906_44, -0.731_926_825_627_848, 0.0],
    [-0.046_993_836_431_206_57, -0.024_081_867_275_201_673, -0.223_981_571_899_813_7, 0.0],
];

/// The step's end value is `v₀ + Σ END_j V_j` (`END = bᵀA⁻¹`, which sums to zero).
pub const END: Nodes =
    [-1.640_705_321_739_256_7, 1.214_393_969_798_577_7, -1.214_393_969_798_577_7, 1.640_705_321_739_256_7];

/// Continues the last step's trajectory (degree 4 through its start and nodes) to the nodes of
/// an equally long next step. First column: weight of the start value.
pub const CONTINUE: [Nodes; 5] = [
    [2.870_994_168_205_404, 23.263_606_181_721_613, 111.009_686_917_658_45, 262.855_712_732_414_5],
    [-4.687_747_336_562_707, -37.474_940_284_648_09, -176.840_631_598_461_43, -416.296_873_819_047_4],
    [3.378_478_037_989_752, 25.174_452_496_188_146, 112.565_288_932_811_92, 257.964_069_230_900_36],
    [-3.080_480_377_952_889, -18.787_170_622_084_95, -74.295_224_530_003_65, -161.331_427_514_645_7],
    [2.518_755_508_320_44, 8.824_052_228_823_28, 28.560_880_277_994_713, 57.808_519_370_378_21],
];

/// Shifted Legendre moments `∫₀¹ y P_j(2t − 1) dt`, `j < 4`, from the node values.
pub const TO_MOMENTS: [Nodes; 4] = [
    [0.173_927_422_568_726_93, -0.149_775_219_155_893_68, 0.106_501_608_403_782_3, -0.053_003_857_628_849_61],
    [0.326_072_577_431_273_07, -0.110_858_495_159_488_07, -0.106_501_608_403_782_3, 0.134_253_210_053_964_72],
    [0.326_072_577_431_273_07, 0.110_858_495_159_488_07, -0.106_501_608_403_782_3, -0.134_253_210_053_964_72],
    [0.173_927_422_568_726_93, 0.149_775_219_155_893_68, 0.106_501_608_403_782_3, 0.053_003_857_628_849_61],
];

/// Nodes and weights of the 8-point Gauss rule, for integrating a step's output against the Legendre
/// polynomials of the tick: exact for polynomials up to degree 15.
pub const FINE_C: [Nodes; 2] = [
    [0.019_855_071_751_231_884, 0.101_666_761_293_186_64, 0.237_233_795_041_835_5, 0.408_282_678_752_175_1],
    [0.591_717_321_247_825, 0.762_766_204_958_164_5, 0.898_333_238_706_813_4, 0.980_144_928_248_768_1],
];
pub const FINE_B: [Nodes; 2] = [
    [0.050_614_268_145_188_13, 0.111_190_517_226_687_24, 0.156_853_322_938_943_63, 0.181_341_891_689_181],
    [0.181_341_891_689_181, 0.156_853_322_938_943_63, 0.111_190_517_226_687_24, 0.050_614_268_145_188_13],
];

/// Values at the fine nodes of the cubic through the values at [`C`].
pub const REFINE: [[Nodes; 4]; 2] = {
    let mut refine = [[[0.0; 4]; 4]; 2];
    let mut half = 0;
    while half < 2 {
        let mut j = 0;
        while j < 4 {
            let mut i = 0;
            while i < 4 {
                let (mut value, mut m) = (1.0, 0);
                while m < 4 {
                    if m != j {
                        value *= (FINE_C[half][i] - C[m]) / (C[j] - C[m]);
                    }
                    m += 1;
                }
                refine[half][j][i] = value;
                i += 1;
            }
            j += 1;
        }
        half += 1;
    }
    refine
};

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::Field;
    use crate::simd::{Simd, portable::Portable};

    fn mul(m: &[Nodes; 4], x: Nodes) -> Nodes {
        Portable::new(x).columns(m).to_array()
    }

    fn power(x: f64, n: i32) -> f64 {
        x.powi(n)
    }

    /// `B(8)`, `C(4)`: the order conditions that make the method Gauss's.
    #[test]
    fn quadrature_and_stage_conditions() {
        for k in 0..8 {
            let q: f64 = (0..4).map(|i| B[i] * power(C[i], k)).sum();
            assert!((q - 1.0 / f64::from(k + 1)).abs() < 1e-15, "quadrature degree {k}");
        }
        for i in 0..4 {
            for k in 0..4 {
                let q: f64 = (0..4).map(|j| A[j][i] * power(C[j], k)).sum();
                let exact = power(C[i], k + 1) / f64::from(k + 1);
                assert!((q - exact).abs() < 1e-15, "stage {i}, degree {k}");
            }
        }
    }

    /// The fine rule integrates what it should, and the cubic through four values is that cubic.
    #[test]
    fn the_fine_rule_is_exact_and_so_is_the_refinement() {
        for k in 0..16 {
            let q: f64 = (0..8).map(|i| FINE_B[i / 4][i % 4] * power(FINE_C[i / 4][i % 4], k)).sum();
            assert!((q - 1.0 / f64::from(k + 1)).abs() < 1e-15, "degree {k}");
        }
        for k in 0..4 {
            for (matrix, nodes) in REFINE.iter().zip(FINE_C) {
                for (value, c) in mul(matrix, C.map(|c| power(c, k))).iter().zip(nodes) {
                    assert!((value - power(c, k)).abs() < 1e-14, "degree {k} at {c}");
                }
            }
        }
    }

    /// `B A + Aᵀ B = b bᵀ`: the identity behind the energy balance and the uniqueness proof.
    #[test]
    fn algebraic_stability_is_an_equality() {
        for i in 0..4 {
            for j in 0..4 {
                let m = B[i] * A[j][i] + B[j] * A[i][j] - B[i] * B[j];
                assert!(m.abs() < 1e-16, "entry {i}, {j}: {m:e}");
            }
        }
    }

    /// `Σ_j |b_j − a_ij| ≤ c₄` and `Σ_j |a_ij| ≤ c₄`: the constant in the output bound.
    #[test]
    fn row_sums_stay_below_the_last_node() {
        for i in 0..4 {
            let left: f64 = (0..4).map(|j| A[j][i].abs()).sum();
            let right: f64 = (0..4).map(|j| (B[j] - A[j][i]).abs()).sum();
            assert!(left <= C[3] + 1e-15 && right <= C[3] + 1e-15, "row {i}");
        }
    }

    /// `Σ b_i (Σ_j a_ij w_j)² ≤ a² Σ b_i w_i²` for every `w`, with `a = 2/π`, the norm of
    /// integration itself: the constant in `loop_unique`. It holds because the difference is a
    /// positive definite form, which Cholesky's pivots show.
    #[test]
    fn integration_shrinks_by_two_over_pi() {
        let mut form = [[0.0; 4]; 4];
        for i in 0..4 {
            for j in 0..4 {
                form[i][j] = -(0..4).map(|k| A[i][k] * B[k] * A[j][k]).sum::<f64>();
            }
            form[i][i] += B[i] * std::f64::consts::FRAC_2_PI.powi(2);
        }
        for p in 0..4 {
            assert!(form[p][p] > 1e-6, "pivot {p}: {:e}", form[p][p]);
            for i in p + 1..4 {
                for j in p + 1..4 {
                    form[i][j] -= form[i][p] * form[p][j] / form[p][p];
                }
            }
        }
    }

    #[test]
    fn eigen_coordinates_diagonalise_the_tableau() {
        for column in 0..4 {
            let mut e = [0.0; 4];
            e[column] = 1.0;
            let z = mul(&INTO_EIGEN, e);
            let back = mul(&FROM_EIGEN, z);
            let mut w = [0.0; 4];
            for p in 0..2 {
                w[p] = LAMBDA_RE[p] * z[p] - LAMBDA_IM[p] * z[p + 2];
                w[p + 2] = LAMBDA_RE[p] * z[p + 2] + LAMBDA_IM[p] * z[p];
            }
            let a = mul(&FROM_EIGEN, w);
            for row in 0..4 {
                assert!((back[row] - e[row]).abs() < 2e-14, "inverse, {row}, {column}");
                assert!((a[row] - A[column][row]).abs() < 2e-14, "A, {row}, {column}");
            }
        }
    }

    #[test]
    fn trajectory_continuation_and_end_value_are_exact_for_polynomials() {
        for k in 0..5 {
            let v: Nodes = C.map(|c| power(c, k));
            let start = power(0.0, k);
            let end = start + Portable::new(v).dot(&END);
            assert!((end - 1.0).abs() < 1e-14 || k == 0 && (end - 1.0).abs() < 1e-14);
            for i in 0..4 {
                let next = power(1.0 + C[i], k);
                let quartic: f64 =
                    CONTINUE[0][i] * start + (0..4).map(|j| CONTINUE[j + 1][i] * v[j]).sum::<f64>();
                assert!((quartic - next).abs() < 3e-12, "quartic, degree {k}");
            }
        }
    }

    #[test]
    fn moments_of_a_cubic_are_exact() {
        // y = P₀ + 2 P₁ + 3 P₂ + 4 P₃ has moments d + 1 over 2d + 1
        let y = C.map(|c| {
            let x = 2.0 * c - 1.0;
            1.0 + 2.0 * x + 1.5 * (3.0 * x * x - 1.0) + 2.0 * (5.0 * x * x * x - 3.0 * x)
        });
        let m = mul(&TO_MOMENTS, y);
        for (d, m) in m.iter().enumerate() {
            let exact = (d + 1) as f64 / (2 * d + 1) as f64;
            assert!((m - exact).abs() < 1e-14, "moment {d}");
        }
    }
}
