/-
The check that every step of the EXCO filter has to pass (`src/check.rs`, `src/series.rs`), and the proof
that what passes it is right. Lean 4.37.1 and Mathlib v4.37.1.

A step gives a curve for each capacitor's voltage, a quartic. The code puts the curves into the circuit's
equations and works with power series from there:

1. the series of `tanh u` from that of `u`, with a bound on what it leaves out (`IsTanh.close`);
2. how far a curve's slope is from the current that the series give, and what that adds up to on the way
   through the step (`abs_swept_le`);
3. how the errors of the poles feed on each other, round the loop too (`errors_below_lines`).

`Check.step_is_accurate` puts them together: at every instant of a step that passes, every voltage is
within the bound of the circuit's exact solution. It holds for any curves, so it does not matter how the
solver found them. The theorems are about real numbers; `README.md` says what they do not cover.
-/
module

public import ExcoProofs
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

open Finset Set

namespace Exco

/-! ## Power series over a step -/

/-- The step: its start is -1, its end 1. -/
abbrev Span : Set ℝ := Icc (-1) 1

theorem abs_le_one {z : ℝ} (hz : z ∈ Span) : |z| ≤ 1 := abs_le.2 hz

/-- The polynomial with the first `n` coefficients of `a`. -/
def poly (n : ℕ) (a : ℕ → ℝ) (z : ℝ) : ℝ := ∑ i ∈ range n, a i * z ^ i

/-- The sum of the sizes of the first `n` coefficients. -/
def size₁ (n : ℕ) (a : ℕ → ℝ) : ℝ := ∑ i ∈ range n, |a i|

/-- What a product of two polynomials has in the powers from `m` up, at most. -/
def over (n k m : ℕ) (a b : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range n, ∑ j ∈ range k, if m ≤ i + j then |a i| * |b j| else 0

theorem size₁_nonneg (n : ℕ) (a : ℕ → ℝ) : 0 ≤ size₁ n a := sum_nonneg fun _ _ => abs_nonneg _

theorem over_nonneg (n k m : ℕ) (a b : ℕ → ℝ) : 0 ≤ over n k m a b :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity

theorem abs_poly_le (n : ℕ) (a : ℕ → ℝ) {z : ℝ} (hz : |z| ≤ 1) : |poly n a z| ≤ size₁ n a := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hz)

/-- A product of two polynomials, cut off at the power `m`. -/
theorem abs_product_sub_le {n k m : ℕ} (hn : m ≤ n) (hk : m ≤ k) (a b : ℕ → ℝ) {z : ℝ} (hz : |z| ≤ 1) :
    |poly n a z * poly k b z - poly m (fun i => ∑ j ∈ range (i + 1), a j * b (i - j)) z|
      ≤ over n k m a b * |z| ^ m := by
  have low : poly m (fun i => ∑ j ∈ range (i + 1), a j * b (i - j)) z
      = ∑ i ∈ range n, ∑ j ∈ range k, if m ≤ i + j then 0 else a i * z ^ i * (b j * z ^ j) := by
    have e : poly m (fun i => ∑ j ∈ range (i + 1), a j * b (i - j)) z
        = ∑ i ∈ range m, ∑ j ∈ range (i + 1), a j * z ^ j * (b (i - j) * z ^ (i - j)) := by
      refine sum_congr rfl fun i _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun j hj => ?_
      have : z ^ i = z ^ j * z ^ (i - j) := by
        rw [← pow_add]; congr 1; have := mem_range.1 hj; omega
      rw [this]; ring
    rw [e, sum_range_diag_flip m fun i j => a i * z ^ i * (b j * z ^ j)]
    rw [← sum_subset (range_mono hn)]
    · refine sum_congr rfl fun i hi => ?_
      have hi := mem_range.1 hi
      rw [← sum_subset (range_mono (show m - i ≤ k by omega))]
      · refine sum_congr rfl fun j hj => ?_
        have := mem_range.1 hj
        rw [ite_eq_right (by omega)]
      · intro j _ hj
        have : ¬ j < m - i := fun h => hj (mem_range.2 h)
        rw [ite_eq_left (by omega)]
    · intro i _ hi
      have : ¬ i < m := fun h => hi (mem_range.2 h)
      exact sum_eq_zero fun j _ => by rw [ite_eq_left (by omega)]
  have all : poly n a z * poly k b z = ∑ i ∈ range n, ∑ j ∈ range k, a i * z ^ i * (b j * z ^ j) := by
    rw [poly, poly, sum_mul_sum]
  rw [all, low, ← sum_sub_distrib, over, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  split_ifs with h
  · rw [sub_zero, show a i * z ^ i * (b j * z ^ j) = a i * b j * z ^ (i + j) by ring, abs_mul, abs_mul,
      abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (abs_nonneg _) hz h) (by positivity)
  · simp

/-- The coefficients of the derivative. -/
def rate (a : ℕ → ℝ) (i : ℕ) : ℝ := (i + 1) * a (i + 1)

theorem hasDerivAt_poly (n : ℕ) (a : ℕ → ℝ) (z : ℝ) :
    HasDerivAt (poly n a) (poly (n - 1) (rate a) z) z := by
  have h : HasDerivAt (poly n a) (∑ i ∈ range n, a i * (i * z ^ (i - 1))) z := by
    unfold poly
    exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pow i z).const_mul (a i)
  convert h using 1
  cases n with
  | zero => simp [poly]
  | succ n =>
    rw [sum_range_succ', Nat.add_sub_cancel]
    simp only [poly, rate, Nat.cast_add, Nat.cast_one, CharP.cast_eq_zero, zero_mul, mul_zero, add_zero,
      Nat.add_sub_cancel]
    exact sum_congr rfl fun i _ => by ring

theorem continuous_poly (n : ℕ) (a : ℕ → ℝ) : Continuous (poly n a) :=
  continuous_iff_continuousAt.2 fun z => (hasDerivAt_poly n a z).continuousAt

/-! ## The series of a saturator -/

/-- Growth of an error whose rate is at most `c` times itself plus `ρ zⁿ`. -/
theorem error_growth {f f' : ℝ → ℝ} {c ρ δ : ℝ} {n : ℕ} (hc : 0 ≤ c) (hρ : 0 ≤ ρ) (h0 : |f 0| ≤ δ)
    (hf : ∀ z ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' z) z)
    (h : ∀ z ∈ Icc (0 : ℝ) 1, |f' z| ≤ c * |f z| + ρ * z ^ n) :
    ∀ z ∈ Icc (0 : ℝ) 1, |f z| ≤ (δ + ρ / (n + 1)) * Real.exp c := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h0
  intro z hz
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- a little room makes the comparison strict
  obtain ⟨κ, hκ, hκε⟩ : ∃ κ > 0, κ * 2 * Real.exp c ≤ ε :=
    ⟨ε / (2 * Real.exp c), by positivity, by field_simp; exact le_rfl⟩
  let B : ℝ → ℝ := fun z => (δ + κ * (1 + z) + ρ / (n + 1) * z ^ (n + 1)) * Real.exp (c * z)
  let B' : ℝ → ℝ := fun z =>
    (κ + ρ * z ^ n) * Real.exp (c * z)
      + (δ + κ * (1 + z) + ρ / (n + 1) * z ^ (n + 1)) * (Real.exp (c * z) * c)
  have hB : ∀ z, HasDerivAt B (B' z) z := by
    intro z
    have h1 : HasDerivAt (fun z : ℝ => δ + κ * (1 + z) + ρ / (n + 1) * z ^ (n + 1)) (κ + ρ * z ^ n) z := by
      have a := ((hasDerivAt_id z).const_add 1).const_mul κ
      have b := (hasDerivAt_pow (n + 1) z).const_mul (ρ / (n + 1))
      refine ((a.const_add δ).add b).congr_deriv ?_
      rw [Nat.add_sub_cancel]
      push_cast
      field_simp
    have h2 : HasDerivAt (fun z : ℝ => Real.exp (c * z)) (Real.exp (c * z) * c) z := by
      simpa using ((hasDerivAt_id z).const_mul c).exp
    exact h1.mul h2
  have key : |f z| ≤ B z := by
    refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary (f := f) (f' := f') (a := 0) (b := 1)
      (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hf x (Ico_subset_Icc_self hx)).hasDerivWithinAt) ?_ hB ?_ hz
    · simp only [B, Real.norm_eq_abs, mul_zero, Real.exp_zero, mul_one, add_zero]
      have : (0 : ℝ) ^ (n + 1) = 0 := by simp
      rw [this]; linarith
    · intro x hx hfx
      rw [Real.norm_eq_abs] at hfx ⊢
      refine (h x (Ico_subset_Icc_self hx)).trans_lt ?_
      have he : 1 ≤ Real.exp (c * x) := Real.one_le_exp (mul_nonneg hc hx.1)
      have hx' : 0 ≤ ρ * x ^ n := mul_nonneg hρ (pow_nonneg hx.1 n)
      rw [hfx]
      simp only [B, B']
      nlinarith [mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ κ + ρ * x ^ n)]
  refine key.trans ?_
  have hz1 : z ^ (n + 1) ≤ 1 := pow_le_one₀ hz.1 hz.2
  have he : Real.exp (c * z) ≤ Real.exp c := Real.exp_le_exp.2 (mul_le_of_le_one_right hc hz.2)
  have hr : 0 ≤ ρ / (n + 1) := by positivity
  have h1 : δ + κ * (1 + z) + ρ / (n + 1) * z ^ (n + 1) ≤ δ + κ * 2 + ρ / (n + 1) := by
    nlinarith [hz.2, mul_le_mul_of_nonneg_left hz1 hr]
  have h2 : B z ≤ (δ + κ * 2 + ρ / (n + 1)) * Real.exp c :=
    mul_le_mul h1 he (Real.exp_pos _).le (by positivity)
  nlinarith [Real.exp_pos c]

theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hc := (Real.cosh_pos x).ne'
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc
  have e : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [e]
  refine h.congr_deriv ?_
  field_simp

/-- What the code computes for a saturator: the series `t` of `tanh u` from that of `u`, by
`t' = (1 − t²) u'`, with `q` the series of `1 − t²`. `δ` is what its `tanh` may be wrong by. -/
structure IsTanh (n : ℕ) (u t q : ℕ → ℝ) (δ : ℝ) : Prop where
  first : |t 0 - Real.tanh (u 0)| ≤ δ
  slope : ∀ i < n - 1, q i = (if i = 0 then 1 else 0) - ∑ j ∈ range (i + 1), t j * t (i - j)
  next : ∀ i < n - 1, rate t i = ∑ j ∈ range (i + 1), q j * rate u (i - j)

/-- How far the series of a saturator strays from it. -/
noncomputable def strays (n : ℕ) (u t q : ℕ → ℝ) (δ g : ℝ) : ℝ :=
  (δ + (size₁ (n - 1) (rate u) * over n n (n - 1) t t + over (n - 1) (n - 1) (n - 1) q (rate u)) / n) * g

/-- **The series of a saturator** is as close to `tanh` as `strays` says, anywhere in the step. -/
theorem IsTanh.close {n : ℕ} (hn : 0 < n) {u t q : ℕ → ℝ} {δ g : ℝ} (h : IsTanh n u t q δ)
    (hg : Real.exp ((1 + size₁ n t) * size₁ (n - 1) (rate u)) ≤ g) {z : ℝ} (hz : z ∈ Span) :
    |poly n t z - Real.tanh (poly n u z)| ≤ strays n u t q δ g := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at *
  set l := size₁ n (rate u) with hl
  set ρ := l * over (n + 1) (n + 1) n t t + over n n n q (rate u) with hρ
  have hl0 : 0 ≤ l := size₁_nonneg _ _
  have hρ0 : 0 ≤ ρ := add_nonneg (mul_nonneg hl0 (over_nonneg _ _ _ _ _)) (over_nonneg _ _ _ _ _)
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h.first
  let c := (1 + size₁ (n + 1) t) * l
  have hc : 0 ≤ c := mul_nonneg (by linarith [size₁_nonneg (n + 1) t]) hl0
  let f : ℝ → ℝ := fun z => poly (n + 1) t z - Real.tanh (poly (n + 1) u z)
  let f' : ℝ → ℝ := fun z => poly n (rate t) z - (1 - Real.tanh (poly (n + 1) u z) ^ 2) * poly n (rate u) z
  have hf : ∀ z, HasDerivAt f (f' z) z := fun z =>
    (hasDerivAt_poly (n + 1) t z).sub ((hasDerivAt_tanh _).comp z (hasDerivAt_poly (n + 1) u z))
  -- the series misses its own equation only in the highest powers
  have miss : ∀ z, |z| ≤ 1 → |poly n (rate t) z - (1 - poly (n + 1) t z ^ 2) * poly n (rate u) z| ≤ ρ * |z| ^ n := by
    intro z hz
    have square := abs_product_sub_le (n := n + 1) (k := n + 1) (m := n) (by omega) (by omega) t t hz
    have product := abs_product_sub_le (n := n) (k := n) (m := n) le_rfl le_rfl q (rate u) hz
    have eq : poly n q z = (if n = 0 then 0 else 1) - poly n (fun i => ∑ j ∈ range (i + 1), t j * t (i - j)) z := by
      have : poly n q z = poly n (fun i => (if i = 0 then 1 else 0)
          - ∑ j ∈ range (i + 1), t j * t (i - j)) z :=
        sum_congr rfl fun i hi => by rw [h.slope i (mem_range.1 hi)]
      rw [this]
      simp only [poly, sub_mul, sum_sub_distrib]
      congr 1
      cases n with
      | zero => simp
      | succ n => rw [sum_range_succ']; simp
    have et : poly n (rate t) z = poly n (fun i => ∑ j ∈ range (i + 1), q j * rate u (i - j)) z :=
      sum_congr rfl fun i hi => by rw [h.next i (mem_range.1 hi)]
    rw [et]
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp [poly, hρ, hl, size₁, over]
    rw [ite_eq_right hpos.ne'] at eq
    set S := poly n (fun i => ∑ j ∈ range (i + 1), t j * t (i - j)) z
    set P := poly n (fun i => ∑ j ∈ range (i + 1), q j * rate u (i - j)) z
    have hu := abs_poly_le n (rate u) hz
    calc |P - (1 - poly (n + 1) t z ^ 2) * poly n (rate u) z|
        = |(poly (n + 1) t z * poly (n + 1) t z - S) * poly n (rate u) z
            - (poly n q z * poly n (rate u) z - P)| := by rw [eq]; congr 1; ring
      _ ≤ |poly (n + 1) t z * poly (n + 1) t z - S| * |poly n (rate u) z|
            + |poly n q z * poly n (rate u) z - P| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul]
      _ ≤ over (n + 1) (n + 1) n t t * |z| ^ n * l + over n n n q (rate u) * |z| ^ n := by
          refine add_le_add (mul_le_mul square hu (abs_nonneg _) ?_) product
          exact mul_nonneg (over_nonneg _ _ _ _ _) (by positivity)
      _ = ρ * |z| ^ n := by rw [hρ]; ring
  have hbound : ∀ z, |z| ≤ 1 → |f' z| ≤ c * |f z| + ρ * |z| ^ n := by
    intro z hz
    have e : f' z = (poly n (rate t) z - (1 - poly (n + 1) t z ^ 2) * poly n (rate u) z)
        - (poly (n + 1) t z + Real.tanh (poly (n + 1) u z)) * poly n (rate u) z * f z := by
      simp only [f, f']; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [add_comm]
    refine add_le_add ?_ (miss z hz)
    rw [abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine mul_le_mul ?_ (abs_poly_le n (rate u) hz) (abs_nonneg _) (by linarith [size₁_nonneg (n + 1) t])
    refine (abs_add_le _ _).trans ?_
    linarith [abs_poly_le (n + 1) t hz, (abs_tanh_lt_one (poly (n + 1) u z)).le]
  have start : |f 0| ≤ δ := by
    have e : ∀ a : ℕ → ℝ, poly (n + 1) a 0 = a 0 := fun a => by simp [poly, sum_range_succ']
    simpa [f, e] using h.first
  have finish : (δ + ρ / (n + 1)) * Real.exp c ≤ strays (n + 1) u t q δ g := by
    simp only [strays, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    exact mul_le_mul_of_nonneg_left hg (by positivity)
  refine le_trans ?_ finish
  rcases le_total 0 z with h0 | h0
  · refine error_growth hc hρ0 start (fun z _ => hf z) (fun z hz => ?_) z ⟨h0, hz.2⟩
    have := hbound z (abs_le.2 ⟨by linarith [hz.1], hz.2⟩)
    rwa [abs_of_nonneg hz.1] at this
  · have back := error_growth (n := n) (f := fun z => f (-z)) (f' := fun z => -f' (-z)) hc hρ0 (by simpa using start)
      (fun z _ => ((hf (-z)).comp z (hasDerivAt_neg z)).congr_deriv (by ring)) (fun z hz => ?_) (-z)
      ⟨by linarith, by linarith [hz.1]⟩
    · simpa using back
    · have := hbound (-z) (abs_le.2 ⟨by linarith [hz.2], by linarith [hz.1]⟩)
      rwa [abs_neg, abs_of_nonneg hz.1, ← abs_neg (f' (-z))] at this

/-- The bound the code uses for the growth. -/
theorem exp_le_power {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp (8 * x) ≤ (1 + x + x ^ 2) ^ 8 := by
  have h := abs_le.1 (Real.abs_exp_sub_one_sub_id_le (abs_le.2 ⟨by linarith, h1⟩))
  calc Real.exp (8 * x) = Real.exp x ^ 8 := by rw [← Real.exp_natCast_mul]; norm_num
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [h.2]) 8

/-! ## What a mismatch adds up to -/

/-- Integrals from the step's start of `M zᵏ`, where `M` is the quartic with its roots at the four
nodes: the part of a mismatch that the method cannot see. -/
noncomputable def unseen : ℕ → ℝ → ℝ
  | 0, z => z ^ 5 / 5 - 2 * z ^ 3 / 7 + 3 * z / 35
  | 1, z => z ^ 6 / 6 - 3 * z ^ 4 / 14 + 3 * z ^ 2 / 70 + 1 / 210
  | _, z => z ^ 7 / 7 - 6 * z ^ 5 / 35 + z ^ 3 / 35

theorem unit_square {z : ℝ} (hz : z ∈ Span) : 0 ≤ z ^ 2 ∧ 0 ≤ 1 - z ^ 2 := by
  constructor
  · positivity
  · nlinarith [hz.1, hz.2]

theorem unseen_zero_le {z : ℝ} (hz : z ∈ Span) : |unseen 0 z| ≤ 0.019 := by
  obtain ⟨h0, h1⟩ := unit_square hz
  refine abs_le_of_sq_le_sq ?_ (by norm_num)
  have e : unseen 0 z ^ 2 = z ^ 2 * (1 - z ^ 2) ^ 2 * (z ^ 2 - 3 / 7) ^ 2 / 25 := by simp only [unseen]; ring
  rw [e]
  generalize z ^ 2 = u at *
  have h2 := mul_nonneg h0 h1
  nlinarith [mul_nonneg h1 (sq_nonneg (u - 0.1155)), mul_nonneg h0 (sq_nonneg (u - 0.1155)),
    mul_nonneg h1 (sq_nonneg ((u - 0.1155) * (u - 0.9))), mul_nonneg h0 (sq_nonneg ((u - 0.1155) * (u - 0.8))),
    mul_nonneg h0 (sq_nonneg ((u - 0.1155) * (u - 0.4))), mul_nonneg h1 (sq_nonneg ((u - 0.1155) * (u - 0.6)))]

theorem unseen_two_le {z : ℝ} (hz : z ∈ Span) : |unseen 2 z| ≤ 0.013 := by
  obtain ⟨h0, h1⟩ := unit_square hz
  refine abs_le_of_sq_le_sq ?_ (by norm_num)
  have e : unseen 2 z ^ 2 = (z ^ 2) ^ 3 * (1 - z ^ 2) ^ 2 * (z ^ 2 - 1 / 5) ^ 2 / 49 := by simp only [unseen]; ring
  rw [e]
  generalize z ^ 2 = u at *
  have h2 := mul_nonneg h0 h1
  nlinarith [mul_nonneg h1 (sq_nonneg (u - 0.7415)), mul_nonneg h0 (sq_nonneg (u - 0.7415)),
    mul_nonneg h1 (sq_nonneg ((u - 0.7415) * u)), mul_nonneg h0 (sq_nonneg ((u - 0.7415) * u)),
    mul_nonneg h1 (sq_nonneg ((u - 0.7415) * u ^ 2)), mul_nonneg h0 (sq_nonneg ((u - 0.7415) * u ^ 2)),
    mul_nonneg h0 (sq_nonneg ((u - 0.7415) * (u - 1))), mul_nonneg h0 (sq_nonneg ((u - 0.7415) * u * (u - 1)))]

theorem unseen_one_le {z : ℝ} (hz : z ∈ Span) : |unseen 1 z| ≤ 0.0135 := by
  obtain ⟨h0, h1⟩ := unit_square hz
  have e : unseen 1 z = (z ^ 2) ^ 3 / 6 - 3 * (z ^ 2) ^ 2 / 14 + 3 * z ^ 2 / 70 + 1 / 210 := by
    simp only [unseen]; ring
  rw [e]
  generalize z ^ 2 = u at *
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg h1 (sq_nonneg (u - 0.74)), mul_nonneg h0 (sq_nonneg (u - 0.74))]
  · nlinarith [mul_nonneg h1 (sq_nonneg (u - 0.115)), mul_nonneg h0 (sq_nonneg (u - 0.115))]

/-- What the code does with a mismatch `m` of degree 6: it divides it by `M`. These are the
quotient's coefficients, -/
noncomputable def quotient (m : ℕ → ℝ) : ℕ → ℝ
  | 0 => m 4 + 6 / 7 * m 6
  | 1 => m 5
  | _ => m 6

/-- and these the remainder's, which show what the iteration has left. -/
noncomputable def remainder (m : ℕ → ℝ) : ℕ → ℝ
  | 0 => m 0 - 3 / 35 * quotient m 0
  | 1 => m 1 - 3 / 35 * quotient m 1
  | 2 => m 2 + 6 / 7 * quotient m 0 - 3 / 35 * quotient m 2
  | _ => m 3 + 6 / 7 * quotient m 1

/-- The most that a mismatch adds up to on the way through the step. -/
noncomputable def drift (m : ℕ → ℝ) : ℝ :=
  0.019 * |quotient m 0| + 0.0135 * |quotient m 1| + 0.013 * |quotient m 2|
    + (2 * |remainder m 0| + 1 / 2 * |remainder m 1| + 2 / 3 * |remainder m 2| + 1 / 4 * |remainder m 3|)

/-- The integral of the polynomial `m` from the step's start. -/
noncomputable def swept (m : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∑ i ∈ range 7, m i * ((z ^ (i + 1) - (-1) ^ (i + 1)) / (i + 1))

theorem swept_start (m : ℕ → ℝ) : swept m (-1) = 0 := by simp [swept]

theorem hasDerivAt_swept (m : ℕ → ℝ) (z : ℝ) : HasDerivAt (swept m) (poly 7 m z) z := by
  refine HasDerivAt.fun_sum fun i _ => ?_
  have h := (((hasDerivAt_pow (i + 1) z).sub_const ((-1) ^ (i + 1))).div_const ((i : ℝ) + 1)).const_mul (m i)
  refine h.congr_deriv ?_
  have : (i : ℝ) + 1 ≠ 0 := by positivity
  rw [Nat.add_sub_cancel]; push_cast; field_simp

theorem abs_swept_le (m : ℕ → ℝ) {z : ℝ} (hz : z ∈ Span) : |swept m z| ≤ drift m := by
  have e : swept m z = quotient m 0 * unseen 0 z + quotient m 1 * unseen 1 z + quotient m 2 * unseen 2 z
      + (remainder m 0 * (z + 1) + remainder m 1 * ((z ^ 2 - 1) / 2)
      + remainder m 2 * ((z ^ 3 + 1) / 3) + remainder m 3 * ((z ^ 4 - 1) / 4)) := by
    simp only [swept, sum_range_succ, range_zero, sum_empty, quotient, remainder, unseen]
    push_cast
    ring
  obtain ⟨h0, h1⟩ := unit_square hz
  have times : ∀ {a b c : ℝ}, |b| ≤ c → |a * b| ≤ c * |a| := fun {a b c} h => by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  have r0 : |z + 1| ≤ 2 := abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have r1 : |(z ^ 2 - 1) / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have r2 : |(z ^ 3 + 1) / 3| ≤ 2 / 3 := by
    have := abs_le.1 (show |z ^ 3| ≤ 1 by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_le_one hz))
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have r3 : |(z ^ 4 - 1) / 4| ≤ 1 / 4 := by
    have h4 : 0 ≤ z ^ 4 ∧ z ^ 4 ≤ 1 := ⟨by positivity, by nlinarith⟩
    exact abs_le.2 ⟨by linarith [h4.1], by linarith [h4.2]⟩
  rw [e, drift]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    exacts [times (unseen_zero_le hz), times (unseen_one_le hz), times (unseen_two_le hz)]
  · refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ?_ ?_)) ?_)) ?_)
    exacts [times r0, times r1, times r2, times r3]

/-! ## Functions along a step, as the code holds them -/

/-- A polynomial, and what it may be wrong by. -/
structure Series where
  c : ℕ → ℝ
  r : ℝ

/-- A control over the step: its value in the middle, and half its change. -/
structure Line where
  mid : ℝ
  half : ℝ

/-- The control at one instant. -/
def Line.at (l : Line) (z : ℝ) : ℝ := l.mid + l.half * z

/-- The most that it comes to. -/
def Line.most (l : Line) : ℝ := |l.mid| + |l.half|

theorem Line.abs_at_le (l : Line) {z : ℝ} (hz : z ∈ Span) : |l.at z| ≤ l.most := by
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_le_one hz)

theorem Line.most_nonneg (l : Line) : 0 ≤ l.most := add_nonneg (abs_nonneg _) (abs_nonneg _)

namespace Series

/-- The series holds the function `f`. -/
def Holds (a : Series) (f : ℝ → ℝ) : Prop := ∀ z ∈ Span, |f z - poly 7 a.c z| ≤ a.r

/-- An exact polynomial. -/
def exact (c : ℕ → ℝ) : Series := ⟨c, 0⟩

/-- `k a + b` -/
def plus (k : ℝ) (a b : Series) : Series := ⟨fun i => k * a.c i + b.c i, |k| * a.r + b.r⟩

/-- `k a + x` with a number `x` -/
def shifted (k : ℝ) (a : Series) (x : ℝ) : Series :=
  ⟨fun i => k * a.c i + if i = 0 then x else 0, |k| * a.r⟩

/-- `a` times a control. The highest power is dropped and counted as an error. -/
def ramped (a : Series) (l : Line) : Series :=
  ⟨fun i => l.mid * a.c i + if i = 0 then 0 else l.half * a.c (i - 1), l.most * a.r + |l.half * a.c 6|⟩

theorem holds_exact (c : ℕ → ℝ) : (exact c).Holds (poly 7 c) := fun z _ => by simp [exact]

theorem Holds.plus {a b : Series} {f g : ℝ → ℝ} (ha : a.Holds f) (hb : b.Holds g) (k : ℝ) :
    (plus k a b).Holds fun z => k * f z + g z := fun z hz => by
  have e : poly 7 (Series.plus k a b).c z = k * poly 7 a.c z + poly 7 b.c z := by
    simp only [poly, Series.plus, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e, show k * f z + g z - (k * poly 7 a.c z + poly 7 b.c z)
    = k * (f z - poly 7 a.c z) + (g z - poly 7 b.c z) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ (hb z hz))
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (ha z hz) (abs_nonneg _)

theorem Holds.shifted {a : Series} {f : ℝ → ℝ} (ha : a.Holds f) (k x : ℝ) :
    (shifted k a x).Holds fun z => k * f z + x := fun z hz => by
  have e : poly 7 (Series.shifted k a x).c z = k * poly 7 a.c z + x := by
    simp only [poly, Series.shifted, add_mul, sum_add_distrib, mul_sum]
    congr 1
    · exact sum_congr rfl fun i _ => by ring
    · simp
  rw [e, show k * f z + x - (k * poly 7 a.c z + x) = k * (f z - poly 7 a.c z) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_left (ha z hz) (abs_nonneg _)

theorem Holds.ramped {a : Series} {f : ℝ → ℝ} (ha : a.Holds f) (l : Line) :
    (ramped a l).Holds fun z => l.at z * f z := fun z hz => by
  have e : poly 7 (Series.ramped a l).c z = l.at z * poly 7 a.c z - l.half * a.c 6 * z ^ 7 := by
    simp only [poly, Series.ramped, Line.at, sum_range_succ, range_zero, sum_empty]
    norm_num
    ring
  rw [e, show l.at z * f z - (l.at z * poly 7 a.c z - l.half * a.c 6 * z ^ 7)
    = l.at z * (f z - poly 7 a.c z) + l.half * a.c 6 * z ^ 7 by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul (l.abs_at_le hz) (ha z hz) (abs_nonneg _) l.most_nonneg
  · rw [abs_mul _ (z ^ 7), abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_le_one hz))

theorem Holds.congr {a : Series} {f g : ℝ → ℝ} (ha : a.Holds f) (h : ∀ z ∈ Span, g z = f z) : a.Holds g :=
  fun z hz => by rw [h z hz]; exact ha z hz

end Series

theorem abs_tanh_sub_le (x y : ℝ) : |Real.tanh x - Real.tanh y| ≤ |x - y| := by
  have h := tanh_firm x y
  rcases eq_or_ne (Real.tanh x - Real.tanh y) 0 with h0 | h0
  · rw [h0, abs_zero]; exact abs_nonneg _
  · refine le_of_mul_le_mul_left ?_ (abs_pos.2 h0)
    rw [← abs_mul, ← abs_mul, ← sq, abs_of_nonneg (sq_nonneg _)]
    exact h.trans (le_abs_self _)

/-- An eighth of the exponent with which errors grow along a series. -/
noncomputable def steepness (u t : ℕ → ℝ) : ℝ := (1 + size₁ 7 t) * size₁ 6 (rate u) / 8

/-- The bound that the code uses for that growth. -/
noncomputable def growth (u t : ℕ → ℝ) : ℝ := (1 + steepness u t + steepness u t ^ 2) ^ 8

/-- The code turns a step down if this does not hold. -/
def Mild (u t : ℕ → ℝ) : Prop := steepness u t ≤ 1

theorem Mild.growth_ge {u t : ℕ → ℝ} (h : Mild u t) :
    Real.exp ((1 + size₁ 7 t) * size₁ 6 (rate u)) ≤ growth u t := by
  have h0 : 0 ≤ steepness u t :=
    div_nonneg (mul_nonneg (by linarith [size₁_nonneg 7 t]) (size₁_nonneg _ _)) (by norm_num)
  have := exp_le_power h0 h
  rwa [show 8 * steepness u t = (1 + size₁ 7 t) * size₁ 6 (rate u) by rw [steepness]; ring] at this

/-- **A saturator** applied to what a series holds. -/
theorem Series.Holds.tanh {u : Series} {f : ℝ → ℝ} (hu : u.Holds f) {t q : ℕ → ℝ} {δ : ℝ}
    (h : IsTanh 7 u.c t q δ) (hg : Mild u.c t) :
    (Series.mk t (strays 7 u.c t q δ (growth u.c t) + u.r)).Holds fun z => Real.tanh (f z) := fun z hz => by
  have h1 := h.close (by norm_num) hg.growth_ge hz
  have h2 := abs_tanh_sub_le (f z) (poly 7 u.c z)
  have h3 := hu z hz
  rw [abs_sub_comm] at h1
  calc |Real.tanh (f z) - poly 7 t z|
      ≤ |Real.tanh (f z) - Real.tanh (poly 7 u.c z)| + |Real.tanh (poly 7 u.c z) - poly 7 t z| := abs_sub_le _ _ _
    _ ≤ u.r + strays 7 u.c t q δ (growth u.c t) := add_le_add (h2.trans h3) h1
    _ = _ := add_comm _ _

/-- What the code computes for a loop without a low-pass, `y + k tanh y = x`: the series `b` of `y`
and `t` of `tanh y`. `miss` is what is left of the equation in the middle of the step. -/
structure IsLoop (x : ℕ → ℝ) (k : Line) (b t q : ℕ → ℝ) (δ miss : ℝ) : Prop where
  saturates : IsTanh 7 b t q δ
  first : |b 0 + k.mid * t 0 - x 0| ≤ miss
  next : ∀ i < 6, b (i + 1) + k.mid * t (i + 1) + k.half * t i = x (i + 1)

/-- In `y + k tanh y = x`, both parts of the left side move no further than `x`. -/
theorem loop_parts_le {k a b : ℝ} (hk : 0 ≤ k) :
    |a - b| ≤ |a + k * Real.tanh a - (b + k * Real.tanh b)| ∧
      |k * Real.tanh a - k * Real.tanh b| ≤ |a + k * Real.tanh a - (b + k * Real.tanh b)| := by
  have h := tanh_firm a b
  have same : 0 ≤ (a - b) * (k * Real.tanh a - k * Real.tanh b) := by
    have : 0 ≤ (Real.tanh a - Real.tanh b) * (a - b) := (sq_nonneg _).trans h
    nlinarith [mul_nonneg hk this]
  have e : a + k * Real.tanh a - (b + k * Real.tanh b) = (a - b) + (k * Real.tanh a - k * Real.tanh b) := by ring
  rw [e]
  generalize a - b = p at *
  generalize k * Real.tanh a - k * Real.tanh b = q at *
  exact ⟨sq_le_sq.1 (by nlinarith [sq_nonneg q]), sq_le_sq.1 (by nlinarith [sq_nonneg p])⟩

theorem Series.Holds.loop {x : Series} {f y : ℝ → ℝ} (hx : x.Holds f) {k : Line} {b t q : ℕ → ℝ} {δ miss : ℝ}
    (hk : ∀ z ∈ Span, 0 ≤ k.at z) (h : IsLoop x.c k b t q δ miss) (hg : Mild b t)
    (hy : ∀ z ∈ Span, y z + k.at z * Real.tanh (y z) = f z) :
    (Series.mk t (strays 7 b t q δ (growth b t) + (miss + |k.half * t 6|
      + k.most * strays 7 b t q δ (growth b t) + x.r))).Holds fun z => Real.tanh (y z) := fun z hz => by
  set own := strays 7 b t q δ (growth b t)
  have h1 : |poly 7 t z - Real.tanh (poly 7 b z)| ≤ own := h.saturates.close (by norm_num) hg.growth_ge hz
  -- the equation, as the series solves it
  have left : |poly 7 b z + k.at z * poly 7 t z - poly 7 x.c z| ≤ miss + |k.half * t 6| := by
    have e : poly 7 b z + k.at z * poly 7 t z - poly 7 x.c z
        = (b 0 + k.mid * t 0 - x.c 0) + k.half * t 6 * z ^ 7 := by
      have n := h.next
      have := n 0 (by norm_num); have := n 1 (by norm_num); have := n 2 (by norm_num); have := n 3 (by norm_num)
      have := n 4 (by norm_num); have := n 5 (by norm_num)
      simp only [poly, Line.at, sum_range_succ, range_zero, sum_empty]
      norm_num at *
      linear_combination z * ‹b 1 + k.mid * t 1 + k.half * t 0 = x.c 1› + z ^ 2 * ‹b 2 + k.mid * t 2 + k.half * t 1 = x.c 2›
        + z ^ 3 * ‹b 3 + k.mid * t 3 + k.half * t 2 = x.c 3› + z ^ 4 * ‹b 4 + k.mid * t 4 + k.half * t 3 = x.c 4›
        + z ^ 5 * ‹b 5 + k.mid * t 5 + k.half * t 4 = x.c 5› + z ^ 6 * ‹b 6 + k.mid * t 6 + k.half * t 5 = x.c 6›
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add h.first ?_)
    rw [abs_mul _ (z ^ 7), abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_le_one hz))
  have near := (loop_parts_le (a := y z) (b := poly 7 b z) (hk z hz)).1
  rw [hy z hz] at near
  have far : |f z - (poly 7 b z + k.at z * Real.tanh (poly 7 b z))|
      ≤ miss + |k.half * t 6| + k.most * own + x.r := by
    have e : f z - (poly 7 b z + k.at z * Real.tanh (poly 7 b z))
        = (f z - poly 7 x.c z) + (k.at z * (poly 7 t z - Real.tanh (poly 7 b z))
          - (poly 7 b z + k.at z * poly 7 t z - poly 7 x.c z)) := by ring
    rw [e]
    have m : |k.at z * (poly 7 t z - Real.tanh (poly 7 b z))| ≤ k.most * own := by
      rw [abs_mul]; exact mul_le_mul (k.abs_at_le hz) h1 (abs_nonneg _) k.most_nonneg
    have := (abs_add_le (f z - poly 7 x.c z) _).trans (add_le_add (hx z hz) ((abs_sub
      (k.at z * (poly 7 t z - Real.tanh (poly 7 b z))) (poly 7 b z + k.at z * poly 7 t z - poly 7 x.c z)).trans (add_le_add m left)))
    linarith
  calc |Real.tanh (y z) - poly 7 t z|
      ≤ |Real.tanh (y z) - Real.tanh (poly 7 b z)| + |Real.tanh (poly 7 b z) - poly 7 t z| := abs_sub_le _ _ _
    _ ≤ (miss + |k.half * t 6| + k.most * own + x.r) + own :=
        add_le_add ((abs_tanh_sub_le _ _).trans (near.trans far)) (by rw [abs_sub_comm]; exact h1)
    _ = _ := add_comm _ _

/-! ## From the mismatch to the error -/

/-- Errors `Z` that feed on each other, by weights `Λ` that are linear and rise with every error,
stay below the straight lines from 0 to `C`, if those would. -/
theorem errors_below_lines {n : ℕ} {Z Z' : ℕ → ℝ → ℝ} {η a C : ℕ → ℝ} {Λ : ℕ → (ℕ → ℝ) → ℝ}
    (rises : ∀ p < n, ∀ e e' : ℕ → ℝ, (∀ q < n, e q ≤ e' q) → Λ p e ≤ Λ p e')
    (linear : ∀ p < n, ∀ (e e' : ℕ → ℝ) (t : ℝ), Λ p (fun q => e q + t * e' q) = Λ p e + t * Λ p e')
    (start : ∀ p < n, Z p (-1) = 0)
    (moves : ∀ p < n, ∀ z ∈ Span, HasDerivWithinAt (Z p) (Z' p z) Span z)
    (feeds : ∀ p < n, ∀ z ∈ Span, |Z' p z| ≤ (η p + Λ p fun q => a q + |Z q z|) / 2)
    (hC : ∀ p < n, 0 ≤ C p) (closes : ∀ p < n, η p + Λ p (fun q => a q + C q / 2) ≤ C p) :
    ∀ p < n, ∀ z ∈ Span, |Z p z| ≤ C p * ((1 + z) / 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro p hp; omega
  have zero : ∀ p < n, Λ p (fun _ => 0) = 0 := fun p hp => by
    have := linear p hp (fun _ => 0) (fun _ => 0) 1
    simp only [mul_zero, add_zero, one_mul] at this
    linarith
  have ΛC : ∀ p < n, 0 ≤ Λ p C := fun p hp => by rw [← zero p hp]; exact rises p hp _ _ hC
  have Λ1 : ∀ p < n, 0 ≤ Λ p fun _ => 1 := fun p hp => by
    rw [← zero p hp]; exact rises p hp _ _ fun _ _ => zero_le_one
  -- the parabolas that the errors stay below, which lie below the lines
  let S : ℕ → ℝ → ℝ := fun p z => (1 + z) / 2 * (η p + Λ p a) + ((1 + z) / 2) ^ 2 / 2 * Λ p C
  let S' : ℕ → ℝ → ℝ := fun p z => (η p + Λ p a + (1 + z) / 2 * Λ p C) / 2
  have hS : ∀ p z, HasDerivAt (S p) (S' p z) z := fun p z => by
    have h : HasDerivAt (fun z : ℝ => (1 + z) / 2) (1 / 2) z := ((hasDerivAt_id z).const_add 1).div_const 2
    refine ((h.mul_const _).add (((h.pow 2).div_const 2).mul_const _)).congr_deriv ?_
    simp only [S']; push_cast; ring
  have below : ∀ p < n, ∀ z ∈ Span, S p z ≤ (1 + z) / 2 * C p := fun p hp z hz => by
    have hs : 0 ≤ (1 + z) / 2 := by linarith [hz.1]
    have hs1 : (1 + z) / 2 ≤ 1 := by linarith [hz.2]
    have c := closes p hp
    have e : Λ p (fun q => a q + C q / 2) = Λ p a + 1 / 2 * Λ p C := by
      rw [← linear p hp]; congr 1; funext q; ring
    rw [e] at c
    have : S p z = (1 + z) / 2 * (η p + Λ p a + (1 + z) / 2 * (1 / 2 * Λ p C)) := by simp only [S]; ring
    rw [this]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ c) hs
    have := mul_le_of_le_one_left (by have := ΛC p hp; positivity : 0 ≤ 1 / 2 * Λ p C) hs1
    linarith
  suffices h : ∀ p < n, ∀ z ∈ Span, |Z p z| ≤ S p z from fun p hp z hz => by
    rw [mul_comm]; exact (h p hp z hz).trans (below p hp z hz)
  -- otherwise look where an error is furthest above its parabola, by a measure that grows fast
  let l : ℝ := 1 + ∑ p ∈ range n, Λ p fun _ => 1
  have l1 : ∀ p < n, (Λ p fun _ => 1) < l := fun p hp => by
    have := single_le_sum (f := fun p => Λ p fun _ => 1) (fun q hq => Λ1 q (mem_range.1 hq)) (mem_range.2 hp)
    simp only [l]; linarith
  have l0 : 0 < l := (Λ1 0 hn).trans_lt (l1 0 hn)
  let E : ℝ → ℝ := fun z => Real.exp (l * (1 + z))
  have E0 : ∀ z, 0 < E z := fun z => Real.exp_pos _
  have hE : ∀ z, HasDerivAt E (E z * l) z := fun z => by
    simpa using (((hasDerivAt_id z).const_add 1).const_mul l).exp
  let G : ℕ → ℝ → ℝ := fun p z => (|Z p z| - S p z) / E z
  have hG : ∀ p < n, ContinuousOn (G p) Span := fun p hp => by
    have c1 : ContinuousOn (Z p) Span := fun z hz => (moves p hp z hz).continuousWithinAt
    have c2 : Continuous (S p) := continuous_iff_continuousAt.2 fun z => (hS p z).continuousAt
    have c3 : Continuous E := continuous_iff_continuousAt.2 fun z => (hE z).continuousAt
    exact (c1.abs.sub c2.continuousOn).div c3.continuousOn fun z _ => (E0 z).ne'
  have top : ∀ p, ∃ z ∈ Span, p < n → ∀ x ∈ Span, G p x ≤ G p z := fun p => by
    by_cases hp : p < n
    · obtain ⟨z, hz, h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1)) (hG p hp)
      exact ⟨z, hz, fun _ x hx => h hx⟩
    · exact ⟨0, ⟨by norm_num, by norm_num⟩, fun h => absurd h hp⟩
  choose at_ hat top using top
  obtain ⟨p, hp, highest⟩ := exists_max_image (range n) (fun p => G p (at_ p)) ⟨0, mem_range.2 hn⟩
  have hp := mem_range.1 hp
  set μ := G p (at_ p) with hμ
  have all : ∀ q < n, ∀ x ∈ Span, |Z q x| ≤ S q x + μ * E x := fun q hq x hx => by
    have : G q x ≤ μ := (top q hq x hx).trans (highest q (mem_range.2 hq))
    have := (div_le_iff₀ (E0 x)).1 this
    linarith
  rcases le_or_gt μ 0 with h0 | h0
  · intro q hq x hx
    have := all q hq x hx
    nlinarith [E0 x]
  exfalso
  -- there the error would have to be smaller than it is
  let B : ℝ → ℝ := fun z => S p z + μ * (Λ p fun _ => 1) / (2 * l) * E z
  have hB : ∀ z, HasDerivAt B (S' p z + μ * (Λ p fun _ => 1) / (2 * l) * (E z * l)) z := fun z =>
    (hS p z).add ((hE z).const_mul _)
  have key : |Z p (at_ p)| ≤ B (at_ p) := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := Z p) (f' := Z' p) (a := -1) (b := 1)
      (fun z hz => (moves p hp z hz).continuousWithinAt)
      (fun z hz => (moves p hp z (Ico_subset_Icc_self hz)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hz)) ?_ hB ?_ (hat p)
    · rw [start p hp, norm_zero]
      have := Λ1 p hp
      have hS0 : S p (-1) = 0 := by simp [S]
      simp only [B, hS0, zero_add]
      have := (E0 (-1)).le
      positivity
    · intro z hz
      have hz := Ico_subset_Icc_self hz
      rw [Real.norm_eq_abs]
      refine (feeds p hp z hz).trans ?_
      have r := rises p hp (fun q => a q + |Z q z|)
        (fun q => (a q + (1 + z) / 2 * C q) + μ * E z * 1) (fun q hq => by
          have := all q hq z hz
          have := below q hq z hz
          linarith)
      rw [linear p hp (fun q => a q + (1 + z) / 2 * C q) (fun _ => 1), linear p hp a C] at r
      have e : μ * (Λ p fun _ => 1) / (2 * l) * (E z * l) = μ * E z * (Λ p fun _ => 1) / 2 := by
        field_simp
      rw [e]
      simp only [S']
      linarith
  have eq : |Z p (at_ p)| = S p (at_ p) + μ * E (at_ p) := by
    rw [hμ]; simp only [G]; have := (E0 (at_ p)).ne'; field_simp; ring
  rw [eq] at key
  have h1 : μ * E (at_ p) ≤ μ * (Λ p fun _ => 1) / (2 * l) * E (at_ p) := by simpa [B] using key
  have h2 : μ ≤ μ * (Λ p fun _ => 1) / (2 * l) := le_of_mul_le_mul_right h1 (E0 _)
  rw [le_div_iff₀ (by positivity)] at h2
  have := l1 p hp
  nlinarith [mul_lt_mul_of_pos_left this h0, mul_pos h0 l0]

/-! ## The ladder -/

section
variable (high : ℕ → Prop) [DecidablePred high]

/-- The signal in front of pole `p`, for the input `x` and the capacitors' voltages `v`. A low-pass
passes on its capacitor's voltage and a high-pass the rest of its input. -/
def signal (x : ℝ) (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => x
  | p + 1 => if high p then signal x v p - v p else v p

/-- What an error `x` of the input and errors `e` of the voltages come to in front of pole `p`. -/
def reach (x : ℝ) (e : ℕ → ℝ) : ℕ → ℝ
  | 0 => x
  | p + 1 => if high p then reach x e p + e p else e p

variable {high}

theorem signal_sub_le {x x' d : ℝ} {v v' e : ℕ → ℝ} {n : ℕ} (hx : |x - x'| ≤ d)
    (hv : ∀ q < n, |v q - v' q| ≤ e q) : ∀ p ≤ n, |signal high x v p - signal high x' v' p| ≤ reach high d e p := by
  intro p
  induction p with
  | zero => intro _; exact hx
  | succ p ih =>
    intro hp
    simp only [signal, reach]
    split_ifs
    · rw [show signal high x v p - v p - (signal high x' v' p - v' p)
        = (signal high x v p - signal high x' v' p) - (v p - v' p) by ring]
      exact (abs_sub _ _).trans (add_le_add (ih (by omega)) (hv p (by omega)))
    · exact hv p (by omega)

theorem reach_rises {d d' : ℝ} {e e' : ℕ → ℝ} {n : ℕ} (hd : d ≤ d') (he : ∀ q < n, e q ≤ e' q) :
    ∀ p ≤ n, reach high d e p ≤ reach high d' e' p := by
  intro p
  induction p with
  | zero => intro _; exact hd
  | succ p ih =>
    intro hp
    simp only [reach]
    split_ifs
    · exact add_le_add (ih (by omega)) (he p (by omega))
    · exact he p (by omega)

theorem reach_linear (d d' t : ℝ) (e e' : ℕ → ℝ) (p : ℕ) :
    reach high (d + t * d') (fun q => e q + t * e' q) p = reach high d e p + t * reach high d' e' p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    simp only [reach]
    split_ifs
    · rw [ih]; ring
    · rfl

/-- Behind a low-pass nothing is left of the input itself. -/
theorem signal_forgets {n : ℕ} (h : ∃ p < n, ¬ high p) (x x' : ℝ) (v : ℕ → ℝ) :
    signal high x v n = signal high x' v n := by
  induction n with
  | zero => obtain ⟨p, hp, _⟩ := h; omega
  | succ n ih =>
    simp only [signal]
    split_ifs with hn
    · rw [ih]
      obtain ⟨p, hp, hl⟩ := h
      exact ⟨p, by rcases Nat.lt_succ_iff_lt_or_eq.1 hp with h | rfl; exacts [h, absurd hn hl], hl⟩
    · rfl

/-- Without a low-pass, all of it is. -/
theorem signal_keeps {n : ℕ} (h : ∀ p < n, high p) (x : ℝ) (v : ℕ → ℝ) :
    signal high x v n = x + signal high 0 v n := by
  induction n with
  | zero => simp [signal]
  | succ n ih =>
    simp only [signal, ite_eq_left (h n (by omega))]
    rw [ih fun p hp => h p (by omega)]; ring
end

def Line.times (l : Line) (x : ℝ) : Line := ⟨l.mid * x, l.half * x⟩

theorem Line.times_at (l : Line) (x z : ℝ) : (l.times x).at z = l.at z * x := by
  simp only [Line.times, Line.at]; ring

theorem loop_root {k : ℝ} (hk : 0 ≤ k) (x : ℝ) : ∃ y, y + k * Real.tanh y = x := by
  have odd : ∀ y, 0 ≤ y → 0 ≤ Real.tanh y := fun y hy => by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_nonneg (Real.sinh_nonneg_iff.2 hy) (Real.cosh_pos y).le
  have c : Continuous Real.tanh := continuous_iff_continuousAt.2 fun x => (hasDerivAt_tanh x).continuousAt
  have h := intermediate_value_Icc (f := fun y => y + k * Real.tanh y) (neg_le_self (abs_nonneg x))
    (by fun_prop)
  have hx : x ∈ Icc (-|x| + k * Real.tanh (-|x|)) (|x| + k * Real.tanh |x|) := by
    have := mul_nonneg hk (odd _ (abs_nonneg x))
    rw [Real.tanh_neg]
    exact ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  obtain ⟨y, -, hy⟩ := h hx
  exact ⟨y, hy⟩

/-- One step of one voice. Time runs from -1 to 1, and everything that moves without the filter's help
is a polynomial of it: the input a cubic, the controls straight lines. -/
structure Moment where
  /-- How many poles there are, and which are high-pass. A disconnected pole is one that does not turn. -/
  poles : ℕ
  high : ℕ → Prop
  /-- The circuit. -/
  headroom : ℝ
  offset : ℕ → ℝ
  ceiling : ℝ
  feedback : ℝ
  compensation : ℝ
  headroom_pos : 0 < headroom
  feedback_pos : 0 < feedback
  /-- The waveform, the input stage's gain times its ceiling, and the loop's gain with its sign. -/
  wave : ℕ → ℝ
  gain : Line
  loop : Line
  /-- How far each pole turns in the step (radians), and what pitch hold makes of that. -/
  turn : ℕ → Line
  hold : ℕ → Line

namespace Moment
variable (S : Moment) [DecidablePred S.high]

/-- What the loop gets from the input stage. -/
noncomputable def input (z : ℝ) : ℝ := S.gain.at z * Real.tanh (poly 7 S.wave z / S.ceiling)

/-- The angle of the resonance amplifier, for the input `u` of the loop and the voltages `v`. -/
noncomputable def back (z u : ℝ) (v : ℕ → ℝ) : ℝ :=
  (signal S.high u v S.poles - S.compensation * S.input z) / S.feedback

/-- The current into the capacitor of pole `p`, times the step's length. -/
noncomputable def current (p : ℕ) (z u : ℝ) (v : ℕ → ℝ) : ℝ :=
  (S.turn p).at z * (S.hold p).at z
    * (S.headroom * (Real.tanh ((signal S.high u v p - v p) / S.headroom + S.offset p) - Real.tanh (S.offset p)))

/-- **The circuit's equations.** `V` are the capacitors' voltages and `u` is the input of the loop. -/
structure Runs (V : ℕ → ℝ → ℝ) (u : ℝ → ℝ) : Prop where
  loop_closes : ∀ z ∈ Span, u z = S.input z + S.feedback * (S.loop.at z * Real.tanh (S.back z (u z) fun q => V q z))
  charges : ∀ p < S.poles, ∀ z ∈ Span,
    HasDerivWithinAt (V p) (S.current p z (u z) (fun q => V q z) / 2) Span z

/-- Whether the input goes straight round the loop. -/
def Direct : Prop := ∀ p < S.poles, S.high p

/-- The angle of the input stage. -/
noncomputable def angle₁ : Series := Series.shifted (1 / S.ceiling) (Series.exact S.wave) 0

open Classical in
/-- How the errors `e` of the voltages change the current into pole `p`. -/
noncomputable def felt (p : ℕ) (e : ℕ → ℝ) : ℝ :=
  (S.turn p).most * (S.hold p).most
    * (reach S.high ((if S.Direct then 1 else S.loop.most) * reach S.high 0 e S.poles) e p + e p)

variable {S}

theorem felt_rises {p : ℕ} (hp : p < S.poles) {e e' : ℕ → ℝ} (he : ∀ q < S.poles, e q ≤ e' q) :
    S.felt p e ≤ S.felt p e' := by
  classical
  have hz : 0 ≤ (S.turn p).most * (S.hold p).most := mul_nonneg (Line.most_nonneg _) (Line.most_nonneg _)
  have hk : (0 : ℝ) ≤ if S.Direct then 1 else S.loop.most := by
    split_ifs; exacts [zero_le_one, Line.most_nonneg _]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ (he p hp)) hz
  exact reach_rises (mul_le_mul_of_nonneg_left (reach_rises le_rfl he _ le_rfl) hk) he _ hp.le

theorem felt_linear (p : ℕ) (e e' : ℕ → ℝ) (t : ℝ) :
    S.felt p (fun q => e q + t * e' q) = S.felt p e + t * S.felt p e' := by
  classical
  have h0 := reach_linear (high := S.high) 0 0 t e e' S.poles
  rw [mul_zero, add_zero] at h0
  simp only [felt, h0]
  generalize (if S.Direct then 1 else S.loop.most) = k
  have h1 := reach_linear (high := S.high) (k * reach S.high 0 e S.poles) (k * reach S.high 0 e' S.poles) t e e' p
  rw [show k * (reach S.high 0 e S.poles + t * reach S.high 0 e' S.poles)
    = k * reach S.high 0 e S.poles + t * (k * reach S.high 0 e' S.poles) by ring, h1]
  ring
end Moment

/-- The series in front of each pole. -/
def Series.signal (high : ℕ → Prop) [DecidablePred high] (x : Series) (v : ℕ → ℕ → ℝ) : ℕ → Series
  | 0 => x
  | p + 1 => if high p then plus (-1) (exact (v p)) (Series.signal high x v p) else exact (v p)

theorem Series.Holds.signal {high : ℕ → Prop} [DecidablePred high] {x : Series} {f : ℝ → ℝ} (hx : x.Holds f)
    (v : ℕ → ℕ → ℝ) (p : ℕ) :
    (Series.signal high x v p).Holds fun z => Exco.signal high (f z) (fun q => poly 7 (v q) z) p := by
  induction p with
  | zero => exact hx
  | succ p ih =>
    simp only [Series.signal, Exco.signal]
    split_ifs
    · exact ((holds_exact (v p)).plus ih (-1)).congr fun z _ => by ring
    · exact holds_exact (v p)

/-- **What the code computes to check a step.** -/
structure Check (S : Moment) where
  /-- The curves of the voltages: quartics. -/
  v : ℕ → ℕ → ℝ
  /-- The series of the input stage, of the resonance amplifier, and of each cell. -/
  t₁ : ℕ → ℝ
  q₁ : ℕ → ℝ
  δ₁ : ℝ
  b₂ : ℕ → ℝ
  t₂ : ℕ → ℝ
  q₂ : ℕ → ℝ
  δ₂ : ℝ
  miss : ℝ
  t : ℕ → ℕ → ℝ
  q : ℕ → ℕ → ℝ
  δ : ℕ → ℝ
  /-- `tanh` of each offset, and what it may be wrong by. -/
  rest : ℕ → ℝ
  δ₀ : ℕ → ℝ
  /-- What the errors come to as they feed on each other. -/
  spread : ℕ → ℝ

namespace Check
variable {S : Moment} [DecidablePred S.high] (c : Check S)

noncomputable def input : Series :=
  (Series.mk c.t₁ (strays 7 S.angle₁.c c.t₁ c.q₁ c.δ₁ (growth S.angle₁.c c.t₁) + S.angle₁.r)).ramped S.gain

/-- What comes back from the ladder, without the input that goes straight round. -/
def returned : Series := Series.signal S.high (Series.exact fun _ => 0) c.v S.poles

open Classical in
noncomputable def angle₂ : Series :=
  Series.shifted (1 / S.feedback) (Series.plus ((if S.Direct then 1 else 0) - S.compensation) c.input c.returned) 0

open Classical in
noncomputable def amplifier : Series :=
  if S.Direct then
    ⟨c.t₂, strays 7 c.b₂ c.t₂ c.q₂ c.δ₂ (growth c.b₂ c.t₂) + (c.miss + |(S.loop.times (-1)).half * c.t₂ 6|
      + (S.loop.times (-1)).most * strays 7 c.b₂ c.t₂ c.q₂ c.δ₂ (growth c.b₂ c.t₂) + c.angle₂.r)⟩
  else ⟨c.t₂, strays 7 c.angle₂.c c.t₂ c.q₂ c.δ₂ (growth c.angle₂.c c.t₂) + c.angle₂.r⟩

noncomputable def loopIn : Series := Series.plus 1 (c.amplifier.ramped (S.loop.times S.feedback)) c.input

noncomputable def angle (p : ℕ) : Series :=
  Series.shifted (1 / S.headroom) (Series.plus (-1) (Series.exact (c.v p)) (Series.signal S.high c.loopIn c.v p))
    (S.offset p)

noncomputable def cell (p : ℕ) : Series :=
  ⟨c.t p, strays 7 (c.angle p).c (c.t p) (c.q p) (c.δ p) (growth (c.angle p).c (c.t p)) + (c.angle p).r⟩

/-- The current into a capacitor. -/
noncomputable def flow (p : ℕ) : Series :=
  ((Series.plus 1 (c.cell p) ⟨fun i => if i = 0 then -c.rest p else 0, c.δ₀ p⟩).ramped
    ((S.turn p).times S.headroom)).ramped (S.hold p)

/-- How far the curve's slope is from that current. -/
noncomputable def mismatch (p i : ℕ) : ℝ := rate (c.v p) i - (c.flow p).c i / 2

/-- What the mismatch adds up to. -/
noncomputable def own (p : ℕ) : ℝ := (c.flow p).r + drift (c.mismatch p)

/-- The equations that the code solves, and the conditions that it checks. -/
structure Passes : Prop where
  short : ∀ p, ∀ i ≥ 5, c.v p i = 0
  tanh₁ : IsTanh 7 S.angle₁.c c.t₁ c.q₁ c.δ₁
  mild₁ : Mild S.angle₁.c c.t₁
  tanh₂ : ¬ S.Direct → IsTanh 7 c.angle₂.c c.t₂ c.q₂ c.δ₂ ∧ Mild c.angle₂.c c.t₂
  loop₂ : S.Direct → IsLoop c.angle₂.c (S.loop.times (-1)) c.b₂ c.t₂ c.q₂ c.δ₂ c.miss ∧ Mild c.b₂ c.t₂
    ∧ ∀ z ∈ Span, S.loop.at z ≤ 0
  tanh : ∀ p < S.poles, IsTanh 7 (c.angle p).c (c.t p) (c.q p) (c.δ p) ∧ Mild (c.angle p).c (c.t p)
  rest : ∀ p < S.poles, |c.rest p - Real.tanh (S.offset p)| ≤ c.δ₀ p
  spread_nonneg : ∀ p < S.poles, 0 ≤ c.spread p
  closes : ∀ p < S.poles, S.felt p (fun q => c.own q + c.spread q / 2) ≤ c.spread p

variable {c}

theorem input_holds (h : c.Passes) : c.input.Holds S.input :=
  ((((Series.holds_exact S.wave).shifted (1 / S.ceiling) 0).tanh h.tanh₁ h.mild₁).ramped S.gain).congr
    fun z _ => by simp only [Moment.input]; congr 2; ring

/-- The loop, closed around the curves: its series holds it, and the circuit's own loop is no further
from it than the errors of the voltages allow. -/
theorem loop_near (h : c.Passes) : ∃ w : ℝ → ℝ, c.loopIn.Holds w ∧
    ∀ z ∈ Span, ∀ (u : ℝ) (v e : ℕ → ℝ), (∀ q < S.poles, |v q - poly 7 (c.v q) z| ≤ e q) →
      u = S.input z + S.feedback * (S.loop.at z * Real.tanh (S.back z u v)) →
      |u - w z| ≤ (open Classical in if S.Direct then 1 else S.loop.most) * reach S.high 0 e S.poles := by
  classical
  have hF := S.feedback_pos
  have hF' := hF.ne'
  let P : ℝ → ℕ → ℝ := fun z q => poly 7 (c.v q) z
  have zero : (Series.exact fun _ => 0).Holds fun _ => 0 := (Series.holds_exact _).congr fun z _ => by simp [poly]
  have ret : c.returned.Holds fun z => signal S.high 0 (P z) S.poles := zero.signal c.v S.poles
  have hin := input_holds h
  by_cases hd : S.Direct
  · obtain ⟨loop, mild, sign⟩ := h.loop₂ hd
    have hk : ∀ z ∈ Span, 0 ≤ (S.loop.times (-1)).at z := fun z hz => by
      rw [Line.times_at]; linarith [sign z hz]
    let x : ℝ → ℝ := fun z => 1 / S.feedback * ((1 - S.compensation) * S.input z + signal S.high 0 (P z) S.poles) + 0
    have hx : c.angle₂.Holds x := by
      simpa only [angle₂, ite_eq_left hd] using (hin.plus ret (1 - S.compensation)).shifted (1 / S.feedback) 0
    have ex : ∀ z, ∃ y, z ∈ Span → y + (S.loop.times (-1)).at z * Real.tanh y = x z := fun z => by
      by_cases hz : z ∈ Span
      · obtain ⟨y, hy⟩ := loop_root (hk z hz) (x z); exact ⟨y, fun _ => hy⟩
      · exact ⟨0, fun h => absurd h hz⟩
    choose y hy using ex
    have amp : c.amplifier.Holds fun z => Real.tanh (y z) := by
      simpa only [amplifier, ite_eq_left hd] using hx.loop hk loop mild hy
    refine ⟨_, (amp.ramped (S.loop.times S.feedback)).plus hin 1, fun z hz u v e he hu => ?_⟩
    rw [ite_eq_left hd, one_mul (reach S.high 0 e S.poles)]
    -- the amplifier's angle solves the same equation as `y`, with the circuit's voltages
    set b := S.back z u v with hb
    have key : b + (S.loop.times (-1)).at z * Real.tanh b
        = 1 / S.feedback * ((1 - S.compensation) * S.input z + signal S.high 0 v S.poles) := by
      have e1 : b * S.feedback = u + signal S.high 0 v S.poles - S.compensation * S.input z := by
        rw [hb, Moment.back, signal_keeps hd]; field_simp
      rw [Line.times_at]
      field_simp
      linear_combination e1 + hu
    have near := (loop_parts_le (a := b) (b := y z) (hk z hz)).2
    rw [key, hy z hz] at near
    have sig := signal_sub_le (high := S.high) (x := 0) (x' := 0) (d := 0) (by simp) he S.poles le_rfl
    rw [hu, Line.times_at]
    rw [Line.times_at] at near
    calc |S.input z + S.feedback * (S.loop.at z * Real.tanh b)
          - (1 * (S.loop.at z * S.feedback * Real.tanh (y z)) + S.input z)|
        = S.feedback * |S.loop.at z * -1 * Real.tanh b - S.loop.at z * -1 * Real.tanh (y z)| := by
          nth_rw 3 [← abs_of_pos hF]
          rw [← abs_mul, ← abs_neg]; congr 1; ring
      _ ≤ S.feedback * |1 / S.feedback * ((1 - S.compensation) * S.input z + signal S.high 0 v S.poles) - x z| :=
          mul_le_mul_of_nonneg_left near hF.le
      _ = |signal S.high 0 v S.poles - signal S.high 0 (P z) S.poles| := by
          nth_rw 1 [← abs_of_pos hF]
          rw [← abs_mul]; congr 1; simp only [x]; field_simp; ring
      _ ≤ _ := sig
  · obtain ⟨tanh, mild⟩ := h.tanh₂ hd
    have low : ∃ p < S.poles, ¬ S.high p := by simpa [Moment.Direct] using hd
    let y : ℝ → ℝ := fun z => 1 / S.feedback * ((0 - S.compensation) * S.input z + signal S.high 0 (P z) S.poles) + 0
    have hy : c.angle₂.Holds y := by
      simpa only [angle₂, ite_eq_right hd] using (hin.plus ret (0 - S.compensation)).shifted (1 / S.feedback) 0
    have amp : c.amplifier.Holds fun z => Real.tanh (y z) := by
      simpa only [amplifier, ite_eq_right hd] using hy.tanh tanh mild
    refine ⟨_, (amp.ramped (S.loop.times S.feedback)).plus hin 1, fun z hz u v e he hu => ?_⟩
    rw [ite_eq_right hd]
    have sig := signal_sub_le (high := S.high) (x := 0) (x' := 0) (d := 0) (by simp) he S.poles le_rfl
    have angles : S.feedback * |S.back z u v - y z| = |signal S.high 0 v S.poles - signal S.high 0 (P z) S.poles| := by
      nth_rw 1 [← abs_of_pos hF]
      rw [← abs_mul, Moment.back, signal_forgets low u 0]
      congr 1; simp only [y]; field_simp; ring
    rw [hu, Line.times_at]
    calc |S.input z + S.feedback * (S.loop.at z * Real.tanh (S.back z u v))
          - (1 * (S.loop.at z * S.feedback * Real.tanh (y z)) + S.input z)|
        = |S.loop.at z| * (S.feedback * |Real.tanh (S.back z u v) - Real.tanh (y z)|) := by
          nth_rw 3 [← abs_of_pos hF]
          rw [← abs_mul, ← abs_mul]; congr 1; ring
      _ ≤ S.loop.most * (S.feedback * |S.back z u v - y z|) := by
          refine mul_le_mul (S.loop.abs_at_le hz) ?_ (by positivity) S.loop.most_nonneg
          exact mul_le_mul_of_nonneg_left (abs_tanh_sub_le _ _) hF.le
      _ ≤ _ := by rw [angles]; exact mul_le_mul_of_nonneg_left sig S.loop.most_nonneg

/-- **Every step that passes the check is right**: whatever the input, the controls, the circuit and
its pole switches, at every instant of the step each voltage is within `own p + spread p` of the exact
solution that starts where the step does. -/
theorem step_is_accurate (h : c.Passes) {V : ℕ → ℝ → ℝ} {u : ℝ → ℝ} (runs : S.Runs V u)
    (start : ∀ p < S.poles, V p (-1) = poly 7 (c.v p) (-1)) :
    ∀ p < S.poles, ∀ z ∈ Span, |V p z - poly 7 (c.v p) z| ≤ c.own p + c.spread p := by
  classical
  have hH := S.headroom_pos
  obtain ⟨w, hw, near⟩ := loop_near h
  let P : ℝ → ℕ → ℝ := fun z q => poly 7 (c.v q) z
  let E : ℝ → ℕ → ℝ := fun z q => |V q z - P z q|
  -- the series hold the currents along the curves
  have cells : ∀ p < S.poles, (c.flow p).Holds fun z => S.current p z (w z) (P z) := fun p hp => by
    obtain ⟨ht, hm⟩ := h.tanh p hp
    have a := (((Series.holds_exact (c.v p)).plus (hw.signal c.v p) (-1)).shifted (1 / S.headroom) (S.offset p)).tanh ht hm
    have r : (Series.mk (fun i => if i = 0 then -c.rest p else 0) (c.δ₀ p)).Holds
        fun _ => -Real.tanh (S.offset p) := fun z _ => by
      have : poly 7 (fun i => if i = 0 then -c.rest p else 0) z = -c.rest p := by simp [poly]
      rw [this, show -Real.tanh (S.offset p) - -c.rest p = c.rest p - Real.tanh (S.offset p) by ring]
      exact h.rest p hp
    refine (((a.plus r 1).ramped ((S.turn p).times S.headroom)).ramped (S.hold p)).congr fun z _ => ?_
    rw [Line.times_at]
    have : (signal S.high (w z) (P z) p - P z p) / S.headroom + S.offset p
        = 1 / S.headroom * (-1 * poly 7 (c.v p) z + signal S.high (w z) (P z) p) + S.offset p := by
      simp only [P]; ring
    simp only [Moment.current, this]
    ring
  have hr : ∀ p < S.poles, 0 ≤ (c.flow p).r := fun p hp =>
    (abs_nonneg _).trans (cells p hp 0 ⟨by norm_num, by norm_num⟩)
  -- the circuit's currents differ from those as far as its voltages do
  have currents : ∀ p < S.poles, ∀ z ∈ Span,
      |S.current p z (u z) (fun q => V q z) - S.current p z (w z) (P z)| ≤ S.felt p (E z) := fun p hp z hz => by
    have hu := near z hz (u z) (fun q => V q z) (E z) (fun q _ => le_rfl) (runs.loop_closes z hz)
    have sig := signal_sub_le (high := S.high) hu (v := fun q => V q z) (v' := P z) (e := E z)
      (fun q _ => le_rfl) p hp.le
    set s := signal S.high (u z) (fun q => V q z) p
    set s' := signal S.high (w z) (P z) p
    have e : S.current p z (u z) (fun q => V q z) - S.current p z (w z) (P z)
        = (S.turn p).at z * (S.hold p).at z * (S.headroom * (Real.tanh ((s - V p z) / S.headroom + S.offset p)
          - Real.tanh ((s' - P z p) / S.headroom + S.offset p))) := by
      simp only [Moment.current, s, s']; ring
    rw [e, abs_mul, abs_mul, abs_mul, abs_of_pos hH, Moment.felt]
    refine mul_le_mul (mul_le_mul ((S.turn p).abs_at_le hz) ((S.hold p).abs_at_le hz) (abs_nonneg _)
      (Line.most_nonneg _)) ?_ (by positivity) (mul_nonneg (Line.most_nonneg _) (Line.most_nonneg _))
    calc S.headroom * |Real.tanh ((s - V p z) / S.headroom + S.offset p)
          - Real.tanh ((s' - P z p) / S.headroom + S.offset p)|
        ≤ S.headroom * |(s - V p z) / S.headroom + S.offset p - ((s' - P z p) / S.headroom + S.offset p)| :=
          mul_le_mul_of_nonneg_left (abs_tanh_sub_le _ _) hH.le
      _ = |(s - s') - (V p z - P z p)| := by
          nth_rw 1 [← abs_of_pos hH]
          rw [← abs_mul]; congr 1; field_simp; ring
      _ ≤ _ := (abs_sub _ _).trans (add_le_add sig le_rfl)
  -- the error, less what the mismatch adds up to
  let Z : ℕ → ℝ → ℝ := fun p z => V p z - P z p + swept (c.mismatch p) z
  let Z' : ℕ → ℝ → ℝ := fun p z => (S.current p z (u z) (fun q => V q z) - poly 7 (c.flow p).c z) / 2
  have small : ∀ p < S.poles, ∀ z ∈ Span, E z p ≤ drift (c.mismatch p) + |Z p z| := fun p _ z hz => by
    have e : V p z - P z p = Z p z - swept (c.mismatch p) z := by simp only [Z]; ring
    simp only [E]
    rw [e, add_comm]
    exact (abs_sub _ _).trans (add_le_add le_rfl (abs_swept_le _ hz))
  have lines := errors_below_lines (n := S.poles) (Z := Z) (Z' := Z') (η := fun p => (c.flow p).r)
    (a := fun p => drift (c.mismatch p)) (C := fun p => (c.flow p).r + c.spread p) (Λ := S.felt)
    (fun p hp e e' he => Moment.felt_rises hp he) (fun p _ e e' t => Moment.felt_linear p e e' t)
    (fun p hp => by simp only [Z, P, start p hp, swept_start]; ring) ?_ ?_
    (fun p hp => add_nonneg (hr p hp) (h.spread_nonneg p hp)) ?_
  · intro p hp z hz
    have l := lines p hp z hz
    have s := small p hp z hz
    have : ((c.flow p).r + c.spread p) * ((1 + z) / 2) ≤ (c.flow p).r + c.spread p :=
      mul_le_of_le_one_right (add_nonneg (hr p hp) (h.spread_nonneg p hp)) (by linarith [hz.2])
    simp only [own]
    simp only [E, P] at s
    linarith
  · intro p hp z hz
    have d1 := runs.charges p hp z hz
    have d2 := (hasDerivAt_poly 7 (c.v p) z).hasDerivWithinAt (s := Span)
    have d3 := (hasDerivAt_swept (c.mismatch p) z).hasDerivWithinAt (s := Span)
    refine ((d1.sub d2).add d3).congr_deriv ?_
    have e : poly 7 (c.mismatch p) z = poly 6 (rate (c.v p)) z - poly 7 (c.flow p).c z / 2 := by
      have top : rate (c.v p) 6 = 0 := by simp [rate, h.short p 7 (by norm_num)]
      have : poly 7 (rate (c.v p)) z = poly 6 (rate (c.v p)) z := by
        rw [poly, sum_range_succ, top]; simp [poly]
      rw [← this]
      simp only [poly, mismatch, sub_mul, sum_sub_distrib]
      rw [div_eq_inv_mul, mul_sum]
      congr 1
      exact sum_congr rfl fun i _ => by ring
    rw [e]
    simp only [Z', show 7 - 1 = 6 from rfl]
    ring
  · intro p hp z hz
    have a := currents p hp z hz
    have b := cells p hp z hz
    have rise := Moment.felt_rises hp (fun q hq => small q hq z hz)
    have e : Z' p z = ((S.current p z (u z) (fun q => V q z) - S.current p z (w z) (P z))
        + (S.current p z (w z) (P z) - poly 7 (c.flow p).c z)) / 2 := by simp only [Z']; ring
    rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) (by norm_num)
    linarith
  · intro p hp
    have k := h.closes p hp
    have rise := Moment.felt_rises hp (e := fun q => drift (c.mismatch q) + ((c.flow q).r + c.spread q) / 2)
      (e' := fun q => c.own q + c.spread q / 2) (fun q hq => by have := hr q hq; simp only [own]; linarith)
    linarith

/-- **How the code finds `spread`.** With `w p` the mean error of pole `p` over the step, it solves one
equation for each pole in turn, `w = own + turn/2 · (error in front of it + w)`. The error `a` of the
loop's input is what the last pole returns, and since everything is linear in it, that is one more
equation. The conditions are the denominators that the code looks at: `a` is not negative if the loop
gives back less than all of it. -/
theorem spread_closes {w : ℕ → ℝ} {a : ℝ}
    (own : ∀ p < S.poles, 0 ≤ c.own p) (turn : ∀ p < S.poles, (S.turn p).most * (S.hold p).most < 2) (ha : 0 ≤ a)
    (loop : a = (open Classical in if S.Direct then 1 else S.loop.most) * reach S.high 0 w S.poles)
    (pole : ∀ p < S.poles, w p = (c.own p + (S.turn p).most * (S.hold p).most / 2 * reach S.high a w p)
      / (1 - (S.turn p).most * (S.hold p).most / 2))
    (spread : ∀ p < S.poles, c.spread p = 2 * (w p - c.own p)) :
    ∀ p < S.poles, 0 ≤ c.spread p ∧ S.felt p (fun q => c.own q + c.spread q / 2) ≤ c.spread p := by
  classical
  have rest : ∀ p < S.poles, 0 < 1 - (S.turn p).most * (S.hold p).most / 2 := fun p hp => by linarith [turn p hp]
  have pos : ∀ p < S.poles, 0 ≤ (S.turn p).most * (S.hold p).most := fun p _ =>
    mul_nonneg (Line.most_nonneg _) (Line.most_nonneg _)
  have means : ∀ p, (∀ q < p, q < S.poles → 0 ≤ w q) → p ≤ S.poles → 0 ≤ reach S.high a w p := by
    intro p
    induction p with
    | zero => intro _ _; exact ha
    | succ p ih =>
      intro hq hp
      have hw := hq p (by omega) (by omega)
      simp only [reach]
      split_ifs
      · exact add_nonneg (ih (fun q h => hq q (by omega)) (by omega)) hw
      · exact hw
  have hw : ∀ p < S.poles, 0 ≤ w p := by
    intro p
    induction p using Nat.strong_induction_on with
    | _ p ih =>
      intro hp
      rw [pole p hp]
      exact div_nonneg (add_nonneg (own p hp) (mul_nonneg (by linarith [pos p hp])
        (means p (fun q h => ih q h) hp.le))) (rest p hp).le
  have equation : ∀ p < S.poles,
      c.spread p = (S.turn p).most * (S.hold p).most * (reach S.high a w p + w p) := fun p hp => by
    have h := pole p hp
    rw [eq_div_iff (rest p hp).ne'] at h
    rw [spread p hp]
    linarith
  intro p hp
  have hr := means p (fun q h _ => hw q (by omega)) hp.le
  refine ⟨by rw [equation p hp]; exact mul_nonneg (pos p hp) (add_nonneg hr (hw p hp)), ?_⟩
  refine (Moment.felt_rises hp (e' := w) fun q hq => by rw [spread q hq]; linarith).trans ?_
  rw [equation p hp, Moment.felt, ← loop]

end Check

end Exco

#print axioms Exco.IsTanh.close
#print axioms Exco.errors_below_lines
#print axioms Exco.Check.step_is_accurate
#print axioms Exco.Check.spread_closes
