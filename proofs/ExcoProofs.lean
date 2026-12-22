/-
Proofs for the EXCO filter. Lean 4.37.1 and Mathlib v4.37.1.

They are about the exact solution of the equations the Rust code solves, over the real numbers.
`README.md` in this directory says what they do not cover.

A disconnected pole is a high-pass with a cutoff of zero, whose capacitor stays at zero. The
theorems cover it without a case of its own.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset

namespace Exco

/-! ## The collocation method -/

/-- What the proofs need from the Gauss tableau (`src/tableau.rs`): positive weights and
algebraic stability with equality, `BA + AᵀB = bbᵀ`. Checked to 1e-16 by
`algebraic_stability_is_an_equality`. -/
structure Gauss {s : ℕ} (A : Fin s → Fin s → ℝ) (b : Fin s → ℝ) : Prop where
  weight_pos : ∀ i, 0 < b i
  stable : ∀ i j, b i * A i j + b j * A j i = b i * b j

variable {s : ℕ} {A : Fin s → Fin s → ℝ} {b : Fin s → ℝ}

/-- Node values of a step from `v₀` with the flow `F` (change per step) at the nodes. -/
def node (A : Fin s → Fin s → ℝ) (v₀ : ℝ) (F : Fin s → ℝ) (i : Fin s) : ℝ := v₀ + ∑ j, A i j * F j

/-- End value of the step. -/
def finish (b : Fin s → ℝ) (v₀ : ℝ) (F : Fin s → ℝ) : ℝ := v₀ + ∑ j, b j * F j

/-- The integration operator stores half the square of the total flow. -/
theorem work_of_flow (h : Gauss A b) (W : Fin s → ℝ) :
    2 * ∑ i, b i * W i * ∑ j, A i j * W j = (∑ i, b i * W i) ^ 2 := by
  have e1 : ∑ i, b i * W i * ∑ j, A i j * W j = ∑ i, ∑ j, b i * A i j * (W i * W j) := by
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  have e2 : ∑ i, b i * W i * ∑ j, A i j * W j = ∑ i, ∑ j, b j * A j i * (W i * W j) := by
    rw [e1, sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have e3 : (∑ i, b i * W i) ^ 2 = ∑ i, ∑ j, b i * b j * (W i * W j) := by
    rw [sq, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  calc 2 * ∑ i, b i * W i * ∑ j, A i j * W j
      = ∑ i, ∑ j, b i * A i j * (W i * W j) + ∑ i, ∑ j, b j * A j i * (W i * W j) := by
        rw [two_mul]; nth_rewrite 1 [e1]; rw [e2]
    _ = ∑ i, ∑ j, b i * b j * (W i * W j) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_add_distrib]
        exact sum_congr rfl fun j _ => by rw [← h.stable i j]; ring
    _ = _ := e3.symm

/-- **Energy balance.** The energy a capacitor gains over a step is exactly the work its current
does at the nodes. Nothing is created or lost by the discretisation. -/
theorem energy_balance (h : Gauss A b) (v₀ : ℝ) (F : Fin s → ℝ) :
    finish b v₀ F ^ 2 = v₀ ^ 2 + 2 * ∑ i, b i * node A v₀ F i * F i := by
  have hw := work_of_flow h F
  have e : ∑ i, b i * node A v₀ F i * F i
      = v₀ * ∑ i, b i * F i + ∑ i, b i * F i * ∑ j, A i j * F j := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold node; ring
  unfold finish
  rw [e]
  nlinarith [hw]

/-! ## A saturating cell -/

/-- The current law of a cell: increasing, never steeper than a resistor, zero at zero,
bounded by `H`. -/
structure Cell (φ : ℝ → ℝ) (H : ℝ) : Prop where
  /-- `(φ x − φ y)² ≤ (φ x − φ y)(x − y)`: monotone with slope at most one. -/
  firm : ∀ x y, (φ x - φ y) ^ 2 ≤ (φ x - φ y) * (x - y)
  zero : φ 0 = 0
  bound : ∀ x, |φ x| ≤ H

theorem Cell.sign {φ : ℝ → ℝ} {H : ℝ} (c : Cell φ H) (x : ℝ) : 0 ≤ φ x * x := by
  have := c.firm x 0
  rw [c.zero, sub_zero, sub_zero] at this
  exact le_trans (sq_nonneg _) this

/-- `V` solves a cell's equations for the input `U`: a step from `v₀` whose flow at node `i`
is `z i · φ (U i − V i)`, where `z i` is the pole's angle, free to change from node to node. -/
def Solves (A : Fin s → Fin s → ℝ) (φ : ℝ → ℝ) (z : Fin s → ℝ) (v₀ : ℝ) (U V : Fin s → ℝ) : Prop :=
  ∀ i, V i = node A v₀ (fun j => z j * φ (U j - V j)) i

/-- The difference of two solutions of the same cell, tested against its flow. -/
theorem cell_gain (h : Gauss A b) {φ : ℝ → ℝ} {H : ℝ} (c : Cell φ H) {z : Fin s → ℝ}
    (hz : ∀ i, 0 ≤ z i) {v₀ : ℝ} {U U' V V' : Fin s → ℝ}
    (hV : Solves A φ z v₀ U V) (hV' : Solves A φ z v₀ U' V') :
    ∑ i, b i * z i * (φ (U i - V i) - φ (U' i - V' i)) ^ 2 ≤ ∑ i, b i * z i * (U i - U' i) ^ 2 := by
  set P : Fin s → ℝ := fun i => φ (U i - V i) - φ (U' i - V' i) with hP
  have dV : ∀ i, V i - V' i = ∑ j, A i j * (z j * P j) := by
    intro i
    rw [hV i, hV' i]
    unfold node
    rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by rw [hP]; ring
  have hw := work_of_flow h (fun j => z j * P j)
  have hstore : 0 ≤ ∑ i, b i * (z i * P i) * (V i - V' i) := by
    have : ∑ i, b i * (z i * P i) * (V i - V' i)
        = ∑ i, b i * (z i * P i) * ∑ j, A i j * (z j * P j) :=
      sum_congr rfl fun i _ => by rw [dV i]
    rw [this]
    nlinarith [sq_nonneg (∑ i, b i * (z i * P i))]
  have hterm : ∀ i ∈ univ, b i * z i * P i ^ 2 + 2 * (b i * (z i * P i) * (V i - V' i))
      ≤ b i * z i * (U i - U' i) ^ 2 := by
    intro i _
    have hbz : 0 ≤ b i * z i := mul_nonneg (h.weight_pos i).le (hz i)
    have hf : P i ^ 2 ≤ P i * ((U i - V i) - (U' i - V' i)) := c.firm _ _
    have key : P i ^ 2 + 2 * (P i * (V i - V' i)) ≤ (U i - U' i) ^ 2 := by
      nlinarith [sq_nonneg (P i - (U i - U' i))]
    calc b i * z i * P i ^ 2 + 2 * (b i * (z i * P i) * (V i - V' i))
        = b i * z i * (P i ^ 2 + 2 * (P i * (V i - V' i))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left key hbz
  have hsum := sum_le_sum hterm
  rw [sum_add_distrib, ← mul_sum] at hsum
  linarith

/-- **A cell has at most one solution, at any cutoff**, however far or fast it is modulated. -/
theorem cell_unique (h : Gauss A b) {φ : ℝ → ℝ} {H : ℝ} (c : Cell φ H) {z : Fin s → ℝ}
    (hz : ∀ i, 0 ≤ z i) {v₀ : ℝ} {U V V' : Fin s → ℝ}
    (hV : Solves A φ z v₀ U V) (hV' : Solves A φ z v₀ U V') : V = V' := by
  have hg := cell_gain h c hz hV hV'
  have hnn : ∀ i ∈ univ, 0 ≤ b i * z i * (φ (U i - V i) - φ (U i - V' i)) ^ 2 := fun i _ =>
    mul_nonneg (mul_nonneg (h.weight_pos i).le (hz i)) (sq_nonneg _)
  have h0 : ∑ i, b i * z i * (φ (U i - V i) - φ (U i - V' i)) ^ 2 = 0 := by
    refine le_antisymm (hg.trans ?_) (sum_nonneg hnn)
    exact (sum_eq_zero fun i _ => by rw [sub_self]; ring).le
  have hflow : ∀ j, z j * φ (U j - V j) = z j * φ (U j - V' j) := by
    intro j
    have hj := (sum_eq_zero_iff_of_nonneg hnn).1 h0 j (mem_univ j)
    rcases mul_eq_zero.1 hj with hj | hj
    · rcases mul_eq_zero.1 hj with hb | hz0
      · exact absurd hb (h.weight_pos j).ne'
      · rw [hz0, zero_mul, zero_mul]
    · have : φ (U j - V j) - φ (U j - V' j) = 0 := by simpa using hj
      rw [sub_eq_zero.1 this]
  funext i
  rw [hV i, hV' i]
  unfold node
  exact congrArg _ (sum_congr rfl fun j _ => congrArg (A i j * ·) (hflow j))

/-! ## The closed loop -/

/-- Squared size of a signal over a step, in the method's own quadrature. -/
def size (b : Fin s → ℝ) (x : Fin s → ℝ) : ℝ := ∑ i, b i * x i ^ 2

theorem size_nonneg (h : Gauss A b) (x : Fin s → ℝ) : 0 ≤ size b x :=
  sum_nonneg fun i _ => mul_nonneg (h.weight_pos i).le (sq_nonneg _)

/-- A cell's voltage follows a change of its input by at most the factor `a ζ`, where `ζ` bounds
the pole's angle over the step and `a` the integration operator (`a = 2/π` for the four-stage
method: `the_integration_operator_shrinks_by_two_over_pi`). -/
theorem cell_follows (h : Gauss A b) {a : ℝ}
    (hA : ∀ w : Fin s → ℝ, size b (fun i => ∑ j, A i j * w j) ≤ a ^ 2 * size b w)
    {φ : ℝ → ℝ} {H : ℝ} (c : Cell φ H) {z : Fin s → ℝ} {ζ : ℝ} (hz : ∀ i, 0 ≤ z i)
    (hζ : ∀ i, z i ≤ ζ) (hζ0 : 0 ≤ ζ) {v₀ : ℝ} {U U' V V' : Fin s → ℝ}
    (hV : Solves A φ z v₀ U V) (hV' : Solves A φ z v₀ U' V') :
    size b (fun i => V i - V' i) ≤ (a * ζ) ^ 2 * size b (fun i => U i - U' i) := by
  set P : Fin s → ℝ := fun i => φ (U i - V i) - φ (U' i - V' i) with hP
  have dV : (fun i => V i - V' i) = fun i => ∑ j, A i j * (z j * P j) := by
    funext i
    rw [hV i, hV' i]
    unfold node
    rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by rw [hP]; ring
  have h1 : size b (fun j => z j * P j) ≤ ζ * ∑ i, b i * z i * P i ^ 2 := by
    unfold size
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have : 0 ≤ b i * z i * P i ^ 2 :=
      mul_nonneg (mul_nonneg (h.weight_pos i).le (hz i)) (sq_nonneg _)
    calc b i * (z i * P i) ^ 2 = z i * (b i * z i * P i ^ 2) := by ring
      _ ≤ ζ * (b i * z i * P i ^ 2) := mul_le_mul_of_nonneg_right (hζ i) this
  have h2 : ∑ i, b i * z i * (U i - U' i) ^ 2 ≤ ζ * size b (fun i => U i - U' i) := by
    unfold size
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have : 0 ≤ b i * (U i - U' i) ^ 2 := mul_nonneg (h.weight_pos i).le (sq_nonneg _)
    calc b i * z i * (U i - U' i) ^ 2 = z i * (b i * (U i - U' i) ^ 2) := by ring
      _ ≤ ζ * (b i * (U i - U' i) ^ 2) := mul_le_mul_of_nonneg_right (hζ i) this
  have h3 := cell_gain h c hz hV hV'
  rw [dV]
  calc size b (fun i => ∑ j, A i j * (z j * P j))
      ≤ a ^ 2 * size b (fun j => z j * P j) := hA _
    _ ≤ a ^ 2 * (ζ * (ζ * size b (fun i => U i - U' i))) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) (sq_nonneg a)
        exact mul_le_mul_of_nonneg_left (h3.trans h2) hζ0
    _ = _ := by ring

/-- **The closed loop has at most one solution** when `K (a ζ)⁴ < 1`: four low-pass cells in
series, fed back with an amplifier `ψ` whose slope is at most `K`. -/
theorem loop_unique (h : Gauss A b) {a : ℝ}
    (hA : ∀ w : Fin s → ℝ, size b (fun i => ∑ j, A i j * w j) ≤ a ^ 2 * size b w)
    {φ : Fin 4 → ℝ → ℝ} {H : ℝ} (c : ∀ p, Cell (φ p) H) {z : Fin 4 → Fin s → ℝ} {ζ : ℝ}
    (hz : ∀ p i, 0 ≤ z p i) (hζ : ∀ p i, z p i ≤ ζ) (hζ0 : 0 ≤ ζ)
    {ψ : Fin s → ℝ → ℝ} {K : ℝ} (hψ : ∀ i x y, |ψ i x - ψ i y| ≤ K * |x - y|) (hK : 0 ≤ K)
    (hsmall : K * (a * ζ) ^ 4 < 1)
    {x : Fin s → ℝ} {v₀ : Fin 4 → ℝ} {V V' : Fin 4 → Fin s → ℝ}
    (h0 : Solves A (φ 0) (z 0) (v₀ 0) (fun i => x i + ψ i (V 3 i)) (V 0))
    (h1 : Solves A (φ 1) (z 1) (v₀ 1) (V 0) (V 1)) (h2 : Solves A (φ 2) (z 2) (v₀ 2) (V 1) (V 2))
    (h3 : Solves A (φ 3) (z 3) (v₀ 3) (V 2) (V 3))
    (h0' : Solves A (φ 0) (z 0) (v₀ 0) (fun i => x i + ψ i (V' 3 i)) (V' 0))
    (h1' : Solves A (φ 1) (z 1) (v₀ 1) (V' 0) (V' 1))
    (h2' : Solves A (φ 2) (z 2) (v₀ 2) (V' 1) (V' 2))
    (h3' : Solves A (φ 3) (z 3) (v₀ 3) (V' 2) (V' 3)) : V = V' := by
  set q := (a * ζ) ^ 2 with hq
  have hq0 : 0 ≤ q := sq_nonneg _
  set D : Fin 4 → ℝ := fun p => size b (fun i => V p i - V' p i) with hD
  set E : ℝ := size b (fun i => (x i + ψ i (V 3 i)) - (x i + ψ i (V' 3 i))) with hE
  have g0 : D 0 ≤ q * E := cell_follows h hA (c 0) (hz 0) (hζ 0) hζ0 h0 h0'
  have g1 : D 1 ≤ q * D 0 := cell_follows h hA (c 1) (hz 1) (hζ 1) hζ0 h1 h1'
  have g2 : D 2 ≤ q * D 1 := cell_follows h hA (c 2) (hz 2) (hζ 2) hζ0 h2 h2'
  have g3 : D 3 ≤ q * D 2 := cell_follows h hA (c 3) (hz 3) (hζ 3) hζ0 h3 h3'
  have gE : E ≤ K ^ 2 * D 3 := by
    rw [hE, hD]
    unfold size
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hs : (ψ i (V 3 i) - ψ i (V' 3 i)) ^ 2 ≤ (K * |V 3 i - V' 3 i|) ^ 2 := by
      rw [← sq_abs (ψ i (V 3 i) - ψ i (V' 3 i))]
      exact pow_le_pow_left₀ (abs_nonneg _) (hψ i _ _) 2
    rw [mul_pow, sq_abs] at hs
    calc b i * ((x i + ψ i (V 3 i)) - (x i + ψ i (V' 3 i))) ^ 2
        = b i * (ψ i (V 3 i) - ψ i (V' 3 i)) ^ 2 := by ring
      _ ≤ b i * (K ^ 2 * (V 3 i - V' 3 i) ^ 2) := mul_le_mul_of_nonneg_left hs (h.weight_pos i).le
      _ = _ := by ring
  have hEnn : 0 ≤ E := size_nonneg h _
  have hchain : D 3 ≤ q ^ 4 * E := by
    calc D 3 ≤ q * D 2 := g3
      _ ≤ q * (q * D 1) := mul_le_mul_of_nonneg_left g2 hq0
      _ ≤ q * (q * (q * D 0)) := by gcongr
      _ ≤ q * (q * (q * (q * E))) := by gcongr
      _ = _ := by ring
  have hE0 : E = 0 := by
    have hloop : E ≤ (K * (a * ζ) ^ 4) ^ 2 * E := by
      calc E ≤ K ^ 2 * D 3 := gE
        _ ≤ K ^ 2 * (q ^ 4 * E) := mul_le_mul_of_nonneg_left hchain (sq_nonneg K)
        _ = _ := by rw [hq]; ring
    have hθ0 : 0 ≤ K * (a * ζ) ^ 4 := by positivity
    have hθ : (K * (a * ζ) ^ 4) ^ 2 < 1 := by nlinarith
    nlinarith
  have hin : (fun i => x i + ψ i (V 3 i)) = fun i => x i + ψ i (V' 3 i) := by
    funext i
    have hi := (sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (h.weight_pos i).le (sq_nonneg _)).1 hE0 i (mem_univ i)
    have : ((x i + ψ i (V 3 i)) - (x i + ψ i (V' 3 i))) ^ 2 = 0 :=
      (mul_eq_zero.1 hi).resolve_left (h.weight_pos i).ne'
    exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 this)
  have e0 : V 0 = V' 0 := cell_unique h (c 0) (hz 0) (hin ▸ h0) h0'
  have e1 : V 1 = V' 1 := cell_unique h (c 1) (hz 1) (e0 ▸ h1) h1'
  have e2 : V 2 = V' 2 := cell_unique h (c 2) (hz 2) (e1 ▸ h2) h2'
  have e3 : V 3 = V' 3 := cell_unique h (c 3) (hz 3) (e2 ▸ h3) h3'
  funext p
  exact match p with
    | 0 => e0
    | 1 => e1
    | 2 => e2
    | 3 => e3

/-! ## Boundedness -/

/-- Row sums of the tableau: `Σ|a_ij| ≤ κ` and `Σ|b_j − a_ij| ≤ κ` (`κ = c₄` for the four-stage
method: `row_sums_stay_below_the_last_node`). -/
structure Rows (A : Fin s → Fin s → ℝ) (b : Fin s → ℝ) (κ : ℝ) : Prop where
  ahead : ∀ i, ∑ j, |A i j| ≤ κ
  behind : ∀ i, ∑ j, |b j - A i j| ≤ κ

/-- A weighted sum of flows no larger than `R`. -/
theorem sum_flow_le {w F : Fin s → ℝ} {κ R : ℝ} (hw : ∑ j, |w j| ≤ κ) (hF : ∀ j, |F j| ≤ R)
    (hR : 0 ≤ R) : |∑ j, w j * F j| ≤ κ * R := by
  calc |∑ j, w j * F j| ≤ ∑ j, |w j * F j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |w j| * R := sum_le_sum fun j _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hF j) (abs_nonneg _)
    _ = (∑ j, |w j|) * R := (sum_mul _ _ _).symm
    _ ≤ κ * R := mul_le_mul_of_nonneg_right hw hR

/-- **One step keeps a cell inside its bound**, whatever its cutoff does: the new voltage is at
most the larger of the old one and `M + κ ζ H`, where `M` bounds the input. This is the bound
`XPole::guard` applies, so the guard never alters an exact solution. -/
theorem cell_step_bounded (h : Gauss A b) {κ : ℝ} (r : Rows A b κ) {φ : ℝ → ℝ} {H : ℝ}
    (c : Cell φ H) {z : Fin s → ℝ} {ζ : ℝ} (hz : ∀ i, 0 ≤ z i) (hζ : ∀ i, z i ≤ ζ)
    {v₀ M : ℝ} {U V : Fin s → ℝ} (hU : ∀ i, |U i| ≤ M) (hV : Solves A φ z v₀ U V)
    (hne : 0 < s) :
    |finish b v₀ (fun j => z j * φ (U j - V j))| ≤ max |v₀| (M + κ * (ζ * H)) := by
  set F : Fin s → ℝ := fun j => z j * φ (U j - V j) with hFdef
  have hH : 0 ≤ H := (abs_nonneg _).trans (c.bound 0)
  have i₀ : Fin s := ⟨0, hne⟩
  have hζ0 : 0 ≤ ζ := (hz i₀).trans (hζ i₀)
  have hF : ∀ j, |F j| ≤ ζ * H := fun j => by
    rw [hFdef, abs_mul, abs_of_nonneg (hz j)]
    exact mul_le_mul (hζ j) (c.bound _) (abs_nonneg _) hζ0
  by_cases hin : ∃ i, |V i| ≤ M
  · obtain ⟨i, hi⟩ := hin
    refine le_trans ?_ (le_max_right _ _)
    have e : finish b v₀ F = V i + ∑ j, (b j - A i j) * F j := by
      rw [hV i]
      unfold finish node
      rw [add_assoc, ← sum_add_distrib]
      exact congrArg _ (sum_congr rfl fun j _ => by ring)
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add hi (sum_flow_le (r.behind i) hF (mul_nonneg hζ0 hH)))
  · push Not at hin
    refine le_trans ?_ (le_max_left _ _)
    refine sq_le_sq.1 ?_
    rw [energy_balance h v₀ F]
    have hnode : ∀ i, node A v₀ F i = V i := fun i => (hV i).symm
    have : ∑ i, b i * node A v₀ F i * F i ≤ 0 := by
      refine sum_nonpos fun i _ => ?_
      rw [hnode i]
      -- the voltage is beyond every possible input, so the cell discharges it
      have hs : V i * φ (U i - V i) ≤ 0 := by
        have hsign := c.sign (U i - V i)
        have hUi := abs_le.1 (hU i)
        rcases lt_abs.1 (hin i) with hp | hn
        · have hlt : U i - V i < 0 := by linarith
          have hφ : φ (U i - V i) ≤ 0 := by
            by_contra hc
            push Not at hc
            nlinarith
          have hVi : 0 ≤ V i := by linarith
          exact mul_nonpos_of_nonneg_of_nonpos hVi hφ
        · have hgt : 0 < U i - V i := by linarith
          have hφ : 0 ≤ φ (U i - V i) := by
            by_contra hc
            push Not at hc
            nlinarith
          have hVi : V i ≤ 0 := by linarith
          exact mul_nonpos_of_nonpos_of_nonneg hVi hφ
      calc b i * V i * F i = b i * z i * (V i * φ (U i - V i)) := by rw [hFdef]; ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (h.weight_pos i).le (hz i)) hs
    linarith

/-- Inside the step, a cell strays from its starting voltage by at most `κ ζ H`. -/
theorem cell_nodes_bounded {κ : ℝ} (r : Rows A b κ) {φ : ℝ → ℝ} {H : ℝ}
    (c : Cell φ H) {z : Fin s → ℝ} {ζ : ℝ} (hz : ∀ i, 0 ≤ z i) (hζ : ∀ i, z i ≤ ζ)
    {v₀ : ℝ} {U V : Fin s → ℝ} (hV : Solves A φ z v₀ U V) (i : Fin s) :
    |V i| ≤ |v₀| + κ * (ζ * H) := by
  have hH : 0 ≤ H := (abs_nonneg _).trans (c.bound 0)
  have hζ0 : 0 ≤ ζ := (hz i).trans (hζ i)
  rw [hV i]
  refine (abs_add_le _ _).trans (add_le_add le_rfl (sum_flow_le (r.ahead i) (fun j => ?_) (by positivity)))
  rw [abs_mul, abs_of_nonneg (hz j)]
  exact mul_le_mul (hζ j) (c.bound _) (abs_nonneg _) hζ0

/-- Everything one pole does over all steps: step `n` starts at `v n`, has angles `z n` and input
`U n`, and passes `V n` or `U n − V n` on. -/
structure Run (A : Fin s → Fin s → ℝ) (b : Fin s → ℝ) (φ : ℝ → ℝ) (ζ : ℝ)
    (v : ℕ → ℝ) (z U V : ℕ → Fin s → ℝ) : Prop where
  angle_nonneg : ∀ n i, 0 ≤ z n i
  angle_le : ∀ n i, z n i ≤ ζ
  solves : ∀ n, Solves A φ (z n) (v n) (U n) (V n)
  next : ∀ n, v (n + 1) = finish b (v n) (fun j => z n j * φ (U n j - V n j))

/-- A pole whose input stays below `M` stays below `max |v₀| (M + κ ζ H)` **for ever**. -/
theorem run_bounded (h : Gauss A b) {κ : ℝ} (r : Rows A b κ) (hne : 0 < s) {φ : ℝ → ℝ} {H ζ : ℝ}
    (c : Cell φ H) {v : ℕ → ℝ} {z U V : ℕ → Fin s → ℝ} (run : Run A b φ ζ v z U V) {M : ℝ}
    (hU : ∀ n i, |U n i| ≤ M) (n : ℕ) : |v n| ≤ max |v 0| (M + κ * (ζ * H)) := by
  induction n with
  | zero => exact le_max_left _ _
  | succ n ih =>
    rw [run.next n]
    exact (cell_step_bounded h r c (run.angle_nonneg n) (run.angle_le n) (hU n) (run.solves n)
      hne).trans (max_le ih (le_max_right _ _))

/-- What a pole passes on is bounded too, low-pass or high-pass. -/
theorem run_output_bounded (h : Gauss A b) {κ : ℝ} (r : Rows A b κ) (hne : 0 < s) {φ : ℝ → ℝ}
    {H ζ : ℝ} (c : Cell φ H) {v : ℕ → ℝ} {z U V : ℕ → Fin s → ℝ} (run : Run A b φ ζ v z U V)
    {M : ℝ} (hU : ∀ n i, |U n i| ≤ M) :
    ∃ M', ∀ n i, |V n i| ≤ M' ∧ |U n i - V n i| ≤ M' := by
  refine ⟨M + (max |v 0| (M + κ * (ζ * H)) + κ * (ζ * H)), fun n i => ?_⟩
  have hv := run_bounded h r hne c run hU n
  have hVi := (cell_nodes_bounded r c (run.angle_nonneg n) (run.angle_le n) (run.solves n) i).trans
    (add_le_add hv le_rfl)
  have hM : 0 ≤ M := (abs_nonneg _).trans (hU n i)
  exact ⟨by linarith, (abs_sub _ _).trans (add_le_add (hU n i) hVi)⟩

/-- **The filter is bounded for ever, in all sixteen modes.** Its loop input is bounded because
the input stage and the resonance amplifier saturate. Then every voltage has one bound for all
steps, for any cutoffs up to `ζ` per step, any resonance and any input, all of them free to
change at every node. The bound does not depend on how they move. -/
theorem ladder_bounded (h : Gauss A b) {κ : ℝ} (r : Rows A b κ) (hne : 0 < s)
    {φ : Fin 4 → ℝ → ℝ} {H ζ : ℝ} (c : ∀ p, Cell (φ p) H) (high : Fin 4 → Bool)
    {v : Fin 4 → ℕ → ℝ} {z U V : Fin 4 → ℕ → Fin s → ℝ}
    (run : ∀ p, Run A b (φ p) ζ (v p) (z p) (U p) (V p))
    (wire : ∀ p : Fin 3, ∀ n i, U p.succ n i =
      if high p.castSucc then U p.castSucc n i - V p.castSucc n i else V p.castSucc n i)
    {M : ℝ} (hM : ∀ n i, |U 0 n i| ≤ M) :
    ∃ L, ∀ p n, |v p n| ≤ L := by
  have next : ∀ p : Fin 3, (∃ M, ∀ n i, |U p.castSucc n i| ≤ M) → ∃ M, ∀ n i, |U p.succ n i| ≤ M := by
    rintro p ⟨M, hM⟩
    obtain ⟨M', hM'⟩ := run_output_bounded h r hne (c p.castSucc) (run p.castSucc) hM
    refine ⟨M', fun n i => ?_⟩
    rw [wire p n i]
    split
    exacts [(hM' n i).2, (hM' n i).1]
  have b0 : ∃ M, ∀ n i, |U 0 n i| ≤ M := ⟨M, hM⟩
  have b1 : ∃ M, ∀ n i, |U 1 n i| ≤ M := next 0 b0
  have b2 : ∃ M, ∀ n i, |U 2 n i| ≤ M := next 1 b1
  have b3 : ∃ M, ∀ n i, |U 3 n i| ≤ M := next 2 b2
  have each : ∀ p, ∃ L, ∀ n, |v p n| ≤ L := by
    intro p
    have : ∃ M, ∀ n i, |U p n i| ≤ M :=
      match p with
      | 0 => b0
      | 1 => b1
      | 2 => b2
      | 3 => b3
    obtain ⟨M, hM⟩ := this
    exact ⟨_, run_bounded h r hne (c p) (run p) hM⟩
  choose L hL using each
  exact ⟨∑ p, |L p|, fun p n => (hL p n).trans ((le_abs_self _).trans
    (single_le_sum (f := fun p => |L p|) (fun q _ => abs_nonneg _) (mem_univ p)))⟩

/-! ## The transistor pair is such a cell -/

theorem tanh_sub (x y : ℝ) :
    Real.tanh x - Real.tanh y = Real.sinh (x - y) / (Real.cosh x * Real.cosh y) := by
  have hx := (Real.cosh_pos x).ne'
  have hy := (Real.cosh_pos y).ne'
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_sub]
  field_simp

/-- `sinh d ≤ d (cosh d + 1) / 2`: the chord bound behind `tanh`'s unit slope. -/
theorem sinh_le_chord {d : ℝ} (hd : 0 ≤ d) : Real.sinh d ≤ d * ((Real.cosh d + 1) / 2) := by
  have key : MonotoneOn (fun t : ℝ => t * ((Real.cosh t + 1) / 2) - Real.sinh t) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) ?_
    intro t ht
    rw [interior_Ici] at ht
    have hder : HasDerivAt (fun t : ℝ => t * ((Real.cosh t + 1) / 2) - Real.sinh t)
        (1 * ((Real.cosh t + 1) / 2) + t * (Real.sinh t / 2) - Real.cosh t) t :=
      ((hasDerivAt_id t).mul (((Real.hasDerivAt_cosh t).add_const 1).div_const 2)).sub
        (Real.hasDerivAt_sinh t)
    rw [hder.deriv]
    -- with u = t/2: 1 + t sinh t − cosh t = 2 sinh u (t cosh u − sinh u) ≥ 0 as sinh u ≤ u cosh u
    have ht0 : 0 ≤ t := le_of_lt ht
    have hu : t = 2 * (t / 2) := by ring
    have hsu : 0 ≤ Real.sinh (t / 2) := Real.sinh_nonneg_iff.2 (by linarith)
    have hcu : 1 ≤ Real.cosh (t / 2) := Real.one_le_cosh _
    have hs2 : Real.sinh t = 2 * Real.sinh (t / 2) * Real.cosh (t / 2) := by
      conv_lhs => rw [hu]
      exact Real.sinh_two_mul _
    have hc2 : Real.cosh t = 1 + 2 * Real.sinh (t / 2) ^ 2 := by
      conv_lhs => rw [hu]
      rw [Real.cosh_two_mul, Real.cosh_sq]; ring
    have hle : Real.sinh (t / 2) ≤ t * Real.cosh (t / 2) := by
      -- sinh u ≤ 2u cosh u from sinh u = ∫ cosh ≤ u cosh u
      have hconv : Real.sinh (t / 2) - Real.sinh 0 ≤ Real.cosh (t / 2) * (t / 2 - 0) := by
        refine (convex_Icc (0 : ℝ) (t / 2)).image_sub_le_mul_sub_of_deriv_le
          (f := Real.sinh) (by fun_prop) (by fun_prop) (fun x hx => ?_) 0
          (Set.left_mem_Icc.2 (by linarith)) (t / 2) (Set.right_mem_Icc.2 (by linarith)) (by linarith)
        rw [interior_Icc] at hx
        rw [Real.deriv_sinh]
        exact Real.cosh_le_cosh.2 (by rw [abs_of_pos hx.1, abs_of_nonneg (by linarith)]; exact hx.2.le)
      rw [Real.sinh_zero] at hconv
      nlinarith
    rw [hs2, hc2]
    nlinarith [mul_nonneg hsu (sub_nonneg.2 hle)]
  have h0 := key (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hd) hd
  simp only [zero_mul, Real.sinh_zero, sub_zero] at h0
  linarith

/-- `tanh` rises, and never faster than its argument. -/
theorem tanh_firm (x y : ℝ) :
    (Real.tanh x - Real.tanh y) ^ 2 ≤ (Real.tanh x - Real.tanh y) * (x - y) := by
  wlog hxy : y ≤ x generalizing x y
  · have := this y x (le_of_not_ge hxy)
    nlinarith
  have hd : 0 ≤ x - y := sub_nonneg.2 hxy
  have hpos : 0 < Real.cosh x * Real.cosh y := mul_pos (Real.cosh_pos x) (Real.cosh_pos y)
  have h0 : 0 ≤ Real.tanh x - Real.tanh y := by
    rw [tanh_sub]; exact div_nonneg (Real.sinh_nonneg_iff.2 hd) hpos.le
  have h1 : Real.tanh x - Real.tanh y ≤ x - y := by
    rw [tanh_sub, div_le_iff₀ hpos]
    have hprod : (Real.cosh (x - y) + 1) / 2 ≤ Real.cosh x * Real.cosh y := by
      have e : Real.cosh x * Real.cosh y = (Real.cosh (x + y) + Real.cosh (x - y)) / 2 := by
        rw [Real.cosh_add, Real.cosh_sub]; ring
      rw [e]
      linarith [Real.one_le_cosh (x + y)]
    exact (sinh_le_chord hd).trans (mul_le_mul_of_nonneg_left hprod hd)
  nlinarith

theorem abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 := by
  have hc := Real.cosh_pos x
  have hs := Real.cosh_sq x
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos hc, div_lt_one hc]
  exact abs_lt_of_sq_lt_sq (by linarith) hc.le

/-- **The cell of the circuit**, `φ(e) = h (tanh(e/h + ε) − tanh ε)` with headroom `h` and
transistor mismatch `ε`, satisfies `Cell`. Its current stays below `h (1 + |tanh ε|)`. -/
theorem pair_is_cell {h : ℝ} (hh : 0 < h) (ε : ℝ) :
    Cell (fun e => h * (Real.tanh (e / h + ε) - Real.tanh ε)) (h * (1 + |Real.tanh ε|)) where
  firm x y := by
    have k := tanh_firm (x / h + ε) (y / h + ε)
    have e : (x / h + ε) - (y / h + ε) = (x - y) / h := by ring
    rw [e] at k
    have hsq : 0 < h ^ 2 := by positivity
    have k' := mul_le_mul_of_nonneg_left k hsq.le
    have e2 : h ^ 2 * ((Real.tanh (x / h + ε) - Real.tanh (y / h + ε)) * ((x - y) / h))
        = h * (Real.tanh (x / h + ε) - Real.tanh (y / h + ε)) * (x - y) := by
      field_simp
    rw [e2] at k'
    nlinarith
  zero := by simp
  bound x := by
    rw [abs_mul, abs_of_pos hh]
    refine mul_le_mul_of_nonneg_left ?_ hh.le
    exact (abs_sub _ _).trans (add_le_add (abs_tanh_lt_one _).le le_rfl)

/-! ## The direct loop, the runaway mode and the pitch hold -/

/-- `tanh` lies below its tangents ahead of a point `x ≥ 0`. -/
theorem tanh_le_tangent {x d : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) :
    Real.tanh (x + d) ≤ Real.tanh x + (1 - Real.tanh x ^ 2) * d := by
  have hf := tanh_firm d 0
  rw [Real.tanh_zero, sub_zero, sub_zero] at hf
  have ht0 : 0 ≤ Real.tanh x := by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_nonneg (Real.sinh_nonneg_iff.2 hx) (Real.cosh_pos x).le
  have hs0 : 0 ≤ Real.tanh d := by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_nonneg (Real.sinh_nonneg_iff.2 hd) (Real.cosh_pos d).le
  have hsd : Real.tanh d ≤ d := by
    rcases hs0.eq_or_lt with h0 | hpos
    · rw [← h0]; exact hd
    · nlinarith
  have hden : 0 < 1 + Real.tanh x * Real.tanh d := by positivity
  have hadd : Real.tanh (x + d) = (Real.tanh x + Real.tanh d) / (1 + Real.tanh x * Real.tanh d) := by
    have hcx := (Real.cosh_pos x).ne'
    have hcd := (Real.cosh_pos d).ne'
    have hne : Real.cosh x * Real.cosh d + Real.sinh x * Real.sinh d ≠ 0 := by
      rw [← Real.cosh_add]; exact (Real.cosh_pos _).ne'
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
      Real.sinh_add, Real.cosh_add]
    have hne' : 1 + Real.sinh x / Real.cosh x * (Real.sinh d / Real.cosh d) ≠ 0 := by
      have : 1 + Real.sinh x / Real.cosh x * (Real.sinh d / Real.cosh d)
          = (Real.cosh x * Real.cosh d + Real.sinh x * Real.sinh d) / (Real.cosh x * Real.cosh d) := by
        field_simp
      rw [this]; exact div_ne_zero hne (mul_ne_zero hcx hcd)
    field_simp
  have hsq : Real.tanh x ^ 2 ≤ 1 := by
    have := abs_tanh_lt_one x
    rw [abs_of_nonneg ht0] at this
    nlinarith
  rw [hadd, div_le_iff₀ hden]
  nlinarith [mul_nonneg (sub_nonneg.2 hsq) (sub_nonneg.2 hsd),
    mul_nonneg (mul_nonneg (sub_nonneg.2 hsq) hd) (mul_nonneg ht0 hs0)]

/-- **Newton's method on the direct loop climbs and never overshoots.** Four high-pass poles
make `y + k c tanh(y/c) = a` with `k, a ≥ 0`. From a start below the root, the next iterate is
further up and still below it. -/
theorem loop_newton_climbs {k c a y : ℝ} (hk : 0 ≤ k) (hc : 0 < c) (hy : 0 ≤ y)
    (hbelow : y + k * c * Real.tanh (y / c) ≤ a) :
    let y' := y + (a - y - k * c * Real.tanh (y / c)) / (1 + k * (1 - Real.tanh (y / c) ^ 2))
    y ≤ y' ∧ y' + k * c * Real.tanh (y' / c) ≤ a := by
  intro y'
  set t := Real.tanh (y / c) with ht
  have hsq : t ^ 2 ≤ 1 := by
    have := abs_tanh_lt_one (y / c)
    rw [← ht] at this
    nlinarith [abs_nonneg t, sq_abs t]
  have hden : 0 < 1 + k * (1 - t ^ 2) := by nlinarith [mul_nonneg hk (sub_nonneg.2 hsq)]
  have hstep : 0 ≤ (a - y - k * c * t) / (1 + k * (1 - t ^ 2)) := div_nonneg (by linarith) hden.le
  refine ⟨by show y ≤ y + _; linarith, ?_⟩
  set δ := (a - y - k * c * t) / (1 + k * (1 - t ^ 2)) with hδ
  have hδeq : δ * (1 + k * (1 - t ^ 2)) = a - y - k * c * t := by
    rw [hδ]; field_simp
  have htan : Real.tanh ((y + δ) / c) ≤ t + (1 - t ^ 2) * (δ / c) := by
    have := tanh_le_tangent (x := y / c) (d := δ / c) (by positivity) (by positivity)
    rwa [← add_div] at this
  show (y + δ) + k * c * Real.tanh ((y + δ) / c) ≤ a
  have hkc : 0 ≤ k * c := mul_nonneg hk hc.le
  have h1 := mul_le_mul_of_nonneg_left htan hkc
  have e : k * c * (t + (1 - t ^ 2) * (δ / c)) = k * c * t + k * (1 - t ^ 2) * δ := by
    field_simp
  rw [e] at h1
  nlinarith

/-- Bernoulli's two leading terms. -/
theorem two_terms_le {σ : ℝ} (hσ : 0 ≤ σ) (n : ℕ) :
    σ ^ (n + 1) + (n + 1) * σ ^ n ≤ (σ + 1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 0 ≤ σ + 1 := by linarith
    have h2 : 0 ≤ (n + 1 : ℝ) * σ ^ n := by positivity
    have h3 := mul_le_mul_of_nonneg_right ih h1
    calc σ ^ (n + 1 + 1) + (((n + 1 : ℕ) : ℝ) + 1) * σ ^ (n + 1)
        ≤ (σ ^ (n + 1) + (n + 1) * σ ^ n) * (σ + 1) := by
          push_cast
          have : (σ ^ (n + 1) + (n + 1) * σ ^ n) * (σ + 1)
              = σ ^ (n + 1 + 1) + ((n + 1 : ℝ) + 1) * σ ^ (n + 1) + (n + 1) * σ ^ n := by ring
          rw [this]; linarith
      _ ≤ (σ + 1) ^ (n + 1) * (σ + 1) := h3
      _ = (σ + 1) ^ (n + 1 + 1) := by ring

/-- **How fast a loop with a single low-pass can run away.** With `n` high-pass poles beside it, a
real growth rate `σ > 0`, in units of the cutoff that all poles share, solves
`(σ + 1)^(n+1) = k σⁿ`. It is at most `k − (n + 1)`, which is why `Wiring::fastest` may use
`k − n` times the cutoff for equal poles. -/
theorem runaway_rate_le {k σ : ℝ} {n : ℕ} (hσ : 0 < σ) (h : (σ + 1) ^ (n + 1) = k * σ ^ n) :
    σ ≤ k - (n + 1) := by
  have hn : 0 < σ ^ n := by positivity
  have h1 := two_terms_le hσ.le n
  rw [h] at h1
  have h2 : (σ + (n + 1)) * σ ^ n ≤ k * σ ^ n := by
    calc (σ + (n + 1)) * σ ^ n = σ ^ (n + 1) + (n + 1) * σ ^ n := by ring
      _ ≤ _ := h1
  have := le_of_mul_le_mul_right h2 hn
  linarith

/-- **Pitch hold.** `W = ⟨e φ(e)⟩` is the work a cell's current does and `Q = ⟨e²⟩` the work a
resistor's would. Dividing the bias by `W / Q` makes the two equal at every level, so the pole
keeps its frequency however hard the cell saturates. -/
theorem hold_restores_the_pole {W Q : ℝ} (hW : 0 < W) (hQ : 0 < Q) : 1 / (W / Q) * W = Q := by
  field_simp

end Exco

#print axioms Exco.energy_balance
#print axioms Exco.cell_unique
#print axioms Exco.loop_unique
#print axioms Exco.cell_step_bounded
#print axioms Exco.ladder_bounded
#print axioms Exco.pair_is_cell
#print axioms Exco.loop_newton_climbs
#print axioms Exco.runaway_rate_le
