module
prelude
public import Expected
import Init.Omega
import Init.Data.Nat.Bitwise.Lemmas
import Init.Data.BitVec.Lemmas
import Anneal.MirSymExec.V2
import Anneal.MirWp.Scalars

open Trusted.MirAst Trusted.MirSemantics Anneal.MirSymExec.V2 Anneal.MirWp

namespace Proof
open Spec

/-! ## Scalar arithmetic of the shipped bodies -/

theorem mod32 : intWidthModulus .i32 = 4294967296 := rfl
theorem modIsize : intWidthModulus .isize = 18446744073709551616 := rfl

theorem toNat128 {n : Nat} (h : n < 18446744073709551616) :
    (BitVec.ofNat 128 n).toNat = n := by
  change n % (2 ^ 128) = n
  apply Nat.mod_eq_of_lt; omega

theorem dec32 {n : Nat} (h : n < 4294967296) :
    decodeScalar ⟨.i32, false, BitVec.ofNat 128 n⟩ = Int.ofNat n := by
  rw [decodeScalar_unsigned_of_lt (by rw [mod32, toNat128 (by omega)]; exact h), toNat128 (by omega)]

theorem lt32 {a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296) :
    valBinOp? .lt (u32Of a) (u32Of b) = some (.bool (decide (a < b))) := by
  unfold valBinOp? u32Of
  rw [(evalBinOp_cmp_eq .i32 false _ _).2.2.1, dec32 ha, dec32 hb]
  simp only [Option.some.injEq, Val.bool.injEq, decide_eq_decide]
  exact Int.ofNat_lt

theorem gt32 {a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296) :
    valBinOp? .gt (u32Of a) (u32Of b) = some (.bool (decide (a > b))) := by
  unfold valBinOp? u32Of
  rw [(evalBinOp_cmp_eq .i32 false _ _).2.2.2.2.1, dec32 ha, dec32 hb]
  simp only [Option.some.injEq, Val.bool.injEq, decide_eq_decide]
  exact Int.ofNat_lt

theorem ge32 {a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296) :
    valBinOp? .ge (u32Of a) (u32Of b) = some (.bool (decide (a ≥ b))) := by
  unfold valBinOp? u32Of
  rw [(evalBinOp_cmp_eq .i32 false _ _).2.2.2.2.2, dec32 ha, dec32 hb]
  simp only [Option.some.injEq, Val.bool.injEq, decide_eq_decide]
  exact Int.ofNat_le

theorem add32 {a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296) :
    valBinOp? .add (u32Of a) (u32Of b) = some (u32Of ((a + b) % 4294967296)) := by
  unfold valBinOp? u32Of
  rw [evalBinOp_add_unsigned_eq .i32 (by rw [mod32, toNat128 (by omega)]; exact ha)
    (by rw [mod32, toNat128 (by omega)]; exact hb), toNat128 (by omega), toNat128 (by omega), mod32]
  rfl

theorem mul32 {a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296) :
    valBinOp? .mul (u32Of a) (u32Of b) = some (u32Of ((a * b) % 4294967296)) := by
  unfold valBinOp? u32Of
  rw [evalBinOp_mul_unsigned_eq .i32 (by rw [mod32, toNat128 (by omega)]; exact ha)
    (by rw [mod32, toNat128 (by omega)]; exact hb), toNat128 (by omega), toNat128 (by omega), mod32]
  rfl

theorem truncU {n : Nat} (h : n < 18446744073709551616) :
    truncateBits .isize (BitVec.ofNat 128 n) = BitVec.ofNat 128 n :=
  truncateBits_of_toNat_lt (by rw [modIsize, toNat128 h]; exact h)

theorem andU {a b : Nat} (ha : a < 18446744073709551616) (hb : b < 18446744073709551616) :
    valBinOp? .bitAnd (usizeOf a) (usizeOf b) = some (usizeOf (Nat.land a b)) := by
  have hl : Nat.land a b < 18446744073709551616 := Nat.lt_of_le_of_lt Nat.and_le_left ha
  unfold valBinOp? usizeOf
  rw [evalBinOp_bitAnd_eq .isize false _ _ (by rw [modIsize, toNat128 ha]; exact ha)
    (by rw [modIsize, toNat128 hb]; exact hb), toNat128 ha, toNat128 hb, truncU hl]

theorem addU {a b : Nat} (ha : a < 18446744073709551616) (hb : b < 18446744073709551616) :
    valBinOp? .add (usizeOf a) (usizeOf b) = some (usizeOf ((a + b) % 18446744073709551616)) := by
  unfold valBinOp? usizeOf
  rw [evalBinOp_add_unsigned_eq .isize (by rw [modIsize, toNat128 ha]; exact ha)
    (by rw [modIsize, toNat128 hb]; exact hb), toNat128 ha, toNat128 hb, modIsize]
  rfl

theorem subU {a b : Nat} (ha : a < 18446744073709551616) (hb : b < 18446744073709551616) :
    valBinOp? .sub (usizeOf a) (usizeOf b) =
      some (usizeOf ((a + (18446744073709551616 - b)) % 18446744073709551616)) := by
  unfold valBinOp? usizeOf
  rw [evalBinOp_sub_unsigned_eq .isize (by rw [modIsize, toNat128 ha]; exact ha)
    (by rw [modIsize, toNat128 hb]; exact hb), toNat128 ha, toNat128 hb, modIsize]
  rfl

theorem land31 (x : Nat) : Nat.land x 31 = x % 32 := Nat.and_two_pow_sub_one_eq_mod x 5

/-! ## Value typing -/

theorem ck32 {n : Nat} (h : n < 4294967296) : checkValV2 (u32Of n) (.int .i32 false) = true := by
  unfold u32Of checkValV2 checkVal Val.ty?
  dsimp only
  have hwf : ScalarVal.wf ⟨.i32, false, BitVec.ofNat 128 n⟩ = true := by
    unfold ScalarVal.wf; dsimp only
    rw [truncateBits_of_toNat_lt (by rw [mod32, toNat128 (by omega)]; exact h)]
    exact beq_self_eq_true _
  rw [hwf]; rfl

theorem ckU {n : Nat} (h : n < 18446744073709551616) :
    checkValV2 (usizeOf n) (.int .isize false) = true := by
  unfold usizeOf checkValV2 checkVal Val.ty?
  dsimp only
  have hwf : ScalarVal.wf ⟨.isize, false, BitVec.ofNat 128 n⟩ = true := by
    unfold ScalarVal.wf; dsimp only
    rw [truncU h]; exact beq_self_eq_true _
  rw [hwf]; rfl

theorem ckB (b : Bool) : checkValV2 (.bool b) .bool = true := rfl

/-- The inverse of `ck32` and `ckU`: a well-typed argument is such a number. -/
theorem int_inv {w : IntWidth} {m : Nat} (hw : intWidthModulus w = m) (hm : m ≤ 18446744073709551616)
    (hm0 : 0 < m) {v : Val} (h : checkValV2 v (.int w false) = true) :
    ∃ n, n < m ∧ v = .scalar ⟨w, false, BitVec.ofNat 128 n⟩ := by
  cases v with
  | scalar sv =>
    cases sv with
    | mk width signed bits =>
      have hwf : ScalarVal.wf ⟨width, signed, bits⟩ = true := by
        cases hW : ScalarVal.wf ⟨width, signed, bits⟩ with
        | true => rfl
        | false =>
          unfold checkValV2 checkVal Val.ty? at h
          dsimp only at h
          rw [hW] at h
          cases h
      have hty : MirTy.beq (.int width signed) (.int w false) = true := by
        unfold checkValV2 checkVal Val.ty? at h
        dsimp only at h
        rw [hwf] at h
        exact h
      have hws : width = w ∧ signed = false := by
        cases width <;> cases w <;> cases signed <;> first | exact ⟨rfl, rfl⟩ | cases hty
      obtain ⟨rfl, rfl⟩ := hws
      have hlt : bits.toNat < m := by
        have h2 := hwf
        unfold ScalarVal.wf at h2
        dsimp only at h2
        have h4 := toNat_truncateBits width bits
        rw [eq_of_beq h2, hw] at h4
        rw [h4]; exact Nat.mod_lt _ hm0
      refine ⟨bits.toNat, hlt, ?_⟩
      apply congrArg
      apply congrArg
      apply bitVec_eq_of_toNat_eq
      rw [toNat128 (by omega)]
  | boxPtr _ len => cases len <;> cases h
  | optionVal o => cases o <;> cases h
  | _ => cases h

theorem u32_inv {v : Val} (h : checkValV2 v (.int .i32 false) = true) :
    ∃ n, n < 4294967296 ∧ v = u32Of n := int_inv mod32 (by decide) (by decide) h

theorem usize_inv {v : Val} (h : checkValV2 v (.int .isize false) = true) :
    ∃ n, n < 18446744073709551616 ∧ v = usizeOf n := int_inv modIsize (by decide) (by decide) h

/-! ## From a path tree to the contract -/

theorem evB {args : List Val} {base : MemoryState} {op : BinOp} {l r : SymValV2} {lv rv : Val}
    (hl : l.evalFrom args base = some lv) (hr : r.evalFrom args base = some rv) :
    (SymValV2.binOp op l r).evalFrom args base = valBinOp? op lv rv := by
  rw [SymValV2.evalFrom_binOp, hl, hr]

theorem evPair {args : List Val} {base : MemoryState} {ty : MirTy} {a b : SymValV2} {va vb : Val}
    (ha : a.evalFrom args base = some va) (hb : b.evalFrom args base = some vb) :
    (SymValV2.structVal ty [a, b]).evalFrom args base = some (.tuple [va, vb]) := by
  rw [SymValV2.evalFrom_structVal]
  unfold evalSymValsV2From
  dsimp only [List.foldr]
  rw [ha, hb]

theorem hsplit {p : Program} {q : Query} {base : MemoryState} {post : TerminalOut → Prop}
    {cb : BasicBlockId → FrameState → MemoryState → Prop}
    {cc : DefId → List Val → LocalId → BasicBlockId → FrameState → MemoryState → Prop}
    {cond : SymValV2} {obs : List SymObligationV2} {tf tt : SymTreeV2} (c : Bool)
    (hObs : symObligationsHoldV2From q.args base obs)
    (hc : cond.evalFrom q.args base = some (.bool c))
    (hf : c = false → SymTreeHoldsV2From p q base post cb cc tf)
    (ht : c = true → SymTreeHoldsV2From p q base post cb cc tt) :
    SymTreeHoldsV2From p q base post cb cc (.splitBool cond obs tf tt) :=
  ⟨hObs, c, hc, hf, ht⟩

theorem exact_of_tree_total {p : Program} {defId : DefId} {body : Body}
    {q : Query} {cuts : SymCutConfigV2} {fuel : Nat} {tree : SymTreeV2} {out : TerminalOut}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 p body = true)
    (hValid : ValidEntryArgsV2 body q)
    (hNoRaw : tyListHasRawPtrV2 ((body.locals.drop 1).take body.argumentCount) = false)
    (hArgLen : ∀ k, k < body.argumentCount →
      ∃ v, Trusted.MirSemantics.getElem? q.args k = some v)
    (hExec : symExecTreeV2 body cuts fuel (initSymFrameV2 defId body) [] = .ok tree)
    (hHolds : SymTreeHoldsV2 (entryProgForBody p defId) q (fun o => o = out)
      (fun _ _ _ => False) (fun _ _ _ _ _ _ => False) tree) :
    WellFormedV2 (entryProgForBody p defId) q ∧
      BehaviorV2 (entryProgForBody p defId) q out ∧
      ¬ DivergesV2 (entryProgForBody p defId) q ∧
      ∀ post : TerminalOut → Prop, post out →
        SatisfiesPostV2 (entryProgForBody p defId) q post := by
  let ctx : BodyCtx := ⟨p, defId, body⟩
  have hInit := ctx.initStateV2_ok_frameV2 hBody hAdm hValid hNoRaw
  have hConc := initSymFrameV2_concretize (defId := defId) (cm := q.callerMem) hArgLen
  have hWf := initSymFrameV2_locals_wf defId body
  have hBody' : Trusted.MirSemantics.getElem? (entryProgForBody p defId).bodies defId =
      some body := hBody
  have hRuns := symExecTreeV2_sound hValid.1 (fun _ _ _ h => False.elim h)
    (fun _ _ _ _ _ _ h => False.elim h) hBody' rfl hWf hConc hExec hHolds
  let ⟨_, hExecProg⟩ := execProgV2_of_runsV2 hInit hRuns
  exact spec_and_behaviorV2_of_exec_eq hExecProg

/-- What `exact_of_tree_total` yields for the body `d`, arguments `args` and result `out`. -/
abbrev Exact (d : DefId) (args : List Val) (cm : CallerMemory) (out : Val) : Prop :=
  WellFormedV2 (entryProgForBody Captured.program d) ⟨args, cm⟩ ∧
    BehaviorV2 (entryProgForBody Captured.program d) ⟨args, cm⟩ (.returned ⟨out, cm⟩) ∧
    ¬ DivergesV2 (entryProgForBody Captured.program d) ⟨args, cm⟩ ∧
    ∀ post : TerminalOut → Prop, post (.returned ⟨out, cm⟩) →
      SatisfiesPostV2 (entryProgForBody Captured.program d) ⟨args, cm⟩ post

abbrev u32Ty : MirTy := .int .i32 false
abbrev uTy : MirTy := .int .isize false
abbrev c32 (n : Nat) : SymValV2 := .conc (u32Of n)
abbrev cU (n : Nat) : SymValV2 := .conc (usizeOf n)
abbrev ck (v : SymValV2) (t : MirTy) : SymObligationV2 := .checkVal v t

/-! ## `step_count` -/

abbrev countTree : SymTreeV2 :=
  .splitBool (.binOp .lt (.arg 0) (c32 64))
    [ck (.arg 0) u32Ty, ck (.binOp .lt (.arg 0) (c32 64)) .bool]
    (.ret u32Ty (c32 64) [ck (c32 64) u32Ty] .entry)
    (.ret u32Ty (.binOp .add (.arg 0) (c32 1))
      [ck (.arg 0) u32Ty, ck (.binOp .add (.arg 0) (c32 1)) u32Ty] .entry)

set_option maxRecDepth 100000 in
theorem countExec : symExecTreeV2 Captured.body_0 SymCutConfigV2.empty 200
    (initSymFrameV2 0 Captured.body_0) [] = .ok countTree := rfl

def countR (w : Nat) : Nat := if w < 64 then w + 1 else 64

set_option maxRecDepth 100000 in
theorem count_exact (w : Nat) (hw : w < 4294967296) (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) : Exact 0 [u32Of w] cm (u32Of (countR w)) := by
  refine exact_of_tree_total (p := Captured.program) (defId := 0) (body := Captured.body_0)
    rfl rfl ⟨hCM, ?_, rfl, rfl, rfl⟩ rfl ?_ countExec ?_
  · change (checkValV2 (u32Of w) u32Ty && true) = true
    rw [ck32 hw]; rfl
  · intro j hj
    match j, hj with
    | 0, _ => exact ⟨_, rfl⟩
    | n + 1, h => exact absurd h (by change ¬ (n + 1 < 1); omega)
  · have hc : (SymValV2.binOp .lt (.arg 0) (c32 64)).evalFrom [u32Of w] (entryMemoryWithCaller cm)
        = some (.bool (decide (w < 64))) := by rw [evB rfl rfl, lt32 hw (by decide)]
    refine hsplit (decide (w < 64)) ⟨⟨_, rfl, ck32 hw⟩, ⟨_, hc, ckB _⟩, trivial⟩ hc
      (fun h => ?_) (fun h => ?_)
    · have h' : ¬ w < 64 := of_decide_eq_false h
      refine SymTreeHoldsV2.ret_entry ⟨⟨_, rfl, ck32 (by decide)⟩, trivial⟩ hCM rfl rfl rfl ?_
      unfold countR; rw [ite_eq_right h']
    · have h' : w < 64 := of_decide_eq_true h
      have ha : (SymValV2.binOp .add (.arg 0) (c32 1)).evalFrom [u32Of w] (entryMemoryWithCaller cm)
          = some (u32Of (w + 1)) := by
        rw [evB rfl rfl, add32 hw (by decide), Nat.mod_eq_of_lt (by omega)]
      refine SymTreeHoldsV2.ret_entry ⟨⟨_, rfl, ck32 hw⟩, ⟨_, ha, ck32 (by omega)⟩, trivial⟩ hCM ha
        rfl rfl ?_
      unfold countR; rw [ite_eq_left h']

theorem count_math (w : Nat) :
    1 ≤ countR w ∧ countR w ≤ 64 ∧ (w < 64 → w < countR w) ∧ countR w ≤ w + 1 := by
  unfold countR; split <;> omega

/-! ## `halve` -/

abbrev pairTy : MirTy := .struct_ ⟨423746251, 8, 2, [0, 4]⟩ [u32Ty, u32Ty]
abbrev dbl (k : Nat) : SymValV2 := .binOp .mul (c32 2) (.arg k)
abbrev same : SymValV2 := .structVal pairTy [.arg 0, .arg 1]
abbrev sameObs : List SymObligationV2 :=
  [ck (.arg 0) u32Ty, ck (.arg 1) u32Ty, ck (.arg 0) u32Ty, ck (.arg 1) u32Ty, ck same pairTy]
abbrev twice : SymValV2 := .structVal pairTy [dbl 0, dbl 1]

abbrev halveTree : SymTreeV2 :=
  .splitBool (.binOp .gt (.arg 1) (c32 32))
    [ck (.arg 1) u32Ty, ck (.binOp .gt (.arg 1) (c32 32)) .bool]
    (.splitBool (.binOp .ge (.arg 0) (.arg 1))
      [ck (.arg 0) u32Ty, ck (.arg 1) u32Ty, ck (.binOp .ge (.arg 0) (.arg 1)) .bool]
      (.ret pairTy twice
        [ck (.arg 0) u32Ty, ck (dbl 0) u32Ty, ck (.arg 1) u32Ty, ck (dbl 1) u32Ty,
          ck (dbl 0) u32Ty, ck (dbl 1) u32Ty, ck twice pairTy] .entry)
      (.ret pairTy same sameObs .entry))
    (.ret pairTy same sameObs .entry)

set_option maxRecDepth 100000 in
theorem halveExec : symExecTreeV2 Captured.body_1 SymCutConfigV2.empty 200
    (initSymFrameV2 1 Captured.body_1) [] = .ok halveTree := rfl

def halveJ (i n : Nat) : Nat := if n > 32 then i else if i ≥ n then i else 2 * i
def halveM (i n : Nat) : Nat := if n > 32 then n else if i ≥ n then n else 2 * n

theorem ckPair {a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296) :
    checkValV2 (.tuple [u32Of a, u32Of b]) pairTy = true := by
  change (checkValV2 (u32Of a) u32Ty && (checkValV2 (u32Of b) u32Ty && true)) = true
  rw [ck32 ha, ck32 hb]; rfl

set_option maxRecDepth 100000 in
theorem halve_exact (i n : Nat) (hi : i < 4294967296) (hn : n < 4294967296) (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) :
    Exact 1 [u32Of i, u32Of n] cm (.tuple [u32Of (halveJ i n), u32Of (halveM i n)]) := by
  refine exact_of_tree_total (p := Captured.program) (defId := 1) (body := Captured.body_1)
    rfl rfl ⟨hCM, ?_, rfl, rfl, rfl⟩ rfl ?_ halveExec ?_
  · change (checkValV2 (u32Of i) u32Ty && (checkValV2 (u32Of n) u32Ty && true)) = true
    rw [ck32 hi, ck32 hn]; rfl
  · intro j hj
    match j, hj with
    | 0, _ => exact ⟨_, rfl⟩
    | 1, _ => exact ⟨_, rfl⟩
    | k + 2, h => exact absurd h (by change ¬ (k + 2 < 2); omega)
  · let args := [u32Of i, u32Of n]
    let base := entryMemoryWithCaller cm
    have hsame : same.evalFrom args base = some (.tuple [u32Of i, u32Of n]) := evPair rfl rfl
    have hsameObs : symObligationsHoldV2 args cm sameObs :=
      ⟨⟨_, rfl, ck32 hi⟩, ⟨_, rfl, ck32 hn⟩, ⟨_, rfl, ck32 hi⟩, ⟨_, rfl, ck32 hn⟩,
        ⟨_, hsame, ckPair hi hn⟩, trivial⟩
    have hc1 : (SymValV2.binOp .gt (.arg 1) (c32 32)).evalFrom args base
        = some (.bool (decide (n > 32))) := by rw [evB rfl rfl, gt32 hn (by decide)]
    have hc2 : (SymValV2.binOp .ge (.arg 0) (.arg 1)).evalFrom args base
        = some (.bool (decide (i ≥ n))) := by rw [evB rfl rfl, ge32 hi hn]
    refine hsplit (decide (n > 32)) ⟨⟨_, rfl, ck32 hn⟩, ⟨_, hc1, ckB _⟩, trivial⟩ hc1
      (fun h => ?_) (fun h => ?_)
    · have h1 : ¬ n > 32 := of_decide_eq_false h
      refine hsplit (decide (i ≥ n)) ⟨⟨_, rfl, ck32 hi⟩, ⟨_, rfl, ck32 hn⟩, ⟨_, hc2, ckB _⟩, trivial⟩
        hc2 (fun h => ?_) (fun h => ?_)
      · have h2 : ¬ i ≥ n := of_decide_eq_false h
        have d0 : (dbl 0).evalFrom args base = some (u32Of (2 * i)) := by
          rw [evB rfl rfl, mul32 (by decide) hi, Nat.mod_eq_of_lt (by omega)]
        have d1 : (dbl 1).evalFrom args base = some (u32Of (2 * n)) := by
          rw [evB rfl rfl, mul32 (by decide) hn, Nat.mod_eq_of_lt (by omega)]
        have ht : twice.evalFrom args base = some (.tuple [u32Of (2 * i), u32Of (2 * n)]) :=
          evPair d0 d1
        have k0 := ck32 (n := 2 * i) (by omega)
        have k1 := ck32 (n := 2 * n) (by omega)
        refine SymTreeHoldsV2.ret_entry ⟨⟨_, rfl, ck32 hi⟩, ⟨_, d0, k0⟩, ⟨_, rfl, ck32 hn⟩, ⟨_, d1, k1⟩,
          ⟨_, d0, k0⟩, ⟨_, d1, k1⟩, ⟨_, ht, ckPair (by omega) (by omega)⟩, trivial⟩ hCM ht rfl rfl ?_
        unfold halveJ halveM; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]
      · have h2 : i ≥ n := of_decide_eq_true h
        refine SymTreeHoldsV2.ret_entry hsameObs hCM hsame rfl rfl ?_
        unfold halveJ halveM; rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]
    · have h1 : n > 32 := of_decide_eq_true h
      refine SymTreeHoldsV2.ret_entry hsameObs hCM hsame rfl rfl ?_
      unfold halveJ halveM; rw [ite_eq_left h1, ite_eq_left h1]

theorem halve_math (i n : Nat) :
    halveJ i n * n = i * halveM i n ∧
      (i < n → n ≤ 32 → halveM i n = 2 * n ∧ halveM i n ≤ 64 ∧ halveJ i n < halveM i n) ∧
      (¬ (i < n ∧ n ≤ 32) → halveJ i n = i ∧ halveM i n = n) := by
  unfold halveJ halveM
  cases Nat.lt_or_ge 32 n with
  | inl h1 =>
    rw [ite_eq_left h1, ite_eq_left h1]
    exact ⟨rfl, fun _ h => absurd h (by omega), fun _ => ⟨rfl, rfl⟩⟩
  | inr h1 =>
    rw [ite_eq_right (Nat.not_lt.2 h1), ite_eq_right (Nat.not_lt.2 h1)]
    cases Nat.lt_or_ge i n with
    | inl h2 =>
      rw [ite_eq_right (Nat.not_le.2 h2), ite_eq_right (Nat.not_le.2 h2)]
      refine ⟨?_, fun _ _ => ⟨rfl, by omega, by omega⟩, fun h => absurd ⟨h2, h1⟩ h⟩
      rw [Nat.mul_comm 2 i, Nat.mul_assoc]
    | inr h2 =>
      rw [ite_eq_left h2, ite_eq_left h2]
      exact ⟨rfl, fun h _ => absurd h (by omega), fun _ => ⟨rfl, rfl⟩⟩

/-! ## `ring_slot` -/

abbrev eP : SymValV2 := .binOp .bitAnd (.arg 0) (cU 31)
abbrev eQ : SymValV2 := .binOp .add eP (cU 63)
abbrev eL : SymValV2 := .binOp .bitAnd (.arg 1) (cU 31)
abbrev eD : SymValV2 := .binOp .sub eQ eL
abbrev eR : SymValV2 := .binOp .bitAnd eD (cU 31)

abbrev slotTree : SymTreeV2 :=
  .ret uTy eR
    [ck (.arg 0) uTy, ck eP uTy, ck eQ uTy, ck (.arg 1) uTy, ck eL uTy, ck eD uTy, ck eR uTy] .entry

set_option maxRecDepth 100000 in
theorem slotExec : symExecTreeV2 Captured.body_2 SymCutConfigV2.empty 200
    (initSymFrameV2 2 Captured.body_2) [] = .ok slotTree := rfl

def slotR (p l : Nat) : Nat := (p % 32 + 63 - l % 32) % 32

set_option maxRecDepth 100000 in
theorem slot_exact (p l : Nat) (hp : p < 18446744073709551616) (hl : l < 18446744073709551616)
    (cm : CallerMemory) (hCM : validCallerMemory cm = true) :
    Exact 2 [usizeOf p, usizeOf l] cm (usizeOf (slotR p l)) := by
  refine exact_of_tree_total (p := Captured.program) (defId := 2) (body := Captured.body_2)
    rfl rfl ⟨hCM, ?_, rfl, rfl, rfl⟩ rfl ?_ slotExec ?_
  · change (checkValV2 (usizeOf p) uTy && (checkValV2 (usizeOf l) uTy && true)) = true
    rw [ckU hp, ckU hl]; rfl
  · intro j hj
    match j, hj with
    | 0, _ => exact ⟨_, rfl⟩
    | 1, _ => exact ⟨_, rfl⟩
    | k + 2, h => exact absurd h (by change ¬ (k + 2 < 2); omega)
  · let args := [usizeOf p, usizeOf l]
    let base := entryMemoryWithCaller cm
    have hP : eP.evalFrom args base = some (usizeOf (p % 32)) := by
      rw [evB rfl rfl, andU hp (by decide), land31]
    have hQ : eQ.evalFrom args base = some (usizeOf (p % 32 + 63)) := by
      rw [evB hP rfl, addU (by omega) (by decide), Nat.mod_eq_of_lt (by omega)]
    have hL : eL.evalFrom args base = some (usizeOf (l % 32)) := by
      rw [evB rfl rfl, andU hl (by decide), land31]
    have hD : eD.evalFrom args base = some (usizeOf (p % 32 + 63 - l % 32)) := by
      rw [evB hQ hL, subU (by omega) (by omega)]
      have e : p % 32 + 63 + (18446744073709551616 - l % 32)
          = p % 32 + 63 - l % 32 + 18446744073709551616 := by omega
      rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hR : eR.evalFrom args base = some (usizeOf (slotR p l)) := by
      rw [evB hD rfl, andU (by omega) (by decide), land31]; rfl
    exact SymTreeHoldsV2.ret_entry
      ⟨⟨_, rfl, ckU hp⟩, ⟨_, hP, ckU (by omega)⟩, ⟨_, hQ, ckU (by omega)⟩, ⟨_, rfl, ckU hl⟩,
        ⟨_, hL, ckU (by omega)⟩, ⟨_, hD, ckU (by omega)⟩,
        ⟨_, hR, ckU (by unfold slotR; omega)⟩, trivial⟩ hCM hR rfl rfl rfl

theorem slot_math (p l : Nat) : slotR p l < 32 ∧ (slotR p l + l + 1) % 32 = p % 32 := by
  unfold slotR; omega

/-! ## All three -/

theorem total_of {d : DefId} {args : List Val} {out : Val} {ok : CallerMemory → TerminalOut → Prop}
    (h : ∀ cm, validCallerMemory cm = true → Exact d args cm out)
    (hok : ∀ cm, ok cm (.returned ⟨out, cm⟩)) : Total Captured.program d args ok :=
  fun cm hCM => ⟨(h cm hCM).2.2.1, ⟨_, (h cm hCM).2.1⟩, (h cm hCM).2.2.2 _ (hok cm)⟩

theorem args1 {t : MirTy} {args : List Val} (h : checkArgsMatchV2 args [t] = true) :
    ∃ a, args = [a] ∧ checkValV2 a t = true := by
  match args, h with
  | [a], h =>
    change (checkValV2 a t && true) = true at h
    rw [Bool.and_true] at h
    exact ⟨a, rfl, h⟩
  | [], h => cases h
  | _ :: _ :: _, h =>
    change (_ && false) = true at h
    rw [Bool.and_false] at h; cases h

theorem args2 {t : MirTy} {args : List Val} (h : checkArgsMatchV2 args [t, t] = true) :
    ∃ a b, args = [a, b] ∧ checkValV2 a t = true ∧ checkValV2 b t = true := by
  match args, h with
  | [a, b], h =>
    change (checkValV2 a t && (checkValV2 b t && true)) = true at h
    simp only [Bool.and_eq_true, and_true] at h
    exact ⟨a, b, rfl, h.1, h.2⟩
  | [], h => cases h
  | [_], h =>
    change (_ && false) = true at h
    rw [Bool.and_false] at h; cases h
  | _ :: _ :: _ :: _, h =>
    change (_ && (_ && false)) = true at h
    rw [Bool.and_false, Bool.and_false] at h; cases h

public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro defId body hFound
    match defId, hFound with
    | 0, hFound =>
      have hEq : Captured.body_0 = body := Option.some.inj hFound
      subst hEq
      refine ⟨hFound, rfl, fun q hV _ => ?_⟩
      obtain ⟨args, cm⟩ := q
      obtain ⟨a, rfl, ha⟩ := args1 hV.2.1
      obtain ⟨w, hw, rfl⟩ := u32_inv ha
      exact (count_exact w hw cm hV.1).1
    | 1, hFound =>
      have hEq : Captured.body_1 = body := Option.some.inj hFound
      subst hEq
      refine ⟨hFound, rfl, fun q hV _ => ?_⟩
      obtain ⟨args, cm⟩ := q
      obtain ⟨a, b, rfl, ha, hb⟩ := args2 hV.2.1
      obtain ⟨i, hi, rfl⟩ := u32_inv ha
      obtain ⟨n, hn, rfl⟩ := u32_inv hb
      exact (halve_exact i n hi hn cm hV.1).1
    | 2, hFound =>
      have hEq : Captured.body_2 = body := Option.some.inj hFound
      subst hEq
      refine ⟨hFound, rfl, fun q hV _ => ?_⟩
      obtain ⟨args, cm⟩ := q
      obtain ⟨a, b, rfl, ha, hb⟩ := args2 hV.2.1
      obtain ⟨p, hp, rfl⟩ := usize_inv ha
      obtain ⟨l, hl, rfl⟩ := usize_inv hb
      exact (slot_exact p l hp hl cm hV.1).1
    | _ + 3, hFound => cases hFound
  · refine ⟨⟨rfl, fun w hw => ?_⟩, ⟨rfl, fun i n hi hn => ?_⟩, ⟨rfl, fun p l hp hl => ?_⟩⟩
    · exact total_of (count_exact w hw) fun cm => ⟨rfl, countR w, rfl, count_math w⟩
    · exact total_of (halve_exact i n hi hn) fun cm => ⟨rfl, halveJ i n, halveM i n, rfl, halve_math i n⟩
    · exact total_of (slot_exact p l hp hl) fun cm => ⟨rfl, slotR p l, rfl, slot_math p l⟩

end Proof
