module
prelude
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-! Contracts of the three integer helpers of the audio path, `src/verify_targets.rs`.
Each holds for EVERY input. -/

/-- A Rust `u32` runtime value holding the natural number `n`. -/
def u32Of (n : Nat) : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 n⟩

/-- A Rust `usize` runtime value holding the natural number `n`. -/
def usizeOf (n : Nat) : Val := .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩

/-- `step_count(whole)` yields `r` with
* `1 ≤ r` (a piece always gets a step, and the step length `span / r` is finite),
* `r ≤ 64` (bounded work),
* `whole < r` whenever `whole < 64` (no step exceeds the allowed angle below the cap), and
* `r ≤ whole + 1` (no more steps than that takes). -/
def countOk (whole : Nat) (cm : CallerMemory) : TerminalOut → Prop
  | .returned out =>
    out.callerMem = cm ∧
    ∃ r : Nat, out.ret = u32Of r ∧ 1 ≤ r ∧ r ≤ 64 ∧ (whole < 64 → whole < r) ∧ r ≤ whole + 1
  | .unwound _ => False
  | .aborted _ => False

/-- `halve(i, n)` yields `(j, m)` with
* `j · n = i · m`: step `j` of `m` starts at the same time as step `i` of `n`,
* for `i < n ≤ 32`: `m = 2n`, `m ≤ 64` and `j < m` (half as long, and a valid step), and
* otherwise `(j, m) = (i, n)`, which the caller reads as "cannot be halved". -/
def halveOk (i n : Nat) (cm : CallerMemory) : TerminalOut → Prop
  | .returned out =>
    out.callerMem = cm ∧
    ∃ j m : Nat,
      out.ret = .tuple [u32Of j, u32Of m] ∧
      j * n = i * m ∧
      (i < n → n ≤ 32 → m = 2 * n ∧ m ≤ 64 ∧ j < m) ∧
      (¬ (i < n ∧ n ≤ 32) → j = i ∧ m = n)
  | .unwound _ => False
  | .aborted _ => False

/-- `ring_slot(pos, lag)` yields `r` with
* `r < 32` (in bounds of the projector's ring), and
* `(r + lag + 1) mod 32 = pos mod 32`: with the next tick due at `pos`, slot `r` was written
  `lag + 1` ticks before it. -/
def slotOk (pos lag : Nat) (cm : CallerMemory) : TerminalOut → Prop
  | .returned out =>
    out.callerMem = cm ∧
    ∃ r : Nat, out.ret = usizeOf r ∧ r < 32 ∧ (r + lag + 1) % 32 = pos % 32
  | .unwound _ => False
  | .aborted _ => False

/-- Body `defId` of `p` terminates on `args` from any caller memory, returns, never faults, and
its outcome satisfies `ok`. -/
noncomputable def Total (p : Program) (defId : DefId) (args : List Val)
    (ok : CallerMemory → TerminalOut → Prop) : Prop :=
  ∀ cm : CallerMemory, validCallerMemory cm = true →
    ¬ DivergesV2 (entryProgForBody p defId) ⟨args, cm⟩ ∧
    (∃ out, BehaviorV2 (entryProgForBody p defId) ⟨args, cm⟩ out) ∧
    SatisfiesPostV2 (entryProgForBody p defId) ⟨args, cm⟩ (ok cm)

/-- The body `defId` exists and is the function named `name`. -/
noncomputable def Named (p : Program) (defId : DefId) (name : String) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies defId with
  | none => False
  | some body => body.identity = name

/-- All three contracts, for every input. -/
noncomputable def helpersPost (p : Program) : Prop :=
  (Named p 0 "rust-path-v1::step_count" ∧
    ∀ whole : Nat, whole < Nat.pow 2 32 → Total p 0 [u32Of whole] (countOk whole)) ∧
  (Named p 1 "rust-path-v1::halve" ∧
    ∀ i n : Nat, i < Nat.pow 2 32 → n < Nat.pow 2 32 →
      Total p 1 [u32Of i, u32Of n] (halveOk i n)) ∧
  (Named p 2 "rust-path-v1::ring_slot" ∧
    ∀ pos lag : Nat, pos < Nat.pow 2 64 → lag < Nat.pow 2 64 →
      Total p 2 [usizeOf pos, usizeOf lag] (slotOk pos lag))

/-- Safe `fn`s: no caller precondition. -/
def safetyPre (_identity : String) (_q : Query) : Prop := True

noncomputable def specs : SpecsV2 := ⟨safetyPre, helpersPost⟩

end Spec

end
