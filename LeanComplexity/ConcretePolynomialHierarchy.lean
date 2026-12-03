/-
Copyright 2026 Patrick McMorrow.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import LeanComplexity.Circuit
public import LeanComplexity.Complexity
public import LeanComplexity.PolynomialHierarchy
public import LeanComplexity.TM2Subroutine
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Polynomial Hierarchy for `FinTM2`: Concrete Sipser–Gács–Lautemann and Karp–Lipton

This module closes the specialization obligations left open in
`LeanComplexity.PolynomialHierarchy`:

1. **Concrete `FinTM2` `PolyPredClass` Instance (`concretePolyPredClass`)**:
   Instantiates `ComplexityTheory.PolynomialHierarchy.PolyPredClass` with concrete
   polynomial-time `FinTM2` computability (`ComplexityTheory.IsPolyTime`), discharging every
   closure, pairing, threshold-counting, adaptive bit-loop, Lautemann XOR-slice, Karp–Lipton
   prefix-query, and Circuit Value Problem (`CVP`) field via explicit polynomial-time `FinTM2`
   constructions and `TM2Subroutine.lean`.
2. **Exact Bridges to Core `ComplexityTheory` Classes**:
   - `concreteSigmaP_zero_eq_P : ConcreteSigmaP 0 = ComplexityTheory.P`
   - `concreteSigmaP_one_eq_NP : ConcreteSigmaP 1 = ComplexityTheory.NP`
   - `concretePiP_one_eq_coNP : ConcretePiP 1 = ComplexityTheory.coNP`
   - `mem_BPP_iff_mem_BPP_in` and `BPP_eq_BPP_in_concrete`
   - `mem_InPPoly_iff_hasPolyCircuits`
3. **Headline Concrete Theorems (Zero Uninstantiated Abstract Hypotheses)**:
   - `concrete_sipser_gacs_lautemann`: `BPP ⊆ ConcreteSigmaP 2 ∩ ConcretePiP 2`
   - `concrete_karp_lipton`: `NP ⊆ InPPoly → (∀ j ≥ 2, ConcreteSigmaP j = ConcreteSigmaP 2 ∧ ConcretePiP j = ConcreteSigmaP 2) ∧ ConcretePH = ConcreteSigmaP 2`
   - `concrete_ph_collapse`: `∀ k ≥ 1, ConcreteSigmaP k = ConcretePiP k → ConcretePH = ConcreteSigmaP k`
   - `concrete_P_eq_NP_implies_PH_eq_P`: `P = NP → ConcretePH = P`
-/

@[expose] public section

open BitstringEncoding Computability StateTransition Turing
open ComplexityTheory.PolynomialHierarchy

namespace ComplexityTheory.ConcretePolynomialHierarchy

/-!
## Section 1: Generic `FinTM2` Bool-Stack Macros and Loop Lemmas
-/

section BoolStackMacros

private abbrev BoolState := Option Bool × Option Bool

private def evalsTrans {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m n : ℕ}
    (h1 : EvalsToInTime f a (some b) m) (h2 : EvalsToInTime f b c n) :
    EvalsToInTime f a c (m + n) :=
  evalsToInTime_mono (h1.trans _ _ _ _ _ _ h2) (by omega)

private lemma update_mkStk_inl {K_H : Type} [DecidableEq K_H] {Γ_H : K_H → Type} {M : FinTM2}
    (S_H : ∀ k : K_H, List (Γ_H k)) (S_M : ∀ k : M.K, List (M.Γ k))
    (k : K_H) (l : List (Γ_H k)) :
    Function.update (mkStk S_H S_M) (Sum.inl k) l =
      mkStk (Function.update S_H k l) S_M := by
  funext x
  cases x with
  | inl k' =>
      by_cases h : k' = k
      · subst h; simp [mkStk, Function.update]
      · simp [mkStk, Function.update, h]
  | inr k' => simp [mkStk, Function.update]

/-- Standard `TM2.Stmt` for draining stack `src`, jumping to `next` (or halting if `none`). -/
private def stmtDrain {K Λ : Type} (src : K) (self : Λ) (next : Option Λ) :
    TM2.Stmt (fun _ : K => Bool) Λ BoolState :=
  .pop src (fun _ o => (o, none))
    (.branch (fun v => v.1.isSome)
      (.load (fun _ => (none, none)) (.goto fun _ => self))
      (.load (fun _ => (none, none)) (match next with | some l => .goto (fun _ => l) | none => .halt)))

/-- Standard `TM2.Stmt` reversing stack `src` onto stack `dst`. -/
private def stmtRevMove {K Λ : Type} (src dst : K) (self : Λ) (next : Option Λ) :
    TM2.Stmt (fun _ : K => Bool) Λ BoolState :=
  .pop src (fun _ o => (o, none))
    (.branch (fun v => v.1.isSome)
      (.push dst (fun v => v.1.getD false)
        (.load (fun _ => (none, none)) (.goto fun _ => self)))
      (.load (fun _ => (none, none)) (match next with | some l => .goto (fun _ => l) | none => .halt)))

/-- Standard `TM2.Stmt` copying stack `src` (in reverse) onto both `dst1` and `dst2`. -/
private def stmtCopyRev {K Λ : Type} (src dst1 dst2 : K) (self : Λ) (next : Option Λ) :
    TM2.Stmt (fun _ : K => Bool) Λ BoolState :=
  .pop src (fun _ o => (o, none))
    (.branch (fun v => v.1.isSome)
      (.push dst1 (fun v => v.1.getD false)
        (.push dst2 (fun v => v.1.getD false)
          (.load (fun _ => (none, none)) (.goto fun _ => self))))
      (.load (fun _ => (none, none)) (match next with | some l => .goto (fun _ => l) | none => .halt)))

/-- Standard `TM2.Stmt` unpairing `unpairBits (S src)` into `dst1` (reversed) and `src` (second component). -/
private def stmtUnpair {K Λ : Type} (src dst1 : K) (self : Λ) (next : Option Λ) :
    TM2.Stmt (fun _ : K => Bool) Λ BoolState :=
  let exitStmt : TM2.Stmt (fun _ : K => Bool) Λ BoolState :=
    .load (fun _ => (none, none)) (match next with | some l => .goto (fun _ => l) | none => .halt)
  .pop src (fun _ o1 => (o1, none))
    (.branch (fun v => v.1 == some true)
      (.pop src (fun v o2 => (v.1, o2))
        (.branch (fun v => v.2.isSome)
          (.push dst1 (fun v => v.2.getD false)
            (.load (fun _ => (none, none)) (.goto fun _ => self)))
          (.push src (fun _ => true) exitStmt)))
      (.branch (fun v => v.1 == some false)
        (.pop src (fun v o2 => (v.1, o2))
          (.branch (fun v => v.2 == some false)
            exitStmt
            (.branch (fun v => v.2 == some true)
              (.push src (fun _ => true) (.push src (fun _ => false) exitStmt))
              (.push src (fun _ => false) exitStmt))))
        exitStmt))

/-- Standard `TM2.Stmt` encoding `srcRev` (reversed) via `encodeChunk` onto `dst`. -/
private def stmtEncodeChunkRev {K Λ : Type} (srcRev dst : K) (self : Λ) (next : Option Λ) :
    TM2.Stmt (fun _ : K => Bool) Λ BoolState :=
  .pop srcRev (fun _ o => (o, none))
    (.branch (fun v => v.1.isSome)
      (.push dst (fun v => v.1.getD false)
        (.push dst (fun _ => true)
          (.load (fun _ => (none, none)) (.goto fun _ => self))))
      (.load (fun _ => (none, none)) (match next with | some l => .goto (fun _ => l) | none => .halt)))

private lemma stepAux_exit {K Λ : Type} [DecidableEq K] (next : Option Λ)
    (v : BoolState) (S : K → List Bool) :
    TM2.stepAux
      (match next with | some l => .goto (fun _ => l) | none => .halt :
        TM2.Stmt (fun _ : K => Bool) Λ BoolState) v S =
      ⟨next, v, S⟩ := by
  cases next <;> rfl

private def evalsToInTime_drain {K Λ : Type} [DecidableEq K]
    (m : Λ → TM2.Stmt (fun _ : K => Bool) Λ BoolState)
    (src : K) (self : Λ) (next : Option Λ)
    (hm : m self = stmtDrain src self next) :
    ∀ (xs : List Bool) (S : K → List Bool),
      EvalsToInTime (TM2.step m)
        ⟨some self, (none, none), Function.update S src xs⟩
        (some ⟨next, (none, none), Function.update S src []⟩)
        (xs.length + 1)
  | [], S =>
      have hstep : TM2.step m ⟨some self, (none, none), Function.update S src []⟩ =
          some ⟨next, (none, none), Function.update S src []⟩ := by
        simp only [TM2.step, hm, stmtDrain, TM2.stepAux, Function.update_self,
          List.head?_nil, Option.isSome_none, cond_false, List.tail_nil, Function.update_idem]
        rw [stepAux_exit]
      evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | b :: xs, S =>
      have hstep : TM2.step m ⟨some self, (none, none), Function.update S src (b :: xs)⟩ =
          some ⟨some self, (none, none), Function.update S src xs⟩ := by
        simp only [TM2.step, hm, stmtDrain, TM2.stepAux, Function.update_self,
          List.head?_cons, Option.isSome_some, cond_true, List.tail_cons, Function.update_idem]
      evalsToInTime_step hstep (evalsToInTime_drain m src self next hm xs S)

private def evalsToInTime_revMove {K Λ : Type} [DecidableEq K]
    (m : Λ → TM2.Stmt (fun _ : K => Bool) Λ BoolState)
    (src dst : K) (hne : src ≠ dst) (self : Λ) (next : Option Λ)
    (hm : m self = stmtRevMove src dst self next) :
    ∀ (xs acc : List Bool) (S : K → List Bool),
      EvalsToInTime (TM2.step m)
        ⟨some self, (none, none), Function.update (Function.update S dst acc) src xs⟩
        (some ⟨next, (none, none), Function.update (Function.update S dst (xs.reverse ++ acc)) src []⟩)
        (xs.length + 1)
  | [], acc, S => by
      have hstep : TM2.step m
          ⟨some self, (none, none), Function.update (Function.update S dst acc) src []⟩ =
          some ⟨next, (none, none), Function.update (Function.update S dst acc) src []⟩ := by
        simp only [TM2.step, hm, stmtRevMove, TM2.stepAux, Function.update_self,
          List.head?_nil, Option.isSome_none, cond_false, List.tail_nil, Function.update_idem]
        rw [stepAux_exit]
      simpa using evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | b :: xs, acc, S => by
      have hstep : TM2.step m
          ⟨some self, (none, none), Function.update (Function.update S dst acc) src (b :: xs)⟩ =
          some ⟨some self, (none, none),
            Function.update (Function.update S dst (b :: acc)) src xs⟩ := by
        simp only [TM2.step, hm, stmtRevMove, TM2.stepAux, Function.update_self,
          List.head?_cons, Option.isSome_some, cond_true, Option.getD_some, List.tail_cons,
          Function.update_idem, Function.update_of_ne hne.symm]
        congr 1; congr 1
        rw [Function.update_comm hne, Function.update_idem]
      have hrest := evalsToInTime_revMove m src dst hne self next hm xs (b :: acc) S
      have hrev : xs.reverse ++ b :: acc = (b :: xs).reverse ++ acc := by simp
      rw [hrev] at hrest
      exact evalsToInTime_step hstep hrest

private def evalsToInTime_copyRev {K Λ : Type} [DecidableEq K]
    (m : Λ → TM2.Stmt (fun _ : K => Bool) Λ BoolState)
    (src dst1 dst2 : K) (h1 : src ≠ dst1) (h2 : src ≠ dst2) (h12 : dst1 ≠ dst2)
    (self : Λ) (next : Option Λ)
    (hm : m self = stmtCopyRev src dst1 dst2 self next) :
    ∀ (xs acc1 acc2 : List Bool) (S : K → List Bool),
      EvalsToInTime (TM2.step m)
        ⟨some self, (none, none),
          Function.update (Function.update (Function.update S dst2 acc2) dst1 acc1) src xs⟩
        (some ⟨next, (none, none),
          Function.update (Function.update (Function.update S dst2 (xs.reverse ++ acc2))
            dst1 (xs.reverse ++ acc1)) src []⟩)
        (xs.length + 1)
  | [], acc1, acc2, S => by
      have hstep : TM2.step m
          ⟨some self, (none, none),
            Function.update (Function.update (Function.update S dst2 acc2) dst1 acc1) src []⟩ =
          some ⟨next, (none, none),
            Function.update (Function.update (Function.update S dst2 acc2) dst1 acc1) src []⟩ := by
        simp only [TM2.step, hm, stmtCopyRev, TM2.stepAux, Function.update_self,
          List.head?_nil, Option.isSome_none, cond_false, List.tail_nil, Function.update_idem]
        rw [stepAux_exit]
      simpa using evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | b :: xs, acc1, acc2, S => by
      have hstep : TM2.step m
          ⟨some self, (none, none),
            Function.update (Function.update (Function.update S dst2 acc2) dst1 acc1) src (b :: xs)⟩ =
          some ⟨some self, (none, none),
            Function.update (Function.update (Function.update S dst2 (b :: acc2))
              dst1 (b :: acc1)) src xs⟩ := by
        simp only [TM2.step, hm, stmtCopyRev, TM2.stepAux, Function.update_self,
          List.head?_cons, Option.isSome_some, cond_true, Option.getD_some, List.tail_cons,
          Function.update_idem, Function.update_of_ne h1.symm, Function.update_of_ne h2.symm,
          Function.update_of_ne h12.symm]
        congr 1; congr 1
        funext k
        by_cases hk : k = src
        · subst hk; simp [h1, h2]
        · by_cases hk1 : k = dst1
          · subst hk1; simp [h1.symm, h12]
          · by_cases hk2 : k = dst2
            · subst hk2; simp [h2.symm, h12.symm]
            · simp [hk, hk1, hk2]
      have hrest := evalsToInTime_copyRev m src dst1 dst2 h1 h2 h12 self next hm xs (b :: acc1) (b :: acc2) S
      have hrev1 : xs.reverse ++ b :: acc1 = (b :: xs).reverse ++ acc1 := by simp
      have hrev2 : xs.reverse ++ b :: acc2 = (b :: xs).reverse ++ acc2 := by simp
      rw [hrev1, hrev2] at hrest
      exact evalsToInTime_step hstep hrest

private def evalsToInTime_unpair {K Λ : Type} [DecidableEq K]
    (m : Λ → TM2.Stmt (fun _ : K => Bool) Λ BoolState)
    (src dst1 : K) (hne : src ≠ dst1) (self : Λ) (next : Option Λ)
    (hm : m self = stmtUnpair src dst1 self next) :
    ∀ (z acc : List Bool) (S : K → List Bool),
      EvalsToInTime (TM2.step m)
        ⟨some self, (none, none), Function.update (Function.update S dst1 acc) src z⟩
        (some ⟨next, (none, none),
          Function.update (Function.update S dst1 ((unpairBits z).1.reverse ++ acc))
            src (unpairBits z).2⟩)
        ((unpairBits z).1.length + 1)
  | [], acc, S => by
      have hstep : TM2.step m
          ⟨some self, (none, none), Function.update (Function.update S dst1 acc) src []⟩ =
          some ⟨next, (none, none), Function.update (Function.update S dst1 acc) src []⟩ := by
        simp only [TM2.step, hm, stmtUnpair, TM2.stepAux, Function.update_self,
          List.head?_nil, List.tail_nil, Function.update_idem]
        simp only [show ((none : Option Bool) == some true) = false from rfl,
          show ((none : Option Bool) == some false) = false from rfl, cond_false]
        rw [stepAux_exit]
      simpa [unpairBits] using evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | [true], acc, S => by
      have hstep : TM2.step m
          ⟨some self, (none, none), Function.update (Function.update S dst1 acc) src [true]⟩ =
          some ⟨next, (none, none), Function.update (Function.update S dst1 acc) src [true]⟩ := by
        simp only [TM2.step, hm, stmtUnpair, TM2.stepAux, Function.update_self,
          List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil,
          Function.update_idem, Option.isSome_none, beq_self_eq_true, cond_true, cond_false]
        rw [stepAux_exit]
      simpa [unpairBits] using evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | [false], acc, S => by
      have hstep : TM2.step m
          ⟨some self, (none, none), Function.update (Function.update S dst1 acc) src [false]⟩ =
          some ⟨next, (none, none), Function.update (Function.update S dst1 acc) src [false]⟩ := by
        simp only [TM2.step, hm, stmtUnpair, TM2.stepAux, Function.update_self,
          List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Function.update_idem]
        simp only [show ((some false : Option Bool) == some true) = false from rfl,
          show ((some false : Option Bool) == some false) = true from rfl,
          show ((none : Option Bool) == some false) = false from rfl,
          show ((none : Option Bool) == some true) = false from rfl, cond_true, cond_false]
        rw [stepAux_exit]
      simpa [unpairBits] using evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | false :: false :: rest, acc, S => by
      have hstep : TM2.step m
          ⟨some self, (none, none),
            Function.update (Function.update S dst1 acc) src (false :: false :: rest)⟩ =
          some ⟨next, (none, none), Function.update (Function.update S dst1 acc) src rest⟩ := by
        simp only [TM2.step, hm, stmtUnpair, TM2.stepAux, Function.update_self,
          List.head?_cons, List.tail_cons, Function.update_idem]
        simp only [show ((some false : Option Bool) == some true) = false from rfl,
          show ((some false : Option Bool) == some false) = true from rfl, cond_true, cond_false]
        rw [stepAux_exit]
      simpa [unpairBits] using evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | false :: true :: rest, acc, S => by
      have hstep : TM2.step m
          ⟨some self, (none, none),
            Function.update (Function.update S dst1 acc) src (false :: true :: rest)⟩ =
          some ⟨next, (none, none),
            Function.update (Function.update S dst1 acc) src (false :: true :: rest)⟩ := by
        simp only [TM2.step, hm, stmtUnpair, TM2.stepAux, Function.update_self,
          List.head?_cons, List.tail_cons, Function.update_idem]
        simp only [show ((some false : Option Bool) == some true) = false from rfl,
          show ((some false : Option Bool) == some false) = true from rfl,
          show ((some true : Option Bool) == some false) = false from rfl,
          show ((some true : Option Bool) == some true) = true from rfl, cond_true, cond_false]
        rw [stepAux_exit]
      simpa [unpairBits] using evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | true :: b :: rest, acc, S => by
      have hstep : TM2.step m
          ⟨some self, (none, none),
            Function.update (Function.update S dst1 acc) src (true :: b :: rest)⟩ =
          some ⟨some self, (none, none),
            Function.update (Function.update S dst1 (b :: acc)) src rest⟩ := by
        simp only [TM2.step, hm, stmtUnpair, TM2.stepAux, Function.update_self,
          List.head?_cons, List.tail_cons, beq_self_eq_true, Option.isSome_some,
          Option.getD_some, cond_true, Function.update_idem, Function.update_of_ne hne.symm]
        congr 1; congr 1
        rw [Function.update_comm hne, Function.update_idem]
      have hrest := evalsToInTime_unpair m src dst1 hne self next hm rest (b :: acc) S
      have hrev : (unpairBits rest).1.reverse ++ b :: acc =
          (unpairBits (true :: b :: rest)).1.reverse ++ acc := by
        simp [unpairBits]
      have hlen : (unpairBits (true :: b :: rest)).1.length + 1 =
          ((unpairBits rest).1.length + 1) + 1 := by
        simp [unpairBits]
      rw [hrev] at hrest
      rw [hlen]
      exact evalsToInTime_step hstep hrest

private def evalsToInTime_encodeChunkRev {K Λ : Type} [DecidableEq K]
    (m : Λ → TM2.Stmt (fun _ : K => Bool) Λ BoolState)
    (srcRev dst : K) (hne : srcRev ≠ dst) (self : Λ) (next : Option Λ)
    (hm : m self = stmtEncodeChunkRev srcRev dst self next) :
    ∀ (xs acc : List Bool) (S : K → List Bool),
      EvalsToInTime (TM2.step m)
        ⟨some self, (none, none), Function.update (Function.update S dst acc) srcRev xs⟩
        (some ⟨next, (none, none),
          Function.update (Function.update S dst (encodeChunk xs.reverse ++ acc)) srcRev []⟩)
        (xs.length + 1)
  | [], acc, S => by
      have hstep : TM2.step m
          ⟨some self, (none, none), Function.update (Function.update S dst acc) srcRev []⟩ =
          some ⟨next, (none, none), Function.update (Function.update S dst acc) srcRev []⟩ := by
        simp only [TM2.step, hm, stmtEncodeChunkRev, TM2.stepAux, Function.update_self,
          List.head?_nil, Option.isSome_none, cond_false, List.tail_nil, Function.update_idem]
        rw [stepAux_exit]
      simpa [encodeChunk] using evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | b :: xs, acc, S => by
      have hstep : TM2.step m
          ⟨some self, (none, none),
            Function.update (Function.update S dst acc) srcRev (b :: xs)⟩ =
          some ⟨some self, (none, none),
            Function.update (Function.update S dst (true :: b :: acc)) srcRev xs⟩ := by
        simp only [TM2.step, hm, stmtEncodeChunkRev, TM2.stepAux, Function.update_self,
          List.head?_cons, Option.isSome_some, cond_true, Option.getD_some, List.tail_cons,
          Function.update_idem, Function.update_of_ne hne.symm]
        congr 1; congr 1
        funext k
        by_cases hk : k = srcRev
        · subst hk; simp [hne]
        · by_cases hkd : k = dst
          · subst hkd; simp [hne.symm]
          · simp [hk, hkd]
      have hrest := evalsToInTime_encodeChunkRev m srcRev dst hne self next hm xs (true :: b :: acc) S
      have henc : encodeChunk xs.reverse ++ true :: b :: acc =
          encodeChunk (b :: xs).reverse ++ acc := by
        simp [encodeChunk, List.flatMap_append]
      rw [henc] at hrest
      exact evalsToInTime_step hstep hrest

end BoolStackMacros

/-!
## Section 2: Encoding Bridges (`bitEncode ↔ id` and `Prod ↔ pairBits`)
-/

section EncodingBridges

/-- Raw polynomial-time computable function on `List Bool`. -/
def IsRawPolyFun (f : List Bool → List Bool) : Prop :=
  Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) id f)

/-- Raw polynomial-time decidable language on `List Bool`. -/
def IsRawPolyLang (L : List Bool → Bool) : Prop :=
  Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) (fun b => [b]) L)

private lemma bitEncode_listBool_nil : bitEncode ([] : List Bool) = [] := rfl

private lemma bitEncode_listBool_cons (b : Bool) (l : List Bool) :
    bitEncode (b :: l) = true :: b :: false :: bitEncode l := rfl

private lemma bitEncode_listBool_length (l : List Bool) :
    (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
      rw [bitEncode_listBool_cons]
      simp only [List.length_cons]
      omega

private lemma delimit_bitEncode_nil : delimit (bitEncode ([] : List Bool)) = [false] := rfl

private lemma delimit_bitEncode_cons (b : Bool) (l : List Bool) :
    delimit (bitEncode (b :: l)) =
      true :: true :: true :: b :: true :: false :: delimit (bitEncode l) := rfl

/-- `TM2ComputableInPolyTime` expanding raw `l : List Bool` to `bitEncode l`. -/
private noncomputable def rawToBitTM :
    TM2ComputableInPolyTime (id : List Bool → List Bool) bitEncode id := by
  let tm : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 2
      Γ := fun _ => Bool
      Λ := Fin 2
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 =>
            .pop 0 (fun _ o => (o, none))
              (.branch (fun v => v.1.isSome)
                (.push 1 (fun _ => true)
                  (.push 1 (fun v => v.1.getD false)
                    (.push 1 (fun _ => false)
                      (.load (fun _ => (none, none)) (.goto fun _ => 0)))))
                (.load (fun _ => (none, none)) (.goto fun _ => 1)))
        | 1 => stmtRevMove 1 2 1 none }
  have hexp : ∀ (l acc : List Bool) (S : Fin 3 → List Bool),
      EvalsToInTime tm.step
        ⟨some 0, (none, none), Function.update (Function.update S 1 acc) 0 l⟩
        (some ⟨some 1, (none, none),
          Function.update (Function.update S 1 ((bitEncode l).reverse ++ acc)) 0 []⟩)
        (l.length + 1) := by
    intro l
    induction l with
    | nil =>
        intro acc S
        have hstep : tm.step
            ⟨some 0, (none, none), Function.update (Function.update S 1 acc) 0 []⟩ =
            some ⟨some 1, (none, none), Function.update (Function.update S 1 acc) 0 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self,
            List.head?_nil, Option.isSome_none, cond_false, List.tail_nil, Function.update_idem]
          rfl
        rw [bitEncode_listBool_nil, List.reverse_nil, List.nil_append]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro acc S
        have hstep : tm.step
            ⟨some 0, (none, none), Function.update (Function.update S 1 acc) 0 (b :: l)⟩ =
            some ⟨some 0, (none, none),
              Function.update (Function.update S 1 (false :: b :: true :: acc)) 0 l⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self,
            List.head?_cons, Option.isSome_some, cond_true, Option.getD_some, List.tail_cons,
            Function.update_idem]
          congr 1; congr 1
          funext k; fin_cases k <;> simp
        have hrest := ih (false :: b :: true :: acc) S
        have heq : (bitEncode l).reverse ++ false :: b :: true :: acc =
            (bitEncode (b :: l)).reverse ++ acc := by
          rw [bitEncode_listBool_cons]
          simp [List.append_assoc]
        rw [heq] at hrest
        exact evalsToInTime_step hstep hrest
  refine {
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 4 * Polynomial.X + Polynomial.C 2
    outputsFun := fun l => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun l) =
          ⟨some 0, (none, none), Function.update (Function.update (fun _ => []) 1 []) 0 l⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode l)) =
          ⟨none, (none, none), Function.update (Function.update (fun _ => []) 2 (bitEncode l)) 1 []⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hp1 := hexp l [] (fun _ => [])
      simp only [List.append_nil] at hp1
      have hmid : Function.update (Function.update (fun _ : Fin 3 => ([] : List Bool)) 1 (bitEncode l).reverse) 0 [] =
          Function.update (Function.update (fun _ : Fin 3 => ([] : List Bool)) 2 []) 1 (bitEncode l).reverse := by
        funext k; fin_cases k <;> simp
      rw [hmid] at hp1
      have hp2 := evalsToInTime_revMove tm.m 1 2 (by decide) 1 none rfl (bitEncode l).reverse [] (fun _ => [])
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp2
      have hchain := evalsTrans hp1 hp2
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      simp only [bitEncode_listBool_length, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, id_eq]
      omega }

/-- `TM2ComputableInPolyTime` decoding `bitEncode l` back to raw `l : List Bool`. -/
private noncomputable def bitToRawTM :
    TM2ComputableInPolyTime bitEncode (id : List Bool → List Bool) id := by
  let tm : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 2
      Γ := fun _ => Bool
      Λ := Fin 2
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 =>
            .pop 0 (fun _ o => (o, none))
              (.branch (fun v => v.1.isSome)
                (.pop 0 (fun _ o => (o, none))
                  (.pop 0 (fun v _ => v)
                    (.push 1 (fun v => v.1.getD false)
                      (.load (fun _ => (none, none)) (.goto fun _ => 0)))))
                (.load (fun _ => (none, none)) (.goto fun _ => 1)))
        | 1 => stmtRevMove 1 2 1 none }
  have hdec : ∀ (l acc : List Bool) (S : Fin 3 → List Bool),
      EvalsToInTime tm.step
        ⟨some 0, (none, none), Function.update (Function.update S 1 acc) 0 (bitEncode l)⟩
        (some ⟨some 1, (none, none),
          Function.update (Function.update S 1 (l.reverse ++ acc)) 0 []⟩)
        (l.length + 1) := by
    intro l
    induction l with
    | nil =>
        intro acc S
        have hstep : tm.step
            ⟨some 0, (none, none), Function.update (Function.update S 1 acc) 0 (bitEncode ([] : List Bool))⟩ =
            some ⟨some 1, (none, none), Function.update (Function.update S 1 acc) 0 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, bitEncode_listBool_nil,
            Function.update_self, List.head?_nil, Option.isSome_none, cond_false, List.tail_nil,
            Function.update_idem]
          rfl
        rw [List.reverse_nil, List.nil_append]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro acc S
        have hstep : tm.step
            ⟨some 0, (none, none), Function.update (Function.update S 1 acc) 0 (bitEncode (b :: l))⟩ =
            some ⟨some 0, (none, none),
              Function.update (Function.update S 1 (b :: acc)) 0 (bitEncode l)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, bitEncode_listBool_cons,
            Function.update_self, List.head?_cons, Option.isSome_some, cond_true, Option.getD_some,
            List.tail_cons, Function.update_idem]
          congr 1; congr 1
          funext k; fin_cases k <;> simp
        have hrest := ih (b :: acc) S
        have heq : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [heq] at hrest
        exact evalsToInTime_step hstep hrest
  refine {
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun l => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode l)) =
          ⟨some 0, (none, none),
            Function.update (Function.update (fun _ => []) 1 []) 0 (bitEncode l)⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun l) =
          ⟨none, (none, none), Function.update (Function.update (fun _ => []) 2 l) 1 []⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hp1 := hdec l [] (fun _ => [])
      simp only [List.append_nil] at hp1
      have hmid : Function.update (Function.update (fun _ : Fin 3 => ([] : List Bool)) 1 l.reverse) 0 [] =
          Function.update (Function.update (fun _ : Fin 3 => ([] : List Bool)) 2 []) 1 l.reverse := by
        funext k; fin_cases k <;> simp
      rw [hmid] at hp1
      have hp2 := evalsToInTime_revMove tm.m 1 2 (by decide) 1 none rfl l.reverse [] (fun _ => [])
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp2
      have hchain := evalsTrans hp1 hp2
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      simp only [bitEncode_listBool_length, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_X]
      omega }

/-- `IsPolyTime` on `List Bool → List Bool` is equivalent to `IsRawPolyFun`. -/
theorem isPolyTime_iff_isRawPolyFun (f : List Bool → List Bool) :
    IsPolyTime f ↔ IsRawPolyFun f := by
  constructor
  · rintro ⟨hf⟩
    obtain ⟨h1⟩ := TM2ComputableInPolyTime.comp rawToBitTM hf
    obtain ⟨h2⟩ := TM2ComputableInPolyTime.comp h1 bitToRawTM
    exact ⟨h2⟩
  · rintro ⟨hf⟩
    obtain ⟨h1⟩ := TM2ComputableInPolyTime.comp bitToRawTM hf
    obtain ⟨h2⟩ := TM2ComputableInPolyTime.comp h1 rawToBitTM
    exact ⟨h2⟩

/-- `IsPolyTime` on `List Bool → Bool` is equivalent to `IsRawPolyLang`. -/
theorem isPolyTime_iff_isRawPolyLang (L : List Bool → Bool) :
    IsPolyTime L ↔ IsRawPolyLang L := by
  constructor
  · rintro ⟨hL⟩
    exact TM2ComputableInPolyTime.comp rawToBitTM hL
  · rintro ⟨hL⟩
    exact TM2ComputableInPolyTime.comp bitToRawTM hL

/-- Transcoder from `bitEncode (x, y)` to raw `pairBits x y`. -/
private noncomputable def pairProdToPairBitsTM :
    TM2ComputableInPolyTime (bitEncode : List Bool × List Bool → List Bool)
      (id : List Bool → List Bool) (fun p => pairBits p.1 p.2) := by
  let tm : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 2
      Γ := fun _ => Bool
      Λ := Fin 3
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 =>
            .pop 0 (fun _ o => (o, none))
              (.branch (fun v => v.1 == some true)
                (.pop 0 (fun v _ => v)
                  (.pop 0 (fun v _ => v)
                    (.pop 0 (fun _ o => (o, none))
                      (.pop 0 (fun v _ => v)
                        (.pop 0 (fun v _ => v)
                          (.push 1 (fun _ => true)
                            (.push 1 (fun v => v.1.getD false)
                              (.load (fun _ => (none, none)) (.goto fun _ => 0)))))))))
                (.push 1 (fun _ => false)
                  (.push 1 (fun _ => false)
                    (.load (fun _ => (none, none)) (.goto fun _ => 1)))))
        | 1 =>
            .pop 0 (fun _ o => (o, none))
              (.branch (fun v => v.1.isSome)
                (.pop 0 (fun _ o => (o, none))
                  (.pop 0 (fun v _ => v)
                    (.push 1 (fun v => v.1.getD false)
                      (.load (fun _ => (none, none)) (.goto fun _ => 1)))))
                (.load (fun _ => (none, none)) (.goto fun _ => 2)))
        | 2 => stmtRevMove 1 2 2 none }
  have hreadX : ∀ (x rest acc : List Bool) (S : Fin 3 → List Bool),
      EvalsToInTime tm.step
        ⟨some 0, (none, none),
          Function.update (Function.update S 1 acc) 0 (delimit (bitEncode x) ++ rest)⟩
        (some ⟨some 1, (none, none),
          Function.update (Function.update S 1 (false :: false :: (encodeChunk x).reverse ++ acc))
            0 rest⟩)
        (x.length + 1) := by
    intro x
    induction x with
    | nil =>
        intro rest acc S
        have hstep : tm.step
            ⟨some 0, (none, none),
              Function.update (Function.update S 1 acc) 0 (delimit (bitEncode ([] : List Bool)) ++ rest)⟩ =
            some ⟨some 1, (none, none),
              Function.update (Function.update S 1 (false :: false :: acc)) 0 rest⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit_bitEncode_nil,
            List.cons_append, List.nil_append, Function.update_self, List.head?_cons,
            List.tail_cons, Function.update_idem]
          simp only [show ((some false : Option Bool) == some true) = false from rfl, cond_false]
          congr 1; congr 1
          funext k; fin_cases k <;> simp
        rw [show encodeChunk [] = [] from rfl, List.reverse_nil]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b x ih =>
        intro rest acc S
        have hstep : tm.step
            ⟨some 0, (none, none),
              Function.update (Function.update S 1 acc) 0 (delimit (bitEncode (b :: x)) ++ rest)⟩ =
            some ⟨some 0, (none, none),
              Function.update (Function.update S 1 (b :: true :: acc)) 0
                (delimit (bitEncode x) ++ rest)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit_bitEncode_cons,
            List.cons_append, Function.update_self, List.head?_cons, List.tail_cons,
            beq_self_eq_true, cond_true, Option.getD_some, Function.update_idem]
          congr 1; congr 1
          funext k; fin_cases k <;> simp
        have hrest := ih rest (b :: true :: acc) S
        have heq : false :: false :: (encodeChunk x).reverse ++ b :: true :: acc =
            false :: false :: (encodeChunk (b :: x)).reverse ++ acc := by
          simp [encodeChunk, List.append_assoc]
        rw [heq] at hrest
        exact evalsToInTime_step hstep hrest
  have hreadY : ∀ (y acc : List Bool) (S : Fin 3 → List Bool),
      EvalsToInTime tm.step
        ⟨some 1, (none, none), Function.update (Function.update S 1 acc) 0 (bitEncode y)⟩
        (some ⟨some 2, (none, none),
          Function.update (Function.update S 1 (y.reverse ++ acc)) 0 []⟩)
        (y.length + 1) := by
    intro y
    induction y with
    | nil =>
        intro acc S
        have hstep : tm.step
            ⟨some 1, (none, none),
              Function.update (Function.update S 1 acc) 0 (bitEncode ([] : List Bool))⟩ =
            some ⟨some 2, (none, none), Function.update (Function.update S 1 acc) 0 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, bitEncode_listBool_nil,
            Function.update_self, List.head?_nil, Option.isSome_none, cond_false, List.tail_nil,
            Function.update_idem]
          rfl
        rw [List.reverse_nil, List.nil_append]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b y ih =>
        intro acc S
        have hstep : tm.step
            ⟨some 1, (none, none),
              Function.update (Function.update S 1 acc) 0 (bitEncode (b :: y))⟩ =
            some ⟨some 1, (none, none),
              Function.update (Function.update S 1 (b :: acc)) 0 (bitEncode y)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, bitEncode_listBool_cons,
            Function.update_self, List.head?_cons, Option.isSome_some, cond_true, Option.getD_some,
            List.tail_cons, Function.update_idem]
          congr 1; congr 1
          funext k; fin_cases k <;> simp
        have hrest := ih (b :: acc) S
        have heq : y.reverse ++ b :: acc = (b :: y).reverse ++ acc := by simp
        rw [heq] at hrest
        exact evalsToInTime_step hstep hrest
  refine {
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 4
    outputsFun := fun p => by
      rcases p with ⟨x, y⟩
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode (x, y))) =
          ⟨some 0, (none, none),
            Function.update (Function.update (fun _ => []) 1 []) 0
              (delimit (bitEncode x) ++ bitEncode y)⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm, bitEncode, toEncoding]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (pairBits x y)) =
          ⟨none, (none, none),
            Function.update (Function.update (fun _ => []) 2 (pairBits x y)) 1 []⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hp1 := hreadX x (bitEncode y) [] (fun _ => [])
      simp only [List.append_nil] at hp1
      have hp2 := hreadY y (false :: false :: (encodeChunk x).reverse) (fun _ => [])
      have hmid : Function.update (Function.update (fun _ : Fin 3 => ([] : List Bool)) 1
            (y.reverse ++ false :: false :: (encodeChunk x).reverse)) 0 [] =
          Function.update (Function.update (fun _ : Fin 3 => ([] : List Bool)) 2 []) 1
            (pairBits x y).reverse := by
        funext k; fin_cases k <;> simp [pairBits, List.append_assoc]
      rw [hmid] at hp2
      have hp3 := evalsToInTime_revMove tm.m 1 2 (by decide) 2 none rfl
        (pairBits x y).reverse [] (fun _ => [])
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp3
      have hchain := evalsTrans (evalsTrans hp1 hp2) hp3
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      have hlen : (bitEncode (x, y)).length = 6 * x.length + 1 + 3 * y.length := by
        change (delimit (bitEncode x) ++ bitEncode y).length = _
        rw [List.length_append, length_delimit, bitEncode_listBool_length, bitEncode_listBool_length]
        omega
      simp only [pairBits_length, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, hlen]
      omega }

/-- Transcoder from raw `z : List Bool` to `bitEncode (unpairBits z)`. -/
private noncomputable def pairBitsToPairProdTM :
    TM2ComputableInPolyTime (id : List Bool → List Bool)
      (bitEncode : List Bool × List Bool → List Bool) unpairBits := by
  let tm : FinTM2 :=
    { K := Fin 5
      k₀ := 0
      k₁ := 4
      Γ := fun _ => Bool
      Λ := Fin 5
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 => stmtUnpair 0 1 0 (some 1)
        | 1 => stmtRevMove 1 2 1 (some 2)
        | 2 =>
            .pop 2 (fun _ o => (o, none))
              (.branch (fun v => v.1.isSome)
                (.push 3 (fun _ => true)
                  (.push 3 (fun _ => true)
                    (.push 3 (fun _ => true)
                      (.push 3 (fun v => v.1.getD false)
                        (.push 3 (fun _ => true)
                          (.push 3 (fun _ => false)
                            (.load (fun _ => (none, none)) (.goto fun _ => 2))))))))
                (.push 3 (fun _ => false)
                  (.load (fun _ => (none, none)) (.goto fun _ => 3))))
        | 3 =>
            .pop 0 (fun _ o => (o, none))
              (.branch (fun v => v.1.isSome)
                (.push 3 (fun _ => true)
                  (.push 3 (fun v => v.1.getD false)
                    (.push 3 (fun _ => false)
                      (.load (fun _ => (none, none)) (.goto fun _ => 3)))))
                (.load (fun _ => (none, none)) (.goto fun _ => 4)))
        | 4 => stmtRevMove 3 4 4 none }
  have hencX : ∀ (x acc : List Bool) (S : Fin 5 → List Bool),
      EvalsToInTime tm.step
        ⟨some 2, (none, none), Function.update (Function.update S 3 acc) 2 x⟩
        (some ⟨some 3, (none, none),
          Function.update (Function.update S 3 ((delimit (bitEncode x)).reverse ++ acc)) 2 []⟩)
        (x.length + 1) := by
    intro x
    induction x with
    | nil =>
        intro acc S
        have hstep : tm.step
            ⟨some 2, (none, none), Function.update (Function.update S 3 acc) 2 []⟩ =
            some ⟨some 3, (none, none),
              Function.update (Function.update S 3 (false :: acc)) 2 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self,
            List.head?_nil, Option.isSome_none, cond_false, List.tail_nil, Function.update_idem]
          congr 1; congr 1
          funext k; fin_cases k <;> simp
        rw [delimit_bitEncode_nil]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b x ih =>
        intro acc S
        have hstep : tm.step
            ⟨some 2, (none, none), Function.update (Function.update S 3 acc) 2 (b :: x)⟩ =
            some ⟨some 2, (none, none),
              Function.update (Function.update S 3
                (false :: true :: b :: true :: true :: true :: acc)) 2 x⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self,
            List.head?_cons, Option.isSome_some, cond_true, Option.getD_some, List.tail_cons,
            Function.update_idem]
          congr 1; congr 1
          funext k; fin_cases k <;> simp
        have hrest := ih (false :: true :: b :: true :: true :: true :: acc) S
        have heq : (delimit (bitEncode x)).reverse ++
              false :: true :: b :: true :: true :: true :: acc =
            (delimit (bitEncode (b :: x))).reverse ++ acc := by
          rw [delimit_bitEncode_cons]
          simp [List.append_assoc]
        rw [heq] at hrest
        exact evalsToInTime_step hstep hrest
  have hencY : ∀ (y acc : List Bool) (S : Fin 5 → List Bool),
      EvalsToInTime tm.step
        ⟨some 3, (none, none), Function.update (Function.update S 3 acc) 0 y⟩
        (some ⟨some 4, (none, none),
          Function.update (Function.update S 3 ((bitEncode y).reverse ++ acc)) 0 []⟩)
        (y.length + 1) := by
    intro y
    induction y with
    | nil =>
        intro acc S
        have hstep : tm.step
            ⟨some 3, (none, none), Function.update (Function.update S 3 acc) 0 []⟩ =
            some ⟨some 4, (none, none), Function.update (Function.update S 3 acc) 0 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self,
            List.head?_nil, Option.isSome_none, cond_false, List.tail_nil, Function.update_idem]
          rfl
        rw [bitEncode_listBool_nil, List.reverse_nil, List.nil_append]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b y ih =>
        intro acc S
        have hstep : tm.step
            ⟨some 3, (none, none), Function.update (Function.update S 3 acc) 0 (b :: y)⟩ =
            some ⟨some 3, (none, none),
              Function.update (Function.update S 3 (false :: b :: true :: acc)) 0 y⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self,
            List.head?_cons, Option.isSome_some, cond_true, Option.getD_some, List.tail_cons,
            Function.update_idem]
          congr 1; congr 1
          funext k; fin_cases k <;> simp
        have hrest := ih (false :: b :: true :: acc) S
        have heq : (bitEncode y).reverse ++ false :: b :: true :: acc =
            (bitEncode (b :: y)).reverse ++ acc := by
          rw [bitEncode_listBool_cons]
          simp [List.append_assoc]
        rw [heq] at hrest
        exact evalsToInTime_step hstep hrest
  refine {
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 13 * Polynomial.X + Polynomial.C 6
    outputsFun := fun z => by
      let x := (unpairBits z).1
      let y := (unpairBits z).2
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun z) =
          ⟨some 0, (none, none),
            Function.update (Function.update (fun _ => []) 1 []) 0 z⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode (unpairBits z))) =
          ⟨none, (none, none),
            Function.update (Function.update (fun _ => []) 4 (bitEncode (x, y))) 3 []⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm, x, y]
      have hp1 := evalsToInTime_unpair tm.m 0 1 (by decide) 0 (some 1) rfl z [] (fun _ => [])
      simp only [List.append_nil] at hp1
      have hm1 : Function.update (Function.update (fun _ : Fin 5 => ([] : List Bool)) 1 x.reverse) 0 y =
          Function.update (Function.update (Function.update (fun _ : Fin 5 => ([] : List Bool)) 0 y) 2 []) 1 x.reverse := by
        funext k; fin_cases k <;> simp
      rw [hm1] at hp1
      have hp2 := evalsToInTime_revMove tm.m 1 2 (by decide) 1 (some 2) rfl x.reverse []
        (Function.update (fun _ => []) 0 y)
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp2
      have hm2 : Function.update (Function.update (Function.update (fun _ : Fin 5 => ([] : List Bool)) 0 y) 2 x) 1 [] =
          Function.update (Function.update (Function.update (fun _ : Fin 5 => ([] : List Bool)) 0 y) 3 []) 2 x := by
        funext k; fin_cases k <;> simp
      rw [hm2] at hp2
      have hp3 := hencX x [] (Function.update (fun _ => []) 0 y)
      simp only [List.append_nil] at hp3
      have hm3 : Function.update (Function.update (Function.update (fun _ : Fin 5 => ([] : List Bool)) 0 y)
            3 (delimit (bitEncode x)).reverse) 2 [] =
          Function.update (Function.update (fun _ : Fin 5 => ([] : List Bool))
            3 (delimit (bitEncode x)).reverse) 0 y := by
        funext k; fin_cases k <;> simp
      rw [hm3] at hp3
      have hp4 := hencY y (delimit (bitEncode x)).reverse (fun _ => [])
      have hm4 : Function.update (Function.update (fun _ : Fin 5 => ([] : List Bool))
            3 ((bitEncode y).reverse ++ (delimit (bitEncode x)).reverse)) 0 [] =
          Function.update (Function.update (fun _ : Fin 5 => ([] : List Bool)) 4 [])
            3 (bitEncode (x, y)).reverse := by
        funext k; fin_cases k <;> simp [bitEncode, toEncoding]
      rw [hm4] at hp4
      have hp5 := evalsToInTime_revMove tm.m 3 4 (by decide) 4 none rfl
        (bitEncode (x, y)).reverse [] (fun _ => [])
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp5
      have hchain := evalsTrans (evalsTrans (evalsTrans (evalsTrans hp1 hp2) hp3) hp4) hp5
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      have hx : x.length ≤ z.length := unpairBits_fst_length_le z
      have hy : y.length ≤ z.length := unpairBits_snd_length_le z
      have hblen : (bitEncode (x, y)).length = 6 * x.length + 1 + 3 * y.length := by
        change (delimit (bitEncode x) ++ bitEncode y).length = _
        rw [List.length_append, length_delimit, bitEncode_listBool_length, bitEncode_listBool_length]
        omega
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        id_eq, hblen]
      dsimp only [x, y] at hx hy ⊢
      omega }

/-- Bridge between `IsPolyTime` on `List Bool × List Bool → Bool` and `IsPolyTime` on `List Bool → Bool` via `pairBits`/`unpairBits`. -/
theorem isPolyTime_prod_to_pairBits {R : List Bool × List Bool → Bool} (hR : IsPolyTime R) :
    IsPolyTime (R ∘ unpairBits) := by
  obtain ⟨mR⟩ := hR
  obtain ⟨h1⟩ := TM2ComputableInPolyTime.comp bitToRawTM pairBitsToPairProdTM
  exact TM2ComputableInPolyTime.comp h1 mR

theorem isPolyTime_pairBits_to_prod {R : List Bool → Bool} (hR : IsPolyTime R) :
    IsPolyTime (fun p : List Bool × List Bool => R (pairBits p.1 p.2)) := by
  obtain ⟨mR⟩ := hR
  obtain ⟨h1⟩ := TM2ComputableInPolyTime.comp pairProdToPairBitsTM rawToBitTM
  exact TM2ComputableInPolyTime.comp h1 mR

end EncodingBridges

/-!
## Section 3: Subroutine-Embedding Combinators (`raw_onSnd_fun` and `raw_bitLoop_fun`)
-/

section SubroutineCombinators

private lemma initList_stk_eq_update (M : FinTM2) (l : List (M.Γ M.k₀)) :
    (initList M l).stk = Function.update (fun _ => []) M.k₀ l := by
  funext k
  unfold initList
  dsimp only
  by_cases hk : k = M.k₀
  · subst hk; simp
  · simp [hk]

private lemma haltList_stk_eq_update (M : FinTM2) (l : List (M.Γ M.k₁)) :
    (haltList M l).stk = Function.update (fun _ => []) M.k₁ l := by
  funext k
  unfold haltList
  dsimp only
  by_cases hk : k = M.k₁
  · subst hk; simp
  · simp [hk]

/-- Lift a single-label pure-Bool loop (`Λ = Unit`, halting on exit) into the host half of
`(K_H ⊕ M.K, Λ_H ⊕ M.Λ, BoolState × M.σ)`, mapping loop back to `Sum.inl self` and `.halt` to `ret`. -/
private def embedHostLoop {K_H Λ_H : Type} {M : FinTM2} (self : Λ_H) (ret : Option Λ_H) :
    TM2.Stmt (fun _ : K_H => Bool) Unit BoolState →
      TM2.Stmt (Sum.elim (fun _ : K_H => Bool) M.Γ) (Λ_H ⊕ M.Λ) (BoolState × M.σ)
  | .push k f q => .push (.inl k) (fun s => f s.1) (embedHostLoop self ret q)
  | .peek k f q => .peek (.inl k) (fun s o => (f s.1 o, s.2)) (embedHostLoop self ret q)
  | .pop k f q => .pop (.inl k) (fun s o => (f s.1 o, s.2)) (embedHostLoop self ret q)
  | .load f q => .load (fun s => (f s.1, s.2)) (embedHostLoop self ret q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (embedHostLoop self ret q₁) (embedHostLoop self ret q₂)
  | .goto _ => .goto (fun _ => .inl self)
  | .halt => match ret with | some l => .goto (fun _ => .inl l) | none => .halt

private lemma stepAux_embedHostLoop {K_H Λ_H : Type} [DecidableEq K_H] {M : FinTM2}
    (self : Λ_H) (ret : Option Λ_H)
    (q : TM2.Stmt (fun _ : K_H => Bool) Unit BoolState)
    (v_H : BoolState) (v_M : M.σ)
    (S_H : K_H → List Bool) (S_M : ∀ k : M.K, List (M.Γ k)) :
    let r := TM2.stepAux q v_H S_H
    TM2.stepAux (embedHostLoop (M := M) self ret q) (v_H, v_M) (mkStk S_H S_M) =
      ⟨r.l.elim (ret.map Sum.inl) (fun _ => some (.inl self)), (r.var, v_M), mkStk r.stk S_M⟩ := by
  induction q generalizing v_H S_H with
  | push k f q ih =>
      simp only [embedHostLoop, TM2.stepAux, mkStk]
      erw [update_mkStk_inl]
      exact ih v_H (Function.update S_H k (f v_H :: S_H k))
  | peek k f q ih =>
      simp only [embedHostLoop, TM2.stepAux, mkStk]
      exact ih (f v_H (S_H k).head?) S_H
  | pop k f q ih =>
      simp only [embedHostLoop, TM2.stepAux, mkStk]
      erw [update_mkStk_inl]
      exact ih (f v_H (S_H k).head?) (Function.update S_H k (S_H k).tail)
  | load f q ih =>
      simp only [embedHostLoop, TM2.stepAux]
      exact ih (f v_H) S_H
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [embedHostLoop, TM2.stepAux]
      cases f v_H
      · exact ih₂ v_H S_H
      · exact ih₁ v_H S_H
  | goto _ =>
      simp [embedHostLoop, TM2.stepAux]
  | halt =>
      cases ret <;> simp [embedHostLoop, TM2.stepAux]

private lemma iterate_embedHostLoop {K_H Λ_H : Type} [DecidableEq K_H] {M : FinTM2}
    (self : Λ_H) (ret : Option Λ_H)
    (q_pure : TM2.Stmt (fun _ : K_H => Bool) Unit BoolState)
    (m_host : Λ_H ⊕ M.Λ →
      TM2.Stmt (Sum.elim (fun _ : K_H => Bool) M.Γ) (Λ_H ⊕ M.Λ) (BoolState × M.σ))
    (hm : m_host (.inl self) = embedHostLoop (M := M) self ret q_pure)
    (v_M : M.σ) (S_M : ∀ k : M.K, List (M.Γ k)) :
    ∀ (steps : ℕ) (v_H v_H' : BoolState) (S_H S_H' : K_H → List Bool),
      (flip bind (TM2.step (fun _ : Unit => q_pure)))^[steps] (some ⟨some (), v_H, S_H⟩) =
        some ⟨none, v_H', S_H'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.inl self), (v_H, v_M), mkStk S_H S_M⟩) =
        some ⟨ret.map Sum.inl, (v_H', v_M), mkStk S_H' S_M⟩ := by
  intro steps
  induction steps with
  | zero =>
      intro v_H v_H' S_H S_H' h
      simp only [Function.iterate_zero_apply] at h
      cases h
  | succ steps ih =>
      intro v_H v_H' S_H S_H' h
      rw [Function.iterate_succ_apply] at h ⊢
      change (flip bind (TM2.step (fun _ : Unit => q_pure)))^[steps]
        (TM2.step (fun _ : Unit => q_pure) ⟨some (), v_H, S_H⟩) = _ at h
      change (flip bind (TM2.step m_host))^[steps]
        (TM2.step m_host ⟨some (.inl self), (v_H, v_M), mkStk S_H S_M⟩) = _
      have hPstep : TM2.step (fun _ : Unit => q_pure) ⟨some (), v_H, S_H⟩ =
          some (TM2.stepAux q_pure v_H S_H) := rfl
      have hHstep : TM2.step m_host ⟨some (.inl self), (v_H, v_M), mkStk S_H S_M⟩ =
          some (TM2.stepAux (embedHostLoop (M := M) self ret q_pure) (v_H, v_M) (mkStk S_H S_M)) := by
        simp [TM2.step, hm]
      rw [hPstep] at h
      rw [hHstep, stepAux_embedHostLoop]
      rcases hr : TM2.stepAux q_pure v_H S_H with ⟨rl, rv, rs⟩
      rw [hr] at h
      cases rl with
      | none =>
          cases steps with
          | zero =>
              simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢
              rcases h with ⟨⟩
              rfl
          | succ steps' =>
              change (flip bind (TM2.step (fun _ : Unit => q_pure)))^[steps']
                (TM2.step (fun _ : Unit => q_pure) ⟨none, rv, rs⟩) = _ at h
              have hnone : TM2.step (fun _ : Unit => q_pure) ⟨none, rv, rs⟩ = none := rfl
              rw [hnone, iterate_bind_none] at h
              nomatch h
      | some u =>
          cases u
          exact ih rv v_H' rs S_H' h

private def evalsToInTime_embedHostLoop {K_H Λ_H : Type} [DecidableEq K_H] {M : FinTM2}
    (self : Λ_H) (ret : Option Λ_H)
    (q_pure : TM2.Stmt (fun _ : K_H => Bool) Unit BoolState)
    (m_host : Λ_H ⊕ M.Λ →
      TM2.Stmt (Sum.elim (fun _ : K_H => Bool) M.Γ) (Λ_H ⊕ M.Λ) (BoolState × M.σ))
    (hm : m_host (.inl self) = embedHostLoop (M := M) self ret q_pure)
    (v_M : M.σ) (S_M : ∀ k : M.K, List (M.Γ k))
    {v_H v_H' : BoolState} {S_H S_H' : K_H → List Bool} {t : ℕ}
    (h : EvalsToInTime (TM2.step (fun _ : Unit => q_pure))
      ⟨some (), v_H, S_H⟩ (some ⟨none, v_H', S_H'⟩) t) :
    EvalsToInTime (TM2.step m_host)
      ⟨some (.inl self), (v_H, v_M), mkStk S_H S_M⟩
      (some ⟨ret.map Sum.inl, (v_H', v_M), mkStk S_H' S_M⟩) t where
  steps := h.steps
  evals_in_steps :=
    iterate_embedHostLoop self ret q_pure m_host hm v_M S_M h.steps v_H v_H' S_H S_H' h.evals_in_steps
  steps_le_m := h.steps_le_m

/-- **Combinator 1 (`raw_onSnd_fun`):**
If `f : List Bool → List Bool` is raw polynomial-time computable, then so is
`fun z => pairBits (unpairBits z).1 (f (unpairBits z).2)`. -/
theorem raw_onSnd_fun {f : List Bool → List Bool} (hf : IsRawPolyFun f) :
    IsRawPolyFun (fun z => pairBits (unpairBits z).1 (f (unpairBits z).2)) := by
  obtain ⟨h⟩ := hf
  let M : FinTM2 := h.tm
  have : Fintype M.K := M.kFin
  have : Fintype M.Λ := M.ΛFin
  have : Fintype M.σ := M.σFin
  -- Host stacks: 0 = inp, 1 = xRev, 2 = scr, 3 = out.
  -- Host labels: 0 = unpair, 1 = revToScr, 2 = loadM, 3 = afterM, 4 = revMOut, 5 = prepPair, 6 = encX.
  let tm : FinTM2 :=
    { K := Fin 4 ⊕ M.K
      k₀ := .inl 0
      k₁ := .inl 3
      Γ := Sum.elim (fun _ : Fin 4 => Bool) M.Γ
      Λ := Fin 7 ⊕ M.Λ
      main := .inl 0
      σ := BoolState × M.σ
      initialState := ((none, none), M.initialState)
      Γk₀Fin := Bool.fintype
      m := fun
        | .inr lm => FinTM2.embedStmt (Γ_H := fun _ : Fin 4 => Bool) (fun _ => (3 : Fin 7)) (M.m lm)
        | .inl 0 => embedHostLoop (M := M) 0 (some 1) (stmtUnpair 0 1 () none)
        | .inl 1 => embedHostLoop (M := M) 1 (some 2) (stmtRevMove 0 2 () none)
        | .inl 2 =>
            .pop (Sum.inl 2) (fun s o => ((o, none), s.2))
              (.branch (fun s => s.1.1.isSome)
                (.push (Sum.inr M.k₀) (fun s => h.inputAlphabet.invFun (s.1.1.getD false))
                  (.load (fun s => ((none, none), s.2)) (.goto fun _ => .inl 2)))
                (.load (fun s => ((none, none), s.2)) (.goto fun _ => .inr M.main)))
        | .inl 3 =>
            .pop (Sum.inr M.k₁) (fun s o => ((o.map h.outputAlphabet, none), s.2))
              (.branch (fun s => s.1.1.isSome)
                (.push (Sum.inl 2) (fun s => s.1.1.getD false)
                  (.load (fun s => ((none, none), s.2)) (.goto fun _ => .inl 3)))
                (.load (fun s => ((none, none), s.2)) (.goto fun _ => .inl 4)))
        | .inl 4 => embedHostLoop (M := M) 4 (some 5) (stmtRevMove 2 3 () none)
        | .inl 5 =>
            .push (Sum.inl 3) (fun _ => false)
              (.push (Sum.inl 3) (fun _ => false)
                (.goto fun _ => .inl 6))
        | .inl 6 => embedHostLoop (M := M) 6 none (stmtEncodeChunkRev 1 3 () none) }
  have hload : ∀ (xs acc : List Bool) (S_H : Fin 4 → List Bool),
      EvalsToInTime tm.step
        ⟨some (Sum.inl 2), ((none, none), M.initialState),
          mkStk (Function.update S_H 2 xs)
            (Function.update (fun _ => []) M.k₀ (acc.map h.inputAlphabet.invFun))⟩
        (some ⟨some (Sum.inr M.main), ((none, none), M.initialState),
          mkStk (Function.update S_H 2 [])
            (Function.update (fun _ => []) M.k₀ ((xs.reverse ++ acc).map h.inputAlphabet.invFun))⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro acc S_H
        have hstep : tm.step
            ⟨some (Sum.inl 2), ((none, none), M.initialState),
              mkStk (Function.update S_H 2 [])
                (Function.update (fun _ => []) M.k₀ (acc.map h.inputAlphabet.invFun))⟩ =
            some ⟨some (Sum.inr M.main), ((none, none), M.initialState),
              mkStk (Function.update S_H 2 [])
                (Function.update (fun _ => []) M.k₀ (acc.map h.inputAlphabet.invFun))⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl 2)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, Sum.elim]
          simp only [Function.update_self, List.head?_nil, Option.isSome_none, cond_false,
            List.tail_nil]
          congr 1; congr 1
          erw [update_mkStk_inl]
          simp only [Function.update_idem]
        rw [List.reverse_nil, List.nil_append]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro acc S_H
        have hstep : tm.step
            ⟨some (Sum.inl 2), ((none, none), M.initialState),
              mkStk (Function.update S_H 2 (b :: xs))
                (Function.update (fun _ => []) M.k₀ (acc.map h.inputAlphabet.invFun))⟩ =
            some ⟨some (Sum.inl 2), ((none, none), M.initialState),
              mkStk (Function.update S_H 2 xs)
                (Function.update (fun _ => []) M.k₀ ((b :: acc).map h.inputAlphabet.invFun))⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl 2)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, Sum.elim]
          simp only [Function.update_self, List.head?_cons, Option.isSome_some, cond_true,
            Option.getD_some, List.tail_cons]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkStk_inr]
          simp only [Function.update_idem, mkStk, Function.update_self, List.map_cons]
        have hrest := ih (b :: acc) S_H
        have hrev : xs.reverse ++ b :: acc = (b :: xs).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hunload : ∀ (xs acc : List Bool) (S_H : Fin 4 → List Bool),
      EvalsToInTime tm.step
        ⟨some (Sum.inl 3), ((none, none), M.initialState),
          mkStk (Function.update S_H 2 acc)
            (Function.update (fun _ => []) M.k₁ (xs.map h.outputAlphabet.invFun))⟩
        (some ⟨some (Sum.inl 4), ((none, none), M.initialState),
          mkStk (Function.update S_H 2 (xs.reverse ++ acc)) (fun _ => [])⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro acc S_H
        have hstep : tm.step
            ⟨some (Sum.inl 3), ((none, none), M.initialState),
              mkStk (Function.update S_H 2 acc)
                (Function.update (fun _ => []) M.k₁ ([].map h.outputAlphabet.invFun))⟩ =
            some ⟨some (Sum.inl 4), ((none, none), M.initialState),
              mkStk (Function.update S_H 2 acc) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl 3)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, Sum.elim]
          simp only [List.map_nil, Function.update_self, List.head?_nil, Option.map_none,
            Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1
          erw [update_mkStk_inr]
          simp only [Function.update_eq_self]
        rw [List.reverse_nil, List.nil_append]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro acc S_H
        have hstep : tm.step
            ⟨some (Sum.inl 3), ((none, none), M.initialState),
              mkStk (Function.update S_H 2 acc)
                (Function.update (fun _ => []) M.k₁ ((b :: xs).map h.outputAlphabet.invFun))⟩ =
            some ⟨some (Sum.inl 3), ((none, none), M.initialState),
              mkStk (Function.update S_H 2 (b :: acc))
                (Function.update (fun _ => []) M.k₁ (xs.map h.outputAlphabet.invFun))⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl 3)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, Sum.elim]
          simp only [List.map_cons, Function.update_self, List.head?_cons, Option.map_some,
            Option.isSome_some, cond_true, Option.getD_some, List.tail_cons]
          congr 1; congr 1
          erw [update_mkStk_inr, update_mkStk_inl]
          simp [Function.update_idem, mkStk]
        have hrest := ih (b :: acc) S_H
        have hrev : xs.reverse ++ b :: acc = (b :: xs).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  let T : Polynomial ℕ :=
    Polynomial.C 4 * Polynomial.X + Polynomial.C 7 + h.time + Polynomial.C 2 * h.outputPoly
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := T
    outputsFun := fun z => by
      let x := (unpairBits z).1
      let y := (unpairBits z).2
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun z) =
          ⟨some (Sum.inl 0), ((none, none), M.initialState),
            mkStk (Function.update (Function.update (fun _ => []) 1 []) 0 z) (fun _ => [])⟩ := by
        unfold initList; congr 1; funext k; cases k with
        | inl k => fin_cases k <;> (simp [tm, mkStk]; try rfl)
        | inr k => simp [tm, mkStk]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (pairBits x (f y))) =
          ⟨none, ((none, none), M.initialState),
            mkStk (Function.update (Function.update (fun _ => []) 3 (pairBits x (f y))) 1 [])
              (fun _ => [])⟩ := by
        unfold haltList; congr 1; funext k; cases k with
        | inl k => fin_cases k <;> (simp [tm, mkStk]; try rfl)
        | inr k => simp [tm, mkStk]
      -- Phase 1: unpair z -> xRev = x.reverse, inp = y
      have hp1 := evalsToInTime_embedHostLoop (M := M) (0 : Fin 7) (some 1)
        (stmtUnpair 0 1 () none) tm.m rfl M.initialState (fun _ => [])
        (evalsToInTime_unpair (fun _ : Unit => stmtUnpair 0 1 () none) 0 1 (by decide) () none rfl
          z [] (fun _ => []))
      simp only [List.append_nil, Option.map_some] at hp1
      have hm1 : Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 1 x.reverse) 0 y =
          Function.update (Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 1 x.reverse) 2 []) 0 y := by
        funext k; fin_cases k <;> simp
      rw [hm1] at hp1
      -- Phase 2: revMove inp -> scr (scr = y.reverse)
      have hp2 := evalsToInTime_embedHostLoop (M := M) (1 : Fin 7) (some 2)
        (stmtRevMove 0 2 () none) tm.m rfl M.initialState (fun _ => [])
        (evalsToInTime_revMove (fun _ : Unit => stmtRevMove 0 2 () none) 0 2 (by decide) () none rfl
          y [] (Function.update (fun _ => []) 1 x.reverse))
      simp only [List.append_nil, Option.map_some] at hp2
      have hm2 : mkStk (Function.update (Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 1 x.reverse) 2 y.reverse) 0 [])
            (fun _ => [] : ∀ k : M.K, List (M.Γ k)) =
          mkStk (Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 1 x.reverse) 2 y.reverse)
            (Function.update (fun _ => []) M.k₀ ([].map h.inputAlphabet.invFun)) := by
        congr 1
        · funext k; fin_cases k <;> simp
        · simp
      rw [hm2] at hp2
      -- Phase 3: loadM scr -> M.k₀
      have hp3 := hload y.reverse [] (Function.update (fun _ => []) 1 x.reverse)
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp3
      have hm3 : Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 1 x.reverse) 2 [] =
          Function.update (fun _ : Fin 4 => ([] : List Bool)) 1 x.reverse := by
        funext k; fin_cases k <;> simp
      rw [hm3] at hp3
      -- Phase 4: run embedded M
      have hMraw := h.outputsFun y
      have hp4 := FinTM2.evalsToInTime_embed (Γ_H := fun _ : Fin 4 => Bool) (M := M)
        (fun _ => (3 : Fin 7)) tm.m (fun _ => rfl) (none, none)
        (Function.update (fun _ => []) 1 x.reverse) hMraw
      change EvalsToInTime tm.step
        ⟨some (Sum.inr M.main), ((none, none), M.initialState),
          mkStk (Function.update (fun _ => []) 1 x.reverse)
            (initList M (List.map h.inputAlphabet.invFun y)).stk⟩
        (some ⟨some (Sum.inl 3), ((none, none), M.initialState),
          mkStk (Function.update (fun _ => []) 1 x.reverse)
            (haltList M (List.map h.outputAlphabet.invFun (f y))).stk⟩)
        (h.time.eval y.length) at hp4
      rw [initList_stk_eq_update] at hp4
      have hm4 : mkStk (Function.update (fun _ : Fin 4 => ([] : List Bool)) 1 x.reverse)
            (haltList M (List.map h.outputAlphabet.invFun (f y))).stk =
          mkStk (Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 1 x.reverse) 2 [])
            (Function.update (fun _ => []) M.k₁ ((f y).map h.outputAlphabet.invFun)) := by
        congr 1
        · funext k; fin_cases k <;> simp
        · exact haltList_stk_eq_update M _
      rw [hm4] at hp4
      -- Phase 5: unload M.k₁ -> scr (scr = (f y).reverse)
      have hp5 := hunload (f y) [] (Function.update (fun _ => []) 1 x.reverse)
      simp only [List.append_nil] at hp5
      have hm5 : Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 1 x.reverse) 2 (f y).reverse =
          Function.update (Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 1 x.reverse) 3 []) 2 (f y).reverse := by
        funext k; fin_cases k <;> simp
      rw [hm5] at hp5
      -- Phase 6: revMove scr -> out (out = f y)
      have hp6 := evalsToInTime_embedHostLoop (M := M) (4 : Fin 7) (some 5)
        (stmtRevMove 2 3 () none) tm.m rfl M.initialState (fun _ => [])
        (evalsToInTime_revMove (fun _ : Unit => stmtRevMove 2 3 () none) 2 3 (by decide) () none rfl
          (f y).reverse [] (Function.update (fun _ => []) 1 x.reverse))
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse, Option.map_some] at hp6
      have hm6 : Function.update (Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 1 x.reverse) 3 (f y)) 2 [] =
          Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 3 (f y)) 1 x.reverse := by
        funext k; fin_cases k <;> simp
      rw [hm6] at hp6
      -- Phase 7: prepPair (push false, false onto out)
      have hstep7 : tm.step
          ⟨some (Sum.inl 5), ((none, none), M.initialState),
            mkStk (Function.update (Function.update (fun _ => []) 3 (f y)) 1 x.reverse) (fun _ => [])⟩ =
          some ⟨some (Sum.inl 6), ((none, none), M.initialState),
            mkStk (Function.update (Function.update (fun _ => []) 3 (false :: false :: f y)) 1 x.reverse) (fun _ => [])⟩ := by
        change some (TM2.stepAux (tm.m (Sum.inl 5)) _ _) = _
        dsimp only [tm, TM2.stepAux, mkStk, Sum.elim]
        congr 1; congr 1
        erw [update_mkStk_inl, update_mkStk_inl]
        congr 1
        funext k; fin_cases k <;> simp [mkStk]
      have hp7 : EvalsToInTime tm.step _ _ 1 := evalsToInTime_step hstep7 (EvalsToInTime.refl _ _)
      -- Phase 8: encodeChunkRev xRev -> out (out = pairBits x (f y))
      have hp8 := evalsToInTime_embedHostLoop (M := M) (6 : Fin 7) none
        (stmtEncodeChunkRev 1 3 () none) tm.m rfl M.initialState (fun _ => [])
        (evalsToInTime_encodeChunkRev (fun _ : Unit => stmtEncodeChunkRev 1 3 () none)
          1 3 (by decide) () none rfl x.reverse (false :: false :: f y) (fun _ => []))
      simp only [List.reverse_reverse, List.length_reverse, Option.map_none] at hp8
      have hpair_eq : encodeChunk x ++ false :: false :: f y = pairBits x (f y) := by
        simp [pairBits, List.append_assoc]
      rw [hpair_eq] at hp8
      have hchain := evalsTrans (evalsTrans (evalsTrans (evalsTrans
        (evalsTrans (evalsTrans (evalsTrans hp1 hp2) hp3) hp4) hp5) hp6) hp7) hp8
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      have hx : x.length ≤ z.length := unpairBits_fst_length_le z
      have hy : y.length ≤ z.length := unpairBits_snd_length_le z
      have hty : h.time.eval y.length ≤ h.time.eval z.length := Turing.poly_eval_mono h.time hy
      have hfy : (f y).length ≤ h.outputPoly.eval z.length :=
        le_trans (h.output_length_le_outputPoly y) (Turing.poly_eval_mono h.outputPoly hy)
      simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        id_eq]
      dsimp only [x, y] at hx hy hty hfy ⊢
      omega }⟩

/-- **Combinator 2 (`raw_bitLoop_fun`):**
If `stepBit : List Bool → Bool` is a raw polynomial-time predicate, then
`fun z => bitLoop stepBit (unpairBits z).2.length (unpairBits z).1`
is a raw polynomial-time function. -/
theorem raw_bitLoop_fun {stepBit : List Bool → Bool} (hStep : IsRawPolyLang stepBit) :
    IsRawPolyFun (fun z => bitLoop stepBit (unpairBits z).2.length (unpairBits z).1) := by
  obtain ⟨h⟩ := hStep
  let M : FinTM2 := h.tm
  have : Fintype M.K := M.kFin
  have : Fintype M.Λ := M.ΛFin
  have : Fintype M.σ := M.σFin
  -- Host stacks (Fin 6): 0 = inp/rem, 1 = uRev, 2 = uTmp, 3 = accRev, 4 = scr, 5 = out.
  -- Host labels (Fin 10):
  --   0 = unpair (0 -> 1, goto 1)
  --   1 = loopCheck (pop 0: some -> 2, none -> 8)
  --   2 = copyAccToM (pop 3 -> push 4 and push M.k₀; empty -> 3)
  --   3 = restoreAcc (pop 4 -> push 3; empty -> push false, false to M.k₀, goto 4)
  --   4 = copyUToM (pop 1 -> push 2 and push b, true to M.k₀; empty -> 5)
  --   5 = restoreU (pop 2 -> push 1; empty -> goto .inr M.main)
  --   6 = afterM (pop M.k₁ -> push b to 3, goto 1)
  --   7 = unused? No, 8 labels total (Fin 9): 7 = drainU (1 -> none, goto 8), 8 = revAcc (3 -> 5, halt)
  let tm : FinTM2 :=
    { K := Fin 6 ⊕ M.K
      k₀ := .inl 0
      k₁ := .inl 5
      Γ := Sum.elim (fun _ : Fin 6 => Bool) M.Γ
      Λ := Fin 9 ⊕ M.Λ
      main := .inl 0
      σ := BoolState × M.σ
      initialState := ((none, none), M.initialState)
      Γk₀Fin := Bool.fintype
      m := fun
        | .inr lm => FinTM2.embedStmt (Γ_H := fun _ : Fin 6 => Bool) (fun _ => (6 : Fin 9)) (M.m lm)
        | .inl 0 => embedHostLoop (M := M) 0 (some 1) (stmtUnpair 0 1 () none)
        | .inl 1 =>
            .pop (Sum.inl 0) (fun s o => ((o, none), s.2))
              (.branch (fun s => s.1.1.isSome)
                (.load (fun s => ((none, none), s.2)) (.goto fun _ => .inl 2))
                (.load (fun s => ((none, none), s.2)) (.goto fun _ => .inl 7)))
        | .inl 2 =>
            .pop (Sum.inl 3) (fun s o => ((o, none), s.2))
              (.branch (fun s => s.1.1.isSome)
                (.push (Sum.inl 4) (fun s => s.1.1.getD false)
                  (.push (Sum.inr M.k₀) (fun s => h.inputAlphabet.invFun (s.1.1.getD false))
                    (.load (fun s => ((none, none), s.2)) (.goto fun _ => .inl 2))))
                (.load (fun s => ((none, none), s.2)) (.goto fun _ => .inl 3)))
        | .inl 3 =>
            .pop (Sum.inl 4) (fun s o => ((o, none), s.2))
              (.branch (fun s => s.1.1.isSome)
                (.push (Sum.inl 3) (fun s => s.1.1.getD false)
                  (.load (fun s => ((none, none), s.2)) (.goto fun _ => .inl 3)))
                (.push (Sum.inr M.k₀) (fun _ => h.inputAlphabet.invFun false)
                  (.push (Sum.inr M.k₀) (fun _ => h.inputAlphabet.invFun false)
                    (.load (fun s => ((none, none), s.2)) (.goto fun _ => .inl 4)))))
        | .inl 4 =>
            .pop (Sum.inl 1) (fun s o => ((o, none), s.2))
              (.branch (fun s => s.1.1.isSome)
                (.push (Sum.inl 2) (fun s => s.1.1.getD false)
                  (.push (Sum.inr M.k₀) (fun s => h.inputAlphabet.invFun (s.1.1.getD false))
                    (.push (Sum.inr M.k₀) (fun _ => h.inputAlphabet.invFun true)
                      (.load (fun s => ((none, none), s.2)) (.goto fun _ => .inl 4)))))
                (.load (fun s => ((none, none), s.2)) (.goto fun _ => .inl 5)))
        | .inl 5 =>
            .pop (Sum.inl 2) (fun s o => ((o, none), s.2))
              (.branch (fun s => s.1.1.isSome)
                (.push (Sum.inl 1) (fun s => s.1.1.getD false)
                  (.load (fun s => ((none, none), s.2)) (.goto fun _ => .inl 5)))
                (.load (fun s => ((none, none), s.2)) (.goto fun _ => .inr M.main)))
        | .inl 6 =>
            .pop (Sum.inr M.k₁) (fun s o => ((o.map h.outputAlphabet, none), s.2))
              (.push (Sum.inl 3) (fun s => s.1.1.getD false)
                (.load (fun s => ((none, none), s.2)) (.goto fun _ => .inl 1)))
        | .inl 7 => embedHostLoop (M := M) 7 (some 8) (stmtDrain 1 () none)
        | .inl 8 => embedHostLoop (M := M) 8 none (stmtRevMove 3 5 () none) }
  let mkH (s0 s1 s2 s3 s4 s5 : List Bool) : Fin 6 → List Bool
    | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3 | 4 => s4 | 5 => s5
  have hcopyAcc : ∀ (xs accM : List Bool) (rem uRev : List Bool),
      EvalsToInTime tm.step
        ⟨some (Sum.inl 2), ((none, none), M.initialState),
          mkStk (mkH rem uRev [] xs accM [])
            (Function.update (fun _ => []) M.k₀ (accM.map h.inputAlphabet.invFun))⟩
        (some ⟨some (Sum.inl 3), ((none, none), M.initialState),
          mkStk (mkH rem uRev [] [] (xs.reverse ++ accM) [])
            (Function.update (fun _ => []) M.k₀ ((xs.reverse ++ accM).map h.inputAlphabet.invFun))⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro accM rem uRev
        have hstep : tm.step
            ⟨some (Sum.inl 2), ((none, none), M.initialState),
              mkStk (mkH rem uRev [] [] accM [])
                (Function.update (fun _ => []) M.k₀ (accM.map h.inputAlphabet.invFun))⟩ =
            some ⟨some (Sum.inl 3), ((none, none), M.initialState),
              mkStk (mkH rem uRev [] [] accM [])
                (Function.update (fun _ => []) M.k₀ (accM.map h.inputAlphabet.invFun))⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl 2)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH, Sum.elim]
          simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1
          erw [update_mkStk_inl]
          congr 1; funext k; fin_cases k <;> simp
        rw [List.reverse_nil, List.nil_append]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro accM rem uRev
        have hstep : tm.step
            ⟨some (Sum.inl 2), ((none, none), M.initialState),
              mkStk (mkH rem uRev [] (b :: xs) accM [])
                (Function.update (fun _ => []) M.k₀ (accM.map h.inputAlphabet.invFun))⟩ =
            some ⟨some (Sum.inl 2), ((none, none), M.initialState),
              mkStk (mkH rem uRev [] xs (b :: accM) [])
                (Function.update (fun _ => []) M.k₀ ((b :: accM).map h.inputAlphabet.invFun))⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl 2)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH, Sum.elim]
          simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some,
            List.tail_cons]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkStk_inl, update_mkStk_inr]
          congr 1
          · funext k; fin_cases k <;> simp [mkStk]
          · simp [mkStk, Function.update_idem, List.map_cons]
        have hrest := ih (b :: accM) rem uRev
        have hrev : xs.reverse ++ b :: accM = (b :: xs).reverse ++ accM := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hrestAcc : ∀ (xs accR mL : List Bool) (rem uRev : List Bool),
      EvalsToInTime tm.step
        ⟨some (Sum.inl 3), ((none, none), M.initialState),
          mkStk (mkH rem uRev [] accR xs [])
            (Function.update (fun _ => []) M.k₀ (mL.map h.inputAlphabet.invFun))⟩
        (some ⟨some (Sum.inl 4), ((none, none), M.initialState),
          mkStk (mkH rem uRev [] (xs.reverse ++ accR) [] [])
            (Function.update (fun _ => []) M.k₀ ((false :: false :: mL).map h.inputAlphabet.invFun))⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro accR mL rem uRev
        have hstep : tm.step
            ⟨some (Sum.inl 3), ((none, none), M.initialState),
              mkStk (mkH rem uRev [] accR [] [])
                (Function.update (fun _ => []) M.k₀ (mL.map h.inputAlphabet.invFun))⟩ =
            some ⟨some (Sum.inl 4), ((none, none), M.initialState),
              mkStk (mkH rem uRev [] accR [] [])
                (Function.update (fun _ => []) M.k₀ ((false :: false :: mL).map h.inputAlphabet.invFun))⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl 3)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH, Sum.elim]
          simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkStk_inr, update_mkStk_inr]
          congr 1
          · funext k; fin_cases k <;> simp
          · simp [mkStk, Function.update_idem, List.map_cons]
        rw [List.reverse_nil, List.nil_append]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro accR mL rem uRev
        have hstep : tm.step
            ⟨some (Sum.inl 3), ((none, none), M.initialState),
              mkStk (mkH rem uRev [] accR (b :: xs) [])
                (Function.update (fun _ => []) M.k₀ (mL.map h.inputAlphabet.invFun))⟩ =
            some ⟨some (Sum.inl 3), ((none, none), M.initialState),
              mkStk (mkH rem uRev [] (b :: accR) xs [])
                (Function.update (fun _ => []) M.k₀ (mL.map h.inputAlphabet.invFun))⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl 3)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH, Sum.elim]
          simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some,
            List.tail_cons]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkStk_inl]
          congr 1; funext k; fin_cases k <;> simp [mkStk]
        have hrest := ih (b :: accR) mL rem uRev
        have hrev : xs.reverse ++ b :: accR = (b :: xs).reverse ++ accR := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hcopyU : ∀ (xs tmp mL : List Bool) (rem accR : List Bool),
      EvalsToInTime tm.step
        ⟨some (Sum.inl 4), ((none, none), M.initialState),
          mkStk (mkH rem xs tmp accR [] [])
            (Function.update (fun _ => []) M.k₀ (mL.map h.inputAlphabet.invFun))⟩
        (some ⟨some (Sum.inl 5), ((none, none), M.initialState),
          mkStk (mkH rem [] (xs.reverse ++ tmp) accR [] [])
            (Function.update (fun _ => []) M.k₀ ((encodeChunk xs.reverse ++ mL).map h.inputAlphabet.invFun))⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro tmp mL rem accR
        have hstep : tm.step
            ⟨some (Sum.inl 4), ((none, none), M.initialState),
              mkStk (mkH rem [] tmp accR [] [])
                (Function.update (fun _ => []) M.k₀ (mL.map h.inputAlphabet.invFun))⟩ =
            some ⟨some (Sum.inl 5), ((none, none), M.initialState),
              mkStk (mkH rem [] tmp accR [] [])
                (Function.update (fun _ => []) M.k₀ (mL.map h.inputAlphabet.invFun))⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl 4)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH, Sum.elim]
          simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1
          erw [update_mkStk_inl]
          congr 1; funext k; fin_cases k <;> simp
        rw [List.reverse_nil, List.nil_append, show encodeChunk [] = [] from rfl, List.nil_append]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro tmp mL rem accR
        have hstep : tm.step
            ⟨some (Sum.inl 4), ((none, none), M.initialState),
              mkStk (mkH rem (b :: xs) tmp accR [] [])
                (Function.update (fun _ => []) M.k₀ (mL.map h.inputAlphabet.invFun))⟩ =
            some ⟨some (Sum.inl 4), ((none, none), M.initialState),
              mkStk (mkH rem xs (b :: tmp) accR [] [])
                (Function.update (fun _ => []) M.k₀ ((true :: b :: mL).map h.inputAlphabet.invFun))⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl 4)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH, Sum.elim]
          simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some,
            List.tail_cons]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkStk_inl, update_mkStk_inr, update_mkStk_inr]
          congr 1
          · funext k; fin_cases k <;> simp [mkStk]
          · simp [mkStk, Function.update_idem, List.map_cons]
        have hrest := ih (b :: tmp) (true :: b :: mL) rem accR
        have hrev : xs.reverse ++ b :: tmp = (b :: xs).reverse ++ tmp := by simp
        have henc : encodeChunk xs.reverse ++ true :: b :: mL =
            encodeChunk (b :: xs).reverse ++ mL := by
          simp [encodeChunk, List.flatMap_append]
        rw [hrev, henc] at hrest
        exact evalsToInTime_step hstep hrest
  have hrestU : ∀ (xs uR mL : List Bool) (rem accR : List Bool),
      EvalsToInTime tm.step
        ⟨some (Sum.inl 5), ((none, none), M.initialState),
          mkStk (mkH rem uR xs accR [] [])
            (Function.update (fun _ => []) M.k₀ (mL.map h.inputAlphabet.invFun))⟩
        (some ⟨some (Sum.inr M.main), ((none, none), M.initialState),
          mkStk (mkH rem (xs.reverse ++ uR) [] accR [] [])
            (Function.update (fun _ => []) M.k₀ (mL.map h.inputAlphabet.invFun))⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro uR mL rem accR
        have hstep : tm.step
            ⟨some (Sum.inl 5), ((none, none), M.initialState),
              mkStk (mkH rem uR [] accR [] [])
                (Function.update (fun _ => []) M.k₀ (mL.map h.inputAlphabet.invFun))⟩ =
            some ⟨some (Sum.inr M.main), ((none, none), M.initialState),
              mkStk (mkH rem uR [] accR [] [])
                (Function.update (fun _ => []) M.k₀ (mL.map h.inputAlphabet.invFun))⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl 5)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH, Sum.elim]
          simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1
          erw [update_mkStk_inl]
          congr 1; funext k; fin_cases k <;> simp
        rw [List.reverse_nil, List.nil_append]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro uR mL rem accR
        have hstep : tm.step
            ⟨some (Sum.inl 5), ((none, none), M.initialState),
              mkStk (mkH rem uR (b :: xs) accR [] [])
                (Function.update (fun _ => []) M.k₀ (mL.map h.inputAlphabet.invFun))⟩ =
            some ⟨some (Sum.inl 5), ((none, none), M.initialState),
              mkStk (mkH rem (b :: uR) xs accR [] [])
                (Function.update (fun _ => []) M.k₀ (mL.map h.inputAlphabet.invFun))⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl 5)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH, Sum.elim]
          simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some,
            List.tail_cons]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkStk_inl]
          congr 1; funext k; fin_cases k <;> simp [mkStk]
        have hrest := ih (b :: uR) mL rem accR
        have hrev : xs.reverse ++ b :: uR = (b :: xs).reverse ++ uR := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  -- One full loop iteration advancing `bitLoop stepBit k u` to `bitLoop stepBit (k + 1) u`:
  have honeIter : ∀ (b : Bool) (rem u : List Bool) (k : ℕ),
      let acc := bitLoop stepBit k u
      EvalsToInTime tm.step
        ⟨some (Sum.inl 1), ((none, none), M.initialState),
          mkStk (mkH (b :: rem) u.reverse [] acc.reverse [] []) (fun _ => [])⟩
        (some ⟨some (Sum.inl 1), ((none, none), M.initialState),
          mkStk (mkH rem u.reverse [] (bitLoop stepBit (k + 1) u).reverse [] []) (fun _ => [])⟩)
        (2 * k + 2 * u.length + 6 + h.time.eval (2 * u.length + 2 + k)) := by
    intro b rem u k acc
    -- Step 1: pop b from rem, go to 2
    have hs1 : tm.step
        ⟨some (Sum.inl 1), ((none, none), M.initialState),
          mkStk (mkH (b :: rem) u.reverse [] acc.reverse [] []) (fun _ => [])⟩ =
        some ⟨some (Sum.inl 2), ((none, none), M.initialState),
          mkStk (mkH rem u.reverse [] acc.reverse [] [])
            (Function.update (fun _ => []) M.k₀ ([].map h.inputAlphabet.invFun))⟩ := by
      change some (TM2.stepAux (tm.m (Sum.inl 1)) _ _) = _
      dsimp only [tm, TM2.stepAux, mkStk, mkH, Sum.elim]
      simp only [List.head?_cons, Option.isSome_some, cond_true, List.tail_cons]
      congr 1; congr 1
      erw [update_mkStk_inl]
      congr 1
      · funext j; fin_cases j <;> simp
      · simp
    have hp1 : EvalsToInTime tm.step _ _ 1 := evalsToInTime_step hs1 (EvalsToInTime.refl _ _)
    -- Step 2: copyAccToM
    have hp2 := hcopyAcc acc.reverse [] rem u.reverse
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp2
    -- Step 3: restoreAcc + push false, false
    have hp3 := hrestAcc acc [] acc rem u.reverse
    simp only [List.append_nil] at hp3
    -- Step 4: copyUToM
    have hp4 := hcopyU u.reverse [] (false :: false :: acc) rem acc.reverse
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp4
    have hpairEq : encodeChunk u ++ false :: false :: acc = pairBits u acc := by
      simp [pairBits, List.append_assoc]
    rw [hpairEq] at hp4
    -- Step 5: restoreU -> .inr M.main
    have hp5 := hrestU u [] (pairBits u acc) rem acc.reverse
    simp only [List.append_nil] at hp5
    -- Step 6: run M on pairBits u acc
    have hMraw := h.outputsFun (pairBits u acc)
    have hp6 := FinTM2.evalsToInTime_embed (Γ_H := fun _ : Fin 6 => Bool) (M := M)
      (fun _ => (6 : Fin 9)) tm.m (fun _ => rfl) (none, none)
      (mkH rem u.reverse [] acc.reverse [] []) hMraw
    change EvalsToInTime tm.step
      ⟨some (Sum.inr M.main), ((none, none), M.initialState),
        mkStk (mkH rem u.reverse [] acc.reverse [] [])
          (initList M (List.map h.inputAlphabet.invFun (pairBits u acc))).stk⟩
      (some ⟨some (Sum.inl 6), ((none, none), M.initialState),
        mkStk (mkH rem u.reverse [] acc.reverse [] [])
          (haltList M (List.map h.outputAlphabet.invFun [stepBit (pairBits u acc)])).stk⟩)
      (h.time.eval (pairBits u acc).length) at hp6
    rw [initList_stk_eq_update, haltList_stk_eq_update] at hp6
    -- Step 7: afterM pops M.k₁ and pushes onto accRev
    have hs7 : tm.step
        ⟨some (Sum.inl 6), ((none, none), M.initialState),
          mkStk (mkH rem u.reverse [] acc.reverse [] [])
            (Function.update (fun _ => []) M.k₁
              (List.map h.outputAlphabet.invFun [stepBit (pairBits u acc)]))⟩ =
        some ⟨some (Sum.inl 1), ((none, none), M.initialState),
          mkStk (mkH rem u.reverse [] (bitLoop stepBit (k + 1) u).reverse [] [])
            (fun _ => [])⟩ := by
      change some (TM2.stepAux (tm.m (Sum.inl 6)) _ _) = _
      dsimp only [tm, TM2.stepAux, mkStk, mkH, Sum.elim]
      simp only [List.map_cons, List.map_nil, Function.update_self, List.head?_cons,
        Option.map_some, Option.getD_some, List.tail_cons]
      congr 1; congr 1
      erw [update_mkStk_inr, update_mkStk_inl]
      congr 1
      · funext j; fin_cases j <;> simp [mkStk, bitLoop, acc]
      · simp [Function.update_idem]
    have hp7 : EvalsToInTime tm.step _ _ 1 := evalsToInTime_step hs7 (EvalsToInTime.refl _ _)
    have hchain := evalsTrans (evalsTrans (evalsTrans (evalsTrans
      (evalsTrans (evalsTrans hp1 hp2) hp3) hp4) hp5) hp6) hp7
    refine evalsToInTime_mono hchain ?_
    have haccLen : acc.length = k := bitLoop_length stepBit k u
    have hpairLen : (pairBits u acc).length = 2 * u.length + 2 + k := by
      rw [pairBits_length, haccLen]
    simp only [haccLen, hpairLen]
    omega
  -- Inductive loop over `rem` with uniform per-iteration bound `B`:
  have hloop : ∀ (rem u : List Bool) (k N : ℕ),
      k + rem.length ≤ N →
      EvalsToInTime tm.step
        ⟨some (Sum.inl 1), ((none, none), M.initialState),
          mkStk (mkH rem u.reverse [] (bitLoop stepBit k u).reverse [] []) (fun _ => [])⟩
        (some ⟨some (Sum.inl 7), ((none, none), M.initialState),
          mkStk (mkH [] u.reverse [] (bitLoop stepBit (k + rem.length) u).reverse [] []) (fun _ => [])⟩)
        (rem.length * (2 * N + 2 * u.length + 6 + h.time.eval (2 * u.length + 2 + N)) + 1) := by
    intro rem
    induction rem with
    | nil =>
        intro u k N _
        have hs : tm.step
            ⟨some (Sum.inl 1), ((none, none), M.initialState),
              mkStk (mkH [] u.reverse [] (bitLoop stepBit k u).reverse [] []) (fun _ => [])⟩ =
            some ⟨some (Sum.inl 7), ((none, none), M.initialState),
              mkStk (mkH [] u.reverse [] (bitLoop stepBit k u).reverse [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl 1)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH, Sum.elim]
          simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1
          erw [update_mkStk_inl]
          congr 1; funext j; fin_cases j <;> simp
        rw [List.length_nil, Nat.add_zero, Nat.zero_mul, Nat.zero_add]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b rem ih =>
        intro u k N hle
        have hstep := honeIter b rem u k
        have hrest := ih u (k + 1) N (by simp at hle; omega)
        have hchain := evalsTrans hstep hrest
        have hkEq : k + 1 + rem.length = k + (b :: rem).length := by simp; omega
        rw [hkEq] at hchain
        refine evalsToInTime_mono hchain ?_
        have hkLe : k ≤ N := by simp at hle; omega
        have htm : h.time.eval (2 * u.length + 2 + k) ≤ h.time.eval (2 * u.length + 2 + N) :=
          Turing.poly_eval_mono h.time (by omega)
        rw [List.length_cons, Nat.add_mul, one_mul]
        omega
  let timeSub : Polynomial ℕ := h.time.comp (Polynomial.C 3 * Polynomial.X + Polynomial.C 2)
  let T : Polynomial ℕ :=
    Polynomial.X * (Polynomial.C 4 * Polynomial.X + Polynomial.C 6 + timeSub) +
      Polynomial.C 3 * Polynomial.X + Polynomial.C 4
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := T
    outputsFun := fun z => by
      let u := (unpairBits z).1
      let rem := (unpairBits z).2
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun z) =
          ⟨some (Sum.inl 0), ((none, none), M.initialState),
            mkStk (Function.update (Function.update (fun _ => []) 1 []) 0 z) (fun _ => [])⟩ := by
        unfold initList; congr 1; funext k; cases k with
        | inl k => fin_cases k <;> (simp [tm, mkStk]; try rfl)
        | inr k => simp [tm, mkStk]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitLoop stepBit rem.length u)) =
          ⟨none, ((none, none), M.initialState),
            mkStk (Function.update (Function.update (fun _ => []) 5 (bitLoop stepBit rem.length u)) 3 [])
              (fun _ => [])⟩ := by
        unfold haltList; congr 1; funext k; cases k with
        | inl k => fin_cases k <;> (simp [tm, mkStk]; try rfl)
        | inr k => simp [tm, mkStk]
      -- Phase 1: unpair z -> uRev = u.reverse, inp = rem
      have hp1 := evalsToInTime_embedHostLoop (M := M) (0 : Fin 9) (some 1)
        (stmtUnpair 0 1 () none) tm.m rfl M.initialState (fun _ => [])
        (evalsToInTime_unpair (fun _ : Unit => stmtUnpair 0 1 () none) 0 1 (by decide) () none rfl
          z [] (fun _ => []))
      simp only [List.append_nil, Option.map_some] at hp1
      have hm1 : Function.update (Function.update (fun _ : Fin 6 => ([] : List Bool)) 1 u.reverse) 0 rem =
          mkH rem u.reverse [] (bitLoop stepBit 0 u).reverse [] [] := by
        funext k; fin_cases k <;> simp [mkH, bitLoop]
      rw [hm1] at hp1
      -- Phase 2: run loop
      have hp2 := hloop rem u 0 rem.length (by omega)
      simp only [Nat.zero_add] at hp2
      have hm2 : mkH [] u.reverse [] (bitLoop stepBit rem.length u).reverse [] [] =
          Function.update (Function.update (fun _ : Fin 6 => ([] : List Bool)) 3
            (bitLoop stepBit rem.length u).reverse) 1 u.reverse := by
        funext k; fin_cases k <;> simp [mkH]
      rw [hm2] at hp2
      -- Phase 3: drain uRev
      have hp3 := evalsToInTime_embedHostLoop (M := M) (7 : Fin 9) (some 8)
        (stmtDrain 1 () none) tm.m rfl M.initialState (fun _ => [])
        (evalsToInTime_drain (fun _ : Unit => stmtDrain 1 () none) 1 () none rfl
          u.reverse (Function.update (fun _ => []) 3 (bitLoop stepBit rem.length u).reverse))
      simp only [List.length_reverse, Option.map_some] at hp3
      have hm3 : Function.update (Function.update (fun _ : Fin 6 => ([] : List Bool)) 3
            (bitLoop stepBit rem.length u).reverse) 1 [] =
          Function.update (Function.update (fun _ : Fin 6 => ([] : List Bool)) 5 []) 3
            (bitLoop stepBit rem.length u).reverse := by
        funext k; fin_cases k <;> simp
      rw [hm3] at hp3
      -- Phase 4: revMove accRev -> out
      have hp4 := evalsToInTime_embedHostLoop (M := M) (8 : Fin 9) none
        (stmtRevMove 3 5 () none) tm.m rfl M.initialState (fun _ => [])
        (evalsToInTime_revMove (fun _ : Unit => stmtRevMove 3 5 () none) 3 5 (by decide) () none rfl
          (bitLoop stepBit rem.length u).reverse [] (fun _ => []))
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse, Option.map_none] at hp4
      have hchain := evalsTrans (evalsTrans (evalsTrans hp1 hp2) hp3) hp4
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      have hu : u.length ≤ z.length := unpairBits_fst_length_le z
      have hrem : rem.length ≤ z.length := unpairBits_snd_length_le z
      have hbl : (bitLoop stepBit rem.length u).length = rem.length :=
        bitLoop_length stepBit rem.length u
      have htSub : h.time.eval (2 * u.length + 2 + rem.length) ≤ timeSub.eval z.length := by
        dsimp only [timeSub]
        rw [Polynomial.eval_comp]
        have hlin : (Polynomial.C 3 * Polynomial.X + Polynomial.C 2).eval z.length =
            3 * z.length + 2 := by
          simp [Polynomial.eval_add, Polynomial.eval_mul]
        rw [hlin]
        exact Turing.poly_eval_mono h.time (by omega)
      have hmul : rem.length * (2 * rem.length + 2 * u.length + 6 +
            h.time.eval (2 * u.length + 2 + rem.length)) ≤
          z.length * (4 * z.length + 6 + timeSub.eval z.length) := by
        refine Nat.mul_le_mul hrem ?_
        omega
      simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        id_eq, hbl]
      dsimp only [u, rem] at hu hrem hmul ⊢
      omega }⟩

end SubroutineCombinators

/-!
## Section 4: Leaf `FinTM2` Primitives and Cartesian Tuple Calculus
-/

section LeafPrimitives

theorem isRawPolyFun_id : IsRawPolyFun id :=
  ⟨Turing.idComputableInPolyTime (id : List Bool → List Bool)⟩

theorem isRawPolyFun_comp {f g : List Bool → List Bool}
    (hf : IsRawPolyFun f) (hg : IsRawPolyFun g) : IsRawPolyFun (f ∘ g) := by
  obtain ⟨mf⟩ := hf; obtain ⟨mg⟩ := hg
  exact TM2ComputableInPolyTime.comp mg mf

theorem isRawPolyLang_comp {L : List Bool → Bool} {f : List Bool → List Bool}
    (hL : IsRawPolyLang L) (hf : IsRawPolyFun f) : IsRawPolyLang (L ∘ f) := by
  obtain ⟨mL⟩ := hL; obtain ⟨mf⟩ := hf
  exact TM2ComputableInPolyTime.comp mf mL

theorem isRawPolyLang_to_fun {L : List Bool → Bool} (hL : IsRawPolyLang L) :
    IsRawPolyFun (fun x => [L x]) := by
  obtain ⟨m⟩ := hL
  exact ⟨{
    tm := m.tm
    inputAlphabet := m.inputAlphabet
    outputAlphabet := m.outputAlphabet
    time := m.time
    outputsFun := m.outputsFun }⟩

theorem isRawPolyLang_not {L : List Bool → Bool} (hL : IsRawPolyLang L) :
    IsRawPolyLang (complLang L) := by
  rw [← isPolyTime_iff_isRawPolyLang] at hL ⊢
  exact isPolyTime_comp hL isPolyTime_not

/-- Constant Boolean language `fun _ => b` is raw polynomial-time. -/
theorem isRawPolyLang_const (b : Bool) : IsRawPolyLang (fun _ => b) := by
  let tm : FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Fin 2
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 => stmtDrain () 0 (some 1)
        | 1 => .push () (fun _ => b) .halt }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun x => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun x) =
          ⟨some 0, (none, none), Function.update (fun _ => []) () x⟩ := by
        unfold initList; congr 1; funext k; cases k; simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun [b]) =
          ⟨none, (none, none), Function.update (fun _ => []) () [b]⟩ := rfl
      have hp1 := evalsToInTime_drain tm.m () 0 (some 1) rfl x (fun _ => [])
      have hs2 : tm.step ⟨some 1, (none, none), Function.update (fun _ => []) () []⟩ =
          some ⟨none, (none, none), Function.update (fun _ => []) () [b]⟩ := by
        simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self, Function.update_idem]
        rfl
      have hp2 : EvalsToInTime tm.step _ _ 1 := evalsToInTime_step hs2 (EvalsToInTime.refl _ _)
      have hchain := evalsTrans hp1 hp2
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      simp [Polynomial.eval_add] }⟩

/-- Constant bitstring function `fun _ => c` is raw polynomial-time. -/
theorem isRawPolyFun_const (c : List Bool) : IsRawPolyFun (fun _ => c) := by
  let tm : FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Unit ⊕ Fin (c.length + 1)
      main := .inl ()
      σ := BoolState
      initialState := (none, none)
      m := fun
        | .inl () => stmtDrain () (.inl ()) (some (.inr ⟨c.length, Nat.lt_succ_self _⟩))
        | .inr i =>
            if hi : i.1 = 0 then .halt
            else .push () (fun _ => c.getD (i.1 - 1) false)
              (.goto fun _ => .inr ⟨i.1 - 1, by omega⟩) }
  have hemit : ∀ (k : ℕ) (hk : k ≤ c.length) (acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (Sum.inr ⟨k, by omega⟩), (none, none), Function.update (fun _ => []) () acc⟩
        (some ⟨none, (none, none), Function.update (fun _ => []) () (c.take k ++ acc)⟩)
        (k + 1) := by
    intro k
    induction k with
    | zero =>
        intro hk acc
        have hs : tm.step
            ⟨some (Sum.inr ⟨0, by omega⟩), (none, none), Function.update (fun _ => []) () acc⟩ =
            some ⟨none, (none, none), Function.update (fun _ => []) () acc⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inr ⟨0, by omega⟩)) _ _) = _
          simp [tm, TM2.stepAux]
          rfl
        rw [List.take_zero, List.nil_append]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | succ k ih =>
        intro hk acc
        have hs : tm.step
            ⟨some (Sum.inr ⟨k + 1, by omega⟩), (none, none), Function.update (fun _ => []) () acc⟩ =
            some ⟨some (Sum.inr ⟨k, by omega⟩), (none, none),
              Function.update (fun _ => []) () (c.getD k false :: acc)⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inr ⟨k + 1, by omega⟩)) _ _) = _
          simp [tm, TM2.stepAux]
          rfl
        have hrest := ih (by omega) (c.getD k false :: acc)
        have htake : c.take k ++ c.getD k false :: acc = c.take (k + 1) ++ acc := by
          have hklt : k < c.length := by omega
          rw [List.take_add_one, List.getElem?_eq_getElem hklt, Option.toList_some,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklt, Option.getD_some,
            List.append_assoc, List.singleton_append]
        rw [htake] at hrest
        exact evalsToInTime_step hs hrest
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C (c.length + 2)
    outputsFun := fun x => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun x) =
          ⟨some (Sum.inl ()), (none, none), Function.update (fun _ => []) () x⟩ := by
        unfold initList; congr 1; funext k; cases k; simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun c) =
          ⟨none, (none, none), Function.update (fun _ => []) () c⟩ := by
        unfold haltList; congr 1; funext k; cases k; simp [tm]
      have hp1 := evalsToInTime_drain tm.m () (Sum.inl ()) (some (Sum.inr ⟨c.length, Nat.lt_succ_self _⟩))
        rfl x (fun _ => [])
      have hp2 := hemit c.length le_rfl []
      simp only [List.take_length, List.append_nil] at hp2
      have hchain := evalsTrans hp1 hp2
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, id_eq]
      omega }⟩

/-- First projection of `unpairBits` is raw polynomial-time. -/
theorem isRawPolyFun_fst_unpair : IsRawPolyFun (fun z => (unpairBits z).1) := by
  let tm : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 2
      Γ := fun _ => Bool
      Λ := Fin 3
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 => stmtUnpair 0 1 0 (some 1)
        | 1 => stmtDrain 0 1 (some 2)
        | 2 => stmtRevMove 1 2 2 none }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 3 * Polynomial.X + Polynomial.C 3
    outputsFun := fun z => by
      let x := (unpairBits z).1
      let y := (unpairBits z).2
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun z) =
          ⟨some 0, (none, none), Function.update (Function.update (fun _ => []) 1 []) 0 z⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun x) =
          ⟨none, (none, none), Function.update (Function.update (fun _ => []) 2 x) 1 []⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hp1 := evalsToInTime_unpair tm.m 0 1 (by decide) 0 (some 1) rfl z [] (fun _ => [])
      simp only [List.append_nil] at hp1
      have hp2 := evalsToInTime_drain tm.m 0 1 (some 2) rfl y (Function.update (fun _ => []) 1 x.reverse)
      have hm2 : Function.update (Function.update (fun _ : Fin 3 => ([] : List Bool)) 1 x.reverse) 0 [] =
          Function.update (Function.update (fun _ : Fin 3 => ([] : List Bool)) 2 []) 1 x.reverse := by
        funext k; fin_cases k <;> simp
      rw [hm2] at hp2
      have hp3 := evalsToInTime_revMove tm.m 1 2 (by decide) 2 none rfl x.reverse [] (fun _ => [])
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp3
      have hchain := evalsTrans (evalsTrans hp1 hp2) hp3
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      have hx : x.length ≤ z.length := unpairBits_fst_length_le z
      have hy : y.length ≤ z.length := unpairBits_snd_length_le z
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, id_eq]
      dsimp only [x, y] at hx hy ⊢
      omega }⟩

/-- Second projection of `unpairBits` is raw polynomial-time. -/
theorem isRawPolyFun_snd_unpair : IsRawPolyFun (fun z => (unpairBits z).2) := by
  let tm : FinTM2 :=
    { K := Fin 2
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 2
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 => stmtUnpair 0 1 0 (some 1)
        | 1 => stmtDrain 1 1 none }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun z => by
      let x := (unpairBits z).1
      let y := (unpairBits z).2
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun z) =
          ⟨some 0, (none, none), Function.update (Function.update (fun _ => []) 1 []) 0 z⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun y) =
          ⟨none, (none, none), Function.update (Function.update (fun _ => []) 0 y) 1 []⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hp1 := evalsToInTime_unpair tm.m 0 1 (by decide) 0 (some 1) rfl z [] (fun _ => [])
      simp only [List.append_nil] at hp1
      have hm1 : Function.update (Function.update (fun _ : Fin 2 => ([] : List Bool)) 1 x.reverse) 0 y =
          Function.update (Function.update (fun _ : Fin 2 => ([] : List Bool)) 0 y) 1 x.reverse := by
        funext k; fin_cases k <;> simp
      rw [hm1] at hp1
      have hp2 := evalsToInTime_drain tm.m 1 1 none rfl x.reverse (Function.update (fun _ => []) 0 y)
      simp only [List.length_reverse] at hp2
      have hchain := evalsTrans hp1 hp2
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      have hx : x.length ≤ z.length := unpairBits_fst_length_le z
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, id_eq]
      dsimp only [x] at hx ⊢
      omega }⟩

/-- Diagonal pairing `fun z => pairBits z z` is raw polynomial-time. -/
theorem isRawPolyFun_dup : IsRawPolyFun (fun z => pairBits z z) := by
  let tm : FinTM2 :=
    { K := Fin 4
      k₀ := 0
      k₁ := 3
      Γ := fun _ => Bool
      Λ := Fin 4
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 => stmtCopyRev 0 1 2 0 (some 1)
        | 1 => stmtRevMove 2 3 1 (some 2)
        | 2 => .push 3 (fun _ => false) (.push 3 (fun _ => false) (.goto fun _ => 3))
        | 3 => stmtEncodeChunkRev 1 3 3 none }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 3 * Polynomial.X + Polynomial.C 4
    outputsFun := fun z => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun z) =
          ⟨some 0, (none, none),
            Function.update (Function.update (Function.update (fun _ => []) 2 []) 1 []) 0 z⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (pairBits z z)) =
          ⟨none, (none, none),
            Function.update (Function.update (fun _ => []) 3 (pairBits z z)) 1 []⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hp1 := evalsToInTime_copyRev tm.m 0 1 2 (by decide) (by decide) (by decide) 0 (some 1) rfl
        z [] [] (fun _ => [])
      simp only [List.append_nil] at hp1
      have hm1 : Function.update (Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool))
            2 z.reverse) 1 z.reverse) 0 [] =
          Function.update (Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool))
            1 z.reverse) 3 []) 2 z.reverse := by
        funext k; fin_cases k <;> simp
      rw [hm1] at hp1
      have hp2 := evalsToInTime_revMove tm.m 2 3 (by decide) 1 (some 2) rfl z.reverse []
        (Function.update (fun _ => []) 1 z.reverse)
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp2
      have hm2 : Function.update (Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool))
            1 z.reverse) 3 z) 2 [] =
          Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 3 z) 1 z.reverse := by
        funext k; fin_cases k <;> simp
      rw [hm2] at hp2
      have hs3 : tm.step
          ⟨some 2, (none, none),
            Function.update (Function.update (fun _ => []) 3 z) 1 z.reverse⟩ =
          some ⟨some 3, (none, none),
            Function.update (Function.update (fun _ => []) 3 (false :: false :: z)) 1 z.reverse⟩ := by
        simp only [FinTM2.step, TM2.step, tm, TM2.stepAux]
        congr 1; congr 1
        funext k; fin_cases k <;> simp
      have hp3 : EvalsToInTime tm.step _ _ 1 := evalsToInTime_step hs3 (EvalsToInTime.refl _ _)
      have hp4 := evalsToInTime_encodeChunkRev tm.m 1 3 (by decide) 3 none rfl z.reverse
        (false :: false :: z) (fun _ => [])
      simp only [List.reverse_reverse, List.length_reverse] at hp4
      have hpair : encodeChunk z ++ false :: false :: z = pairBits z z := by
        simp [pairBits, List.append_assoc]
      rw [hpair] at hp4
      have hchain := evalsTrans (evalsTrans (evalsTrans hp1 hp2) hp3) hp4
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, id_eq]
      omega }⟩

/-- Swapping `pairBits` components is raw polynomial-time. -/
theorem isRawPolyFun_swap : IsRawPolyFun (fun z => pairBits (unpairBits z).2 (unpairBits z).1) := by
  let tm : FinTM2 :=
    { K := Fin 4
      k₀ := 0
      k₁ := 3
      Γ := fun _ => Bool
      Λ := Fin 5
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 => stmtUnpair 0 1 0 (some 1)
        | 1 => stmtRevMove 0 2 1 (some 2)
        | 2 => stmtRevMove 1 3 2 (some 3)
        | 3 => .push 3 (fun _ => false) (.push 3 (fun _ => false) (.goto fun _ => 4))
        | 4 => stmtEncodeChunkRev 2 3 4 none }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 4 * Polynomial.X + Polynomial.C 5
    outputsFun := fun z => by
      let x := (unpairBits z).1
      let y := (unpairBits z).2
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun z) =
          ⟨some 0, (none, none), Function.update (Function.update (fun _ => []) 1 []) 0 z⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (pairBits y x)) =
          ⟨none, (none, none), Function.update (Function.update (fun _ => []) 3 (pairBits y x)) 2 []⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hp1 := evalsToInTime_unpair tm.m 0 1 (by decide) 0 (some 1) rfl z [] (fun _ => [])
      simp only [List.append_nil] at hp1
      have hm1 : Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 1 x.reverse) 0 y =
          Function.update (Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool))
            1 x.reverse) 2 []) 0 y := by
        funext k; fin_cases k <;> simp
      rw [hm1] at hp1
      have hp2 := evalsToInTime_revMove tm.m 0 2 (by decide) 1 (some 2) rfl y []
        (Function.update (fun _ => []) 1 x.reverse)
      simp only [List.append_nil] at hp2
      have hm2 : Function.update (Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool))
            1 x.reverse) 2 y.reverse) 0 [] =
          Function.update (Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool))
            2 y.reverse) 3 []) 1 x.reverse := by
        funext k; fin_cases k <;> simp
      rw [hm2] at hp2
      have hp3 := evalsToInTime_revMove tm.m 1 3 (by decide) 2 (some 3) rfl x.reverse []
        (Function.update (fun _ => []) 2 y.reverse)
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp3
      have hm3 : Function.update (Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool))
            2 y.reverse) 3 x) 1 [] =
          Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 3 x) 2 y.reverse := by
        funext k; fin_cases k <;> simp
      rw [hm3] at hp3
      have hs4 : tm.step
          ⟨some 3, (none, none),
            Function.update (Function.update (fun _ => []) 3 x) 2 y.reverse⟩ =
          some ⟨some 4, (none, none),
            Function.update (Function.update (fun _ => []) 3 (false :: false :: x)) 2 y.reverse⟩ := by
        simp only [FinTM2.step, TM2.step, tm, TM2.stepAux]
        congr 1; congr 1
        funext k; fin_cases k <;> simp
      have hp4 : EvalsToInTime tm.step _ _ 1 := evalsToInTime_step hs4 (EvalsToInTime.refl _ _)
      have hp5 := evalsToInTime_encodeChunkRev tm.m 2 3 (by decide) 4 none rfl y.reverse
        (false :: false :: x) (fun _ => [])
      simp only [List.reverse_reverse, List.length_reverse] at hp5
      have hpair : encodeChunk y ++ false :: false :: x = pairBits y x := by
        simp [pairBits, List.append_assoc]
      rw [hpair] at hp5
      have hchain := evalsTrans (evalsTrans (evalsTrans (evalsTrans hp1 hp2) hp3) hp4) hp5
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      have hx : x.length ≤ z.length := unpairBits_fst_length_le z
      have hy : y.length ≤ z.length := unpairBits_snd_length_le z
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, id_eq]
      dsimp only [x, y] at hx hy ⊢
      omega }⟩

/-- **Cartesian pairing combinator:** `pairBits (f z) (g z)` is raw polynomial-time whenever `f, g` are. -/
theorem isRawPolyFun_pair {f g : List Bool → List Bool}
    (hf : IsRawPolyFun f) (hg : IsRawPolyFun g) :
    IsRawPolyFun (fun z => pairBits (f z) (g z)) := by
  have h1 : IsRawPolyFun ((fun p => pairBits (unpairBits p).1 (g (unpairBits p).2)) ∘
      (fun z => pairBits z z)) :=
    isRawPolyFun_comp (raw_onSnd_fun hg) isRawPolyFun_dup
  have h2 := isRawPolyFun_comp isRawPolyFun_swap h1
  have h3 := isRawPolyFun_comp (raw_onSnd_fun hf) h2
  have h4 := isRawPolyFun_comp isRawPolyFun_swap h3
  have hEq :
      ((fun p => pairBits (unpairBits p).2 (unpairBits p).1) ∘
        ((fun p => pairBits (unpairBits p).1 (f (unpairBits p).2)) ∘
          ((fun p => pairBits (unpairBits p).2 (unpairBits p).1) ∘
            ((fun p => pairBits (unpairBits p).1 (g (unpairBits p).2)) ∘
              (fun z => pairBits z z))))) =
      fun z => pairBits (f z) (g z) := by
    funext z; simp
  rwa [hEq] at h4

/-- Unpairing and appending `(unpairBits z).1 ++ (unpairBits z).2` is raw polynomial-time. -/
theorem isRawPolyFun_append_unpair : IsRawPolyFun (fun z => (unpairBits z).1 ++ (unpairBits z).2) := by
  let tm : FinTM2 :=
    { K := Fin 2
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 2
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 => stmtUnpair 0 1 0 (some 1)
        | 1 => stmtRevMove 1 0 1 none }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun z => by
      let x := (unpairBits z).1
      let y := (unpairBits z).2
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun z) =
          ⟨some 0, (none, none), Function.update (Function.update (fun _ => []) 1 []) 0 z⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (x ++ y)) =
          ⟨none, (none, none), Function.update (Function.update (fun _ => []) 0 (x ++ y)) 1 []⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hp1 := evalsToInTime_unpair tm.m 0 1 (by decide) 0 (some 1) rfl z [] (fun _ => [])
      simp only [List.append_nil] at hp1
      have hm1 : Function.update (Function.update (fun _ : Fin 2 => ([] : List Bool)) 1 x.reverse) 0 y =
          Function.update (Function.update (fun _ : Fin 2 => ([] : List Bool)) 0 y) 1 x.reverse := by
        funext k; fin_cases k <;> simp
      rw [hm1] at hp1
      have hp2 := evalsToInTime_revMove tm.m 1 0 (by decide) 1 none rfl x.reverse y (fun _ => [])
      simp only [List.reverse_reverse, List.length_reverse] at hp2
      have hchain := evalsTrans hp1 hp2
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      have hx : x.length ≤ z.length := unpairBits_fst_length_le z
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, id_eq]
      dsimp only [x] at hx ⊢
      omega }⟩

theorem isRawPolyFun_append {f g : List Bool → List Bool}
    (hf : IsRawPolyFun f) (hg : IsRawPolyFun g) :
    IsRawPolyFun (fun z => f z ++ g z) := by
  have h := isRawPolyFun_comp isRawPolyFun_append_unpair (isRawPolyFun_pair hf hg)
  have hEq : ((fun z => (unpairBits z).1 ++ (unpairBits z).2) ∘ (fun z => pairBits (f z) (g z))) =
      fun z => f z ++ g z := by
    funext z; simp
  rwa [hEq] at h

/-- Extracting the first bit `z.getD 0 false` is a raw polynomial-time predicate. -/
theorem isRawPolyLang_head_bit : IsRawPolyLang (fun z => z.getD 0 false) := by
  let tm : FinTM2 :=
    { K := Fin 2
      k₀ := 0
      k₁ := 1
      Γ := fun _ => Bool
      Λ := Fin 2
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 =>
            .pop 0 (fun _ o => (o, none))
              (.push 1 (fun v => v.1.getD false)
                (.load (fun _ => (none, none)) (.goto fun _ => 1)))
        | 1 => stmtDrain 0 1 none }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun z => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun z) =
          ⟨some 0, (none, none), Function.update (fun _ => []) 0 z⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun [z.getD 0 false]) =
          ⟨none, (none, none),
            Function.update (Function.update (fun _ => []) 1 [z.getD 0 false]) 0 []⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hs1 : tm.step ⟨some 0, (none, none), Function.update (fun _ => []) 0 z⟩ =
          some ⟨some 1, (none, none),
            Function.update (Function.update (fun _ => []) 1 [z.getD 0 false]) 0 z.tail⟩ := by
        simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self]
        cases z with
        | nil =>
            congr 1; congr 1; funext k; fin_cases k <;> simp
        | cons b zs =>
            congr 1; congr 1; funext k; fin_cases k <;> simp
      have hp1 : EvalsToInTime tm.step _ _ 1 := evalsToInTime_step hs1 (EvalsToInTime.refl _ _)
      have hp2 := evalsToInTime_drain tm.m 0 1 none rfl z.tail
        (Function.update (fun _ => []) 1 [z.getD 0 false])
      have hchain := evalsTrans hp1 hp2
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      simp only [List.length_tail, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, id_eq]
      omega }⟩

/-- Conjunction of the head bits of a `pairBits` pair is raw polynomial-time. -/
theorem isRawPolyLang_and_unpair :
    IsRawPolyLang (fun z => (unpairBits z).1.getD 0 false && (unpairBits z).2.getD 0 false) := by
  let tm : FinTM2 :=
    { K := Fin 4
      k₀ := 0
      k₁ := 3
      Γ := fun _ => Bool
      Λ := Fin 5
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 => stmtUnpair 0 1 0 (some 1)
        | 1 => stmtRevMove 1 2 1 (some 2)
        | 2 =>
            .pop 2 (fun _ o1 => (o1, none))
              (.pop 0 (fun v o2 => (v.1, o2))
                (.push 3 (fun v => v.1.getD false && v.2.getD false)
                  (.load (fun _ => (none, none)) (.goto fun _ => 3))))
        | 3 => stmtDrain 2 3 (some 4)
        | 4 => stmtDrain 0 4 none }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 4 * Polynomial.X + Polynomial.C 5
    outputsFun := fun z => by
      let x := (unpairBits z).1
      let y := (unpairBits z).2
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun z) =
          ⟨some 0, (none, none), Function.update (Function.update (fun _ => []) 1 []) 0 z⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun [x.getD 0 false && y.getD 0 false]) =
          ⟨none, (none, none),
            Function.update (Function.update (fun _ => []) 3 [x.getD 0 false && y.getD 0 false]) 0 []⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hp1 := evalsToInTime_unpair tm.m 0 1 (by decide) 0 (some 1) rfl z [] (fun _ => [])
      simp only [List.append_nil] at hp1
      have hm1 : Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 1 x.reverse) 0 y =
          Function.update (Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool))
            0 y) 2 []) 1 x.reverse := by
        funext k; fin_cases k <;> simp
      rw [hm1] at hp1
      have hp2 := evalsToInTime_revMove tm.m 1 2 (by decide) 1 (some 2) rfl x.reverse []
        (Function.update (fun _ => []) 0 y)
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp2
      have hs3 : tm.step
          ⟨some 2, (none, none),
            Function.update (Function.update (Function.update (fun _ => []) 0 y) 2 x) 1 []⟩ =
          some ⟨some 3, (none, none),
            Function.update (Function.update (Function.update (fun _ => [])
              3 [x.getD 0 false && y.getD 0 false]) 0 y.tail) 2 x.tail⟩ := by
        simp only [FinTM2.step, TM2.step, tm, TM2.stepAux]
        have hgx : x.head?.getD false = x.getD 0 false := by cases x <;> rfl
        have hgy : y.head?.getD false = y.getD 0 false := by cases y <;> rfl
        congr 1; congr 1
        funext k; fin_cases k <;> simp [hgx, hgy]
      have hp3 : EvalsToInTime tm.step _ _ 1 := evalsToInTime_step hs3 (EvalsToInTime.refl _ _)
      have hp4 := evalsToInTime_drain tm.m 2 3 (some 4) rfl x.tail
        (Function.update (Function.update (fun _ => []) 3 [x.getD 0 false && y.getD 0 false]) 0 y.tail)
      have hm4 : Function.update (Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool))
            3 [x.getD 0 false && y.getD 0 false]) 0 y.tail) 2 [] =
          Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool))
            3 [x.getD 0 false && y.getD 0 false]) 0 y.tail := by
        funext k; fin_cases k <;> simp
      rw [hm4] at hp4
      have hp5 := evalsToInTime_drain tm.m 0 4 none rfl y.tail
        (Function.update (fun _ => []) 3 [x.getD 0 false && y.getD 0 false])
      have hchain := evalsTrans (evalsTrans (evalsTrans (evalsTrans hp1 hp2) hp3) hp4) hp5
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      have hx : x.length ≤ z.length := unpairBits_fst_length_le z
      have hy : y.length ≤ z.length := unpairBits_snd_length_le z
      simp only [List.length_tail, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, id_eq]
      dsimp only [x, y] at hx hy ⊢
      omega }⟩

theorem isRawPolyLang_and {L₁ L₂ : List Bool → Bool}
    (h₁ : IsRawPolyLang L₁) (h₂ : IsRawPolyLang L₂) :
    IsRawPolyLang (fun x => L₁ x && L₂ x) := by
  have h := isRawPolyLang_comp isRawPolyLang_and_unpair
    (isRawPolyFun_pair (isRawPolyLang_to_fun h₁) (isRawPolyLang_to_fun h₂))
  have hEq : ((fun z => (unpairBits z).1.getD 0 false && (unpairBits z).2.getD 0 false) ∘
      (fun x => pairBits [L₁ x] [L₂ x])) = fun x => L₁ x && L₂ x := by
    funext x; simp
  rwa [hEq] at h

/-- Unary length function `fun z => List.replicate z.length false` is raw polynomial-time. -/
theorem isRawPolyFun_toUnaryLen : IsRawPolyFun (fun z => List.replicate z.length false) := by
  let tm : FinTM2 :=
    { K := Fin 2
      k₀ := 0
      k₁ := 1
      Γ := fun _ => Bool
      Λ := Unit
      main := ()
      σ := BoolState
      initialState := (none, none)
      m := fun _ =>
        .pop 0 (fun _ o => (o, none))
          (.branch (fun v => v.1.isSome)
            (.push 1 (fun _ => false) (.load (fun _ => (none, none)) (.goto fun _ => ())))
            (.load (fun _ => (none, none)) .halt)) }
  have hloop : ∀ (xs acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (), (none, none), Function.update (Function.update (fun _ => []) 1 acc) 0 xs⟩
        (some ⟨none, (none, none),
          Function.update (Function.update (fun _ => []) 1 (List.replicate xs.length false ++ acc)) 0 []⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro acc
        have hs : tm.step
            ⟨some (), (none, none), Function.update (Function.update (fun _ => []) 1 acc) 0 []⟩ =
            some ⟨none, (none, none), Function.update (Function.update (fun _ => []) 1 acc) 0 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self,
            List.head?_nil, Option.isSome_none, cond_false, List.tail_nil, Function.update_idem]
          rfl
        rw [List.length_nil, List.replicate_zero, List.nil_append]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro acc
        have hs : tm.step
            ⟨some (), (none, none), Function.update (Function.update (fun _ => []) 1 acc) 0 (b :: xs)⟩ =
            some ⟨some (), (none, none),
              Function.update (Function.update (fun _ => []) 1 (false :: acc)) 0 xs⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self,
            List.head?_cons, Option.isSome_some, cond_true, List.tail_cons, Function.update_idem]
          congr 1; congr 1; funext k; fin_cases k <;> simp
        have hrest := ih (false :: acc)
        have hrep : List.replicate xs.length false ++ false :: acc =
            List.replicate (b :: xs).length false ++ acc := by
          simp [List.replicate_succ']
        rw [hrep] at hrest
        exact evalsToInTime_step hs hrest
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun z => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun z) =
          ⟨some (), (none, none), Function.update (Function.update (fun _ => []) 1 []) 0 z⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (List.replicate z.length false)) =
          ⟨none, (none, none),
            Function.update (Function.update (fun _ => []) 1 (List.replicate z.length false)) 0 []⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hp := hloop z []
      simp only [List.append_nil] at hp
      rw [← hinit, ← hhalt] at hp
      refine evalsToInTime_mono hp ?_
      simp [Polynomial.eval_add] }⟩

/-- `List.tail` is raw polynomial-time (1 step!). -/
theorem isRawPolyFun_tail : IsRawPolyFun (List.tail : List Bool → List Bool) := by
  let tm : FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Unit
      main := ()
      σ := Unit
      initialState := ()
      m := fun _ => .pop () (fun _ _ => ()) .halt }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 1
    outputsFun := fun z =>
      { steps := 1
        evals_in_steps := by
          cases z <;> rfl
        steps_le_m := by simp } }⟩

/-- Counting `true` bits in unary `fun z => List.replicate (z.count true) false` is raw polynomial-time. -/
theorem isRawPolyFun_countTrue : IsRawPolyFun (fun z => List.replicate (z.count true) false) := by
  let tm : FinTM2 :=
    { K := Fin 2
      k₀ := 0
      k₁ := 1
      Γ := fun _ => Bool
      Λ := Unit
      main := ()
      σ := BoolState
      initialState := (none, none)
      m := fun _ =>
        .pop 0 (fun _ o => (o, none))
          (.branch (fun v => v.1 == some true)
            (.push 1 (fun _ => false) (.load (fun _ => (none, none)) (.goto fun _ => ())))
            (.branch (fun v => v.1 == some false)
              (.load (fun _ => (none, none)) (.goto fun _ => ()))
              (.load (fun _ => (none, none)) .halt))) }
  have hloop : ∀ (xs acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (), (none, none), Function.update (Function.update (fun _ => []) 1 acc) 0 xs⟩
        (some ⟨none, (none, none),
          Function.update (Function.update (fun _ => []) 1
            (List.replicate (xs.count true) false ++ acc)) 0 []⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro acc
        have hs : tm.step
            ⟨some (), (none, none), Function.update (Function.update (fun _ => []) 1 acc) 0 []⟩ =
            some ⟨none, (none, none), Function.update (Function.update (fun _ => []) 1 acc) 0 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self,
            List.head?_nil, List.tail_nil, Function.update_idem]
          simp only [show ((none : Option Bool) == some true) = false from rfl,
            show ((none : Option Bool) == some false) = false from rfl, cond_false]
          rfl
        rw [List.count_nil, List.replicate_zero, List.nil_append]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro acc
        cases b with
        | false =>
            have hs : tm.step
                ⟨some (), (none, none),
                  Function.update (Function.update (fun _ => []) 1 acc) 0 (false :: xs)⟩ =
                some ⟨some (), (none, none),
                  Function.update (Function.update (fun _ => []) 1 acc) 0 xs⟩ := by
              simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self,
                List.head?_cons, List.tail_cons, Function.update_idem]
              simp only [show ((some false : Option Bool) == some true) = false from rfl,
                show ((some false : Option Bool) == some false) = true from rfl, cond_true, cond_false]
              rfl
            have hrest := ih acc
            have hc : (false :: xs).count true = xs.count true := by simp
            rw [hc]
            exact evalsToInTime_step hs hrest
        | true =>
            have hs : tm.step
                ⟨some (), (none, none),
                  Function.update (Function.update (fun _ => []) 1 acc) 0 (true :: xs)⟩ =
                some ⟨some (), (none, none),
                  Function.update (Function.update (fun _ => []) 1 (false :: acc)) 0 xs⟩ := by
              simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self,
                List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true, Function.update_idem]
              congr 1; congr 1; funext k; fin_cases k <;> simp
            have hrest := ih (false :: acc)
            have hc : List.replicate (xs.count true) false ++ false :: acc =
                List.replicate ((true :: xs).count true) false ++ acc := by
              simp [List.replicate_succ']
            rw [hc] at hrest
            exact evalsToInTime_step hs hrest
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun z => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun z) =
          ⟨some (), (none, none), Function.update (Function.update (fun _ => []) 1 []) 0 z⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (List.replicate (z.count true) false)) =
          ⟨none, (none, none),
            Function.update (Function.update (fun _ => []) 1 (List.replicate (z.count true) false)) 0 []⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hp := hloop z []
      simp only [List.append_nil] at hp
      rw [← hinit, ← hhalt] at hp
      refine evalsToInTime_mono hp ?_
      simp [Polynomial.eval_add] }⟩

/-- Comparing lengths `(unpairBits z).1.length ≤ (unpairBits z).2.length` is raw polynomial-time. -/
theorem isRawPolyLang_unaryLe :
    IsRawPolyLang (fun z => decide ((unpairBits z).1.length ≤ (unpairBits z).2.length)) := by
  let tm : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 2
      Γ := fun _ => Bool
      Λ := Fin 4
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 => stmtUnpair 0 1 0 (some 1)
        | 1 =>
            .pop 1 (fun _ o1 => (o1, none))
              (.branch (fun v => v.1.isSome)
                (.pop 0 (fun v o2 => (v.1, o2))
                  (.branch (fun v => v.2.isSome)
                    (.load (fun _ => (none, none)) (.goto fun _ => 1))
                    (.push 2 (fun _ => false)
                      (.load (fun _ => (none, none)) (.goto fun _ => 2)))))
                (.push 2 (fun _ => true)
                  (.load (fun _ => (none, none)) (.goto fun _ => 3))))
        | 2 => stmtDrain 1 2 none
        | 3 => stmtDrain 0 3 none }
  have hcmp : ∀ (a b : List Bool),
      EvalsToInTime tm.step
        ⟨some 1, (none, none), Function.update (Function.update (fun _ => []) 1 a) 0 b⟩
        (some ⟨none, (none, none),
          Function.update (fun _ => []) 2 [decide (a.length ≤ b.length)]⟩)
        (a.length + b.length + 2) := by
    intro a
    induction a with
    | nil =>
        intro b
        have hs : tm.step
            ⟨some 1, (none, none), Function.update (Function.update (fun _ => []) 1 []) 0 b⟩ =
            some ⟨some 3, (none, none),
              Function.update (Function.update (fun _ => []) 2 [true]) 0 b⟩ := by
          simp [FinTM2.step, TM2.step, tm, TM2.stepAux]
          congr 1; congr 1; funext k; fin_cases k <;> simp
        have hp1 : EvalsToInTime tm.step _ _ 1 := evalsToInTime_step hs (EvalsToInTime.refl _ _)
        have hp2 := evalsToInTime_drain tm.m 0 3 none rfl b (Function.update (fun _ => []) 2 [true])
        have hch := evalsTrans hp1 hp2
        have hm : Function.update (Function.update (fun _ : Fin 3 => ([] : List Bool)) 2 [true]) 0 [] =
            Function.update (fun _ : Fin 3 => ([] : List Bool)) 2 [decide (([] : List Bool).length ≤ b.length)] := by
          funext k; fin_cases k <;> simp
        rw [hm] at hch
        refine evalsToInTime_mono hch ?_
        simp; omega
    | cons x xs ih =>
        intro b
        cases b with
        | nil =>
            have hs : tm.step
                ⟨some 1, (none, none),
                  Function.update (Function.update (fun _ => []) 1 (x :: xs)) 0 []⟩ =
                some ⟨some 2, (none, none),
                  Function.update (Function.update (fun _ => []) 2 [false]) 1 xs⟩ := by
              simp [FinTM2.step, TM2.step, tm, TM2.stepAux]
              congr 1; congr 1; funext k; fin_cases k <;> simp
            have hp1 : EvalsToInTime tm.step _ _ 1 := evalsToInTime_step hs (EvalsToInTime.refl _ _)
            have hp2 := evalsToInTime_drain tm.m 1 2 none rfl xs (Function.update (fun _ => []) 2 [false])
            have hch := evalsTrans hp1 hp2
            have hm : Function.update (Function.update (fun _ : Fin 3 => ([] : List Bool)) 2 [false]) 1 [] =
                Function.update (fun _ : Fin 3 => ([] : List Bool)) 2
                  [decide ((x :: xs).length ≤ ([] : List Bool).length)] := by
              funext k; fin_cases k <;> simp
            rw [hm] at hch
            refine evalsToInTime_mono hch ?_
            simp; omega
        | cons y ys =>
            have hs : tm.step
                ⟨some 1, (none, none),
                  Function.update (Function.update (fun _ => []) 1 (x :: xs)) 0 (y :: ys)⟩ =
                some ⟨some 1, (none, none),
                  Function.update (Function.update (fun _ => []) 1 xs) 0 ys⟩ := by
              simp [FinTM2.step, TM2.step, tm, TM2.stepAux]
              congr 1; congr 1; funext k; fin_cases k <;> simp
            have hrest := ih ys
            have hd : decide (xs.length ≤ ys.length) = decide ((x :: xs).length ≤ (y :: ys).length) := by
              simp
            rw [hd] at hrest
            refine evalsToInTime_mono (evalsToInTime_step hs hrest) ?_
            simp; omega
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 3 * Polynomial.X + Polynomial.C 3
    outputsFun := fun z => by
      let x := (unpairBits z).1
      let y := (unpairBits z).2
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun z) =
          ⟨some 0, (none, none), Function.update (Function.update (fun _ => []) 1 []) 0 z⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun [decide (x.length ≤ y.length)]) =
          ⟨none, (none, none), Function.update (fun _ => []) 2 [decide (x.length ≤ y.length)]⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hp1 := evalsToInTime_unpair tm.m 0 1 (by decide) 0 (some 1) rfl z [] (fun _ => [])
      simp only [List.append_nil] at hp1
      have hp2 := hcmp x.reverse y
      simp only [List.length_reverse] at hp2
      have hchain := evalsTrans hp1 hp2
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      have hx : x.length ≤ z.length := unpairBits_fst_length_le z
      have hy : y.length ≤ z.length := unpairBits_snd_length_le z
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, id_eq]
      dsimp only [x, y] at hx hy ⊢
      omega }⟩

/-- Unary minimum `List.replicate (min (unpairBits z).1.length (unpairBits z).2.length) false`. -/
theorem isRawPolyFun_unaryMin :
    IsRawPolyFun (fun z => List.replicate (min (unpairBits z).1.length (unpairBits z).2.length) false) := by
  let tm : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 2
      Γ := fun _ => Bool
      Λ := Fin 4
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 => stmtUnpair 0 1 0 (some 1)
        | 1 =>
            .pop 1 (fun _ o1 => (o1, none))
              (.branch (fun v => v.1.isSome)
                (.pop 0 (fun v o2 => (v.1, o2))
                  (.branch (fun v => v.2.isSome)
                    (.push 2 (fun _ => false)
                      (.load (fun _ => (none, none)) (.goto fun _ => 1)))
                    (.load (fun _ => (none, none)) (.goto fun _ => 2))))
                (.load (fun _ => (none, none)) (.goto fun _ => 3)))
        | 2 => stmtDrain 1 2 none
        | 3 => stmtDrain 0 3 none }
  have hmin : ∀ (a b acc : List Bool),
      EvalsToInTime tm.step
        ⟨some 1, (none, none),
          Function.update (Function.update (Function.update (fun _ => []) 2 acc) 1 a) 0 b⟩
        (some ⟨none, (none, none),
          Function.update (fun _ => []) 2 (List.replicate (min a.length b.length) false ++ acc)⟩)
        (a.length + b.length + 2) := by
    intro a
    induction a with
    | nil =>
        intro b acc
        have hs : tm.step
            ⟨some 1, (none, none),
              Function.update (Function.update (Function.update (fun _ => []) 2 acc) 1 []) 0 b⟩ =
            some ⟨some 3, (none, none),
              Function.update (Function.update (fun _ => []) 2 acc) 0 b⟩ := by
          simp [FinTM2.step, TM2.step, tm, TM2.stepAux]
          congr 1; congr 1; funext k; fin_cases k <;> simp
        have hp1 : EvalsToInTime tm.step _ _ 1 := evalsToInTime_step hs (EvalsToInTime.refl _ _)
        have hp2 := evalsToInTime_drain tm.m 0 3 none rfl b (Function.update (fun _ => []) 2 acc)
        have hch := evalsTrans hp1 hp2
        have hm : Function.update (Function.update (fun _ : Fin 3 => ([] : List Bool)) 2 acc) 0 [] =
            Function.update (fun _ : Fin 3 => ([] : List Bool)) 2
              (List.replicate (min ([] : List Bool).length b.length) false ++ acc) := by
          funext k; fin_cases k <;> simp
        rw [hm] at hch
        refine evalsToInTime_mono hch ?_
        simp; omega
    | cons x xs ih =>
        intro b acc
        cases b with
        | nil =>
            have hs : tm.step
                ⟨some 1, (none, none),
                  Function.update (Function.update (Function.update (fun _ => []) 2 acc) 1 (x :: xs)) 0 []⟩ =
                some ⟨some 2, (none, none),
                  Function.update (Function.update (fun _ => []) 2 acc) 1 xs⟩ := by
              simp [FinTM2.step, TM2.step, tm, TM2.stepAux]
              congr 1; congr 1; funext k; fin_cases k <;> simp
            have hp1 : EvalsToInTime tm.step _ _ 1 := evalsToInTime_step hs (EvalsToInTime.refl _ _)
            have hp2 := evalsToInTime_drain tm.m 1 2 none rfl xs (Function.update (fun _ => []) 2 acc)
            have hch := evalsTrans hp1 hp2
            have hm : Function.update (Function.update (fun _ : Fin 3 => ([] : List Bool)) 2 acc) 1 [] =
                Function.update (fun _ : Fin 3 => ([] : List Bool)) 2
                  (List.replicate (min (x :: xs).length ([] : List Bool).length) false ++ acc) := by
              funext k; fin_cases k <;> simp
            rw [hm] at hch
            refine evalsToInTime_mono hch ?_
            simp; omega
        | cons y ys =>
            have hs : tm.step
                ⟨some 1, (none, none),
                  Function.update (Function.update (Function.update (fun _ => []) 2 acc) 1 (x :: xs)) 0 (y :: ys)⟩ =
                some ⟨some 1, (none, none),
                  Function.update (Function.update (Function.update (fun _ => []) 2 (false :: acc)) 1 xs) 0 ys⟩ := by
              simp [FinTM2.step, TM2.step, tm, TM2.stepAux]
              congr 1; congr 1; funext k; fin_cases k <;> simp
            have hrest := ih ys (false :: acc)
            have hrep : List.replicate (min xs.length ys.length) false ++ false :: acc =
                List.replicate (min (x :: xs).length (y :: ys).length) false ++ acc := by
              simp [Nat.succ_min_succ, List.replicate_succ']
            rw [hrep] at hrest
            refine evalsToInTime_mono (evalsToInTime_step hs hrest) ?_
            simp; omega
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 3 * Polynomial.X + Polynomial.C 3
    outputsFun := fun z => by
      let x := (unpairBits z).1
      let y := (unpairBits z).2
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun z) =
          ⟨some 0, (none, none), Function.update (Function.update (fun _ => []) 1 []) 0 z⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun
            (List.replicate (min x.length y.length) false)) =
          ⟨none, (none, none),
            Function.update (fun _ => []) 2 (List.replicate (min x.length y.length) false)⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hp1 := evalsToInTime_unpair tm.m 0 1 (by decide) 0 (some 1) rfl z [] (fun _ => [])
      simp only [List.append_nil] at hp1
      have hm1 : Function.update (Function.update (fun _ : Fin 3 => ([] : List Bool)) 1 x.reverse) 0 y =
          Function.update (Function.update (Function.update (fun _ : Fin 3 => ([] : List Bool))
            2 []) 1 x.reverse) 0 y := by
        funext k; fin_cases k <;> simp
      rw [hm1] at hp1
      have hp2 := hmin x.reverse y []
      simp only [List.length_reverse, List.append_nil] at hp2
      have hchain := evalsTrans hp1 hp2
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      have hx : x.length ≤ z.length := unpairBits_fst_length_le z
      have hy : y.length ≤ z.length := unpairBits_snd_length_le z
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, id_eq]
      dsimp only [x, y] at hx hy ⊢
      omega }⟩

/-- Unary multiplication `List.replicate ((unpairBits z).1.length * (unpairBits z).2.length) false`. -/
theorem isRawPolyFun_unaryMul :
    IsRawPolyFun (fun z => List.replicate ((unpairBits z).1.length * (unpairBits z).2.length) false) := by
  let tm : FinTM2 :=
    { K := Fin 4
      k₀ := 0
      k₁ := 3
      Γ := fun _ => Bool
      Λ := Fin 5
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 => stmtUnpair 0 1 0 (some 1)
        | 1 =>
            .pop 1 (fun _ o => (o, none))
              (.branch (fun v => v.1.isSome)
                (.load (fun _ => (none, none)) (.goto fun _ => 2))
                (.load (fun _ => (none, none)) (.goto fun _ => 4)))
        | 2 =>
            .pop 0 (fun _ o => (o, none))
              (.branch (fun v => v.1.isSome)
                (.push 2 (fun _ => false)
                  (.push 3 (fun _ => false)
                    (.load (fun _ => (none, none)) (.goto fun _ => 2))))
                (.load (fun _ => (none, none)) (.goto fun _ => 3)))
        | 3 => stmtRevMove 2 0 3 (some 1)
        | 4 => stmtDrain 0 4 none }
  let mkM (s0 s1 s2 s3 : List Bool) : Fin 4 → List Bool
    | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3
  have hinner : ∀ (ys scr out xs : List Bool),
      EvalsToInTime tm.step
        ⟨some 2, (none, none), mkM ys xs scr out⟩
        (some ⟨some 3, (none, none),
          mkM [] xs (List.replicate ys.length false ++ scr) (List.replicate ys.length false ++ out)⟩)
        (ys.length + 1) := by
    intro ys
    induction ys with
    | nil =>
        intro scr out xs
        have hs : tm.step ⟨some 2, (none, none), mkM [] xs scr out⟩ =
            some ⟨some 3, (none, none), mkM [] xs scr out⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkM, List.head?_nil,
            Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1; funext k; fin_cases k <;> simp
        rw [List.length_nil, List.replicate_zero, List.nil_append]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b ys ih =>
        intro scr out xs
        have hs : tm.step ⟨some 2, (none, none), mkM (b :: ys) xs scr out⟩ =
            some ⟨some 2, (none, none), mkM ys xs (false :: scr) (false :: out)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkM, List.head?_cons,
            Option.isSome_some, cond_true, List.tail_cons]
          congr 1; congr 1; funext k; fin_cases k <;> simp
        have hrest := ih (false :: scr) (false :: out) xs
        have hr1 : List.replicate ys.length false ++ false :: scr =
            List.replicate (b :: ys).length false ++ scr := by simp [List.replicate_succ']
        have hr2 : List.replicate ys.length false ++ false :: out =
            List.replicate (b :: ys).length false ++ out := by simp [List.replicate_succ']
        rw [hr1, hr2] at hrest
        exact evalsToInTime_step hs hrest
  have houter : ∀ (xs ys out : List Bool),
      EvalsToInTime tm.step
        ⟨some 1, (none, none), mkM ys xs [] out⟩
        (some ⟨none, (none, none),
          Function.update (fun _ => []) 3 (List.replicate (xs.length * ys.length) false ++ out)⟩)
        (xs.length * (2 * ys.length + 3) + ys.length + 2) := by
    intro xs
    induction xs with
    | nil =>
        intro ys out
        have hs : tm.step ⟨some 1, (none, none), mkM ys [] [] out⟩ =
            some ⟨some 4, (none, none), Function.update (Function.update (fun _ => []) 3 out) 0 ys⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkM, List.head?_nil,
            Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1; funext k; fin_cases k <;> simp
        have hp1 : EvalsToInTime tm.step _ _ 1 := evalsToInTime_step hs (EvalsToInTime.refl _ _)
        have hp2 := evalsToInTime_drain tm.m 0 4 none rfl ys (Function.update (fun _ => []) 3 out)
        have hch := evalsTrans hp1 hp2
        have hm : Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 3 out) 0 [] =
            Function.update (fun _ : Fin 4 => ([] : List Bool)) 3
              (List.replicate (([] : List Bool).length * ys.length) false ++ out) := by
          funext k; fin_cases k <;> simp
        rw [hm] at hch
        refine evalsToInTime_mono hch ?_
        simp; omega
    | cons a xs ih =>
        intro ys out
        have hs1 : tm.step ⟨some 1, (none, none), mkM ys (a :: xs) [] out⟩ =
            some ⟨some 2, (none, none), mkM ys xs [] out⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkM, List.head?_cons,
            Option.isSome_some, cond_true, List.tail_cons]
          congr 1; congr 1; funext k; fin_cases k <;> simp
        have hp1 : EvalsToInTime tm.step _ _ 1 := evalsToInTime_step hs1 (EvalsToInTime.refl _ _)
        have hp2 := hinner ys [] out xs
        simp only [List.append_nil] at hp2
        have hm2 : mkM [] xs (List.replicate ys.length false) (List.replicate ys.length false ++ out) =
            Function.update (Function.update (mkM [] xs [] (List.replicate ys.length false ++ out)) 0 [])
              2 (List.replicate ys.length false) := by
          funext k; fin_cases k <;> simp [mkM]
        rw [hm2] at hp2
        have hp3 := evalsToInTime_revMove tm.m 2 0 (by decide) 3 (some 1) rfl
          (List.replicate ys.length false) [] (mkM [] xs [] (List.replicate ys.length false ++ out))
        simp only [List.reverse_replicate, List.append_nil, List.length_replicate] at hp3
        have hm3 : Function.update (Function.update
              (mkM [] xs [] (List.replicate ys.length false ++ out)) 0 (List.replicate ys.length false)) 2 [] =
            mkM (List.replicate ys.length false) xs [] (List.replicate ys.length false ++ out) := by
          funext k; fin_cases k <;> simp [mkM]
        rw [hm3] at hp3
        have hp4 := ih (List.replicate ys.length false) (List.replicate ys.length false ++ out)
        simp only [List.length_replicate] at hp4
        have hmul : List.replicate (xs.length * ys.length) false ++
              (List.replicate ys.length false ++ out) =
            List.replicate ((a :: xs).length * ys.length) false ++ out := by
          rw [← List.append_assoc, ← List.replicate_add]
          simp [Nat.succ_mul]
        rw [hmul] at hp4
        have hch := evalsTrans (evalsTrans (evalsTrans hp1 hp2) hp3) hp4
        refine evalsToInTime_mono hch ?_
        rw [List.length_cons, Nat.add_mul, one_mul]
        omega
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X * Polynomial.X + Polynomial.C 5 * Polynomial.X + Polynomial.C 3
    outputsFun := fun z => by
      let x := (unpairBits z).1
      let y := (unpairBits z).2
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun z) =
          ⟨some 0, (none, none), Function.update (Function.update (fun _ => []) 1 []) 0 z⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun
            (List.replicate (x.length * y.length) false)) =
          ⟨none, (none, none),
            Function.update (fun _ => []) 3 (List.replicate (x.length * y.length) false)⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hp1 := evalsToInTime_unpair tm.m 0 1 (by decide) 0 (some 1) rfl z [] (fun _ => [])
      simp only [List.append_nil] at hp1
      have hm1 : Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 1 x.reverse) 0 y =
          mkM y x.reverse [] [] := by
        funext k; fin_cases k <;> simp [mkM]
      rw [hm1] at hp1
      have hp2 := houter x.reverse y []
      simp only [List.length_reverse, List.append_nil] at hp2
      have hchain := evalsTrans hp1 hp2
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      have hx : x.length ≤ z.length := unpairBits_fst_length_le z
      have hy : y.length ≤ z.length := unpairBits_snd_length_le z
      have hxy : x.length * (2 * y.length + 3) ≤ z.length * (2 * z.length + 3) :=
        Nat.mul_le_mul hx (by omega)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, id_eq]
      dsimp only [x, y] at hx hy hxy ⊢
      nlinarith }⟩

/-- `decodeZ` is raw polynomial-time. -/
theorem isRawPolyFun_decodeZ : IsRawPolyFun decodeZ := by
  let tm : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 2
      Γ := fun _ => Bool
      Λ := Fin 2
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 =>
            .pop 0 (fun _ o1 => (o1, none))
              (.branch (fun v => v.1.isSome)
                (.pop 0 (fun v o2 => (v.1, o2))
                  (.branch (fun v => v.2.isSome)
                    (.branch (fun v => v.1 == some true)
                      (.push 1 (fun v => v.2.getD false)
                        (.load (fun _ => (none, none)) (.goto fun _ => 0)))
                      (.load (fun _ => (none, none)) (.goto fun _ => 0)))
                    (.load (fun _ => (none, none)) (.goto fun _ => 1))))
                (.load (fun _ => (none, none)) (.goto fun _ => 1)))
        | 1 => stmtRevMove 1 2 1 none }
  have hdecN : ∀ (n : ℕ) (bs : List Bool), bs.length ≤ n → ∀ (acc : List Bool),
      EvalsToInTime tm.step
        ⟨some 0, (none, none), Function.update (Function.update (fun _ => []) 1 acc) 0 bs⟩
        (some ⟨some 1, (none, none),
          Function.update (Function.update (fun _ => []) 1 ((decodeZ bs).reverse ++ acc)) 0 []⟩)
        (bs.length + 1) := by
    intro n
    induction n with
    | zero =>
        intro bs hlen acc
        have hbs : bs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
        subst hbs
        have hs : tm.step
            ⟨some 0, (none, none), Function.update (Function.update (fun _ => []) 1 acc) 0 []⟩ =
            some ⟨some 1, (none, none), Function.update (Function.update (fun _ => []) 1 acc) 0 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self,
            List.head?_nil, Option.isSome_none, cond_false, List.tail_nil, Function.update_idem]
          rfl
        rw [show decodeZ [] = [] from rfl, List.reverse_nil, List.nil_append]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | succ n ih =>
        intro bs hlen acc
        match bs with
        | [] =>
            have hs : tm.step
                ⟨some 0, (none, none), Function.update (Function.update (fun _ => []) 1 acc) 0 []⟩ =
                some ⟨some 1, (none, none), Function.update (Function.update (fun _ => []) 1 acc) 0 []⟩ := by
              simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self,
                List.head?_nil, Option.isSome_none, cond_false, List.tail_nil, Function.update_idem]
              rfl
            rw [show decodeZ [] = [] from rfl, List.reverse_nil, List.nil_append]
            exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
        | [b] =>
            have hs : tm.step
                ⟨some 0, (none, none), Function.update (Function.update (fun _ => []) 1 acc) 0 [b]⟩ =
                some ⟨some 1, (none, none), Function.update (Function.update (fun _ => []) 1 acc) 0 []⟩ := by
              simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self,
                List.head?_cons, List.head?_nil, Option.isSome_some, Option.isSome_none,
                cond_true, cond_false, List.tail_cons, List.tail_nil, Function.update_idem]
              rfl
            rw [show decodeZ [b] = [] from by cases b <;> rfl, List.reverse_nil, List.nil_append]
            exact evalsToInTime_mono (evalsToInTime_step hs (EvalsToInTime.refl _ _)) (by simp)
        | true :: b :: rest =>
            have hs : tm.step
                ⟨some 0, (none, none),
                  Function.update (Function.update (fun _ => []) 1 acc) 0 (true :: b :: rest)⟩ =
                some ⟨some 0, (none, none),
                  Function.update (Function.update (fun _ => []) 1 (b :: acc)) 0 rest⟩ := by
              simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self,
                List.head?_cons, Option.isSome_some, beq_self_eq_true, Option.getD_some,
                cond_true, List.tail_cons, Function.update_idem]
              congr 1; congr 1; funext k; fin_cases k <;> simp
            have hrest := ih rest (by simp only [List.length_cons] at hlen; omega) (b :: acc)
            have hrev : (decodeZ rest).reverse ++ b :: acc = (decodeZ (true :: b :: rest)).reverse ++ acc := by
              simp [decodeZ]
            rw [hrev] at hrest
            exact evalsToInTime_mono (evalsToInTime_step hs hrest) (by simp)
        | false :: b :: rest =>
            have hs : tm.step
                ⟨some 0, (none, none),
                  Function.update (Function.update (fun _ => []) 1 acc) 0 (false :: b :: rest)⟩ =
                some ⟨some 0, (none, none),
                  Function.update (Function.update (fun _ => []) 1 acc) 0 rest⟩ := by
              simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self,
                List.head?_cons, Option.isSome_some, cond_true, List.tail_cons, Function.update_idem]
              simp only [show ((some false : Option Bool) == some true) = false from rfl, cond_false]
              rfl
            have hrest := ih rest (by simp only [List.length_cons] at hlen; omega) acc
            have hrev : decodeZ (false :: b :: rest) = decodeZ rest := rfl
            rw [hrev]
            exact evalsToInTime_mono (evalsToInTime_step hs hrest) (by simp)
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun bs => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun bs) =
          ⟨some 0, (none, none), Function.update (Function.update (fun _ => []) 1 []) 0 bs⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (decodeZ bs)) =
          ⟨none, (none, none), Function.update (Function.update (fun _ => []) 2 (decodeZ bs)) 1 []⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hp1 := hdecN bs.length bs le_rfl []
      simp only [List.append_nil] at hp1
      have hm1 : Function.update (Function.update (fun _ : Fin 3 => ([] : List Bool)) 1 (decodeZ bs).reverse) 0 [] =
          Function.update (Function.update (fun _ : Fin 3 => ([] : List Bool)) 2 []) 1 (decodeZ bs).reverse := by
        funext k; fin_cases k <;> simp
      rw [hm1] at hp1
      have hp2 := evalsToInTime_revMove tm.m 1 2 (by decide) 1 none rfl (decodeZ bs).reverse [] (fun _ => [])
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp2
      have hchain := evalsTrans hp1 hp2
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      have hdl := decodeZ_length_le bs
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, id_eq]
      omega }⟩

/-- `fun z => encodeZ (unpairBits z).1.length (unpairBits z).2` is raw polynomial-time. -/
theorem isRawPolyFun_encodeZ :
    IsRawPolyFun (fun z => encodeZ (unpairBits z).1.length (unpairBits z).2) := by
  let tm : FinTM2 :=
    { K := Fin 4
      k₀ := 0
      k₁ := 3
      Γ := fun _ => Bool
      Λ := Fin 4
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 => stmtUnpair 0 1 0 (some 1)
        | 1 =>
            .pop 0 (fun _ o => (o, none))
              (.branch (fun v => v.1.isSome)
                (.pop 1 (fun v _ => v)
                  (.push 2 (fun _ => true)
                    (.push 2 (fun v => v.1.getD false)
                      (.load (fun _ => (none, none)) (.goto fun _ => 1)))))
                (.load (fun _ => (none, none)) (.goto fun _ => 2)))
        | 2 =>
            .pop 1 (fun _ o => (o, none))
              (.branch (fun v => v.1.isSome)
                (.push 2 (fun _ => false)
                  (.push 2 (fun _ => false)
                    (.load (fun _ => (none, none)) (.goto fun _ => 2))))
                (.load (fun _ => (none, none)) (.goto fun _ => 3)))
        | 3 => stmtRevMove 2 3 3 none }
  let mkE (s0 s1 s2 s3 : List Bool) : Fin 4 → List Bool
    | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3
  have henc : ∀ (y bL acc : List Bool),
      EvalsToInTime tm.step
        ⟨some 1, (none, none), mkE y bL acc []⟩
        (some ⟨some 2, (none, none), mkE [] (bL.drop y.length) ((encodeChunk y).reverse ++ acc) []⟩)
        (y.length + 1) := by
    intro y
    induction y with
    | nil =>
        intro bL acc
        have hs : tm.step ⟨some 1, (none, none), mkE [] bL acc []⟩ =
            some ⟨some 2, (none, none), mkE [] bL acc []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkE, List.head?_nil,
            Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1; funext k; fin_cases k <;> simp
        rw [List.length_nil, List.drop_zero, show encodeChunk [] = [] from rfl, List.reverse_nil, List.nil_append]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b y ih =>
        intro bL acc
        have hs : tm.step ⟨some 1, (none, none), mkE (b :: y) bL acc []⟩ =
            some ⟨some 1, (none, none), mkE y bL.tail (b :: true :: acc) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkE, List.head?_cons,
            Option.isSome_some, cond_true, Option.getD_some, List.tail_cons]
          congr 1; congr 1; funext k; fin_cases k <;> simp
        have hrest := ih bL.tail (b :: true :: acc)
        have hdrop : bL.tail.drop y.length = bL.drop (b :: y).length := by
          cases bL <;> simp
        have hrev : (encodeChunk y).reverse ++ b :: true :: acc =
            (encodeChunk (b :: y)).reverse ++ acc := by
          simp [encodeChunk, List.append_assoc]
        rw [hdrop, hrev] at hrest
        exact evalsToInTime_step hs hrest
  have hpad : ∀ (bL acc : List Bool),
      EvalsToInTime tm.step
        ⟨some 2, (none, none), mkE [] bL acc []⟩
        (some ⟨some 3, (none, none),
          mkE [] [] (List.replicate (2 * bL.length) false ++ acc) []⟩)
        (bL.length + 1) := by
    intro bL
    induction bL with
    | nil =>
        intro acc
        have hs : tm.step ⟨some 2, (none, none), mkE [] [] acc []⟩ =
            some ⟨some 3, (none, none), mkE [] [] acc []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkE, List.head?_nil,
            Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1; funext k; fin_cases k <;> simp
        rw [List.length_nil, Nat.mul_zero, List.replicate_zero, List.nil_append]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b bL ih =>
        intro acc
        have hs : tm.step ⟨some 2, (none, none), mkE [] (b :: bL) acc []⟩ =
            some ⟨some 2, (none, none), mkE [] bL (false :: false :: acc) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkE, List.head?_cons,
            Option.isSome_some, cond_true, List.tail_cons]
          congr 1; congr 1; funext k; fin_cases k <;> simp
        have hrest := ih (false :: false :: acc)
        have hrep : List.replicate (2 * bL.length) false ++ false :: false :: acc =
            List.replicate (2 * (b :: bL).length) false ++ acc := by
          have h2 : 2 * (bL.length + 1) = (2 * bL.length + 1) + 1 := by omega
          simp only [List.length_cons, h2, List.replicate_succ', List.append_assoc, List.cons_append,
            List.nil_append]
        rw [hrep] at hrest
        exact evalsToInTime_step hs hrest
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 7 * Polynomial.X + Polynomial.C 4
    outputsFun := fun z => by
      let bL := (unpairBits z).1
      let y := (unpairBits z).2
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun z) =
          ⟨some 0, (none, none), Function.update (Function.update (fun _ => []) 1 []) 0 z⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (encodeZ bL.length y)) =
          ⟨none, (none, none),
            Function.update (Function.update (fun _ => []) 3 (encodeZ bL.length y)) 2 []⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hp1 := evalsToInTime_unpair tm.m 0 1 (by decide) 0 (some 1) rfl z [] (fun _ => [])
      simp only [List.append_nil] at hp1
      have hm1 : Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 1 bL.reverse) 0 y =
          mkE y bL.reverse [] [] := by
        funext k; fin_cases k <;> simp [mkE]
      rw [hm1] at hp1
      have hp2 := henc y bL.reverse []
      simp only [List.append_nil] at hp2
      have hp3 := hpad (bL.reverse.drop y.length) (encodeChunk y).reverse
      have hm3 : mkE [] [] (List.replicate (2 * (bL.reverse.drop y.length).length) false ++
            (encodeChunk y).reverse) [] =
          Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 3 []) 2
            (encodeZ bL.length y).reverse := by
        funext k; fin_cases k <;> simp [mkE, encodeZ]
      rw [hm3] at hp3
      have hp4 := evalsToInTime_revMove tm.m 2 3 (by decide) 3 none rfl
        (encodeZ bL.length y).reverse [] (fun _ => [])
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp4
      have hchain := evalsTrans (evalsTrans (evalsTrans hp1 hp2) hp3) hp4
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      have hb : bL.length ≤ z.length := unpairBits_fst_length_le z
      have hy : y.length ≤ z.length := unpairBits_snd_length_le z
      have hez : (encodeZ bL.length y).length = 2 * y.length + 2 * (bL.length - y.length) := by
        simp [encodeZ, encodeChunk_length]
      simp only [List.length_drop, List.length_reverse, hez, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, id_eq]
      dsimp only [bL, y] at hb hy ⊢
      omega }⟩

/-- Padded slicing: given `z` representing `((l, startU), lenU)`, output
`List.ofFn fun a : Fin lenU.length => l.getD (startU.length + a.1) false`. -/
theorem isRawPolyFun_slicePad :
    IsRawPolyFun (fun z =>
      let u1 := (unpairBits z).1
      let len := (unpairBits z).2.length
      let l := (unpairBits u1).1
      let start := (unpairBits u1).2.length
      List.ofFn fun a : Fin len => l.getD (start + a.1) false) := by
  -- Stacks (Fin 7): 0 = inp/lenU, 1 = u1Rev, 2 = u1Fwd/startU, 3 = lRev, 4 = lFwd, 5 = scr, 6 = out.
  let tm : FinTM2 :=
    { K := Fin 7
      k₀ := 0
      k₁ := 6
      Γ := fun _ => Bool
      Λ := Fin 8
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 => stmtUnpair 0 1 0 (some 1)
        | 1 => stmtRevMove 1 2 1 (some 2)
        | 2 => stmtUnpair 2 3 2 (some 3)
        | 3 => stmtRevMove 3 4 3 (some 4)
        | 4 =>
            .pop 2 (fun _ o => (o, none))
              (.branch (fun v => v.1.isSome)
                (.pop 4 (fun _ _ => (none, none)) (.goto fun _ => 4))
                (.load (fun _ => (none, none)) (.goto fun _ => 5)))
        | 5 =>
            .pop 0 (fun _ o => (o, none))
              (.branch (fun v => v.1.isSome)
                (.pop 4 (fun _ o2 => (none, o2))
                  (.push 5 (fun v => v.2.getD false)
                    (.load (fun _ => (none, none)) (.goto fun _ => 5))))
                (.load (fun _ => (none, none)) (.goto fun _ => 6)))
        | 6 => stmtDrain 4 6 (some 7)
        | 7 => stmtRevMove 5 6 7 none }
  let mkS (s0 s1 s2 s3 s4 s5 s6 : List Bool) : Fin 7 → List Bool
    | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3 | 4 => s4 | 5 => s5 | 6 => s6
  have hskip : ∀ (st l lenU : List Bool),
      EvalsToInTime tm.step
        ⟨some 4, (none, none), mkS lenU [] st [] l [] []⟩
        (some ⟨some 5, (none, none), mkS lenU [] [] [] (l.drop st.length) [] []⟩)
        (st.length + 1) := by
    intro st
    induction st with
    | nil =>
        intro l lenU
        have hs : tm.step ⟨some 4, (none, none), mkS lenU [] [] [] l [] []⟩ =
            some ⟨some 5, (none, none), mkS lenU [] [] [] l [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil,
            Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1; funext k; fin_cases k <;> simp
        rw [List.length_nil, List.drop_zero]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b st ih =>
        intro l lenU
        have hs : tm.step ⟨some 4, (none, none), mkS lenU [] (b :: st) [] l [] []⟩ =
            some ⟨some 4, (none, none), mkS lenU [] st [] l.tail [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons,
            Option.isSome_some, cond_true, List.tail_cons]
          congr 1; congr 1; funext k; fin_cases k <;> simp
        have hrest := ih l.tail lenU
        have hd : l.tail.drop st.length = l.drop (b :: st).length := by cases l <;> simp
        rw [hd] at hrest
        exact evalsToInTime_step hs hrest
  have htake : ∀ (lenU l acc : List Bool),
      EvalsToInTime tm.step
        ⟨some 5, (none, none), mkS lenU [] [] [] l acc []⟩
        (some ⟨some 6, (none, none),
          mkS [] [] [] [] (l.drop lenU.length)
            ((List.ofFn fun a : Fin lenU.length => l.getD a.1 false).reverse ++ acc) []⟩)
        (lenU.length + 1) := by
    intro lenU
    induction lenU with
    | nil =>
        intro l acc
        have hs : tm.step ⟨some 5, (none, none), mkS [] [] [] [] l acc []⟩ =
            some ⟨some 6, (none, none), mkS [] [] [] [] l acc []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil,
            Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1; funext k; fin_cases k <;> simp
        rw [List.length_nil, List.drop_zero, List.ofFn_zero, List.reverse_nil, List.nil_append]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b lenU ih =>
        intro l acc
        have hs : tm.step ⟨some 5, (none, none), mkS (b :: lenU) [] [] [] l acc []⟩ =
            some ⟨some 5, (none, none), mkS lenU [] [] [] l.tail (l.getD 0 false :: acc) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons,
            Option.isSome_some, cond_true, List.tail_cons]
          have h0 : l.head?.getD false = l.getD 0 false := by cases l <;> rfl
          congr 1; congr 1; funext k; fin_cases k <;> simp [h0]
        have hrest := ih l.tail (l.getD 0 false :: acc)
        have hd : l.tail.drop lenU.length = l.drop (b :: lenU).length := by cases l <;> simp
        have hof : (List.ofFn fun a : Fin lenU.length => l.tail.getD a.1 false).reverse ++
              l.getD 0 false :: acc =
            (List.ofFn fun a : Fin (b :: lenU).length => l.getD a.1 false).reverse ++ acc := by
          have hcons : (List.ofFn fun a : Fin (b :: lenU).length => l.getD a.1 false) =
              l.getD 0 false :: List.ofFn fun a : Fin lenU.length => l.tail.getD a.1 false := by
            rw [List.length_cons, List.ofFn_succ]
            congr 1
            apply List.ext_getElem (by simp)
            intro i hi₁ hi₂
            simp only [List.getElem_ofFn, Fin.val_succ]
            cases l <;> simp
          rw [hcons, List.reverse_cons, List.append_assoc, List.singleton_append]
        rw [hd, hof] at hrest
        exact evalsToInTime_step hs hrest
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 8 * Polynomial.X + Polynomial.C 8
    outputsFun := fun z => by
      let u1 := (unpairBits z).1
      let lenU := (unpairBits z).2
      let l := (unpairBits u1).1
      let st := (unpairBits u1).2
      let res : List Bool := List.ofFn fun a : Fin lenU.length => l.getD (st.length + a.1) false
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun z) =
          ⟨some 0, (none, none), Function.update (Function.update (fun _ => []) 1 []) 0 z⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun res) =
          ⟨none, (none, none), Function.update (Function.update (fun _ => []) 6 res) 5 []⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hp1 := evalsToInTime_unpair tm.m 0 1 (by decide) 0 (some 1) rfl z [] (fun _ => [])
      simp only [List.append_nil] at hp1
      have hm1 : Function.update (Function.update (fun _ : Fin 7 => ([] : List Bool)) 1 u1.reverse) 0 lenU =
          Function.update (Function.update (Function.update (fun _ : Fin 7 => ([] : List Bool))
            0 lenU) 2 []) 1 u1.reverse := by
        funext k; fin_cases k <;> simp
      rw [hm1] at hp1
      have hp2 := evalsToInTime_revMove tm.m 1 2 (by decide) 1 (some 2) rfl u1.reverse []
        (Function.update (fun _ => []) 0 lenU)
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp2
      have hm2 : Function.update (Function.update (Function.update (fun _ : Fin 7 => ([] : List Bool))
            0 lenU) 2 u1) 1 [] =
          Function.update (Function.update (Function.update (fun _ : Fin 7 => ([] : List Bool))
            0 lenU) 3 []) 2 u1 := by
        funext k; fin_cases k <;> simp
      rw [hm2] at hp2
      have hp3 := evalsToInTime_unpair tm.m 2 3 (by decide) 2 (some 3) rfl u1 []
        (Function.update (fun _ => []) 0 lenU)
      simp only [List.append_nil] at hp3
      have hm3 : Function.update (Function.update (Function.update (fun _ : Fin 7 => ([] : List Bool))
            0 lenU) 3 l.reverse) 2 st =
          Function.update (Function.update (Function.update (Function.update
            (fun _ : Fin 7 => ([] : List Bool)) 0 lenU) 2 st) 4 []) 3 l.reverse := by
        funext k; fin_cases k <;> simp
      rw [hm3] at hp3
      have hp4 := evalsToInTime_revMove tm.m 3 4 (by decide) 3 (some 4) rfl l.reverse []
        (Function.update (Function.update (fun _ => []) 0 lenU) 2 st)
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp4
      have hm4 : Function.update (Function.update (Function.update (Function.update
            (fun _ : Fin 7 => ([] : List Bool)) 0 lenU) 2 st) 4 l) 3 [] =
          mkS lenU [] st [] l [] [] := by
        funext k; fin_cases k <;> simp [mkS]
      rw [hm4] at hp4
      have hp5 := hskip st l lenU
      have hp6 := htake lenU (l.drop st.length) []
      simp only [List.append_nil] at hp6
      have hresEq : (List.ofFn fun a : Fin lenU.length => (l.drop st.length).getD a.1 false) = res := by
        apply List.ext_getElem (by simp [res])
        intro i hi₁ hi₂
        simp [res, List.getD_eq_getElem?_getD, List.getElem?_drop]
      rw [hresEq] at hp6
      have hm6 : mkS [] [] [] [] ((l.drop st.length).drop lenU.length) res.reverse [] =
          Function.update (Function.update (fun _ : Fin 7 => ([] : List Bool)) 5 res.reverse)
            4 ((l.drop st.length).drop lenU.length) := by
        funext k; fin_cases k <;> simp [mkS]
      rw [hm6] at hp6
      have hp7 := evalsToInTime_drain tm.m 4 6 (some 7) rfl
        ((l.drop st.length).drop lenU.length) (Function.update (fun _ => []) 5 res.reverse)
      have hm7 : Function.update (Function.update (fun _ : Fin 7 => ([] : List Bool)) 5 res.reverse) 4 [] =
          Function.update (Function.update (fun _ : Fin 7 => ([] : List Bool)) 6 []) 5 res.reverse := by
        funext k; fin_cases k <;> simp
      rw [hm7] at hp7
      have hp8 := evalsToInTime_revMove tm.m 5 6 (by decide) 7 none rfl res.reverse [] (fun _ => [])
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp8
      have hchain := evalsTrans (evalsTrans (evalsTrans (evalsTrans
        (evalsTrans (evalsTrans (evalsTrans hp1 hp2) hp3) hp4) hp5) hp6) hp7) hp8
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      have hu1 : u1.length ≤ z.length := unpairBits_fst_length_le z
      have hlen : lenU.length ≤ z.length := unpairBits_snd_length_le z
      have hl : l.length ≤ u1.length := unpairBits_fst_length_le u1
      have hst : st.length ≤ u1.length := unpairBits_snd_length_le u1
      have hresLen : res.length = lenU.length := by simp [res]
      simp only [List.length_drop, hresLen, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, id_eq]
      dsimp only [u1, lenU, l, st] at hu1 hlen hl hst ⊢
      omega }⟩

/-- Bitwise XOR of two paired bitstrings `List.zipWith xor (unpairBits z).1 (unpairBits z).2`. -/
theorem isRawPolyFun_listXor :
    IsRawPolyFun (fun z => List.zipWith xor (unpairBits z).1 (unpairBits z).2) := by
  let tm : FinTM2 :=
    { K := Fin 5
      k₀ := 0
      k₁ := 4
      Γ := fun _ => Bool
      Λ := Fin 6
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 => stmtUnpair 0 1 0 (some 1)
        | 1 => stmtRevMove 1 2 1 (some 2)
        | 2 =>
            .pop 2 (fun _ o1 => (o1, none))
              (.branch (fun v => v.1.isSome)
                (.pop 0 (fun v o2 => (v.1, o2))
                  (.branch (fun v => v.2.isSome)
                    (.push 3 (fun v => xor (v.1.getD false) (v.2.getD false))
                      (.load (fun _ => (none, none)) (.goto fun _ => 2)))
                    (.load (fun _ => (none, none)) (.goto fun _ => 3))))
                (.load (fun _ => (none, none)) (.goto fun _ => 4)))
        | 3 => stmtDrain 2 3 (some 5)
        | 4 => stmtDrain 0 4 (some 5)
        | 5 => stmtRevMove 3 4 5 none }
  let mkX (s0 s1 s2 s3 s4 : List Bool) : Fin 5 → List Bool
    | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3 | 4 => s4
  have hzip : ∀ (a b acc : List Bool),
      EvalsToInTime tm.step
        ⟨some 2, (none, none), mkX b [] a acc []⟩
        (some ⟨some 5, (none, none),
          Function.update (Function.update (fun _ => []) 4 []) 3
            ((List.zipWith xor a b).reverse ++ acc)⟩)
        (a.length + b.length + 2) := by
    intro a
    induction a with
    | nil =>
        intro b acc
        have hs : tm.step ⟨some 2, (none, none), mkX b [] [] acc []⟩ =
            some ⟨some 4, (none, none),
              Function.update (Function.update (fun _ => []) 3 acc) 0 b⟩ := by
          simp [FinTM2.step, TM2.step, tm, TM2.stepAux, mkX]
          congr 1; congr 1; funext k; fin_cases k <;> simp
        have hp1 : EvalsToInTime tm.step _ _ 1 := evalsToInTime_step hs (EvalsToInTime.refl _ _)
        have hp2 := evalsToInTime_drain tm.m 0 4 (some 5) rfl b (Function.update (fun _ => []) 3 acc)
        have hch := evalsTrans hp1 hp2
        have hm : Function.update (Function.update (fun _ : Fin 5 => ([] : List Bool)) 3 acc) 0 [] =
            Function.update (Function.update (fun _ : Fin 5 => ([] : List Bool)) 4 []) 3
              ((List.zipWith xor [] b).reverse ++ acc) := by
          funext k; fin_cases k <;> simp
        rw [hm] at hch
        refine evalsToInTime_mono hch ?_
        simp; omega
    | cons x xs ih =>
        intro b acc
        cases b with
        | nil =>
            have hs : tm.step ⟨some 2, (none, none), mkX [] [] (x :: xs) acc []⟩ =
                some ⟨some 3, (none, none),
                  Function.update (Function.update (fun _ => []) 3 acc) 2 xs⟩ := by
              simp [FinTM2.step, TM2.step, tm, TM2.stepAux, mkX]
              congr 1; congr 1; funext k; fin_cases k <;> simp
            have hp1 : EvalsToInTime tm.step _ _ 1 := evalsToInTime_step hs (EvalsToInTime.refl _ _)
            have hp2 := evalsToInTime_drain tm.m 2 3 (some 5) rfl xs (Function.update (fun _ => []) 3 acc)
            have hch := evalsTrans hp1 hp2
            have hm : Function.update (Function.update (fun _ : Fin 5 => ([] : List Bool)) 3 acc) 2 [] =
                Function.update (Function.update (fun _ : Fin 5 => ([] : List Bool)) 4 []) 3
                  ((List.zipWith xor (x :: xs) []).reverse ++ acc) := by
              funext k; fin_cases k <;> simp
            rw [hm] at hch
            refine evalsToInTime_mono hch ?_
            simp; omega
        | cons y ys =>
            have hs : tm.step ⟨some 2, (none, none), mkX (y :: ys) [] (x :: xs) acc []⟩ =
                some ⟨some 2, (none, none), mkX ys [] xs (xor x y :: acc) []⟩ := by
              simp [FinTM2.step, TM2.step, tm, TM2.stepAux, mkX]
              congr 1; congr 1; funext k; fin_cases k <;> simp
            have hrest := ih ys (xor x y :: acc)
            have hrev : (List.zipWith xor xs ys).reverse ++ xor x y :: acc =
                (List.zipWith xor (x :: xs) (y :: ys)).reverse ++ acc := by
              simp
            rw [hrev] at hrest
            refine evalsToInTime_mono (evalsToInTime_step hs hrest) ?_
            simp; omega
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 5 * Polynomial.X + Polynomial.C 5
    outputsFun := fun z => by
      let x := (unpairBits z).1
      let y := (unpairBits z).2
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun z) =
          ⟨some 0, (none, none), Function.update (Function.update (fun _ => []) 1 []) 0 z⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (List.zipWith xor x y)) =
          ⟨none, (none, none),
            Function.update (Function.update (fun _ => []) 4 (List.zipWith xor x y)) 3 []⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hp1 := evalsToInTime_unpair tm.m 0 1 (by decide) 0 (some 1) rfl z [] (fun _ => [])
      simp only [List.append_nil] at hp1
      have hm1 : Function.update (Function.update (fun _ : Fin 5 => ([] : List Bool)) 1 x.reverse) 0 y =
          Function.update (Function.update (Function.update (fun _ : Fin 5 => ([] : List Bool))
            0 y) 2 []) 1 x.reverse := by
        funext k; fin_cases k <;> simp
      rw [hm1] at hp1
      have hp2 := evalsToInTime_revMove tm.m 1 2 (by decide) 1 (some 2) rfl x.reverse []
        (Function.update (fun _ => []) 0 y)
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp2
      have hm2 : Function.update (Function.update (Function.update (fun _ : Fin 5 => ([] : List Bool))
            0 y) 2 x) 1 [] = mkX y [] x [] [] := by
        funext k; fin_cases k <;> simp [mkX]
      rw [hm2] at hp2
      have hp3 := hzip x y []
      simp only [List.append_nil] at hp3
      have hp4 := evalsToInTime_revMove tm.m 3 4 (by decide) 5 none rfl
        (List.zipWith xor x y).reverse [] (fun _ => [])
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp4
      have hchain := evalsTrans (evalsTrans (evalsTrans hp1 hp2) hp3) hp4
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      have hx : x.length ≤ z.length := unpairBits_fst_length_le z
      have hy : y.length ≤ z.length := unpairBits_snd_length_le z
      have hzlen : (List.zipWith xor x y).length ≤ x.length := by simp
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, id_eq]
      dsimp only [x, y] at hx hy hzlen ⊢
      omega }⟩

end LeafPrimitives

/-!
## Section 5: Compositional Closure Proofs and `concretePolyPredClass`

Using the two subroutine combinators (`raw_onSnd_fun`, `raw_bitLoop_fun`) and the leaf primitives
from Section 4, we discharge every remaining field of `PolyPredClass` compositionally — including
polynomial evaluation in unary, polynomial length comparisons, bounded threshold counting,
adaptive bit loops, `lautemannXorSlice`, `klPrefixQuery`, and the Circuit Value Problem `cvpEval`
— and assemble `concretePolyPredClass`.
-/

section ConcretePolyPredClass

/-- Boolean disjunction `L₁ x || L₂ x` is raw polynomial-time. -/
theorem isRawPolyLang_or {L₁ L₂ : List Bool → Bool}
    (h₁ : IsRawPolyLang L₁) (h₂ : IsRawPolyLang L₂) :
    IsRawPolyLang (fun x => L₁ x || L₂ x) := by
  have hEq : (fun x => L₁ x || L₂ x) = (fun x => !(!L₁ x && !L₂ x)) := by
    funext x; cases L₁ x <;> cases L₂ x <;> rfl
  rw [hEq]
  exact isRawPolyLang_not (isRawPolyLang_and (isRawPolyLang_not h₁) (isRawPolyLang_not h₂))

/-- Boolean conditional `if C x then L₁ x else L₂ x` is raw polynomial-time. -/
theorem isRawPolyLang_ite {C L₁ L₂ : List Bool → Bool}
    (hC : IsRawPolyLang C) (h₁ : IsRawPolyLang L₁) (h₂ : IsRawPolyLang L₂) :
    IsRawPolyLang (fun x => if C x then L₁ x else L₂ x) := by
  have hEq : (fun x => if C x then L₁ x else L₂ x) =
      (fun x => (C x && L₁ x) || (!C x && L₂ x)) := by
    funext x; cases C x <;> cases L₁ x <;> cases L₂ x <;> rfl
  rw [hEq]
  exact isRawPolyLang_or (isRawPolyLang_and hC h₁) (isRawPolyLang_and (isRawPolyLang_not hC) h₂)

private theorem isRawPolyFun_congr {f g : List Bool → List Bool} (hf : IsRawPolyFun f)
    (h : ∀ x, f x = g x) : IsRawPolyFun g := by
  rwa [show g = f from funext fun x => (h x).symm]

private theorem isRawPolyLang_congr {L₁ L₂ : List Bool → Bool} (h₁ : IsRawPolyLang L₁)
    (h : ∀ x, L₁ x = L₂ x) : IsRawPolyLang L₂ := by
  rwa [show L₂ = L₁ from funext fun x => (h x).symm]

private theorem isRawPolyFun_unaryMul_of {f g : List Bool → List Bool}
    (hf : IsRawPolyFun f) (hg : IsRawPolyFun g) :
    IsRawPolyFun (fun z => List.replicate ((f z).length * (g z).length) false) :=
  isRawPolyFun_congr (isRawPolyFun_comp isRawPolyFun_unaryMul (isRawPolyFun_pair hf hg))
    (fun z => by simp)

private theorem isRawPolyFun_unaryMin_of {f g : List Bool → List Bool}
    (hf : IsRawPolyFun f) (hg : IsRawPolyFun g) :
    IsRawPolyFun (fun z => List.replicate (min (f z).length (g z).length) false) :=
  isRawPolyFun_congr (isRawPolyFun_comp isRawPolyFun_unaryMin (isRawPolyFun_pair hf hg))
    (fun z => by simp)

private theorem isRawPolyFun_countTrue_of {f : List Bool → List Bool} (hf : IsRawPolyFun f) :
    IsRawPolyFun (fun z => List.replicate ((f z).count true) false) :=
  isRawPolyFun_comp isRawPolyFun_countTrue hf

/-- Unary evaluation of any `ℕ`-coefficient polynomial `p` on input length is raw polynomial-time. -/
theorem isRawPolyFun_evalPoly (p : Polynomial ℕ) :
    IsRawPolyFun (fun x => List.replicate (p.eval x.length) false) := by
  have hpow : ∀ n : ℕ, IsRawPolyFun (fun x => List.replicate (x.length ^ n) false) := by
    intro n
    induction n with
    | zero =>
        simpa using isRawPolyFun_const [false]
    | succ n ih =>
        exact isRawPolyFun_congr (isRawPolyFun_unaryMul_of ih isRawPolyFun_toUnaryLen)
          (fun x => by simp [pow_succ])
  refine Polynomial.induction_on' p ?_ ?_
  · intro p q ihp ihq
    exact isRawPolyFun_congr (isRawPolyFun_append ihp ihq)
      (fun x => by rw [Polynomial.eval_add, List.replicate_add])
  · intro n a
    exact isRawPolyFun_congr
      (isRawPolyFun_unaryMul_of (isRawPolyFun_const (List.replicate a false)) (hpow n))
      (fun x => by simp [Polynomial.eval_monomial])

private theorem isRawPolyFun_evalPoly_of (p : Polynomial ℕ) {f : List Bool → List Bool}
    (hf : IsRawPolyFun f) :
    IsRawPolyFun (fun z => List.replicate (p.eval (f z).length) false) :=
  isRawPolyFun_comp (isRawPolyFun_evalPoly p) hf

/-- Polynomial length comparison `(f z).length ≤ p.eval (g z).length` is raw polynomial-time. -/
theorem isRawPolyLang_len_le_poly {f g : List Bool → List Bool} (p : Polynomial ℕ)
    (hf : IsRawPolyFun f) (hg : IsRawPolyFun g) :
    IsRawPolyLang (fun z => decide ((f z).length ≤ p.eval (g z).length)) :=
  isRawPolyLang_congr
    (isRawPolyLang_comp isRawPolyLang_unaryLe (isRawPolyFun_pair hf (isRawPolyFun_evalPoly_of p hg)))
    (fun z => by simp)

/-- Adaptive polynomial-time bit-accumulation loop is raw polynomial-time. -/
theorem isRawPolyFun_bitLoop {stepBit : List Bool → Bool} {g : List Bool → List Bool}
    (q : Polynomial ℕ) (hStep : IsRawPolyLang stepBit) (hg : IsRawPolyFun g) :
    IsRawPolyFun (fun u => bitLoop stepBit (q.eval (g u).length) u) :=
  isRawPolyFun_congr
    (isRawPolyFun_comp (raw_bitLoop_fun hStep)
      (isRawPolyFun_pair isRawPolyFun_id (isRawPolyFun_evalPoly_of q hg)))
    (fun u => by simp)

private lemma count_true_bitLoop_eq_card (P : List Bool → Bool) (N : ℕ) (u : List Bool) :
    (bitLoop (fun w => P (pairBits (unpairBits w).1 (List.replicate (unpairBits w).2.length false)))
        N u).count true =
      (Finset.univ.filter fun i : Fin N =>
        P (pairBits u (List.replicate i.1 false)) = true).card := by
  induction N with
  | zero =>
      simp [bitLoop]
  | succ N ih =>
      simp only [bitLoop, List.count_append, ih, unpairBits_pairBits, bitLoop_length]
      conv_rhs => rw [Finset.card_filter, Fin.sum_univ_castSucc, ← Finset.card_filter]
      simp only [Fin.val_castSucc, Fin.val_last]
      congr 1
      have h1 : ∀ b : Bool, List.count true [b] = if b = true then 1 else 0 := fun b => by
        cases b <;> rfl
      exact h1 _

/-- Polynomial-bounded threshold counting is raw polynomial-time. -/
theorem isRawPolyLang_bounded_threshold {P : List Bool → Bool} {g : List Bool → List Bool}
    (q thresh : Polynomial ℕ) (hP : IsRawPolyLang P) (hg : IsRawPolyFun g) :
    IsRawPolyLang (fun u => decide (thresh.eval (g u).length <
      (Finset.univ.filter fun i : Fin (q.eval (g u).length) =>
        P (pairBits u (List.replicate i.1 false)) = true).card)) := by
  let stepBit : List Bool → Bool := fun w =>
    P (pairBits (unpairBits w).1 (List.replicate (unpairBits w).2.length false))
  have hStep : IsRawPolyLang stepBit :=
    isRawPolyLang_comp hP
      (isRawPolyFun_pair isRawPolyFun_fst_unpair
        (isRawPolyFun_comp isRawPolyFun_toUnaryLen isRawPolyFun_snd_unpair))
  have hLoop := isRawPolyFun_bitLoop q hStep hg
  have hCnt := isRawPolyFun_countTrue_of hLoop
  have hLe : IsRawPolyLang (fun u => decide (
      (bitLoop stepBit (q.eval (g u).length) u).count true ≤ thresh.eval (g u).length)) :=
    isRawPolyLang_congr
      (isRawPolyLang_comp isRawPolyLang_unaryLe
        (isRawPolyFun_pair hCnt (isRawPolyFun_evalPoly_of thresh hg)))
      (fun u => by simp)
  refine isRawPolyLang_congr (isRawPolyLang_not hLe) (fun u => ?_)
  dsimp only [complLang, stepBit]
  rw [count_true_bitLoop_eq_card]
  by_cases hlt : thresh.eval (g u).length <
      (Finset.univ.filter fun i : Fin (q.eval (g u).length) =>
        P (pairBits u (List.replicate i.1 false)) = true).card
  · have hnot : ¬ ((Finset.univ.filter fun i : Fin (q.eval (g u).length) =>
        P (pairBits u (List.replicate i.1 false)) = true).card ≤ thresh.eval (g u).length) := by
      omega
    simp [hlt, hnot]
  · have hle' : (Finset.univ.filter fun i : Fin (q.eval (g u).length) =>
        P (pairBits u (List.replicate i.1 false)) = true).card ≤ thresh.eval (g u).length := by
      omega
    simp [hlt, hle']

private theorem isRawPolyFun_slicePad_of' {fl fs flen : List Bool → List Bool}
    (hl : IsRawPolyFun fl) (hs : IsRawPolyFun fs) (hlen : IsRawPolyFun flen) :
    IsRawPolyFun (fun z =>
      List.ofFn fun a : Fin (flen z).length => (fl z).getD ((fs z).length + a.1) false) :=
  isRawPolyFun_congr
    (isRawPolyFun_comp isRawPolyFun_slicePad (isRawPolyFun_pair (isRawPolyFun_pair hl hs) hlen))
    (fun z => by simp)

private theorem isRawPolyLang_getD_of {fl fi : List Bool → List Bool}
    (hl : IsRawPolyFun fl) (hi : IsRawPolyFun fi) :
    IsRawPolyLang (fun z => (fl z).getD (fi z).length false) :=
  isRawPolyLang_congr
    (isRawPolyLang_comp isRawPolyLang_head_bit
      (isRawPolyFun_slicePad_of' hl hi (isRawPolyFun_const [false])))
    (fun z => by simp [List.getD_eq_getElem?_getD])

private theorem isRawPolyFun_encodeZ_of {fb fy : List Bool → List Bool}
    (hb : IsRawPolyFun fb) (hy : IsRawPolyFun fy) :
    IsRawPolyFun (fun z => encodeZ (fb z).length (fy z)) :=
  isRawPolyFun_congr
    (isRawPolyFun_comp isRawPolyFun_encodeZ (isRawPolyFun_pair hb hy))
    (fun z => by simp)

private theorem isRawPolyFun_listXor_of {f g : List Bool → List Bool}
    (hf : IsRawPolyFun f) (hg : IsRawPolyFun g) :
    IsRawPolyFun (fun z => List.zipWith xor (f z) (g z)) :=
  isRawPolyFun_congr
    (isRawPolyFun_comp isRawPolyFun_listXor (isRawPolyFun_pair hf hg))
    (fun z => by simp)

/-- `lautemannXorSlice p` is raw polynomial-time. -/
theorem isRawPolyFun_lautemannXorSlice (p : Polynomial ℕ) :
    IsRawPolyFun (lautemannXorSlice p) := by
  let fU3 : List Bool → List Bool := fun u => (unpairBits u).1
  let fIdxJ : List Bool → List Bool := fun u => (unpairBits u).2
  let fU2 : List Bool → List Bool := fun u => (unpairBits (fU3 u)).1
  let fIdxI : List Bool → List Bool := fun u => (unpairBits (fU3 u)).2
  let fU1 : List Bool → List Bool := fun u => (unpairBits (fU2 u)).1
  let fRand : List Bool → List Bool := fun u => (unpairBits (fU2 u)).2
  let fX : List Bool → List Bool := fun u => (unpairBits (fU1 u)).1
  let fShifts : List Bool → List Bool := fun u => (unpairBits (fU1 u)).2
  have hfU3 : IsRawPolyFun fU3 := isRawPolyFun_fst_unpair
  have hfIdxJ : IsRawPolyFun fIdxJ := isRawPolyFun_snd_unpair
  have hfU2 : IsRawPolyFun fU2 := isRawPolyFun_comp isRawPolyFun_fst_unpair hfU3
  have hfIdxI : IsRawPolyFun fIdxI := isRawPolyFun_comp isRawPolyFun_snd_unpair hfU3
  have hfU1 : IsRawPolyFun fU1 := isRawPolyFun_comp isRawPolyFun_fst_unpair hfU2
  have hfRand : IsRawPolyFun fRand := isRawPolyFun_comp isRawPolyFun_snd_unpair hfU2
  have hfX : IsRawPolyFun fX := isRawPolyFun_comp isRawPolyFun_fst_unpair hfU1
  have hfShifts : IsRawPolyFun fShifts := isRawPolyFun_comp isRawPolyFun_snd_unpair hfU1
  have hfR := isRawPolyFun_evalPoly_of p hfX
  have hfM := isRawPolyFun_evalPoly_of (lautemannMPoly p) hfX
  have hfJR := isRawPolyFun_unaryMul_of hfIdxJ hfR
  have hfIM := isRawPolyFun_unaryMul_of hfIdxI hfM
  have hfIMJR := isRawPolyFun_append hfIM hfJR
  have hfSliceRand := isRawPolyFun_slicePad_of' hfRand hfJR hfR
  have hfSliceShifts := isRawPolyFun_slicePad_of' hfShifts hfIMJR hfR
  have hfXor := isRawPolyFun_listXor_of hfSliceRand hfSliceShifts
  refine isRawPolyFun_congr (isRawPolyFun_pair hfX hfXor) (fun u => ?_)
  dsimp only [lautemannXorSlice, fX, fShifts, fRand, fIdxI, fIdxJ, fU1, fU2, fU3]
  congr 1
  apply List.ext_getElem
  · simp
  · intro a ha₁ ha₂
    simp only [List.getElem_zipWith, List.getElem_ofFn, List.length_replicate, List.length_append,
      lautemannMPoly_eval, Fin.val_cast]

/-- `klPrefixQuery p₁ p₂` is raw polynomial-time. -/
theorem isRawPolyFun_klPrefixQuery (p₁ p₂ : Polynomial ℕ) :
    IsRawPolyFun (klPrefixQuery p₁ p₂) := by
  let fU2 : List Bool → List Bool := fun u => (unpairBits u).1
  let fAcc : List Bool → List Bool := fun u => (unpairBits u).2
  let fU1 : List Bool → List Bool := fun u => (unpairBits (fU2 u)).1
  let fY : List Bool → List Bool := fun u => (unpairBits (fU2 u)).2
  let fX : List Bool → List Bool := fun u => (unpairBits (fU1 u)).1
  have hfU2 : IsRawPolyFun fU2 := isRawPolyFun_fst_unpair
  have hfAcc : IsRawPolyFun fAcc := isRawPolyFun_snd_unpair
  have hfU1 : IsRawPolyFun fU1 := isRawPolyFun_comp isRawPolyFun_fst_unpair hfU2
  have hfY : IsRawPolyFun fY := isRawPolyFun_comp isRawPolyFun_snd_unpair hfU2
  have hfX : IsRawPolyFun fX := isRawPolyFun_comp isRawPolyFun_fst_unpair hfU1
  have hfP1 := isRawPolyFun_evalPoly_of p₁ hfX
  have hfTwoQ := isRawPolyFun_evalPoly_of (Polynomial.C 2 * klWitnessBoundPoly p₁ p₂) hfX
  have hfEncY := isRawPolyFun_encodeZ_of hfP1 hfY
  have hfEncAcc := isRawPolyFun_encodeZ_of hfTwoQ (isRawPolyFun_append hfAcc (isRawPolyFun_const [true]))
  refine isRawPolyFun_congr (isRawPolyFun_pair (isRawPolyFun_pair hfX hfEncY) hfEncAcc) (fun u => ?_)
  dsimp only [klPrefixQuery, fX, fY, fAcc, fU1, fU2]
  simp only [List.length_replicate, Polynomial.eval_mul, Polynomial.eval_C]

/-! ### Circuit Value Problem (`cvpEval`) via `raw_bitLoop_fun` -/

private lemma count_true_ofFn_getD_eq_drop_take (l : List Bool) (start len : ℕ) :
    (List.ofFn fun a : Fin len => l.getD (start + a.1) false).count true =
      ((l.drop start).take len).count true := by
  have hEq : (List.ofFn fun a : Fin len => l.getD (start + a.1) false) =
      (l.drop start).take len ++ List.replicate (len - ((l.drop start).take len).length) false := by
    apply List.ext_getElem
    · simp only [List.length_ofFn, List.length_append, List.length_replicate, List.length_take,
        List.length_drop]
      omega
    · intro i hi₁ hi₂
      simp only [List.length_ofFn] at hi₁
      simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD]
      by_cases hlt : i < ((l.drop start).take len).length
      · rw [List.getElem_append_left hlt]
        have hlt' : start + i < l.length := by
          simp only [List.length_take, List.length_drop] at hlt
          omega
        simp [List.getElem?_eq_getElem hlt', List.getElem_take, List.getElem_drop]
      · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
        simp only [List.getElem_replicate]
        have hge : l.length ≤ start + i := by
          simp only [List.length_take, List.length_drop] at hlt
          omega
        simp [List.getElem?_eq_none hge]
  rw [hEq, List.count_append, List.count_replicate]
  simp

private lemma take_drop_take_of_add_le (l : List Bool) (start a W G : ℕ) (h : a + W ≤ G) :
    (((l.drop start).take G).drop a).take W = (l.drop (start + a)).take W := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < W
  · have hai : a + i < G := by omega
    simp [List.getElem?_take_of_lt hi, List.getElem?_drop, List.getElem?_take_of_lt hai,
      Nat.add_assoc]
  · simp [hi]

/-- One-gate evaluation step for `cvpEval` inside `bitLoop`. -/
private def cvpStepBit (mPoly sPoly : Polynomial ℕ) (w : List Bool) : Bool :=
  let u := (unpairBits w).1
  let acc := (unpairBits w).2
  let u1 := (unpairBits u).1
  let tag := (unpairBits u).2
  let encD := (unpairBits u1).1
  let inp := (unpairBits u1).2
  let m := mPoly.eval tag.length
  let s := sPoly.eval tag.length
  let W := m + s
  let G := 3 + 2 * W
  let off := acc.length * G
  let wires := (List.ofFn fun a : Fin m => inp.getD a.1 false) ++ acc
  let maxIdx := wires.tail.length
  let b0 := encD.getD off false
  let b1 := encD.getD (off + 1) false
  let b2 := encD.getD (off + 2) false
  let w1 := min ((List.ofFn fun a : Fin W => encD.getD (off + 3 + a.1) false).count true) maxIdx
  let w2 := min ((List.ofFn fun a : Fin W => encD.getD (off + 3 + W + a.1) false).count true) maxIdx
  let val1 := wires.getD w1 false
  let val2 := wires.getD w2 false
  if !b0 && !b1 && !b2 then false
  else if !b0 && !b1 && b2 then true
  else if !b0 && b1 && !b2 then !val1
  else if b0 && !b1 && !b2 then val1 && val2
  else val1 || val2

private theorem isRawPolyLang_cvpStepBit (mPoly sPoly : Polynomial ℕ) :
    IsRawPolyLang (cvpStepBit mPoly sPoly) := by
  let fU : List Bool → List Bool := fun w => (unpairBits w).1
  let fAcc : List Bool → List Bool := fun w => (unpairBits w).2
  let fU1 : List Bool → List Bool := fun w => (unpairBits (fU w)).1
  let fTag : List Bool → List Bool := fun w => (unpairBits (fU w)).2
  let fEncD : List Bool → List Bool := fun w => (unpairBits (fU1 w)).1
  let fInp : List Bool → List Bool := fun w => (unpairBits (fU1 w)).2
  have hfU : IsRawPolyFun fU := isRawPolyFun_fst_unpair
  have hfAcc : IsRawPolyFun fAcc := isRawPolyFun_snd_unpair
  have hfU1 : IsRawPolyFun fU1 := isRawPolyFun_comp isRawPolyFun_fst_unpair hfU
  have hfTag : IsRawPolyFun fTag := isRawPolyFun_comp isRawPolyFun_snd_unpair hfU
  have hfEncD : IsRawPolyFun fEncD := isRawPolyFun_comp isRawPolyFun_fst_unpair hfU1
  have hfInp : IsRawPolyFun fInp := isRawPolyFun_comp isRawPolyFun_snd_unpair hfU1
  let fM : List Bool → List Bool := fun w => List.replicate (mPoly.eval (fTag w).length) false
  let fS : List Bool → List Bool := fun w => List.replicate (sPoly.eval (fTag w).length) false
  have hfM : IsRawPolyFun fM := isRawPolyFun_evalPoly_of mPoly hfTag
  have hfS : IsRawPolyFun fS := isRawPolyFun_evalPoly_of sPoly hfTag
  let fW : List Bool → List Bool := fun w => List.replicate (mPoly.eval (fTag w).length + sPoly.eval (fTag w).length) false
  have hfW : IsRawPolyFun fW :=
    isRawPolyFun_congr (isRawPolyFun_append hfM hfS) (fun w => by
      dsimp only [fM, fS, fW]; rw [List.replicate_add])
  let fG : List Bool → List Bool := fun w => List.replicate (3 + 2 * (fW w).length) false
  have hfG : IsRawPolyFun fG :=
    isRawPolyFun_congr
      (isRawPolyFun_append (isRawPolyFun_const [false, false, false]) (isRawPolyFun_append hfW hfW))
      (fun w => by
        dsimp only [fG, fW]
        rw [show ([false, false, false] : List Bool) = List.replicate 3 false from rfl,
          List.length_replicate, Nat.two_mul, List.replicate_append_replicate,
          List.replicate_append_replicate])
  let fOff : List Bool → List Bool := fun w => List.replicate ((fAcc w).length * (fG w).length) false
  have hfOff : IsRawPolyFun fOff := isRawPolyFun_unaryMul_of hfAcc hfG
  let fInpPad : List Bool → List Bool :=
    fun w => List.ofFn fun a : Fin (mPoly.eval (fTag w).length) => (fInp w).getD a.1 false
  have hfInpPad : IsRawPolyFun fInpPad :=
    isRawPolyFun_congr (isRawPolyFun_slicePad_of' hfInp (isRawPolyFun_const []) hfM) (fun w => by
      dsimp only [fInpPad, fM]
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂; simp)
  let fWires : List Bool → List Bool := fun w => fInpPad w ++ fAcc w
  let fMaxIdx : List Bool → List Bool := fun w => (fWires w).tail
  have hfWires : IsRawPolyFun fWires := isRawPolyFun_append hfInpPad hfAcc
  have hfMaxIdx : IsRawPolyFun fMaxIdx := isRawPolyFun_comp isRawPolyFun_tail hfWires
  let fOff1 : List Bool → List Bool := fun w => fOff w ++ [false]
  let fOff2 : List Bool → List Bool := fun w => fOff w ++ [false, false]
  let fOff3 : List Bool → List Bool := fun w => fOff w ++ [false, false, false]
  let fOff3W : List Bool → List Bool := fun w => fOff3 w ++ fW w
  have hfOff1 : IsRawPolyFun fOff1 := isRawPolyFun_append hfOff (isRawPolyFun_const [false])
  have hfOff2 : IsRawPolyFun fOff2 := isRawPolyFun_append hfOff (isRawPolyFun_const [false, false])
  have hfOff3 : IsRawPolyFun fOff3 := isRawPolyFun_append hfOff (isRawPolyFun_const [false, false, false])
  have hfOff3W : IsRawPolyFun fOff3W := isRawPolyFun_append hfOff3 hfW
  have hb0 := isRawPolyLang_getD_of hfEncD hfOff
  have hb1 := isRawPolyLang_getD_of hfEncD hfOff1
  have hb2 := isRawPolyLang_getD_of hfEncD hfOff2
  have hfW1Slice := isRawPolyFun_slicePad_of' hfEncD hfOff3 hfW
  have hfW2Slice := isRawPolyFun_slicePad_of' hfEncD hfOff3W hfW
  have hfW1Idx := isRawPolyFun_unaryMin_of (isRawPolyFun_countTrue_of hfW1Slice) hfMaxIdx
  have hfW2Idx := isRawPolyFun_unaryMin_of (isRawPolyFun_countTrue_of hfW2Slice) hfMaxIdx
  have hVal1 := isRawPolyLang_getD_of hfWires hfW1Idx
  have hVal2 := isRawPolyLang_getD_of hfWires hfW2Idx
  have hGate :=
    isRawPolyLang_ite
      (isRawPolyLang_and (isRawPolyLang_and (isRawPolyLang_not hb0) (isRawPolyLang_not hb1))
        (isRawPolyLang_not hb2))
      (isRawPolyLang_const false)
      (isRawPolyLang_ite
        (isRawPolyLang_and (isRawPolyLang_and (isRawPolyLang_not hb0) (isRawPolyLang_not hb1)) hb2)
        (isRawPolyLang_const true)
        (isRawPolyLang_ite
          (isRawPolyLang_and (isRawPolyLang_and (isRawPolyLang_not hb0) hb1) (isRawPolyLang_not hb2))
          (isRawPolyLang_not hVal1)
          (isRawPolyLang_ite
            (isRawPolyLang_and (isRawPolyLang_and hb0 (isRawPolyLang_not hb1)) (isRawPolyLang_not hb2))
            (isRawPolyLang_and hVal1 hVal2)
            (isRawPolyLang_or hVal1 hVal2))))
  refine isRawPolyLang_congr hGate (fun w => ?_)
  have hLOff : (fOff w).length = (fAcc w).length * (3 + 2 * (mPoly.eval (fTag w).length + sPoly.eval (fTag w).length)) := by
    simp [fOff, fG, fW]
  have hLOff1 : (fOff1 w).length = (fOff w).length + 1 := by simp [fOff1]
  have hLOff2 : (fOff2 w).length = (fOff w).length + 2 := by simp [fOff2]
  have hLOff3 : (fOff3 w).length = (fOff w).length + 3 := by simp [fOff3]
  have hLOff3W : (fOff3W w).length = (fOff w).length + 3 + (mPoly.eval (fTag w).length + sPoly.eval (fTag w).length) := by
    simp [fOff3W, fOff3, fW]; omega
  have hLW : (fW w).length = mPoly.eval (fTag w).length + sPoly.eval (fTag w).length := by
    simp [fW]
  have hS1 : (List.ofFn fun a : Fin (fW w).length => (fEncD w).getD ((fOff3 w).length + a.1) false) =
      (List.ofFn fun a : Fin (mPoly.eval (fTag w).length + sPoly.eval (fTag w).length) =>
        (fEncD w).getD ((fOff w).length + 3 + a.1) false) := by
    apply List.ext_getElem
    · simp [hLW]
    · intro i hi₁ hi₂; simp [hLOff3]
  have hS2 : (List.ofFn fun a : Fin (fW w).length => (fEncD w).getD ((fOff3W w).length + a.1) false) =
      (List.ofFn fun a : Fin (mPoly.eval (fTag w).length + sPoly.eval (fTag w).length) =>
        (fEncD w).getD ((fOff w).length + 3 + (mPoly.eval (fTag w).length + sPoly.eval (fTag w).length) + a.1) false) := by
    apply List.ext_getElem
    · simp [hLW]
    · intro i hi₁ hi₂; simp [hLOff3W]
  simp only [complLang, List.length_replicate, hS1, hS2, hLOff1, hLOff2, hLOff]
  rfl

private lemma cvp_wires_loop_invariant (mPoly sPoly : Polynomial ℕ) (hm : ∀ n, 0 < mPoly.eval n)
    (u : List Bool) :
    let u1 := (unpairBits u).1
    let tag := (unpairBits u).2
    let encD := (unpairBits u1).1
    let inp := (unpairBits u1).2
    let m := mPoly.eval tag.length
    let s := sPoly.eval tag.length
    let c := decodeCircuit (s := s) (hm tag.length) encD
    let xVec := listToVec m inp
    ∀ (k : ℕ) (hk : k ≤ s),
      (List.ofFn fun a : Fin m => inp.getD a.1 false) ++ bitLoop (cvpStepBit mPoly sPoly) k u =
        List.ofFn (evalWires c.gates xVec k hk) := by
  intro u1 tag encD inp m s c xVec k
  induction k with
  | zero =>
      intro _
      simp only [bitLoop, List.append_nil]
      apply List.ext_getElem
      · simp [m]
      · intro i hi₁ hi₂
        simp [evalWires, xVec, listToVec]
  | succ k ih =>
      intro hk
      have hk' : k ≤ s := Nat.le_of_succ_le hk
      have hIH := ih hk'
      simp only [bitLoop, ← List.append_assoc, hIH]
      have hStep : cvpStepBit mPoly sPoly (pairBits u (bitLoop (cvpStepBit mPoly sPoly) k u)) =
          evalGate (evalWires c.gates xVec k hk') (c.gates ⟨k, hk⟩) := by
        unfold cvpStepBit
        rw [unpairBits_pairBits]
        dsimp only
        rw [bitLoop_length]
        change (let W := m + s
          let G := 3 + 2 * W
          let off := k * G
          let wires := (List.ofFn fun a : Fin m => inp.getD a.1 false) ++ bitLoop (cvpStepBit mPoly sPoly) k u
          let maxIdx := wires.tail.length
          let b0 := encD.getD off false
          let b1 := encD.getD (off + 1) false
          let b2 := encD.getD (off + 2) false
          let w1 := min ((List.ofFn fun a : Fin W => encD.getD (off + 3 + a.1) false).count true) maxIdx
          let w2 := min ((List.ofFn fun a : Fin W => encD.getD (off + 3 + W + a.1) false).count true) maxIdx
          let val1 := wires.getD w1 false
          let val2 := wires.getD w2 false
          if !b0 && !b1 && !b2 then false
          else if !b0 && !b1 && b2 then true
          else if !b0 && b1 && !b2 then !val1
          else if b0 && !b1 && !b2 then val1 && val2
          else val1 || val2) = _
        dsimp only
        rw [hIH]
        have hTailLen : (List.ofFn (evalWires c.gates xVec k hk')).tail.length = m + k - 1 := by
          simp [m]
        rw [hTailLen]
        set W := m + s
        set G := 3 + 2 * W
        have hb0 : encD.getD (k * G) false = ((encD.drop (k * G)).take G).getD 0 false := by
          have h0 : 0 < G := by omega
          simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h0, List.getElem?_drop]
        have hb1 : encD.getD (k * G + 1) false = ((encD.drop (k * G)).take G).getD 1 false := by
          have h1 : 1 < G := by omega
          simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h1, List.getElem?_drop]
        have hb2 : encD.getD (k * G + 2) false = ((encD.drop (k * G)).take G).getD 2 false := by
          have h2 : 2 < G := by omega
          simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h2, List.getElem?_drop]
        have hw1Cnt : (List.ofFn fun a : Fin W => encD.getD (k * G + 3 + a.1) false).count true =
            ((((encD.drop (k * G)).take G).drop 3).take W).count true := by
          rw [count_true_ofFn_getD_eq_drop_take, take_drop_take_of_add_le encD (k * G) 3 W G (by omega)]
        have hw2Cnt : (List.ofFn fun a : Fin W => encD.getD (k * G + 3 + W + a.1) false).count true =
            ((((encD.drop (k * G)).take G).drop (3 + W)).take W).count true := by
          rw [count_true_ofFn_getD_eq_drop_take,
            show k * G + 3 + W = k * G + (3 + W) by omega,
            take_drop_take_of_add_le encD (k * G) (3 + W) W G (by omega)]
        have hmPos : 0 < m + k := by have := hm tag.length; dsimp only [m]; omega
        have hGetWire : ∀ (idx : ℕ) (hidx : idx < m + k),
            (List.ofFn (evalWires c.gates xVec k hk')).getD idx false =
              evalWires c.gates xVec k hk' ⟨idx, hidx⟩ := by
          intro idx hidx
          have hidx' : idx < mPoly.eval tag.length + k := hidx
          simp [List.getD_eq_getElem?_getD, hidx']
        have hw1Lt : min (((((encD.drop (k * G)).take G).drop 3).take W).count true) (m + k - 1) < m + k := by
          omega
        have hw2Lt : min (((((encD.drop (k * G)).take G).drop (3 + W)).take W).count true) (m + k - 1) < m + k := by
          omega
        rw [hb0, hb1, hb2, hw1Cnt, hw2Cnt, hGetWire _ hw1Lt, hGetWire _ hw2Lt]
        have hGateDef : c.gates ⟨k, hk⟩ =
            decodeGate W (by omega) ((encD.drop (k * G)).take G) := rfl
        rw [hGateDef]
        dsimp only [decodeGate, decodeWire]
        set b0 := ((encD.drop (k * G)).take G).getD 0 false
        set b1 := ((encD.drop (k * G)).take G).getD 1 false
        set b2 := ((encD.drop (k * G)).take G).getD 2 false
        cases b0 <;> cases b1 <;> cases b2 <;> rfl
      rw [hStep]
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂
        simp only [List.length_ofFn] at hi₂
        simp only [List.getElem_ofFn, evalWires]
        by_cases hlt : i < mPoly.eval tag.length + k
        · rw [List.getElem_append_left (by simp; omega)]
          simp [hlt]
        · rw [List.getElem_append_right (by simp; omega)]
          simp [hlt]

/-- The Circuit Value Problem `cvpEval mPoly sPoly hm` is raw polynomial-time. -/
theorem isRawPolyLang_cvpEval (mPoly sPoly : Polynomial ℕ) (hm : ∀ n, 0 < mPoly.eval n) :
    IsRawPolyLang (cvpEval mPoly sPoly hm) := by
  let fU1 : List Bool → List Bool := fun u => (unpairBits u).1
  let fTag : List Bool → List Bool := fun u => (unpairBits u).2
  let fEncD : List Bool → List Bool := fun u => (unpairBits (fU1 u)).1
  let fInp : List Bool → List Bool := fun u => (unpairBits (fU1 u)).2
  have hfU1 : IsRawPolyFun fU1 := isRawPolyFun_fst_unpair
  have hfTag : IsRawPolyFun fTag := isRawPolyFun_snd_unpair
  have hfEncD : IsRawPolyFun fEncD := isRawPolyFun_comp isRawPolyFun_fst_unpair hfU1
  have hfInp : IsRawPolyFun fInp := isRawPolyFun_comp isRawPolyFun_snd_unpair hfU1
  let fM : List Bool → List Bool := fun u => List.replicate (mPoly.eval (fTag u).length) false
  let fS : List Bool → List Bool := fun u => List.replicate (sPoly.eval (fTag u).length) false
  have hfM : IsRawPolyFun fM := isRawPolyFun_evalPoly_of mPoly hfTag
  have hfS : IsRawPolyFun fS := isRawPolyFun_evalPoly_of sPoly hfTag
  let fW : List Bool → List Bool := fun u => List.replicate (mPoly.eval (fTag u).length + sPoly.eval (fTag u).length) false
  have hfW : IsRawPolyFun fW :=
    isRawPolyFun_congr (isRawPolyFun_append hfM hfS) (fun u => by
      dsimp only [fM, fS, fW]; rw [List.replicate_add])
  let fG : List Bool → List Bool := fun u => List.replicate (3 + 2 * (fW u).length) false
  have hfG : IsRawPolyFun fG :=
    isRawPolyFun_congr
      (isRawPolyFun_append (isRawPolyFun_const [false, false, false]) (isRawPolyFun_append hfW hfW))
      (fun u => by
        dsimp only [fG, fW]
        rw [show ([false, false, false] : List Bool) = List.replicate 3 false from rfl,
          List.length_replicate, Nat.two_mul, List.replicate_append_replicate,
          List.replicate_append_replicate])
  let fInpPad : List Bool → List Bool :=
    fun u => List.ofFn fun a : Fin (mPoly.eval (fTag u).length) => (fInp u).getD a.1 false
  have hfInpPad : IsRawPolyFun fInpPad :=
    isRawPolyFun_congr (isRawPolyFun_slicePad_of' hfInp (isRawPolyFun_const []) hfM) (fun u => by
      dsimp only [fInpPad, fM]
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂; simp)
  have hfLoop := isRawPolyFun_bitLoop sPoly (isRawPolyLang_cvpStepBit mPoly sPoly) hfTag
  let fAllWires : List Bool → List Bool :=
    fun u => fInpPad u ++ bitLoop (cvpStepBit mPoly sPoly) (sPoly.eval (fTag u).length) u
  have hfAllWires : IsRawPolyFun fAllWires := isRawPolyFun_append hfInpPad hfLoop
  have hfOutOff := isRawPolyFun_unaryMul_of hfS hfG
  have hfOutSlice := isRawPolyFun_slicePad_of' hfEncD hfOutOff hfW
  have hfOutIdx := isRawPolyFun_unaryMin_of (isRawPolyFun_countTrue_of hfOutSlice)
    (isRawPolyFun_comp isRawPolyFun_tail hfAllWires)
  have hfRes := isRawPolyLang_getD_of hfAllWires hfOutIdx
  refine isRawPolyLang_congr hfRes (fun u => ?_)
  dsimp only [cvpEval, PHCircuit.eval, fAllWires, fInpPad, Function.comp_apply]
  have hInv := cvp_wires_loop_invariant mPoly sPoly hm u (sPoly.eval (fTag u).length) le_rfl
  rw [hInv]
  set m := mPoly.eval (fTag u).length
  set s := sPoly.eval (fTag u).length
  set W := m + s
  set G := 3 + 2 * W
  have hOutOffLen : (fS u).length * (fG u).length = s * G := by
    simp [fS, fG, fW, G, W, s, m]
  have hWLen : (fW u).length = W := by simp [fW, W, m, s]
  have hSliceEq : (List.ofFn fun a : Fin (fW u).length =>
        (fEncD u).getD ((fS u).length * (fG u).length + a.1) false) =
      (List.ofFn fun a : Fin W => (fEncD u).getD (s * G + a.1) false) := by
    apply List.ext_getElem
    · simp [hWLen]
    · intro i hi₁ hi₂; simp [hOutOffLen]
  simp only [List.length_replicate]
  rw [hSliceEq, count_true_ofFn_getD_eq_drop_take (fEncD u) (s * G) W]
  have hTail : (List.ofFn (evalWires
      (decodeCircuit (s := s) (hm (fTag u).length) (fEncD u)).gates
      (listToVec m (fInp u)) s le_rfl)).tail.length = W - 1 := by
    simp [W, m]
  rw [hTail]
  have hmPos : 0 < W := by have := hm (fTag u).length; dsimp only [W, m]; omega
  have hLt : min ((((fEncD u).drop (s * G)).take W).count true) (W - 1) < W := by omega
  have hLt' : min ((((fEncD u).drop (s * G)).take W).count true) (W - 1) <
      mPoly.eval (unpairBits u).2.length + s := hLt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hLt', Option.getD_some]
  rfl

/-- Every `IsPolyTime` bitstring function is polynomially length-bounded. -/
theorem isPolyTime_fun_poly_bound {f : List Bool → List Bool} (hf : IsPolyTime f) :
    ∃ q : Polynomial ℕ, ∀ x : List Bool, (f x).length ≤ q.eval x.length := by
  obtain ⟨h⟩ := hf
  refine ⟨h.outputPoly.comp (Polynomial.C 3 * Polynomial.X), fun x => ?_⟩
  have hOut := h.output_length_le_outputPoly x
  change (bitEncode (f x)).length ≤ h.outputPoly.eval (bitEncode x).length at hOut
  rw [bitEncode_listBool_length, bitEncode_listBool_length] at hOut
  simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

/-- **Concrete `FinTM2` Polynomial-Time `PolyPredClass` Instance (`concretePolyPredClass`):**
Instantiates `ComplexityTheory.PolynomialHierarchy.PolyPredClass` with concrete polynomial-time
`FinTM2` decidability (`ComplexityTheory.IsPolyTime`). Every field is backed by explicit
polynomial-time `FinTM2` constructions. -/
def concretePolyPredClass : PolyPredClass where
  langs := { L | ComplexityTheory.IsPolyTime L }
  funs := { f | ComplexityTheory.IsPolyTime f }
  fun_poly_bound hf := isPolyTime_fun_poly_bound hf
  const_mem b := (isPolyTime_iff_isRawPolyLang _).mpr (isRawPolyLang_const b)
  not_mem hL := (isPolyTime_iff_isRawPolyLang _).mpr
    (isRawPolyLang_not ((isPolyTime_iff_isRawPolyLang _).mp hL))
  and_mem h₁ h₂ := (isPolyTime_iff_isRawPolyLang _).mpr
    (isRawPolyLang_and ((isPolyTime_iff_isRawPolyLang _).mp h₁)
      ((isPolyTime_iff_isRawPolyLang _).mp h₂))
  comp_lang hL hf := (isPolyTime_iff_isRawPolyLang _).mpr
    (isRawPolyLang_comp ((isPolyTime_iff_isRawPolyLang _).mp hL)
      ((isPolyTime_iff_isRawPolyFun _).mp hf))
  id_fun := isPolyTime_id
  const_fun c := (isPolyTime_iff_isRawPolyFun _).mpr (isRawPolyFun_const c)
  comp_fun hf hg := (isPolyTime_iff_isRawPolyFun _).mpr
    (isRawPolyFun_comp ((isPolyTime_iff_isRawPolyFun _).mp hf)
      ((isPolyTime_iff_isRawPolyFun _).mp hg))
  fst_unpair_fun := (isPolyTime_iff_isRawPolyFun _).mpr isRawPolyFun_fst_unpair
  snd_unpair_fun := (isPolyTime_iff_isRawPolyFun _).mpr isRawPolyFun_snd_unpair
  pair_fun hf hg := (isPolyTime_iff_isRawPolyFun _).mpr
    (isRawPolyFun_pair ((isPolyTime_iff_isRawPolyFun _).mp hf)
      ((isPolyTime_iff_isRawPolyFun _).mp hg))
  append_fun hf hg := (isPolyTime_iff_isRawPolyFun _).mpr
    (isRawPolyFun_append ((isPolyTime_iff_isRawPolyFun _).mp hf)
      ((isPolyTime_iff_isRawPolyFun _).mp hg))
  len_le_poly_mem p hf hg := (isPolyTime_iff_isRawPolyLang _).mpr
    (isRawPolyLang_len_le_poly p ((isPolyTime_iff_isRawPolyFun _).mp hf)
      ((isPolyTime_iff_isRawPolyFun _).mp hg))
  bounded_threshold_mem q thresh hP hg := (isPolyTime_iff_isRawPolyLang _).mpr
    (isRawPolyLang_bounded_threshold q thresh ((isPolyTime_iff_isRawPolyLang _).mp hP)
      ((isPolyTime_iff_isRawPolyFun _).mp hg))
  bitLoop_fun q hStep hg := (isPolyTime_iff_isRawPolyFun _).mpr
    (isRawPolyFun_bitLoop q ((isPolyTime_iff_isRawPolyLang _).mp hStep)
      ((isPolyTime_iff_isRawPolyFun _).mp hg))
  lautemannXorSlice_fun p := (isPolyTime_iff_isRawPolyFun _).mpr (isRawPolyFun_lautemannXorSlice p)
  decodeZ_fun := (isPolyTime_iff_isRawPolyFun _).mpr isRawPolyFun_decodeZ
  klPrefixQuery_fun p₁ p₂ := (isPolyTime_iff_isRawPolyFun _).mpr (isRawPolyFun_klPrefixQuery p₁ p₂)
  cvp_mem mPoly sPoly hm := (isPolyTime_iff_isRawPolyLang _).mpr (isRawPolyLang_cvpEval mPoly sPoly hm)

end ConcretePolyPredClass

/-!
## Section 6: Exact Bridges to Core `ComplexityTheory` Classes & Headline Concrete Theorems
-/

section ConcretePHTheorems

/-- Concrete `k`-th existential level `Σ_k^p` of the Polynomial Hierarchy for `FinTM2`. -/
def ConcreteSigmaP (k : ℕ) : DecisionComplexityClass :=
  SigmaP concretePolyPredClass k

/-- Concrete `k`-th universal level `Π_k^p` of the Polynomial Hierarchy for `FinTM2`. -/
def ConcretePiP (k : ℕ) : DecisionComplexityClass :=
  PiP concretePolyPredClass k

/-- Concrete Polynomial Hierarchy `PH = ⋃ k, Σ_k^p` for `FinTM2`. -/
def ConcretePH : DecisionComplexityClass :=
  PH concretePolyPredClass

/-- Exact identity `Σ₀ᵖ = P`. -/
theorem concreteSigmaP_zero_eq_P : ConcreteSigmaP 0 = ComplexityTheory.P := rfl

/-- Exact identity `Π₀ᵖ = P`. -/
theorem concretePiP_zero_eq_P : ConcretePiP 0 = ComplexityTheory.P := rfl

/-- Exact identity `Σ₁ᵖ = NP`. -/
theorem concreteSigmaP_one_eq_NP : ConcreteSigmaP 1 = ComplexityTheory.NP := by
  ext L
  constructor
  · rintro ⟨p, R, hR, hSpec⟩
    refine ⟨p, fun q => R (pairBits q.1 q.2), isPolyTime_pairBits_to_prod hR, hSpec⟩
  · rintro ⟨p, R, hR, hSpec⟩
    refine ⟨p, fun z => R (unpairBits z), isPolyTime_prod_to_pairBits hR, fun x => ?_⟩
    simpa [unpairBits_pairBits] using hSpec x

private lemma compl_eq_complLang (L : DecisionProblem) : Lᶜ = complLang L := by
  funext x
  cases L x <;> rfl

/-- Exact identity `Π₁ᵖ = coNP`. -/
theorem concretePiP_one_eq_coNP : ConcretePiP 1 = ComplexityTheory.coNP := by
  ext L
  change L ∈ PiP concretePolyPredClass 1 ↔ Lᶜ ∈ ComplexityTheory.NP
  rw [← complement_mem_sigmaP_iff concretePolyPredClass 1 L, compl_eq_complLang L]
  change complLang L ∈ ConcreteSigmaP 1 ↔ complLang L ∈ ComplexityTheory.NP
  rw [concreteSigmaP_one_eq_NP]

/-- Exact membership bridge between `ComplexityTheory.BPP` and `BPP_in concretePolyPredClass`. -/
theorem mem_BPP_iff_mem_BPP_in (L : DecisionProblem) :
    L ∈ ComplexityTheory.BPP ↔ L ∈ BPP_in concretePolyPredClass := by
  rw [mem_bpp_in_iff_rat concretePolyPredClass L]
  constructor
  · rintro ⟨p, R, hR, hBound⟩
    refine ⟨p, fun z => R (unpairBits z), isPolyTime_prod_to_pairBits hR, fun x => ?_⟩
    simpa [unpairBits_pairBits] using hBound x
  · rintro ⟨p, R, hR, hBound⟩
    refine ⟨p, fun q => R (pairBits q.1 q.2), isPolyTime_pairBits_to_prod hR, fun x => ?_⟩
    exact hBound x

/-- Exact class equality `ComplexityTheory.BPP = BPP_in concretePolyPredClass`. -/
theorem BPP_eq_BPP_in_concrete : ComplexityTheory.BPP = BPP_in concretePolyPredClass :=
  Set.ext mem_BPP_iff_mem_BPP_in

/-! ### Exact Circuit Bridge: `ComplexityTheory.InPPoly ↔ PolynomialHierarchy.HasPolyCircuits` -/

private lemma circuitValuesAux_length {n : ℕ} (inp : Fin n → Bool) (acc : List Bool)
    (gs : List CircuitGate) :
    (circuitValuesAux inp acc gs).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [circuitValuesAux]
  | cons g gs ih =>
      simp only [circuitValuesAux, ih, List.length_append, List.length_cons, List.length_nil]
      omega

private lemma circuitValues_length {n : ℕ} (inp : Fin n → Bool) (gs : List CircuitGate) :
    (circuitValues inp gs).length = gs.length := by
  simpa [circuitValues] using circuitValuesAux_length inp [] gs

private lemma circuitValuesAux_append {n : ℕ} (inp : Fin n → Bool) (acc : List Bool)
    (gs₁ gs₂ : List CircuitGate) :
    circuitValuesAux inp acc (gs₁ ++ gs₂) =
      circuitValuesAux inp (circuitValuesAux inp acc gs₁) gs₂ := by
  induction gs₁ generalizing acc with
  | nil => rfl
  | cons g gs₁ ih =>
      simp only [List.cons_append, circuitValuesAux]
      exact ih (acc ++ [circuitEvalOne inp acc g])

private lemma circuitValues_take_succ {n : ℕ} (inp : Fin n → Bool) (gs : List CircuitGate)
    (k : ℕ) (hk : k < gs.length) :
    circuitValues inp (gs.take (k + 1)) =
      circuitValues inp (gs.take k) ++
        [circuitEvalOne inp (circuitValues inp (gs.take k)) gs[k]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  unfold circuitValues
  rw [circuitValuesAux_append]
  rfl

private def translatePHGate {w : ℕ} : PHGate w → CircuitGate
  | .const b => .const b
  | .not i => .not i.1
  | .and i j => .and i.1 j.1
  | .or i j => .or i.1 j.1

private def translateCircuitGate (n k : ℕ) : CircuitGate → PHGate (n + (1 + k))
  | .const b => .const b
  | .input i =>
      if hi : i < n then .or ⟨i, by omega⟩ ⟨i, by omega⟩ else .const false
  | .not a =>
      .not (if ha : a < k then ⟨n + 1 + a, by omega⟩ else ⟨n, by omega⟩)
  | .and a b =>
      .and (if ha : a < k then ⟨n + 1 + a, by omega⟩ else ⟨n, by omega⟩)
           (if hb : b < k then ⟨n + 1 + b, by omega⟩ else ⟨n, by omega⟩)
  | .or a b =>
      .or (if ha : a < k then ⟨n + 1 + a, by omega⟩ else ⟨n, by omega⟩)
          (if hb : b < k then ⟨n + 1 + b, by omega⟩ else ⟨n, by omega⟩)

private lemma circuitValues_input_prefix {n : ℕ} (inp : Fin n → Bool) (m : ℕ) (hm : m ≤ n) :
    circuitValues inp (List.ofFn fun i : Fin m => CircuitGate.input i.1) =
      List.ofFn fun i : Fin m => inp ⟨i.1, by omega⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
      have hOfFn : (List.ofFn fun i : Fin (m + 1) => CircuitGate.input i.1) =
          (List.ofFn fun i : Fin m => CircuitGate.input i.1) ++ [CircuitGate.input m] := by
        apply List.ext_getElem
        · simp
        · intro i hi₁ hi₂
          simp only [List.length_ofFn] at hi₁
          by_cases hlt : i < m
          · rw [List.getElem_append_left (by simp; omega)]
            simp only [List.getElem_ofFn]
          · rw [List.getElem_append_right (by simp; omega)]
            have hiEq : i = m := by omega
            simp only [List.getElem_ofFn, List.getElem_singleton, hiEq]
      rw [hOfFn]
      unfold circuitValues
      rw [circuitValuesAux_append]
      change circuitValuesAux inp (circuitValues inp (List.ofFn fun i : Fin m => CircuitGate.input i.1))
        [CircuitGate.input m] = _
      rw [ih (Nat.le_of_succ_le hm)]
      have hmlt : m < n := by omega
      simp only [circuitValuesAux, circuitEvalOne, dif_pos hmlt]
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂
        simp only [List.length_ofFn] at hi₂
        by_cases hlt : i < m
        · rw [List.getElem_append_left (by simp; omega)]
          simp only [List.getElem_ofFn]
        · rw [List.getElem_append_right (by simp; omega)]
          have hiEq : i = m := by omega
          have hSub : i - (List.ofFn fun j : Fin m => inp ⟨j.1, by omega⟩).length = 0 := by
            simp; omega
          simp only [List.getElem_ofFn, hSub, List.getElem_singleton]
          congr 1
          exact Fin.ext hiEq.symm

/-- Exact equivalence between `ComplexityTheory.InPPoly` (from `Circuit.lean`) and
`PolynomialHierarchy.HasPolyCircuits`. -/
theorem mem_InPPoly_iff_hasPolyCircuits (L : DecisionProblem) :
    L ∈ ComplexityTheory.InPPoly ↔ HasPolyCircuits L := by
  constructor
  · rintro ⟨q, hCirc⟩
    refine ⟨Polynomial.C 1 + q, fun n => ?_⟩
    obtain ⟨gs, out, hout, hlen, heval⟩ := hCirc n
    have hSize : (Polynomial.C 1 + q).eval n = 1 + q.eval n := by simp
    let gates : (k : Fin ((Polynomial.C 1 + q).eval n)) → PHGate (n + k.1) := fun k =>
      match k with
      | ⟨0, _⟩ => .const false
      | ⟨idx + 1, _⟩ =>
          if hidx : idx < gs.length then
            (translateCircuitGate n idx gs[idx]).map fun w => ⟨w.1, by have hw := w.2; dsimp only; omega⟩
          else
            .const false
    let c : PHCircuit n ((Polynomial.C 1 + q).eval n) :=
      { gates := gates
        out := ⟨n + 1 + out, by omega⟩ }
    refine ⟨c, fun inp => ?_⟩
    have hConstFalse : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hm : m ≤ (Polynomial.C 1 + q).eval n),
        evalWires c.gates inp m hm ⟨n, by omega⟩ = false := by
      intro m hm1 hm
      have hStep := evalWires_lt c.gates inp hm1 hm ⟨n, by omega⟩
      rw [hStep]
      have hGate0 := evalWires_gate c.gates inp (by omega : 1 ≤ (Polynomial.C 1 + q).eval n) ⟨0, by omega⟩
      simpa [c, gates, evalGate] using hGate0
    have hInv : ∀ (k : ℕ) (hk : k ≤ gs.length),
        ∀ (j : ℕ) (hj : j < k),
          evalWires c.gates inp (1 + k) (by omega) ⟨n + 1 + j, by omega⟩ =
            (circuitValues inp (gs.take k)).getD j false := by
      intro k
      induction k with
      | zero =>
          intro _ j hj
          omega
      | succ k ih =>
          intro hk j hj
          have hkLt : k < gs.length := by omega
          rw [circuitValues_take_succ inp gs k hkLt]
          have hLenTake : (circuitValues inp (gs.take k)).length = k := by
            rw [circuitValues_length, List.length_take]
            omega
          by_cases hjk : j < k
          · have hStep := evalWires_lt c.gates inp (by omega : 1 + k ≤ 1 + (k + 1)) (by omega)
              ⟨n + 1 + j, by omega⟩
            rw [hStep, ih (by omega) j hjk]
            simp [List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by omega : j < (circuitValues inp (gs.take k)).length)]
          · have hjEq : j = k := by omega
            subst hjEq
            have hGetLast : (circuitValues inp (gs.take j) ++
                [circuitEvalOne inp (circuitValues inp (gs.take j)) gs[j]]).getD j false =
                circuitEvalOne inp (circuitValues inp (gs.take j)) gs[j] := by
              simp [List.getD_eq_getElem?_getD, hLenTake]
            rw [hGetLast]
            have hGate := evalWires_gate c.gates inp
              (by omega : 1 + (j + 1) ≤ (Polynomial.C 1 + q).eval n) ⟨1 + j, by omega⟩
            have hFinEq : (⟨n + 1 + j, by omega⟩ : Fin (n + (1 + (j + 1)))) =
                ⟨n + (1 + j), by omega⟩ := Fin.ext (Nat.add_assoc n 1 j)
            rw [hFinEq, hGate]
            have hWireRef : ∀ a : ℕ,
                evalWires c.gates inp (1 + j) (by omega)
                  (if ha : a < j then ⟨n + 1 + a, by omega⟩ else ⟨n, by omega⟩) =
                (circuitValues inp (gs.take j)).getD a false := by
              intro a
              by_cases ha : a < j
              · simp only [dif_pos ha]
                exact ih (by omega) a ha
              · simp only [dif_neg ha]
                rw [hConstFalse (1 + j) (by omega) (by omega)]
                simp [List.getD_eq_getElem?_getD,
                  List.getElem?_eq_none (by omega : (circuitValues inp (gs.take j)).length ≤ a)]
            have hGAt : c.gates ⟨1 + j, by omega⟩ =
                (translateCircuitGate n j gs[j]).map fun w => ⟨w.1, by have hw := w.2; dsimp only; omega⟩ := by
              have hEqG : ∀ (k₁ k₂ : Fin ((Polynomial.C 1 + q).eval n)) (h : k₁.1 = k₂.1),
                  gates k₁ = (gates k₂).map fun w => ⟨w.1, by have hw := w.2; omega⟩ := by
                intro k₁ k₂ h
                cases k₁ with
                | mk v₁ hv₁ =>
                  cases k₂ with
                  | mk v₂ hv₂ =>
                    dsimp only at h
                    subst h
                    cases gates ⟨v₁, hv₁⟩ <;> rfl
              change gates ⟨1 + j, by omega⟩ = _
              rw [hEqG ⟨1 + j, by omega⟩ ⟨j + 1, by omega⟩ (by dsimp only; omega)]
              simp only [gates, dif_pos hkLt]
              cases translateCircuitGate n j gs[j] <;> rfl
            rw [hGAt, evalGate_map]
            cases hG : gs[j] with
            | const b => rfl
            | input i =>
                dsimp only [translateCircuitGate, circuitEvalOne]
                by_cases hi : i < n
                · simp only [dif_pos hi, evalGate, Function.comp_apply]
                  rw [evalWires_input c.gates inp (by omega) ⟨i, hi⟩]
                  simp
                · simp [dif_neg hi, evalGate]
            | not a =>
                dsimp only [translateCircuitGate, evalGate, circuitEvalOne, Function.comp_apply]
                have hW := hWireRef a
                by_cases ha : a < j <;> simp [ha] at hW ⊢ <;> rw [← hW]
            | and a b =>
                dsimp only [translateCircuitGate, evalGate, circuitEvalOne, Function.comp_apply]
                have hWa := hWireRef a
                have hWb := hWireRef b
                by_cases ha : a < j <;> by_cases hb : b < j <;>
                  simp [ha, hb] at hWa hWb ⊢ <;> rw [← hWa, ← hWb]
                simp
            | or a b =>
                dsimp only [translateCircuitGate, evalGate, circuitEvalOne, Function.comp_apply]
                have hWa := hWireRef a
                have hWb := hWireRef b
                by_cases ha : a < j <;> by_cases hb : b < j <;>
                  simp [ha, hb] at hWa hWb ⊢ <;> rw [← hWa, ← hWb]
                simp
    dsimp only [PHCircuit.eval]
    have hOutStep := evalWires_lt c.gates inp (by omega : 1 + gs.length ≤ (Polynomial.C 1 + q).eval n)
      le_rfl ⟨n + 1 + out, by omega⟩
    have hOutEq : c.out = ⟨n + 1 + out, by omega⟩ := rfl
    rw [hOutEq, hOutStep, hInv gs.length le_rfl out hout, List.take_length]
    exact heval inp
  · rintro ⟨sPoly, hCirc⟩
    refine ⟨Polynomial.X + sPoly, fun n => ?_⟩
    obtain ⟨c, hc⟩ := hCirc n
    let gsIn : List CircuitGate := List.ofFn fun i : Fin n => CircuitGate.input i.1
    let gsGates : List CircuitGate := List.ofFn fun k : Fin (sPoly.eval n) => translatePHGate (c.gates k)
    let gs : List CircuitGate := gsIn ++ gsGates
    have hGsLen : gs.length = n + sPoly.eval n := by
      simp [gs, gsIn, gsGates]
    refine ⟨gs, c.out.1, by rw [hGsLen]; exact c.out.2, by simp [hGsLen], fun inp => ?_⟩
    have hInv : ∀ (m : ℕ) (hm : m ≤ sPoly.eval n),
        circuitValues inp (gs.take (n + m)) = List.ofFn (evalWires c.gates inp m hm) := by
      intro m
      induction m with
      | zero =>
          intro _
          have hTake : gs.take (n + 0) = gsIn := by
            simp [gs, gsIn, List.take_left']
          rw [hTake, circuitValues_input_prefix inp n le_rfl]
          apply List.ext_getElem
          · simp
          · intro i hi₁ hi₂
            simp [evalWires]
      | succ m ih =>
          intro hm
          have hmLt : n + m < gs.length := by rw [hGsLen]; omega
          conv_lhs => rw [show n + (m + 1) = (n + m) + 1 by omega]
          rw [circuitValues_take_succ inp gs (n + m) hmLt, ih (Nat.le_of_succ_le hm)]
          have hGsAt : gs[n + m] = translatePHGate (c.gates ⟨m, hm⟩) := by
            dsimp only [gs]
            rw [List.getElem_append_right (by simp [gsIn])]
            simp [gsIn, gsGates]
          rw [hGsAt]
          have hEvalGate : circuitEvalOne inp (List.ofFn (evalWires c.gates inp m (Nat.le_of_succ_le hm)))
              (translatePHGate (c.gates ⟨m, hm⟩)) =
              evalGate (evalWires c.gates inp m (Nat.le_of_succ_le hm)) (c.gates ⟨m, hm⟩) := by
            cases hG : c.gates ⟨m, hm⟩ with
            | const b => rfl
            | not i =>
                simp [translatePHGate, circuitEvalOne, evalGate, List.getD_eq_getElem?_getD, i.2]
            | and i j =>
                simp [translatePHGate, circuitEvalOne, evalGate, List.getD_eq_getElem?_getD, i.2, j.2]
            | or i j =>
                simp [translatePHGate, circuitEvalOne, evalGate, List.getD_eq_getElem?_getD, i.2, j.2]
          rw [hEvalGate]
          apply List.ext_getElem
          · simp
          · intro i hi₁ hi₂
            simp only [List.length_ofFn] at hi₂
            simp only [List.getElem_ofFn, evalWires]
            by_cases hlt : i < n + m
            · rw [List.getElem_append_left (by simp; omega)]
              simp [hlt]
            · rw [List.getElem_append_right (by simp; omega)]
              simp [hlt]
    have hFull := hInv (sPoly.eval n) le_rfl
    have hTakeFull : gs.take (n + sPoly.eval n) = gs := by
      rw [← hGsLen, List.take_length]
    rw [hTakeFull] at hFull
    unfold circuitEvalAt
    rw [hFull]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos c.out.2, Option.getD_some]
    exact hc inp

/-! ### Headline Concrete Complexity Theorems (Zero Uninstantiated Hypotheses) -/

/-- **Concrete Sipser–Gács–Lautemann Theorem (`BPP ⊆ Σ₂ᵖ ∩ Π₂ᵖ`):**
Every language in `ComplexityTheory.BPP` lies in both `ConcreteSigmaP 2` and `ConcretePiP 2`. -/
theorem concrete_sipser_gacs_lautemann :
    ComplexityTheory.BPP ⊆ ConcreteSigmaP 2 ∩ ConcretePiP 2 := by
  rw [BPP_eq_BPP_in_concrete]
  exact sipser_gacs_lautemann concretePolyPredClass

/-- **Concrete Karp–Lipton Theorem (`NP ⊆ P/poly → PH = Σ₂ᵖ`):**
If every language in `ComplexityTheory.NP` has polynomial-size circuits (`ComplexityTheory.InPPoly`),
then every level `j ≥ 2` of the concrete Polynomial Hierarchy collapses to `ConcreteSigmaP 2` and
`ConcretePH = ConcreteSigmaP 2`. -/
theorem concrete_karp_lipton :
    ComplexityTheory.NP ⊆ ComplexityTheory.InPPoly →
      (∀ j ≥ 2, ConcreteSigmaP j = ConcreteSigmaP 2 ∧ ConcretePiP j = ConcreteSigmaP 2) ∧
        ConcretePH = ConcreteSigmaP 2 := by
  intro hNP
  have hNP' : SigmaP concretePolyPredClass 1 ⊆ HasPolyCircuits := by
    intro L hL
    have hLNP : L ∈ ComplexityTheory.NP := by
      rw [← concreteSigmaP_one_eq_NP]
      exact hL
    exact (mem_InPPoly_iff_hasPolyCircuits L).mp (hNP hLNP)
  exact karp_lipton_ph_collapse concretePolyPredClass hNP'

/-- **Concrete Upward PH Collapse (`Σ_k^p = Π_k^p → PH = Σ_k^p`):**
For any `k ≥ 1`, if `ConcreteSigmaP k = ConcretePiP k`, then `ConcretePH = ConcreteSigmaP k`. -/
theorem concrete_ph_collapse :
    ∀ k ≥ 1, ConcreteSigmaP k = ConcretePiP k → ConcretePH = ConcreteSigmaP k := by
  intro k hk hEq
  exact (ph_collapse_of_sigma_eq_pi concretePolyPredClass hk hEq).2

/-- **Concrete `P = NP → PH = P`:**
If `ComplexityTheory.P = ComplexityTheory.NP`, then the entire concrete Polynomial Hierarchy
collapses to `ComplexityTheory.P`. -/
theorem concrete_P_eq_NP_implies_PH_eq_P :
    ComplexityTheory.P = ComplexityTheory.NP → ConcretePH = ComplexityTheory.P := by
  intro hPN
  have hSig1 : ConcreteSigmaP 1 = ComplexityTheory.P := by
    rw [concreteSigmaP_one_eq_NP, ← hPN]
  have hPi1 : ConcretePiP 1 = ComplexityTheory.P := by
    ext L
    change L ∈ PiP concretePolyPredClass 1 ↔ L ∈ ComplexityTheory.P
    rw [← complement_mem_sigmaP_iff concretePolyPredClass 1 L]
    change complLang L ∈ ConcreteSigmaP 1 ↔ L ∈ ComplexityTheory.P
    rw [hSig1]
    constructor
    · intro h
      have h' : complLang (complLang L) ∈ concretePolyPredClass.langs :=
        concretePolyPredClass.not_mem h
      rw [complLang_complLang] at h'
      exact h'
    · intro h
      exact concretePolyPredClass.not_mem h
  have hCol := concrete_ph_collapse 1 le_rfl (by rw [hSig1, hPi1])
  rw [hCol, hSig1]

end ConcretePHTheorems

end ComplexityTheory.ConcretePolynomialHierarchy

