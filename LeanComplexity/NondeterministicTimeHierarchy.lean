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

public import LeanComplexity.Complexity
public import LeanComplexity.ZakDelayedDiagonalization
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Nondeterministic Time Hierarchy Theorem (Cook 1973 / Žák 1983)

This module formalizes a concrete, machine-level Nondeterministic Time Hierarchy Theorem
separating polynomial-time nondeterministic complexity classes across concrete verifier models
(`InNTIME2BigO (n^k) ⊊ InNTIME_FinTM2BigO (n^{k+1})`) using Žák's (1983) complement-free delayed
diagonalization imported from `LeanComplexity.ZakDelayedDiagonalization`, with ZERO abstract
simulation assumptions.

## Architecture & Epistemic Status

1. **Section 1 — Concrete 2-Stack Verifier `V2Stack` & Exact Compilation to Mathlib `Turing.FinTM2` (`[PROVED]`):**
   - `V2Stack` with `StackOp`, `V2Action`, `acceptsIn`, `haltsIn`, `acceptsIn_take_witness`.
   - Exact 1-to-1 step compilation `V2Stack.toFinTM2Direct` (`≤ t + 2` steps) and standard
     `Turing.TM2OutputsInTime` compilation `V2Stack.toFinTM2` (`≤ 3 * |x| + |w| + 3 * t + 6` steps).
   - `InNTIME2`, `InNTIME2BigO`, `InNTIME_FinTM2`, `InNTIME_FinTM2BigO`, exact monotonicity, and
     exact inclusions into Mathlib's `Turing.FinTM2` classes.
2. **Section 2 — Flat Program Encoding & Concrete `FinTM2` Universal Simulator (`[PROVED]`):**
   - 20-symbol alphabet `ProgSym` with `ProgSym.equivFin : ProgSym ≃ Fin 20`.
   - `encodeProg`, exact 0-step interpreter `progToV2`, base-21 `progToNat`/`natToProg`,
     `decodeV2_encodeV2_acceptsIn`, and exact structural round-trip `decodeV2Exact_encodeV2Exact`.
   - Concrete 8-stack universal machine `univFinTM2 : Turing.FinTM2` simulating any
     `prog : List ProgSym` on `(x, w)` for `t` steps in `≤ (11 * prog.length + 14) * (t + 1) + 2` steps.
3. **Section 3 — Žák Block Partition & Unconditional Diagonal Lower Bounds (`[PROVED]`):**
   - Computable pairing `bitPair a b := 2 ^ a * (2 * b + 1) - 1`, `trailingZeros`, `oddPart`,
     `encodeTripleBits`/`decodeTripleBits`.
   - Exact partition `zakLo k i`, `zakHi k i` (`zakLo 1 0 = 2`, `zakHi 1 0 = 16`) and big-`O`
     partition `zakLoBigO k i`, `zakHiBigO k i`, wrapped into `IntervalPartition`.
   - Unconditional lower bounds via `ComplexityTheory.zak_interval_disagreement`.
4. **Section 4 — Concrete `FinTM2` Diagonalizer `zakDiagFinTM2 k` & `O(n^{k+1})` Upper Bound (`[PROVED]`):**
   - Explicit single fixed-arity `Turing.FinTM2` machine implementing unary check, `⌊log₂ n⌋` and
     power-of-2 detection, Žák block search, machine/constant decoding, interior positive simulation,
     endpoint brute-force complementation via shortlex odometer, and full stack cleanup.
5. **Section 5 — Headline Hierarchy Theorems & Non-Vacuity Witnesses (`[PROVED]`):**
   - `ntime_poly_strict_separation_bigO`: `∀ k ≥ 1, InNTIME2BigO (n^k) ⊂ InNTIME_FinTM2BigO (n^{k+1})`.
   - `ntime_poly_strict_hierarchy`: `∀ k ≥ 1, InNTIME2 (n^k) ⊂ InNTIME_FinTM2BigO (n^{k+1})`.
   - Concrete witnesses (`acceptIfNonempty`, `zakLo 1 0 = 2`, `zakHi 1 0 = 16`, 3-point block,
     and concrete `univFinTM2` execution).
-/

@[expose] public section

namespace ComplexityTheory.NondeterministicTimeHierarchy

open Turing

/-! ## Section 1: Concrete `RunsTo` Helpers & 2-Stack Verifier `V2Stack` (`[PROVED]`) -/

section RunsToHelpers

/-- `RunsTo tm c₁ c₂ m` asserts that `tm` transitions from `c₁` to `c₂` in at most `m` steps. -/
def RunsTo (tm : FinTM2) (c₁ c₂ : tm.Cfg) (m : ℕ) : Prop :=
  ∃ steps ≤ m, (flip bind tm.step)^[steps] (some c₁) = some c₂

lemma RunsTo.refl (tm : FinTM2) (c : tm.Cfg) : RunsTo tm c c 0 :=
  ⟨0, le_refl 0, rfl⟩

lemma RunsTo.mono {tm : FinTM2} {c₁ c₂ : tm.Cfg} {m₁ m₂ : ℕ}
    (h : RunsTo tm c₁ c₂ m₁) (hle : m₁ ≤ m₂) : RunsTo tm c₁ c₂ m₂ :=
  let ⟨s, hs, hev⟩ := h; ⟨s, le_trans hs hle, hev⟩

lemma RunsTo.step {tm : FinTM2} {c₁ c₂ : tm.Cfg} (hs : tm.step c₁ = some c₂) :
    RunsTo tm c₁ c₂ 1 :=
  ⟨1, le_refl 1, by rw [Function.iterate_one]; exact hs⟩

lemma RunsTo.trans {tm : FinTM2} {c₁ c₂ c₃ : tm.Cfg} {m₁ m₂ : ℕ}
    (h₁ : RunsTo tm c₁ c₂ m₁) (h₂ : RunsTo tm c₂ c₃ m₂) :
    RunsTo tm c₁ c₃ (m₁ + m₂) := by
  rcases h₁ with ⟨s₁, hs₁, he₁⟩
  rcases h₂ with ⟨s₂, hs₂, he₂⟩
  refine ⟨s₂ + s₁, by omega, ?_⟩
  rw [Function.iterate_add_apply, he₁, he₂]

noncomputable def RunsTo.toTM2OutputsInTime {tm : FinTM2} {inp : List (tm.Γ tm.k₀)}
    {out : List (tm.Γ tm.k₁)} {m : ℕ}
    (h : RunsTo tm (initList tm inp) (haltList tm out) m) :
    TM2OutputsInTime tm inp (some out) m :=
  ⟨⟨Classical.choose h, (Classical.choose_spec h).2⟩, (Classical.choose_spec h).1⟩

lemma iterate_bind_none {tm : FinTM2} :
    ∀ k : ℕ, (flip bind tm.step)^[k] (none : Option tm.Cfg) = none
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply]
    exact iterate_bind_none k

lemma iterate_bind_halted {tm : FinTM2} {c : tm.Cfg} (hl : c.l = none) (k : ℕ) :
    (flip bind tm.step)^[k + 1] (some c) = none := by
  rw [Function.iterate_succ_apply]
  have h1 : flip bind tm.step (some c) = none := by
    cases c with | mk l v S =>
    cases hl
    change tm.step ⟨none, v, S⟩ = none
    rfl
  rw [h1]
  exact iterate_bind_none k

lemma step_none_of_halted {α : Type*} (f : α → Option α) (hnone : ∀ j, (flip bind f)^[j] none = none)
    (k : ℕ) : (flip bind f)^[k] none = none := hnone k

end RunsToHelpers

section V2StackModel

/-- Elementary operation on a single boolean stack. -/
inductive StackOp : Type
  | push (b : Bool)
  | pop
  | keep
  deriving DecidableEq, Repr

/-- Apply a `StackOp` to a boolean stack. -/
def StackOp.apply : StackOp → List Bool → List Bool
  | .push b, s => b :: s
  | .pop, s => s.tail
  | .keep, s => s

/-- Explicit equivalence `StackOp ≃ Fin 4`. -/
def StackOp.equivFin : StackOp ≃ Fin 4 where
  toFun
    | .push false => 0
    | .push true => 1
    | .pop => 2
    | .keep => 3
  invFun
    | ⟨0, _⟩ => .push false
    | ⟨1, _⟩ => .push true
    | ⟨2, _⟩ => .pop
    | ⟨3, _⟩ => .keep
  left_inv op := by cases op with | push b => cases b <;> rfl | pop => rfl | keep => rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype StackOp := Fintype.ofEquiv (Fin 4) StackOp.equivFin.symm

lemma StackOp.apply_length_le (op : StackOp) (s : List Bool) :
    (op.apply s).length ≤ s.length + 1 := by
  cases op with
  | push _ => simp [StackOp.apply]
  | pop => cases s <;> simp [StackOp.apply]; omega
  | keep => simp [StackOp.apply]

/-- Transition action of a concrete 2-stack verifier machine with `Q` states. -/
inductive V2Action (Q : ℕ) : Type
  | accept
  | reject
  | step (next : Fin Q) (op0 op1 : StackOp)
  deriving DecidableEq

/-- Concrete, enumerable deterministic 2-stack verifier machine over `Bool`.
Starts in state `⟨0, numStates_pos⟩` with input `x` on stack 0 and witness `w` on stack 1. -/
structure V2Stack where
  numStates : ℕ
  numStates_pos : 0 < numStates
  δ : Fin numStates → Option Bool → Option Bool → V2Action numStates

/-- Configuration of a `V2Stack` machine with `Q` states. -/
structure V2Cfg (Q : ℕ) where
  q : Fin Q
  s0 : List Bool
  s1 : List Bool
  deriving DecidableEq

namespace V2Stack

/-- Initial configuration for input `x` and witness `w`. -/
def initCfg (M : V2Stack) (x w : List Bool) : V2Cfg M.numStates :=
  ⟨⟨0, M.numStates_pos⟩, x, w⟩

/-- One step from configuration `c`. Returns `none` when halted (accept or reject). -/
def stepCfg (M : V2Stack) (c : V2Cfg M.numStates) : Option (V2Cfg M.numStates) :=
  match M.δ c.q c.s0.head? c.s1.head? with
  | .accept => none
  | .reject => none
  | .step q' op0 op1 => some ⟨q', op0.apply c.s0, op1.apply c.s1⟩

/-- Bounded-step acceptance predicate from configuration `c`. -/
def acceptsFrom (M : V2Stack) : V2Cfg M.numStates → ℕ → Bool
  | c, t =>
    match M.δ c.q c.s0.head? c.s1.head? with
    | .accept => true
    | .reject => false
    | .step q' op0 op1 =>
      match t with
      | 0 => false
      | t' + 1 => M.acceptsFrom ⟨q', op0.apply c.s0, op1.apply c.s1⟩ t'

/-- Bounded-step acceptance of `(x, w)` within `t` steps. -/
def acceptsIn (M : V2Stack) (x w : List Bool) (t : ℕ) : Bool :=
  M.acceptsFrom (M.initCfg x w) t

/-- Bounded-step halting predicate (accepts or rejects within `t` steps). -/
def haltsFrom (M : V2Stack) : V2Cfg M.numStates → ℕ → Bool
  | c, t =>
    match M.δ c.q c.s0.head? c.s1.head? with
    | .accept => true
    | .reject => true
    | .step q' op0 op1 =>
      match t with
      | 0 => false
      | t' + 1 => M.haltsFrom ⟨q', op0.apply c.s0, op1.apply c.s1⟩ t'

/-- Bounded-step halting of `(x, w)` within `t` steps. -/
def haltsIn (M : V2Stack) (x w : List Bool) (t : ℕ) : Bool :=
  M.haltsFrom (M.initCfg x w) t

lemma haltsFrom_mono (M : V2Stack) :
    ∀ (t₁ t₂ : ℕ) (c : V2Cfg M.numStates), t₁ ≤ t₂ →
      M.haltsFrom c t₁ = true → M.haltsFrom c t₂ = true
  | 0, _, c, _, h => by
    unfold haltsFrom at h ⊢
    cases hδ : M.δ c.q c.s0.head? c.s1.head? <;> simp_all
  | t₁ + 1, 0, _, hle, _ => by omega
  | t₁ + 1, t₂ + 1, c, hle, h => by
    unfold haltsFrom at h ⊢
    cases hδ : M.δ c.q c.s0.head? c.s1.head? with
    | accept => rfl
    | reject => rfl
    | step q' op0 op1 =>
      rw [hδ] at h
      exact M.haltsFrom_mono t₁ t₂ ⟨q', op0.apply c.s0, op1.apply c.s1⟩ (by omega) h

lemma haltsIn_mono (M : V2Stack) (x w : List Bool) {t₁ t₂ : ℕ}
    (hle : t₁ ≤ t₂) (h : M.haltsIn x w t₁ = true) : M.haltsIn x w t₂ = true :=
  M.haltsFrom_mono t₁ t₂ (M.initCfg x w) hle h

lemma acceptsFrom_eq_of_haltsFrom (M : V2Stack) :
    ∀ (t₁ t₂ : ℕ) (c : V2Cfg M.numStates), t₁ ≤ t₂ →
      M.haltsFrom c t₁ = true → M.acceptsFrom c t₂ = M.acceptsFrom c t₁
  | 0, _, c, _, hh => by
    unfold haltsFrom at hh; unfold acceptsFrom
    cases hδ : M.δ c.q c.s0.head? c.s1.head? <;> simp_all
  | t₁ + 1, 0, _, hle, _ => by omega
  | t₁ + 1, t₂ + 1, c, hle, hh => by
    unfold haltsFrom at hh; unfold acceptsFrom
    cases hδ : M.δ c.q c.s0.head? c.s1.head? with
    | accept => rfl
    | reject => rfl
    | step q' op0 op1 =>
      rw [hδ] at hh
      exact M.acceptsFrom_eq_of_haltsFrom t₁ t₂ ⟨q', op0.apply c.s0, op1.apply c.s1⟩ (by omega) hh

lemma acceptsIn_eq_of_haltsIn (M : V2Stack) (x w : List Bool) {t₁ t₂ : ℕ}
    (hle : t₁ ≤ t₂) (hh : M.haltsIn x w t₁ = true) :
    M.acceptsIn x w t₂ = M.acceptsIn x w t₁ :=
  M.acceptsFrom_eq_of_haltsFrom t₁ t₂ (M.initCfg x w) hle hh

lemma acceptsFrom_mono (M : V2Stack) :
    ∀ (t₁ t₂ : ℕ) (c : V2Cfg M.numStates), t₁ ≤ t₂ →
      M.acceptsFrom c t₁ = true → M.acceptsFrom c t₂ = true
  | 0, _, c, _, h => by
    unfold acceptsFrom at h ⊢
    cases hδ : M.δ c.q c.s0.head? c.s1.head? <;> simp_all
  | t₁ + 1, 0, _, hle, _ => by omega
  | t₁ + 1, t₂ + 1, c, hle, h => by
    unfold acceptsFrom at h ⊢
    cases hδ : M.δ c.q c.s0.head? c.s1.head? with
    | accept => rfl
    | reject => rw [hδ] at h; cases h
    | step q' op0 op1 =>
      rw [hδ] at h
      exact M.acceptsFrom_mono t₁ t₂ ⟨q', op0.apply c.s0, op1.apply c.s1⟩ (by omega) h

lemma acceptsIn_mono (M : V2Stack) (x w : List Bool) {t₁ t₂ : ℕ}
    (hle : t₁ ≤ t₂) (h : M.acceptsIn x w t₁ = true) : M.acceptsIn x w t₂ = true :=
  M.acceptsFrom_mono t₁ t₂ (M.initCfg x w) hle h

/-- In `t` steps, a `V2Stack` machine only inspects the top `t + 1` elements of stack 1. -/
lemma acceptsFrom_take_s1 (M : V2Stack) :
    ∀ (t : ℕ) (q : Fin M.numStates) (s0 s1 : List Bool) (n : ℕ), t + 1 ≤ n →
      M.acceptsFrom ⟨q, s0, s1.take n⟩ t = M.acceptsFrom ⟨q, s0, s1⟩ t
  | 0, q, s0, s1, n, hn => by
    unfold acceptsFrom
    have hhd : (s1.take n).head? = s1.head? := by
      cases s1 with | nil => simp | cons _ _ => cases n with | zero => omega | succ _ => simp
    simp only [hhd]
  | t + 1, q, s0, s1, n, hn => by
    unfold acceptsFrom
    have hhd : (s1.take n).head? = s1.head? := by
      cases s1 with | nil => simp | cons _ _ => cases n with | zero => omega | succ _ => simp
    simp only [hhd]
    cases M.δ q s0.head? s1.head? with
    | accept => rfl
    | reject => rfl
    | step q' op0 op1 =>
      cases op1 with
      | keep =>
        simpa [StackOp.apply] using M.acceptsFrom_take_s1 t q' (op0.apply s0) s1 n (by omega)
      | push b =>
        have htk : b :: s1.take n = (b :: s1).take (n + 1) := by simp
        simp only [StackOp.apply, htk]
        exact M.acceptsFrom_take_s1 t q' (op0.apply s0) (b :: s1) (n + 1) (by omega)
      | pop =>
        have htk : (s1.take n).tail = s1.tail.take (n - 1) := by
          cases s1 with | nil => simp | cons _ _ => cases n with | zero => omega | succ _ => simp
        simp only [StackOp.apply, htk]
        exact M.acceptsFrom_take_s1 t q' (op0.apply s0) s1.tail (n - 1) (by omega)

/-- Truncating the witness `w` to length `t + 1` never changes `t`-step acceptance. -/
lemma acceptsIn_take_witness (M : V2Stack) (x w : List Bool) (t : ℕ) :
    M.acceptsIn x (w.take (t + 1)) t = M.acceptsIn x w t :=
  M.acceptsFrom_take_s1 t ⟨0, M.numStates_pos⟩ x w (t + 1) (le_refl _)

/-- Apply a `StackOp` as a `TM2.Stmt` acting on a `Bool`-typed stack `k`. -/
def stackOpStmt {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k : K) (hΓ : Γ k = Bool) (op : StackOp) (next : TM2.Stmt Γ Λ σ) : TM2.Stmt Γ Λ σ :=
  match op with
  | .push b => TM2.Stmt.push k (fun _ => hΓ.symm ▸ b) next
  | .pop => TM2.Stmt.pop k (fun v _ => v) next
  | .keep => next

private lemma cast_cons_bool {α : Type} (h : α = Bool) (b : Bool) (l : List α) :
    (h.symm ▸ b) :: l = h.symm ▸ (b :: (h ▸ l)) := by subst h; rfl
private lemma cast_tail_bool {α : Type} (h : α = Bool) (l : List α) :
    l.tail = h.symm ▸ (h ▸ l).tail := by subst h; rfl
private lemma cast_id_bool {α : Type} (h : α = Bool) (l : List α) :
    l = h.symm ▸ (h ▸ l) := by subst h; rfl

lemma stepAux_stackOpStmt {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k : K) (hΓ : Γ k = Bool) (op : StackOp) (next : TM2.Stmt Γ Λ σ)
    (v : σ) (S : ∀ j, List (Γ j)) :
    TM2.stepAux (stackOpStmt k hΓ op next) v S =
      TM2.stepAux next v (Function.update S k (hΓ.symm ▸ op.apply (hΓ ▸ S k))) := by
  cases op with
  | push b =>
    simp only [stackOpStmt, StackOp.apply, TM2.stepAux, cast_cons_bool hΓ b (S k)]
  | pop =>
    simp only [stackOpStmt, StackOp.apply, TM2.stepAux, cast_tail_bool hΓ (S k)]
  | keep =>
    simp only [stackOpStmt, StackOp.apply, ← cast_id_bool hΓ (S k), Function.update_eq_self]

/-! ### Direct 3-Stack `Turing.FinTM2` Compilation (`V2Stack.toFinTM2Direct`) -/

abbrev DirectVar := Option Bool × Option Bool

def directStk (s0 s1 s2 : List Bool) : ∀ _ : Fin 3, List Bool
  | 0 => s0
  | 1 => s1
  | 2 => s2

def directStateStmt (M : V2Stack) (q : Fin M.numStates) :
    TM2.Stmt (fun _ : Fin 3 => Bool) (Fin M.numStates ⊕ Bool) DirectVar :=
  TM2.Stmt.peek 0 (fun v a => (a, v.2)) <|
  TM2.Stmt.peek 1 (fun v b => (v.1, b)) <|
  let actBranch (a b : Option Bool) :
      TM2.Stmt (fun _ : Fin 3 => Bool) (Fin M.numStates ⊕ Bool) DirectVar :=
    match M.δ q a b with
    | .accept => TM2.Stmt.goto (fun _ => Sum.inr true)
    | .reject => TM2.Stmt.goto (fun _ => Sum.inr false)
    | .step q' op0 op1 =>
      stackOpStmt 0 rfl op0 <| stackOpStmt 1 rfl op1 <| TM2.Stmt.goto (fun _ => Sum.inl q')
  let branchB (a : Option Bool) :=
    TM2.Stmt.branch (fun v => decide (v.2 = none)) (actBranch a none)
      (TM2.Stmt.branch (fun v => decide (v.2 = some false)) (actBranch a (some false))
        (actBranch a (some true)))
  TM2.Stmt.branch (fun v => decide (v.1 = none)) (branchB none)
    (TM2.Stmt.branch (fun v => decide (v.1 = some false)) (branchB (some false))
      (branchB (some true)))

/-- Direct 3-stack `Turing.FinTM2` compilation of `V2Stack` (`0 = s0`, `1 = s1`, `2 = output`). -/
def toFinTM2Direct (M : V2Stack) : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 2
  Γ := fun _ => Bool
  Λ := Fin M.numStates ⊕ Bool
  main := Sum.inl ⟨0, M.numStates_pos⟩
  σ := DirectVar
  initialState := (none, none)
  m
    | Sum.inl q => directStateStmt M q
    | Sum.inr b => TM2.Stmt.push 2 (fun _ => b) TM2.Stmt.halt

def directCfg (M : V2Stack) (c : V2Cfg M.numStates) (v : DirectVar) :
    TM2.Cfg (fun _ : Fin 3 => Bool) (Fin M.numStates ⊕ Bool) DirectVar :=
  ⟨some (Sum.inl c.q), v, directStk c.s0 c.s1 []⟩

lemma directStep_eq (M : V2Stack) (c : V2Cfg M.numStates) (v : DirectVar) :
    M.toFinTM2Direct.step (M.directCfg c v) =
      some (match M.δ c.q c.s0.head? c.s1.head? with
        | .accept => ⟨some (Sum.inr true), (c.s0.head?, c.s1.head?), directStk c.s0 c.s1 []⟩
        | .reject => ⟨some (Sum.inr false), (c.s0.head?, c.s1.head?), directStk c.s0 c.s1 []⟩
        | .step q' op0 op1 =>
          M.directCfg ⟨q', op0.apply c.s0, op1.apply c.s1⟩ (c.s0.head?, c.s1.head?)) := by
  rcases c with ⟨q, s0, s1⟩
  have hS : ∀ op0 op1 : StackOp,
      Function.update (Function.update (directStk s0 s1 []) 0 (op0.apply s0))
          1 (op1.apply s1) = directStk (op0.apply s0) (op1.apply s1) [] := by
    intro op0 op1; funext j; fin_cases j <;> simp [Function.update, directStk]
  have haux : ∀ (a b : Option Bool), s0.head? = a → s1.head? = b →
      TM2.stepAux (directStateStmt M q) v (directStk s0 s1 []) =
        (match M.δ q a b with
          | .accept => ⟨some (Sum.inr true), (a, b), directStk s0 s1 []⟩
          | .reject => ⟨some (Sum.inr false), (a, b), directStk s0 s1 []⟩
          | .step q' op0 op1 =>
            M.directCfg ⟨q', op0.apply s0, op1.apply s1⟩ (a, b)) := by
    intro a b ha hb
    simp only [directStateStmt, TM2.stepAux, directStk, ha, hb]
    cases a with
    | none => cases b with
      | none =>
        simp only [decide_true, cond_true]
        cases M.δ q none none <;>
          simp [stepAux_stackOpStmt, TM2.stepAux, directStk, directCfg, hS]
      | some b0 => cases b0 <;> (
        simp
        cases M.δ q none _ <;>
          simp [stepAux_stackOpStmt, TM2.stepAux, directStk, directCfg, hS])
    | some a0 => cases a0 <;> cases b with
      | none =>
        simp
        cases M.δ q _ none <;>
          simp [stepAux_stackOpStmt, TM2.stepAux, directStk, directCfg, hS]
      | some b0 => cases b0 <;> (
        simp
        cases M.δ q _ _ <;>
          simp [stepAux_stackOpStmt, TM2.stepAux, directStk, directCfg, hS])
  change some (TM2.stepAux (directStateStmt M q) v (directStk s0 s1 [])) = _
  congr 1
  exact haux s0.head? s1.head? rfl rfl

lemma directHalt_step (M : V2Stack) (b : Bool) (v : DirectVar) (s0 s1 : List Bool) :
    M.toFinTM2Direct.step ⟨some (Sum.inr b), v, directStk s0 s1 []⟩ =
      some ⟨none, v, directStk s0 s1 [b]⟩ := by
  change some (TM2.stepAux (TM2.Stmt.push 2 (fun _ => b) TM2.Stmt.halt) v (directStk s0 s1 [])) = _
  simp only [TM2.stepAux]
  congr 2; funext j; fin_cases j <;> simp [directStk]

/-- **Exact Direct 3-Stack `Turing.FinTM2` Simulation Theorem:**
`M.acceptsIn x w t = true` iff `M.toFinTM2Direct` halts with `[true]` on stack `2` in `≤ t + 2` steps. -/
theorem toFinTM2Direct_accept_iff (M : V2Stack) (x w : List Bool) (t : ℕ) :
    M.acceptsIn x w t = true ↔
      ∃ cfg : TM2.Cfg (fun _ : Fin 3 => Bool) (Fin M.numStates ⊕ Bool) DirectVar,
        RunsTo M.toFinTM2Direct (M.directCfg (M.initCfg x w) (none, none)) cfg (t + 2) ∧
        cfg.l = none ∧ cfg.stk (2 : Fin 3) = [true] := by
  have hfwd : ∀ (t : ℕ) (c : V2Cfg M.numStates) (v : DirectVar),
      M.acceptsFrom c t = true →
      ∃ cfg : TM2.Cfg (fun _ : Fin 3 => Bool) (Fin M.numStates ⊕ Bool) DirectVar,
        RunsTo M.toFinTM2Direct (M.directCfg c v) cfg (t + 2) ∧
        cfg.l = none ∧ cfg.stk (2 : Fin 3) = [true] := by
    intro t; induction t with
    | zero =>
      intro c v h; unfold acceptsFrom at h
      cases hδ : M.δ c.q c.s0.head? c.s1.head? with
      | accept =>
        refine ⟨⟨none, (c.s0.head?, c.s1.head?), directStk c.s0 c.s1 [true]⟩, ?_, rfl, rfl⟩
        exact (RunsTo.step (by rw [directStep_eq, hδ])).trans
          (RunsTo.step (directHalt_step M true _ c.s0 c.s1))
      | reject => rw [hδ] at h; cases h
      | step _ _ _ => rw [hδ] at h; cases h
    | succ t ih =>
      intro c v h; unfold acceptsFrom at h
      cases hδ : M.δ c.q c.s0.head? c.s1.head? with
      | accept =>
        refine ⟨⟨none, (c.s0.head?, c.s1.head?), directStk c.s0 c.s1 [true]⟩, ?_, rfl, rfl⟩
        exact ((RunsTo.step (by rw [directStep_eq, hδ])).trans
          (RunsTo.step (directHalt_step M true _ c.s0 c.s1))).mono (by omega)
      | reject => rw [hδ] at h; cases h
      | step q' op0 op1 =>
        rw [hδ] at h
        obtain ⟨cfg, hr, hl, hs⟩ := ih ⟨q', op0.apply c.s0, op1.apply c.s1⟩ _ h
        exact ⟨cfg, ((RunsTo.step (by rw [directStep_eq, hδ])).trans hr).mono (by omega), hl, hs⟩
  have hbwd : ∀ (k : ℕ) (c : V2Cfg M.numStates) (v : DirectVar)
      (cfg : TM2.Cfg (fun _ : Fin 3 => Bool) (Fin M.numStates ⊕ Bool) DirectVar),
      (flip bind M.toFinTM2Direct.step)^[k] (some (M.directCfg c v)) = some cfg →
      cfg.l = none → cfg.stk (2 : Fin 3) = [true] →
      ∀ m, k ≤ m + 2 → M.acceptsFrom c m = true := by
    intro k; induction k with
    | zero =>
      intro c v cfg hr hl _ _ _
      have heq := Option.some.inj hr; rw [← heq] at hl; simp [directCfg] at hl
    | succ k' ih =>
      intro c v cfg hr hl hs m hm
      rw [Function.iterate_succ_apply] at hr
      change (flip bind M.toFinTM2Direct.step)^[k'] (M.toFinTM2Direct.step (M.directCfg c v)) = some cfg at hr
      rw [directStep_eq] at hr
      unfold acceptsFrom
      cases hδ : M.δ c.q c.s0.head? c.s1.head? with
      | accept => rfl
      | reject =>
        rw [hδ] at hr
        cases k' with
        | zero => have heq := Option.some.inj hr; rw [← heq] at hl; simp at hl
        | succ k'' =>
          rw [Function.iterate_succ_apply] at hr
          change (flip bind M.toFinTM2Direct.step)^[k'']
            (M.toFinTM2Direct.step ⟨some (Sum.inr false), (c.s0.head?, c.s1.head?),
              directStk c.s0 c.s1 []⟩) = some cfg at hr
          rw [directHalt_step] at hr
          cases k'' with
          | zero => have heq := Option.some.inj hr; rw [← heq] at hs; simp [directStk] at hs
          | succ k''' =>
            rw [iterate_bind_halted (tm := M.toFinTM2Direct)
              (c := ⟨none, (c.s0.head?, c.s1.head?), directStk c.s0 c.s1 [false]⟩) rfl k'''] at hr
            cases hr
      | step q' op0 op1 =>
        rw [hδ] at hr
        cases m with
        | zero =>
          cases k' with
          | zero => have heq := Option.some.inj hr; rw [← heq] at hl; simp [directCfg] at hl
          | succ k'' =>
            have hk'' : k'' = 0 := by omega
            subst hk''
            rw [Function.iterate_succ_apply] at hr
            change (flip bind M.toFinTM2Direct.step)^[0]
              (M.toFinTM2Direct.step (M.directCfg ⟨q', op0.apply c.s0, op1.apply c.s1⟩
                (c.s0.head?, c.s1.head?))) = some cfg at hr
            rw [directStep_eq] at hr
            cases hδ' : M.δ q' (op0.apply c.s0).head? (op1.apply c.s1).head? <;>
              (rw [hδ'] at hr; have heq := Option.some.inj hr; simp [← heq, directCfg] at hl)
        | succ m' =>
          exact ih ⟨q', op0.apply c.s0, op1.apply c.s1⟩ _ cfg hr hl hs m' (by omega)
  constructor
  · exact hfwd t (M.initCfg x w) (none, none)
  · rintro ⟨cfg, ⟨k, hkle, hrun⟩, hl, hs⟩
    exact hbwd k (M.initCfg x w) (none, none) cfg hrun hl hs t hkle

end V2Stack

/-! ### Standard `Turing.TM2OutputsInTime` Compilation (`V2Stack.toFinTM2`) -/

/-- Encode an input-witness pair `(x, w)` onto a single `Option Bool` stack for `Turing.initList`. -/
def encodePairInput (x w : List Bool) : List (Option Bool) :=
  x.map some ++ [none] ++ w.map some

lemma encodePairInput_length (x w : List Bool) :
    (encodePairInput x w).length = x.length + w.length + 1 := by
  simp [encodePairInput]; omega

abbrev stdΓ : Fin 4 → Type
  | 0 => Option Bool
  | 1 => Bool
  | 2 => Bool
  | 3 => Bool

inductive StdLabel (Q : ℕ) : Type
  | splitX | revX | sim (q : Fin Q) | clear0 (out : Bool) | clear1 (out : Bool) | clear2 (out : Bool)
  deriving DecidableEq

def StdLabel.equivFin (Q : ℕ) : StdLabel Q ≃ Fin (Q + 8) where
  toFun
    | .splitX => ⟨0, by omega⟩
    | .revX => ⟨1, by omega⟩
    | .clear0 false => ⟨2, by omega⟩
    | .clear0 true => ⟨3, by omega⟩
    | .clear1 false => ⟨4, by omega⟩
    | .clear1 true => ⟨5, by omega⟩
    | .clear2 false => ⟨6, by omega⟩
    | .clear2 true => ⟨7, by omega⟩
    | .sim q => ⟨8 + q.val, by omega⟩
  invFun
    | ⟨0, _⟩ => .splitX
    | ⟨1, _⟩ => .revX
    | ⟨2, _⟩ => .clear0 false
    | ⟨3, _⟩ => .clear0 true
    | ⟨4, _⟩ => .clear1 false
    | ⟨5, _⟩ => .clear1 true
    | ⟨6, _⟩ => .clear2 false
    | ⟨7, _⟩ => .clear2 true
    | ⟨n + 8, hn⟩ => .sim ⟨n, by omega⟩
  left_inv l := by
    cases l with
    | splitX => rfl
    | revX => rfl
    | clear0 b => cases b <;> rfl
    | clear1 b => cases b <;> rfl
    | clear2 b => cases b <;> rfl
    | sim q =>
      dsimp only
      have h : (8 + q.val) = q.val + 8 := by omega
      simp [h]
  right_inv i := by
    rcases i with ⟨n, hn⟩
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    | n + 8 => simp; omega

instance (Q : ℕ) : Fintype (StdLabel Q) :=
  Fintype.ofEquiv (Fin (Q + 8)) (StdLabel.equivFin Q).symm

abbrev StdVar := Option (Option Bool) × Option Bool

def flattenOpt : Option (Option Bool) → Option Bool
  | some (some b) => some b
  | _ => none

def stack0OpStmt {Q : ℕ} (op : StackOp) (next : TM2.Stmt stdΓ (StdLabel Q) StdVar) :
    TM2.Stmt stdΓ (StdLabel Q) StdVar :=
  match op with
  | .push b => TM2.Stmt.push 0 (fun _ => some b) next
  | .pop => TM2.Stmt.pop 0 (fun v _ => v) next
  | .keep => next

def stdStk (s0 : List (Option Bool)) (s1 s2 s3 : List Bool) : ∀ k : Fin 4, List (stdΓ k)
  | 0 => s0
  | 1 => s1
  | 2 => s2
  | 3 => s3

/-- Program table of `V2Stack.toFinTM2`, defined separately for transparent step reduction. -/
def stdProg (M : V2Stack) : StdLabel M.numStates → TM2.Stmt stdΓ (StdLabel M.numStates) StdVar
  | .splitX =>
    TM2.Stmt.pop 0 (fun _ a => (a, none)) <|
    TM2.Stmt.branch (fun v => decide (v.1 = some (some false)))
      (TM2.Stmt.push 2 (fun _ => false) (TM2.Stmt.goto (fun _ => .splitX))) <|
    TM2.Stmt.branch (fun v => decide (v.1 = some (some true)))
      (TM2.Stmt.push 2 (fun _ => true) (TM2.Stmt.goto (fun _ => .splitX))) <|
    TM2.Stmt.branch (fun v => decide (v.1 = some none))
      (TM2.Stmt.goto (fun _ => .revX)) <|
    TM2.Stmt.goto (fun _ => .clear0 false)
  | .revX =>
    TM2.Stmt.pop 2 (fun _ b => (none, b)) <|
    TM2.Stmt.branch (fun v => decide (v.2 = some false))
      (TM2.Stmt.push 1 (fun _ => false) (TM2.Stmt.goto (fun _ => .revX))) <|
    TM2.Stmt.branch (fun v => decide (v.2 = some true))
      (TM2.Stmt.push 1 (fun _ => true) (TM2.Stmt.goto (fun _ => .revX))) <|
    TM2.Stmt.goto (fun _ => .sim ⟨0, M.numStates_pos⟩)
  | .sim q =>
    TM2.Stmt.peek 1 (fun v b => (v.1, b)) <|
    TM2.Stmt.peek 0 (fun v a => (a, v.2)) <|
    let actBranch (a b : Option Bool) : TM2.Stmt stdΓ (StdLabel M.numStates) StdVar :=
      match M.δ q a b with
      | .accept => TM2.Stmt.goto (fun _ => .clear0 true)
      | .reject => TM2.Stmt.goto (fun _ => .clear0 false)
      | .step q' op0 op1 =>
        V2Stack.stackOpStmt 1 rfl op0 <| stack0OpStmt op1 <| TM2.Stmt.goto (fun _ => .sim q')
    let branchB (a : Option Bool) :=
      TM2.Stmt.branch (fun v => decide (flattenOpt v.1 = none)) (actBranch a none)
        (TM2.Stmt.branch (fun v => decide (flattenOpt v.1 = some false)) (actBranch a (some false))
          (actBranch a (some true)))
    TM2.Stmt.branch (fun v => decide (v.2 = none)) (branchB none)
      (TM2.Stmt.branch (fun v => decide (v.2 = some false)) (branchB (some false))
        (branchB (some true)))
  | .clear0 out =>
    TM2.Stmt.pop 0 (fun _ a => (a, none)) <|
    TM2.Stmt.branch (fun v => decide (v.1 = none))
      (TM2.Stmt.goto (fun _ => .clear1 out)) (TM2.Stmt.goto (fun _ => .clear0 out))
  | .clear1 out =>
    TM2.Stmt.pop 1 (fun _ b => (none, b)) <|
    TM2.Stmt.branch (fun v => decide (v.2 = none))
      (TM2.Stmt.goto (fun _ => .clear2 out)) (TM2.Stmt.goto (fun _ => .clear1 out))
  | .clear2 out =>
    TM2.Stmt.pop 2 (fun _ b => (none, b)) <|
    TM2.Stmt.branch (fun v => decide (v.2 = none))
      (TM2.Stmt.push 3 (fun _ => out) (TM2.Stmt.load (fun _ => (none, none)) TM2.Stmt.halt))
      (TM2.Stmt.goto (fun _ => .clear2 out))

/-- Standard 4-stack `Turing.FinTM2` compilation of `V2Stack` compatible with `TM2OutputsInTime`. -/
def V2Stack.toFinTM2 (M : V2Stack) : FinTM2 where
  K := Fin 4
  k₀ := 0
  k₁ := 3
  Γ := stdΓ
  Γk₀Fin := inferInstanceAs (Fintype (Option Bool))
  Λ := StdLabel M.numStates
  main := .splitX
  σ := StdVar
  initialState := (none, none)
  m := stdProg M

private abbrev stdCfg (M : V2Stack) (l : Option (StdLabel M.numStates)) (v : StdVar)
    (s0 : List (Option Bool)) (s1 s2 s3 : List Bool) :
    TM2.Cfg stdΓ (StdLabel M.numStates) StdVar :=
  ⟨l, v, stdStk s0 s1 s2 s3⟩

private lemma stdSplitX_step_nil (M : V2Stack) (rest : List Bool) (acc : List Bool) (v : StdVar) :
    M.toFinTM2.step (stdCfg M (some StdLabel.splitX) v ([none] ++ rest.map some) [] acc []) =
      some (stdCfg M (some StdLabel.revX) (some none, none) (rest.map some) [] acc []) := by
  change some (TM2.stepAux (stdProg M StdLabel.splitX) v (stdStk ([none] ++ rest.map some) [] acc [])) = _
  simp [stdProg, TM2.stepAux, stdStk]
  funext j; fin_cases j <;> simp [Function.update, stdStk]

private lemma stdSplitX_step_cons (M : V2Stack) (b : Bool) (x rest acc : List Bool) (v : StdVar) :
    M.toFinTM2.step (stdCfg M (some StdLabel.splitX) v
        ((b :: x).map some ++ [none] ++ rest.map some) [] acc []) =
      some (stdCfg M (some StdLabel.splitX) (some (some b), none)
        (x.map some ++ [none] ++ rest.map some) [] (b :: acc) []) := by
  change some (TM2.stepAux (stdProg M StdLabel.splitX) v _) = _
  cases b <;> (
    simp [stdProg, TM2.stepAux, stdStk]
    funext j; fin_cases j <;> simp [Function.update, stdStk])

private lemma stdSplitX_runsTo (M : V2Stack) :
    ∀ (x rest acc : List Bool) (v : StdVar),
      RunsTo M.toFinTM2
        (stdCfg M (some StdLabel.splitX) v (x.map some ++ [none] ++ rest.map some) [] acc [])
        (stdCfg M (some StdLabel.revX) (some none, none) (rest.map some) [] (x.reverse ++ acc) [])
        (x.length + 1)
  | [], rest, acc, v => RunsTo.step (stdSplitX_step_nil M rest acc v)
  | b :: x', rest, acc, v => by
    have h1 := RunsTo.step (stdSplitX_step_cons M b x' rest acc v)
    have h2 := stdSplitX_runsTo M x' rest (b :: acc) (some (some b), none)
    have hr : x'.reverse ++ (b :: acc) = (b :: x').reverse ++ acc := by simp
    rw [hr] at h2
    exact (h1.trans h2).mono (by simp; omega)

private lemma stdRevX_runsTo (M : V2Stack) :
    ∀ (r : List Bool) (s0 : List (Option Bool)) (acc : List Bool) (v : StdVar),
      RunsTo M.toFinTM2
        (stdCfg M (some StdLabel.revX) v s0 acc r [])
        (stdCfg M (some (StdLabel.sim ⟨0, M.numStates_pos⟩)) (none, none) s0 (r.reverse ++ acc) [] [])
        (r.length + 1)
  | [], s0, acc, v => RunsTo.step (by
    change some (TM2.stepAux (stdProg M StdLabel.revX) v _) = _
    congr 1; simp [stdProg, TM2.stepAux, stdStk, stdCfg])
  | b :: r', s0, acc, v => by
    have h1 : RunsTo M.toFinTM2
        (stdCfg M (some StdLabel.revX) v s0 acc (b :: r') [])
        (stdCfg M (some StdLabel.revX) (none, some b) s0 (b :: acc) r' []) 1 :=
      RunsTo.step (by
        change some (TM2.stepAux (stdProg M StdLabel.revX) v _) = _
        congr 1; cases b <;> (
          simp [stdProg, TM2.stepAux, stdStk, stdCfg]
          funext j; fin_cases j <;> simp [Function.update, stdStk]))
    have h2 := stdRevX_runsTo M r' s0 (b :: acc) (none, some b)
    have hr : r'.reverse ++ (b :: acc) = (b :: r').reverse ++ acc := by simp
    rw [hr] at h2
    exact (h1.trans h2).mono (by simp; omega)

private lemma stdClear_runsTo (M : V2Stack) (out : Bool) :
    ∀ (s0 : List (Option Bool)) (s1 s2 : List Bool) (v : StdVar),
      RunsTo M.toFinTM2
        (stdCfg M (some (StdLabel.clear0 out)) v s0 s1 s2 [])
        (haltList M.toFinTM2 [out])
        (s0.length + s1.length + s2.length + 3) := by
  intro s0 s1 s2 v
  have h0 : ∀ (a : List (Option Bool)) (va : StdVar),
      RunsTo M.toFinTM2 (stdCfg M (some (StdLabel.clear0 out)) va a s1 s2 [])
        (stdCfg M (some (StdLabel.clear1 out)) (none, none) [] s1 s2 []) (a.length + 1) := by
    intro a; induction a with
    | nil =>
      intro va; exact RunsTo.step (by
        change some (TM2.stepAux (stdProg M (StdLabel.clear0 out)) va _) = _
        congr 1; simp [stdProg, TM2.stepAux, stdStk, stdCfg])
    | cons h tl ih =>
      intro va
      exact ((RunsTo.step (by
        change some (TM2.stepAux (stdProg M (StdLabel.clear0 out)) va _) = _
        congr 1; simp [stdProg, TM2.stepAux, stdStk, stdCfg]
        funext j; fin_cases j <;> simp [Function.update, stdStk])).trans
        (ih (some h, none))).mono (by simp; omega)
  have h1 : ∀ (b : List Bool) (vb : StdVar),
      RunsTo M.toFinTM2 (stdCfg M (some (StdLabel.clear1 out)) vb [] b s2 [])
        (stdCfg M (some (StdLabel.clear2 out)) (none, none) [] [] s2 []) (b.length + 1) := by
    intro b; induction b with
    | nil =>
      intro vb; exact RunsTo.step (by
        change some (TM2.stepAux (stdProg M (StdLabel.clear1 out)) vb _) = _
        congr 1; simp [stdProg, TM2.stepAux, stdStk, stdCfg])
    | cons h tl ih =>
      intro vb
      exact ((RunsTo.step (by
        change some (TM2.stepAux (stdProg M (StdLabel.clear1 out)) vb _) = _
        congr 1; simp [stdProg, TM2.stepAux, stdStk, stdCfg]
        funext j; fin_cases j <;> simp [Function.update, stdStk])).trans
        (ih (none, some h))).mono (by simp; omega)
  have h2 : ∀ (c : List Bool) (vc : StdVar),
      RunsTo M.toFinTM2 (stdCfg M (some (StdLabel.clear2 out)) vc [] [] c [])
        (haltList M.toFinTM2 [out]) (c.length + 1) := by
    intro c; induction c with
    | nil =>
      intro vc; exact RunsTo.step (by
        change some (TM2.stepAux (stdProg M (StdLabel.clear2 out)) vc _) = _
        congr 1; simp [stdProg, TM2.stepAux, stdStk, haltList, V2Stack.toFinTM2]
        funext j; fin_cases j <;> rfl)
    | cons h tl ih =>
      intro vc
      exact ((RunsTo.step (by
        change some (TM2.stepAux (stdProg M (StdLabel.clear2 out)) vc _) = _
        congr 1; simp [stdProg, TM2.stepAux, stdStk, stdCfg]
        funext j; fin_cases j <;> simp [Function.update, stdStk])).trans
        (ih (none, some h))).mono (by simp; omega)
  exact ((h0 s0 v).trans ((h1 s1 (none, none)).trans (h2 s2 (none, none)))).mono (by omega)

private lemma stdSim_step_eq (M : V2Stack) (c : V2Cfg M.numStates) (v : StdVar) :
    M.toFinTM2.step (stdCfg M (some (StdLabel.sim c.q)) v (c.s1.map some) c.s0 [] []) =
      some (match M.δ c.q c.s0.head? c.s1.head? with
        | .accept => stdCfg M (some (StdLabel.clear0 true))
            ((c.s1.map some).head?, c.s0.head?) (c.s1.map some) c.s0 [] []
        | .reject => stdCfg M (some (StdLabel.clear0 false))
            ((c.s1.map some).head?, c.s0.head?) (c.s1.map some) c.s0 [] []
        | .step q' op0 op1 => stdCfg M (some (StdLabel.sim q'))
            ((c.s1.map some).head?, c.s0.head?) ((op1.apply c.s1).map some) (op0.apply c.s0) [] []) := by
  rcases c with ⟨q, s0, s1⟩
  have hstep1 : ∀ (op0 op1 : StackOp) (q' : Fin M.numStates) (vv : StdVar),
      TM2.stepAux (V2Stack.stackOpStmt 1 rfl op0 (stack0OpStmt op1 (TM2.Stmt.goto fun _ => StdLabel.sim q')))
        vv (stdStk (s1.map some) s0 [] []) =
      stdCfg M (some (StdLabel.sim q')) vv ((op1.apply s1).map some) (op0.apply s0) [] [] := by
    intro op0 op1 q' vv
    cases op0 <;> cases op1 <;> (
      simp only [V2Stack.stackOpStmt, stack0OpStmt, StackOp.apply, TM2.stepAux, stdCfg]
      try (congr 1; funext j; fin_cases j <;> (cases s1 <;> simp [stdStk])))
  have haux : ∀ (a b : Option Bool), s0.head? = a → s1.head? = b →
      TM2.stepAux (stdProg M (StdLabel.sim q)) v (stdStk (s1.map some) s0 [] []) =
        (match M.δ q a b with
          | .accept => stdCfg M (some (StdLabel.clear0 true)) (b.map some, a) (s1.map some) s0 [] []
          | .reject => stdCfg M (some (StdLabel.clear0 false)) (b.map some, a) (s1.map some) s0 [] []
          | .step q' op0 op1 => stdCfg M (some (StdLabel.sim q'))
              (b.map some, a) ((op1.apply s1).map some) (op0.apply s0) [] []) := by
    intro a b ha hb
    have hmap : (s1.map some).head? = b.map some := by rw [List.head?_map, hb]
    simp only [stdProg, TM2.stepAux, stdStk, ha, hmap]
    cases a with
    | none => cases b with
      | none =>
        simp [flattenOpt]
        cases M.δ q none none <;> first | exact hstep1 _ _ _ _ | rfl
      | some b0 => cases b0 <;> (
        simp [flattenOpt]
        cases M.δ q none _ <;> first | exact hstep1 _ _ _ _ | rfl)
    | some a0 => cases a0 <;> cases b with
      | none =>
        simp [flattenOpt]
        cases M.δ q _ none <;> first | exact hstep1 _ _ _ _ | rfl
      | some b0 => cases b0 <;> (
        simp [flattenOpt]
        cases M.δ q _ _ <;> first | exact hstep1 _ _ _ _ | rfl)
  change some (TM2.stepAux (stdProg M (StdLabel.sim q)) v (stdStk (s1.map some) s0 [] [])) = _
  congr 1
  rw [haux s0.head? s1.head? rfl rfl]
  rw [List.head?_map]
  rfl

private lemma stdClear_reaches_out (M : V2Stack) (out : Bool) :
    ∀ (k : ℕ) (s0 : List (Option Bool)) (s1 s2 : List Bool) (v : StdVar) (out' : Bool),
      (flip bind M.toFinTM2.step)^[k] (some (stdCfg M (some (StdLabel.clear0 out)) v s0 s1 s2 [])) =
        some (haltList M.toFinTM2 [out']) → out = out' := by
  have hst0_nil : ∀ s1 s2 v, M.toFinTM2.step (stdCfg M (some (StdLabel.clear0 out)) v [] s1 s2 []) =
      some (stdCfg M (some (StdLabel.clear1 out)) (none, none) [] s1 s2 []) := by
    intro s1 s2 v; change some (TM2.stepAux (stdProg M (StdLabel.clear0 out)) v _) = _
    simp [stdProg, TM2.stepAux, stdStk, stdCfg]
  have hst0_cons : ∀ (h : Option Bool) tl s1 s2 v,
      M.toFinTM2.step (stdCfg M (some (StdLabel.clear0 out)) v (h :: tl) s1 s2 []) =
      some (stdCfg M (some (StdLabel.clear0 out)) (some h, none) tl s1 s2 []) := by
    intro h tl s1 s2 v; change some (TM2.stepAux (stdProg M (StdLabel.clear0 out)) v _) = _
    simp [stdProg, TM2.stepAux, stdStk, stdCfg]; funext j; fin_cases j <;> simp [stdStk]
  have hst1_nil : ∀ s2 v, M.toFinTM2.step (stdCfg M (some (StdLabel.clear1 out)) v [] [] s2 []) =
      some (stdCfg M (some (StdLabel.clear2 out)) (none, none) [] [] s2 []) := by
    intro s2 v; change some (TM2.stepAux (stdProg M (StdLabel.clear1 out)) v _) = _
    simp [stdProg, TM2.stepAux, stdStk, stdCfg]
  have hst1_cons : ∀ (h : Bool) tl s2 v,
      M.toFinTM2.step (stdCfg M (some (StdLabel.clear1 out)) v [] (h :: tl) s2 []) =
      some (stdCfg M (some (StdLabel.clear1 out)) (none, some h) [] tl s2 []) := by
    intro h tl s2 v; change some (TM2.stepAux (stdProg M (StdLabel.clear1 out)) v _) = _
    simp [stdProg, TM2.stepAux, stdStk, stdCfg]; funext j; fin_cases j <;> simp [stdStk]
  have hst2_nil : ∀ v, M.toFinTM2.step (stdCfg M (some (StdLabel.clear2 out)) v [] [] [] []) =
      some (haltList M.toFinTM2 [out]) := by
    intro v; change some (TM2.stepAux (stdProg M (StdLabel.clear2 out)) v _) = _
    congr 1; simp [stdProg, TM2.stepAux, stdStk, haltList, V2Stack.toFinTM2]
    funext j; fin_cases j <;> rfl
  have hst2_cons : ∀ (h : Bool) tl v,
      M.toFinTM2.step (stdCfg M (some (StdLabel.clear2 out)) v [] [] (h :: tl) []) =
      some (stdCfg M (some (StdLabel.clear2 out)) (none, some h) [] [] tl []) := by
    intro h tl v; change some (TM2.stepAux (stdProg M (StdLabel.clear2 out)) v _) = _
    simp [stdProg, TM2.stepAux, stdStk, stdCfg]; funext j; fin_cases j <;> simp [stdStk]
  have hc2 : ∀ (k : ℕ) (c : List Bool) (vc : StdVar) (out' : Bool),
      (flip bind M.toFinTM2.step)^[k] (some (stdCfg M (some (StdLabel.clear2 out)) vc [] [] c [])) =
        some (haltList M.toFinTM2 [out']) → out = out' := by
    intro k; induction k with
    | zero => intro c vc out' hr; have := congrArg TM2.Cfg.l (Option.some.inj hr); simp [haltList] at this
    | succ k' ih =>
      intro c vc out' hr; rw [Function.iterate_succ_apply] at hr
      dsimp only [flip, bind, Option.bind] at hr
      cases c with
      | nil =>
        rw [hst2_nil] at hr
        cases k' with
        | zero =>
          have h3 := congrArg (fun cfg => cfg.stk (3 : Fin 4)) (Option.some.inj hr)
          simp only [haltList, V2Stack.toFinTM2, ↓reduceDIte] at h3
          have hminj : ∀ {α β : Type} (he : α = β) (x y : β), he.mpr x = he.mpr y → x = y := by
            rintro _ _ rfl _ _ h; exact h
          exact (List.cons.inj (hminj _ [out] [out'] h3)).1
        | succ k'' =>
          have hh := iterate_bind_halted (tm := M.toFinTM2) (c := haltList M.toFinTM2 [out]) (by rfl) k''
          dsimp only [flip, bind, Option.bind] at hh
          rw [hh] at hr; cases hr
      | cons h tl =>
        rw [hst2_cons] at hr; exact ih tl (none, some h) out' hr
  have hc1 : ∀ (k : ℕ) (b s2 : List Bool) (vb : StdVar) (out' : Bool),
      (flip bind M.toFinTM2.step)^[k] (some (stdCfg M (some (StdLabel.clear1 out)) vb [] b s2 [])) =
        some (haltList M.toFinTM2 [out']) → out = out' := by
    intro k; induction k with
    | zero => intro b s2 vb out' hr; have := congrArg TM2.Cfg.l (Option.some.inj hr); simp [haltList] at this
    | succ k' ih =>
      intro b s2 vb out' hr; rw [Function.iterate_succ_apply] at hr
      dsimp only [flip, bind, Option.bind] at hr
      cases b with
      | nil =>
        rw [hst1_nil] at hr; exact hc2 k' s2 (none, none) out' hr
      | cons h tl =>
        rw [hst1_cons] at hr; exact ih tl s2 (none, some h) out' hr
  intro k; induction k with
  | zero => intro s0 s1 s2 v out' hr; have := congrArg TM2.Cfg.l (Option.some.inj hr); simp [haltList] at this
  | succ k' ih =>
    intro s0 s1 s2 v out' hr; rw [Function.iterate_succ_apply] at hr
    dsimp only [flip, bind, Option.bind] at hr
    cases s0 with
    | nil =>
      rw [hst0_nil] at hr; exact hc1 k' s1 s2 (none, none) out' hr
    | cons h tl =>
      rw [hst0_cons] at hr; exact ih tl s1 s2 (some h, none) out' hr

/-- **Standard Mathlib `TM2OutputsInTime` Forward Compilation Theorem:** -/
theorem V2Stack.toFinTM2_outputs_true_of_acceptsIn (M : V2Stack) (x w : List Bool) (t : ℕ)
    (h : M.acceptsIn x w t = true) :
    Nonempty (TM2OutputsInTime M.toFinTM2 (encodePairInput x w) (some [true])
      (3 * x.length + w.length + 3 * t + 6)) := by
  have hsim : ∀ (t : ℕ) (c : V2Cfg M.numStates) (v : StdVar),
      M.acceptsFrom c t = true →
      RunsTo M.toFinTM2 (stdCfg M (some (StdLabel.sim c.q)) v (c.s1.map some) c.s0 [] [])
        (haltList M.toFinTM2 [true]) (c.s0.length + c.s1.length + 3 * t + 4) := by
    intro t; induction t with
    | zero =>
      intro c v ha; unfold V2Stack.acceptsFrom at ha
      cases hδ : M.δ c.q c.s0.head? c.s1.head? with
      | accept =>
        exact ((RunsTo.step (by rw [stdSim_step_eq, hδ])).trans
          (stdClear_runsTo M true (c.s1.map some) c.s0 [] _)).mono (by simp; omega)
      | reject => rw [hδ] at ha; cases ha
      | step _ _ _ => rw [hδ] at ha; cases ha
    | succ t ih =>
      intro c v ha; unfold V2Stack.acceptsFrom at ha
      cases hδ : M.δ c.q c.s0.head? c.s1.head? with
      | accept =>
        exact ((RunsTo.step (by rw [stdSim_step_eq, hδ])).trans
          (stdClear_runsTo M true (c.s1.map some) c.s0 [] _)).mono (by simp; omega)
      | reject => rw [hδ] at ha; cases ha
      | step q' op0 op1 =>
        rw [hδ] at ha
        have h0 := op0.apply_length_le c.s0
        have h1 := op1.apply_length_le c.s1
        exact ((RunsTo.step (by rw [stdSim_step_eq, hδ])).trans
          (ih ⟨q', op0.apply c.s0, op1.apply c.s1⟩ _ ha)).mono (by dsimp; omega)
  have hinit : initList M.toFinTM2 (encodePairInput x w) =
      stdCfg M (some StdLabel.splitX) (none, none) (x.map some ++ [none] ++ w.map some) [] [] [] := by
    simp only [initList, V2Stack.toFinTM2, encodePairInput, stdCfg]
    congr 1; funext j; fin_cases j <;> rfl
  have h1 := stdSplitX_runsTo M x w [] (none, none)
  simp only [List.append_nil] at h1
  have h2 := stdRevX_runsTo M x.reverse (w.map some) [] (some none, none)
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h2
  have h3 := hsim t (M.initCfg x w) (none, none) h
  dsimp only [V2Stack.initCfg] at h3
  have hall := ((h1.trans h2).trans h3).mono
    (m₂ := 3 * x.length + w.length + 3 * t + 6) (by omega)
  rw [← hinit] at hall
  exact ⟨hall.toTM2OutputsInTime⟩

/-- **Standard Mathlib `TM2OutputsInTime` Backward Compilation Theorem:** -/
theorem V2Stack.acceptsIn_of_toFinTM2_outputs_true (M : V2Stack) (x w : List Bool) (m : ℕ)
    (h : TM2OutputsInTime M.toFinTM2 (encodePairInput x w) (some [true]) m) :
    M.acceptsIn x w m = true := by
  have hbwd : ∀ (k : ℕ) (c : V2Cfg M.numStates) (v : StdVar),
      (flip bind M.toFinTM2.step)^[k]
          (some (stdCfg M (some (StdLabel.sim c.q)) v (c.s1.map some) c.s0 [] [])) =
        some (haltList M.toFinTM2 [true]) → M.acceptsFrom c k = true := by
    intro k; induction k with
    | zero =>
      intro c v hr
      have heq := Option.some.inj hr; have := congrArg TM2.Cfg.l heq; simp [haltList] at this
    | succ k' ih =>
      intro c v hr
      rw [Function.iterate_succ_apply] at hr
      change (flip bind M.toFinTM2.step)^[k']
        (M.toFinTM2.step (stdCfg M (some (StdLabel.sim c.q)) v (c.s1.map some) c.s0 [] [])) = _ at hr
      rw [stdSim_step_eq] at hr
      unfold V2Stack.acceptsFrom
      cases hδ : M.δ c.q c.s0.head? c.s1.head? with
      | accept => rfl
      | reject =>
        rw [hδ] at hr
        exact absurd (stdClear_reaches_out M false k' (c.s1.map some) c.s0 [] _ true hr) (by decide)
      | step q' op0 op1 =>
        rw [hδ] at hr
        exact ih ⟨q', op0.apply c.s0, op1.apply c.s1⟩ _ hr
  have hinit : initList M.toFinTM2 (encodePairInput x w) =
      stdCfg M (some StdLabel.splitX) (none, none) (x.map some ++ [none] ++ w.map some) [] [] [] := by
    simp only [initList, V2Stack.toFinTM2, encodePairInput, stdCfg]
    congr 1; funext j; fin_cases j <;> rfl
  rcases h with ⟨⟨steps, hev⟩, hle⟩
  simp only [Option.map_some] at hev
  rw [hinit] at hev
  have h1 := stdSplitX_runsTo M x w [] (none, none)
  simp only [List.append_nil] at h1
  have h2 := stdRevX_runsTo M x.reverse (w.map some) [] (some none, none)
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h2
  rcases h1.trans h2 with ⟨p, _, hp⟩
  have hstep_le : p ≤ steps := by
    by_contra hgt
    obtain ⟨d, hd⟩ : ∃ d, p = steps + (d + 1) := ⟨p - steps - 1, by omega⟩
    rw [hd, show steps + (d + 1) = (d + 1) + steps by omega, Function.iterate_add_apply, hev,
      iterate_bind_halted (tm := M.toFinTM2) (c := haltList M.toFinTM2 [true]) rfl d] at hp
    cases hp
  have hrem : (flip bind M.toFinTM2.step)^[steps - p]
      (some (stdCfg M (some (StdLabel.sim ⟨0, M.numStates_pos⟩)) (none, none)
        (w.map some) x [] [])) = some (haltList M.toFinTM2 [true]) := by
    have : steps = (steps - p) + p := by omega
    rw [this, Function.iterate_add_apply, hp] at hev; exact hev
  exact M.acceptsIn_mono x w (le_trans (Nat.sub_le steps p) hle)
    (hbwd (steps - p) (M.initCfg x w) (none, none) hrem)

/-- **Exact Unbounded `Turing.TM2Outputs` Equivalence:** -/
theorem V2Stack.toFinTM2_outputs_true_iff_exists (M : V2Stack) (x w : List Bool) :
    Nonempty (TM2Outputs M.toFinTM2 (encodePairInput x w) (some [true])) ↔
      ∃ t : ℕ, M.acceptsIn x w t = true := by
  constructor
  · rintro ⟨⟨steps, hev⟩⟩
    exact ⟨steps, M.acceptsIn_of_toFinTM2_outputs_true x w steps ⟨⟨steps, hev⟩, le_refl _⟩⟩
  · rintro ⟨t, ht⟩
    obtain ⟨hout⟩ := M.toFinTM2_outputs_true_of_acceptsIn x w t ht
    exact ⟨hout.toTM2Outputs⟩

/-! ### Concrete Nondeterministic Time Classes -/

/-- Exact-budget nondeterministic time class `NTIME₂(T)` over concrete `V2Stack` verifiers. -/
def InNTIME2 (T : ℕ → ℕ) : DecisionComplexityClass :=
  { L | ∃ M : V2Stack,
      (∀ x w : List Bool, M.haltsIn x w (T x.length) = true) ∧
      ∀ x : List Bool, L x = true ↔ ∃ w : List Bool, M.acceptsIn x w (T x.length) = true }

/-- Equivalent bounded-witness characterization of `InNTIME2 T`. -/
lemma mem_InNTIME2_iff_bounded_witness (T : ℕ → ℕ) (L : DecisionProblem) :
    L ∈ InNTIME2 T ↔
      ∃ M : V2Stack,
        (∀ x w : List Bool, M.haltsIn x w (T x.length) = true) ∧
        ∀ x : List Bool, L x = true ↔
          ∃ w : List Bool, w.length ≤ T x.length + 1 ∧ M.acceptsIn x w (T x.length) = true := by
  constructor
  · rintro ⟨M, hh, hM⟩
    exact ⟨M, hh, fun x => (hM x).trans ⟨fun ⟨w, hw⟩ =>
      ⟨w.take (T x.length + 1), by simp, by rwa [M.acceptsIn_take_witness]⟩,
      fun ⟨w, _, hw⟩ => ⟨w, hw⟩⟩⟩
  · rintro ⟨M, hh, hM⟩
    exact ⟨M, hh, fun x => (hM x).trans ⟨fun ⟨w, _, hw⟩ => ⟨w, hw⟩,
      fun ⟨w, hw⟩ => ⟨w.take (T x.length + 1), by simp, by rwa [M.acceptsIn_take_witness]⟩⟩⟩

/-- Big-`O` nondeterministic time class `NTIME₂(O(T))` over concrete `V2Stack` verifiers. -/
def InNTIME2BigO (T : ℕ → ℕ) : DecisionComplexityClass :=
  { L | ∃ (M : V2Stack) (c b : ℕ),
      (∀ x w : List Bool, M.haltsIn x w (c * T x.length + b) = true) ∧
      ∀ x : List Bool, L x = true ↔ ∃ w : List Bool, M.acceptsIn x w (c * T x.length + b) = true }

/-- Exact-budget nondeterministic time class directly over Mathlib's `Turing.FinTM2`. -/
def InNTIME_FinTM2 (T : ℕ → ℕ) : DecisionComplexityClass :=
  { L | ∃ (tm : FinTM2) (e₀ : Option Bool ≃ tm.Γ tm.k₀) (e₁ : Bool ≃ tm.Γ tm.k₁),
      ∀ x : List Bool, L x = true ↔
        ∃ w : List Bool, w.length ≤ T x.length + 1 ∧
          Nonempty (TM2OutputsInTime tm ((encodePairInput x w).map e₀) (some [e₁ true]) (T x.length)) }

/-- Big-`O` nondeterministic time class directly over Mathlib's `Turing.FinTM2`. -/
def InNTIME_FinTM2BigO (T : ℕ → ℕ) : DecisionComplexityClass :=
  { L | ∃ (tm : FinTM2) (e₀ : Option Bool ≃ tm.Γ tm.k₀) (e₁ : Bool ≃ tm.Γ tm.k₁) (c b : ℕ),
      ∀ x : List Bool, L x = true ↔
        ∃ w : List Bool, w.length ≤ c * T x.length + b ∧
          Nonempty (TM2OutputsInTime tm ((encodePairInput x w).map e₀) (some [e₁ true])
            (c * T x.length + b)) }

lemma InNTIME2_subset_InNTIME2BigO (T : ℕ → ℕ) : InNTIME2 T ⊆ InNTIME2BigO T := by
  rintro L ⟨M, hh, hM⟩
  exact ⟨M, 1, 0, fun x w => by simpa using hh x w, fun x => by simpa using hM x⟩

theorem InNTIME2_mono {T₁ T₂ : ℕ → ℕ} (hle : ∀ n, T₁ n ≤ T₂ n) :
    InNTIME2 T₁ ⊆ InNTIME2 T₂ := by
  rintro L ⟨M, hh, hM⟩
  refine ⟨M, fun x w => M.haltsIn_mono x w (hle x.length) (hh x w), fun x => (hM x).trans ⟨?_, ?_⟩⟩
  · rintro ⟨w, hw⟩; exact ⟨w, M.acceptsIn_mono x w (hle x.length) hw⟩
  · rintro ⟨w, hw⟩; exact ⟨w, by rwa [M.acceptsIn_eq_of_haltsIn x w (hle x.length) (hh x w)] at hw⟩

theorem InNTIME2_poly_mono (k : ℕ) (hk : 1 ≤ k) :
    InNTIME2 (fun n => n ^ k) ⊆ InNTIME2 (fun n => n ^ (k + 1)) := by
  apply InNTIME2_mono; intro n; cases n with
  | zero => rw [Nat.zero_pow (by omega), Nat.zero_pow (by omega)]
  | succ m => exact Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.le_succ k)

theorem InNTIME2BigO_mono {T₁ T₂ : ℕ → ℕ} (hle : ∀ n, T₁ n ≤ T₂ n) :
    InNTIME2BigO T₁ ⊆ InNTIME2BigO T₂ := by
  rintro L ⟨M, c, b, hh, hM⟩
  refine ⟨M, c, b,
    fun x w => M.haltsIn_mono x w (by have := hle x.length; nlinarith) (hh x w),
    fun x => (hM x).trans ⟨?_, ?_⟩⟩
  · rintro ⟨w, hw⟩; exact ⟨w, M.acceptsIn_mono x w (by have := hle x.length; nlinarith) hw⟩
  · rintro ⟨w, hw⟩
    exact ⟨w, by rwa [M.acceptsIn_eq_of_haltsIn x w (by have := hle x.length; nlinarith) (hh x w)] at hw⟩

theorem InNTIME2BigO_poly_mono (k : ℕ) (hk : 1 ≤ k) :
    InNTIME2BigO (fun n => n ^ k) ⊆ InNTIME2BigO (fun n => n ^ (k + 1)) := by
  apply InNTIME2BigO_mono; intro n; cases n with
  | zero => rw [Nat.zero_pow (by omega), Nat.zero_pow (by omega)]
  | succ m => exact Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.le_succ k)

theorem InNTIME2_subset_InNTIME_FinTM2 {T : ℕ → ℕ} (hlin : ∀ n, n ≤ T n) :
    InNTIME2 T ⊆ InNTIME_FinTM2 (fun n => 7 * T n + 7) := by
  rintro L ⟨M, hh, hM⟩
  refine ⟨M.toFinTM2, Equiv.refl _, Equiv.refl _, fun x => ?_⟩
  refine (hM x).trans ⟨?_, ?_⟩
  · rintro ⟨w, hw⟩
    let w' := w.take (T x.length + 1)
    have hw' : M.acceptsIn x w' (T x.length) = true := by rwa [M.acceptsIn_take_witness]
    have hw'_le : w'.length ≤ T x.length + 1 := by
      simp [w']
    have hlen : w'.length ≤ 7 * T x.length + 7 + 1 := by omega
    obtain ⟨hout⟩ := M.toFinTM2_outputs_true_of_acceptsIn x w' (T x.length) hw'
    have hx := hlin x.length
    have hev : TM2OutputsInTime M.toFinTM2
        (List.map (Equiv.refl (Option Bool)) (encodePairInput x w'))
        (Option.map (List.map (Equiv.refl Bool)) (some [true]))
        (7 * T x.length + 7) := by
      have h0 : TM2OutputsInTime M.toFinTM2 (encodePairInput x w') (some [true])
          (7 * T x.length + 7) := ⟨hout.toEvalsTo, le_trans hout.steps_le_m (by omega)⟩
      have hinit : initList M.toFinTM2 (List.map (Equiv.refl (Option Bool)) (encodePairInput x w')) =
          initList M.toFinTM2 (encodePairInput x w') :=
        congrArg (initList M.toFinTM2) (by exact List.map_id (encodePairInput x w'))
      exact ⟨⟨h0.steps, by rw [hinit]; exact h0.evals_in_steps⟩, h0.steps_le_m⟩
    exact ⟨w', hlen, ⟨hev⟩⟩
  · rintro ⟨w, _, ⟨hout⟩⟩
    have hinit : initList M.toFinTM2 (List.map (Equiv.refl (Option Bool)) (encodePairInput x w)) =
        initList M.toFinTM2 (encodePairInput x w) :=
      congrArg (initList M.toFinTM2) (by exact List.map_id (encodePairInput x w))
    have hout' : TM2OutputsInTime M.toFinTM2 (encodePairInput x w) (some [true])
        (7 * T x.length + 7) :=
      ⟨⟨hout.steps, by rw [← hinit]; exact hout.evals_in_steps⟩, hout.steps_le_m⟩
    have hacc := M.acceptsIn_of_toFinTM2_outputs_true x w (7 * T x.length + 7) hout'
    exact ⟨w, by rwa [M.acceptsIn_eq_of_haltsIn x w (by omega) (hh x w)] at hacc⟩

theorem InNTIME2BigO_subset_InNTIME_FinTM2BigO {T : ℕ → ℕ} (hlin : ∀ n, n ≤ T n) :
    InNTIME2BigO T ⊆ InNTIME_FinTM2BigO T := by
  rintro L ⟨M, c, b, hh, hM⟩
  refine ⟨M.toFinTM2, Equiv.refl _, Equiv.refl _, 7 * c + 3, 7 * b + 7, fun x => ?_⟩
  refine (hM x).trans ⟨?_, ?_⟩
  · rintro ⟨w, hw⟩
    let B := c * T x.length + b
    let w' := w.take (B + 1)
    have hw' : M.acceptsIn x w' B = true := by rwa [M.acceptsIn_take_witness]
    have hx := hlin x.length
    have hw'_le : w'.length ≤ B + 1 := by
      simp [w']
    have hlen : w'.length ≤ (7 * c + 3) * T x.length + (7 * b + 7) := by
      dsimp only [B] at hw'_le; nlinarith
    obtain ⟨hout⟩ := M.toFinTM2_outputs_true_of_acceptsIn x w' B hw'
    have hev : TM2OutputsInTime M.toFinTM2
        (List.map (Equiv.refl (Option Bool)) (encodePairInput x w'))
        (Option.map (List.map (Equiv.refl Bool)) (some [true]))
        ((7 * c + 3) * T x.length + (7 * b + 7)) := by
      have h0 : TM2OutputsInTime M.toFinTM2 (encodePairInput x w') (some [true])
          ((7 * c + 3) * T x.length + (7 * b + 7)) :=
        ⟨hout.toEvalsTo, le_trans hout.steps_le_m (by dsimp only [B] at hw'_le ⊢; nlinarith)⟩
      have hinit : initList M.toFinTM2 (List.map (Equiv.refl (Option Bool)) (encodePairInput x w')) =
          initList M.toFinTM2 (encodePairInput x w') :=
        congrArg (initList M.toFinTM2) (by exact List.map_id (encodePairInput x w'))
      exact ⟨⟨h0.steps, by rw [hinit]; exact h0.evals_in_steps⟩, h0.steps_le_m⟩
    exact ⟨w', hlen, ⟨hev⟩⟩
  · rintro ⟨w, _, ⟨hout⟩⟩
    have hinit : initList M.toFinTM2 (List.map (Equiv.refl (Option Bool)) (encodePairInput x w)) =
        initList M.toFinTM2 (encodePairInput x w) :=
      congrArg (initList M.toFinTM2) (by exact List.map_id (encodePairInput x w))
    have hout' : TM2OutputsInTime M.toFinTM2 (encodePairInput x w) (some [true])
        ((7 * c + 3) * T x.length + (7 * b + 7)) :=
      ⟨⟨hout.steps, by rw [← hinit]; exact hout.evals_in_steps⟩, hout.steps_le_m⟩
    have hacc := M.acceptsIn_of_toFinTM2_outputs_true x w ((7 * c + 3) * T x.length + (7 * b + 7)) hout'
    exact ⟨w, by rwa [M.acceptsIn_eq_of_haltsIn x w (by nlinarith) (hh x w)] at hacc⟩

end V2StackModel

/-! ## Section 2: Flat Program Encoding & Concrete `FinTM2` Universal Simulator (`[PROVED]`) -/

section UniversalSimulator

/-- Fixed 20-symbol transition-table alphabet for `V2Stack` machines. -/
inductive ProgSym : Type
  | sep
  | haltAcc
  | haltRej
  | unit
  | stepOp (op0 op1 : StackOp)
  deriving DecidableEq, Repr

/-- Explicit equivalence `ProgSym ≃ Fin 20`. -/
def ProgSym.equivFin : ProgSym ≃ Fin 20 where
  toFun
    | .sep => ⟨0, by omega⟩
    | .haltAcc => ⟨1, by omega⟩
    | .haltRej => ⟨2, by omega⟩
    | .unit => ⟨3, by omega⟩
    | .stepOp op0 op1 =>
      ⟨4 + 4 * (StackOp.equivFin op0).val + (StackOp.equivFin op1).val, by omega⟩
  invFun
    | ⟨0, _⟩ => .sep
    | ⟨1, _⟩ => .haltAcc
    | ⟨2, _⟩ => .haltRej
    | ⟨3, _⟩ => .unit
    | ⟨n + 4, hn⟩ =>
      .stepOp (StackOp.equivFin.symm ⟨n / 4, by omega⟩)
        (StackOp.equivFin.symm ⟨n % 4, by omega⟩)
  left_inv s := by
    cases s with
    | sep | haltAcc | haltRej | unit => rfl
    | stepOp op0 op1 =>
      have h0 := (StackOp.equivFin op0).isLt
      have h1 := (StackOp.equivFin op1).isLt
      simp only [show 4 + 4 * (StackOp.equivFin op0).val + (StackOp.equivFin op1).val =
        (4 * (StackOp.equivFin op0).val + (StackOp.equivFin op1).val) + 4 by omega]
      congr 1
      · have : (4 * (StackOp.equivFin op0).val + (StackOp.equivFin op1).val) / 4 =
            (StackOp.equivFin op0).val := by omega
        simp [this]
      · have : (4 * (StackOp.equivFin op0).val + (StackOp.equivFin op1).val) % 4 =
            (StackOp.equivFin op1).val := by omega
        simp [this]
  right_inv i := by
    rcases i with ⟨n, hn⟩
    match n with
    | 0 | 1 | 2 | 3 => rfl
    | n + 4 =>
      simp only [Equiv.apply_symm_apply]
      ext; simp; omega

instance : Fintype ProgSym := Fintype.ofEquiv (Fin 20) ProgSym.equivFin.symm

/-- Canonical code in `{0, 1, 2}` for `Option Bool`. -/
def optCode : Option Bool → Fin 3
  | none => 0
  | some false => 1
  | some true => 2

def optOfCode : Fin 3 → Option Bool
  | 0 => none
  | 1 => some false
  | 2 => some true

lemma optOfCode_optCode (a : Option Bool) : optOfCode (optCode a) = a := by
  cases a with | none => rfl | some b => cases b <;> rfl

/-- Encode a single `V2Action` as a `.sep`-terminated sequence of `ProgSym`s. -/
def encodeAction {Q : ℕ} : V2Action Q → List ProgSym
  | .accept => [.haltAcc, .sep]
  | .reject => [.haltRej, .sep]
  | .step q' op0 op1 => [.stepOp op0 op1] ++ List.replicate q'.val .unit ++ [.sep]

lemma encodeAction_sep_free_body {Q : ℕ} (act : V2Action Q) :
    ∃ body, encodeAction act = body ++ [.sep] ∧ .sep ∉ body := by
  cases act with
  | accept => exact ⟨[.haltAcc], rfl, by decide⟩
  | reject => exact ⟨[.haltRej], rfl, by decide⟩
  | step q' op0 op1 =>
    refine ⟨[.stepOp op0 op1] ++ List.replicate q'.val .unit, rfl, ?_⟩
    simp [List.mem_replicate]

/-- Encode all 9 transitions of state `q` in order `3 * optCode top0 + optCode top1`. -/
def encodeStateRow (M : V2Stack) (q : Fin M.numStates) : List ProgSym :=
  ([none, some false, some true].flatMap fun a =>
    [none, some false, some true].flatMap fun b =>
      encodeAction (M.δ q a b))

/-- Flat self-delimiting program encoding of a `V2Stack` machine. -/
def encodeProg (M : V2Stack) : List ProgSym :=
  (List.finRange M.numStates).flatMap (encodeStateRow M)

/-- Drop `k` `.sep`-terminated entries from a `List ProgSym`. Matches `univFinTM2.skipEntries`. -/
def dropEntries : ℕ → List ProgSym → Option (List ProgSym)
  | 0, p => some p
  | _ + 1, [] => none
  | k + 1, .sep :: tl => dropEntries k tl
  | k + 1, _ :: tl => dropEntries (k + 1) tl

lemma dropEntries_append_sep (body rest : List ProgSym) (hno : .sep ∉ body) (k : ℕ) :
    dropEntries (k + 1) (body ++ .sep :: rest) = dropEntries k rest := by
  induction body with
  | nil => simp [dropEntries]
  | cons s tl ih =>
    have hs : s ≠ .sep := fun h => hno (h ▸ List.mem_cons_self)
    have htl : .sep ∉ tl := fun h => hno (List.mem_cons_of_mem _ h)
    cases s with
    | sep => exact absurd rfl hs
    | haltAcc | haltRej | unit | stepOp _ _ =>
      simpa [dropEntries] using ih htl

lemma dropEntries_flatMap_get {α : Type*} (L : List α) (f : α → List ProgSym)
    (hno : ∀ a ∈ L, ∃ body, f a = body ++ [.sep] ∧ .sep ∉ body) :
    ∀ (i : ℕ) (a : α), L[i]? = some a →
      dropEntries i (L.flatMap f) = some (f a ++ (L.drop (i + 1)).flatMap f) := by
  induction L with
  | nil => intro i a h; simp at h
  | cons hd tl ih =>
    intro i a h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [dropEntries, List.flatMap_cons]
    | succ i' =>
      simp only [List.getElem?_cons_succ] at h
      obtain ⟨body, hhd, hfree⟩ := hno hd List.mem_cons_self
      have hrec := ih (fun x hx => hno x (List.mem_cons_of_mem _ hx)) i' a h
      rw [List.flatMap_cons, hhd, List.append_assoc, List.singleton_append,
        dropEntries_append_sep body _ hfree i']
      simpa using hrec

/-- Parse a run of `.unit` symbols terminated by `.sep`, matching `univFinTM2.readQ`. -/
def parseUnitsToSep : List ProgSym → Option ℕ
  | .sep :: _ => some 0
  | .unit :: tl => (parseUnitsToSep tl).map (· + 1)
  | _ => none

lemma parseUnitsToSep_replicate (n : ℕ) (rest : List ProgSym) :
    parseUnitsToSep (List.replicate n .unit ++ .sep :: rest) = some n := by
  induction n with
  | zero => simp [parseUnitsToSep]
  | succ n ih => simp [List.replicate_succ, parseUnitsToSep, ih]

lemma parseUnitsToSep_le_length {p : List ProgSym} {u : ℕ}
    (h : parseUnitsToSep p = some u) : u < p.length := by
  induction p generalizing u with
  | nil => simp [parseUnitsToSep] at h
  | cons s tl ih =>
    cases s with
    | sep =>
      simp only [parseUnitsToSep, Option.some.injEq] at h
      subst h; simp
    | unit =>
      simp only [parseUnitsToSep, Option.map_eq_some_iff] at h
      obtain ⟨v, hv, rfl⟩ := h
      have := ih hv; simp; omega
    | haltAcc | haltRej | stepOp _ _ => simp [parseUnitsToSep] at h

/-- Decode the action at the head of `rest` (exact match to `univFinTM2.readAction` + `readQ`). -/
def decodeRest (len : ℕ) : List ProgSym → V2Action (len + 1)
  | .haltAcc :: _ => .accept
  | .haltRej :: _ => .reject
  | .stepOp op0 op1 :: rest =>
    match parseUnitsToSep rest with
    | some u => .step (if h : u < len then ⟨u, by omega⟩ else ⟨len, by omega⟩) op0 op1
    | none => .reject
  | _ => .reject

/-- Direct 0-step-for-0-step interpreter turning ANY `p : List ProgSym` into a `V2Stack` machine.
State `p.length` is a reject-sink for any out-of-bounds state index. -/
def progToV2 (p : List ProgSym) : V2Stack where
  numStates := p.length + 1
  numStates_pos := Nat.succ_pos _
  δ q a b :=
    match dropEntries (9 * q.val + 3 * (optCode a).val + (optCode b).val) p with
    | some rest => decodeRest p.length rest
    | none => .reject

lemma encodeAction_length_pos {Q : ℕ} (act : V2Action Q) : 2 ≤ (encodeAction act).length := by
  cases act with
  | accept | reject => simp [encodeAction]
  | step _ _ _ => simp [encodeAction]

lemma encodeStateRow_flatMap (M : V2Stack) (q : Fin M.numStates) :
    encodeStateRow M q =
      (List.finRange 9).flatMap fun r =>
        encodeAction (M.δ q (optOfCode ⟨r.val / 3, by omega⟩) (optOfCode ⟨r.val % 3, by omega⟩)) := by
  have hfin : List.finRange 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] := by decide
  rw [hfin]
  simp [encodeStateRow, optOfCode, List.flatMap_cons, List.append_assoc]

lemma encodeProg_length_ge (M : V2Stack) : M.numStates ≤ (encodeProg M).length := by
  have hrow : ∀ q : Fin M.numStates, 1 ≤ (encodeStateRow M q).length := by
    intro q
    rw [encodeStateRow_flatMap]
    have hfin : List.finRange 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] := by decide
    rw [hfin]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
    have h0 := encodeAction_length_pos (M.δ q (optOfCode ⟨(0 : Fin 9).val / 3, by omega⟩)
      (optOfCode ⟨(0 : Fin 9).val % 3, by omega⟩))
    omega
  unfold encodeProg
  have hlen : ∀ (L : List (Fin M.numStates)),
      L.length ≤ (L.flatMap (encodeStateRow M)).length := by
    intro L; induction L with
    | nil => simp
    | cons q tl ih =>
      simp only [List.length_cons, List.flatMap_cons, List.length_append]
      have := hrow q; omega
  simpa using hlen (List.finRange M.numStates)

lemma getElem?_finRange_val (n i : ℕ) (hi : i < n) : (List.finRange n)[i]? = some ⟨i, hi⟩ := by
  simp [hi]

lemma dropEntries_encodeProg (M : V2Stack) (q : Fin M.numStates) (a b : Option Bool) :
    ∃ rest,
      dropEntries (9 * q.val + 3 * (optCode a).val + (optCode b).val) (encodeProg M) =
        some (encodeAction (M.δ q a b) ++ rest) := by
  let pairs : List (Fin M.numStates × Fin 9) :=
    (List.finRange M.numStates).flatMap fun s => (List.finRange 9).map (fun r => (s, r))
  let f : Fin M.numStates × Fin 9 → List ProgSym := fun ⟨s, r⟩ =>
    encodeAction (M.δ s (optOfCode ⟨r.val / 3, by omega⟩) (optOfCode ⟨r.val % 3, by omega⟩))
  have heq_prog : encodeProg M = pairs.flatMap f := by
    unfold encodeProg
    have hassoc : ∀ (L : List (Fin M.numStates)),
        L.flatMap (encodeStateRow M) =
          (L.flatMap fun s => (List.finRange 9).map (fun r => (s, r))).flatMap f := by
      intro L; induction L with
      | nil => rfl
      | cons s tl ih =>
        rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_append, ih, encodeStateRow_flatMap]
        congr 1
    exact hassoc (List.finRange M.numStates)
  have hno : ∀ p ∈ pairs, ∃ body, f p = body ++ [.sep] ∧ .sep ∉ body :=
    fun p _ => encodeAction_sep_free_body _
  let rval : Fin 9 := ⟨3 * (optCode a).val + (optCode b).val, by
    have := (optCode a).isLt; have := (optCode b).isLt; omega⟩
  have hidx_get : pairs[9 * q.val + 3 * (optCode a).val + (optCode b).val]? = some (q, rval) := by
    have hqlt := q.isLt
    have hidx : 9 * q.val + 3 * (optCode a).val + (optCode b).val = 9 * q.val + rval.val := by
      dsimp [rval]; omega
    have hget : ∀ (L : List (Fin M.numStates)) (i : ℕ) (s : Fin M.numStates),
        L[i]? = some s →
        (L.flatMap fun x => (List.finRange 9).map (fun r => (x, r)))[9 * i + rval.val]? =
          some (s, rval) := by
      intro L; induction L with
      | nil => intro i s h; simp at h
      | cons hd tl ih =>
        intro i s h
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
          rw [List.flatMap_cons, List.getElem?_append_left (by simp [rval.isLt])]
          have hr := rval.isLt
          simp [hr]
        | succ i' =>
          simp only [List.getElem?_cons_succ] at h
          rw [List.flatMap_cons, List.getElem?_append_right (by simp; omega)]
          have hsub : 9 * (i' + 1) + rval.val - ((List.finRange 9).map (fun r => (hd, r))).length =
              9 * i' + rval.val := by simp; omega
          rw [hsub]; exact ih i' s h
    rw [hidx]
    exact hget (List.finRange M.numStates) q.val q (getElem?_finRange_val M.numStates q.val hqlt)
  rw [heq_prog]
  refine ⟨(pairs.drop (9 * q.val + 3 * (optCode a).val + (optCode b).val + 1)).flatMap f, ?_⟩
  have hdrop := dropEntries_flatMap_get pairs f hno _ (q, rval) hidx_get
  have ha : optOfCode ⟨rval.val / 3, by omega⟩ = a := by
    have h0 := (optCode a).isLt; have h1 := (optCode b).isLt
    have hdiv : rval.val / 3 = (optCode a).val := by dsimp [rval]; omega
    calc optOfCode ⟨rval.val / 3, by omega⟩ = optOfCode (optCode a) := by congr 1; ext; exact hdiv
      _ = a := optOfCode_optCode a
  have hb : optOfCode ⟨rval.val % 3, by omega⟩ = b := by
    have h0 := (optCode a).isLt; have h1 := (optCode b).isLt
    have hmod : rval.val % 3 = (optCode b).val := by dsimp [rval]; omega
    calc optOfCode ⟨rval.val % 3, by omega⟩ = optOfCode (optCode b) := by congr 1; ext; exact hmod
      _ = b := optOfCode_optCode b
  have hf : f (q, rval) = encodeAction (M.δ q a b) := by dsimp [f]; rw [ha, hb]
  rwa [hf] at hdrop

/-- **Exact Simulation Lemma:** `progToV2 (encodeProg M)` agrees with `M` step-for-step on all
inputs, witnesses, and time budgets. -/
theorem progToV2_encodeProg_acceptsIn (M : V2Stack) (x w : List Bool) (t : ℕ) :
    (progToV2 (encodeProg M)).acceptsIn x w t = M.acceptsIn x w t := by
  have hlen : M.numStates ≤ (encodeProg M).length := encodeProg_length_ge M
  suffices h : ∀ (t : ℕ) (q : Fin M.numStates) (s0 s1 : List Bool),
      (progToV2 (encodeProg M)).acceptsFrom ⟨⟨q.val, Nat.lt_succ_of_lt (lt_of_lt_of_le q.isLt hlen)⟩, s0, s1⟩ t =
        M.acceptsFrom ⟨q, s0, s1⟩ t from h t ⟨0, M.numStates_pos⟩ x w
  intro t; induction t with
  | zero =>
    intro q s0 s1
    obtain ⟨rest, hr⟩ := dropEntries_encodeProg M q s0.head? s1.head?
    unfold V2Stack.acceptsFrom
    simp only [progToV2, hr]
    cases M.δ q s0.head? s1.head? with
    | accept => simp [encodeAction, decodeRest]
    | reject => simp [encodeAction, decodeRest]
    | step q' op0 op1 =>
      simp only [encodeAction, List.append_assoc, List.cons_append, List.nil_append,
        decodeRest, parseUnitsToSep_replicate]
  | succ t ih =>
    intro q s0 s1
    obtain ⟨rest, hr⟩ := dropEntries_encodeProg M q s0.head? s1.head?
    unfold V2Stack.acceptsFrom
    simp only [progToV2, hr]
    cases M.δ q s0.head? s1.head? with
    | accept => simp [encodeAction, decodeRest]
    | reject => simp [encodeAction, decodeRest]
    | step q' op0 op1 =>
      have hq' : q'.val < (encodeProg M).length := lt_of_lt_of_le q'.isLt hlen
      simp only [encodeAction, List.append_assoc, List.cons_append, List.nil_append,
        decodeRest, parseUnitsToSep_replicate, hq', ↓reduceDIte]
      exact ih q' (op0.apply s0) (op1.apply s1)

lemma progToV2_encodeProg_haltsIn (M : V2Stack) (x w : List Bool) (t : ℕ) :
    (progToV2 (encodeProg M)).haltsIn x w t = M.haltsIn x w t := by
  have hlen : M.numStates ≤ (encodeProg M).length := encodeProg_length_ge M
  suffices h : ∀ (t : ℕ) (q : Fin M.numStates) (s0 s1 : List Bool),
      (progToV2 (encodeProg M)).haltsFrom ⟨⟨q.val, Nat.lt_succ_of_lt (lt_of_lt_of_le q.isLt hlen)⟩, s0, s1⟩ t =
        M.haltsFrom ⟨q, s0, s1⟩ t from h t ⟨0, M.numStates_pos⟩ x w
  intro t; induction t with
  | zero =>
    intro q s0 s1
    obtain ⟨rest, hr⟩ := dropEntries_encodeProg M q s0.head? s1.head?
    unfold V2Stack.haltsFrom; simp only [progToV2, hr]
    cases M.δ q s0.head? s1.head? with
    | accept => simp [encodeAction, decodeRest]
    | reject => simp [encodeAction, decodeRest]
    | step q' op0 op1 =>
      simp only [encodeAction, List.append_assoc, List.cons_append, List.nil_append,
        decodeRest, parseUnitsToSep_replicate]
  | succ t ih =>
    intro q s0 s1
    obtain ⟨rest, hr⟩ := dropEntries_encodeProg M q s0.head? s1.head?
    unfold V2Stack.haltsFrom; simp only [progToV2, hr]
    cases M.δ q s0.head? s1.head? with
    | accept => simp [encodeAction, decodeRest]
    | reject => simp [encodeAction, decodeRest]
    | step q' op0 op1 =>
      have hq' : q'.val < (encodeProg M).length := lt_of_lt_of_le q'.isLt hlen
      simp only [encodeAction, List.append_assoc, List.cons_append, List.nil_append,
        decodeRest, parseUnitsToSep_replicate, hq', ↓reduceDIte]
      exact ih q' (op0.apply s0) (op1.apply s1)

/-! ### Base-21 Natural Number Encoding (`progToNat` / `natToProg` / `encodeV2` / `decodeV2`) -/

/-- Encode a `List ProgSym` as a natural number in base 21 (`0` = stop, `1..20` = symbol). -/
def progToNat : List ProgSym → ℕ
  | [] => 0
  | s :: tl => (ProgSym.equivFin s).val + 1 + 21 * progToNat tl

/-- Decode a natural number in base 21 back into a `List ProgSym`. -/
def natToProg (m : ℕ) : List ProgSym :=
  if h : m = 0 then []
  else
    let r := m % 21
    if hr : 1 ≤ r ∧ r ≤ 20 then
      ProgSym.equivFin.symm ⟨r - 1, by omega⟩ :: natToProg (m / 21)
    else []
termination_by m
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

lemma natToProg_progToNat (p : List ProgSym) : natToProg (progToNat p) = p := by
  induction p with
  | nil => unfold natToProg; simp [progToNat]
  | cons s tl ih =>
    have hs := (ProgSym.equivFin s).isLt
    have hpos : progToNat (s :: tl) ≠ 0 := by simp [progToNat]
    have hmod : progToNat (s :: tl) % 21 = (ProgSym.equivFin s).val + 1 := by
      simp [progToNat]; omega
    have hdiv : progToNat (s :: tl) / 21 = progToNat tl := by
      simp [progToNat]; omega
    conv_lhs => unfold natToProg
    simp only [hpos, ↓reduceDIte, hmod, hdiv]
    have hrange : 1 ≤ (ProgSym.equivFin s).val + 1 ∧ (ProgSym.equivFin s).val + 1 ≤ 20 := by omega
    rw [dif_pos hrange, ih]
    have : (⟨(ProgSym.equivFin s).val + 1 - 1, by omega⟩ : Fin 20) = ProgSym.equivFin s := by
      ext; simp
    rw [this, Equiv.symm_apply_apply]

lemma natToProg_length_le (m : ℕ) : (natToProg m).length ≤ m := by
  unfold natToProg
  by_cases h0 : m = 0
  · simp [h0]
  · simp only [h0, ↓reduceDIte]
    by_cases hr : 1 ≤ m % 21 ∧ m % 21 ≤ 20
    · rw [dif_pos hr]
      simp only [List.length_cons]
      have ih := natToProg_length_le (m / 21)
      have hlt : m / 21 < m := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
      omega
    · rw [dif_neg hr]; exact Nat.zero_le m
termination_by m
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)

/-- Computable encoding `V2Stack → ℕ`. -/
def encodeV2 (M : V2Stack) : ℕ := progToNat (encodeProg M)

/-- Computable decoding `ℕ → V2Stack` matching `univFinTM2` identically on ALL `m : ℕ`. -/
def decodeV2 (m : ℕ) : V2Stack := progToV2 (natToProg m)

/-- Exact simulation round-trip for `encodeV2` / `decodeV2`. -/
theorem decodeV2_encodeV2_acceptsIn (M : V2Stack) (x w : List Bool) (t : ℕ) :
    (decodeV2 (encodeV2 M)).acceptsIn x w t = M.acceptsIn x w t := by
  simp only [decodeV2, encodeV2, natToProg_progToNat, progToV2_encodeProg_acceptsIn]

/-- Universal bounded-step evaluator on decoded `V2Stack` machines. -/
def univEval (i : ℕ) (x w : List Bool) (t : ℕ) : Bool :=
  (decodeV2 i).acceptsIn x w t

/-- **Exact structural encoding round-trip** (`decodeV2Exact (encodeV2Exact M) = M`):
encodes `(M.numStates, table)` via `Nat.pair` so `decodeV2Exact ∘ encodeV2Exact = id`. -/
def encodeActionNat {Q : ℕ} : V2Action Q → ℕ
  | .accept => 0
  | .reject => 1
  | .step q' op0 op1 =>
    2 + 16 * q'.val + 4 * (StackOp.equivFin op0).val + (StackOp.equivFin op1).val

def decodeActionNat (Q : ℕ) (hQ : 0 < Q) (n : ℕ) : V2Action Q :=
  match n with
  | 0 => .accept
  | 1 => .reject
  | m + 2 =>
    let q' := m / 16
    let rem := m % 16
    .step (if h : q' < Q then ⟨q', h⟩ else ⟨0, hQ⟩)
      (StackOp.equivFin.symm ⟨rem / 4, by omega⟩)
      (StackOp.equivFin.symm ⟨rem % 4, by omega⟩)

lemma decodeActionNat_encodeActionNat {Q : ℕ} (hQ : 0 < Q) (act : V2Action Q) :
    decodeActionNat Q hQ (encodeActionNat act) = act := by
  cases act with
  | accept => rfl
  | reject => rfl
  | step q' op0 op1 =>
    have hq := q'.isLt
    have h0 := (StackOp.equivFin op0).isLt
    have h1 := (StackOp.equivFin op1).isLt
    dsimp only [encodeActionNat]
    have heq : 2 + 16 * q'.val + 4 * (StackOp.equivFin op0).val + (StackOp.equivFin op1).val =
        (16 * q'.val + 4 * (StackOp.equivFin op0).val + (StackOp.equivFin op1).val) + 2 := by omega
    rw [heq]; dsimp only [decodeActionNat]
    have hd : (16 * q'.val + 4 * (StackOp.equivFin op0).val + (StackOp.equivFin op1).val) / 16 =
        q'.val := by omega
    have hm : (16 * q'.val + 4 * (StackOp.equivFin op0).val + (StackOp.equivFin op1).val) % 16 =
        4 * (StackOp.equivFin op0).val + (StackOp.equivFin op1).val := by omega
    simp only [hd, hm, hq, ↓reduceDIte]
    congr 1
    · have : (4 * (StackOp.equivFin op0).val + (StackOp.equivFin op1).val) / 4 =
          (StackOp.equivFin op0).val := by omega
      simp [this]
    · have : (4 * (StackOp.equivFin op0).val + (StackOp.equivFin op1).val) % 4 =
          (StackOp.equivFin op1).val := by omega
      simp [this]

def encodeNatList : List ℕ → ℕ
  | [] => 0
  | x :: xs => Nat.pair x (encodeNatList xs) + 1

def decodeNatList (n : ℕ) : List ℕ :=
  if h : n = 0 then []
  else (Nat.unpair (n - 1)).1 :: decodeNatList (Nat.unpair (n - 1)).2
termination_by n
decreasing_by
  have h1 : (Nat.unpair (n - 1)).2 ≤ n - 1 := Nat.unpair_right_le (n - 1)
  omega

lemma decodeNatList_encodeNatList (L : List ℕ) : decodeNatList (encodeNatList L) = L := by
  induction L with
  | nil => unfold decodeNatList; simp [encodeNatList]
  | cons x xs ih =>
    conv_lhs => unfold decodeNatList
    simp [encodeNatList, Nat.unpair_pair, ih]

/-- Bijective natural-number encoding of `V2Stack` preserving exact structural equality. -/
def encodeV2Exact (M : V2Stack) : ℕ :=
  Nat.pair (M.numStates - 1) <|
    encodeNatList <| (List.finRange M.numStates).flatMap fun q =>
      (List.finRange 9).map fun r =>
        encodeActionNat (M.δ q (optOfCode ⟨r.val / 3, by omega⟩) (optOfCode ⟨r.val % 3, by omega⟩))

/-- Inverse structural decoder for `encodeV2Exact`. -/
def decodeV2Exact (n : ℕ) : V2Stack :=
  let Q := (Nat.unpair n).1 + 1
  let tbl := decodeNatList (Nat.unpair n).2
  { numStates := Q
    numStates_pos := Nat.succ_pos _
    δ := fun q a b =>
      let idx := 9 * q.val + 3 * (optCode a).val + (optCode b).val
      decodeActionNat Q (Nat.succ_pos _) (tbl.getD idx 1) }

theorem decodeV2Exact_encodeV2Exact (M : V2Stack) : decodeV2Exact (encodeV2Exact M) = M := by
  cases M with
  | mk Q hQ δ =>
    have hQeq : Q - 1 + 1 = Q := by omega
    have hget : ∀ (q : Fin Q) (a b : Option Bool),
        ((List.finRange Q).flatMap fun s =>
          (List.finRange 9).map fun r =>
            encodeActionNat (δ s (optOfCode ⟨r.val / 3, by omega⟩) (optOfCode ⟨r.val % 3, by omega⟩))).getD
          (9 * q.val + 3 * (optCode a).val + (optCode b).val) 1 = encodeActionNat (δ q a b) := by
      intro q a b
      let rval : Fin 9 := ⟨3 * (optCode a).val + (optCode b).val, by
        have := (optCode a).isLt; have := (optCode b).isLt; omega⟩
      have haux : ∀ (L : List (Fin Q)) (i : ℕ) (s : Fin Q), L[i]? = some s →
          (L.flatMap fun x => (List.finRange 9).map fun r =>
            encodeActionNat (δ x (optOfCode ⟨r.val / 3, by omega⟩) (optOfCode ⟨r.val % 3, by omega⟩)))[9 * i + rval.val]? =
          some (encodeActionNat (δ s a b)) := by
        intro L; induction L with
        | nil => intro i s h; simp at h
        | cons hd tl ih =>
          intro i s h
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
            rw [List.flatMap_cons, List.getElem?_append_left (by simp [rval.isLt])]
            have h0 := (optCode a).isLt; have h1 := (optCode b).isLt
            have hidx9 : 9 * 0 + rval.val = rval.val := by omega
            rw [hidx9, List.getElem?_map, getElem?_finRange_val 9 rval.val rval.isLt]
            simp only [Option.map_some, Option.some.injEq]
            have ha : optOfCode ⟨rval.val / 3, by omega⟩ = a := by
              have : rval.val / 3 = (optCode a).val := by dsimp [rval]; omega
              calc _ = optOfCode (optCode a) := by congr 1; ext; exact this
                _ = a := optOfCode_optCode a
            have hb : optOfCode ⟨rval.val % 3, by omega⟩ = b := by
              have : rval.val % 3 = (optCode b).val := by dsimp [rval]; omega
              calc _ = optOfCode (optCode b) := by congr 1; ext; exact this
                _ = b := optOfCode_optCode b
            rw [ha, hb]
          | succ i' =>
            simp only [List.getElem?_cons_succ] at h
            rw [List.flatMap_cons, List.getElem?_append_right (by simp; omega)]
            have hsub : 9 * (i' + 1) + rval.val - 9 = 9 * i' + rval.val := by omega
            simp only [List.length_map, List.length_finRange, hsub]
            exact ih i' s h
      have hidx : 9 * q.val + 3 * (optCode a).val + (optCode b).val = 9 * q.val + rval.val := by
        dsimp [rval]; omega
      rw [hidx, List.getD_eq_getElem?_getD, haux (List.finRange Q) q.val q
        (getElem?_finRange_val Q q.val q.isLt)]
      rfl
    let table : List ℕ := (List.finRange Q).flatMap fun s =>
      (List.finRange 9).map fun r =>
        encodeActionNat (δ s (optOfCode ⟨r.val / 3, by omega⟩) (optOfCode ⟨r.val % 3, by omega⟩))
    have hpair : ∀ (p : ℕ × ℕ), p = (Q - 1, encodeNatList table) →
        V2Stack.mk (p.1 + 1) (Nat.succ_pos _)
          (fun q a b => decodeActionNat (p.1 + 1) (Nat.succ_pos _)
            ((decodeNatList p.2).getD (9 * q.val + 3 * (optCode a).val + (optCode b).val) 1)) =
          V2Stack.mk Q hQ δ := by
      rintro ⟨p1, p2⟩ hp
      cases hp
      rw [decodeNatList_encodeNatList]
      have hcongr : ∀ (Q' : ℕ) (hQ' : 0 < Q') (δ' : Fin Q' → Option Bool → Option Bool → V2Action Q')
          (hEQ : Q' = Q), (∀ (q : Fin Q) (a b : Option Bool),
            HEq (δ' (q.cast hEQ.symm) a b) (δ q a b)) →
          (V2Stack.mk Q' hQ' δ') = V2Stack.mk Q hQ δ := by
        intro Q' hQ' δ' hEQ hδ
        subst hEQ
        congr 1; funext q a b; exact eq_of_heq (hδ q a b)
      refine hcongr (Q - 1 + 1) (Nat.succ_pos _) _ hQeq ?_
      intro q a b
      have := hget q a b
      have hcast : (q.cast hQeq.symm).val = q.val := rfl
      simp only [hcast]
      rw [this]
      have : ∀ (Q' : ℕ) (hQ' : 0 < Q') (h : Q' = Q) (act : V2Action Q),
          HEq (decodeActionNat Q' hQ' (encodeActionNat act)) act := by
        intro Q' hQ' h act; subst h
        exact heq_of_eq (decodeActionNat_encodeActionNat hQ' act)
      exact this _ _ hQeq (δ q a b)
    exact hpair (Nat.unpair (Nat.pair (Q - 1) (encodeNatList table))) (Nat.unpair_pair _ _)

/-! ### Concrete 8-Stack Universal `Turing.FinTM2` Simulator (`univFinTM2`) -/

inductive UnivK : Type
  | s0 | s1 | sProg | sProgTmp | sQ | sIdx | sClock | sOut
  deriving DecidableEq

def UnivK.equivFin : UnivK ≃ Fin 8 where
  toFun
    | .s0 => 0 | .s1 => 1 | .sProg => 2 | .sProgTmp => 3
    | .sQ => 4 | .sIdx => 5 | .sClock => 6 | .sOut => 7
  invFun
    | ⟨0, _⟩ => .s0 | ⟨1, _⟩ => .s1 | ⟨2, _⟩ => .sProg | ⟨3, _⟩ => .sProgTmp
    | ⟨4, _⟩ => .sQ | ⟨5, _⟩ => .sIdx | ⟨6, _⟩ => .sClock | ⟨7, _⟩ => .sOut
  left_inv k := by cases k <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype UnivK := Fintype.ofEquiv (Fin 8) UnivK.equivFin.symm

abbrev univΓ : UnivK → Type
  | .s0 | .s1 | .sOut => Bool
  | .sProg | .sProgTmp => ProgSym
  | .sQ | .sIdx | .sClock => Unit

inductive UnivLabel : Type
  | buildIdx | skipCheck | skipOne | readAction | readQ | rewindProg | haltOut (b : Bool)
  deriving DecidableEq

def UnivLabel.equivFin : UnivLabel ≃ Fin 8 where
  toFun
    | .buildIdx => 0 | .skipCheck => 1 | .skipOne => 2 | .readAction => 3
    | .readQ => 4 | .rewindProg => 5 | .haltOut false => 6 | .haltOut true => 7
  invFun
    | ⟨0, _⟩ => .buildIdx | ⟨1, _⟩ => .skipCheck | ⟨2, _⟩ => .skipOne | ⟨3, _⟩ => .readAction
    | ⟨4, _⟩ => .readQ | ⟨5, _⟩ => .rewindProg | ⟨6, _⟩ => .haltOut false | ⟨7, _⟩ => .haltOut true
  left_inv l := by cases l with | haltOut b => cases b <;> rfl | _ => rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype UnivLabel := Fintype.ofEquiv (Fin 8) UnivLabel.equivFin.symm

structure UnivVar where
  top0 : Option Bool
  top1 : Option Bool
  sym  : Option ProgSym
  tick : Option Unit
  deriving DecidableEq

def UnivVar.equivProd : UnivVar ≃ Option Bool × Option Bool × Option ProgSym × Option Unit where
  toFun v := (v.top0, v.top1, v.sym, v.tick)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype UnivVar := Fintype.ofEquiv _ UnivVar.equivProd.symm

def univInitVar : UnivVar := ⟨none, none, none, none⟩

def pushUnitsStmt {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k : K) (hΓ : Γ k = Unit) : ℕ → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | 0, nxt => nxt
  | n + 1, nxt => TM2.Stmt.push k (fun _ => hΓ.symm ▸ ()) (pushUnitsStmt k hΓ n nxt)

private lemma cast_cons_unit {α : Type} (h : α = Unit) (l : List α) :
    (h.symm ▸ ()) :: l = h.symm ▸ (() :: (h ▸ l)) := by subst h; rfl
private lemma cast_nil_rep_unit {α : Type} (h : α = Unit) (l : List α) :
    l = h.symm ▸ (List.replicate 0 () ++ (h ▸ l)) := by subst h; rfl
private lemma cast_succ_rep_unit {α : Type} (h : α = Unit) (n : ℕ) (l : List α) :
    h.symm ▸ (List.replicate n () ++ (h ▸ (h.symm ▸ () :: l))) =
      h.symm ▸ (List.replicate (n + 1) () ++ (h ▸ l)) := by
  subst h; simp [List.replicate_succ']

lemma stepAux_pushUnitsStmt {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k : K) (hΓ : Γ k = Unit) (n : ℕ) (nxt : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ j, List (Γ j)) :
    TM2.stepAux (pushUnitsStmt k hΓ n nxt) v S =
      TM2.stepAux nxt v (Function.update S k (hΓ.symm ▸ (List.replicate n () ++ (hΓ ▸ S k)))) := by
  induction n generalizing S with
  | zero =>
    simp only [pushUnitsStmt, ← cast_nil_rep_unit hΓ (S k), Function.update_eq_self]
  | succ n ih =>
    simp only [pushUnitsStmt, TM2.stepAux, ih, Function.update_self, Function.update_idem,
      cast_succ_rep_unit hΓ n (S k)]

/-- Dispatch a `ProgSym.stepOp` onto stacks `s0` and `s1`. -/
def dispatchStepOps (op0 op1 : StackOp) : TM2.Stmt univΓ UnivLabel UnivVar :=
  V2Stack.stackOpStmt UnivK.s0 rfl op0 <|
  V2Stack.stackOpStmt UnivK.s1 rfl op1 <|
  TM2.Stmt.goto (fun _ => .readQ)

/-- Branch over all 16 pairs `(op0, op1) : StackOp × StackOp` when `v.sym = some (.stepOp op0 op1)`. -/
def branchAllStepOps : TM2.Stmt univΓ UnivLabel UnivVar :=
  let branchOp1 (op0 : StackOp) :=
    TM2.Stmt.branch (fun v => decide (v.sym = some (.stepOp op0 (.push false))))
      (dispatchStepOps op0 (.push false)) <|
    TM2.Stmt.branch (fun v => decide (v.sym = some (.stepOp op0 (.push true))))
      (dispatchStepOps op0 (.push true)) <|
    TM2.Stmt.branch (fun v => decide (v.sym = some (.stepOp op0 .pop)))
      (dispatchStepOps op0 .pop) <|
    dispatchStepOps op0 .keep
  TM2.Stmt.branch (fun v => decide (v.sym = some (.stepOp (.push false) (.push false)) ∨
      v.sym = some (.stepOp (.push false) (.push true)) ∨
      v.sym = some (.stepOp (.push false) .pop) ∨
      v.sym = some (.stepOp (.push false) .keep))) (branchOp1 (.push false)) <|
  TM2.Stmt.branch (fun v => decide (v.sym = some (.stepOp (.push true) (.push false)) ∨
      v.sym = some (.stepOp (.push true) (.push true)) ∨
      v.sym = some (.stepOp (.push true) .pop) ∨
      v.sym = some (.stepOp (.push true) .keep))) (branchOp1 (.push true)) <|
  TM2.Stmt.branch (fun v => decide (v.sym = some (.stepOp .pop (.push false)) ∨
      v.sym = some (.stepOp .pop (.push true)) ∨
      v.sym = some (.stepOp .pop .pop) ∨
      v.sym = some (.stepOp .pop .keep))) (branchOp1 .pop) <|
  branchOp1 .keep

lemma stepAux_branchAllStepOps (op0 op1 : StackOp) (t0 t1 : Option Bool) (tk : Option Unit)
    (S : ∀ j : UnivK, List (univΓ j)) :
    TM2.stepAux branchAllStepOps ⟨t0, t1, some (.stepOp op0 op1), tk⟩ S =
      TM2.stepAux (dispatchStepOps op0 op1) ⟨t0, t1, some (.stepOp op0 op1), tk⟩ S := by
  cases op0 <;> (try rename_i b0; cases b0) <;>
    cases op1 <;> (try rename_i b1; cases b1) <;>
    simp [branchAllStepOps]

/-- Program table of `univFinTM2`, defined separately for transparent step reduction. -/
def univProg : UnivLabel → TM2.Stmt univΓ UnivLabel UnivVar
  | .buildIdx =>
    TM2.Stmt.pop .sQ (fun v t => { v with tick := t }) <|
    TM2.Stmt.branch (fun v => decide (v.tick = some ()))
      (pushUnitsStmt .sIdx rfl 9 (TM2.Stmt.goto (fun _ => .buildIdx))) <|
    TM2.Stmt.peek .s0 (fun v a => { v with top0 := a }) <|
    TM2.Stmt.peek .s1 (fun v b => { v with top1 := b }) <|
    let addOff (n : ℕ) := pushUnitsStmt .sIdx rfl n (TM2.Stmt.goto (fun _ => .skipCheck))
    let brB (a : Option Bool) :=
      TM2.Stmt.branch (fun v => decide (v.top1 = none)) (addOff (3 * (optCode a).val))
        (TM2.Stmt.branch (fun v => decide (v.top1 = some false)) (addOff (3 * (optCode a).val + 1))
          (addOff (3 * (optCode a).val + 2)))
    TM2.Stmt.branch (fun v => decide (v.top0 = none)) (brB none)
      (TM2.Stmt.branch (fun v => decide (v.top0 = some false)) (brB (some false))
        (brB (some true)))
  | .skipCheck =>
    TM2.Stmt.pop .sIdx (fun v t => { v with tick := t }) <|
    TM2.Stmt.branch (fun v => decide (v.tick = some ()))
      (TM2.Stmt.goto (fun _ => .skipOne))
      (TM2.Stmt.goto (fun _ => .readAction))
  | .skipOne =>
    TM2.Stmt.pop .sProg (fun v s => { v with sym := s }) <|
    TM2.Stmt.branch (fun v => decide (v.sym = none))
      (TM2.Stmt.goto (fun _ => .haltOut false)) <|
    TM2.Stmt.push .sProgTmp (fun v => v.sym.getD .sep) <|
    TM2.Stmt.branch (fun v => decide (v.sym = some .sep))
      (TM2.Stmt.goto (fun _ => .skipCheck))
      (TM2.Stmt.goto (fun _ => .skipOne))
  | .readAction =>
    TM2.Stmt.pop .sProg (fun v s => { v with sym := s }) <|
    TM2.Stmt.branch (fun v => decide (v.sym = some .haltAcc))
      (TM2.Stmt.goto (fun _ => .haltOut true)) <|
    TM2.Stmt.branch (fun v => decide (v.sym = some .haltRej))
      (TM2.Stmt.goto (fun _ => .haltOut false)) <|
    TM2.Stmt.branch (fun v => decide (v.sym = none ∨ v.sym = some .sep ∨ v.sym = some .unit))
      (TM2.Stmt.goto (fun _ => .haltOut false)) <|
    TM2.Stmt.push .sProgTmp (fun v => v.sym.getD .sep) <|
    TM2.Stmt.pop .sClock (fun v t => { v with tick := t }) <|
    TM2.Stmt.branch (fun v => decide (v.tick = none))
      (TM2.Stmt.goto (fun _ => .haltOut false))
      branchAllStepOps
  | .readQ =>
    TM2.Stmt.pop .sProg (fun v s => { v with sym := s }) <|
    TM2.Stmt.branch (fun v => decide (v.sym = some .unit))
      (TM2.Stmt.push .sProgTmp (fun _ => .unit) <|
       TM2.Stmt.push .sQ (fun _ => ()) <|
       TM2.Stmt.goto (fun _ => .readQ)) <|
    TM2.Stmt.branch (fun v => decide (v.sym = some .sep))
      (TM2.Stmt.push .sProgTmp (fun _ => .sep) <|
       TM2.Stmt.goto (fun _ => .rewindProg)) <|
    TM2.Stmt.goto (fun _ => .haltOut false)
  | .rewindProg =>
    TM2.Stmt.pop .sProgTmp (fun v s => { v with sym := s }) <|
    TM2.Stmt.branch (fun v => decide (v.sym = none))
      (TM2.Stmt.goto (fun _ => .buildIdx)) <|
    TM2.Stmt.push .sProg (fun v => v.sym.getD .sep) <|
    TM2.Stmt.goto (fun _ => .rewindProg)
  | .haltOut b =>
    TM2.Stmt.push .sOut (fun _ => b) TM2.Stmt.halt

/-- Concrete 8-stack universal `Turing.FinTM2` simulator for `progToV2`. -/
def univFinTM2 : FinTM2 where
  K := UnivK
  k₀ := .s0
  k₁ := .sOut
  Γ := univΓ
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  Λ := UnivLabel
  main := .buildIdx
  σ := UnivVar
  initialState := univInitVar
  m := univProg

def univStk (s0 s1 : List Bool) (sProg sProgTmp : List ProgSym)
    (sQ sIdx sClock : List Unit) (sOut : List Bool) : ∀ k : UnivK, List (univΓ k)
  | .s0 => s0 | .s1 => s1 | .sProg => sProg | .sProgTmp => sProgTmp
  | .sQ => sQ | .sIdx => sIdx | .sClock => sClock | .sOut => sOut

abbrev univCfg (l : Option UnivLabel) (v : UnivVar) (s0 s1 : List Bool)
    (sProg sProgTmp : List ProgSym) (sQ sIdx sClock : List Unit) (sOut : List Bool) :
    TM2.Cfg univΓ UnivLabel UnivVar :=
  ⟨l, v, univStk s0 s1 sProg sProgTmp sQ sIdx sClock sOut⟩

private lemma univ_buildIdx_runsTo (s0 s1 : List Bool) (p : List ProgSym) (clk : List Unit) :
    ∀ (q idx : ℕ) (v : UnivVar),
      RunsTo univFinTM2
        (univCfg (some UnivLabel.buildIdx) v s0 s1 p [] (List.replicate q ())
          (List.replicate idx ()) clk [])
        (univCfg (some UnivLabel.skipCheck)
          { v with tick := none, top0 := s0.head?, top1 := s1.head? }
          s0 s1 p [] []
          (List.replicate (9 * q + 3 * (optCode s0.head?).val + (optCode s1.head?).val + idx) ())
          clk [])
        (q + 1) := by
  intro q; induction q with
  | zero =>
    intro idx v
    refine RunsTo.step ?_
    change some (TM2.stepAux (univProg UnivLabel.buildIdx) v (univStk s0 s1 p [] [] (List.replicate idx ()) clk [])) = _
    congr 1
    have haux : ∀ (s0' s1' : List Bool),
        TM2.stepAux (univProg UnivLabel.buildIdx) v (univStk s0' s1' p [] [] (List.replicate idx ()) clk []) =
          univCfg (some UnivLabel.skipCheck) { v with tick := none, top0 := s0'.head?, top1 := s1'.head? }
            s0' s1' p [] [] (List.replicate (3 * (optCode s0'.head?).val + (optCode s1'.head?).val + idx) ()) clk [] := by
      intro s0' s1'
      simp only [univProg, TM2.stepAux, List.head?_nil, List.tail_nil, univStk]
      cases s0' with
      | nil => cases s1' with
        | nil => simp [optCode, stepAux_pushUnitsStmt, univCfg, univStk]; funext j; cases j <;> simp [univStk]
        | cons b _ => cases b <;> (simp [optCode, stepAux_pushUnitsStmt, univCfg, univStk, List.replicate_add]; funext j; cases j <;> simp [univStk])
      | cons a _ => cases a <;> cases s1' with
        | nil => simp [optCode, stepAux_pushUnitsStmt, univCfg, univStk, List.replicate_add]; funext j; cases j <;> simp [univStk]
        | cons b _ => cases b <;> (simp [optCode, stepAux_pushUnitsStmt, univCfg, univStk, List.replicate_add]; funext j; cases j <;> simp [univStk])
    simpa only [Nat.mul_zero, Nat.zero_add] using haux s0 s1
  | succ q' ih =>
    intro idx v
    have h1 : RunsTo univFinTM2
        (univCfg (some UnivLabel.buildIdx) v s0 s1 p [] (List.replicate (q' + 1) ())
          (List.replicate idx ()) clk [])
        (univCfg (some UnivLabel.buildIdx) { v with tick := some () } s0 s1 p []
          (List.replicate q' ()) (List.replicate (9 + idx) ()) clk []) 1 := by
      refine RunsTo.step ?_
      change some (TM2.stepAux (univProg UnivLabel.buildIdx) v _) = _
      congr 1
      simp [univProg, TM2.stepAux, univStk, univCfg, List.replicate_succ, stepAux_pushUnitsStmt]
      funext j; cases j <;> simp [univStk, List.replicate_add]
    have h2 := ih (9 + idx) { v with tick := some () }
    have hnum : 9 * q' + 3 * (optCode s0.head?).val + (optCode s1.head?).val + (9 + idx) =
        9 * (q' + 1) + 3 * (optCode s0.head?).val + (optCode s1.head?).val + idx := by omega
    rw [hnum] at h2
    exact (h1.trans h2).mono (by omega)

private lemma univ_haltOut_step (b : Bool) (v : UnivVar) (s0 s1 : List Bool)
    (p tmp : List ProgSym) (sQ sIdx clk : List Unit) :
    univFinTM2.step (univCfg (some (UnivLabel.haltOut b)) v s0 s1 p tmp sQ sIdx clk []) =
      some (univCfg none v s0 s1 p tmp sQ sIdx clk [b]) := by
  change some (TM2.stepAux (univProg (UnivLabel.haltOut b)) v _) = _
  congr 1
  simp [univProg, TM2.stepAux, univCfg]
  funext j; cases j <;> simp [univStk]

private lemma dropEntries_length_le : ∀ {k : ℕ} {p rest : List ProgSym},
    dropEntries k p = some rest → rest.length ≤ p.length
  | 0, _, _, h => by simp [dropEntries] at h; subst h; omega
  | _ + 1, [], _, h => by simp [dropEntries] at h
  | _ + 1, .sep :: tl, rest, h => by
    simp only [dropEntries] at h; exact le_trans (dropEntries_length_le h) (by simp)
  | k + 1, .haltAcc :: tl, rest, h | k + 1, .haltRej :: tl, rest, h
  | k + 1, .unit :: tl, rest, h | k + 1, .stepOp _ _ :: tl, rest, h => by
    simp only [dropEntries] at h; exact le_trans (dropEntries_length_le h) (by simp)

private lemma univ_skipEntries_runsTo (s0 s1 : List Bool) (clk : List Unit) :
    ∀ (p : List ProgSym) (k : ℕ) (tmp : List ProgSym) (v : UnivVar),
      (∀ rest, dropEntries k p = some rest →
        ∃ tmp' v', tmp'.reverse ++ rest = tmp.reverse ++ p ∧
          RunsTo univFinTM2
            (univCfg (some UnivLabel.skipCheck) v s0 s1 p tmp [] (List.replicate k ()) clk [])
            (univCfg (some UnivLabel.readAction) v' s0 s1 rest tmp' [] [] clk [])
            (k + 1 + (p.length - rest.length) + 1)) ∧
      (dropEntries k p = none →
        ∃ cfg : TM2.Cfg univΓ UnivLabel UnivVar,
          RunsTo univFinTM2
            (univCfg (some UnivLabel.skipCheck) v s0 s1 p tmp [] (List.replicate k ()) clk [])
            cfg (k + 1 + p.length + 3) ∧ cfg.l = none ∧ cfg.stk UnivK.sOut = [false]) := by
  have hstep_check_zero : ∀ p tmp v,
      RunsTo univFinTM2
        (univCfg (some UnivLabel.skipCheck) v s0 s1 p tmp [] [] clk [])
        (univCfg (some UnivLabel.readAction) { v with tick := none } s0 s1 p tmp [] [] clk []) 1 := by
    intro p tmp v; refine RunsTo.step ?_
    change some (TM2.stepAux (univProg UnivLabel.skipCheck) v _) = _
    congr 1
    simp [univProg, TM2.stepAux, univStk, univCfg]
  have hstep_check_succ : ∀ p tmp k v,
      RunsTo univFinTM2
        (univCfg (some UnivLabel.skipCheck) v s0 s1 p tmp [] (List.replicate (k + 1) ()) clk [])
        (univCfg (some UnivLabel.skipOne) { v with tick := some () } s0 s1 p tmp []
          (List.replicate k ()) clk []) 1 := by
    intro p tmp k v; refine RunsTo.step ?_
    change some (TM2.stepAux (univProg UnivLabel.skipCheck) v _) = _
    congr 1
    simp [univProg, TM2.stepAux, univStk, univCfg, List.replicate_succ]
    funext j; cases j <;> simp [univStk]
  have hstep_one_nil : ∀ tmp k v,
      RunsTo univFinTM2
        (univCfg (some UnivLabel.skipOne) v s0 s1 [] tmp [] (List.replicate k ()) clk [])
        (univCfg (some (UnivLabel.haltOut false)) { v with sym := none } s0 s1 [] tmp []
          (List.replicate k ()) clk []) 1 := by
    intro tmp k v; refine RunsTo.step ?_
    change some (TM2.stepAux (univProg UnivLabel.skipOne) v _) = _
    congr 1
    simp [univProg, TM2.stepAux, univStk, univCfg]
  have hstep_one_sep : ∀ tl tmp k v,
      RunsTo univFinTM2
        (univCfg (some UnivLabel.skipOne) v s0 s1 (.sep :: tl) tmp [] (List.replicate k ()) clk [])
        (univCfg (some UnivLabel.skipCheck) { v with sym := some .sep } s0 s1 tl (.sep :: tmp) []
          (List.replicate k ()) clk []) 1 := by
    intro tl tmp k v; refine RunsTo.step ?_
    change some (TM2.stepAux (univProg UnivLabel.skipOne) v _) = _
    congr 1
    simp [univProg, TM2.stepAux, univStk, univCfg]
    funext j; cases j <;> simp [univStk]
  have hstep_one_other : ∀ s tl tmp k v, s ≠ .sep →
      RunsTo univFinTM2
        (univCfg (some UnivLabel.skipOne) v s0 s1 (s :: tl) tmp [] (List.replicate k ()) clk [])
        (univCfg (some UnivLabel.skipOne) { v with sym := some s } s0 s1 tl (s :: tmp) []
          (List.replicate k ()) clk []) 1 := by
    intro s tl tmp k v hne; refine RunsTo.step ?_
    change some (TM2.stepAux (univProg UnivLabel.skipOne) v _) = _
    congr 1
    simp [univProg, TM2.stepAux, univStk, univCfg, hne]
    funext j; cases j <;> simp [univStk]
  suffices hboth : ∀ (p : List ProgSym) (k : ℕ) (tmp : List ProgSym) (v : UnivVar),
      ((∀ rest, dropEntries (k + 1) p = some rest →
        ∃ tmp' v', tmp'.reverse ++ rest = tmp.reverse ++ p ∧
          RunsTo univFinTM2
            (univCfg (some UnivLabel.skipOne) v s0 s1 p tmp [] (List.replicate k ()) clk [])
            (univCfg (some UnivLabel.readAction) v' s0 s1 rest tmp' [] [] clk [])
            (k + 1 + (p.length - rest.length) + 1)) ∧
       (dropEntries (k + 1) p = none →
        ∃ cfg : TM2.Cfg univΓ UnivLabel UnivVar,
          RunsTo univFinTM2
            (univCfg (some UnivLabel.skipOne) v s0 s1 p tmp [] (List.replicate k ()) clk [])
            cfg (k + 1 + p.length + 2) ∧ cfg.l = none ∧ cfg.stk UnivK.sOut = [false])) by
    intro p k tmp v
    cases k with
    | zero =>
      refine ⟨fun rest hr => ?_, fun h => by simp [dropEntries] at h⟩
      simp only [dropEntries, Option.some.injEq] at hr; subst hr
      exact ⟨tmp, _, rfl, (hstep_check_zero p tmp v).mono (by omega)⟩
    | succ k' =>
      obtain ⟨hsome, hnone⟩ := hboth p k' tmp { v with tick := some () }
      refine ⟨fun rest hr => ?_, fun hn => ?_⟩
      · obtain ⟨tmp', v', heq, hr'⟩ := hsome rest hr
        exact ⟨tmp', v', heq, ((hstep_check_succ p tmp k' v).trans hr').mono (by omega)⟩
      · obtain ⟨cfg, hr', hl, ho⟩ := hnone hn
        exact ⟨cfg, ((hstep_check_succ p tmp k' v).trans hr').mono (by omega), hl, ho⟩
  intro p; induction p with
  | nil =>
    intro k tmp v
    refine ⟨fun _ h => by simp [dropEntries] at h, fun _ => ?_⟩
    refine ⟨_, ((hstep_one_nil tmp k v).trans
      (RunsTo.step (univ_haltOut_step false _ s0 s1 [] tmp [] _ clk))).mono (by omega), rfl, rfl⟩
  | cons s tl ih =>
    intro k tmp v
    cases s with
    | sep =>
      cases k with
      | zero =>
        refine ⟨fun rest hr => ?_, fun h => by simp [dropEntries] at h⟩
        simp only [dropEntries, Option.some.injEq] at hr; subst hr
        refine ⟨.sep :: tmp, { v with sym := some .sep, tick := none }, by simp, ?_⟩
        exact ((hstep_one_sep tl tmp 0 v).trans
          (hstep_check_zero tl (.sep :: tmp) { v with sym := some .sep })).mono (by simp)
      | succ k' =>
        obtain ⟨ihs, ihn⟩ := ih k' (.sep :: tmp) { v with sym := some .sep, tick := some () }
        refine ⟨fun rest hr => ?_, fun hn => ?_⟩
        · simp only [dropEntries] at hr
          obtain ⟨tmp', v', heq, hr'⟩ := ihs rest hr
          have hrl : rest.length ≤ tl.length := dropEntries_length_le hr
          refine ⟨tmp', v', by simpa [List.reverse_cons, List.append_assoc] using heq, ?_⟩
          exact ((hstep_one_sep tl tmp (k' + 1) v).trans
            ((hstep_check_succ tl (.sep :: tmp) k' { v with sym := some .sep }).trans hr')).mono
            (by simp only [List.length_cons]; omega)
        · simp only [dropEntries] at hn
          obtain ⟨cfg, hr', hl, ho⟩ := ihn hn
          refine ⟨cfg, ?_, hl, ho⟩
          exact ((hstep_one_sep tl tmp (k' + 1) v).trans
            ((hstep_check_succ tl (.sep :: tmp) k' { v with sym := some .sep }).trans hr')).mono
            (by simp only [List.length_cons]; omega)
    | haltAcc =>
      obtain ⟨ihs, ihn⟩ := ih k (.haltAcc :: tmp) { v with sym := some .haltAcc }
      refine ⟨fun rest hr => ?_, fun hn => ?_⟩
      · simp only [dropEntries] at hr; obtain ⟨tmp', v', heq, hr'⟩ := ihs rest hr
        have hrl : rest.length ≤ tl.length := dropEntries_length_le hr
        exact ⟨tmp', v', by simpa [List.reverse_cons, List.append_assoc] using heq,
          ((hstep_one_other .haltAcc tl tmp k v (by decide)).trans hr').mono
            (by simp only [List.length_cons]; omega)⟩
      · simp only [dropEntries] at hn; obtain ⟨cfg, hr', hl, ho⟩ := ihn hn
        exact ⟨cfg, ((hstep_one_other .haltAcc tl tmp k v (by decide)).trans hr').mono
          (by simp only [List.length_cons]; omega), hl, ho⟩
    | haltRej =>
      obtain ⟨ihs, ihn⟩ := ih k (.haltRej :: tmp) { v with sym := some .haltRej }
      refine ⟨fun rest hr => ?_, fun hn => ?_⟩
      · simp only [dropEntries] at hr; obtain ⟨tmp', v', heq, hr'⟩ := ihs rest hr
        have hrl : rest.length ≤ tl.length := dropEntries_length_le hr
        exact ⟨tmp', v', by simpa [List.reverse_cons, List.append_assoc] using heq,
          ((hstep_one_other .haltRej tl tmp k v (by decide)).trans hr').mono
            (by simp only [List.length_cons]; omega)⟩
      · simp only [dropEntries] at hn; obtain ⟨cfg, hr', hl, ho⟩ := ihn hn
        exact ⟨cfg, ((hstep_one_other .haltRej tl tmp k v (by decide)).trans hr').mono
          (by simp only [List.length_cons]; omega), hl, ho⟩
    | unit =>
      obtain ⟨ihs, ihn⟩ := ih k (.unit :: tmp) { v with sym := some .unit }
      refine ⟨fun rest hr => ?_, fun hn => ?_⟩
      · simp only [dropEntries] at hr; obtain ⟨tmp', v', heq, hr'⟩ := ihs rest hr
        have hrl : rest.length ≤ tl.length := dropEntries_length_le hr
        exact ⟨tmp', v', by simpa [List.reverse_cons, List.append_assoc] using heq,
          ((hstep_one_other .unit tl tmp k v (by decide)).trans hr').mono
            (by simp only [List.length_cons]; omega)⟩
      · simp only [dropEntries] at hn; obtain ⟨cfg, hr', hl, ho⟩ := ihn hn
        exact ⟨cfg, ((hstep_one_other .unit tl tmp k v (by decide)).trans hr').mono
          (by simp only [List.length_cons]; omega), hl, ho⟩
    | stepOp op0 op1 =>
      obtain ⟨ihs, ihn⟩ := ih k (.stepOp op0 op1 :: tmp) { v with sym := some (.stepOp op0 op1) }
      refine ⟨fun rest hr => ?_, fun hn => ?_⟩
      · simp only [dropEntries] at hr; obtain ⟨tmp', v', heq, hr'⟩ := ihs rest hr
        have hrl : rest.length ≤ tl.length := dropEntries_length_le hr
        exact ⟨tmp', v', by simpa [List.reverse_cons, List.append_assoc] using heq,
          ((hstep_one_other (.stepOp op0 op1) tl tmp k v (by intro h; cases h)).trans hr').mono
            (by simp only [List.length_cons]; omega)⟩
      · simp only [dropEntries] at hn; obtain ⟨cfg, hr', hl, ho⟩ := ihn hn
        exact ⟨cfg, ((hstep_one_other (.stepOp op0 op1) tl tmp k v (by intro h; cases h)).trans
          hr').mono (by simp only [List.length_cons]; omega), hl, ho⟩

private lemma univ_rewindProg_runsTo (s0 s1 : List Bool) (clk : List Unit) (q : ℕ) :
    ∀ (tmp p : List ProgSym) (v : UnivVar),
      RunsTo univFinTM2
        (univCfg (some UnivLabel.rewindProg) v s0 s1 p tmp (List.replicate q ()) [] clk [])
        (univCfg (some UnivLabel.buildIdx) { v with sym := none } s0 s1 (tmp.reverse ++ p) []
          (List.replicate q ()) [] clk [])
        (tmp.length + 1)
  | [], p, v => by
    refine RunsTo.step ?_
    change some (TM2.stepAux (univProg UnivLabel.rewindProg) v _) = _
    congr 1; simp [univProg, TM2.stepAux, univStk, univCfg]
  | s :: tmp', p, v => by
    have h1 : RunsTo univFinTM2
        (univCfg (some UnivLabel.rewindProg) v s0 s1 p (s :: tmp') (List.replicate q ()) [] clk [])
        (univCfg (some UnivLabel.rewindProg) { v with sym := some s } s0 s1 (s :: p) tmp'
          (List.replicate q ()) [] clk []) 1 := by
      refine RunsTo.step ?_
      change some (TM2.stepAux (univProg UnivLabel.rewindProg) v _) = _
      congr 1; simp [univProg, TM2.stepAux, univStk, univCfg]
      funext j; cases j <;> simp [univStk]
    have h2 := univ_rewindProg_runsTo s0 s1 clk q tmp' (s :: p) { v with sym := some s }
    have hrev : tmp'.reverse ++ (s :: p) = (s :: tmp').reverse ++ p := by simp
    rw [hrev] at h2
    exact (h1.trans h2).mono (by simp; omega)

private lemma univ_readQ_runsTo (s0 s1 : List Bool) (clk : List Unit) :
    ∀ (rest tmp : List ProgSym) (q : ℕ) (v : UnivVar),
      (∀ u, parseUnitsToSep rest = some u →
        ∃ rest' tmp', tmp'.reverse ++ rest' = tmp.reverse ++ rest ∧
          RunsTo univFinTM2
            (univCfg (some UnivLabel.readQ) v s0 s1 rest tmp (List.replicate q ()) [] clk [])
            (univCfg (some UnivLabel.rewindProg) { v with sym := some .sep } s0 s1 rest' tmp'
              (List.replicate (q + u) ()) [] clk [])
            (u + 1)) ∧
      (parseUnitsToSep rest = none →
        ∃ cfg : TM2.Cfg univΓ UnivLabel UnivVar,
          RunsTo univFinTM2
            (univCfg (some UnivLabel.readQ) v s0 s1 rest tmp (List.replicate q ()) [] clk [])
            cfg (rest.length + 2) ∧ cfg.l = none ∧ cfg.stk UnivK.sOut = [false]) := by
  intro rest; induction rest with
  | nil =>
    intro tmp q v
    refine ⟨fun _ h => by simp [parseUnitsToSep] at h, fun _ => ?_⟩
    have h1 : RunsTo univFinTM2
        (univCfg (some UnivLabel.readQ) v s0 s1 [] tmp (List.replicate q ()) [] clk [])
        (univCfg (some (UnivLabel.haltOut false)) { v with sym := none } s0 s1 [] tmp
          (List.replicate q ()) [] clk []) 1 := by
      refine RunsTo.step ?_
      change some (TM2.stepAux (univProg UnivLabel.readQ) v _) = _
      congr 1; simp [univProg, TM2.stepAux, univStk, univCfg]
    exact ⟨_, (h1.trans (RunsTo.step (univ_haltOut_step false _ s0 s1 [] tmp _ [] clk))).mono (by omega),
      rfl, rfl⟩
  | cons s tl ih =>
    intro tmp q v
    cases s with
    | sep =>
      refine ⟨fun u hu => ?_, fun h => by simp [parseUnitsToSep] at h⟩
      simp only [parseUnitsToSep, Option.some.injEq] at hu; subst hu
      refine ⟨tl, .sep :: tmp, by simp, RunsTo.step ?_⟩
      change some (TM2.stepAux (univProg UnivLabel.readQ) v _) = _
      congr 1; simp [univProg, TM2.stepAux, univStk, univCfg]
      funext j; cases j <;> simp [univStk]
    | unit =>
      have h1 : RunsTo univFinTM2
          (univCfg (some UnivLabel.readQ) v s0 s1 (.unit :: tl) tmp (List.replicate q ()) [] clk [])
          (univCfg (some UnivLabel.readQ) { v with sym := some .unit } s0 s1 tl (.unit :: tmp)
            (List.replicate (q + 1) ()) [] clk []) 1 := by
        refine RunsTo.step ?_
        change some (TM2.stepAux (univProg UnivLabel.readQ) v _) = _
        congr 1; simp [univProg, TM2.stepAux, univStk, univCfg, List.replicate_succ]
        funext j; cases j <;> simp [univStk]
      obtain ⟨ihs, ihn⟩ := ih (.unit :: tmp) (q + 1) { v with sym := some .unit }
      refine ⟨fun u hu => ?_, fun hn => ?_⟩
      · simp only [parseUnitsToSep, Option.map_eq_some_iff] at hu
        obtain ⟨u', hu', rfl⟩ := hu
        obtain ⟨r', t', heq, hr⟩ := ihs u' hu'
        have hq : q + 1 + u' = q + (u' + 1) := by omega
        rw [hq] at hr
        exact ⟨r', t', by simpa [List.reverse_cons, List.append_assoc] using heq,
          (h1.trans hr).mono (by omega)⟩
      · simp only [parseUnitsToSep, Option.map_eq_none_iff] at hn
        obtain ⟨cfg, hr, hl, ho⟩ := ihn hn
        exact ⟨cfg, (h1.trans hr).mono (by simp; omega), hl, ho⟩
    | haltAcc =>
      have h1 : RunsTo univFinTM2
          (univCfg (some UnivLabel.readQ) v s0 s1 (.haltAcc :: tl) tmp (List.replicate q ()) [] clk [])
          (univCfg (some (UnivLabel.haltOut false)) { v with sym := some .haltAcc } s0 s1 tl tmp
            (List.replicate q ()) [] clk []) 1 := by
        refine RunsTo.step ?_
        change some (TM2.stepAux (univProg UnivLabel.readQ) v _) = _
        congr 1; simp [univProg, TM2.stepAux, univStk, univCfg]
        funext j; cases j <;> simp [univStk]
      refine ⟨fun _ h => by simp [parseUnitsToSep] at h, fun _ => ?_⟩
      exact ⟨_, (h1.trans (RunsTo.step (univ_haltOut_step false _ s0 s1 tl tmp _ [] clk))).mono
        (by simp), rfl, rfl⟩
    | haltRej =>
      have h1 : RunsTo univFinTM2
          (univCfg (some UnivLabel.readQ) v s0 s1 (.haltRej :: tl) tmp (List.replicate q ()) [] clk [])
          (univCfg (some (UnivLabel.haltOut false)) { v with sym := some .haltRej } s0 s1 tl tmp
            (List.replicate q ()) [] clk []) 1 := by
        refine RunsTo.step ?_
        change some (TM2.stepAux (univProg UnivLabel.readQ) v _) = _
        congr 1; simp [univProg, TM2.stepAux, univStk, univCfg]
        funext j; cases j <;> simp [univStk]
      refine ⟨fun _ h => by simp [parseUnitsToSep] at h, fun _ => ?_⟩
      exact ⟨_, (h1.trans (RunsTo.step (univ_haltOut_step false _ s0 s1 tl tmp _ [] clk))).mono
        (by simp), rfl, rfl⟩
    | stepOp op0 op1 =>
      have h1 : RunsTo univFinTM2
          (univCfg (some UnivLabel.readQ) v s0 s1 (.stepOp op0 op1 :: tl) tmp (List.replicate q ()) [] clk [])
          (univCfg (some (UnivLabel.haltOut false)) { v with sym := some (.stepOp op0 op1) } s0 s1 tl tmp
            (List.replicate q ()) [] clk []) 1 := by
        refine RunsTo.step ?_
        change some (TM2.stepAux (univProg UnivLabel.readQ) v _) = _
        congr 1; simp [univProg, TM2.stepAux, univStk, univCfg]
        funext j; cases j <;> simp [univStk]
      refine ⟨fun _ h => by simp [parseUnitsToSep] at h, fun _ => ?_⟩
      exact ⟨_, (h1.trans (RunsTo.step (univ_haltOut_step false _ s0 s1 tl tmp _ [] clk))).mono
        (by simp), rfl, rfl⟩

private lemma univ_readAction_nil (s0 s1 : List Bool) (tmp : List ProgSym) (clk : List Unit) (v : UnivVar) :
    RunsTo univFinTM2
      (univCfg (some UnivLabel.readAction) v s0 s1 [] tmp [] [] clk [])
      (univCfg (some (UnivLabel.haltOut false)) { v with sym := none } s0 s1 [] tmp [] [] clk []) 1 := by
  refine RunsTo.step ?_
  change some (TM2.stepAux (univProg UnivLabel.readAction) v _) = _
  congr 1; simp [univProg, TM2.stepAux, univStk, univCfg]

private lemma univ_readAction_acc (s0 s1 : List Bool) (tl tmp : List ProgSym) (clk : List Unit) (v : UnivVar) :
    RunsTo univFinTM2
      (univCfg (some UnivLabel.readAction) v s0 s1 (.haltAcc :: tl) tmp [] [] clk [])
      (univCfg (some (UnivLabel.haltOut true)) { v with sym := some .haltAcc } s0 s1 tl tmp [] [] clk []) 1 := by
  refine RunsTo.step ?_
  change some (TM2.stepAux (univProg UnivLabel.readAction) v _) = _
  congr 1; simp [univProg, TM2.stepAux, univStk, univCfg]
  funext j; cases j <;> simp [univStk]

private lemma univ_readAction_rej (s0 s1 : List Bool) (tl tmp : List ProgSym) (clk : List Unit) (v : UnivVar) :
    RunsTo univFinTM2
      (univCfg (some UnivLabel.readAction) v s0 s1 (.haltRej :: tl) tmp [] [] clk [])
      (univCfg (some (UnivLabel.haltOut false)) { v with sym := some .haltRej } s0 s1 tl tmp [] [] clk []) 1 := by
  refine RunsTo.step ?_
  change some (TM2.stepAux (univProg UnivLabel.readAction) v _) = _
  congr 1; simp [univProg, TM2.stepAux, univStk, univCfg]
  funext j; cases j <;> simp [univStk]

private lemma univ_readAction_bad (s : ProgSym) (hb : s = .sep ∨ s = .unit)
    (s0 s1 : List Bool) (tl tmp : List ProgSym) (clk : List Unit) (v : UnivVar) :
    RunsTo univFinTM2
      (univCfg (some UnivLabel.readAction) v s0 s1 (s :: tl) tmp [] [] clk [])
      (univCfg (some (UnivLabel.haltOut false)) { v with sym := some s } s0 s1 tl tmp [] [] clk []) 1 := by
  rcases hb with rfl | rfl <;> (
    refine RunsTo.step ?_
    change some (TM2.stepAux (univProg UnivLabel.readAction) v _) = _
    congr 1; simp [univProg, TM2.stepAux, univStk, univCfg]
    funext j; cases j <;> simp [univStk])

private lemma univ_readAction_step_nil (op0 op1 : StackOp)
    (s0 s1 : List Bool) (tl tmp : List ProgSym) (v : UnivVar) :
    RunsTo univFinTM2
      (univCfg (some UnivLabel.readAction) v s0 s1 (.stepOp op0 op1 :: tl) tmp [] [] [] [])
      (univCfg (some (UnivLabel.haltOut false)) { v with sym := some (.stepOp op0 op1), tick := none }
        s0 s1 tl (.stepOp op0 op1 :: tmp) [] [] [] []) 1 := by
  refine RunsTo.step ?_
  change some (TM2.stepAux (univProg UnivLabel.readAction) v _) = _
  congr 1; simp [univProg, TM2.stepAux, univStk, univCfg]
  funext j; cases j <;> simp [univStk]

private lemma univ_readAction_step_succ (op0 op1 : StackOp)
    (s0 s1 : List Bool) (tl tmp : List ProgSym) (t : ℕ) (v : UnivVar) :
    RunsTo univFinTM2
      (univCfg (some UnivLabel.readAction) v s0 s1 (.stepOp op0 op1 :: tl) tmp [] []
        (List.replicate (t + 1) ()) [])
      (univCfg (some UnivLabel.readQ) { v with sym := some (.stepOp op0 op1), tick := some () }
        (op0.apply s0) (op1.apply s1) tl (.stepOp op0 op1 :: tmp) [] []
        (List.replicate t ()) []) 1 := by
  refine RunsTo.step ?_
  change some (TM2.stepAux (univProg UnivLabel.readAction) v _) = _
  congr 1
  simp [univProg, TM2.stepAux, univStk, stepAux_branchAllStepOps, dispatchStepOps]
  cases op0 <;> cases op1 <;> (
    simp [V2Stack.stackOpStmt, StackOp.apply, TM2.stepAux, univCfg, univStk, List.replicate_succ]
    funext j; cases j <;> simp [univStk])

private lemma univFinTM2_sim_from (p : List ProgSym) :
    ∀ (t : ℕ) (q : ℕ) (hq : q ≤ p.length) (s0 s1 : List Bool) (v : UnivVar),
      ∃ cfg : TM2.Cfg univΓ UnivLabel UnivVar,
        RunsTo univFinTM2
          (univCfg (some UnivLabel.buildIdx) v s0 s1 p [] (List.replicate q ()) []
            (List.replicate t ()) [])
          cfg ((11 * p.length + 14) * (t + 1) + 2) ∧
        cfg.l = none ∧
        cfg.stk UnivK.sOut =
          [(progToV2 p).acceptsFrom ⟨⟨q, by simp [progToV2]; omega⟩, s0, s1⟩ t] := by
  have hdrop_len : ∀ (k : ℕ) (p' r : List ProgSym), dropEntries k p' = some r →
      k ≤ p'.length ∧ r.length ≤ p'.length := by
    intro k p'; induction k generalizing p' with
    | zero => intro r h; simp [dropEntries] at h; subst h; simp
    | succ k' ihd =>
      induction p' with
      | nil => intro r h; simp [dropEntries] at h
      | cons s tl ihp =>
        intro r h; cases s with
        | sep => simp [dropEntries] at h; have := ihd tl r h; simp; omega
        | haltAcc | haltRej | unit | stepOp _ _ =>
          simp [dropEntries] at h; have := ihp r h; simp; omega
  intro t; induction t with
  | zero =>
    intro q hq s0 s1 v
    set idx := 9 * q + 3 * (optCode s0.head?).val + (optCode s1.head?).val
    have h1 := univ_buildIdx_runsTo s0 s1 p [] q 0 v
    simp only [Nat.add_zero] at h1
    obtain ⟨hs, hn⟩ := univ_skipEntries_runsTo s0 s1 [] p idx []
      { v with tick := none, top0 := s0.head?, top1 := s1.head? }
    cases hde : dropEntries idx p with
    | none =>
      obtain ⟨cfg, h2, hl, ho⟩ := hn hde
      have hidx_le : idx ≤ 9 * p.length + 8 := by
        have := (optCode s0.head?).isLt; have := (optCode s1.head?).isLt; omega
      -- Note: use `11 * p.length + 14`? Wait: `q ≤ p.length`, `idx ≤ 9 * p.length + 8`!
      -- `q + 1 + (idx + 1 + p.length + 3) ≤ 11 * p.length + 13`!
      exact ⟨cfg, (h1.trans h2).mono (by omega), hl,
        by simpa [V2Stack.acceptsFrom, progToV2, idx, hde] using ho⟩
    | some rest =>
      obtain ⟨tmp', v', _, h2⟩ := hs rest hde
      obtain ⟨hidx_le, hrest_le⟩ := hdrop_len idx p rest hde
      have hb0 : q + 1 + (idx + 1 + (p.length - rest.length) + 1) + 2 ≤
          (11 * p.length + 14) * (0 + 1) + 2 := by omega
      cases rest with
      | nil =>
        exact ⟨_, (((h1.trans h2).trans (univ_readAction_nil s0 s1 tmp' [] _)).trans
          (RunsTo.step (univ_haltOut_step false _ s0 s1 [] tmp' [] [] []))).mono (by omega),
          rfl, by simp [univStk, V2Stack.acceptsFrom, progToV2, idx, hde, decodeRest]⟩
      | cons s tl =>
        cases s with
        | haltAcc =>
          exact ⟨_, (((h1.trans h2).trans (univ_readAction_acc s0 s1 tl tmp' [] _)).trans
            (RunsTo.step (univ_haltOut_step true _ s0 s1 tl tmp' [] [] []))).mono (by omega),
            rfl, by simp [univStk, V2Stack.acceptsFrom, progToV2, idx, hde, decodeRest]⟩
        | haltRej =>
          exact ⟨_, (((h1.trans h2).trans (univ_readAction_rej s0 s1 tl tmp' [] _)).trans
            (RunsTo.step (univ_haltOut_step false _ s0 s1 tl tmp' [] [] []))).mono (by omega),
            rfl, by simp [univStk, V2Stack.acceptsFrom, progToV2, idx, hde, decodeRest]⟩
        | sep =>
          exact ⟨_, (((h1.trans h2).trans (univ_readAction_bad .sep (Or.inl rfl) s0 s1 tl tmp' [] _)).trans
            (RunsTo.step (univ_haltOut_step false _ s0 s1 tl tmp' [] [] []))).mono (by omega),
            rfl, by simp [univStk, V2Stack.acceptsFrom, progToV2, idx, hde, decodeRest]⟩
        | unit =>
          exact ⟨_, (((h1.trans h2).trans (univ_readAction_bad .unit (Or.inr rfl) s0 s1 tl tmp' [] _)).trans
            (RunsTo.step (univ_haltOut_step false _ s0 s1 tl tmp' [] [] []))).mono (by omega),
            rfl, by simp [univStk, V2Stack.acceptsFrom, progToV2, idx, hde, decodeRest]⟩
        | stepOp op0 op1 =>
          exact ⟨_, (((h1.trans h2).trans (univ_readAction_step_nil op0 op1 s0 s1 tl tmp' _)).trans
            (RunsTo.step (univ_haltOut_step false _ s0 s1 tl _ [] [] []))).mono (by omega),
            rfl, by simp only [V2Stack.acceptsFrom, progToV2, idx, hde, decodeRest]; cases parseUnitsToSep tl <;> rfl⟩
  | succ t ih =>
    intro q hq s0 s1 v
    set idx := 9 * q + 3 * (optCode s0.head?).val + (optCode s1.head?).val
    have h1 := univ_buildIdx_runsTo s0 s1 p (List.replicate (t + 1) ()) q 0 v
    simp only [Nat.add_zero] at h1
    obtain ⟨hs, hn⟩ := univ_skipEntries_runsTo s0 s1 (List.replicate (t + 1) ()) p idx []
      { v with tick := none, top0 := s0.head?, top1 := s1.head? }
    cases hde : dropEntries idx p with
    | none =>
      obtain ⟨cfg, h2, hl, ho⟩ := hn hde
      have hidx_le : idx ≤ 9 * p.length + 8 := by
        have := (optCode s0.head?).isLt; have := (optCode s1.head?).isLt; omega
      have hbd : q + 1 + (idx + 1 + p.length + 3) ≤ (11 * p.length + 14) * (t + 1 + 1) + 2 := by
        nlinarith
      exact ⟨cfg, (h1.trans h2).mono hbd, hl,
        by simpa [V2Stack.acceptsFrom, progToV2, idx, hde] using ho⟩
    | some rest =>
      obtain ⟨tmp', v', hrev, h2⟩ := hs rest hde
      obtain ⟨hidx_le, hrest_le⟩ := hdrop_len idx p rest hde
      simp only [List.reverse_nil, List.nil_append] at hrev
      have hbd1 : q + 1 + (idx + 1 + (p.length - rest.length) + 1) + 2 ≤
          (11 * p.length + 14) * (t + 1 + 1) + 2 := by
        have hsub : p.length - rest.length ≤ p.length := Nat.sub_le _ _
        have hidx_le2 : idx ≤ 9 * p.length + 8 := by
          have := (optCode s0.head?).isLt; have := (optCode s1.head?).isLt; omega
        nlinarith
      cases rest with
      | nil =>
        exact ⟨_, (((h1.trans h2).trans (univ_readAction_nil s0 s1 tmp' _ _)).trans
          (RunsTo.step (univ_haltOut_step false _ s0 s1 [] tmp' [] [] _))).mono (by omega),
          rfl, by simp [univStk, V2Stack.acceptsFrom, progToV2, idx, hde, decodeRest]⟩
      | cons s tl =>
        cases s with
        | haltAcc =>
          exact ⟨_, (((h1.trans h2).trans (univ_readAction_acc s0 s1 tl tmp' _ _)).trans
            (RunsTo.step (univ_haltOut_step true _ s0 s1 tl tmp' [] [] _))).mono (by omega),
            rfl, by simp [univStk, V2Stack.acceptsFrom, progToV2, idx, hde, decodeRest]⟩
        | haltRej =>
          exact ⟨_, (((h1.trans h2).trans (univ_readAction_rej s0 s1 tl tmp' _ _)).trans
            (RunsTo.step (univ_haltOut_step false _ s0 s1 tl tmp' [] [] _))).mono (by omega),
            rfl, by simp [univStk, V2Stack.acceptsFrom, progToV2, idx, hde, decodeRest]⟩
        | sep =>
          exact ⟨_, (((h1.trans h2).trans (univ_readAction_bad .sep (Or.inl rfl) s0 s1 tl tmp' _ _)).trans
            (RunsTo.step (univ_haltOut_step false _ s0 s1 tl tmp' [] [] _))).mono (by omega),
            rfl, by simp [univStk, V2Stack.acceptsFrom, progToV2, idx, hde, decodeRest]⟩
        | unit =>
          exact ⟨_, (((h1.trans h2).trans (univ_readAction_bad .unit (Or.inr rfl) s0 s1 tl tmp' _ _)).trans
            (RunsTo.step (univ_haltOut_step false _ s0 s1 tl tmp' [] [] _))).mono (by omega),
            rfl, by simp [univStk, V2Stack.acceptsFrom, progToV2, idx, hde, decodeRest]⟩
        | stepOp op0 op1 =>
          have h3 := univ_readAction_step_succ op0 op1 s0 s1 tl tmp' t v'
          obtain ⟨hqs, hqn⟩ := univ_readQ_runsTo (op0.apply s0) (op1.apply s1)
            (List.replicate t ()) tl (.stepOp op0 op1 :: tmp') 0
            { v' with sym := some (.stepOp op0 op1), tick := some () }
          cases hpu : parseUnitsToSep tl with
          | none =>
            obtain ⟨cfg, h4, hl, ho⟩ := hqn hpu
            have hbd : q + 1 + (idx + 1 + (p.length - (ProgSym.stepOp op0 op1 :: tl).length) + 1) + 1 +
                (tl.length + 2) ≤ (11 * p.length + 14) * (t + 1 + 1) + 2 := by
              have hidx_le2 : idx ≤ 9 * p.length + 8 := by
                have := (optCode s0.head?).isLt; have := (optCode s1.head?).isLt; omega
              have hsub : p.length - (tl.length + 1) ≤ p.length := Nat.sub_le _ _
              simp only [List.length_cons] at hrest_le ⊢; nlinarith
            exact ⟨cfg, (((h1.trans h2).trans h3).trans h4).mono hbd,
              hl, by rw [ho]; conv_rhs => unfold V2Stack.acceptsFrom; simp [progToV2, idx, hde, decodeRest, hpu]⟩
          | some u =>
            obtain ⟨r', t', hrev', h4⟩ := hqs u hpu
            simp only [Nat.zero_add] at h4
            have hu_lt : u < tl.length := parseUnitsToSep_le_length hpu
            have hu_le : u ≤ p.length := by simp at hrest_le; omega
            have hrev_full : t'.reverse ++ r' = p := by
              calc t'.reverse ++ r'
                  = (.stepOp op0 op1 :: tmp').reverse ++ tl := hrev'
                _ = tmp'.reverse ++ (.stepOp op0 op1 :: tl) := by simp
                _ = p := hrev
            have ht'_len : t'.length ≤ p.length := by
              have := congrArg List.length hrev_full; simp at this; omega
            have h5 := univ_rewindProg_runsTo (op0.apply s0) (op1.apply s1)
              (List.replicate t ()) u t' r'
              { v' with sym := some .sep, tick := some () }
            rw [hrev_full] at h5
            obtain ⟨cfg, h6, hl, ho⟩ := ih u hu_le (op0.apply s0) (op1.apply s1) _
            have hbd : q + 1 + (idx + 1 + (p.length - (ProgSym.stepOp op0 op1 :: tl).length) + 1) + 1 +
                (u + 1) + (t'.length + 1) + ((11 * p.length + 14) * (t + 1) + 2) ≤
                (11 * p.length + 14) * (t + 1 + 1) + 2 := by
              have hsub : p.length - (tl.length + 1) ≤ p.length := Nat.sub_le _ _
              simp only [List.length_cons] at hrest_le ⊢
              nlinarith
            refine ⟨cfg, (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).mono hbd,
              hl, ?_⟩
            have hu_p : u < p.length := by simp at hrest_le; omega
            rw [ho]; conv_rhs => unfold V2Stack.acceptsFrom
            simp only [progToV2, idx, hde, decodeRest, hpu, hu_p, ↓reduceDIte]

/-- **Headline Concrete Universal `Turing.FinTM2` Simulation Theorem (`[PROVED]`):** -/
theorem univFinTM2_sim_exact (p : List ProgSym) (x w : List Bool) (t : ℕ) :
    ∃ cfg : TM2.Cfg univΓ UnivLabel UnivVar,
      RunsTo univFinTM2
        (univCfg (some UnivLabel.buildIdx) univInitVar x w p [] [] [] (List.replicate t ()) [])
        cfg ((11 * p.length + 14) * (t + 1) + 2) ∧
      cfg.l = none ∧
      cfg.stk UnivK.sOut = [(progToV2 p).acceptsIn x w t] := by
  have h := univFinTM2_sim_from p t 0 (Nat.zero_le _) x w univInitVar
  obtain ⟨cfg, hr, hl, ho⟩ := h
  exact ⟨cfg, hr.mono (le_refl _), hl, ho⟩

end UniversalSimulator

/-! ## Section 3: Žák Block Partition & Unconditional Diagonal Lower Bounds (`[PROVED]`) -/

section ZakBlocksAndLowerBound

/-- Computable pairing `bitPair a b := 2 ^ a * (2 * b + 1) - 1`. -/
def bitPair (a b : ℕ) : ℕ := 2 ^ a * (2 * b + 1) - 1

/-- Trailing zero count of a natural number (`trailingZeros (bitPair a b + 1) = a`). -/
def trailingZeros (n : ℕ) : ℕ :=
  if h : n = 0 then 0
  else if n % 2 = 0 then trailingZeros (n / 2) + 1
  else 0
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

/-- Odd part quotient (`oddPart (bitPair a b + 1) = b`). -/
def oddPart (n : ℕ) : ℕ :=
  if h : n = 0 then 0
  else if n % 2 = 0 then oddPart (n / 2)
  else n / 2
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

lemma trailingZeros_bitPair (a b : ℕ) : trailingZeros (bitPair a b + 1) = a := by
  have hpos : 1 ≤ 2 ^ a * (2 * b + 1) := Nat.mul_pos (Nat.two_pow_pos a) (by omega)
  have heq : bitPair a b + 1 = 2 ^ a * (2 * b + 1) := by unfold bitPair; omega
  rw [heq]
  clear hpos heq
  induction a with
  | zero => unfold trailingZeros; simp
  | succ a ih =>
    conv_lhs => unfold trailingZeros
    have hmul : 2 ^ (a + 1) * (2 * b + 1) = 2 * (2 ^ a * (2 * b + 1)) := by ring
    have hne : 2 ^ (a + 1) * (2 * b + 1) ≠ 0 := by rw [hmul]; positivity
    have hmod : 2 ^ (a + 1) * (2 * b + 1) % 2 = 0 := by rw [hmul]; omega
    have hdiv : 2 ^ (a + 1) * (2 * b + 1) / 2 = 2 ^ a * (2 * b + 1) := by rw [hmul]; omega
    simp [hne, hmod, hdiv, ih]

lemma oddPart_bitPair (a b : ℕ) : oddPart (bitPair a b + 1) = b := by
  have hpos : 1 ≤ 2 ^ a * (2 * b + 1) := Nat.mul_pos (Nat.two_pow_pos a) (by omega)
  have heq : bitPair a b + 1 = 2 ^ a * (2 * b + 1) := by unfold bitPair; omega
  rw [heq]
  clear hpos heq
  induction a with
  | zero => unfold oddPart; simp; omega
  | succ a ih =>
    conv_lhs => unfold oddPart
    have hmul : 2 ^ (a + 1) * (2 * b + 1) = 2 * (2 ^ a * (2 * b + 1)) := by ring
    have hne : 2 ^ (a + 1) * (2 * b + 1) ≠ 0 := by rw [hmul]; positivity
    have hmod : 2 ^ (a + 1) * (2 * b + 1) % 2 = 0 := by rw [hmul]; omega
    have hdiv : 2 ^ (a + 1) * (2 * b + 1) / 2 = 2 ^ a * (2 * b + 1) := by rw [hmul]; omega
    simp [hne, hmod, hdiv, ih]

lemma trailingZeros_le_log2 (n : ℕ) : trailingZeros n ≤ Nat.log 2 n := by
  unfold trailingZeros
  split
  · simp
  · rename_i hne
    split
    · rename_i heven
      have ih := trailingZeros_le_log2 (n / 2)
      have hge2 : 2 ≤ n := by omega
      have hlog : Nat.log 2 n = Nat.log 2 (n / 2) + 1 := Nat.log_of_one_lt_of_le (by decide) hge2
      omega
    · exact Nat.zero_le _
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero (by assumption)) (by decide)

lemma oddPart_le (n : ℕ) : oddPart n ≤ n / 2 := by
  unfold oddPart
  split
  · simp
  · rename_i hne
    split
    · have ih := oddPart_le (n / 2); omega
    · omega
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero (by assumption)) (by decide)

/-- Encode a triple `(m, c, b)` using nested `bitPair`. -/
def encodeTripleBits (m c b : ℕ) : ℕ := bitPair m (bitPair c b)

/-- Decode `i` into `(m, c, b)` using `trailingZeros`/`oddPart` twice. -/
def decodeTripleBits (i : ℕ) : ℕ × ℕ × ℕ :=
  let m := trailingZeros (i + 1)
  let r := oddPart (i + 1)
  (m, trailingZeros (r + 1), oddPart (r + 1))

lemma decodeTripleBits_encodeTripleBits (m c b : ℕ) :
    decodeTripleBits (encodeTripleBits m c b) = (m, c, b) := by
  simp [decodeTripleBits, encodeTripleBits, trailingZeros_bitPair, oddPart_bitPair]

lemma decodeTripleBits_bounds (i : ℕ) :
    (decodeTripleBits i).1 ≤ i ∧ (decodeTripleBits i).2.1 ≤ i ∧ (decodeTripleBits i).2.2 ≤ i := by
  cases i with
  | zero => simp [decodeTripleBits, trailingZeros, oddPart]
  | succ i' =>
    dsimp only [decodeTripleBits]
    have hm : trailingZeros (i' + 2) ≤ i' + 1 := by
      have h1 := trailingZeros_le_log2 (i' + 2)
      have h2 : Nat.log 2 (i' + 2) < i' + 2 := Nat.log_lt_self 2 (by omega)
      omega
    have hr : oddPart (i' + 2) ≤ (i' + 2) / 2 := oddPart_le (i' + 2)
    have hc : trailingZeros (oddPart (i' + 2) + 1) ≤ oddPart (i' + 2) := by
      have h1 := trailingZeros_le_log2 (oddPart (i' + 2) + 1)
      have h2 : Nat.log 2 (oddPart (i' + 2) + 1) < oddPart (i' + 2) + 1 := Nat.log_lt_self 2 (by omega)
      omega
    have hb : oddPart (oddPart (i' + 2) + 1) ≤ (oddPart (i' + 2) + 1) / 2 := oddPart_le _
    refine ⟨hm, ?_, ?_⟩
    · exact le_trans hc (by omega)
    · exact le_trans hb (by omega)

/-! ### Exact Žák Block Partition (`zakLo 1 0 = 2`, `zakHi 1 0 = 16`) -/

/-- Left endpoint of block `i` for exponent `k`: `zakLo k 0 = 2`, `zakLo k (i+1) = zakHi k i + 1`. -/
def zakLo (k : ℕ) : ℕ → ℕ
  | 0 => 2
  | i + 1 => 2 ^ ((zakLo k i) ^ k + i + 2) + 1

/-- Right endpoint of block `i` for exponent `k`: `zakHi k i = 2 ^ ((zakLo k i) ^ k + i + 2)`. -/
def zakHi (k i : ℕ) : ℕ := 2 ^ ((zakLo k i) ^ k + i + 2)

lemma zakLo_one_zero : zakLo 1 0 = 2 := rfl
lemma zakHi_one_zero : zakHi 1 0 = 16 := by decide

/-- All Boolean strings of exact length `n`. -/
def allWordsOfLen : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allWordsOfLen n).flatMap fun w => [false :: w, true :: w]

lemma mem_allWordsOfLen_iff (n : ℕ) (w : List Bool) :
    w ∈ allWordsOfLen n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [allWordsOfLen]
  | succ n ih =>
    simp only [allWordsOfLen, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨w', hw', rfl | rfl⟩ <;> simp [(ih w').mp hw']
    · intro hlen; cases w with
      | nil => simp at hlen
      | cons b tl =>
        refine ⟨tl, (ih tl).mpr (by simp at hlen; omega), ?_⟩
        cases b <;> simp

/-- Computable bounded-witness existential search for `V2Stack` machines. -/
def existsWitnessLe (M : V2Stack) (x : List Bool) (bound t : ℕ) : Bool :=
  (List.range (bound + 1)).any fun L => (allWordsOfLen L).any fun w => M.acceptsIn x w t

lemma existsWitnessLe_eq_true_iff (M : V2Stack) (x : List Bool) (bound t : ℕ) :
    existsWitnessLe M x bound t = true ↔
      ∃ w : List Bool, w.length ≤ bound ∧ M.acceptsIn x w t = true := by
  simp only [existsWitnessLe, List.any_eq_true, List.mem_range, mem_allWordsOfLen_iff]
  constructor
  · rintro ⟨L, hL, w, hw, ha⟩; exact ⟨w, by omega, ha⟩
  · rintro ⟨w, hw, ha⟩; exact ⟨w.length, by omega, w, rfl, ha⟩

lemma zak_lo_le_hi (k i : ℕ) : zakLo k i ≤ zakHi k i := by
  unfold zakHi
  cases k with
  | zero =>
    cases i with
    | zero => decide
    | succ j =>
      simp only [zakLo, Nat.pow_zero]
      have hpos : 1 ≤ 2 ^ (1 + j + 2) := Nat.two_pow_pos _
      have heq : 1 + (j + 1) + 2 = (1 + j + 2) + 1 := by omega
      conv_rhs => rw [heq, Nat.pow_succ, Nat.mul_two]
      exact Nat.add_le_add_left hpos _
  | succ k' =>
    have h1 : zakLo (k' + 1) i ≤ (zakLo (k' + 1) i) ^ (k' + 1) :=
      Nat.le_self_pow (Nat.succ_ne_zero k') _
    have h2 := Nat.lt_two_pow_self (n := (zakLo (k' + 1) i) ^ (k' + 1) + i + 2)
    omega

lemma zak_lo_ge_two (k i : ℕ) : 2 ≤ zakLo k i := by
  cases i with
  | zero => simp [zakLo]
  | succ j =>
    simp only [zakLo]
    have : 4 ≤ 2 ^ ((zakLo k j) ^ k + j + 2) :=
      le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
    omega

lemma zak_blocks_disjoint (k : ℕ) {i j : ℕ} (hij : i < j) : zakHi k i < zakLo k j := by
  induction j with
  | zero => omega
  | succ j' ih =>
    have hstep : zakHi k j' < zakLo k (j' + 1) := by simp [zakLo, zakHi]
    by_cases h : i = j'
    · subst h; exact hstep
    · have h1 := ih (by omega)
      have h2 := zak_lo_le_hi k j'
      omega

/-- Wrap `(zakLo k, zakHi k)` into `ComplexityTheory.IntervalPartition` (block `0` pads `[0, 1]`). -/
def zakPartition (k : ℕ) : IntervalPartition where
  lo
    | 0 => 0
    | i + 1 => zakLo k i
  hi
    | 0 => 1
    | i + 1 => zakHi k i
  lo_zero := rfl
  lo_le_hi
    | 0 => Nat.zero_le 1
    | i + 1 => zak_lo_le_hi k i
  lo_succ
    | 0 => rfl
    | _ + 1 => rfl

lemma zak_blocks_cover (k : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    ∃ i : ℕ, zakLo k i ≤ n ∧ n ≤ zakHi k i := by
  have hlo := (zakPartition k).lo_blockOf_le n
  have hhi := (zakPartition k).le_hi_blockOf n
  cases hb : (zakPartition k).blockOf n with
  | zero =>
    rw [hb] at hhi; dsimp [zakPartition] at hhi; omega
  | succ i =>
    rw [hb] at hlo hhi
    exact ⟨i, hlo, hhi⟩

/-- Exact Žák lazy diagonal language over binary strings (computable!). -/
def zakDiagLang (k : ℕ) : DecisionProblem := fun x =>
  if x = List.replicate x.length true ∧ 2 ≤ x.length then
    let n := x.length
    let i := (zakPartition k).blockOf n - 1
    if n < zakHi k i then
      existsWitnessLe (decodeV2 i) (List.replicate (n + 1) true) ((n + 1) ^ k + 1) ((n + 1) ^ k)
    else
      !(existsWitnessLe (decodeV2 i) (List.replicate (zakLo k i) true)
        ((zakLo k i) ^ k + 1) ((zakLo k i) ^ k))
  else false

/-- **Unconditional Exact Nonmembership (`[PROVED]`):**
`zakDiagLang k ∉ InNTIME2 (fun n => n ^ k)`, proved directly via `zak_interval_disagreement`
from `LeanComplexity.ZakDelayedDiagonalization`. -/
theorem zakDiagLang_not_in_NTIME2 (k : ℕ) :
    zakDiagLang k ∉ InNTIME2 (fun n => n ^ k) := by
  rintro ⟨M, _, hM⟩
  let i := encodeV2 M
  let D : ℕ → Bool := fun n => zakDiagLang k (List.replicate n true)
  let Mb : ℕ → Bool := fun n =>
    existsWitnessLe (decodeV2 i) (List.replicate n true) (n ^ k + 1) (n ^ k)
  have hshift : ∀ n, zakLo k i ≤ n → n < zakHi k i → D n = Mb (n + 1) := by
    intro n hlo hlt
    have h2 : 2 ≤ n := le_trans (zak_lo_ge_two k i) hlo
    have hblk : (zakPartition k).blockOf n = i + 1 :=
      (zakPartition k).blockOf_eq_of_mem hlo (Nat.le_of_lt hlt)
    simp [D, Mb, zakDiagLang, h2, hblk, hlt]
  have hflip : D (zakHi k i) = !(Mb (zakLo k i)) := by
    have h2 : 2 ≤ zakHi k i := le_trans (zak_lo_ge_two k i) (zak_lo_le_hi k i)
    have hblk : (zakPartition k).blockOf (zakHi k i) = i + 1 :=
      (zakPartition k).blockOf_eq_of_mem (zak_lo_le_hi k i) (le_refl _)
    simp only [D, Mb, zakDiagLang, List.length_replicate, and_true, h2, ↓reduceIte, hblk,
      Nat.add_sub_cancel, lt_irrefl]
  obtain ⟨n, _, _, hne⟩ :=
    zak_interval_disagreement (zak_lo_le_hi k i) D Mb hshift hflip
  have hEq : D n = Mb n := by
    apply Bool.eq_iff_iff.mpr
    simp only [D, Mb, existsWitnessLe_eq_true_iff]
    rw [hM (List.replicate n true)]
    simp only [List.length_replicate, i, decodeV2_encodeV2_acceptsIn]
    exact ⟨fun ⟨w, hw⟩ => ⟨w.take (n ^ k + 1), by simp, by rwa [M.acceptsIn_take_witness]⟩,
      fun ⟨w, _, hw⟩ => ⟨w, hw⟩⟩
  exact hne hEq

/-! ### Big-`O` Žák Block Partition & Unconditional Nonmembership in `InNTIME2BigO (n^k)` -/

/-- Big-`O` Žák block left endpoint: `zakLoBigO k 0 = 2`,
`zakLoBigO k (i + 1) = 2 ^ (c * (zakLoBigO k i)^k + b + zakLoBigO k i + i + 2) + 1`
where `(m, c, b) = decodeTripleBits i`. -/
def zakLoBigO (k : ℕ) : ℕ → ℕ
  | 0 => 2
  | i + 1 =>
    let (_, c, b) := decodeTripleBits i
    2 ^ (c * (zakLoBigO k i) ^ k + b + zakLoBigO k i + i + 2) + 1

/-- Big-`O` Žák block right endpoint. -/
def zakHiBigO (k i : ℕ) : ℕ :=
  let (_, c, b) := decodeTripleBits i
  2 ^ (c * (zakLoBigO k i) ^ k + b + zakLoBigO k i + i + 2)

lemma zakLoBigO_one_zero : zakLoBigO 1 0 = 2 := rfl
lemma zakHiBigO_one_zero : zakHiBigO 1 0 = 16 := by
  have h : decodeTripleBits 0 = (0, 0, 0) := by
    simp [decodeTripleBits, trailingZeros, oddPart]
  simp [zakHiBigO, zakLoBigO, h]

lemma zakBigO_lo_le_hi (k i : ℕ) : zakLoBigO k i ≤ zakHiBigO k i := by
  unfold zakHiBigO
  cases htri : decodeTripleBits i with
  | mk m cb =>
    cases cb with
    | mk c b =>
      dsimp only
      have hlt := Nat.lt_two_pow_self (n := c * (zakLoBigO k i) ^ k + b + zakLoBigO k i + i + 2)
      omega

lemma zakBigO_lo_ge_two (k i : ℕ) : 2 ≤ zakLoBigO k i := by
  cases i with
  | zero => simp [zakLoBigO]
  | succ j =>
    simp only [zakLoBigO]
    cases decodeTripleBits j with
    | mk m cb =>
      cases cb with
      | mk c b =>
        dsimp only
        have : 4 ≤ 2 ^ (c * (zakLoBigO k j) ^ k + b + zakLoBigO k j + j + 2) :=
          le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
        omega

lemma zakBigO_lo_ge_two_pow (k : ℕ) : ∀ i : ℕ, 2 ^ i ≤ zakLoBigO k i
  | 0 => by simp [zakLoBigO]
  | i + 1 => by
    simp only [zakLoBigO]
    cases decodeTripleBits i with
    | mk m cb =>
      cases cb with
      | mk c b =>
        dsimp only
        have hpow : 2 ^ (i + 1) ≤ 2 ^ (c * (zakLoBigO k i) ^ k + b + zakLoBigO k i + i + 2) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        omega

lemma zakBigO_index_le_log2 (k i n : ℕ) (hlo : zakLoBigO k i ≤ n) : i ≤ Nat.log 2 n := by
  have h1 : 2 ^ i ≤ n := le_trans (zakBigO_lo_ge_two_pow k i) hlo
  exact Nat.le_log_of_pow_le (by decide) h1

/-- Wrap `(zakLoBigO k, zakHiBigO k)` into `ComplexityTheory.IntervalPartition` (block `0` pads `[0, 1]`). -/
def zakBigOPartition (k : ℕ) : IntervalPartition where
  lo
    | 0 => 0
    | i + 1 => zakLoBigO k i
  hi
    | 0 => 1
    | i + 1 => zakHiBigO k i
  lo_zero := rfl
  lo_le_hi
    | 0 => Nat.zero_le 1
    | i + 1 => zakBigO_lo_le_hi k i
  lo_succ
    | 0 => rfl
    | _ + 1 => rfl

/-- Big-`O` Žák lazy diagonal language over binary strings (computable!). -/
def zakDiagLangBigO (k : ℕ) : DecisionProblem := fun x =>
  if x = List.replicate x.length true ∧ 2 ≤ x.length then
    let n := x.length
    let i := (zakBigOPartition k).blockOf n - 1
    let (m, c, b) := decodeTripleBits i
    if n < zakHiBigO k i then
      existsWitnessLe (decodeV2 m) (List.replicate (n + 1) true)
        (c * (n + 1) ^ k + b + 1) (c * (n + 1) ^ k + b)
    else
      let lo := zakLoBigO k i
      !(existsWitnessLe (decodeV2 m) (List.replicate lo true)
        (c * lo ^ k + b + 1) (c * lo ^ k + b))
  else false

/-- **Unconditional Big-`O` Nonmembership (`[PROVED]`):**
`zakDiagLangBigO k ∉ InNTIME2BigO (fun n => n ^ k)` via `zak_interval_disagreement`. -/
theorem zakDiagLangBigO_not_in_NTIME2BigO (k : ℕ) :
    zakDiagLangBigO k ∉ InNTIME2BigO (fun n => n ^ k) := by
  rintro ⟨M, c, b, _, hM⟩
  let m := encodeV2 M
  let i := encodeTripleBits m c b
  have htri : decodeTripleBits i = (m, c, b) := decodeTripleBits_encodeTripleBits m c b
  let D : ℕ → Bool := fun n => zakDiagLangBigO k (List.replicate n true)
  let Mb : ℕ → Bool := fun n =>
    existsWitnessLe (decodeV2 m) (List.replicate n true) (c * n ^ k + b + 1) (c * n ^ k + b)
  have hshift : ∀ n, zakLoBigO k i ≤ n → n < zakHiBigO k i → D n = Mb (n + 1) := by
    intro n hlo hlt
    have h2 : 2 ≤ n := le_trans (zakBigO_lo_ge_two k i) hlo
    have hblk : (zakBigOPartition k).blockOf n = i + 1 :=
      (zakBigOPartition k).blockOf_eq_of_mem hlo (Nat.le_of_lt hlt)
    simp [D, Mb, zakDiagLangBigO, h2, hblk, htri, hlt]
  have hflip : D (zakHiBigO k i) = !(Mb (zakLoBigO k i)) := by
    have h2 : 2 ≤ zakHiBigO k i := le_trans (zakBigO_lo_ge_two k i) (zakBigO_lo_le_hi k i)
    have hblk : (zakBigOPartition k).blockOf (zakHiBigO k i) = i + 1 :=
      (zakBigOPartition k).blockOf_eq_of_mem (zakBigO_lo_le_hi k i) (le_refl _)
    simp only [D, Mb, zakDiagLangBigO, List.length_replicate, and_true, h2, ↓reduceIte, hblk,
      Nat.add_sub_cancel, htri, lt_irrefl]
  obtain ⟨n, _, _, hne⟩ :=
    zak_interval_disagreement (zakBigO_lo_le_hi k i) D Mb hshift hflip
  have hEq : D n = Mb n := by
    apply Bool.eq_iff_iff.mpr
    simp only [D, Mb, existsWitnessLe_eq_true_iff]
    rw [hM (List.replicate n true)]
    simp only [List.length_replicate, m, decodeV2_encodeV2_acceptsIn]
    exact ⟨fun ⟨w, hw⟩ => ⟨w.take (c * n ^ k + b + 1), by simp, by rwa [M.acceptsIn_take_witness]⟩,
      fun ⟨w, _, hw⟩ => ⟨w, hw⟩⟩
  exact hne hEq

theorem zakDiagLangBigO_not_in_NTIME2 (k : ℕ) :
    zakDiagLangBigO k ∉ InNTIME2 (fun n => n ^ k) :=
  fun h => zakDiagLangBigO_not_in_NTIME2BigO k (InNTIME2_subset_InNTIME2BigO _ h)

end ZakBlocksAndLowerBound

/-! ## Section 4: Concrete `FinTM2` Diagonalizer `zakDiagFinTM2 k` & `O(n^{k+1})` Upper Bound (`[PROVED]`) -/

section ZakDiagMachine

/-! ### Pure Arithmetic & Growth Bounds -/

private lemma sq_le_four_mul_two_pow : ∀ m : ℕ, m ^ 2 ≤ 4 * 2 ^ m
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | m + 4 => by
    have ih := sq_le_four_mul_two_pow (m + 3)
    have hpow : 2 ^ (m + 4) = 2 * 2 ^ (m + 3) := by rw [Nat.pow_succ]; ring
    have he1 : (m + 4) ^ 2 = m ^ 2 + 8 * m + 16 := by ring
    have he2 : (m + 3) ^ 2 = m ^ 2 + 6 * m + 9 := by ring
    have hstep : (m + 4) ^ 2 ≤ 2 * (m + 3) ^ 2 := by rw [he1, he2]; omega
    rw [hpow]; omega

private lemma log2_sq_le_four_mul (n : ℕ) : (Nat.log 2 n) ^ 2 ≤ 4 * n := by
  by_cases h0 : n = 0
  · subst h0; simp
  · exact le_trans (sq_le_four_mul_two_pow (Nat.log 2 n))
      (Nat.mul_le_mul_left 4 (Nat.pow_log_le_self 2 h0))

private lemma sq_le_34_mul_two_pow_half (L : ℕ) : L ^ 2 ≤ 34 * 2 ^ (L / 2) := by
  have hm := sq_le_four_mul_two_pow (L / 2)
  have hL : L ≤ 2 * (L / 2) + 1 := by omega
  have h1 : L ^ 2 ≤ (2 * (L / 2) + 1) ^ 2 := Nat.pow_le_pow_left hL 2
  have hpos : 1 ≤ 2 ^ (L / 2) := Nat.one_le_two_pow
  nlinarith

private lemma log2_pow4_le (n : ℕ) : (Nat.log 2 n) ^ 4 ≤ 1156 * n := by
  by_cases h0 : n = 0
  · subst h0; simp
  · have h1 := sq_le_34_mul_two_pow_half (Nat.log 2 n)
    have h2 : ((Nat.log 2 n) ^ 2) ^ 2 ≤ (34 * 2 ^ (Nat.log 2 n / 2)) ^ 2 :=
      Nat.pow_le_pow_left h1 2
    have h3 : (34 * 2 ^ (Nat.log 2 n / 2)) ^ 2 = 1156 * 2 ^ (2 * (Nat.log 2 n / 2)) := by
      rw [Nat.mul_pow, ← Nat.pow_mul]; ring
    have h4 : 2 ^ (2 * (Nat.log 2 n / 2)) ≤ 2 ^ Nat.log 2 n :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h5 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 h0
    have hpow4 : (Nat.log 2 n) ^ 4 = ((Nat.log 2 n) ^ 2) ^ 2 := by ring
    nlinarith

private lemma log2_pow3_le (n : ℕ) : (Nat.log 2 n) ^ 3 ≤ 1156 * n := by
  have h1 : (Nat.log 2 n) ^ 3 ≤ (Nat.log 2 n) ^ 4 := by
    cases h : Nat.log 2 n with
    | zero => simp
    | succ m => exact Nat.pow_le_pow_right (Nat.succ_pos m) (by decide)
  exact le_trans h1 (log2_pow4_le n)

private lemma log2_le_self (n : ℕ) : Nat.log 2 n ≤ n := by
  by_cases h0 : n = 0
  · subst h0; simp
  · exact le_trans (le_of_lt Nat.lt_two_pow_self) (Nat.pow_log_le_self 2 h0)

private lemma succ_pow_le (n k : ℕ) (hn : 1 ≤ n) : (n + 1) ^ k ≤ 2 ^ k * n ^ k := by
  rw [← Nat.mul_pow]
  exact Nat.pow_le_pow_left (by omega) k

/-! ### Saturated Arithmetic & Exact Truncation Identities -/

private lemma min_mul_min (x y cap : ℕ) :
    min (min x cap * min y cap) cap = min (x * y) cap := by
  by_cases hx : x ≤ cap
  · by_cases hy : y ≤ cap
    · rw [Nat.min_eq_left hx, Nat.min_eq_left hy]
    · rw [Nat.min_eq_left hx, Nat.min_eq_right (le_of_not_ge hy)]
      by_cases hx0 : x = 0
      · subst hx0; simp
      · have hx1 : 1 ≤ x := Nat.pos_of_ne_zero hx0
        have h1 : cap ≤ x * cap := Nat.le_mul_of_pos_left cap hx1
        have h2 : cap ≤ x * y :=
          le_trans (le_of_not_ge hy) (Nat.le_mul_of_pos_left y hx1)
        omega
  · rw [Nat.min_eq_right (le_of_not_ge hx)]
    by_cases hy0 : y = 0
    · subst hy0; simp
    · have hy1 : 1 ≤ y := Nat.pos_of_ne_zero hy0
      have h1 : cap ≤ cap * min y cap := by
        by_cases hc : cap = 0
        · rw [hc]; simp
        · exact Nat.le_mul_of_pos_right cap (by omega)
      have h2 : cap ≤ x * y :=
        le_trans (le_of_not_ge hx) (Nat.le_mul_of_pos_right x hy1)
      omega

private def powSat (cap base : ℕ) : ℕ → ℕ
  | 0 => min 1 cap
  | r + 1 => min (powSat cap base r * min base cap) cap

private lemma powSat_eq (cap base r : ℕ) : powSat cap base r = min (base ^ r) cap := by
  induction r with
  | zero => simp [powSat]
  | succ r ih => simp only [powSat, ih, min_mul_min, Nat.pow_succ]

private lemma zakBigO_two_lo_le_hi (k i : ℕ) : 2 * zakLoBigO k i ≤ zakHiBigO k i := by
  unfold zakHiBigO
  cases decodeTripleBits i with
  | mk m cb =>
    cases cb with
    | mk c b =>
      dsimp only
      have h1 : zakLoBigO k i < 2 ^ zakLoBigO k i := Nat.lt_two_pow_self
      have h2 : 2 ^ (zakLoBigO k i + 1) ≤
          2 ^ (c * (zakLoBigO k i) ^ k + b + zakLoBigO k i + i + 2) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.pow_succ] at h2; omega

/-! ### Shortlex Odometer Helpers -/

private def bitsToNat : List Bool → ℕ
  | [] => 0
  | false :: tl => 2 * bitsToNat tl
  | true :: tl => 2 * bitsToNat tl + 1

private lemma bitsToNat_lt_two_pow : ∀ w : List Bool, bitsToNat w < 2 ^ w.length
  | [] => by decide
  | false :: tl => by
    have ih := bitsToNat_lt_two_pow tl; simp [bitsToNat, Nat.pow_succ]; omega
  | true :: tl => by
    have ih := bitsToNat_lt_two_pow tl; simp [bitsToNat, Nat.pow_succ]; omega

private def shortlexIdx (w : List Bool) : ℕ := (2 ^ w.length - 1) + bitsToNat w

private lemma shortlexIdx_lt_iff (w : List Bool) (B : ℕ) :
    shortlexIdx w < 2 ^ (B + 1) - 1 ↔ w.length ≤ B := by
  constructor
  · intro h; by_contra hgt
    have hpow : 2 ^ (B + 1) ≤ 2 ^ w.length := Nat.pow_le_pow_right (by decide) (by omega)
    simp only [shortlexIdx] at h; omega
  · intro hle
    have hbt := bitsToNat_lt_two_pow w
    have hpow : 2 ^ (w.length + 1) ≤ 2 ^ (B + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_succ] at hpow
    have hp : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
    simp only [shortlexIdx]; omega

private def odoStepGo (B ones : ℕ) : List Bool → Option (List Bool)
  | false :: rest => some (List.replicate ones false ++ true :: rest)
  | true :: rest => odoStepGo B (ones + 1) rest
  | [] => if ones < B then some (List.replicate (ones + 1) false) else none

private def odoStep (B : ℕ) (w : List Bool) : Option (List Bool) := odoStepGo B 0 w

private lemma odoStepGo_bits (B : ℕ) :
    ∀ (ones : ℕ) (rest w' : List Bool),
      odoStepGo B ones rest = some w' →
        shortlexIdx (List.replicate ones true ++ rest) + 1 = shortlexIdx w'
  | ones, false :: rest, w', hw' => by
    simp only [odoStepGo, Option.some.injEq] at hw'; subst hw'
    have hlen : (List.replicate ones true ++ false :: rest).length =
        (List.replicate ones false ++ true :: rest).length := by simp
    have hb : ∀ m : ℕ, bitsToNat (List.replicate m true ++ false :: rest) + 1 =
        bitsToNat (List.replicate m false ++ true :: rest) := by
      intro m; induction m with
      | zero => simp [bitsToNat]
      | succ m ih => simp [List.replicate_succ, bitsToNat]; omega
    simp only [shortlexIdx, hlen]; have := hb ones; omega
  | ones, true :: rest, w', hw' => by
    simp only [odoStepGo] at hw'
    have h := odoStepGo_bits B (ones + 1) rest w' hw'
    have heq : List.replicate (ones + 1) true ++ rest = List.replicate ones true ++ true :: rest := by
      rw [List.replicate_succ']; simp
    rwa [heq] at h
  | ones, [], w', hw' => by
    simp only [odoStepGo] at hw'
    by_cases hlt : ones < B
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at hw'; subst hw'
      have hbf : ∀ m : ℕ, bitsToNat (List.replicate m false) = 0 := by
        intro m; induction m with
        | zero => rfl
        | succ m ih => simp [List.replicate_succ, bitsToNat, ih]
      have hbt : ∀ m : ℕ, bitsToNat (List.replicate m true) = 2 ^ m - 1 := by
        intro m; induction m with
        | zero => rfl
        | succ m ih =>
          have hp : 1 ≤ 2 ^ m := Nat.one_le_two_pow
          simp [List.replicate_succ, bitsToNat, ih, Nat.pow_succ]; omega
      simp only [shortlexIdx, List.append_nil, List.length_replicate, hbt, hbf, Nat.add_zero, Nat.pow_succ]
      have hp : 1 ≤ 2 ^ ones := Nat.one_le_two_pow
      omega
    · simp only [hlt, ↓reduceIte] at hw'; cases hw'

private lemma odoStep_none_iff (B : ℕ) (w : List Bool) (hw : w.length ≤ B) :
    odoStep B w = none ↔ w = List.replicate B true := by
  have hgo : ∀ (ones : ℕ) (rest : List Bool), ones + rest.length ≤ B →
      (odoStepGo B ones rest = none ↔ rest = List.replicate (B - ones) true) := by
    intro ones rest hle
    induction rest generalizing ones with
    | nil =>
      simp only [odoStepGo]
      by_cases hlt : ones < B
      · simp only [hlt, ↓reduceIte, reduceCtorEq, false_iff]
        have hne : B - ones ≠ 0 := by omega
        intro h; exact hne (by simpa using h)
      · simp only [hlt, ↓reduceIte, true_iff]
        have : B - ones = 0 := by omega
        simp [this]
    | cons b tl ih =>
      cases b with
      | false =>
        simp only [odoStepGo]
        constructor
        · intro h; cases h
        · intro h
          have hsub : 1 ≤ B - ones := by simp at hle; omega
          rw [show B - ones = (B - ones - 1) + 1 by omega, List.replicate_succ] at h
          cases h
      | true =>
        simp only [odoStepGo]
        rw [ih (ones + 1) (by simp at hle; omega)]
        have hsub : B - ones = (B - (ones + 1)) + 1 := by simp at hle; omega
        rw [hsub, List.replicate_succ]
        constructor <;> (intro h; simpa using h)
  simpa [odoStep] using hgo 0 w (by simpa using hw)

private lemma odoStep_some_len (B : ℕ) (w w' : List Bool) (hw : w.length ≤ B)
    (hs : odoStep B w = some w') : w'.length ≤ B := by
  have hgo : ∀ (ones : ℕ) (rest : List Bool), ones + rest.length ≤ B →
      odoStepGo B ones rest = some w' → w'.length ≤ B := by
    intro ones rest hle hs
    induction rest generalizing ones with
    | nil =>
      simp only [odoStepGo] at hs
      by_cases hlt : ones < B
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at hs; subst hs; simp; omega
      · simp only [hlt, ↓reduceIte] at hs; cases hs
    | cons b tl ih =>
      cases b with
      | false =>
        simp only [odoStepGo, Option.some.injEq] at hs; subst hs; simp at hle ⊢; omega
      | true =>
        simp only [odoStepGo] at hs
        exact ih (ones + 1) (by simp at hle; omega) hs
  exact hgo 0 w (by simpa using hw) hs

private lemma odoStep_iter_covers (B : ℕ) (target : List Bool) (ht : target.length ≤ B) :
    ∀ (w : List Bool), w.length ≤ B → shortlexIdx w ≤ shortlexIdx target →
      (fun x => x.bind (odoStep B))^[shortlexIdx target - shortlexIdx w] (some w) = some target := by
  have hdist : ∀ (d : ℕ) (w : List Bool), w.length ≤ B → shortlexIdx w + d = shortlexIdx target →
      (fun x => x.bind (odoStep B))^[d] (some w) = some target := by
    intro d
    induction d with
    | zero =>
      intro w _ hidx
      simp only [Nat.add_zero] at hidx
      simp only [Function.iterate_zero, id_eq, Option.some.injEq]
      have hlen : w.length = target.length := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 := bitsToNat_lt_two_pow w
          have h2 : 2 ^ (w.length + 1) ≤ 2 ^ target.length := Nat.pow_le_pow_right (by decide) (by omega)
          rw [Nat.pow_succ] at h2
          have hp : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
          dsimp only [shortlexIdx] at hidx; omega
        · have h1 := bitsToNat_lt_two_pow target
          have h2 : 2 ^ (target.length + 1) ≤ 2 ^ w.length := Nat.pow_le_pow_right (by decide) (by omega)
          rw [Nat.pow_succ] at h2
          have hp : 1 ≤ 2 ^ target.length := Nat.one_le_two_pow
          dsimp only [shortlexIdx] at hidx; omega
      have hb : bitsToNat w = bitsToNat target := by simp only [shortlexIdx, hlen] at hidx; omega
      have hinj : ∀ (a b : List Bool), a.length = b.length → bitsToNat a = bitsToNat b → a = b := by
        intro a; induction a with
        | nil => intro b hl _; cases b with | nil => rfl | cons _ _ => cases hl
        | cons x xs ih =>
          intro b hl hbe
          cases b with
          | nil => cases hl
          | cons y ys =>
            have hxy : x = y := by
              cases x <;> cases y <;> simp [bitsToNat] at hbe ⊢ <;> omega
            subst hxy
            have hrest : bitsToNat xs = bitsToNat ys := by
              cases x <;> simp [bitsToNat] at hbe <;> omega
            exact congrArg (x :: ·) (ih ys (by simpa using hl) hrest)
      exact hinj w target hlen hb
    | succ d ih =>
      intro w hw hidx
      have hne_max : w ≠ List.replicate B true := by
        intro hmax; subst hmax
        have hbt : ∀ m : ℕ, bitsToNat (List.replicate m true) = 2 ^ m - 1 := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm =>
            have hp : 1 ≤ 2 ^ m := Nat.one_le_two_pow
            simp [List.replicate_succ, bitsToNat, ihm, Nat.pow_succ]; omega
        have ht_lt : shortlexIdx target < 2 ^ (B + 1) - 1 := (shortlexIdx_lt_iff target B).mpr ht
        simp only [shortlexIdx, List.length_replicate, hbt] at hidx ht_lt
        rw [Nat.pow_succ] at ht_lt
        have hp : 1 ≤ 2 ^ B := Nat.one_le_two_pow
        omega
      cases hstep : odoStep B w with
      | none => exact absurd ((odoStep_none_iff B w hw).mp hstep) hne_max
      | some w' =>
        have hw' := odoStep_some_len B w w' hw hstep
        have hi' : shortlexIdx w + 1 = shortlexIdx w' :=
          odoStepGo_bits B 0 w w' (by simpa [odoStep] using hstep)
        rw [Function.iterate_succ_apply]
        simp only [Option.bind_some, hstep]
        exact ih w' hw' (by omega)
  intro w hw hle
  exact hdist (shortlexIdx target - shortlexIdx w) w hw (by omega)

/-! ### Fixed-Arity 24-Stack `Turing.FinTM2` Machine `zakDiagFinTM2 k` -/

/-- Stacks of the concrete diagonalizing `FinTM2` machine. -/
inductive DiagK : Type
  | sIn | sOut | s0 | s1 | sW | sWTmp | sProg | sProgTmp
  | rN | rLog | rI | rLo | rM | rC | rB | rT
  | rQ | rIdx | rClock | rA | rA2 | rA3 | rA4 | rA5
  deriving DecidableEq

def DiagK.equivFin : DiagK ≃ Fin 24 where
  toFun
    | .sIn => 0 | .sOut => 1 | .s0 => 2 | .s1 => 3
    | .sW => 4 | .sWTmp => 5 | .sProg => 6 | .sProgTmp => 7
    | .rN => 8 | .rLog => 9 | .rI => 10 | .rLo => 11
    | .rM => 12 | .rC => 13 | .rB => 14 | .rT => 15
    | .rQ => 16 | .rIdx => 17 | .rClock => 18 | .rA => 19
    | .rA2 => 20 | .rA3 => 21 | .rA4 => 22 | .rA5 => 23
  invFun
    | ⟨0, _⟩ => .sIn | ⟨1, _⟩ => .sOut | ⟨2, _⟩ => .s0 | ⟨3, _⟩ => .s1
    | ⟨4, _⟩ => .sW | ⟨5, _⟩ => .sWTmp | ⟨6, _⟩ => .sProg | ⟨7, _⟩ => .sProgTmp
    | ⟨8, _⟩ => .rN | ⟨9, _⟩ => .rLog | ⟨10, _⟩ => .rI | ⟨11, _⟩ => .rLo
    | ⟨12, _⟩ => .rM | ⟨13, _⟩ => .rC | ⟨14, _⟩ => .rB | ⟨15, _⟩ => .rT
    | ⟨16, _⟩ => .rQ | ⟨17, _⟩ => .rIdx | ⟨18, _⟩ => .rClock | ⟨19, _⟩ => .rA
    | ⟨20, _⟩ => .rA2 | ⟨21, _⟩ => .rA3 | ⟨22, _⟩ => .rA4 | ⟨23, _⟩ => .rA5
    | ⟨_ + 24, h⟩ => absurd h (by omega)
  left_inv k := by cases k <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype DiagK := Fintype.ofEquiv (Fin 24) DiagK.equivFin.symm

abbrev diagΓ : DiagK → Type
  | .sIn => Option Bool
  | .sOut | .s0 | .s1 | .sW | .sWTmp => Bool
  | .sProg | .sProgTmp => ProgSym
  | _ => Unit

def UnivK.toDiagK : UnivK → DiagK
  | .s0 => .s0 | .s1 => .s1 | .sProg => .sProg | .sProgTmp => .sProgTmp
  | .sQ => .rQ | .sIdx => .rIdx | .sClock => .rClock | .sOut => .sOut

structure DiagVar where
  uv   : UnivVar
  optB : Option (Option Bool)
  bit  : Option Bool
  sym  : Option ProgSym
  tick : Option Unit
  isP2 : Bool
  deriving DecidableEq

def DiagVar.equivProd :
    DiagVar ≃ UnivVar × Option (Option Bool) × Option Bool × Option ProgSym × Option Unit × Bool where
  toFun v := (v.uv, v.optB, v.bit, v.sym, v.tick, v.isP2)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype DiagVar := Fintype.ofEquiv _ DiagVar.equivProd.symm

def diagInitVar : DiagVar := ⟨univInitVar, none, none, none, none, true⟩

inductive SimSite : Type
  | interior | endpoint
  deriving DecidableEq

def SimSite.equivBool : SimSite ≃ Bool where
  toFun | .interior => false | .endpoint => true
  invFun | false => .interior | true => .endpoint
  left_inv s := by cases s <;> rfl
  right_inv b := by cases b <;> rfl

instance : Fintype SimSite := Fintype.ofEquiv Bool SimSite.equivBool.symm

/-- Compact flat control labels for the concrete diagonalizer `zakDiagFinTM2 k`. -/
inductive DSt (k : ℕ) : Type
  -- 1. Parse unary x = 1^n ++ [none], verify n ≥ 2, compute rLog = ⌊log₂ n⌋ & v.isP2
  | chkUnary | chkPop2_1 | chkPop2_2 | chkMoveNtoA | chkDuplAtoN
  | logEven | logOdd | logExitEven | logExitOdd | logMoveQ
  -- 2. findBlock: decode (m, c, b) = decodeTripleBits i
  | fbAdd1I | fbCopyI | fbRestI
  | fbTz1Even | fbTz1Odd | fbTz1PushM | fbTz1MoveQ
  | fbTz2Even | fbTz2Odd | fbTz2PushC | fbTz2MoveQ
  -- 3. findBlock: rA3 := min lo (L + 1)
  | fbSetCap | fbRestLogCap | fbCapLo | fbRestLoCap | fbClearCapRem
  -- 4. findBlock: rT := min (lo ^ k) (L + 1)
  | fbPowInit | fbPowClearSlack (r : Fin k) | fbPowFillSlack (r : Fin k) | fbPowRestLog (r : Fin k)
  | fbPowOuter (r : Fin k) | fbPowInner (r : Fin k) | fbPowRestBase (r : Fin k) | fbPowMove (r : Fin k)
  -- 5. findBlock: rT := min (c * lo^k) (L + 1) (preserving rC = c)
  | fbMulCClearSlack | fbMulCFillSlack | fbMulCRestLog
  | fbMulCOuter | fbMulCInner | fbMulCRestT | fbMulCRestC | fbMulCClearT | fbMulCMove
  -- 6. findBlock: rA2 := min (rT + b + min lo cap + i + 2) cap (slack in rA4)
  | fbEClearSlack | fbEFillSlack | fbERestLog
  | fbEAddT | fbERestT | fbEAddB | fbERestB | fbEAddBase | fbERestBase | fbEAddI | fbERestI
  | fbEAddTwo | fbECheck
  -- 7. findBlock advance: lo := 2 ^ rA2 + 1, i := i + 1
  | fbAdvClearM | fbAdvClearC | fbAdvClearB | fbAdvClearT | fbAdvClearBase | fbAdvClearSlack
  | fbAdvClearLo | fbAdvInit | fbAdvDouble | fbAdvDuplLo | fbAdvRestLo | fbAdvIncI
  -- 8. decodeProg: rM → sProg = natToProg m (isEp = false → int, true → ep)
  | decMod21 (isEp : Bool) (rem : Fin 21) | decMoveQ (isEp : Bool) | decClearQ (isEp : Bool) | decRewind (isEp : Bool)
  -- 9. interior: clear findBlock scratch, compute rT = c*(n+1)^k + b, copy w.take(t+1), run univ
  | intClrE | intClrT | intClrBase | intClrSlack
  | intBuildBase | intRestN | intPowInit
  | intPowOuter (r : Fin k) | intPowInner (r : Fin k) | intPowRestBase (r : Fin k) | intPowMove (r : Fin k)
  | intMulCOuter | intMulCInner | intMulCRestPow | intClrPow | intAddB
  | intBuildS0 | intRestNS0 | intCopyT | intCopyW | intRevW | intRun
  -- 10. endpoint: shortlex odometer over w.length ≤ t + 1 (slack in rA)
  | epClrE | epClrBase | epClrSlack | epInitSlack | epRestTInit
  | epBuildS0 | epRestLo | epCopyW | epRevW | epCopyT | epRestT | epRun
  | epClrS0 | epClrS1 | epClrQ | epClrIdx | epClrClk | epRewindProg
  | odoScan | odoRestore
  -- 11. embedded universal simulator
  | univ (site : SimSite) (ul : UnivLabel)
  -- 12. full cleanup & halt
  | cleanup (out : Bool) (stage : Fin 23)
  | haltOut (out : Bool)
  deriving DecidableEq

def DSt.toCode (k : ℕ) : DSt k →
    Fin 107 ⊕ (Bool × Fin 21) ⊕ (Fin 2 × Fin 6 × Fin k) ⊕ (SimSite × UnivLabel) ⊕ (Bool × Fin 23)
  | .chkUnary => .inl 0 | .chkPop2_1 => .inl 1 | .chkPop2_2 => .inl 2
  | .chkMoveNtoA => .inl 3 | .chkDuplAtoN => .inl 4
  | .logEven => .inl 5 | .logOdd => .inl 6 | .logExitEven => .inl 7
  | .logExitOdd => .inl 8 | .logMoveQ => .inl 9
  | .fbAdd1I => .inl 10 | .fbCopyI => .inl 11 | .fbRestI => .inl 12
  | .fbTz1Even => .inl 13 | .fbTz1Odd => .inl 14 | .fbTz1PushM => .inl 15 | .fbTz1MoveQ => .inl 16
  | .fbTz2Even => .inl 17 | .fbTz2Odd => .inl 18 | .fbTz2PushC => .inl 19 | .fbTz2MoveQ => .inl 20
  | .fbSetCap => .inl 21 | .fbRestLogCap => .inl 22 | .fbCapLo => .inl 23
  | .fbRestLoCap => .inl 24 | .fbClearCapRem => .inl 25 | .fbPowInit => .inl 26
  | .fbMulCClearSlack => .inl 27 | .fbMulCFillSlack => .inl 28 | .fbMulCRestLog => .inl 29
  | .fbMulCOuter => .inl 30 | .fbMulCInner => .inl 31 | .fbMulCRestT => .inl 32
  | .fbMulCRestC => .inl 33 | .fbMulCClearT => .inl 34 | .fbMulCMove => .inl 35
  | .fbEClearSlack => .inl 36 | .fbEFillSlack => .inl 37 | .fbERestLog => .inl 38
  | .fbEAddT => .inl 39 | .fbERestT => .inl 40 | .fbEAddB => .inl 41 | .fbERestB => .inl 42
  | .fbEAddBase => .inl 43 | .fbERestBase => .inl 44 | .fbEAddI => .inl 45 | .fbERestI => .inl 46
  | .fbEAddTwo => .inl 47 | .fbECheck => .inl 48
  | .fbAdvClearM => .inl 49 | .fbAdvClearC => .inl 50 | .fbAdvClearB => .inl 51
  | .fbAdvClearT => .inl 52 | .fbAdvClearBase => .inl 53 | .fbAdvClearSlack => .inl 54
  | .fbAdvClearLo => .inl 55 | .fbAdvInit => .inl 56 | .fbAdvDouble => .inl 57
  | .fbAdvDuplLo => .inl 58 | .fbAdvRestLo => .inl 59 | .fbAdvIncI => .inl 60
  | .decMoveQ false => .inl 61 | .decMoveQ true => .inl 62
  | .decClearQ false => .inl 105 | .decClearQ true => .inl 106
  | .decRewind false => .inl 63 | .decRewind true => .inl 64
  | .intClrE => .inl 65 | .intClrT => .inl 66 | .intClrBase => .inl 67 | .intClrSlack => .inl 68
  | .intBuildBase => .inl 69 | .intRestN => .inl 70 | .intPowInit => .inl 71
  | .intMulCOuter => .inl 72 | .intMulCInner => .inl 73 | .intMulCRestPow => .inl 74
  | .intClrPow => .inl 75 | .intAddB => .inl 76 | .intBuildS0 => .inl 77 | .intRestNS0 => .inl 78
  | .intCopyT => .inl 79 | .intCopyW => .inl 80 | .intRevW => .inl 81 | .intRun => .inl 82
  | .epClrE => .inl 83 | .epClrBase => .inl 84 | .epClrSlack => .inl 85
  | .epInitSlack => .inl 86 | .epRestTInit => .inl 87
  | .epBuildS0 => .inl 88 | .epRestLo => .inl 89 | .epCopyW => .inl 90 | .epRevW => .inl 91
  | .epCopyT => .inl 92 | .epRestT => .inl 93 | .epRun => .inl 94
  | .epClrS0 => .inl 95 | .epClrS1 => .inl 96 | .epClrQ => .inl 97
  | .epClrIdx => .inl 98 | .epClrClk => .inl 99 | .epRewindProg => .inl 100
  | .odoScan => .inl 101 | .odoRestore => .inl 102
  | .haltOut false => .inl 103 | .haltOut true => .inl 104
  | .decMod21 isEp rem => .inr (.inl (isEp, rem))
  | .fbPowClearSlack r => .inr (.inr (.inl (0, 0, r)))
  | .fbPowFillSlack r => .inr (.inr (.inl (0, 1, r)))
  | .fbPowRestLog r => .inr (.inr (.inl (0, 2, r)))
  | .fbPowOuter r => .inr (.inr (.inl (0, 3, r)))
  | .fbPowInner r => .inr (.inr (.inl (0, 4, r)))
  | .fbPowRestBase r => .inr (.inr (.inl (0, 5, r)))
  | .fbPowMove r => .inr (.inr (.inl (1, 0, r)))
  | .intPowOuter r => .inr (.inr (.inl (1, 1, r)))
  | .intPowInner r => .inr (.inr (.inl (1, 2, r)))
  | .intPowRestBase r => .inr (.inr (.inl (1, 3, r)))
  | .intPowMove r => .inr (.inr (.inl (1, 4, r)))
  | .univ site ul => .inr (.inr (.inr (.inl (site, ul))))
  | .cleanup out st => .inr (.inr (.inr (.inr (out, st))))

private def DSt.ofCode (k : ℕ) :
    Fin 107 ⊕ (Bool × Fin 21) ⊕ (Fin 2 × Fin 6 × Fin k) ⊕ (SimSite × UnivLabel) ⊕ (Bool × Fin 23) →
    Option (DSt k)
  | .inl 0 => some .chkUnary | .inl 1 => some .chkPop2_1 | .inl 2 => some .chkPop2_2
  | .inl 3 => some .chkMoveNtoA | .inl 4 => some .chkDuplAtoN
  | .inl 5 => some .logEven | .inl 6 => some .logOdd | .inl 7 => some .logExitEven
  | .inl 8 => some .logExitOdd | .inl 9 => some .logMoveQ
  | .inl 10 => some .fbAdd1I | .inl 11 => some .fbCopyI | .inl 12 => some .fbRestI
  | .inl 13 => some .fbTz1Even | .inl 14 => some .fbTz1Odd | .inl 15 => some .fbTz1PushM | .inl 16 => some .fbTz1MoveQ
  | .inl 17 => some .fbTz2Even | .inl 18 => some .fbTz2Odd | .inl 19 => some .fbTz2PushC | .inl 20 => some .fbTz2MoveQ
  | .inl 21 => some .fbSetCap | .inl 22 => some .fbRestLogCap | .inl 23 => some .fbCapLo
  | .inl 24 => some .fbRestLoCap | .inl 25 => some .fbClearCapRem | .inl 26 => some .fbPowInit
  | .inl 27 => some .fbMulCClearSlack | .inl 28 => some .fbMulCFillSlack | .inl 29 => some .fbMulCRestLog
  | .inl 30 => some .fbMulCOuter | .inl 31 => some .fbMulCInner | .inl 32 => some .fbMulCRestT
  | .inl 33 => some .fbMulCRestC | .inl 34 => some .fbMulCClearT | .inl 35 => some .fbMulCMove
  | .inl 36 => some .fbEClearSlack | .inl 37 => some .fbEFillSlack | .inl 38 => some .fbERestLog
  | .inl 39 => some .fbEAddT | .inl 40 => some .fbERestT | .inl 41 => some .fbEAddB | .inl 42 => some .fbERestB
  | .inl 43 => some .fbEAddBase | .inl 44 => some .fbERestBase | .inl 45 => some .fbEAddI | .inl 46 => some .fbERestI
  | .inl 47 => some .fbEAddTwo | .inl 48 => some .fbECheck
  | .inl 49 => some .fbAdvClearM | .inl 50 => some .fbAdvClearC | .inl 51 => some .fbAdvClearB
  | .inl 52 => some .fbAdvClearT | .inl 53 => some .fbAdvClearBase | .inl 54 => some .fbAdvClearSlack
  | .inl 55 => some .fbAdvClearLo | .inl 56 => some .fbAdvInit | .inl 57 => some .fbAdvDouble
  | .inl 58 => some .fbAdvDuplLo | .inl 59 => some .fbAdvRestLo | .inl 60 => some .fbAdvIncI
  | .inl 61 => some (.decMoveQ false) | .inl 62 => some (.decMoveQ true)
  | .inl 105 => some (.decClearQ false) | .inl 106 => some (.decClearQ true)
  | .inl 63 => some (.decRewind false) | .inl 64 => some (.decRewind true)
  | .inl 65 => some .intClrE | .inl 66 => some .intClrT | .inl 67 => some .intClrBase | .inl 68 => some .intClrSlack
  | .inl 69 => some .intBuildBase | .inl 70 => some .intRestN | .inl 71 => some .intPowInit
  | .inl 72 => some .intMulCOuter | .inl 73 => some .intMulCInner | .inl 74 => some .intMulCRestPow
  | .inl 75 => some .intClrPow | .inl 76 => some .intAddB | .inl 77 => some .intBuildS0 | .inl 78 => some .intRestNS0
  | .inl 79 => some .intCopyT | .inl 80 => some .intCopyW | .inl 81 => some .intRevW | .inl 82 => some .intRun
  | .inl 83 => some .epClrE | .inl 84 => some .epClrBase | .inl 85 => some .epClrSlack
  | .inl 86 => some .epInitSlack | .inl 87 => some .epRestTInit
  | .inl 88 => some .epBuildS0 | .inl 89 => some .epRestLo | .inl 90 => some .epCopyW | .inl 91 => some .epRevW
  | .inl 92 => some .epCopyT | .inl 93 => some .epRestT | .inl 94 => some .epRun
  | .inl 95 => some .epClrS0 | .inl 96 => some .epClrS1 | .inl 97 => some .epClrQ
  | .inl 98 => some .epClrIdx | .inl 99 => some .epClrClk | .inl 100 => some .epRewindProg
  | .inl 101 => some .odoScan | .inl 102 => some .odoRestore
  | .inl 103 => some (.haltOut false) | .inl 104 => some (.haltOut true)
  | .inr (.inl (isEp, rem)) => some (.decMod21 isEp rem)
  | .inr (.inr (.inl (0, 0, r))) => some (.fbPowClearSlack r)
  | .inr (.inr (.inl (0, 1, r))) => some (.fbPowFillSlack r)
  | .inr (.inr (.inl (0, 2, r))) => some (.fbPowRestLog r)
  | .inr (.inr (.inl (0, 3, r))) => some (.fbPowOuter r)
  | .inr (.inr (.inl (0, 4, r))) => some (.fbPowInner r)
  | .inr (.inr (.inl (0, 5, r))) => some (.fbPowRestBase r)
  | .inr (.inr (.inl (1, 0, r))) => some (.fbPowMove r)
  | .inr (.inr (.inl (1, 1, r))) => some (.intPowOuter r)
  | .inr (.inr (.inl (1, 2, r))) => some (.intPowInner r)
  | .inr (.inr (.inl (1, 3, r))) => some (.intPowRestBase r)
  | .inr (.inr (.inl (1, 4, r))) => some (.intPowMove r)
  | .inr (.inr (.inr (.inl (site, ul)))) => some (.univ site ul)
  | .inr (.inr (.inr (.inr (out, st)))) => some (.cleanup out st)
  | _ => none

private lemma DSt.ofCode_toCode (k : ℕ) (a : DSt k) : DSt.ofCode k (DSt.toCode k a) = some a := by
  cases a with
  | decMoveQ b => cases b <;> rfl
  | decClearQ b => cases b <;> rfl
  | decRewind b => cases b <;> rfl
  | haltOut b => cases b <;> rfl
  | _ => rfl

lemma DSt.toCode_injective (k : ℕ) : Function.Injective (DSt.toCode k) := by
  intro a b h
  have := congrArg (DSt.ofCode k) h
  rw [DSt.ofCode_toCode, DSt.ofCode_toCode] at this
  exact Option.some.inj this

noncomputable instance (k : ℕ) : Fintype (DSt k) :=
  Fintype.ofInjective (DSt.toCode k) (DSt.toCode_injective k)

/-- Clean record holding all 24 stacks (unary registers represented directly by `ℕ`). -/
structure DStacks where
  sIn      : List (Option Bool) := []
  sOut     : List Bool := []
  s0       : List Bool := []
  s1       : List Bool := []
  sW       : List Bool := []
  sWTmp    : List Bool := []
  sProg    : List ProgSym := []
  sProgTmp : List ProgSym := []
  rN       : ℕ := 0
  rLog     : ℕ := 0
  rI       : ℕ := 0
  rLo      : ℕ := 0
  rM       : ℕ := 0
  rC       : ℕ := 0
  rB       : ℕ := 0
  rT       : ℕ := 0
  rQ       : ℕ := 0
  rIdx     : ℕ := 0
  rClock   : ℕ := 0
  rA       : ℕ := 0
  rA2      : ℕ := 0
  rA3      : ℕ := 0
  rA4      : ℕ := 0
  rA5      : ℕ := 0

def DStacks.toFun (s : DStacks) : ∀ j : DiagK, List (diagΓ j)
  | .sIn => s.sIn | .sOut => s.sOut | .s0 => s.s0 | .s1 => s.s1
  | .sW => s.sW | .sWTmp => s.sWTmp | .sProg => s.sProg | .sProgTmp => s.sProgTmp
  | .rN => List.replicate s.rN () | .rLog => List.replicate s.rLog ()
  | .rI => List.replicate s.rI () | .rLo => List.replicate s.rLo ()
  | .rM => List.replicate s.rM () | .rC => List.replicate s.rC ()
  | .rB => List.replicate s.rB () | .rT => List.replicate s.rT ()
  | .rQ => List.replicate s.rQ () | .rIdx => List.replicate s.rIdx ()
  | .rClock => List.replicate s.rClock () | .rA => List.replicate s.rA ()
  | .rA2 => List.replicate s.rA2 () | .rA3 => List.replicate s.rA3 ()
  | .rA4 => List.replicate s.rA4 () | .rA5 => List.replicate s.rA5 ()

abbrev dCfg {k : ℕ} (l : Option (DSt k)) (v : DiagVar) (s : DStacks) :
    TM2.Cfg diagΓ (DSt k) DiagVar :=
  ⟨l, v, s.toFun⟩

lemma dGammaEq (j : UnivK) : univΓ j = diagΓ j.toDiagK := by
  cases j <;> rfl

def liftUnivD {k : ℕ} (site : SimSite) :
    TM2.Stmt univΓ UnivLabel UnivVar → TM2.Stmt diagΓ (DSt k) DiagVar
  | .push j f q =>
    .push j.toDiagK (fun dv => (dGammaEq j) ▸ f dv.uv) (liftUnivD site q)
  | .peek j f q =>
    .peek j.toDiagK (fun dv x => { dv with uv := f dv.uv ((dGammaEq j).symm ▸ x) }) (liftUnivD site q)
  | .pop j f q =>
    .pop j.toDiagK (fun dv x => { dv with uv := f dv.uv ((dGammaEq j).symm ▸ x) }) (liftUnivD site q)
  | .load f q =>
    .load (fun dv => { dv with uv := f dv.uv }) (liftUnivD site q)
  | .branch p q1 q2 =>
    .branch (fun dv => p dv.uv) (liftUnivD site q1) (liftUnivD site q2)
  | .goto f =>
    .goto (fun dv => .univ site (f dv.uv))
  | .halt =>
    .goto (fun _ => .haltOut false)

def dClearU {k : ℕ} (r : DiagK) (hr : diagΓ r = Unit) (lp nxt : DSt k) :
    TM2.Stmt diagΓ (DSt k) DiagVar :=
  TM2.Stmt.pop r (fun v x => { v with tick := hr ▸ x }) <|
  TM2.Stmt.branch (fun v => decide (v.tick = none))
    (TM2.Stmt.goto (fun _ => nxt)) (TM2.Stmt.goto (fun _ => lp))

def dMoveU {k : ℕ} (src dst : DiagK) (hs : diagΓ src = Unit) (hd : diagΓ dst = Unit)
    (lp nxt : DSt k) : TM2.Stmt diagΓ (DSt k) DiagVar :=
  TM2.Stmt.pop src (fun v x => { v with tick := hs ▸ x }) <|
  TM2.Stmt.branch (fun v => decide (v.tick = none))
    (TM2.Stmt.goto (fun _ => nxt))
    (TM2.Stmt.push dst (fun _ => hd.symm ▸ ()) (TM2.Stmt.goto (fun _ => lp)))

def dDuplU {k : ℕ} (src d1 d2 : DiagK)
    (hs : diagΓ src = Unit) (h1 : diagΓ d1 = Unit) (h2 : diagΓ d2 = Unit)
    (lp nxt : DSt k) : TM2.Stmt diagΓ (DSt k) DiagVar :=
  TM2.Stmt.pop src (fun v x => { v with tick := hs ▸ x }) <|
  TM2.Stmt.branch (fun v => decide (v.tick = none))
    (TM2.Stmt.goto (fun _ => nxt))
    (TM2.Stmt.push d1 (fun _ => h1.symm ▸ ()) <|
     TM2.Stmt.push d2 (fun _ => h2.symm ▸ ()) (TM2.Stmt.goto (fun _ => lp)))

def dAddTruncDuplU {k : ℕ} (src save val slack : DiagK)
    (hs : diagΓ src = Unit) (hsv : diagΓ save = Unit) (hv : diagΓ val = Unit)
    (hsl : diagΓ slack = Unit) (lp nxt : DSt k) : TM2.Stmt diagΓ (DSt k) DiagVar :=
  TM2.Stmt.pop src (fun v x => { v with tick := hs ▸ x }) <|
  TM2.Stmt.branch (fun v => decide (v.tick = none))
    (TM2.Stmt.goto (fun _ => nxt)) <|
  TM2.Stmt.push save (fun _ => hsv.symm ▸ ()) <|
  TM2.Stmt.pop slack (fun v x => { v with tick := hsl ▸ x }) <|
  TM2.Stmt.branch (fun v => decide (v.tick = none))
    (TM2.Stmt.goto (fun _ => lp))
    (TM2.Stmt.push val (fun _ => hv.symm ▸ ()) (TM2.Stmt.goto (fun _ => lp)))

def dClearAny {k : ℕ} (st : DiagK) (lp nxt : DSt k) :
    TM2.Stmt diagΓ (DSt k) DiagVar :=
  TM2.Stmt.pop st (fun v x => { v with bit := if x.isNone then none else some false }) <|
  TM2.Stmt.branch (fun v => decide (v.bit = none))
    (TM2.Stmt.goto (fun _ => nxt)) (TM2.Stmt.goto (fun _ => lp))

def dClearStage (k : ℕ) (out : Bool) (st : Fin 23) : TM2.Stmt diagΓ (DSt k) DiagVar :=
  let nxt : DSt k := if h : st.val + 1 < 23 then .cleanup out ⟨st.val + 1, h⟩ else .haltOut out
  let lp : DSt k := .cleanup out st
  match st.val with
  | 0 => dClearAny .sIn lp nxt | 1 => dClearAny .s0 lp nxt
  | 2 => dClearAny .s1 lp nxt | 3 => dClearAny .sW lp nxt
  | 4 => dClearAny .sWTmp lp nxt | 5 => dClearAny .sProg lp nxt
  | 6 => dClearAny .sProgTmp lp nxt | 7 => dClearAny .rN lp nxt
  | 8 => dClearAny .rLog lp nxt | 9 => dClearAny .rI lp nxt
  | 10 => dClearAny .rLo lp nxt | 11 => dClearAny .rM lp nxt
  | 12 => dClearAny .rC lp nxt | 13 => dClearAny .rB lp nxt
  | 14 => dClearAny .rT lp nxt | 15 => dClearAny .rQ lp nxt
  | 16 => dClearAny .rIdx lp nxt | 17 => dClearAny .rClock lp nxt
  | 18 => dClearAny .rA lp nxt | 19 => dClearAny .rA2 lp nxt
  | 20 => dClearAny .rA3 lp nxt | 21 => dClearAny .rA4 lp nxt
  | _ => dClearAny .rA5 lp nxt

def dReadAction (k : ℕ) (site : SimSite) : TM2.Stmt diagΓ (DSt k) DiagVar :=
  TM2.Stmt.pop .sProg (fun v s => { v with uv := { v.uv with sym := s } }) <|
  TM2.Stmt.branch (fun v => decide (v.uv.sym = none))
    (TM2.Stmt.goto (fun _ => .univ site (.haltOut false))) <|
  TM2.Stmt.push .sProgTmp (fun v => v.uv.sym.getD .sep) <|
  TM2.Stmt.branch (fun v => decide (v.uv.sym = some .haltAcc))
    (TM2.Stmt.goto (fun _ => .univ site (.haltOut true))) <|
  TM2.Stmt.branch (fun v => decide (v.uv.sym = some .haltRej ∨
      v.uv.sym = some .sep ∨ v.uv.sym = some .unit))
    (TM2.Stmt.goto (fun _ => .univ site (.haltOut false))) <|
  TM2.Stmt.pop .rClock (fun v t => { v with uv := { v.uv with tick := t } }) <|
  TM2.Stmt.branch (fun v => decide (v.uv.tick = none))
    (TM2.Stmt.goto (fun _ => .univ site (.haltOut false))) <|
  liftUnivD site branchAllStepOps

def dReadQ (k : ℕ) (site : SimSite) : TM2.Stmt diagΓ (DSt k) DiagVar :=
  TM2.Stmt.pop .sProg (fun v s => { v with uv := { v.uv with sym := s } }) <|
  TM2.Stmt.branch (fun v => decide (v.uv.sym = none))
    (TM2.Stmt.goto (fun _ => .univ site (.haltOut false))) <|
  TM2.Stmt.push .sProgTmp (fun v => v.uv.sym.getD .sep) <|
  TM2.Stmt.branch (fun v => decide (v.uv.sym = some .unit))
    (TM2.Stmt.push .rQ (fun _ => ()) <|
     TM2.Stmt.goto (fun _ => .univ site .readQ)) <|
  TM2.Stmt.branch (fun v => decide (v.uv.sym = some .sep))
    (TM2.Stmt.goto (fun _ => .univ site .rewindProg)) <|
  TM2.Stmt.goto (fun _ => .univ site (.haltOut false))

/-- Exact, complete, zero-placeholder program for `zakDiagFinTM2 k`. -/
def zakDiagProg (k : ℕ) : DSt k → TM2.Stmt diagΓ (DSt k) DiagVar
  -- 1. Parse unary x = 1^n ++ [none], verify n ≥ 2, compute rLog = ⌊log₂ n⌋ & v.isP2
  | .chkUnary =>
    TM2.Stmt.pop .sIn (fun v x => { v with optB := x }) <|
    TM2.Stmt.branch (fun v => decide (v.optB = some (some true)))
      (TM2.Stmt.push .rN (fun _ => ()) (TM2.Stmt.goto (fun _ => .chkUnary))) <|
    TM2.Stmt.branch (fun v => decide (v.optB = some none))
      (TM2.Stmt.goto (fun _ => .chkPop2_1)) <|
    TM2.Stmt.goto (fun _ => .cleanup false 0)
  | .chkPop2_1 =>
    TM2.Stmt.pop .rN (fun v x => { v with tick := x }) <|
    TM2.Stmt.branch (fun v => decide (v.tick = none)) (TM2.Stmt.goto (fun _ => .cleanup false 0)) <|
    TM2.Stmt.push .rA (fun _ => ()) (TM2.Stmt.goto (fun _ => .chkPop2_2))
  | .chkPop2_2 =>
    TM2.Stmt.pop .rN (fun v x => { v with tick := x }) <|
    TM2.Stmt.branch (fun v => decide (v.tick = none)) (TM2.Stmt.goto (fun _ => .cleanup false 0)) <|
    TM2.Stmt.push .rA (fun _ => ()) (TM2.Stmt.goto (fun _ => .chkMoveNtoA))
  | .chkMoveNtoA =>
    dMoveU .rN .rA rfl rfl .chkMoveNtoA .chkDuplAtoN
  | .chkDuplAtoN =>
    TM2.Stmt.pop .rA (fun v x => { v with tick := x }) <|
    TM2.Stmt.branch (fun v => decide (v.tick = none))
      (TM2.Stmt.load (fun v => { v with isP2 := true }) (TM2.Stmt.goto (fun _ => .logEven))) <|
    TM2.Stmt.push .rN (fun _ => ()) <|
    TM2.Stmt.push .rA2 (fun _ => ()) (TM2.Stmt.goto (fun _ => .chkDuplAtoN))
  | .logEven =>
    TM2.Stmt.pop .rA2 (fun v x => { v with tick := x }) <|
    TM2.Stmt.branch (fun v => decide (v.tick = none)) (TM2.Stmt.goto (fun _ => .logExitEven)) <|
    TM2.Stmt.goto (fun _ => .logOdd)
  | .logOdd =>
    TM2.Stmt.pop .rA2 (fun v x => { v with tick := x }) <|
    TM2.Stmt.branch (fun v => decide (v.tick = none)) (TM2.Stmt.goto (fun _ => .logExitOdd)) <|
    TM2.Stmt.push .rA3 (fun _ => ()) (TM2.Stmt.goto (fun _ => .logEven))
  | .logExitEven =>
    TM2.Stmt.push .rLog (fun _ => ()) (TM2.Stmt.goto (fun _ => .logMoveQ))
  | .logExitOdd =>
    TM2.Stmt.pop .rA3 (fun v x => { v with tick := x }) <|
    TM2.Stmt.branch (fun v => decide (v.tick = none))
      (TM2.Stmt.push .rLo (fun _ => ()) <|
       TM2.Stmt.push .rLo (fun _ => ()) (TM2.Stmt.goto (fun _ => .fbAdd1I))) <|
    TM2.Stmt.load (fun v => { v with isP2 := false }) <|
    TM2.Stmt.push .rA2 (fun _ => ()) <|
    TM2.Stmt.push .rLog (fun _ => ()) (TM2.Stmt.goto (fun _ => .logMoveQ))
  | .logMoveQ =>
    dMoveU .rA3 .rA2 rfl rfl .logMoveQ .logEven

  -- 2. findBlock: decode (m, c, b) = decodeTripleBits i
  | .fbAdd1I =>
    TM2.Stmt.push .rA (fun _ => ()) (TM2.Stmt.goto (fun _ => .fbCopyI))
  | .fbCopyI =>
    dDuplU .rI .rA .rA2 rfl rfl rfl .fbCopyI .fbRestI
  | .fbRestI =>
    dMoveU .rA2 .rI rfl rfl .fbRestI .fbTz1Even
  | .fbTz1Even =>
    TM2.Stmt.pop .rA (fun v x => { v with tick := x }) <|
    TM2.Stmt.branch (fun v => decide (v.tick = none)) (TM2.Stmt.goto (fun _ => .fbTz1PushM)) <|
    TM2.Stmt.goto (fun _ => .fbTz1Odd)
  | .fbTz1Odd =>
    TM2.Stmt.pop .rA (fun v x => { v with tick := x }) <|
    TM2.Stmt.branch (fun v => decide (v.tick = none))
      (TM2.Stmt.push .rA2 (fun _ => ()) (TM2.Stmt.goto (fun _ => .fbTz2Even))) <|
    TM2.Stmt.push .rA2 (fun _ => ()) (TM2.Stmt.goto (fun _ => .fbTz1Even))
  | .fbTz1PushM =>
    TM2.Stmt.push .rM (fun _ => ()) (TM2.Stmt.goto (fun _ => .fbTz1MoveQ))
  | .fbTz1MoveQ =>
    dMoveU .rA2 .rA rfl rfl .fbTz1MoveQ .fbTz1Even
  | .fbTz2Even =>
    TM2.Stmt.pop .rA2 (fun v x => { v with tick := x }) <|
    TM2.Stmt.branch (fun v => decide (v.tick = none)) (TM2.Stmt.goto (fun _ => .fbTz2PushC)) <|
    TM2.Stmt.goto (fun _ => .fbTz2Odd)
  | .fbTz2Odd =>
    TM2.Stmt.pop .rA2 (fun v x => { v with tick := x }) <|
    TM2.Stmt.branch (fun v => decide (v.tick = none))
      (TM2.Stmt.push .rA (fun _ => ()) (TM2.Stmt.goto (fun _ => .fbSetCap))) <|
    TM2.Stmt.push .rB (fun _ => ()) (TM2.Stmt.goto (fun _ => .fbTz2Even))
  | .fbTz2PushC =>
    TM2.Stmt.push .rC (fun _ => ()) (TM2.Stmt.goto (fun _ => .fbTz2MoveQ))
  | .fbTz2MoveQ =>
    dMoveU .rB .rA2 rfl rfl .fbTz2MoveQ .fbTz2Even

  -- 3. findBlock: rA3 := min lo (L + 1) (preserving rLo and rLog)
  | .fbSetCap =>
    dDuplU .rLog .rA .rA5 rfl rfl rfl .fbSetCap .fbRestLogCap
  | .fbRestLogCap =>
    dMoveU .rA5 .rLog rfl rfl .fbRestLogCap .fbCapLo
  | .fbCapLo =>
    dAddTruncDuplU .rLo .rA5 .rA3 .rA rfl rfl rfl rfl .fbCapLo .fbRestLoCap
  | .fbRestLoCap =>
    dMoveU .rA5 .rLo rfl rfl .fbRestLoCap .fbClearCapRem
  | .fbClearCapRem =>
    dClearU .rA rfl .fbClearCapRem .fbPowInit

  -- 4. findBlock: rT := min (lo^k) (L + 1) (preserving rA3 = min lo cap, rLog = L)
  | .fbPowInit =>
    TM2.Stmt.push .rT (fun _ => ()) <|
    TM2.Stmt.goto (fun _ => if h : 0 < k then .fbPowClearSlack ⟨0, h⟩ else .fbMulCClearSlack)
  | .fbPowClearSlack r =>
    TM2.Stmt.pop .rA4 (fun v x => { v with tick := x }) <|
    TM2.Stmt.branch (fun v => decide (v.tick = none))
      (TM2.Stmt.push .rA4 (fun _ => ()) (TM2.Stmt.goto (fun _ => .fbPowFillSlack r)))
      (TM2.Stmt.goto (fun _ => .fbPowClearSlack r))
  | .fbPowFillSlack r =>
    dDuplU .rLog .rA4 .rA5 rfl rfl rfl (.fbPowFillSlack r) (.fbPowRestLog r)
  | .fbPowRestLog r =>
    dMoveU .rA5 .rLog rfl rfl (.fbPowRestLog r) (.fbPowOuter r)
  | .fbPowOuter r =>
    TM2.Stmt.pop .rT (fun v x => { v with tick := x }) <|
    TM2.Stmt.branch (fun v => decide (v.tick = none))
      (TM2.Stmt.goto (fun _ => .fbPowMove r)) (TM2.Stmt.goto (fun _ => .fbPowInner r))
  | .fbPowInner r =>
    dAddTruncDuplU .rA3 .rA5 .rA2 .rA4 rfl rfl rfl rfl (.fbPowInner r) (.fbPowRestBase r)
  | .fbPowRestBase r =>
    dMoveU .rA5 .rA3 rfl rfl (.fbPowRestBase r) (.fbPowOuter r)
  | .fbPowMove r =>
    dMoveU .rA2 .rT rfl rfl (.fbPowMove r)
      (if h : r.val + 1 < k then .fbPowClearSlack ⟨r.val + 1, h⟩ else .fbMulCClearSlack)

  -- 5. findBlock: rT := min (c * rT) (L + 1) (preserving rC = c, rLog = L)
  | .fbMulCClearSlack =>
    TM2.Stmt.pop .rA4 (fun v x => { v with tick := x }) <|
    TM2.Stmt.branch (fun v => decide (v.tick = none))
      (TM2.Stmt.push .rA4 (fun _ => ()) (TM2.Stmt.goto (fun _ => .fbMulCFillSlack)))
      (TM2.Stmt.goto (fun _ => .fbMulCClearSlack))
  | .fbMulCFillSlack =>
    dDuplU .rLog .rA4 .rA5 rfl rfl rfl .fbMulCFillSlack .fbMulCRestLog
  | .fbMulCRestLog =>
    dMoveU .rA5 .rLog rfl rfl .fbMulCRestLog .fbMulCOuter
  | .fbMulCOuter =>
    TM2.Stmt.pop .rC (fun v x => { v with tick := x }) <|
    TM2.Stmt.branch (fun v => decide (v.tick = none))
      (TM2.Stmt.goto (fun _ => .fbMulCRestC)) <|
    TM2.Stmt.push .rA (fun _ => ()) (TM2.Stmt.goto (fun _ => .fbMulCInner))
  | .fbMulCInner =>
    dAddTruncDuplU .rT .rA5 .rA2 .rA4 rfl rfl rfl rfl .fbMulCInner .fbMulCRestT
  | .fbMulCRestT =>
    dMoveU .rA5 .rT rfl rfl .fbMulCRestT .fbMulCOuter
  | .fbMulCRestC =>
    dMoveU .rA .rC rfl rfl .fbMulCRestC .fbMulCClearT
  | .fbMulCClearT =>
    dClearU .rT rfl .fbMulCClearT .fbMulCMove
  | .fbMulCMove =>
    dMoveU .rA2 .rT rfl rfl .fbMulCMove .fbEClearSlack

  -- 6. findBlock: rA2 := min (rT + b + min lo cap + i + 2) cap (slack in rA4)
  | .fbEClearSlack =>
    TM2.Stmt.pop .rA4 (fun v x => { v with tick := x }) <|
    TM2.Stmt.branch (fun v => decide (v.tick = none))
      (TM2.Stmt.push .rA4 (fun _ => ()) (TM2.Stmt.goto (fun _ => .fbEFillSlack)))
      (TM2.Stmt.goto (fun _ => .fbEClearSlack))
  | .fbEFillSlack =>
    dDuplU .rLog .rA4 .rA5 rfl rfl rfl .fbEFillSlack .fbERestLog
  | .fbERestLog =>
    dMoveU .rA5 .rLog rfl rfl .fbERestLog .fbEAddT
  | .fbEAddT => dAddTruncDuplU .rT .rA5 .rA2 .rA4 rfl rfl rfl rfl .fbEAddT .fbERestT
  | .fbERestT => dMoveU .rA5 .rT rfl rfl .fbERestT .fbEAddB
  | .fbEAddB => dAddTruncDuplU .rB .rA5 .rA2 .rA4 rfl rfl rfl rfl .fbEAddB .fbERestB
  | .fbERestB => dMoveU .rA5 .rB rfl rfl .fbERestB .fbEAddBase
  | .fbEAddBase => dAddTruncDuplU .rA3 .rA5 .rA2 .rA4 rfl rfl rfl rfl .fbEAddBase .fbERestBase
  | .fbERestBase => dMoveU .rA5 .rA3 rfl rfl .fbERestBase .fbEAddI
  | .fbEAddI => dAddTruncDuplU .rI .rA5 .rA2 .rA4 rfl rfl rfl rfl .fbEAddI .fbERestI
  | .fbERestI => dMoveU .rA5 .rI rfl rfl .fbERestI .fbEAddTwo
  | .fbEAddTwo =>
    TM2.Stmt.pop .rA4 (fun v x => { v with tick := x }) <|
    TM2.Stmt.branch (fun v => decide (v.tick = none)) (TM2.Stmt.goto (fun _ => .fbECheck)) <|
    TM2.Stmt.push .rA2 (fun _ => ()) <|
    TM2.Stmt.pop .rA4 (fun v x => { v with tick := x }) <|
    TM2.Stmt.branch (fun v => decide (v.tick = none)) (TM2.Stmt.goto (fun _ => .fbECheck)) <|
    TM2.Stmt.push .rA2 (fun _ => ()) (TM2.Stmt.goto (fun _ => .fbECheck))
  | .fbECheck =>
    TM2.Stmt.pop .rA4 (fun v x => { v with tick := x }) <|
    TM2.Stmt.branch (fun v => decide (v.tick = none))
      (TM2.Stmt.goto (fun _ => .decMod21 false ⟨0, by decide⟩)) <|
    TM2.Stmt.pop .rA4 (fun v x => { v with tick := x }) <|
    TM2.Stmt.branch (fun v => decide (v.tick = none) && v.isP2)
      (TM2.Stmt.goto (fun _ => .decMod21 true ⟨0, by decide⟩)) <|
    TM2.Stmt.goto (fun _ => .fbAdvClearM)

  -- 7. findBlock advance: lo := 2 ^ rA2 + 1, i := i + 1
  | .fbAdvClearM => dClearU .rM rfl .fbAdvClearM .fbAdvClearC
  | .fbAdvClearC => dClearU .rC rfl .fbAdvClearC .fbAdvClearB
  | .fbAdvClearB => dClearU .rB rfl .fbAdvClearB .fbAdvClearT
  | .fbAdvClearT => dClearU .rT rfl .fbAdvClearT .fbAdvClearBase
  | .fbAdvClearBase => dClearU .rA3 rfl .fbAdvClearBase .fbAdvClearSlack
  | .fbAdvClearSlack => dClearU .rA4 rfl .fbAdvClearSlack .fbAdvClearLo
  | .fbAdvClearLo => dClearU .rLo rfl .fbAdvClearLo .fbAdvInit
  | .fbAdvInit =>
    TM2.Stmt.push .rLo (fun _ => ()) (TM2.Stmt.goto (fun _ => .fbAdvDouble))
  | .fbAdvDouble =>
    TM2.Stmt.pop .rA2 (fun v x => { v with tick := x }) <|
    TM2.Stmt.branch (fun v => decide (v.tick = none))
      (TM2.Stmt.push .rLo (fun _ => ()) (TM2.Stmt.goto (fun _ => .fbAdvIncI))) <|
    TM2.Stmt.goto (fun _ => .fbAdvDuplLo)
  | .fbAdvDuplLo =>
    TM2.Stmt.pop .rLo (fun v x => { v with tick := x }) <|
    TM2.Stmt.branch (fun v => decide (v.tick = none))
      (TM2.Stmt.goto (fun _ => .fbAdvRestLo)) <|
    TM2.Stmt.push .rA5 (fun _ => ()) <|
    TM2.Stmt.push .rA5 (fun _ => ()) (TM2.Stmt.goto (fun _ => .fbAdvDuplLo))
  | .fbAdvRestLo =>
    dMoveU .rA5 .rLo rfl rfl .fbAdvRestLo .fbAdvDouble
  | .fbAdvIncI =>
    TM2.Stmt.push .rI (fun _ => ()) (TM2.Stmt.goto (fun _ => .fbAdd1I))

  -- 8. decodeProg: converts rM into sProg = natToProg m via repeated mod 21
  | .decMod21 isEp rem =>
    TM2.Stmt.pop .rM (fun v x => { v with tick := x }) <|
    TM2.Stmt.branch (fun v => decide (v.tick = none))
      (if h : rem.val = 0 then
         TM2.Stmt.goto (fun _ => .decClearQ isEp)
       else
         TM2.Stmt.push .sProgTmp (fun _ => ProgSym.equivFin.symm ⟨rem.val - 1, by omega⟩) <|
         TM2.Stmt.goto (fun _ => .decMoveQ isEp)) <|
    (if h : rem.val < 20 then
       TM2.Stmt.goto (fun _ => .decMod21 isEp ⟨rem.val + 1, by omega⟩)
     else
       TM2.Stmt.push .rQ (fun _ => ()) <|
       TM2.Stmt.goto (fun _ => .decMod21 isEp ⟨0, by decide⟩))
  | .decMoveQ isEp =>
    dMoveU .rQ .rM rfl rfl (.decMoveQ isEp) (.decMod21 isEp ⟨0, by decide⟩)
  | .decClearQ isEp =>
    dClearU .rQ rfl (.decClearQ isEp) (.decRewind isEp)
  | .decRewind isEp =>
    TM2.Stmt.pop .sProgTmp (fun v s => { v with sym := s }) <|
    TM2.Stmt.branch (fun v => decide (v.sym = none))
      (TM2.Stmt.goto (fun _ => if isEp then .epClrE else .intClrE)) <|
    TM2.Stmt.push .sProg (fun v => v.sym.getD .sep) (TM2.Stmt.goto (fun _ => .decRewind isEp))

  -- 9. interior: rT := c * (n+1)^k + b, s0 := 1^(n+1), s1 := w.take(t+1), run univ
  | .intClrE => dClearU .rA2 rfl .intClrE .intClrT
  | .intClrT => dClearU .rT rfl .intClrT .intClrBase
  | .intClrBase => dClearU .rA3 rfl .intClrBase .intClrSlack
  | .intClrSlack =>
    TM2.Stmt.pop .rA4 (fun v x => { v with tick := x }) <|
    TM2.Stmt.branch (fun v => decide (v.tick = none))
      (TM2.Stmt.push .rA3 (fun _ => ()) (TM2.Stmt.goto (fun _ => .intBuildBase)))
      (TM2.Stmt.goto (fun _ => .intClrSlack))
  | .intBuildBase =>
    dDuplU .rN .rA3 .rA5 rfl rfl rfl .intBuildBase .intRestN
  | .intRestN => dMoveU .rA5 .rN rfl rfl .intRestN .intPowInit
  | .intPowInit =>
    TM2.Stmt.push .rA4 (fun _ => ()) <|
    TM2.Stmt.goto (fun _ => if h : 0 < k then .intPowOuter ⟨0, h⟩ else .intMulCOuter)
  | .intPowOuter r =>
    TM2.Stmt.pop .rA4 (fun v x => { v with tick := x }) <|
    TM2.Stmt.branch (fun v => decide (v.tick = none))
      (TM2.Stmt.goto (fun _ => .intPowMove r)) (TM2.Stmt.goto (fun _ => .intPowInner r))
  | .intPowInner r =>
    TM2.Stmt.pop .rA3 (fun v x => { v with tick := x }) <|
    TM2.Stmt.branch (fun v => decide (v.tick = none))
      (TM2.Stmt.goto (fun _ => .intPowRestBase r)) <|
    TM2.Stmt.push .rA5 (fun _ => ()) <|
    TM2.Stmt.push .rA2 (fun _ => ()) (TM2.Stmt.goto (fun _ => .intPowInner r))
  | .intPowRestBase r =>
    dMoveU .rA5 .rA3 rfl rfl (.intPowRestBase r) (.intPowOuter r)
  | .intPowMove r =>
    dMoveU .rA2 .rA4 rfl rfl (.intPowMove r)
      (if h : r.val + 1 < k then .intPowOuter ⟨r.val + 1, h⟩ else .intMulCOuter)
  | .intMulCOuter =>
    TM2.Stmt.pop .rC (fun v x => { v with tick := x }) <|
    TM2.Stmt.branch (fun v => decide (v.tick = none))
      (TM2.Stmt.goto (fun _ => .intClrPow)) (TM2.Stmt.goto (fun _ => .intMulCInner))
  | .intMulCInner =>
    TM2.Stmt.pop .rA4 (fun v x => { v with tick := x }) <|
    TM2.Stmt.branch (fun v => decide (v.tick = none))
      (TM2.Stmt.goto (fun _ => .intMulCRestPow)) <|
    TM2.Stmt.push .rA5 (fun _ => ()) <|
    TM2.Stmt.push .rT (fun _ => ()) (TM2.Stmt.goto (fun _ => .intMulCInner))
  | .intMulCRestPow =>
    dMoveU .rA5 .rA4 rfl rfl .intMulCRestPow .intMulCOuter
  | .intClrPow => dClearU .rA4 rfl .intClrPow .intAddB
  | .intAddB => dMoveU .rB .rT rfl rfl .intAddB .intBuildS0
  | .intBuildS0 =>
    TM2.Stmt.push .s0 (fun _ => true) <|
    TM2.Stmt.pop .rN (fun v x => { v with tick := x }) <|
    TM2.Stmt.branch (fun v => decide (v.tick = none))
      (TM2.Stmt.goto (fun _ => .intRestNS0)) <|
    TM2.Stmt.push .rA5 (fun _ => ()) (TM2.Stmt.goto (fun _ => .intBuildS0))
  | .intRestNS0 => dMoveU .rA5 .rN rfl rfl .intRestNS0 .intCopyT
  | .intCopyT =>
    TM2.Stmt.pop .rT (fun v x => { v with tick := x }) <|
    TM2.Stmt.branch (fun v => decide (v.tick = none))
      (TM2.Stmt.push .rA (fun _ => ()) (TM2.Stmt.goto (fun _ => .intCopyW))) <|
    TM2.Stmt.push .rClock (fun _ => ()) <|
    TM2.Stmt.push .rA (fun _ => ()) (TM2.Stmt.goto (fun _ => .intCopyT))
  | .intCopyW =>
    TM2.Stmt.pop .rA (fun v x => { v with tick := x }) <|
    TM2.Stmt.branch (fun v => decide (v.tick = none)) (TM2.Stmt.goto (fun _ => .intRevW)) <|
    TM2.Stmt.pop .sIn (fun v x => { v with optB := x }) <|
    TM2.Stmt.branch (fun v => decide (v.optB = some (some false)))
      (TM2.Stmt.push .sWTmp (fun _ => false) (TM2.Stmt.goto (fun _ => .intCopyW))) <|
    TM2.Stmt.branch (fun v => decide (v.optB = some (some true)))
      (TM2.Stmt.push .sWTmp (fun _ => true) (TM2.Stmt.goto (fun _ => .intCopyW))) <|
    TM2.Stmt.goto (fun _ => .intRevW)
  | .intRevW =>
    TM2.Stmt.pop .sWTmp (fun v x => { v with bit := x }) <|
    TM2.Stmt.branch (fun v => decide (v.bit = none)) (TM2.Stmt.goto (fun _ => .intRun)) <|
    TM2.Stmt.push .s1 (fun v => v.bit.getD false) (TM2.Stmt.goto (fun _ => .intRevW))
  | .intRun =>
    TM2.Stmt.load (fun v => { v with uv := univInitVar }) (TM2.Stmt.goto (fun _ => .univ .interior .buildIdx))

  -- 10. endpoint: shortlex odometer over w.length ≤ t + 1 (rA = slack)
  | .epClrE => dClearU .rA2 rfl .epClrE .epClrBase
  | .epClrBase => dClearU .rA3 rfl .epClrBase .epClrSlack
  | .epClrSlack =>
    TM2.Stmt.pop .rB (fun v x => { v with tick := x }) <|
    TM2.Stmt.branch (fun v => decide (v.tick = none))
      (TM2.Stmt.push .rA (fun _ => ()) (TM2.Stmt.goto (fun _ => .epInitSlack)))
      (TM2.Stmt.push .rT (fun _ => ()) (TM2.Stmt.goto (fun _ => .epClrSlack)))
  | .epInitSlack =>
    dDuplU .rT .rA .rA5 rfl rfl rfl .epInitSlack .epRestTInit
  | .epRestTInit => dMoveU .rA5 .rT rfl rfl .epRestTInit .epBuildS0
  | .epBuildS0 =>
    TM2.Stmt.pop .rLo (fun v x => { v with tick := x }) <|
    TM2.Stmt.branch (fun v => decide (v.tick = none)) (TM2.Stmt.goto (fun _ => .epRestLo)) <|
    TM2.Stmt.push .s0 (fun _ => true) <|
    TM2.Stmt.push .rA5 (fun _ => ()) (TM2.Stmt.goto (fun _ => .epBuildS0))
  | .epRestLo => dMoveU .rA5 .rLo rfl rfl .epRestLo .epCopyW
  | .epCopyW =>
    TM2.Stmt.pop .sW (fun v x => { v with bit := x }) <|
    TM2.Stmt.branch (fun v => decide (v.bit = none)) (TM2.Stmt.goto (fun _ => .epRevW)) <|
    TM2.Stmt.push .sWTmp (fun v => v.bit.getD false) (TM2.Stmt.goto (fun _ => .epCopyW))
  | .epRevW =>
    TM2.Stmt.pop .sWTmp (fun v x => { v with bit := x }) <|
    TM2.Stmt.branch (fun v => decide (v.bit = none)) (TM2.Stmt.goto (fun _ => .epCopyT)) <|
    TM2.Stmt.push .sW (fun v => v.bit.getD false) <|
    TM2.Stmt.push .s1 (fun v => v.bit.getD false) (TM2.Stmt.goto (fun _ => .epRevW))
  | .epCopyT => dDuplU .rT .rClock .rA5 rfl rfl rfl .epCopyT .epRestT
  | .epRestT => dMoveU .rA5 .rT rfl rfl .epRestT .epRun
  | .epRun =>
    TM2.Stmt.load (fun v => { v with uv := univInitVar }) (TM2.Stmt.goto (fun _ => .univ .endpoint .buildIdx))
  | .epClrS0 => dClearAny .s0 .epClrS0 .epClrS1
  | .epClrS1 => dClearAny .s1 .epClrS1 .epClrQ
  | .epClrQ => dClearU .rQ rfl .epClrQ .epClrIdx
  | .epClrIdx => dClearU .rIdx rfl .epClrIdx .epClrClk
  | .epClrClk => dClearU .rClock rfl .epClrClk .epRewindProg
  | .epRewindProg =>
    TM2.Stmt.pop .sProgTmp (fun v s => { v with sym := s }) <|
    TM2.Stmt.branch (fun v => decide (v.sym = none)) (TM2.Stmt.goto (fun _ => .odoScan)) <|
    TM2.Stmt.push .sProg (fun v => v.sym.getD .sep) (TM2.Stmt.goto (fun _ => .epRewindProg))
  | .odoScan =>
    TM2.Stmt.pop .sW (fun v x => { v with bit := x }) <|
    TM2.Stmt.branch (fun v => decide (v.bit = some true))
      (TM2.Stmt.push .sWTmp (fun _ => false) (TM2.Stmt.goto (fun _ => .odoScan))) <|
    TM2.Stmt.branch (fun v => decide (v.bit = some false))
      (TM2.Stmt.push .sW (fun _ => true) (TM2.Stmt.goto (fun _ => .odoRestore))) <|
    TM2.Stmt.pop .rA (fun v x => { v with tick := x }) <|
    TM2.Stmt.branch (fun v => decide (v.tick = none))
      (TM2.Stmt.goto (fun _ => .cleanup true 0)) <|
    TM2.Stmt.push .sWTmp (fun _ => false) (TM2.Stmt.goto (fun _ => .odoRestore))
  | .odoRestore =>
    TM2.Stmt.pop .sWTmp (fun v x => { v with bit := x }) <|
    TM2.Stmt.branch (fun v => decide (v.bit = none)) (TM2.Stmt.goto (fun _ => .epBuildS0)) <|
    TM2.Stmt.push .sW (fun v => v.bit.getD false) (TM2.Stmt.goto (fun _ => .odoRestore))

  -- 11. Embedded universal simulator (reuses univProg directly!)
  | .univ site .readAction => dReadAction k site
  | .univ site .readQ => dReadQ k site
  | .univ .interior (.haltOut b) => TM2.Stmt.goto (fun _ => .cleanup b 0)
  | .univ .endpoint (.haltOut true) => TM2.Stmt.goto (fun _ => .cleanup false 0)
  | .univ .endpoint (.haltOut false) => TM2.Stmt.goto (fun _ => .epClrS0)
  | .univ site ul => liftUnivD site (univProg ul)

  -- 12. Full cleanup & halt
  | .cleanup out st => dClearStage k out st
  | .haltOut out => TM2.Stmt.push .sOut (fun _ => out) (TM2.Stmt.load (fun _ => diagInitVar) TM2.Stmt.halt)

/-- Concrete single fixed-arity `Turing.FinTM2` diagonalizer for `zakDiagLangBigO k`. -/
noncomputable def zakDiagFinTM2 (k : ℕ) : FinTM2 where
  K := DiagK
  k₀ := .sIn
  k₁ := .sOut
  Γ := diagΓ
  Γk₀Fin := inferInstanceAs (Fintype (Option Bool))
  Λ := DSt k
  main := .chkUnary
  σ := DiagVar
  initialState := diagInitVar
  m := zakDiagProg k

/-! ### Section 4b: Generic Loop Lemmas & Embedded `univFinTM2` Bridge -/

private lemma cast_rep_zero {α : Type} (h : α = Unit) :
    (h.symm ▸ (List.replicate 0 () : List Unit) : List α) = [] := by subst h; rfl

private lemma cast_rep_succ {α : Type} (h : α = Unit) (m : ℕ) :
    (h.symm ▸ (List.replicate (m + 1) () : List Unit) : List α) =
      (h.symm ▸ ()) :: (h.symm ▸ List.replicate m ()) := by subst h; rfl

private lemma cast_cons_rep_unit {α : Type} (h : α = Unit) (n : ℕ) :
    ((h.symm ▸ ()) : α) :: (h.symm ▸ List.replicate n ()) =
      h.symm ▸ List.replicate (n + 1) () := by subst h; rfl

private lemma cast_opt_none_unit {α : Type} (h : α = Unit) :
    (h ▸ (none : Option α) : Option Unit) = none := by subst h; rfl

private lemma cast_opt_some_unit {α : Type} (h : α = Unit) (a : α) :
    (h ▸ (some a : Option α) : Option Unit) = some () := by subst h; cases a; rfl

private def dRep (r : DiagK) (hr : diagΓ r = Unit) (m : ℕ) : List (diagΓ r) :=
  hr.symm ▸ List.replicate m ()

private lemma dRep_zero (r : DiagK) (hr : diagΓ r = Unit) : dRep r hr 0 = [] :=
  cast_rep_zero hr

private lemma dRep_succ (r : DiagK) (hr : diagΓ r = Unit) (m : ℕ) :
    dRep r hr (m + 1) = (hr.symm ▸ ()) :: dRep r hr m :=
  cast_rep_succ hr m

private lemma dStep_eq {k : ℕ} (l : DSt k) (v : DiagVar) (S : ∀ j : DiagK, List (diagΓ j)) :
    (zakDiagFinTM2 k).step ⟨some l, v, S⟩ = some (TM2.stepAux (zakDiagProg k l) v S) := rfl

private lemma upd_eq_self_of_nil {k : DiagK} (S : ∀ j : DiagK, List (diagΓ j)) (h : S k = []) :
    Function.update S k [] = S := by
  funext j; by_cases hj : j = k
  · subst hj; simp [h]
  · simp [hj]

private lemma dClearU_runsTo {k : ℕ} (lp nxt : DSt k) (r : DiagK) (hr : diagΓ r = Unit)
    (hprog : zakDiagProg k lp = dClearU r hr lp nxt) :
    ∀ (m : ℕ) (v : DiagVar) (S : ∀ j : DiagK, List (diagΓ j)),
      S r = dRep r hr m →
      RunsTo (zakDiagFinTM2 k) ⟨some lp, v, S⟩
        ⟨some nxt, { v with tick := none },
          (Function.update S r [] : ∀ j : DiagK, List (diagΓ j))⟩ (m + 1) := by
  intro m; induction m with
  | zero =>
    intro v S hS
    refine RunsTo.step ?_
    rw [dStep_eq, hprog]; dsimp only [dClearU]
    have hnil : S r = [] := hS.trans (dRep_zero r hr)
    simp only [TM2.stepAux, hnil, List.head?_nil, List.tail_nil, cast_opt_none_unit hr,
      decide_true, cond_true, upd_eq_self_of_nil S hnil]
    rfl
  | succ m ih =>
    intro v S hS
    have hstep : RunsTo (zakDiagFinTM2 k) ⟨some lp, v, S⟩
        ⟨some lp, { v with tick := some () },
          (Function.update S r (dRep r hr m) : ∀ j : DiagK, List (diagΓ j))⟩ 1 := by
      refine RunsTo.step ?_
      rw [dStep_eq, hprog]; dsimp only [dClearU]
      have hcons : S r = (hr.symm ▸ ()) :: dRep r hr m := hS.trans (dRep_succ r hr m)
      simp only [TM2.stepAux, hcons, List.head?_cons, List.tail_cons, cast_opt_some_unit hr _,
        reduceCtorEq, decide_false, cond_false]
      rfl
    have hrest := ih { v with tick := some () } (Function.update S r (dRep r hr m)) (by simp)
    have hup : Function.update (Function.update S r (dRep r hr m)) r [] = Function.update S r [] := by
      funext j; by_cases hj : j = r <;> simp [hj]
    dsimp only at hrest
    rw [hup] at hrest
    exact (hstep.trans hrest).mono (by omega)

private lemma dMoveU_runsTo {k : ℕ} (lp nxt : DSt k) (src dst : DiagK)
    (hs : diagΓ src = Unit) (hd : diagΓ dst = Unit) (hne : src ≠ dst)
    (hprog : zakDiagProg k lp = dMoveU src dst hs hd lp nxt) :
    ∀ (m n : ℕ) (v : DiagVar) (S : ∀ j : DiagK, List (diagΓ j)),
      S src = dRep src hs m →
      S dst = dRep dst hd n →
      RunsTo (zakDiagFinTM2 k) ⟨some lp, v, S⟩
        ⟨some nxt, { v with tick := none },
         (Function.update (Function.update S src []) dst (dRep dst hd (m + n)) : ∀ j : DiagK, List (diagΓ j))⟩
        (m + 1) := by
  intro m; induction m with
  | zero =>
    intro n v S hS hD
    refine RunsTo.step ?_
    rw [dStep_eq, hprog]; dsimp only [dMoveU]
    have hnil : S src = [] := hS.trans (dRep_zero src hs)
    simp only [TM2.stepAux, hnil, List.head?_nil, List.tail_nil, cast_opt_none_unit hs,
      decide_true, cond_true]
    apply congrArg some; congr 1; funext j
    by_cases hj : j = dst
    · subst hj; simp only [Function.update_self, Function.update_of_ne hne.symm, Nat.zero_add, hD]
    · by_cases hj2 : j = src
      · subst hj2; simp only [Function.update_of_ne hne, Function.update_self]
      · simp only [Function.update_of_ne hj, Function.update_of_ne hj2]
  | succ m ih =>
    intro n v S hS hD
    let S1 : ∀ j : DiagK, List (diagΓ j) :=
      Function.update (Function.update S src (dRep src hs m)) dst (dRep dst hd (n + 1))
    have hstep : RunsTo (zakDiagFinTM2 k) ⟨some lp, v, S⟩
        ⟨some lp, { v with tick := some () }, S1⟩ 1 := by
      refine RunsTo.step ?_
      rw [dStep_eq, hprog]; dsimp only [dMoveU]
      have hcons : S src = (hs.symm ▸ ()) :: dRep src hs m := hS.trans (dRep_succ src hs m)
      simp only [TM2.stepAux, hcons, List.head?_cons, List.tail_cons, cast_opt_some_unit hs _,
        reduceCtorEq, decide_false, cond_false, Function.update_of_ne hne.symm, hD,
        ← dRep_succ dst hd n, S1]
      rfl
    have hrest := ih (n + 1) { v with tick := some () } S1 (by simp [S1, hne]) (by simp [S1])
    have hup : Function.update (Function.update S1 src []) dst (dRep dst hd (m + (n + 1))) =
        Function.update (Function.update S src []) dst (dRep dst hd (m + 1 + n)) := by
      funext j
      by_cases hj : j = dst
      · subst hj; simp only [Function.update_self, show m + (n + 1) = m + 1 + n by omega]
      · by_cases hj2 : j = src
        · subst hj2; simp only [Function.update_of_ne hne, Function.update_self]
        · simp only [S1, Function.update_of_ne hj, Function.update_of_ne hj2]
    dsimp only at hrest
    rw [hup] at hrest
    exact (hstep.trans hrest).mono (by omega)

private lemma dDuplU_runsTo {k : ℕ} (lp nxt : DSt k) (src d1 d2 : DiagK)
    (hs : diagΓ src = Unit) (h1 : diagΓ d1 = Unit) (h2 : diagΓ d2 = Unit)
    (hs1 : src ≠ d1) (hs2 : src ≠ d2) (h12 : d1 ≠ d2)
    (hprog : zakDiagProg k lp = dDuplU src d1 d2 hs h1 h2 lp nxt) :
    ∀ (m n1 n2 : ℕ) (v : DiagVar) (S : ∀ j : DiagK, List (diagΓ j)),
      S src = dRep src hs m →
      S d1 = dRep d1 h1 n1 →
      S d2 = dRep d2 h2 n2 →
      RunsTo (zakDiagFinTM2 k) ⟨some lp, v, S⟩
        ⟨some nxt, { v with tick := none },
         (Function.update (Function.update (Function.update S src []) d1 (dRep d1 h1 (m + n1)))
           d2 (dRep d2 h2 (m + n2)) : ∀ j : DiagK, List (diagΓ j))⟩
        (m + 1) := by
  intro m; induction m with
  | zero =>
    intro n1 n2 v S hS hD1 hD2
    refine RunsTo.step ?_
    rw [dStep_eq, hprog]; dsimp only [dDuplU]
    have hnil : S src = [] := hS.trans (dRep_zero src hs)
    simp only [TM2.stepAux, hnil, List.head?_nil, List.tail_nil, cast_opt_none_unit hs,
      decide_true, cond_true]
    apply congrArg some; congr 1; funext j
    by_cases j2 : j = d2
    · subst j2; simp only [Function.update_self]; rw [Function.update_of_ne hs2.symm, Nat.zero_add]; exact hD2
    · by_cases j1 : j = d1
      · subst j1; simp only [Function.update_of_ne h12, Function.update_self]; rw [Function.update_of_ne hs1.symm, Nat.zero_add]; exact hD1
      · by_cases js : j = src
        · subst js; simp only [Function.update_of_ne hs2, Function.update_of_ne hs1, Function.update_self]
        · simp only [Function.update_of_ne j2, Function.update_of_ne j1, Function.update_of_ne js]
  | succ m ih =>
    intro n1 n2 v S hS hD1 hD2
    let S1 : ∀ j : DiagK, List (diagΓ j) := Function.update
      (Function.update (Function.update S src (dRep src hs m)) d1 (dRep d1 h1 (n1 + 1)))
      d2 (dRep d2 h2 (n2 + 1))
    have hstep : RunsTo (zakDiagFinTM2 k) ⟨some lp, v, S⟩
        ⟨some lp, { v with tick := some () }, S1⟩ 1 := by
      refine RunsTo.step ?_
      rw [dStep_eq, hprog]; dsimp only [dDuplU]
      have hcons : S src = (hs.symm ▸ ()) :: dRep src hs m := hS.trans (dRep_succ src hs m)
      simp only [TM2.stepAux, hcons, List.head?_cons, List.tail_cons, cast_opt_some_unit hs _,
        reduceCtorEq, decide_false, cond_false, Function.update_of_ne hs1.symm,
        Function.update_of_ne hs2.symm, Function.update_of_ne h12.symm, hD1, hD2,
        ← dRep_succ d1 h1 n1, ← dRep_succ d2 h2 n2, S1]
      rfl
    have hrest := ih (n1 + 1) (n2 + 1) { v with tick := some () } S1
      (by simp [S1, hs1, hs2]) (by simp [S1, h12]) (by simp [S1])
    have hup : Function.update (Function.update (Function.update S1 src []) d1 (dRep d1 h1 (m + (n1 + 1))))
          d2 (dRep d2 h2 (m + (n2 + 1))) =
        Function.update (Function.update (Function.update S src []) d1 (dRep d1 h1 (m + 1 + n1)))
          d2 (dRep d2 h2 (m + 1 + n2)) := by
      funext j
      by_cases j2 : j = d2
      · subst j2; simp only [Function.update_self, show m + (n2 + 1) = m + 1 + n2 by omega]
      · by_cases j1 : j = d1
        · subst j1; simp only [Function.update_of_ne h12, Function.update_self, show m + (n1 + 1) = m + 1 + n1 by omega]
        · by_cases js : j = src
          · subst js; simp only [Function.update_of_ne hs2, Function.update_of_ne hs1, Function.update_self]
          · simp only [S1, Function.update_of_ne j2, Function.update_of_ne j1, Function.update_of_ne js]
    dsimp only at hrest
    rw [hup] at hrest
    exact (hstep.trans hrest).mono (by omega)

private lemma dAddTruncDuplU_runsTo {k : ℕ} (lp nxt : DSt k) (src save val slack : DiagK)
    (hs : diagΓ src = Unit) (hsv : diagΓ save = Unit) (hv : diagΓ val = Unit) (hsl : diagΓ slack = Unit)
    (h1 : src ≠ save) (h2 : src ≠ val) (h3 : src ≠ slack)
    (h4 : save ≠ val) (h5 : save ≠ slack) (h6 : val ≠ slack)
    (hprog : zakDiagProg k lp = dAddTruncDuplU src save val slack hs hsv hv hsl lp nxt) :
    ∀ (m ns nv nsl : ℕ) (v : DiagVar) (S : ∀ j : DiagK, List (diagΓ j)),
      S src = dRep src hs m →
      S save = dRep save hsv ns →
      S val = dRep val hv nv →
      S slack = dRep slack hsl nsl →
      RunsTo (zakDiagFinTM2 k) ⟨some lp, v, S⟩
        ⟨some nxt, { v with tick := none },
         (Function.update
           (Function.update (Function.update (Function.update S src []) save (dRep save hsv (m + ns)))
             val (dRep val hv (min m nsl + nv)))
           slack (dRep slack hsl (nsl - min m nsl)) : ∀ j : DiagK, List (diagΓ j))⟩
        (m + 1) := by
  intro m; induction m with
  | zero =>
    intro ns nv nsl v S hS hSv hV hSl
    refine RunsTo.step ?_
    rw [dStep_eq, hprog]; dsimp only [dAddTruncDuplU]
    have hnil : S src = [] := hS.trans (dRep_zero src hs)
    simp only [TM2.stepAux, hnil, List.head?_nil, List.tail_nil, cast_opt_none_unit hs,
      decide_true, cond_true]
    apply congrArg some; congr 1; funext j
    simp only [Nat.zero_min, Nat.sub_zero, Nat.zero_add]
    by_cases jsl : j = slack
    · subst jsl; simp only [Function.update_self]; rw [Function.update_of_ne h3.symm]; exact hSl
    · rw [Function.update_of_ne jsl]
      by_cases jv : j = val
      · subst jv; simp only [Function.update_self]; rw [Function.update_of_ne h2.symm]; exact hV
      · rw [Function.update_of_ne jv]
        by_cases jsv : j = save
        · subst jsv; simp only [Function.update_self]; rw [Function.update_of_ne h1.symm]; exact hSv
        · rw [Function.update_of_ne jsv]
  | succ m ih =>
    intro ns nv nsl v S hS hSv hV hSl
    have hcons : S src = (hs.symm ▸ ()) :: dRep src hs m := hS.trans (dRep_succ src hs m)
    cases nsl with
    | zero =>
      let S1 : ∀ j : DiagK, List (diagΓ j) :=
        Function.update (Function.update S src (dRep src hs m)) save (dRep save hsv (ns + 1))
      have hstep : RunsTo (zakDiagFinTM2 k) ⟨some lp, v, S⟩ ⟨some lp, { v with tick := none }, S1⟩ 1 := by
        refine RunsTo.step ?_
        rw [dStep_eq, hprog]; dsimp only [dAddTruncDuplU]
        have hsnil : S slack = [] := hSl.trans (dRep_zero slack hsl)
        simp only [TM2.stepAux, hcons, List.head?_cons, List.tail_cons, cast_opt_some_unit hs _,
          reduceCtorEq, decide_false, cond_false, Function.update_of_ne h1.symm,
          Function.update_of_ne h3.symm, Function.update_of_ne h5.symm, hSv, hsnil,
          ← dRep_succ save hsv ns, List.head?_nil, List.tail_nil, cast_opt_none_unit hsl,
          decide_true, cond_true, S1]
        exact congrArg some (by
          congr 1; funext j; by_cases hj : j = slack
          · subst hj; simp [h3.symm, h5.symm, hsnil]
          · simp [hj])
      have hrest := ih (ns + 1) nv 0 { v with tick := none } S1
        (by simp [S1, h1]) (by simp [S1]) (by simp [S1, h2.symm, h4.symm, hV])
        (by simp [S1, h3.symm, h5.symm, hSl])
      have hup : Function.update (Function.update (Function.update (Function.update S1 src [])
            save (dRep save hsv (m + (ns + 1)))) val (dRep val hv (min m 0 + nv)))
            slack (dRep slack hsl (0 - min m 0)) =
          Function.update (Function.update (Function.update (Function.update S src [])
            save (dRep save hsv (m + 1 + ns))) val (dRep val hv (min (m + 1) 0 + nv)))
            slack (dRep slack hsl (0 - min (m + 1) 0)) := by
        funext j
        simp only [Nat.min_zero, Nat.sub_zero, Nat.zero_add]
        by_cases jsl : j = slack
        · subst jsl; simp only [Function.update_self]
        · simp only [Function.update_of_ne jsl]
          by_cases jv : j = val
          · subst jv; simp only [Function.update_self]
          · simp only [Function.update_of_ne jv]
            by_cases jsv : j = save
            · subst jsv; simp only [Function.update_self, show m + (ns + 1) = m + 1 + ns by omega]
            · simp only [Function.update_of_ne jsv]
              by_cases js : j = src
              · subst js; simp only [Function.update_self]
              · simp only [S1, Function.update_of_ne js, Function.update_of_ne jsv]
      dsimp only at hrest
      rw [hup] at hrest
      exact (hstep.trans hrest).mono (by omega)
    | succ nsl' =>
      let S1 : ∀ j : DiagK, List (diagΓ j) := Function.update
        (Function.update (Function.update (Function.update S src (dRep src hs m))
          save (dRep save hsv (ns + 1))) slack (dRep slack hsl nsl'))
        val (dRep val hv (nv + 1))
      have hstep : RunsTo (zakDiagFinTM2 k) ⟨some lp, v, S⟩ ⟨some lp, { v with tick := some () }, S1⟩ 1 := by
        refine RunsTo.step ?_
        rw [dStep_eq, hprog]; dsimp only [dAddTruncDuplU]
        have hslc : S slack = (hsl.symm ▸ ()) :: dRep slack hsl nsl' := hSl.trans (dRep_succ slack hsl nsl')
        simp only [TM2.stepAux, hcons, List.head?_cons, List.tail_cons, cast_opt_some_unit hs _,
          cast_opt_some_unit hsl _, reduceCtorEq, decide_false, cond_false,
          Function.update_of_ne h1.symm, Function.update_of_ne h3.symm,
          Function.update_of_ne h5.symm, Function.update_of_ne h6,
          Function.update_of_ne h4.symm, Function.update_of_ne h2.symm,
          hSv, hslc, hV, ← dRep_succ save hsv ns, ← dRep_succ val hv nv, S1]
        rfl
      have hrest := ih (ns + 1) (nv + 1) nsl' { v with tick := some () } S1
        (by simp [S1, h1, h2, h3]) (by simp [S1, h4, h5])
        (by simp [S1]) (by simp [S1, h6.symm])
      have hup : Function.update (Function.update (Function.update (Function.update S1 src [])
            save (dRep save hsv (m + (ns + 1)))) val (dRep val hv (min m nsl' + (nv + 1))))
            slack (dRep slack hsl (nsl' - min m nsl')) =
          Function.update (Function.update (Function.update (Function.update S src [])
            save (dRep save hsv (m + 1 + ns))) val (dRep val hv (min (m + 1) (nsl' + 1) + nv)))
            slack (dRep slack hsl (nsl' + 1 - min (m + 1) (nsl' + 1))) := by
        funext j
        by_cases jsl : j = slack
        · subst jsl; simp only [Function.update_self, show nsl' - min m nsl' = nsl' + 1 - min (m + 1) (nsl' + 1) by omega]
        by_cases jv : j = val
        · subst jv; simp [h6, show min m nsl' + (nv + 1) = min (m + 1) (nsl' + 1) + nv by omega]
        by_cases jsv : j = save
        · subst jsv; simp [h4, h5, show m + (ns + 1) = m + 1 + ns by omega]
        by_cases js : j = src
        · subst js; simp [h1, h2, h3]
        simp [S1, jsl, jv, jsv, js]
      dsimp only at hrest
      rw [hup] at hrest
      exact (hstep.trans hrest).mono (by omega)

private lemma dClearAny_runsTo {k : ℕ} (lp nxt : DSt k) (st : DiagK)
    (hprog : zakDiagProg k lp = dClearAny st lp nxt) :
    ∀ (l : List (diagΓ st)) (v : DiagVar) (S : ∀ j : DiagK, List (diagΓ j)),
      S st = l →
      RunsTo (zakDiagFinTM2 k) ⟨some lp, v, S⟩
        ⟨some nxt, { v with bit := none },
          (Function.update S st [] : ∀ j : DiagK, List (diagΓ j))⟩ (l.length + 1) := by
  intro l; induction l with
  | nil =>
    intro v S hS
    refine RunsTo.step ?_
    rw [dStep_eq, hprog]; dsimp only [dClearAny]
    simp only [TM2.stepAux, hS, List.head?_nil, List.tail_nil, upd_eq_self_of_nil S hS]
    rfl
  | cons a tl ih =>
    intro v S hS
    have hstep : RunsTo (zakDiagFinTM2 k) ⟨some lp, v, S⟩
        ⟨some lp, { v with bit := some false },
          (Function.update S st tl : ∀ j : DiagK, List (diagΓ j))⟩ 1 := by
      refine RunsTo.step ?_
      rw [dStep_eq, hprog]; dsimp only [dClearAny]
      simp only [TM2.stepAux, hS, List.head?_cons, List.tail_cons, Option.isNone_some]
      rfl
    have hrest := ih { v with bit := some false } (Function.update S st tl) (by simp)
    have hup : Function.update (Function.update S st tl) st [] = Function.update S st [] := by
      funext j; by_cases hj : j = st <;> simp [hj]
    dsimp only at hrest
    rw [hup] at hrest
    exact (hstep.trans hrest).mono (by simp; omega)

private def sumStackLens (S : ∀ j : DiagK, List (diagΓ j)) : ℕ :=
  (S .sIn).length + (S .s0).length + (S .s1).length + (S .sW).length +
  (S .sWTmp).length + (S .sProg).length + (S .sProgTmp).length +
  (S .rN).length + (S .rLog).length + (S .rI).length + (S .rLo).length +
  (S .rM).length + (S .rC).length + (S .rB).length + (S .rT).length +
  (S .rQ).length + (S .rIdx).length + (S .rClock).length +
  (S .rA).length + (S .rA2).length + (S .rA3).length + (S .rA4).length + (S .rA5).length

private lemma dCleanup_outputs {k : ℕ} (out : Bool) (v : DiagVar) (S : ∀ j : DiagK, List (diagΓ j))
    (hout : S .sOut = []) :
    RunsTo (zakDiagFinTM2 k) ⟨some (.cleanup out 0), v, S⟩
      (haltList (zakDiagFinTM2 k) [out])
      (sumStackLens S + 24) := by
  let stList : List DiagK :=
    [.sIn, .s0, .s1, .sW, .sWTmp, .sProg, .sProgTmp,
     .rN, .rLog, .rI, .rLo, .rM, .rC, .rB, .rT,
     .rQ, .rIdx, .rClock, .rA, .rA2, .rA3, .rA4, .rA5]
  have hstepSt : ∀ (idx : ℕ) (h : idx < 23) (st : DiagK),
      stList[idx]? = some st →
      dClearStage k out ⟨idx, h⟩ =
        dClearAny st (.cleanup out ⟨idx, h⟩)
          (if h' : idx + 1 < 23 then .cleanup out ⟨idx + 1, h'⟩ else .haltOut out) := by
    intro idx h st hst
    have hi : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨
      idx = 7 ∨ idx = 8 ∨ idx = 9 ∨ idx = 10 ∨ idx = 11 ∨ idx = 12 ∨ idx = 13 ∨
      idx = 14 ∨ idx = 15 ∨ idx = 16 ∨ idx = 17 ∨ idx = 18 ∨ idx = 19 ∨
      idx = 20 ∨ idx = 21 ∨ idx = 22 := by omega
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      (simp [stList] at hst; subst hst; rfl)
  have hsum_mono : ∀ (L : List DiagK) (T : ∀ j : DiagK, List (diagΓ j)) (x : DiagK),
      (L.map (fun j => ((Function.update T x []) j).length + 1)).sum ≤
      (L.map (fun j => (T j).length + 1)).sum := by
    intro L T x; induction L with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha : ((Function.update T x []) a).length + 1 ≤ (T a).length + 1 := by
        by_cases hax : a = x
        · subst hax; simp
        · simp [hax]
      omega
  have hnotOut : ∀ st, st ∈ stList → st ≠ .sOut := by
    intro st h; simp only [stList, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hdown : ∀ (rem st : ℕ), 23 - st = rem → st ≤ 23 →
      ∀ (w : DiagVar) (T : ∀ j : DiagK, List (diagΓ j)),
      (∀ i (_ : i < st), ∀ x, stList[i]? = some x → T x = []) →
      T .sOut = [] →
      RunsTo (zakDiagFinTM2 k)
        ⟨some (if h' : st < 23 then .cleanup out ⟨st, h'⟩ else .haltOut out), w, T⟩
        (haltList (zakDiagFinTM2 k) [out])
        (((stList.drop st).map (fun j => (T j).length + 1)).sum + 1) := by
    intro rem; induction rem with
    | zero =>
      intro st hrem _ w T hclr hso
      have hst : st = 23 := by omega
      subst hst
      refine RunsTo.step ?_
      simp only [lt_self_iff_false, ↓reduceDIte]
      rw [dStep_eq]
      have hall : T = fun _ => [] := by
        funext j
        cases j with
        | sOut => exact hso
        | sIn => exact hclr 0 (by decide) .sIn rfl | s0 => exact hclr 1 (by decide) .s0 rfl
        | s1 => exact hclr 2 (by decide) .s1 rfl | sW => exact hclr 3 (by decide) .sW rfl
        | sWTmp => exact hclr 4 (by decide) .sWTmp rfl | sProg => exact hclr 5 (by decide) .sProg rfl
        | sProgTmp => exact hclr 6 (by decide) .sProgTmp rfl | rN => exact hclr 7 (by decide) .rN rfl
        | rLog => exact hclr 8 (by decide) .rLog rfl | rI => exact hclr 9 (by decide) .rI rfl
        | rLo => exact hclr 10 (by decide) .rLo rfl | rM => exact hclr 11 (by decide) .rM rfl
        | rC => exact hclr 12 (by decide) .rC rfl | rB => exact hclr 13 (by decide) .rB rfl
        | rT => exact hclr 14 (by decide) .rT rfl | rQ => exact hclr 15 (by decide) .rQ rfl
        | rIdx => exact hclr 16 (by decide) .rIdx rfl | rClock => exact hclr 17 (by decide) .rClock rfl
        | rA => exact hclr 18 (by decide) .rA rfl | rA2 => exact hclr 19 (by decide) .rA2 rfl
        | rA3 => exact hclr 20 (by decide) .rA3 rfl | rA4 => exact hclr 21 (by decide) .rA4 rfl
        | rA5 => exact hclr 22 (by decide) .rA5 rfl
      rw [hall]
      dsimp only [zakDiagFinTM2, TM2.step, zakDiagProg, TM2.stepAux, haltList]
      apply congrArg some; congr 1; funext j; by_cases hj : j = .sOut
      · subst hj; simp [cast_eq]
      · simp [hj]
    | succ rem ih =>
      intro st hrem hle w T hclr hso
      have hlt : st < 23 := by omega
      have hlen : st < stList.length := by simpa [stList] using hlt
      let x := stList[st]
      have hx : stList[st]? = some x := List.getElem?_eq_getElem hlen
      have hx_ne : x ≠ .sOut := hnotOut x (List.getElem_mem hlen)
      have h1 := dClearAny_runsTo (.cleanup out ⟨st, hlt⟩)
        (if h' : st + 1 < 23 then .cleanup out ⟨st + 1, h'⟩ else .haltOut out) x
        (by dsimp only [zakDiagProg]; exact hstepSt st hlt x hx) (T x) w T rfl
      have hclr' : ∀ i (_ : i < st + 1), ∀ y, stList[i]? = some y → Function.update T x [] y = [] := by
        intro i hi y hy
        by_cases heq : i = st
        · subst heq; rw [hx] at hy; injection hy with hy'; subst hy'; simp
        · by_cases hxy : y = x
          · subst hxy; simp
          · rw [Function.update_of_ne hxy]; exact hclr i (by omega) y hy
      have h2 := ih (st + 1) (by omega) (by omega) { w with bit := none }
        (Function.update T x []) hclr' (by rw [Function.update_of_ne hx_ne.symm]; exact hso)
      have hsm := hsum_mono (stList.drop (st + 1)) T x
      have hdrop : stList.drop st = x :: stList.drop (st + 1) := List.drop_eq_getElem_cons hlen
      simp only [hlt, ↓reduceDIte]
      refine (h1.trans h2).mono ?_
      rw [hdrop, List.map_cons, List.sum_cons]
      omega
  have hr := hdown 23 0 rfl (by decide) v S (fun _ hi => absurd hi (Nat.not_lt_zero _)) hout
  refine hr.mono ?_
  simp [stList, sumStackLens]; omega

/-- Projection from `zakDiagFinTM2`'s 24 stacks to `univFinTM2`'s 8 stacks. -/
private def projU (S : ∀ j : DiagK, List (diagΓ j)) : ∀ j : UnivK, List (univΓ j) :=
  fun j => (dGammaEq j).symm ▸ S j.toDiagK

private def simExitLabel (k : ℕ) (site : SimSite) (b : Bool) : DSt k :=
  match site, b with
  | .interior, b => .cleanup b 0
  | .endpoint, true => .cleanup false 0
  | .endpoint, false => .epClrS0

private lemma liftUnivD_stepAux {k : ℕ} (site : SimSite) :
    ∀ (stmt : TM2.Stmt univΓ UnivLabel UnivVar) (dv : DiagVar) (S : ∀ j : DiagK, List (diagΓ j))
      (lbl : UnivLabel) (uv' : UnivVar) (Su' : ∀ j : UnivK, List (univΓ j)),
      TM2.stepAux stmt dv.uv (projU S) = (⟨some lbl, uv', Su'⟩ : TM2.Cfg univΓ UnivLabel UnivVar) →
      ∃ (S' : ∀ j : DiagK, List (diagΓ j)),
        TM2.stepAux (liftUnivD site stmt) dv S =
          (⟨some (.univ site lbl), { dv with uv := uv' }, S'⟩ : TM2.Cfg diagΓ (DSt k) DiagVar) ∧
        projU S' = Su' ∧
        (∀ j : DiagK, (∀ uj : UnivK, uj.toDiagK ≠ j) → S' j = S j) := by
  intro stmt; induction stmt with
  | push uj f q ih =>
    intro dv S lbl uv' Su' h
    simp only [TM2.stepAux] at h
    let S1 := Function.update S uj.toDiagK ((dGammaEq uj ▸ f dv.uv) :: S uj.toDiagK)
    have hp : projU S1 = Function.update (projU S) uj (f dv.uv :: projU S uj) := by
      funext u; cases uj <;> cases u <;> simp [projU, S1, UnivK.toDiagK]
    rw [← hp] at h
    obtain ⟨S', h1, h2, h3⟩ := ih dv S1 lbl uv' Su' h
    exact ⟨S', h1, h2, fun j hj => by rw [h3 j hj]; exact Function.update_of_ne (hj uj).symm _ _⟩
  | peek uj f q ih =>
    intro dv S lbl uv' Su' h
    simp only [TM2.stepAux] at h
    have hhd : ((dGammaEq uj).symm ▸ (S uj.toDiagK).head? : Option (univΓ uj)) = (projU S uj).head? := by
      cases uj <;> rfl
    obtain ⟨S', h1, h2, h3⟩ := ih { dv with uv := f dv.uv ((projU S uj).head?) } S lbl uv' Su' h
    refine ⟨S', ?_, h2, h3⟩
    dsimp only [liftUnivD, TM2.stepAux]
    rw [hhd]; exact h1
  | pop uj f q ih =>
    intro dv S lbl uv' Su' h
    simp only [TM2.stepAux] at h
    let S1 := Function.update S uj.toDiagK (S uj.toDiagK).tail
    have hp : projU S1 = Function.update (projU S) uj (projU S uj).tail := by
      funext u; cases uj <;> cases u <;> simp [projU, S1, UnivK.toDiagK]
    have hhd : ((dGammaEq uj).symm ▸ (S uj.toDiagK).head? : Option (univΓ uj)) = (projU S uj).head? := by
      cases uj <;> rfl
    rw [← hp] at h
    obtain ⟨S', h1, h2, h3⟩ := ih { dv with uv := f dv.uv ((projU S uj).head?) } S1 lbl uv' Su' h
    refine ⟨S', ?_, h2, fun j hj => by rw [h3 j hj]; exact Function.update_of_ne (hj uj).symm _ _⟩
    dsimp only [liftUnivD, TM2.stepAux]
    rw [hhd]; exact h1
  | load f q ih =>
    intro dv S lbl uv' Su' h
    exact ih { dv with uv := f dv.uv } S lbl uv' Su' h
  | branch p q1 q2 ih1 ih2 =>
    intro dv S lbl uv' Su' h
    simp only [TM2.stepAux] at h
    by_cases hp : p dv.uv = true
    · simp only [hp, cond_true] at h
      obtain ⟨S', h1, h2, h3⟩ := ih1 dv S lbl uv' Su' h
      exact ⟨S', by simp only [liftUnivD, TM2.stepAux, hp, cond_true]; exact h1, h2, h3⟩
    · have hf : p dv.uv = false := Bool.eq_false_iff.mpr hp
      simp only [hf, cond_false] at h
      obtain ⟨S', h1, h2, h3⟩ := ih2 dv S lbl uv' Su' h
      exact ⟨S', by simp only [liftUnivD, TM2.stepAux, hf, cond_false]; exact h1, h2, h3⟩
  | goto f =>
    intro dv S lbl uv' Su' h
    dsimp only [TM2.stepAux] at h
    cases h
    exact ⟨S, rfl, rfl, fun _ _ => rfl⟩
  | halt =>
    intro _ _ _ _ _ h
    simp [TM2.stepAux] at h

/-- **Exact Embedded Universal Simulator Theorem (`[PROVED]`):**
Reuses `univFinTM2_sim_exact` directly as a black box, preserving every non-simulator stack,
preserving `sProgTmp.reverse ++ sProg = p`, and bounding all simulator output stack lengths. -/
private theorem diagUniv_runsTo (k : ℕ) (site : SimSite) (p : List ProgSym) (x w : List Bool) (t : ℕ)
    (dv : DiagVar) (S : ∀ j : DiagK, List (diagΓ j))
    (h0 : S .s0 = x) (h1 : S .s1 = w) (hp : S .sProg = p) (hpt : S .sProgTmp = [])
    (hq : S .rQ = []) (hi : S .rIdx = []) (hclk : S .rClock = List.replicate t ())
    (hout : S .sOut = []) :
    ∃ (dv' : DiagVar) (S' : ∀ j : DiagK, List (diagΓ j)) (b : Bool),
      b = (progToV2 p).acceptsIn x w t ∧
      RunsTo (zakDiagFinTM2 k)
        ⟨some (.univ site .buildIdx), { dv with uv := univInitVar }, S⟩
        ⟨some (simExitLabel k site b), dv', S'⟩
        ((11 * p.length + 14) * (t + 1) + 2) ∧
      (S' .sProgTmp).reverse ++ S' .sProg = p ∧
      (S' .s0).length ≤ x.length + t ∧
      (S' .s1).length ≤ w.length + t ∧
      (S' .rQ).length ≤ p.length ∧
      (S' .rIdx).length ≤ 9 * p.length + 8 ∧
      (S' .rClock).length ≤ t ∧
      S' .sOut = [] ∧
      (∀ j : DiagK, (∀ uj : UnivK, uj.toDiagK ≠ j) → S' j = S j) := by
  have hq_step_branchAll : ∀ (op0 op1 : StackOp) (uv : UnivVar) (Su : ∀ j : UnivK, List (univΓ j)),
      uv.sym = some (.stepOp op0 op1) →
      TM2.stepAux branchAllStepOps uv Su =
        ⟨some .readQ, uv,
         Function.update (Function.update Su .s0 (op0.apply (Su .s0)))
           .s1 (op1.apply (Su .s1))⟩ := by
    intro op0 op1 uv Su hsym
    cases uv with
    | mk t0 t1 s tk =>
      dsimp only at hsym; subst hsym
      rw [stepAux_branchAllStepOps]
      cases op0 <;> cases op1 <;>
        (simp only [dispatchStepOps, V2Stack.stackOpStmt, TM2.stepAux, StackOp.apply]
         try (congr 1; funext j; cases j <;> simp [Function.update])
         try (simp only [Function.update_of_ne (by decide : UnivK.s1 ≠ UnivK.s0)]))
  have hstep_branchAll : ∀ (op0 op1 : StackOp) (dv1 : DiagVar) (S1 : ∀ j : DiagK, List (diagΓ j)),
      dv1.uv.sym = some (.stepOp op0 op1) →
      ∃ S2, TM2.stepAux (liftUnivD site branchAllStepOps) dv1 S1 =
              (⟨some (.univ site .readQ), dv1, S2⟩ : TM2.Cfg diagΓ (DSt k) DiagVar) ∧
            S2 .s0 = op0.apply (S1 .s0) ∧ S2 .s1 = op1.apply (S1 .s1) ∧
            (∀ j : DiagK, j ≠ .s0 → j ≠ .s1 → S2 j = S1 j) := by
    intro op0 op1 dv1 S1 hsym
    obtain ⟨S2, h1, h2, h3⟩ := liftUnivD_stepAux site branchAllStepOps dv1 S1 .readQ dv1.uv _
      (hq_step_branchAll op0 op1 dv1.uv (projU S1) hsym)
    refine ⟨S2, h1, ?_, ?_, ?_⟩
    · have := congrFun h2 .s0; simpa [projU, UnivK.toDiagK, dGammaEq] using this
    · have := congrFun h2 .s1; simpa [projU, UnivK.toDiagK, dGammaEq] using this
    · intro j h0j h1j
      by_cases hj : ∀ uj : UnivK, uj.toDiagK ≠ j
      · exact h3 j hj
      · push Not at hj; obtain ⟨uj, rfl⟩ := hj
        have := congrFun h2 uj
        cases uj with
        | s0 => exact absurd rfl h0j
        | s1 => exact absurd rfl h1j
        | _ => simpa [projU, UnivK.toDiagK, dGammaEq] using this
  have hnone_iter : ∀ d, (flip bind univFinTM2.step)^[d] none = none := by
    intro d; induction d with
    | zero => rfl
    | succ d ihd => rw [Function.iterate_succ_apply]; exact ihd
  have hhalt_out : ∀ (n' : ℕ) (b : Bool) (uv' : UnivVar) (Su' : ∀ j : UnivK, List (univΓ j))
      (c' : TM2.Cfg univΓ UnivLabel UnivVar),
      Su' .sOut = [] →
      RunsTo univFinTM2 ⟨some (.haltOut b), uv', Su'⟩ c' n' →
      c'.l = none →
      c'.stk .sOut = [b] ∧ 1 ≤ n' := by
    intro n' b uv' Su' c' ho' hr' hl'
    obtain ⟨m, hle, hev⟩ := hr'
    cases m with
    | zero =>
      have hc : c' = ⟨some (.haltOut b), uv', Su'⟩ := (Option.some.inj hev).symm
      subst hc; cases hl'
    | succ m' =>
      rw [Function.iterate_succ_apply] at hev
      have hstH : univFinTM2.step ⟨some (.haltOut b), uv', Su'⟩ =
          some ⟨none, uv', Function.update Su' .sOut [b]⟩ := by
        change some (TM2.stepAux (univProg (.haltOut b)) uv' Su') = _
        dsimp only [univProg, TM2.stepAux]
        rw [ho']
        apply congrArg some; congr 1
      change (flip bind univFinTM2.step)^[m'] (flip bind univFinTM2.step (some _)) = some c' at hev
      rw [show flip bind univFinTM2.step (some ⟨some (.haltOut b), uv', Su'⟩) =
          some ⟨none, uv', Function.update Su' .sOut [b]⟩ from hstH] at hev
      cases m' with
      | zero =>
        have hc : c' = ⟨none, uv', Function.update Su' .sOut [b]⟩ := (Option.some.inj hev).symm
        subst hc; exact ⟨by simp, by omega⟩
      | succ m'' =>
        rw [Function.iterate_succ_apply] at hev
        change (flip bind univFinTM2.step)^[m''] none = some c' at hev
        rw [hnone_iter] at hev; cases hev
  have hlift : ∀ (n : ℕ) (ul : UnivLabel) (dv1 : DiagVar) (S1 : ∀ j : DiagK, List (diagΓ j))
      (c' : TM2.Cfg univΓ UnivLabel UnivVar),
      (S1 .sProgTmp).reverse ++ S1 .sProg = p →
      (S1 .s0).length + (S1 .rClock).length ≤ x.length + t →
      (S1 .s1).length + (S1 .rClock).length ≤ w.length + t →
      (S1 .rQ).length ≤ p.length →
      (ul = .readQ → (S1 .rQ).length ≤ (S1 .sProgTmp).length) →
      (ul = .skipCheck ∨ ul = .skipOne ∨ ul = .readAction → S1 .rQ = []) →
      (ul = .readAction ∨ ul = .readQ ∨ ul = .rewindProg → S1 .rIdx = []) →
      (ul = .buildIdx → (S1 .rIdx).length + 9 * (S1 .rQ).length ≤ 9 * p.length) →
      (S1 .rIdx).length ≤ 9 * p.length + 8 →
      (S1 .rClock).length ≤ t →
      S1 .sOut = [] →
      RunsTo univFinTM2 ⟨some ul, dv1.uv, projU S1⟩ c' n →
      c'.l = none →
      ∃ (b : Bool) (dv' : DiagVar) (S' : ∀ j : DiagK, List (diagΓ j)),
        c'.stk .sOut = [b] ∧
        RunsTo (zakDiagFinTM2 k) ⟨some (.univ site ul), dv1, S1⟩
          ⟨some (simExitLabel k site b), dv', S'⟩ n ∧
        (S' .sProgTmp).reverse ++ S' .sProg = p ∧
        (S' .s0).length ≤ x.length + t ∧
        (S' .s1).length ≤ w.length + t ∧
        (S' .rQ).length ≤ p.length ∧
        (S' .rIdx).length ≤ 9 * p.length + 8 ∧
        (S' .rClock).length ≤ t ∧
        S' .sOut = [] ∧
        (∀ j : DiagK, (∀ uj : UnivK, uj.toDiagK ≠ j) → S' j = S1 j) := by
    intro n; induction n with
    | zero =>
      intro ul dv1 S1 c' _ _ _ _ _ _ _ _ _ _ _ hr hl
      obtain ⟨m, hle, hev⟩ := hr
      have hm0 : m = 0 := by omega
      subst hm0
      have hc : c' = ⟨some ul, dv1.uv, projU S1⟩ := (Option.some.inj hev).symm
      subst hc; cases hl
    | succ n ih =>
      intro ul dv1 S1 c' hprogInv hs0 hs1 hqB hqRQ hqZ hiZ hiB hiB2 hclkB hso hr hl
      have hstep : ∃ c1, univFinTM2.step ⟨some ul, dv1.uv, projU S1⟩ = some c1 ∧
          RunsTo univFinTM2 c1 c' n := by
        obtain ⟨m, hle, hev⟩ := hr
        cases m with
        | zero =>
          have hc : c' = ⟨some ul, dv1.uv, projU S1⟩ := (Option.some.inj hev).symm
          subst hc; cases hl
        | succ m' =>
          rw [Function.iterate_succ_apply] at hev
          cases hs : univFinTM2.step ⟨some ul, dv1.uv, projU S1⟩ with
          | none =>
            have hstep_none : flip bind univFinTM2.step (some ⟨some ul, dv1.uv, projU S1⟩) = none := hs
            rw [hstep_none, hnone_iter] at hev; cases hev
          | some c1 =>
            refine ⟨c1, rfl, ⟨m', by omega, ?_⟩⟩
            have hstep_some : flip bind univFinTM2.step (some ⟨some ul, dv1.uv, projU S1⟩) = some c1 := hs
            rw [hstep_some] at hev; exact hev
      obtain ⟨c1, hst, hr1⟩ := hstep
      have hst_aux : TM2.stepAux (univProg ul) dv1.uv (projU S1) = c1 :=
        Option.some.inj hst
      have hprogLen : (S1 .sProgTmp).length + (S1 .sProg).length = p.length := by
        have := congrArg List.length hprogInv; simp at this; exact this
      cases ul with
      | haltOut b =>
        obtain ⟨hcout, _⟩ := hhalt_out (n + 1) b dv1.uv (projU S1) c'
          (by simp [projU, UnivK.toDiagK, hso]) hr hl
        have hstepD : RunsTo (zakDiagFinTM2 k) ⟨some (.univ site (.haltOut b)), dv1, S1⟩
            ⟨some (simExitLabel k site b), dv1, S1⟩ 1 :=
          RunsTo.step (by cases site <;> cases b <;> rfl)
        refine ⟨b, dv1, S1, hcout, ?_, hprogInv,
          by omega, by omega, hqB, hiB2, hclkB, hso, fun _ _ => rfl⟩
        cases site <;> cases b <;> exact hstepD.mono (Nat.succ_pos n)
      | buildIdx =>
        have hbi := hiB rfl
        cases hqL : S1 .rQ with
        | nil =>
          have hq0 : projU S1 .sQ = [] := by simp [projU, UnivK.toDiagK, hqL]
          have haux : ∀ (s0' s1' : List Bool),
              let nadd := 3 * (optCode s0'.head?).val + (optCode s1'.head?).val
              projU S1 .s0 = s0' → projU S1 .s1 = s1' →
              TM2.stepAux (univProg .buildIdx) dv1.uv (projU S1) =
                ⟨some .skipCheck, { dv1.uv with tick := none, top0 := s0'.head?, top1 := s1'.head? },
                 Function.update (projU S1) .sIdx (List.replicate nadd () ++ projU S1 .sIdx)⟩ := by
            intro s0' s1' nadd h0' h1'
            cases s0' with
            | nil => cases s1' with
              | nil =>
                simp [univProg, TM2.stepAux, hq0, h0', h1', optCode, stepAux_pushUnitsStmt, nadd]
                convert rfl; funext j; cases j <;> simp [hq0]
              | cons a _ =>
                cases a <;>
                  (simp [univProg, TM2.stepAux, hq0, h0', h1', optCode, stepAux_pushUnitsStmt, nadd]
                   convert rfl; funext j; cases j <;> simp [hq0])
            | cons a _ => cases a <;> cases s1' with
              | nil =>
                simp [univProg, TM2.stepAux, hq0, h0', h1', optCode, stepAux_pushUnitsStmt, nadd]
                convert rfl; funext j; cases j <;> simp [hq0]
              | cons b _ =>
                cases b <;>
                  (simp [univProg, TM2.stepAux, hq0, h0', h1', optCode, stepAux_pushUnitsStmt, nadd]
                   convert rfl; funext j; cases j <;> simp [hq0])
          rw [haux (projU S1 .s0) (projU S1 .s1) rfl rfl] at hst_aux
          subst hst_aux
          obtain ⟨S2, hstepD, hproj2, hother⟩ := liftUnivD_stepAux site (univProg .buildIdx) dv1 S1 _ _ _
            (haux (projU S1 .s0) (projU S1 .s1) rfl rfl)
          have hstD : RunsTo (zakDiagFinTM2 k) ⟨some (.univ site .buildIdx), dv1, S1⟩
              ⟨some (.univ site .skipCheck), _, S2⟩ 1 :=
            RunsTo.step (congrArg some hstepD)
          have hidx_2 : (S2 .rIdx).length ≤ 9 * p.length + 8 := by
            have := congrFun hproj2 .sIdx
            simp only [projU, UnivK.toDiagK, Function.update_self] at this
            have hl := congrArg List.length this
            simp only [List.length_append, List.length_replicate, hqL, List.length_nil] at hl hbi
            have := (optCode (projU S1 .s0).head?).isLt
            have := (optCode (projU S1 .s1).head?).isLt
            omega
          have hs0_2 : S2 .s0 = S1 .s0 := by have := congrFun hproj2 .s0; simpa [projU, UnivK.toDiagK, dGammaEq] using this
          have hs1_2 : S2 .s1 = S1 .s1 := by have := congrFun hproj2 .s1; simpa [projU, UnivK.toDiagK, dGammaEq] using this
          have hp_2 : S2 .sProg = S1 .sProg := by have := congrFun hproj2 .sProg; simpa [projU, UnivK.toDiagK, dGammaEq] using this
          have hpt_2 : S2 .sProgTmp = S1 .sProgTmp := by have := congrFun hproj2 .sProgTmp; simpa [projU, UnivK.toDiagK, dGammaEq] using this
          have hq_2 : S2 .rQ = S1 .rQ := by have := congrFun hproj2 .sQ; simpa [projU, UnivK.toDiagK, dGammaEq] using this
          have hclk_2 : S2 .rClock = S1 .rClock := by have := congrFun hproj2 .sClock; simpa [projU, UnivK.toDiagK, dGammaEq] using this
          have hout_2 : S2 .sOut = S1 .sOut := by have := congrFun hproj2 .sOut; simpa [projU, UnivK.toDiagK, dGammaEq] using this
          have hproj_eq : Function.update (projU S1) .sIdx
              (List.replicate (3 * (optCode (projU S1 .s0).head?).val + (optCode (projU S1 .s1).head?).val) () ++
                projU S1 .sIdx) = projU S2 := hproj2.symm
          rw [hproj_eq] at hr1
          obtain ⟨b, dv', S', hb, hrest, hpi, hs0', hs1', hq', hi', hck', ho', hoth'⟩ :=
            ih .skipCheck
              { dv1 with uv := { dv1.uv with tick := none, top0 := (projU S1 .s0).head?, top1 := (projU S1 .s1).head? } }
              S2 c' (by rw [hpt_2, hp_2]; exact hprogInv)
              (by rw [hs0_2, hclk_2]; exact hs0) (by rw [hs1_2, hclk_2]; exact hs1)
              (by rw [hq_2]; exact hqB) (by intro h; cases h)
              (by intro _; rw [hq_2]; exact hqL)
              (by rintro (h|h|h) <;> cases h) (by intro h; cases h)
              hidx_2 (by rw [hclk_2]; exact hclkB) (by rw [hout_2]; exact hso) hr1 hl
          exact ⟨b, dv', S', hb, (hstD.trans hrest).mono (by omega), hpi, hs0', hs1', hq', hi', hck', ho',
            fun j hj => (hoth' j hj).trans (hother j hj)⟩
        | cons u qtl =>
          have hqc : projU S1 .sQ = () :: qtl := by cases u; simp [projU, UnivK.toDiagK, hqL]
          have hbd : TM2.stepAux (univProg .buildIdx) dv1.uv (projU S1) =
              ⟨some .buildIdx, { dv1.uv with tick := some () },
               Function.update (Function.update (projU S1) .sQ qtl) .sIdx
                 (List.replicate 9 () ++ projU S1 .sIdx)⟩ := by
            simp [univProg, TM2.stepAux, hqc, stepAux_pushUnitsStmt]
          rw [hbd] at hst_aux; subst hst_aux
          obtain ⟨S2, hstepD, hproj2, hother⟩ := liftUnivD_stepAux site (univProg .buildIdx) dv1 S1 _ _ _ hbd
          have hstD : RunsTo (zakDiagFinTM2 k) ⟨some (.univ site .buildIdx), dv1, S1⟩
              ⟨some (.univ site .buildIdx), _, S2⟩ 1 :=
            RunsTo.step (congrArg some hstepD)
          have hq_2 : (S2 .rQ).length = qtl.length := by
            have := congrFun hproj2 .sQ; simpa [projU, UnivK.toDiagK, dGammaEq] using congrArg List.length this
          have hidx_2 : (S2 .rIdx).length = 9 + (S1 .rIdx).length := by
            have := congrFun hproj2 .sIdx
            have hl := congrArg List.length this
            simp [projU, UnivK.toDiagK] at hl; omega
          have hs0_2 : S2 .s0 = S1 .s0 := by have := congrFun hproj2 .s0; simpa [projU, UnivK.toDiagK, dGammaEq] using this
          have hs1_2 : S2 .s1 = S1 .s1 := by have := congrFun hproj2 .s1; simpa [projU, UnivK.toDiagK, dGammaEq] using this
          have hp_2 : S2 .sProg = S1 .sProg := by have := congrFun hproj2 .sProg; simpa [projU, UnivK.toDiagK, dGammaEq] using this
          have hpt_2 : S2 .sProgTmp = S1 .sProgTmp := by have := congrFun hproj2 .sProgTmp; simpa [projU, UnivK.toDiagK, dGammaEq] using this
          have hclk_2 : S2 .rClock = S1 .rClock := by have := congrFun hproj2 .sClock; simpa [projU, UnivK.toDiagK, dGammaEq] using this
          have hout_2 : S2 .sOut = S1 .sOut := by have := congrFun hproj2 .sOut; simpa [projU, UnivK.toDiagK, dGammaEq] using this
          simp only [hqL, List.length_cons] at hbi hqB
          have hproj_eq : Function.update (Function.update (projU S1) .sQ qtl) .sIdx
              (List.replicate 9 () ++ projU S1 .sIdx) = projU S2 := hproj2.symm
          rw [hproj_eq] at hr1
          obtain ⟨b, dv', S', hb, hrest, hpi, hs0', hs1', hq', hi', hck', ho', hoth'⟩ :=
            ih .buildIdx { dv1 with uv := { dv1.uv with tick := some () } } S2 c'
              (by rw [hpt_2, hp_2]; exact hprogInv)
              (by rw [hs0_2, hclk_2]; exact hs0) (by rw [hs1_2, hclk_2]; exact hs1)
              (by omega) (by intro h; cases h)
              (by rintro (h|h|h) <;> cases h) (by rintro (h|h|h) <;> cases h)
              (by intro _; omega)
              (by omega) (by rw [hclk_2]; exact hclkB) (by rw [hout_2]; exact hso) hr1 hl
          exact ⟨b, dv', S', hb, (hstD.trans hrest).mono (by omega), hpi, hs0', hs1', hq', hi', hck', ho',
            fun j hj => (hoth' j hj).trans (hother j hj)⟩
      | skipCheck =>
        cases hiL : projU S1 .sIdx with
        | nil =>
          have hst1 : TM2.stepAux (univProg .skipCheck) dv1.uv (projU S1) =
              ⟨some .readAction, { dv1.uv with tick := none }, projU S1⟩ := by
            have hupd : Function.update (projU S1) .sIdx [] = projU S1 := by
              funext j; by_cases hj : j = .sIdx
              · subst hj; simp [hiL]
              · simp [hj]
            simp [univProg, TM2.stepAux, hiL, hupd]
          rw [hst1] at hst_aux; subst hst_aux
          obtain ⟨S2, hstepD, hproj2, hother⟩ :=
            liftUnivD_stepAux site (univProg .skipCheck) dv1 S1 .readAction { dv1.uv with tick := none } (projU S1) hst1
          have hstD : RunsTo (zakDiagFinTM2 k) ⟨some (.univ site .skipCheck), dv1, S1⟩
              ⟨some (.univ site .readAction), { dv1 with uv := { dv1.uv with tick := none } }, S2⟩ 1 :=
            RunsTo.step (congrArg some hstepD)
          have hS2 : S2 = S1 := by
            funext j; by_cases hj : ∀ uj : UnivK, uj.toDiagK ≠ j
            · exact hother j hj
            · push Not at hj; obtain ⟨uj, rfl⟩ := hj
              have := congrFun hproj2 uj; cases uj <;> simpa [projU, UnivK.toDiagK, dGammaEq] using this
          subst hS2
          have hi1 : S2 .rIdx = [] := by simpa [projU, UnivK.toDiagK, dGammaEq] using hiL
          obtain ⟨b, dv', S', hb, hrest, hpi, hs0', hs1', hq', hi', hck', ho', hoth'⟩ :=
            ih .readAction { dv1 with uv := { dv1.uv with tick := none } } S2 c' hprogInv
              hs0 hs1 hqB (by intro h; cases h) (by intro _; exact hqZ (Or.inl rfl))
              (by intro _; exact hi1) (by intro h; cases h) hiB2 hclkB hso hr1 hl
          exact ⟨b, dv', S', hb, (hstD.trans hrest).mono (by omega), hpi, hs0', hs1', hq', hi', hck', ho', hoth'⟩
        | cons u tl =>
          cases u
          have hst1 : TM2.stepAux (univProg .skipCheck) dv1.uv (projU S1) =
              ⟨some .skipOne, { dv1.uv with tick := some () }, Function.update (projU S1) .sIdx tl⟩ := by
            simp [univProg, TM2.stepAux, hiL]
          rw [hst1] at hst_aux; subst hst_aux
          obtain ⟨S2, hstepD, hproj2, hother⟩ :=
            liftUnivD_stepAux site (univProg .skipCheck) dv1 S1 .skipOne { dv1.uv with tick := some () }
              (Function.update (projU S1) .sIdx tl) hst1
          have hstD : RunsTo (zakDiagFinTM2 k) ⟨some (.univ site .skipCheck), dv1, S1⟩
              ⟨some (.univ site .skipOne), { dv1 with uv := { dv1.uv with tick := some () } }, S2⟩ 1 :=
            RunsTo.step (congrArg some hstepD)
          have hsame : ∀ uj : UnivK, uj ≠ .sIdx → projU S2 uj = projU S1 uj := by
            intro uj huj; rw [hproj2]; exact Function.update_of_ne huj _ _
          have hs0_2 : S2 .s0 = S1 .s0 := by have := hsame .s0 (by decide); simpa [projU, UnivK.toDiagK, dGammaEq] using this
          have hs1_2 : S2 .s1 = S1 .s1 := by have := hsame .s1 (by decide); simpa [projU, UnivK.toDiagK, dGammaEq] using this
          have hp_2 : S2 .sProg = S1 .sProg := by have := hsame .sProg (by decide); simpa [projU, UnivK.toDiagK, dGammaEq] using this
          have hpt_2 : S2 .sProgTmp = S1 .sProgTmp := by have := hsame .sProgTmp (by decide); simpa [projU, UnivK.toDiagK, dGammaEq] using this
          have hq_2 : S2 .rQ = S1 .rQ := by have := hsame .sQ (by decide); simpa [projU, UnivK.toDiagK, dGammaEq] using this
          have hclk_2 : S2 .rClock = S1 .rClock := by have := hsame .sClock (by decide); simpa [projU, UnivK.toDiagK, dGammaEq] using this
          have hout_2 : S2 .sOut = S1 .sOut := by have := hsame .sOut (by decide); simpa [projU, UnivK.toDiagK, dGammaEq] using this
          have hidx_2 : (S2 .rIdx).length ≤ (S1 .rIdx).length := by
            have h2 := congrFun hproj2 .sIdx
            have hl := congrArg List.length h2
            have hl0 : (S1 .rIdx).length = tl.length + 1 := by
              simpa [projU, UnivK.toDiagK, dGammaEq] using congrArg List.length hiL
            simp [projU, UnivK.toDiagK] at hl; omega
          have hproj_eq : Function.update (projU S1) .sIdx tl = projU S2 := hproj2.symm
          rw [hproj_eq] at hr1
          obtain ⟨b, dv', S', hb, hrest, hpi, hs0', hs1', hq', hi', hck', ho', hoth'⟩ :=
            ih .skipOne { dv1 with uv := { dv1.uv with tick := some () } } S2 c'
              (by rw [hpt_2, hp_2]; exact hprogInv)
              (by rw [hs0_2, hclk_2]; exact hs0) (by rw [hs1_2, hclk_2]; exact hs1)
              (by rw [hq_2]; exact hqB) (by intro h; cases h)
              (by intro _; rw [hq_2]; exact hqZ (Or.inl rfl))
              (by rintro (h|h|h) <;> cases h) (by intro h; cases h)
              (by omega) (by rw [hclk_2]; exact hclkB) (by rw [hout_2]; exact hso) hr1 hl
          exact ⟨b, dv', S', hb, (hstD.trans hrest).mono (by omega), hpi, hs0', hs1', hq', hi', hck', ho',
            fun j hj => (hoth' j hj).trans (hother j hj)⟩
      | skipOne =>
        cases hpL : projU S1 .sProg with
        | nil =>
          have hst1 : TM2.stepAux (univProg .skipOne) dv1.uv (projU S1) =
              ⟨some (.haltOut false), { dv1.uv with sym := none }, projU S1⟩ := by
            have hupd : Function.update (projU S1) .sProg [] = projU S1 := by
              funext j; by_cases hj : j = .sProg
              · subst hj; simp [hpL]
              · simp [hj]
            simp [univProg, TM2.stepAux, hpL, hupd]
          rw [hst1] at hst_aux; subst hst_aux
          obtain ⟨S2, hstepD, hproj2, hother⟩ :=
            liftUnivD_stepAux site (univProg .skipOne) dv1 S1 (.haltOut false) { dv1.uv with sym := none } (projU S1) hst1
          have hstD : RunsTo (zakDiagFinTM2 k) ⟨some (.univ site .skipOne), dv1, S1⟩
              ⟨some (.univ site (.haltOut false)), { dv1 with uv := { dv1.uv with sym := none } }, S2⟩ 1 :=
            RunsTo.step (congrArg some hstepD)
          have hS2 : S2 = S1 := by
            funext j; by_cases hj : ∀ uj : UnivK, uj.toDiagK ≠ j
            · exact hother j hj
            · push Not at hj; obtain ⟨uj, rfl⟩ := hj
              have := congrFun hproj2 uj; cases uj <;> simpa [projU, UnivK.toDiagK, dGammaEq] using this
          subst hS2
          obtain ⟨b, dv', S', hb, hrest, hpi, hs0', hs1', hq', hi', hck', ho', hoth'⟩ :=
            ih (.haltOut false) { dv1 with uv := { dv1.uv with sym := none } } S2 c' hprogInv
              hs0 hs1 hqB (by intro h; cases h) (by rintro (h|h|h) <;> cases h) (by rintro (h|h|h) <;> cases h)
              (by intro h; cases h) hiB2 hclkB hso hr1 hl
          exact ⟨b, dv', S', hb, (hstD.trans hrest).mono (by omega), hpi, hs0', hs1', hq', hi', hck', ho', hoth'⟩
        | cons s tl =>
          let lbl2 : UnivLabel := if s = .sep then .skipCheck else .skipOne
          have hst1 : TM2.stepAux (univProg .skipOne) dv1.uv (projU S1) =
              ⟨some lbl2, { dv1.uv with sym := some s },
               Function.update (Function.update (projU S1) .sProg tl) .sProgTmp (s :: projU S1 .sProgTmp)⟩ := by
            cases s <;> simp [univProg, TM2.stepAux, hpL, lbl2]
          rw [hst1] at hst_aux; subst hst_aux
          obtain ⟨S2, hstepD, hproj2, hother⟩ := liftUnivD_stepAux site (univProg .skipOne) dv1 S1 _ _ _ hst1
          have hstD : RunsTo (zakDiagFinTM2 k) ⟨some (.univ site .skipOne), dv1, S1⟩
              ⟨some (.univ site lbl2), _, S2⟩ 1 :=
            RunsTo.step (congrArg some hstepD)
          have hp_2 : S2 .sProg = tl := by have := congrFun hproj2 .sProg; simpa [projU, UnivK.toDiagK, dGammaEq] using this
          have hpt_2 : S2 .sProgTmp = s :: S1 .sProgTmp := by have := congrFun hproj2 .sProgTmp; simpa [projU, UnivK.toDiagK, dGammaEq] using this
          have hp_1 : S1 .sProg = s :: tl := by simpa [projU, UnivK.toDiagK, dGammaEq] using hpL
          have hpi2 : (S2 .sProgTmp).reverse ++ S2 .sProg = p := by rw [hpt_2, hp_2, ← hprogInv, hp_1]; simp
          have hs0_2 : S2 .s0 = S1 .s0 := by have := congrFun hproj2 .s0; simpa [projU, UnivK.toDiagK, dGammaEq] using this
          have hs1_2 : S2 .s1 = S1 .s1 := by have := congrFun hproj2 .s1; simpa [projU, UnivK.toDiagK, dGammaEq] using this
          have hq_2 : S2 .rQ = S1 .rQ := by have := congrFun hproj2 .sQ; simpa [projU, UnivK.toDiagK, dGammaEq] using this
          have hi_2 : S2 .rIdx = S1 .rIdx := by have := congrFun hproj2 .sIdx; simpa [projU, UnivK.toDiagK, dGammaEq] using this
          have hclk_2 : S2 .rClock = S1 .rClock := by have := congrFun hproj2 .sClock; simpa [projU, UnivK.toDiagK, dGammaEq] using this
          have hout_2 : S2 .sOut = S1 .sOut := by have := congrFun hproj2 .sOut; simpa [projU, UnivK.toDiagK, dGammaEq] using this
          rw [← hproj2] at hr1
          obtain ⟨b, dv', S', hb, hrest, hpi, hs0', hs1', hq', hi', hck', ho', hoth'⟩ :=
            ih lbl2 { dv1 with uv := { dv1.uv with sym := some s } } S2 c' hpi2
              (by rw [hs0_2, hclk_2]; exact hs0) (by rw [hs1_2, hclk_2]; exact hs1)
              (by rw [hq_2]; exact hqB)
              (by intro h; exfalso; dsimp [lbl2] at h; split at h <;> cases h)
              (by intro _; rw [hq_2]; exact hqZ (Or.inr (Or.inl rfl)))
              (by rintro (h|h|h) <;> (exfalso; dsimp [lbl2] at h; split at h <;> cases h))
              (by intro h; exfalso; dsimp [lbl2] at h; split at h <;> cases h)
              (by rw [hi_2]; exact hiB2) (by rw [hclk_2]; exact hclkB) (by rw [hout_2]; exact hso) hr1 hl
          exact ⟨b, dv', S', hb, (hstD.trans hrest).mono (by omega), hpi, hs0', hs1', hq', hi', hck', ho',
            fun j hj => (hoth' j hj).trans (hother j hj)⟩
      | readAction =>
        cases hpL : S1 .sProg with
        | nil =>
          have hpu : projU S1 .sProg = [] := by simp [projU, UnivK.toDiagK, hpL]
          have hst1 : c1 = ⟨some (.haltOut false), { dv1.uv with sym := none }, projU S1⟩ := by
            rw [← hst_aux]
            have hupd : Function.update (projU S1) .sProg [] = projU S1 := by
              funext j; by_cases hj : j = .sProg
              · subst hj; simp [hpu]
              · simp [hj]
            simp [univProg, TM2.stepAux, hpu, hupd]
            rfl
          subst hst1
          have hstD : RunsTo (zakDiagFinTM2 k) ⟨some (.univ site .readAction), dv1, S1⟩
              ⟨some (.univ site (.haltOut false)), { dv1 with uv := { dv1.uv with sym := none } }, S1⟩ 1 :=
            RunsTo.step (by
              have hupd : Function.update S1 .sProg [] = S1 := upd_eq_self_of_nil S1 hpL
              change some (TM2.stepAux (dReadAction k site) dv1 S1) = _
              simp [dReadAction, TM2.stepAux, hpL, hupd]; rfl)
          obtain ⟨b, dv', S', hb, hrest, hpi, hs0', hs1', hq', hi', hck', ho', hoth'⟩ :=
            ih (.haltOut false) { dv1 with uv := { dv1.uv with sym := none } } S1 c' hprogInv
              hs0 hs1 hqB (by intro h; cases h) (by rintro (h|h|h) <;> cases h) (by rintro (h|h|h) <;> cases h)
              (by intro h; cases h) hiB2 hclkB hso hr1 hl
          exact ⟨b, dv', S', hb, (hstD.trans hrest).mono (by omega), hpi, hs0', hs1', hq', hi', hck', ho', hoth'⟩
        | cons s tl =>
          have hpu : projU S1 .sProg = s :: tl := by simp [projU, UnivK.toDiagK, hpL]
          let S1p : ∀ j : DiagK, List (diagΓ j) :=
            Function.update (Function.update S1 .sProg tl) .sProgTmp (s :: S1 .sProgTmp)
          have hpi_p : (S1p .sProgTmp).reverse ++ S1p .sProg = p := by
            simp [S1p, ← hprogInv, hpL]
          have hoth_p : ∀ j : DiagK, (∀ uj : UnivK, uj.toDiagK ≠ j) → S1p j = S1 j := by
            intro j hj; have h1 : j ≠ DiagK.sProgTmp := Ne.symm (hj .sProgTmp); have h2 : j ≠ DiagK.sProg := Ne.symm (hj .sProg); simp [S1p, h1, h2]
          have hS1p_out : (Function.update (projU S1) .sProg tl) .sOut = [] := by
            simp [projU, UnivK.toDiagK, hso]
          have hmk_halt : ∀ (s' : ProgSym) (b : Bool),
              s' = s →
              TM2.stepAux (univProg .readAction) dv1.uv (projU S1) =
                ⟨some (.haltOut b), { dv1.uv with sym := some s' }, Function.update (projU S1) .sProg tl⟩ →
              RunsTo (zakDiagFinTM2 k) ⟨some (.univ site .readAction), dv1, S1⟩
                ⟨some (.univ site (.haltOut b)), { dv1 with uv := { dv1.uv with sym := some s' } }, S1p⟩ 1 →
              ∃ (b' : Bool) (dv' : DiagVar) (S' : ∀ j : DiagK, List (diagΓ j)),
                c'.stk .sOut = [b'] ∧
                RunsTo (zakDiagFinTM2 k) ⟨some (.univ site .readAction), dv1, S1⟩
                  ⟨some (simExitLabel k site b'), dv', S'⟩ (n + 1) ∧
                (S' .sProgTmp).reverse ++ S' .sProg = p ∧
                (S' .s0).length ≤ x.length + t ∧
                (S' .s1).length ≤ w.length + t ∧
                (S' .rQ).length ≤ p.length ∧
                (S' .rIdx).length ≤ 9 * p.length + 8 ∧
                (S' .rClock).length ≤ t ∧
                S' .sOut = [] ∧
                (∀ j : DiagK, (∀ uj : UnivK, uj.toDiagK ≠ j) → S' j = S1 j) := by
            intro s' b _ hu hd1
            rw [hu] at hst_aux; subst hst_aux
            obtain ⟨hcout, hn1⟩ := hhalt_out n b { dv1.uv with sym := some s' }
              (Function.update (projU S1) .sProg tl) c' hS1p_out hr1 hl
            have hd2 : RunsTo (zakDiagFinTM2 k)
                ⟨some (.univ site (.haltOut b)), { dv1 with uv := { dv1.uv with sym := some s' } }, S1p⟩
                ⟨some (simExitLabel k site b),
                  { dv1 with uv := { dv1.uv with sym := some s' } }, S1p⟩ 1 :=
              RunsTo.step (by cases site <;> cases b <;> rfl)
            refine ⟨b, { dv1 with uv := { dv1.uv with sym := some s' } }, S1p, hcout, ?_, hpi_p,
              by simp [S1p]; omega, by simp [S1p]; omega, by simp [S1p]; exact hqB,
              by simp [S1p]; exact hiB2, by simp [S1p]; exact hclkB, by simp [S1p]; exact hso, hoth_p⟩
            cases site <;> cases b <;> exact (hd1.trans hd2).mono (by omega)
          cases s with
          | haltAcc =>
            refine hmk_halt .haltAcc true rfl (by simp [univProg, TM2.stepAux, hpu]) (RunsTo.step ?_)
            change some (TM2.stepAux (dReadAction k site) dv1 S1) = _
            simp [dReadAction, TM2.stepAux, hpL, S1p]; rfl
          | haltRej =>
            refine hmk_halt .haltRej false rfl (by simp [univProg, TM2.stepAux, hpu]) (RunsTo.step ?_)
            change some (TM2.stepAux (dReadAction k site) dv1 S1) = _
            simp [dReadAction, TM2.stepAux, hpL, S1p]; rfl
          | sep =>
            refine hmk_halt .sep false rfl (by simp [univProg, TM2.stepAux, hpu]) (RunsTo.step ?_)
            change some (TM2.stepAux (dReadAction k site) dv1 S1) = _
            simp [dReadAction, TM2.stepAux, hpL, S1p]; rfl
          | unit =>
            refine hmk_halt .unit false rfl (by simp [univProg, TM2.stepAux, hpu]) (RunsTo.step ?_)
            change some (TM2.stepAux (dReadAction k site) dv1 S1) = _
            simp [dReadAction, TM2.stepAux, hpL, S1p]; rfl
          | stepOp op0 op1 =>
            cases hckL : S1 .rClock with
            | nil =>
              have hcku : projU S1 .sClock = [] := by simp [projU, UnivK.toDiagK, hckL]
              have hst1 : c1 = ⟨some (.haltOut false), { dv1.uv with sym := some (.stepOp op0 op1), tick := none },
                  Function.update (Function.update (projU S1) .sProg tl) .sProgTmp (ProgSym.stepOp op0 op1 :: projU S1 .sProgTmp)⟩ := by
                rw [← hst_aux]
                have hupd : Function.update (Function.update (Function.update (projU S1) .sProg tl)
                    .sProgTmp (ProgSym.stepOp op0 op1 :: projU S1 .sProgTmp)) .sClock [] =
                    Function.update (Function.update (projU S1) .sProg tl)
                    .sProgTmp (ProgSym.stepOp op0 op1 :: projU S1 .sProgTmp) := by
                  funext j; by_cases hj : j = .sClock
                  · subst hj; simp [hcku]
                  · simp [hj]
                simp [univProg, TM2.stepAux, hpu, hcku, hupd]; rfl
              subst hst1
              have hstD : RunsTo (zakDiagFinTM2 k) ⟨some (.univ site .readAction), dv1, S1⟩
                  ⟨some (.univ site (.haltOut false)), { dv1 with uv := { dv1.uv with sym := some (.stepOp op0 op1), tick := none } }, S1p⟩ 1 :=
                RunsTo.step (by
                  have hupd : Function.update S1p .rClock [] = S1p :=
                    upd_eq_self_of_nil S1p (by simp [S1p, hckL])
                  change some (TM2.stepAux (dReadAction k site) dv1 S1) = _
                  simp [dReadAction, TM2.stepAux, hpL, hckL, S1p, hupd]; rfl)
              have hprojp : projU S1p = Function.update (Function.update (projU S1) .sProg tl) .sProgTmp (ProgSym.stepOp op0 op1 :: projU S1 .sProgTmp) := by
                funext u; cases u <;> simp [projU, S1p, UnivK.toDiagK]
              have hr1' : RunsTo univFinTM2 ⟨some (.haltOut false), { dv1.uv with sym := some (.stepOp op0 op1), tick := none }, projU S1p⟩ c' n := by
                obtain ⟨m, hle, hev⟩ := hr1
                refine ⟨m, hle, ?_⟩
                convert hev using 2
                exact congrArg some (congrArg (TM2.Cfg.mk _ _) hprojp)
              obtain ⟨b, dv', S', hb, hrest, hpi, hs0', hs1', hq', hi', hck', ho', hoth'⟩ :=
                ih (.haltOut false) { dv1 with uv := { dv1.uv with sym := some (.stepOp op0 op1), tick := none } } S1p c' hpi_p
                  (by simp [S1p]; omega) (by simp [S1p]; omega) (by simp [S1p]; exact hqB)
                  (by intro h; cases h) (by rintro (h|h|h) <;> cases h) (by rintro (h|h|h) <;> cases h)
                  (by intro h; cases h) (by simp [S1p]; exact hiB2)
                  (by simp [S1p]; exact hclkB) (by simp [S1p]; exact hso) hr1' hl
              exact ⟨b, dv', S', hb, (hstD.trans hrest).mono (by omega), hpi, hs0', hs1', hq', hi', hck', ho',
                fun j hj => (hoth' j hj).trans (hoth_p j hj)⟩
            | cons tk cktl =>
              have hcku : projU S1 .sClock = () :: cktl := by cases tk; simp [projU, UnivK.toDiagK, hckL]
              let S1c : ∀ j : DiagK, List (diagΓ j) := Function.update S1p .rClock cktl
              let dv_m : DiagVar := { dv1 with uv := { dv1.uv with sym := some (.stepOp op0 op1), tick := some () } }
              obtain ⟨S2, hstepB, hS2_0, hS2_1, hS2_oth⟩ := hstep_branchAll op0 op1 dv_m S1c rfl
              have hproj_m : projU S1c = Function.update (Function.update (Function.update (projU S1) .sProg tl)
                  .sProgTmp (ProgSym.stepOp op0 op1 :: projU S1 .sProgTmp)) .sClock cktl := by
                funext u; cases u <;> simp [projU, S1c, S1p, UnivK.toDiagK]
              have hst1 : c1 = ⟨some .readQ, dv_m.uv,
                  Function.update (Function.update (projU S1c) .s0 (op0.apply (projU S1c .s0)))
                    .s1 (op1.apply (projU S1c .s1))⟩ := by
                rw [← hst_aux]; simp [univProg, TM2.stepAux, hpu, hcku]
                rw [← hproj_m]; exact hq_step_branchAll op0 op1 dv_m.uv (projU S1c) rfl
              subst hst1
              have hproj2 : projU S2 = Function.update (Function.update (projU S1c) .s0 (op0.apply (projU S1c .s0)))
                  .s1 (op1.apply (projU S1c .s1)) := by
                funext u; cases u <;> simp [projU, UnivK.toDiagK, hS2_0, hS2_1, hS2_oth]
              have hstD : RunsTo (zakDiagFinTM2 k) ⟨some (.univ site .readAction), dv1, S1⟩
                  ⟨some (.univ site .readQ), dv_m, S2⟩ 1 :=
                RunsTo.step (by
                  change some (TM2.stepAux (dReadAction k site) dv1 S1) = _
                  have hckP : S1p .rClock = tk :: cktl := by simp [S1p, hckL]
                  simp only [dReadAction, TM2.stepAux, hpL, List.head?_cons, List.tail_cons,
                    reduceCtorEq, decide_false, cond_false, Option.getD_some,
                    Function.update_of_ne (by decide : DiagK.sProgTmp ≠ DiagK.sProg),
                    Function.update_of_ne (by decide : DiagK.rClock ≠ DiagK.sProgTmp),
                    Function.update_of_ne (by decide : DiagK.rClock ≠ DiagK.sProg), hckL]
                  exact congrArg some hstepB)
              have hop_len : ∀ (op : StackOp) (l : List Bool), (op.apply l).length ≤ l.length + 1 := by
                intro op l; cases op with | push _ => simp [StackOp.apply] | pop => cases l <;> (simp [StackOp.apply]; try omega) | keep => simp [StackOp.apply]
              have hclk_len : (S1 .rClock).length = cktl.length + 1 := by rw [hckL]; simp
              have hS2_p : S2 .sProg = tl := by rw [hS2_oth .sProg (by decide) (by decide)]; simp [S1c, S1p]
              have hS2_pt : S2 .sProgTmp = .stepOp op0 op1 :: S1 .sProgTmp := by rw [hS2_oth .sProgTmp (by decide) (by decide)]; simp [S1c, S1p]
              have hS2_q : S2 .rQ = [] := by rw [hS2_oth .rQ (by decide) (by decide)]; simp [S1c, S1p]; exact hqZ (Or.inr (Or.inr rfl))
              have hS2_idx : S2 .rIdx = [] := by rw [hS2_oth .rIdx (by decide) (by decide)]; simp [S1c, S1p]; exact hiZ (Or.inl rfl)
              have hS2_clk : S2 .rClock = cktl := by rw [hS2_oth .rClock (by decide) (by decide)]; simp [S1c]
              have hS2_out : S2 .sOut = [] := by rw [hS2_oth .sOut (by decide) (by decide)]; simp [S1c, S1p, hso]
              have hS2_s0 : (S2 .s0).length + (S2 .rClock).length ≤ x.length + t := by
                have h0a := hop_len op0 (S1 .s0)
                have : S2 .s0 = op0.apply (S1 .s0) := by rw [hS2_0]; simp [S1c, S1p]
                rw [this, hS2_clk]; omega
              have hS2_s1 : (S2 .s1).length + (S2 .rClock).length ≤ w.length + t := by
                have h1a := hop_len op1 (S1 .s1)
                have : S2 .s1 = op1.apply (S1 .s1) := by rw [hS2_1]; simp [S1c, S1p]
                rw [this, hS2_clk]; omega
              have hS2_oth' : ∀ j : DiagK, (∀ uj : UnivK, uj.toDiagK ≠ j) → S2 j = S1 j := by
                intro j hj
                rw [hS2_oth j (hj .s0).symm (hj .s1).symm]
                exact (Function.update_of_ne (hj .sClock).symm _ _).trans (hoth_p j hj)
              have hr1' : RunsTo univFinTM2 ⟨some .readQ, dv_m.uv, projU S2⟩ c' n := by
                obtain ⟨m, hle, hev⟩ := hr1
                refine ⟨m, hle, ?_⟩
                convert hev using 2
                exact congrArg some (congrArg (TM2.Cfg.mk _ _) hproj2)
              obtain ⟨b, dv', S', hb, hrest, hpi, hs0', hs1', hq', hi', hck', ho', hoth'⟩ :=
                ih .readQ dv_m S2 c' (by rw [hS2_pt, hS2_p]; simp [← hprogInv, hpL])
                  hS2_s0 hS2_s1 (by rw [hS2_q]; simp) (by intro _; rw [hS2_q]; simp)
                  (by rintro (h|h|h) <;> cases h) (by intro _; exact hS2_idx)
                  (by intro h; cases h) (by rw [hS2_idx]; simp)
                  (by rw [hS2_clk]; omega) hS2_out hr1' hl
              exact ⟨b, dv', S', hb, (hstD.trans hrest).mono (by omega), hpi, hs0', hs1', hq', hi', hck', ho',
                fun j hj => (hoth' j hj).trans (hS2_oth' j hj)⟩
      | readQ =>
        have hq_le : (S1 .rQ).length ≤ (S1 .sProgTmp).length := hqRQ rfl
        have hidx_nil : S1 .rIdx = [] := hiZ (Or.inr (Or.inl rfl))
        cases hpL : S1 .sProg with
        | nil =>
          have hpu : projU S1 .sProg = [] := by simp [projU, UnivK.toDiagK, hpL]
          have hst1 : c1 = ⟨some (.haltOut false), { dv1.uv with sym := none }, projU S1⟩ := by
            rw [← hst_aux]
            have hupd : Function.update (projU S1) .sProg [] = projU S1 := by
              funext j; by_cases hj : j = .sProg
              · subst hj; simp [hpu]
              · simp [hj]
            simp [univProg, TM2.stepAux, hpu, hupd]; rfl
          subst hst1
          have hstD : RunsTo (zakDiagFinTM2 k) ⟨some (.univ site .readQ), dv1, S1⟩
              ⟨some (.univ site (.haltOut false)), { dv1 with uv := { dv1.uv with sym := none } }, S1⟩ 1 :=
            RunsTo.step (by
              have hupd : Function.update S1 .sProg [] = S1 := upd_eq_self_of_nil S1 hpL
              change some (TM2.stepAux (dReadQ k site) dv1 S1) = _
              simp [dReadQ, TM2.stepAux, hpL, hupd]; rfl)
          obtain ⟨b, dv', S', hb, hrest, hpi, hs0', hs1', hq', hi', hck', ho', hoth'⟩ :=
            ih (.haltOut false) { dv1 with uv := { dv1.uv with sym := none } } S1 c' hprogInv
              hs0 hs1 hqB (by intro h; cases h) (by rintro (h|h|h) <;> cases h) (by rintro (h|h|h) <;> cases h)
              (by intro h; cases h) hiB2 hclkB hso hr1 hl
          exact ⟨b, dv', S', hb, (hstD.trans hrest).mono (by omega), hpi, hs0', hs1', hq', hi', hck', ho', hoth'⟩
        | cons s tl =>
          have hpu : projU S1 .sProg = s :: tl := by simp [projU, UnivK.toDiagK, hpL]
          let S1p : ∀ j : DiagK, List (diagΓ j) :=
            Function.update (Function.update S1 .sProg tl) .sProgTmp (s :: S1 .sProgTmp)
          have hpi_p : (S1p .sProgTmp).reverse ++ S1p .sProg = p := by simp [S1p, ← hprogInv, hpL]
          have hoth_p : ∀ j : DiagK, (∀ uj : UnivK, uj.toDiagK ≠ j) → S1p j = S1 j := by
            intro j hj; have h1 : j ≠ DiagK.sProgTmp := Ne.symm (hj .sProgTmp); have h2 : j ≠ DiagK.sProg := Ne.symm (hj .sProg); simp [S1p, h1, h2]
          have hS1p_out : (Function.update (projU S1) .sProg tl) .sOut = [] := by
            simp [projU, UnivK.toDiagK, hso]
          have hmk_haltQ : ∀ (s' : ProgSym),
              TM2.stepAux (univProg .readQ) dv1.uv (projU S1) =
                ⟨some (.haltOut false), { dv1.uv with sym := some s' }, Function.update (projU S1) .sProg tl⟩ →
              RunsTo (zakDiagFinTM2 k) ⟨some (.univ site .readQ), dv1, S1⟩
                ⟨some (.univ site (.haltOut false)), { dv1 with uv := { dv1.uv with sym := some s' } }, S1p⟩ 1 →
              ∃ (b' : Bool) (dv' : DiagVar) (S' : ∀ j : DiagK, List (diagΓ j)),
                c'.stk .sOut = [b'] ∧
                RunsTo (zakDiagFinTM2 k) ⟨some (.univ site .readQ), dv1, S1⟩
                  ⟨some (simExitLabel k site b'), dv', S'⟩ (n + 1) ∧
                (S' .sProgTmp).reverse ++ S' .sProg = p ∧
                (S' .s0).length ≤ x.length + t ∧
                (S' .s1).length ≤ w.length + t ∧
                (S' .rQ).length ≤ p.length ∧
                (S' .rIdx).length ≤ 9 * p.length + 8 ∧
                (S' .rClock).length ≤ t ∧
                S' .sOut = [] ∧
                (∀ j : DiagK, (∀ uj : UnivK, uj.toDiagK ≠ j) → S' j = S1 j) := by
            intro s' hu hd1
            rw [hu] at hst_aux; subst hst_aux
            obtain ⟨hcout, hn1⟩ := hhalt_out n false { dv1.uv with sym := some s' }
              (Function.update (projU S1) .sProg tl) c' hS1p_out hr1 hl
            have hd2 : RunsTo (zakDiagFinTM2 k)
                ⟨some (.univ site (.haltOut false)), { dv1 with uv := { dv1.uv with sym := some s' } }, S1p⟩
                ⟨some (simExitLabel k site false),
                  { dv1 with uv := { dv1.uv with sym := some s' } }, S1p⟩ 1 :=
              RunsTo.step (by cases site <;> rfl)
            refine ⟨false, { dv1 with uv := { dv1.uv with sym := some s' } }, S1p, hcout, ?_, hpi_p,
              by simp [S1p]; omega, by simp [S1p]; omega, by simp [S1p]; exact hqB,
              by simp [S1p]; exact hiB2, by simp [S1p]; exact hclkB, by simp [S1p]; exact hso, hoth_p⟩
            cases site <;> exact (hd1.trans hd2).mono (by omega)
          cases s with
          | unit =>
            let S2 : ∀ j : DiagK, List (diagΓ j) := Function.update S1p .rQ (() :: S1p .rQ)
            have hst1 : c1 = ⟨some .readQ, { dv1.uv with sym := some .unit }, projU S2⟩ := by
              rw [← hst_aux]; simp [univProg, TM2.stepAux, hpu]
              congr 1; funext u; cases u <;> simp [projU, S2, S1p, UnivK.toDiagK]
            subst hst1
            have hstD : RunsTo (zakDiagFinTM2 k) ⟨some (.univ site .readQ), dv1, S1⟩
                ⟨some (.univ site .readQ), { dv1 with uv := { dv1.uv with sym := some .unit } }, S2⟩ 1 :=
              RunsTo.step (by
                change some (TM2.stepAux (dReadQ k site) dv1 S1) = _
                simp [dReadQ, TM2.stepAux, hpL, S2, S1p]; rfl)
            have hS2_pt : (S2 .sProgTmp).length = (S1 .sProgTmp).length + 1 := by simp [S2, S1p]
            have hS2_p : (S2 .sProg).length = tl.length := by simp [S2, S1p]
            have hS2_q : (S2 .rQ).length = (S1 .rQ).length + 1 := by simp [S2, S1p]
            have hS2_pi : (S2 .sProgTmp).reverse ++ S2 .sProg = p := by simp [S2, hpi_p]
            have hS2_plen : (S2 .sProgTmp).length + (S2 .sProg).length = p.length := by
              have := congrArg List.length hS2_pi; simp at this; exact this
            obtain ⟨b, dv', S', hb, hrest, hpi, hs0', hs1', hq', hi', hck', ho', hoth'⟩ :=
              ih .readQ { dv1 with uv := { dv1.uv with sym := some .unit } } S2 c' hS2_pi
                (by simp [S2, S1p]; exact hs0) (by simp [S2, S1p]; exact hs1)
                (by omega) (by intro _; omega)
                (by rintro (h|h|h) <;> cases h) (by intro _; simp [S2, S1p]; exact hidx_nil)
                (by intro h; cases h) (by simp [S2, S1p]; exact hiB2)
                (by simp [S2, S1p]; exact hclkB) (by simp [S2, S1p]; exact hso) hr1 hl
            exact ⟨b, dv', S', hb, (hstD.trans hrest).mono (by omega), hpi, hs0', hs1', hq', hi', hck', ho',
              fun j hj => (hoth' j hj).trans ((Function.update_of_ne (hj .sQ).symm _ _).trans (hoth_p j hj))⟩
          | sep =>
            have hst1 : c1 = ⟨some .rewindProg, { dv1.uv with sym := some .sep }, projU S1p⟩ := by
              rw [← hst_aux]; simp [univProg, TM2.stepAux, hpu]
              congr 1; funext u; cases u <;> simp [projU, S1p, UnivK.toDiagK]
            subst hst1
            have hstD : RunsTo (zakDiagFinTM2 k) ⟨some (.univ site .readQ), dv1, S1⟩
                ⟨some (.univ site .rewindProg), { dv1 with uv := { dv1.uv with sym := some .sep } }, S1p⟩ 1 :=
              RunsTo.step (by
                change some (TM2.stepAux (dReadQ k site) dv1 S1) = _
                simp [dReadQ, TM2.stepAux, hpL, S1p]; rfl)
            obtain ⟨b, dv', S', hb, hrest, hpi, hs0', hs1', hq', hi', hck', ho', hoth'⟩ :=
              ih .rewindProg { dv1 with uv := { dv1.uv with sym := some .sep } } S1p c' hpi_p
                (by simp [S1p]; exact hs0) (by simp [S1p]; exact hs1)
                (by simp [S1p]; exact hqB) (by intro h; cases h)
                (by rintro (h|h|h) <;> cases h) (by intro _; simp [S1p]; exact hidx_nil)
                (by intro h; cases h) (by simp [S1p]; exact hiB2)
                (by simp [S1p]; exact hclkB) (by simp [S1p]; exact hso) hr1 hl
            exact ⟨b, dv', S', hb, (hstD.trans hrest).mono (by omega), hpi, hs0', hs1', hq', hi', hck', ho',
              fun j hj => (hoth' j hj).trans (hoth_p j hj)⟩
          | haltAcc =>
            refine hmk_haltQ .haltAcc (by simp [univProg, TM2.stepAux, hpu]) (RunsTo.step ?_)
            change some (TM2.stepAux (dReadQ k site) dv1 S1) = _
            simp [dReadQ, TM2.stepAux, hpL, S1p]; rfl
          | haltRej =>
            refine hmk_haltQ .haltRej (by simp [univProg, TM2.stepAux, hpu]) (RunsTo.step ?_)
            change some (TM2.stepAux (dReadQ k site) dv1 S1) = _
            simp [dReadQ, TM2.stepAux, hpL, S1p]; rfl
          | stepOp op0 op1 =>
            refine hmk_haltQ (.stepOp op0 op1) (by simp [univProg, TM2.stepAux, hpu]) (RunsTo.step ?_)
            change some (TM2.stepAux (dReadQ k site) dv1 S1) = _
            simp [dReadQ, TM2.stepAux, hpL, S1p]; rfl
      | rewindProg =>
        have hidx_nil : S1 .rIdx = [] := hiZ (Or.inr (Or.inr rfl))
        cases hptL : projU S1 .sProgTmp with
        | nil =>
          have hst1 : TM2.stepAux (univProg .rewindProg) dv1.uv (projU S1) =
              ⟨some .buildIdx, { dv1.uv with sym := none }, projU S1⟩ := by
            have hupd : Function.update (projU S1) .sProgTmp [] = projU S1 := by
              funext j; by_cases hj : j = .sProgTmp
              · subst hj; simp [hptL]
              · simp [hj]
            simp [univProg, TM2.stepAux, hptL, hupd]
          rw [hst1] at hst_aux; subst hst_aux
          obtain ⟨S2, hstepD, hproj2, hother⟩ :=
            liftUnivD_stepAux site (univProg .rewindProg) dv1 S1 .buildIdx { dv1.uv with sym := none } (projU S1) hst1
          have hstD : RunsTo (zakDiagFinTM2 k) ⟨some (.univ site .rewindProg), dv1, S1⟩
              ⟨some (.univ site .buildIdx), { dv1 with uv := { dv1.uv with sym := none } }, S2⟩ 1 :=
            RunsTo.step (congrArg some hstepD)
          have hS2 : S2 = S1 := by
            funext j; by_cases hj : ∀ uj : UnivK, uj.toDiagK ≠ j
            · exact hother j hj
            · push Not at hj; obtain ⟨uj, rfl⟩ := hj
              have := congrFun hproj2 uj; cases uj <;> simpa [projU, UnivK.toDiagK, dGammaEq] using this
          subst hS2
          obtain ⟨b, dv', S', hb, hrest, hpi, hs0', hs1', hq', hi', hck', ho', hoth'⟩ :=
            ih .buildIdx { dv1 with uv := { dv1.uv with sym := none } } S2 c' hprogInv
              hs0 hs1 hqB (by intro h; cases h) (by rintro (h|h|h) <;> cases h) (by rintro (h|h|h) <;> cases h)
              (by intro _; rw [hidx_nil]; simp; omega)
              hiB2 hclkB hso hr1 hl
          exact ⟨b, dv', S', hb, (hstD.trans hrest).mono (by omega), hpi, hs0', hs1', hq', hi', hck', ho', hoth'⟩
        | cons s tl =>
          have hst1 : TM2.stepAux (univProg .rewindProg) dv1.uv (projU S1) =
              ⟨some .rewindProg, { dv1.uv with sym := some s },
               Function.update (Function.update (projU S1) .sProgTmp tl) .sProg (s :: projU S1 .sProg)⟩ := by
            simp [univProg, TM2.stepAux, hptL]
          rw [hst1] at hst_aux; subst hst_aux
          obtain ⟨S2, hstepD, hproj2, hother⟩ :=
            liftUnivD_stepAux site (univProg .rewindProg) dv1 S1 .rewindProg { dv1.uv with sym := some s } _ hst1
          have hstD : RunsTo (zakDiagFinTM2 k) ⟨some (.univ site .rewindProg), dv1, S1⟩
              ⟨some (.univ site .rewindProg), { dv1 with uv := { dv1.uv with sym := some s } }, S2⟩ 1 :=
            RunsTo.step (congrArg some hstepD)
          have hpt_1 : S1 .sProgTmp = s :: tl := by simpa [projU, UnivK.toDiagK, dGammaEq] using hptL
          have hpt_2 : S2 .sProgTmp = tl := by have := congrFun hproj2 .sProgTmp; simpa [projU, UnivK.toDiagK, dGammaEq] using this
          have hp_2 : S2 .sProg = s :: S1 .sProg := by have := congrFun hproj2 .sProg; simpa [projU, UnivK.toDiagK, dGammaEq] using this
          have hpi2 : (S2 .sProgTmp).reverse ++ S2 .sProg = p := by rw [hpt_2, hp_2, ← hprogInv, hpt_1]; simp
          have hs0_2 : S2 .s0 = S1 .s0 := by have := congrFun hproj2 .s0; simpa [projU, UnivK.toDiagK, dGammaEq] using this
          have hs1_2 : S2 .s1 = S1 .s1 := by have := congrFun hproj2 .s1; simpa [projU, UnivK.toDiagK, dGammaEq] using this
          have hq_2 : S2 .rQ = S1 .rQ := by have := congrFun hproj2 .sQ; simpa [projU, UnivK.toDiagK, dGammaEq] using this
          have hi_2 : S2 .rIdx = S1 .rIdx := by have := congrFun hproj2 .sIdx; simpa [projU, UnivK.toDiagK, dGammaEq] using this
          have hclk_2 : S2 .rClock = S1 .rClock := by have := congrFun hproj2 .sClock; simpa [projU, UnivK.toDiagK, dGammaEq] using this
          have hout_2 : S2 .sOut = S1 .sOut := by have := congrFun hproj2 .sOut; simpa [projU, UnivK.toDiagK, dGammaEq] using this
          rw [← hproj2] at hr1
          obtain ⟨b, dv', S', hb, hrest, hpi, hs0', hs1', hq', hi', hck', ho', hoth'⟩ :=
            ih .rewindProg { dv1 with uv := { dv1.uv with sym := some s } } S2 c' hpi2
              (by rw [hs0_2, hclk_2]; exact hs0) (by rw [hs1_2, hclk_2]; exact hs1)
              (by rw [hq_2]; exact hqB) (by intro h; cases h)
              (by rintro (h|h|h) <;> cases h) (by intro _; rw [hi_2]; exact hidx_nil)
              (by intro h; cases h) (by rw [hi_2]; exact hiB2)
              (by rw [hclk_2]; exact hclkB) (by rw [hout_2]; exact hso) hr1 hl
          exact ⟨b, dv', S', hb, (hstD.trans hrest).mono (by omega), hpi, hs0', hs1', hq', hi', hck', ho',
            fun j hj => (hoth' j hj).trans (hother j hj)⟩
  obtain ⟨c', hr, hl, hcout⟩ := univFinTM2_sim_exact p x w t
  have hproj_init : projU S = univStk x w p [] [] [] (List.replicate t ()) [] := by
    funext u; cases u <;> simp [projU, UnivK.toDiagK, univStk, h0, h1, hp, hpt, hq, hi, hclk, hout]
  have hr' : RunsTo univFinTM2 ⟨some .buildIdx, ({ dv with uv := univInitVar }).uv, projU S⟩ c'
      ((11 * p.length + 14) * (t + 1) + 2) := by
    rw [hproj_init]; exact hr
  obtain ⟨b, dv', S', hcb, hrun, hpi, hs0', hs1', hq', hi', hck', ho', hoth'⟩ :=
    hlift ((11 * p.length + 14) * (t + 1) + 2) .buildIdx { dv with uv := univInitVar } S c'
      (by simp [hp, hpt]) (by rw [h0, hclk]; simp) (by rw [h1, hclk]; simp)
      (by simp [hq]) (by intro h; cases h) (by rintro (h|h|h) <;> cases h)
      (by rintro (h|h|h) <;> cases h) (by intro _; simp [hi, hq]) (by simp [hi])
      (by simp [hclk]) hout hr' hl
  have hbeq : b = (progToV2 p).acceptsIn x w t := by
    rw [hcout] at hcb; exact Option.some.inj (by simpa using hcb.symm)
  exact ⟨dv', S', b, hbeq, hrun, hpi, hs0', hs1', hq', hi', hck', ho', hoth'⟩

/-! ### Section 4b-2: Phase 1–5 Verification & `O(n^{k+1})` Upper Bound (`[PROVED]`) -/

private lemma halt_unique_false {tm : FinTM2} {inp : List (tm.Γ tm.k₀)} {t₀ t₁ : ℕ}
    {b₀ b₁ : tm.Γ tm.k₁} (hne : b₀ ≠ b₁)
    (h₀ : RunsTo tm (initList tm inp) (haltList tm [b₀]) t₀)
    (h₁ : TM2OutputsInTime tm inp (some [b₁]) t₁) : False := by
  rcases h₀ with ⟨s₀, _, he₀⟩
  rcases h₁ with ⟨⟨s₁, he₁⟩, _⟩
  by_cases hlt : s₀ < s₁
  · have hd : s₁ = (s₁ - s₀ - 1) + 1 + s₀ := by omega
    rw [hd, Function.iterate_add_apply, he₀] at he₁
    dsimp only [Option.map] at he₁
    rw [iterate_bind_halted rfl] at he₁
    cases he₁
  · by_cases hgt : s₁ < s₀
    · have hd : s₀ = (s₀ - s₁ - 1) + 1 + s₁ := by omega
      rw [hd, Function.iterate_add_apply, he₁] at he₀
      dsimp only [Option.map] at he₀
      rw [iterate_bind_halted rfl] at he₀
      cases he₀
    · have heq : s₀ = s₁ := by omega
      subst heq; rw [he₀] at he₁
      have hcfg : haltList tm [b₀] = haltList tm [b₁] := Option.some.inj he₁
      have hstk : (haltList tm [b₀]).stk tm.k₁ = (haltList tm [b₁]).stk tm.k₁ :=
        congrArg (fun c => c.stk tm.k₁) hcfg
      simp [haltList] at hstk
      exact hne hstk

private lemma dClearPushSelfU_runsTo {k : ℕ} (lp nxt : DSt k) (src : DiagK)
    (hs : diagΓ src = Unit)
    (hprog : zakDiagProg k lp =
      TM2.Stmt.pop src (fun v x => { v with tick := hs ▸ x })
        (TM2.Stmt.branch (fun v => decide (v.tick = none))
          (TM2.Stmt.push src (fun _ => hs.symm ▸ ()) (TM2.Stmt.goto (fun _ => nxt)))
          (TM2.Stmt.goto (fun _ => lp)))) :
    ∀ (m : ℕ) (v : DiagVar) (S : ∀ j : DiagK, List (diagΓ j)),
      S src = dRep src hs m →
      RunsTo (zakDiagFinTM2 k) ⟨some lp, v, S⟩
        ⟨some nxt, { v with tick := none },
          (Function.update S src (dRep src hs 1) : ∀ j : DiagK, List (diagΓ j))⟩
        (m + 1) := by
  intro m; induction m with
  | zero =>
    intro v S hS
    refine RunsTo.step ?_; rw [dStep_eq, hprog]
    have hnil : S src = [] := hS.trans (dRep_zero src hs)
    simp only [TM2.stepAux, hnil, List.head?_nil, List.tail_nil, cast_opt_none_unit hs,
      decide_true, cond_true, upd_eq_self_of_nil S hnil]
    apply congrArg some; congr 1; funext j
    by_cases hj : j = src
    · subst hj; simp [dRep_succ, dRep_zero]
    · simp [hj]
  | succ m ih =>
    intro v S hS
    have hcons : S src = (hs.symm ▸ ()) :: dRep src hs m := hS.trans (dRep_succ src hs m)
    let S1 : ∀ j : DiagK, List (diagΓ j) := Function.update S src (dRep src hs m)
    have hstep : RunsTo (zakDiagFinTM2 k) ⟨some lp, v, S⟩ ⟨some lp, { v with tick := some () }, S1⟩ 1 := by
      refine RunsTo.step ?_; rw [dStep_eq, hprog]
      simp only [TM2.stepAux, hcons, List.head?_cons, List.tail_cons, cast_opt_some_unit hs _,
        reduceCtorEq, decide_false, cond_false, S1]; rfl
    have hrest := ih { v with tick := some () } S1 (by simp [S1])
    have hup : Function.update S1 src (dRep src hs 1) = Function.update S src (dRep src hs 1) := by
      funext j; by_cases hj : j = src
      · subst hj; simp
      · simp [S1, hj]
    dsimp only at hrest; rw [hup] at hrest
    exact (hstep.trans hrest).mono (by omega)

private lemma dClearPushU_runsTo {k : ℕ} (lp nxt : DSt k) (src dst : DiagK)
    (hs : diagΓ src = Unit) (hd : diagΓ dst = Unit) (hne : src ≠ dst)
    (hprog : zakDiagProg k lp =
      TM2.Stmt.pop src (fun v x => { v with tick := hs ▸ x })
        (TM2.Stmt.branch (fun v => decide (v.tick = none))
          (TM2.Stmt.push dst (fun _ => hd.symm ▸ ()) (TM2.Stmt.goto (fun _ => nxt)))
          (TM2.Stmt.goto (fun _ => lp)))) :
    ∀ (m nd : ℕ) (v : DiagVar) (S : ∀ j : DiagK, List (diagΓ j)),
      S src = dRep src hs m → S dst = dRep dst hd nd →
      RunsTo (zakDiagFinTM2 k) ⟨some lp, v, S⟩
        ⟨some nxt, { v with tick := none },
          (Function.update (Function.update S src []) dst (dRep dst hd (nd + 1)) : ∀ j : DiagK, List (diagΓ j))⟩
        (m + 1) := by
  intro m; induction m with
  | zero =>
    intro nd v S hS hD
    refine RunsTo.step ?_; rw [dStep_eq, hprog]
    have hnil : S src = [] := hS.trans (dRep_zero src hs)
    simp only [TM2.stepAux, hnil, List.head?_nil, List.tail_nil, cast_opt_none_unit hs,
      decide_true, cond_true, Function.update_of_ne hne.symm, hD, ← dRep_succ dst hd nd]
    apply congrArg some; congr 1
  | succ m ih =>
    intro nd v S hS hD
    have hcons : S src = (hs.symm ▸ ()) :: dRep src hs m := hS.trans (dRep_succ src hs m)
    let S1 : ∀ j : DiagK, List (diagΓ j) := Function.update S src (dRep src hs m)
    have hstep : RunsTo (zakDiagFinTM2 k) ⟨some lp, v, S⟩ ⟨some lp, { v with tick := some () }, S1⟩ 1 := by
      refine RunsTo.step ?_; rw [dStep_eq, hprog]
      simp only [TM2.stepAux, hcons, List.head?_cons, List.tail_cons, cast_opt_some_unit hs _,
        reduceCtorEq, decide_false, cond_false, S1]; rfl
    have hrest := ih nd { v with tick := some () } S1 (by simp [S1]) (by simp [S1, hne.symm, hD])
    have hup : Function.update (Function.update S1 src []) dst (dRep dst hd (nd + 1)) =
        Function.update (Function.update S src []) dst (dRep dst hd (nd + 1)) := by
      funext j; by_cases hjd : j = dst
      · subst hjd; simp
      · by_cases hjs : j = src
        · subst hjs; simp [hjd]
        · simp [S1, hjd, hjs]
    dsimp only at hrest; rw [hup] at hrest
    exact (hstep.trans hrest).mono (by omega)

private lemma dMovePushU_runsTo {k : ℕ} (lp nxt : DSt k) (src dst1 dst2 : DiagK)
    (hs : diagΓ src = Unit) (hd1 : diagΓ dst1 = Unit) (hd2 : diagΓ dst2 = Unit)
    (h12 : src ≠ dst1) (h13 : src ≠ dst2) (h23 : dst1 ≠ dst2)
    (hprog : zakDiagProg k lp =
      TM2.Stmt.pop src (fun v x => { v with tick := hs ▸ x })
        (TM2.Stmt.branch (fun v => decide (v.tick = none))
          (TM2.Stmt.push dst2 (fun _ => hd2.symm ▸ ()) (TM2.Stmt.goto (fun _ => nxt)))
          (TM2.Stmt.push dst1 (fun _ => hd1.symm ▸ ()) (TM2.Stmt.goto (fun _ => lp))))) :
    ∀ (m n1 n2 : ℕ) (v : DiagVar) (S : ∀ j : DiagK, List (diagΓ j)),
      S src = dRep src hs m → S dst1 = dRep dst1 hd1 n1 → S dst2 = dRep dst2 hd2 n2 →
      RunsTo (zakDiagFinTM2 k) ⟨some lp, v, S⟩
        ⟨some nxt, { v with tick := none },
          (Function.update (Function.update (Function.update S src [])
            dst1 (dRep dst1 hd1 (m + n1))) dst2 (dRep dst2 hd2 (n2 + 1)) : ∀ j : DiagK, List (diagΓ j))⟩
        (m + 1) := by
  intro m; induction m with
  | zero =>
    intro n1 n2 v S hS h1 h2
    refine RunsTo.step ?_; rw [dStep_eq, hprog]
    have hnil : S src = [] := hS.trans (dRep_zero src hs)
    simp only [TM2.stepAux, hnil, List.head?_nil, List.tail_nil, cast_opt_none_unit hs,
      decide_true, cond_true, Function.update_of_ne h13.symm, h2, ← dRep_succ dst2 hd2 n2]
    apply congrArg some; congr 1; funext j
    by_cases hj2 : j = dst2
    · subst hj2; simp
    · by_cases hj1 : j = dst1
      · subst hj1; simp [hj2, h12.symm, h1]
      · by_cases hjs : j = src
        · subst hjs; simp [hj1, hj2]
        · simp [hj1, hj2, hjs]
  | succ m ih =>
    intro n1 n2 v S hS h1 h2
    have hcons : S src = (hs.symm ▸ ()) :: dRep src hs m := hS.trans (dRep_succ src hs m)
    let S1 : ∀ j : DiagK, List (diagΓ j) :=
      Function.update (Function.update S src (dRep src hs m)) dst1 (dRep dst1 hd1 (n1 + 1))
    have hstep : RunsTo (zakDiagFinTM2 k) ⟨some lp, v, S⟩ ⟨some lp, { v with tick := some () }, S1⟩ 1 := by
      refine RunsTo.step ?_; rw [dStep_eq, hprog]
      simp only [TM2.stepAux, hcons, List.head?_cons, List.tail_cons, cast_opt_some_unit hs _,
        reduceCtorEq, decide_false, cond_false, Function.update_of_ne h12.symm, h1,
        ← dRep_succ dst1 hd1 n1, S1]; rfl
    have hrest := ih (n1 + 1) n2 { v with tick := some () } S1
      (by simp [S1, h12]) (by simp [S1]) (by simp [S1, h13.symm, h23.symm, h2])
    have hup : Function.update (Function.update (Function.update S1 src [])
          dst1 (dRep dst1 hd1 (m + (n1 + 1)))) dst2 (dRep dst2 hd2 (n2 + 1)) =
        Function.update (Function.update (Function.update S src [])
          dst1 (dRep dst1 hd1 (m + 1 + n1))) dst2 (dRep dst2 hd2 (n2 + 1)) := by
      funext j; by_cases hj2 : j = dst2
      · subst hj2; simp
      · by_cases hj1 : j = dst1
        · subst hj1; simp [hj2, show m + (n1 + 1) = m + 1 + n1 by omega]
        · by_cases hjs : j = src
          · subst hjs; simp [hj1, hj2]
          · simp [S1, hj1, hj2, hjs]
    dsimp only at hrest; rw [hup] at hrest
    exact (hstep.trans hrest).mono (by omega)

private lemma initList_zakDiag_eq (k : ℕ) (x w : List Bool) :
    initList (zakDiagFinTM2 k) (encodePairInput x w) =
      dCfg (some .chkUnary) diagInitVar { sIn := encodePairInput x w } := by
  simp only [initList, zakDiagFinTM2, dCfg]
  congr 1; funext j; cases j <;> rfl

private lemma dStep_cfg {k : ℕ} (l : DSt k) (v : DiagVar) (s : DStacks)
    (l' : Option (DSt k)) (v' : DiagVar) (s' : DStacks)
    (h : TM2.stepAux (zakDiagProg k l) v s.toFun = ⟨l', v', s'.toFun⟩) :
    RunsTo (zakDiagFinTM2 k) (dCfg (some l) v s) (dCfg l' v' s') 1 :=
  RunsTo.step ((dStep_eq l v s.toFun).trans (congrArg some h))

private lemma chkUnary_trues_runsTo {k : ℕ} :
    ∀ (m n0 : ℕ) (rest : List (Option Bool)) (v : DiagVar) (s : DStacks),
      s.sIn = List.replicate m (some true) ++ rest → s.rN = n0 →
      ∃ v', RunsTo (zakDiagFinTM2 k) (dCfg (some .chkUnary) v s)
        (dCfg (some .chkUnary) v' { s with sIn := rest, rN := n0 + m }) m
  | 0, n0, rest, v, s, hin, hn => by
    have heq : { s with sIn := rest, rN := n0 + 0 } = s := by
      cases s; simp at hin hn ⊢; exact ⟨hin.symm, hn.symm⟩
    rw [heq]; exact ⟨v, RunsTo.refl _ _⟩
  | m + 1, n0, rest, v, s, hin, hn => by
    have hstep : RunsTo (zakDiagFinTM2 k) (dCfg (some .chkUnary) v s)
        (dCfg (some .chkUnary) { v with optB := some (some true) }
          { s with sIn := List.replicate m (some true) ++ rest, rN := n0 + 1 }) 1 := by
      refine dStep_cfg _ _ _ _ _ _ ?_
      simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, List.replicate_succ, List.cons_append,
        hin, List.head?_cons, List.tail_cons, decide_true, cond_true]
      congr 1; funext j; cases j <;> simp [DStacks.toFun, List.replicate_succ, hn]
    obtain ⟨v', hrest⟩ := chkUnary_trues_runsTo m (n0 + 1) rest { v with optB := some (some true) }
      { s with sIn := List.replicate m (some true) ++ rest, rN := n0 + 1 } rfl rfl
    have hfin : { s with sIn := rest, rN := n0 + 1 + m } =
        { s with sIn := rest, rN := n0 + (m + 1) } := by congr 1; omega
    rw [hfin] at hrest
    exact ⟨v', (hstep.trans hrest).mono (by omega)⟩

/-- Bad-input rejection: if `x` is not `1^n` with `n ≥ 2`, `zakDiagFinTM2 k` halts with `[false]`. -/
private lemma chkUnary_bad_rejects (k : ℕ) (x w : List Bool)
    (hbad : ¬ (x = List.replicate x.length true ∧ 2 ≤ x.length)) :
    RunsTo (zakDiagFinTM2 k) (initList (zakDiagFinTM2 k) (encodePairInput x w))
      (haltList (zakDiagFinTM2 k) [false]) (2 * x.length + w.length + 32) := by
  rw [initList_zakDiag_eq]
  have hclean : ∀ (v : DiagVar) (s : DStacks), s.sOut = [] →
      s.sIn.length + s.rN ≤ x.length + w.length + 1 →
      s.s0 = [] → s.s1 = [] → s.sW = [] → s.sWTmp = [] → s.sProg = [] → s.sProgTmp = [] →
      s.rLog = 0 → s.rI = 0 → s.rLo = 0 → s.rM = 0 → s.rC = 0 → s.rB = 0 →
      s.rT = 0 → s.rQ = 0 → s.rIdx = 0 → s.rClock = 0 →
      s.rA2 = 0 → s.rA3 = 0 → s.rA4 = 0 → s.rA5 = 0 → s.rA ≤ 1 →
      RunsTo (zakDiagFinTM2 k) (dCfg (some (.cleanup false 0)) v s)
        (haltList (zakDiagFinTM2 k) [false]) (x.length + w.length + 26) := by
    intro v s hso hlen h0 h1 hW hWT hP hPT hL hI hLo hM hC hB hT hQ hIdx hCk hA2 hA3 hA4 hA5 hA
    exact (dCleanup_outputs false v s.toFun (by simpa [DStacks.toFun] using hso)).mono (by
      dsimp only [sumStackLens, DStacks.toFun]
      rw [h0, h1, hW, hWT, hP, hPT, hL, hI, hLo, hM, hC, hB, hT, hQ, hIdx, hCk, hA2, hA3, hA4, hA5]
      simp only [List.length_nil, List.length_replicate]
      omega)
  by_cases hu : x = List.replicate x.length true
  · have hlt2 : x.length < 2 := by by_contra hge; exact hbad ⟨hu, by omega⟩
    have hmap : encodePairInput x w = List.replicate x.length (some true) ++ (none :: w.map some) := by
      conv_lhs => rw [hu]
      simp [encodePairInput]
    obtain ⟨v1, h1⟩ := chkUnary_trues_runsTo (k := k) x.length 0 (none :: w.map some) diagInitVar
      { sIn := encodePairInput x w } hmap rfl
    simp only [Nat.zero_add] at h1
    have hsep : RunsTo (zakDiagFinTM2 k)
        (dCfg (some .chkUnary) v1 { sIn := none :: w.map some, rN := x.length })
        (dCfg (some .chkPop2_1) { v1 with optB := some none } { sIn := w.map some, rN := x.length }) 1 := by
      refine dStep_cfg _ _ _ _ _ _ ?_
      simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, List.head?_cons, List.tail_cons,
        Option.some.injEq, reduceCtorEq, decide_false, cond_false, decide_true, cond_true]
      congr 1; funext j; cases j <;> simp [DStacks.toFun]
    cases hx : x.length with
    | zero =>
      rw [hx] at h1 hsep
      have hp1 : RunsTo (zakDiagFinTM2 k)
          (dCfg (some .chkPop2_1) { v1 with optB := some none } { sIn := w.map some, rN := 0 })
          (dCfg (some (.cleanup false 0)) { v1 with optB := some none, tick := none } { sIn := w.map some }) 1 := by
        refine dStep_cfg _ _ _ _ _ _ ?_
        simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, List.replicate_zero,
          List.head?_nil, List.tail_nil, decide_true, cond_true]
        congr 1; funext j; cases j <;> simp [DStacks.toFun]
      have hc := hclean { v1 with optB := some none, tick := none } { sIn := w.map some } rfl (by simp; omega) rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp)
      exact (((h1.trans hsep).trans hp1).trans hc).mono (by omega)
    | succ m =>
      have hm0 : m = 0 := by omega
      subst hm0; rw [hx] at h1 hsep
      have hp1 : RunsTo (zakDiagFinTM2 k)
          (dCfg (some .chkPop2_1) { v1 with optB := some none } { sIn := w.map some, rN := 1 })
          (dCfg (some .chkPop2_2) { v1 with optB := some none, tick := some () } { sIn := w.map some, rA := 1 }) 1 := by
        refine dStep_cfg _ _ _ _ _ _ ?_
        simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, List.replicate_succ, List.replicate_zero,
          List.head?_cons, List.tail_cons, reduceCtorEq, decide_false, cond_false]
        congr 1; funext j; cases j <;> simp [DStacks.toFun]
      have hp2 : RunsTo (zakDiagFinTM2 k)
          (dCfg (some .chkPop2_2) { v1 with optB := some none, tick := some () } { sIn := w.map some, rA := 1 })
          (dCfg (some (.cleanup false 0)) { v1 with optB := some none, tick := none } { sIn := w.map some, rA := 1 }) 1 := by
        refine dStep_cfg _ _ _ _ _ _ ?_
        simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, List.replicate_zero,
          List.head?_nil, List.tail_nil, decide_true, cond_true]
        congr 1; funext j; cases j <;> simp [DStacks.toFun]
      have hc := hclean { v1 with optB := some none, tick := none } { sIn := w.map some, rA := 1 } rfl (by simp; omega) rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp)
      exact ((((h1.trans hsep).trans hp1).trans hp2).trans hc).mono (by omega)
  · have hsplit : ∃ (m : ℕ) (tl : List Bool), x = List.replicate m true ++ false :: tl := by
      clear hbad hclean; induction x with
      | nil => exact absurd rfl hu
      | cons b xs ih =>
        cases b with
        | false => exact ⟨0, xs, rfl⟩
        | true =>
          have hxs : xs ≠ List.replicate xs.length true := fun h => hu (by rw [List.length_cons, List.replicate_succ, ← h])
          obtain ⟨m, tl, hm⟩ := ih hxs
          exact ⟨m + 1, tl, by rw [List.replicate_succ, List.cons_append, hm]⟩
    obtain ⟨m, tl, hx⟩ := hsplit
    have hmap : encodePairInput x w =
        List.replicate m (some true) ++ (some false :: (tl.map some ++ [none] ++ w.map some)) := by
      rw [hx]; simp [encodePairInput, List.append_assoc]
    obtain ⟨v1, h1⟩ := chkUnary_trues_runsTo (k := k) m 0
      (some false :: (tl.map some ++ [none] ++ w.map some)) diagInitVar
      { sIn := encodePairInput x w } hmap rfl
    simp only [Nat.zero_add] at h1
    have hrej : RunsTo (zakDiagFinTM2 k)
        (dCfg (some .chkUnary) v1
          { sIn := some false :: (tl.map some ++ [none] ++ w.map some), rN := m })
        (dCfg (some (.cleanup false 0)) { v1 with optB := some (some false) }
          { sIn := tl.map some ++ [none] ++ w.map some, rN := m }) 1 := by
      refine dStep_cfg _ _ _ _ _ _ ?_
      simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, List.head?_cons, List.tail_cons,
        Option.some.injEq, reduceCtorEq, decide_false, cond_false]
      congr 1; funext j; cases j <;> simp [DStacks.toFun]
    have hxl : x.length = m + 1 + tl.length := by rw [hx]; simp; omega
    have hc := hclean { v1 with optB := some (some false) } { sIn := tl.map some ++ [none] ++ w.map some, rN := m } rfl
      (by simp; omega) rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp)
    exact ((h1.trans hrej).trans hc).mono (by omega)

/-- `log2` loop: computes `rLog := acc + Nat.log 2 z` and `isP2 := p && decide (z = 2 ^ Nat.log 2 z)`. -/
private lemma log2_loop_runsTo (k : ℕ) :
    ∀ (z : ℕ), 1 ≤ z →
    ∀ (acc : ℕ) (p : Bool) (v : DiagVar) (s : DStacks),
      v.isP2 = p → s.rA2 = z → s.rA3 = 0 → s.rLog = acc → s.rLo = 0 →
      ∃ v', v'.isP2 = (p && decide (z = 2 ^ Nat.log 2 z)) ∧
        RunsTo (zakDiagFinTM2 k) (dCfg (some .logEven) v s)
          (dCfg (some .fbAdd1I) v'
            { s with rA2 := 0, rA3 := 0, rLog := acc + Nat.log 2 z, rLo := 2 })
          (6 * z) := by
  have hpairs : ∀ (q r acc' : ℕ) (w : DiagVar) (t : DStacks),
      t.rA2 = 2 * q + r → t.rA3 = acc' →
      ∃ w', w'.isP2 = w.isP2 ∧
        RunsTo (zakDiagFinTM2 k) (dCfg (some .logEven) w t)
          (dCfg (some .logEven) w' { t with rA2 := r, rA3 := acc' + q }) (2 * q) := by
    intro q; induction q with
    | zero =>
      intro r acc' w t ht2 ht3
      have heq : { t with rA2 := r, rA3 := acc' + 0 } = t := by
        cases t; simp at ht2 ht3 ⊢; exact ⟨ht2.symm, ht3.symm⟩
      rw [heq]; exact ⟨w, rfl, RunsTo.refl _ _⟩
    | succ q ihq =>
      intro r acc' w t ht2 ht3
      have hs1 : RunsTo (zakDiagFinTM2 k) (dCfg (some .logEven) w t)
          (dCfg (some .logOdd) { w with tick := some () } { t with rA2 := 2 * q + r + 1 }) 1 := by
        refine dStep_cfg _ _ _ _ _ _ ?_
        have htr : t.rA2 = (2 * q + r + 1) + 1 := by omega
        simp only [zakDiagProg, TM2.stepAux]; rw [show t.toFun .rA2 = List.replicate ((2 * q + r + 1) + 1) () by simp [DStacks.toFun, htr]]
        simp only [List.replicate_succ,
          List.head?_cons, List.tail_cons, reduceCtorEq, decide_false, cond_false]
        congr 1; funext j; cases j <;> simp [DStacks.toFun, List.replicate_succ]
      have hs2 : RunsTo (zakDiagFinTM2 k)
          (dCfg (some .logOdd) { w with tick := some () } { t with rA2 := 2 * q + r + 1 })
          (dCfg (some .logEven) { w with tick := some () } { t with rA2 := 2 * q + r, rA3 := acc' + 1 }) 1 := by
        refine dStep_cfg _ _ _ _ _ _ ?_
        simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, List.replicate_succ,
          List.head?_cons, List.tail_cons, reduceCtorEq, decide_false, cond_false, ht3]
        congr 1; funext j; cases j <;> simp [DStacks.toFun, List.replicate_succ]
      obtain ⟨w', hwp, hrest⟩ := ihq r (acc' + 1) { w with tick := some () }
        { t with rA2 := 2 * q + r, rA3 := acc' + 1 } rfl rfl
      have hfin : { t with rA2 := r, rA3 := acc' + 1 + q } =
          { t with rA2 := r, rA3 := acc' + (q + 1) } := by congr 1; omega
      rw [hfin] at hrest
      exact ⟨w', hwp, ((hs1.trans hs2).trans hrest).mono (by omega)⟩
  intro z; induction z using Nat.strongRecOn with
  | ind z ih =>
    intro hz acc p v s hp h2 h3 hlog hlo
    by_cases h1 : z = 1
    · subst h1
      have hst1 : RunsTo (zakDiagFinTM2 k) (dCfg (some .logEven) v s)
          (dCfg (some .logOdd) { v with tick := some () } { s with rA2 := 0 }) 1 := by
        refine dStep_cfg _ _ _ _ _ _ ?_
        simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, h2, List.replicate_succ,
          List.replicate_zero, List.head?_cons, List.tail_cons, reduceCtorEq, decide_false, cond_false]
        congr 1; funext j; cases j <;> simp [DStacks.toFun]
      have hst2 : RunsTo (zakDiagFinTM2 k)
          (dCfg (some .logOdd) { v with tick := some () } { s with rA2 := 0 })
          (dCfg (some .logExitOdd) { v with tick := none } { s with rA2 := 0 }) 1 := by
        refine dStep_cfg _ _ _ _ _ _ ?_
        simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, List.replicate_zero,
          List.head?_nil, List.tail_nil, decide_true, cond_true]
        congr 1; funext j; cases j <;> simp [DStacks.toFun]
      have hst3 : RunsTo (zakDiagFinTM2 k)
          (dCfg (some .logExitOdd) { v with tick := none } { s with rA2 := 0 })
          (dCfg (some .fbAdd1I) { v with tick := none } { s with rA2 := 0, rA3 := 0, rLog := acc, rLo := 2 }) 1 := by
        refine dStep_cfg _ _ _ _ _ _ ?_
        simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, h3, hlo, List.replicate_zero,
          List.head?_nil, List.tail_nil, decide_true, cond_true]
        congr 1; funext j; cases j <;> simp [DStacks.toFun, hlog]
      refine ⟨{ v with tick := none }, by simp [hp], ((hst1.trans hst2).trans hst3).mono (by omega)⟩
    · have hz2 : 2 ≤ z := by omega
      have hlog_eq : Nat.log 2 z = Nat.log 2 (z / 2) + 1 := Nat.log_of_one_lt_of_le (by decide) hz2
      have hq_pos : 1 ≤ z / 2 := by omega
      have hq_lt : z / 2 < z := Nat.div_lt_self (by omega) (by decide)
      obtain ⟨v1, hv1p, hpr⟩ := hpairs (z / 2) (z % 2) 0 v s (by omega) h3
      simp only [Nat.zero_add] at hpr
      by_cases hev : z % 2 = 0
      · rw [hev] at hpr
        have hs1 : RunsTo (zakDiagFinTM2 k)
            (dCfg (some .logEven) v1 { s with rA2 := 0, rA3 := z / 2 })
            (dCfg (some .logExitEven) { v1 with tick := none } { s with rA2 := 0, rA3 := z / 2 }) 1 := by
          refine dStep_cfg _ _ _ _ _ _ ?_
          simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, List.replicate_zero,
            List.head?_nil, List.tail_nil, decide_true, cond_true]
          congr 1; funext j; cases j <;> simp [DStacks.toFun]
        have hs2 : RunsTo (zakDiagFinTM2 k)
            (dCfg (some .logExitEven) { v1 with tick := none } { s with rA2 := 0, rA3 := z / 2 })
            (dCfg (some .logMoveQ) { v1 with tick := none } { s with rA2 := 0, rA3 := z / 2, rLog := acc + 1 }) 1 := by
          refine dStep_cfg _ _ _ _ _ _ ?_
          simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, hlog]
          congr 1; funext j; cases j <;> simp [DStacks.toFun, List.replicate_succ]
        have hm := dMoveU_runsTo (k := k) .logMoveQ .logEven .rA3 .rA2 rfl rfl (by decide) rfl
          (z / 2) 0 { v1 with tick := none } { s with rA2 := 0, rA3 := z / 2, rLog := acc + 1 }.toFun rfl rfl
        have hmeq : Function.update (Function.update ({ s with rA2 := 0, rA3 := z / 2, rLog := acc + 1 } : DStacks).toFun .rA3 [])
            .rA2 (dRep .rA2 rfl (z / 2 + 0)) =
            ({ s with rA2 := z / 2, rA3 := 0, rLog := acc + 1 } : DStacks).toFun := by
          funext j; cases j <;> simp [DStacks.toFun, dRep]
        dsimp only at hm; rw [hmeq] at hm
        obtain ⟨v', hv'p, hrec⟩ := ih (z / 2) hq_lt hq_pos (acc + 1) p { v1 with tick := none }
          { s with rA2 := z / 2, rA3 := 0, rLog := acc + 1 } (by simpa [hv1p] using hp) rfl rfl rfl hlo
        have hp2_eq : decide (z = 2 ^ Nat.log 2 z) = decide (z / 2 = 2 ^ Nat.log 2 (z / 2)) := by
          rw [hlog_eq, Nat.pow_succ]; exact decide_eq_decide.mpr (by omega)
        have hlog_add : acc + 1 + Nat.log 2 (z / 2) = acc + Nat.log 2 z := by omega
        refine ⟨v', by rw [hv'p, hp2_eq], ?_⟩
        have hall := (((hpr.trans hs1).trans hs2).trans hm).trans hrec
        rw [hlog_add] at hall; exact hall.mono (by omega)
      · have hmod1 : z % 2 = 1 := by omega
        rw [hmod1] at hpr
        have hs1 : RunsTo (zakDiagFinTM2 k)
            (dCfg (some .logEven) v1 { s with rA2 := 1, rA3 := z / 2 })
            (dCfg (some .logOdd) { v1 with tick := some () } { s with rA2 := 0, rA3 := z / 2 }) 1 := by
          refine dStep_cfg _ _ _ _ _ _ ?_
          simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, List.replicate_succ, List.replicate_zero,
            List.head?_cons, List.tail_cons, reduceCtorEq, decide_false, cond_false]
          congr 1; funext j; cases j <;> simp [DStacks.toFun]
        have hs2 : RunsTo (zakDiagFinTM2 k)
            (dCfg (some .logOdd) { v1 with tick := some () } { s with rA2 := 0, rA3 := z / 2 })
            (dCfg (some .logExitOdd) { v1 with tick := none } { s with rA2 := 0, rA3 := z / 2 }) 1 := by
          refine dStep_cfg _ _ _ _ _ _ ?_
          simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, List.replicate_zero,
            List.head?_nil, List.tail_nil, decide_true, cond_true]
          congr 1; funext j; cases j <;> simp [DStacks.toFun]
        have hq_eq : z / 2 = (z / 2 - 1) + 1 := by omega
        have hs3 : RunsTo (zakDiagFinTM2 k)
            (dCfg (some .logExitOdd) { v1 with tick := none } { s with rA2 := 0, rA3 := z / 2 })
            (dCfg (some .logMoveQ) { v1 with tick := some (), isP2 := false }
              { s with rA2 := 1, rA3 := z / 2 - 1, rLog := acc + 1 }) 1 := by
          refine dStep_cfg _ _ _ _ _ _ ?_
          simp only [zakDiagProg, TM2.stepAux]; rw [show (({ s with rA2 := 0, rA3 := z / 2 } : DStacks).toFun .rA3) = () :: List.replicate (z / 2 - 1) () by dsimp [DStacks.toFun]; rw [hq_eq]; rfl]
          simp only [List.head?_cons, List.tail_cons, reduceCtorEq, decide_false, cond_false, hlog]
          congr 1; funext j; cases j <;> simp [DStacks.toFun, List.replicate_succ]
        have hm := dMoveU_runsTo (k := k) .logMoveQ .logEven .rA3 .rA2 rfl rfl (by decide) rfl
          (z / 2 - 1) 1 { v1 with tick := some (), isP2 := false }
          { s with rA2 := 1, rA3 := z / 2 - 1, rLog := acc + 1 }.toFun rfl rfl
        have hmeq : Function.update (Function.update ({ s with rA2 := 1, rA3 := z / 2 - 1, rLog := acc + 1 } : DStacks).toFun .rA3 [])
            .rA2 (dRep .rA2 rfl (z / 2 - 1 + 1)) =
            ({ s with rA2 := z / 2, rA3 := 0, rLog := acc + 1 } : DStacks).toFun := by
          funext j; cases j <;> simp [DStacks.toFun, dRep, show z / 2 - 1 + 1 = z / 2 by omega]
        dsimp only at hm; rw [hmeq] at hm
        obtain ⟨v', hv'p, hrec⟩ := ih (z / 2) hq_lt hq_pos (acc + 1) false
          { v1 with tick := none, isP2 := false }
          { s with rA2 := z / 2, rA3 := 0, rLog := acc + 1 } rfl rfl rfl rfl hlo
        have hnot_p2 : z ≠ 2 ^ Nat.log 2 z := by rw [hlog_eq, Nat.pow_succ]; omega
        have hlog_add : acc + 1 + Nat.log 2 (z / 2) = acc + Nat.log 2 z := by omega
        refine ⟨v', by simp [hv'p, hnot_p2], ?_⟩
        have hall := ((((hpr.trans hs1).trans hs2).trans hs3).trans hm).trans hrec
        rw [hlog_add] at hall; exact hall.mono (by omega)

/-- **Phase 1 (`[PROVED]`):** On unary `1^n` (`n ≥ 2`), reaches `.fbAdd1I` in `≤ 12 * n + 10` steps. -/
private lemma phase1_runsTo (k n : ℕ) (hn : 2 ≤ n) (w : List Bool) :
    ∃ v', v'.isP2 = decide (n = 2 ^ Nat.log 2 n) ∧
      RunsTo (zakDiagFinTM2 k) (initList (zakDiagFinTM2 k) (encodePairInput (List.replicate n true) w))
        (dCfg (some .fbAdd1I) v'
          { sIn := w.map some, rN := n, rLog := Nat.log 2 n, rLo := 2 })
        (12 * n + 10) := by
  rw [initList_zakDiag_eq]
  have hmap : encodePairInput (List.replicate n true) w =
      List.replicate n (some true) ++ (none :: w.map some) := by simp [encodePairInput]
  obtain ⟨v1, h1⟩ := chkUnary_trues_runsTo (k := k) n 0 (none :: w.map some) diagInitVar
    { sIn := encodePairInput (List.replicate n true) w } hmap rfl
  simp only [Nat.zero_add] at h1
  have hsep : RunsTo (zakDiagFinTM2 k)
      (dCfg (some .chkUnary) v1 { sIn := none :: w.map some, rN := n })
      (dCfg (some .chkPop2_1) { v1 with optB := some none } { sIn := w.map some, rN := n }) 1 := by
    refine dStep_cfg _ _ _ _ _ _ ?_
    simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, List.head?_cons, List.tail_cons,
      Option.some.injEq, reduceCtorEq, decide_false, cond_false, decide_true, cond_true]
    congr 1; funext j; cases j <;> simp [DStacks.toFun]
  have hp1 : RunsTo (zakDiagFinTM2 k)
      (dCfg (some .chkPop2_1) { v1 with optB := some none } { sIn := w.map some, rN := n })
      (dCfg (some .chkPop2_2) { v1 with optB := some none, tick := some () }
        { sIn := w.map some, rN := n - 1, rA := 1 }) 1 := by
    refine dStep_cfg _ _ _ _ _ _ ?_
    simp only [zakDiagProg, TM2.stepAux]; rw [show (({ sIn := w.map some, rN := n } : DStacks).toFun .rN) = () :: List.replicate (n - 1) () by dsimp [DStacks.toFun]; rw [show n = (n - 1) + 1 by omega]; rfl]
    simp only [List.head?_cons, List.tail_cons, reduceCtorEq, decide_false, cond_false]
    congr 1; funext j; cases j <;> simp [DStacks.toFun]
  have hp2 : RunsTo (zakDiagFinTM2 k)
      (dCfg (some .chkPop2_2) { v1 with optB := some none, tick := some () }
        { sIn := w.map some, rN := n - 1, rA := 1 })
      (dCfg (some .chkMoveNtoA) { v1 with optB := some none, tick := some () }
        { sIn := w.map some, rN := n - 2, rA := 2 }) 1 := by
    refine dStep_cfg _ _ _ _ _ _ ?_
    simp only [zakDiagProg, TM2.stepAux]; rw [show (({ sIn := w.map some, rN := n - 1, rA := 1 } : DStacks).toFun .rN) = () :: List.replicate (n - 2) () by dsimp [DStacks.toFun]; rw [show n - 1 = (n - 2) + 1 by omega]; rfl]
    simp only [List.head?_cons, List.tail_cons, reduceCtorEq, decide_false, cond_false]
    congr 1; funext j; cases j <;> simp [DStacks.toFun]
  have hm := dMoveU_runsTo (k := k) .chkMoveNtoA .chkDuplAtoN .rN .rA rfl rfl (by decide) rfl
    (n - 2) 2 { v1 with optB := some none, tick := some () }
    ({ sIn := w.map some, rN := n - 2, rA := 2 } : DStacks).toFun rfl rfl
  have hmeq : Function.update (Function.update ({ sIn := w.map some, rN := n - 2, rA := 2 } : DStacks).toFun .rN [])
      .rA (dRep .rA rfl (n - 2 + 2)) = ({ sIn := w.map some, rA := n } : DStacks).toFun := by
    funext j; cases j <;> simp [DStacks.toFun, dRep, show n - 2 + 2 = n by omega]
  dsimp only at hm; rw [hmeq] at hm
  have hdupl : ∀ (m acc : ℕ) (v : DiagVar) (s : DStacks), s.rA = m → s.rN = acc → s.rA2 = acc →
      RunsTo (zakDiagFinTM2 k) (dCfg (some .chkDuplAtoN) v s)
        (dCfg (some .logEven) { v with tick := none, isP2 := true }
          { s with rA := 0, rN := acc + m, rA2 := acc + m }) (m + 1) := by
    intro m; induction m with
    | zero =>
      intro acc v s hA hN h2
      refine dStep_cfg _ _ _ _ _ _ ?_
      simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, hA, List.replicate_zero,
        List.head?_nil, List.tail_nil, decide_true, cond_true]
      congr 1; funext j; cases j <;> simp [DStacks.toFun, hN, h2]
    | succ m ih =>
      intro acc v s hA hN h2
      have hst : RunsTo (zakDiagFinTM2 k) (dCfg (some .chkDuplAtoN) v s)
          (dCfg (some .chkDuplAtoN) { v with tick := some () }
            { s with rA := m, rN := acc + 1, rA2 := acc + 1 }) 1 := by
        refine dStep_cfg (k := k) .chkDuplAtoN v s _ _ _ ?_
        simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, hA, List.replicate_succ,
          List.head?_cons, List.tail_cons, reduceCtorEq, decide_false, cond_false]
        congr 1; funext j; cases j <;> simp [DStacks.toFun, List.replicate_succ, hN, h2]
      have hrec := ih (acc + 1) { v with tick := some () }
        { s with rA := m, rN := acc + 1, rA2 := acc + 1 } rfl rfl rfl
      have hfin : { s with rA := 0, rN := acc + 1 + m, rA2 := acc + 1 + m } =
          { s with rA := 0, rN := acc + (m + 1), rA2 := acc + (m + 1) } := by congr 1 <;> omega
      rw [hfin] at hrec
      exact (hst.trans hrec).mono (by omega)
  have hd := hdupl n 0 { v1 with optB := some none, tick := none }
    { sIn := w.map some, rA := n } rfl rfl rfl
  simp only [Nat.zero_add] at hd
  obtain ⟨v', hv'p, hl2⟩ := log2_loop_runsTo k n (by omega) 0 true
    { v1 with optB := some none, tick := none, isP2 := true }
    ({ sIn := w.map some, rN := n, rA2 := n } : DStacks) rfl rfl rfl rfl rfl
  simp only [Bool.true_and, Nat.zero_add] at hv'p hl2
  exact ⟨v', hv'p, (((((h1.trans hsep).trans hp1).trans hp2).trans hm).trans hd).trans hl2 |>.mono (by omega)⟩

/-- Generic trailing-zeros / odd-part loop stopping on the `none` branch of `lOdd`. -/
private lemma fbTz_core_runsTo {k : ℕ} (lEven lOdd lPush lMove : DSt k)
    (src tmp dst : DiagK)
    (hs : diagΓ src = Unit) (ht : diagΓ tmp = Unit) (hd : diagΓ dst = Unit)
    (hst : src ≠ tmp) (hsd : src ≠ dst) (htd : tmp ≠ dst)
    (hEven : zakDiagProg k lEven =
      TM2.Stmt.pop src (fun v x => { v with tick := hs ▸ x })
        (TM2.Stmt.branch (fun v => decide (v.tick = none))
          (TM2.Stmt.goto (fun _ => lPush)) (TM2.Stmt.goto (fun _ => lOdd))))
    (hOdd_step : ∀ (v : DiagVar) (S : ∀ j : DiagK, List (diagΓ j)) (m tm : ℕ),
      S src = dRep src hs (m + 1) → S tmp = dRep tmp ht tm →
      RunsTo (zakDiagFinTM2 k) ⟨some lOdd, v, S⟩
        ⟨some lEven, { v with tick := some () },
          (Function.update (Function.update S src (dRep src hs m))
            tmp (dRep tmp ht (tm + 1)) : ∀ j, List (diagΓ j))⟩ 1)
    (hOdd_exit : ∀ (v : DiagVar) (S : ∀ j : DiagK, List (diagΓ j)),
      S src = [] →
      ∃ (lEx : DSt k) (v' : DiagVar) (S' : ∀ j, List (diagΓ j)),
        RunsTo (zakDiagFinTM2 k) ⟨some lOdd, v, S⟩ ⟨some lEx, v', S'⟩ 1 ∧
        v'.isP2 = v.isP2)
    (hPush : zakDiagProg k lPush =
      TM2.Stmt.push dst (fun _ => hd.symm ▸ ()) (TM2.Stmt.goto (fun _ => lMove)))
    (hMove : zakDiagProg k lMove = dMoveU tmp src ht hs lMove lEven) :
    ∀ (z : ℕ), 1 ≤ z →
    ∀ (acc : ℕ) (v : DiagVar) (S : ∀ j : DiagK, List (diagΓ j)),
      S src = dRep src hs z → S tmp = [] → S dst = dRep dst hd acc →
      ∃ (v' : DiagVar), v'.isP2 = v.isP2 ∧
        RunsTo (zakDiagFinTM2 k) ⟨some lEven, v, S⟩
          ⟨some lOdd, v',
            (Function.update (Function.update (Function.update S src [])
              tmp (dRep tmp ht (oddPart z))) dst (dRep dst hd (acc + trailingZeros z)) : ∀ j, List (diagΓ j))⟩
          (6 * z) := by
  have _ := hOdd_exit
  have hpairs : ∀ (q r tacc : ℕ) (v : DiagVar) (S : ∀ j : DiagK, List (diagΓ j)),
      S src = dRep src hs (2 * q + r) → S tmp = dRep tmp ht tacc →
      ∃ (v' : DiagVar), v'.isP2 = v.isP2 ∧
        RunsTo (zakDiagFinTM2 k) ⟨some lEven, v, S⟩
          ⟨some lEven, v',
            (Function.update (Function.update S src (dRep src hs r))
              tmp (dRep tmp ht (tacc + q)) : ∀ j, List (diagΓ j))⟩ (2 * q) := by
    intro q; induction q with
    | zero =>
      intro r tacc v S hS hT
      have heq : (Function.update (Function.update S src (dRep src hs r))
          tmp (dRep tmp ht (tacc + 0)) : ∀ j, List (diagΓ j)) = S := by
        funext j; by_cases hjt : j = tmp
        · subst hjt; simp [hT]
        · by_cases hjs : j = src
          · subst hjs; simp [hjt, hS]
          · simp [hjt, hjs]
      rw [heq]; exact ⟨v, rfl, RunsTo.refl _ _⟩
    | succ q ihq =>
      intro r tacc v S hS hT
      let S1 : ∀ j : DiagK, List (diagΓ j) := Function.update S src (dRep src hs (2 * q + r + 1))
      have h1 : RunsTo (zakDiagFinTM2 k) ⟨some lEven, v, S⟩
          ⟨some lOdd, { v with tick := some () }, S1⟩ 1 := by
        refine RunsTo.step ?_; rw [dStep_eq, hEven]
        have hcons : S src = (hs.symm ▸ ()) :: dRep src hs (2 * q + r + 1) := by
          rw [hS, show 2 * (q + 1) + r = (2 * q + r + 1) + 1 by omega, dRep_succ]
        simp only [TM2.stepAux, hcons, List.head?_cons, List.tail_cons, cast_opt_some_unit hs _,
          reduceCtorEq, decide_false, cond_false, S1]; rfl
      have h2 := hOdd_step { v with tick := some () } S1 (2 * q + r) tacc
        (by simp [S1]) (by simp [S1, hst.symm, hT])
      let S2 : ∀ j : DiagK, List (diagΓ j) :=
        Function.update (Function.update S src (dRep src hs (2 * q + r))) tmp (dRep tmp ht (tacc + 1))
      have hS2_eq : (Function.update (Function.update S1 src (dRep src hs (2 * q + r)))
          tmp (dRep tmp ht (tacc + 1)) : ∀ j, List (diagΓ j)) = S2 := by
        funext j; by_cases hjt : j = tmp
        · subst hjt; simp [S2]
        · by_cases hjs : j = src
          · subst hjs; simp [S2, hjt]
          · simp [S1, S2, hjt, hjs]
      rw [hS2_eq] at h2
      obtain ⟨v', hv'p, hrest⟩ := ihq r (tacc + 1) { v with tick := some () } S2
        (by simp [S2, hst]) (by simp [S2])
      have hup : (Function.update (Function.update S2 src (dRep src hs r))
            tmp (dRep tmp ht (tacc + 1 + q)) : ∀ j, List (diagΓ j)) =
          Function.update (Function.update S src (dRep src hs r))
            tmp (dRep tmp ht (tacc + (q + 1))) := by
        funext j; by_cases hjt : j = tmp
        · subst hjt; simp [show tacc + 1 + q = tacc + (q + 1) by omega]
        · by_cases hjs : j = src
          · subst hjs; simp [hjt]
          · simp [S2, hjt, hjs]
      rw [hup] at hrest
      exact ⟨v', hv'p, ((h1.trans h2).trans hrest).mono (by omega)⟩
  intro z; induction z using Nat.strongRecOn with
  | ind z ih =>
    intro hz acc v S hS hT hD
    obtain ⟨v1, hv1p, hpr⟩ := hpairs (z / 2) (z % 2) 0 v S
      (by rwa [show 2 * (z / 2) + z % 2 = z by omega]) (by rwa [dRep_zero])
    simp only [Nat.zero_add] at hpr
    let Sm : ∀ j : DiagK, List (diagΓ j) :=
      Function.update (Function.update S src (dRep src hs (z % 2))) tmp (dRep tmp ht (z / 2))
    by_cases hev : z % 2 = 0
    · have htz : trailingZeros z = trailingZeros (z / 2) + 1 := by
        conv_lhs => unfold trailingZeros
        simp [show z ≠ 0 by omega, hev]
      have hop : oddPart z = oddPart (z / 2) := by
        conv_lhs => unfold oddPart
        simp [show z ≠ 0 by omega, hev]
      have hs1 : RunsTo (zakDiagFinTM2 k) ⟨some lEven, v1, Sm⟩
          ⟨some lPush, { v1 with tick := none }, Sm⟩ 1 := by
        refine RunsTo.step ?_; rw [dStep_eq, hEven]
        have hnil : Sm src = [] := by simp [Sm, hst, hev, dRep_zero]
        simp only [TM2.stepAux, hnil, List.head?_nil, List.tail_nil, cast_opt_none_unit hs,
          decide_true, cond_true, upd_eq_self_of_nil Sm hnil]; rfl
      let Sp : ∀ j : DiagK, List (diagΓ j) := Function.update Sm dst (dRep dst hd (acc + 1))
      have hs2 : RunsTo (zakDiagFinTM2 k) ⟨some lPush, { v1 with tick := none }, Sm⟩
          ⟨some lMove, { v1 with tick := none }, Sp⟩ 1 := by
        refine RunsTo.step ?_; rw [dStep_eq, hPush]
        have hdst : Sm dst = dRep dst hd acc := by simp [Sm, htd.symm, hsd.symm, hD]
        simp only [TM2.stepAux, hdst, ← dRep_succ dst hd acc, Sp]; rfl
      have hmv := dMoveU_runsTo (k := k) lMove lEven tmp src ht hs hst.symm hMove
        (z / 2) 0 { v1 with tick := none } Sp
        (by simp [Sp, Sm, htd]) (by simp [Sp, Sm, hsd, hst, hev, dRep_zero])
      have hmeq : (Function.update (Function.update Sp tmp []) src (dRep src hs (z / 2 + 0)) : ∀ j, List (diagΓ j)) =
          Function.update (Function.update S src (dRep src hs (z / 2))) dst (dRep dst hd (acc + 1)) := by
        funext j; by_cases hjs : j = src
        · subst hjs; simp [hsd]
        · by_cases hjd : j = dst
          · subst hjd; simp [Sp, htd.symm, hsd.symm]
          · by_cases hjt : j = tmp
            · subst hjt; simp [hT, hjs, hjd]
            · simp [Sp, Sm, hjs, hjd, hjt]
      rw [hmeq] at hmv
      let Snext : ∀ j : DiagK, List (diagΓ j) :=
        Function.update (Function.update S src (dRep src hs (z / 2))) dst (dRep dst hd (acc + 1))
      obtain ⟨v', hv'p, hrec⟩ := ih (z / 2) (Nat.div_lt_self (by omega) (by decide)) (by omega)
        (acc + 1) { v1 with tick := none } Snext
        (by simp [Snext, hsd]) (by dsimp only [Snext]; rw [Function.update_of_ne htd, Function.update_of_ne hst.symm, hT]) (by simp [Snext])
      have hfin : (Function.update (Function.update (Function.update Snext src [])
            tmp (dRep tmp ht (oddPart (z / 2)))) dst (dRep dst hd (acc + 1 + trailingZeros (z / 2))) : ∀ j, List (diagΓ j)) =
          Function.update (Function.update (Function.update S src [])
            tmp (dRep tmp ht (oddPart z))) dst (dRep dst hd (acc + trailingZeros z)) := by
        funext j; by_cases hjd : j = dst
        · subst hjd; simp [htz, show acc + 1 + trailingZeros (z / 2) = acc + (trailingZeros (z / 2) + 1) by omega]
        · by_cases hjt : j = tmp
          · subst hjt; simp [hop, hjd]
          · by_cases hjs : j = src
            · subst hjs; simp [hjd, hjt]
            · simp [Snext, hjd, hjt, hjs]
      rw [hfin] at hrec
      exact ⟨v', hv'p.trans hv1p, (((hpr.trans hs1).trans hs2).trans hmv).trans hrec |>.mono (by omega)⟩
    · have hmod1 : z % 2 = 1 := by omega
      have htz : trailingZeros z = 0 := by
        conv_lhs => unfold trailingZeros
        simp [show z ≠ 0 by omega, hev]
      have hop : oddPart z = z / 2 := by
        conv_lhs => unfold oddPart
        simp [show z ≠ 0 by omega, hev]
      have hs1 : RunsTo (zakDiagFinTM2 k) ⟨some lEven, v1, Sm⟩
          ⟨some lOdd, { v1 with tick := some () },
            (Function.update (Function.update (Function.update S src [])
              tmp (dRep tmp ht (oddPart z))) dst (dRep dst hd (acc + trailingZeros z)) : ∀ j, List (diagΓ j))⟩ 1 := by
        refine RunsTo.step ?_; rw [dStep_eq, hEven]
        have hcons : Sm src = (hs.symm ▸ ()) :: [] := by
          simp [Sm, hst, hmod1, dRep_succ, dRep_zero]
        simp only [TM2.stepAux, hcons, List.head?_cons, List.tail_cons, cast_opt_some_unit hs _,
          reduceCtorEq, decide_false, cond_false]
        apply congrArg some; congr 1; funext j
        by_cases hjd : j = dst
        · subst hjd; simp [htz, Sm, hsd.symm, htd.symm, hD]
        · by_cases hjt : j = tmp
          · subst hjt; simp [Sm, hop, htd, hst.symm]
          · by_cases hjs : j = src
            · subst hjs; simp [hjd, hjt]
            · simp [Sm, hjd, hjt, hjs]
      exact ⟨{ v1 with tick := some () }, hv1p, (hpr.trans hs1).mono (by omega)⟩

/-- Decode `(m, c, b) = decodeTripleBits i` in `findBlock` (`fbAdd1I .. fbSetCap`). -/
private lemma fbDecode_runsTo (k : ℕ) (v : DiagVar) (s : DStacks)
    (hA : s.rA = 0) (hA2 : s.rA2 = 0) (hM : s.rM = 0) (hC : s.rC = 0) (hB : s.rB = 0) :
    let (m, c, b) := decodeTripleBits s.rI
    ∃ (v' : DiagVar), v'.isP2 = v.isP2 ∧
      RunsTo (zakDiagFinTM2 k) (dCfg (some .fbAdd1I) v s)
        (dCfg (some .fbSetCap) v' { s with rM := m, rC := c, rB := b, rA := 1 })
        (16 * s.rI + 24) := by
  dsimp only [decodeTripleBits]
  let i := s.rI
  let r := oddPart (i + 1)
  have h1 : RunsTo (zakDiagFinTM2 k) (dCfg (some .fbAdd1I) v s)
      (dCfg (some .fbCopyI) v { s with rA := 1 }) 1 := by
    refine dStep_cfg _ _ _ _ _ _ ?_
    simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, hA]
    congr 1; funext j; cases j <;> simp [DStacks.toFun]
  have h2 := dDuplU_runsTo (k := k) .fbCopyI .fbRestI .rI .rA .rA2 rfl rfl rfl
    (by decide) (by decide) (by decide) rfl i 1 0 v ({ s with rA := 1 } : DStacks).toFun rfl rfl (by simp [DStacks.toFun, dRep, hA2])
  have h2eq : (Function.update (Function.update (Function.update ({ s with rA := 1 } : DStacks).toFun .rI [])
      .rA (dRep .rA rfl (i + 1))) .rA2 (dRep .rA2 rfl (i + 0)) : ∀ j, List (diagΓ j)) =
      ({ s with rI := 0, rA := i + 1, rA2 := i } : DStacks).toFun := by
    funext j; cases j <;> simp [DStacks.toFun, dRep, hA2]
  rw [h2eq] at h2
  have h3 := dMoveU_runsTo (k := k) .fbRestI .fbTz1Even .rA2 .rI rfl rfl (by decide) rfl
    i 0 { v with tick := none } { s with rI := 0, rA := i + 1, rA2 := i }.toFun rfl rfl
  have h3eq : (Function.update (Function.update ({ s with rI := 0, rA := i + 1, rA2 := i } : DStacks).toFun .rA2 [])
      .rI (dRep .rI rfl (i + 0)) : ∀ j, List (diagΓ j)) =
      ({ s with rI := i, rA := i + 1 } : DStacks).toFun := by
    funext j; cases j <;> simp [DStacks.toFun, dRep, i, hA2]
  dsimp only at h3; rw [h3eq] at h3
  obtain ⟨v1, hv1p, htz1⟩ := fbTz_core_runsTo (k := k) .fbTz1Even .fbTz1Odd .fbTz1PushM .fbTz1MoveQ
    .rA .rA2 .rM rfl rfl rfl (by decide) (by decide) (by decide) rfl
    (fun w S m tm hS hT => RunsTo.step ((dStep_eq (k := k) .fbTz1Odd w S).trans (congrArg some (by
      simp only [zakDiagProg, TM2.stepAux, hS, dRep_succ, List.head?_cons, List.tail_cons,
        reduceCtorEq, decide_false, cond_false, Function.update_of_ne (by decide : DiagK.rA2 ≠ DiagK.rA), hT]
      congr 1))))
    (fun w S hnil => ⟨.fbTz2Even, { w with tick := none }, Function.update S .rA2 (() :: S .rA2),
      RunsTo.step ((dStep_eq (k := k) .fbTz1Odd w S).trans (by simp [zakDiagProg, TM2.stepAux, hnil, upd_eq_self_of_nil S hnil]; rfl)), rfl⟩)
    rfl rfl (i + 1) (by omega) 0 { v with tick := none } ({ s with rI := i, rA := i + 1 } : DStacks).toFun rfl (by simp [DStacks.toFun, hA2]) (by simp [DStacks.toFun, dRep, hM])
  have htz1_eq : (Function.update (Function.update (Function.update ({ s with rI := i, rA := i + 1 } : DStacks).toFun .rA [])
      .rA2 (dRep .rA2 rfl r)) .rM (dRep .rM rfl (0 + trailingZeros (i + 1))) : ∀ j, List (diagΓ j)) =
      ({ s with rA2 := r, rM := trailingZeros (i + 1) } : DStacks).toFun := by
    funext j; cases j <;> simp [DStacks.toFun, dRep, i, r, hM, hA]
  rw [htz1_eq] at htz1
  have hex1 : RunsTo (zakDiagFinTM2 k)
      (dCfg (some .fbTz1Odd) v1 { s with rA2 := r, rM := trailingZeros (i + 1) })
      (dCfg (some .fbTz2Even) { v1 with tick := none }
        { s with rA2 := r + 1, rM := trailingZeros (i + 1) }) 1 := by
    refine dStep_cfg _ _ _ _ _ _ ?_
    simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, hA, List.replicate_zero,
      List.head?_nil, List.tail_nil, decide_true, cond_true]
    congr 1; funext j; cases j <;> simp [DStacks.toFun, List.replicate_succ]
  obtain ⟨v2, hv2p, htz2⟩ := fbTz_core_runsTo (k := k) .fbTz2Even .fbTz2Odd .fbTz2PushC .fbTz2MoveQ
    .rA2 .rB .rC rfl rfl rfl (by decide) (by decide) (by decide) rfl
    (fun w S m tm hS hT => RunsTo.step ((dStep_eq (k := k) .fbTz2Odd w S).trans (congrArg some (by
      simp only [zakDiagProg, TM2.stepAux, hS, dRep_succ, List.head?_cons, List.tail_cons,
        reduceCtorEq, decide_false, cond_false, Function.update_of_ne (by decide : DiagK.rB ≠ DiagK.rA2), hT]
      congr 1))))
    (fun w S hnil => ⟨.fbSetCap, { w with tick := none }, Function.update S .rA (() :: S .rA),
      RunsTo.step ((dStep_eq (k := k) .fbTz2Odd w S).trans (by simp [zakDiagProg, TM2.stepAux, hnil, upd_eq_self_of_nil S hnil]; rfl)), rfl⟩)
    rfl rfl (r + 1) (by omega) 0 { v1 with tick := none }
    ({ s with rA2 := r + 1, rM := trailingZeros (i + 1) } : DStacks).toFun rfl (by simp [DStacks.toFun, hB]) (by simp [DStacks.toFun, dRep, hC])
  have htz2_eq : (Function.update (Function.update (Function.update ({ s with rA2 := r + 1, rM := trailingZeros (i + 1) } : DStacks).toFun .rA2 [])
      .rB (dRep .rB rfl (oddPart (r + 1)))) .rC (dRep .rC rfl (0 + trailingZeros (r + 1))) : ∀ j, List (diagΓ j)) =
      ({ s with rM := trailingZeros (i + 1), rC := trailingZeros (r + 1), rB := oddPart (r + 1) } : DStacks).toFun := by
    funext j; cases j <;> simp [DStacks.toFun, dRep, hC, hB, hA2]
  rw [htz2_eq] at htz2
  have hex2 : RunsTo (zakDiagFinTM2 k)
      (dCfg (some .fbTz2Odd) v2
        { s with rM := trailingZeros (i + 1), rC := trailingZeros (r + 1), rB := oddPart (r + 1) })
      (dCfg (some .fbSetCap) { v2 with tick := none }
        { s with rM := trailingZeros (i + 1), rC := trailingZeros (r + 1), rB := oddPart (r + 1), rA := 1 }) 1 := by
    refine dStep_cfg _ _ _ _ _ _ ?_
    simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, hA, hA2, List.replicate_zero,
      List.head?_nil, List.tail_nil, decide_true, cond_true]
    congr 1; funext j; cases j <;> simp [DStacks.toFun, List.replicate_succ]
  have hr_le : 2 * r ≤ i + 1 := by
    have := oddPart_le (i + 1); omega
  refine ⟨{ v2 with tick := none }, hv2p.trans hv1p,
    (((((h1.trans h2).trans h3).trans htz1).trans hex1).trans htz2).trans hex2 |>.mono (by omega)⟩

/-- `fbSetCap .. fbClearCapRem`: sets `rA3 := min lo (L + 1)`, clears `rA`, preserves `rLo, rLog`. -/
private lemma fbCap_runsTo (k : ℕ) (v : DiagVar) (s : DStacks)
    (hA : s.rA = 1) (hA3 : s.rA3 = 0) (hA5 : s.rA5 = 0) :
    ∃ (v' : DiagVar), v'.isP2 = v.isP2 ∧
      RunsTo (zakDiagFinTM2 k) (dCfg (some .fbSetCap) v s)
        (dCfg (some .fbPowInit) v' { s with rA := 0, rA3 := min s.rLo (s.rLog + 1) })
        (3 * s.rLog + 2 * s.rLo + 10) := by
  let L := s.rLog; let lo := s.rLo
  have h1 := dDuplU_runsTo (k := k) .fbSetCap .fbRestLogCap .rLog .rA .rA5 rfl rfl rfl
    (by decide) (by decide) (by decide) rfl L 1 0 v s.toFun rfl (by simp [DStacks.toFun, dRep, hA]) (by simp [DStacks.toFun, dRep, hA5])
  have h1eq : (Function.update (Function.update (Function.update s.toFun .rLog [])
      .rA (dRep .rA rfl (L + 1))) .rA5 (dRep .rA5 rfl (L + 0)) : ∀ j, List (diagΓ j)) =
      ({ s with rLog := 0, rA := L + 1, rA5 := L } : DStacks).toFun := by
    funext j; cases j <;> simp [DStacks.toFun, dRep, L]
  rw [h1eq] at h1
  have h2 := dMoveU_runsTo (k := k) .fbRestLogCap .fbCapLo .rA5 .rLog rfl rfl (by decide) rfl
    L 0 { v with tick := none } { s with rLog := 0, rA := L + 1, rA5 := L }.toFun rfl rfl
  have h2eq : (Function.update (Function.update ({ s with rLog := 0, rA := L + 1, rA5 := L } : DStacks).toFun .rA5 [])
      .rLog (dRep .rLog rfl (L + 0)) : ∀ j, List (diagΓ j)) =
      ({ s with rA := L + 1 } : DStacks).toFun := by
    funext j; cases j <;> simp [DStacks.toFun, dRep, L, hA5]
  rw [h2eq] at h2
  have h3 := dAddTruncDuplU_runsTo (k := k) .fbCapLo .fbRestLoCap .rLo .rA5 .rA3 .rA rfl rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    lo 0 0 (L + 1) { v with tick := none } ({ s with rA := L + 1 } : DStacks).toFun rfl (by simp [DStacks.toFun, dRep, hA5]) (by simp [DStacks.toFun, dRep, hA3]) rfl
  have h3eq : (Function.update (Function.update (Function.update (Function.update ({ s with rA := L + 1 } : DStacks).toFun .rLo [])
      .rA5 (dRep .rA5 rfl (lo + 0))) .rA3 (dRep .rA3 rfl (min lo (L + 1) + 0)))
      .rA (dRep .rA rfl (L + 1 - min lo (L + 1))) : ∀ j, List (diagΓ j)) =
      ({ s with rLo := 0, rA5 := lo, rA3 := min lo (L + 1), rA := L + 1 - min lo (L + 1) } : DStacks).toFun := by
    funext j; cases j <;> simp [DStacks.toFun, dRep, lo, hA5]
  dsimp only at h3; rw [h3eq] at h3
  have h4 := dMoveU_runsTo (k := k) .fbRestLoCap .fbClearCapRem .rA5 .rLo rfl rfl (by decide) rfl
    lo 0 { v with tick := none }
    { s with rLo := 0, rA5 := lo, rA3 := min lo (L + 1), rA := L + 1 - min lo (L + 1) }.toFun rfl rfl
  have h4eq : (Function.update (Function.update ({ s with rLo := 0, rA5 := lo, rA3 := min lo (L + 1), rA := L + 1 - min lo (L + 1) } : DStacks).toFun .rA5 [])
      .rLo (dRep .rLo rfl (lo + 0)) : ∀ j, List (diagΓ j)) =
      ({ s with rA3 := min lo (L + 1), rA := L + 1 - min lo (L + 1) } : DStacks).toFun := by
    funext j; cases j <;> simp [DStacks.toFun, dRep, lo, hA5]
  dsimp only at h4; rw [h4eq] at h4
  have h5 := dClearU_runsTo (k := k) .fbClearCapRem .fbPowInit .rA rfl rfl
    (L + 1 - min lo (L + 1)) { v with tick := none }
    { s with rA3 := min lo (L + 1), rA := L + 1 - min lo (L + 1) }.toFun rfl
  have h5eq : (Function.update ({ s with rA3 := min lo (L + 1), rA := L + 1 - min lo (L + 1) } : DStacks).toFun .rA [] : ∀ j, List (diagΓ j)) =
      ({ s with rA := 0, rA3 := min lo (L + 1) } : DStacks).toFun := by
    funext j; cases j <;> simp [DStacks.toFun]
  dsimp only at h5; rw [h5eq] at h5
  exact ⟨{ v with tick := none }, rfl, ((((h1.trans h2).trans h3).trans h4).trans h5).mono (by omega)⟩

/-- Generic saturated multiplication inner loop (`fbPowOuter` and `fbMulCOuter`). -/
private lemma fbMulLoop_runsTo {k : ℕ} (lpOuter lpInner lpRest lpExit : DSt k)
    (ctr base acc slack save : DiagK)
    (hc : diagΓ ctr = Unit) (hb : diagΓ base = Unit) (ha : diagΓ acc = Unit)
    (hsl : diagΓ slack = Unit) (hsv : diagΓ save = Unit)
    (h1 : ctr ≠ base) (h2 : ctr ≠ acc) (h3 : ctr ≠ slack) (h4 : ctr ≠ save)
    (h5 : base ≠ save) (h6 : base ≠ acc) (h7 : base ≠ slack)
    (h8 : save ≠ acc) (h9 : save ≠ slack) (h10 : acc ≠ slack)
    (hOuter : zakDiagProg k lpOuter =
      TM2.Stmt.pop ctr (fun v x => { v with tick := hc ▸ x })
        (TM2.Stmt.branch (fun v => decide (v.tick = none))
          (TM2.Stmt.goto (fun _ => lpExit)) (TM2.Stmt.goto (fun _ => lpInner))))
    (hInner : zakDiagProg k lpInner = dAddTruncDuplU base save acc slack hb hsv ha hsl lpInner lpRest)
    (hRest : zakDiagProg k lpRest = dMoveU save base hsv hb lpRest lpOuter) :
    ∀ (m bv av slv : ℕ) (v : DiagVar) (S : ∀ j : DiagK, List (diagΓ j)),
      S ctr = dRep ctr hc m → S base = dRep base hb bv →
      S acc = dRep acc ha av → S slack = dRep slack hsl slv → S save = [] →
      RunsTo (zakDiagFinTM2 k) ⟨some lpOuter, v, S⟩
        ⟨some lpExit, { v with tick := none },
          (Function.update (Function.update (Function.update S ctr [])
            acc (dRep acc ha (min (m * bv) slv + av)))
            slack (dRep slack hsl (slv - min (m * bv) slv)) : ∀ j, List (diagΓ j))⟩
        (m * (2 * bv + 3) + 1) := by
  intro m; induction m with
  | zero =>
    intro bv av slv v S hC hB hA hSl hSv
    refine (RunsTo.step ((dStep_eq (k := k) lpOuter v S).trans (congrArg some ?_))).mono (by simp); rw [hOuter]
    have hnil : S ctr = [] := hC.trans (dRep_zero ctr hc)
    simp only [TM2.stepAux, hnil, List.head?_nil, List.tail_nil, cast_opt_none_unit hc,
      decide_true, cond_true, Nat.zero_mul, Nat.zero_min, Nat.zero_add, Nat.sub_zero]
    congr 1; funext j
    by_cases jsl : j = slack
    · subst jsl; simp [hSl, h3.symm]
    · by_cases ja : j = acc
      · subst ja; simp [jsl, hA, h2.symm]
      · by_cases jc : j = ctr
        · subst jc; simp [jsl, ja]
        · simp [jsl, ja, jc]
  | succ m ih =>
    intro bv av slv v S hC hB hA hSl hSv
    let S1 : ∀ j, List (diagΓ j) := Function.update S ctr (dRep ctr hc m)
    have hst : RunsTo (zakDiagFinTM2 k) ⟨some lpOuter, v, S⟩
        ⟨some lpInner, { v with tick := some () }, S1⟩ 1 := by
      refine (RunsTo.step ((dStep_eq (k := k) lpOuter v S).trans (congrArg some ?_))).mono (by simp); rw [hOuter]
      have hcons : S ctr = (hc.symm ▸ ()) :: dRep ctr hc m := hC.trans (dRep_succ ctr hc m)
      simp only [TM2.stepAux, hcons, List.head?_cons, List.tail_cons, cast_opt_some_unit hc _,
        reduceCtorEq, decide_false, cond_false, S1]; rfl
    have hadd := dAddTruncDuplU_runsTo (k := k) lpInner lpRest base save acc slack hb hsv ha hsl
      h5 h6 h7 h8 h9 h10 hInner bv 0 av slv { v with tick := some () } S1
      (by simp [S1, h1.symm, hB]) (by dsimp only [S1]; rw [Function.update_of_ne h4.symm, hSv, dRep_zero])
      (by simp [S1, h2.symm, hA]) (by simp [S1, h3.symm, hSl])
    let S2 : ∀ j, List (diagΓ j) :=
      Function.update (Function.update (Function.update (Function.update S1 base [])
        save (dRep save hsv bv)) acc (dRep acc ha (min bv slv + av)))
        slack (dRep slack hsl (slv - min bv slv))
    have hS2_eq : (Function.update (Function.update (Function.update (Function.update S1 base [])
        save (dRep save hsv (bv + 0))) acc (dRep acc ha (min bv slv + av)))
        slack (dRep slack hsl (slv - min bv slv)) : ∀ j, List (diagΓ j)) = S2 := by simp [S2]
    dsimp only at hadd; rw [hS2_eq] at hadd
    have hmv := dMoveU_runsTo (k := k) lpRest lpOuter save base hsv hb h5.symm hRest
      bv 0 { v with tick := none } S2 (by dsimp only [S2]; rw [Function.update_of_ne h9, Function.update_of_ne h8, Function.update_self]) (by dsimp only [S2, S1]; rw [Function.update_of_ne h7, Function.update_of_ne h6, Function.update_of_ne h5, Function.update_self]; exact (dRep_zero base hb).symm)
    let S3 : ∀ j, List (diagΓ j) :=
      Function.update (Function.update (Function.update S1 acc (dRep acc ha (min bv slv + av)))
        slack (dRep slack hsl (slv - min bv slv))) base (dRep base hb bv)
    have hS3_eq : (Function.update (Function.update S2 save []) base (dRep base hb (bv + 0)) : ∀ j, List (diagΓ j)) = S3 := by
      funext j
      by_cases jb : j = base
      · subst jb; simp [S3]
      · by_cases jsv : j = save
        · subst jsv; simp [S3, S1, jb, h8, h9, h4.symm, hSv]
        · by_cases jsl : j = slack
          · subst jsl; simp [S2, S3, jb, jsv]
          · by_cases ja : j = acc
            · subst ja; simp [S2, S3, jb, jsv, jsl]
            · simp [S2, S3, jb, jsv, jsl, ja]
    dsimp only at hmv; rw [hS3_eq] at hmv
    have hrec := ih bv (min bv slv + av) (slv - min bv slv) { v with tick := none } S3
      (by simp [S3, S1, h1, h2, h3]) (by simp [S3])
      (by simp [S3, h6.symm, h10]) (by simp [S3, h7.symm])
      (by simp [S3, S1, h5.symm, h9, h8, h4.symm, hSv])
    have hmin_eq : min (m * bv) (slv - min bv slv) + (min bv slv + av) = min ((m + 1) * bv) slv + av := by
      rw [show (m + 1) * bv = m * bv + bv by ring]; omega
    have hsub_eq : slv - min bv slv - min (m * bv) (slv - min bv slv) = slv - min ((m + 1) * bv) slv := by
      rw [show (m + 1) * bv = m * bv + bv by ring]; omega
    have hup : (Function.update (Function.update (Function.update S3 ctr [])
          acc (dRep acc ha (min (m * bv) (slv - min bv slv) + (min bv slv + av))))
          slack (dRep slack hsl (slv - min bv slv - min (m * bv) (slv - min bv slv))) : ∀ j, List (diagΓ j)) =
        Function.update (Function.update (Function.update S ctr [])
          acc (dRep acc ha (min ((m + 1) * bv) slv + av)))
          slack (dRep slack hsl (slv - min ((m + 1) * bv) slv)) := by
      funext j
      by_cases jsl : j = slack
      · subst jsl; simp [hsub_eq]
      · by_cases ja : j = acc
        · subst ja; simp [jsl, hmin_eq]
        · by_cases jc : j = ctr
          · subst jc; simp [jsl, ja]
          · by_cases jb : j = base
            · subst jb; simp [S3, jsl, ja, jc, hB]
            · simp [S3, S1, jsl, ja, jc, jb]
    dsimp only at hrec; rw [hup] at hrec
    exact (((hst.trans hadd).trans hmv).trans hrec).mono (by nlinarith)

/-- `fbPowInit .. fbMulCClearSlack`: computes `rT := min (lo ^ k) (L + 1)`. -/
private lemma fbPow_runsTo (k : ℕ) (hk : 1 ≤ k) (v : DiagVar) (s : DStacks)
    (hT : s.rT = 0) (hA2 : s.rA2 = 0) (hA5 : s.rA5 = 0) (hA3 : s.rA3 = min s.rLo (s.rLog + 1)) :
    ∃ (v' : DiagVar) (s4 : ℕ), v'.isP2 = v.isP2 ∧ s4 ≤ s.rLog + 1 ∧
      RunsTo (zakDiagFinTM2 k) (dCfg (some .fbPowInit) v s)
        (dCfg (some .fbMulCClearSlack) v'
          { s with rT := min (s.rLo ^ k) (s.rLog + 1), rA4 := s4 })
        (s.rA4 + k * (4 * (s.rLog + 1) ^ 2 + 13 * (s.rLog + 1) + 20) + 2) := by
  let L := s.rLog; let cap := L + 1; let lo := s.rLo
  have hbase_le : s.rA3 ≤ cap := by omega
  have hround : ∀ (r : Fin k) (cur sl0 : ℕ) (w : DiagVar) (t : DStacks),
      t.rT = cur → cur ≤ cap → t.rA4 = sl0 → t.rA2 = 0 → t.rA5 = 0 → t.rA3 = min lo cap → t.rLog = L →
      ∃ w' sl1, w'.isP2 = w.isP2 ∧ sl1 ≤ cap ∧
        RunsTo (zakDiagFinTM2 k) (dCfg (some (.fbPowClearSlack r)) w t)
          (dCfg (some (if h : r.val + 1 < k then .fbPowClearSlack ⟨r.val + 1, h⟩ else .fbMulCClearSlack)) w'
            { t with rT := min (cur * min lo cap) cap, rA4 := sl1 })
          (sl0 + 4 * cap ^ 2 + 12 * cap + 20) := by
    intro r cur sl0 w t htT hcur ht4 ht2 ht5 ht3 htL
    have h1 := dClearPushSelfU_runsTo (.fbPowClearSlack r) (.fbPowFillSlack r) .rA4 rfl rfl
      sl0 w t.toFun (by simp [DStacks.toFun, dRep, ht4])
    have h1eq : (Function.update t.toFun .rA4 (dRep .rA4 rfl 1) : ∀ j, List (diagΓ j)) =
        ({ t with rA4 := 1 } : DStacks).toFun := by
      funext j; cases j <;> simp [DStacks.toFun, dRep]
    rw [h1eq] at h1
    have h2 := dDuplU_runsTo (.fbPowFillSlack r) (.fbPowRestLog r) .rLog .rA4 .rA5 rfl rfl rfl
      (by decide) (by decide) (by decide) rfl L 1 0 { w with tick := none }
      ({ t with rA4 := 1 } : DStacks).toFun (by simp [DStacks.toFun, dRep, htL]) rfl (by simp [DStacks.toFun, dRep, ht5])
    have h2eq : (Function.update (Function.update (Function.update ({ t with rA4 := 1 } : DStacks).toFun .rLog [])
        .rA4 (dRep .rA4 rfl (L + 1))) .rA5 (dRep .rA5 rfl (L + 0)) : ∀ j, List (diagΓ j)) =
        ({ t with rLog := 0, rA4 := cap, rA5 := L } : DStacks).toFun := by
      funext j; cases j <;> simp [DStacks.toFun, dRep, cap, L]
    rw [h2eq] at h2
    have h3 := dMoveU_runsTo (.fbPowRestLog r) (.fbPowOuter r) .rA5 .rLog rfl rfl (by decide) rfl
      L 0 { w with tick := none } ({ t with rLog := 0, rA4 := cap, rA5 := L } : DStacks).toFun rfl rfl
    have h3eq : (Function.update (Function.update ({ t with rLog := 0, rA4 := cap, rA5 := L } : DStacks).toFun .rA5 [])
        .rLog (dRep .rLog rfl (L + 0)) : ∀ j, List (diagΓ j)) =
        ({ t with rA4 := cap } : DStacks).toFun := by
      funext j; cases j <;> simp [DStacks.toFun, dRep, htL, ht5]
    dsimp only at h3; rw [h3eq] at h3
    have h4 := fbMulLoop_runsTo (.fbPowOuter r) (.fbPowInner r) (.fbPowRestBase r) (.fbPowMove r)
      .rT .rA3 .rA2 .rA4 .rA5 rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
      cur (min lo cap) 0 cap { w with tick := none }
      ({ t with rA4 := cap } : DStacks).toFun (by simp [DStacks.toFun, dRep, htT]) (by simp [DStacks.toFun, dRep, ht3]) (by simp [DStacks.toFun, dRep, ht2]) rfl (by simp [DStacks.toFun, ht5])
    have h4eq : (Function.update (Function.update (Function.update ({ t with rA4 := cap } : DStacks).toFun .rT [])
        .rA2 (dRep .rA2 rfl (min (cur * min lo cap) cap + 0)))
        .rA4 (dRep .rA4 rfl (cap - min (cur * min lo cap) cap)) : ∀ j, List (diagΓ j)) =
        ({ t with rT := 0, rA2 := min (cur * min lo cap) cap, rA4 := cap - min (cur * min lo cap) cap } : DStacks).toFun := by
      funext j; cases j <;> simp [DStacks.toFun, dRep]
    dsimp only at h4; rw [h4eq] at h4
    have h5 := dMoveU_runsTo (.fbPowMove r)
      (if h : r.val + 1 < k then .fbPowClearSlack ⟨r.val + 1, h⟩ else .fbMulCClearSlack)
      .rA2 .rT rfl rfl (by decide) rfl
      (min (cur * min lo cap) cap) 0 { w with tick := none }
      ({ t with rT := 0, rA2 := min (cur * min lo cap) cap, rA4 := cap - min (cur * min lo cap) cap } : DStacks).toFun
      rfl rfl
    have h5eq : (Function.update (Function.update
        ({ t with rT := 0, rA2 := min (cur * min lo cap) cap, rA4 := cap - min (cur * min lo cap) cap } : DStacks).toFun .rA2 [])
        .rT (dRep .rT rfl (min (cur * min lo cap) cap + 0)) : ∀ j, List (diagΓ j)) =
        ({ t with rT := min (cur * min lo cap) cap, rA4 := cap - min (cur * min lo cap) cap } : DStacks).toFun := by
      funext j; cases j <;> simp [DStacks.toFun, dRep, ht2]
    dsimp only at h5; rw [h5eq] at h5
    refine ⟨{ w with tick := none }, cap - min (cur * min lo cap) cap, rfl, Nat.sub_le _ _,
      ((((h1.trans h2).trans h3).trans h4).trans h5).mono ?_⟩
    have hbl : min lo cap ≤ cap := Nat.min_le_right _ _
    have hm1 : cur * (2 * min lo cap + 3) ≤ cap * (2 * cap + 3) := by nlinarith
    have hm2 : min (cur * min lo cap) cap ≤ cap := Nat.min_le_right _ _
    have hLeq : L + 1 = cap := rfl
    nlinarith
  have hiter : ∀ (rem idx : ℕ), k - idx = rem → idx ≤ k →
      ∀ (sl0 : ℕ) (w : DiagVar), sl0 ≤ (if idx = 0 then s.rA4 else cap) →
      ∃ w' sl1, w'.isP2 = w.isP2 ∧ sl1 ≤ cap ∧
        RunsTo (zakDiagFinTM2 k)
          (dCfg (some (if h : idx < k then .fbPowClearSlack ⟨idx, h⟩ else .fbMulCClearSlack)) w
            { s with rT := powSat cap lo idx, rA4 := sl0 })
          (dCfg (some .fbMulCClearSlack) w'
            { s with rT := powSat cap lo k, rA4 := sl1 })
          (sl0 + rem * (4 * cap ^ 2 + 13 * cap + 20)) := by
    intro rem; induction rem with
    | zero =>
      intro idx hrem hle sl0 w hsl0
      have hidx : idx = k := by omega
      subst idx
      simp only [lt_self_iff_false, ↓reduceDIte, Nat.zero_mul, Nat.add_zero]
      have hk0 : k ≠ 0 := by omega
      rw [if_neg hk0] at hsl0
      exact ⟨w, sl0, rfl, hsl0, (RunsTo.refl _ _).mono (Nat.zero_le _)⟩
    | succ rem ih =>
      intro idx hrem hle sl0 w _
      have hlt : idx < k := by omega
      have hcur_le : powSat cap lo idx ≤ cap := by rw [powSat_eq]; exact Nat.min_le_right _ _
      obtain ⟨w1, sl1, hw1p, hsl1, hr⟩ := hround ⟨idx, hlt⟩ (powSat cap lo idx) sl0 w
        { s with rT := powSat cap lo idx, rA4 := sl0 } rfl hcur_le rfl hA2 hA5 hA3 rfl
      have hnext_eq : { ({ s with rT := powSat cap lo idx, rA4 := sl0 } : DStacks) with
          rT := min (powSat cap lo idx * min lo cap) cap, rA4 := sl1 } =
          { s with rT := powSat cap lo (idx + 1), rA4 := sl1 } := rfl
      rw [hnext_eq] at hr
      obtain ⟨w2, sl2, hw2p, hsl2, hrec⟩ := ih (idx + 1) (by omega) (by omega) sl1 w1
        (by simp [hsl1])
      simp only [hlt, ↓reduceDIte]
      have hsl1_le : sl1 ≤ cap := hsl1
      refine ⟨w2, sl2, hw2p.trans hw1p, hsl2, (hr.trans hrec).mono ?_⟩
      by_cases hr0 : rem = 0
      · subst hr0; omega
      · nlinarith
  have hinit : RunsTo (zakDiagFinTM2 k) (dCfg (some .fbPowInit) v s)
      (dCfg (some (if h : 0 < k then .fbPowClearSlack ⟨0, h⟩ else .fbMulCClearSlack)) v
        { s with rT := 1 }) 1 := by
    refine dStep_cfg _ _ _ _ _ _ ?_
    simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, hT]
    congr 1; funext j; cases j <;> simp [DStacks.toFun]
  have h1_eq : (1 : ℕ) = powSat cap lo 0 := by simp [powSat]; omega
  rw [h1_eq] at hinit
  have hkpos : 0 < k := by omega
  obtain ⟨v', s4, hv'p, hs4, hloop⟩ := hiter k 0 (by omega) (by omega) s.rA4 v (by simp)
  rw [dif_pos hkpos] at hinit hloop
  have hpk : powSat cap lo k = min (lo ^ k) cap := powSat_eq cap lo k
  rw [hpk] at hloop
  have hcap_eq : cap = s.rLog + 1 := rfl
  rw [hcap_eq] at hloop
  exact ⟨v', s4, hv'p, hs4, (hinit.trans hloop).mono (by omega)⟩

/-- `fbMulCClearSlack .. fbEClearSlack`: computes `rT := min (c * rT) (L + 1)`, preserves `rC`. -/
private lemma fbMulC_runsTo (k : ℕ) (v : DiagVar) (s : DStacks)
    (hT : s.rT ≤ s.rLog + 1) (hA : s.rA = 0) (hA2 : s.rA2 = 0) (hA5 : s.rA5 = 0) :
    ∃ (v' : DiagVar) (s4 : ℕ), v'.isP2 = v.isP2 ∧ s4 ≤ s.rLog + 1 ∧
      RunsTo (zakDiagFinTM2 k) (dCfg (some .fbMulCClearSlack) v s)
        (dCfg (some .fbEClearSlack) v'
          { s with rT := min (s.rC * s.rT) (s.rLog + 1), rA4 := s4 })
        (s.rA4 + (s.rC + 1) * (2 * (s.rLog + 1) + 4) + 2 * (s.rLog + 1) + 20) := by
  let L := s.rLog; let cap := L + 1; let c := s.rC; let T := s.rT
  have h1 := dClearPushSelfU_runsTo (k := k) .fbMulCClearSlack .fbMulCFillSlack .rA4 rfl rfl s.rA4 v s.toFun rfl
  have h1eq : (Function.update s.toFun .rA4 (dRep .rA4 rfl 1) : ∀ j, List (diagΓ j)) =
      ({ s with rA4 := 1 } : DStacks).toFun := by funext j; cases j <;> simp [DStacks.toFun, dRep, hA5]
  rw [h1eq] at h1
  have h2 := dDuplU_runsTo (k := k) .fbMulCFillSlack .fbMulCRestLog .rLog .rA4 .rA5 rfl rfl rfl
    (by decide) (by decide) (by decide) rfl L 1 0 { v with tick := none }
    ({ s with rA4 := 1 } : DStacks).toFun rfl rfl (by simp [DStacks.toFun, dRep, hA5])
  have h2eq : (Function.update (Function.update (Function.update ({ s with rA4 := 1 } : DStacks).toFun .rLog [])
      .rA4 (dRep .rA4 rfl (L + 1))) .rA5 (dRep .rA5 rfl (L + 0)) : ∀ j, List (diagΓ j)) =
      ({ s with rLog := 0, rA4 := cap, rA5 := L } : DStacks).toFun := by
    funext j; cases j <;> simp [DStacks.toFun, dRep, cap, L, hA5]
  rw [h2eq] at h2
  have h3 := dMoveU_runsTo (k := k) .fbMulCRestLog .fbMulCOuter .rA5 .rLog rfl rfl (by decide) rfl
    L 0 { v with tick := none } ({ s with rLog := 0, rA4 := cap, rA5 := L } : DStacks).toFun rfl rfl
  have h3eq : (Function.update (Function.update ({ s with rLog := 0, rA4 := cap, rA5 := L } : DStacks).toFun .rA5 [])
      .rLog (dRep .rLog rfl (L + 0)) : ∀ j, List (diagΓ j)) =
      ({ s with rA4 := cap } : DStacks).toFun := by
    funext j; cases j <;> simp [DStacks.toFun, dRep, L, hA5]
  dsimp only at h3; rw [h3eq] at h3
  have hloop : ∀ (m saved av slv : ℕ) (w : DiagVar) (t : DStacks),
      t.rC = m → t.rA = saved → t.rT = T → t.rA2 = av → t.rA4 = slv → t.rA5 = 0 →
      ∃ w', w'.isP2 = w.isP2 ∧
        RunsTo (zakDiagFinTM2 k) (dCfg (some .fbMulCOuter) w t)
          (dCfg (some .fbMulCRestC) w'
            { t with rC := 0, rA := saved + m, rA2 := min (m * T) slv + av, rA4 := slv - min (m * T) slv })
          (m * (2 * T + 3) + 1) := by
    intro m; induction m with
    | zero =>
      intro saved av slv w t htC htA htT ht2 ht4 ht5
      refine ⟨{ w with tick := none }, rfl, (dStep_cfg (k := k) .fbMulCOuter w t _ _ _ ?_).mono (by simp)⟩
      simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, htC, List.replicate_zero,
        List.head?_nil, List.tail_nil, decide_true, cond_true, Nat.zero_mul, Nat.zero_min,
        Nat.zero_add, Nat.sub_zero]
      congr 1; funext j; cases j <;> simp [DStacks.toFun, htA, ht2, ht4]
    | succ m ih =>
      intro saved av slv w t htC htA htT ht2 ht4 ht5
      have hs1 : RunsTo (zakDiagFinTM2 k) (dCfg (some .fbMulCOuter) w t)
          (dCfg (some .fbMulCInner) { w with tick := some () }
            { t with rC := m, rA := saved + 1 }) 1 := by
        refine dStep_cfg _ _ _ _ _ _ ?_
        simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, htC, List.replicate_succ,
          List.head?_cons, List.tail_cons, reduceCtorEq, decide_false, cond_false]
        congr 1; funext j; cases j <;> simp [DStacks.toFun, List.replicate_succ, htA]
      have hadd := dAddTruncDuplU_runsTo (k := k) .fbMulCInner .fbMulCRestT .rT .rA5 .rA2 .rA4
        rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
        T 0 av slv { w with tick := some () } ({ t with rC := m, rA := saved + 1 } : DStacks).toFun
        (by simp [DStacks.toFun, dRep, htT]) (by simp [DStacks.toFun, dRep, ht5]) (by simp [DStacks.toFun, dRep, ht2]) (by simp [DStacks.toFun, dRep, ht4])
      have hadq : (Function.update (Function.update (Function.update (Function.update
          ({ t with rC := m, rA := saved + 1 } : DStacks).toFun .rT [])
          .rA5 (dRep .rA5 rfl (T + 0))) .rA2 (dRep .rA2 rfl (min T slv + av)))
          .rA4 (dRep .rA4 rfl (slv - min T slv)) : ∀ j, List (diagΓ j)) =
          ({ t with rC := m, rA := saved + 1, rT := 0, rA5 := T, rA2 := min T slv + av, rA4 := slv - min T slv } : DStacks).toFun := by
        funext j; cases j <;> simp [DStacks.toFun, dRep]
      dsimp only at hadd; rw [hadq] at hadd
      have hmv := dMoveU_runsTo (k := k) .fbMulCRestT .fbMulCOuter .rA5 .rT rfl rfl (by decide) rfl
        T 0 { w with tick := none }
        ({ t with rC := m, rA := saved + 1, rT := 0, rA5 := T, rA2 := min T slv + av, rA4 := slv - min T slv } : DStacks).toFun rfl rfl
      have hmeq : (Function.update (Function.update
          ({ t with rC := m, rA := saved + 1, rT := 0, rA5 := T, rA2 := min T slv + av, rA4 := slv - min T slv } : DStacks).toFun .rA5 [])
          .rT (dRep .rT rfl (T + 0)) : ∀ j, List (diagΓ j)) =
          ({ t with rC := m, rA := saved + 1, rT := T, rA5 := 0, rA2 := min T slv + av, rA4 := slv - min T slv } : DStacks).toFun := by
        funext j; cases j <;> simp [DStacks.toFun, dRep]
      rw [hmeq] at hmv
      obtain ⟨w', hw'p, hrec⟩ := ih (saved + 1) (min T slv + av) (slv - min T slv)
        { w with tick := none }
        { t with rC := m, rA := saved + 1, rT := T, rA5 := 0, rA2 := min T slv + av, rA4 := slv - min T slv }
        rfl rfl rfl rfl rfl rfl
      have hfin : ({ t with rC := 0, rT := T, rA5 := 0, rA := saved + 1 + m, rA2 := min (m * T) (slv - min T slv) + (min T slv + av), rA4 := slv - min T slv - min (m * T) (slv - min T slv) } : DStacks) =
        { t with rC := 0, rA := saved + (m + 1), rA2 := min ((m + 1) * T) slv + av, rA4 := slv - min ((m + 1) * T) slv } := by
        have hmul : (m + 1) * T = m * T + T := by ring
        cases t; simp only at htT ht5 ⊢
        congr 1
        · exact htT.symm
        · omega
        · rw [hmul]; omega
        · rw [hmul]; omega
        · exact ht5.symm
      have hrec' : RunsTo (zakDiagFinTM2 k)
          (dCfg (some .fbMulCOuter) { w with tick := none }
            { t with rC := m, rA := saved + 1, rT := T, rA5 := 0, rA2 := min T slv + av, rA4 := slv - min T slv })
          (dCfg (some .fbMulCRestC) w'
            { t with rC := 0, rA := saved + (m + 1), rA2 := min ((m + 1) * T) slv + av, rA4 := slv - min ((m + 1) * T) slv })
          (m * (2 * T + 3) + 1) := by
        rw [hfin] at hrec; exact hrec
      exact ⟨w', hw'p, (((hs1.trans hadd).trans hmv).trans hrec').mono (by nlinarith)⟩
  obtain ⟨v1, hv1p, hl⟩ := hloop c 0 0 cap { v with tick := none } { s with rA4 := cap }
    rfl hA rfl hA2 rfl hA5
  simp only [Nat.zero_add, Nat.add_zero] at hl
  have hrc := dMoveU_runsTo (k := k) .fbMulCRestC .fbMulCClearT .rA .rC rfl rfl (by decide) rfl
    c 0 v1 ({ s with rC := 0, rA := c, rA2 := min (c * T) cap, rA4 := cap - min (c * T) cap } : DStacks).toFun
    rfl rfl
  have hrceq : (Function.update (Function.update
      ({ s with rC := 0, rA := c, rA2 := min (c * T) cap, rA4 := cap - min (c * T) cap } : DStacks).toFun .rA [])
      .rC (dRep .rC rfl (c + 0)) : ∀ j, List (diagΓ j)) =
      ({ s with rC := c, rA := 0, rA2 := min (c * T) cap, rA4 := cap - min (c * T) cap } : DStacks).toFun := by
    funext j; cases j <;> simp [DStacks.toFun, dRep, c]
  rw [hrceq] at hrc
  have hct := dClearU_runsTo (k := k) .fbMulCClearT .fbMulCMove .rT rfl rfl T { v1 with tick := none }
    ({ s with rC := c, rA := 0, rA2 := min (c * T) cap, rA4 := cap - min (c * T) cap } : DStacks).toFun rfl
  have hcteq : (Function.update
      ({ s with rC := c, rA := 0, rA2 := min (c * T) cap, rA4 := cap - min (c * T) cap } : DStacks).toFun .rT [] : ∀ j, List (diagΓ j)) =
      ({ s with rC := c, rA := 0, rT := 0, rA2 := min (c * T) cap, rA4 := cap - min (c * T) cap } : DStacks).toFun := by
    funext j; cases j <;> simp [DStacks.toFun]
  dsimp only at hct; rw [hcteq] at hct
  have hmt := dMoveU_runsTo (k := k) .fbMulCMove .fbEClearSlack .rA2 .rT rfl rfl (by decide) rfl
    (min (c * T) cap) 0 { v1 with tick := none }
    ({ s with rC := c, rA := 0, rT := 0, rA2 := min (c * T) cap, rA4 := cap - min (c * T) cap } : DStacks).toFun
    rfl rfl
  have hmteq : (Function.update (Function.update
      ({ s with rC := c, rA := 0, rT := 0, rA2 := min (c * T) cap, rA4 := cap - min (c * T) cap } : DStacks).toFun .rA2 [])
      .rT (dRep .rT rfl (min (c * T) cap + 0)) : ∀ j, List (diagΓ j)) =
      ({ s with rT := min (c * T) cap, rA4 := cap - min (c * T) cap } : DStacks).toFun := by
    funext j; cases j <;> simp [DStacks.toFun, dRep, hA, hA2, hA5, c]
  dsimp only at hmt; rw [hmteq] at hmt
  have hmc : min (c * T) cap ≤ cap := Nat.min_le_right _ _
  refine ⟨{ v1 with tick := none }, cap - min (c * T) cap, hv1p, Nat.sub_le _ _,
    ((((((h1.trans h2).trans h3).trans hl).trans hrc).trans hct).trans hmt).mono ?_⟩
  have hmul : c * (2 * T + 3) ≤ c * (2 * cap + 3) := Nat.mul_le_mul_left c (by omega)
  have hTcap : T ≤ cap := hT
  have hcap_eq : cap = L + 1 := rfl
  have hcap_pos : 1 ≤ cap := by omega
  nlinarith

/-- `fbEClearSlack .. fbECheck`: computes `rA2 = min E cap`, `rA4 = cap - min E cap`. -/
private lemma fbE_runsTo (k : ℕ) (v : DiagVar) (s : DStacks)
    (hA2 : s.rA2 = 0) (hA5 : s.rA5 = 0) :
    let cap := s.rLog + 1
    let E := s.rT + s.rB + s.rA3 + s.rI + 2
    ∃ (v' : DiagVar), v'.isP2 = v.isP2 ∧
      RunsTo (zakDiagFinTM2 k) (dCfg (some .fbEClearSlack) v s)
        (dCfg (some .fbECheck) v' { s with rA2 := min E cap, rA4 := cap - min E cap })
        (s.rA4 + 2 * (s.rLog + 1) + 2 * (s.rT + s.rB + s.rA3 + s.rI) + 20) := by
  let L := s.rLog; let cap := L + 1
  let E := s.rT + s.rB + s.rA3 + s.rI + 2
  have h1 := dClearPushSelfU_runsTo (k := k) .fbEClearSlack .fbEFillSlack .rA4 rfl rfl s.rA4 v s.toFun rfl
  have h1eq : (Function.update s.toFun .rA4 (dRep .rA4 rfl 1) : ∀ j, List (diagΓ j)) =
      ({ s with rA4 := 1 } : DStacks).toFun := by funext j; cases j <;> simp [DStacks.toFun, dRep, hA5]
  rw [h1eq] at h1
  have h2 := dDuplU_runsTo (k := k) .fbEFillSlack .fbERestLog .rLog .rA4 .rA5 rfl rfl rfl
    (by decide) (by decide) (by decide) rfl L 1 0 { v with tick := none }
    ({ s with rA4 := 1 } : DStacks).toFun rfl rfl (by simp [DStacks.toFun, dRep, hA5])
  have h2eq : (Function.update (Function.update (Function.update ({ s with rA4 := 1 } : DStacks).toFun .rLog [])
      .rA4 (dRep .rA4 rfl (L + 1))) .rA5 (dRep .rA5 rfl (L + 0)) : ∀ j, List (diagΓ j)) =
      ({ s with rLog := 0, rA4 := cap, rA5 := L } : DStacks).toFun := by
    funext j; cases j <;> simp [DStacks.toFun, dRep, cap, L, hA5]
  rw [h2eq] at h2
  have h3 := dMoveU_runsTo (k := k) .fbERestLog .fbEAddT .rA5 .rLog rfl rfl (by decide) rfl
    L 0 { v with tick := none } ({ s with rLog := 0, rA4 := cap, rA5 := L } : DStacks).toFun rfl rfl
  have h3eq : (Function.update (Function.update ({ s with rLog := 0, rA4 := cap, rA5 := L } : DStacks).toFun .rA5 [])
      .rLog (dRep .rLog rfl (L + 0)) : ∀ j, List (diagΓ j)) =
      ({ s with rA4 := cap } : DStacks).toFun := by
    funext j; cases j <;> simp [DStacks.toFun, dRep, L, hA5]
  dsimp only at h3; rw [h3eq] at h3
  have hAddStep : ∀ (lAdd lRest lNxt : DSt k) (reg : DiagK)
      (hr : diagΓ reg = Unit)
      (h1 : reg ≠ .rA5) (h2 : reg ≠ .rA2) (h3 : reg ≠ .rA4)
      (hprogA : zakDiagProg k lAdd = dAddTruncDuplU reg .rA5 .rA2 .rA4 hr rfl rfl rfl lAdd lRest)
      (hprogR : zakDiagProg k lRest = dMoveU .rA5 reg rfl hr lRest lNxt)
      (m av slv : ℕ) (w : DiagVar) (S : ∀ j, List (diagΓ j)),
      S reg = dRep reg hr m → S .rA5 = [] → S .rA2 = dRep .rA2 rfl av → S .rA4 = dRep .rA4 rfl slv →
      RunsTo (zakDiagFinTM2 k) ⟨some lAdd, w, S⟩
        ⟨some lNxt, { w with tick := none },
          (Function.update (Function.update S .rA2 (dRep .rA2 rfl (min m slv + av)))
            .rA4 (dRep .rA4 rfl (slv - min m slv)) : ∀ j, List (diagΓ j))⟩
        (2 * m + 2) := by
    intro lAdd lRest lNxt reg hr h1 h2 h3 hprogA hprogR m av slv w S hR h5 hA2' hA4'
    have ha := dAddTruncDuplU_runsTo (k := k) lAdd lRest reg .rA5 .rA2 .rA4 hr rfl rfl rfl
      h1 h2 h3 (by decide) (by decide) (by decide) hprogA m 0 av slv w S hR
      (by rwa [dRep_zero]) hA2' hA4'
    let Sm : ∀ j, List (diagΓ j) :=
      Function.update (Function.update (Function.update (Function.update S reg [])
        .rA5 (dRep .rA5 rfl (m + 0))) .rA2 (dRep .rA2 rfl (min m slv + av)))
        .rA4 (dRep .rA4 rfl (slv - min m slv))
    have hm := dMoveU_runsTo (k := k) lRest lNxt .rA5 reg rfl hr h1.symm hprogR
      m 0 { w with tick := none } Sm (by dsimp only [Sm]; rw [Function.update_of_ne (by decide : DiagK.rA5 ≠ DiagK.rA4), Function.update_of_ne (by decide : DiagK.rA5 ≠ DiagK.rA2), Function.update_self]; simp only [Nat.add_zero]) (by dsimp only [Sm]; rw [Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h1, Function.update_self]; exact (dRep_zero reg hr).symm)
    have hmeq : (Function.update (Function.update Sm .rA5 []) reg (dRep reg hr (m + 0)) : ∀ j, List (diagΓ j)) =
        Function.update (Function.update S .rA2 (dRep .rA2 rfl (min m slv + av)))
          .rA4 (dRep .rA4 rfl (slv - min m slv)) := by
      funext j
      by_cases jg : j = reg
      · subst jg
        simp only [Sm, Function.update_of_ne h2, Function.update_of_ne h3, Function.update_self, hR, Nat.add_zero]
      · by_cases j5 : j = .rA5
        · subst j5; simp [Sm, h5, h1.symm]
        · by_cases j4 : j = .rA4
          · subst j4; simp [Sm, jg, j5]
          · by_cases j2 : j = .rA2
            · subst j2; simp [Sm, jg, j5, j4]
            · simp [Sm, jg, j5, j4, j2]
    rw [hmeq] at hm
    exact (ha.trans hm).mono (by omega)
  have hT1 := hAddStep .fbEAddT .fbERestT .fbEAddB .rT rfl (by decide) (by decide) (by decide) rfl rfl
    s.rT 0 cap { v with tick := none } ({ s with rA4 := cap } : DStacks).toFun rfl
    (by simp [DStacks.toFun, hA5]) (by simp [DStacks.toFun, dRep, hA2]) rfl
  let e1 := min s.rT cap
  have hT1eq : (Function.update (Function.update ({ s with rA4 := cap } : DStacks).toFun .rA2 (dRep .rA2 rfl (e1 + 0)))
      .rA4 (dRep .rA4 rfl (cap - e1)) : ∀ j, List (diagΓ j)) =
      ({ s with rA2 := e1, rA4 := cap - e1 } : DStacks).toFun := by
    funext j; cases j <;> simp [DStacks.toFun, dRep]
  rw [hT1eq] at hT1
  have hB1 := hAddStep .fbEAddB .fbERestB .fbEAddBase .rB rfl (by decide) (by decide) (by decide) rfl rfl
    s.rB e1 (cap - e1) { v with tick := none } ({ s with rA2 := e1, rA4 := cap - e1 } : DStacks).toFun rfl
    (by simp [DStacks.toFun, hA5]) rfl rfl
  let e2 := min (s.rT + s.rB) cap
  have hB1eq : (Function.update (Function.update ({ s with rA2 := e1, rA4 := cap - e1 } : DStacks).toFun
      .rA2 (dRep .rA2 rfl (min s.rB (cap - e1) + e1)))
      .rA4 (dRep .rA4 rfl (cap - e1 - min s.rB (cap - e1))) : ∀ j, List (diagΓ j)) =
      ({ s with rA2 := e2, rA4 := cap - e2 } : DStacks).toFun := by
    funext j; cases j with
    | rA2 => simp only [DStacks.toFun, dRep, e1, e2, Function.update_of_ne (by decide : DiagK.rA2 ≠ DiagK.rA4), Function.update_self]; congr 1; omega
    | rA4 => simp only [DStacks.toFun, dRep, e1, e2, Function.update_self]; congr 1; omega
    | _ => simp [DStacks.toFun]
  rw [hB1eq] at hB1
  have hBs1 := hAddStep .fbEAddBase .fbERestBase .fbEAddI .rA3 rfl (by decide) (by decide) (by decide) rfl rfl
    s.rA3 e2 (cap - e2) { v with tick := none } ({ s with rA2 := e2, rA4 := cap - e2 } : DStacks).toFun rfl
    (by simp [DStacks.toFun, hA5]) rfl rfl
  let e3 := min (s.rT + s.rB + s.rA3) cap
  have hBs1eq : (Function.update (Function.update ({ s with rA2 := e2, rA4 := cap - e2 } : DStacks).toFun
      .rA2 (dRep .rA2 rfl (min s.rA3 (cap - e2) + e2)))
      .rA4 (dRep .rA4 rfl (cap - e2 - min s.rA3 (cap - e2))) : ∀ j, List (diagΓ j)) =
      ({ s with rA2 := e3, rA4 := cap - e3 } : DStacks).toFun := by
    funext j; cases j with
    | rA2 => simp only [DStacks.toFun, dRep, e2, e3, Function.update_of_ne (by decide : DiagK.rA2 ≠ DiagK.rA4), Function.update_self]; congr 1; omega
    | rA4 => simp only [DStacks.toFun, dRep, e2, e3, Function.update_self]; congr 1; omega
    | _ => simp [DStacks.toFun]
  rw [hBs1eq] at hBs1
  have hI1 := hAddStep .fbEAddI .fbERestI .fbEAddTwo .rI rfl (by decide) (by decide) (by decide) rfl rfl
    s.rI e3 (cap - e3) { v with tick := none } ({ s with rA2 := e3, rA4 := cap - e3 } : DStacks).toFun rfl
    (by simp [DStacks.toFun, hA5]) rfl rfl
  let e4 := min (s.rT + s.rB + s.rA3 + s.rI) cap
  have hI1eq : (Function.update (Function.update ({ s with rA2 := e3, rA4 := cap - e3 } : DStacks).toFun
      .rA2 (dRep .rA2 rfl (min s.rI (cap - e3) + e3)))
      .rA4 (dRep .rA4 rfl (cap - e3 - min s.rI (cap - e3))) : ∀ j, List (diagΓ j)) =
      ({ s with rA2 := e4, rA4 := cap - e4 } : DStacks).toFun := by
    funext j; cases j with
    | rA2 => simp only [DStacks.toFun, dRep, e3, e4, Function.update_of_ne (by decide : DiagK.rA2 ≠ DiagK.rA4), Function.update_self]; congr 1; omega
    | rA4 => simp only [DStacks.toFun, dRep, e3, e4, Function.update_self]; congr 1; omega
    | _ => simp [DStacks.toFun]
  rw [hI1eq] at hI1
  have htwo : ∃ v', v'.isP2 = v.isP2 ∧
      RunsTo (zakDiagFinTM2 k) (dCfg (some .fbEAddTwo) { v with tick := none } { s with rA2 := e4, rA4 := cap - e4 })
        (dCfg (some .fbECheck) v' { s with rA2 := min E cap, rA4 := cap - min E cap }) 1 := by
    cases hsl : cap - e4 with
    | zero =>
      refine ⟨{ v with tick := none }, rfl, dStep_cfg _ _ _ _ _ _ ?_⟩
      simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, List.replicate_zero,
        List.head?_nil, List.tail_nil, decide_true, cond_true]
      congr 1; funext j; cases j <;> simp [DStacks.toFun, e4, E] <;> omega
    | succ sl1 =>
      cases sl1 with
      | zero =>
        dsimp only [e4] at hsl
        refine ⟨{ v with tick := none }, rfl, dStep_cfg _ _ _ _ _ _ ?_⟩
        simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, List.replicate_succ,
          List.replicate_zero, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil,
          Function.update_of_ne (by decide : DiagK.rA4 ≠ DiagK.rA2), Function.update_self,
          reduceCtorEq, decide_false, cond_false, decide_true, cond_true]
        congr 1; funext j; cases j with
        | rA2 =>
          simp only [DStacks.toFun, Function.update_self, Function.update_of_ne (by decide : DiagK.rA2 ≠ DiagK.rA4), e4, E]
          rw [show min (s.rT + s.rB + s.rA3 + s.rI + 2) cap = min (s.rT + s.rB + s.rA3 + s.rI) cap + 1 by omega, List.replicate_succ]
        | rA4 =>
          simp only [DStacks.toFun, Function.update_self, e4, E]
          rw [show cap - min (s.rT + s.rB + s.rA3 + s.rI + 2) cap = 0 by omega, List.replicate_zero]
        | _ => simp [DStacks.toFun]
      | succ sl2 =>
        dsimp only [e4] at hsl
        refine ⟨{ v with tick := some () }, rfl, dStep_cfg _ _ _ _ _ _ ?_⟩
        simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, List.replicate_succ,
          List.head?_cons, List.tail_cons,
          Function.update_of_ne (by decide : DiagK.rA4 ≠ DiagK.rA2), Function.update_self,
          reduceCtorEq, decide_false, cond_false]
        congr 1; funext j; cases j with
        | rA2 =>
          simp only [DStacks.toFun, Function.update_self, Function.update_of_ne (by decide : DiagK.rA2 ≠ DiagK.rA4), e4, E]
          rw [show min (s.rT + s.rB + s.rA3 + s.rI + 2) cap = min (s.rT + s.rB + s.rA3 + s.rI) cap + 2 by omega, List.replicate_succ, List.replicate_succ]
        | rA4 =>
          simp only [DStacks.toFun, Function.update_self,
            Function.update_of_ne (by decide : DiagK.rA4 ≠ DiagK.rA2), e4, E]
          rw [show cap - min (s.rT + s.rB + s.rA3 + s.rI + 2) cap = sl2 by
            have := hsl; dsimp only [cap] at this ⊢; omega]
        | _ => simp [DStacks.toFun]
  obtain ⟨v', hv'p, h2s⟩ := htwo
  refine ⟨v', hv'p, (((((((h1.trans h2).trans h3).trans hT1).trans hB1).trans hBs1).trans hI1).trans h2s).mono (by omega)⟩

/-- `fbAdvClearM .. fbAdd1I`: clears block registers, sets `rLo := 2 ^ rA2 + 1`, increments `rI`. -/
private lemma fbAdv_runsTo (k : ℕ) (v : DiagVar) (s : DStacks)
    (_hA : s.rA = 0) (hA5 : s.rA5 = 0) :
    RunsTo (zakDiagFinTM2 k) (dCfg (some .fbAdvClearM) v s)
      (dCfg (some .fbAdd1I) { v with tick := none }
        { s with rM := 0, rC := 0, rB := 0, rT := 0, rA2 := 0, rA3 := 0, rA4 := 0, rLo := 2 ^ s.rA2 + 1, rI := s.rI + 1 })
      (s.rM + s.rC + s.rB + s.rT + s.rA3 + s.rA4 + s.rLo + 6 * 2 ^ s.rA2 + s.rA2 + 24) := by
  let E := s.rA2
  have hcl : ∀ (lp nxt : DSt k) (r : DiagK) (hr : diagΓ r = Unit)
      (hprog : zakDiagProg k lp = dClearU r hr lp nxt) (m : ℕ) (w : DiagVar) (S : ∀ j, List (diagΓ j)),
      S r = dRep r hr m → RunsTo (zakDiagFinTM2 k) ⟨some lp, w, S⟩
        ⟨some nxt, { w with tick := none }, (Function.update S r [] : ∀ j, List (diagΓ j))⟩ (m + 1) :=
    fun lp nxt r hr hp m w S hS => dClearU_runsTo (k := k) lp nxt r hr hp m w S hS
  have hc1 := hcl .fbAdvClearM .fbAdvClearC .rM rfl rfl s.rM v s.toFun rfl
  have hc1e : (Function.update s.toFun .rM [] : ∀ j, List (diagΓ j)) = ({ s with rM := 0 } : DStacks).toFun := by
    funext j; cases j <;> simp [DStacks.toFun]
  rw [hc1e] at hc1
  have hc2 := hcl .fbAdvClearC .fbAdvClearB .rC rfl rfl s.rC { v with tick := none } ({ s with rM := 0 } : DStacks).toFun rfl
  have hc2e : (Function.update ({ s with rM := 0 } : DStacks).toFun .rC [] : ∀ j, List (diagΓ j)) = ({ s with rM := 0, rC := 0 } : DStacks).toFun := by
    funext j; cases j <;> simp [DStacks.toFun]
  dsimp only at hc2; rw [hc2e] at hc2
  have hc3 := hcl .fbAdvClearB .fbAdvClearT .rB rfl rfl s.rB { v with tick := none } ({ s with rM := 0, rC := 0 } : DStacks).toFun rfl
  have hc3e : (Function.update ({ s with rM := 0, rC := 0 } : DStacks).toFun .rB [] : ∀ j, List (diagΓ j)) = ({ s with rM := 0, rC := 0, rB := 0 } : DStacks).toFun := by
    funext j; cases j <;> simp [DStacks.toFun]
  dsimp only at hc3; rw [hc3e] at hc3
  have hc4 := hcl .fbAdvClearT .fbAdvClearBase .rT rfl rfl s.rT { v with tick := none } ({ s with rM := 0, rC := 0, rB := 0 } : DStacks).toFun rfl
  have hc4e : (Function.update ({ s with rM := 0, rC := 0, rB := 0 } : DStacks).toFun .rT [] : ∀ j, List (diagΓ j)) = ({ s with rM := 0, rC := 0, rB := 0, rT := 0 } : DStacks).toFun := by
    funext j; cases j <;> simp [DStacks.toFun]
  dsimp only at hc4; rw [hc4e] at hc4
  have hc5 := hcl .fbAdvClearBase .fbAdvClearSlack .rA3 rfl rfl s.rA3 { v with tick := none } ({ s with rM := 0, rC := 0, rB := 0, rT := 0 } : DStacks).toFun rfl
  have hc5e : (Function.update ({ s with rM := 0, rC := 0, rB := 0, rT := 0 } : DStacks).toFun .rA3 [] : ∀ j, List (diagΓ j)) = ({ s with rM := 0, rC := 0, rB := 0, rT := 0, rA3 := 0 } : DStacks).toFun := by
    funext j; cases j <;> simp [DStacks.toFun]
  dsimp only at hc5; rw [hc5e] at hc5
  have hc6 := hcl .fbAdvClearSlack .fbAdvClearLo .rA4 rfl rfl s.rA4 { v with tick := none } ({ s with rM := 0, rC := 0, rB := 0, rT := 0, rA3 := 0 } : DStacks).toFun rfl
  have hc6e : (Function.update ({ s with rM := 0, rC := 0, rB := 0, rT := 0, rA3 := 0 } : DStacks).toFun .rA4 [] : ∀ j, List (diagΓ j)) = ({ s with rM := 0, rC := 0, rB := 0, rT := 0, rA3 := 0, rA4 := 0 } : DStacks).toFun := by
    funext j; cases j <;> simp [DStacks.toFun]
  dsimp only at hc6; rw [hc6e] at hc6
  have hc7 := hcl .fbAdvClearLo .fbAdvInit .rLo rfl rfl s.rLo { v with tick := none } ({ s with rM := 0, rC := 0, rB := 0, rT := 0, rA3 := 0, rA4 := 0 } : DStacks).toFun rfl
  have hc7e : (Function.update ({ s with rM := 0, rC := 0, rB := 0, rT := 0, rA3 := 0, rA4 := 0 } : DStacks).toFun .rLo [] : ∀ j, List (diagΓ j)) =
      ({ s with rM := 0, rC := 0, rB := 0, rT := 0, rA3 := 0, rA4 := 0, rLo := 0 } : DStacks).toFun := by
    funext j; cases j <;> simp [DStacks.toFun]
  dsimp only at hc7; rw [hc7e] at hc7
  have hi : RunsTo (zakDiagFinTM2 k)
      (dCfg (some .fbAdvInit) { v with tick := none }
        { s with rM := 0, rC := 0, rB := 0, rT := 0, rA3 := 0, rA4 := 0, rLo := 0 })
      (dCfg (some .fbAdvDouble) { v with tick := none }
        { s with rM := 0, rC := 0, rB := 0, rT := 0, rA3 := 0, rA4 := 0, rLo := 1 }) 1 := by
    refine dStep_cfg _ _ _ _ _ _ ?_
    simp only [zakDiagProg, TM2.stepAux, DStacks.toFun]
    congr 1; funext j; cases j <;> simp [DStacks.toFun]
  have hdbl : ∀ (m cur : ℕ) (w : DiagVar) (t : DStacks), t.rA2 = m → t.rLo = cur → t.rA5 = 0 →
      RunsTo (zakDiagFinTM2 k) (dCfg (some .fbAdvDouble) w t)
        (dCfg (some .fbAdvIncI) { w with tick := none } { t with rA2 := 0, rLo := cur * 2 ^ m + 1 })
        (m * 3 + 4 * cur * (2 ^ m - 1) + 2) := by
    intro m; induction m with
    | zero =>
      intro cur w t h2 hl h5
      refine (dStep_cfg (k := k) .fbAdvDouble w t _ _ _ ?_).mono (by simp)
      simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, h2, List.replicate_zero,
        List.head?_nil, List.tail_nil, decide_true, cond_true, Nat.pow_zero, Nat.mul_one]
      congr 1; funext j; cases j <;> simp [DStacks.toFun, hl, List.replicate_succ]
    | succ m ih =>
      intro cur w t h2 hl h5
      have hs1 : RunsTo (zakDiagFinTM2 k) (dCfg (some .fbAdvDouble) w t)
          (dCfg (some .fbAdvDuplLo) { w with tick := some () } { t with rA2 := m }) 1 := by
        refine dStep_cfg _ _ _ _ _ _ ?_
        simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, h2, List.replicate_succ,
          List.head?_cons, List.tail_cons, reduceCtorEq, decide_false, cond_false]
        congr 1; funext j; cases j <;> simp [DStacks.toFun]
      have hdup : ∀ (q acc : ℕ) (w' : DiagVar) (u : DStacks), u.rLo = q → u.rA5 = acc →
          RunsTo (zakDiagFinTM2 k) (dCfg (some .fbAdvDuplLo) w' u)
            (dCfg (some .fbAdvRestLo) { w' with tick := none } { u with rLo := 0, rA5 := acc + 2 * q }) (q + 1) := by
        intro q; induction q with
        | zero =>
          intro acc w' u hq ha
          refine dStep_cfg _ _ _ _ _ _ ?_
          simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, hq, List.replicate_zero,
            List.head?_nil, List.tail_nil, decide_true, cond_true]
          congr 1; funext j; cases j <;> simp [DStacks.toFun, ha]
        | succ q ihq =>
          intro acc w' u hq ha
          have hst : RunsTo (zakDiagFinTM2 k) (dCfg (some .fbAdvDuplLo) w' u)
              (dCfg (some .fbAdvDuplLo) { w' with tick := some () } { u with rLo := q, rA5 := acc + 2 }) 1 := by
            refine dStep_cfg (k := k) .fbAdvDuplLo w' u _ _ _ ?_
            simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, hq, List.replicate_succ,
              List.head?_cons, List.tail_cons, reduceCtorEq, decide_false, cond_false]
            congr 1; funext j; cases j <;> simp [DStacks.toFun, List.replicate_succ, ha]
          have hr := ihq (acc + 2) { w' with tick := some () } { u with rLo := q, rA5 := acc + 2 } rfl rfl
          have hfe : { u with rLo := 0, rA5 := acc + 2 + 2 * q } = { u with rLo := 0, rA5 := acc + 2 * (q + 1) } := by
            congr 1; omega
          rw [hfe] at hr; exact (hst.trans hr).mono (by omega)
      have hdp := hdup cur 0 { w with tick := some () } { t with rA2 := m } hl h5
      simp only [Nat.zero_add] at hdp
      have hmv := dMoveU_runsTo (k := k) .fbAdvRestLo .fbAdvDouble .rA5 .rLo rfl rfl (by decide) rfl
        (2 * cur) 0 { w with tick := none } ({ t with rA2 := m, rLo := 0, rA5 := 2 * cur } : DStacks).toFun rfl rfl
      have hmveq : (Function.update (Function.update ({ t with rA2 := m, rLo := 0, rA5 := 2 * cur } : DStacks).toFun .rA5 [])
          .rLo (dRep .rLo rfl (2 * cur + 0)) : ∀ j, List (diagΓ j)) =
          ({ t with rA2 := m, rLo := 2 * cur, rA5 := 0 } : DStacks).toFun := by
        funext j; cases j <;> simp [DStacks.toFun, dRep]
      dsimp only at hmv; rw [hmveq] at hmv
      have hrec := ih (2 * cur) { w with tick := none } { t with rA2 := m, rLo := 2 * cur, rA5 := 0 } rfl rfl rfl
      have hpow : 2 * cur * 2 ^ m + 1 = cur * 2 ^ (m + 1) + 1 := by rw [Nat.pow_succ]; ring
      have h := (((hs1.trans hdp).trans hmv).trans hrec)
      rw [hpow] at h
      change RunsTo (zakDiagFinTM2 k) (dCfg (some .fbAdvDouble) w t)
        (dCfg (some .fbAdvIncI) { w with tick := none }
          { t with rA2 := 0, rLo := cur * 2 ^ (m + 1) + 1, rA5 := 0 }) _ at h
      rw [show ({ t with rA2 := 0, rLo := cur * 2 ^ (m + 1) + 1, rA5 := 0 } : DStacks) =
          { t with rA2 := 0, rLo := cur * 2 ^ (m + 1) + 1 } by cases t; simp at h5 ⊢; exact h5.symm] at h
      refine h.mono ?_
      have hp1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hsub2 : 2 ^ m * 2 - 1 = 2 * (2 ^ m - 1) + 1 := by omega
      rw [Nat.pow_succ, hsub2]; nlinarith
  have hd := hdbl E 1 { v with tick := none }
    { s with rM := 0, rC := 0, rB := 0, rT := 0, rA3 := 0, rA4 := 0, rLo := 1 } rfl rfl hA5
  simp only [Nat.one_mul] at hd
  have hinc : RunsTo (zakDiagFinTM2 k)
      (dCfg (some .fbAdvIncI) { v with tick := none }
        { s with rM := 0, rC := 0, rB := 0, rT := 0, rA2 := 0, rA3 := 0, rA4 := 0, rLo := 2 ^ E + 1, rA5 := 0 })
      (dCfg (some .fbAdd1I) { v with tick := none }
        { s with rM := 0, rC := 0, rB := 0, rT := 0, rA2 := 0, rA3 := 0, rA4 := 0, rLo := 2 ^ E + 1, rI := s.rI + 1, rA5 := 0 }) 1 := by
    refine dStep_cfg _ _ _ _ _ _ ?_
    simp only [zakDiagProg, TM2.stepAux, DStacks.toFun]
    congr 1; funext j; cases j <;> simp [DStacks.toFun, List.replicate_succ]
  have hinc' : RunsTo (zakDiagFinTM2 k)
      (dCfg (some .fbAdvIncI) { v with tick := none }
        { s with rM := 0, rC := 0, rB := 0, rT := 0, rA2 := 0, rA3 := 0, rA4 := 0, rLo := 2 ^ E + 1 })
      (dCfg (some .fbAdd1I) { v with tick := none }
        { s with rM := 0, rC := 0, rB := 0, rT := 0, rA2 := 0, rA3 := 0, rA4 := 0, rLo := 2 ^ E + 1, rI := s.rI + 1 }) 1 := by
    simpa [hA5] using hinc
  exact (((((((((hc1.trans hc2).trans hc3).trans hc4).trans hc5).trans hc6).trans hc7).trans hi).trans hd).trans hinc').mono (by have h1 : s.rA2 < 2 ^ s.rA2 := Nat.lt_two_pow_self; have h2 : 1 ≤ 2 ^ s.rA2 := Nat.one_le_two_pow; dsimp only [E] at *; omega)

/-- Exact saturation identity for the exponent `E = c * lo ^ k + b + lo + i + 2`. -/
private lemma fbE_sat_eq (cap c lo k b i : ℕ) :
    min (min (c * min (lo ^ k) cap) cap + b + min lo cap + i + 2) cap =
    min (c * lo ^ k + b + lo + i + 2) cap := by
  have hmul : min (c * min (lo ^ k) cap) cap = min (c * lo ^ k) cap := by
    by_cases h1 : lo ^ k ≤ cap
    · rw [Nat.min_eq_left h1]
    · rw [Nat.min_eq_right (le_of_not_ge h1)]
      by_cases hc : c = 0
      · rw [hc]; simp
      · have : cap ≤ c * cap := Nat.le_mul_of_pos_left cap (by omega)
        have : cap ≤ c * lo ^ k := le_trans (le_of_not_ge h1) (Nat.le_mul_of_pos_left _ (by omega))
        omega
  rw [hmul]; omega

/-- **Phase 2 (`[PROVED]`):** From `.fbAdd1I` at `(rI = 0, rLo = 2)`, `zakDiagFinTM2 k` finds
block `i = (zakBigOPartition k).blockOf n - 1` and jumps to `.decMod21 isEp 0`. -/
private lemma findBlock_base_arith (k L target lo c b s4a s4b tmin lmin : ℕ)
    (hi_le : target ≤ L) (hc_le : c ≤ L) (hb_le : b ≤ L)
    (hs4a : s4a ≤ L + 1) (hs4b : s4b ≤ L + 1)
    (htmin : tmin ≤ L + 1) (hlmin : lmin ≤ L + 1) :
    (16 * target + 24) + (3 * L + 2 * lo + 10) +
      (k * (4 * (L + 1) ^ 2 + 13 * (L + 1) + 20) + 2) +
      (s4a + (c + 1) * (2 * (L + 1) + 4) + 2 * (L + 1) + 20) +
      (s4b + 2 * (L + 1) + 2 * (tmin + b + lmin + target) + 20) ≤
    (k + 1) * (4 * (L + 1) ^ 2 + 42 * (L + 1) + 84) + 2 * lo := by
  have hcm : (c + 1) * (2 * (L + 1) + 4) ≤ (L + 1) * (2 * (L + 1) + 4) :=
    Nat.mul_le_mul_right _ (by omega)
  have hq : (L + 1) * (2 * (L + 1) + 4) = 2 * (L + 1) ^ 2 + 4 * (L + 1) := by ring
  have hk_le : k * (4 * (L + 1) ^ 2 + 13 * (L + 1) + 20) ≤
      k * (4 * (L + 1) ^ 2 + 42 * (L + 1) + 84) := Nat.mul_le_mul_left k (by omega)
  have hdist : (k + 1) * (4 * (L + 1) ^ 2 + 42 * (L + 1) + 84) =
      k * (4 * (L + 1) ^ 2 + 42 * (L + 1) + 84) + (4 * (L + 1) ^ 2 + 42 * (L + 1) + 84) := by ring
  omega

private lemma fbEvalBlock_1 (k n L i m c b lo : ℕ) (v0 : DiagVar) (w : List Bool)
    (hdec : decodeTripleBits i = (m, c, b)) (hvp : v0.isP2 = decide (n = 2 ^ L)) :
    ∃ v2, v2.isP2 = decide (n = 2 ^ L) ∧
      RunsTo (zakDiagFinTM2 k)
        (dCfg (some .fbAdd1I) v0 { sIn := w.map some, rN := n, rLog := L, rI := i, rLo := lo })
        (dCfg (some .fbPowInit) v2
          { sIn := w.map some, rN := n, rLog := L, rI := i, rLo := lo,
            rM := m, rC := c, rB := b, rA3 := min lo (L + 1) })
        ((16 * i + 24) + (3 * L + 2 * lo + 10)) := by
  obtain ⟨v1, hv1p, hd⟩ := fbDecode_runsTo k v0
    { sIn := w.map some, rN := n, rLog := L, rI := i, rLo := lo } rfl rfl rfl rfl rfl
  have hd' : RunsTo (zakDiagFinTM2 k)
      (dCfg (some .fbAdd1I) v0 { sIn := w.map some, rN := n, rLog := L, rI := i, rLo := lo })
      (dCfg (some .fbSetCap) v1
        { sIn := w.map some, rN := n, rLog := L, rI := i, rLo := lo,
          rM := m, rC := c, rB := b, rA := 1 }) (16 * i + 24) := by
    have h1 : trailingZeros (i + 1) = m := by
      have := congrArg Prod.fst hdec; simpa [decodeTripleBits] using this
    have h2 : trailingZeros (oddPart (i + 1) + 1) = c := by
      have := congrArg (fun p => p.2.1) hdec; simpa [decodeTripleBits] using this
    have h3 : oddPart (oddPart (i + 1) + 1) = b := by
      have := congrArg (fun p => p.2.2) hdec; simpa [decodeTripleBits] using this
    rw [h1, h2, h3] at hd; exact hd
  obtain ⟨v2, hv2p, hcap⟩ := fbCap_runsTo k v1
    { sIn := w.map some, rN := n, rLog := L, rI := i, rLo := lo, rM := m, rC := c, rB := b, rA := 1 } rfl rfl rfl
  exact ⟨v2, by rw [hv2p, hv1p, hvp], hd'.trans hcap⟩

private lemma fbEvalBlock_2 (k n L i m c b lo : ℕ) (hk : 1 ≤ k) (v2 : DiagVar) (w : List Bool)
    (hvp : v2.isP2 = decide (n = 2 ^ L)) :
    let cap := L + 1
    let E := c * lo ^ k + b + lo + i + 2
    ∃ v5 s4a s4b, v5.isP2 = decide (n = 2 ^ L) ∧ s4a ≤ cap ∧ s4b ≤ cap ∧
      RunsTo (zakDiagFinTM2 k)
        (dCfg (some .fbPowInit) v2
          { sIn := w.map some, rN := n, rLog := L, rI := i, rLo := lo,
            rM := m, rC := c, rB := b, rA3 := min lo cap })
        (dCfg (some .fbECheck) v5
          { sIn := w.map some, rN := n, rLog := L, rI := i, rLo := lo,
            rM := m, rC := c, rB := b, rT := min (c * lo ^ k) cap,
            rA2 := min E cap, rA3 := min lo cap, rA4 := cap - min E cap })
        ((k * (4 * cap ^ 2 + 13 * cap + 20) + 2) +
          (s4a + (c + 1) * (2 * cap + 4) + 2 * cap + 20) +
          (s4b + 2 * cap + 2 * (min (c * lo ^ k) cap + b + min lo cap + i) + 20)) := by
  let cap := L + 1
  let E := c * lo ^ k + b + lo + i + 2
  obtain ⟨v3, s4a, hv3p, hs4a, hpow⟩ := fbPow_runsTo k hk v2
    { sIn := w.map some, rN := n, rLog := L, rI := i, rLo := lo, rM := m, rC := c, rB := b, rA3 := min lo cap } rfl rfl rfl rfl
  have hmc_eq : min (c * min (lo ^ k) cap) cap = min (c * lo ^ k) cap := by
    by_cases h1 : lo ^ k ≤ cap
    · rw [Nat.min_eq_left h1]
    · rw [Nat.min_eq_right (le_of_not_ge h1)]
      by_cases hc : c = 0
      · rw [hc]; simp
      · have : cap ≤ c * cap := Nat.le_mul_of_pos_left cap (by omega)
        have : cap ≤ c * lo ^ k := le_trans (le_of_not_ge h1) (Nat.le_mul_of_pos_left _ (by omega))
        omega
  obtain ⟨v4, s4b, hv4p, hs4b, hmul⟩ := fbMulC_runsTo k v3
    { sIn := w.map some, rN := n, rLog := L, rI := i, rLo := lo, rM := m, rC := c, rB := b, rT := min (lo ^ k) cap, rA3 := min lo cap, rA4 := s4a } (Nat.min_le_right _ _) rfl rfl rfl
  have hmul' : RunsTo (zakDiagFinTM2 k)
      (dCfg (some .fbMulCClearSlack) v3
        { sIn := w.map some, rN := n, rLog := L, rI := i, rLo := lo,
          rM := m, rC := c, rB := b, rT := min (lo ^ k) cap, rA3 := min lo cap, rA4 := s4a })
      (dCfg (some .fbEClearSlack) v4
        { sIn := w.map some, rN := n, rLog := L, rI := i, rLo := lo,
          rM := m, rC := c, rB := b, rT := min (c * lo ^ k) cap, rA3 := min lo cap, rA4 := s4b })
      (s4a + (c + 1) * (2 * cap + 4) + 2 * cap + 20) := by
    dsimp only [cap] at hmc_eq; rw [hmc_eq] at hmul; exact hmul
  obtain ⟨v5, hv5p, he⟩ := fbE_runsTo k v4
    { sIn := w.map some, rN := n, rLog := L, rI := i, rLo := lo, rM := m, rC := c, rB := b, rT := min (c * lo ^ k) cap, rA3 := min lo cap, rA4 := s4b } rfl rfl
  have hEsat : min (min (c * lo ^ k) cap + b + min lo cap + i + 2) cap = min E cap := by
    have := fbE_sat_eq cap c lo k b i
    rw [show min (c * min (lo ^ k) cap) cap = min (c * lo ^ k) cap from hmc_eq] at this; exact this
  have he' : RunsTo (zakDiagFinTM2 k)
      (dCfg (some .fbEClearSlack) v4
        { sIn := w.map some, rN := n, rLog := L, rI := i, rLo := lo,
          rM := m, rC := c, rB := b, rT := min (c * lo ^ k) cap, rA3 := min lo cap, rA4 := s4b })
      (dCfg (some .fbECheck) v5
        { sIn := w.map some, rN := n, rLog := L, rI := i, rLo := lo,
          rM := m, rC := c, rB := b, rT := min (c * lo ^ k) cap,
          rA2 := min E cap, rA3 := min lo cap, rA4 := cap - min E cap })
      (s4b + 2 * cap + 2 * (min (c * lo ^ k) cap + b + min lo cap + i) + 20) := by
    dsimp only at he; rw [hEsat] at he; exact he
  exact ⟨v5, s4a, s4b, by rw [hv5p, hv4p, hv3p, hvp], hs4a, hs4b, ((hpow.trans hmul').trans he').mono (by simp only [Nat.zero_add]; exact le_refl _)⟩

private lemma fbEvalBlock_runsTo (k n L i m c b lo : ℕ) (hk : 1 ≤ k) (v0 : DiagVar) (w : List Bool)
    (hi_le : i ≤ L) (hc_le : c ≤ L) (hb_le : b ≤ L)
    (hdec : decodeTripleBits i = (m, c, b))
    (hvp : v0.isP2 = decide (n = 2 ^ L)) :
    let cap := L + 1
    let E := c * lo ^ k + b + lo + i + 2
    ∃ v5, v5.isP2 = decide (n = 2 ^ L) ∧
      RunsTo (zakDiagFinTM2 k)
        (dCfg (some .fbAdd1I) v0 { sIn := w.map some, rN := n, rLog := L, rI := i, rLo := lo })
        (dCfg (some .fbECheck) v5
          { sIn := w.map some, rN := n, rLog := L, rI := i, rLo := lo,
            rM := m, rC := c, rB := b, rT := min (c * lo ^ k) cap,
            rA2 := min E cap, rA3 := min lo cap, rA4 := cap - min E cap })
        ((k + 1) * (4 * cap ^ 2 + 42 * cap + 84) + 2 * lo) := by
  obtain ⟨v2, hv2p, h1⟩ := fbEvalBlock_1 k n L i m c b lo v0 w hdec hvp
  obtain ⟨v5, s4a, s4b, hv5p, hs4a, hs4b, h2⟩ := fbEvalBlock_2 k n L i m c b lo hk v2 w hv2p
  refine ⟨v5, hv5p, (h1.trans h2).mono ?_⟩
  have hbd := findBlock_base_arith k L i lo c b s4a s4b (min (c * lo ^ k) (L + 1)) (min lo (L + 1))
    hi_le hc_le hb_le hs4a hs4b (Nat.min_le_right _ _) (Nat.min_le_right _ _)
  have hassoc : ((16 * i + 24) + (3 * L + 2 * lo + 10)) +
      (((k * (4 * (L + 1) ^ 2 + 13 * (L + 1) + 20) + 2) +
        (s4a + (c + 1) * (2 * (L + 1) + 4) + 2 * (L + 1) + 20)) +
        (s4b + 2 * (L + 1) + 2 * (min (c * lo ^ k) (L + 1) + b + min lo (L + 1) + i) + 20)) =
      (16 * i + 24) + (3 * L + 2 * lo + 10) +
        (k * (4 * (L + 1) ^ 2 + 13 * (L + 1) + 20) + 2) +
        (s4a + (c + 1) * (2 * (L + 1) + 4) + 2 * (L + 1) + 20) +
        (s4b + 2 * (L + 1) + 2 * (min (c * lo ^ k) (L + 1) + b + min lo (L + 1) + i) + 20) := by ring
  exact le_of_eq_of_le hassoc hbd

private lemma findBlock_runsTo (k n : ℕ) (hk : 1 ≤ k) (hn : 2 ≤ n) (v : DiagVar) (w : List Bool)
    (hvp : v.isP2 = decide (n = 2 ^ Nat.log 2 n)) :
    let i := (zakBigOPartition k).blockOf n - 1
    let (m, c, b) := decodeTripleBits i
    let lo := zakLoBigO k i
    let isEp := decide (n = zakHiBigO k i)
    let L := Nat.log 2 n
    ∃ v',
      RunsTo (zakDiagFinTM2 k)
        (dCfg (some .fbAdd1I) v { sIn := w.map some, rN := n, rLog := L, rLo := 2 })
        (dCfg (some (.decMod21 isEp ⟨0, by decide⟩)) v'
          { sIn := w.map some, rN := n, rLog := L, rI := i, rLo := lo,
            rM := m, rC := c, rB := b,
            rT := min (c * lo ^ k) (L + 1),
            rA2 := min (c * lo ^ k + b + lo + i + 2) (L + 1),
            rA3 := min lo (L + 1), rA4 := 0 })
        ((L + 1) * (k + 1) * (4 * (L + 1) ^ 2 + 50 * (L + 1) + 120) + 21 * n) := by
  let target := (zakBigOPartition k).blockOf n - 1
  let L := Nat.log 2 n
  let cap := L + 1
  have ht_pos : 1 ≤ (zakBigOPartition k).blockOf n := by
    by_contra h0
    have hz : (zakBigOPartition k).blockOf n = 0 := by omega
    have hhi := (zakBigOPartition k).le_hi_blockOf n
    rw [hz] at hhi; dsimp [zakBigOPartition] at hhi; omega
  have htarget_lo : zakLoBigO k target ≤ n := by
    have := (zakBigOPartition k).lo_blockOf_le n
    rw [show (zakBigOPartition k).blockOf n = target + 1 by omega] at this
    exact this
  have htarget_hi : n ≤ zakHiBigO k target := by
    have := (zakBigOPartition k).le_hi_blockOf n
    rw [show (zakBigOPartition k).blockOf n = target + 1 by omega] at this
    exact this
  -- Sum of zakHiBigO k j for j < r is ≤ 2 * zakLoBigO k r (using zakBigO_two_lo_le_hi)
  have hsum_hi : ∀ r : ℕ, ((List.range r).map (zakHiBigO k)).sum ≤ 2 * zakLoBigO k r := by
    intro r; induction r with
    | zero => simp [zakLoBigO]
    | succ r ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      have hlo : zakLoBigO k (r + 1) = zakHiBigO k r + 1 := rfl
      have h2 := zakBigO_two_lo_le_hi k r
      omega
  have hiter : ∀ (rem i : ℕ), target - i = rem → i ≤ target →
      ∀ (v0 : DiagVar), v0.isP2 = decide (n = 2 ^ L) →
      ∃ v',
        RunsTo (zakDiagFinTM2 k)
          (dCfg (some .fbAdd1I) v0 { sIn := w.map some, rN := n, rLog := L, rI := i, rLo := zakLoBigO k i })
          (dCfg (some (.decMod21 (decide (n = zakHiBigO k target)) ⟨0, by decide⟩)) v'
            { sIn := w.map some, rN := n, rLog := L, rI := target, rLo := zakLoBigO k target,
              rM := (decodeTripleBits target).1, rC := (decodeTripleBits target).2.1,
              rB := (decodeTripleBits target).2.2,
              rT := min ((decodeTripleBits target).2.1 * (zakLoBigO k target) ^ k) cap,
              rA2 := min ((decodeTripleBits target).2.1 * (zakLoBigO k target) ^ k +
                (decodeTripleBits target).2.2 + zakLoBigO k target + target + 2) cap,
              rA3 := min (zakLoBigO k target) cap, rA4 := 0 })
          (rem * ((k + 1) * (4 * cap ^ 2 + 50 * cap + 110)) +
            ((k + 1) * (4 * cap ^ 2 + 50 * cap + 110)) +
            9 * ((List.range target).map (zakHiBigO k)).sum -
            9 * ((List.range i).map (zakHiBigO k)).sum + 3 * zakLoBigO k target) := by
    intro rem; induction rem with
    | zero =>
      intro i hrem hle v0 hv0p
      have hit : i = target := by omega
      subst hit
      have hi_le : target ≤ L := zakBigO_index_le_log2 k target n htarget_lo
      have htb := decodeTripleBits_bounds target
      let m := (decodeTripleBits target).1
      let c := (decodeTripleBits target).2.1
      let b := (decodeTripleBits target).2.2
      let lo := zakLoBigO k target
      let E := c * lo ^ k + b + lo + target + 2
      have hhi_eq : zakHiBigO k target = 2 ^ E := by
        unfold zakHiBigO
        cases h : decodeTripleBits target with | mk m' cb => cases cb with | mk c' b' =>
        simp [c, b, lo, E, h]
      obtain ⟨v5, hv5p2, heval⟩ := fbEvalBlock_runsTo k n L target m c b lo hk v0 w
        hi_le (htb.2.1.trans hi_le) (htb.2.2.trans hi_le) rfl hv0p
      have hchk : ∃ v6,
          RunsTo (zakDiagFinTM2 k)
            (dCfg (some .fbECheck) v5
              { sIn := w.map some, rN := n, rLog := L, rI := target, rLo := lo,
                rM := m, rC := c, rB := b, rT := min (c * lo ^ k) cap,
                rA2 := min E cap, rA3 := min lo cap, rA4 := cap - min E cap })
            (dCfg (some (.decMod21 (decide (n = zakHiBigO k target)) ⟨0, by decide⟩)) v6
              { sIn := w.map some, rN := n, rLog := L, rI := target, rLo := lo,
                rM := m, rC := c, rB := b, rT := min (c * lo ^ k) cap,
                rA2 := min E cap, rA3 := min lo cap, rA4 := 0 }) 1 := by
        by_cases hep : n = zakHiBigO k target
        · have hEL : E = L := by
            have hn2 : n = 2 ^ E := by rwa [hhi_eq] at hep
            dsimp only [L]; rw [hn2]; exact (Nat.log_pow (b := 2) (by decide) E).symm
          have hsub1 : cap - min E cap = 1 := by omega
          have hp2t : v5.isP2 = true := by rw [hv5p2, hep, hhi_eq, hEL]; simp
          refine ⟨{ v5 with tick := none }, dStep_cfg _ _ _ _ _ _ ?_⟩
          simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, hep, decide_true,
            hsub1, List.replicate_succ, List.replicate_zero, List.head?_cons, List.tail_cons,
            List.head?_nil, List.tail_nil, Function.update_self, reduceCtorEq, decide_false, cond_false, cond_true,
            hp2t, Bool.and_self]
          congr 1; funext j; cases j <;> simp [DStacks.toFun]
        · have hlt : n < 2 ^ E := by
            rw [← hhi_eq]; exact lt_of_le_of_ne htarget_hi hep
          have hEL : L < E := by
            have hpowL : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
            by_contra hge
            have : 2 ^ E ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          have hsub0 : cap - min E cap = 0 := by omega
          refine ⟨{ v5 with tick := none }, dStep_cfg _ _ _ _ _ _ ?_⟩
          simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, hep, decide_false,
            hsub0, List.replicate_zero, List.head?_nil, List.tail_nil, decide_true, cond_true]
          congr 1; funext j; cases j <;> simp [DStacks.toFun]
      obtain ⟨v6, hck⟩ := hchk
      refine ⟨v6, (heval.trans hck).mono ?_⟩
      have hsub0 : 9 * ((List.range target).map (zakHiBigO k)).sum - 9 * ((List.range target).map (zakHiBigO k)).sum = 0 := Nat.sub_self _
      have := htb
      simp only [Nat.zero_mul, Nat.zero_add, Nat.add_sub_cancel]
      have hmul1 : (k + 1) * (4 * cap ^ 2 + 42 * cap + 84) + 1 ≤ (k + 1) * (4 * cap ^ 2 + 50 * cap + 110) := by
        have : (k + 1) * (4 * cap ^ 2 + 50 * cap + 110) = (k + 1) * (4 * cap ^ 2 + 42 * cap + 84) + (k + 1) * (8 * cap + 26) := by ring
        nlinarith
      calc ((k + 1) * (4 * cap ^ 2 + 42 * cap + 84) + 2 * lo) + 1
          = ((k + 1) * (4 * cap ^ 2 + 42 * cap + 84) + 1) + 2 * lo := by omega
        _ ≤ (k + 1) * (4 * cap ^ 2 + 50 * cap + 110) + 3 * lo := Nat.add_le_add hmul1 (by omega)
    | succ rem ih =>
      intro i hrem hle v0 hv0p
      have hlt_t : i < target := by omega
      have hlo_le : zakLoBigO k i ≤ n := by
        have hstep : zakLoBigO k (i + 1) ≤ zakLoBigO k target := by
          have hmono : ∀ a b, a ≤ b → zakLoBigO k a ≤ zakLoBigO k b := by
            intro a b hab; induction hab with
            | refl => omega
            | @step m' _ ihab =>
              have h1 := zakBigO_lo_le_hi k m'
              exact le_trans ihab (by change _ ≤ zakHiBigO k m' + 1; omega)
          exact hmono (i + 1) target (by omega)
        have h1 := zakBigO_lo_le_hi k i
        change zakHiBigO k i + 1 ≤ _ at hstep
        omega
      have hi_le : i ≤ L := zakBigO_index_le_log2 k i n hlo_le
      have htb := decodeTripleBits_bounds i
      let m := (decodeTripleBits i).1
      let c := (decodeTripleBits i).2.1
      let b := (decodeTripleBits i).2.2
      let lo := zakLoBigO k i
      let E := c * lo ^ k + b + lo + i + 2
      have hhi_eq : zakHiBigO k i = 2 ^ E := by
        unfold zakHiBigO
        cases h : decodeTripleBits i with | mk m' cb => cases cb with | mk c' b' =>
        simp [c, b, lo, E, h]
      have hhi_lt_n : zakHiBigO k i < n := by
        have hstep : zakLoBigO k (i + 1) ≤ zakLoBigO k target := by
          have hmono : ∀ a b, a ≤ b → zakLoBigO k a ≤ zakLoBigO k b := by
            intro a b hab; induction hab with
            | refl => omega
            | @step m' _ ihab =>
              have h1 := zakBigO_lo_le_hi k m'
              exact le_trans ihab (by change _ ≤ zakHiBigO k m' + 1; omega)
          exact hmono (i + 1) target (by omega)
        change zakHiBigO k i + 1 ≤ _ at hstep
        omega
      have hE_le_L : E ≤ L := by
        have h1 : 2 ^ E ≤ n := by rw [← hhi_eq]; exact le_of_lt hhi_lt_n
        exact Nat.le_log_of_pow_le (by decide) h1
      obtain ⟨v5, hv5p2, heval⟩ := fbEvalBlock_runsTo k n L i m c b lo hk v0 w
        hi_le (htb.2.1.trans hi_le) (htb.2.2.trans hi_le) rfl hv0p
      rw [Nat.min_eq_left (by omega : E ≤ cap)] at heval
      have hchk : ∃ v6 r4', r4' ≤ cap ∧ v6.isP2 = decide (n = 2 ^ L) ∧
          RunsTo (zakDiagFinTM2 k)
            (dCfg (some .fbECheck) v5
              { sIn := w.map some, rN := n, rLog := L, rI := i, rLo := lo,
                rM := m, rC := c, rB := b, rT := min (c * lo ^ k) cap,
                rA2 := E, rA3 := min lo cap, rA4 := cap - E })
            (dCfg (some .fbAdvClearM) v6
              { sIn := w.map some, rN := n, rLog := L, rI := i, rLo := lo,
                rM := m, rC := c, rB := b, rT := min (c * lo ^ k) cap,
                rA2 := E, rA3 := min lo cap, rA4 := r4' }) 1 := by
        by_cases hEqL : E = L
        · have hsub1 : cap - E = 1 := by omega
          have hnp2 : v5.isP2 = false := by
            rw [hv5p2]
            have hne : n ≠ 2 ^ L := by rw [← hEqL, ← hhi_eq]; omega
            simp [hne]
          refine ⟨{ v5 with tick := none }, 0, Nat.zero_le _, by simpa using hv5p2, dStep_cfg _ _ _ _ _ _ ?_⟩
          simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, hsub1,
            List.replicate_succ, List.replicate_zero, List.head?_cons, List.tail_cons,
            reduceCtorEq, decide_false, cond_false,
            hnp2, Bool.and_false]
          congr 1; funext j; cases j <;> simp [DStacks.toFun]
        · have hsub2 : List.replicate (cap - E) () = () :: () :: List.replicate (cap - E - 2) () := by
            have := List.replicate_succ (a := ()) (n := cap - E - 2)
            rw [show cap - E = (cap - E - 2) + 2 by omega]; rfl
          refine ⟨{ v5 with tick := some () }, cap - E - 2, by omega, hv5p2, dStep_cfg _ _ _ _ _ _ ?_⟩
          simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, hsub2,
            List.head?_cons, List.tail_cons,
            Function.update_self, reduceCtorEq, decide_false, Bool.false_and, cond_false]
          congr 1; funext j; cases j <;> simp [DStacks.toFun]
      obtain ⟨v6, r4', hr4', hv6p, hck⟩ := hchk
      have hadv := fbAdv_runsTo k v6
        { sIn := w.map some, rN := n, rLog := L, rI := i, rLo := lo,
          rM := m, rC := c, rB := b, rT := min (c * lo ^ k) cap,
          rA2 := E, rA3 := min lo cap, rA4 := r4' } rfl rfl
      have hnext_lo : 2 ^ E + 1 = zakLoBigO k (i + 1) := by
        simp only [zakLoBigO]
        cases h : decodeTripleBits i with | mk m' cb => cases cb with | mk c' b' =>
        simp [c, b, lo, E, h]
      dsimp only at hadv; rw [hnext_lo] at hadv
      obtain ⟨v', hrec⟩ := ih (i + 1) (by omega) (by omega) { v6 with tick := none } hv6p
      have hsum_step : ((List.range (i + 1)).map (zakHiBigO k)).sum =
          ((List.range i).map (zakHiBigO k)).sum + zakHiBigO k i := by
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      have hsum_le : ((List.range (i + 1)).map (zakHiBigO k)).sum ≤
          ((List.range target).map (zakHiBigO k)).sum := by
        have : ∀ a b, a ≤ b → ((List.range a).map (zakHiBigO k)).sum ≤ ((List.range b).map (zakHiBigO k)).sum := by
          intro a b hab; induction hab with
          | refl => omega
          | step _ ihab =>
            rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]; omega
        exact this (i + 1) target (by omega)
      refine ⟨v', (((heval.trans hck).trans hadv).trans hrec).mono ?_⟩
      have hmb : m ≤ L := htb.1.trans hi_le
      have hcb : c ≤ L := htb.2.1.trans hi_le
      have hbb : b ≤ L := htb.2.2.trans hi_le
      have hmt : min (c * lo ^ k) cap ≤ cap := Nat.min_le_right _ _
      have hml : min lo cap ≤ cap := Nat.min_le_right _ _
      have hlo_hi : lo ≤ zakHiBigO k i := zakBigO_lo_le_hi k i
      have h2E : 2 ^ E = zakHiBigO k i := hhi_eq.symm
      dsimp only [cap] at hmt hml hr4' ⊢
      let K := (k + 1) * (4 * (L + 1) ^ 2 + 50 * (L + 1) + 110)
      have hK_slack : (k + 1) * (4 * (L + 1) ^ 2 + 42 * (L + 1) + 84) + (7 * (L + 1) + 25) ≤ K := by
        have hdist : K = (k + 1) * (4 * (L + 1) ^ 2 + 42 * (L + 1) + 84) + (k + 1) * (8 * (L + 1) + 26) := by dsimp [K]; ring
        have hlin : 7 * (L + 1) + 25 ≤ (k + 1) * (8 * (L + 1) + 26) := by nlinarith
        omega
      have hadv_bd : m + c + b + min (c * lo ^ k) (L + 1) + min lo (L + 1) + r4' + lo + 6 * 2 ^ E + E + 24 ≤
          7 * (L + 1) + 24 + 7 * zakHiBigO k i := by
        rw [h2E]; omega
      have hstep_bd :
          (((k + 1) * (4 * (L + 1) ^ 2 + 42 * (L + 1) + 84) + 2 * lo) + 1 +
            (m + c + b + min (c * lo ^ k) (L + 1) + min lo (L + 1) + r4' + lo + 6 * 2 ^ E + E + 24)) ≤
          K + 9 * zakHiBigO k i := by
        calc _ ≤ ((k + 1) * (4 * (L + 1) ^ 2 + 42 * (L + 1) + 84) + 2 * zakHiBigO k i) + 1 +
                (7 * (L + 1) + 24 + 7 * zakHiBigO k i) :=
              Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hlo_hi) _) 1) hadv_bd
          _ = ((k + 1) * (4 * (L + 1) ^ 2 + 42 * (L + 1) + 84) + (7 * (L + 1) + 25)) + 9 * zakHiBigO k i := by ring
          _ ≤ K + 9 * zakHiBigO k i := Nat.add_le_add_right hK_slack _
      have hsub_eq : 9 * ((List.range target).map (zakHiBigO k)).sum - 9 * ((List.range i).map (zakHiBigO k)).sum =
          9 * zakHiBigO k i + (9 * ((List.range target).map (zakHiBigO k)).sum - 9 * ((List.range (i + 1)).map (zakHiBigO k)).sum) := by omega
      have hreml : rem * K + K = (rem + 1) * K := by dsimp [K]; ring
      let ST := ((List.range target).map (zakHiBigO k)).sum
      let SI := ((List.range i).map (zakHiBigO k)).sum
      let SI1 := ((List.range (i + 1)).map (zakHiBigO k)).sum
      have hsum_t1 : SI1 ≤ ST := hsum_le
      have hsum_t0 : SI ≤ ST := by omega
      have htot := Nat.add_le_add_right hstep_bd (rem * K + K + 9 * ST - 9 * SI1 + 3 * zakLoBigO k target)
      have htot_eq : (K + 9 * zakHiBigO k i) + (rem * K + K + 9 * ST - 9 * SI1 + 3 * zakLoBigO k target) =
          (rem + 1) * K + K + 9 * ST - 9 * SI + 3 * zakLoBigO k target := by
        calc (K + 9 * zakHiBigO k i) + (rem * K + K + 9 * ST - 9 * SI1 + 3 * zakLoBigO k target)
            = (rem * K + K) + K + (9 * zakHiBigO k i + (9 * ST - 9 * SI1)) + 3 * zakLoBigO k target := by omega
          _ = (rem + 1) * K + K + (9 * ST - 9 * SI) + 3 * zakLoBigO k target := by rw [hreml, ← hsub_eq]
          _ = (rem + 1) * K + K + 9 * ST - 9 * SI + 3 * zakLoBigO k target := by omega
      exact le_trans htot (le_of_eq htot_eq)
  obtain ⟨v', hr⟩ := hiter target 0 (by omega) (by omega) v hvp
  refine ⟨v', hr.mono ?_⟩
  have ht_le : target ≤ L := zakBigO_index_le_log2 k target n htarget_lo
  have hs := hsum_hi target
  have h1 : (target + 1) * ((k + 1) * (4 * cap ^ 2 + 50 * cap + 110)) ≤
      cap * (k + 1) * (4 * cap ^ 2 + 50 * cap + 120) := by
    calc (target + 1) * ((k + 1) * (4 * cap ^ 2 + 50 * cap + 110))
        ≤ cap * ((k + 1) * (4 * cap ^ 2 + 50 * cap + 110)) := Nat.mul_le_mul_right _ (by omega)
      _ = cap * (k + 1) * (4 * cap ^ 2 + 50 * cap + 110) := by ring
      _ ≤ cap * (k + 1) * (4 * cap ^ 2 + 50 * cap + 120) := Nat.mul_le_mul_left _ (by omega)
  have hdist : target * ((k + 1) * (4 * cap ^ 2 + 50 * cap + 110)) +
      (k + 1) * (4 * cap ^ 2 + 50 * cap + 110) =
      (target + 1) * ((k + 1) * (4 * cap ^ 2 + 50 * cap + 110)) := by ring
  have h19 : 9 * ((List.range target).map (zakHiBigO k)).sum + 3 * zakLoBigO k target ≤ 21 * n := by omega
  simp only [List.range_zero, List.map_nil, List.sum_nil, Nat.mul_zero, Nat.sub_zero] at hr ⊢
  calc target * ((k + 1) * (4 * cap ^ 2 + 50 * cap + 110)) +
        (k + 1) * (4 * cap ^ 2 + 50 * cap + 110) +
        9 * ((List.range target).map (zakHiBigO k)).sum + 3 * zakLoBigO k target
      = (target + 1) * ((k + 1) * (4 * cap ^ 2 + 50 * cap + 110)) +
        (9 * ((List.range target).map (zakHiBigO k)).sum + 3 * zakLoBigO k target) := by rw [← hdist]; omega
    _ ≤ cap * (k + 1) * (4 * cap ^ 2 + 50 * cap + 120) + 21 * n := Nat.add_le_add h1 h19

/-- **Phase 3 (`[PROVED]`):** `decMod21` + `decRewind` decodes `rM = m` into `sProg = natToProg m`. -/
private lemma decMod21_runsTo (k : ℕ) (isEp : Bool) (m : ℕ) (v : DiagVar) (s : DStacks)
    (hM : s.rM = m) (hQ : s.rQ = 0) (hP : s.sProg = []) (hPT : s.sProgTmp = []) :
    ∃ v',
      RunsTo (zakDiagFinTM2 k) (dCfg (some (.decMod21 isEp ⟨0, by decide⟩)) v s)
        (dCfg (some (if isEp then .epClrE else .intClrE)) v'
          { s with rM := 0, rQ := 0, sProg := natToProg m, sProgTmp := [] })
        (6 * m + 10) := by
  have hpass : ∀ (val : ℕ) (rem : Fin 21) (q0 : ℕ) (w : DiagVar) (t : DStacks),
      t.rM = val → t.rQ = q0 →
      ∃ w',
        RunsTo (zakDiagFinTM2 k) (dCfg (some (.decMod21 isEp rem)) w t)
          (dCfg (some (.decMod21 isEp ⟨(val + rem.val) % 21, Nat.mod_lt _ (by decide)⟩)) w'
            { t with rM := 0, rQ := q0 + (val + rem.val) / 21 })
          val := by
    intro val; induction val with
    | zero =>
      intro rem q0 w t hM' hQ'
      have heq : (⟨(0 + rem.val) % 21, Nat.mod_lt _ (by decide)⟩ : Fin 21) = rem := by
        ext; dsimp; omega
      have hdiv0 : (0 + rem.val) / 21 = 0 := Nat.div_eq_of_lt (by omega)
      have hteq : ({ t with rM := 0, rQ := q0 + 0 } : DStacks) = t := by
        cases t; simp at hM' hQ' ⊢; exact ⟨hM'.symm, hQ'.symm⟩
      rw [heq, hdiv0, hteq]; exact ⟨w, RunsTo.refl _ _⟩
    | succ val ih =>
      intro rem q0 w t hM' hQ'
      by_cases hlt : rem.val < 20
      · have hs1 : RunsTo (zakDiagFinTM2 k) (dCfg (some (.decMod21 isEp rem)) w t)
            (dCfg (some (.decMod21 isEp ⟨rem.val + 1, by omega⟩)) { w with tick := some () }
              { t with rM := val }) 1 := by
          refine dStep_cfg _ _ _ _ _ _ ?_
          simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, hM', List.replicate_succ,
            List.head?_cons, List.tail_cons, reduceCtorEq, decide_false, cond_false, hlt, ↓reduceDIte]
          congr 1; funext j; cases j <;> simp [DStacks.toFun]
        obtain ⟨w', hrec⟩ := ih ⟨rem.val + 1, by omega⟩ q0 { w with tick := some () }
          { t with rM := val } rfl hQ'
        have hrem_eq : (⟨(val + (rem.val + 1)) % 21, Nat.mod_lt _ (by decide)⟩ : Fin 21) =
            ⟨(val + 1 + rem.val) % 21, Nat.mod_lt _ (by decide)⟩ := by ext; dsimp; omega
        have hdiv_eq : (val + (rem.val + 1)) / 21 = (val + 1 + rem.val) / 21 := by congr 1; omega
        refine ⟨w', ?_⟩
        rw [hrem_eq, hdiv_eq] at hrec
        exact (hs1.trans hrec).mono (by omega)
      · have hr20 : rem.val = 20 := by omega
        have hs1 : RunsTo (zakDiagFinTM2 k) (dCfg (some (.decMod21 isEp rem)) w t)
            (dCfg (some (.decMod21 isEp ⟨0, by decide⟩)) { w with tick := some () }
              { t with rM := val, rQ := q0 + 1 }) 1 := by
          refine dStep_cfg _ _ _ _ _ _ ?_
          simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, hM', List.replicate_succ,
            List.head?_cons, List.tail_cons, reduceCtorEq, decide_false, cond_false, hlt, ↓reduceDIte]
          congr 1; funext j; cases j <;> simp [DStacks.toFun, List.replicate_succ, hQ']
        obtain ⟨w', hrec⟩ := ih ⟨0, by decide⟩ (q0 + 1) { w with tick := some () }
          { t with rM := val, rQ := q0 + 1 } rfl rfl
        have hrem_eq : (⟨(val + 0) % 21, Nat.mod_lt _ (by decide)⟩ : Fin 21) =
            ⟨(val + 1 + rem.val) % 21, Nat.mod_lt _ (by decide)⟩ := by ext; dsimp; omega
        have hdiv_eq : q0 + 1 + (val + 0) / 21 = q0 + (val + 1 + rem.val) / 21 := by omega
        refine ⟨w', ?_⟩
        rw [hrem_eq, hdiv_eq] at hrec
        exact (hs1.trans hrec).mono (by omega)
  have hloop : ∀ (val : ℕ) (acc : List ProgSym) (w : DiagVar) (t : DStacks),
      t.rM = val → t.rQ = 0 → t.sProgTmp = acc →
      ∃ w',
        RunsTo (zakDiagFinTM2 k) (dCfg (some (.decMod21 isEp ⟨0, by decide⟩)) w t)
          (dCfg (some (.decRewind isEp)) w'
            { t with rM := 0, rQ := 0, sProgTmp := (natToProg val).reverse ++ acc })
          (5 * val + 4) := by
    intro val; induction val using Nat.strongRecOn with
    | ind val ih =>
      intro acc w t hM' hQ' hPT'
      obtain ⟨w1, hp⟩ := hpass val ⟨0, by decide⟩ 0 w t hM' hQ'
      simp only [Nat.add_zero, Nat.zero_add] at hp
      by_cases hmod0 : val % 21 = 0
      · have hnt : natToProg val = [] := by
          unfold natToProg
          by_cases hv0 : val = 0
          · simp [hv0]
          · simp [hv0, hmod0]
        have hrf : (⟨val % 21, Nat.mod_lt _ (by decide)⟩ : Fin 21) = ⟨0, by decide⟩ := by
          ext; exact hmod0
        rw [hrf] at hp
        have hs1 : RunsTo (zakDiagFinTM2 k)
            (dCfg (some (.decMod21 isEp ⟨0, by decide⟩)) w1 { t with rM := 0, rQ := val / 21 })
            (dCfg (some (.decClearQ isEp)) { w1 with tick := none } { t with rM := 0, rQ := val / 21 }) 1 := by
          refine dStep_cfg _ _ _ _ _ _ ?_
          simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, List.replicate_zero,
            List.head?_nil, List.tail_nil, decide_true, cond_true, ↓reduceDIte]
          congr 1; funext j; cases j <;> simp [DStacks.toFun]
        have hcl := dClearU_runsTo (k := k) (.decClearQ isEp) (.decRewind isEp) .rQ rfl rfl (val / 21)
          { w1 with tick := none } ({ t with rM := 0, rQ := val / 21 } : DStacks).toFun rfl
        have hcleq : (Function.update ({ t with rM := 0, rQ := val / 21 } : DStacks).toFun .rQ [] : ∀ j, List (diagΓ j)) =
            ({ t with rM := 0, rQ := 0, sProgTmp := acc } : DStacks).toFun := by
          funext j; cases j <;> simp [DStacks.toFun, hPT']
        dsimp only at hcl; rw [hcleq] at hcl
        refine ⟨{ w1 with tick := none }, ?_⟩
        simp only [hnt, List.reverse_nil, List.nil_append]
        exact ((hp.trans hs1).trans hcl).mono (by omega)
      · have hpos : val ≠ 0 := by intro h; subst h; simp at hmod0
        have hrange : 1 ≤ val % 21 ∧ val % 21 ≤ 20 := by have := Nat.mod_lt val (by decide : 0 < 21); omega
        let sym : ProgSym := ProgSym.equivFin.symm ⟨val % 21 - 1, by omega⟩
        have hnt : natToProg val = sym :: natToProg (val / 21) := by
          conv_lhs => unfold natToProg
          simp only [hpos, ↓reduceDIte, hrange, and_self, sym]
        have hs1 : RunsTo (zakDiagFinTM2 k)
            (dCfg (some (.decMod21 isEp ⟨val % 21, Nat.mod_lt _ (by decide)⟩)) w1
              { t with rM := 0, rQ := val / 21 })
            (dCfg (some (.decMoveQ isEp)) { w1 with tick := none }
              { t with rM := 0, rQ := val / 21, sProgTmp := sym :: acc }) 1 := by
          refine dStep_cfg _ _ _ _ _ _ ?_
          simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, List.replicate_zero,
            List.head?_nil, List.tail_nil, decide_true, cond_true, hmod0, ↓reduceDIte, hPT', sym]
          congr 1; funext j; cases j <;> simp [DStacks.toFun]
        have hmv := dMoveU_runsTo (k := k) (.decMoveQ isEp) (.decMod21 isEp ⟨0, by decide⟩) .rQ .rM rfl rfl
          (by decide) rfl (val / 21) 0 { w1 with tick := none }
          ({ t with rM := 0, rQ := val / 21, sProgTmp := sym :: acc } : DStacks).toFun rfl rfl
        have hmveq : (Function.update (Function.update
            ({ t with rM := 0, rQ := val / 21, sProgTmp := sym :: acc } : DStacks).toFun .rQ [])
            .rM (dRep .rM rfl (val / 21 + 0)) : ∀ j, List (diagΓ j)) =
            ({ t with rM := val / 21, rQ := 0, sProgTmp := sym :: acc } : DStacks).toFun := by
          funext j; cases j <;> simp [DStacks.toFun, dRep]
        dsimp only at hmv; rw [hmveq] at hmv
        obtain ⟨w', hrec⟩ := ih (val / 21) (Nat.div_lt_self (Nat.pos_of_ne_zero hpos) (by decide))
          (sym :: acc) { w1 with tick := none }
          { t with rM := val / 21, rQ := 0, sProgTmp := sym :: acc } rfl rfl rfl
        have hrev : (natToProg (val / 21)).reverse ++ (sym :: acc) = (natToProg val).reverse ++ acc := by
          rw [hnt, List.reverse_cons, List.append_assoc]; rfl
        rw [hrev] at hrec
        refine ⟨w', (((hp.trans hs1).trans hmv).trans hrec).mono (by omega)⟩
  have hrew : ∀ (src dst : List ProgSym) (w : DiagVar) (t : DStacks),
      t.sProgTmp = src → t.sProg = dst →
      ∃ w', RunsTo (zakDiagFinTM2 k) (dCfg (some (.decRewind isEp)) w t)
        (dCfg (some (if isEp then .epClrE else .intClrE)) w'
          { t with sProgTmp := [], sProg := src.reverse ++ dst }) (src.length + 1) := by
    intro src; induction src with
    | nil =>
      intro dst w t hPT' hP'
      refine ⟨{ w with sym := none }, dStep_cfg _ _ _ _ _ _ ?_⟩
      simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, hPT', List.head?_nil, List.tail_nil,
        decide_true, cond_true, List.reverse_nil, List.nil_append]
      congr 1; funext j; cases j <;> simp [DStacks.toFun, hP']
    | cons sym tl ih =>
      intro dst w t hPT' hP'
      have hs1 : RunsTo (zakDiagFinTM2 k) (dCfg (some (.decRewind isEp)) w t)
          (dCfg (some (.decRewind isEp)) { w with sym := some sym }
            { t with sProgTmp := tl, sProg := sym :: dst }) 1 := by
        refine dStep_cfg _ _ _ _ _ _ ?_
        simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, hPT', List.head?_cons, List.tail_cons,
          reduceCtorEq, decide_false, cond_false, Option.getD_some]
        congr 1; funext j; cases j <;> simp [DStacks.toFun, hP']
      obtain ⟨w', hrec⟩ := ih (sym :: dst) { w with sym := some sym }
        { t with sProgTmp := tl, sProg := sym :: dst } rfl rfl
      have hrev : tl.reverse ++ (sym :: dst) = (sym :: tl).reverse ++ dst := by
        rw [List.reverse_cons, List.append_assoc]; rfl
      rw [hrev] at hrec
      refine ⟨w', (hs1.trans hrec).mono (by simp; omega)⟩
  obtain ⟨v1, hl⟩ := hloop m [] v s hM hQ hPT
  simp only [List.append_nil] at hl
  obtain ⟨v', hrw⟩ := hrew (natToProg m).reverse [] v1
    { s with rM := 0, rQ := 0, sProgTmp := (natToProg m).reverse } rfl hP
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hrw
  have hplen : (natToProg m).length ≤ m := natToProg_length_le m
  exact ⟨v', (hl.trans hrw).mono (by omega)⟩

/-- Generic `intPowOuter` / `intMulCOuter` exact (non-saturated) multiplication loop. -/
private lemma exactMulLoop_runsTo {k : ℕ} (lpOuter lpInner lpRest lpExit : DSt k)
    (ctr base acc save : DiagK)
    (hc : diagΓ ctr = Unit) (hb : diagΓ base = Unit) (ha : diagΓ acc = Unit) (hsv : diagΓ save = Unit)
    (h1 : ctr ≠ base) (h2 : ctr ≠ acc) (h3 : ctr ≠ save)
    (h4 : base ≠ save) (h5 : base ≠ acc) (h6 : save ≠ acc)
    (hOuter : zakDiagProg k lpOuter =
      TM2.Stmt.pop ctr (fun v x => { v with tick := hc ▸ x })
        (TM2.Stmt.branch (fun v => decide (v.tick = none))
          (TM2.Stmt.goto (fun _ => lpExit)) (TM2.Stmt.goto (fun _ => lpInner))))
    (hInner : zakDiagProg k lpInner =
      TM2.Stmt.pop base (fun v x => { v with tick := hb ▸ x })
        (TM2.Stmt.branch (fun v => decide (v.tick = none))
          (TM2.Stmt.goto (fun _ => lpRest))
          (TM2.Stmt.push save (fun _ => hsv.symm ▸ ())
            (TM2.Stmt.push acc (fun _ => ha.symm ▸ ()) (TM2.Stmt.goto (fun _ => lpInner))))))
    (hRest : zakDiagProg k lpRest = dMoveU save base hsv hb lpRest lpOuter) :
    ∀ (m bv av : ℕ) (v : DiagVar) (S : ∀ j, List (diagΓ j)),
      S ctr = dRep ctr hc m → S base = dRep base hb bv → S acc = dRep acc ha av → S save = [] →
      RunsTo (zakDiagFinTM2 k) ⟨some lpOuter, v, S⟩
        ⟨some lpExit, { v with tick := none },
          (Function.update (Function.update S ctr []) acc (dRep acc ha (m * bv + av)) : ∀ j, List (diagΓ j))⟩
        (m * (2 * bv + 3) + 1) := by
  intro m; induction m with
  | zero =>
    intro bv av v S hC _ hA _
    refine (RunsTo.step ((dStep_eq (k := k) lpOuter v S).trans (congrArg some ?_))).mono (by simp); rw [hOuter]
    have hnil : S ctr = [] := hC.trans (dRep_zero ctr hc)
    simp only [TM2.stepAux, hnil, List.head?_nil, List.tail_nil, cast_opt_none_unit hc,
      decide_true, cond_true, Nat.zero_mul, Nat.zero_add]
    congr 1; funext j
    by_cases ja : j = acc
    · subst ja; simp [h2.symm, hA]
    · by_cases jc : j = ctr
      · subst jc; simp [ja]
      · simp [ja, jc]
  | succ m ih =>
    intro bv av v S hC hB hA hSv
    let S1 : ∀ j, List (diagΓ j) := Function.update S ctr (dRep ctr hc m)
    have hst : RunsTo (zakDiagFinTM2 k) ⟨some lpOuter, v, S⟩
        ⟨some lpInner, { v with tick := some () }, S1⟩ 1 := by
      refine (RunsTo.step ((dStep_eq (k := k) lpOuter v S).trans (congrArg some ?_))).mono (by simp); rw [hOuter]
      have hcons : S ctr = (hc.symm ▸ ()) :: dRep ctr hc m := hC.trans (dRep_succ ctr hc m)
      simp only [TM2.stepAux, hcons, List.head?_cons, List.tail_cons, cast_opt_some_unit hc _,
        reduceCtorEq, decide_false, cond_false, S1]; rfl
    have hdupl := dDuplU_runsTo (k := k) lpInner lpRest base save acc hb hsv ha h4 h5 h6 hInner
      bv 0 av { v with tick := some () } S1
      (by simp [S1, h1.symm, hB]) (by simp [S1, h3.symm, hSv, dRep_zero]) (by simp [S1, h2.symm, hA])
    let S2 : ∀ j, List (diagΓ j) :=
      Function.update (Function.update (Function.update S1 base [])
        save (dRep save hsv bv)) acc (dRep acc ha (bv + av))
    have hS2eq : (Function.update (Function.update (Function.update S1 base [])
        save (dRep save hsv (bv + 0))) acc (dRep acc ha (bv + av)) : ∀ j, List (diagΓ j)) = S2 := by simp [S2]
    dsimp only at hdupl; rw [hS2eq] at hdupl
    have hmv := dMoveU_runsTo (k := k) lpRest lpOuter save base hsv hb h4.symm hRest
      bv 0 { v with tick := none } S2 (by dsimp only [S2]; rw [Function.update_of_ne h6, Function.update_self]) (by dsimp only [S2, S1]; rw [Function.update_of_ne h5, Function.update_of_ne h4, Function.update_self]; exact (dRep_zero base hb).symm)
    let S3 : ∀ j, List (diagΓ j) :=
      Function.update (Function.update S1 acc (dRep acc ha (bv + av))) base (dRep base hb bv)
    have hS3eq : (Function.update (Function.update S2 save []) base (dRep base hb (bv + 0)) : ∀ j, List (diagΓ j)) = S3 := by
      funext j
      by_cases jb : j = base
      · subst jb; simp [S3]
      · by_cases jsv : j = save
        · subst jsv; simp [S3, S1, jb, h6, h3.symm, hSv]
        · by_cases ja : j = acc
          · subst ja; simp [S2, S3, jb, jsv]
          · simp [S2, S3, jb, jsv, ja]
    dsimp only at hmv; rw [hS3eq] at hmv
    have hrec := ih bv (bv + av) { v with tick := none } S3
      (by simp [S3, S1, h1, h2]) (by simp [S3]) (by simp [S3, h5.symm])
      (by simp [S3, S1, h4.symm, h6, h3.symm, hSv])
    have hup : (Function.update (Function.update S3 ctr []) acc (dRep acc ha (m * bv + (bv + av))) : ∀ j, List (diagΓ j)) =
        Function.update (Function.update S ctr []) acc (dRep acc ha ((m + 1) * bv + av)) := by
      funext j
      by_cases ja : j = acc
      · subst ja; simp [show m * bv + (bv + av) = (m + 1) * bv + av by ring]
      · by_cases jc : j = ctr
        · subst jc; simp [ja]
        · by_cases jb : j = base
          · subst jb; simp [S3, ja, jc, hB]
          · simp [S3, S1, ja, jc, jb]
    dsimp only at hrec; rw [hup] at hrec
    exact (((hst.trans hdupl).trans hmv).trans hrec).mono (by nlinarith)

/-- **Phase 4 (`[PROVED]`):** Interior branch (`n < zakHiBigO k i`): `zakDiagFinTM2 k` simulates
`decodeV2 m` on `(1^(n+1), w.take(t+1))` for `t = c * (n+1)^k + b` steps and outputs its exact result. -/
private lemma intBuildS0_runsTo (k m acc : ℕ) (w0 : DiagVar) (u : DStacks)
    (hN : u.rN = m) (h5 : u.rA5 = acc) (hs0' : u.s0 = List.replicate acc true) :
    RunsTo (zakDiagFinTM2 k) (dCfg (some .intBuildS0) w0 u)
      (dCfg (some .intRestNS0) { w0 with tick := none }
        { u with rN := 0, rA5 := acc + m, s0 := List.replicate (acc + m + 1) true }) (m + 1) := by
  induction m generalizing acc w0 u with
  | zero =>
    refine dStep_cfg _ _ _ _ _ _ ?_
    simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, hN, List.replicate_zero,
      List.head?_nil, List.tail_nil,
      Function.update_of_ne (by decide : DiagK.rN ≠ DiagK.s0),
      decide_true, cond_true, hs0', Nat.add_zero]
    congr 1; funext j; cases j <;> simp [DStacks.toFun, h5, List.replicate_succ]
  | succ m ih =>
    have hst : RunsTo (zakDiagFinTM2 k) (dCfg (some .intBuildS0) w0 u)
        (dCfg (some .intBuildS0) { w0 with tick := some () }
          { u with rN := m, rA5 := acc + 1, s0 := List.replicate (acc + 1) true }) 1 := by
      refine dStep_cfg _ _ _ _ _ _ ?_
      simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, hN, List.replicate_succ,
        List.head?_cons, List.tail_cons,
        Function.update_of_ne (by decide : DiagK.rN ≠ DiagK.s0),
        reduceCtorEq, decide_false, cond_false, hs0']
      congr 1; funext j; cases j <;> simp [DStacks.toFun, List.replicate_succ, h5]
    have hrec := ih (acc + 1) { w0 with tick := some () }
      { u with rN := m, rA5 := acc + 1, s0 := List.replicate (acc + 1) true } rfl rfl rfl
    have hfe : ({ u with rN := 0, rA5 := acc + 1 + m, s0 := List.replicate (acc + 1 + m + 1) true } : DStacks) =
        { u with rN := 0, rA5 := acc + (m + 1), s0 := List.replicate (acc + (m + 1) + 1) true } := by
      rw [show acc + 1 + m = acc + (m + 1) by omega]
    rw [hfe] at hrec; exact (hst.trans hrec).mono (by omega)

private lemma intCopyT_runsTo (k m acc : ℕ) (w0 : DiagVar) (u : DStacks)
    (hT' : u.rT = m) (hCk : u.rClock = acc) (hA : u.rA = acc) :
    RunsTo (zakDiagFinTM2 k) (dCfg (some .intCopyT) w0 u)
      (dCfg (some .intCopyW) { w0 with tick := none }
        { u with rT := 0, rClock := acc + m, rA := acc + m + 1 }) (m + 1) := by
  induction m generalizing acc w0 u with
  | zero =>
    refine dStep_cfg _ _ _ _ _ _ ?_
    simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, hT', List.replicate_zero,
      List.head?_nil, List.tail_nil, decide_true, cond_true, Nat.add_zero]
    congr 1; funext j; cases j <;> simp [DStacks.toFun, hCk, hA, List.replicate_succ]
  | succ m ih =>
    have hst : RunsTo (zakDiagFinTM2 k) (dCfg (some .intCopyT) w0 u)
        (dCfg (some .intCopyT) { w0 with tick := some () }
          { u with rT := m, rClock := acc + 1, rA := acc + 1 }) 1 := by
      refine dStep_cfg _ _ _ _ _ _ ?_
      simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, hT', List.replicate_succ,
        List.head?_cons, List.tail_cons, reduceCtorEq, decide_false, cond_false]
      congr 1; funext j; cases j <;> simp [DStacks.toFun, List.replicate_succ, hCk, hA]
    have hrec := ih (acc + 1) { w0 with tick := some () }
      { u with rT := m, rClock := acc + 1, rA := acc + 1 } rfl rfl rfl
    have hfe : ({ u with rT := 0, rClock := acc + 1 + m, rA := acc + 1 + m + 1 } : DStacks) =
        { u with rT := 0, rClock := acc + (m + 1), rA := acc + (m + 1) + 1 } := by
      congr 1 <;> omega
    rw [hfe] at hrec; exact (hst.trans hrec).mono (by omega)

private lemma intCopyW_runsTo (k m : ℕ) (wl acc : List Bool) (w0 : DiagVar) (u : DStacks)
    (hA' : u.rA = m) (hIn : u.sIn = wl.map some) (hWT : u.sWTmp = acc) :
    ∃ w' rem a', a' ≤ m ∧ rem.length ≤ wl.length ∧
      RunsTo (zakDiagFinTM2 k) (dCfg (some .intCopyW) w0 u)
        (dCfg (some .intRevW) w' { u with rA := a', sIn := rem, sWTmp := (wl.take m).reverse ++ acc })
        (m + 1) := by
  induction m generalizing wl acc w0 u with
  | zero =>
    refine ⟨{ w0 with tick := none }, u.sIn, 0, le_refl _, by rw [hIn, List.length_map], dStep_cfg _ _ _ _ _ _ ?_⟩
    simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, hA', List.replicate_zero,
      List.head?_nil, List.tail_nil, decide_true, cond_true, List.take_zero, List.reverse_nil, List.nil_append]
    congr 1; funext j; cases j <;> simp [DStacks.toFun, hWT]
  | succ m ih =>
    cases wl with
    | nil =>
      refine ⟨{ w0 with tick := some (), optB := none }, [], m, by omega, by simp, (dStep_cfg _ _ _ _ _ _ ?_).mono (by omega)⟩
      simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, hA', hIn, List.map_nil,
        List.replicate_succ, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil,
        Function.update_of_ne (by decide : DiagK.sIn ≠ DiagK.rA),
        reduceCtorEq, decide_false, cond_false, List.take_nil, List.reverse_nil, List.nil_append]
      congr 1; funext j; cases j <;> simp [DStacks.toFun, hWT]
    | cons bit tl =>
      have hst : RunsTo (zakDiagFinTM2 k) (dCfg (some .intCopyW) w0 u)
          (dCfg (some .intCopyW) { w0 with tick := some (), optB := some (some bit) }
            { u with rA := m, sIn := tl.map some, sWTmp := bit :: acc }) 1 := by
        refine dStep_cfg _ _ _ _ _ _ ?_
        cases bit with
        | false =>
          simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, hA', hIn, List.map_cons,
            List.replicate_succ, List.head?_cons, List.tail_cons,
            Function.update_of_ne (by decide : DiagK.sIn ≠ DiagK.rA),
            reduceCtorEq, decide_false, cond_false, decide_true, cond_true]
          congr 1; funext j; cases j <;> simp [DStacks.toFun, hWT]
        | true =>
          simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, hA', hIn, List.map_cons,
            List.replicate_succ, List.head?_cons, List.tail_cons,
            Function.update_of_ne (by decide : DiagK.sIn ≠ DiagK.rA),
            Option.some.injEq, reduceCtorEq, decide_false, cond_false, decide_true, cond_true]
          congr 1; funext j; cases j <;> simp [DStacks.toFun, hWT]
      obtain ⟨w', rem, a', ha', hrlen, hrec⟩ := ih tl (bit :: acc)
        { w0 with tick := some (), optB := some (some bit) }
        { u with rA := m, sIn := tl.map some, sWTmp := bit :: acc } rfl rfl rfl
      have hrev : (tl.take m).reverse ++ (bit :: acc) = ((bit :: tl).take (m + 1)).reverse ++ acc := by
        simp [List.take_succ_cons, List.reverse_cons, List.append_assoc]
      rw [hrev] at hrec
      exact ⟨w', rem, a', by omega, by simp; omega, (hst.trans hrec).mono (by omega)⟩

private lemma intRevW_runsTo (k : ℕ) (src dst : List Bool) (w0 : DiagVar) (u : DStacks)
    (hWT : u.sWTmp = src) (h1 : u.s1 = dst) :
    ∃ w', RunsTo (zakDiagFinTM2 k) (dCfg (some .intRevW) w0 u)
      (dCfg (some .intRun) w' { u with sWTmp := [], s1 := src.reverse ++ dst }) (src.length + 1) := by
  induction src generalizing dst w0 u with
  | nil =>
    refine ⟨{ w0 with bit := none }, dStep_cfg _ _ _ _ _ _ ?_⟩
    simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, hWT, List.head?_nil, List.tail_nil,
      decide_true, cond_true, List.reverse_nil, List.nil_append]
    congr 1; funext j; cases j <;> simp [DStacks.toFun, h1]
  | cons bit tl ih =>
    have hst : RunsTo (zakDiagFinTM2 k) (dCfg (some .intRevW) w0 u)
        (dCfg (some .intRevW) { w0 with bit := some bit }
          { u with sWTmp := tl, s1 := bit :: dst }) 1 := by
      refine dStep_cfg _ _ _ _ _ _ ?_
      simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, hWT, List.head?_cons, List.tail_cons,
        reduceCtorEq, decide_false, cond_false, Option.getD_some]
      congr 1; funext j; cases j <;> simp [DStacks.toFun, h1]
    obtain ⟨w', hrec⟩ := ih (bit :: dst) { w0 with bit := some bit }
      { u with sWTmp := tl, s1 := bit :: dst } rfl rfl
    have hrev : tl.reverse ++ (bit :: dst) = (bit :: tl).reverse ++ dst := by
      rw [List.reverse_cons, List.append_assoc]; rfl
    rw [hrev] at hrec; exact ⟨w', (hst.trans hrec).mono (by simp; omega)⟩

private lemma interior_lin_arith (n L a2 a3 a4 b plen : ℕ)
    (ha2 : a2 ≤ n) (ha3 : a3 ≤ n) (ha4 : a4 ≤ n) (hb : b ≤ n)
    (hL : L ≤ n) (hpl : plen ≤ n) :
    (a2 + 1) + (a3 + 1) + (L + 1 + 1) + (a4 + 1) + (b + 1) + (n + 1) + (plen + 1) +
    1 + (b + 1) + (n + 1) + (n + 1) + 1 + 2 + 1 + 1 + (14 * n + 14 * plen + 60) ≤
    40 * n + 119 := by omega

set_option maxHeartbeats 600000 in
private lemma interior_runsTo (k n m c b i lo a2 a3 a4 : ℕ) (hk : 1 ≤ k) (hn : 2 ≤ n)
    (hc_le : c ≤ n) (hb_le : b ≤ n) (hm_le : m ≤ Nat.log 2 n)
    (ha2_le : a2 ≤ n) (ha3_le : a3 ≤ n) (ha4_le : a4 ≤ n)
    (hi_le : i ≤ n) (hlo_le : lo ≤ n)
    (hcb_log : c ≤ Nat.log 2 n) (hb_log : b ≤ Nat.log 2 n)
    (v : DiagVar) (w : List Bool) :
    let t := c * (n + 1) ^ k + b
    let out := (decodeV2 m).acceptsIn (List.replicate (n + 1) true) (w.take (t + 1)) t
    RunsTo (zakDiagFinTM2 k)
      (dCfg (some .intClrE) v
        { sIn := w.map some, sProg := natToProg m, rN := n, rLog := Nat.log 2 n,
          rI := i, rLo := lo, rM := 0, rC := c, rB := b,
          rT := min (c * lo ^ k) (Nat.log 2 n + 1),
          rA2 := a2, rA3 := a3, rA4 := a4 })
      (haltList (zakDiagFinTM2 k) [out])
      ((2 ^ (k + 6) * (k + 4) + 500) * n ^ (k + 1) + w.length + 200) := by
  let t := c * (n + 1) ^ k + b
  let p := natToProg m
  let L := Nat.log 2 n
  have hL_le : L ≤ n := log2_le_self n
  have hL2_le : L ^ 2 ≤ 4 * n := log2_sq_le_four_mul n
  have hplen : p.length ≤ L := (natToProg_length_le m).trans hm_le
  have hpow_le : (n + 1) ^ k ≤ 2 ^ k * n ^ k := succ_pow_le n k (by omega)
  have ht_le : t ≤ (2 ^ k + 1) * n ^ (k + 1) := by
    have h1 : c * (n + 1) ^ k ≤ L * (2 ^ k * n ^ k) := Nat.mul_le_mul hcb_log hpow_le
    have h2 : L * n ^ k ≤ n ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_left _ hL_le
    have h3 : b ≤ n ^ (k + 1) := le_trans hb_le (Nat.le_self_pow (by omega) n)
    have h4 : c * (n + 1) ^ k ≤ 2 ^ k * n ^ (k + 1) := by
      calc c * (n + 1) ^ k ≤ L * (2 ^ k * n ^ k) := h1
        _ = 2 ^ k * (L * n ^ k) := by ring
        _ ≤ 2 ^ k * n ^ (k + 1) := Nat.mul_le_mul_left _ h2
    calc t = c * (n + 1) ^ k + b := rfl
      _ ≤ 2 ^ k * n ^ (k + 1) + n ^ (k + 1) := Nat.add_le_add h4 h3
      _ = (2 ^ k + 1) * n ^ (k + 1) := by ring
  have hpt_le : p.length * (t + 1) ≤ (2 ^ (k + 3) + 2) * n ^ (k + 1) := by
    have h1 : p.length * c * (n + 1) ^ k ≤ L ^ 2 * (2 ^ k * n ^ k) := by
      rw [show L ^ 2 = L * L by ring]
      exact Nat.mul_le_mul (Nat.mul_le_mul hplen hcb_log) hpow_le
    have h2 : L ^ 2 * (2 ^ k * n ^ k) ≤ 2 ^ (k + 2) * n ^ (k + 1) := by
      rw [show 2 ^ (k + 2) = 4 * 2 ^ k by rw [Nat.pow_succ, Nat.pow_succ]; ring, Nat.pow_succ]
      calc L ^ 2 * (2 ^ k * n ^ k) ≤ (4 * n) * (2 ^ k * n ^ k) := Nat.mul_le_mul_right _ hL2_le
        _ = 4 * 2 ^ k * (n ^ k * n) := by ring
    have h3 : p.length * (b + 1) ≤ L * (L + 1) := Nat.mul_le_mul hplen (by omega)
    have h4 : L * (L + 1) ≤ 5 * n := by nlinarith
    have h5 : n ≤ n ^ (k + 1) := Nat.le_self_pow (by omega) n
    have h6 : p.length * (t + 1) = p.length * c * (n + 1) ^ k + p.length * (b + 1) := by
      dsimp [t]; ring
    have h7 : 2 ^ (k + 2) + 5 ≤ 2 ^ (k + 3) + 2 := by
      have : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by rw [Nat.pow_succ]; ring
      have : 8 ≤ 2 ^ (k + 2) := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    nlinarith
  let s0 : DStacks := { sIn := w.map some, sProg := p, rN := n, rLog := L, rI := i, rLo := lo, rC := c, rB := b, rT := min (c * lo ^ k) (L + 1), rA2 := a2, rA3 := a3, rA4 := a4 }
  -- Clear rA2, rT, rA3, rA4 (pushing 1 to rA3)
  have hc1 := dClearU_runsTo (k := k) .intClrE .intClrT .rA2 rfl rfl a2 v s0.toFun rfl
  have hc1e : (Function.update s0.toFun .rA2 [] : ∀ j, List (diagΓ j)) = ({ s0 with rA2 := 0 } : DStacks).toFun := by
    funext j; cases j <;> simp [DStacks.toFun]
  rw [hc1e] at hc1
  have hc2 := dClearU_runsTo (k := k) .intClrT .intClrBase .rT rfl rfl (min (c * lo ^ k) (L + 1)) { v with tick := none }
    ({ s0 with rA2 := 0 } : DStacks).toFun rfl
  have hc2e : (Function.update ({ s0 with rA2 := 0 } : DStacks).toFun .rT [] : ∀ j, List (diagΓ j)) =
      ({ s0 with rA2 := 0, rT := 0 } : DStacks).toFun := by funext j; cases j <;> simp [DStacks.toFun]
  dsimp only at hc2; rw [hc2e] at hc2
  have hc3 := dClearU_runsTo (k := k) .intClrBase .intClrSlack .rA3 rfl rfl a3 { v with tick := none }
    ({ s0 with rA2 := 0, rT := 0 } : DStacks).toFun rfl
  have hc3e : (Function.update ({ s0 with rA2 := 0, rT := 0 } : DStacks).toFun .rA3 [] : ∀ j, List (diagΓ j)) =
      ({ s0 with rA2 := 0, rT := 0, rA3 := 0 } : DStacks).toFun := by funext j; cases j <;> simp [DStacks.toFun]
  dsimp only at hc3; rw [hc3e] at hc3
  have hc4 := dClearPushU_runsTo (k := k) .intClrSlack .intBuildBase .rA4 .rA3 rfl rfl (by decide) rfl
    a4 0 { v with tick := none } ({ s0 with rA2 := 0, rT := 0, rA3 := 0 } : DStacks).toFun rfl rfl
  have hc4e : (Function.update (Function.update ({ s0 with rA2 := 0, rT := 0, rA3 := 0 } : DStacks).toFun .rA4 [])
      .rA3 (dRep .rA3 rfl (0 + 1)) : ∀ j, List (diagΓ j)) =
      ({ s0 with rA2 := 0, rT := 0, rA3 := 1, rA4 := 0 } : DStacks).toFun := by funext j; cases j <;> simp [DStacks.toFun, dRep]
  dsimp only at hc4; rw [hc4e] at hc4
  -- Build rA3 = n + 1
  have hbb := dDuplU_runsTo (k := k) .intBuildBase .intRestN .rN .rA3 .rA5 rfl rfl rfl
    (by decide) (by decide) (by decide) rfl n 1 0 { v with tick := none }
    ({ s0 with rA2 := 0, rT := 0, rA3 := 1, rA4 := 0 } : DStacks).toFun rfl rfl rfl
  have hbbe : (Function.update (Function.update (Function.update ({ s0 with rA2 := 0, rT := 0, rA3 := 1, rA4 := 0 } : DStacks).toFun .rN [])
      .rA3 (dRep .rA3 rfl (n + 1))) .rA5 (dRep .rA5 rfl (n + 0)) : ∀ j, List (diagΓ j)) =
      ({ s0 with rN := 0, rA2 := 0, rT := 0, rA3 := n + 1, rA4 := 0, rA5 := n } : DStacks).toFun := by
    funext j; cases j <;> simp [DStacks.toFun, dRep]
  dsimp only at hbb; rw [hbbe] at hbb
  have hrn := dMoveU_runsTo (k := k) .intRestN .intPowInit .rA5 .rN rfl rfl (by decide) rfl
    n 0 { v with tick := none }
    ({ s0 with rN := 0, rA2 := 0, rT := 0, rA3 := n + 1, rA4 := 0, rA5 := n } : DStacks).toFun rfl rfl
  have hrne : (Function.update (Function.update ({ s0 with rN := 0, rA2 := 0, rT := 0, rA3 := n + 1, rA4 := 0, rA5 := n } : DStacks).toFun .rA5 [])
      .rN (dRep .rN rfl (n + 0)) : ∀ j, List (diagΓ j)) =
      ({ s0 with rA2 := 0, rT := 0, rA3 := n + 1, rA4 := 0 } : DStacks).toFun := by
    funext j; cases j <;> simp [DStacks.toFun, dRep, s0]
  dsimp only at hrn; rw [hrne] at hrn
  -- Exact power loop: rA4 := (n + 1) ^ k
  have hpi : RunsTo (zakDiagFinTM2 k)
      (dCfg (some .intPowInit) { v with tick := none } { s0 with rA2 := 0, rT := 0, rA3 := n + 1, rA4 := 0 })
      (dCfg (some (if h : 0 < k then .intPowOuter ⟨0, h⟩ else .intMulCOuter)) { v with tick := none }
        { s0 with rA2 := 0, rT := 0, rA3 := n + 1, rA4 := 1 }) 1 := by
    refine dStep_cfg _ _ _ _ _ _ ?_
    simp only [zakDiagProg, TM2.stepAux, DStacks.toFun]
    congr 1; funext j; cases j <;> simp [DStacks.toFun]
  have hpow_iter : ∀ (rem idx : ℕ), k - idx = rem → idx ≤ k →
      ∀ (w0 : DiagVar),
        ∃ w', RunsTo (zakDiagFinTM2 k)
          (dCfg (some (if h : idx < k then .intPowOuter ⟨idx, h⟩ else .intMulCOuter)) w0
            { s0 with rA2 := 0, rT := 0, rA3 := n + 1, rA4 := (n + 1) ^ idx })
          (dCfg (some .intMulCOuter) w'
            { s0 with rA2 := 0, rT := 0, rA3 := n + 1, rA4 := (n + 1) ^ k })
          (rem * (4 * (n + 1) ^ k + 4)) := by
    intro rem; induction rem with
    | zero =>
      intro idx hrem _ w0
      have hidx : idx = k := by omega
      subst hidx; simp only [lt_self_iff_false, ↓reduceDIte, Nat.zero_mul]
      exact ⟨w0, RunsTo.refl _ _⟩
    | succ rem ih =>
      intro idx hrem hle w0
      have hlt : idx < k := by omega
      have hml := exactMulLoop_runsTo (.intPowOuter ⟨idx, hlt⟩) (.intPowInner ⟨idx, hlt⟩)
        (.intPowRestBase ⟨idx, hlt⟩) (.intPowMove ⟨idx, hlt⟩)
        .rA4 .rA3 .rA2 .rA5 rfl rfl rfl rfl
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        rfl rfl rfl ((n + 1) ^ idx) (n + 1) 0 w0
        ({ s0 with rA2 := 0, rT := 0, rA3 := n + 1, rA4 := (n + 1) ^ idx } : DStacks).toFun
        rfl rfl rfl rfl
      have hmle : (Function.update (Function.update
          ({ s0 with rA2 := 0, rT := 0, rA3 := n + 1, rA4 := (n + 1) ^ idx } : DStacks).toFun .rA4 [])
          .rA2 (dRep .rA2 rfl ((n + 1) ^ idx * (n + 1) + 0)) : ∀ j, List (diagΓ j)) =
          ({ s0 with rA2 := (n + 1) ^ (idx + 1), rT := 0, rA3 := n + 1, rA4 := 0 } : DStacks).toFun := by
        funext j; cases j <;> simp [DStacks.toFun, dRep, Nat.pow_succ]
      rw [show (Function.update (Function.update
          ({ s0 with rA2 := 0, rT := 0, rA3 := n + 1, rA4 := (n + 1) ^ idx } : DStacks).toFun .rA4 [])
          .rA2 (dRep .rA2 rfl ((n + 1) ^ idx * (n + 1) + 0)) : ∀ j, List (diagΓ j)) =
          ({ s0 with rA2 := (n + 1) ^ (idx + 1), rT := 0, rA3 := n + 1, rA4 := 0 } : DStacks).toFun from hmle] at hml
      have hmv := dMoveU_runsTo (k := k) (.intPowMove ⟨idx, hlt⟩)
        (if h : idx + 1 < k then .intPowOuter ⟨idx + 1, h⟩ else .intMulCOuter)
        .rA2 .rA4 rfl rfl (by decide) rfl ((n + 1) ^ (idx + 1)) 0 { w0 with tick := none }
        ({ s0 with rA2 := (n + 1) ^ (idx + 1), rT := 0, rA3 := n + 1, rA4 := 0 } : DStacks).toFun rfl rfl
      have hmve : (Function.update (Function.update
          ({ s0 with rA2 := (n + 1) ^ (idx + 1), rT := 0, rA3 := n + 1, rA4 := 0 } : DStacks).toFun .rA2 [])
          .rA4 (dRep .rA4 rfl ((n + 1) ^ (idx + 1) + 0)) : ∀ j, List (diagΓ j)) =
          ({ s0 with rA2 := 0, rT := 0, rA3 := n + 1, rA4 := (n + 1) ^ (idx + 1) } : DStacks).toFun := by
        funext j; cases j <;> simp [DStacks.toFun, dRep]
      rw [show (Function.update (Function.update
          ({ s0 with rA2 := (n + 1) ^ (idx + 1), rT := 0, rA3 := n + 1, rA4 := 0 } : DStacks).toFun .rA2 [])
          .rA4 (dRep .rA4 rfl ((n + 1) ^ (idx + 1) + 0)) : ∀ j, List (diagΓ j)) =
          ({ s0 with rA2 := 0, rT := 0, rA3 := n + 1, rA4 := (n + 1) ^ (idx + 1) } : DStacks).toFun from hmve] at hmv
      obtain ⟨w', hrec⟩ := ih (idx + 1) (by omega) (by omega) { w0 with tick := none }
      simp only [hlt, ↓reduceDIte]
      refine ⟨w', (hml.trans hmv).trans hrec |>.mono ?_⟩
      have h1 : (n + 1) ^ idx * (n + 1) = (n + 1) ^ (idx + 1) := (Nat.pow_succ (n + 1) idx).symm
      have h2 : (n + 1) ^ (idx + 1) ≤ (n + 1) ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : (n + 1) ^ idx ≤ (n + 1) ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
  obtain ⟨v1, hpow⟩ := hpow_iter k 0 (by omega) (by omega) { v with tick := none }
  simp only [Nat.pow_zero] at hpow
  -- Multiply by rC = c into rT, clear rA4, add rB = b
  have hmc := exactMulLoop_runsTo (k := k) .intMulCOuter .intMulCInner .intMulCRestPow .intClrPow
    .rC .rA4 .rT .rA5 rfl rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl c ((n + 1) ^ k) 0 v1
    ({ s0 with rA2 := 0, rT := 0, rA3 := n + 1, rA4 := (n + 1) ^ k } : DStacks).toFun rfl rfl rfl rfl
  have hmce : (Function.update (Function.update
      ({ s0 with rA2 := 0, rT := 0, rA3 := n + 1, rA4 := (n + 1) ^ k } : DStacks).toFun .rC [])
      .rT (dRep .rT rfl (c * (n + 1) ^ k + 0)) : ∀ j, List (diagΓ j)) =
      ({ s0 with rC := 0, rA2 := 0, rT := c * (n + 1) ^ k, rA3 := n + 1, rA4 := (n + 1) ^ k } : DStacks).toFun := by
    funext j; cases j <;> simp [DStacks.toFun, dRep]
  rw [show (Function.update (Function.update
      ({ s0 with rA2 := 0, rT := 0, rA3 := n + 1, rA4 := (n + 1) ^ k } : DStacks).toFun .rC [])
      .rT (dRep .rT rfl (c * (n + 1) ^ k + 0)) : ∀ j, List (diagΓ j)) =
      ({ s0 with rC := 0, rA2 := 0, rT := c * (n + 1) ^ k, rA3 := n + 1, rA4 := (n + 1) ^ k } : DStacks).toFun from hmce] at hmc
  have hcp := dClearU_runsTo (k := k) .intClrPow .intAddB .rA4 rfl rfl ((n + 1) ^ k) { v1 with tick := none }
    ({ s0 with rC := 0, rA2 := 0, rT := c * (n + 1) ^ k, rA3 := n + 1, rA4 := (n + 1) ^ k } : DStacks).toFun rfl
  have hcpe : (Function.update
      ({ s0 with rC := 0, rA2 := 0, rT := c * (n + 1) ^ k, rA3 := n + 1, rA4 := (n + 1) ^ k } : DStacks).toFun .rA4 [] : ∀ j, List (diagΓ j)) =
      ({ s0 with rC := 0, rA2 := 0, rT := c * (n + 1) ^ k, rA3 := n + 1, rA4 := 0 } : DStacks).toFun := by
    funext j; cases j <;> simp [DStacks.toFun]
  dsimp only at hcp; rw [hcpe] at hcp
  have hab := dMoveU_runsTo (k := k) .intAddB .intBuildS0 .rB .rT rfl rfl (by decide) rfl
    b (c * (n + 1) ^ k) { v1 with tick := none }
    ({ s0 with rC := 0, rA2 := 0, rT := c * (n + 1) ^ k, rA3 := n + 1, rA4 := 0 } : DStacks).toFun rfl rfl
  have habe : (Function.update (Function.update
      ({ s0 with rC := 0, rA2 := 0, rT := c * (n + 1) ^ k, rA3 := n + 1, rA4 := 0 } : DStacks).toFun .rB [])
      .rT (dRep .rT rfl (b + c * (n + 1) ^ k)) : ∀ j, List (diagΓ j)) =
      ({ s0 with rC := 0, rB := 0, rA2 := 0, rT := t, rA3 := n + 1, rA4 := 0 } : DStacks).toFun := by
    funext j; cases j <;> simp [DStacks.toFun, dRep, t, Nat.add_comm]
  dsimp only at hab; rw [habe] at hab
  -- Build s0 := replicate (n + 1) true
  let sT : DStacks := { s0 with rC := 0, rB := 0, rA2 := 0, rT := t, rA3 := n + 1, rA4 := 0 }
  have hs0b := intBuildS0_runsTo k n 0 { v1 with tick := none } sT rfl rfl rfl
  simp only [Nat.zero_add] at hs0b
  have hrs0 := dMoveU_runsTo (k := k) .intRestNS0 .intCopyT .rA5 .rN rfl rfl (by decide) rfl
    n 0 { v1 with tick := none } ({ sT with rN := 0, rA5 := n, s0 := List.replicate (n + 1) true } : DStacks).toFun rfl rfl
  have hrs0e : (Function.update (Function.update ({ sT with rN := 0, rA5 := n, s0 := List.replicate (n + 1) true } : DStacks).toFun .rA5 [])
      .rN (dRep .rN rfl (n + 0)) : ∀ j, List (diagΓ j)) =
      ({ sT with s0 := List.replicate (n + 1) true } : DStacks).toFun := by
    funext j; cases j <;> simp [DStacks.toFun, dRep, sT, s0]
  dsimp only at hrs0; rw [hrs0e] at hrs0
  -- Copy rT to rClock (= t) and rA (= t + 1)
  have hcpt := intCopyT_runsTo k t 0 { v1 with tick := none } { sT with s0 := List.replicate (n + 1) true } rfl rfl rfl
  simp only [Nat.zero_add] at hcpt
  -- Copy up to t + 1 bits of w from sIn into sWTmp (reversed), then reverse into s1
  obtain ⟨v2, rem, a', ha', hrlen, hcw⟩ := intCopyW_runsTo k (t + 1) w [] { v1 with tick := none }
    { sT with s0 := List.replicate (n + 1) true, rT := 0, rClock := t, rA := t + 1 } rfl rfl rfl
  simp only [List.append_nil] at hcw
  obtain ⟨v3, hrw⟩ := intRevW_runsTo k (w.take (t + 1)).reverse [] v2
    { sT with s0 := List.replicate (n + 1) true, rT := 0, rClock := t, rA := a', sIn := rem, sWTmp := (w.take (t + 1)).reverse } rfl rfl
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hrw
  let sRun : DStacks := { sT with s0 := List.replicate (n + 1) true, rT := 0, rClock := t, rA := a', sIn := rem, s1 := w.take (t + 1) }
  have hrun1 : RunsTo (zakDiagFinTM2 k) (dCfg (some .intRun) v3 sRun)
      (dCfg (some (.univ .interior .buildIdx)) { v3 with uv := univInitVar } sRun) 1 := by
    refine dStep_cfg _ _ _ _ _ _ ?_
    simp only [zakDiagProg, TM2.stepAux]
  obtain ⟨dv', S', bout, hbeq, hsim, hpi', hs0', hs1', hq', hi', hck', ho', hoth'⟩ :=
    diagUniv_runsTo k .interior p (List.replicate (n + 1) true) (w.take (t + 1)) t
      { v3 with uv := univInitVar } sRun.toFun rfl rfl rfl rfl rfl rfl rfl rfl
  have hcl := dCleanup_outputs (k := k) bout dv' S' ho'
  have hout_eq : bout = (decodeV2 m).acceptsIn (List.replicate (n + 1) true) (w.take (t + 1)) t := hbeq
  dsimp only [simExitLabel] at hsim
  rw [hout_eq] at hsim hcl
  have hcl_bd : sumStackLens S' + 24 ≤
      w.length + 14 * n + 14 * p.length + 6 * t + 60 := by
    have h1 : S' .sIn = rem := hoth' .sIn (by intro uj; cases uj <;> decide)
    have h2 : S' .sW = [] := hoth' .sW (by intro uj; cases uj <;> decide)
    have h3 : S' .sWTmp = [] := hoth' .sWTmp (by intro uj; cases uj <;> decide)
    have h4 : S' .rN = List.replicate n () := hoth' .rN (by intro uj; cases uj <;> decide)
    have h5 : S' .rLog = List.replicate L () := hoth' .rLog (by intro uj; cases uj <;> decide)
    have h6 : S' .rI = List.replicate i () := hoth' .rI (by intro uj; cases uj <;> decide)
    have h7 : S' .rLo = List.replicate lo () := hoth' .rLo (by intro uj; cases uj <;> decide)
    have h8 : S' .rM = [] := hoth' .rM (by intro uj; cases uj <;> decide)
    have h9 : S' .rC = [] := hoth' .rC (by intro uj; cases uj <;> decide)
    have h10 : S' .rB = [] := hoth' .rB (by intro uj; cases uj <;> decide)
    have h11 : S' .rT = [] := hoth' .rT (by intro uj; cases uj <;> decide)
    have h12 : S' .rA = List.replicate a' () := hoth' .rA (by intro uj; cases uj <;> decide)
    have h13 : S' .rA2 = [] := hoth' .rA2 (by intro uj; cases uj <;> decide)
    have h14 : S' .rA3 = List.replicate (n + 1) () := hoth' .rA3 (by intro uj; cases uj <;> decide)
    have h15 : S' .rA4 = [] := hoth' .rA4 (by intro uj; cases uj <;> decide)
    have h16 : S' .rA5 = [] := hoth' .rA5 (by intro uj; cases uj <;> decide)
    have hpl : (S' .sProg).length + (S' .sProgTmp).length = p.length := by
      have := congrArg List.length hpi'; simp at this; omega
    have htw : (w.take (t + 1)).length ≤ t + 1 := List.length_take_le _ _
    simp only [sumStackLens, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
      List.length_nil, List.length_replicate]
    simp only [List.length_replicate] at hs0'
    omega
  have hall := (((((((((((((((((hc1.trans hc2).trans hc3).trans hc4).trans hbb).trans hrn).trans hpi).trans
    hpow).trans hmc).trans hcp).trans hab).trans hs0b).trans hrs0).trans hcpt).trans hcw).trans hrw).trans hrun1).trans hsim).trans hcl
  refine hall.mono ?_
  have h1 : n ≤ n ^ (k + 1) := Nat.le_self_pow (by omega) n
  have h2 : (n + 1) ^ k ≤ 2 ^ k * n ^ (k + 1) :=
    le_trans hpow_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have h3 : (w.take (t + 1)).length ≤ t + 1 := List.length_take_le _ _
  have h4 : c * (n + 1) ^ k ≤ t := Nat.le_add_right _ _
  have h5 : (11 * p.length + 14) * (t + 1) = 11 * (p.length * (t + 1)) + 14 * t + 14 := by ring
  have h6 : 2 ^ (k + 6) = 64 * 2 ^ k := by
    have : 2 ^ (k + 6) = 2 ^ k * 2 ^ 6 := Nat.pow_add 2 k 6
    rw [this]; ring
  have h7 : 2 ^ (k + 3) = 8 * 2 ^ k := by
    have : 2 ^ (k + 3) = 2 ^ k * 2 ^ 3 := Nat.pow_add 2 k 3
    rw [this]; ring
  have h8 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hnp : 1 ≤ n ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
  have hpow_bd : k * (4 * (n + 1) ^ k + 4) ≤ (4 * k * 2 ^ k + 4 * k) * n ^ (k + 1) := by
    have ha : 4 * (n + 1) ^ k ≤ 4 * 2 ^ k * n ^ (k + 1) := by nlinarith
    have hb : 4 ≤ 4 * n ^ (k + 1) := by omega
    calc k * (4 * (n + 1) ^ k + 4)
        ≤ k * (4 * 2 ^ k * n ^ (k + 1) + 4 * n ^ (k + 1)) := Nat.mul_le_mul_left k (Nat.add_le_add ha hb)
      _ = (4 * k * 2 ^ k + 4 * k) * n ^ (k + 1) := by ring
  have hmc_bd : c * (4 * (n + 1) ^ k + 4) ≤ (4 * 2 ^ k + 4) * n ^ (k + 1) := by
    have ha : c * (n + 1) ^ k ≤ 2 ^ k * n ^ (k + 1) := by
      calc c * (n + 1) ^ k ≤ L * (2 ^ k * n ^ k) := Nat.mul_le_mul hcb_log hpow_le
        _ = 2 ^ k * (L * n ^ k) := by ring
        _ ≤ 2 ^ k * n ^ (k + 1) := Nat.mul_le_mul_left _ (by rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_left _ hL_le)
    have hb : 4 * c ≤ 4 * n ^ (k + 1) := by omega
    calc c * (4 * (n + 1) ^ k + 4) = 4 * (c * (n + 1) ^ k) + 4 * c := by ring
      _ ≤ 4 * (2 ^ k * n ^ (k + 1)) + 4 * n ^ (k + 1) := Nat.add_le_add (Nat.mul_le_mul_left 4 ha) hb
      _ = (4 * 2 ^ k + 4) * n ^ (k + 1) := by ring
  have hsim_bd : (11 * p.length + 14) * (t + 1) ≤ (11 * 2 ^ (k + 3) + 14 * 2 ^ k + 50) * n ^ (k + 1) := by
    have h11 : 11 * (p.length * (t + 1)) ≤ (11 * 2 ^ (k + 3) + 22) * n ^ (k + 1) := by nlinarith
    have h14 : 14 * t + 14 ≤ (14 * 2 ^ k + 28) * n ^ (k + 1) := by nlinarith
    calc (11 * p.length + 14) * (t + 1) = 11 * (p.length * (t + 1)) + (14 * t + 14) := by ring
      _ ≤ (11 * 2 ^ (k + 3) + 22) * n ^ (k + 1) + (14 * 2 ^ k + 28) * n ^ (k + 1) := Nat.add_le_add h11 h14
      _ = (11 * 2 ^ (k + 3) + 14 * 2 ^ k + 50) * n ^ (k + 1) := by ring
  have hcoeff_bd :
      (4 * k * 2 ^ k + 4 * k) + (4 * 2 ^ k + 4) + 2 ^ k +
      (11 * 2 ^ (k + 3) + 14 * 2 ^ k + 50) + (11 * 2 ^ k + 11) + 45 ≤
      2 ^ (k + 6) * (k + 4) + 500 := by
    have hk2 : 4 * k ≤ 4 * (k * 2 ^ k) := Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_right k h8)
    have hmul_k : 8 * (k * 2 ^ k) ≤ 64 * (k * 2 ^ k) := Nat.mul_le_mul_right (k * 2 ^ k) (by decide)
    have hmul_c : 118 * 2 ^ k ≤ 256 * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) (by decide)
    have hL : (4 * k * 2 ^ k + 4 * k) + (4 * 2 ^ k + 4) + 2 ^ k +
        (11 * 2 ^ (k + 3) + 14 * 2 ^ k + 50) + (11 * 2 ^ k + 11) + 45 =
        4 * (k * 2 ^ k) + 4 * k + 118 * 2 ^ k + 110 := by rw [h7]; ring
    have hR : 2 ^ (k + 6) * (k + 4) + 500 = 64 * (k * 2 ^ k) + 256 * 2 ^ k + 500 := by rw [h6]; ring
    rw [hL, hR]; omega
  have hbig : ((4 * k * 2 ^ k + 4 * k) + (4 * 2 ^ k + 4) + 2 ^ k +
      (11 * 2 ^ (k + 3) + 14 * 2 ^ k + 50) + (11 * 2 ^ k + 11) + 45) * n ^ (k + 1) ≤
      (2 ^ (k + 6) * (k + 4) + 500) * n ^ (k + 1) := Nat.mul_le_mul_right _ hcoeff_bd
  have hpl_n : p.length ≤ n := hplen.trans hL_le
  have hadd_sum :
      (a2 + 1) + (a3 + 1) + (L + 1 + 1) + (a4 + 1) + (b + 1) + (n + 1) + (p.length + 1) +
      k * (4 * (n + 1) ^ k + 4) + c * (4 * (n + 1) ^ k + 4) + ((n + 1) ^ k + 1) + (b + 1) +
      (n + 1) + (n + 1) + (t + 1) + (t + 2) + ((w.take (t + 1)).length + 1) +
      (2 * t + 1) + (11 * p.length + 14) * (t + 1) +
      (w.length + 14 * n + 14 * p.length + 6 * t + 60) ≤
      ((4 * k * 2 ^ k + 4 * k) + (4 * 2 ^ k + 4) + 2 ^ k +
        (11 * 2 ^ (k + 3) + 14 * 2 ^ k + 50) + (11 * 2 ^ k + 11) + 45) * n ^ (k + 1) +
      w.length + 200 := by
    have hrest :
        (a2 + 1) + (a3 + 1) + (L + 1 + 1) + (a4 + 1) + (b + 1) + (n + 1) + (p.length + 1) +
        1 + (b + 1) + (n + 1) + (n + 1) + (t + 1) + (t + 2) + ((w.take (t + 1)).length + 1) +
        (2 * t + 1) + (w.length + 14 * n + 14 * p.length + 6 * t + 60) ≤
        ((11 * 2 ^ k + 11) + 45) * n ^ (k + 1) + w.length + 200 := by
      have h11t : 11 * t ≤ (11 * 2 ^ k + 11) * n ^ (k + 1) := by
        calc 11 * t ≤ 11 * ((2 ^ k + 1) * n ^ (k + 1)) := Nat.mul_le_mul_left 11 ht_le
          _ = (11 * 2 ^ k + 11) * n ^ (k + 1) := by ring
      have h45n : 40 * n ≤ 45 * n ^ (k + 1) := by
        calc 40 * n ≤ 45 * n := Nat.mul_le_mul_right n (by omega)
          _ ≤ 45 * n ^ (k + 1) := Nat.mul_le_mul_left 45 h1
      have hdist_r : ((11 * 2 ^ k + 11) + 45) * n ^ (k + 1) =
          (11 * 2 ^ k + 11) * n ^ (k + 1) + 45 * n ^ (k + 1) := by ring
      have htk : (w.take (t + 1)).length ≤ t + 1 := h3
      have hrearr :
          (a2 + 1) + (a3 + 1) + (L + 1 + 1) + (a4 + 1) + (b + 1) + (n + 1) + (p.length + 1) +
          1 + (b + 1) + (n + 1) + (n + 1) + (t + 1) + (t + 2) + ((w.take (t + 1)).length + 1) +
          (2 * t + 1) + (w.length + 14 * n + 14 * p.length + 6 * t + 60) ≤
          11 * t + (40 * n + 120) + w.length := by
        have heq_l :
            (a2 + 1) + (a3 + 1) + (L + 1 + 1) + (a4 + 1) + (b + 1) + (n + 1) + (p.length + 1) +
            1 + (b + 1) + (n + 1) + (n + 1) + (t + 1) + (t + 2) + ((w.take (t + 1)).length + 1) +
            (2 * t + 1) + (w.length + 14 * n + 14 * p.length + 6 * t + 60) =
            ((a2 + 1) + (a3 + 1) + (L + 1 + 1) + (a4 + 1) + (b + 1) + (n + 1) + (p.length + 1) +
            1 + (b + 1) + (n + 1) + (n + 1) + 1 + 2 + 1 + 1 + (14 * n + 14 * p.length + 60)) +
            (10 * t + (w.take (t + 1)).length) + w.length := by ring
        rw [heq_l]
        have h10w : 10 * t + (w.take (t + 1)).length ≤ 11 * t + 1 := by omega
        have hlin' := interior_lin_arith n L a2 a3 a4 b p.length ha2_le ha3_le ha4_le hb_le hL_le hpl_n
        exact le_trans (Nat.add_le_add_right (Nat.add_le_add hlin' h10w) w.length) (by rw [show 40 * n + 119 + (11 * t + 1) = 11 * t + (40 * n + 120) by ring])
      rw [hdist_r]
      exact le_trans hrearr (by
        calc 11 * t + (40 * n + 120) + w.length
            ≤ (11 * 2 ^ k + 11) * n ^ (k + 1) + (45 * n ^ (k + 1) + 200) + w.length :=
              Nat.add_le_add_right (Nat.add_le_add h11t (Nat.add_le_add h45n (by decide))) w.length
          _ = (11 * 2 ^ k + 11) * n ^ (k + 1) + 45 * n ^ (k + 1) + w.length + 200 := by ring)
    have hsum_dist :
        ((4 * k * 2 ^ k + 4 * k) + (4 * 2 ^ k + 4) + 2 ^ k +
          (11 * 2 ^ (k + 3) + 14 * 2 ^ k + 50) + (11 * 2 ^ k + 11) + 45) * n ^ (k + 1) =
        (4 * k * 2 ^ k + 4 * k) * n ^ (k + 1) + (4 * 2 ^ k + 4) * n ^ (k + 1) +
          2 ^ k * n ^ (k + 1) + (11 * 2 ^ (k + 3) + 14 * 2 ^ k + 50) * n ^ (k + 1) +
          ((11 * 2 ^ k + 11) + 45) * n ^ (k + 1) := by ring
    have heq_all :
        (a2 + 1) + (a3 + 1) + (L + 1 + 1) + (a4 + 1) + (b + 1) + (n + 1) + (p.length + 1) +
        k * (4 * (n + 1) ^ k + 4) + c * (4 * (n + 1) ^ k + 4) + ((n + 1) ^ k + 1) + (b + 1) +
        (n + 1) + (n + 1) + (t + 1) + (t + 2) + ((w.take (t + 1)).length + 1) +
        (2 * t + 1) + (11 * p.length + 14) * (t + 1) +
        (w.length + 14 * n + 14 * p.length + 6 * t + 60) =
        k * (4 * (n + 1) ^ k + 4) + c * (4 * (n + 1) ^ k + 4) + (n + 1) ^ k +
        (11 * p.length + 14) * (t + 1) +
        ((a2 + 1) + (a3 + 1) + (L + 1 + 1) + (a4 + 1) + (b + 1) + (n + 1) + (p.length + 1) +
        1 + (b + 1) + (n + 1) + (n + 1) + (t + 1) + (t + 2) + ((w.take (t + 1)).length + 1) +
        (2 * t + 1) + (w.length + 14 * n + 14 * p.length + 6 * t + 60)) := by ring
    rw [heq_all, hsum_dist]
    have hpow_n1 : (n + 1) ^ k ≤ 2 ^ k * n ^ (k + 1) := h2
    exact le_of_eq_of_le rfl (le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hpow_bd hmc_bd) hpow_n1) hsim_bd) hrest) (by ring_nf; exact le_refl _))
  have hcmp :
      a2 + 1 + (min (c * lo ^ k) (L + 1) + 1) + (a3 + 1) + (a4 + 1) + (n + 1) + (n + 1) + 1 +
      k * (4 * (n + 1) ^ k + 4) + (c * (2 * (n + 1) ^ k + 3) + 1) + ((n + 1) ^ k + 1) +
      (b + 1) + (n + 1) + (n + 1) + (t + 1) + (t + 1 + 1) + ((w.take (t + 1)).length + 1) +
      1 + ((11 * p.length + 14) * (t + 1) + 2) + (sumStackLens S' + 24) ≤
      ((4 * k * 2 ^ k + 4 * k) + (4 * 2 ^ k + 4) + 2 ^ k +
        (11 * 2 ^ (k + 3) + 14 * 2 ^ k + 50) + (11 * 2 ^ k + 11) + 45) * n ^ (k + 1) +
      w.length + 200 + (n + 4) := by
    have hc1' : c * (2 * (n + 1) ^ k + 3) ≤ c * (4 * (n + 1) ^ k + 4) := Nat.mul_le_mul_left c (by omega)
    have hbase :
        a2 + 1 + (min (c * lo ^ k) (L + 1) + 1) + (a3 + 1) + (a4 + 1) + (n + 1) + (n + 1) + 1 +
        k * (4 * (n + 1) ^ k + 4) + (c * (2 * (n + 1) ^ k + 3) + 1) + ((n + 1) ^ k + 1) +
        (b + 1) + (n + 1) + (n + 1) + (t + 1) + (t + 1 + 1) + ((w.take (t + 1)).length + 1) +
        1 + ((11 * p.length + 14) * (t + 1) + 2) + (sumStackLens S' + 24) ≤
        (a2 + 1) + (a3 + 1) + (L + 1 + 1) + (a4 + 1) + (b + 1) + (n + 1) + (p.length + 1) +
        k * (4 * (n + 1) ^ k + 4) + c * (4 * (n + 1) ^ k + 4) + ((n + 1) ^ k + 1) + (b + 1) +
        (n + 1) + (n + 1) + (t + 1) + (t + 2) + ((w.take (t + 1)).length + 1) +
        (2 * t + 1) + (11 * p.length + 14) * (t + 1) +
        (w.length + 14 * n + 14 * p.length + 6 * t + 60) + (n + 4) := by
      have hm1 : min (c * lo ^ k) (L + 1) ≤ L + 1 := Nat.min_le_right _ _
      have h0 :
          a2 + 1 + (min (c * lo ^ k) (L + 1) + 1) + (a3 + 1) + (a4 + 1) + (n + 1) + (n + 1) + 1 +
          k * (4 * (n + 1) ^ k + 4) + (c * (2 * (n + 1) ^ k + 3) + 1) + ((n + 1) ^ k + 1) +
          (b + 1) + (n + 1) + (n + 1) + (t + 1) + (t + 1 + 1) + ((w.take (t + 1)).length + 1) +
          1 + ((11 * p.length + 14) * (t + 1) + 2) + (sumStackLens S' + 24) ≤
          (a2 + 1) + (a3 + 1) + (L + 1 + 1) + (a4 + 1) + (n + 1) + (n + 1) + 1 +
          k * (4 * (n + 1) ^ k + 4) + (c * (4 * (n + 1) ^ k + 4) + 1) + ((n + 1) ^ k + 1) +
          (b + 1) + (n + 1) + (n + 1) + (t + 1) + (t + 2) + ((w.take (t + 1)).length + 1) +
          3 + (11 * p.length + 14) * (t + 1) +
          (w.length + 14 * n + 14 * p.length + 6 * t + 60) := by
        have h1' : min (c * lo ^ k) (L + 1) + 1 ≤ L + 1 + 1 := Nat.add_le_add_right hm1 1
        have h2' : c * (2 * (n + 1) ^ k + 3) + 1 ≤ c * (4 * (n + 1) ^ k + 4) + 1 := Nat.add_le_add_right hc1' 1
        have h3' : sumStackLens S' + 24 ≤ w.length + 14 * n + 14 * p.length + 6 * t + 60 := hcl_bd
        have hL_eq :
            a2 + 1 + (min (c * lo ^ k) (L + 1) + 1) + (a3 + 1) + (a4 + 1) + (n + 1) + (n + 1) + 1 +
            k * (4 * (n + 1) ^ k + 4) + (c * (2 * (n + 1) ^ k + 3) + 1) + ((n + 1) ^ k + 1) +
            (b + 1) + (n + 1) + (n + 1) + (t + 1) + (t + 1 + 1) + ((w.take (t + 1)).length + 1) +
            1 + ((11 * p.length + 14) * (t + 1) + 2) + (sumStackLens S' + 24) =
            (min (c * lo ^ k) (L + 1) + 1) + (c * (2 * (n + 1) ^ k + 3) + 1) + (sumStackLens S' + 24) +
            ((a2 + 1) + (a3 + 1) + (a4 + 1) + (n + 1) + (n + 1) + 1 + k * (4 * (n + 1) ^ k + 4) +
            ((n + 1) ^ k + 1) + (b + 1) + (n + 1) + (n + 1) + (t + 1) + (t + 2) +
            ((w.take (t + 1)).length + 1) + 3 + (11 * p.length + 14) * (t + 1)) := by ring
        have hR_eq :
            (a2 + 1) + (a3 + 1) + (L + 1 + 1) + (a4 + 1) + (n + 1) + (n + 1) + 1 +
            k * (4 * (n + 1) ^ k + 4) + (c * (4 * (n + 1) ^ k + 4) + 1) + ((n + 1) ^ k + 1) +
            (b + 1) + (n + 1) + (n + 1) + (t + 1) + (t + 2) + ((w.take (t + 1)).length + 1) +
            3 + (11 * p.length + 14) * (t + 1) +
            (w.length + 14 * n + 14 * p.length + 6 * t + 60) =
            (L + 1 + 1) + (c * (4 * (n + 1) ^ k + 4) + 1) +
            (w.length + 14 * n + 14 * p.length + 6 * t + 60) +
            ((a2 + 1) + (a3 + 1) + (a4 + 1) + (n + 1) + (n + 1) + 1 + k * (4 * (n + 1) ^ k + 4) +
            ((n + 1) ^ k + 1) + (b + 1) + (n + 1) + (n + 1) + (t + 1) + (t + 2) +
            ((w.take (t + 1)).length + 1) + 3 + (11 * p.length + 14) * (t + 1)) := by ring
        rw [hL_eq, hR_eq]
        exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h1' h2') h3') _
      exact le_trans h0 (by
        have heq_r : (a2 + 1) + (a3 + 1) + (L + 1 + 1) + (a4 + 1) + (n + 1) + (n + 1) + 1 +
            k * (4 * (n + 1) ^ k + 4) + (c * (4 * (n + 1) ^ k + 4) + 1) + ((n + 1) ^ k + 1) +
            (b + 1) + (n + 1) + (n + 1) + (t + 1) + (t + 2) + ((w.take (t + 1)).length + 1) +
            3 + (11 * p.length + 14) * (t + 1) +
            (w.length + 14 * n + 14 * p.length + 6 * t + 60) + (b + p.length + 2 * t + 1) =
            (a2 + 1) + (a3 + 1) + (L + 1 + 1) + (a4 + 1) + (b + 1) + (n + 1) + (p.length + 1) +
            k * (4 * (n + 1) ^ k + 4) + c * (4 * (n + 1) ^ k + 4) + ((n + 1) ^ k + 1) + (b + 1) +
            (n + 1) + (n + 1) + (t + 1) + (t + 2) + ((w.take (t + 1)).length + 1) +
            (2 * t + 1) + (11 * p.length + 14) * (t + 1) +
            (w.length + 14 * n + 14 * p.length + 6 * t + 60) + (n + 4) := by ring
        rw [← heq_r]; exact Nat.le_add_right _ _)
    exact le_trans hbase (Nat.add_le_add_right hadd_sum (n + 4))
  have hbig' : ((4 * k * 2 ^ k + 4 * k) + (4 * 2 ^ k + 4) + 2 ^ k +
      (11 * 2 ^ (k + 3) + 14 * 2 ^ k + 50) + (11 * 2 ^ k + 11) + 45) * n ^ (k + 1) + (n + 4) ≤
      (2 ^ (k + 6) * (k + 4) + 500) * n ^ (k + 1) := by
    have hk2 : 4 * k ≤ 4 * (k * 2 ^ k) := Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_right k h8)
    have hmul_k : 8 * (k * 2 ^ k) ≤ 64 * (k * 2 ^ k) := Nat.mul_le_mul_right (k * 2 ^ k) (by decide)
    have hmul_c : 118 * 2 ^ k ≤ 256 * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) (by decide)
    have hslack : 100 ≤ (2 ^ (k + 6) * (k + 4) + 500) -
        ((4 * k * 2 ^ k + 4 * k) + (4 * 2 ^ k + 4) + 2 ^ k +
          (11 * 2 ^ (k + 3) + 14 * 2 ^ k + 50) + (11 * 2 ^ k + 11) + 45) := by
      have hL : (4 * k * 2 ^ k + 4 * k) + (4 * 2 ^ k + 4) + 2 ^ k +
          (11 * 2 ^ (k + 3) + 14 * 2 ^ k + 50) + (11 * 2 ^ k + 11) + 45 =
          4 * (k * 2 ^ k) + 4 * k + 118 * 2 ^ k + 110 := by rw [h7]; ring
      have hR : 2 ^ (k + 6) * (k + 4) + 500 = 64 * (k * 2 ^ k) + 256 * 2 ^ k + 500 := by rw [h6]; ring
      rw [hL, hR]; omega
    have hn4 : n + 4 ≤ 100 * n ^ (k + 1) := by omega
    have hmul_s := Nat.mul_le_mul_right (n ^ (k + 1)) hslack
    have hsub_mul : ((2 ^ (k + 6) * (k + 4) + 500) -
        ((4 * k * 2 ^ k + 4 * k) + (4 * 2 ^ k + 4) + 2 ^ k +
          (11 * 2 ^ (k + 3) + 14 * 2 ^ k + 50) + (11 * 2 ^ k + 11) + 45)) * n ^ (k + 1) =
        (2 ^ (k + 6) * (k + 4) + 500) * n ^ (k + 1) -
        ((4 * k * 2 ^ k + 4 * k) + (4 * 2 ^ k + 4) + 2 ^ k +
          (11 * 2 ^ (k + 3) + 14 * 2 ^ k + 50) + (11 * 2 ^ k + 11) + 45) * n ^ (k + 1) := Nat.sub_mul _ _ _
    rw [hsub_mul] at hmul_s
    omega
  exact le_trans hcmp (by omega)

set_option maxHeartbeats 600000 in
/-- **Phase 5 (`[PROVED]`):** Endpoint branch (`n = zakHiBigO k i`): `zakDiagFinTM2 k` exhaustively
searches all witnesses `w` with `w.length ≤ t + 1` in shortlex order via `odoStep`, halting with
`[!(existsWitnessLe (decodeV2 m) (1^lo) (t+1) t)]` in `O(n^2)` steps (hence `O(n^(k+1))` for `k ≥ 1`). -/
private lemma endpoint_runsTo (k n m c b i lo a2 a3 : ℕ) (_hk : 1 ≤ k) (hn : 2 ≤ n)
    (hlo_ge : 2 ≤ lo) (hlo_le : lo ≤ n) (hi_le : i ≤ n)
    (hlo_log : lo ≤ Nat.log 2 n) (ht_eq : c * lo ^ k + b ≤ Nat.log 2 n)
    (hm_log : m ≤ Nat.log 2 n) (ha2_le : a2 ≤ Nat.log 2 n + 1) (ha3_le : a3 ≤ Nat.log 2 n + 1)
    (hhi : n = 2 ^ (c * lo ^ k + b + lo + i + 2))
    (v : DiagVar) (wIn : List Bool) :
    let t := c * lo ^ k + b
    let out := !(existsWitnessLe (decodeV2 m) (List.replicate lo true) (t + 1) t)
    RunsTo (zakDiagFinTM2 k)
      (dCfg (some .epClrE) v
        { sIn := wIn.map some, sProg := natToProg m, rN := n, rLog := Nat.log 2 n,
          rI := i, rLo := lo, rM := 0, rC := c, rB := b,
          rT := min (c * lo ^ k) (Nat.log 2 n + 1),
          rA2 := a2, rA3 := a3, rA4 := 0 })
      (haltList (zakDiagFinTM2 k) [out])
      (3000 * n ^ 2 + wIn.length + 500) := by
  classical
  let t := c * lo ^ k + b
  let B := t + 1
  let L := Nat.log 2 n
  let p := natToProg m
  have hL_le : L ≤ n := log2_le_self n
  have hL2_le : L ^ 2 ≤ 4 * n := log2_sq_le_four_mul n
  have hpl : p.length ≤ L := (natToProg_length_le m).trans hm_log
  have hck_le : c * lo ^ k ≤ L := by omega
  have hmin_ck : min (c * lo ^ k) (L + 1) = c * lo ^ k := Nat.min_eq_left (by omega)
  have hB_le : B ≤ L + 1 := by omega
  have h2B_le : 2 ^ (B + 1) ≤ n := by
    rw [hhi]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hL_eq : L = t + lo + i + 2 := by
    dsimp only [L, t]; rw [hhi, Nat.log_pow (by decide : 1 < 2)]
  have h2L_le : 2 * L ≤ n := by
    rw [hhi, ← hL_eq]
    have haux : ∀ x : ℕ, 2 * x ≤ 2 ^ x := by
      intro x; induction x with
      | zero => decide
      | succ x ih =>
        cases x with
        | zero => decide
        | succ x' =>
          have : 2 ^ (x' + 1 + 1) = 2 ^ (x' + 1) + 2 ^ (x' + 1) := by ring
          omega
    exact haux L
  have hc_le : c ≤ c * lo ^ k :=
    Nat.le_mul_of_pos_right c (Nat.one_le_pow k lo (by omega))
  let s0 : DStacks := { sIn := wIn.map some, sProg := p, rN := n, rLog := L, rI := i, rLo := lo, rC := c, rB := b, rT := c * lo ^ k, rA2 := a2, rA3 := a3 }
  -- 1. epClrE .. epRestTInit: rT := t, rA := B (= t + 1)
  have hc1 := dClearU_runsTo (k := k) .epClrE .epClrBase .rA2 rfl rfl a2 v
    ({ s0 with rT := min (c * lo ^ k) (L + 1) } : DStacks).toFun rfl
  have hc1e : (Function.update ({ s0 with rT := min (c * lo ^ k) (L + 1) } : DStacks).toFun .rA2 [] : ∀ j, List (diagΓ j)) =
      ({ s0 with rA2 := 0 } : DStacks).toFun := by funext j; cases j <;> simp [DStacks.toFun, hmin_ck, s0]
  rw [hc1e] at hc1
  have hc2 := dClearU_runsTo (k := k) .epClrBase .epClrSlack .rA3 rfl rfl a3 { v with tick := none }
    ({ s0 with rA2 := 0 } : DStacks).toFun rfl
  have hc2e : (Function.update ({ s0 with rA2 := 0 } : DStacks).toFun .rA3 [] : ∀ j, List (diagΓ j)) =
      ({ s0 with rA2 := 0, rA3 := 0 } : DStacks).toFun := by funext j; cases j <;> simp [DStacks.toFun]
  dsimp only at hc2; rw [hc2e] at hc2
  have hc3 := dMovePushU_runsTo (k := k) .epClrSlack .epInitSlack .rB .rT .rA rfl rfl rfl
    (by decide) (by decide) (by decide) rfl b (c * lo ^ k) 0 { v with tick := none }
    ({ s0 with rA2 := 0, rA3 := 0 } : DStacks).toFun rfl rfl rfl
  have hc3e : (Function.update (Function.update (Function.update ({ s0 with rA2 := 0, rA3 := 0 } : DStacks).toFun .rB [])
      .rT (dRep .rT rfl (b + c * lo ^ k))) .rA (dRep .rA rfl (0 + 1)) : ∀ j, List (diagΓ j)) =
      ({ s0 with rB := 0, rA2 := 0, rA3 := 0, rT := t, rA := 1 } : DStacks).toFun := by
    funext j; cases j <;> simp [DStacks.toFun, dRep, t, Nat.add_comm]
  dsimp only at hc3; rw [hc3e] at hc3
  have hdT := dDuplU_runsTo (k := k) .epInitSlack .epRestTInit .rT .rA .rA5 rfl rfl rfl
    (by decide) (by decide) (by decide) rfl t 1 0 { v with tick := none }
    ({ s0 with rB := 0, rA2 := 0, rA3 := 0, rT := t, rA := 1 } : DStacks).toFun rfl rfl rfl
  have hdTe : (Function.update (Function.update (Function.update ({ s0 with rB := 0, rA2 := 0, rA3 := 0, rT := t, rA := 1 } : DStacks).toFun .rT [])
      .rA (dRep .rA rfl (t + 1))) .rA5 (dRep .rA5 rfl (t + 0)) : ∀ j, List (diagΓ j)) =
      ({ s0 with rB := 0, rA2 := 0, rA3 := 0, rT := 0, rA := B, rA5 := t } : DStacks).toFun := by
    funext j; cases j <;> simp [DStacks.toFun, dRep, B]
  dsimp only at hdT; rw [hdTe] at hdT
  have hrT := dMoveU_runsTo (k := k) .epRestTInit .epBuildS0 .rA5 .rT rfl rfl (by decide) rfl
    t 0 { v with tick := none }
    ({ s0 with rB := 0, rA2 := 0, rA3 := 0, rT := 0, rA := B, rA5 := t } : DStacks).toFun rfl rfl
  have hrTe : (Function.update (Function.update ({ s0 with rB := 0, rA2 := 0, rA3 := 0, rT := 0, rA := B, rA5 := t } : DStacks).toFun .rA5 [])
      .rT (dRep .rT rfl (t + 0)) : ∀ j, List (diagΓ j)) =
      ({ s0 with rB := 0, rA2 := 0, rA3 := 0, rT := t, rA := B } : DStacks).toFun := by
    funext j; cases j <;> simp [DStacks.toFun, dRep, s0]
  dsimp only at hrT; rw [hrTe] at hrT
  let sBase : DStacks := { s0 with rB := 0, rA2 := 0, rA3 := 0, rT := t, rA := B }
  -- 2. Single iteration helper for any w with w.length ≤ B
  have hrev_pair : ∀ (src dstW dst1 : List Bool) (w0 : DiagVar) (u : DStacks),
      u.sWTmp = src → u.sW = dstW → u.s1 = dst1 →
      ∃ w', RunsTo (zakDiagFinTM2 k) (dCfg (some .epRevW) w0 u)
        (dCfg (some .epCopyT) w' { u with sWTmp := [], sW := src.reverse ++ dstW, s1 := src.reverse ++ dst1 })
        (src.length + 1) := by
    intro src; induction src with
    | nil =>
      intro dw d1 w0 u hWT hW h1
      refine ⟨{ w0 with bit := none }, dStep_cfg _ _ _ _ _ _ ?_⟩
      simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, hWT, List.head?_nil, List.tail_nil,
        decide_true, cond_true, List.reverse_nil, List.nil_append]
      congr 1; funext j; cases j <;> simp [DStacks.toFun, hW, h1]
    | cons bit tl ih =>
      intro dw d1 w0 u hWT hW h1
      have hst : RunsTo (zakDiagFinTM2 k) (dCfg (some .epRevW) w0 u)
          (dCfg (some .epRevW) { w0 with bit := some bit }
            { u with sWTmp := tl, sW := bit :: dw, s1 := bit :: d1 }) 1 := by
        refine dStep_cfg _ _ _ _ _ _ ?_
        simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, hWT, List.head?_cons, List.tail_cons,
          reduceCtorEq, decide_false, cond_false, Option.getD_some]
        congr 1; funext j; cases j <;> simp [DStacks.toFun, hW, h1]
      obtain ⟨w', hrec⟩ := ih (bit :: dw) (bit :: d1) { w0 with bit := some bit }
        { u with sWTmp := tl, sW := bit :: dw, s1 := bit :: d1 } rfl rfl rfl
      have hrevW : tl.reverse ++ (bit :: dw) = (bit :: tl).reverse ++ dw := by
        rw [List.reverse_cons, List.append_assoc]; rfl
      have hrev1 : tl.reverse ++ (bit :: d1) = (bit :: tl).reverse ++ d1 := by
        rw [List.reverse_cons, List.append_assoc]; rfl
      rw [hrevW, hrev1] at hrec; exact ⟨w', (hst.trans hrec).mono (by simp; omega)⟩
  have hcopy_w : ∀ (src dst : List Bool) (w0 : DiagVar) (u : DStacks), u.sW = src → u.sWTmp = dst →
      ∃ w', RunsTo (zakDiagFinTM2 k) (dCfg (some .epCopyW) w0 u)
        (dCfg (some .epRevW) w' { u with sW := [], sWTmp := src.reverse ++ dst }) (src.length + 1) := by
    intro src; induction src with
    | nil =>
      intro dst w0 u hW hWT
      refine ⟨{ w0 with bit := none }, dStep_cfg _ _ _ _ _ _ ?_⟩
      simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, hW, List.head?_nil, List.tail_nil,
        decide_true, cond_true, List.reverse_nil, List.nil_append]
      congr 1; funext j; cases j <;> simp [DStacks.toFun, hWT]
    | cons bit tl ih =>
      intro dst w0 u hW hWT
      have hst : RunsTo (zakDiagFinTM2 k) (dCfg (some .epCopyW) w0 u)
          (dCfg (some .epCopyW) { w0 with bit := some bit }
            { u with sW := tl, sWTmp := bit :: dst }) 1 := by
        refine dStep_cfg _ _ _ _ _ _ ?_
        simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, hW, List.head?_cons, List.tail_cons,
          reduceCtorEq, decide_false, cond_false, Option.getD_some]
        congr 1; funext j; cases j <;> simp [DStacks.toFun, hWT]
      obtain ⟨w', hrec⟩ := ih (bit :: dst) { w0 with bit := some bit }
        { u with sW := tl, sWTmp := bit :: dst } rfl rfl
      have hrev : tl.reverse ++ (bit :: dst) = (bit :: tl).reverse ++ dst := by
        rw [List.reverse_cons, List.append_assoc]; rfl
      rw [hrev] at hrec; exact ⟨w', (hst.trans hrec).mono (by simp; omega)⟩
  have hbuild_s0 : ∀ (q acc : ℕ) (w0 : DiagVar) (u : DStacks), u.rLo = q → u.rA5 = acc → u.s0 = List.replicate acc true →
      RunsTo (zakDiagFinTM2 k) (dCfg (some .epBuildS0) w0 u)
        (dCfg (some .epRestLo) { w0 with tick := none }
          { u with rLo := 0, rA5 := acc + q, s0 := List.replicate (acc + q) true }) (q + 1) := by
    intro q; induction q with
    | zero =>
      intro acc w0 u hq h5 hs0'
      refine dStep_cfg _ _ _ _ _ _ ?_
      simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, hq, List.replicate_zero,
        List.head?_nil, List.tail_nil, decide_true, cond_true, Nat.add_zero]
      congr 1; funext j; cases j <;> simp [DStacks.toFun, h5, hs0']
    | succ q ih =>
      intro acc w0 u hq h5 hs0'
      have hst : RunsTo (zakDiagFinTM2 k) (dCfg (some .epBuildS0) w0 u)
          (dCfg (some .epBuildS0) { w0 with tick := some () }
            { u with rLo := q, rA5 := acc + 1, s0 := List.replicate (acc + 1) true }) 1 := by
        refine dStep_cfg _ _ _ _ _ _ ?_
        simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, hq, List.replicate_succ,
          List.head?_cons, List.tail_cons, reduceCtorEq, decide_false, cond_false]
        congr 1; funext j; cases j <;> simp [DStacks.toFun, List.replicate_succ, h5, hs0']
      have hrec := ih (acc + 1) { w0 with tick := some () }
        { u with rLo := q, rA5 := acc + 1, s0 := List.replicate (acc + 1) true } rfl rfl rfl
      have hfe : ({ u with rLo := 0, rA5 := acc + 1 + q, s0 := List.replicate (acc + 1 + q) true } : DStacks) =
          { u with rLo := 0, rA5 := acc + (q + 1), s0 := List.replicate (acc + (q + 1)) true } := by
        rw [show acc + 1 + q = acc + (q + 1) by omega]
      rw [hfe] at hrec; exact (hst.trans hrec).mono (by omega)
  have hrew_ep : ∀ (src dst : List ProgSym) (w0 : DiagVar) (u : DStacks), u.sProgTmp = src → u.sProg = dst →
      ∃ w', RunsTo (zakDiagFinTM2 k) (dCfg (some .epRewindProg) w0 u)
        (dCfg (some .odoScan) w' { u with sProgTmp := [], sProg := src.reverse ++ dst }) (src.length + 1) := by
    intro src; induction src with
    | nil =>
      intro dst w0 u hPT hP
      refine ⟨{ w0 with sym := none }, dStep_cfg _ _ _ _ _ _ ?_⟩
      simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, hPT, List.head?_nil, List.tail_nil,
        decide_true, cond_true, List.reverse_nil, List.nil_append]
      congr 1; funext j; cases j <;> simp [DStacks.toFun, hP]
    | cons sym tl ih =>
      intro dst w0 u hPT hP
      have hst : RunsTo (zakDiagFinTM2 k) (dCfg (some .epRewindProg) w0 u)
          (dCfg (some .epRewindProg) { w0 with sym := some sym }
            { u with sProgTmp := tl, sProg := sym :: dst }) 1 := by
        refine dStep_cfg _ _ _ _ _ _ ?_
        simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, hPT, List.head?_cons, List.tail_cons,
          reduceCtorEq, decide_false, cond_false, Option.getD_some]
        congr 1; funext j; cases j <;> simp [DStacks.toFun, hP]
      obtain ⟨w', hrec⟩ := ih (sym :: dst) { w0 with sym := some sym }
        { u with sProgTmp := tl, sProg := sym :: dst } rfl rfl
      have hrev : tl.reverse ++ (sym :: dst) = (sym :: tl).reverse ++ dst := by
        rw [List.reverse_cons, List.append_assoc]; rfl
      rw [hrev] at hrec; exact ⟨w', (hst.trans hrec).mono (by simp; omega)⟩
  have hodo_rest : ∀ (src dst : List Bool) (w0 : DiagVar) (u : DStacks), u.sWTmp = src → u.sW = dst →
      ∃ w', RunsTo (zakDiagFinTM2 k) (dCfg (some .odoRestore) w0 u)
        (dCfg (some .epBuildS0) w' { u with sWTmp := [], sW := src.reverse ++ dst }) (src.length + 1) := by
    intro src; induction src with
    | nil =>
      intro dst w0 u hWT hW
      refine ⟨{ w0 with bit := none }, dStep_cfg _ _ _ _ _ _ ?_⟩
      simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, hWT, List.head?_nil, List.tail_nil,
        decide_true, cond_true, List.reverse_nil, List.nil_append]
      congr 1; funext j; cases j <;> simp [DStacks.toFun, hW]
    | cons bit tl ih =>
      intro dst w0 u hWT hW
      have hst : RunsTo (zakDiagFinTM2 k) (dCfg (some .odoRestore) w0 u)
          (dCfg (some .odoRestore) { w0 with bit := some bit }
            { u with sWTmp := tl, sW := bit :: dst }) 1 := by
        refine dStep_cfg _ _ _ _ _ _ ?_
        simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, hWT, List.head?_cons, List.tail_cons,
          reduceCtorEq, decide_false, cond_false, Option.getD_some]
        congr 1; funext j; cases j <;> simp [DStacks.toFun, hW]
      obtain ⟨w', hrec⟩ := ih (bit :: dst) { w0 with bit := some bit }
        { u with sWTmp := tl, sW := bit :: dst } rfl rfl
      have hrev : tl.reverse ++ (bit :: dst) = (bit :: tl).reverse ++ dst := by
        rw [List.reverse_cons, List.append_assoc]; rfl
      rw [hrev] at hrec; exact ⟨w', (hst.trans hrec).mono (by simp; omega)⟩
  have hodo_scan : ∀ (rest : List Bool) (ones : ℕ) (w0 : DiagVar) (u : DStacks),
      ones + rest.length ≤ B →
      u.sW = rest → u.sWTmp = List.replicate ones false → u.rA = B - (ones + rest.length) →
      (match odoStepGo B ones rest with
       | none =>
         ∃ w', RunsTo (zakDiagFinTM2 k) (dCfg (some .odoScan) w0 u)
           (dCfg (some (.cleanup true 0)) w' { u with sW := [], sWTmp := List.replicate (ones + rest.length) false, rA := 0 }) (rest.length + 1)
       | some w' =>
         w'.length ≤ B ∧
         ∃ v', RunsTo (zakDiagFinTM2 k) (dCfg (some .odoScan) w0 u)
           (dCfg (some .epBuildS0) v' { u with sW := w', sWTmp := [], rA := B - w'.length })
           (2 * rest.length + ones + 3)) := by
    intro rest; induction rest with
    | nil =>
      intro ones w0 u hle hW hWT hA
      simp only [odoStepGo, List.length_nil, Nat.add_zero] at hle hA ⊢
      by_cases hlt : ones < B
      · simp only [hlt, ↓reduceIte]
        have hAr : u.rA = (B - ones - 1) + 1 := by omega
        have hst : RunsTo (zakDiagFinTM2 k) (dCfg (some .odoScan) w0 u)
            (dCfg (some .odoRestore) { w0 with bit := none, tick := some () }
              { u with sW := [], sWTmp := List.replicate (ones + 1) false, rA := B - (ones + 1) }) 1 := by
          refine dStep_cfg _ _ _ _ _ _ ?_
          simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, hW, List.head?_nil, List.tail_nil,
            reduceCtorEq, decide_false, cond_false, Function.update_of_ne (by decide : DiagK.rA ≠ DiagK.sW), hAr, List.replicate_succ, List.head?_cons, List.tail_cons]
          congr 1; funext j; cases j <;> (simp [DStacks.toFun, hWT]; try omega)
        obtain ⟨v', hrr⟩ := hodo_rest (List.replicate (ones + 1) false) []
          { w0 with bit := none, tick := some () }
          { u with sW := [], sWTmp := List.replicate (ones + 1) false, rA := B - (ones + 1) } rfl rfl
        simp only [List.reverse_replicate, List.append_nil, List.length_replicate] at hrr ⊢
        exact ⟨by omega, v', (hst.trans hrr).mono (by omega)⟩
      · simp only [hlt, ↓reduceIte]
        have hA0 : u.rA = 0 := by omega
        refine ⟨{ w0 with bit := none, tick := none }, dStep_cfg _ _ _ _ _ _ ?_⟩
        simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, hW, hA0, List.replicate_zero,
          List.head?_nil, List.tail_nil, reduceCtorEq, decide_false, cond_false, Function.update_of_ne (by decide : DiagK.rA ≠ DiagK.sW), decide_true, cond_true]
        congr 1; funext j; cases j <;> simp [DStacks.toFun, hWT]
    | cons bit tl ih =>
      intro ones w0 u hle hW hWT hA
      cases bit with
      | false =>
        simp only [odoStepGo]
        have hst : RunsTo (zakDiagFinTM2 k) (dCfg (some .odoScan) w0 u)
            (dCfg (some .odoRestore) { w0 with bit := some false }
              { u with sW := true :: tl }) 1 := by
          refine dStep_cfg _ _ _ _ _ _ ?_
          simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, hW, List.head?_cons, List.tail_cons,
            Option.some.injEq, reduceCtorEq, decide_false, cond_false, decide_true, cond_true]
          congr 1; funext j; cases j <;> simp [DStacks.toFun]
        obtain ⟨v', hrr⟩ := hodo_rest (List.replicate ones false) (true :: tl)
          { w0 with bit := some false } { u with sW := true :: tl } hWT rfl
        simp only [List.reverse_replicate, List.length_replicate] at hrr
        refine ⟨by simp at hle ⊢; omega, v', ?_⟩
        have hlen_eq : (List.replicate ones false ++ true :: tl).length = ones + (false :: tl).length := by simp
        rw [hlen_eq]
        rw [show B - (ones + (false :: tl).length) = u.rA from hA.symm]
        exact (hst.trans hrr).mono (by show 1 + (ones + 1) ≤ 2 * (tl.length + 1) + ones + 3; omega)
      | true =>
        simp only [odoStepGo]
        have hst : RunsTo (zakDiagFinTM2 k) (dCfg (some .odoScan) w0 u)
            (dCfg (some .odoScan) { w0 with bit := some true }
              { u with sW := tl, sWTmp := List.replicate (ones + 1) false }) 1 := by
          refine dStep_cfg _ _ _ _ _ _ ?_
          simp only [zakDiagProg, TM2.stepAux, DStacks.toFun, hW, List.head?_cons, List.tail_cons,
            decide_true, cond_true, List.replicate_succ]
          congr 1; funext j; cases j <;> simp [DStacks.toFun, hWT]
        have hsub := ih (ones + 1) { w0 with bit := some true }
          { u with sW := tl, sWTmp := List.replicate (ones + 1) false }
          (by simp at hle; omega) rfl rfl (by simp at hA ⊢; omega)
        cases hres : odoStepGo B (ones + 1) tl with
        | none =>
          rw [hres] at hsub
          obtain ⟨w', hr⟩ := hsub
          rw [show ones + 1 + tl.length = ones + (true :: tl).length by simp; omega] at hr
          exact ⟨w', (hst.trans hr).mono (by simp; omega)⟩
        | some w' =>
          rw [hres] at hsub
          obtain ⟨hl', v', hr⟩ := hsub
          exact ⟨hl', v', (hst.trans hr).mono (by simp; omega)⟩
  -- 3. Per-step simulation & cleanup cost bound
  let iterCost := 25 * (L + 1) ^ 2 + 120 * (L + 1) + 120
  have hcleanup_ep : ∀ (out' : Bool) (dv1 : DiagVar) (S1 : ∀ j, List (diagΓ j)),
      S1 .sOut = [] → S1 .sIn = wIn.map some →
      S1 .s0 = [] → S1 .s1 = [] → (S1 .sW).length ≤ B → S1 .sWTmp = [] →
      (S1 .sProg).length + (S1 .sProgTmp).length ≤ p.length →
      S1 .rN = List.replicate n () → S1 .rLog = List.replicate L () →
      S1 .rI = List.replicate i () → S1 .rLo = List.replicate lo () →
      S1 .rM = [] → S1 .rC = [] → S1 .rB = [] → S1 .rT = List.replicate t () →
      S1 .rQ = [] → S1 .rIdx = [] → S1 .rClock = [] →
      (S1 .rA).length ≤ B → S1 .rA2 = [] → S1 .rA3 = [] → S1 .rA4 = [] → S1 .rA5 = [] →
      RunsTo (zakDiagFinTM2 k) ⟨some (.cleanup out' 0), dv1, S1⟩
        (haltList (zakDiagFinTM2 k) [out']) (wIn.length + 12 * n + 50) := by
    intro out' dv1 S1 ho hi' h0 h1 hw hwt hp' hn' hl' hi1 hlo' hm' hc' hb' ht' hq' hix hck ha' ha2 ha3 ha4 ha5
    exact (dCleanup_outputs out' dv1 S1 ho).mono (by
      simp only [sumStackLens, hi', h0, h1, hwt, hn', hl', hi1, hlo', hm', hc', hb', ht', hq', hix, hck,
        ha2, ha3, ha4, ha5, List.length_nil, List.length_map, List.length_replicate]
      omega)
  -- 4. Full odometer loop by induction on remaining shortlex steps `d = 2^(B+1) - 1 - shortlexIdx w`
  have hloop : ∀ (d : ℕ) (w : List Bool) (w0 : DiagVar),
      w.length ≤ B → 2 ^ (B + 1) - 1 - shortlexIdx w ≤ d →
      RunsTo (zakDiagFinTM2 k) (dCfg (some .epBuildS0) w0 { sBase with sW := w, rA := B - w.length })
        (haltList (zakDiagFinTM2 k)
          [!(decide (∃ u : List Bool, u.length ≤ B ∧ shortlexIdx w ≤ shortlexIdx u ∧
              (decodeV2 m).acceptsIn (List.replicate lo true) u t = true))])
        ((d + 1) * iterCost + wIn.length + 12 * n + 80) := by
    intro d; induction d with
    | zero =>
      intro w w0 hw hd
      have hidx_max : shortlexIdx w = 2 ^ (B + 1) - 2 := by
        have hlt := (shortlexIdx_lt_iff w B).mpr hw; omega
      have hmax : w = List.replicate B true := by
        by_contra hne
        cases hs : odoStep B w with
        | none => exact hne ((odoStep_none_iff B w hw).mp hs)
        | some w' =>
          have hw' := odoStep_some_len B w w' hw hs
          have h1 := odoStepGo_bits B 0 w w' (by simpa [odoStep] using hs)
          have hlt' := (shortlexIdx_lt_iff w' B).mpr hw'
          simp only [List.replicate_zero, List.nil_append] at h1; omega
      -- Run one iteration on w = replicate B true
      have hbs0 := hbuild_s0 lo 0 w0 { sBase with sW := w, rA := B - w.length } rfl rfl rfl
      simp only [Nat.zero_add] at hbs0
      have hrlo := dMoveU_runsTo (k := k) .epRestLo .epCopyW .rA5 .rLo rfl rfl (by decide) rfl lo 0
        { w0 with tick := none }
        ({ sBase with sW := w, rA := B - w.length, rLo := 0, rA5 := lo, s0 := List.replicate lo true } : DStacks).toFun rfl rfl
      have hrloe : (Function.update (Function.update
          ({ sBase with sW := w, rA := B - w.length, rLo := 0, rA5 := lo, s0 := List.replicate lo true } : DStacks).toFun .rA5 [])
          .rLo (dRep .rLo rfl (lo + 0)) : ∀ j, List (diagΓ j)) =
          ({ sBase with sW := w, rA := B - w.length, s0 := List.replicate lo true } : DStacks).toFun := by
        funext j; cases j <;> simp [DStacks.toFun, dRep, sBase, s0]
      dsimp only at hrlo; rw [hrloe] at hrlo
      obtain ⟨w1, hcw⟩ := hcopy_w w [] { w0 with tick := none }
        { sBase with sW := w, rA := B - w.length, s0 := List.replicate lo true } rfl rfl
      simp only [List.append_nil] at hcw
      obtain ⟨w2, hrw⟩ := hrev_pair w.reverse [] [] w1
        { sBase with sW := [], sWTmp := w.reverse, rA := B - w.length, s0 := List.replicate lo true } rfl rfl rfl
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hrw
      have hct := dDuplU_runsTo (k := k) .epCopyT .epRestT .rT .rClock .rA5 rfl rfl rfl (by decide) (by decide) (by decide) rfl
        t 0 0 w2 ({ sBase with sW := w, s1 := w, rA := B - w.length, s0 := List.replicate lo true } : DStacks).toFun rfl rfl rfl
      have hcte : (Function.update (Function.update (Function.update
          ({ sBase with sW := w, s1 := w, rA := B - w.length, s0 := List.replicate lo true } : DStacks).toFun .rT [])
          .rClock (dRep .rClock rfl (t + 0))) .rA5 (dRep .rA5 rfl (t + 0)) : ∀ j, List (diagΓ j)) =
          ({ sBase with sW := w, s1 := w, rA := B - w.length, rT := 0, rClock := t, rA5 := t, s0 := List.replicate lo true } : DStacks).toFun := by
        funext j; cases j <;> simp [DStacks.toFun, dRep]
      rw [hcte] at hct
      have hrt := dMoveU_runsTo (k := k) .epRestT .epRun .rA5 .rT rfl rfl (by decide) rfl t 0 { w2 with tick := none }
        ({ sBase with sW := w, s1 := w, rA := B - w.length, rT := 0, rClock := t, rA5 := t, s0 := List.replicate lo true } : DStacks).toFun rfl rfl
      have hrte : (Function.update (Function.update
          ({ sBase with sW := w, s1 := w, rA := B - w.length, rT := 0, rClock := t, rA5 := t, s0 := List.replicate lo true } : DStacks).toFun .rA5 [])
          .rT (dRep .rT rfl (t + 0)) : ∀ j, List (diagΓ j)) =
          ({ sBase with sW := w, s1 := w, rA := B - w.length, rClock := t, s0 := List.replicate lo true } : DStacks).toFun := by
        funext j; cases j <;> simp [DStacks.toFun, dRep, sBase, s0]
      dsimp only at hrt; rw [hrte] at hrt
      let sRun : DStacks := { sBase with sW := w, s1 := w, rA := B - w.length, rClock := t, s0 := List.replicate lo true }
      have hrun1 : RunsTo (zakDiagFinTM2 k) (dCfg (some .epRun) { w2 with tick := none } sRun)
          (dCfg (some (.univ .endpoint .buildIdx)) { w2 with tick := none, uv := univInitVar } sRun) 1 := by
        refine dStep_cfg _ _ _ _ _ _ ?_; simp [zakDiagProg, TM2.stepAux]
      obtain ⟨dv', S', bout, hbeq, hsim, hpi', hs0', hs1', hq', hi', hck', ho', hoth'⟩ :=
        diagUniv_runsTo k .endpoint p (List.replicate lo true) w t
          { w2 with tick := none, uv := univInitVar } sRun.toFun rfl rfl rfl rfl rfl rfl rfl rfl
      have hacc_eq : bout = (decodeV2 m).acceptsIn (List.replicate lo true) w t := hbeq
      have honly : ∀ u : List Bool, u.length ≤ B → shortlexIdx w ≤ shortlexIdx u → u = w := by
        intro u hu hle
        have hlt := (shortlexIdx_lt_iff u B).mpr hu
        have heq : shortlexIdx u = shortlexIdx w := by omega
        -- Injectivity of shortlexIdx on w = replicate B true
        have hbt : ∀ q : ℕ, bitsToNat (List.replicate q true) = 2 ^ q - 1 := by
          intro q; induction q with
          | zero => rfl
          | succ q ihq => have := Nat.one_le_two_pow (n := q); simp [List.replicate_succ, bitsToNat, ihq, Nat.pow_succ]; omega
        have hul : u.length = B := by
          by_contra hne
          have h1 := bitsToNat_lt_two_pow u
          have h2 : 2 ^ (u.length + 1) ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) (by omega)
          rw [Nat.pow_succ] at h2
          simp only [shortlexIdx, hmax, List.length_replicate, hbt] at heq
          have := Nat.one_le_two_pow (n := u.length); have := Nat.one_le_two_pow (n := B); omega
        have hub : bitsToNat u = 2 ^ B - 1 := by
          simp only [shortlexIdx, hul, hmax, List.length_replicate, hbt] at heq; omega
        have hallT : ∀ v : List Bool, bitsToNat v = 2 ^ v.length - 1 → v = List.replicate v.length true := by
          intro v; induction v with
          | nil => intro _; rfl
          | cons bit tl ihv =>
            intro hvb; have hlt' := bitsToNat_lt_two_pow tl; have hp := Nat.one_le_two_pow (n := tl.length)
            cases bit with
            | false => simp [bitsToNat, Nat.pow_succ] at hvb; omega
            | true =>
              simp [bitsToNat, Nat.pow_succ] at hvb
              have := ihv (by omega); rw [List.length_cons, List.replicate_succ, ← this]
        rw [hmax, ← hul]; exact hallT u (by rwa [hul])
      have hprefix := (((((hbs0.trans hrlo).trans hcw).trans hrw).trans hct).trans hrt).trans hrun1 |>.trans hsim
      cases hb_val : bout with
      | true =>
        have hex_eq : decide (∃ u : List Bool, u.length ≤ B ∧ shortlexIdx w ≤ shortlexIdx u ∧
            (decodeV2 m).acceptsIn (List.replicate lo true) u t = true) = true := by
          simp only [decide_eq_true_eq]
          exact ⟨w, hw, le_refl _, by rwa [← hacc_eq]⟩
        rw [hex_eq]; simp only [Bool.not_true]
        have hcl := dCleanup_outputs (k := k) false dv' S' ho'
        have hcb : sumStackLens S' + 24 ≤ wIn.length + 12 * n + 50 := by
          have := hoth' .sIn (by intro uj; cases uj <;> decide)
          have := hoth' .sW (by intro uj; cases uj <;> decide)
          have := hoth' .sWTmp (by intro uj; cases uj <;> decide)
          have := hoth' .rN (by intro uj; cases uj <;> decide)
          have := hoth' .rLog (by intro uj; cases uj <;> decide)
          have := hoth' .rI (by intro uj; cases uj <;> decide)
          have := hoth' .rLo (by intro uj; cases uj <;> decide)
          have := hoth' .rM (by intro uj; cases uj <;> decide)
          have := hoth' .rC (by intro uj; cases uj <;> decide)
          have := hoth' .rB (by intro uj; cases uj <;> decide)
          have := hoth' .rT (by intro uj; cases uj <;> decide)
          have := hoth' .rA (by intro uj; cases uj <;> decide)
          have := hoth' .rA2 (by intro uj; cases uj <;> decide)
          have := hoth' .rA3 (by intro uj; cases uj <;> decide)
          have := hoth' .rA4 (by intro uj; cases uj <;> decide)
          have := hoth' .rA5 (by intro uj; cases uj <;> decide)
          have hpl' : (S' .sProg).length + (S' .sProgTmp).length = p.length := by
            have := congrArg List.length hpi'; simp at this; omega
          simp only [sumStackLens, *, sRun, sBase, s0, DStacks.toFun,
            List.length_nil, List.length_replicate, List.length_map] at hs0' hs1' ⊢
          have hck_eq_r : c * lo ^ k = min (c * lo ^ k) (Nat.log 2 n + 1) := hmin_ck.symm
          have hc_L : c ≤ min (c * lo ^ k) (Nat.log 2 n + 1) := by rw [← hck_eq_r]; exact hc_le
          have hL_sum : Nat.log 2 n = min (c * lo ^ k) (Nat.log 2 n + 1) + b + lo + i + 2 := by
            rw [← hck_eq_r]; exact hL_eq
          have h2L_n : 2 * Nat.log 2 n ≤ n := h2L_le
          omega
        dsimp only [simExitLabel] at hprefix; rw [hb_val] at hprefix
        refine (hprefix.trans (hcl.mono hcb)).mono ?_
        have h1 : (11 * p.length + 14) * (t + 1) ≤ 25 * (L + 1) ^ 2 := by
          have ha : 11 * p.length + 14 ≤ 25 * (L + 1) := by omega
          have hb : t + 1 ≤ L + 1 := by omega
          calc (11 * p.length + 14) * (t + 1)
              ≤ (25 * (L + 1)) * (L + 1) := Nat.mul_le_mul ha hb
            _ = 25 * (L + 1) ^ 2 := by ring
        have hpre_lin :
            1 + (lo + 1) + (B - w.length + 1) + (w.length + 1) + (w.length + 1) + (t + 1) + (t + 1) + 1 + 2 ≤
            120 * (L + 1) + 120 := by omega
        dsimp only [iterCost]; omega
      | false =>
        have hex_eq : decide (∃ u : List Bool, u.length ≤ B ∧ shortlexIdx w ≤ shortlexIdx u ∧
            (decodeV2 m).acceptsIn (List.replicate lo true) u t = true) = false := by
          simp only [decide_eq_false_iff_not, not_exists, not_and]
          intro u hu hle ha
          rw [honly u hu hle, ← hacc_eq, hb_val] at ha; cases ha
        rw [hex_eq]; simp only [Bool.not_false]
        -- Clear simulator stacks and rewind sProg, then odoScan exits to cleanup true 0
        let dv1 : DiagVar := { dv' with bit := none }
        let dv2 : DiagVar := { dv1 with tick := none }
        let S1 := Function.update S' .s0 []
        let S2 := Function.update S1 .s1 []
        let S3 := Function.update S2 .rQ []
        let S4 := Function.update S3 .rIdx []
        have hcs0 := dClearAny_runsTo (k := k) .epClrS0 .epClrS1 .s0 rfl (S' .s0) dv' S' rfl
        have hcs1 := dClearAny_runsTo (k := k) .epClrS1 .epClrQ .s1 rfl (S' .s1) dv1 S1
          (by dsimp only [S1]; rw [Function.update_of_ne (by decide)])
        have hcq := dClearU_runsTo (k := k) .epClrQ .epClrIdx .rQ rfl rfl (S' .rQ).length dv1 S2
          (by dsimp only [S2, S1, dRep]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
              exact List.eq_replicate_iff.mpr ⟨rfl, fun _ _ => rfl⟩)
        have hcix := dClearU_runsTo (k := k) .epClrIdx .epClrClk .rIdx rfl rfl (S' .rIdx).length dv2 S3
          (by dsimp only [S3, S2, S1, dRep]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
              exact List.eq_replicate_iff.mpr ⟨rfl, fun _ _ => rfl⟩)
        have hcck := dClearU_runsTo (k := k) .epClrClk .epRewindProg .rClock rfl rfl (S' .rClock).length dv2 S4
          (by dsimp only [S4, S3, S2, S1, dRep]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
              exact List.eq_replicate_iff.mpr ⟨rfl, fun _ _ => rfl⟩)
        let sRew : DStacks := { sBase with sW := w, rA := B - w.length, sProg := S' .sProg, sProgTmp := S' .sProgTmp }
        have hrew_eq : (Function.update S4 .rClock [] : ∀ j, List (diagΓ j)) = sRew.toFun := by
          funext j; cases j with
          | s0 => simp [S4, S3, S2, S1, sRew, sBase, s0, DStacks.toFun] | s1 => simp [S4, S3, S2, S1, sRew, sBase, s0, DStacks.toFun]
          | rQ => simp [S4, S3, S2, S1, sRew, sBase, s0, DStacks.toFun] | rIdx => simp [S4, S3, S2, S1, sRew, sBase, s0, DStacks.toFun]
          | rClock => simp [S4, S3, S2, S1, sRew, sBase, s0, DStacks.toFun] | sProg => simp [S4, S3, S2, S1, sRew, DStacks.toFun]
          | sProgTmp => simp [S4, S3, S2, S1, sRew, DStacks.toFun]
          | sOut => simpa [S4, S3, S2, S1, sRew, DStacks.toFun] using ho'
          | sIn | sW | sWTmp | rN | rLog | rI | rLo | rM | rC | rB | rT | rA | rA2 | rA3 | rA4 | rA5 =>
            simpa [S4, S3, S2, S1, sRew, DStacks.toFun, sRun] using hoth' _ (by intro uj; cases uj <;> decide)
        obtain ⟨wr, hrwg⟩ := hrew_ep (S' .sProgTmp) (S' .sProg) dv2 sRew rfl rfl
        rw [hpi'] at hrwg
        have hsc := hodo_scan w 0 wr { sRew with sProgTmp := [], sProg := p } (by omega) rfl rfl (by dsimp only [sRew]; omega)
        have hnone : odoStepGo B 0 w = none := (odoStep_none_iff B w hw).mpr hmax
        rw [hnone] at hsc; obtain ⟨wf, hsc'⟩ := hsc
        have hcl := dCleanup_outputs (k := k) true wf { sRew with sProgTmp := [], sProg := p, sW := [], sWTmp := List.replicate (0 + w.length) false, rA := 0 }.toFun rfl
        have hcl_b : sumStackLens ({ sRew with sProgTmp := [], sProg := p, sW := [], sWTmp := List.replicate (0 + w.length) false, rA := 0 } : DStacks).toFun + 24 ≤
            wIn.length + 12 * n + 50 := by
          simp only [sumStackLens, DStacks.toFun, sRew, sBase, s0, List.length_nil, List.length_replicate, List.length_map]
          have hck_eq_r : c * lo ^ k = min (c * lo ^ k) (Nat.log 2 n + 1) := hmin_ck.symm
          have hc_L : c ≤ min (c * lo ^ k) (Nat.log 2 n + 1) := by rw [← hck_eq_r]; exact hc_le
          have hL_sum : Nat.log 2 n = min (c * lo ^ k) (Nat.log 2 n + 1) + b + lo + i + 2 := by
            rw [← hck_eq_r]; exact hL_eq
          have h2L_n : 2 * Nat.log 2 n ≤ n := h2L_le
          omega
        have hclr_all : RunsTo (zakDiagFinTM2 k) ⟨some .epClrS0, dv', S'⟩
            (dCfg (some .epRewindProg) dv2 sRew)
            ((S' .s0).length + (S' .s1).length + (S' .rQ).length + (S' .rIdx).length + (S' .rClock).length + 5) := by
          have h := (((hcs0.trans hcs1).trans hcq).trans hcix).trans hcck
          rw [hrew_eq] at h; exact h.mono (by omega)
        dsimp only [simExitLabel] at hprefix; rw [hb_val] at hprefix
        have hfin := (((hprefix.trans hclr_all).trans hrwg).trans hsc').trans (hcl.mono hcl_b)
        refine hfin.mono ?_
        have hpl' : (S' .sProg).length + (S' .sProgTmp).length = p.length := by
          have := congrArg List.length hpi'; simp at this; omega
        have h1 : (11 * p.length + 14) * (t + 1) ≤ 25 * (L + 1) ^ 2 := by
          have ha : 11 * p.length + 14 ≤ 25 * (L + 1) := by omega
          have hb : t + 1 ≤ L + 1 := by omega
          calc (11 * p.length + 14) * (t + 1)
              ≤ (25 * (L + 1)) * (L + 1) := Nat.mul_le_mul ha hb
            _ = 25 * (L + 1) ^ 2 := by ring
        simp only [List.length_replicate] at hs0' hs1'
        dsimp only [iterCost]; omega
    | succ d ih =>
      intro w w0 hw hd
      -- Run one iteration on w
      have hbs0 := hbuild_s0 lo 0 w0 { sBase with sW := w, rA := B - w.length } rfl rfl rfl
      simp only [Nat.zero_add] at hbs0
      have hrlo := dMoveU_runsTo (k := k) .epRestLo .epCopyW .rA5 .rLo rfl rfl (by decide) rfl lo 0
        { w0 with tick := none }
        ({ sBase with sW := w, rA := B - w.length, rLo := 0, rA5 := lo, s0 := List.replicate lo true } : DStacks).toFun rfl rfl
      have hrloe : (Function.update (Function.update
          ({ sBase with sW := w, rA := B - w.length, rLo := 0, rA5 := lo, s0 := List.replicate lo true } : DStacks).toFun .rA5 [])
          .rLo (dRep .rLo rfl (lo + 0)) : ∀ j, List (diagΓ j)) =
          ({ sBase with sW := w, rA := B - w.length, s0 := List.replicate lo true } : DStacks).toFun := by
        funext j; cases j <;> simp [DStacks.toFun, dRep, sBase, s0]
      dsimp only at hrlo; rw [hrloe] at hrlo
      obtain ⟨w1, hcw⟩ := hcopy_w w [] { w0 with tick := none }
        { sBase with sW := w, rA := B - w.length, s0 := List.replicate lo true } rfl rfl
      simp only [List.append_nil] at hcw
      obtain ⟨w2, hrw⟩ := hrev_pair w.reverse [] [] w1
        { sBase with sW := [], sWTmp := w.reverse, rA := B - w.length, s0 := List.replicate lo true } rfl rfl rfl
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hrw
      have hct := dDuplU_runsTo (k := k) .epCopyT .epRestT .rT .rClock .rA5 rfl rfl rfl (by decide) (by decide) (by decide) rfl
        t 0 0 w2 ({ sBase with sW := w, s1 := w, rA := B - w.length, s0 := List.replicate lo true } : DStacks).toFun rfl rfl rfl
      have hcte : (Function.update (Function.update (Function.update
          ({ sBase with sW := w, s1 := w, rA := B - w.length, s0 := List.replicate lo true } : DStacks).toFun .rT [])
          .rClock (dRep .rClock rfl (t + 0))) .rA5 (dRep .rA5 rfl (t + 0)) : ∀ j, List (diagΓ j)) =
          ({ sBase with sW := w, s1 := w, rA := B - w.length, rT := 0, rClock := t, rA5 := t, s0 := List.replicate lo true } : DStacks).toFun := by
        funext j; cases j <;> simp [DStacks.toFun, dRep]
      rw [hcte] at hct
      have hrt := dMoveU_runsTo (k := k) .epRestT .epRun .rA5 .rT rfl rfl (by decide) rfl t 0 { w2 with tick := none }
        ({ sBase with sW := w, s1 := w, rA := B - w.length, rT := 0, rClock := t, rA5 := t, s0 := List.replicate lo true } : DStacks).toFun rfl rfl
      have hrte : (Function.update (Function.update
          ({ sBase with sW := w, s1 := w, rA := B - w.length, rT := 0, rClock := t, rA5 := t, s0 := List.replicate lo true } : DStacks).toFun .rA5 [])
          .rT (dRep .rT rfl (t + 0)) : ∀ j, List (diagΓ j)) =
          ({ sBase with sW := w, s1 := w, rA := B - w.length, rClock := t, s0 := List.replicate lo true } : DStacks).toFun := by
        funext j; cases j <;> simp [DStacks.toFun, dRep, sBase, s0]
      dsimp only at hrt; rw [hrte] at hrt
      let sRun : DStacks := { sBase with sW := w, s1 := w, rA := B - w.length, rClock := t, s0 := List.replicate lo true }
      have hrun1 : RunsTo (zakDiagFinTM2 k) (dCfg (some .epRun) { w2 with tick := none } sRun)
          (dCfg (some (.univ .endpoint .buildIdx)) { w2 with tick := none, uv := univInitVar } sRun) 1 := by
        refine dStep_cfg _ _ _ _ _ _ ?_; simp [zakDiagProg, TM2.stepAux]
      obtain ⟨dv', S', bout, hbeq, hsim, hpi', hs0', hs1', hq', hi', hck', ho', hoth'⟩ :=
        diagUniv_runsTo k .endpoint p (List.replicate lo true) w t
          { w2 with tick := none, uv := univInitVar } sRun.toFun rfl rfl rfl rfl rfl rfl rfl rfl
      have hacc_eq : bout = (decodeV2 m).acceptsIn (List.replicate lo true) w t := hbeq
      have hprefix := (((((hbs0.trans hrlo).trans hcw).trans hrw).trans hct).trans hrt).trans hrun1 |>.trans hsim
      cases hb_val : bout with
      | true =>
        have hex_eq : decide (∃ u : List Bool, u.length ≤ B ∧ shortlexIdx w ≤ shortlexIdx u ∧
            (decodeV2 m).acceptsIn (List.replicate lo true) u t = true) = true := by
          simp only [decide_eq_true_eq]
          exact ⟨w, hw, le_refl _, by rwa [← hacc_eq]⟩
        rw [hex_eq]; simp only [Bool.not_true]
        have hcl := dCleanup_outputs (k := k) false dv' S' ho'
        have hcb : sumStackLens S' + 24 ≤ wIn.length + 12 * n + 50 := by
          have := hoth' .sIn (by intro uj; cases uj <;> decide)
          have := hoth' .sW (by intro uj; cases uj <;> decide)
          have := hoth' .sWTmp (by intro uj; cases uj <;> decide)
          have := hoth' .rN (by intro uj; cases uj <;> decide)
          have := hoth' .rLog (by intro uj; cases uj <;> decide)
          have := hoth' .rI (by intro uj; cases uj <;> decide)
          have := hoth' .rLo (by intro uj; cases uj <;> decide)
          have := hoth' .rM (by intro uj; cases uj <;> decide)
          have := hoth' .rC (by intro uj; cases uj <;> decide)
          have := hoth' .rB (by intro uj; cases uj <;> decide)
          have := hoth' .rT (by intro uj; cases uj <;> decide)
          have := hoth' .rA (by intro uj; cases uj <;> decide)
          have := hoth' .rA2 (by intro uj; cases uj <;> decide)
          have := hoth' .rA3 (by intro uj; cases uj <;> decide)
          have := hoth' .rA4 (by intro uj; cases uj <;> decide)
          have := hoth' .rA5 (by intro uj; cases uj <;> decide)
          have hpl' : (S' .sProg).length + (S' .sProgTmp).length = p.length := by
            have := congrArg List.length hpi'; simp at this; omega
          simp only [sumStackLens, *, sRun, sBase, s0, DStacks.toFun,
            List.length_nil, List.length_replicate, List.length_map] at hs0' hs1' ⊢
          have hck_eq_r : c * lo ^ k = min (c * lo ^ k) (Nat.log 2 n + 1) := hmin_ck.symm
          have hc_L : c ≤ min (c * lo ^ k) (Nat.log 2 n + 1) := by rw [← hck_eq_r]; exact hc_le
          have hL_sum : Nat.log 2 n = min (c * lo ^ k) (Nat.log 2 n + 1) + b + lo + i + 2 := by
            rw [← hck_eq_r]; exact hL_eq
          have h2L_n : 2 * Nat.log 2 n ≤ n := h2L_le
          omega
        dsimp only [simExitLabel] at hprefix; rw [hb_val] at hprefix
        refine (hprefix.trans (hcl.mono hcb)).mono ?_
        have h1 : (11 * p.length + 14) * (t + 1) ≤ 25 * (L + 1) ^ 2 := by
          have ha : 11 * p.length + 14 ≤ 25 * (L + 1) := by omega
          have hb : t + 1 ≤ L + 1 := by omega
          calc (11 * p.length + 14) * (t + 1)
              ≤ (25 * (L + 1)) * (L + 1) := Nat.mul_le_mul ha hb
            _ = 25 * (L + 1) ^ 2 := by ring
        have hpre_lin :
            1 + (lo + 1) + (B - w.length + 1) + (w.length + 1) + (w.length + 1) + (t + 1) + (t + 1) + 1 + 2 ≤
            120 * (L + 1) + 120 := by omega
        dsimp only [iterCost]
        have hmul_pos :
            25 * (L + 1) ^ 2 + 120 * (L + 1) + 120 ≤
            (d + 1 + 1) * (25 * (L + 1) ^ 2 + 120 * (L + 1) + 120) :=
          Nat.le_mul_of_pos_left _ (by omega)
        omega
      | false =>
        let dv1 : DiagVar := { dv' with bit := none }
        let dv2 : DiagVar := { dv1 with tick := none }
        let S1 := Function.update S' .s0 []
        let S2 := Function.update S1 .s1 []
        let S3 := Function.update S2 .rQ []
        let S4 := Function.update S3 .rIdx []
        have hcs0 := dClearAny_runsTo (k := k) .epClrS0 .epClrS1 .s0 rfl (S' .s0) dv' S' rfl
        have hcs1 := dClearAny_runsTo (k := k) .epClrS1 .epClrQ .s1 rfl (S' .s1) dv1 S1
          (by dsimp only [S1]; rw [Function.update_of_ne (by decide)])
        have hcq := dClearU_runsTo (k := k) .epClrQ .epClrIdx .rQ rfl rfl (S' .rQ).length dv1 S2
          (by dsimp only [S2, S1, dRep]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
              exact List.eq_replicate_iff.mpr ⟨rfl, fun _ _ => rfl⟩)
        have hcix := dClearU_runsTo (k := k) .epClrIdx .epClrClk .rIdx rfl rfl (S' .rIdx).length dv2 S3
          (by dsimp only [S3, S2, S1, dRep]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
              exact List.eq_replicate_iff.mpr ⟨rfl, fun _ _ => rfl⟩)
        have hcck := dClearU_runsTo (k := k) .epClrClk .epRewindProg .rClock rfl rfl (S' .rClock).length dv2 S4
          (by dsimp only [S4, S3, S2, S1, dRep]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
              exact List.eq_replicate_iff.mpr ⟨rfl, fun _ _ => rfl⟩)
        let sRew : DStacks := { sBase with sW := w, rA := B - w.length, sProg := S' .sProg, sProgTmp := S' .sProgTmp }
        have hrew_eq : (Function.update S4 .rClock [] : ∀ j, List (diagΓ j)) = sRew.toFun := by
          funext j; cases j with
          | s0 => simp [S4, S3, S2, S1, sRew, sBase, s0, DStacks.toFun] | s1 => simp [S4, S3, S2, S1, sRew, sBase, s0, DStacks.toFun]
          | rQ => simp [S4, S3, S2, S1, sRew, sBase, s0, DStacks.toFun] | rIdx => simp [S4, S3, S2, S1, sRew, sBase, s0, DStacks.toFun]
          | rClock => simp [S4, S3, S2, S1, sRew, sBase, s0, DStacks.toFun] | sProg => simp [S4, S3, S2, S1, sRew, DStacks.toFun]
          | sProgTmp => simp [S4, S3, S2, S1, sRew, DStacks.toFun]
          | sOut => simpa [S4, S3, S2, S1, sRew, DStacks.toFun] using ho'
          | sIn | sW | sWTmp | rN | rLog | rI | rLo | rM | rC | rB | rT | rA | rA2 | rA3 | rA4 | rA5 =>
            simpa [S4, S3, S2, S1, sRew, DStacks.toFun, sRun] using hoth' _ (by intro uj; cases uj <;> decide)
        obtain ⟨wr, hrwg⟩ := hrew_ep (S' .sProgTmp) (S' .sProg) dv2 sRew rfl rfl
        rw [hpi'] at hrwg
        have hclr_all : RunsTo (zakDiagFinTM2 k) ⟨some .epClrS0, dv', S'⟩
            (dCfg (some .epRewindProg) dv2 sRew)
            ((S' .s0).length + (S' .s1).length + (S' .rQ).length + (S' .rIdx).length + (S' .rClock).length + 5) := by
          have h := (((hcs0.trans hcs1).trans hcq).trans hcix).trans hcck
          rw [hrew_eq] at h; exact h.mono (by omega)
        dsimp only [simExitLabel] at hprefix; rw [hb_val] at hprefix
        have hsc := hodo_scan w 0 wr { sRew with sProgTmp := [], sProg := p } (by omega) rfl rfl (by dsimp only [sRew]; omega)
        cases hstep : odoStep B w with
        | none =>
          have hmax := (odoStep_none_iff B w hw).mp hstep
          have hnone0 : odoStepGo B 0 w = none := hstep
          rw [hnone0] at hsc; obtain ⟨wf, hsc'⟩ := hsc
          have hex_eq : decide (∃ u : List Bool, u.length ≤ B ∧ shortlexIdx w ≤ shortlexIdx u ∧
              (decodeV2 m).acceptsIn (List.replicate lo true) u t = true) = false := by
            simp only [decide_eq_false_iff_not, not_exists, not_and]
            intro u hu hle ha
            have hlt := (shortlexIdx_lt_iff u B).mpr hu
            have hbt : ∀ q : ℕ, bitsToNat (List.replicate q true) = 2 ^ q - 1 := by
              intro q; induction q with
              | zero => rfl
              | succ q ihq => have := Nat.one_le_two_pow (n := q); simp [List.replicate_succ, bitsToNat, ihq, Nat.pow_succ]; omega
            have hwm : shortlexIdx w = 2 ^ (B + 1) - 2 := by
              simp only [shortlexIdx, hmax, List.length_replicate, hbt, Nat.pow_succ]
              have := Nat.one_le_two_pow (n := B); omega
            have heq : shortlexIdx u = shortlexIdx w := by omega
            have hul : u.length = B := by
              by_contra hne
              have h1 := bitsToNat_lt_two_pow u
              have h2 : 2 ^ (u.length + 1) ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) (by omega)
              rw [Nat.pow_succ] at h2
              simp only [shortlexIdx, hmax, List.length_replicate, hbt] at heq
              have := Nat.one_le_two_pow (n := u.length); have := Nat.one_le_two_pow (n := B); omega
            have hub : bitsToNat u = 2 ^ B - 1 := by
              simp only [shortlexIdx, hul, hmax, List.length_replicate, hbt] at heq; omega
            have hallT : ∀ v : List Bool, bitsToNat v = 2 ^ v.length - 1 → v = List.replicate v.length true := by
              intro v; induction v with
              | nil => intro _; rfl
              | cons bit tl ihv =>
                intro hvb; have hlt' := bitsToNat_lt_two_pow tl; have hp := Nat.one_le_two_pow (n := tl.length)
                cases bit with
                | false => simp [bitsToNat, Nat.pow_succ] at hvb; omega
                | true =>
                  simp [bitsToNat, Nat.pow_succ] at hvb
                  have := ihv (by omega); rw [List.length_cons, List.replicate_succ, ← this]
            have huw : u = w := by rw [hmax, ← hul]; exact hallT u (by rwa [hul])
            rw [huw, ← hacc_eq, hb_val] at ha; cases ha
          rw [hex_eq]; simp only [Bool.not_false]
          have hcl := dCleanup_outputs (k := k) true wf { sRew with sProgTmp := [], sProg := p, sW := [], sWTmp := List.replicate (0 + w.length) false, rA := 0 }.toFun rfl
          have hcl_b : sumStackLens ({ sRew with sProgTmp := [], sProg := p, sW := [], sWTmp := List.replicate (0 + w.length) false, rA := 0 } : DStacks).toFun + 24 ≤
              wIn.length + 12 * n + 50 := by
            simp only [sumStackLens, DStacks.toFun, sRew, sBase, s0, List.length_nil, List.length_replicate, List.length_map]
            have hck_eq_r : c * lo ^ k = min (c * lo ^ k) (Nat.log 2 n + 1) := hmin_ck.symm
            have hc_L : c ≤ min (c * lo ^ k) (Nat.log 2 n + 1) := by rw [← hck_eq_r]; exact hc_le
            have hL_sum : Nat.log 2 n = min (c * lo ^ k) (Nat.log 2 n + 1) + b + lo + i + 2 := by
              rw [← hck_eq_r]; exact hL_eq
            have h2L_n : 2 * Nat.log 2 n ≤ n := h2L_le
            omega
          refine ((((hprefix.trans hclr_all).trans hrwg).trans hsc').trans (hcl.mono hcl_b)).mono ?_
          have hpl' : (S' .sProg).length + (S' .sProgTmp).length = p.length := by
            have := congrArg List.length hpi'; simp at this; omega
          have h1 : (11 * p.length + 14) * (t + 1) ≤ 25 * (L + 1) ^ 2 := by
            have ha : 11 * p.length + 14 ≤ 25 * (L + 1) := by omega
            have hb : t + 1 ≤ L + 1 := by omega
            calc (11 * p.length + 14) * (t + 1)
                ≤ (25 * (L + 1)) * (L + 1) := Nat.mul_le_mul ha hb
              _ = 25 * (L + 1) ^ 2 := by ring
          simp only [List.length_replicate] at hs0' hs1'
          dsimp only [iterCost]
          have hmul_pos :
              25 * (L + 1) ^ 2 + 120 * (L + 1) + 120 ≤
              (d + 1 + 1) * (25 * (L + 1) ^ 2 + 120 * (L + 1) + 120) :=
            Nat.le_mul_of_pos_left _ (by omega)
          omega
        | some w' =>
          have hsome0 : odoStepGo B 0 w = some w' := hstep
          rw [hsome0] at hsc; obtain ⟨hw', v', hsc'⟩ := hsc
          have hsc' := hsc'.mono (by omega : 2 * w.length + 0 + 3 ≤ 2 * (B + 1) + 2)
          have hi' : shortlexIdx w + 1 = shortlexIdx w' := odoStepGo_bits B 0 w w' (by simpa [odoStep] using hstep)
          have hrec := ih w' v' hw' (by omega)
          have hex_eq :
              (∃ u : List Bool, u.length ≤ B ∧ shortlexIdx w' ≤ shortlexIdx u ∧
                (decodeV2 m).acceptsIn (List.replicate lo true) u t = true) ↔
              (∃ u : List Bool, u.length ≤ B ∧ shortlexIdx w ≤ shortlexIdx u ∧
                (decodeV2 m).acceptsIn (List.replicate lo true) u t = true) := by
            constructor
            · rintro ⟨u, hu, hle, ha⟩; exact ⟨u, hu, by omega, ha⟩
            · rintro ⟨u, hu, hle, ha⟩
              by_cases heq : shortlexIdx u = shortlexIdx w
              · have hiter0 := odoStep_iter_covers B w hw u hu (by omega)
                have hiter1 := odoStep_iter_covers B u hu w hw (by omega)
                rw [heq, Nat.sub_self] at hiter0
                simp only [Function.iterate_zero, id_eq, Option.some.injEq] at hiter0
                rw [hiter0, ← hacc_eq, hb_val] at ha; cases ha
              · exact ⟨u, hu, by omega, ha⟩
          simp only [decide_eq_decide.mpr hex_eq] at hrec
          refine ((((hprefix.trans hclr_all).trans hrwg).trans hsc').trans hrec).mono ?_
          have hpl' : (S' .sProg).length + (S' .sProgTmp).length = p.length := by
            have := congrArg List.length hpi'; simp at this; omega
          have h1 : (11 * p.length + 14) * (t + 1) ≤ 25 * (L + 1) ^ 2 := by
            have ha : 11 * p.length + 14 ≤ 25 * (L + 1) := by omega
            have hb : t + 1 ≤ L + 1 := by omega
            calc (11 * p.length + 14) * (t + 1)
                ≤ (25 * (L + 1)) * (L + 1) := Nat.mul_le_mul ha hb
              _ = 25 * (L + 1) ^ 2 := by ring
          simp only [List.length_replicate] at hs0' hs1'
          dsimp only [iterCost]
          rw [show (d + 1 + 1) * (25 * (L + 1) ^ 2 + 120 * (L + 1) + 120) =
              (d + 1) * (25 * (L + 1) ^ 2 + 120 * (L + 1) + 120) +
              (25 * (L + 1) ^ 2 + 120 * (L + 1) + 120) from Nat.succ_mul (d + 1) _]
          omega
  have hinit_all := (((hc1.trans hc2).trans hc3).trans hdT).trans hrT
  have hstart := hloop (2 ^ (B + 1) - 1) [] { v with tick := none } (Nat.zero_le _) (le_refl _)
  have hex_full :
      (∃ u : List Bool, u.length ≤ B ∧ shortlexIdx [] ≤ shortlexIdx u ∧
        (decodeV2 m).acceptsIn (List.replicate lo true) u t = true) ↔
      existsWitnessLe (decodeV2 m) (List.replicate lo true) B t = true := by
    rw [existsWitnessLe_eq_true_iff]
    constructor
    · rintro ⟨u, hu, _, ha⟩; exact ⟨u, hu, ha⟩
    · rintro ⟨u, hu, ha⟩; exact ⟨u, hu, by simp [shortlexIdx, bitsToNat], ha⟩
  have hstart_eq : decide (∃ u : List Bool, u.length ≤ B ∧ shortlexIdx [] ≤ shortlexIdx u ∧
      (decodeV2 m).acceptsIn (List.replicate lo true) u t = true) =
      existsWitnessLe (decodeV2 m) (List.replicate lo true) B t := by
    cases h : existsWitnessLe (decodeV2 m) (List.replicate lo true) B t
    · simp only [decide_eq_false_iff_not]; exact fun hex => by rw [hex_full.mp hex] at h; cases h
    · simp only [decide_eq_true_eq]; exact hex_full.mpr h
  rw [hstart_eq] at hstart
  have hstart' : RunsTo (zakDiagFinTM2 k) (dCfg (some .epBuildS0) { v with tick := none } sBase)
      (haltList (zakDiagFinTM2 k) [!(existsWitnessLe (decodeV2 m) (List.replicate lo true) (t + 1) t)])
      ((2 ^ (B + 1) - 1 + 1) * iterCost + wIn.length + 12 * n + 80) := by
    simpa [sBase, B] using hstart
  refine (hinit_all.trans hstart').mono ?_
  have hp1 : 1 ≤ 2 ^ (B + 1) := Nat.one_le_two_pow
  have hiter_bd : iterCost ≤ 2500 * n := by
    dsimp [iterCost]; nlinarith
  have hmul_bd : (2 ^ (B + 1) - 1 + 1) * iterCost ≤ 2500 * n ^ 2 := by
    calc (2 ^ (B + 1) - 1 + 1) * iterCost ≤ n * (2500 * n) := Nat.mul_le_mul (by omega) hiter_bd
      _ = 2500 * n ^ 2 := by ring
  have hn_sq : n ≤ n ^ 2 := by nlinarith
  have hL_le : L ≤ n := log2_le_self n
  have ht_le : t ≤ n := by omega
  have hb_le : b ≤ n := by omega
  have ha2_n : a2 ≤ n + 1 := by omega
  have ha3_n : a3 ≤ n + 1 := by omega
  nlinarith

set_option maxHeartbeats 600000 in
/-- **Upper Bound (`[PROVED]`):** For every `k ≥ 1`, `zakDiagLangBigO k` is decided in
`O(n ^ (k + 1))` steps by the concrete fixed-arity Mathlib `Turing.FinTM2` machine `zakDiagFinTM2 k`! -/
theorem zakDiagLangBigO_in_NTIME_FinTM2BigO {k : ℕ} (hk : 1 ≤ k) :
    zakDiagLangBigO k ∈ InNTIME_FinTM2BigO (fun n => n ^ (k + 1)) := by
  let C := 2 ^ (k + 7) * (k + 5) + 200000 * (k + 1)
  let B0 := 600
  suffices hmain : ∀ x : List Bool, zakDiagLangBigO k x = true ↔
      ∃ w : List Bool, w.length ≤ C * x.length ^ (k + 1) + B0 ∧
        Nonempty (TM2OutputsInTime (zakDiagFinTM2 k) (encodePairInput x w) (some [true])
          (C * x.length ^ (k + 1) + B0)) by
    let e₀ : Option Bool ≃ (zakDiagFinTM2 k).Γ (zakDiagFinTM2 k).k₀ := Equiv.refl (Option Bool)
    let e₁ : Bool ≃ (zakDiagFinTM2 k).Γ (zakDiagFinTM2 k).k₁ := Equiv.refl Bool
    have hm : ∀ l : List (Option Bool), l.map e₀ = l := fun l => List.map_id l
    have he1 : e₁ true = true := rfl
    refine ⟨zakDiagFinTM2 k, e₀, e₁, C, B0, fun x => (hmain x).trans ?_⟩
    constructor
    · rintro ⟨w, hw, ⟨ho⟩⟩; exact ⟨w, hw, ⟨by rw [hm, he1]; exact ho⟩⟩
    · rintro ⟨w, hw, ⟨ho⟩⟩; exact ⟨w, hw, ⟨by rw [hm, he1] at ho; exact ho⟩⟩
  intro x
  let n := x.length
  let T := C * n ^ (k + 1) + B0
  by_cases hgood : x = List.replicate n true ∧ 2 ≤ n
  · rcases hgood with ⟨hrep, hn⟩
    let i := (zakBigOPartition k).blockOf n - 1
    let m := (decodeTripleBits i).1
    let c := (decodeTripleBits i).2.1
    let b := (decodeTripleBits i).2.2
    let lo := zakLoBigO k i
    let L := Nat.log 2 n
    have ht_pos : 1 ≤ (zakBigOPartition k).blockOf n := by
      by_contra h0
      have hz : (zakBigOPartition k).blockOf n = 0 := by omega
      have hhi := (zakBigOPartition k).le_hi_blockOf n
      rw [hz] at hhi; dsimp [zakBigOPartition] at hhi; omega
    have hlo_le : lo ≤ n := by
      have := (zakBigOPartition k).lo_blockOf_le n
      rw [show (zakBigOPartition k).blockOf n = i + 1 by omega] at this
      exact this
    have hhi_ge : n ≤ zakHiBigO k i := by
      have := (zakBigOPartition k).le_hi_blockOf n
      rw [show (zakBigOPartition k).blockOf n = i + 1 by omega] at this
      exact this
    have hi_le : i ≤ L := zakBigO_index_le_log2 k i n hlo_le
    have hL_le : L ≤ n := log2_le_self n
    have hL_lt : L < n := Nat.log_lt_self 2 (by omega)
    have hL3_le : L ^ 3 ≤ 1156 * n := log2_pow3_le n
    have htb := decodeTripleBits_bounds i
    have hm_log : m ≤ L := htb.1.trans hi_le
    have hc_log : c ≤ L := htb.2.1.trans hi_le
    have hb_log : b ≤ L := htb.2.2.trans hi_le
    have hpow_n1 : 1 ≤ n ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    have hn_le_p : n ≤ n ^ (k + 1) := Nat.le_self_pow (by omega) n
    have hn2_le_p : n ^ 2 ≤ n ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hfb_bd : (L + 1) * (k + 1) * (4 * (L + 1) ^ 2 + 50 * (L + 1) + 120) + 16 * n ≤
        199000 * (k + 1) * n ^ (k + 1) + 200 := by
      have h1 : (L + 1) ^ 3 ≤ 8 * L ^ 3 + 8 := by
        by_cases h0 : L = 0
        · simp [h0]
        · have : L + 1 ≤ 2 * L := by omega
          have := Nat.pow_le_pow_left this 3
          have : (2 * L) ^ 3 = 8 * L ^ 3 := by ring
          omega
      have h2 : (L + 1) ^ 2 ≤ 16 * n + 1 := by
        have hL2 := log2_sq_le_four_mul n
        by_cases h0 : L = 0
        · simp [h0]
        · have : L + 1 ≤ 2 * L := by omega
          nlinarith
      nlinarith
    by_cases hlt : n < zakHiBigO k i
    · have hne : n ≠ zakHiBigO k i := ne_of_lt hlt
      let t := c * (n + 1) ^ k + b
      have ht_bd : t + 1 ≤ T := by
        have h1 : c * (n + 1) ^ k ≤ n * (2 ^ k * n ^ k) :=
          Nat.mul_le_mul (hc_log.trans hL_le) (succ_pow_le n k (by omega))
        have h2 : 2 ^ k * n ^ (k + 1) ≤ 2 ^ (k + 7) * (k + 5) * n ^ (k + 1) := by
          exact Nat.mul_le_mul_right _ (le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.le_mul_of_pos_right _ (by omega)))
        have h1' : c * (n + 1) ^ k ≤ 2 ^ k * n ^ (k + 1) := by
          calc c * (n + 1) ^ k ≤ n * (2 ^ k * n ^ k) := h1
            _ = 2 ^ k * n ^ (k + 1) := by rw [Nat.pow_succ]; ring
        have hb_le : b ≤ n := hb_log.trans hL_le
        dsimp [T, C, B0, t]; nlinarith
      have hlang : zakDiagLangBigO k x =
          existsWitnessLe (decodeV2 m) (List.replicate (n + 1) true) (t + 1) t := by
        unfold zakDiagLangBigO
        rw [if_pos ⟨hrep, hn⟩]
        dsimp only
        rw [show x.length = n from rfl, show (zakBigOPartition k).blockOf n - 1 = i from rfl,
            if_pos hlt]
      rw [hlang, existsWitnessLe_eq_true_iff]
      constructor
      · rintro ⟨w, hwlen, hacc⟩
        let w' := w.take (t + 1)
        have hw'_len : w'.length ≤ t + 1 := List.length_take_le _ _
        have hw'_acc : (decodeV2 m).acceptsIn (List.replicate (n + 1) true) (w'.take (t + 1)) t = true := by
          rw [List.take_take, Nat.min_self, (decodeV2 m).acceptsIn_take_witness]; exact hacc
        obtain ⟨v1, hv1p, hp1⟩ := phase1_runsTo k n hn w'
        rw [← hrep] at hp1
        obtain ⟨v2, hp2⟩ := findBlock_runsTo k n hk hn v1 w' hv1p
        have hp2' : RunsTo (zakDiagFinTM2 k)
            (dCfg (some .fbAdd1I) v1 { sIn := w'.map some, rN := n, rLog := L, rLo := 2 })
            (dCfg (some (.decMod21 false ⟨0, by decide⟩)) v2
              { sIn := w'.map some, rN := n, rLog := L, rI := i, rLo := lo,
                rM := m, rC := c, rB := b,
                rT := min (c * lo ^ k) (L + 1),
                rA2 := min (c * lo ^ k + b + lo + i + 2) (L + 1),
                rA3 := min lo (L + 1), rA4 := 0 })
            ((L + 1) * (k + 1) * (4 * (L + 1) ^ 2 + 50 * (L + 1) + 120) + 21 * n) := by
          have hdec_eq : decide (n = zakHiBigO k i) = false := decide_eq_false hne
          change RunsTo (zakDiagFinTM2 k) _ (dCfg (some (.decMod21 (decide (n = zakHiBigO k i)) ⟨0, by decide⟩)) v2
            { sIn := w'.map some, rN := n, rLog := L, rI := i, rLo := lo,
              rM := m, rC := c, rB := b,
              rT := min (c * lo ^ k) (L + 1),
              rA2 := min (c * lo ^ k + b + lo + i + 2) (L + 1),
              rA3 := min lo (L + 1), rA4 := 0 }) _ at hp2
          rw [hdec_eq] at hp2; exact hp2
        obtain ⟨v3, hp3⟩ := decMod21_runsTo k false m v2
          { sIn := w'.map some, rN := n, rLog := L, rI := i, rLo := lo,
            rM := m, rC := c, rB := b,
            rT := min (c * lo ^ k) (L + 1),
            rA2 := min (c * lo ^ k + b + lo + i + 2) (L + 1),
            rA3 := min lo (L + 1), rA4 := 0 } rfl rfl rfl rfl
        have hint := interior_runsTo k n m c b i lo
          (min (c * lo ^ k + b + lo + i + 2) (L + 1)) (min lo (L + 1)) 0
          hk hn (hc_log.trans hL_le) (hb_log.trans hL_le) hm_log
          (le_trans (Nat.min_le_right _ _) (by omega))
          (le_trans (Nat.min_le_right _ _) (by omega))
          (Nat.zero_le n) (hi_le.trans hL_le) hlo_le hc_log hb_log v3 w'
        change RunsTo (zakDiagFinTM2 k) _ (haltList (zakDiagFinTM2 k)
          [(decodeV2 m).acceptsIn (List.replicate (n + 1) true) (w'.take (t + 1)) t]) _ at hint
        rw [hw'_acc] at hint
        have hall := (((hp1.trans hp2').trans hp3).trans hint).mono (by
          have h1 : w'.length ≤ t + 1 := hw'_len
          have hc_bd : c * (n + 1) ^ k ≤ 2 ^ k * n ^ (k + 1) := by
            calc c * (n + 1) ^ k ≤ n * (2 ^ k * n ^ k) :=
                  Nat.mul_le_mul (hc_log.trans hL_le) (succ_pow_le n k (by omega))
              _ = 2 ^ k * n ^ (k + 1) := by rw [Nat.pow_succ]; ring
          have hb1_bd : b + 1 ≤ 2 ^ k * n ^ (k + 1) := by
            have h1k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
            have hb1n : b + 1 ≤ n := by omega
            calc b + 1 ≤ n := hb1n
              _ ≤ n ^ (k + 1) := hn_le_p
              _ = 1 * n ^ (k + 1) := by ring
              _ ≤ 2 ^ k * n ^ (k + 1) := Nat.mul_le_mul_right _ h1k
          have h2 : t + 1 ≤ 2 ^ (k + 1) * n ^ (k + 1) := by
            calc t + 1 = c * (n + 1) ^ k + (b + 1) := by dsimp [t]; omega
              _ ≤ 2 ^ k * n ^ (k + 1) + 2 ^ k * n ^ (k + 1) := Nat.add_le_add hc_bd hb1_bd
              _ = 2 ^ (k + 1) * n ^ (k + 1) := by rw [Nat.pow_succ]; ring
          have h3 : 2 ^ (k + 6) = 64 * 2 ^ k := by rw [Nat.pow_add]; ring
          have h4 : 2 ^ (k + 7) = 128 * 2 ^ k := by rw [Nat.pow_add]; ring
          have h5 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
          have h6 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          have hcoeff_pow : 2 ^ (k + 6) * (k + 4) + 2 ^ (k + 1) ≤ 2 ^ (k + 7) * (k + 5) := by
            rw [h3, h4, h5]; nlinarith
          have hcoeff_k : 199000 * (k + 1) + 529 ≤ 200000 * (k + 1) := by omega
          calc _ ≤ (18 * n + 100) + (199000 * (k + 1) * n ^ (k + 1) + 5 * n + 200) + (6 * n + 10) +
                  ((2 ^ (k + 6) * (k + 4) + 500) * n ^ (k + 1) + (2 ^ (k + 1) * n ^ (k + 1)) + 200) := by
                  have hfb_le : (L + 1) * (k + 1) * (4 * (L + 1) ^ 2 + 50 * (L + 1) + 120) + 21 * n ≤
                      199000 * (k + 1) * n ^ (k + 1) + 5 * n + 200 := by omega
                  omega
            _ ≤ ((2 ^ (k + 6) * (k + 4) + 2 ^ (k + 1)) + (199000 * (k + 1) + 529)) * n ^ (k + 1) + 600 := by
                  have hn29 : 18 * n + 5 * n + 6 * n ≤ 29 * n ^ (k + 1) := by omega
                  have hpow_sum : (2 ^ (k + 6) * (k + 4) + 500) * n ^ (k + 1) + 2 ^ (k + 1) * n ^ (k + 1) + 199000 * (k + 1) * n ^ (k + 1) + 29 * n ^ (k + 1) = ((2 ^ (k + 6) * (k + 4) + 2 ^ (k + 1)) + (199000 * (k + 1) + 529)) * n ^ (k + 1) := by ring
                  omega
            _ ≤ (2 ^ (k + 7) * (k + 5) + 200000 * (k + 1)) * n ^ (k + 1) + 600 := by
                  have := Nat.mul_le_mul_right (n ^ (k + 1)) (Nat.add_le_add hcoeff_pow hcoeff_k)
                  omega)
        exact ⟨w', le_trans hw'_len ht_bd, ⟨hall.toTM2OutputsInTime⟩⟩
      · rintro ⟨w, _, ⟨hout⟩⟩
        obtain ⟨v1, hv1p, hp1⟩ := phase1_runsTo k n hn w
        rw [← hrep] at hp1
        obtain ⟨v2, hp2⟩ := findBlock_runsTo k n hk hn v1 w hv1p
        have hp2' : RunsTo (zakDiagFinTM2 k)
            (dCfg (some .fbAdd1I) v1 { sIn := w.map some, rN := n, rLog := L, rLo := 2 })
            (dCfg (some (.decMod21 false ⟨0, by decide⟩)) v2
              { sIn := w.map some, rN := n, rLog := L, rI := i, rLo := lo,
                rM := m, rC := c, rB := b,
                rT := min (c * lo ^ k) (L + 1),
                rA2 := min (c * lo ^ k + b + lo + i + 2) (L + 1),
                rA3 := min lo (L + 1), rA4 := 0 })
            ((L + 1) * (k + 1) * (4 * (L + 1) ^ 2 + 50 * (L + 1) + 120) + 21 * n) := by
          have hdec_eq : decide (n = zakHiBigO k i) = false := decide_eq_false hne
          change RunsTo (zakDiagFinTM2 k) _ (dCfg (some (.decMod21 (decide (n = zakHiBigO k i)) ⟨0, by decide⟩)) v2
            { sIn := w.map some, rN := n, rLog := L, rI := i, rLo := lo,
              rM := m, rC := c, rB := b,
              rT := min (c * lo ^ k) (L + 1),
              rA2 := min (c * lo ^ k + b + lo + i + 2) (L + 1),
              rA3 := min lo (L + 1), rA4 := 0 }) _ at hp2
          rw [hdec_eq] at hp2; exact hp2
        obtain ⟨v3, hp3⟩ := decMod21_runsTo k false m v2
          { sIn := w.map some, rN := n, rLog := L, rI := i, rLo := lo,
            rM := m, rC := c, rB := b,
            rT := min (c * lo ^ k) (L + 1),
            rA2 := min (c * lo ^ k + b + lo + i + 2) (L + 1),
            rA3 := min lo (L + 1), rA4 := 0 } rfl rfl rfl rfl
        have hint := interior_runsTo k n m c b i lo
          (min (c * lo ^ k + b + lo + i + 2) (L + 1)) (min lo (L + 1)) 0
          hk hn (hc_log.trans hL_le) (hb_log.trans hL_le) hm_log
          (le_trans (Nat.min_le_right _ _) (by omega))
          (le_trans (Nat.min_le_right _ _) (by omega))
          (Nat.zero_le n) (hi_le.trans hL_le) hlo_le hc_log hb_log v3 w
        cases ha : (decodeV2 m).acceptsIn (List.replicate (n + 1) true) (w.take (t + 1)) t with
        | true => exact ⟨w.take (t + 1), List.length_take_le _ _, ha⟩
        | false =>
          change RunsTo (zakDiagFinTM2 k) _ (haltList (zakDiagFinTM2 k)
            [(decodeV2 m).acceptsIn (List.replicate (n + 1) true) (w.take (t + 1)) t]) _ at hint
          rw [ha] at hint
          exact False.elim (halt_unique_false (by decide : false ≠ true)
            (((hp1.trans hp2').trans hp3).trans hint) hout)
    · have hep : n = zakHiBigO k i := le_antisymm hhi_ge (le_of_not_gt hlt)
      have hhi_eq : zakHiBigO k i = 2 ^ (c * lo ^ k + b + lo + i + 2) := by
        unfold zakHiBigO
        cases h : decodeTripleBits i with | mk m' cb => cases cb with | mk c' b' =>
        simp [c, b, lo, h]
      have hE_eq_L : c * lo ^ k + b + lo + i + 2 = L := by
        have hn2 : n = 2 ^ (c * lo ^ k + b + lo + i + 2) := by rwa [hhi_eq] at hep
        dsimp only [L]; rw [hn2]; exact (Nat.log_pow (by decide) _).symm
      have hlang : zakDiagLangBigO k x =
          !(existsWitnessLe (decodeV2 m) (List.replicate lo true) (c * lo ^ k + b + 1) (c * lo ^ k + b)) := by
        unfold zakDiagLangBigO
        rw [if_pos ⟨hrep, hn⟩]
        dsimp only
        rw [show x.length = n from rfl, show (zakBigOPartition k).blockOf n - 1 = i from rfl,
            if_neg hlt]
      have hrun_ep : ∀ w : List Bool,
          RunsTo (zakDiagFinTM2 k) (initList (zakDiagFinTM2 k) (encodePairInput x w))
            (haltList (zakDiagFinTM2 k) [zakDiagLangBigO k x])
            (199000 * (k + 1) * n ^ (k + 1) + 3029 * n ^ 2 + w.length + 720) := by
        intro w
        obtain ⟨v1, hv1p, hp1⟩ := phase1_runsTo k n hn w
        rw [← hrep] at hp1
        obtain ⟨v2, hp2⟩ := findBlock_runsTo k n hk hn v1 w hv1p
        have hp2' : RunsTo (zakDiagFinTM2 k)
            (dCfg (some .fbAdd1I) v1 { sIn := w.map some, rN := n, rLog := L, rLo := 2 })
            (dCfg (some (.decMod21 true ⟨0, by decide⟩)) v2
              { sIn := w.map some, rN := n, rLog := L, rI := i, rLo := lo,
                rM := m, rC := c, rB := b,
                rT := min (c * lo ^ k) (L + 1),
                rA2 := min (c * lo ^ k + b + lo + i + 2) (L + 1),
                rA3 := min lo (L + 1), rA4 := 0 })
            ((L + 1) * (k + 1) * (4 * (L + 1) ^ 2 + 50 * (L + 1) + 120) + 21 * n) := by
          have hdec_eq : decide (n = zakHiBigO k i) = true := decide_eq_true hep
          change RunsTo (zakDiagFinTM2 k) _ (dCfg (some (.decMod21 (decide (n = zakHiBigO k i)) ⟨0, by decide⟩)) v2
            { sIn := w.map some, rN := n, rLog := L, rI := i, rLo := lo,
              rM := m, rC := c, rB := b,
              rT := min (c * lo ^ k) (L + 1),
              rA2 := min (c * lo ^ k + b + lo + i + 2) (L + 1),
              rA3 := min lo (L + 1), rA4 := 0 }) _ at hp2
          rw [hdec_eq] at hp2; exact hp2
        obtain ⟨v3, hp3⟩ := decMod21_runsTo k true m v2
          { sIn := w.map some, rN := n, rLog := L, rI := i, rLo := lo,
            rM := m, rC := c, rB := b,
            rT := min (c * lo ^ k) (L + 1),
            rA2 := min (c * lo ^ k + b + lo + i + 2) (L + 1),
            rA3 := min lo (L + 1), rA4 := 0 } rfl rfl rfl rfl
        have hlo2 : 2 ≤ lo := zakBigO_lo_ge_two k i
        have hend := endpoint_runsTo k n m c b i lo
          (min (c * lo ^ k + b + lo + i + 2) (L + 1)) (min lo (L + 1))
          hk hn hlo2 hlo_le (hi_le.trans hL_le) (by omega) (by omega) hm_log
          (Nat.min_le_right _ _) (Nat.min_le_right _ _) (by rwa [← hhi_eq]) v3 w
        rw [hlang]
        exact (((hp1.trans hp2').trans hp3).trans hend).mono (by
          have h1 : 18 * n + 5 * n + 6 * n ≤ 29 * n ^ 2 := by nlinarith
          have h2 : (L + 1) * (k + 1) * (4 * (L + 1) ^ 2 + 50 * (L + 1) + 120) + 21 * n ≤
              199000 * (k + 1) * n ^ (k + 1) + 5 * n + 200 := by omega
          omega)
      constructor
      · intro hacc
        have hr := hrun_ep []
        rw [hacc] at hr
        have hmono_bd : 199000 * (k + 1) * n ^ (k + 1) + 3029 * n ^ 2 + ([] : List Bool).length + 720 ≤ T := by
          dsimp only [T, C, B0]
          have h2k : 256 ≤ 2 ^ (k + 7) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 8 ≤ k + 7)
          have hmul2 : 256 * 6 ≤ 2 ^ (k + 7) * (k + 5) := Nat.mul_le_mul h2k (by omega)
          have hcoeff : 3029 + 120 ≤ 2 ^ (k + 7) * (k + 5) + 1000 * (k + 1) := by omega
          have hsum_c : (199000 * (k + 1) + (3029 + 120)) ≤ (2 ^ (k + 7) * (k + 5) + 200000 * (k + 1)) := by omega
          have h120 : 120 ≤ 120 * n ^ (k + 1) := by
            simpa using Nat.mul_le_mul_left 120 hpow_n1
          have hsq_le : 3029 * n ^ 2 ≤ 3029 * n ^ (k + 1) := Nat.mul_le_mul_left 3029 hn2_le_p
          have hmul_p : (199000 * (k + 1) + (3029 + 120)) * n ^ (k + 1) ≤
              (2 ^ (k + 7) * (k + 5) + 200000 * (k + 1)) * n ^ (k + 1) :=
            Nat.mul_le_mul_right _ hsum_c
          have hdist : 199000 * (k + 1) * n ^ (k + 1) + 3029 * n ^ (k + 1) + 120 * n ^ (k + 1) =
              (199000 * (k + 1) + (3029 + 120)) * n ^ (k + 1) := by ring
          calc 199000 * (k + 1) * n ^ (k + 1) + 3029 * n ^ 2 + ([] : List Bool).length + 720
              = 199000 * (k + 1) * n ^ (k + 1) + 3029 * n ^ 2 + 120 + 600 := by
                simp only [List.length_nil, Nat.add_zero]
            _ ≤ 199000 * (k + 1) * n ^ (k + 1) + 3029 * n ^ (k + 1) + 120 * n ^ (k + 1) + 600 :=
              Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left hsq_le _) h120) 600
            _ = (199000 * (k + 1) + (3029 + 120)) * n ^ (k + 1) + 600 := by rw [hdist]
            _ ≤ (2 ^ (k + 7) * (k + 5) + 200000 * (k + 1)) * n ^ (k + 1) + 600 := Nat.add_le_add_right hmul_p 600
        exact ⟨[], Nat.zero_le _, ⟨(hr.mono hmono_bd).toTM2OutputsInTime⟩⟩
      · rintro ⟨w, _, ⟨hout⟩⟩
        cases hv : zakDiagLangBigO k x with
        | true => rfl
        | false =>
          have hr := hrun_ep w; rw [hv] at hr
          exact False.elim (halt_unique_false (by decide : false ≠ true) hr hout)
  · have hlang : zakDiagLangBigO k x = false := by
      unfold zakDiagLangBigO; rw [if_neg hgood]
    rw [hlang]
    constructor
    · intro h; cases h
    · rintro ⟨w, _, ⟨hout⟩⟩
      exact False.elim (halt_unique_false (by decide : false ≠ true) (chkUnary_bad_rejects k x w hgood) hout)

end ZakDiagMachine

/-! ## Section 5: Strict Polynomial Nondeterministic Time Hierarchy & Non-Vacuity Witnesses (`[PROVED]`) -/

section StrictHierarchyAndWitnesses

/-- **Strict Polynomial Nondeterministic Time Separation (Big-`O` Form, `[PROVED]`):**
For every `k ≥ 1`, `InNTIME2BigO (n^k) ⊊ InNTIME_FinTM2BigO (n^{k+1})`, witnessed by the concrete
computable language `zakDiagLangBigO k` and the concrete 24-stack Mathlib `Turing.FinTM2`
diagonalizer `zakDiagFinTM2 k`.

*Epistemic note:* The inclusion compares `V2Stack`-based `InNTIME2BigO (n^k)` against
fixed-arity Mathlib `Turing.FinTM2`-based `InNTIME_FinTM2BigO (n^{k+1})`; lifting to the
same-model separation `InNTIME_FinTM2BigO (n^k) ⊊ InNTIME_FinTM2BigO (n^{k+1})` would additionally
require formalizing Hennie–Stearns simulation of arbitrary `Turing.FinTM2` machines on a fixed
universal 2-stack verifier. -/
theorem ntime_poly_strict_separation_bigO {k : ℕ} (hk : 1 ≤ k) :
    InNTIME2BigO (fun n => n ^ k) ⊂ InNTIME_FinTM2BigO (fun n => n ^ (k + 1)) := by
  refine ⟨fun L hL => InNTIME2BigO_subset_InNTIME_FinTM2BigO (fun n => Nat.le_self_pow (by omega) n) (InNTIME2BigO_poly_mono k hk hL), ?_⟩
  intro hsub
  have hmem := hsub (zakDiagLangBigO_in_NTIME_FinTM2BigO hk)
  exact zakDiagLangBigO_not_in_NTIME2BigO k hmem

/-- **Strict Polynomial Nondeterministic Time Hierarchy (`[PROVED]`):**
For every `k ≥ 1`, `InNTIME2 (n^k) ⊊ InNTIME_FinTM2BigO (n^{k+1})` (cross-model separation:
exact-budget `V2Stack` vs. big-`O` fixed-arity Mathlib `Turing.FinTM2`). -/
theorem ntime_poly_strict_hierarchy {k : ℕ} (hk : 1 ≤ k) :
    InNTIME2 (fun n => n ^ k) ⊂ InNTIME_FinTM2BigO (fun n => n ^ (k + 1)) := by
  refine ⟨fun L hL => (InNTIME2_subset_InNTIME2BigO _ hL) |>
      InNTIME2BigO_poly_mono k hk |> InNTIME2BigO_subset_InNTIME_FinTM2BigO (fun n => Nat.le_self_pow (by omega) n), ?_⟩
  intro hsub
  have hmem := hsub (zakDiagLangBigO_in_NTIME_FinTM2BigO hk)
  exact zakDiagLangBigO_not_in_NTIME2 k hmem

/-! ### Non-Vacuity Witnesses (`[PROVED]`) -/

/-- Concrete 1-state `V2Stack` verifier accepting iff its input `x` is nonempty (`x.head? = some _`). -/
def acceptIfNonempty : V2Stack where
  numStates := 1
  numStates_pos := by decide
  δ _ h0 _ := match h0 with | some _ => .accept | none => .reject

lemma acceptIfNonempty_acceptsIn (x w : List Bool) (t : ℕ) (ht : 1 ≤ t) :
    acceptIfNonempty.acceptsIn x w t = decide (x ≠ []) := by
  cases t with
  | zero => omega
  | succ t' =>
    cases x with
    | nil => rfl
    | cons b tl => rfl

lemma acceptIfNonempty_haltsIn (x w : List Bool) (t : ℕ) (ht : 1 ≤ t) :
    acceptIfNonempty.haltsIn x w t = true := by
  cases t with
  | zero => omega
  | succ t' =>
    cases x with
    | nil => rfl
    | cons b tl => rfl

/-- `fun x => decide (x ≠ [])` is unconditionally in `InNTIME2 (fun n => n ^ 1)`. -/
theorem acceptIfNonempty_in_NTIME2_one :
    (fun x : List Bool => decide (x ≠ [])) ∈ InNTIME2 (fun n => n ^ 1) := by
  refine ⟨acceptIfNonempty, fun x w => ?_, fun x => ?_⟩
  · cases x with
    | nil => simp [acceptIfNonempty, V2Stack.haltsIn, V2Stack.haltsFrom, V2Stack.initCfg]
    | cons b tl => exact acceptIfNonempty_haltsIn (b :: tl) w _ (by simp)
  · cases x with
    | nil => simp [acceptIfNonempty, V2Stack.acceptsIn, V2Stack.acceptsFrom, V2Stack.initCfg]
    | cons b tl =>
      exact ⟨fun _ => ⟨[], by simpa using acceptIfNonempty_acceptsIn (b :: tl) [] _ (by simp)⟩, fun _ => by simp⟩

/-- Concrete Mathlib `Turing.TM2OutputsInTime` witness for `acceptIfNonempty.toFinTM2` on `[true]`. -/
theorem acceptIfNonempty_toFinTM2_witness :
    Nonempty (TM2OutputsInTime acceptIfNonempty.toFinTM2 (encodePairInput [true] []) (some [true]) 12) := by
  have ha : acceptIfNonempty.acceptsIn [true] [] 1 = true := by
    simp [acceptIfNonempty_acceptsIn]
  have h := acceptIfNonempty.toFinTM2_outputs_true_of_acceptsIn [true] [] 1 ha
  obtain ⟨out⟩ := h
  exact ⟨⟨out.1, le_trans out.2 (by decide)⟩⟩

/-- Concrete universal simulator witness: `univFinTM2` simulates `encodeProg acceptIfNonempty` on `([true], [])`. -/
theorem univFinTM2_acceptIfNonempty_witness :
    ∃ c', RunsTo univFinTM2
      ⟨some .buildIdx, univInitVar,
       univStk [true] [] (encodeProg acceptIfNonempty) [] [] [] (List.replicate 1 ()) []⟩
      c' ((11 * (encodeProg acceptIfNonempty).length + 14) * 2 + 2) ∧
      c'.l = none ∧ c'.stk .sOut = [true] := by
  obtain ⟨c', hr, hl, ho⟩ := univFinTM2_sim_exact (encodeProg acceptIfNonempty) [true] [] 1
  have hacc : (progToV2 (encodeProg acceptIfNonempty)).acceptsIn [true] [] 1 = true := by
    rw [progToV2_encodeProg_acceptsIn, acceptIfNonempty_acceptsIn [true] [] 1 (le_refl 1)]; decide
  exact ⟨c', hr, hl, by rwa [hacc] at ho⟩

/-- Concrete finite 3-point block witness triggering `zak_interval_disagreement` from
`LeanComplexity.ZakDelayedDiagonalization`. -/
theorem zak_interval_disagreement_three_point_witness :
    ∃ n, 2 ≤ n ∧ n ≤ 4 ∧
      (fun m => match m with | 2 => true | 3 => false | 4 => true | _ => false) n ≠
      (fun m => match m with | 2 => false | 3 => true | 4 => false | _ => false) n := by
  exact zak_interval_disagreement (by decide : 2 ≤ 4)
    (fun m => match m with | 2 => true | 3 => false | 4 => true | _ => false)
    (fun m => match m with | 2 => false | 3 => true | 4 => false | _ => false)
    (fun n hlo hlt => by
      have : n = 2 ∨ n = 3 := by omega
      rcases this with rfl | rfl <;> rfl)
    (by decide)

end StrictHierarchyAndWitnesses

end ComplexityTheory.NondeterministicTimeHierarchy
