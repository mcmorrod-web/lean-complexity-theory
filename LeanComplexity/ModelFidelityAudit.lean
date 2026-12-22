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
public import LeanComplexity.TM2Subroutine
public import LeanComplexity.Circuit
public import LeanComplexity.CircuitLowerBound
public import LeanComplexity.TimeSpaceHierarchy
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Countable
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.FinCases

/-!
# Definition-Fidelity & Non-Collapse Audit Suite (`[PROVED]`, `[AUDIT]`)

Inspired by the machine-checked cost-model collapse theorem of `Mr-Nobody-Anonymous/PvsNP` and
specification-fidelity audits such as the Palomar Registry, this module audits the formalization
fidelity and non-degeneracy of the complexity-class definitions in `LeanComplexity`.

## Epistemic Scope

* Every theorem in this file is marked **`[PROVED]`** (and where applicable **`[AUDIT]`**).
* These theorems audit the **fidelity and non-degeneracy of complexity-class definitions** —
  proving that ungrounded or over-permissive definitions collapse vacuously to `Set.univ` while
  our machine-grounded definitions (`ComplexityTheory.P`, `ComplexityTheory.NP`, the concrete
  `DetTM` hierarchy, and `ComplexityTheory.InPPoly`) do not collapse.
* **No claim on `P vs NP`**: nothing in this module proves or claims `P = NP` or `P ≠ NP`.

## Main Results

1. **Ungrounded Cost-Model Collapse (`[PROVED]`, `[AUDIT]`):**
   - `UngroundedCostModel.InP` and `UngroundedCostModel.InNP` formalize the classic cost-model
     pitfall where a language `L` is paired with an arbitrary function `f` and an uncoupled cost
     bound `cost x ≤ p.eval |x|` without a Turing-machine or computability link.
   - `everything_in_ungrounded_P`, `everything_in_ungrounded_NP`, `ungrounded_P_eq_NP`:
     both classes collapse to `Set.univ`, making `P ≠ NP` provably false inside any ungrounded
     cost model.
   - `unbounded_advice_collapses_all`: allowing truth-table-sized (`2^n`-bit) non-uniform advice
     likewise collapses all decision problems into a single fixed lookup evaluator, contrasted
     with `ComplexityTheory.InPPoly ⊂ Set.univ` via `CircuitLowerBound`.

2. **Countability & Non-Collapse of Machine-Grounded `P` and `NP` (`[PROVED]`):**
   - By canonicalizing any Mathlib `Turing.FinTM2` (restricting each stack alphabet to its
     finitely many reachable symbols and reindexing stacks, labels, states, and alphabets onto
     `Fin n`), we prove `countable_TM2Computable`, `countable_isPolyTime`, `countable_P`,
     `countable_NP`, and `countable_coNP`.
   - By Cantor diagonalization (`not_countable_DecisionProblem`), `Set.univ : Set DecisionProblem`
     is uncountable, yielding the master fidelity separations:
     `P_strict_subset_univ`, `NP_strict_subset_univ`, `ungrounded_strictly_wider_than_P`, and
     `ungrounded_strictly_wider_than_NP`.

3. **Cross-Model Consistency & Concrete Non-Vacuity Witnesses (`[PROVED]`):**
   - `detTM_P_strict_subset_EXP` and `detTM_hierarchy_noncollapse` certify that the concrete
     `DetTM` time/space hierarchy (`L ⊊ PSPACE ⊊ EXPSPACE` and `P ⊊ EXP`) is non-degenerate.
   - `circuit_PPoly_strict_subset_univ` certifies non-collapse of `P/poly`.
   - `P_nonempty_and_nontrivial` constructs explicit polynomial-time `FinTM2` deciders for
     `emptyLang`, `allLang`, and the non-constant `nonEmptyLang`, witnessing
     `∅ ⊊ {const} ⊊ P ⊆ NP ⊊ Set.univ`.

4. **Lean Pitfall Audit Lemmas (`[PROVED]`, `[AUDIT]`):**
   - Concrete witnesses for `ℕ`-subtraction underflow (`nat_sub_underflow_trap`) and division by
     zero (`div_zero_trap`), illustrating vacuous bounds and the guarded non-vacuity pattern.
-/

@[expose] public section

open Computability StateTransition Turing

namespace ComplexityTheory.ModelFidelityAudit

/-!
## Section 1: The Ungrounded Cost-Model Collapse Theorem (`[PROVED]`, `[AUDIT]`)

In an ungrounded cost model, a complexity class pairs a language `L` with an arbitrary mathematical
function `f` and an uncoupled cost function `cost : List Bool → ℕ` bounded by a polynomial, with
no machine semantics linking `f` and `cost`. Taking `f := L` and `cost := fun _ => 0` collapses
every decision problem into both `InP` and `InNP`.
-/

namespace UngroundedCostModel

/-- `[AUDIT]` Ungrounded definition of `P`: requires an arbitrary function `f` agreeing with `L`
and an uncoupled cost function `cost` bounded by a polynomial, with no machine model connecting
`f` and `cost`. -/
def InP (L : DecisionProblem) : Prop :=
  ∃ (p : Polynomial ℕ) (f : List Bool → Bool) (cost : List Bool → ℕ),
    ∀ x : List Bool, f x = L x ∧ cost x ≤ p.eval x.length

/-- `[AUDIT]` Matching ungrounded definition of `NP`: requires an arbitrary verifier relation `V`
and an uncoupled verifier cost bounded by a polynomial, with no machine model connecting `V` and
`cost`. -/
def InNP (L : DecisionProblem) : Prop :=
  ∃ (p q : Polynomial ℕ) (V : List Bool × List Bool → Bool) (cost : List Bool × List Bool → ℕ),
    (∀ x w : List Bool, cost (x, w) ≤ q.eval (x.length + w.length)) ∧
    ∀ x : List Bool, L x ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ V (x, w)

end UngroundedCostModel

/-- `[PROVED]` `[AUDIT]` **Ungrounded Cost-Model Collapse (for `P`)**: every decision problem
lies in `UngroundedCostModel.InP`, witnessed by `f := L`, `cost := fun _ => 0`, `p := 0`. -/
theorem everything_in_ungrounded_P :
    ∀ L : DecisionProblem, UngroundedCostModel.InP L := by
  intro L
  exact ⟨0, L, fun _ => 0, fun x => ⟨rfl, Nat.zero_le _⟩⟩

/-- `[PROVED]` `[AUDIT]` **Ungrounded Cost-Model Collapse (for `NP`)**: every decision problem
lies in `UngroundedCostModel.InNP`, witnessed by `V := fun p => L p.1` and `cost := fun _ => 0`. -/
theorem everything_in_ungrounded_NP :
    ∀ L : DecisionProblem, UngroundedCostModel.InNP L := by
  intro L
  refine ⟨0, 0, fun p => L p.1, fun _ => 0, fun _ _ => Nat.zero_le _, fun x => ?_⟩
  constructor
  · intro hx
    exact ⟨[], by simp, hx⟩
  · rintro ⟨_, _, hw⟩
    exact hw

/-- `[PROVED]` `[AUDIT]` The ungrounded class `InP` equals `Set.univ`. -/
theorem ungrounded_P_eq_univ :
    { L : DecisionProblem | UngroundedCostModel.InP L } = Set.univ := by
  ext L
  simp [everything_in_ungrounded_P L]

/-- `[PROVED]` `[AUDIT]` The ungrounded class `InNP` equals `Set.univ`. -/
theorem ungrounded_NP_eq_univ :
    { L : DecisionProblem | UngroundedCostModel.InNP L } = Set.univ := by
  ext L
  simp [everything_in_ungrounded_NP L]

/-- `[PROVED]` `[AUDIT]` **Ungrounded `P = NP` Collapse**: inside any ungrounded cost model,
`InP` and `InNP` are vacuously equal (both equal `Set.univ`). This audits the definition itself
and makes no claim about machine-grounded `ComplexityTheory.P` vs `ComplexityTheory.NP`. -/
theorem ungrounded_P_eq_NP :
    { L : DecisionProblem | UngroundedCostModel.InP L } =
      { L : DecisionProblem | UngroundedCostModel.InNP L } := by
  rw [ungrounded_P_eq_univ, ungrounded_NP_eq_univ]

/-- `[PROVED]` `[AUDIT]` Consequently, `P ≠ NP` is provably false in the ungrounded cost model. -/
theorem ungrounded_P_ne_NP_false :
    ¬ ({ L : DecisionProblem | UngroundedCostModel.InP L } ≠
      { L : DecisionProblem | UngroundedCostModel.InNP L }) :=
  not_not.mpr ungrounded_P_eq_NP

/-!
## Section 2: Oracle-Free Non-Uniform Advice Collapse vs `P/poly` (`[PROVED]`, `[AUDIT]`)

Allowing either length-independent arbitrary advice or exponential (`2^n`-bit truth-table) advice
per input length collapses all decision problems into a single fixed evaluator. By contrast,
polynomially bounded non-uniform circuits (`ComplexityTheory.InPPoly`) do not collapse to
`Set.univ`, as certified by Shannon's counting lower bound in `CircuitLowerBound.lean`.
-/

/-- Little-endian binary decoding of a bitstring into `ℕ`. -/
def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: xs => (if b then 1 else 0) + 2 * bitsToNat xs

/-- Little-endian binary encoding of `k : ℕ` into an `n`-bit string. -/
def natToBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, k => (k % 2 == 1) :: natToBits n (k / 2)

/-- `[PROVED]` Every bitstring `x` decodes to a natural number strictly below `2 ^ x.length`. -/
lemma bitsToNat_lt : ∀ x : List Bool, bitsToNat x < 2 ^ x.length
  | [] => by decide
  | b :: xs => by
      have ih := bitsToNat_lt xs
      simp only [bitsToNat, List.length_cons, pow_succ]
      cases b <;> simp <;> omega

/-- `[PROVED]` `natToBits` is a left inverse of `bitsToNat` at length `x.length`. -/
lemma natToBits_bitsToNat : ∀ x : List Bool, natToBits x.length (bitsToNat x) = x
  | [] => rfl
  | b :: xs => by
      have ih := natToBits_bitsToNat xs
      cases b with
      | false =>
          simp [bitsToNat, natToBits, ih]
      | true =>
          have hmod : (1 + 2 * bitsToNat xs) % 2 = 1 := by omega
          have hdiv : (1 + 2 * bitsToNat xs) / 2 = bitsToNat xs := by omega
          simp [bitsToNat, natToBits, hmod, hdiv, ih]

/-- `[AUDIT]` Non-uniform class with truth-table-sized (`2^n`-bit) advice per input length,
evaluated by a single fixed table lookup. -/
def InUnboundedAdvice (L : DecisionProblem) : Prop :=
  ∃ adv : ℕ → List Bool,
    (∀ n : ℕ, (adv n).length = 2 ^ n) ∧
    ∀ x : List Bool, (adv x.length).getD (bitsToNat x) false = L x

/-- `[AUDIT]` Non-uniform class with arbitrary input-length-independent advice. -/
def InLengthIndependentAdvice (L : DecisionProblem) : Prop :=
  ∃ adv : List Bool → Bool, ∀ x : List Bool, adv x = L x

/-- `[PROVED]` `[AUDIT]` **Truth-Table Advice Collapse (random-access truth-table advice = ALL)**:
allowing `2^n`-bit advice per input length collapses every decision problem into a single fixed
lookup evaluator. -/
theorem unbounded_advice_collapses_all :
    { L : DecisionProblem | InUnboundedAdvice L } = Set.univ := by
  ext L
  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  refine ⟨fun n => List.ofFn (fun i : Fin (2 ^ n) => L (natToBits n i.val)),
    fun n => by simp, fun x => ?_⟩
  have hlt : bitsToNat x < 2 ^ x.length := bitsToNat_lt x
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, dite_true, Option.getD_some]
  rw [natToBits_bitsToNat]

/-- `[PROVED]` `[AUDIT]` Arbitrary length-independent advice collapses all decision problems. -/
theorem length_independent_advice_collapses_all :
    { L : DecisionProblem | InLengthIndependentAdvice L } = Set.univ := by
  ext L
  exact ⟨fun _ => trivial, fun _ => ⟨L, fun _ => rfl⟩⟩

/-- `[PROVED]` **Non-Collapse of `P/poly`**: by Shannon's counting lower bound
(`ComplexityTheory.InPPoly_ne_univ` from `CircuitLowerBound.lean`), `ComplexityTheory.InPPoly`
is a strict subset of all decision problems. -/
theorem circuit_PPoly_strict_subset_univ :
    ComplexityTheory.InPPoly ⊂ (Set.univ : Set DecisionProblem) := by
  refine ⟨Set.subset_univ _, fun h => ?_⟩
  exact ComplexityTheory.InPPoly_ne_univ (Set.Subset.antisymm (Set.subset_univ _) h)

/-- `[PROVED]` `[AUDIT]` Polynomial-size circuits (`InPPoly`) are strictly smaller than
truth-table-sized advice (`InUnboundedAdvice`). -/
theorem circuit_PPoly_strict_subset_unbounded_advice :
    ComplexityTheory.InPPoly ⊂ { L : DecisionProblem | InUnboundedAdvice L } := by
  rw [unbounded_advice_collapses_all]
  exact circuit_PPoly_strict_subset_univ

/-!
## Section 3: Countability & Non-Collapse of Machine-Grounded `P` and `NP` (`[PROVED]`)

Mathlib's `Turing.FinTM2` allows arbitrary `Type`-valued finite index types `K`, `Λ`, `σ` and
arbitrary alphabet families `Γ : K → Type` (with only `Γ k₀` assumed `Fintype`). We prove that
every `FinTM2` with `Bool`-equivalent input/output alphabets only ever places symbols from a
*finite* reachable subset onto each stack `k : K`, and therefore simulates identically on a
canonical finite-index machine `CanonTM2` in `Type 0`. Since `CanonTM2` is `Countable`, every
machine-grounded class (`TM2Computable`, `IsPolyTime`, `P`, `NP`, `coNP`) is `Set.Countable`,
while `Set.univ : Set DecisionProblem` is uncountable by Cantor diagonalization.
-/

section CountableTM2

/-- Syntax-tree depth of a `TM2.Stmt`. -/
def stmtDepth {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => stmtDepth q + 1
  | .peek _ _ q => stmtDepth q + 1
  | .pop _ _ q => stmtDepth q + 1
  | .load _ q => stmtDepth q + 1
  | .branch _ q₁ q₂ => max (stmtDepth q₁) (stmtDepth q₂) + 1
  | .goto _ => 0
  | .halt => 0

private lemma countable_stmt_le_depth {K : Type} {Γ : K → Type} {Λ σ : Type}
    [Finite K] [∀ k, Finite (Γ k)] [Finite Λ] [Finite σ] :
    ∀ d : ℕ, Countable { q : TM2.Stmt Γ Λ σ // stmtDepth q ≤ d }
  | 0 => by
      let enc : { q : TM2.Stmt Γ Λ σ // stmtDepth q ≤ 0 } → Option (σ → Λ) := fun ⟨q, hq⟩ =>
        match q, hq with
        | .goto f, _ => some f
        | .halt, _ => none
        | .push _ _ _, hq => by simp [stmtDepth] at hq
        | .peek _ _ _, hq => by simp [stmtDepth] at hq
        | .pop _ _ _, hq => by simp [stmtDepth] at hq
        | .load _ _, hq => by simp [stmtDepth] at hq
        | .branch _ _ _, hq => by simp [stmtDepth] at hq
      have henc : Function.Injective enc := by
        rintro ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ h
        cases q₁ <;> cases q₂ <;> simp [stmtDepth] at h₁ h₂
        · simp [enc] at h; subst h; rfl
        · simp [enc] at h
        · simp [enc] at h
        · rfl
      exact henc.countable
  | d + 1 => by
      have : Countable { q : TM2.Stmt Γ Λ σ // stmtDepth q ≤ d } :=
        countable_stmt_le_depth d
      let T :=
        Unit ⊕
        (σ → Λ) ⊕
        (Σ k : K, (σ → Γ k) × { q : TM2.Stmt Γ Λ σ // stmtDepth q ≤ d }) ⊕
        (Σ k : K, (σ → Option (Γ k) → σ) × { q : TM2.Stmt Γ Λ σ // stmtDepth q ≤ d }) ⊕
        (Σ k : K, (σ → Option (Γ k) → σ) × { q : TM2.Stmt Γ Λ σ // stmtDepth q ≤ d }) ⊕
        ((σ → σ) × { q : TM2.Stmt Γ Λ σ // stmtDepth q ≤ d }) ⊕
        ((σ → Bool) × { q : TM2.Stmt Γ Λ σ // stmtDepth q ≤ d } ×
          { q : TM2.Stmt Γ Λ σ // stmtDepth q ≤ d })
      let enc : { q : TM2.Stmt Γ Λ σ // stmtDepth q ≤ d + 1 } → T := fun ⟨q, hq⟩ =>
        match q, hq with
        | .halt, _ => .inl ()
        | .goto f, _ => .inr (.inl f)
        | .push k f q', hq =>
            .inr (.inr (.inl ⟨k, f, ⟨q', by simp only [stmtDepth] at hq; omega⟩⟩))
        | .peek k f q', hq =>
            .inr (.inr (.inr (.inl ⟨k, f, ⟨q', by simp only [stmtDepth] at hq; omega⟩⟩)))
        | .pop k f q', hq =>
            .inr (.inr (.inr (.inr (.inl ⟨k, f, ⟨q', by simp only [stmtDepth] at hq; omega⟩⟩))))
        | .load f q', hq =>
            .inr (.inr (.inr (.inr (.inr (.inl (f, ⟨q', by simp only [stmtDepth] at hq; omega⟩))))))
        | .branch f q₁ q₂, hq =>
            .inr (.inr (.inr (.inr (.inr (.inr
              (f, ⟨q₁, by simp only [stmtDepth] at hq; omega⟩,
                  ⟨q₂, by simp only [stmtDepth] at hq; omega⟩))))))
      have henc : Function.Injective enc := by
        rintro ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ h
        cases q₁ <;> cases q₂ <;> dsimp only [enc] at h <;> cases h <;> rfl
      exact henc.countable

/-- `[PROVED]` The type `TM2.Stmt Γ Λ σ` of multi-stack TM statements over finite stacks,
finite alphabets, finite labels, and finite states is `Countable`. -/
lemma countable_stmt {K : Type} {Γ : K → Type} {Λ σ : Type}
    [Finite K] [∀ k, Finite (Γ k)] [Finite Λ] [Finite σ] :
    Countable (TM2.Stmt Γ Λ σ) := by
  have : ∀ d : ℕ, Countable { q : TM2.Stmt Γ Λ σ // stmtDepth q ≤ d } :=
    countable_stmt_le_depth
  let emb : TM2.Stmt Γ Λ σ → Σ d : ℕ, { q : TM2.Stmt Γ Λ σ // stmtDepth q ≤ d } :=
    fun q => ⟨stmtDepth q, ⟨q, le_rfl⟩⟩
  have hemb : Function.Injective emb := by
    intro q₁ q₂ h
    have hval := congrArg (fun x => x.2.1) h
    exact hval
  exact hemb.countable

/-- Canonical finite-index representation of a `FinTM2` with `Bool` input/output interface,
living in `Type 0` with explicit `Fin` index types. -/
structure CanonTM2 where
  /-- Number of stacks. -/
  nK : ℕ
  /-- Input stack index. -/
  k₀ : Fin nK
  /-- Output stack index. -/
  k₁ : Fin nK
  /-- Finite alphabet size of each stack. -/
  nΓ : Fin nK → ℕ
  /-- Number of program labels. -/
  nΛ : ℕ
  /-- Entry label. -/
  main : Fin nΛ
  /-- Number of internal states. -/
  nσ : ℕ
  /-- Initial internal state. -/
  initialState : Fin nσ
  /-- Program table mapping each label to a `TM2.Stmt`. -/
  m : Fin nΛ → TM2.Stmt (fun k : Fin nK => Fin (nΓ k)) (Fin nΛ) (Fin nσ)
  /-- Input encoding map from `Bool` into the input stack alphabet. -/
  inInv : Bool → Fin (nΓ k₀)
  /-- Output decoding map from the output stack alphabet into `Bool`. -/
  outFwd : Fin (nΓ k₁) → Bool

/-- `[PROVED]` The type `CanonTM2` of canonical finite-index multi-stack Turing machines is
`Countable`. -/
lemma countable_canonTM2 : Countable CanonTM2 := by
  let S :=
    Σ (nK : ℕ) (k₀ : Fin nK) (k₁ : Fin nK) (nΓ : Fin nK → ℕ)
      (nΛ : ℕ) (_main : Fin nΛ) (nσ : ℕ) (_init : Fin nσ),
      (Fin nΛ → TM2.Stmt (fun k : Fin nK => Fin (nΓ k)) (Fin nΛ) (Fin nσ)) ×
      (Bool → Fin (nΓ k₀)) ×
      (Fin (nΓ k₁) → Bool)
  have hS : Countable S := by
    dsimp only [S]
    exact @instCountableSigma _ _ inferInstance fun nK =>
      @instCountableSigma _ _ inferInstance fun k₀ =>
      @instCountableSigma _ _ inferInstance fun k₁ =>
      @instCountableSigma _ _ inferInstance fun nΓ =>
      @instCountableSigma _ _ inferInstance fun nΛ =>
      @instCountableSigma _ _ inferInstance fun _main =>
      @instCountableSigma _ _ inferInstance fun nσ =>
      @instCountableSigma _ _ inferInstance fun _init => by
        have : Countable (TM2.Stmt (fun k : Fin nK => Fin (nΓ k)) (Fin nΛ) (Fin nσ)) :=
          countable_stmt
        exact inferInstance
  let emb : CanonTM2 → S := fun c =>
    ⟨c.nK, c.k₀, c.k₁, c.nΓ, c.nΛ, c.main, c.nσ, c.initialState, (c.m, c.inInv, c.outFwd)⟩
  have hemb : Function.Injective emb := by
    intro a b h
    cases a; cases b
    dsimp only [emb] at h
    cases h
    rfl
  exact hemb.countable

/-- Configuration type of a canonical machine `c : CanonTM2`. -/
abbrev CanonTM2.Cfg (c : CanonTM2) : Type :=
  TM2.Cfg (fun k : Fin c.nK => Fin (c.nΓ k)) (Fin c.nΛ) (Fin c.nσ)

/-- Initial configuration of `c : CanonTM2` on bitstring `xs`. -/
def CanonTM2.initCfg (c : CanonTM2) (xs : List Bool) : c.Cfg where
  l := some c.main
  var := c.initialState
  stk k := if h : k = c.k₀ then h ▸ xs.map c.inInv else []

/-- Predicate stating that `c : CanonTM2` halts on input `xs` with decoded output `ys`. -/
def CanonTM2.Outputs (c : CanonTM2) (xs ys : List Bool) : Prop :=
  ∃ (steps : ℕ) (cfg' : c.Cfg),
    (flip bind (TM2.step c.m))^[steps] (some (c.initCfg xs)) = some cfg' ∧
    cfg'.l = none ∧
    (cfg'.stk c.k₁).map c.outFwd = ys

private lemma canonTM2_outputs_unique (c : CanonTM2) (xs ys₁ ys₂ : List Bool)
    (h₁ : c.Outputs xs ys₁) (h₂ : c.Outputs xs ys₂) : ys₁ = ys₂ := by
  rcases h₁ with ⟨s₁, cfg₁, heval₁, hl₁, hout₁⟩
  rcases h₂ with ⟨s₂, cfg₂, heval₂, hl₂, hout₂⟩
  have hstep_none : ∀ cfg : c.Cfg, cfg.l = none → TM2.step c.m cfg = none := by
    intro cfg hcfg
    cases cfg with
    | mk l v s =>
        simp only at hcfg
        subst hcfg
        rfl
  have hnot_lt : ∀ {a b : ℕ} {ca cb : c.Cfg},
      (flip bind (TM2.step c.m))^[a] (some (c.initCfg xs)) = some ca →
      ca.l = none →
      (flip bind (TM2.step c.m))^[b] (some (c.initCfg xs)) = some cb →
      ¬ a < b := by
    intro a b ca cb ha hla hb hlt
    have hsplit : b = (b - a - 1) + 1 + a := by omega
    rw [hsplit, Function.iterate_add_apply, ha, Function.iterate_add_apply] at hb
    change (flip bind (TM2.step c.m))^[b - a - 1] (TM2.step c.m ca) = some cb at hb
    rw [hstep_none ca hla, Turing.iterate_bind_none] at hb
    nomatch hb
  have heq_steps : s₁ = s₂ := by
    have h1 : ¬ s₁ < s₂ := hnot_lt heval₁ hl₁ heval₂
    have h2 : ¬ s₂ < s₁ := hnot_lt heval₂ hl₂ heval₁
    omega
  subst heq_steps
  rw [heval₁] at heval₂
  have hcfg : cfg₁ = cfg₂ := Option.some.inj heval₂
  subst hcfg
  rw [← hout₁, hout₂]

/-- Symbols ever pushed onto stack `k` by statement `q`. -/
def pushedSet {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} :
    TM2.Stmt Γ Λ σ → ∀ k : K, Set (Γ k)
  | .push k' f q, k =>
      (if h : k' = k then Set.range (fun v : σ => h ▸ f v) else ∅) ∪ pushedSet q k
  | .peek _ _ q, k => pushedSet q k
  | .pop _ _ q, k => pushedSet q k
  | .load _ q, k => pushedSet q k
  | .branch _ q₁ q₂, k => pushedSet q₁ k ∪ pushedSet q₂ k
  | .goto _, _ => ∅
  | .halt, _ => ∅

private lemma pushedSet_finite {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} [Finite σ] :
    ∀ (q : TM2.Stmt Γ Λ σ) (k : K), (pushedSet q k).Finite
  | .push k' f q, k => by
      dsimp only [pushedSet]
      refine Set.Finite.union ?_ (pushedSet_finite q k)
      split_ifs with h
      · exact Set.finite_range _
      · exact Set.finite_empty
  | .peek _ _ q, k => pushedSet_finite q k
  | .pop _ _ q, k => pushedSet_finite q k
  | .load _ q, k => pushedSet_finite q k
  | .branch _ q₁ q₂, k => (pushedSet_finite q₁ k).union (pushedSet_finite q₂ k)
  | .goto _, _ => Set.finite_empty
  | .halt, _ => Set.finite_empty

/-- Reachable symbol set on stack `k` of `tm : FinTM2`: all symbols on `k₀` and `k₁` plus every
symbol pushed onto `k` by any statement in `tm.m`. -/
def reachSym (tm : FinTM2) (k : tm.K) : Set (tm.Γ k) :=
  (if k = tm.k₀ then Set.univ else ∅) ∪
  (if k = tm.k₁ then Set.univ else ∅) ∪
  ⋃ l : tm.Λ, pushedSet (tm.m l) k

private lemma reachSym_finite (aux : TM2ComputableAux Bool Bool) (k : aux.tm.K) :
    (reachSym aux.tm k).Finite := by
  have : Fintype aux.tm.Λ := aux.tm.ΛFin
  have : Fintype aux.tm.σ := aux.tm.σFin
  have : Fintype (aux.tm.Γ aux.tm.k₀) := aux.tm.Γk₀Fin
  have : Fintype (aux.tm.Γ aux.tm.k₁) := Fintype.ofEquiv Bool aux.outputAlphabet.symm
  unfold reachSym
  refine Set.Finite.union (Set.Finite.union ?_ ?_) ?_
  · split_ifs with h
    · subst h; exact Set.finite_univ
    · exact Set.finite_empty
  · split_ifs with h
    · subst h; exact Set.finite_univ
    · exact Set.finite_empty
  · exact Set.finite_iUnion (fun l => pushedSet_finite (aux.tm.m l) k)

/-- Translate a `TM2.Stmt` along canonical finite reindexings, using `proj` on pushed reachable
symbols and `embed` when reading stack heads. -/
private def canonStmt {tm : FinTM2} {nK nΛ nσ : ℕ} {nΓ : Fin nK → ℕ}
    (eK : tm.K ≃ Fin nK) (eΛ : tm.Λ ≃ Fin nΛ) (eσ : tm.σ ≃ Fin nσ)
    (embed : ∀ k : tm.K, Fin (nΓ (eK k)) → tm.Γ k)
    (proj : ∀ k : tm.K, reachSym tm k → Fin (nΓ (eK k))) :
    ∀ (q : TM2.Stmt tm.Γ tm.Λ tm.σ),
      (∀ k : tm.K, pushedSet q k ⊆ reachSym tm k) →
      TM2.Stmt (fun k' : Fin nK => Fin (nΓ k')) (Fin nΛ) (Fin nσ)
  | .push k f q, hq =>
      .push (eK k)
        (fun v' => proj k ⟨f (eσ.symm v'), hq k (Or.inl (by simp))⟩)
        (canonStmt eK eΛ eσ embed proj q (fun j x hx => hq j (Or.inr hx)))
  | .peek k f q, hq =>
      .peek (eK k)
        (fun v' o' => eσ (f (eσ.symm v') (o'.map (embed k))))
        (canonStmt eK eΛ eσ embed proj q hq)
  | .pop k f q, hq =>
      .pop (eK k)
        (fun v' o' => eσ (f (eσ.symm v') (o'.map (embed k))))
        (canonStmt eK eΛ eσ embed proj q hq)
  | .load f q, hq =>
      .load (fun v' => eσ (f (eσ.symm v')))
        (canonStmt eK eΛ eσ embed proj q hq)
  | .branch f q₁ q₂, hq =>
      .branch (fun v' => f (eσ.symm v'))
        (canonStmt eK eΛ eσ embed proj q₁ (fun j x hx => hq j (Or.inl hx)))
        (canonStmt eK eΛ eσ embed proj q₂ (fun j x hx => hq j (Or.inr hx)))
  | .goto f, _ =>
      .goto (fun v' => eΛ (f (eσ.symm v')))
  | .halt, _ => .halt

/-- Stack bisimulation relation: every stack `S k` of the original machine is the pointwise
`embed k`-image of the canonical stack `S' (eK k)`. -/
private def RelStk {tm : FinTM2} {nK : ℕ} {nΓ : Fin nK → ℕ}
    (eK : tm.K ≃ Fin nK) (embed : ∀ k : tm.K, Fin (nΓ (eK k)) → tm.Γ k)
    (S : ∀ k : tm.K, List (tm.Γ k)) (S' : ∀ k' : Fin nK, List (Fin (nΓ k'))) : Prop :=
  ∀ k : tm.K, S k = (S' (eK k)).map (embed k)

private lemma relStk_update {tm : FinTM2} {nK : ℕ} {nΓ : Fin nK → ℕ}
    (eK : tm.K ≃ Fin nK) (embed : ∀ k : tm.K, Fin (nΓ (eK k)) → tm.Γ k)
    {S : ∀ k : tm.K, List (tm.Γ k)} {S' : ∀ k' : Fin nK, List (Fin (nΓ k'))}
    (hS : RelStk eK embed S S') (k : tm.K) (l : List (tm.Γ k)) (l' : List (Fin (nΓ (eK k))))
    (hl : l = l'.map (embed k)) :
    RelStk eK embed (Function.update S k l) (Function.update S' (eK k) l') := by
  intro j
  by_cases hj : j = k
  · subst hj
    simp [Function.update, hl]
  · have hne : eK j ≠ eK k := fun heq => hj (eK.injective heq)
    simp [Function.update, hj, hne, hS j]

private lemma stepAux_canonStmt {tm : FinTM2} {nK nΛ nσ : ℕ} {nΓ : Fin nK → ℕ}
    (eK : tm.K ≃ Fin nK) (eΛ : tm.Λ ≃ Fin nΛ) (eσ : tm.σ ≃ Fin nσ)
    (embed : ∀ k : tm.K, Fin (nΓ (eK k)) → tm.Γ k)
    (proj : ∀ k : tm.K, reachSym tm k → Fin (nΓ (eK k)))
    (hembed_proj : ∀ k (x : reachSym tm k), embed k (proj k x) = x.val) :
    ∀ (q : TM2.Stmt tm.Γ tm.Λ tm.σ) (hq : ∀ k, pushedSet q k ⊆ reachSym tm k)
      (v : tm.σ) (S : ∀ k, List (tm.Γ k)) (S' : ∀ k', List (Fin (nΓ k'))),
      RelStk eK embed S S' →
      let r := TM2.stepAux q v S
      let r' := TM2.stepAux (canonStmt eK eΛ eσ embed proj q hq) (eσ v) S'
      r'.l = r.l.map eΛ ∧ r'.var = eσ r.var ∧ RelStk eK embed r.stk r'.stk
  | .push k f q, hq, v, S, S', hS => by
      simp only [canonStmt, TM2.stepAux, eσ.symm_apply_apply]
      apply stepAux_canonStmt eK eΛ eσ embed proj hembed_proj q
      apply relStk_update eK embed hS k
      simp only [List.map_cons, hembed_proj, hS k]
  | .peek k f q, hq, v, S, S', hS => by
      simp only [canonStmt, TM2.stepAux, eσ.symm_apply_apply]
      have hhd : (S' (eK k)).head?.map (embed k) = (S k).head? := by
        rw [hS k, List.head?_map]
      rw [hhd]
      exact stepAux_canonStmt eK eΛ eσ embed proj hembed_proj q hq _ S S' hS
  | .pop k f q, hq, v, S, S', hS => by
      simp only [canonStmt, TM2.stepAux, eσ.symm_apply_apply]
      have hhd : (S' (eK k)).head?.map (embed k) = (S k).head? := by
        rw [hS k, List.head?_map]
      rw [hhd]
      apply stepAux_canonStmt eK eΛ eσ embed proj hembed_proj q hq
      apply relStk_update eK embed hS k
      rw [hS k, List.map_tail]
  | .load f q, hq, v, S, S', hS => by
      simp only [canonStmt, TM2.stepAux, eσ.symm_apply_apply]
      exact stepAux_canonStmt eK eΛ eσ embed proj hembed_proj q hq (f v) S S' hS
  | .branch f q₁ q₂, hq, v, S, S', hS => by
      simp only [canonStmt, TM2.stepAux, eσ.symm_apply_apply]
      cases f v with
      | false =>
          exact stepAux_canonStmt eK eΛ eσ embed proj hembed_proj q₂ _ v S S' hS
      | true =>
          exact stepAux_canonStmt eK eΛ eσ embed proj hembed_proj q₁ _ v S S' hS
  | .goto f, _, v, S, S', hS => by
      simp [canonStmt, TM2.stepAux, hS]
  | .halt, _, v, S, S', hS => by
      simp [canonStmt, TM2.stepAux, hS]

/-- Every `TM2ComputableAux Bool Bool` admits a canonical finite-index simulation in `CanonTM2`
preserving every halting input/output pair. -/
private lemma exists_canonTM2_sim (aux : TM2ComputableAux Bool Bool) :
    ∃ c : CanonTM2, ∀ (xs ys : List Bool),
      TM2Outputs aux.tm (xs.map aux.inputAlphabet.invFun)
        (some (ys.map aux.outputAlphabet.invFun)) →
      c.Outputs xs ys := by
  let tm := aux.tm
  have : Fintype tm.K := tm.kFin
  have : Fintype tm.Λ := tm.ΛFin
  have : Fintype tm.σ := tm.σFin
  obtain ⟨nK, ⟨eK⟩⟩ := Finite.exists_equiv_fin tm.K
  obtain ⟨nΛ, ⟨eΛ⟩⟩ := Finite.exists_equiv_fin tm.Λ
  obtain ⟨nσ, ⟨eσ⟩⟩ := Finite.exists_equiv_fin tm.σ
  have hfinΓ : ∀ k : tm.K, Finite (reachSym tm k) := fun k =>
    (reachSym_finite aux k).to_subtype
  let n₀ : tm.K → ℕ := fun k => Classical.choose (Finite.exists_equiv_fin (reachSym tm k))
  let eΓ₀ : ∀ k : tm.K, reachSym tm k ≃ Fin (n₀ k) := fun k =>
    Classical.choice (Classical.choose_spec (Finite.exists_equiv_fin (reachSym tm k)))
  let nΓ : Fin nK → ℕ := fun k' => n₀ (eK.symm k')
  let eΓ : ∀ k : tm.K, reachSym tm k ≃ Fin (nΓ (eK k)) := fun k =>
    (eΓ₀ k).trans (Equiv.cast (congrArg (fun j => Fin (n₀ j)) (eK.symm_apply_apply k).symm))
  let embed : ∀ k : tm.K, Fin (nΓ (eK k)) → tm.Γ k := fun k y => ((eΓ k).symm y).val
  let proj : ∀ k : tm.K, reachSym tm k → Fin (nΓ (eK k)) := fun k x => eΓ k x
  have hembed_proj : ∀ k (x : reachSym tm k), embed k (proj k x) = x.val := fun k x => by
    simp [embed, proj]
  have hmem_k₀ : ∀ x : tm.Γ tm.k₀, x ∈ reachSym tm tm.k₀ := fun _ =>
    Or.inl (Or.inl (by simp))
  have hmem_push : ∀ (l : tm.Λ) (k : tm.K), pushedSet (tm.m l) k ⊆ reachSym tm k :=
    fun l k x hx => Or.inr (Set.mem_iUnion.mpr ⟨l, hx⟩)
  let c : CanonTM2 :=
    { nK := nK
      k₀ := eK tm.k₀
      k₁ := eK tm.k₁
      nΓ := nΓ
      nΛ := nΛ
      main := eΛ tm.main
      nσ := nσ
      initialState := eσ tm.initialState
      m := fun l' => canonStmt eK eΛ eσ embed proj (tm.m (eΛ.symm l')) (hmem_push (eΛ.symm l'))
      inInv := fun b => proj tm.k₀ ⟨aux.inputAlphabet.invFun b, hmem_k₀ _⟩
      outFwd := fun y => aux.outputAlphabet (embed tm.k₁ y) }
  refine ⟨c, fun xs ys hout => ?_⟩
  have hiter : ∀ (steps : ℕ) (cfg cfg_end : tm.Cfg) (cfg' : c.Cfg),
      cfg'.l = cfg.l.map eΛ →
      cfg'.var = eσ cfg.var →
      RelStk eK embed cfg.stk cfg'.stk →
      (flip bind tm.step)^[steps] (some cfg) = some cfg_end →
      ∃ cfg'_end : c.Cfg,
        (flip bind (TM2.step c.m))^[steps] (some cfg') = some cfg'_end ∧
        cfg'_end.l = cfg_end.l.map eΛ ∧
        cfg'_end.var = eσ cfg_end.var ∧
        RelStk eK embed cfg_end.stk cfg'_end.stk := by
    intro steps
    induction steps with
    | zero =>
        intro cfg cfg_end cfg' hl hv hs h
        simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢
        subst h
        exact ⟨cfg', rfl, hl, hv, hs⟩
    | succ steps ih =>
        intro cfg cfg_end cfg' hl hv hs h
        rw [Function.iterate_succ_apply] at h ⊢
        change (flip bind tm.step)^[steps] (tm.step cfg) = some cfg_end at h
        change ∃ cfg'_end, (flip bind (TM2.step c.m))^[steps] (TM2.step c.m cfg') = some cfg'_end ∧ _
        cases cfg with
        | mk cl cv cs =>
            cases cl with
            | none =>
                have hnone : tm.step ⟨none, cv, cs⟩ = none := rfl
                rw [hnone, Turing.iterate_bind_none] at h
                nomatch h
            | some l =>
                cases cfg' with
                | mk cl' cv' cs' =>
                    simp only [Option.map_some] at hl hv hs
                    subst hl
                    subst hv
                    have hstep1 : tm.step ⟨some l, cv, cs⟩ = some (TM2.stepAux (tm.m l) cv cs) := rfl
                    have hstep2 : TM2.step c.m ⟨some (eΛ l), eσ cv, cs'⟩ =
                        some (TM2.stepAux (c.m (eΛ l)) (eσ cv) cs') := rfl
                    rw [hstep1] at h
                    rw [hstep2]
                    have hcm : c.m (eΛ l) =
                        canonStmt eK eΛ eσ embed proj (tm.m l) (hmem_push l) := by
                      simp only [c, eΛ.symm_apply_apply]
                    rw [hcm]
                    have hsim := stepAux_canonStmt eK eΛ eσ embed proj hembed_proj
                      (tm.m l) (hmem_push l) cv cs cs' hs
                    exact ih _ cfg_end _ hsim.1 hsim.2.1 hsim.2.2 h
  have hinit_stk : RelStk eK embed (initList tm (xs.map aux.inputAlphabet.invFun)).stk
      (c.initCfg xs).stk := by
    intro k
    by_cases hk : k = tm.k₀
    · subst hk
      simp only [initList, CanonTM2.initCfg, c, dite_true, List.map_map]
      apply List.map_congr_left
      intro b _
      exact (hembed_proj tm.k₀ ⟨aux.inputAlphabet.invFun b, hmem_k₀ _⟩).symm
    · have hne : eK k ≠ eK tm.k₀ := fun heq => hk (eK.injective heq)
      simp [initList, CanonTM2.initCfg, c, hk, hne]
  rcases hiter hout.steps _ _ (c.initCfg xs) rfl rfl hinit_stk hout.evals_in_steps with
    ⟨cfg'_end, heval', hl', _, hstk'⟩
  refine ⟨hout.steps, cfg'_end, heval', ?_, ?_⟩
  · simpa [haltList] using hl'
  · have hk1 : List.map aux.outputAlphabet.invFun ys =
        List.map (embed tm.k₁) (cfg'_end.stk (eK tm.k₁)) := by
      simpa [haltList, tm] using hstk' tm.k₁
    have hmap := congrArg (List.map aux.outputAlphabet) hk1
    rw [List.map_map, List.map_map] at hmap
    have hid : (aux.outputAlphabet ∘ aux.outputAlphabet.invFun) = id := by
      funext b; exact aux.outputAlphabet.right_inv b
    rw [hid, List.map_id] at hmap
    exact hmap.symm

/-- `[PROVED]` **Countability of `FinTM2`-Computable Functions**: for any encoding `ea : α → List Bool`
and injective encoding `eb : β → List Bool`, the set of functions `f : α → β` computable by a
`Turing.FinTM2` is countable. -/
theorem countable_TM2Computable {α β : Type} (ea : α → List Bool) (eb : β → List Bool)
    (heb : Function.Injective eb) :
    { f : α → β | Nonempty (TM2Computable ea eb f) }.Countable := by
  have : Countable CanonTM2 := countable_canonTM2
  have hchoice : ∀ f : { f : α → β // Nonempty (TM2Computable ea eb f) },
      ∃ c : CanonTM2, ∀ a : α, c.Outputs (ea a) (eb (f.1 a)) := by
    rintro ⟨f, ⟨m⟩⟩
    obtain ⟨c, hc⟩ := exists_canonTM2_sim m.toTM2ComputableAux
    exact ⟨c, fun a => hc (ea a) (eb (f a)) (m.outputsFun a)⟩
  let toCanon : { f : α → β // Nonempty (TM2Computable ea eb f) } → CanonTM2 :=
    fun f => Classical.choose (hchoice f)
  have hinj : Function.Injective toCanon := by
    intro f₁ f₂ heq
    apply Subtype.ext
    funext a
    have h1 : (toCanon f₁).Outputs (ea a) (eb (f₁.1 a)) :=
      Classical.choose_spec (hchoice f₁) a
    have h2 : (toCanon f₂).Outputs (ea a) (eb (f₂.1 a)) :=
      Classical.choose_spec (hchoice f₂) a
    rw [heq] at h1
    exact heb (canonTM2_outputs_unique (toCanon f₂) (ea a) (eb (f₁.1 a)) (eb (f₂.1 a)) h1 h2)
  have hc : Countable { f : α → β // Nonempty (TM2Computable ea eb f) } := hinj.countable
  exact Set.countable_coe_iff.mp hc

/-- `[PROVED]` **Countability of Polynomial-Time Functions**: for any `BitstringEncoding` types
`α` and `β`, `{ f : α → β | IsPolyTime f }` is countable. -/
theorem countable_isPolyTime {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    { f : α → β | ComplexityTheory.IsPolyTime f }.Countable := by
  apply (countable_TM2Computable
    (BitstringEncoding.bitEncode (α := α))
    (BitstringEncoding.bitEncode (α := β))
    BitstringEncoding.bitEncode_injective).mono
  rintro f ⟨h⟩
  exact ⟨h.toTM2ComputableInTime.toTM2Computable⟩

/-- `[PROVED]` **Countability of `ComplexityTheory.P`**: the machine-grounded class `P` is
countable. -/
theorem countable_P : ComplexityTheory.P.Countable :=
  countable_isPolyTime

/-- `[PROVED]` `Polynomial ℕ` is countable (via injection into `List ℕ` of coefficients up to
`natDegree`). -/
lemma countable_polynomial_nat : Countable (Polynomial ℕ) := by
  let emb : Polynomial ℕ → List ℕ :=
    fun p => List.ofFn (fun i : Fin (p.natDegree + 1) => p.coeff i.val)
  have hemb : Function.Injective emb := by
    intro p q h
    have hlen : p.natDegree + 1 = q.natDegree + 1 := by
      have := congrArg List.length h
      simpa [emb] using this
    have hdeg : p.natDegree = q.natDegree := by omega
    ext n
    by_cases hn : n < p.natDegree + 1
    · have hget := congrArg (fun l : List ℕ => l[n]?) h
      have hn' : n < q.natDegree + 1 := hdeg ▸ hn
      simp only [emb, List.getElem?_ofFn, hn, hn', dite_true, Option.some.injEq] at hget
      exact hget
    · have hp : p.natDegree < n := by omega
      have hq : q.natDegree < n := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hp, Polynomial.coeff_eq_zero_of_natDegree_lt hq]
  exact hemb.countable

/-- `[PROVED]` **Countability of `ComplexityTheory.NP`**: the machine-grounded class `NP` is
countable (parametrized by countable witness polynomials `Polynomial ℕ` and countable poly-time
verifiers). -/
theorem countable_NP : ComplexityTheory.NP.Countable := by
  classical
  have : Countable (Polynomial ℕ) := countable_polynomial_nat
  have : Countable { R : (List Bool × List Bool) → Bool // ComplexityTheory.IsPolyTime R } :=
    Set.countable_coe_iff.mpr countable_isPolyTime
  let npLang :
      Polynomial ℕ × { R : (List Bool × List Bool) → Bool // ComplexityTheory.IsPolyTime R } →
        DecisionProblem :=
    fun ⟨p, R⟩ x => decide (∃ w : List Bool, w.length ≤ p.eval x.length ∧ R.1 (x, w))
  have hsub : ComplexityTheory.NP ⊆ Set.range npLang := by
    rintro L ⟨p, R, hR, hiff⟩
    refine ⟨(p, ⟨R, hR⟩), ?_⟩
    funext x
    cases hLx : L x with
    | false =>
        have hnot : ¬ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) := by
          intro hw
          have := (hiff x).mpr hw
          simp [hLx] at this
        simp [npLang, hnot]
    | true =>
        have hex : ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) :=
          (hiff x).mp (by simp [hLx])
        simp [npLang, hex]
  exact (Set.countable_range npLang).mono hsub

/-- `[PROVED]` **Countability of `ComplexityTheory.coNP`**: the machine-grounded class `coNP` is
countable. -/
theorem countable_coNP : ComplexityTheory.coNP.Countable := by
  have hsub : ComplexityTheory.coNP ⊆ (fun L : DecisionProblem => Lᶜ) '' ComplexityTheory.NP := by
    intro L hL
    exact ⟨Lᶜ, hL, by simp⟩
  exact (countable_NP.image _).mono hsub

end CountableTM2

/-- `[PROVED]` **Uncountability of `DecisionProblem`** (Cantor diagonalization on `ℕ → Bool`
embedded via unary strings `List.replicate n false`). -/
theorem not_countable_DecisionProblem :
    ¬ (Set.univ : Set DecisionProblem).Countable := by
  intro hcount
  have : Countable DecisionProblem := Set.countable_univ_iff.mp hcount
  let emb : (ℕ → Bool) → DecisionProblem := fun g x => g x.length
  have hemb : Function.Injective emb := by
    intro g₁ g₂ h
    funext n
    have hn := congrFun h (List.replicate n false)
    simpa [emb] using hn
  have : Countable (ℕ → Bool) := hemb.countable
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ → Bool)
  let diag : ℕ → Bool := fun n => !(e n n)
  obtain ⟨k, hk⟩ := he diag
  have hkk : e k k = !(e k k) := congrFun hk k
  cases hval : e k k <;> simp [hval] at hkk

/-! ### Master Fidelity Separation Theorems (`[PROVED]`, `[AUDIT]`) -/

/-- `[PROVED]` Machine-grounded `ComplexityTheory.P` is a strict subset of `Set.univ`
(there exist uncountably many decision problems outside `P`). -/
theorem P_strict_subset_univ :
    ComplexityTheory.P ⊂ (Set.univ : Set DecisionProblem) := by
  refine ⟨Set.subset_univ _, fun h => ?_⟩
  exact not_countable_DecisionProblem (countable_P.mono h)

/-- `[PROVED]` Machine-grounded `ComplexityTheory.NP` is a strict subset of `Set.univ`
(hence `NP` does not trivially collapse to all decision problems either). -/
theorem NP_strict_subset_univ :
    ComplexityTheory.NP ⊂ (Set.univ : Set DecisionProblem) := by
  refine ⟨Set.subset_univ _, fun h => ?_⟩
  exact not_countable_DecisionProblem (countable_NP.mono h)

/-- `[PROVED]` `[AUDIT]` The ungrounded cost-model class `InP` is strictly wider than
machine-grounded `ComplexityTheory.P`, certifying a formalization fidelity gap. -/
theorem ungrounded_strictly_wider_than_P :
    ComplexityTheory.P ⊂ { L : DecisionProblem | UngroundedCostModel.InP L } := by
  rw [ungrounded_P_eq_univ]
  exact P_strict_subset_univ

/-- `[PROVED]` `[AUDIT]` The ungrounded cost-model class `InNP` is strictly wider than
machine-grounded `ComplexityTheory.NP`, certifying a formalization fidelity gap. -/
theorem ungrounded_strictly_wider_than_NP :
    ComplexityTheory.NP ⊂ { L : DecisionProblem | UngroundedCostModel.InNP L } := by
  rw [ungrounded_NP_eq_univ]
  exact NP_strict_subset_univ

/-- `[PROVED]` There exists a decision problem outside `ComplexityTheory.NP` (and hence outside
`ComplexityTheory.P`). -/
theorem exists_not_in_NP : ∃ L : DecisionProblem, L ∉ ComplexityTheory.NP := by
  by_contra h
  push Not at h
  exact NP_strict_subset_univ.2 (fun L _ => h L)

/-!
## Section 4: Cross-Model Consistency & Concrete Non-Vacuity Witnesses (`[PROVED]`)

We certify non-degeneracy across all three computational models in `LeanComplexity`:
1. Concrete multi-tape `DetTM` hierarchy (`TimeSpaceHierarchy.lean`): `P_TM ⊂ EXP_TM`,
   `L_TM ⊂ PSPACE_TM ⊂ EXPSPACE_TM`.
2. Non-uniform Boolean circuits (`CircuitLowerBound.lean`): `InPPoly ⊂ Set.univ`.
3. Mathlib `FinTM2` polynomial-time classes (`Complexity.lean` / `TM2Subroutine.lean`): explicit
   machines witnessing `emptyLang ∈ P`, `allLang ∈ P`, and non-constant `nonEmptyLang ∈ P`,
   giving `∅ ⊊ {const} ⊊ P ⊆ NP ⊊ Set.univ`.
-/

/-- `[PROVED]` **Concrete `DetTM` Time Hierarchy Non-Collapse**: `P_TM ⊂ EXP_TM`
(re-exported from `ComplexityTheory.P_strict_subset_EXP` in `TimeSpaceHierarchy.lean`). -/
theorem detTM_P_strict_subset_EXP :
    ComplexityTheory.P_TM ⊂ ComplexityTheory.EXP_TM :=
  ComplexityTheory.P_strict_subset_EXP

/-- `[PROVED]` **Concrete `DetTM` Space Hierarchy Non-Collapse**: `L_TM ⊂ PSPACE_TM` and
`PSPACE_TM ⊂ EXPSPACE_TM` (re-exported from `TimeSpaceHierarchy`). -/
theorem detTM_hierarchy_noncollapse :
    ComplexityTheory.L_TM ⊂ ComplexityTheory.PSPACE_TM ∧
    ComplexityTheory.PSPACE_TM ⊂ ComplexityTheory.EXPSPACE_TM :=
  ⟨ComplexityTheory.L_strict_subset_PSPACE, ComplexityTheory.PSPACE_strict_subset_EXPSPACE⟩

/-- `[PROVED]` **Concrete `DetTM` Full Inclusion Chain**:
`L_TM ⊆ P_TM ⊆ PSPACE_TM ⊆ EXP_TM ⊆ EXPSPACE_TM`. -/
theorem detTM_inclusion_chain :
    ComplexityTheory.L_TM ⊆ ComplexityTheory.P_TM ∧
    ComplexityTheory.P_TM ⊆ ComplexityTheory.PSPACE_TM ∧
    ComplexityTheory.PSPACE_TM ⊆ ComplexityTheory.EXP_TM ∧
    ComplexityTheory.EXP_TM ⊆ ComplexityTheory.EXPSPACE_TM :=
  ⟨ComplexityTheory.L_subset_P, ComplexityTheory.P_subset_PSPACE,
   ComplexityTheory.PSPACE_subset_EXP, ComplexityTheory.EXP_subset_EXPSPACE⟩

/-- The empty language (rejects every input). -/
def emptyLang : DecisionProblem := fun _ => false

/-- The universal language (accepts every input). -/
def allLang : DecisionProblem := fun _ => true

/-- Concrete non-constant language: accepts iff the input bitstring is non-empty. -/
def nonEmptyLang : DecisionProblem := fun x => !x.isEmpty

/-- `[PROVED]` Every constant decision problem `fun _ => c` is in `ComplexityTheory.P`, witnessed
by an explicit linear-time 2-stack `FinTM2`. -/
theorem constLang_mem_P (c : Bool) : (fun _ : List Bool => c) ∈ ComplexityTheory.P := by
  let tm : FinTM2 :=
    { K := Fin 2
      k₀ := 0
      k₁ := 1
      Γ := fun _ => Bool
      Λ := Unit
      main := ()
      σ := Option Bool
      initialState := none
      m := fun _ =>
        .pop 0 (fun _ o => o)
          (.branch (fun v => v.isSome)
            (.load (fun _ => none) (.goto fun _ => ()))
            (.push 1 (fun _ => c) (.load (fun _ => none) .halt))) }
  let mkS (s0 s1 : List Bool) : ∀ _ : Fin 2, List Bool
    | 0 => s0
    | 1 => s1
  have hupd0 : ∀ s0 s0' s1, Function.update (mkS s0 s1) 0 s0' = mkS s0' s1 := by
    intro s0 s0' s1; funext k; fin_cases k <;> rfl
  have hupd1 : ∀ s0 s1 s1', Function.update (mkS s0 s1) 1 s1' = mkS s0 s1' := by
    intro s0 s1 s1'; funext k; fin_cases k <;> rfl
  have hdrain : ∀ xs : List Bool,
      EvalsToInTime tm.step
        ⟨some (), none, mkS xs []⟩
        (some ⟨none, none, mkS [] [c]⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        have hstep : tm.step ⟨some (), none, mkS [] []⟩ = some ⟨none, none, mkS [] [c]⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, hupd0, hupd1]
          rfl
        exact Turing.evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        have hstep : tm.step ⟨some (), none, mkS (b :: xs) []⟩ =
            some ⟨some (), none, mkS xs []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, hupd0]
          rfl
        exact Turing.evalsToInTime_step hstep ih
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + 1
    outputsFun := fun x => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (BitstringEncoding.bitEncode x)) =
          ⟨some (), none, mkS (BitstringEncoding.bitEncode x) []⟩ := by
        change initList tm (List.map id (BitstringEncoding.bitEncode x)) = _
        rw [List.map_id]
        unfold initList
        congr 1
        funext k
        fin_cases k <;> rfl
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (BitstringEncoding.bitEncode c)) =
          ⟨none, none, mkS [] [c]⟩ := by
        change haltList tm (List.map id [c]) = _
        rw [List.map_id]
        unfold haltList
        congr 1
        funext k
        fin_cases k <;> rfl
      have hrun := hdrain (BitstringEncoding.bitEncode x)
      rw [← hinit, ← hhalt] at hrun
      have hbound : (BitstringEncoding.bitEncode x).length + 1 ≤
          (Polynomial.X + 1).eval (BitstringEncoding.bitEncode x).length := by
        simp
      exact Turing.evalsToInTime_mono hrun hbound }⟩

/-- `[PROVED]` The empty language `emptyLang` lies in `ComplexityTheory.P`. -/
theorem emptyLang_mem_P : emptyLang ∈ ComplexityTheory.P :=
  constLang_mem_P false

/-- `[PROVED]` The universal language `allLang` lies in `ComplexityTheory.P`. -/
theorem allLang_mem_P : allLang ∈ ComplexityTheory.P :=
  constLang_mem_P true

/-- `[PROVED]` The non-constant language `nonEmptyLang` lies in `ComplexityTheory.P`, witnessed
by an explicit linear-time 2-stack `FinTM2`. -/
theorem nonEmptyLang_mem_P : nonEmptyLang ∈ ComplexityTheory.P := by
  let tm : FinTM2 :=
    { K := Fin 2
      k₀ := 0
      k₁ := 1
      Γ := fun _ => Bool
      Λ := Fin 2
      main := 0
      σ := Bool
      initialState := false
      m := fun
        | 0 =>
            .pop 0 (fun _ o => o.isSome)
              (.push 1 (fun v => v)
                (.load (fun _ => false) (.goto fun _ => 1)))
        | 1 =>
            .pop 0 (fun _ o => o.isSome)
              (.branch (fun v => v)
                (.load (fun _ => false) (.goto fun _ => 1))
                (.load (fun _ => false) .halt)) }
  let mkS (s0 s1 : List Bool) : ∀ _ : Fin 2, List Bool
    | 0 => s0
    | 1 => s1
  have hupd0 : ∀ s0 s0' s1, Function.update (mkS s0 s1) 0 s0' = mkS s0' s1 := by
    intro s0 s0' s1; funext k; fin_cases k <;> rfl
  have hupd1 : ∀ s0 s1 s1', Function.update (mkS s0 s1) 1 s1' = mkS s0 s1' := by
    intro s0 s1 s1'; funext k; fin_cases k <;> rfl
  have hdrain : ∀ (xs out : List Bool),
      EvalsToInTime tm.step
        ⟨some 1, false, mkS xs out⟩
        (some ⟨none, false, mkS [] out⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro out
        have hstep : tm.step ⟨some 1, false, mkS [] out⟩ = some ⟨none, false, mkS [] out⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, hupd0]
          rfl
        exact Turing.evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro out
        have hstep : tm.step ⟨some 1, false, mkS (b :: xs) out⟩ =
            some ⟨some 1, false, mkS xs out⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, hupd0]
          rfl
        exact Turing.evalsToInTime_step hstep (ih out)
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun x => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (BitstringEncoding.bitEncode x)) =
          ⟨some 0, false, mkS (BitstringEncoding.bitEncode x) []⟩ := by
        change initList tm (List.map id (BitstringEncoding.bitEncode x)) = _
        rw [List.map_id]
        unfold initList
        congr 1
        funext k
        fin_cases k <;> rfl
      have hhalt : haltList tm
          (List.map (Equiv.refl Bool).invFun (BitstringEncoding.bitEncode (nonEmptyLang x))) =
          ⟨none, false, mkS [] [nonEmptyLang x]⟩ := by
        change haltList tm (List.map id [nonEmptyLang x]) = _
        rw [List.map_id]
        unfold haltList
        congr 1
        funext k
        fin_cases k <;> rfl
      change EvalsToInTime tm.step
        (initList tm (List.map (Equiv.refl Bool).invFun (BitstringEncoding.bitEncode x)))
        (some (haltList tm
          (List.map (Equiv.refl Bool).invFun (BitstringEncoding.bitEncode (nonEmptyLang x)))))
        ((Polynomial.X + Polynomial.C 2).eval (BitstringEncoding.bitEncode x).length)
      rw [hinit, hhalt]
      cases x with
      | nil =>
          have hstep0 : tm.step ⟨some 0, false, mkS [] []⟩ =
              some ⟨some 1, false, mkS [] [false]⟩ := by
            simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
              Option.isSome_none, hupd0, hupd1]
            rfl
          have hrun := Turing.evalsToInTime_step hstep0 (hdrain [] [false])
          have hbound : ([] : List Bool).length + 1 + 1 ≤
              (Polynomial.X + Polynomial.C 2).eval (BitstringEncoding.bitEncode ([] : List Bool)).length := by
            simp
          exact Turing.evalsToInTime_mono hrun hbound
      | cons b xs =>
          have henc : BitstringEncoding.bitEncode (b :: xs) =
              true :: b :: false :: BitstringEncoding.bitEncode xs := by
            rfl
          have hstep0 : tm.step ⟨some 0, false,
              mkS (true :: b :: false :: BitstringEncoding.bitEncode xs) []⟩ =
              some ⟨some 1, false,
                mkS (b :: false :: BitstringEncoding.bitEncode xs) [true]⟩ := by
            simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
              Option.isSome_some, hupd0, hupd1]
            rfl
          have hrun := Turing.evalsToInTime_step hstep0
            (hdrain (b :: false :: BitstringEncoding.bitEncode xs) [true])
          rw [henc]
          have hbound : (b :: false :: BitstringEncoding.bitEncode xs).length + 1 + 1 ≤
              (Polynomial.X + Polynomial.C 2).eval
                (true :: b :: false :: BitstringEncoding.bitEncode xs).length := by
            simp
          exact Turing.evalsToInTime_mono hrun hbound }⟩

/-- `[PROVED]` **Non-Vacuity & Non-Triviality of `ComplexityTheory.P` and `NP`**:
`ComplexityTheory.P` contains `emptyLang`, `allLang`, and the non-constant `nonEmptyLang`,
satisfies `P ⊆ NP`, and `NP ⊂ Set.univ` — witnessing `∅ ⊊ {const} ⊊ P ⊆ NP ⊊ Set.univ`. -/
theorem P_nonempty_and_nontrivial :
    emptyLang ∈ ComplexityTheory.P ∧
    allLang ∈ ComplexityTheory.P ∧
    nonEmptyLang ∈ ComplexityTheory.P ∧
    nonEmptyLang ≠ emptyLang ∧
    nonEmptyLang ≠ allLang ∧
    ComplexityTheory.P ⊆ ComplexityTheory.NP ∧
    ComplexityTheory.NP ⊂ (Set.univ : Set DecisionProblem) := by
  refine ⟨emptyLang_mem_P, allLang_mem_P, nonEmptyLang_mem_P, ?_, ?_,
    ComplexityTheory.P_subset_NP_of_tm2, NP_strict_subset_univ⟩
  · intro h
    have := congrFun h [false]
    simp [nonEmptyLang, emptyLang] at this
  · intro h
    have := congrFun h []
    simp [nonEmptyLang, allLang] at this

/-!
## Section 5: Lean Formalization Pitfall Audit Lemmas (`[PROVED]`, `[AUDIT]`)

Two classic Lean 4 / Mathlib specification pitfalls that can turn intended lower bounds or ratio
inequalities into vacuous truths if positivity / ordering guards are omitted:
1. Truncated natural-number subtraction (`a - b = 0` whenever `a ≤ b`).
2. Totalized real division (`a / 0 = 0`).

Each trap is paired with the corresponding non-vacuity guard pattern.
-/

/-- `[PROVED]` `[AUDIT]` Truncated `ℕ`-subtraction trap: `(3 : ℕ) - 5 = 0`. -/
theorem nat_sub_underflow_trap : (3 : ℕ) - 5 = 0 := rfl

/-- `[PROVED]` `[AUDIT]` Vacuous lower-bound trap from unguarded `ℕ` subtraction: `n - (n + 1) ≤ f n`
holds trivially for *every* function `f : ℕ → ℕ` (including `fun _ => 0`). -/
theorem nat_sub_vacuous_lower_bound_trap (f : ℕ → ℕ) (n : ℕ) :
    n - (n + 1) ≤ f n := by
  have hzero : n - (n + 1) = 0 := Nat.sub_eq_zero_of_le (Nat.le_succ n)
  rw [hzero]
  exact Nat.zero_le _

/-- `[PROVED]` `[AUDIT]` Non-vacuity guard pattern for `ℕ` subtraction: requiring `b < a`
guarantees a strictly positive difference `0 < a - b`. -/
theorem guarded_nonvacuous_nat_sub (a b : ℕ) (h : b < a) : 0 < a - b :=
  Nat.sub_pos_of_lt h

/-- `[PROVED]` `[AUDIT]` Totalized division-by-zero trap in `ℝ`: `(5 : ℝ) / 0 = 0`. -/
theorem div_zero_trap : (5 : ℝ) / 0 = 0 := div_zero 5

/-- `[PROVED]` `[AUDIT]` Vacuous ratio upper-bound trap: omitting a positivity guard on the
denominator allows `num / 0 ≤ 0` to hold for *every* numerator `num : ℝ` (including `num = 1000`). -/
theorem div_zero_vacuous_ratio_trap (num : ℝ) : num / (0 : ℝ) ≤ (0 : ℝ) := by
  rw [div_zero]

/-- `[PROVED]` `[AUDIT]` Non-vacuity guard pattern for `ℝ` division: explicit positivity guards
`0 < a` and `0 < b` guarantee a strictly positive quotient `0 < a / b`. -/
theorem guarded_nonvacuous_div (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  div_pos ha hb

end ComplexityTheory.ModelFidelityAudit
