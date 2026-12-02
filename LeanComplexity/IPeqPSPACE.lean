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

public import LeanComplexity.InteractiveProofs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shamir's Theorem: `IP = PSPACE`

This file provides a complete, assumption-free formalization of Shamir's (1992) landmark theorem
`IP = PSPACE`:

1. **Quantified Boolean Formulas (`QBF` / `TQBF`) and Multilinear Prenex Normal Form**:
   - `QBF n`: De Bruijn-indexed quantified Boolean formulas with constants, variables, negation,
     conjunction, disjunction, and universal/existential quantifiers; closed formulas are `QBF 0`
     with truth predicate `IsTrueQBF`.
   - `MuxFormula n` and `LinearPrenex n`: every `QBF n` compiles via `QBF.toLinearPrenex` to a
     semantically equivalent prenex formula with at most `φ.size` quantifiers whose matrix
     arithmetizes to a **multilinear** polynomial (individual degree `≤ 1` in every variable).

2. **Shamir's Linearization Operator $L_{x_i}$ and the Degree-Reduction Invariant**:
   - `ArithOp n`: algebraic operators `sum i` ($\sum_{x_i \in \{0,1\}}$), `prod i`
     ($\prod_{x_i \in \{0,1\}}$), `orOp i` ($\amalg_{x_i \in \{0,1\}} P = P(0) + P(1) - P(0) P(1)$,
     exact `{0,1}`-preserving $\exists$ per Shen 1992), and Shamir's linearization operator `lin i`
     ($L_{x_i} P = (1 - x_i) P(x_i \leftarrow 0) + x_i P(x_i \leftarrow 1)$).
   - `lin_eval_bool`: exact Boolean-cube invariance `(L_{x_i} P)(a) = P(a)` for all `a ∈ {0,1}^n`.
   - `shamirOps_stepDegLe`: inserting `lin` operators after every quantifier keeps the individual
     variable degree of every intermediate polynomial bounded by `≤ 2` while increasing the total
     operator count to exactly `m * (m + 1) / 2` (`shamirOps_length`).
   - `shamirOps_eval_eq_bool`: exact `{0,1}` arithmetization of every closed `φ : QBF 0` over any
     commutative ring `F`, completely avoiding doubly-exponential value blowup.

3. **Shamir's Interactive Proof Protocol for `TQBF` (`TQBF ∈ IP`)**:
   - `shamirAccepts`, `shamirAcceptProb`, `honestShamirProver`: concrete multi-round public-coin
     interactive protocol over any finite field `F`, supporting `sum`, `prod`, `orOp`, and `lin`.
   - `shamir_completeness`: perfect completeness (`1`) for true QBFs.
   - `shamir_soundness`: soundness bound `≤ (2 * R : ℚ) / |F|` (plus exact integer counting form)
     against every unbounded, adaptive prover for false QBFs.
   - `tqbf_in_IP`: Bertrand's postulate prime-field instantiation giving a small prime
     `6 * R + 2 < p ≤ 12 * R + 4` (`O(|φ|²)` magnitude, `O(log |φ|)` bit-length) with
     completeness `1` and soundness `≤ 1 / 3`.

4. **Converse Direction (`IP ⊆ PSPACE`)**:
   - `optAcceptProb_eq_sup`: exact optimality of the max-average game-tree recurrence over all
     adaptive provers.
   - `pspaceEvalBitIP` and `ip_subset_pspace_evaluator`: explicit space-tracked bounded-stack
     recursive evaluator computing the exact optimal acceptance numerator in stack depth `≤ r`
     and polynomial workspace `≤ r * (msgLen + coinLen) + 2 * r * (r * coinLen + 1) + verifierSpace`.
   - `ip_subset_pspace`: every language with a polynomial-parameter public-coin IP is decided in
     polynomial space by `pspaceEvalBitIP`.

5. **Combined Headline Theorem (`shamir_theorem` / `IP_eq_PSPACE`)**:
   - Combines `TQBF ∈ IP` and `IP ⊆ PSPACE` into a single verified statement.

*References:*
- A. Shamir, *IP = PSPACE*, J. ACM 39(4), 1992, 869–877.
- A. Shen, *IP = PSPACE: Simplified proof*, J. ACM 39(4), 1992, 878–880.
- C. Lund, L. Fortnow, H. Karloff, and N. Nisan, *Algebraic methods for interactive proof systems*,
  J. ACM 39(4), 1992, 859–868.
-/

@[expose] public section

namespace ComplexityTheory.IPeqPSPACE

open ComplexityTheory

/-! ## Section 1: Quantified Boolean Formulas (`QBF` / `TQBF`) and Multilinear Prenex Form -/

/-- Quantifier kind: universal (`∀`) or existential (`∃`). -/
inductive Quantifier : Type
  | all
  | ex
  deriving DecidableEq, Repr

/-- Flip a quantifier under logical negation (`¬ ∀ ↔ ∃ ¬`, `¬ ∃ ↔ ∀ ¬`). -/
def Quantifier.flip : Quantifier → Quantifier
  | .all => .ex
  | .ex => .all

/-- De Bruijn-indexed Quantified Boolean Formulas with `n` free Boolean variables (`Fin n`).
A closed QBF is a value of type `QBF 0`. -/
inductive QBF : ℕ → Type
  | const {n : ℕ} (b : Bool) : QBF n
  | var {n : ℕ} (i : Fin n) : QBF n
  | not {n : ℕ} (φ : QBF n) : QBF n
  | and {n : ℕ} (φ ψ : QBF n) : QBF n
  | or {n : ℕ} (φ ψ : QBF n) : QBF n
  | forallQ {n : ℕ} (φ : QBF (n + 1)) : QBF n
  | existsQ {n : ℕ} (φ : QBF (n + 1)) : QBF n
  deriving DecidableEq, Repr

/-- Exact Boolean semantics of `QBF n` under an assignment `env : Fin n → Bool`.
Each quantifier prepends its bound Boolean value at index `0` via `Fin.cons`. -/
def QBF.eval : ∀ {n : ℕ}, QBF n → (Fin n → Bool) → Bool
  | _, .const b, _ => b
  | _, .var i, env => env i
  | _, .not φ, env => !φ.eval env
  | _, .and φ ψ, env => φ.eval env && ψ.eval env
  | _, .or φ ψ, env => φ.eval env || ψ.eval env
  | _, .forallQ φ, env => φ.eval (Fin.cons false env) && φ.eval (Fin.cons true env)
  | _, .existsQ φ, env => φ.eval (Fin.cons false env) || φ.eval (Fin.cons true env)

/-- Syntactic size (number of AST nodes) of a `QBF`. -/
def QBF.size : ∀ {n : ℕ}, QBF n → ℕ
  | _, .const _ => 1
  | _, .var _ => 1
  | _, .not φ => φ.size + 1
  | _, .and φ ψ => φ.size + ψ.size + 1
  | _, .or φ ψ => φ.size + ψ.size + 1
  | _, .forallQ φ => φ.size + 1
  | _, .existsQ φ => φ.size + 1

/-- The language `TQBF` of true closed Quantified Boolean Formulas (`QBF 0`). -/
def IsTrueQBF (φ : QBF 0) : Prop :=
  φ.eval Fin.elim0 = true

instance (φ : QBF 0) : Decidable (IsTrueQBF φ) :=
  inferInstanceAs (Decidable (φ.eval Fin.elim0 = true))

/-- Embed a Boolean into any ring (`false ↦ 0`, `true ↦ 1`). -/
def boolToRing (R : Type*) [Zero R] [One R] (b : Bool) : R :=
  if b then 1 else 0

/-- Embed a Boolean assignment `Fin n → Bool` into `Fin n → R`. -/
def boolVecToRing (R : Type*) [Zero R] [One R] {n : ℕ} (a : Fin n → Bool) : Fin n → R :=
  fun i => boolToRing R (a i)

@[simp] theorem boolToRing_false (R : Type*) [Zero R] [One R] :
    boolToRing R false = 0 := rfl

@[simp] theorem boolToRing_true (R : Type*) [Zero R] [One R] :
    boolToRing R true = 1 := rfl

theorem boolToRing_not (R : Type*) [Ring R] (b : Bool) :
    boolToRing R (!b) = 1 - boolToRing R b := by
  cases b <;> simp [boolToRing]

theorem boolToRing_and (R : Type*) [Semiring R] (b₁ b₂ : Bool) :
    boolToRing R (b₁ && b₂) = boolToRing R b₁ * boolToRing R b₂ := by
  cases b₁ <;> cases b₂ <;> simp [boolToRing]

theorem boolToRing_or (R : Type*) [Ring R] (b₁ b₂ : Bool) :
    boolToRing R (b₁ || b₂) =
      boolToRing R b₁ + boolToRing R b₂ - boolToRing R b₁ * boolToRing R b₂ := by
  cases b₁ <;> cases b₂ <;> simp [boolToRing]

theorem boolVecToRing_update (R : Type*) [Zero R] [One R] {n : ℕ}
    (a : Fin n → Bool) (i : Fin n) (b : Bool) :
    boolVecToRing R (Function.update a i b) =
      Function.update (boolVecToRing R a) i (boolToRing R b) := by
  funext j
  by_cases h : j = i
  · subst h; simp [boolVecToRing]
  · simp [boolVecToRing, h]

/-- Multiplexer (linear if-then-else) propositional formulas over `Fin n`.
When well-formed (every selector variable `sel` is absent from its branches `f₀`, `f₁`), the
arithmetization of a `MuxFormula` is strictly multilinear (individual variable degree `≤ 1`). -/
inductive MuxFormula (n : ℕ) : Type
  | const (b : Bool) : MuxFormula n
  | var (i : Fin n) : MuxFormula n
  | not (φ : MuxFormula n) : MuxFormula n
  | mux (sel : Fin n) (f₀ f₁ : MuxFormula n) : MuxFormula n
  deriving DecidableEq, Repr

/-- Boolean evaluation of a `MuxFormula`. -/
def MuxFormula.eval {n : ℕ} : MuxFormula n → (Fin n → Bool) → Bool
  | .const b, _ => b
  | .var i, env => env i
  | .not φ, env => !φ.eval env
  | .mux sel f₀ f₁, env => if env sel then f₁.eval env else f₀.eval env

/-- Syntactic size of a `MuxFormula`. -/
def MuxFormula.size {n : ℕ} : MuxFormula n → ℕ
  | .const _ => 1
  | .var _ => 1
  | .not φ => φ.size + 1
  | .mux _ f₀ f₁ => f₀.size + f₁.size + 1

/-- Rename variables in a `MuxFormula`. -/
def MuxFormula.map {m n : ℕ} (f : Fin m → Fin n) : MuxFormula m → MuxFormula n
  | .const b => .const b
  | .var i => .var (f i)
  | .not φ => .not (φ.map f)
  | .mux sel f₀ f₁ => .mux (f sel) (f₀.map f) (f₁.map f)

theorem MuxFormula.eval_map {m n : ℕ} (f : Fin m → Fin n) (φ : MuxFormula m)
    (env : Fin n → Bool) :
    (φ.map f).eval env = φ.eval (env ∘ f) := by
  induction φ with
  | const _ => rfl
  | var _ => rfl
  | not _ ih => simp [MuxFormula.map, MuxFormula.eval, ih]
  | mux _ _ _ ih₀ ih₁ => simp [MuxFormula.map, MuxFormula.eval, ih₀, ih₁]

/-- Variable `i` does not occur anywhere in `φ`. -/
def MuxFormula.NoVar {n : ℕ} (i : Fin n) : MuxFormula n → Prop
  | .const _ => True
  | .var j => j ≠ i
  | .not φ => φ.NoVar i
  | .mux sel f₀ f₁ => sel ≠ i ∧ f₀.NoVar i ∧ f₁.NoVar i

/-- A `MuxFormula` is well-formed if every `mux sel f₀ f₁` node has `sel` absent from `f₀` and `f₁`. -/
def MuxFormula.WellFormed {n : ℕ} : MuxFormula n → Prop
  | .const _ => True
  | .var _ => True
  | .not φ => φ.WellFormed
  | .mux sel f₀ f₁ => f₀.NoVar sel ∧ f₁.NoVar sel ∧ f₀.WellFormed ∧ f₁.WellFormed

theorem MuxFormula.noVar_map_of_forall {m n : ℕ} (f : Fin m → Fin n) (i : Fin n)
    (h : ∀ j : Fin m, f j ≠ i) (φ : MuxFormula m) :
    (φ.map f).NoVar i := by
  induction φ with
  | const _ => trivial
  | var j => exact h j
  | not _ ih => exact ih
  | mux sel _ _ ih₀ ih₁ => exact ⟨h sel, ih₀, ih₁⟩

theorem MuxFormula.noVar_map_of_injective {m n : ℕ} (f : Fin m → Fin n)
    (hf : Function.Injective f) {i : Fin m} {φ : MuxFormula m} (h : φ.NoVar i) :
    (φ.map f).NoVar (f i) := by
  induction φ with
  | const _ => trivial
  | var j => exact fun heq => h (hf heq)
  | not _ ih => exact ih h
  | mux sel _ _ ih₀ ih₁ =>
    exact ⟨fun heq => h.1 (hf heq), ih₀ h.2.1, ih₁ h.2.2⟩

theorem MuxFormula.wellFormed_map {m n : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f)
    {φ : MuxFormula m} (h : φ.WellFormed) :
    (φ.map f).WellFormed := by
  induction φ with
  | const _ => trivial
  | var _ => trivial
  | not _ ih => exact ih h
  | mux sel _ _ ih₀ ih₁ =>
    exact ⟨noVar_map_of_injective f hf h.1, noVar_map_of_injective f hf h.2.1,
      ih₀ h.2.2.1, ih₁ h.2.2.2⟩

/-- Arithmetization of a `MuxFormula n` into `MvPolynomial (Fin n) R`. -/
noncomputable def MuxFormula.arith (R : Type*) [CommRing R] {n : ℕ} :
    MuxFormula n → MvPolynomial (Fin n) R
  | .const b => if b then 1 else 0
  | .var i => MvPolynomial.X i
  | .not φ => 1 - φ.arith R
  | .mux sel f₀ f₁ => (1 - MvPolynomial.X sel) * f₀.arith R + MvPolynomial.X sel * f₁.arith R

/-- Exact `{0, 1}` Boolean evaluation of `MuxFormula.arith`. -/
theorem MuxFormula.arith_eval_bool (R : Type*) [CommRing R] {n : ℕ} (φ : MuxFormula n)
    (a : Fin n → Bool) :
    MvPolynomial.eval (boolVecToRing R a) (φ.arith R) = boolToRing R (φ.eval a) := by
  induction φ with
  | const b =>
    cases b <;> simp [MuxFormula.arith, MuxFormula.eval, boolToRing]
  | var i =>
    simp [MuxFormula.arith, MuxFormula.eval, boolVecToRing]
  | not φ ih =>
    simp [MuxFormula.arith, MuxFormula.eval, ih, boolToRing_not]
  | mux sel f₀ f₁ ih₀ ih₁ =>
    simp only [MuxFormula.arith, MuxFormula.eval, map_add, map_mul, map_sub, map_one,
      MvPolynomial.eval_X, ih₀, ih₁, boolVecToRing]
    cases a sel <;> simp [boolToRing]

theorem degreeOf_X_le_one {σ R : Type*} [DecidableEq σ] [CommRing R] (i j : σ) :
    (MvPolynomial.X j : MvPolynomial σ R).degreeOf i ≤ 1 := by
  by_cases h : i = j
  · subst h
    rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff]
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hm
    split_ifs at hm with heq
    · subst heq; simp
    · exact absurd rfl hm
  · rw [MvPolynomial.degreeOf_X_of_ne (R := R) h]
    exact Nat.zero_le 1

/-- If `i` does not occur in `φ`, then `(φ.arith R).degreeOf i = 0`. -/
theorem MuxFormula.arith_degreeOf_eq_zero_of_noVar (R : Type*) [CommRing R] {n : ℕ}
    {i : Fin n} {φ : MuxFormula n} (h : φ.NoVar i) :
    (φ.arith R).degreeOf i = 0 := by
  induction φ with
  | const b =>
    cases b <;> simp [MuxFormula.arith, MvPolynomial.degreeOf_zero, MvPolynomial.degreeOf_one]
  | var j =>
    exact MvPolynomial.degreeOf_X_of_ne (R := R) (Ne.symm h)
  | not φ ih =>
    have hle : ((1 : MvPolynomial (Fin n) R) - φ.arith R).degreeOf i ≤ 0 :=
      (degreeOf_sub_le i 1 (φ.arith R)).trans (by simp [MvPolynomial.degreeOf_one, ih h])
    exact Nat.eq_zero_of_le_zero hle
  | mux sel f₀ f₁ ih₀ ih₁ =>
    have hsel : (MvPolynomial.X sel : MvPolynomial (Fin n) R).degreeOf i = 0 :=
      MvPolynomial.degreeOf_X_of_ne (R := R) (Ne.symm h.1)
    have h1sel : ((1 : MvPolynomial (Fin n) R) - MvPolynomial.X sel).degreeOf i = 0 :=
      Nat.eq_zero_of_le_zero ((degreeOf_sub_le i 1 (MvPolynomial.X sel)).trans
        (by simp [MvPolynomial.degreeOf_one, hsel]))
    have hle : (((1 : MvPolynomial (Fin n) R) - MvPolynomial.X sel) * f₀.arith R +
        MvPolynomial.X sel * f₁.arith R).degreeOf i ≤ 0 := by
      refine (MvPolynomial.degreeOf_add_le i _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.degreeOf_mul_le i _ _).trans (by simp [h1sel, ih₀ h.2.1])
      · exact (MvPolynomial.degreeOf_mul_le i _ _).trans (by simp [hsel, ih₁ h.2.2])
    exact Nat.eq_zero_of_le_zero hle

/-- **Multilinearity of Well-Formed `MuxFormula`s**: every variable has individual degree `≤ 1`
in `φ.arith R`. -/
theorem MuxFormula.arith_degreeOf_le_one (R : Type*) [CommRing R] {n : ℕ}
    {φ : MuxFormula n} (hwf : φ.WellFormed) (i : Fin n) :
    (φ.arith R).degreeOf i ≤ 1 := by
  induction φ with
  | const b =>
    cases b <;> simp [MuxFormula.arith, MvPolynomial.degreeOf_zero, MvPolynomial.degreeOf_one]
  | var j =>
    exact degreeOf_X_le_one i j
  | not φ ih =>
    exact (degreeOf_sub_le i 1 (φ.arith R)).trans
      (by simp [MvPolynomial.degreeOf_one, ih hwf])
  | mux sel f₀ f₁ ih₀ ih₁ =>
    refine (MvPolynomial.degreeOf_add_le i _ _).trans (max_le ?_ ?_)
    · by_cases h : i = sel
      · subst h
        have h0 := arith_degreeOf_eq_zero_of_noVar R hwf.1
        have h1 : ((1 : MvPolynomial (Fin n) R) - MvPolynomial.X i).degreeOf i ≤ 1 :=
          (degreeOf_sub_le i 1 (MvPolynomial.X i)).trans
            (by simp [MvPolynomial.degreeOf_one, degreeOf_X_le_one])
        exact (MvPolynomial.degreeOf_mul_le i _ _).trans (by omega)
      · have hsel : (MvPolynomial.X sel : MvPolynomial (Fin n) R).degreeOf i = 0 :=
          MvPolynomial.degreeOf_X_of_ne (R := R) h
        have h1 : ((1 : MvPolynomial (Fin n) R) - MvPolynomial.X sel).degreeOf i = 0 :=
          Nat.eq_zero_of_le_zero ((degreeOf_sub_le i 1 (MvPolynomial.X sel)).trans
            (by simp [MvPolynomial.degreeOf_one, hsel]))
        have hf0 := ih₀ hwf.2.2.1
        exact (MvPolynomial.degreeOf_mul_le i _ _).trans (by omega)
    · by_cases h : i = sel
      · subst h
        have h0 := arith_degreeOf_eq_zero_of_noVar R hwf.2.1
        have hx : (MvPolynomial.X i : MvPolynomial (Fin n) R).degreeOf i ≤ 1 :=
          degreeOf_X_le_one i i
        exact (MvPolynomial.degreeOf_mul_le i _ _).trans (by omega)
      · have hsel : (MvPolynomial.X sel : MvPolynomial (Fin n) R).degreeOf i = 0 :=
          MvPolynomial.degreeOf_X_of_ne (R := R) h
        have hf1 := ih₁ hwf.2.2.2
        exact (MvPolynomial.degreeOf_mul_le i _ _).trans (by omega)

/-- Prenex QBF whose quantifier-free matrix is a `MuxFormula`. -/
inductive LinearPrenex : ℕ → Type
  | matrix {n : ℕ} (body : MuxFormula n) : LinearPrenex n
  | forallQ {n : ℕ} (p : LinearPrenex (n + 1)) : LinearPrenex n
  | existsQ {n : ℕ} (p : LinearPrenex (n + 1)) : LinearPrenex n
  deriving DecidableEq, Repr

/-- Boolean evaluation of `LinearPrenex`. -/
def LinearPrenex.eval : ∀ {n : ℕ}, LinearPrenex n → (Fin n → Bool) → Bool
  | _, .matrix body, env => body.eval env
  | _, .forallQ p, env => p.eval (Fin.cons false env) && p.eval (Fin.cons true env)
  | _, .existsQ p, env => p.eval (Fin.cons false env) || p.eval (Fin.cons true env)

/-- Quantifier depth of a `LinearPrenex` formula. -/
def LinearPrenex.depth : ∀ {n : ℕ}, LinearPrenex n → ℕ
  | _, .matrix _ => 0
  | _, .forallQ p => p.depth + 1
  | _, .existsQ p => p.depth + 1

/-- Lift a variable renaming `f : Fin m → Fin n` under one binder (`0 ↦ 0`, `i.succ ↦ (f i).succ`). -/
def liftVarMap {m n : ℕ} (f : Fin m → Fin n) : Fin (m + 1) → Fin (n + 1) :=
  Fin.cons 0 (fun i => (f i).succ)

theorem liftVarMap_injective {m n : ℕ} {f : Fin m → Fin n} (hf : Function.Injective f) :
    Function.Injective (liftVarMap f) := by
  intro a b
  refine Fin.cases ?_ (fun a' => ?_) a
  · refine Fin.cases (fun _ => rfl) (fun b' hab => ?_) b
    simp only [liftVarMap, Fin.cons_zero, Fin.cons_succ] at hab
    exact absurd hab.symm (Fin.succ_ne_zero _)
  · refine Fin.cases (fun hab => ?_) (fun b' hab => ?_) b
    · simp only [liftVarMap, Fin.cons_zero, Fin.cons_succ] at hab
      exact absurd hab (Fin.succ_ne_zero _)
    · simp only [liftVarMap, Fin.cons_succ] at hab
      exact congrArg Fin.succ (hf (Fin.succ_injective _ hab))

theorem comp_liftVarMap {m n : ℕ} (f : Fin m → Fin n) (b : Bool) (env : Fin n → Bool) :
    (Fin.cons b env) ∘ liftVarMap f = Fin.cons b (env ∘ f) := by
  funext i
  refine Fin.cases ?_ ?_ i <;> simp [liftVarMap]

/-- Rename free variables in a `LinearPrenex` formula. -/
def LinearPrenex.map : ∀ {m n : ℕ}, (Fin m → Fin n) → LinearPrenex m → LinearPrenex n
  | _, _, f, .matrix body => .matrix (body.map f)
  | _, _, f, .forallQ p => .forallQ (p.map (liftVarMap f))
  | _, _, f, .existsQ p => .existsQ (p.map (liftVarMap f))

theorem LinearPrenex.eval_map :
    ∀ {m n : ℕ} (f : Fin m → Fin n) (p : LinearPrenex m) (env : Fin n → Bool),
      (p.map f).eval env = p.eval (env ∘ f)
  | _, _, f, .matrix body, env => MuxFormula.eval_map f body env
  | _, _, f, .forallQ p, env => by
    simp only [LinearPrenex.map, LinearPrenex.eval,
      LinearPrenex.eval_map (liftVarMap f) p, comp_liftVarMap]
  | _, _, f, .existsQ p, env => by
    simp only [LinearPrenex.map, LinearPrenex.eval,
      LinearPrenex.eval_map (liftVarMap f) p, comp_liftVarMap]

theorem LinearPrenex.depth_map :
    ∀ {m n : ℕ} (f : Fin m → Fin n) (p : LinearPrenex m),
      (p.map f).depth = p.depth
  | _, _, _, .matrix _ => rfl
  | _, _, f, .forallQ p => by simp [LinearPrenex.map, LinearPrenex.depth, depth_map (liftVarMap f) p]
  | _, _, f, .existsQ p => by simp [LinearPrenex.map, LinearPrenex.depth, depth_map (liftVarMap f) p]

/-- Free variable `i` does not occur in `p`. -/
def LinearPrenex.NoVar : ∀ {n : ℕ}, Fin n → LinearPrenex n → Prop
  | _, i, .matrix body => body.NoVar i
  | _, i, .forallQ p => p.NoVar i.succ
  | _, i, .existsQ p => p.NoVar i.succ

/-- Structural well-formedness of a `LinearPrenex` formula. -/
def LinearPrenex.WellFormed : ∀ {n : ℕ}, LinearPrenex n → Prop
  | _, .matrix body => body.WellFormed
  | _, .forallQ p => p.WellFormed
  | _, .existsQ p => p.WellFormed

theorem LinearPrenex.noVar_map_of_forall :
    ∀ {m n : ℕ} (f : Fin m → Fin n) (i : Fin n) (_h : ∀ j : Fin m, f j ≠ i)
      (p : LinearPrenex m), (p.map f).NoVar i
  | _, _, f, i, h, .matrix body => MuxFormula.noVar_map_of_forall f i h body
  | _, _, f, i, h, .forallQ p => by
    refine LinearPrenex.noVar_map_of_forall (liftVarMap f) i.succ ?_ p
    intro j
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp only [liftVarMap, Fin.cons_zero]
      exact (Fin.succ_ne_zero i).symm
    · simp [liftVarMap, h j']
  | _, _, f, i, h, .existsQ p => by
    refine LinearPrenex.noVar_map_of_forall (liftVarMap f) i.succ ?_ p
    intro j
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp only [liftVarMap, Fin.cons_zero]
      exact (Fin.succ_ne_zero i).symm
    · simp [liftVarMap, h j']

theorem LinearPrenex.noVar_map_of_injective :
    ∀ {m n : ℕ} (f : Fin m → Fin n) (_hf : Function.Injective f) {i : Fin m}
      {p : LinearPrenex m}, p.NoVar i → (p.map f).NoVar (f i)
  | _, _, f, hf, _, .matrix body, h => MuxFormula.noVar_map_of_injective f hf h
  | _, _, f, hf, i, .forallQ p, h => by
    have h' := LinearPrenex.noVar_map_of_injective (liftVarMap f) (liftVarMap_injective hf)
      (i := i.succ) h
    simpa [LinearPrenex.map, LinearPrenex.NoVar, liftVarMap] using h'
  | _, _, f, hf, i, .existsQ p, h => by
    have h' := LinearPrenex.noVar_map_of_injective (liftVarMap f) (liftVarMap_injective hf)
      (i := i.succ) h
    simpa [LinearPrenex.map, LinearPrenex.NoVar, liftVarMap] using h'

theorem LinearPrenex.wellFormed_map :
    ∀ {m n : ℕ} (f : Fin m → Fin n) (_hf : Function.Injective f) {p : LinearPrenex m},
      p.WellFormed → (p.map f).WellFormed
  | _, _, f, hf, .matrix _, h => MuxFormula.wellFormed_map f hf h
  | _, _, f, hf, .forallQ _, h =>
    LinearPrenex.wellFormed_map (liftVarMap f) (liftVarMap_injective hf) h
  | _, _, f, hf, .existsQ _, h =>
    LinearPrenex.wellFormed_map (liftVarMap f) (liftVarMap_injective hf) h

/-- Negate a `LinearPrenex` formula by flipping all quantifiers and negating the matrix. -/
def LinearPrenex.notLP : ∀ {n : ℕ}, LinearPrenex n → LinearPrenex n
  | _, .matrix body => .matrix (.not body)
  | _, .forallQ p => .existsQ p.notLP
  | _, .existsQ p => .forallQ p.notLP

theorem LinearPrenex.eval_notLP :
    ∀ {n : ℕ} (p : LinearPrenex n) (env : Fin n → Bool),
      p.notLP.eval env = !p.eval env
  | _, .matrix _, _ => rfl
  | _, .forallQ p, env => by
    simp [LinearPrenex.notLP, LinearPrenex.eval, eval_notLP p]
  | _, .existsQ p, env => by
    simp [LinearPrenex.notLP, LinearPrenex.eval, eval_notLP p]

theorem LinearPrenex.depth_notLP :
    ∀ {n : ℕ} (p : LinearPrenex n), p.notLP.depth = p.depth
  | _, .matrix _ => rfl
  | _, .forallQ p => by simp [LinearPrenex.notLP, LinearPrenex.depth, depth_notLP p]
  | _, .existsQ p => by simp [LinearPrenex.notLP, LinearPrenex.depth, depth_notLP p]

theorem LinearPrenex.wellFormed_notLP :
    ∀ {n : ℕ} {p : LinearPrenex n}, p.WellFormed → p.notLP.WellFormed
  | _, .matrix _, h => h
  | _, .forallQ p, h => wellFormed_notLP (p := p) h
  | _, .existsQ p, h => wellFormed_notLP (p := p) h

/-- Pull quantifiers of `p₀` and `p₁` outside a multiplexer selected by variable `sel`. -/
def LinearPrenex.muxLP {n : ℕ} (sel : Fin n) (p₀ p₁ : LinearPrenex n) : LinearPrenex n :=
  match p₀, p₁ with
  | .forallQ p₀', p₁ => .forallQ (muxLP sel.succ p₀' (p₁.map Fin.succ))
  | .existsQ p₀', p₁ => .existsQ (muxLP sel.succ p₀' (p₁.map Fin.succ))
  | .matrix m₀, .forallQ p₁' => .forallQ (muxLP sel.succ (.matrix (m₀.map Fin.succ)) p₁')
  | .matrix m₀, .existsQ p₁' => .existsQ (muxLP sel.succ (.matrix (m₀.map Fin.succ)) p₁')
  | .matrix m₀, .matrix m₁ => .matrix (.mux sel m₀ m₁)
termination_by p₀.depth + p₁.depth
decreasing_by all_goals simp [LinearPrenex.depth, LinearPrenex.depth_map]

theorem LinearPrenex.eval_muxLP {n : ℕ} (sel : Fin n) (p₀ p₁ : LinearPrenex n)
    (env : Fin n → Bool) :
    (muxLP sel p₀ p₁).eval env = if env sel then p₁.eval env else p₀.eval env := by
  have hcomp : ∀ b : Bool, Fin.cons b env ∘ Fin.succ = env := fun b => by
    funext i; simp
  match p₀, p₁ with
  | .forallQ p₀', p₁ =>
    rw [muxLP]
    simp only [LinearPrenex.eval, eval_muxLP sel.succ p₀' (p₁.map Fin.succ),
      LinearPrenex.eval_map, Fin.cons_succ, hcomp]
    cases env sel <;> simp
  | .existsQ p₀', p₁ =>
    rw [muxLP]
    simp only [LinearPrenex.eval, eval_muxLP sel.succ p₀' (p₁.map Fin.succ),
      LinearPrenex.eval_map, Fin.cons_succ, hcomp]
    cases env sel <;> simp
  | .matrix m₀, .forallQ p₁' =>
    rw [muxLP]
    simp only [LinearPrenex.eval, eval_muxLP sel.succ (.matrix (m₀.map Fin.succ)) p₁',
      MuxFormula.eval_map, Fin.cons_succ, hcomp]
    cases env sel <;> simp
  | .matrix m₀, .existsQ p₁' =>
    rw [muxLP]
    simp only [LinearPrenex.eval, eval_muxLP sel.succ (.matrix (m₀.map Fin.succ)) p₁',
      MuxFormula.eval_map, Fin.cons_succ, hcomp]
    cases env sel <;> simp
  | .matrix m₀, .matrix m₁ =>
    rw [muxLP]; rfl
termination_by p₀.depth + p₁.depth
decreasing_by all_goals simp [LinearPrenex.depth, LinearPrenex.depth_map]

theorem LinearPrenex.depth_muxLP {n : ℕ} (sel : Fin n) (p₀ p₁ : LinearPrenex n) :
    (muxLP sel p₀ p₁).depth = p₀.depth + p₁.depth := by
  match p₀, p₁ with
  | .forallQ p₀', p₁ =>
    rw [muxLP]
    simp only [LinearPrenex.depth, depth_muxLP sel.succ p₀' (p₁.map Fin.succ),
      LinearPrenex.depth_map]
    omega
  | .existsQ p₀', p₁ =>
    rw [muxLP]
    simp only [LinearPrenex.depth, depth_muxLP sel.succ p₀' (p₁.map Fin.succ),
      LinearPrenex.depth_map]
    omega
  | .matrix m₀, .forallQ p₁' =>
    rw [muxLP]
    simp only [LinearPrenex.depth, depth_muxLP sel.succ (.matrix (m₀.map Fin.succ)) p₁']
    omega
  | .matrix m₀, .existsQ p₁' =>
    rw [muxLP]
    simp only [LinearPrenex.depth, depth_muxLP sel.succ (.matrix (m₀.map Fin.succ)) p₁']
    omega
  | .matrix m₀, .matrix m₁ =>
    rw [muxLP]; rfl
termination_by p₀.depth + p₁.depth
decreasing_by all_goals simp [LinearPrenex.depth, LinearPrenex.depth_map]

theorem LinearPrenex.wellFormed_muxLP {n : ℕ} (sel : Fin n) {p₀ p₁ : LinearPrenex n}
    (h0 : p₀.NoVar sel) (h1 : p₁.NoVar sel) (wf0 : p₀.WellFormed) (wf1 : p₁.WellFormed) :
    (muxLP sel p₀ p₁).WellFormed := by
  match p₀, p₁ with
  | .forallQ p₀', p₁ =>
    rw [muxLP]
    exact wellFormed_muxLP sel.succ h0
      (LinearPrenex.noVar_map_of_injective Fin.succ (Fin.succ_injective _) h1)
      wf0
      (LinearPrenex.wellFormed_map Fin.succ (Fin.succ_injective _) wf1)
  | .existsQ p₀', p₁ =>
    rw [muxLP]
    exact wellFormed_muxLP sel.succ h0
      (LinearPrenex.noVar_map_of_injective Fin.succ (Fin.succ_injective _) h1)
      wf0
      (LinearPrenex.wellFormed_map Fin.succ (Fin.succ_injective _) wf1)
  | .matrix m₀, .forallQ p₁' =>
    rw [muxLP]
    exact wellFormed_muxLP sel.succ (p₀ := .matrix (m₀.map Fin.succ))
      (MuxFormula.noVar_map_of_injective Fin.succ (Fin.succ_injective _) h0)
      h1
      (MuxFormula.wellFormed_map Fin.succ (Fin.succ_injective _) wf0)
      wf1
  | .matrix m₀, .existsQ p₁' =>
    rw [muxLP]
    exact wellFormed_muxLP sel.succ (p₀ := .matrix (m₀.map Fin.succ))
      (MuxFormula.noVar_map_of_injective Fin.succ (Fin.succ_injective _) h0)
      h1
      (MuxFormula.wellFormed_map Fin.succ (Fin.succ_injective _) wf0)
      wf1
  | .matrix m₀, .matrix m₁ =>
    rw [muxLP]
    exact ⟨h0, h1, wf0, wf1⟩
termination_by p₀.depth + p₁.depth
decreasing_by all_goals simp [LinearPrenex.depth, LinearPrenex.depth_map]

/-- Compile any `QBF n` into an equivalent well-formed `LinearPrenex n` formula using selector
quantifiers (`φ ∧ ψ ↔ ∀ b, if b then ψ else φ` and `φ ∨ ψ ↔ ∃ b, if b then ψ else φ`) so that
the quantifier-free matrix is strictly multilinear (`degreeOf ≤ 1`). -/
def QBF.toLinearPrenex : ∀ {n : ℕ}, QBF n → LinearPrenex n
  | _, .const b => .matrix (.const b)
  | _, .var i => .matrix (.var i)
  | _, .not φ => φ.toLinearPrenex.notLP
  | _, .and φ ψ =>
    .forallQ (LinearPrenex.muxLP 0 (φ.toLinearPrenex.map Fin.succ) (ψ.toLinearPrenex.map Fin.succ))
  | _, .or φ ψ =>
    .existsQ (LinearPrenex.muxLP 0 (φ.toLinearPrenex.map Fin.succ) (ψ.toLinearPrenex.map Fin.succ))
  | _, .forallQ φ => .forallQ φ.toLinearPrenex
  | _, .existsQ φ => .existsQ φ.toLinearPrenex

/-- Exact semantic preservation of `QBF.toLinearPrenex`. -/
theorem QBF.toLinearPrenex_eval :
    ∀ {n : ℕ} (φ : QBF n) (env : Fin n → Bool),
      φ.toLinearPrenex.eval env = φ.eval env
  | _, .const _, _ => rfl
  | _, .var _, _ => rfl
  | _, .not φ, env => by
    simp [QBF.toLinearPrenex, LinearPrenex.eval_notLP, toLinearPrenex_eval φ, QBF.eval]
  | _, .and φ ψ, env => by
    simp only [QBF.toLinearPrenex, LinearPrenex.eval, LinearPrenex.eval_muxLP,
      LinearPrenex.eval_map, Fin.cons_zero, Bool.false_eq_true, ↓reduceIte, QBF.eval]
    have hcomp : ∀ b : Bool, Fin.cons b env ∘ Fin.succ = env := fun b => by
      funext i; simp
    simp only [hcomp, toLinearPrenex_eval φ, toLinearPrenex_eval ψ]
  | _, .or φ ψ, env => by
    simp only [QBF.toLinearPrenex, LinearPrenex.eval, LinearPrenex.eval_muxLP,
      LinearPrenex.eval_map, Fin.cons_zero, Bool.false_eq_true, ↓reduceIte, QBF.eval]
    have hcomp : ∀ b : Bool, Fin.cons b env ∘ Fin.succ = env := fun b => by
      funext i; simp
    simp only [hcomp, toLinearPrenex_eval φ, toLinearPrenex_eval ψ]
  | _, .forallQ φ, env => by
    simp [QBF.toLinearPrenex, LinearPrenex.eval, toLinearPrenex_eval φ, QBF.eval]
  | _, .existsQ φ, env => by
    simp [QBF.toLinearPrenex, LinearPrenex.eval, toLinearPrenex_eval φ, QBF.eval]

/-- `QBF.toLinearPrenex` always produces a well-formed `LinearPrenex` formula. -/
theorem QBF.toLinearPrenex_wellFormed :
    ∀ {n : ℕ} (φ : QBF n), φ.toLinearPrenex.WellFormed
  | _, .const _ => trivial
  | _, .var _ => trivial
  | _, .not φ => LinearPrenex.wellFormed_notLP (toLinearPrenex_wellFormed φ)
  | _, .and φ ψ =>
    LinearPrenex.wellFormed_muxLP 0
      (LinearPrenex.noVar_map_of_forall Fin.succ 0 (fun j => Fin.succ_ne_zero j) _)
      (LinearPrenex.noVar_map_of_forall Fin.succ 0 (fun j => Fin.succ_ne_zero j) _)
      (LinearPrenex.wellFormed_map Fin.succ (Fin.succ_injective _) (toLinearPrenex_wellFormed φ))
      (LinearPrenex.wellFormed_map Fin.succ (Fin.succ_injective _) (toLinearPrenex_wellFormed ψ))
  | _, .or φ ψ =>
    LinearPrenex.wellFormed_muxLP 0
      (LinearPrenex.noVar_map_of_forall Fin.succ 0 (fun j => Fin.succ_ne_zero j) _)
      (LinearPrenex.noVar_map_of_forall Fin.succ 0 (fun j => Fin.succ_ne_zero j) _)
      (LinearPrenex.wellFormed_map Fin.succ (Fin.succ_injective _) (toLinearPrenex_wellFormed φ))
      (LinearPrenex.wellFormed_map Fin.succ (Fin.succ_injective _) (toLinearPrenex_wellFormed ψ))
  | _, .forallQ φ => toLinearPrenex_wellFormed φ
  | _, .existsQ φ => toLinearPrenex_wellFormed φ

/-- Quantifier depth of `φ.toLinearPrenex` is bounded linearly by `φ.size`. -/
theorem QBF.toLinearPrenex_depth_le_size :
    ∀ {n : ℕ} (φ : QBF n), φ.toLinearPrenex.depth ≤ φ.size
  | _, .const _ => by simp [QBF.toLinearPrenex, LinearPrenex.depth, QBF.size]
  | _, .var _ => by simp [QBF.toLinearPrenex, LinearPrenex.depth, QBF.size]
  | _, .not φ => by
    simp only [QBF.toLinearPrenex, LinearPrenex.depth_notLP, QBF.size]
    have := toLinearPrenex_depth_le_size φ
    omega
  | _, .and φ ψ => by
    simp only [QBF.toLinearPrenex, LinearPrenex.depth, LinearPrenex.depth_muxLP,
      LinearPrenex.depth_map, QBF.size]
    have h1 := toLinearPrenex_depth_le_size φ
    have h2 := toLinearPrenex_depth_le_size ψ
    omega
  | _, .or φ ψ => by
    simp only [QBF.toLinearPrenex, LinearPrenex.depth, LinearPrenex.depth_muxLP,
      LinearPrenex.depth_map, QBF.size]
    have h1 := toLinearPrenex_depth_le_size φ
    have h2 := toLinearPrenex_depth_le_size ψ
    omega
  | _, .forallQ φ => by
    simp only [QBF.toLinearPrenex, LinearPrenex.depth, QBF.size]
    have := toLinearPrenex_depth_le_size φ
    omega
  | _, .existsQ φ => by
    simp only [QBF.toLinearPrenex, LinearPrenex.depth, QBF.size]
    have := toLinearPrenex_depth_le_size φ
    omega

/-- Flat representation of a closed prenex formula: `m` quantifiers (with `qs 0` innermost and
`qs (m - 1)` outermost) over a `MuxFormula m`. -/
structure FlatPrenex where
  m : ℕ
  qs : Fin m → Quantifier
  body : MuxFormula m

/-- Auxiliary extractor peeling quantifiers off `LinearPrenex n` into a `FlatPrenex`. -/
def LinearPrenex.extractAux : ∀ {n : ℕ}, (Fin n → Quantifier) → LinearPrenex n → FlatPrenex
  | n, acc, .matrix body => ⟨n, acc, body⟩
  | _, acc, .forallQ p => extractAux (Fin.cons .all acc) p
  | _, acc, .existsQ p => extractAux (Fin.cons .ex acc) p

/-- Extract a closed `LinearPrenex 0` into a `FlatPrenex`. -/
def LinearPrenex.extract (p : LinearPrenex 0) : FlatPrenex :=
  extractAux Fin.elim0 p

/-- Evaluate the first `k` (innermost) quantifiers of a `FlatPrenex` on an assignment `a`. -/
def evalQuantifiers {m : ℕ} (qs : Fin m → Quantifier) (body : MuxFormula m) :
    (k : ℕ) → k ≤ m → (Fin m → Bool) → Bool
  | 0, _, a => body.eval a
  | k + 1, hk, a =>
    let v0 := evalQuantifiers qs body k (Nat.le_of_succ_le hk)
      (Function.update a ⟨k, hk⟩ false)
    let v1 := evalQuantifiers qs body k (Nat.le_of_succ_le hk)
      (Function.update a ⟨k, hk⟩ true)
    match qs ⟨k, hk⟩ with
    | .all => v0 && v1
    | .ex => v0 || v1

theorem LinearPrenex.extractAux_m :
    ∀ {n : ℕ} (acc : Fin n → Quantifier) (p : LinearPrenex n),
      (extractAux acc p).m = n + p.depth
  | _, _, .matrix _ => by simp [extractAux, depth]
  | n, acc, .forallQ p => by
    simp only [extractAux, depth, extractAux_m (Fin.cons .all acc) p]
    omega
  | n, acc, .existsQ p => by
    simp only [extractAux, depth, extractAux_m (Fin.cons .ex acc) p]
    omega

theorem LinearPrenex.extractAux_wellFormed :
    ∀ {n : ℕ} (acc : Fin n → Quantifier) {p : LinearPrenex n},
      p.WellFormed → (extractAux acc p).body.WellFormed
  | _, _, .matrix _, h => h
  | _, acc, .forallQ _, h => extractAux_wellFormed (Fin.cons .all acc) h
  | _, acc, .existsQ _, h => extractAux_wellFormed (Fin.cons .ex acc) h

theorem LinearPrenex.extractAux_qs_high :
    ∀ {n : ℕ} (acc : Fin n → Quantifier) (p : LinearPrenex n) (i : Fin n)
      (hi : i.1 + p.depth < (extractAux acc p).m),
      (extractAux acc p).qs ⟨i.1 + p.depth, hi⟩ = acc i
  | _, acc, .matrix _, i, _ => by simp [extractAux, depth]
  | n, acc, .forallQ p, i, hi => by
    have hhi : i.succ.1 + p.depth < (extractAux (Fin.cons .all acc) p).m := by
      simp only [extractAux, depth, Fin.val_succ] at hi ⊢
      omega
    have hstep := extractAux_qs_high (Fin.cons .all acc) p i.succ hhi
    have heq : (⟨i.1 + (LinearPrenex.forallQ p).depth, hi⟩ :
          Fin (extractAux (Fin.cons .all acc) p).m) =
        ⟨i.succ.1 + p.depth, hhi⟩ := by
      ext; simp [depth, Fin.val_succ]; omega
    simpa [extractAux, heq] using hstep
  | n, acc, .existsQ p, i, hi => by
    have hhi : i.succ.1 + p.depth < (extractAux (Fin.cons .ex acc) p).m := by
      simp only [extractAux, depth, Fin.val_succ] at hi ⊢
      omega
    have hstep := extractAux_qs_high (Fin.cons .ex acc) p i.succ hhi
    have heq : (⟨i.1 + (LinearPrenex.existsQ p).depth, hi⟩ :
          Fin (extractAux (Fin.cons .ex acc) p).m) =
        ⟨i.succ.1 + p.depth, hhi⟩ := by
      ext; simp [depth, Fin.val_succ]; omega
    simpa [extractAux, heq] using hstep

theorem LinearPrenex.extractAux_eval :
    ∀ {n : ℕ} (acc : Fin n → Quantifier) (p : LinearPrenex n)
      (hk : p.depth ≤ (extractAux acc p).m)
      (a : Fin (extractAux acc p).m → Bool) (env : Fin n → Bool)
      (_hmatch : ∀ (i : Fin n) (hi : i.1 + p.depth < (extractAux acc p).m),
        a ⟨i.1 + p.depth, hi⟩ = env i),
      evalQuantifiers (extractAux acc p).qs (extractAux acc p).body p.depth hk a = p.eval env
  | _, acc, .matrix body, _, a, env, hmatch => by
    simp only [extractAux, depth, evalQuantifiers, eval]
    congr 1
    funext i
    exact hmatch i i.2
  | n, acc, .forallQ p, hk, a, env, hmatch => by
    simp only [depth, evalQuantifiers, eval]
    have hqs : (extractAux acc (.forallQ p)).qs ⟨p.depth, hk⟩ = .all := by
      have h := extractAux_qs_high (Fin.cons .all acc) p 0 (by
        simpa [extractAux, depth] using hk)
      have heq : (⟨p.depth, hk⟩ : Fin (extractAux acc (.forallQ p)).m) =
          ⟨(0 : Fin (n + 1)).1 + p.depth, by simpa [extractAux, depth] using hk⟩ := by
        ext; simp
      simpa [extractAux, heq] using h
    rw [hqs]
    have hbranch : ∀ b : Bool,
        evalQuantifiers (extractAux acc (.forallQ p)).qs (extractAux acc (.forallQ p)).body
          p.depth (Nat.le_of_succ_le hk) (Function.update a ⟨p.depth, hk⟩ b) =
        p.eval (Fin.cons b env) := by
      intro b
      let a' : Fin (extractAux (Fin.cons .all acc) p).m → Bool := a
      let idx : Fin (extractAux (Fin.cons .all acc) p).m := ⟨p.depth, hk⟩
      refine extractAux_eval (Fin.cons .all acc) p (Nat.le_of_succ_le hk)
        (Function.update a' idx b) (Fin.cons b env) ?_
      intro i hi
      revert hi
      refine Fin.cases (fun hi => ?_) (fun i' hi => ?_) i
      · have heq : (⟨(0 : Fin (n + 1)).1 + p.depth, hi⟩ :
            Fin (extractAux (Fin.cons .all acc) p).m) = idx := by ext; simp [idx]
        rw [heq, Function.update_self]
        rfl
      · have hne : (⟨i'.succ.1 + p.depth, hi⟩ :
            Fin (extractAux (Fin.cons .all acc) p).m) ≠ idx := by
          intro h; have := congrArg Fin.val h; simp [idx, Fin.val_succ] at this
        rw [Function.update_of_ne hne]
        have hi' : i'.1 + (LinearPrenex.forallQ p).depth < (extractAux acc (.forallQ p)).m := by
          simp only [extractAux, depth, Fin.val_succ] at hi ⊢; omega
        have heq : (⟨i'.succ.1 + p.depth, hi⟩ : Fin (extractAux acc (.forallQ p)).m) =
            ⟨i'.1 + (LinearPrenex.forallQ p).depth, hi'⟩ := by
          ext; simp [depth, Fin.val_succ]; omega
        change a ⟨i'.succ.1 + p.depth, hi⟩ = _
        rw [heq, hmatch i' hi']
        simp
    rw [hbranch false, hbranch true]
  | n, acc, .existsQ p, hk, a, env, hmatch => by
    simp only [depth, evalQuantifiers, eval]
    have hqs : (extractAux acc (.existsQ p)).qs ⟨p.depth, hk⟩ = .ex := by
      have h := extractAux_qs_high (Fin.cons .ex acc) p 0 (by
        simpa [extractAux, depth] using hk)
      have heq : (⟨p.depth, hk⟩ : Fin (extractAux acc (.existsQ p)).m) =
          ⟨(0 : Fin (n + 1)).1 + p.depth, by simpa [extractAux, depth] using hk⟩ := by
        ext; simp
      simpa [extractAux, heq] using h
    rw [hqs]
    have hbranch : ∀ b : Bool,
        evalQuantifiers (extractAux acc (.existsQ p)).qs (extractAux acc (.existsQ p)).body
          p.depth (Nat.le_of_succ_le hk) (Function.update a ⟨p.depth, hk⟩ b) =
        p.eval (Fin.cons b env) := by
      intro b
      let a' : Fin (extractAux (Fin.cons .ex acc) p).m → Bool := a
      let idx : Fin (extractAux (Fin.cons .ex acc) p).m := ⟨p.depth, hk⟩
      refine extractAux_eval (Fin.cons .ex acc) p (Nat.le_of_succ_le hk)
        (Function.update a' idx b) (Fin.cons b env) ?_
      intro i hi
      revert hi
      refine Fin.cases (fun hi => ?_) (fun i' hi => ?_) i
      · have heq : (⟨(0 : Fin (n + 1)).1 + p.depth, hi⟩ :
            Fin (extractAux (Fin.cons .ex acc) p).m) = idx := by ext; simp [idx]
        rw [heq, Function.update_self]
        rfl
      · have hne : (⟨i'.succ.1 + p.depth, hi⟩ :
            Fin (extractAux (Fin.cons .ex acc) p).m) ≠ idx := by
          intro h; have := congrArg Fin.val h; simp [idx, Fin.val_succ] at this
        rw [Function.update_of_ne hne]
        have hi' : i'.1 + (LinearPrenex.existsQ p).depth < (extractAux acc (.existsQ p)).m := by
          simp only [extractAux, depth, Fin.val_succ] at hi ⊢; omega
        have heq : (⟨i'.succ.1 + p.depth, hi⟩ : Fin (extractAux acc (.existsQ p)).m) =
            ⟨i'.1 + (LinearPrenex.existsQ p).depth, hi'⟩ := by
          ext; simp [depth, Fin.val_succ]; omega
        change a ⟨i'.succ.1 + p.depth, hi⟩ = _
        rw [heq, hmatch i' hi']
        simp
    rw [hbranch false, hbranch true]

/-- Compile a closed `φ : QBF 0` directly to a `FlatPrenex`. -/
def QBF.toFlatPrenex (φ : QBF 0) : FlatPrenex :=
  φ.toLinearPrenex.extract

theorem QBF.toFlatPrenex_m_le_size (φ : QBF 0) :
    φ.toFlatPrenex.m ≤ φ.size := by
  unfold QBF.toFlatPrenex LinearPrenex.extract
  rw [LinearPrenex.extractAux_m, Nat.zero_add]
  exact φ.toLinearPrenex_depth_le_size

theorem QBF.toFlatPrenex_wellFormed (φ : QBF 0) :
    φ.toFlatPrenex.body.WellFormed :=
  LinearPrenex.extractAux_wellFormed Fin.elim0 φ.toLinearPrenex_wellFormed

theorem QBF.toFlatPrenex_eval (φ : QBF 0) (a : Fin φ.toFlatPrenex.m → Bool) :
    evalQuantifiers φ.toFlatPrenex.qs φ.toFlatPrenex.body φ.toFlatPrenex.m le_rfl a =
      φ.eval Fin.elim0 := by
  unfold QBF.toFlatPrenex LinearPrenex.extract
  have hm : (LinearPrenex.extractAux Fin.elim0 φ.toLinearPrenex).m = φ.toLinearPrenex.depth := by
    rw [LinearPrenex.extractAux_m, Nat.zero_add]
  have h := LinearPrenex.extractAux_eval Fin.elim0 φ.toLinearPrenex (le_of_eq hm.symm) a Fin.elim0
    (fun i => Fin.elim0 i)
  have hcast :
      evalQuantifiers (LinearPrenex.extractAux Fin.elim0 φ.toLinearPrenex).qs
        (LinearPrenex.extractAux Fin.elim0 φ.toLinearPrenex).body
        (LinearPrenex.extractAux Fin.elim0 φ.toLinearPrenex).m le_rfl a =
      evalQuantifiers (LinearPrenex.extractAux Fin.elim0 φ.toLinearPrenex).qs
        (LinearPrenex.extractAux Fin.elim0 φ.toLinearPrenex).body
        φ.toLinearPrenex.depth (le_of_eq hm.symm) a := by
    generalize_proofs h1 h2
    congr 1
  rw [hcast, h, φ.toLinearPrenex_eval]

/-! ## Section 2: Shamir's Linearization Operator `L_{x_i}` and Degree-Reduction Invariant -/

/-- Substitute a constant `c : R` for variable `i` in `P : MvPolynomial (Fin n) R`. -/
noncomputable def substVar {R : Type*} [CommRing R] {n : ℕ}
    (i : Fin n) (c : R) (P : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  MvPolynomial.aeval (fun j : Fin n => if j = i then MvPolynomial.C c else MvPolynomial.X j) P

/-- Restrict `P : MvPolynomial (Fin n) R` to a univariate polynomial in variable `i` by fixing
every other coordinate `j ≠ i` to `a j`. -/
noncomputable def restrictToVar {R : Type*} [CommRing R] {n : ℕ}
    (P : MvPolynomial (Fin n) R) (a : Fin n → R) (i : Fin n) : Polynomial R :=
  MvPolynomial.aeval (fun j : Fin n => if j = i then Polynomial.X else Polynomial.C (a j)) P

theorem eval_substVar {R : Type*} [CommRing R] {n : ℕ}
    (i : Fin n) (c : R) (P : MvPolynomial (Fin n) R) (a : Fin n → R) :
    MvPolynomial.eval a (substVar i c P) = MvPolynomial.eval (Function.update a i c) P := by
  unfold substVar
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p j ihp =>
    by_cases h : j = i
    · subst h; simp [ihp]
    · simp [h, ihp]

theorem eval_restrictToVar {R : Type*} [CommRing R] {n : ℕ}
    (P : MvPolynomial (Fin n) R) (a : Fin n → R) (i : Fin n) (x : R) :
    (restrictToVar P a i).eval x = MvPolynomial.eval (Function.update a i x) P := by
  unfold restrictToVar
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q ihp ihq => simp [map_add, Polynomial.eval_add, ihp, ihq]
  | mul_X p j ihp =>
    by_cases h : j = i
    · subst h; simp [Polynomial.eval_mul, ihp]
    · simp [h, Polynomial.eval_mul, ihp]

theorem degreeOf_substVar_self {R : Type*} [CommRing R] {n : ℕ}
    (i : Fin n) (c : R) (P : MvPolynomial (Fin n) R) :
    (substVar i c P).degreeOf i = 0 := by
  unfold substVar
  induction P using MvPolynomial.induction_on with
  | C r => simp [MvPolynomial.degreeOf_C]
  | add p q ihp ihq =>
    have hle : ((MvPolynomial.aeval (fun j => if j = i then MvPolynomial.C c else MvPolynomial.X j) p) +
        (MvPolynomial.aeval (fun j => if j = i then MvPolynomial.C c else MvPolynomial.X j) q)).degreeOf i ≤ 0 :=
      (MvPolynomial.degreeOf_add_le i _ _).trans (by simp [ihp, ihq])
    simpa [map_add] using Nat.eq_zero_of_le_zero hle
  | mul_X p j ihp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    by_cases h : j = i
    · subst h
      simp only [↓reduceIte]
      have hle : ((MvPolynomial.aeval (fun k => if k = j then MvPolynomial.C c else MvPolynomial.X k) p) *
          MvPolynomial.C c).degreeOf j ≤ 0 :=
        (MvPolynomial.degreeOf_mul_le j _ _).trans (by rw [ihp, MvPolynomial.degreeOf_C])
      exact Nat.eq_zero_of_le_zero hle
    · simp only [h, ↓reduceIte]
      have hle : ((MvPolynomial.aeval (fun k => if k = i then MvPolynomial.C c else MvPolynomial.X k) p) *
          MvPolynomial.X j).degreeOf i ≤ 0 :=
        (MvPolynomial.degreeOf_mul_le i _ _).trans
          (by rw [ihp, MvPolynomial.degreeOf_X_of_ne (R := R) (Ne.symm h)])
      exact Nat.eq_zero_of_le_zero hle

theorem substVar_monomial {R : Type*} [CommRing R] {n : ℕ}
    (i : Fin n) (c : R) (m : Fin n →₀ ℕ) (r : R) :
    substVar i c (MvPolynomial.monomial m r) =
      MvPolynomial.monomial (m.erase i) (r * c ^ m i) := by
  unfold substVar
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  rw [Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (by simp)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [↓reduceIte, ← map_pow]
  have hprod :
      ∏ j ∈ Finset.univ.erase i,
          (if j = i then MvPolynomial.C c else MvPolynomial.X j) ^ m j =
        ∏ j ∈ Finset.univ.erase i, (MvPolynomial.X j : MvPolynomial (Fin n) R) ^ m j := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [hne]
  rw [hprod]
  rw [MvPolynomial.monomial_eq, map_mul, map_pow]
  rw [Finsupp.prod_of_support_subset (m.erase i) (Finset.subset_univ _) _ (by simp)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [Finsupp.erase_same, pow_zero, one_mul]
  have hprod2 :
      ∏ j ∈ Finset.univ.erase i, (MvPolynomial.X j : MvPolynomial (Fin n) R) ^ (m.erase i) j =
        ∏ j ∈ Finset.univ.erase i, (MvPolynomial.X j : MvPolynomial (Fin n) R) ^ m j := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finsupp.erase_ne (Finset.mem_erase.mp hj).1]
  rw [hprod2]
  ring

theorem degreeOf_monomial_le {σ R : Type*} [DecidableEq σ] [CommRing R]
    (j : σ) (m : σ →₀ ℕ) (r : R) :
    (MvPolynomial.monomial m r).degreeOf j ≤ m j := by
  rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff]
  intro s hs
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hs
  split_ifs at hs with h
  · subst h; exact le_rfl
  · exact absurd rfl hs

theorem degreeOf_substVar_of_ne {R : Type*} [CommRing R] {n : ℕ}
    {i j : Fin n} (hne : j ≠ i) (c : R) (P : MvPolynomial (Fin n) R) :
    (substVar i c P).degreeOf j ≤ P.degreeOf j := by
  conv_lhs => rw [P.as_sum]
  unfold substVar
  rw [map_sum]
  refine (MvPolynomial.degreeOf_sum_le j _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro m hm
  change (substVar i c (MvPolynomial.monomial m (MvPolynomial.coeff m P))).degreeOf j ≤ _
  rw [substVar_monomial]
  refine (degreeOf_monomial_le j (m.erase i) _).trans ?_
  rw [Finsupp.erase_ne hne]
  rw [MvPolynomial.degreeOf_eq_sup]
  exact Finset.le_sup (f := fun s : Fin n →₀ ℕ => s j) hm

theorem restrictToVar_monomial {R : Type*} [CommRing R] {n : ℕ}
    (a : Fin n → R) (i : Fin n) (m : Fin n →₀ ℕ) (r : R) :
    restrictToVar (MvPolynomial.monomial m r) a i =
      Polynomial.C (r * ∏ j ∈ Finset.univ.erase i, a j ^ m j) * Polynomial.X ^ m i := by
  unfold restrictToVar
  rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
  rw [Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (by simp)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [↓reduceIte]
  have hprod :
      ∏ j ∈ Finset.univ.erase i,
          (if j = i then Polynomial.X else Polynomial.C (a j)) ^ m j =
        Polynomial.C (∏ j ∈ Finset.univ.erase i, a j ^ m j) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [hne]
  rw [hprod, map_mul]
  ring

theorem natDegree_restrictToVar_le {R : Type*} [CommRing R] {n : ℕ}
    (P : MvPolynomial (Fin n) R) (a : Fin n → R) (i : Fin n) :
    (restrictToVar P a i).natDegree ≤ P.degreeOf i := by
  conv_lhs => rw [P.as_sum]
  unfold restrictToVar
  rw [map_sum]
  refine (Polynomial.natDegree_sum_le P.support _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun m hm => ?_⟩
  change (restrictToVar (MvPolynomial.monomial m (MvPolynomial.coeff m P)) a i).natDegree ≤ _
  rw [restrictToVar_monomial]
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  rw [MvPolynomial.degreeOf_eq_sup]
  exact Finset.le_sup (f := fun s : Fin n →₀ ℕ => s i) hm

/-- Elementary algebraic operators for Shamir's protocol over `Fin n`:
- `sum i`: Boolean sum $\sum_{x_i \in \{0,1\}} P$
- `prod i`: Boolean product $\prod_{x_i \in \{0,1\}} P$ (universal quantifier `∀ x_i`)
- `orOp i`: Boolean `{0,1}`-preserving disjunction $P(0) + P(1) - P(0) P(1)$ (existential `∃ x_i`)
- `lin i`: Shamir's linearization operator $L_{x_i} P = (1 - x_i) P(0) + x_i P(1)$ -/
inductive ArithOp (n : ℕ) : Type
  | sum (i : Fin n) : ArithOp n
  | prod (i : Fin n) : ArithOp n
  | orOp (i : Fin n) : ArithOp n
  | lin (i : Fin n) : ArithOp n
  deriving DecidableEq, Repr

/-- The variable acted upon by an `ArithOp`. -/
def ArithOp.var {n : ℕ} : ArithOp n → Fin n
  | .sum i => i
  | .prod i => i
  | .orOp i => i
  | .lin i => i

/-- The verifier's round consistency equation `combine (a i) (g 0) (g 1) = claim`. -/
def ArithOp.combine {R : Type*} [CommRing R] {n : ℕ} : ArithOp n → R → R → R → R
  | .sum _, _, v0, v1 => v0 + v1
  | .prod _, _, v0, v1 => v0 * v1
  | .orOp _, _, v0, v1 => v0 + v1 - v0 * v1
  | .lin _, cur, v0, v1 => (1 - cur) * v0 + cur * v1

/-- Apply a single `ArithOp` to a multivariate polynomial. -/
noncomputable def applyOp {R : Type*} [CommRing R] {n : ℕ}
    (op : ArithOp n) (P : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  match op with
  | .sum i => substVar i 0 P + substVar i 1 P
  | .prod i => substVar i 0 P * substVar i 1 P
  | .orOp i => substVar i 0 P + substVar i 1 P - substVar i 0 P * substVar i 1 P
  | .lin i => (1 - MvPolynomial.X i) * substVar i 0 P + MvPolynomial.X i * substVar i 1 P

/-- Apply a list of `ArithOp`s (head is outermost, applied last) to a base polynomial `P₀`. -/
noncomputable def evalOps {R : Type*} [CommRing R] {n : ℕ} :
    List (ArithOp n) → MvPolynomial (Fin n) R → MvPolynomial (Fin n) R
  | [], P₀ => P₀
  | op :: ops, P₀ => applyOp op (evalOps ops P₀)

/-- Unified evaluation identity: `(applyOp op P).eval a` equals `op.combine` applied to the
endpoints `g(0), g(1)` of `g = restrictToVar P a op.var`. -/
theorem eval_applyOp {R : Type*} [CommRing R] {n : ℕ}
    (op : ArithOp n) (P : MvPolynomial (Fin n) R) (a : Fin n → R) :
    MvPolynomial.eval a (applyOp op P) =
      op.combine (a op.var)
        ((restrictToVar P a op.var).eval 0)
        ((restrictToVar P a op.var).eval 1) := by
  cases op with
  | sum i =>
    simp [applyOp, ArithOp.combine, ArithOp.var, eval_substVar, eval_restrictToVar]
  | prod i =>
    simp [applyOp, ArithOp.combine, ArithOp.var, eval_substVar, eval_restrictToVar]
  | orOp i =>
    simp [applyOp, ArithOp.combine, ArithOp.var, eval_substVar, eval_restrictToVar]
  | lin i =>
    simp [applyOp, ArithOp.combine, ArithOp.var, eval_substVar, eval_restrictToVar]

/-- **Shamir's Boolean-Cube Invariance Theorem (`lin_eval_bool`)**:
For every Boolean assignment `a ∈ {0, 1}^n`, Shamir's linearization operator `L_{x_i}` leaves the
polynomial's evaluation unchanged: `(L_{x_i} P)(a) = P(a)`. -/
theorem lin_eval_bool {R : Type*} [CommRing R] {n : ℕ}
    (i : Fin n) (P : MvPolynomial (Fin n) R) (a : Fin n → Bool) :
    MvPolynomial.eval (boolVecToRing R a) (applyOp (.lin i) P) =
      MvPolynomial.eval (boolVecToRing R a) P := by
  rw [eval_applyOp]
  simp only [ArithOp.combine, ArithOp.var, eval_restrictToVar]
  cases ha : a i
  · have hupd : Function.update (boolVecToRing R a) i 0 = boolVecToRing R a := by
      funext j
      by_cases h : j = i
      · subst h; simp [boolVecToRing, ha]
      · simp [h]
    simp [boolVecToRing, ha, hupd]
  · have hupd : Function.update (boolVecToRing R a) i 1 = boolVecToRing R a := by
      funext j
      by_cases h : j = i
      · subst h; simp [boolVecToRing, ha]
      · simp [h]
    simp [boolVecToRing, ha, hupd]

/-! ### Degree Transformation Lemmas for `sum`, `prod`, `orOp`, and `lin` -/

theorem degreeOf_applyOp_sum {R : Type*} [CommRing R] {n : ℕ}
    (i j : Fin n) (P : MvPolynomial (Fin n) R) :
    (applyOp (.sum i) P).degreeOf j ≤ if j = i then 0 else P.degreeOf j := by
  unfold applyOp
  refine (MvPolynomial.degreeOf_add_le j _ _).trans (max_le ?_ ?_)
  · split_ifs with h
    · subst h; rw [degreeOf_substVar_self]
    · exact degreeOf_substVar_of_ne h 0 P
  · split_ifs with h
    · subst h; rw [degreeOf_substVar_self]
    · exact degreeOf_substVar_of_ne h 1 P

theorem degreeOf_applyOp_prod {R : Type*} [CommRing R] {n : ℕ}
    (i j : Fin n) (P : MvPolynomial (Fin n) R) :
    (applyOp (.prod i) P).degreeOf j ≤ if j = i then 0 else 2 * P.degreeOf j := by
  unfold applyOp
  refine (MvPolynomial.degreeOf_mul_le j _ _).trans ?_
  split_ifs with h
  · subst h; simp [degreeOf_substVar_self]
  · have h0 := degreeOf_substVar_of_ne h 0 P
    have h1 := degreeOf_substVar_of_ne h 1 P
    omega

theorem degreeOf_applyOp_orOp {R : Type*} [CommRing R] {n : ℕ}
    (i j : Fin n) (P : MvPolynomial (Fin n) R) :
    (applyOp (.orOp i) P).degreeOf j ≤ if j = i then 0 else 2 * P.degreeOf j := by
  unfold applyOp
  refine (degreeOf_sub_le j _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.degreeOf_add_le j _ _).trans (max_le ?_ ?_)
    · split_ifs with h
      · subst h; simp [degreeOf_substVar_self]
      · have h0 := degreeOf_substVar_of_ne h 0 P; omega
    · split_ifs with h
      · subst h; simp [degreeOf_substVar_self]
      · have h1 := degreeOf_substVar_of_ne h 1 P; omega
  · refine (MvPolynomial.degreeOf_mul_le j _ _).trans ?_
    split_ifs with h
    · subst h; simp [degreeOf_substVar_self]
    · have h0 := degreeOf_substVar_of_ne h 0 P
      have h1 := degreeOf_substVar_of_ne h 1 P
      omega

/-- **Shamir's Degree-Reduction Property (`degreeOf_applyOp_lin_self`)**:
`L_{x_i}` reduces the individual degree in `x_i` to at most `1`, regardless of the original degree! -/
theorem degreeOf_applyOp_lin_self {R : Type*} [CommRing R] {n : ℕ}
    (i : Fin n) (P : MvPolynomial (Fin n) R) :
    (applyOp (.lin i) P).degreeOf i ≤ 1 := by
  unfold applyOp
  refine (MvPolynomial.degreeOf_add_le i _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.degreeOf_mul_le i _ _).trans ?_
    rw [degreeOf_substVar_self, add_zero]
    exact (degreeOf_sub_le i 1 (MvPolynomial.X i)).trans
      (by simp [MvPolynomial.degreeOf_one, degreeOf_X_le_one])
  · refine (MvPolynomial.degreeOf_mul_le i _ _).trans ?_
    rw [degreeOf_substVar_self, add_zero]
    exact degreeOf_X_le_one i i

/-- `L_{x_i}` never increases the individual degree of any other variable `j ≠ i`. -/
theorem degreeOf_applyOp_lin_of_ne {R : Type*} [CommRing R] {n : ℕ}
    {i j : Fin n} (hne : j ≠ i) (P : MvPolynomial (Fin n) R) :
    (applyOp (.lin i) P).degreeOf j ≤ P.degreeOf j := by
  unfold applyOp
  have hx : (MvPolynomial.X i : MvPolynomial (Fin n) R).degreeOf j = 0 :=
    MvPolynomial.degreeOf_X_of_ne (R := R) hne
  have h1x : ((1 : MvPolynomial (Fin n) R) - MvPolynomial.X i).degreeOf j = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_sub_le j 1 (MvPolynomial.X i)).trans
      (by simp [MvPolynomial.degreeOf_one, hx]))
  refine (MvPolynomial.degreeOf_add_le j _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.degreeOf_mul_le j _ _).trans ?_
    rw [h1x, zero_add]
    exact degreeOf_substVar_of_ne hne 0 P
  · refine (MvPolynomial.degreeOf_mul_le j _ _).trans ?_
    rw [hx, zero_add]
    exact degreeOf_substVar_of_ne hne 1 P

/-- Every step in the operator sequence `ops` encounters an intermediate polynomial whose degree in
the active variable `op.var` is bounded by `≤ d`. -/
def StepDegLe {R : Type*} [CommRing R] {n : ℕ} (d : ℕ) :
    List (ArithOp n) → MvPolynomial (Fin n) R → Prop
  | [], _ => True
  | op :: ops, P₀ => (evalOps ops P₀).degreeOf op.var ≤ d ∧ StepDegLe d ops P₀

/-- Map a `Quantifier` to its exact `{0, 1}`-preserving `ArithOp`. -/
def quantToOp {m : ℕ} (q : Quantifier) (i : Fin m) : ArithOp m :=
  match q with
  | .all => .prod i
  | .ex => .orOp i

/-- Append `lin` operators for variables `k + 1, k + 2, ..., t - 1` (with `t` outermost) on top of
an existing operator list `acc`. -/
def addLinUpTo {m : ℕ} (k : ℕ) : (t : ℕ) → t ≤ m → List (ArithOp m) → List (ArithOp m)
  | 0, _, acc => acc
  | t + 1, ht, acc =>
    if k < t then
      ArithOp.lin ⟨t, ht⟩ :: addLinUpTo k t (Nat.le_of_succ_le ht) acc
    else
      acc

/-- Construct Shamir's linearized operator list for the first `k` quantifiers (`0, ..., k - 1`) of
`qs : Fin m → Quantifier`, inserting `lin` for all outer variables `k + 1, ..., m - 1` after each
quantifier `k`. -/
def shamirOps {m : ℕ} (qs : Fin m → Quantifier) : (k : ℕ) → k ≤ m → List (ArithOp m)
  | 0, _ => []
  | k + 1, hk =>
    addLinUpTo k m le_rfl (quantToOp (qs ⟨k, hk⟩) ⟨k, hk⟩ :: shamirOps qs k (Nat.le_of_succ_le hk))

theorem addLinUpTo_length {m : ℕ} (k : ℕ) :
    ∀ (t : ℕ) (ht : t ≤ m) (acc : List (ArithOp m)),
      (addLinUpTo k t ht acc).length = acc.length + (t - (k + 1))
  | 0, _, acc => by simp [addLinUpTo]
  | t + 1, ht, acc => by
    unfold addLinUpTo
    split_ifs with h
    · simp only [List.length_cons, addLinUpTo_length k t (Nat.le_of_succ_le ht) acc]
      omega
    · have : t + 1 - (k + 1) = 0 := by omega
      simp [this]

/-- **Exact Quadratic Operator-Count Formula (`shamirOps_length`)**:
Linearizing `m` quantifiers yields exactly `m * (m + 1) / 2` total operators (i.e., `O(m²)`). -/
theorem shamirOps_length_aux {m : ℕ} (qs : Fin m → Quantifier) :
    ∀ (k : ℕ) (hk : k ≤ m),
      2 * (shamirOps qs k hk).length = k * (2 * m + 1 - k)
  | 0, _ => by simp [shamirOps]
  | k + 1, hk => by
    simp only [shamirOps, addLinUpTo_length, List.length_cons]
    have ih := shamirOps_length_aux qs k (Nat.le_of_succ_le hk)
    have h1 : 2 * m + 1 - (k + 1) = 2 * m - k := by omega
    have h2 : 2 * m + 1 - k = (2 * m - k) + 1 := by omega
    rw [h1]
    zify [hk, (by omega : k ≤ 2 * m), (by omega : k + 1 ≤ m), (by omega : k ≤ 2 * m + 1)] at ih ⊢
    linarith

theorem shamirOps_length {m : ℕ} (qs : Fin m → Quantifier) :
    2 * (shamirOps qs m le_rfl).length = m * (m + 1) := by
  have h := shamirOps_length_aux qs m le_rfl
  have hsub : 2 * m + 1 - m = m + 1 := by omega
  rwa [hsub] at h

theorem shamirOps_length_le_sq {m : ℕ} (qs : Fin m → Quantifier) :
    (shamirOps qs m le_rfl).length ≤ m * m := by
  have h := shamirOps_length qs
  rcases m with _ | m'
  · simp [shamirOps]
  · nlinarith

/-- Degree invariant after `k` linearized quantifiers: variables `< k` are eliminated (degree `0`)
and variables `≥ k` are multilinear (degree `≤ 1`). -/
def DegBound {R : Type*} [CommRing R] {m : ℕ} (k : ℕ) (P : MvPolynomial (Fin m) R) : Prop :=
  ∀ i : Fin m, (i.1 < k → P.degreeOf i = 0) ∧ (k ≤ i.1 → P.degreeOf i ≤ 1)

/-- Intermediate degree invariant during the `lin` sweep after quantifier `k`:
variables `≤ k` have degree `0`, variables in `(k, t)` are back to degree `≤ 1`, and variables
`≥ t` have degree `≤ 2`. -/
def LinSweepInv {R : Type*} [CommRing R] {m : ℕ} (k t : ℕ) (P : MvPolynomial (Fin m) R) : Prop :=
  ∀ i : Fin m,
    (i.1 ≤ k → P.degreeOf i = 0) ∧
    (k < i.1 ∧ i.1 < t → P.degreeOf i ≤ 1) ∧
    (t ≤ i.1 → P.degreeOf i ≤ 2)

theorem addLinUpTo_inv {R : Type*} [CommRing R] {m : ℕ} (P₀ : MvPolynomial (Fin m) R)
    (k : ℕ) (acc : List (ArithOp m)) (hstep : StepDegLe 2 acc P₀)
    (hinit : LinSweepInv k (k + 1) (evalOps acc P₀)) :
    ∀ (t : ℕ) (ht : t ≤ m), k < t →
      StepDegLe 2 (addLinUpTo k t ht acc) P₀ ∧
      LinSweepInv k t (evalOps (addLinUpTo k t ht acc) P₀)
  | 0, _, hkt => absurd hkt (Nat.not_lt_zero k)
  | t + 1, ht, hkt => by
    unfold addLinUpTo
    by_cases h : k < t
    · simp only [h, ↓reduceIte]
      obtain ⟨hstep_prev, hinv_prev⟩ := addLinUpTo_inv P₀ k acc hstep hinit t
        (Nat.le_of_succ_le ht) h
      set Q := evalOps (addLinUpTo k t (Nat.le_of_succ_le ht) acc) P₀
      have hdeg_t : Q.degreeOf ⟨t, ht⟩ ≤ 2 := (hinv_prev ⟨t, ht⟩).2.2 le_rfl
      refine ⟨⟨hdeg_t, hstep_prev⟩, ?_⟩
      intro i
      refine ⟨?_, ?_, ?_⟩
      · intro hik
        have hne : i ≠ ⟨t, ht⟩ := by
          intro heq; subst heq; simp at hik; omega
        have hle := (degreeOf_applyOp_lin_of_ne hne Q).trans
          (le_of_eq ((hinv_prev i).1 hik))
        exact Nat.eq_zero_of_le_zero hle
      · rintro ⟨hki, hit⟩
        by_cases heq : i = ⟨t, ht⟩
        · subst heq
          exact degreeOf_applyOp_lin_self ⟨t, ht⟩ Q
        · have hit' : i.1 < t := by
            have hval : i.1 ≠ t := fun hv => heq (Fin.ext hv)
            omega
          exact (degreeOf_applyOp_lin_of_ne heq Q).trans ((hinv_prev i).2.1 ⟨hki, hit'⟩)
      · intro hti
        have hne : i ≠ ⟨t, ht⟩ := by
          intro heq; subst heq; simp at hti
        exact (degreeOf_applyOp_lin_of_ne hne Q).trans ((hinv_prev i).2.2 (by omega))
    · simp only [h, ↓reduceIte]
      have hteq : t + 1 = k + 1 := by omega
      rw [hteq]
      exact ⟨hstep, hinit⟩

/-- **Shamir's Degree-Reduction Invariant (`shamirOps_stepDegLe_aux`)**:
Starting from any multilinear base polynomial `P₀` (`∀ i, P₀.degreeOf i ≤ 1`), every single step
in `shamirOps qs k hk` maintains individual degree `≤ 2` and restores multilinearity (`≤ 1`) after
each quantifier's linearization block. -/
theorem shamirOps_stepDegLe_aux {R : Type*} [CommRing R] {m : ℕ}
    (qs : Fin m → Quantifier) (P₀ : MvPolynomial (Fin m) R)
    (hP₀ : ∀ i : Fin m, P₀.degreeOf i ≤ 1) :
    ∀ (k : ℕ) (hk : k ≤ m),
      StepDegLe 2 (shamirOps qs k hk) P₀ ∧ DegBound k (evalOps (shamirOps qs k hk) P₀)
  | 0, _ => by
    refine ⟨trivial, fun i => ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => hP₀ i⟩⟩
  | k + 1, hk => by
    obtain ⟨hstep_prev, hdeg_prev⟩ := shamirOps_stepDegLe_aux qs P₀ hP₀ k (Nat.le_of_succ_le hk)
    set prevOps := shamirOps qs k (Nat.le_of_succ_le hk)
    set Q := evalOps prevOps P₀
    set qop := quantToOp (qs ⟨k, hk⟩) ⟨k, hk⟩
    have hqop_var : qop.var = ⟨k, hk⟩ := by
      cases hq : qs ⟨k, hk⟩ <;> simp [qop, quantToOp, hq, ArithOp.var]
    have hdeg_k : Q.degreeOf qop.var ≤ 2 := by
      rw [hqop_var]
      exact ((hdeg_prev ⟨k, hk⟩).2 le_rfl).trans (by decide)
    have hstep_q : StepDegLe 2 (qop :: prevOps) P₀ := ⟨hdeg_k, hstep_prev⟩
    have hq_deg : ∀ i : Fin m,
        (applyOp qop Q).degreeOf i ≤ if i = ⟨k, hk⟩ then 0 else 2 * Q.degreeOf i := by
      intro i
      cases hq : qs ⟨k, hk⟩
      · simpa [qop, quantToOp, hq] using degreeOf_applyOp_prod ⟨k, hk⟩ i Q
      · simpa [qop, quantToOp, hq] using degreeOf_applyOp_orOp ⟨k, hk⟩ i Q
    have hinit : LinSweepInv k (k + 1) (evalOps (qop :: prevOps) P₀) := by
      intro i
      have hi : (evalOps (qop :: prevOps) P₀).degreeOf i ≤
          if i = ⟨k, hk⟩ then 0 else 2 * Q.degreeOf i := hq_deg i
      refine ⟨?_, ?_, ?_⟩
      · intro hik
        by_cases heq : i = ⟨k, hk⟩
        · simp only [heq, ↓reduceIte] at hi
          exact Nat.eq_zero_of_le_zero (by simpa [heq] using hi)
        · simp only [heq, ↓reduceIte] at hi
          have hilt : i.1 < k := by
            have hv : i.1 ≠ k := fun h => heq (Fin.ext h)
            omega
          rw [(hdeg_prev i).1 hilt, mul_zero] at hi
          exact Nat.eq_zero_of_le_zero hi
      · rintro ⟨h1, h2⟩; omega
      · intro hki
        have hne : i ≠ ⟨k, hk⟩ := by
          intro heq; subst heq; simp at hki
        simp only [hne, ↓reduceIte] at hi
        have hle1 : Q.degreeOf i ≤ 1 := (hdeg_prev i).2 (by omega)
        omega
    obtain ⟨hstep_all, hinv_all⟩ := addLinUpTo_inv P₀ k (qop :: prevOps) hstep_q hinit m le_rfl hk
    refine ⟨hstep_all, ?_⟩
    intro i
    refine ⟨fun hik => (hinv_all i).1 (by omega), fun hki => (hinv_all i).2.1 ⟨by omega, i.2⟩⟩

theorem shamirOps_stepDegLe {R : Type*} [CommRing R] {m : ℕ}
    (qs : Fin m → Quantifier) (P₀ : MvPolynomial (Fin m) R)
    (hP₀ : ∀ i : Fin m, P₀.degreeOf i ≤ 1) :
    StepDegLe 2 (shamirOps qs m le_rfl) P₀ :=
  (shamirOps_stepDegLe_aux qs P₀ hP₀ m le_rfl).1

/-- A polynomial whose individual degree is `0` in every variable is constant across all inputs. -/
theorem eval_eq_of_degreeOf_zero {R : Type*} [CommRing R] {m : ℕ}
    (P : MvPolynomial (Fin m) R) (h0 : ∀ i : Fin m, P.degreeOf i = 0)
    (a b : Fin m → R) :
    MvPolynomial.eval a P = MvPolynomial.eval b P := by
  rw [P.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs0 : s = 0 := by
    ext i
    have hle : s i ≤ P.degreeOf i := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun t : Fin m →₀ ℕ => t i) hs
    rw [h0 i] at hle
    exact Nat.eq_zero_of_le_zero hle
  subst hs0
  simp

theorem addLinUpTo_eval_bool {R : Type*} [CommRing R] {m : ℕ}
    (P₀ : MvPolynomial (Fin m) R) (k : ℕ) (acc : List (ArithOp m)) (a : Fin m → Bool) :
    ∀ (t : ℕ) (ht : t ≤ m),
      MvPolynomial.eval (boolVecToRing R a) (evalOps (addLinUpTo k t ht acc) P₀) =
        MvPolynomial.eval (boolVecToRing R a) (evalOps acc P₀)
  | 0, _ => rfl
  | t + 1, ht => by
    unfold addLinUpTo
    split_ifs with h
    · simp only [evalOps, lin_eval_bool, addLinUpTo_eval_bool P₀ k acc a t (Nat.le_of_succ_le ht)]
    · rfl

/-- Exact Boolean-cube evaluation of `shamirOps`: matches `evalQuantifiers` identically with
values in `{0, 1}`. -/
theorem shamirOps_eval_bool {R : Type*} [CommRing R] {m : ℕ}
    (qs : Fin m → Quantifier) (body : MuxFormula m) :
    ∀ (k : ℕ) (hk : k ≤ m) (a : Fin m → Bool),
      MvPolynomial.eval (boolVecToRing R a) (evalOps (shamirOps qs k hk) (body.arith R)) =
        boolToRing R (evalQuantifiers qs body k hk a)
  | 0, _, a => by
    simpa [shamirOps, evalOps, evalQuantifiers] using MuxFormula.arith_eval_bool R body a
  | k + 1, hk, a => by
    simp only [shamirOps, addLinUpTo_eval_bool, evalOps, evalQuantifiers]
    rw [eval_applyOp]
    cases hq : qs ⟨k, hk⟩
    · simp only [quantToOp, ArithOp.combine, ArithOp.var, eval_restrictToVar]
      have h0 := shamirOps_eval_bool (R := R) qs body k (Nat.le_of_succ_le hk)
        (Function.update a ⟨k, hk⟩ false)
      have h1 := shamirOps_eval_bool (R := R) qs body k (Nat.le_of_succ_le hk)
        (Function.update a ⟨k, hk⟩ true)
      rw [boolVecToRing_update, boolToRing_false] at h0
      rw [boolVecToRing_update, boolToRing_true] at h1
      rw [h0, h1, boolToRing_and]
    · simp only [quantToOp, ArithOp.combine, ArithOp.var, eval_restrictToVar]
      have h0 := shamirOps_eval_bool (R := R) qs body k (Nat.le_of_succ_le hk)
        (Function.update a ⟨k, hk⟩ false)
      have h1 := shamirOps_eval_bool (R := R) qs body k (Nat.le_of_succ_le hk)
        (Function.update a ⟨k, hk⟩ true)
      rw [boolVecToRing_update, boolToRing_false] at h0
      rw [boolVecToRing_update, boolToRing_true] at h1
      rw [h0, h1, boolToRing_or]

/-- **Exact Closed-QBF Arithmetization Theorem (`shamirOps_eval_eq_bool`)**:
For any closed `φ : QBF 0` and any initial assignment `a : Fin φ.toFlatPrenex.m → R`, the Shamir
linearized polynomial evaluates to `1 : R` iff `IsTrueQBF φ` and `0 : R` otherwise. -/
theorem shamirOps_eval_eq_bool (R : Type*) [CommRing R] (φ : QBF 0)
    (a : Fin φ.toFlatPrenex.m → R) :
    MvPolynomial.eval a
        (evalOps (shamirOps φ.toFlatPrenex.qs φ.toFlatPrenex.m le_rfl)
          (φ.toFlatPrenex.body.arith R)) =
      boolToRing R (φ.eval Fin.elim0) := by
  have hdeg := (shamirOps_stepDegLe_aux φ.toFlatPrenex.qs (φ.toFlatPrenex.body.arith R)
    (MuxFormula.arith_degreeOf_le_one R φ.toFlatPrenex_wellFormed)
    φ.toFlatPrenex.m le_rfl).2
  have h0 : ∀ i : Fin φ.toFlatPrenex.m,
      (evalOps (shamirOps φ.toFlatPrenex.qs φ.toFlatPrenex.m le_rfl)
        (φ.toFlatPrenex.body.arith R)).degreeOf i = 0 :=
    fun i => (hdeg i).1 i.2
  rw [eval_eq_of_degreeOf_zero _ h0 a (boolVecToRing R (fun _ => false))]
  rw [shamirOps_eval_bool, φ.toFlatPrenex_eval]

/-! ## Section 3: Shamir's Interactive Proof Protocol for `TQBF` (`TQBF ∈ IP`) -/

/-- An `R`-round adaptive prover for Shamir's protocol over a field `F`: at round `i : Fin R`,
given all prior verifier random challenges `Fin i → F`, it outputs a univariate polynomial
`g_i : Polynomial F`. -/
abbrev ShamirProver (F : Type*) [Semiring F] (R : ℕ) :=
  ∀ i : Fin R, (Fin i → F) → Polynomial F

/-- Shift an `(R + 1)`-round adaptive Shamir prover by fixing the first verifier challenge to `c`. -/
def shiftShamirProver {F : Type*} [Semiring F] {R : ℕ}
    (prover : ShamirProver F (R + 1)) (c : F) : ShamirProver F R :=
  fun i prev => prover i.succ (Fin.cons c prev)

/-- Concrete multi-round public-coin verifier for Shamir's protocol over any finite field `F`,
handling `sum`, `prod`, `orOp`, and `lin` rounds uniformly:
- At round `op :: ops`, the prover sends a univariate polynomial `g` of degree `≤ d`.
- The verifier checks `g.natDegree ≤ d` and the round consistency equation:
  - `sum i`:  `g(0) + g(1) = claim`
  - `prod i`: `g(0) * g(1) = claim`
  - `orOp i`: `g(0) + g(1) - g(0) * g(1) = claim`
  - `lin i`:  `(1 - a i) * g(0) + (a i) * g(1) = claim`
- The verifier then draws random challenge `r₀ = r 0`, updates coordinate `op.var` to `r₀` and
  the claim to `g(r₀)`, and proceeds to the remaining operators `ops`.
- At `[]`, the verifier directly evaluates the base polynomial `P₀` at the final point `a` and
  checks `claim = P₀(a)`. -/
noncomputable def shamirAccepts {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (P₀ : MvPolynomial (Fin n) F) (d : ℕ) :
    ∀ (ops : List (ArithOp n)), (Fin n → F) → F →
      ShamirProver F ops.length → (Fin ops.length → F) → Bool
  | [], a, claim, _, _ =>
    decide (claim = MvPolynomial.eval a P₀)
  | op :: ops, a, claim, prover, r =>
    let g := prover 0 Fin.elim0
    let r₀ := r 0
    decide (g.natDegree ≤ d ∧ op.combine (a op.var) (g.eval 0) (g.eval 1) = claim) &&
      shamirAccepts P₀ d ops
        (Function.update a op.var r₀)
        (g.eval r₀)
        (shiftShamirProver prover r₀)
        (Fin.tail r)

/-- Exact rational acceptance probability of Shamir's verifier over uniformly random coins
`r : Fin ops.length → F`. -/
noncomputable def shamirAcceptProb {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (P₀ : MvPolynomial (Fin n) F) (d : ℕ) (ops : List (ArithOp n))
    (a : Fin n → F) (claim : F) (prover : ShamirProver F ops.length) : ℚ :=
  ((Finset.univ.filter fun r : Fin ops.length → F =>
      shamirAccepts P₀ d ops a claim prover r = true).card : ℚ) /
    (Fintype.card F : ℚ) ^ ops.length

/-- The honest Shamir prover: at each round `op :: ops` with current assignment `a`, it sends
the true univariate restriction `restrictToVar (evalOps ops P₀) a op.var`. -/
noncomputable def honestShamirProver {F : Type*} [Field F] {n : ℕ}
    (P₀ : MvPolynomial (Fin n) F) :
    ∀ (ops : List (ArithOp n)), (Fin n → F) → ShamirProver F ops.length
  | [], _ => fun i => Fin.elim0 i
  | op :: ops, a => fun i prev =>
      Fin.cases (motive := fun k : Fin (ops.length + 1) => (Fin k.1 → F) → Polynomial F)
        (fun _ => restrictToVar (evalOps ops P₀) a op.var)
        (fun j prev' =>
          honestShamirProver P₀ ops
            (Function.update a op.var (prev' ⟨0, Nat.zero_lt_succ j.1⟩))
            j (Fin.tail (n := j.1) prev'))
        i prev

theorem shiftShamirProver_honest {F : Type*} [Field F] {n : ℕ}
    (P₀ : MvPolynomial (Fin n) F) (op : ArithOp n) (ops : List (ArithOp n))
    (a : Fin n → F) (r₀ : F) :
    shiftShamirProver (honestShamirProver P₀ (op :: ops) a) r₀ =
      honestShamirProver P₀ ops (Function.update a op.var r₀) := by
  funext j prev
  simp only [shiftShamirProver, honestShamirProver, Fin.cases_succ]
  rfl

/-- On a valid claim, the honest prover is accepted on EVERY random tape `r`. -/
theorem shamirAccepts_honest {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (P₀ : MvPolynomial (Fin n) F) (d : ℕ) :
    ∀ (ops : List (ArithOp n)) (a : Fin n → F) (claim : F)
      (_hstep : StepDegLe d ops P₀) (_hclaim : claim = MvPolynomial.eval a (evalOps ops P₀))
      (r : Fin ops.length → F),
      shamirAccepts P₀ d ops a claim (honestShamirProver P₀ ops a) r = true
  | [], a, claim, _, hclaim, _ => by
    simp [shamirAccepts, evalOps, hclaim]
  | op :: ops, a, claim, hstep, hclaim, r => by
    simp only [shamirAccepts, Bool.and_eq_true, decide_eq_true_eq]
    have hg : honestShamirProver P₀ (op :: ops) a 0 Fin.elim0 =
        restrictToVar (evalOps ops P₀) a op.var := rfl
    rw [hg, shiftShamirProver_honest]
    refine ⟨⟨(natDegree_restrictToVar_le _ _ _).trans hstep.1, ?_⟩, ?_⟩
    · rw [← eval_applyOp, hclaim]; rfl
    · exact shamirAccepts_honest P₀ d ops (Function.update a op.var (r 0)) _
        hstep.2 (eval_restrictToVar _ _ _ _) (Fin.tail r)

/-- **General Completeness (`shamir_completeness_ops`)**:
If `StepDegLe d ops P₀` and `claim = (evalOps ops P₀).eval a`, the honest prover makes Shamir's
verifier accept with probability `1`. -/
theorem shamir_completeness_ops {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (P₀ : MvPolynomial (Fin n) F) (d : ℕ) (ops : List (ArithOp n))
    (a : Fin n → F) (claim : F) (hstep : StepDegLe d ops P₀)
    (hclaim : claim = MvPolynomial.eval a (evalOps ops P₀)) :
    shamirAcceptProb P₀ d ops a claim (honestShamirProver P₀ ops a) = 1 := by
  unfold shamirAcceptProb
  have huniv : (Finset.univ.filter fun r : Fin ops.length → F =>
      shamirAccepts P₀ d ops a claim (honestShamirProver P₀ ops a) r = true) = Finset.univ := by
    ext r
    simp [shamirAccepts_honest P₀ d ops a claim hstep hclaim r]
  rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have hpos : (Fintype.card F : ℚ) ^ ops.length ≠ 0 := by
    positivity
  exact_mod_cast div_self hpos

/-- **General Soundness — Exact Integer Counting Form (`shamir_soundness_card`)**:
If `StepDegLe d ops P₀` and `claim ≠ (evalOps ops P₀).eval a`, then for EVERY unbounded adaptive
prover `prover`, the number of accepting random tapes satisfies
`|accepted| * |F| ≤ ops.length * d * |F| ^ ops.length`. -/
theorem shamir_soundness_card {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (P₀ : MvPolynomial (Fin n) F) (d : ℕ) :
    ∀ (ops : List (ArithOp n)) (a : Fin n → F) (claim : F)
      (_hstep : StepDegLe d ops P₀) (_hne : claim ≠ MvPolynomial.eval a (evalOps ops P₀))
      (prover : ShamirProver F ops.length),
      (Finset.univ.filter fun r : Fin ops.length → F =>
          shamirAccepts P₀ d ops a claim prover r = true).card * Fintype.card F ≤
        ops.length * d * Fintype.card F ^ ops.length
  | [], a, claim, _, hne, prover => by
    have hempty : (Finset.univ.filter fun r : Fin [].length → F =>
        shamirAccepts P₀ d [] a claim prover r = true) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro r _
      simp only [shamirAccepts, decide_eq_true_eq]
      exact hne
    rw [hempty]
    simp
  | op :: ops, a, claim, hstep, hne, prover => by
    let g : Polynomial F := prover 0 Fin.elim0
    let h : Polynomial F := restrictToVar (evalOps ops P₀) a op.var
    by_cases hok : g.natDegree ≤ d ∧ op.combine (a op.var) (g.eval 0) (g.eval 1) = claim
    · have hg_ne_h : g ≠ h := by
        intro heq
        apply hne
        rw [← hok.2, heq]
        exact (eval_applyOp op (evalOps ops P₀) a).symm
      have hsub_ne : g - h ≠ 0 := sub_ne_zero.mpr hg_ne_h
      have hh_deg : h.natDegree ≤ d := (natDegree_restrictToVar_le _ _ _).trans hstep.1
      have hsub_deg : (g - h).natDegree ≤ d :=
        (Polynomial.natDegree_sub_le g h).trans (max_le hok.1 hh_deg)
      have hcard_eq :
          (Finset.univ.filter fun r : Fin (op :: ops).length → F =>
              shamirAccepts P₀ d (op :: ops) a claim prover r = true).card =
            ∑ r₀ : F, (Finset.univ.filter fun t : Fin ops.length → F =>
              shamirAccepts P₀ d ops (Function.update a op.var r₀) (g.eval r₀)
                (shiftShamirProver prover r₀) t = true).card := by
        rw [card_filter_univ_succ]
        refine Finset.sum_congr rfl fun r₀ _ => ?_
        congr 1
        ext t
        simp [shamirAccepts, g, hok]
      rw [hcard_eq]
      let inner : F → ℕ := fun r₀ =>
        (Finset.univ.filter fun t : Fin ops.length → F =>
          shamirAccepts P₀ d ops (Function.update a op.var r₀) (g.eval r₀)
            (shiftShamirProver prover r₀) t = true).card
      have hsplit :
          ∑ r₀ : F, inner r₀ =
            (∑ r₀ ∈ Finset.univ.filter (fun r₀ : F => g.eval r₀ = h.eval r₀), inner r₀) +
            (∑ r₀ ∈ Finset.univ.filter (fun r₀ : F => ¬ g.eval r₀ = h.eval r₀), inner r₀) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun r₀ : F => g.eval r₀ = h.eval r₀) inner).symm
      rw [hsplit, Nat.add_mul]
      have hbad_card :
          (Finset.univ.filter fun r₀ : F => g.eval r₀ = h.eval r₀).card ≤ d := by
        have hroots :
            (Finset.univ.filter fun r₀ : F => g.eval r₀ = h.eval r₀) =
              (Finset.univ.filter fun r₀ : F => (g - h).eval r₀ = 0) := by
          ext r₀
          simp [Polynomial.eval_sub, sub_eq_zero]
        rw [hroots]
        exact (card_roots_in_finset_le (g - h) hsub_ne Finset.univ).trans hsub_deg
      have hbad_sum :
          (∑ r₀ ∈ Finset.univ.filter (fun r₀ : F => g.eval r₀ = h.eval r₀), inner r₀) *
              Fintype.card F ≤
            d * Fintype.card F ^ (ops.length + 1) := by
        have h1 :
            ∑ r₀ ∈ Finset.univ.filter (fun r₀ : F => g.eval r₀ = h.eval r₀), inner r₀ ≤
              (Finset.univ.filter fun r₀ : F => g.eval r₀ = h.eval r₀).card *
                Fintype.card F ^ ops.length := by
          calc
            ∑ r₀ ∈ Finset.univ.filter (fun r₀ : F => g.eval r₀ = h.eval r₀), inner r₀
                ≤ ∑ _r₀ ∈ Finset.univ.filter (fun r₀ : F => g.eval r₀ = h.eval r₀),
                    Fintype.card F ^ ops.length := by
                  refine Finset.sum_le_sum fun r₀ _ => ?_
                  calc
                    inner r₀ ≤ (Finset.univ : Finset (Fin ops.length → F)).card :=
                      Finset.card_filter_le _ _
                    _ = Fintype.card F ^ ops.length := by simp
            _ = _ := by simp
        calc
          (∑ r₀ ∈ Finset.univ.filter (fun r₀ : F => g.eval r₀ = h.eval r₀), inner r₀) *
              Fintype.card F
              ≤ ((Finset.univ.filter fun r₀ : F => g.eval r₀ = h.eval r₀).card *
                  Fintype.card F ^ ops.length) * Fintype.card F :=
                Nat.mul_le_mul_right _ h1
          _ ≤ (d * Fintype.card F ^ ops.length) * Fintype.card F :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hbad_card)
          _ = d * Fintype.card F ^ (ops.length + 1) := by rw [pow_succ]; ring
      have hgood_sum :
          (∑ r₀ ∈ Finset.univ.filter (fun r₀ : F => ¬ g.eval r₀ = h.eval r₀), inner r₀) *
              Fintype.card F ≤
            ops.length * d * Fintype.card F ^ (ops.length + 1) := by
        rw [Finset.sum_mul]
        have hle_each :
            ∀ r₀ ∈ Finset.univ.filter (fun r₀ : F => ¬ g.eval r₀ = h.eval r₀),
              inner r₀ * Fintype.card F ≤ ops.length * d * Fintype.card F ^ ops.length := by
          intro r₀ hr₀
          rw [Finset.mem_filter] at hr₀
          have hne' : g.eval r₀ ≠ MvPolynomial.eval (Function.update a op.var r₀) (evalOps ops P₀) := by
            rw [← eval_restrictToVar (evalOps ops P₀) a op.var r₀]
            exact hr₀.2
          exact shamir_soundness_card P₀ d ops (Function.update a op.var r₀) (g.eval r₀)
            hstep.2 hne' (shiftShamirProver prover r₀)
        calc
          ∑ r₀ ∈ Finset.univ.filter (fun r₀ : F => ¬ g.eval r₀ = h.eval r₀),
              inner r₀ * Fintype.card F
              ≤ ∑ _r₀ ∈ Finset.univ.filter (fun r₀ : F => ¬ g.eval r₀ = h.eval r₀),
                  ops.length * d * Fintype.card F ^ ops.length := Finset.sum_le_sum hle_each
          _ = (Finset.univ.filter (fun r₀ : F => ¬ g.eval r₀ = h.eval r₀)).card *
                (ops.length * d * Fintype.card F ^ ops.length) := by simp
          _ ≤ Fintype.card F * (ops.length * d * Fintype.card F ^ ops.length) := by
                refine Nat.mul_le_mul_right _ ?_
                calc
                  (Finset.univ.filter (fun r₀ : F => ¬ g.eval r₀ = h.eval r₀)).card
                      ≤ (Finset.univ : Finset F).card := Finset.card_filter_le _ _
                  _ = Fintype.card F := Finset.card_univ
          _ = ops.length * d * Fintype.card F ^ (ops.length + 1) := by rw [pow_succ]; ring
      calc
        (∑ r₀ ∈ Finset.univ.filter (fun r₀ : F => g.eval r₀ = h.eval r₀), inner r₀) *
              Fintype.card F +
            (∑ r₀ ∈ Finset.univ.filter (fun r₀ : F => ¬ g.eval r₀ = h.eval r₀), inner r₀) *
              Fintype.card F
            ≤ d * Fintype.card F ^ (ops.length + 1) +
              ops.length * d * Fintype.card F ^ (ops.length + 1) :=
              Nat.add_le_add hbad_sum hgood_sum
        _ = (ops.length + 1) * d * Fintype.card F ^ (ops.length + 1) := by ring
    · have hempty : (Finset.univ.filter fun r : Fin (op :: ops).length → F =>
          shamirAccepts P₀ d (op :: ops) a claim prover r = true) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro r _
        simp only [shamirAccepts, Bool.and_eq_true, decide_eq_true_eq, not_and]
        intro h1 _
        exact hok h1
      rw [hempty]
      simp

/-- **General Soundness — Rational Probability Form (`shamir_soundness_ops`)**:
If `StepDegLe d ops P₀` and `claim ≠ (evalOps ops P₀).eval a`, then every adaptive prover is
accepted with probability at most `(ops.length * d : ℚ) / Fintype.card F`. -/
theorem shamir_soundness_ops {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (P₀ : MvPolynomial (Fin n) F) (d : ℕ) (ops : List (ArithOp n))
    (a : Fin n → F) (claim : F) (hstep : StepDegLe d ops P₀)
    (hne : claim ≠ MvPolynomial.eval a (evalOps ops P₀))
    (prover : ShamirProver F ops.length) :
    shamirAcceptProb P₀ d ops a claim prover ≤ (ops.length * d : ℚ) / Fintype.card F := by
  unfold shamirAcceptProb
  have hF_pos : (0 : ℚ) < (Fintype.card F : ℚ) := Nat.cast_pos.2 Fintype.card_pos
  have hFn_pos : (0 : ℚ) < (Fintype.card F : ℚ) ^ ops.length := pow_pos hF_pos ops.length
  rw [div_le_div_iff₀ hFn_pos hF_pos]
  have hcard := shamir_soundness_card P₀ d ops a claim hstep hne prover
  exact_mod_cast hcard

/-! ### Specialization of Shamir's Protocol to `TQBF` (`QBF 0`) -/

/-- Shamir's linearized operator sequence for a closed `φ : QBF 0`. -/
def shamirQBF_ops (φ : QBF 0) : List (ArithOp φ.toFlatPrenex.m) :=
  shamirOps φ.toFlatPrenex.qs φ.toFlatPrenex.m le_rfl

/-- Number of interactive rounds `R` in Shamir's protocol for `φ : QBF 0`. -/
abbrev shamirQBF_rounds (φ : QBF 0) : ℕ :=
  (shamirQBF_ops φ).length

theorem shamirQBF_rounds_formula (φ : QBF 0) :
    2 * shamirQBF_rounds φ = φ.toFlatPrenex.m * (φ.toFlatPrenex.m + 1) :=
  shamirOps_length φ.toFlatPrenex.qs

theorem shamirQBF_rounds_le_size_sq (φ : QBF 0) :
    shamirQBF_rounds φ ≤ φ.size * φ.size := by
  calc
    shamirQBF_rounds φ ≤ φ.toFlatPrenex.m * φ.toFlatPrenex.m :=
      shamirOps_length_le_sq φ.toFlatPrenex.qs
    _ ≤ φ.size * φ.size :=
      Nat.mul_le_mul φ.toFlatPrenex_m_le_size φ.toFlatPrenex_m_le_size

theorem shamirQBF_stepDegLe (F : Type*) [CommRing F] (φ : QBF 0) :
    StepDegLe 2 (shamirQBF_ops φ) (φ.toFlatPrenex.body.arith F) :=
  shamirOps_stepDegLe φ.toFlatPrenex.qs (φ.toFlatPrenex.body.arith F)
    (MuxFormula.arith_degreeOf_le_one F φ.toFlatPrenex_wellFormed)

/-- Acceptance probability of Shamir's protocol for `φ : QBF 0` over finite field `F` with
adaptive prover `prover`. -/
noncomputable def shamirQBF_acceptProb (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (φ : QBF 0) (prover : ShamirProver F (shamirQBF_rounds φ)) : ℚ :=
  shamirAcceptProb (φ.toFlatPrenex.body.arith F) 2 (shamirQBF_ops φ) (fun _ => 0) 1 prover

/-- Honest prover for Shamir's `TQBF` protocol on `φ : QBF 0`. -/
noncomputable def shamirQBF_honestProver (F : Type*) [Field F] (φ : QBF 0) :
    ShamirProver F (shamirQBF_rounds φ) :=
  honestShamirProver (φ.toFlatPrenex.body.arith F) (shamirQBF_ops φ) (fun _ => 0)

/-- **Shamir Perfect Completeness (`shamir_completeness`)**:
Over any finite field `F`, if `IsTrueQBF φ`, the honest prover makes Shamir's verifier accept with
exact probability `1`. -/
theorem shamir_completeness (F : Type*) [Field F] [Fintype F] [DecidableEq F] (φ : QBF 0)
    (htrue : IsTrueQBF φ) :
    shamirQBF_acceptProb F φ (shamirQBF_honestProver F φ) = 1 := by
  unfold shamirQBF_acceptProb shamirQBF_honestProver
  refine shamir_completeness_ops (φ.toFlatPrenex.body.arith F) 2 (shamirQBF_ops φ)
    (fun _ => 0) 1 (shamirQBF_stepDegLe F φ) ?_
  rw [shamirQBF_ops, shamirOps_eval_eq_bool]
  simp [IsTrueQBF] at htrue
  simp [htrue]

/-- **Shamir Soundness (`shamir_soundness`)**:
Over any finite field `F`, if `¬ IsTrueQBF φ`, then for EVERY unbounded adaptive prover `prover`,
Shamir's verifier accepts with probability at most `(2 * R : ℚ) / |F|`, where `R = shamirQBF_rounds φ`. -/
theorem shamir_soundness (F : Type*) [Field F] [Fintype F] [DecidableEq F] (φ : QBF 0)
    (hfalse : ¬ IsTrueQBF φ) (prover : ShamirProver F (shamirQBF_rounds φ)) :
    shamirQBF_acceptProb F φ prover ≤ (2 * shamirQBF_rounds φ : ℚ) / Fintype.card F := by
  unfold shamirQBF_acceptProb
  have hne : (1 : F) ≠ MvPolynomial.eval (fun _ => (0 : F))
      (evalOps (shamirQBF_ops φ) (φ.toFlatPrenex.body.arith F)) := by
    rw [shamirQBF_ops, shamirOps_eval_eq_bool]
    have hbf : φ.eval Fin.elim0 = false := by
      cases hv : φ.eval Fin.elim0
      · rfl
      · exact absurd hv hfalse
    simp [hbf]
  have h := shamir_soundness_ops (φ.toFlatPrenex.body.arith F) 2 (shamirQBF_ops φ)
    (fun _ => 0) 1 (shamirQBF_stepDegLe F φ) hne prover
  have hcomm : ((shamirQBF_ops φ).length * (2 : ℕ) : ℚ) = (2 * shamirQBF_rounds φ : ℚ) := by
    simp [shamirQBF_rounds]; ring
  rwa [hcomm] at h

/-- **Shamir Soundness — Exact Integer Counting Form (`shamir_soundness_counting`)**:
For any false QBF `φ` with `1 ≤ R = shamirQBF_rounds φ`, the number of accepting random tapes in
`F^R` is at most `2 * R * |F| ^ (R - 1)`. -/
theorem shamir_soundness_counting (F : Type*) [Field F] [Fintype F] [DecidableEq F] (φ : QBF 0)
    (hfalse : ¬ IsTrueQBF φ) (hR : 1 ≤ shamirQBF_rounds φ)
    (prover : ShamirProver F (shamirQBF_rounds φ)) :
    (Finset.univ.filter fun r : Fin (shamirQBF_rounds φ) → F =>
        shamirAccepts (φ.toFlatPrenex.body.arith F) 2 (shamirQBF_ops φ) (fun _ => 0) 1 prover r =
          true).card ≤
      2 * shamirQBF_rounds φ * Fintype.card F ^ (shamirQBF_rounds φ - 1) := by
  have hne : (1 : F) ≠ MvPolynomial.eval (fun _ => (0 : F))
      (evalOps (shamirQBF_ops φ) (φ.toFlatPrenex.body.arith F)) := by
    rw [shamirQBF_ops, shamirOps_eval_eq_bool]
    have hbf : φ.eval Fin.elim0 = false := by
      cases hv : φ.eval Fin.elim0
      · rfl
      · exact absurd hv hfalse
    simp [hbf]
  have hcard := shamir_soundness_card (φ.toFlatPrenex.body.arith F) 2 (shamirQBF_ops φ)
    (fun _ => 0) 1 (shamirQBF_stepDegLe F φ) hne prover
  have hpow : Fintype.card F ^ shamirQBF_rounds φ =
      Fintype.card F ^ (shamirQBF_rounds φ - 1) * Fintype.card F := by
    conv_lhs => rw [← Nat.sub_add_cancel hR, pow_succ]
  have hcard' :
      (Finset.univ.filter fun r : Fin (shamirQBF_rounds φ) → F =>
          shamirAccepts (φ.toFlatPrenex.body.arith F) 2 (shamirQBF_ops φ) (fun _ => 0) 1 prover r =
            true).card * Fintype.card F ≤
        (2 * shamirQBF_rounds φ * Fintype.card F ^ (shamirQBF_rounds φ - 1)) * Fintype.card F := by
    calc
      (Finset.univ.filter fun r : Fin (shamirQBF_rounds φ) → F =>
          shamirAccepts (φ.toFlatPrenex.body.arith F) 2 (shamirQBF_ops φ) (fun _ => 0) 1 prover r =
            true).card * Fintype.card F
          ≤ shamirQBF_rounds φ * 2 * Fintype.card F ^ shamirQBF_rounds φ := hcard
      _ = (2 * shamirQBF_rounds φ * Fintype.card F ^ (shamirQBF_rounds φ - 1)) * Fintype.card F := by
            rw [hpow]; ring
  exact Nat.le_of_mul_le_mul_right hcard' Fintype.card_pos

/-- **Prime-Field Instantiation (`tqbf_in_IP`)**:
By Bertrand's postulate, for every closed `φ : QBF 0` there exists a prime `p` bounded linearly
in `R = shamirQBF_rounds φ` (specifically `6 * R + 2 < p ≤ 12 * R + 4 ≤ 12 * φ.size ^ 2 + 4`,
so bit-length `O(log |φ|)`) such that over `ZMod p`, Shamir's `R`-round protocol achieves:
- **Perfect Completeness (`1`)** when `IsTrueQBF φ`,
- **Soundness (`≤ 1 / 3`)** against every unbounded adaptive prover when `¬ IsTrueQBF φ`. -/
theorem tqbf_in_IP (φ : QBF 0) :
    ∃ p : ℕ, ∃ (_hp : Fact p.Prime),
      6 * shamirQBF_rounds φ + 2 < p ∧
      p ≤ 12 * shamirQBF_rounds φ + 4 ∧
      p ≤ 12 * φ.size * φ.size + 4 ∧
      (IsTrueQBF φ →
        shamirQBF_acceptProb (ZMod p) φ (shamirQBF_honestProver (ZMod p) φ) = 1) ∧
      (¬ IsTrueQBF φ →
        ∀ prover : ShamirProver (ZMod p) (shamirQBF_rounds φ),
          shamirQBF_acceptProb (ZMod p) φ prover ≤ 1 / 3) := by
  let N : ℕ := 6 * shamirQBF_rounds φ + 2
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul N (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hleR : p ≤ 12 * shamirQBF_rounds φ + 4 := by omega
  refine ⟨p, ⟨hp⟩, hgt, hleR, ?_, ?_, ?_⟩
  · have hR := shamirQBF_rounds_le_size_sq φ
    calc
      p ≤ 12 * shamirQBF_rounds φ + 4 := hleR
      _ ≤ 12 * (φ.size * φ.size) + 4 := Nat.add_le_add_right (Nat.mul_le_mul_left 12 hR) 4
      _ = 12 * φ.size * φ.size + 4 := by ring
  · intro htrue
    exact shamir_completeness (ZMod p) φ htrue
  · intro hfalse prover
    have hsound := shamir_soundness (ZMod p) φ hfalse prover
    rw [ZMod.card p] at hsound
    refine hsound.trans ?_
    have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.2 hp.pos
    rw [div_le_div_iff₀ hp_pos (by norm_num : (0 : ℚ) < 3)]
    have h6 : (6 * shamirQBF_rounds φ : ℚ) ≤ (p : ℚ) := by
      exact_mod_cast (by omega : 6 * shamirQBF_rounds φ ≤ p)
    linarith

/-! ### Public-Coin Verifier Wrapper for Shamir's Protocol -/

/-- Shamir's verifier packaged as a `PublicCoinVerifier` over the finite message type
`BoundedPolyMsg F d` (univariate polynomials of degree `≤ d`, plus `none` for degree violations). -/
noncomputable def shamirPublicCoinVerifier {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (P₀ : MvPolynomial (Fin n) F) (d : ℕ) :
    ∀ (ops : List (ArithOp n)), (Fin n → F) → F →
      PublicCoinVerifier F (BoundedPolyMsg F d) ops.length
  | [], a, claim => fun _ _ => decide (claim = MvPolynomial.eval a P₀)
  | op :: ops, a, claim => fun ms r =>
      let g := decodePolyMsg d (ms 0)
      let r₀ := r 0
      decide (g.natDegree ≤ d ∧ op.combine (a op.var) (g.eval 0) (g.eval 1) = claim) &&
        shamirPublicCoinVerifier P₀ d ops (Function.update a op.var r₀) (g.eval r₀)
          (Fin.tail ms) (Fin.tail r)

theorem shamirAccepts_eq_publicCoin_encode {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (P₀ : MvPolynomial (Fin n) F) (d : ℕ) :
    ∀ (ops : List (ArithOp n)) (a : Fin n → F) (claim : F)
      (prover : ShamirProver F ops.length) (r : Fin ops.length → F),
      shamirAccepts P₀ d ops a claim prover r =
        shamirPublicCoinVerifier P₀ d ops a claim
          (proverTranscript (fun i prev => encodePolyMsg d (prover i prev)) r) r
  | [], _, _, _, _ => rfl
  | op :: ops, a, claim, prover, r => by
    simp only [shamirAccepts, shamirPublicCoinVerifier]
    have h0 : proverTranscript (fun i prev => encodePolyMsg d (prover i prev)) r 0 =
        encodePolyMsg d (prover 0 Fin.elim0) := by
      simp [proverTranscript, prefixChallenges_zero]
    rw [h0]
    by_cases hdeg : (prover 0 Fin.elim0).natDegree ≤ d
    · rw [decodePolyMsg_encodePolyMsg hdeg]
      congr 1
      have htail :
          Fin.tail (proverTranscript (fun i prev => encodePolyMsg d (prover i prev)) r) =
            proverTranscript (fun i prev => encodePolyMsg d (shiftShamirProver prover (r 0) i prev))
              (Fin.tail r) := by
        funext j
        simp [Fin.tail, proverTranscript, shiftShamirProver, prefixChallenges_succ]
      have hrec := shamirAccepts_eq_publicCoin_encode P₀ d ops
        (Function.update a op.var (r 0))
        ((prover 0 Fin.elim0).eval (r 0))
        (shiftShamirProver prover (r 0))
        (Fin.tail r)
      exact hrec.trans (congrFun (congrArg
        (shamirPublicCoinVerifier P₀ d ops (Function.update a op.var (r 0))
          ((prover 0 Fin.elim0).eval (r 0))) htail.symm) (Fin.tail r))
    · have hnone : encodePolyMsg d (prover 0 Fin.elim0) = none := by
        simp [encodePolyMsg, hdeg]
      rw [hnone]
      have hgt : ¬ (decodePolyMsg d (none : BoundedPolyMsg F d)).natDegree ≤ d := by
        rw [decodePolyMsg_none_natDegree]; omega
      simp [hdeg, hgt]

theorem shamirPublicCoin_eq_accepts_decode {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (P₀ : MvPolynomial (Fin n) F) (d : ℕ) :
    ∀ (ops : List (ArithOp n)) (a : Fin n → F) (claim : F)
      (prover : PublicCoinProver F (BoundedPolyMsg F d) ops.length) (r : Fin ops.length → F),
      shamirPublicCoinVerifier P₀ d ops a claim (proverTranscript prover r) r =
        shamirAccepts P₀ d ops a claim (fun i prev => decodePolyMsg d (prover i prev)) r
  | [], _, _, _, _ => rfl
  | op :: ops, a, claim, prover, r => by
    simp only [shamirPublicCoinVerifier, shamirAccepts]
    have h0 : proverTranscript prover r 0 = prover 0 Fin.elim0 := by
      simp [proverTranscript, prefixChallenges_zero]
    have htail :
        Fin.tail (proverTranscript prover r) =
          proverTranscript (shiftPublicCoinProver prover (r 0)) (Fin.tail r) := by
      funext j
      simp [Fin.tail, proverTranscript, shiftPublicCoinProver, prefixChallenges_succ]
    rw [h0, htail, shamirPublicCoin_eq_accepts_decode P₀ d ops _ _ _ (Fin.tail r)]
    rfl

/-- The `PublicCoinVerifier` for Shamir's `TQBF` protocol on `φ : QBF 0` over finite field `F`. -/
noncomputable def shamirQBFVerifier (F : Type*) [Field F] [DecidableEq F] (φ : QBF 0) :
    PublicCoinVerifier F (BoundedPolyMsg F 2) (shamirQBF_rounds φ) :=
  shamirPublicCoinVerifier (φ.toFlatPrenex.body.arith F) 2 (shamirQBF_ops φ) (fun _ => 0) 1

theorem shamirQBF_optAcceptProb_true (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (φ : QBF 0) (htrue : IsTrueQBF φ) :
    optAcceptProb (shamirQBFVerifier F φ) = 1 := by
  apply le_antisymm
  · obtain ⟨prover, hprover⟩ := exists_optimal_prover (shamirQBFVerifier F φ)
    rw [← hprover]
    unfold acceptProb
    have hF_pos : (0 : ℚ) < (Fintype.card F : ℚ) := Nat.cast_pos.2 Fintype.card_pos
    have hFn_pos : (0 : ℚ) < (Fintype.card F : ℚ) ^ shamirQBF_rounds φ := pow_pos hF_pos _
    rw [div_le_one hFn_pos]
    have hle : (Finset.univ.filter fun r : Fin (shamirQBF_rounds φ) → F =>
        shamirQBFVerifier F φ (proverTranscript prover r) r = true).card ≤
        Fintype.card F ^ shamirQBF_rounds φ := by
      calc
        _ ≤ (Finset.univ : Finset (Fin (shamirQBF_rounds φ) → F)).card := Finset.card_filter_le _ _
        _ = Fintype.card F ^ shamirQBF_rounds φ := by simp
    exact_mod_cast hle
  · let encP : PublicCoinProver F (BoundedPolyMsg F 2) (shamirQBF_rounds φ) :=
      fun i prev => encodePolyMsg 2 (shamirQBF_honestProver F φ i prev)
    have hfilt :
        (Finset.univ.filter fun r : Fin (shamirQBF_rounds φ) → F =>
            shamirQBFVerifier F φ (proverTranscript encP r) r = true) =
          (Finset.univ.filter fun r : Fin (shamirQBF_rounds φ) → F =>
            shamirAccepts (φ.toFlatPrenex.body.arith F) 2 (shamirQBF_ops φ) (fun _ => 0) 1
              (shamirQBF_honestProver F φ) r = true) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [shamirQBFVerifier, encP]
      rw [← shamirAccepts_eq_publicCoin_encode]
    have heq : acceptProb (shamirQBFVerifier F φ) encP =
        shamirQBF_acceptProb F φ (shamirQBF_honestProver F φ) := by
      unfold acceptProb shamirQBF_acceptProb shamirAcceptProb
      rw [hfilt]
    rw [← shamir_completeness F φ htrue, ← heq]
    exact acceptProb_le_optAcceptProb (shamirQBFVerifier F φ) encP

theorem shamirQBF_optAcceptProb_false (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (φ : QBF 0) (hfalse : ¬ IsTrueQBF φ) :
    optAcceptProb (shamirQBFVerifier F φ) ≤ (2 * shamirQBF_rounds φ : ℚ) / Fintype.card F := by
  obtain ⟨prover, hprover⟩ := exists_optimal_prover (shamirQBFVerifier F φ)
  rw [← hprover]
  let decP : ShamirProver F (shamirQBF_rounds φ) :=
    fun i prev => decodePolyMsg 2 (prover i prev)
  have hfilt :
      (Finset.univ.filter fun r : Fin (shamirQBF_rounds φ) → F =>
          shamirQBFVerifier F φ (proverTranscript prover r) r = true) =
        (Finset.univ.filter fun r : Fin (shamirQBF_rounds φ) → F =>
          shamirAccepts (φ.toFlatPrenex.body.arith F) 2 (shamirQBF_ops φ) (fun _ => 0) 1
            decP r = true) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [shamirQBFVerifier, decP]
    rw [shamirPublicCoin_eq_accepts_decode]
  have heq : acceptProb (shamirQBFVerifier F φ) prover = shamirQBF_acceptProb F φ decP := by
    unfold acceptProb shamirQBF_acceptProb shamirAcceptProb
    rw [hfilt]
  rw [heq]
  exact shamir_soundness F φ hfalse decP

/-! ## Section 4: Converse Direction (`IP ⊆ PSPACE`) -/

/-- **Exact Optimality (`optAcceptProb_eq_sup`)**:
The backward-induction game-tree value `optAcceptProb V` equals the exact maximum of
`acceptProb V prover` over all adaptive provers `prover : PublicCoinProver C M r`. -/
theorem optAcceptProb_eq_sup {C M : Type*} [Fintype C] [Nonempty C] [DecidableEq C]
    [Fintype M] [Nonempty M] {r : ℕ} (V : PublicCoinVerifier C M r) :
    optAcceptProb V =
      Finset.univ.sup' Finset.univ_nonempty
        (fun prover : PublicCoinProver C M r => acceptProb V prover) := by
  apply le_antisymm
  · obtain ⟨prover, hprover⟩ := exists_optimal_prover V
    rw [← hprover]
    exact Finset.le_sup' (f := fun p : PublicCoinProver C M r => acceptProb V p)
      (Finset.mem_univ prover)
  · exact Finset.sup'_le _ _ fun prover _ => acceptProb_le_optAcceptProb V prover

/-- Exact integer numerator of `optAcceptProb V` out of `(|C|)^r`: computed purely in `ℕ` by
backward induction (`max` over prover messages `m : M`, `sum` over verifier coins `c : C`). -/
def optAcceptCount {C M : Type*} [Fintype C] [Fintype M] [Nonempty M] :
    ∀ {r : ℕ}, PublicCoinVerifier C M r → ℕ
  | 0, V => if V Fin.elim0 Fin.elim0 then 1 else 0
  | _ + 1, V =>
    Finset.univ.sup' Finset.univ_nonempty fun m : M =>
      ∑ c : C, optAcceptCount (fixVerifierRound V m c)

theorem optAcceptCount_le_pow {C M : Type*} [Fintype C] [Fintype M] [Nonempty M] :
    ∀ {r : ℕ} (V : PublicCoinVerifier C M r),
      optAcceptCount V ≤ Fintype.card C ^ r
  | 0, V => by
    unfold optAcceptCount
    split_ifs <;> simp
  | r + 1, V => by
    unfold optAcceptCount
    refine Finset.sup'_le _ _ fun m _ => ?_
    calc
      ∑ c : C, optAcceptCount (fixVerifierRound V m c)
          ≤ ∑ _c : C, Fintype.card C ^ r :=
            Finset.sum_le_sum fun c _ => optAcceptCount_le_pow (fixVerifierRound V m c)
      _ = Fintype.card C ^ (r + 1) := by
            simp [pow_succ, mul_comm]

theorem sup'_cast_div_eq {α : Type*} [Fintype α] [Nonempty α] (f : α → ℕ)
    {d : ℚ} (hd : 0 < d) :
    ((Finset.univ.sup' Finset.univ_nonempty f : ℕ) : ℚ) / d =
      Finset.univ.sup' Finset.univ_nonempty fun a : α => (f a : ℚ) / d := by
  apply le_antisymm
  · obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
    rw [ha₀]
    exact Finset.le_sup' (f := fun a : α => (f a : ℚ) / d) (Finset.mem_univ a₀)
  · refine Finset.sup'_le _ _ fun a _ => ?_
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hd)
    exact_mod_cast Finset.le_sup' f (Finset.mem_univ a)

/-- Exact rational agreement: `(optAcceptCount V : ℚ) / |C|^r = optAcceptProb V`. -/
theorem optAcceptCount_div_eq_optAcceptProb {C M : Type*} [Fintype C] [Nonempty C]
    [Fintype M] [Nonempty M] :
    ∀ {r : ℕ} (V : PublicCoinVerifier C M r),
      (optAcceptCount V : ℚ) / (Fintype.card C : ℚ) ^ r = optAcceptProb V
  | 0, V => by
    unfold optAcceptCount optAcceptProb
    split_ifs <;> simp
  | r + 1, V => by
    unfold optAcceptCount optAcceptProb
    have hC_pos : (0 : ℚ) < (Fintype.card C : ℚ) := Nat.cast_pos.2 Fintype.card_pos
    have hCpow_pos : (0 : ℚ) < (Fintype.card C : ℚ) ^ (r + 1) := pow_pos hC_pos (r + 1)
    rw [sup'_cast_div_eq _ hCpow_pos]
    congr 1
    funext m
    rw [Nat.cast_sum, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← optAcceptCount_div_eq_optAcceptProb (fixVerifierRound V m c), div_div, pow_succ]

/-! ### Explicit Space-Tracked Bounded-Stack Recursive Evaluator (`IP ⊆ PSPACE`) -/

/-- Exact binary bit-width of a natural number (`Nat.log 2 x + 1` bits). -/
def bitWidth (x : ℕ) : ℕ :=
  Nat.log 2 x + 1

theorem bitWidth_le_of_le_pow {x k : ℕ} (hx : x ≤ 2 ^ k) :
    bitWidth x ≤ k + 1 := by
  unfold bitWidth
  have hlog : Nat.log 2 x ≤ k := by
    calc
      Nat.log 2 x ≤ Nat.log 2 (2 ^ k) := Nat.log_mono_right hx
      _ = k := Nat.log_pow (by omega) k
  omega

/-- Output of a space-tracked recursive computation: its exact computed value `val`, the maximum
recursion stack depth `maxDepth` reached, and the exact peak workspace `peakBits` across all
simultaneously live stack frames plus leaf verifier workspace. -/
structure SpaceEvalResult (α : Type*) where
  val : α
  maxDepth : ℕ
  peakBits : ℕ
  deriving DecidableEq, Repr

/-- An `r`-round bitstring-framed public-coin interactive protocol with `msgLen`-bit prover
messages, `coinLen`-bit verifier random coins per round, and a verifier using `verifierSpace`
bits of workspace. -/
structure BitIPProtocol (r msgLen coinLen : ℕ) where
  verifier : PublicCoinVerifier (Fin coinLen → Bool) (Fin msgLen → Bool) r
  verifierSpace : ℕ

/-- Explicit bounded-stack, space-tracked recursive evaluator for `optAcceptCount` on any
`r`-round bitstring public-coin verifier:
- At base depth `0`, runs the verifier in `verifierSpace` bits (`maxDepth = 0`, `peakBits = verifierSpace`).
- At depth `k + 1`, iterates over all `msgLen`-bit prover messages `m` and `coinLen`-bit verifier
  coins `c`, storing `(m, c, best, acc)` in the active stack frame (`msgLen + coinLen + bitWidth best
  + bitWidth acc` bits) while recursing on the child frame. -/
def pspaceEvalAux (msgLen coinLen verifierSpace : ℕ) :
    ∀ {k : ℕ}, PublicCoinVerifier (Fin coinLen → Bool) (Fin msgLen → Bool) k → SpaceEvalResult ℕ
  | 0, V =>
    { val := if V Fin.elim0 Fin.elim0 then 1 else 0
      maxDepth := 0
      peakBits := verifierSpace }
  | _ + 1, V =>
    let sub : (Fin msgLen → Bool) → (Fin coinLen → Bool) → SpaceEvalResult ℕ :=
      fun m c => pspaceEvalAux msgLen coinLen verifierSpace (fixVerifierRound V m c)
    let valM : (Fin msgLen → Bool) → ℕ :=
      fun m => ∑ c : Fin coinLen → Bool, (sub m c).val
    let best : ℕ := Finset.univ.sup' Finset.univ_nonempty valM
    let frameBits : (Fin msgLen → Bool) → ℕ :=
      fun m => msgLen + coinLen + bitWidth best + bitWidth (valM m)
    let depth : ℕ :=
      1 + Finset.univ.sup' Finset.univ_nonempty fun m =>
        Finset.univ.sup' Finset.univ_nonempty fun c => (sub m c).maxDepth
    let peak : ℕ :=
      Finset.univ.sup' Finset.univ_nonempty fun m =>
        Finset.univ.sup' Finset.univ_nonempty fun c => frameBits m + (sub m c).peakBits
    { val := best
      maxDepth := depth
      peakBits := peak }

/-- Run the explicit space-tracked recursive evaluator on a `BitIPProtocol`. -/
def pspaceEvalBitIP {r msgLen coinLen : ℕ} (P : BitIPProtocol r msgLen coinLen) :
    SpaceEvalResult ℕ :=
  pspaceEvalAux msgLen coinLen P.verifierSpace P.verifier

theorem pspaceEvalAux_val (msgLen coinLen verifierSpace : ℕ) :
    ∀ {k : ℕ} (V : PublicCoinVerifier (Fin coinLen → Bool) (Fin msgLen → Bool) k),
      (pspaceEvalAux msgLen coinLen verifierSpace V).val = optAcceptCount V
  | 0, _ => rfl
  | _ + 1, V => by
    simp only [pspaceEvalAux, optAcceptCount]
    congr 1
    funext m
    refine Finset.sum_congr rfl fun c _ => ?_
    exact pspaceEvalAux_val msgLen coinLen verifierSpace (fixVerifierRound V m c)

theorem pspaceEvalAux_maxDepth (msgLen coinLen verifierSpace : ℕ) :
    ∀ {k : ℕ} (V : PublicCoinVerifier (Fin coinLen → Bool) (Fin msgLen → Bool) k),
      (pspaceEvalAux msgLen coinLen verifierSpace V).maxDepth ≤ k
  | 0, _ => le_rfl
  | k + 1, V => by
    simp only [pspaceEvalAux]
    have hle :
        (Finset.univ.sup' Finset.univ_nonempty fun m : Fin msgLen → Bool =>
          Finset.univ.sup' Finset.univ_nonempty fun c : Fin coinLen → Bool =>
            (pspaceEvalAux msgLen coinLen verifierSpace (fixVerifierRound V m c)).maxDepth) ≤ k := by
      refine Finset.sup'_le _ _ fun m _ => Finset.sup'_le _ _ fun c _ => ?_
      exact pspaceEvalAux_maxDepth msgLen coinLen verifierSpace (fixVerifierRound V m c)
    omega

theorem pspaceEvalAux_peakBits (msgLen coinLen verifierSpace : ℕ) :
    ∀ {k : ℕ} (V : PublicCoinVerifier (Fin coinLen → Bool) (Fin msgLen → Bool) k),
      (pspaceEvalAux msgLen coinLen verifierSpace V).peakBits ≤
        k * (msgLen + coinLen + 2 * (k * coinLen + 1)) + verifierSpace
  | 0, _ => by simp [pspaceEvalAux]
  | k + 1, V => by
    simp only [pspaceEvalAux]
    refine Finset.sup'_le _ _ fun m _ => Finset.sup'_le _ _ fun c _ => ?_
    have hcardC : Fintype.card (Fin coinLen → Bool) = 2 ^ coinLen := by simp
    have hpow_eq : (2 ^ coinLen) ^ (k + 1) = 2 ^ ((k + 1) * coinLen) := by
      rw [← pow_mul, mul_comm]
    have hvalM_le :
        (∑ c' : Fin coinLen → Bool,
            (pspaceEvalAux msgLen coinLen verifierSpace (fixVerifierRound V m c')).val) ≤
          2 ^ ((k + 1) * coinLen) := by
      have hsum :
          (∑ c' : Fin coinLen → Bool,
              (pspaceEvalAux msgLen coinLen verifierSpace (fixVerifierRound V m c')).val) ≤
            Fintype.card (Fin coinLen → Bool) ^ (k + 1) := by
        calc
          _ = ∑ c' : Fin coinLen → Bool, optAcceptCount (fixVerifierRound V m c') := by
                refine Finset.sum_congr rfl fun c' _ =>
                  pspaceEvalAux_val msgLen coinLen verifierSpace (fixVerifierRound V m c')
          _ ≤ ∑ _c' : Fin coinLen → Bool, Fintype.card (Fin coinLen → Bool) ^ k :=
                Finset.sum_le_sum fun c' _ => optAcceptCount_le_pow (fixVerifierRound V m c')
          _ = Fintype.card (Fin coinLen → Bool) ^ (k + 1) := by simp [pow_succ, mul_comm]
      rwa [hcardC, hpow_eq] at hsum
    have hbest_le :
        (Finset.univ.sup' Finset.univ_nonempty fun m' : Fin msgLen → Bool =>
            ∑ c' : Fin coinLen → Bool,
              (pspaceEvalAux msgLen coinLen verifierSpace (fixVerifierRound V m' c')).val) ≤
          2 ^ ((k + 1) * coinLen) := by
      have h1 :
          (Finset.univ.sup' Finset.univ_nonempty fun m' : Fin msgLen → Bool =>
              ∑ c' : Fin coinLen → Bool,
                (pspaceEvalAux msgLen coinLen verifierSpace (fixVerifierRound V m' c')).val) =
            optAcceptCount V := by
        simpa [pspaceEvalAux] using pspaceEvalAux_val msgLen coinLen verifierSpace V
      rw [h1]
      have hle := optAcceptCount_le_pow V
      rwa [hcardC, hpow_eq] at hle
    have hbw_valM : bitWidth _ ≤ (k + 1) * coinLen + 1 := bitWidth_le_of_le_pow hvalM_le
    have hbw_best : bitWidth _ ≤ (k + 1) * coinLen + 1 := bitWidth_le_of_le_pow hbest_le
    have hchild := pspaceEvalAux_peakBits msgLen coinLen verifierSpace (fixVerifierRound V m c)
    have hmono :
        k * (msgLen + coinLen + 2 * (k * coinLen + 1)) ≤
          k * (msgLen + coinLen + 2 * ((k + 1) * coinLen + 1)) := by
      refine Nat.mul_le_mul_left k ?_
      have : k * coinLen ≤ (k + 1) * coinLen := Nat.mul_le_mul_right coinLen (Nat.le_succ k)
      omega
    calc
      msgLen + coinLen + bitWidth _ + bitWidth _ +
          (pspaceEvalAux msgLen coinLen verifierSpace (fixVerifierRound V m c)).peakBits
          ≤ msgLen + coinLen + ((k + 1) * coinLen + 1) + ((k + 1) * coinLen + 1) +
            (k * (msgLen + coinLen + 2 * (k * coinLen + 1)) + verifierSpace) := by omega
      _ ≤ msgLen + coinLen + 2 * ((k + 1) * coinLen + 1) +
            (k * (msgLen + coinLen + 2 * ((k + 1) * coinLen + 1)) + verifierSpace) := by omega
      _ = (k + 1) * (msgLen + coinLen + 2 * ((k + 1) * coinLen + 1)) + verifierSpace := by ring

/-- **Explicit Bounded-Space Recursive Evaluator (`ip_subset_pspace_evaluator`)**:
For any `r`-round bitstring interactive protocol `P : BitIPProtocol r msgLen coinLen`,
`res := pspaceEvalBitIP P` computes `optAcceptProb P.verifier` exactly with:
1. Exact rational agreement `(res.val : ℚ) / (2 ^ coinLen : ℚ) ^ r = optAcceptProb P.verifier`,
2. Stack depth `res.maxDepth ≤ r`,
3. Explicit polynomial workspace
   `res.peakBits ≤ r * (msgLen + coinLen + 2 * (r * coinLen + 1)) + P.verifierSpace`,
4. Exact integer decision thresholds for `≥ 2/3` and `≤ 1/3`. -/
theorem ip_subset_pspace_evaluator {r msgLen coinLen : ℕ} (P : BitIPProtocol r msgLen coinLen) :
    let res := pspaceEvalBitIP P
    ((res.val : ℚ) / (2 ^ coinLen : ℚ) ^ r = optAcceptProb P.verifier) ∧
    (res.maxDepth ≤ r) ∧
    (res.peakBits ≤ r * (msgLen + coinLen + 2 * (r * coinLen + 1)) + P.verifierSpace) ∧
    (2 / 3 ≤ optAcceptProb P.verifier ↔ 2 * (2 ^ coinLen) ^ r ≤ 3 * res.val) ∧
    (optAcceptProb P.verifier ≤ 1 / 3 ↔ 3 * res.val ≤ (2 ^ coinLen) ^ r) := by
  dsimp only
  have hval : (pspaceEvalBitIP P).val = optAcceptCount P.verifier :=
    pspaceEvalAux_val msgLen coinLen P.verifierSpace P.verifier
  have hcardC : (Fintype.card (Fin coinLen → Bool) : ℚ) = (2 ^ coinLen : ℚ) := by
    simp
  have hprob : ((pspaceEvalBitIP P).val : ℚ) / (2 ^ coinLen : ℚ) ^ r = optAcceptProb P.verifier := by
    rw [hval, ← hcardC]
    exact optAcceptCount_div_eq_optAcceptProb P.verifier
  have hden_pos : (0 : ℚ) < (2 ^ coinLen : ℚ) ^ r := by positivity
  refine ⟨hprob,
    pspaceEvalAux_maxDepth msgLen coinLen P.verifierSpace P.verifier,
    pspaceEvalAux_peakBits msgLen coinLen P.verifierSpace P.verifier,
    ?_, ?_⟩
  · rw [← hprob, div_le_div_iff₀ (by norm_num : (0 : ℚ) < 3) hden_pos]
    constructor
    · intro h
      have h' : (2 * (2 ^ coinLen) ^ r : ℚ) ≤ (3 * (pspaceEvalBitIP P).val : ℚ) := by linarith
      exact_mod_cast h'
    · intro h
      have h' : (2 * (2 ^ coinLen) ^ r : ℚ) ≤ (3 * (pspaceEvalBitIP P).val : ℚ) := by
        exact_mod_cast h
      linarith
  · rw [← hprob, div_le_div_iff₀ hden_pos (by norm_num : (0 : ℚ) < 3)]
    constructor
    · intro h
      have h' : (3 * (pspaceEvalBitIP P).val : ℚ) ≤ ((2 ^ coinLen) ^ r : ℚ) := by linarith
      exact_mod_cast h'
    · intro h
      have h' : (3 * (pspaceEvalBitIP P).val : ℚ) ≤ ((2 ^ coinLen) ^ r : ℚ) := by
        exact_mod_cast h
      linarith

/-- A decision language family `L` belongs to `InBitIP` if it has a public-coin interactive proof
system with polynomial round count `r(n)`, message length `msgLen(n)`, coin length `coinLen(n)`,
and verifier space `verifierSpace(n)`, achieving completeness `≥ 2 / 3` and soundness `≤ 1 / 3`. -/
structure InBitIP (L : ∀ n : ℕ, (Fin n → Bool) → Prop) where
  r : ℕ → ℕ
  msgLen : ℕ → ℕ
  coinLen : ℕ → ℕ
  verifierSpace : ℕ → ℕ
  polyC : ℕ
  polyD : ℕ
  r_poly : ∀ n, r n ≤ polyC * (n + 1) ^ polyD
  msgLen_poly : ∀ n, msgLen n ≤ polyC * (n + 1) ^ polyD
  coinLen_poly : ∀ n, coinLen n ≤ polyC * (n + 1) ^ polyD
  verifierSpace_poly : ∀ n, verifierSpace n ≤ polyC * (n + 1) ^ polyD
  protocol : ∀ n, (Fin n → Bool) → BitIPProtocol (r n) (msgLen n) (coinLen n)
  protocol_space : ∀ n x, (protocol n x).verifierSpace = verifierSpace n
  completeness : ∀ n x, L n x →
    ∃ prover : PublicCoinProver (Fin (coinLen n) → Bool) (Fin (msgLen n) → Bool) (r n),
      2 / 3 ≤ acceptProb (protocol n x).verifier prover
  soundness : ∀ n x, ¬ L n x →
    ∀ prover : PublicCoinProver (Fin (coinLen n) → Bool) (Fin (msgLen n) → Bool) (r n),
      acceptProb (protocol n x).verifier prover ≤ 1 / 3

/-- **`IP ⊆ PSPACE` Theorem (`ip_subset_pspace`)**:
Every language `L` in `InBitIP` is decided deterministically by the explicit bounded-stack
evaluator `pspaceEvalBitIP` using polynomial stack depth and polynomial peak workspace
`O((n + 1) ^ (3 * D))`. -/
theorem ip_subset_pspace {L : ∀ n : ℕ, (Fin n → Bool) → Prop} (hIP : InBitIP L) :
    ∃ (C D : ℕ), ∀ (n : ℕ) (x : Fin n → Bool),
      let res := pspaceEvalBitIP (hIP.protocol n x)
      (2 * (2 ^ hIP.coinLen n) ^ hIP.r n ≤ 3 * res.val ↔ L n x) ∧
      res.maxDepth ≤ hIP.r n ∧
      res.peakBits ≤ C * (n + 1) ^ D := by
  refine ⟨7 * (hIP.polyC + 1) ^ 3, 3 * hIP.polyD, fun n x => ?_⟩
  dsimp only
  obtain ⟨_, hdepth, hpeak, hge, _⟩ := ip_subset_pspace_evaluator (hIP.protocol n x)
  refine ⟨?_, hdepth, ?_⟩
  · rw [← hge]
    constructor
    · intro hge23
      by_contra hnotL
      have hopt_le : optAcceptProb (hIP.protocol n x).verifier ≤ 1 / 3 := by
        rw [optAcceptProb_eq_sup]
        exact Finset.sup'_le _ _ fun prover _ => hIP.soundness n x hnotL prover
      linarith
    · intro hL
      obtain ⟨prover, hprover⟩ := hIP.completeness n x hL
      exact hprover.trans (acceptProb_le_optAcceptProb (hIP.protocol n x).verifier prover)
  · rw [hIP.protocol_space n x] at hpeak
    set B : ℕ := (hIP.polyC + 1) * (n + 1) ^ hIP.polyD
    have hB_pos : 1 ≤ B := by
      have : 1 ≤ (n + 1) ^ hIP.polyD := Nat.one_le_pow _ _ (Nat.succ_pos n)
      exact Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le _)) this
    have hr : hIP.r n ≤ B := (hIP.r_poly n).trans
      (Nat.mul_le_mul_right _ (Nat.le_succ hIP.polyC))
    have hm : hIP.msgLen n ≤ B := (hIP.msgLen_poly n).trans
      (Nat.mul_le_mul_right _ (Nat.le_succ hIP.polyC))
    have hc : hIP.coinLen n ≤ B := (hIP.coinLen_poly n).trans
      (Nat.mul_le_mul_right _ (Nat.le_succ hIP.polyC))
    have hv : hIP.verifierSpace n ≤ B := (hIP.verifierSpace_poly n).trans
      (Nat.mul_le_mul_right _ (Nat.le_succ hIP.polyC))
    have hB_le_B2 : B ≤ B * B := Nat.le_mul_of_pos_right B hB_pos
    have hB_le_B3 : B ≤ B * B * B := hB_le_B2.trans (Nat.le_mul_of_pos_right (B * B) hB_pos)
    have hrc : hIP.r n * hIP.coinLen n ≤ B * B := Nat.mul_le_mul hr hc
    have hinner :
        hIP.msgLen n + hIP.coinLen n + 2 * (hIP.r n * hIP.coinLen n + 1) ≤ 4 * (B * B) + 2 := by
      omega
    have hprod :
        hIP.r n * (hIP.msgLen n + hIP.coinLen n + 2 * (hIP.r n * hIP.coinLen n + 1)) ≤
          B * (4 * (B * B) + 2) := Nat.mul_le_mul hr hinner
    have hB3_eq : B * B * B = (hIP.polyC + 1) ^ 3 * (n + 1) ^ (3 * hIP.polyD) := by
      have hpow : ((n + 1) ^ hIP.polyD) ^ 3 = (n + 1) ^ (3 * hIP.polyD) := by
        rw [← pow_mul, mul_comm]
      calc
        B * B * B = B ^ 3 := by ring
        _ = (hIP.polyC + 1) ^ 3 * ((n + 1) ^ hIP.polyD) ^ 3 := by simp [B, mul_pow]
        _ = (hIP.polyC + 1) ^ 3 * (n + 1) ^ (3 * hIP.polyD) := by rw [hpow]
    calc
      (pspaceEvalBitIP (hIP.protocol n x)).peakBits
          ≤ hIP.r n * (hIP.msgLen n + hIP.coinLen n + 2 * (hIP.r n * hIP.coinLen n + 1)) +
              hIP.verifierSpace n := hpeak
      _ ≤ B * (4 * (B * B) + 2) + B := Nat.add_le_add hprod hv
      _ = 4 * (B * B * B) + 3 * B := by ring
      _ ≤ 4 * (B * B * B) + 3 * (B * B * B) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left 3 hB_le_B3) _
      _ = 7 * (B * B * B) := by ring
      _ = 7 * (hIP.polyC + 1) ^ 3 * (n + 1) ^ (3 * hIP.polyD) := by rw [hB3_eq]; ring

/-! ## Section 5: Combined Headline Theorem (`shamir_theorem` / `IP_eq_PSPACE`) -/

/-- **Shamir's Theorem (`IP = PSPACE`, 1992)**:
Combines both directions in one complete, assumption-free theorem:
1. **`TQBF ∈ IP`**: For every closed Quantified Boolean Formula `φ : QBF 0`, there exists a prime
   `p` bounded quadratically in `φ.size` (`6 * R + 2 < p ≤ 12 * R + 4`, where
   `R = shamirQBF_rounds φ ≤ φ.size ^ 2`) such that Shamir's `R`-round degree-`≤ 2` linearized
   public-coin protocol over `ZMod p` satisfies:
   - Perfect completeness (`1`) when `IsTrueQBF φ`,
   - Soundness `≤ 1 / 3` against every unbounded adaptive prover when `¬ IsTrueQBF φ`,
   - Optimal acceptance probability `optAcceptProb = 1` if `IsTrueQBF φ` and `≤ 1 / 3` otherwise.
2. **`IP ⊆ PSPACE`**: Every `r`-round bitstring interactive protocol `P : BitIPProtocol r msgLen coinLen`
   is evaluated exactly by the bounded-stack recursive algorithm `pspaceEvalBitIP P` in stack depth
   `≤ r` and polynomial workspace `≤ r * (msgLen + coinLen + 2 * (r * coinLen + 1)) + P.verifierSpace`,
   and every polynomial-parameter `InBitIP` language is decided in deterministic polynomial space. -/
theorem shamir_theorem :
    (∀ φ : QBF 0,
      ∃ p : ℕ, ∃ (_hp : Fact p.Prime),
        6 * shamirQBF_rounds φ + 2 < p ∧
        p ≤ 12 * shamirQBF_rounds φ + 4 ∧
        p ≤ 12 * φ.size * φ.size + 4 ∧
        (IsTrueQBF φ →
          shamirQBF_acceptProb (ZMod p) φ (shamirQBF_honestProver (ZMod p) φ) = 1 ∧
          optAcceptProb (shamirQBFVerifier (ZMod p) φ) = 1) ∧
        (¬ IsTrueQBF φ →
          (∀ prover : ShamirProver (ZMod p) (shamirQBF_rounds φ),
            shamirQBF_acceptProb (ZMod p) φ prover ≤ 1 / 3) ∧
          optAcceptProb (shamirQBFVerifier (ZMod p) φ) ≤ 1 / 3)) ∧
    (∀ {r msgLen coinLen : ℕ} (P : BitIPProtocol r msgLen coinLen),
      let res := pspaceEvalBitIP P
      ((res.val : ℚ) / (2 ^ coinLen : ℚ) ^ r = optAcceptProb P.verifier) ∧
      (res.maxDepth ≤ r) ∧
      (res.peakBits ≤ r * (msgLen + coinLen + 2 * (r * coinLen + 1)) + P.verifierSpace)) ∧
    (∀ {L : ∀ n : ℕ, (Fin n → Bool) → Prop} (hIP : InBitIP L),
      ∃ (C D : ℕ), ∀ (n : ℕ) (x : Fin n → Bool),
        let res := pspaceEvalBitIP (hIP.protocol n x)
        (2 * (2 ^ hIP.coinLen n) ^ hIP.r n ≤ 3 * res.val ↔ L n x) ∧
        res.maxDepth ≤ hIP.r n ∧
        res.peakBits ≤ C * (n + 1) ^ D) := by
  refine ⟨fun φ => ?_, fun P => ?_, fun hIP => ip_subset_pspace hIP⟩
  · obtain ⟨p, hp, hgt, hleR, hleS, hcomp, hsound⟩ := tqbf_in_IP φ
    refine ⟨p, hp, hgt, hleR, hleS, ?_, ?_⟩
    · intro htrue
      exact ⟨hcomp htrue, shamirQBF_optAcceptProb_true (ZMod p) φ htrue⟩
    · intro hfalse
      refine ⟨hsound hfalse, ?_⟩
      have hopt := shamirQBF_optAcceptProb_false (ZMod p) φ hfalse
      rw [ZMod.card p] at hopt
      refine hopt.trans ?_
      have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.2 hp.out.pos
      rw [div_le_div_iff₀ hp_pos (by norm_num : (0 : ℚ) < 3)]
      have h6 : (6 * shamirQBF_rounds φ : ℚ) ≤ (p : ℚ) := by
        exact_mod_cast (by omega : 6 * shamirQBF_rounds φ ≤ p)
      linarith
  · obtain ⟨hprob, hdepth, hpeak, _, _⟩ := ip_subset_pspace_evaluator P
    exact ⟨hprob, hdepth, hpeak⟩

/-- Alias for `shamir_theorem`: `IP = PSPACE`. -/
abbrev IP_eq_PSPACE := @shamir_theorem

end ComplexityTheory.IPeqPSPACE

