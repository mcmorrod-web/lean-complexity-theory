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

public import LeanComplexity.XorSatClustering
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Schaefer's Boolean CSP Dichotomy Theorem: Polymorphisms, Solvers, and Hardness

This module formalizes the structural and algorithmic core of **Schaefer's Dichotomy Theorem**
(STOC 1978) for Boolean Constraint Satisfaction Problems (CSPs) through the algebraic
polymorphism lens (Jeavons 1998; Bulatov–Jeavons–Krokhin 2005).

## Main results

1. **Boolean CSP & Polymorphism Framework**:
   * Boolean relations `BoolRel k`, constraints `CSPConstraint n`, instances `CSPInstance n`,
     and satisfaction `CSPSat`.
   * Polymorphism preservation `PreservesOp` and the six classical Schaefer polymorphism classes:
     `IsZeroValid` (constant `0`), `IsOneValid` (constant `1`), `IsHorn` (`AND`-closed),
     `IsDualHorn` (`OR`-closed), `IsBijunctive` (`MAJ`-closed), and `IsAffine`
     (`x ⊕ y ⊕ z`-closed), together with `IsSchaeferClass`.

2. **Six Verified Polynomial-Time Deciders**:
   * **0-valid & 1-valid** (`solveZeroValid`, `solveOneValid`): constant-time `O(1)` deciders.
   * **Horn** (`solveHorn`): proves that every `AND`-closed relation admits a unique
     coordinatewise-minimum satisfying tuple above any lower-bound mask
     (`horn_unique_min_above`), and implements a monotone unit-propagation / least-fixed-point
     solver with `solveHorn_sound`, `solveHorn_complete`, `solveHorn_min`, and `O(n · |I|)`
     round bound (`solveHornCost_le`).
   * **Dual-Horn** (`solveDualHorn`): dualizes via bitwise negation (`isHorn_dualRel_iff`,
     `solveDualHorn_sound`, `solveDualHorn_complete`, `solveDualHornCost_le`).
   * **Bijunctive** (`solveBijunctive`): proves the **Baker–Pixley / Schaefer Bijunctive
     Projection Theorem** (`bijunctive_iff_proj2`, `bijunctive_iff_2cnf`) showing that a Boolean
     relation is `MAJ`-closed iff it equals the intersection of its 2-variable projections
     (equivalently, is expressible as a 2-CNF), and pairs it with a verified polynomial-time
     implication-graph reachability 2-SAT solver (`solve2SAT`, `solve2SAT_sound`,
     `solve2SAT_complete`, `solve2SATCost_le`, `solveBijunctive_sound`,
     `solveBijunctive_complete`).
   * **Affine** (`solveAffine`): proves that every `(x ⊕ y ⊕ z)`-closed relation is the solution
     set of a system of parity equations over `GF(2)` (`affine_iff_xorSystem`), lifts constraints
     to `XorSystem n`, and delegates directly to `XorSatClustering.solve`, inheriting
     `solveAffine_sound`, `solveAffine_complete`, and the polynomial operation bound
     `solveAffineCost_le` via `XorSatClustering.solveCost_le`.
   * **Unified Tractable Half** (`solveSchaefer`, `schaefer_tractable_solver`): any CSP instance
     in a Schaefer polymorphism class is decided soundly and completely in polynomial time.

3. **Non-Schaefer Hardness Reductions & Separation Witnesses**:
   * Proves that the canonical non-Schaefer ternary relations `oneInThreeRel` (`1-in-3 SAT`) and
     `nae3Rel` (`NAE-3SAT`) violate all six Schaefer polymorphism conditions
     (`oneInThreeRel_not_schaefer`, `nae3Rel_not_schaefer`).
   * Constructs concrete linear-size reductions **`3-SAT ≤_p 1-in-3 SAT`**
     (`sat3_iff_oneInThree`, `sat3_reduces_to_oneInThree`) and **`3-SAT ≤_p NAE-3SAT`**
     (`sat3_iff_nae3`, `sat3_reduces_to_nae3`) using solely positive `oneInThreeRel` and
     `nae3Rel` constraints respectively.
   * Provides concrete satisfiable and unsatisfiable witnesses for all six tractable solvers and
     both non-Schaefer relations.
-/

@[expose] public section

namespace ComplexityTheory.SchaeferDichotomy

open ComplexityTheory.XorSatClustering

/-! ## Section 1: Boolean CSPs & Schaefer's Six Polymorphisms -/

/-- A `k`-ary Boolean relation, represented as its characteristic function. -/
abbrev BoolRel (k : ℕ) := (Fin k → Bool) → Bool

/-- A single constraint over `n` Boolean variables: an arity `k`, a `k`-ary Boolean relation,
and a scope mapping each relation coordinate to a variable index in `Fin n`. -/
structure CSPConstraint (n : ℕ) where
  arity : ℕ
  rel : BoolRel arity
  scope : Fin arity → Fin n

/-- A Boolean CSP instance on `n` variables is a list of constraints. -/
abbrev CSPInstance (n : ℕ) := List (CSPConstraint n)

/-- An assignment `α : Fin n → Bool` satisfies a constraint `c`. -/
def CSPConstraint.Sat {n : ℕ} (α : Fin n → Bool) (c : CSPConstraint n) : Prop :=
  c.rel (fun i => α (c.scope i)) = true

instance {n : ℕ} (α : Fin n → Bool) (c : CSPConstraint n) : Decidable (c.Sat α) :=
  inferInstanceAs (Decidable (_ = true))

/-- An assignment `α : Fin n → Bool` satisfies a CSP instance `I`. -/
def CSPSat {n : ℕ} (α : Fin n → Bool) (I : CSPInstance n) : Prop :=
  ∀ c ∈ I, c.Sat α

instance {n : ℕ} (α : Fin n → Bool) (I : CSPInstance n) : Decidable (CSPSat α I) :=
  inferInstanceAs (Decidable (∀ c ∈ I, _))

/-- A CSP instance `I` is satisfiable if some Boolean assignment satisfies all its constraints. -/
def CSPSatisfiable {n : ℕ} (I : CSPInstance n) : Prop :=
  ∃ α : Fin n → Bool, CSPSat α I

instance {n : ℕ} (I : CSPInstance n) : Decidable (CSPSatisfiable I) :=
  inferInstanceAs (Decidable (∃ α : Fin n → Bool, CSPSat α I))

/-- A `k`-ary Boolean relation `R` preserves an `m`-ary Boolean operation `op` (i.e., `op` is a
polymorphism of `R`) when applying `op` coordinatewise to any `m` tuples in `R` produces a tuple
in `R`. -/
def PreservesOp {k m : ℕ} (R : BoolRel k) (op : (Fin m → Bool) → Bool) : Prop :=
  ∀ M : Fin m → Fin k → Bool,
    (∀ r : Fin m, R (M r) = true) →
    R (fun i => op (fun r => M r i)) = true

instance {k m : ℕ} (R : BoolRel k) (op : (Fin m → Bool) → Bool) :
    Decidable (PreservesOp R op) := by
  unfold PreservesOp
  infer_instance

/-- Constant `false` (0-ary operation). -/
def constFalseOp : (Fin 0 → Bool) → Bool := fun _ => false

/-- Constant `true` (0-ary operation). -/
def constTrueOp : (Fin 0 → Bool) → Bool := fun _ => true

/-- Binary Boolean conjunction `x ∧ y`. -/
def andOp : (Fin 2 → Bool) → Bool := fun v => v 0 && v 1

/-- Binary Boolean disjunction `x ∨ y`. -/
def orOp : (Fin 2 → Bool) → Bool := fun v => v 0 || v 1

/-- Ternary Boolean majority `MAJ(a, b, c)`. -/
def maj3 (a b c : Bool) : Bool := (a && b) || (b && c) || (a && c)

/-- Ternary Boolean majority as a `Fin 3 → Bool` operation. -/
def majOp : (Fin 3 → Bool) → Bool := fun v => maj3 (v 0) (v 1) (v 2)

/-- Ternary Boolean affine operation `x ⊕ y ⊕ z`. -/
def affineOp : (Fin 3 → Bool) → Bool := fun v => xor (xor (v 0) (v 1)) (v 2)

/-- Class 1: `R` is **0-valid** (contains the all-`false` tuple). -/
def IsZeroValid {k : ℕ} (R : BoolRel k) : Prop := PreservesOp R constFalseOp

/-- Class 2: `R` is **1-valid** (contains the all-`true` tuple). -/
def IsOneValid {k : ℕ} (R : BoolRel k) : Prop := PreservesOp R constTrueOp

/-- Class 3: `R` is **Horn** (weakly negative; closed under binary `AND`). -/
def IsHorn {k : ℕ} (R : BoolRel k) : Prop := PreservesOp R andOp

/-- Class 4: `R` is **Dual-Horn** (weakly positive; closed under binary `OR`). -/
def IsDualHorn {k : ℕ} (R : BoolRel k) : Prop := PreservesOp R orOp

/-- Class 5: `R` is **Bijunctive** (2-SAT; closed under ternary `MAJ`). -/
def IsBijunctive {k : ℕ} (R : BoolRel k) : Prop := PreservesOp R majOp

/-- Class 6: `R` is **Affine** (XOR-SAT; closed under ternary `x ⊕ y ⊕ z`). -/
def IsAffine {k : ℕ} (R : BoolRel k) : Prop := PreservesOp R affineOp

instance {k : ℕ} (R : BoolRel k) : Decidable (IsZeroValid R) :=
  inferInstanceAs (Decidable (PreservesOp R constFalseOp))

instance {k : ℕ} (R : BoolRel k) : Decidable (IsOneValid R) :=
  inferInstanceAs (Decidable (PreservesOp R constTrueOp))

instance {k : ℕ} (R : BoolRel k) : Decidable (IsHorn R) :=
  inferInstanceAs (Decidable (PreservesOp R andOp))

instance {k : ℕ} (R : BoolRel k) : Decidable (IsDualHorn R) :=
  inferInstanceAs (Decidable (PreservesOp R orOp))

instance {k : ℕ} (R : BoolRel k) : Decidable (IsBijunctive R) :=
  inferInstanceAs (Decidable (PreservesOp R majOp))

instance {k : ℕ} (R : BoolRel k) : Decidable (IsAffine R) :=
  inferInstanceAs (Decidable (PreservesOp R affineOp))

/-- [PROVED] `IsZeroValid R` iff `R` accepts the all-`false` tuple. -/
theorem isZeroValid_iff {k : ℕ} (R : BoolRel k) :
    IsZeroValid R ↔ R (fun _ => false) = true := by
  constructor
  · intro h
    exact h (fun r => Fin.elim0 r) (fun r => Fin.elim0 r)
  · intro h _ _
    exact h

/-- [PROVED] `IsOneValid R` iff `R` accepts the all-`true` tuple. -/
theorem isOneValid_iff {k : ℕ} (R : BoolRel k) :
    IsOneValid R ↔ R (fun _ => true) = true := by
  constructor
  · intro h
    exact h (fun r => Fin.elim0 r) (fun r => Fin.elim0 r)
  · intro h _ _
    exact h

/-- [PROVED] `IsHorn R` iff `R` is closed under coordinatewise `&&`. -/
theorem isHorn_iff {k : ℕ} (R : BoolRel k) :
    IsHorn R ↔ ∀ x y : Fin k → Bool, R x = true → R y = true →
      R (fun i => x i && y i) = true := by
  constructor
  · intro h x y hx hy
    let M : Fin 2 → Fin k → Bool := ![x, y]
    have hM : ∀ r : Fin 2, R (M r) = true := by
      intro r
      fin_cases r
      · exact hx
      · exact hy
    exact h M hM
  · intro h M hM
    exact h (M 0) (M 1) (hM 0) (hM 1)

/-- [PROVED] `IsDualHorn R` iff `R` is closed under coordinatewise `||`. -/
theorem isDualHorn_iff {k : ℕ} (R : BoolRel k) :
    IsDualHorn R ↔ ∀ x y : Fin k → Bool, R x = true → R y = true →
      R (fun i => x i || y i) = true := by
  constructor
  · intro h x y hx hy
    let M : Fin 2 → Fin k → Bool := ![x, y]
    have hM : ∀ r : Fin 2, R (M r) = true := by
      intro r
      fin_cases r
      · exact hx
      · exact hy
    exact h M hM
  · intro h M hM
    exact h (M 0) (M 1) (hM 0) (hM 1)

/-- [PROVED] `IsBijunctive R` iff `R` is closed under coordinatewise `maj3`. -/
theorem isBijunctive_iff {k : ℕ} (R : BoolRel k) :
    IsBijunctive R ↔ ∀ x y z : Fin k → Bool, R x = true → R y = true → R z = true →
      R (fun i => maj3 (x i) (y i) (z i)) = true := by
  constructor
  · intro h x y z hx hy hz
    let M : Fin 3 → Fin k → Bool := ![x, y, z]
    have hM : ∀ r : Fin 3, R (M r) = true := by
      intro r
      fin_cases r
      · exact hx
      · exact hy
      · exact hz
    exact h M hM
  · intro h M hM
    exact h (M 0) (M 1) (M 2) (hM 0) (hM 1) (hM 2)

/-- [PROVED] `IsAffine R` iff `R` is closed under coordinatewise `x ⊕ y ⊕ z`. -/
theorem isAffine_iff {k : ℕ} (R : BoolRel k) :
    IsAffine R ↔ ∀ x y z : Fin k → Bool, R x = true → R y = true → R z = true →
      R (fun i => xor (xor (x i) (y i)) (z i)) = true := by
  constructor
  · intro h x y z hx hy hz
    let M : Fin 3 → Fin k → Bool := ![x, y, z]
    have hM : ∀ r : Fin 3, R (M r) = true := by
      intro r
      fin_cases r
      · exact hx
      · exact hy
      · exact hz
    exact h M hM
  · intro h M hM
    exact h (M 0) (M 1) (M 2) (hM 0) (hM 1) (hM 2)

/-- Tags indexing Schaefer's six tractable polymorphism classes. -/
inductive SchaeferTag where
  | zeroValid
  | oneValid
  | horn
  | dualHorn
  | bijunctive
  | affine
  deriving DecidableEq, Repr

/-- The list of all six Schaefer polymorphism tags. -/
def allSchaeferTags : List SchaeferTag :=
  [.zeroValid, .oneValid, .horn, .dualHorn, .bijunctive, .affine]

/-- Membership of a Boolean relation `R` in the Schaefer class indexed by `tag`. -/
def SatisfiesTag {k : ℕ} (tag : SchaeferTag) (R : BoolRel k) : Prop :=
  match tag with
  | .zeroValid  => IsZeroValid R
  | .oneValid   => IsOneValid R
  | .horn       => IsHorn R
  | .dualHorn   => IsDualHorn R
  | .bijunctive => IsBijunctive R
  | .affine     => IsAffine R

instance {k : ℕ} (tag : SchaeferTag) (R : BoolRel k) : Decidable (SatisfiesTag tag R) := by
  cases tag <;> unfold SatisfiesTag <;> infer_instance

/-- A single relation belongs to at least one of Schaefer's six classes. -/
def IsSchaeferRel {k : ℕ} (R : BoolRel k) : Prop :=
  ∃ tag : SchaeferTag, SatisfiesTag tag R

/-- A CSP instance `I` belongs to a single Schaefer polymorphism class if there is one tag
satisfied by every constraint relation appearing in `I`. -/
def IsSchaeferClass {n : ℕ} (I : CSPInstance n) : Prop :=
  ∃ tag : SchaeferTag, ∀ c ∈ I, SatisfiesTag tag c.rel

/-- [PROVED] Disjunctive characterization of `IsSchaeferClass`. -/
theorem isSchaeferClass_iff_or {n : ℕ} (I : CSPInstance n) :
    IsSchaeferClass I ↔
      (∀ c ∈ I, IsZeroValid c.rel) ∨
      (∀ c ∈ I, IsOneValid c.rel) ∨
      (∀ c ∈ I, IsHorn c.rel) ∨
      (∀ c ∈ I, IsDualHorn c.rel) ∨
      (∀ c ∈ I, IsBijunctive c.rel) ∨
      (∀ c ∈ I, IsAffine c.rel) := by
  constructor
  · rintro ⟨tag, htag⟩
    cases tag with
    | zeroValid  => exact Or.inl htag
    | oneValid   => exact Or.inr (Or.inl htag)
    | horn       => exact Or.inr (Or.inr (Or.inl htag))
    | dualHorn   => exact Or.inr (Or.inr (Or.inr (Or.inl htag)))
    | bijunctive => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl htag))))
    | affine     => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr htag))))
  · rintro (h | h | h | h | h | h)
    · exact ⟨.zeroValid, h⟩
    · exact ⟨.oneValid, h⟩
    · exact ⟨.horn, h⟩
    · exact ⟨.dualHorn, h⟩
    · exact ⟨.bijunctive, h⟩
    · exact ⟨.affine, h⟩

/-! ### Computable enumeration of Boolean tuples -/

/-- Explicit, kernel-reducible list of all `2^k` Boolean tuples of length `k`. -/
def allTuples : (k : ℕ) → List (Fin k → Bool)
  | 0 => [Fin.elim0]
  | k + 1 =>
    let prev := allTuples k
    prev.map (Fin.cons false) ++ prev.map (Fin.cons true)

/-- [PROVED] `allTuples k` has length `2 ^ k`. -/
theorem allTuples_length (k : ℕ) : (allTuples k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [allTuples, ih, pow_succ]
    omega

/-- [PROVED] Every Boolean tuple `t : Fin k → Bool` belongs to `allTuples k`. -/
theorem mem_allTuples {k : ℕ} (t : Fin k → Bool) : t ∈ allTuples k := by
  induction k with
  | zero =>
    simp only [allTuples, List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | succ k ih =>
    have htail : Fin.tail t ∈ allTuples k := ih (Fin.tail t)
    have hcons : Fin.cons (t 0) (Fin.tail t) = t := Fin.cons_self_tail t
    rw [← hcons]
    simp only [allTuples, List.mem_append, List.mem_map]
    cases h0 : t 0
    · exact Or.inl ⟨Fin.tail t, htail, rfl⟩
    · exact Or.inr ⟨Fin.tail t, htail, rfl⟩

/-- The maximum arity among constraints in an instance `I`. -/
def maxArity {n : ℕ} : CSPInstance n → ℕ
  | [] => 0
  | c :: rest => max c.arity (maxArity rest)

theorem arity_le_maxArity {n : ℕ} {I : CSPInstance n} {c : CSPConstraint n}
    (hc : c ∈ I) : c.arity ≤ maxArity I := by
  induction I with
  | nil => simp at hc
  | cons d rest ih =>
    rcases List.mem_cons.mp hc with rfl | hc
    · exact Nat.le_max_left _ _
    · exact (ih hc).trans (Nat.le_max_right _ _)

/-! ## Section 2: Classes 1 & 2 — Zero-Valid and One-Valid (`O(1)` Solvers) -/

/-- `O(1)` solver for 0-valid CSPs: always returns the all-`false` assignment. -/
def solveZeroValid {n : ℕ} (_I : CSPInstance n) : Option (Fin n → Bool) :=
  some (fun _ => false)

/-- [PROVED] Soundness of `solveZeroValid` on 0-valid instances. -/
theorem solveZeroValid_sound {n : ℕ} {I : CSPInstance n}
    (h : ∀ c ∈ I, IsZeroValid c.rel) {α : Fin n → Bool}
    (hs : solveZeroValid I = some α) : CSPSat α I := by
  simp only [solveZeroValid, Option.some.injEq] at hs
  subst hs
  intro c hc
  exact (isZeroValid_iff c.rel).mp (h c hc)

/-- [PROVED] Completeness of `solveZeroValid`. -/
theorem solveZeroValid_complete {n : ℕ} (I : CSPInstance n) :
    (solveZeroValid I).isSome := rfl

/-- [PROVED] Decision equivalence for 0-valid instances. -/
theorem solveZeroValid_isSome_iff {n : ℕ} {I : CSPInstance n}
    (h : ∀ c ∈ I, IsZeroValid c.rel) :
    (solveZeroValid I).isSome ↔ CSPSatisfiable I := by
  constructor
  · intro _
    exact ⟨fun _ => false, solveZeroValid_sound h rfl⟩
  · intro _
    exact solveZeroValid_complete I

/-- `O(1)` solver for 1-valid CSPs: always returns the all-`true` assignment. -/
def solveOneValid {n : ℕ} (_I : CSPInstance n) : Option (Fin n → Bool) :=
  some (fun _ => true)

/-- [PROVED] Soundness of `solveOneValid` on 1-valid instances. -/
theorem solveOneValid_sound {n : ℕ} {I : CSPInstance n}
    (h : ∀ c ∈ I, IsOneValid c.rel) {α : Fin n → Bool}
    (hs : solveOneValid I = some α) : CSPSat α I := by
  simp only [solveOneValid, Option.some.injEq] at hs
  subst hs
  intro c hc
  exact (isOneValid_iff c.rel).mp (h c hc)

/-- [PROVED] Completeness of `solveOneValid`. -/
theorem solveOneValid_complete {n : ℕ} (I : CSPInstance n) :
    (solveOneValid I).isSome := rfl

/-- [PROVED] Decision equivalence for 1-valid instances. -/
theorem solveOneValid_isSome_iff {n : ℕ} {I : CSPInstance n}
    (h : ∀ c ∈ I, IsOneValid c.rel) :
    (solveOneValid I).isSome ↔ CSPSatisfiable I := by
  constructor
  · intro _
    exact ⟨fun _ => true, solveOneValid_sound h rfl⟩
  · intro _
    exact solveOneValid_complete I

/-! ## Section 3: Class 3 — Horn (`AND`-closed) & Monotone Unit-Propagation Solver -/

/-- Coordinatewise Boolean order: `x ≤ y` iff every `true` coordinate of `x` is `true` in `y`. -/
def tupleLe {k : ℕ} (x y : Fin k → Bool) : Prop :=
  ∀ i : Fin k, x i = true → y i = true

instance {k : ℕ} (x y : Fin k → Bool) : Decidable (tupleLe x y) :=
  inferInstanceAs (Decidable (∀ i : Fin k, x i = true → y i = true))

theorem tupleLe_refl {k : ℕ} (x : Fin k → Bool) : tupleLe x x :=
  fun _ h => h

theorem tupleLe_trans {k : ℕ} {x y z : Fin k → Bool}
    (hxy : tupleLe x y) (hyz : tupleLe y z) : tupleLe x z :=
  fun i hi => hyz i (hxy i hi)

theorem tupleLe_antisymm {k : ℕ} {x y : Fin k → Bool}
    (hxy : tupleLe x y) (hyx : tupleLe y x) : x = y := by
  funext i
  cases hx : x i <;> cases hy : y i
  · rfl
  · exact absurd (hyx i hy) (by simp [hx])
  · exact absurd (hxy i hx) (by simp [hy])
  · rfl

theorem tupleLe_false {k : ℕ} (x : Fin k → Bool) : tupleLe (fun _ => false) x :=
  fun _ h => Bool.noConfusion h

/-- Coordinatewise `AND` of a list of Boolean tuples. -/
def tupleAndList {k : ℕ} (L : List (Fin k → Bool)) : Fin k → Bool :=
  fun i => L.all (fun t => t i)

private theorem horn_and_list {k : ℕ} {R : BoolRel k} (hR : IsHorn R) :
    ∀ L : List (Fin k → Bool), L ≠ [] → (∀ t ∈ L, R t = true) →
      R (tupleAndList L) = true
  | [], hne, _ => absurd rfl hne
  | [t], _, hall => by
    have ht : R t = true := hall t List.mem_cons_self
    have heq : tupleAndList [t] = t := by
      funext i
      simp [tupleAndList]
    rw [heq]
    exact ht
  | t :: u :: rest, _, hall => by
    have ht : R t = true := hall t List.mem_cons_self
    have hrest : R (tupleAndList (u :: rest)) = true :=
      horn_and_list hR (u :: rest) (List.cons_ne_nil _ _)
        (fun s hs => hall s (List.mem_cons_of_mem _ hs))
    have heq : tupleAndList (t :: u :: rest) =
        fun i => t i && tupleAndList (u :: rest) i := by
      funext i
      simp [tupleAndList]
    rw [heq]
    exact (isHorn_iff R).mp hR t (tupleAndList (u :: rest)) ht hrest

/-- All tuples in `R` coordinatewise above lower-bound mask `lb`. -/
def hornCandidates {k : ℕ} (R : BoolRel k) (lb : Fin k → Bool) : List (Fin k → Bool) :=
  (allTuples k).filter (fun t => R t && decide (tupleLe lb t))

theorem mem_hornCandidates_iff {k : ℕ} (R : BoolRel k) (lb t : Fin k → Bool) :
    t ∈ hornCandidates R lb ↔ R t = true ∧ tupleLe lb t := by
  simp [hornCandidates, mem_allTuples]

/-- [PROVED] **Unique Minimum Lemma for Horn Relations**: every `AND`-closed relation `R`
has a unique coordinatewise-minimum satisfying tuple above any lower-bound mask `lb`
whenever the feasible set is nonempty. -/
theorem horn_unique_min_above {k : ℕ} {R : BoolRel k} (hR : IsHorn R)
    (lb : Fin k → Bool) (hne : ∃ t, R t = true ∧ tupleLe lb t) :
    ∃! tMin : Fin k → Bool,
      R tMin = true ∧ tupleLe lb tMin ∧
      ∀ t : Fin k → Bool, R t = true → tupleLe lb t → tupleLe tMin t := by
  let L := hornCandidates R lb
  have hLne : L ≠ [] := by
    obtain ⟨t, htR, htlb⟩ := hne
    intro hemp
    have hmem : t ∈ L := (mem_hornCandidates_iff R lb t).mpr ⟨htR, htlb⟩
    rw [hemp] at hmem
    simp at hmem
  let tMin := tupleAndList L
  refine ⟨tMin, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact horn_and_list hR L hLne (fun t ht => ((mem_hornCandidates_iff R lb t).mp ht).1)
  · intro i hi
    simp only [tMin, tupleAndList, List.all_eq_true]
    intro t ht
    exact ((mem_hornCandidates_iff R lb t).mp ht).2 i hi
  · intro t htR htlb i hi
    simp only [tMin, tupleAndList, List.all_eq_true] at hi
    exact hi t ((mem_hornCandidates_iff R lb t).mpr ⟨htR, htlb⟩)
  · rintro y ⟨hyR, hylb, hymin⟩
    have h1 : tupleLe tMin y := by
      intro i hi
      simp only [tMin, tupleAndList, List.all_eq_true] at hi
      exact hi y ((mem_hornCandidates_iff R lb y).mpr ⟨hyR, hylb⟩)
    have h2 : tupleLe y tMin :=
      hymin tMin
        (horn_and_list hR L hLne (fun t ht => ((mem_hornCandidates_iff R lb t).mp ht).1))
        (fun i hi => by
          simp only [tMin, tupleAndList, List.all_eq_true]
          intro t ht
          exact ((mem_hornCandidates_iff R lb t).mp ht).2 i hi)
    exact tupleLe_antisymm h2 h1

/-- One monotone propagation step for a single Horn constraint `c`. -/
def hornStepConstraint {n : ℕ} (c : CSPConstraint n) (α : Fin n → Bool) :
    Option (Fin n → Bool) :=
  let cands := hornCandidates c.rel (fun i => α (c.scope i))
  match cands with
  | [] => none
  | _ :: _ =>
    let tMin := tupleAndList cands
    some (fun v => α v || (List.finRange c.arity).any (fun i => decide (c.scope i = v) && tMin i))

private theorem hornStepConstraint_mono {n : ℕ} {c : CSPConstraint n} {α α' : Fin n → Bool}
    (h : hornStepConstraint c α = some α') : tupleLe α α' := by
  unfold hornStepConstraint at h
  cases hc : hornCandidates c.rel (fun i => α (c.scope i)) with
  | nil => simp [hc] at h
  | cons t rest =>
    simp only [hc, Option.some.injEq] at h
    subst h
    intro v hv
    simp [hv]

private theorem hornStepConstraint_le_sat {n : ℕ} {c : CSPConstraint n} {α β : Fin n → Bool}
    (hβ : c.Sat β) (hle : tupleLe α β) :
    ∃ α', hornStepConstraint c α = some α' ∧ tupleLe α' β := by
  let lb : Fin c.arity → Bool := fun i => α (c.scope i)
  let tβ : Fin c.arity → Bool := fun i => β (c.scope i)
  have htβ : tβ ∈ hornCandidates c.rel lb :=
    (mem_hornCandidates_iff c.rel lb tβ).mpr ⟨hβ, fun i hi => hle (c.scope i) hi⟩
  unfold hornStepConstraint
  cases hc : hornCandidates c.rel lb with
  | nil =>
    rw [hc] at htβ
    simp at htβ
  | cons t rest =>
    refine ⟨_, rfl, ?_⟩
    intro v hv
    simp only [Bool.or_eq_true] at hv
    rcases hv with hαv | hany
    · exact hle v hαv
    · simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hany
      obtain ⟨i, _, rfl, hmin⟩ := hany
      simp only [tupleAndList, List.all_eq_true] at hmin
      rw [← hc] at hmin
      exact hmin tβ htβ

private theorem hornStepConstraint_fixpoint_sat {n : ℕ} {c : CSPConstraint n} {α : Fin n → Bool}
    (hHorn : IsHorn c.rel) (hfix : hornStepConstraint c α = some α) : c.Sat α := by
  unfold hornStepConstraint at hfix
  cases hc : hornCandidates c.rel (fun i => α (c.scope i)) with
  | nil => simp [hc] at hfix
  | cons t rest =>
    simp only [hc, Option.some.injEq] at hfix
    have hR : c.rel (tupleAndList (t :: rest)) = true := by
      refine horn_and_list hHorn (t :: rest) (List.cons_ne_nil _ _) ?_
      intro s hs
      rw [← hc] at hs
      exact ((mem_hornCandidates_iff _ _ _).mp hs).1
    have heq : tupleAndList (t :: rest) = fun i => α (c.scope i) := by
      funext i
      cases h1 : tupleAndList (t :: rest) i <;> cases h2 : α (c.scope i)
      · rfl
      · exfalso
        have htrue : tupleAndList (t :: rest) i = true := by
          simp only [tupleAndList, List.all_eq_true]
          intro s hs
          rw [← hc] at hs
          exact ((mem_hornCandidates_iff _ _ _).mp hs).2 i h2
        rw [h1] at htrue
        exact Bool.noConfusion htrue
      · exfalso
        have hval := congrFun hfix (c.scope i)
        have hany : (List.finRange c.arity).any
            (fun j => decide (c.scope j = c.scope i) && tupleAndList (t :: rest) j) = true := by
          simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨i, List.mem_finRange i, rfl, h1⟩
        rw [hany, Bool.or_true] at hval
        rw [h2] at hval
        exact Bool.noConfusion hval
      · rfl
    unfold CSPConstraint.Sat
    rw [← heq]
    exact hR

/-- One pass of monotone Horn propagation over every constraint in `I`. -/
def hornPass {n : ℕ} : CSPInstance n → (Fin n → Bool) → Option (Fin n → Bool)
  | [], α => some α
  | c :: rest, α =>
    match hornStepConstraint c α with
    | none => none
    | some α' => hornPass rest α'

private theorem hornPass_mono {n : ℕ} :
    ∀ (I : CSPInstance n) (α α' : Fin n → Bool),
      hornPass I α = some α' → tupleLe α α'
  | [], α, α', h => by
    simp only [hornPass, Option.some.injEq] at h
    subst h
    exact tupleLe_refl α
  | c :: rest, α, α', h => by
    simp only [hornPass] at h
    cases hs : hornStepConstraint c α with
    | none => simp [hs] at h
    | some α₁ =>
      simp only [hs] at h
      exact tupleLe_trans (hornStepConstraint_mono hs) (hornPass_mono rest α₁ α' h)

private theorem hornPass_le_sat {n : ℕ} :
    ∀ (I : CSPInstance n) (α β : Fin n → Bool),
      CSPSat β I → tupleLe α β →
      ∃ α', hornPass I α = some α' ∧ tupleLe α' β
  | [], α, _, _, hle => ⟨α, rfl, hle⟩
  | c :: rest, α, β, hsat, hle => by
    have hc : c.Sat β := hsat c List.mem_cons_self
    have hrest : CSPSat β rest := fun d hd => hsat d (List.mem_cons_of_mem _ hd)
    obtain ⟨α₁, hα₁, hle₁⟩ := hornStepConstraint_le_sat hc hle
    obtain ⟨α₂, hα₂, hle₂⟩ := hornPass_le_sat rest α₁ β hrest hle₁
    refine ⟨α₂, ?_, hle₂⟩
    simp [hornPass, hα₁, hα₂]

private theorem hornPass_fixpoint_sat {n : ℕ} :
    ∀ (I : CSPInstance n) (α : Fin n → Bool),
      (∀ c ∈ I, IsHorn c.rel) → hornPass I α = some α → CSPSat α I
  | [], _, _, _ => fun _ hc => by simp at hc
  | c :: rest, α, hHorn, hfix => by
    simp only [hornPass] at hfix
    cases hs : hornStepConstraint c α with
    | none => simp [hs] at hfix
    | some α₁ =>
      simp only [hs] at hfix
      have h1 : tupleLe α α₁ := hornStepConstraint_mono hs
      have h2 : tupleLe α₁ α := hornPass_mono rest α₁ α hfix
      have heq : α₁ = α := tupleLe_antisymm h2 h1
      rw [heq] at hs hfix
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hornStepConstraint_fixpoint_sat (hHorn d List.mem_cons_self) hs
      · exact hornPass_fixpoint_sat rest α
          (fun e he => hHorn e (List.mem_cons_of_mem _ he)) hfix d hd

/-- Hamming weight (number of `true` variables) of a Boolean assignment. -/
def boolWeight {n : ℕ} (α : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun v : Fin n => α v = true)).card

private theorem boolWeight_le {n : ℕ} (α : Fin n → Bool) : boolWeight α ≤ n := by
  calc boolWeight α ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
    _ = n := by simp

private theorem boolWeight_lt_of_tupleLe_ne {n : ℕ} {α α' : Fin n → Bool}
    (hle : tupleLe α α') (hne : α' ≠ α) : boolWeight α < boolWeight α' := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact hle v hv
  · intro heq
    apply hne
    funext v
    have hiff : α v = true ↔ α' v = true := by
      have hv := Finset.ext_iff.mp heq v
      simpa using hv
    cases h1 : α v <;> cases h2 : α' v
    · rfl
    · exact absurd (hiff.mpr h2) (by simp [h1])
    · exact absurd (hiff.mp h1) (by simp [h2])
    · rfl

/-- Fuelled least-fixed-point loop for Horn CSPs. -/
def hornLoop {n : ℕ} : ℕ → CSPInstance n → (Fin n → Bool) → Option (Fin n → Bool)
  | 0, _, _ => none
  | fuel + 1, I, α =>
    match hornPass I α with
    | none => none
    | some α' =>
      if decide (α' = α) then some α else hornLoop fuel I α'

/-- Verified monotone unit-propagation solver for Horn (`AND`-closed) CSPs. -/
def solveHorn {n : ℕ} (I : CSPInstance n) : Option (Fin n → Bool) :=
  hornLoop (n + 1) I (fun _ => false)

private theorem hornLoop_sound {n : ℕ} :
    ∀ (fuel : ℕ) (I : CSPInstance n) (α res : Fin n → Bool),
      (∀ c ∈ I, IsHorn c.rel) →
      hornLoop fuel I α = some res → CSPSat res I
  | 0, _, _, _, _, h => by simp [hornLoop] at h
  | fuel + 1, I, α, res, hHorn, h => by
    simp only [hornLoop] at h
    cases hp : hornPass I α with
    | none => simp [hp] at h
    | some α' =>
      simp only [hp] at h
      split_ifs at h with heq
      · simp only [decide_eq_true_eq] at heq
        simp only [Option.some.injEq] at h
        rw [heq] at hp
        rw [← h]
        exact hornPass_fixpoint_sat I α hHorn hp
      · exact hornLoop_sound fuel I α' res hHorn h

private theorem hornLoop_le_sat {n : ℕ} :
    ∀ (fuel : ℕ) (I : CSPInstance n) (α β res : Fin n → Bool),
      CSPSat β I → tupleLe α β →
      hornLoop fuel I α = some res → tupleLe res β
  | 0, _, _, _, _, _, _, h => by simp [hornLoop] at h
  | fuel + 1, I, α, β, res, hsat, hle, h => by
    simp only [hornLoop] at h
    obtain ⟨α', hα', hle'⟩ := hornPass_le_sat I α β hsat hle
    simp only [hα'] at h
    split_ifs at h with heq
    · simp only [Option.some.injEq] at h
      subst h
      exact hle
    · exact hornLoop_le_sat fuel I α' β res hsat hle' h

private theorem hornLoop_complete {n : ℕ} :
    ∀ (fuel : ℕ) (I : CSPInstance n) (α β : Fin n → Bool),
      CSPSat β I → tupleLe α β →
      n + 1 ≤ boolWeight α + fuel →
      (hornLoop fuel I α).isSome
  | 0, _, α, _, _, _, hfuel => by
    have hw := boolWeight_le α
    omega
  | fuel + 1, I, α, β, hsat, hle, hfuel => by
    simp only [hornLoop]
    obtain ⟨α', hα', hle'⟩ := hornPass_le_sat I α β hsat hle
    simp only [hα']
    split_ifs with heq
    · rfl
    · simp only [decide_eq_true_eq] at heq
      have hlt : boolWeight α < boolWeight α' :=
        boolWeight_lt_of_tupleLe_ne (hornPass_mono I α α' hα') heq
      exact hornLoop_complete fuel I α' β hsat hle' (by omega)

/-- [PROVED] Soundness of `solveHorn`: every returned assignment satisfies `I`. -/
theorem solveHorn_sound {n : ℕ} {I : CSPInstance n}
    (hHorn : ∀ c ∈ I, IsHorn c.rel) {α : Fin n → Bool}
    (hs : solveHorn I = some α) : CSPSat α I :=
  hornLoop_sound (n + 1) I (fun _ => false) α hHorn hs

/-- [PROVED] Completeness of `solveHorn`: every satisfiable Horn CSP returns an assignment. -/
theorem solveHorn_complete {n : ℕ} {I : CSPInstance n}
    (hsat : CSPSatisfiable I) : (solveHorn I).isSome := by
  obtain ⟨β, hβ⟩ := hsat
  exact hornLoop_complete (n + 1) I (fun _ => false) β hβ (tupleLe_false β) (by omega)

/-- [PROVED] `solveHorn` decides satisfiability of Horn CSPs. -/
theorem solveHorn_isSome_iff {n : ℕ} {I : CSPInstance n}
    (hHorn : ∀ c ∈ I, IsHorn c.rel) :
    (solveHorn I).isSome ↔ CSPSatisfiable I := by
  constructor
  · intro h
    obtain ⟨α, hα⟩ := Option.isSome_iff_exists.mp h
    exact ⟨α, solveHorn_sound hHorn hα⟩
  · exact solveHorn_complete

/-- [PROVED] `solveHorn` returns the coordinatewise-minimum satisfying assignment of `I`. -/
theorem solveHorn_min {n : ℕ} {I : CSPInstance n} {α β : Fin n → Bool}
    (hs : solveHorn I = some α) (hβ : CSPSat β I) : tupleLe α β :=
  hornLoop_le_sat (n + 1) I (fun _ => false) β α hβ (tupleLe_false β) hs

/-- Number of constraint-propagation steps performed by `hornLoop`. -/
def hornLoopCost {n : ℕ} : ℕ → CSPInstance n → (Fin n → Bool) → ℕ
  | 0, _, _ => 0
  | fuel + 1, I, α =>
    match hornPass I α with
    | none => I.length
    | some α' =>
      if decide (α' = α) then I.length else I.length + hornLoopCost fuel I α'

/-- Number of constraint-propagation steps performed by `solveHorn`. -/
def solveHornCost {n : ℕ} (I : CSPInstance n) : ℕ :=
  hornLoopCost (n + 1) I (fun _ => false)

private theorem hornLoopCost_le {n : ℕ} :
    ∀ (fuel : ℕ) (I : CSPInstance n) (α : Fin n → Bool),
      hornLoopCost fuel I α ≤ fuel * I.length
  | 0, _, _ => by simp [hornLoopCost]
  | fuel + 1, I, α => by
    simp only [hornLoopCost]
    cases hp : hornPass I α with
    | none =>
      dsimp only
      rw [Nat.add_mul, Nat.one_mul]
      omega
    | some α' =>
      dsimp only
      split_ifs
      · rw [Nat.add_mul, Nat.one_mul]
        omega
      · have ih := hornLoopCost_le fuel I α'
        rw [Nat.add_mul, Nat.one_mul]
        omega

/-- [PROVED] `O(n · |I|)` constraint-propagation bound for `solveHorn`. -/
theorem solveHornCost_le {n : ℕ} (I : CSPInstance n) :
    solveHornCost I ≤ (n + 1) * I.length :=
  hornLoopCost_le (n + 1) I (fun _ => false)

/-! ## Section 4: Class 4 — Dual-Horn (`OR`-closed) via Bitwise Negation -/

/-- Bitwise negation of a Boolean tuple. -/
def negTuple {k : ℕ} (t : Fin k → Bool) : Fin k → Bool := fun i => !(t i)

theorem negTuple_negTuple {k : ℕ} (t : Fin k → Bool) : negTuple (negTuple t) = t := by
  funext i
  simp [negTuple]

/-- Bitwise dual of a Boolean relation: `(dualRel R) t = R (¬t)`. -/
def dualRel {k : ℕ} (R : BoolRel k) : BoolRel k := fun t => R (negTuple t)

/-- Dualize a constraint by replacing its relation with `dualRel`. -/
def dualConstraint {n : ℕ} (c : CSPConstraint n) : CSPConstraint n :=
  ⟨c.arity, dualRel c.rel, c.scope⟩

/-- Dualize a CSP instance constraint-by-constraint. -/
def dualInstance {n : ℕ} (I : CSPInstance n) : CSPInstance n :=
  I.map dualConstraint

/-- [PROVED] A relation `R` is Dual-Horn (`OR`-closed) iff `dualRel R` is Horn (`AND`-closed). -/
theorem isHorn_dualRel_iff {k : ℕ} (R : BoolRel k) :
    IsHorn (dualRel R) ↔ IsDualHorn R := by
  rw [isHorn_iff, isDualHorn_iff]
  constructor
  · intro h x y hx hy
    have h1 : dualRel R (negTuple x) = true := by
      simp [dualRel, negTuple_negTuple, hx]
    have h2 : dualRel R (negTuple y) = true := by
      simp [dualRel, negTuple_negTuple, hy]
    have h3 := h (negTuple x) (negTuple y) h1 h2
    have heq : negTuple (fun i => negTuple x i && negTuple y i) = fun i => x i || y i := by
      funext i
      simp [negTuple]
    simpa [dualRel, heq] using h3
  · intro h x y hx hy
    have h3 := h (negTuple x) (negTuple y) hx hy
    have heq : (fun i => negTuple x i || negTuple y i) = negTuple (fun i => x i && y i) := by
      funext i
      simp [negTuple]
    simpa [dualRel, heq] using h3

/-- [PROVED] Satisfaction equivalence between an instance and its bitwise dual. -/
theorem cspSat_dualInstance_iff {n : ℕ} (α : Fin n → Bool) (I : CSPInstance n) :
    CSPSat α (dualInstance I) ↔ CSPSat (negTuple α) I := by
  constructor
  · intro h c hc
    have hc' := h (dualConstraint c) (List.mem_map_of_mem hc)
    exact hc'
  · intro h c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact h d hd

/-- Verified polynomial-time solver for Dual-Horn (`OR`-closed) CSPs via bitwise dualization. -/
def solveDualHorn {n : ℕ} (I : CSPInstance n) : Option (Fin n → Bool) :=
  (solveHorn (dualInstance I)).map negTuple

/-- [PROVED] Soundness of `solveDualHorn`. -/
theorem solveDualHorn_sound {n : ℕ} {I : CSPInstance n}
    (hDual : ∀ c ∈ I, IsDualHorn c.rel) {α : Fin n → Bool}
    (hs : solveDualHorn I = some α) : CSPSat α I := by
  unfold solveDualHorn at hs
  obtain ⟨β, hβ, rfl⟩ := Option.map_eq_some_iff.mp hs
  have hHorn : ∀ c ∈ dualInstance I, IsHorn c.rel := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact (isHorn_dualRel_iff d.rel).mpr (hDual d hd)
  exact (cspSat_dualInstance_iff β I).mp (solveHorn_sound hHorn hβ)

/-- [PROVED] Completeness of `solveDualHorn`. -/
theorem solveDualHorn_complete {n : ℕ} {I : CSPInstance n}
    (hsat : CSPSatisfiable I) : (solveDualHorn I).isSome := by
  unfold solveDualHorn
  rw [Option.isSome_map]
  obtain ⟨α, hα⟩ := hsat
  refine solveHorn_complete ⟨negTuple α, ?_⟩
  rw [cspSat_dualInstance_iff, negTuple_negTuple]
  exact hα

/-- [PROVED] `solveDualHorn` decides satisfiability of Dual-Horn CSPs. -/
theorem solveDualHorn_isSome_iff {n : ℕ} {I : CSPInstance n}
    (hDual : ∀ c ∈ I, IsDualHorn c.rel) :
    (solveDualHorn I).isSome ↔ CSPSatisfiable I := by
  constructor
  · intro h
    obtain ⟨α, hα⟩ := Option.isSome_iff_exists.mp h
    exact ⟨α, solveDualHorn_sound hDual hα⟩
  · exact solveDualHorn_complete

/-- Constraint-propagation cost of `solveDualHorn`. -/
def solveDualHornCost {n : ℕ} (I : CSPInstance n) : ℕ :=
  solveHornCost (dualInstance I)

/-- [PROVED] `O(n · |I|)` constraint-propagation bound for `solveDualHorn`. -/
theorem solveDualHornCost_le {n : ℕ} (I : CSPInstance n) :
    solveDualHornCost I ≤ (n + 1) * I.length := by
  simpa [solveDualHornCost, dualInstance] using solveHornCost_le (dualInstance I)

/-! ## Section 5: Class 5 — Bijunctive (`MAJ`-closed), Baker–Pixley 2-CNF & 2-SAT Solver -/

/-- A Boolean literal on `n` variables: `(v, true)` denotes `x_v`, `(v, false)` denotes `¬x_v`. -/
abbrev Lit (n : ℕ) := Fin n × Bool

/-- Complement of a literal. -/
def Lit.neg {n : ℕ} (ℓ : Lit n) : Lit n := (ℓ.1, !ℓ.2)

theorem Lit.neg_neg {n : ℕ} (ℓ : Lit n) : ℓ.neg.neg = ℓ := by
  cases ℓ with
  | mk v p => simp [Lit.neg]

/-- Evaluation of a literal under an assignment `α`. -/
def satLit {n : ℕ} (α : Fin n → Bool) (ℓ : Lit n) : Bool :=
  decide (α ℓ.1 = ℓ.2)

theorem satLit_eq_true_iff {n : ℕ} (α : Fin n → Bool) (ℓ : Lit n) :
    satLit α ℓ = true ↔ α ℓ.1 = ℓ.2 := by
  simp [satLit]

theorem satLit_neg {n : ℕ} (α : Fin n → Bool) (ℓ : Lit n) :
    satLit α ℓ.neg = !(satLit α ℓ) := by
  cases ℓ with
  | mk v p =>
    cases h : α v <;> cases p <;> simp [satLit, Lit.neg, h]

/-- A 2-CNF clause over `k` variables: either the empty clause `bot` or a binary clause `ℓ₁ ∨ ℓ₂`. -/
inductive Clause2 (k : ℕ) where
  | bot : Clause2 k
  | bin (ℓ₁ ℓ₂ : Lit k) : Clause2 k
  deriving DecidableEq

/-- A 2-CNF formula over `k` variables. -/
abbrev TwoCNF (k : ℕ) := List (Clause2 k)

/-- Satisfaction of a `Clause2`. -/
def Clause2.Sat {k : ℕ} (t : Fin k → Bool) : Clause2 k → Prop
  | .bot => False
  | .bin ℓ₁ ℓ₂ => satLit t ℓ₁ = true ∨ satLit t ℓ₂ = true

instance {k : ℕ} (t : Fin k → Bool) (C : Clause2 k) : Decidable (C.Sat t) := by
  cases C <;> unfold Clause2.Sat <;> infer_instance

/-- Satisfaction of a `TwoCNF`. -/
def TwoCNF.Sat {k : ℕ} (t : Fin k → Bool) (F : TwoCNF k) : Prop :=
  ∀ C ∈ F, C.Sat t

instance {k : ℕ} (t : Fin k → Bool) (F : TwoCNF k) : Decidable (F.Sat t) :=
  inferInstanceAs (Decidable (∀ C ∈ F, _))

/-- A tuple `t` belongs to the intersection of all 2-variable projections of `R` (and `R` is
nonempty). -/
def Proj2Sat {k : ℕ} (R : BoolRel k) (t : Fin k → Bool) : Prop :=
  (∃ x : Fin k → Bool, R x = true) ∧
  ∀ i j : Fin k, ∃ x : Fin k → Bool, R x = true ∧ x i = t i ∧ x j = t j

private theorem maj3_eq_of_ab {a b c d : Bool} (ha : a = d) (hb : b = d) : maj3 a b c = d := by
  revert a b c d ha hb; decide

private theorem maj3_eq_of_bc {a b c d : Bool} (hb : b = d) (hc : c = d) : maj3 a b c = d := by
  revert a b c d hb hc; decide

private theorem maj3_eq_of_ac {a b c d : Bool} (ha : a = d) (hc : c = d) : maj3 a b c = d := by
  revert a b c d ha hc; decide

private theorem baker_pixley_aux {k : ℕ} {R : BoolRel k} (hR : IsBijunctive R)
    {t : Fin k → Bool} (hproj : Proj2Sat R t) :
    ∀ (m : ℕ) (S : Finset (Fin k)), S.card = m →
      ∃ x : Fin k → Bool, R x = true ∧ ∀ i ∈ S, x i = t i := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro S hcard
    by_cases h0 : m = 0
    · obtain ⟨x, hx⟩ := hproj.1
      refine ⟨x, hx, fun i hi => ?_⟩
      have hemp : S = ∅ := Finset.card_eq_zero.mp (hcard.trans h0)
      rw [hemp] at hi
      exact absurd hi (Finset.notMem_empty i)
    by_cases h1 : m = 1
    · have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a, ha⟩ := hne
      obtain ⟨x, hx, hxa, _⟩ := hproj.2 a a
      refine ⟨x, hx, fun i hi => ?_⟩
      have hcard1 : S.card = 1 := hcard.trans h1
      obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hcard1
      simp only [Finset.mem_singleton] at ha hi
      subst ha; subst hi
      exact hxa
    by_cases h2 : m = 2
    · have hcard2 : S.card = 2 := hcard.trans h2
      obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp hcard2
      obtain ⟨x, hx, hxa, hxb⟩ := hproj.2 a b
      refine ⟨x, hx, fun i hi => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact hxa
      · exact hxb
    · have hm3 : 3 ≤ m := by omega
      have hpos1 : 0 < S.card := by omega
      obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos1
      have hpos2 : 0 < (S.erase a).card := by
        rw [Finset.card_erase_of_mem ha]; omega
      obtain ⟨b, hb_er⟩ := Finset.card_pos.mp hpos2
      have hba : b ≠ a := (Finset.mem_erase.mp hb_er).1
      have hb : b ∈ S := (Finset.mem_erase.mp hb_er).2
      have hpos3 : 0 < ((S.erase a).erase b).card := by
        rw [Finset.card_erase_of_mem hb_er, Finset.card_erase_of_mem ha]; omega
      obtain ⟨c, hc_er⟩ := Finset.card_pos.mp hpos3
      have hcb : c ≠ b := (Finset.mem_erase.mp hc_er).1
      have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_er).2).1
      have hc : c ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_er).2).2
      have hca_lt : (S.erase a).card < m := by rw [Finset.card_erase_of_mem ha]; omega
      have hcb_lt : (S.erase b).card < m := by rw [Finset.card_erase_of_mem hb]; omega
      have hcc_lt : (S.erase c).card < m := by rw [Finset.card_erase_of_mem hc]; omega
      obtain ⟨x, hxR, hxS⟩ := ih (S.erase a).card hca_lt (S.erase a) rfl
      obtain ⟨y, hyR, hyS⟩ := ih (S.erase b).card hcb_lt (S.erase b) rfl
      obtain ⟨z, hzR, hzS⟩ := ih (S.erase c).card hcc_lt (S.erase c) rfl
      refine ⟨fun i => maj3 (x i) (y i) (z i), (isBijunctive_iff R).mp hR x y z hxR hyR hzR, ?_⟩
      intro i hi
      by_cases hia : i = a
      · have hib : i ≠ b := hia ▸ hba.symm
        have hic : i ≠ c := hia ▸ hca.symm
        exact maj3_eq_of_bc
          (hyS i (Finset.mem_erase.mpr ⟨hib, hi⟩))
          (hzS i (Finset.mem_erase.mpr ⟨hic, hi⟩))
      · by_cases hib : i = b
        · have hic : i ≠ c := hib ▸ hcb.symm
          exact maj3_eq_of_ac
            (hxS i (Finset.mem_erase.mpr ⟨hia, hi⟩))
            (hzS i (Finset.mem_erase.mpr ⟨hic, hi⟩))
        · exact maj3_eq_of_ab
            (hxS i (Finset.mem_erase.mpr ⟨hia, hi⟩))
            (hyS i (Finset.mem_erase.mpr ⟨hib, hi⟩))

/-- [PROVED] **Baker–Pixley Lemma for Majority**: if `R` is `MAJ`-closed and `t` agrees with `R`
on every 2-variable projection (with `R` nonempty), then `t ∈ R`. -/
theorem baker_pixley_maj {k : ℕ} {R : BoolRel k} (hR : IsBijunctive R)
    {t : Fin k → Bool} (hproj : Proj2Sat R t) : R t = true := by
  obtain ⟨x, hxR, hxall⟩ := baker_pixley_aux hR hproj (Finset.univ : Finset (Fin k)).card
    Finset.univ rfl
  have heq : x = t := funext fun i => hxall i (Finset.mem_univ i)
  rwa [heq] at hxR

/-- Computable canonical 2-CNF encoding of a `k`-ary Boolean relation `R`: forbids every pair
of literal assignments `(i ↦ p, j ↦ q)` that never occurs in `R`. -/
def toTwoCNF {k : ℕ} (R : BoolRel k) : TwoCNF k :=
  let satTuples := (allTuples k).filter (fun x => R x)
  if satTuples.isEmpty then
    [Clause2.bot]
  else
    let lits : List (Lit k) :=
      (List.finRange k).flatMap (fun i => [(i, false), (i, true)])
    lits.flatMap fun ℓ₁ =>
      lits.filterMap fun ℓ₂ =>
        if satTuples.any (fun x => decide (x ℓ₁.1 = ℓ₁.2 && x ℓ₂.1 = ℓ₂.2)) then
          none
        else
          some (Clause2.bin (Lit.neg ℓ₁) (Lit.neg ℓ₂))

private theorem mem_lits {k : ℕ} (ℓ : Lit k) :
    ℓ ∈ (List.finRange k).flatMap (fun i => [(i, false), (i, true)]) := by
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨ℓ.1, List.mem_finRange ℓ.1, ?_⟩
  cases ℓ with
  | mk i b => cases b <;> simp

/-- [PROVED] `toTwoCNF R` accepts a tuple `t` iff `t` satisfies `Proj2Sat R`. -/
theorem toTwoCNF_sat_iff_proj2 {k : ℕ} (R : BoolRel k) (t : Fin k → Bool) :
    (toTwoCNF R).Sat t ↔ Proj2Sat R t := by
  unfold toTwoCNF
  dsimp only
  split_ifs with hemp
  · have hno : ∀ x : Fin k → Bool, R x = false := by
      intro x
      cases hx : R x
      · rfl
      · exfalso
        have hmem : x ∈ (allTuples k).filter (fun y => R y) := by
          simp [mem_allTuples, hx]
        have hnil : (allTuples k).filter (fun y => R y) = [] := List.isEmpty_iff.mp hemp
        rw [hnil] at hmem
        simp at hmem
    constructor
    · intro h
      exact False.elim (h Clause2.bot List.mem_cons_self)
    · rintro ⟨⟨x, hx⟩, _⟩
      rw [hno x] at hx
      exact Bool.noConfusion hx
  · have hne : ∃ x : Fin k → Bool, R x = true := by
      cases hL : (allTuples k).filter (fun x => R x) with
      | nil =>
        rw [hL] at hemp
        simp at hemp
      | cons x _ =>
        have hmem : x ∈ (allTuples k).filter (fun y => R y) := by
          rw [hL]; exact List.mem_cons_self
        exact ⟨x, (List.mem_filter.mp hmem).2⟩
    constructor
    · intro hsat
      refine ⟨hne, fun i j => ?_⟩
      by_contra hno
      push Not at hno
      have hany : ((allTuples k).filter (fun x => R x)).any
          (fun x => decide (x i = t i && x j = t j)) = false := by
        rw [List.any_eq_false]
        intro x hx
        have hxR : R x = true := (List.mem_filter.mp hx).2
        simp only [decide_eq_true_eq, Bool.and_eq_true, not_and]
        exact hno x hxR
      let ℓ₁ : Lit k := (i, t i)
      let ℓ₂ : Lit k := (j, t j)
      have hCmem : Clause2.bin (Lit.neg ℓ₁) (Lit.neg ℓ₂) ∈
          ((List.finRange k).flatMap (fun i => [(i, false), (i, true)])).flatMap (fun a =>
            ((List.finRange k).flatMap (fun i => [(i, false), (i, true)])).filterMap (fun b =>
              if ((allTuples k).filter (fun x => R x)).any
                  (fun x => decide (x a.1 = a.2 && x b.1 = b.2)) then
                none
              else
                some (Clause2.bin (Lit.neg a) (Lit.neg b)))) := by
        rw [List.mem_flatMap]
        refine ⟨ℓ₁, mem_lits ℓ₁, ?_⟩
        rw [List.mem_filterMap]
        refine ⟨ℓ₂, mem_lits ℓ₂, ?_⟩
        dsimp only [ℓ₁, ℓ₂]
        rw [hany]
        rfl
      have hCsat := hsat (Clause2.bin (Lit.neg ℓ₁) (Lit.neg ℓ₂)) hCmem
      have hf1 : satLit t (Lit.neg ℓ₁) = false := by
        rw [satLit_neg]
        simp [satLit, ℓ₁]
      have hf2 : satLit t (Lit.neg ℓ₂) = false := by
        rw [satLit_neg]
        simp [satLit, ℓ₂]
      rcases hCsat with h1 | h2
      · rw [hf1] at h1; exact Bool.noConfusion h1
      · rw [hf2] at h2; exact Bool.noConfusion h2
    · intro hproj C hC
      rw [List.mem_flatMap] at hC
      obtain ⟨ℓ₁, _, hC⟩ := hC
      rw [List.mem_filterMap] at hC
      obtain ⟨ℓ₂, _, hC⟩ := hC
      cases hany : ((allTuples k).filter (fun x => R x)).any
          (fun x => decide (x ℓ₁.1 = ℓ₁.2 && x ℓ₂.1 = ℓ₂.2)) with
      | true =>
        simp only [hany, ↓reduceIte] at hC
        cases hC
      | false =>
        simp only [hany, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hC
        subst hC
        dsimp only [Clause2.Sat]
        rw [satLit_neg, satLit_neg]
        by_contra hboth
        push Not at hboth
        obtain ⟨h1, h2⟩ := hboth
        have ht1 : t ℓ₁.1 = ℓ₁.2 := by
          have h1' : satLit t ℓ₁ = true := by
            cases h : satLit t ℓ₁
            · exfalso; exact h1 (by simp [h])
            · rfl
          exact (satLit_eq_true_iff t ℓ₁).mp h1'
        have ht2 : t ℓ₂.1 = ℓ₂.2 := by
          have h2' : satLit t ℓ₂ = true := by
            cases h : satLit t ℓ₂
            · exfalso; exact h2 (by simp [h])
            · rfl
          exact (satLit_eq_true_iff t ℓ₂).mp h2'
        obtain ⟨x, hxR, hx1, hx2⟩ := hproj.2 ℓ₁.1 ℓ₂.1
        have htrue : ((allTuples k).filter (fun x => R x)).any
            (fun x => decide (x ℓ₁.1 = ℓ₁.2 && x ℓ₂.1 = ℓ₂.2)) = true := by
          rw [List.any_eq_true]
          refine ⟨x, List.mem_filter.mpr ⟨mem_allTuples x, hxR⟩, ?_⟩
          simp [hx1, hx2, ht1, ht2]
        rw [hany] at htrue
        exact Bool.noConfusion htrue

/-- [PROVED] Every 2-CNF formula defines a `MAJ`-closed (bijunctive) Boolean relation. -/
theorem twoCNF_isBijunctive {k : ℕ} (F : TwoCNF k) :
    IsBijunctive (fun t => decide (F.Sat t)) := by
  rw [isBijunctive_iff]
  intro x y z hx hy hz
  simp only [decide_eq_true_eq] at hx hy hz ⊢
  intro C hC
  cases C with
  | bot => exact False.elim (hx Clause2.bot hC)
  | bin ℓ₁ ℓ₂ =>
    have hxC := hx (Clause2.bin ℓ₁ ℓ₂) hC
    have hyC := hy (Clause2.bin ℓ₁ ℓ₂) hC
    have hzC := hz (Clause2.bin ℓ₁ ℓ₂) hC
    simp only [Clause2.Sat, satLit_eq_true_iff] at hxC hyC hzC ⊢
    rcases hxC with hx1 | hx2 <;> rcases hyC with hy1 | hy2 <;> rcases hzC with hz1 | hz2
    · exact Or.inl (maj3_eq_of_ab hx1 hy1)
    · exact Or.inl (maj3_eq_of_ab hx1 hy1)
    · exact Or.inl (maj3_eq_of_ac hx1 hz1)
    · exact Or.inr (maj3_eq_of_bc hy2 hz2)
    · exact Or.inl (maj3_eq_of_bc hy1 hz1)
    · exact Or.inr (maj3_eq_of_ac hx2 hz2)
    · exact Or.inr (maj3_eq_of_ab hx2 hy2)
    · exact Or.inr (maj3_eq_of_ab hx2 hy2)

/-- [PROVED] **Baker–Pixley / Schaefer Bijunctive Projection Theorem**: a Boolean relation `R`
is bijunctive (`MAJ`-closed) iff it equals the intersection of its 2-variable projections. -/
theorem bijunctive_iff_proj2 {k : ℕ} (R : BoolRel k) :
    IsBijunctive R ↔ ∀ t : Fin k → Bool, R t = true ↔ Proj2Sat R t := by
  constructor
  · intro hR t
    constructor
    · intro ht
      exact ⟨⟨t, ht⟩, fun i j => ⟨t, ht, rfl, rfl⟩⟩
    · exact baker_pixley_maj hR
  · intro hiff
    have heq : R = fun t => decide ((toTwoCNF R).Sat t) := by
      funext t
      cases h : R t
      · simp only [Bool.false_eq, decide_eq_false_iff_not]
        intro hsat
        have ht : R t = true := (hiff t).mpr ((toTwoCNF_sat_iff_proj2 R t).mp hsat)
        rw [h] at ht
        exact Bool.noConfusion ht
      · simp only [Bool.true_eq, decide_eq_true_eq]
        exact (toTwoCNF_sat_iff_proj2 R t).mpr ((hiff t).mp h)
    rw [heq]
    exact twoCNF_isBijunctive (toTwoCNF R)

/-- [PROVED] **Schaefer Bijunctive = 2-CNF Equivalence**: `R` is `MAJ`-closed iff it is the
solution set of a 2-CNF formula. -/
theorem bijunctive_iff_2cnf {k : ℕ} (R : BoolRel k) :
    IsBijunctive R ↔ ∃ F : TwoCNF k, ∀ t : Fin k → Bool, R t = true ↔ F.Sat t := by
  constructor
  · intro hR
    refine ⟨toTwoCNF R, fun t => ?_⟩
    rw [toTwoCNF_sat_iff_proj2, ← (bijunctive_iff_proj2 R).mp hR t]
  · rintro ⟨F, hF⟩
    have heq : R = fun t => decide (F.Sat t) := by
      funext t
      cases h : R t
      · simp only [Bool.false_eq, decide_eq_false_iff_not]
        intro hs
        have := (hF t).mpr hs
        rw [h] at this
        exact Bool.noConfusion this
      · simp only [Bool.true_eq, decide_eq_true_eq]
        exact (hF t).mp h
    rw [heq]
    exact twoCNF_isBijunctive F

/-- [PROVED] For a bijunctive relation `R`, `toTwoCNF R` is an exact 2-CNF representation of `R`. -/
theorem toTwoCNF_sat_iff {k : ℕ} {R : BoolRel k} (hR : IsBijunctive R) (t : Fin k → Bool) :
    R t = true ↔ (toTwoCNF R).Sat t := by
  rw [toTwoCNF_sat_iff_proj2, ← (bijunctive_iff_proj2 R).mp hR t]

/-! ### Verified Polynomial-Time 2-SAT Implication-Graph Reachability Solver -/

/-- A binary 2-SAT clause `ℓ₁ ∨ ℓ₂`. -/
abbrev BinClause (n : ℕ) := Lit n × Lit n

/-- A 2-SAT formula is a list of binary clauses. -/
abbrev TwoSATFormula (n : ℕ) := List (BinClause n)

/-- Satisfaction of a 2-SAT formula `F`. -/
def TwoSATSat {n : ℕ} (α : Fin n → Bool) (F : TwoSATFormula n) : Prop :=
  ∀ C ∈ F, satLit α C.1 = true ∨ satLit α C.2 = true

/-- Directed implication graph on the `2n` literals of `Fin n`. -/
abbrev ImplicationGraph (n : ℕ) := List (Lit n × Lit n)

/-- Implication graph edges induced by a 2-SAT formula `F`: each clause `(ℓ₁, ℓ₂)` yields
`ℓ₁.neg → ℓ₂` and `ℓ₂.neg → ℓ₁`. -/
def implicationEdges {n : ℕ} (F : TwoSATFormula n) : ImplicationGraph n :=
  F.flatMap fun C => [(C.1.neg, C.2), (C.2.neg, C.1)]

theorem implicationEdges_length {n : ℕ} (F : TwoSATFormula n) :
    (implicationEdges F).length = 2 * F.length := by
  induction F with
  | nil => rfl
  | cons C rest ih =>
    simp only [implicationEdges, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

/-- Directed reachability in an implication graph `G`. -/
inductive Reach {n : ℕ} (G : ImplicationGraph n) : Lit n → Lit n → Prop where
  | refl (u : Lit n) : Reach G u u
  | step {u v w : Lit n} : Reach G u v → (v, w) ∈ G → Reach G u w

theorem Reach.trans {n : ℕ} {G : ImplicationGraph n} {u v w : Lit n}
    (h1 : Reach G u v) (h2 : Reach G v w) : Reach G u w := by
  induction h2 with
  | refl => exact h1
  | step _ he ih => exact Reach.step ih he

theorem Reach.single {n : ℕ} {G : ImplicationGraph n} {u v : Lit n}
    (he : (u, v) ∈ G) : Reach G u v :=
  Reach.step (Reach.refl u) he

theorem Reach.mono {n : ℕ} {G₁ G₂ : ImplicationGraph n} (hsub : ∀ e ∈ G₁, e ∈ G₂)
    {u v : Lit n} (h : Reach G₁ u v) : Reach G₂ u v := by
  induction h with
  | refl => exact Reach.refl u
  | step _ he ih => exact Reach.step ih (hsub _ he)

/-- One Bellman-Ford / BFS relaxation step in the implication graph `G`. -/
def reachStep {n : ℕ} (G : ImplicationGraph n) (S : Finset (Lit n)) : Finset (Lit n) :=
  S ∪ ((G.filter (fun e => decide (e.1 ∈ S))).map Prod.snd).toFinset

/-- `k` iterations of `reachStep`. -/
def reachIter {n : ℕ} (G : ImplicationGraph n) : ℕ → Finset (Lit n) → Finset (Lit n)
  | 0, S => S
  | k + 1, S => reachIter G k (reachStep G S)

/-- Computable set of all literals reachable from `start` in `G` (runs `2n` relaxation rounds). -/
def reachSet {n : ℕ} (G : ImplicationGraph n) (start : Lit n) : Finset (Lit n) :=
  reachIter G (2 * n) {start}

private theorem subset_reachStep {n : ℕ} (G : ImplicationGraph n) (S : Finset (Lit n)) :
    S ⊆ reachStep G S :=
  Finset.subset_union_left

private theorem subset_reachIter {n : ℕ} (G : ImplicationGraph n) :
    ∀ (k : ℕ) (S : Finset (Lit n)), S ⊆ reachIter G k S
  | 0, _ => Finset.Subset.rfl
  | k + 1, S => (subset_reachStep G S).trans (subset_reachIter G k (reachStep G S))

private theorem reachIter_of_fixpoint {n : ℕ} (G : ImplicationGraph n) :
    ∀ (k : ℕ) (S : Finset (Lit n)), reachStep G S = S → reachIter G k S = S
  | 0, _, _ => rfl
  | k + 1, S, h => by
    simp only [reachIter, h]
    exact reachIter_of_fixpoint G k S h

private theorem reachIter_fixpoint {n : ℕ} (G : ImplicationGraph n) :
    ∀ (k : ℕ) (S : Finset (Lit n)),
      2 * n + 1 ≤ S.card + k →
      reachStep G (reachIter G k S) = reachIter G k S
  | 0, S, hk => by
    have hle : S.card ≤ 2 * n := by
      calc S.card ≤ Fintype.card (Lit n) := Finset.card_le_univ S
        _ = n * 2 := by simp [Fintype.card_prod]
        _ = 2 * n := Nat.mul_comm n 2
    omega
  | k + 1, S, hk => by
    by_cases hfix : reachStep G S = S
    · simp only [reachIter, hfix, reachIter_of_fixpoint G k S hfix]
    · have hss : S ⊂ reachStep G S :=
        Finset.ssubset_iff_subset_ne.mpr ⟨subset_reachStep G S, fun h => hfix h.symm⟩
      have hlt : S.card < (reachStep G S).card := Finset.card_lt_card hss
      exact reachIter_fixpoint G k (reachStep G S) (by omega)

private theorem reachIter_sound {n : ℕ} (G : ImplicationGraph n) :
    ∀ (k : ℕ) (S : Finset (Lit n)) (v : Lit n),
      v ∈ reachIter G k S → ∃ u ∈ S, Reach G u v
  | 0, S, v, hv => ⟨v, hv, Reach.refl v⟩
  | k + 1, S, v, hv => by
    obtain ⟨w, hw, hwv⟩ := reachIter_sound G k (reachStep G S) v hv
    simp only [reachStep, Finset.mem_union, List.mem_toFinset, List.mem_map,
      List.mem_filter, decide_eq_true_eq] at hw
    rcases hw with hwS | ⟨⟨u, w'⟩, ⟨he, huS⟩, rfl⟩
    · exact ⟨w, hwS, hwv⟩
    · exact ⟨u, huS, (Reach.single he).trans hwv⟩

/-- [PROVED] `reachSet G u` computes exact directed reachability from `u` in `G`. -/
theorem mem_reachSet_iff {n : ℕ} (G : ImplicationGraph n) (u v : Lit n) :
    v ∈ reachSet G u ↔ Reach G u v := by
  constructor
  · intro hv
    obtain ⟨w, hw, hwv⟩ := reachIter_sound G (2 * n) {u} v hv
    simp only [Finset.mem_singleton] at hw
    rwa [hw] at hwv
  · intro h
    have hfix : reachStep G (reachSet G u) = reachSet G u := by
      unfold reachSet
      apply reachIter_fixpoint G (2 * n) {u}
      simp
    induction h with
    | refl =>
      exact subset_reachIter G (2 * n) {u} (Finset.mem_singleton_self u)
    | @step a b _ hab ih =>
      rw [← hfix]
      simp only [reachStep, Finset.mem_union, List.mem_toFinset, List.mem_map,
        List.mem_filter, decide_eq_true_eq]
      exact Or.inr ⟨(a, b), ⟨hab, ih⟩, rfl⟩

/-- Consistency of an implication graph `G`: no variable `v` has both `¬x_v ⇝ x_v` and
`x_v ⇝ ¬x_v`. -/
def GraphConsistent {n : ℕ} (G : ImplicationGraph n) : Prop :=
  ∀ v : Fin n, ¬ (Reach G (v, false) (v, true) ∧ Reach G (v, true) (v, false))

private theorem reach_cons_iff {n : ℕ} (G : ImplicationGraph n) (e : Lit n × Lit n)
    (u v : Lit n) :
    Reach (e :: G) u v ↔ Reach G u v ∨ (Reach G u e.1 ∧ Reach G e.2 v) := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl (Reach.refl u)
    | @step a b _ hab ih =>
      rcases List.mem_cons.mp hab with heq | habG
      · cases e with
        | mk e1 e2 =>
          injection heq with ha hb
          subst ha; subst hb
          rcases ih with hGa | ⟨hGu1, _⟩
          · exact Or.inr ⟨hGa, Reach.refl b⟩
          · exact Or.inr ⟨hGu1, Reach.refl b⟩
      · rcases ih with hGa | ⟨hGu1, hG2a⟩
        · exact Or.inl (Reach.step hGa habG)
        · exact Or.inr ⟨hGu1, Reach.step hG2a habG⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Reach.mono (fun _ he => List.mem_cons_of_mem _ he) h
    · exact (Reach.mono (fun _ he => List.mem_cons_of_mem _ he) h1).trans
        ((Reach.single List.mem_cons_self).trans
          (Reach.mono (fun _ he => List.mem_cons_of_mem _ he) h2))

/-- [PROVED] **Unit-Extension Consistency Lemma**: adding the unit-clause edge `ℓ.neg → ℓ`
preserves graph consistency whenever `ℓ` cannot reach `ℓ.neg` in `G`. -/
theorem graphConsistent_cons_unit {n : ℕ} {G : ImplicationGraph n}
    (hcons : GraphConsistent G) {ℓ : Lit n} (hno : ¬ Reach G ℓ ℓ.neg) :
    GraphConsistent ((ℓ.neg, ℓ) :: G) := by
  intro v ⟨hft, htf⟩
  rw [reach_cons_iff] at hft htf
  rcases hft with hftG | ⟨h1, h2⟩ <;> rcases htf with htfG | ⟨h3, h4⟩
  · exact hcons v ⟨hftG, htfG⟩
  · exact hno (h4.trans (hftG.trans h3))
  · exact hno (h2.trans (htfG.trans h1))
  · exact hno (h4.trans h1)

/-- Sequential variable-fixing loop for 2-SAT over a consistent implication graph. -/
def solve2SATLoop {n : ℕ} (G : ImplicationGraph n) (α : Fin n → Bool) :
    List (Fin n) → ImplicationGraph n × (Fin n → Bool)
  | [] => (G, α)
  | v :: vs =>
    if (v, false) ∈ reachSet G (v, true) then
      solve2SATLoop (((v, true), (v, false)) :: G) (Function.update α v false) vs
    else
      solve2SATLoop (((v, false), (v, true)) :: G) (Function.update α v true) vs

/-- Computable consistency check for an implication graph `G`. -/
def checkGraphConsistent {n : ℕ} (G : ImplicationGraph n) : Bool :=
  (List.finRange n).all fun v =>
    !((v, true) ∈ reachSet G (v, false) && (v, false) ∈ reachSet G (v, true))

theorem checkGraphConsistent_eq_true_iff {n : ℕ} (G : ImplicationGraph n) :
    checkGraphConsistent G = true ↔ GraphConsistent G := by
  simp only [checkGraphConsistent, List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, mem_reachSet_iff, GraphConsistent]
  constructor
  · intro h v ⟨h1, h2⟩
    rcases h v (List.mem_finRange v) with hnot1 | hnot2
    · exact hnot1 h1
    · exact hnot2 h2
  · intro h v _
    by_cases h1 : Reach G (v, false) (v, true)
    · exact Or.inr (fun h2 => h v ⟨h1, h2⟩)
    · exact Or.inl h1

/-- Verified polynomial-time 2-SAT solver using implication-graph reachability. -/
def solve2SAT {n : ℕ} (F : TwoSATFormula n) : Option (Fin n → Bool) :=
  let G := implicationEdges F
  if checkGraphConsistent G then
    some (solve2SATLoop G (fun _ => false) (List.finRange n)).2
  else
    none

private theorem solve2SATLoop_inv {n : ℕ} :
    ∀ (vs : List (Fin n)) (G : ImplicationGraph n) (α : Fin n → Bool),
      vs.Nodup →
      GraphConsistent G →
      (∀ w : Fin n, w ∉ vs → ((w, !(α w)), (w, α w)) ∈ G) →
      let res := solve2SATLoop G α vs
      GraphConsistent res.1 ∧
      (∀ e ∈ G, e ∈ res.1) ∧
      (∀ w : Fin n, ((w, !(res.2 w)), (w, res.2 w)) ∈ res.1)
  | [], G, α, _, hcons, hdone =>
    ⟨hcons, fun _ he => he, fun w => hdone w (by simp)⟩
  | v :: vs, G, α, hnd, hcons, hdone => by
    obtain ⟨hv_not_mem, hnd_vs⟩ := List.nodup_cons.mp hnd
    simp only [solve2SATLoop]
    split_ifs with hreach
    · have htf : Reach G (v, true) (v, false) := (mem_reachSet_iff G _ _).mp hreach
      have hno : ¬ Reach G (v, false) (v, true) := fun hft => hcons v ⟨hft, htf⟩
      have hcons' : GraphConsistent (((v, true), (v, false)) :: G) :=
        graphConsistent_cons_unit hcons (ℓ := (v, false)) hno
      have hdone' : ∀ w : Fin n, w ∉ vs →
          ((w, !(Function.update α v false w)), (w, Function.update α v false w)) ∈
            ((v, true), (v, false)) :: G := by
        intro w hw
        by_cases hwv : w = v
        · subst hwv
          simp [Function.update_self]
        · rw [Function.update_of_ne hwv]
          exact List.mem_cons_of_mem _ (hdone w (fun h => by
            rcases List.mem_cons.mp h with rfl | hmem
            · exact hwv rfl
            · exact hw hmem))
      have ih := solve2SATLoop_inv vs (((v, true), (v, false)) :: G)
        (Function.update α v false) hnd_vs hcons' hdone'
      exact ⟨ih.1, fun e he => ih.2.1 e (List.mem_cons_of_mem _ he), ih.2.2⟩
    · have hno : ¬ Reach G (v, true) (v, false) := fun htf =>
        hreach ((mem_reachSet_iff G _ _).mpr htf)
      have hcons' : GraphConsistent (((v, false), (v, true)) :: G) :=
        graphConsistent_cons_unit hcons (ℓ := (v, true)) hno
      have hdone' : ∀ w : Fin n, w ∉ vs →
          ((w, !(Function.update α v true w)), (w, Function.update α v true w)) ∈
            ((v, false), (v, true)) :: G := by
        intro w hw
        by_cases hwv : w = v
        · subst hwv
          simp [Function.update_self]
        · rw [Function.update_of_ne hwv]
          exact List.mem_cons_of_mem _ (hdone w (fun h => by
            rcases List.mem_cons.mp h with rfl | hmem
            · exact hwv rfl
            · exact hw hmem))
      have ih := solve2SATLoop_inv vs (((v, false), (v, true)) :: G)
        (Function.update α v true) hnd_vs hcons' hdone'
      exact ⟨ih.1, fun e he => ih.2.1 e (List.mem_cons_of_mem _ he), ih.2.2⟩

/-- [PROVED] Soundness of `solve2SAT`: any returned assignment satisfies `F`. -/
theorem solve2SAT_sound {n : ℕ} {F : TwoSATFormula n} {α : Fin n → Bool}
    (hs : solve2SAT F = some α) : TwoSATSat α F := by
  unfold solve2SAT at hs
  dsimp only at hs
  split_ifs at hs with hchk
  · simp only [Option.some.injEq] at hs
    have hcons : GraphConsistent (implicationEdges F) :=
      (checkGraphConsistent_eq_true_iff _).mp hchk
    have hinv := solve2SATLoop_inv (List.finRange n) (implicationEdges F) (fun _ => false)
      (List.nodup_finRange n) hcons (fun w hw => absurd (List.mem_finRange w) hw)
    rcases hinv with ⟨hconsF, hsubF, hunitF⟩
    rw [← hs]
    intro C hC
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨h1, h2⟩
    have h1f : satLit (solve2SATLoop (implicationEdges F) (fun _ => false) (List.finRange n)).2
        C.1 = false := Bool.eq_false_iff.mpr h1
    have h2f : satLit (solve2SATLoop (implicationEdges F) (fun _ => false) (List.finRange n)).2
        C.2 = false := Bool.eq_false_iff.mpr h2
    set α' := (solve2SATLoop (implicationEdges F) (fun _ => false) (List.finRange n)).2
    set G' := (solve2SATLoop (implicationEdges F) (fun _ => false) (List.finRange n)).1
    have hC1_eq : C.1.2 = !(α' C.1.1) := by
      simp only [satLit, decide_eq_false_iff_not] at h1f
      cases h : α' C.1.1 <;> cases h' : C.1.2 <;> simp_all
    have hC2_eq : C.2.2 = !(α' C.2.1) := by
      simp only [satLit, decide_eq_false_iff_not] at h2f
      cases h : α' C.2.1 <;> cases h' : C.2.2 <;> simp_all
    have he1 : (C.1.neg, C.2) ∈ G' := by
      apply hsubF
      simp only [implicationEdges, List.mem_flatMap]
      exact ⟨C, hC, by simp⟩
    have he2 : (C.2.neg, C.1) ∈ G' := by
      apply hsubF
      simp only [implicationEdges, List.mem_flatMap]
      exact ⟨C, hC, by simp⟩
    have hC1neg : C.1.neg = (C.1.1, α' C.1.1) := by
      simp [Lit.neg, hC1_eq]
    have hC1pos : C.1 = (C.1.1, !(α' C.1.1)) := by
      ext
      · rfl
      · exact hC1_eq
    have hC2neg : C.2.neg = (C.2.1, α' C.2.1) := by
      simp [Lit.neg, hC2_eq]
    have hC2pos : C.2 = (C.2.1, !(α' C.2.1)) := by
      ext
      · rfl
      · exact hC2_eq
    have hu1 : Reach G' (C.1.1, !(α' C.1.1)) (C.1.1, α' C.1.1) :=
      Reach.single (hunitF C.1.1)
    have hu2 : Reach G' (C.2.1, !(α' C.2.1)) (C.2.1, α' C.2.1) :=
      Reach.single (hunitF C.2.1)
    have hcycle : Reach G' (C.1.1, α' C.1.1) (C.1.1, !(α' C.1.1)) := by
      rw [← hC1neg, ← hC1pos]
      refine (Reach.single he1).trans ?_
      rw [hC2pos]
      refine hu2.trans ?_
      rw [← hC2neg]
      exact Reach.single he2
    cases hval : α' C.1.1
    · rw [hval] at hu1 hcycle
      exact hconsF C.1.1 ⟨hcycle, hu1⟩
    · rw [hval] at hu1 hcycle
      exact hconsF C.1.1 ⟨hu1, hcycle⟩

private theorem reach_preserves_satLit {n : ℕ} {F : TwoSATFormula n} {α : Fin n → Bool}
    (hsat : TwoSATSat α F) {u v : Lit n} (hr : Reach (implicationEdges F) u v)
    (hu : satLit α u = true) : satLit α v = true := by
  induction hr with
  | refl => exact hu
  | @step a b _ hab ih =>
    have ha := ih
    simp only [implicationEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false] at hab
    obtain ⟨C, hC, hpair⟩ := hab
    have hCsat := hsat C hC
    rcases hpair with hpair | hpair
    · injection hpair with h1 h2
      subst h1; subst h2
      rcases hCsat with hC1 | hC2
      · rw [satLit_neg, hC1] at ha
        exact Bool.noConfusion ha
      · exact hC2
    · injection hpair with h1 h2
      subst h1; subst h2
      rcases hCsat with hC1 | hC2
      · exact hC1
      · rw [satLit_neg, hC2] at ha
        exact Bool.noConfusion ha

/-- [PROVED] Completeness of `solve2SAT`: every satisfiable 2-SAT formula returns an assignment. -/
theorem solve2SAT_complete {n : ℕ} {F : TwoSATFormula n}
    (hsat : ∃ α : Fin n → Bool, TwoSATSat α F) : (solve2SAT F).isSome := by
  obtain ⟨α, hα⟩ := hsat
  unfold solve2SAT
  dsimp only
  have hcons : GraphConsistent (implicationEdges F) := by
    intro v ⟨hft, htf⟩
    cases hv : α v
    · have hf : satLit α (v, false) = true := by simp [satLit, hv]
      have ht := reach_preserves_satLit hα hft hf
      simp [satLit, hv] at ht
    · have ht : satLit α (v, true) = true := by simp [satLit, hv]
      have hf := reach_preserves_satLit hα htf ht
      simp [satLit, hv] at hf
  rw [(checkGraphConsistent_eq_true_iff _).mpr hcons]
  rfl

/-- [PROVED] `solve2SAT` decides satisfiability of 2-SAT formulas. -/
theorem solve2SAT_isSome_iff {n : ℕ} (F : TwoSATFormula n) :
    (solve2SAT F).isSome ↔ ∃ α : Fin n → Bool, TwoSATSat α F := by
  constructor
  · intro h
    obtain ⟨α, hα⟩ := Option.isSome_iff_exists.mp h
    exact ⟨α, solve2SAT_sound hα⟩
  · exact solve2SAT_complete

/-- Explicit edge-relaxation operation count of `solve2SAT` (mirrors its exact recursion:
`2n` reachability queries during consistency check plus `n` reachability queries in the loop,
each doing `2n` scans over the current graph). -/
def solve2SATLoopCost {n : ℕ} (G : ImplicationGraph n) : List (Fin n) → ℕ
  | [] => 0
  | v :: vs =>
    2 * n * G.length +
    if (v, false) ∈ reachSet G (v, true) then
      solve2SATLoopCost (((v, true), (v, false)) :: G) vs
    else
      solve2SATLoopCost (((v, false), (v, true)) :: G) vs

/-- Total edge-relaxation operation count of `solve2SAT`. -/
def solve2SATCost {n : ℕ} (F : TwoSATFormula n) : ℕ :=
  let G := implicationEdges F
  (2 * n) * (2 * n * G.length) +
    if checkGraphConsistent G then solve2SATLoopCost G (List.finRange n) else 0

private theorem solve2SATLoopCost_le {n : ℕ} :
    ∀ (vs : List (Fin n)) (G : ImplicationGraph n),
      solve2SATLoopCost G vs ≤ vs.length * (2 * n * (G.length + vs.length))
  | [], _ => by simp [solve2SATLoopCost]
  | v :: vs, G => by
    simp only [solve2SATLoopCost, List.length_cons]
    split_ifs
    · have ih := solve2SATLoopCost_le vs (((v, true), (v, false)) :: G)
      simp only [List.length_cons] at ih
      have h1 : G.length + 1 + vs.length = G.length + (vs.length + 1) := by omega
      rw [h1] at ih
      have h2 : 2 * n * G.length ≤ 2 * n * (G.length + (vs.length + 1)) :=
        Nat.mul_le_mul_left _ (by omega)
      have h3 : (vs.length + 1) * (2 * n * (G.length + (vs.length + 1))) =
          2 * n * (G.length + (vs.length + 1)) +
          vs.length * (2 * n * (G.length + (vs.length + 1))) := by ring
      omega
    · have ih := solve2SATLoopCost_le vs (((v, false), (v, true)) :: G)
      simp only [List.length_cons] at ih
      have h1 : G.length + 1 + vs.length = G.length + (vs.length + 1) := by omega
      rw [h1] at ih
      have h2 : 2 * n * G.length ≤ 2 * n * (G.length + (vs.length + 1)) :=
        Nat.mul_le_mul_left _ (by omega)
      have h3 : (vs.length + 1) * (2 * n * (G.length + (vs.length + 1))) =
          2 * n * (G.length + (vs.length + 1)) +
          vs.length * (2 * n * (G.length + (vs.length + 1))) := by ring
      omega

/-- [PROVED] Polynomial operation count of `solve2SAT`:
`solve2SATCost F ≤ (3 * n) * (2 * n * (2 * F.length + n))`. -/
theorem solve2SATCost_le {n : ℕ} (F : TwoSATFormula n) :
    solve2SATCost F ≤ (3 * n) * (2 * n * (2 * F.length + n)) := by
  unfold solve2SATCost
  dsimp only
  have hlen : (implicationEdges F).length = 2 * F.length := implicationEdges_length F
  split_ifs
  · have hloop := solve2SATLoopCost_le (List.finRange n) (implicationEdges F)
    rw [List.length_finRange, hlen] at hloop
    rw [hlen]
    have hinit : 2 * n * (2 * n * (2 * F.length)) ≤
        2 * n * (2 * n * (2 * F.length + n)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    have htot : (3 * n) * (2 * n * (2 * F.length + n)) =
        2 * n * (2 * n * (2 * F.length + n)) + n * (2 * n * (2 * F.length + n)) := by ring
    omega
  · rw [hlen]
    have h1 : 2 * n * (2 * n * (2 * F.length)) ≤ 2 * n * (2 * n * (2 * F.length + n)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    have h2 : 2 * n * (2 * n * (2 * F.length + n)) ≤
        3 * n * (2 * n * (2 * F.length + n)) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

/-! ### Bijunctive CSP Solver (via Baker–Pixley 2-CNF Translation + `solve2SAT`) -/

/-- Lift a `TwoCNF c.arity` along `c.scope` to binary clauses on `Fin n`, returning `none` if
an empty clause `Clause2.bot` is encountered. -/
def liftTwoCNF {n k : ℕ} (scope : Fin k → Fin n) : TwoCNF k → Option (TwoSATFormula n)
  | [] => some []
  | .bot :: _ => none
  | .bin ℓ₁ ℓ₂ :: rest =>
    (liftTwoCNF scope rest).map fun F => ((scope ℓ₁.1, ℓ₁.2), (scope ℓ₂.1, ℓ₂.2)) :: F

private theorem liftTwoCNF_none_unsat {n k : ℕ} (scope : Fin k → Fin n) :
    ∀ (F : TwoCNF k), liftTwoCNF scope F = none → ∀ t : Fin k → Bool, ¬ F.Sat t
  | [], h => by simp [liftTwoCNF] at h
  | .bot :: _, _ => fun t hsat => hsat Clause2.bot List.mem_cons_self
  | .bin _ _ :: rest, h => by
    simp only [liftTwoCNF, Option.map_eq_none_iff] at h
    intro t hsat
    exact liftTwoCNF_none_unsat scope rest h t (fun C hC => hsat C (List.mem_cons_of_mem _ hC))

private theorem liftTwoCNF_some_iff {n k : ℕ} (scope : Fin k → Fin n) :
    ∀ (F : TwoCNF k) (G : TwoSATFormula n),
      liftTwoCNF scope F = some G →
      ∀ α : Fin n → Bool, TwoSATSat α G ↔ F.Sat (fun i => α (scope i))
  | [], G, h, α => by
    simp only [liftTwoCNF, Option.some.injEq] at h
    subst h
    constructor <;> intro _ C hC <;> simp at hC
  | .bot :: _, _, h, _ => by simp [liftTwoCNF] at h
  | .bin ℓ₁ ℓ₂ :: rest, G, h, α => by
    simp only [liftTwoCNF] at h
    obtain ⟨G', hG', rfl⟩ := Option.map_eq_some_iff.mp h
    have ih := liftTwoCNF_some_iff scope rest G' hG' α
    constructor
    · intro hsat C hC
      rcases List.mem_cons.mp hC with rfl | hC
      · exact hsat _ List.mem_cons_self
      · exact ih.mp (fun D hD => hsat D (List.mem_cons_of_mem _ hD)) C hC
    · intro hsat D hD
      rcases List.mem_cons.mp hD with rfl | hD
      · exact hsat _ List.mem_cons_self
      · exact ih.mpr (fun C hC => hsat C (List.mem_cons_of_mem _ hC)) D hD

/-- Translate an entire bijunctive CSP instance to a `TwoSATFormula n` (or `none` if any
constraint relation is empty). -/
def bijunctiveToTwoSAT {n : ℕ} : CSPInstance n → Option (TwoSATFormula n)
  | [] => some []
  | c :: rest =>
    match liftTwoCNF c.scope (toTwoCNF c.rel), bijunctiveToTwoSAT rest with
    | some F₁, some F₂ => some (F₁ ++ F₂)
    | _, _ => none

private theorem bijunctiveToTwoSAT_none_unsat {n : ℕ} :
    ∀ (I : CSPInstance n), (∀ c ∈ I, IsBijunctive c.rel) →
      bijunctiveToTwoSAT I = none → ∀ α : Fin n → Bool, ¬ CSPSat α I
  | [], _, h => by simp [bijunctiveToTwoSAT] at h
  | c :: rest, hBij, h => by
    simp only [bijunctiveToTwoSAT] at h
    cases h1 : liftTwoCNF c.scope (toTwoCNF c.rel) with
    | none =>
      intro α hsat
      have hc : (toTwoCNF c.rel).Sat (fun i => α (c.scope i)) :=
        (toTwoCNF_sat_iff (hBij c List.mem_cons_self) _).mp (hsat c List.mem_cons_self)
      exact liftTwoCNF_none_unsat c.scope (toTwoCNF c.rel) h1 _ hc
    | some F₁ =>
      cases h2 : bijunctiveToTwoSAT rest with
      | none =>
        intro α hsat
        exact bijunctiveToTwoSAT_none_unsat rest
          (fun d hd => hBij d (List.mem_cons_of_mem _ hd)) h2 α
          (fun d hd => hsat d (List.mem_cons_of_mem _ hd))
      | some F₂ => simp [h1, h2] at h

private theorem bijunctiveToTwoSAT_some_iff {n : ℕ} :
    ∀ (I : CSPInstance n) (F : TwoSATFormula n),
      (∀ c ∈ I, IsBijunctive c.rel) →
      bijunctiveToTwoSAT I = some F →
      ∀ α : Fin n → Bool, TwoSATSat α F ↔ CSPSat α I
  | [], F, _, h, α => by
    simp only [bijunctiveToTwoSAT, Option.some.injEq] at h
    subst h
    constructor <;> intro _ c hc <;> simp at hc
  | c :: rest, F, hBij, h, α => by
    simp only [bijunctiveToTwoSAT] at h
    cases h1 : liftTwoCNF c.scope (toTwoCNF c.rel) with
    | none => simp [h1] at h
    | some F₁ =>
      cases h2 : bijunctiveToTwoSAT rest with
      | none => simp [h1, h2] at h
      | some F₂ =>
        simp only [h1, h2, Option.some.injEq] at h
        subst h
        have hc_iff := liftTwoCNF_some_iff c.scope (toTwoCNF c.rel) F₁ h1 α
        have hrest_iff := bijunctiveToTwoSAT_some_iff rest F₂
          (fun d hd => hBij d (List.mem_cons_of_mem _ hd)) h2 α
        constructor
        · intro hsat d hd
          rcases List.mem_cons.mp hd with rfl | hd
          · exact (toTwoCNF_sat_iff (hBij d List.mem_cons_self) _).mpr
              (hc_iff.mp fun C hC => hsat C (List.mem_append_left _ hC))
          · exact (hrest_iff.mp fun C hC => hsat C (List.mem_append_right _ hC)) d hd
        · intro hsat C hC
          rcases List.mem_append.mp hC with hC1 | hC2
          · exact hc_iff.mpr
              ((toTwoCNF_sat_iff (hBij c List.mem_cons_self) _).mp (hsat c List.mem_cons_self))
              C hC1
          · exact hrest_iff.mpr (fun d hd => hsat d (List.mem_cons_of_mem _ hd)) C hC2

/-- Verified polynomial-time solver for Bijunctive (`MAJ`-closed) CSPs. -/
def solveBijunctive {n : ℕ} (I : CSPInstance n) : Option (Fin n → Bool) :=
  (bijunctiveToTwoSAT I).bind solve2SAT

/-- [PROVED] Soundness of `solveBijunctive`. -/
theorem solveBijunctive_sound {n : ℕ} {I : CSPInstance n}
    (hBij : ∀ c ∈ I, IsBijunctive c.rel) {α : Fin n → Bool}
    (hs : solveBijunctive I = some α) : CSPSat α I := by
  unfold solveBijunctive at hs
  cases ht : bijunctiveToTwoSAT I with
  | none => simp [ht] at hs
  | some F =>
    simp only [ht, Option.bind_some] at hs
    exact (bijunctiveToTwoSAT_some_iff I F hBij ht α).mp (solve2SAT_sound hs)

/-- [PROVED] Completeness of `solveBijunctive`. -/
theorem solveBijunctive_complete {n : ℕ} {I : CSPInstance n}
    (hBij : ∀ c ∈ I, IsBijunctive c.rel)
    (hsat : CSPSatisfiable I) : (solveBijunctive I).isSome := by
  obtain ⟨α, hα⟩ := hsat
  unfold solveBijunctive
  cases ht : bijunctiveToTwoSAT I with
  | none =>
    exact absurd hα (bijunctiveToTwoSAT_none_unsat I hBij ht α)
  | some F =>
    simp only [Option.bind_some]
    exact solve2SAT_complete ⟨α, (bijunctiveToTwoSAT_some_iff I F hBij ht α).mpr hα⟩

/-- [PROVED] `solveBijunctive` decides satisfiability of bijunctive CSPs. -/
theorem solveBijunctive_isSome_iff {n : ℕ} {I : CSPInstance n}
    (hBij : ∀ c ∈ I, IsBijunctive c.rel) :
    (solveBijunctive I).isSome ↔ CSPSatisfiable I := by
  constructor
  · intro h
    obtain ⟨α, hα⟩ := Option.isSome_iff_exists.mp h
    exact ⟨α, solveBijunctive_sound hBij hα⟩
  · exact solveBijunctive_complete hBij

/-- Operation count of the 2-SAT phase of `solveBijunctive`. -/
def solveBijunctiveCost {n : ℕ} (I : CSPInstance n) : ℕ :=
  match bijunctiveToTwoSAT I with
  | none => 0
  | some F => solve2SATCost F

private theorem liftTwoCNF_length_le {n k : ℕ} (scope : Fin k → Fin n) :
    ∀ (F : TwoCNF k) (G : TwoSATFormula n),
      liftTwoCNF scope F = some G → G.length ≤ F.length
  | [], G, h => by
    simp only [liftTwoCNF, Option.some.injEq] at h
    subst h
    simp
  | .bot :: _, _, h => by simp [liftTwoCNF] at h
  | .bin _ _ :: rest, G, h => by
    simp only [liftTwoCNF] at h
    obtain ⟨G', hG', rfl⟩ := Option.map_eq_some_iff.mp h
    have ih := liftTwoCNF_length_le scope rest G' hG'
    simp only [List.length_cons]
    omega

private theorem toTwoCNF_length_le {k : ℕ} (R : BoolRel k) :
    (toTwoCNF R).length ≤ 4 * k * k + 1 := by
  unfold toTwoCNF
  dsimp only
  split_ifs
  · simp
  · have hlits : ((List.finRange k).flatMap (fun i => [(i, false), (i, true)])).length = 2 * k := by
      rw [List.length_flatMap]
      have hmap : ((List.finRange k).map fun i => ([(i, false), (i, true)] : List (Lit k)).length) =
          List.replicate k 2 := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp
      rw [hmap, List.sum_replicate, smul_eq_mul, Nat.mul_comm]
    calc (((List.finRange k).flatMap (fun i => [(i, false), (i, true)])).flatMap _).length
        = (((List.finRange k).flatMap (fun i => [(i, false), (i, true)])).map (fun a =>
            (((List.finRange k).flatMap (fun i => [(i, false), (i, true)])).filterMap _).length)).sum :=
          List.length_flatMap
      _ ≤ (((List.finRange k).flatMap (fun i => [(i, false), (i, true)])).map (fun _ => 2 * k)).sum := by
          apply List.sum_le_sum
          intro a _
          exact (List.length_filterMap_le _ _).trans (le_of_eq hlits)
      _ = 2 * k * (2 * k) := by
          rw [List.map_const', List.sum_replicate, hlits, smul_eq_mul]
      _ ≤ 4 * k * k + 1 := by nlinarith

private theorem bijunctiveToTwoSAT_length_le {n : ℕ} :
    ∀ (I : CSPInstance n) (F : TwoSATFormula n),
      bijunctiveToTwoSAT I = some F →
      F.length ≤ I.length * (4 * maxArity I * maxArity I + 1)
  | [], F, h => by
    simp only [bijunctiveToTwoSAT, Option.some.injEq] at h
    subst h
    simp
  | c :: rest, F, h => by
    simp only [bijunctiveToTwoSAT] at h
    cases h1 : liftTwoCNF c.scope (toTwoCNF c.rel) with
    | none => simp [h1] at h
    | some F₁ =>
      cases h2 : bijunctiveToTwoSAT rest with
      | none => simp [h1, h2] at h
      | some F₂ =>
        simp only [h1, h2, Option.some.injEq] at h
        subst h
        have hF1 : F₁.length ≤ 4 * c.arity * c.arity + 1 :=
          (liftTwoCNF_length_le c.scope _ F₁ h1).trans (toTwoCNF_length_le c.rel)
        have hF2 := bijunctiveToTwoSAT_length_le rest F₂ h2
        have hca : c.arity ≤ maxArity (c :: rest) := Nat.le_max_left _ _
        have hra : maxArity rest ≤ maxArity (c :: rest) := Nat.le_max_right _ _
        have hF1' : F₁.length ≤ 4 * maxArity (c :: rest) * maxArity (c :: rest) + 1 := by
          nlinarith
        have hF2' : F₂.length ≤ rest.length * (4 * maxArity (c :: rest) * maxArity (c :: rest) + 1) := by
          refine hF2.trans (Nat.mul_le_mul_left _ ?_)
          nlinarith
        simp only [List.length_append, List.length_cons]
        nlinarith

/-- [PROVED] Polynomial operation-count bound for `solveBijunctive` in `n`, `|I|`, and
`maxArity I`. -/
theorem solveBijunctiveCost_le {n : ℕ} (I : CSPInstance n) :
    solveBijunctiveCost I ≤
      (3 * n) * (2 * n * (2 * (I.length * (4 * maxArity I * maxArity I + 1)) + n)) := by
  unfold solveBijunctiveCost
  cases ht : bijunctiveToTwoSAT I with
  | none => exact Nat.zero_le _
  | some F =>
    refine (solve2SATCost_le F).trans ?_
    have hlen := bijunctiveToTwoSAT_length_le I F ht
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))

/-! ## Section 6: Class 6 — Affine (`x ⊕ y ⊕ z`-closed) via `XorSatClustering` -/

/-- Embedding of Boolean vectors into `(ZMod 2)^k`. -/
def toZVec {k : ℕ} (t : Fin k → Bool) : Fin k → ZMod 2 := fun i => bv (t i)

/-- Projection of `(ZMod 2)^k` back to Boolean vectors. -/
def fromZVec {k : ℕ} (z : Fin k → ZMod 2) : Fin k → Bool := fun i => decide (z i = 1)

private theorem bv_xor_eq (a b : Bool) : bv (xor a b) = bv a + bv b := by
  cases a <;> cases b <;> decide

private theorem zmod2_add_self' (z : ZMod 2) : z + z = 0 := by
  revert z; decide

private theorem bv_decide_one (z : ZMod 2) : bv (decide (z = 1)) = z := by
  revert z; decide

private theorem decide_bv_eq (b : Bool) : decide (bv b = 1) = b := by
  cases b <;> decide

private theorem toZVec_bxor {k : ℕ} (x y : Fin k → Bool) :
    toZVec (bxor x y) = toZVec x + toZVec y := by
  funext i
  exact bv_xor_eq (x i) (y i)

private theorem fromZVec_toZVec {k : ℕ} (x : Fin k → Bool) : fromZVec (toZVec x) = x := by
  funext i
  exact decide_bv_eq (x i)

private theorem toZVec_inj {k : ℕ} {x y : Fin k → Bool} (h : toZVec x = toZVec y) : x = y := by
  have := congrArg fromZVec h
  simpa [fromZVec_toZVec] using this

/-- Computable list of all subsets of `Fin k`, obtained from `allTuples k`. -/
def allSubsets (k : ℕ) : List (Finset (Fin k)) :=
  (allTuples k).map fun t => Finset.univ.filter (fun i => t i = true)

theorem mem_allSubsets {k : ℕ} (s : Finset (Fin k)) : s ∈ allSubsets k := by
  rw [allSubsets, List.mem_map]
  refine ⟨fun i => decide (i ∈ s), mem_allTuples _, ?_⟩
  ext i
  simp

/-- A parity equation `e : XorEq k` is valid on `R` if every tuple in `R` satisfies `e`. -/
def ValidOn {k : ℕ} (R : BoolRel k) (e : XorEq k) : Prop :=
  ∀ x : Fin k → Bool, R x = true → e.Sat x

/-- Computable canonical XOR system of all parity equations valid on `R`. -/
def affineToXorSystem {k : ℕ} (R : BoolRel k) : XorSystem k :=
  let satTuples := (allTuples k).filter (fun x => R x)
  (allSubsets k).flatMap fun s =>
    [false, true].filterMap fun b =>
      let e : XorEq k := ⟨s, b⟩
      if satTuples.all (fun x => decide (e.Sat x)) then some e else none

theorem mem_affineToXorSystem_iff {k : ℕ} (R : BoolRel k) (e : XorEq k) :
    e ∈ affineToXorSystem R ↔ ValidOn R e := by
  simp only [affineToXorSystem, List.mem_flatMap, List.mem_filterMap, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨s, _, b, _, hcond⟩
    by_cases hall : ((allTuples k).filter (fun x => R x)).all
        (fun x => decide ((XorEq.mk s b).Sat x)) = true
    · simp only [hall, ↓reduceIte, Option.some.injEq] at hcond
      subst hcond
      intro x hx
      rw [List.all_eq_true] at hall
      have hmem : x ∈ (allTuples k).filter (fun y => R y) :=
        List.mem_filter.mpr ⟨mem_allTuples x, hx⟩
      simpa using hall x hmem
    · simp [hall] at hcond
  · intro hvalid
    refine ⟨e.vars, mem_allSubsets e.vars, e.rhs, by cases e.rhs <;> simp, ?_⟩
    have hall : ((allTuples k).filter (fun x => R x)).all
        (fun x => decide ((XorEq.mk e.vars e.rhs).Sat x)) = true := by
      rw [List.all_eq_true]
      intro x hx
      simp only [decide_eq_true_eq]
      exact hvalid x (List.mem_filter.mp hx).2
    simp [hall]

/-- [PROVED] Over `GF(2)`, every vector outside a subspace `W` is separated from `W` by a
linear functional vanishing on `W`. -/
theorem exists_linearFunctional_separating {k : ℕ}
    (W : Submodule (ZMod 2) (Fin k → ZMod 2)) {w : Fin k → ZMod 2} (hw : w ∉ W) :
    ∃ φ : (Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2, (∀ u ∈ W, φ u = 0) ∧ φ w ≠ 0 := by
  let q : (Fin k → ZMod 2) ⧸ W := Submodule.Quotient.mk w
  have hq : q ≠ 0 := by
    intro h
    exact hw ((Submodule.Quotient.mk_eq_zero W).mp h)
  let L : Submodule (ZMod 2) ((Fin k → ZMod 2) ⧸ W) := Submodule.span (ZMod 2) {q}
  obtain ⟨M, hLM⟩ := Submodule.exists_isCompl L
  let proj : ((Fin k → ZMod 2) ⧸ W) →ₗ[ZMod 2] L := Submodule.projectionOnto L M hLM
  let equiv : L ≃ₗ[ZMod 2] ZMod 2 :=
    (LinearEquiv.toSpanNonzeroSingleton (ZMod 2) ((Fin k → ZMod 2) ⧸ W) q hq).symm
  let φ : (Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2 := equiv.toLinearMap.comp (proj.comp W.mkQ)
  refine ⟨φ, ?_, ?_⟩
  · intro u hu
    have h0 : W.mkQ u = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hu
    simp [φ, h0]
  · have hqL : q ∈ L := Submodule.subset_span (Set.mem_singleton q)
    have hproj : proj q = ⟨q, hqL⟩ := Submodule.projectionOnto_apply_left hLM ⟨q, hqL⟩
    have hφw : φ w = equiv ⟨q, hqL⟩ := by
      change equiv (proj (W.mkQ w)) = equiv ⟨q, hqL⟩
      exact congrArg equiv hproj
    rw [hφw]
    intro hzero
    have h1 : (⟨q, hqL⟩ : L) = 0 := equiv.injective (hzero.trans (map_zero equiv).symm)
    have h2 : q = 0 := congrArg Subtype.val h1
    exact hq h2

private theorem zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z; decide

private theorem linearFunctional_eq_sum {k : ℕ}
    (φ : (Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2) (z : Fin k → ZMod 2) :
    φ z = ∑ i ∈ Finset.univ.filter (fun i : Fin k => φ (Pi.single i 1) = 1), z i := by
  have hz : z = ∑ i : Fin k, z i • Pi.single i (1 : ZMod 2) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hz]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases zmod2_eq_zero_or_one (φ (Pi.single i 1)) with h0 | h1
  · simp [h0]
  · simp [h1]

private theorem bv_xor_affine_step (a b c : Bool) :
    bv (xor a b) + bv (xor a c) = bv (xor a (xor (xor b c) a)) := by
  revert a b c; decide

private theorem xor_cancel_left' {a b c : Bool} (h : xor a b = xor a c) : b = c := by
  revert a b c h; decide

/-- [PROVED] For an affine (`x ⊕ y ⊕ z`-closed) relation `R`, `affineToXorSystem R` is an exact
XOR-equation representation of `R`. -/
theorem affineToXorSystem_sat_iff {k : ℕ} {R : BoolRel k} (hAff : IsAffine R)
    (t : Fin k → Bool) :
    R t = true ↔ (affineToXorSystem R).Sat t := by
  constructor
  · intro ht e he
    exact (mem_affineToXorSystem_iff R e).mp he t ht
  · intro hsat
    by_cases hne : ∃ x₀ : Fin k → Bool, R x₀ = true
    · obtain ⟨x₀, hx₀⟩ := hne
      let W : Submodule (ZMod 2) (Fin k → ZMod 2) :=
        { carrier := { z | ∃ x : Fin k → Bool, R x = true ∧ z = toZVec (bxor x₀ x) }
          zero_mem' := ⟨x₀, hx₀, by
            funext i
            simp [toZVec, bxor, bv]⟩
          add_mem' := by
            rintro u v ⟨x, hxR, rfl⟩ ⟨y, hyR, rfl⟩
            let z : Fin k → Bool := fun i => xor (xor (x i) (y i)) (x₀ i)
            have hzR : R z = true := (isAffine_iff R).mp hAff x y x₀ hxR hyR hx₀
            refine ⟨z, hzR, ?_⟩
            funext i
            exact bv_xor_affine_step (x₀ i) (x i) (y i)
          smul_mem' := by
            rintro c u ⟨x, hxR, rfl⟩
            rcases zmod2_eq_zero_or_one c with rfl | rfl
            · refine ⟨x₀, hx₀, ?_⟩
              rw [zero_smul]
              funext i
              simp [toZVec, bxor, bv]
            · refine ⟨x, hxR, ?_⟩
              rw [one_smul] }
      by_contra htF
      have hw_not_mem : toZVec (bxor x₀ t) ∉ W := by
        rintro ⟨x, hxR, hxEq⟩
        have hbx : bxor x₀ t = bxor x₀ x := toZVec_inj hxEq
        have htx : t = x := by
          funext i
          exact xor_cancel_left' (congrFun hbx i)
        rw [htx] at htF
        exact htF hxR
      obtain ⟨φ, hφW, hφw⟩ := exists_linearFunctional_separating W hw_not_mem
      let s : Finset (Fin k) := Finset.univ.filter (fun i => φ (Pi.single i 1) = 1)
      let b : Bool := decide (φ (toZVec x₀) = 1)
      let e : XorEq k := ⟨s, b⟩
      have he_val : ∀ u : Fin k → Bool, e.val u = φ (toZVec u) := fun u => by
        rw [linearFunctional_eq_sum φ (toZVec u)]
        rfl
      have he_valid : ValidOn R e := by
        intro x hxR
        show e.val x = bv b
        rw [he_val x, bv_decide_one]
        have hmemW : toZVec (bxor x₀ x) ∈ W := ⟨x, hxR, rfl⟩
        have hzero : φ (toZVec (bxor x₀ x)) = 0 := hφW _ hmemW
        rw [toZVec_bxor, map_add] at hzero
        calc φ (toZVec x) = φ (toZVec x₀) + (φ (toZVec x₀) + φ (toZVec x)) := by
              rw [← add_assoc, zmod2_add_self', zero_add]
          _ = φ (toZVec x₀) := by rw [hzero, add_zero]
      have he_sat : e.Sat t := hsat e ((mem_affineToXorSystem_iff R e).mpr he_valid)
      have hφt : φ (toZVec t) = φ (toZVec x₀) := by
        have h1 : e.val t = bv b := he_sat
        rw [he_val t, bv_decide_one] at h1
        exact h1
      have hcontra : φ (toZVec (bxor x₀ t)) = 0 := by
        rw [toZVec_bxor, map_add, hφt, zmod2_add_self']
      exact hφw hcontra
    · push Not at hne
      have he_valid : ValidOn R ⟨∅, true⟩ := fun x hx =>
        False.elim (hne x hx)
      have he_sat : (XorEq.mk (∅ : Finset (Fin k)) true).Sat t :=
        hsat ⟨∅, true⟩ ((mem_affineToXorSystem_iff R ⟨∅, true⟩).mpr he_valid)
      simp [XorEq.Sat, XorEq.val, bv] at he_sat

/-- [PROVED] Every XOR equation system defines an affine (`x ⊕ y ⊕ z`-closed) Boolean relation. -/
theorem xorSystem_isAffine {k : ℕ} (S : XorSystem k) :
    IsAffine (fun t => decide (S.Sat t)) := by
  rw [isAffine_iff]
  intro x y z hx hy hz
  simp only [decide_eq_true_eq] at hx hy hz ⊢
  intro e he
  have h1 : e.val x = bv e.rhs := hx e he
  have h2 : e.val y = bv e.rhs := hy e he
  have h3 : e.val z = bv e.rhs := hz e he
  show e.val (fun i => xor (xor (x i) (y i)) (z i)) = bv e.rhs
  unfold XorEq.val at h1 h2 h3 ⊢
  simp only [bv_xor_eq, Finset.sum_add_distrib]
  rw [h1, h2, h3, zmod2_add_self', zero_add]

/-- [PROVED] **Schaefer Affine = XOR-SAT Equivalence**: a Boolean relation `R` is affine
(`x ⊕ y ⊕ z`-closed) iff it is the solution set of a system of XOR equations over `GF(2)`. -/
theorem affine_iff_xorSystem {k : ℕ} (R : BoolRel k) :
    IsAffine R ↔ ∃ S : XorSystem k, ∀ t : Fin k → Bool, R t = true ↔ S.Sat t := by
  constructor
  · intro hAff
    exact ⟨affineToXorSystem R, affineToXorSystem_sat_iff hAff⟩
  · rintro ⟨S, hS⟩
    have heq : R = fun t => decide (S.Sat t) := by
      funext t
      cases h : R t
      · simp only [Bool.false_eq, decide_eq_false_iff_not]
        intro hs
        have := (hS t).mpr hs
        rw [h] at this
        exact Bool.noConfusion this
      · simp only [Bool.true_eq, decide_eq_true_eq]
        exact (hS t).mp h
    rw [heq]
    exact xorSystem_isAffine S

/-- Lift a variable set `s : Finset (Fin k)` along `scope : Fin k → Fin n` modulo 2,
handling repeated variables in `scope` by parity of multiplicity. -/
def liftXorVars {n k : ℕ} (scope : Fin k → Fin n) (s : Finset (Fin k)) : Finset (Fin n) :=
  Finset.univ.filter fun v => Odd (s.filter (fun i => scope i = v)).card

/-- Lift an `XorEq k` along `scope : Fin k → Fin n` to an `XorEq n`. -/
def liftXorEq {n k : ℕ} (scope : Fin k → Fin n) (e : XorEq k) : XorEq n :=
  ⟨liftXorVars scope e.vars, e.rhs⟩

private theorem nat_cast_zmod2 (m : ℕ) :
    (m : ZMod 2) = if Odd m then 1 else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    rw [ih]
    by_cases h : Odd m
    · have h' : ¬ Odd (m + 1) := by
        obtain ⟨r, rfl⟩ := h
        intro ⟨s, hs⟩
        omega
      simp [h, h', zmod2_add_self']
    · have h' : Odd (m + 1) := by
        have hev : Even m := Nat.not_odd_iff_even.mp h
        obtain ⟨r, rfl⟩ := hev
        exact ⟨r, by omega⟩
      simp [h, h']

/-- [PROVED] Lifting a parity equation along `scope` preserves exact satisfaction, even when
`scope` repeats variables. -/
theorem liftXorEq_sat_iff {n k : ℕ} (scope : Fin k → Fin n) (e : XorEq k) (α : Fin n → Bool) :
    (liftXorEq scope e).Sat α ↔ e.Sat (fun i => α (scope i)) := by
  unfold XorEq.Sat XorEq.val liftXorEq liftXorVars
  dsimp only
  suffices h : ∑ v ∈ Finset.univ.filter (fun v => Odd (e.vars.filter (fun i => scope i = v)).card),
      bv (α v) = ∑ i ∈ e.vars, bv (α (scope i)) by
    rw [h]
  have hfib : ∑ i ∈ e.vars, bv (α (scope i)) =
      ∑ v : Fin n, ∑ i ∈ e.vars.filter (fun i => scope i = v), bv (α (scope i)) := by
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
  rw [hfib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hconst : ∑ i ∈ e.vars.filter (fun i => scope i = v), bv (α (scope i)) =
      ∑ _i ∈ e.vars.filter (fun i => scope i = v), bv (α v) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, nat_cast_zmod2]
  split_ifs <;> simp

/-- Translate an affine CSP instance into a global `XorSystem n`. -/
def affineInstanceToXorSystem {n : ℕ} (I : CSPInstance n) : XorSystem n :=
  I.flatMap fun c => (affineToXorSystem c.rel).map (liftXorEq c.scope)

/-- [PROVED] Exact satisfiability equivalence between an affine CSP instance `I` and its
translated `XorSystem n`. -/
theorem affineInstanceToXorSystem_sat_iff {n : ℕ} {I : CSPInstance n}
    (hAff : ∀ c ∈ I, IsAffine c.rel) (α : Fin n → Bool) :
    (affineInstanceToXorSystem I).Sat α ↔ CSPSat α I := by
  constructor
  · intro hsat c hc
    rw [CSPConstraint.Sat, affineToXorSystem_sat_iff (hAff c hc)]
    intro e he
    have hmem : liftXorEq c.scope e ∈ affineInstanceToXorSystem I := by
      simp only [affineInstanceToXorSystem, List.mem_flatMap, List.mem_map]
      exact ⟨c, hc, e, he, rfl⟩
    exact (liftXorEq_sat_iff c.scope e α).mp (hsat _ hmem)
  · intro hsat eq heq
    simp only [affineInstanceToXorSystem, List.mem_flatMap, List.mem_map] at heq
    obtain ⟨c, hc, e, he, rfl⟩ := heq
    rw [liftXorEq_sat_iff]
    exact ((affineToXorSystem_sat_iff (hAff c hc) _).mp (hsat c hc)) e he

/-- Verified polynomial-time solver for Affine (`x ⊕ y ⊕ z`-closed) CSPs, delegating directly
to Gaussian elimination in `XorSatClustering.solve`. -/
def solveAffine {n : ℕ} (I : CSPInstance n) : Option (Fin n → Bool) :=
  XorSatClustering.solve (affineInstanceToXorSystem I)

/-- [PROVED] Soundness of `solveAffine`, via `XorSatClustering.solve_sound`. -/
theorem solveAffine_sound {n : ℕ} {I : CSPInstance n}
    (hAff : ∀ c ∈ I, IsAffine c.rel) {α : Fin n → Bool}
    (hs : solveAffine I = some α) : CSPSat α I :=
  (affineInstanceToXorSystem_sat_iff hAff α).mp (XorSatClustering.solve_sound hs)

/-- [PROVED] Completeness of `solveAffine`, via `XorSatClustering.solve_complete`. -/
theorem solveAffine_complete {n : ℕ} {I : CSPInstance n}
    (hAff : ∀ c ∈ I, IsAffine c.rel) (hsat : CSPSatisfiable I) :
    (solveAffine I).isSome := by
  obtain ⟨α, hα⟩ := hsat
  exact XorSatClustering.solve_complete ⟨α, (affineInstanceToXorSystem_sat_iff hAff α).mpr hα⟩

/-- [PROVED] `solveAffine` decides satisfiability of affine CSPs. -/
theorem solveAffine_isSome_iff {n : ℕ} {I : CSPInstance n}
    (hAff : ∀ c ∈ I, IsAffine c.rel) :
    (solveAffine I).isSome ↔ CSPSatisfiable I := by
  constructor
  · intro h
    obtain ⟨α, hα⟩ := Option.isSome_iff_exists.mp h
    exact ⟨α, solveAffine_sound hAff hα⟩
  · exact solveAffine_complete hAff

/-- Gaussian-elimination operation count of `solveAffine`, reusing `XorSatClustering.solveCost`. -/
def solveAffineCost {n : ℕ} (I : CSPInstance n) : ℕ :=
  XorSatClustering.solveCost (affineInstanceToXorSystem I)

private theorem affineToXorSystem_length_le {k : ℕ} (R : BoolRel k) :
    (affineToXorSystem R).length ≤ 2 * 2 ^ k := by
  unfold affineToXorSystem
  dsimp only
  rw [List.length_flatMap]
  have hle : ((allSubsets k).map fun s =>
      ([false, true].filterMap fun b =>
        if ((allTuples k).filter (fun x => R x)).all (fun x => decide ((XorEq.mk s b).Sat x)) then
          some (XorEq.mk s b)
        else none).length).sum ≤ ((allSubsets k).map fun _ => 2).sum := by
    apply List.sum_le_sum
    intro s _
    exact (List.length_filterMap_le _ _).trans (by decide)
  refine hle.trans ?_
  rw [List.map_const', List.sum_replicate, smul_eq_mul, allSubsets, List.length_map,
    allTuples_length, Nat.mul_comm]

private theorem affineInstanceToXorSystem_length_le {n : ℕ} (I : CSPInstance n) :
    (affineInstanceToXorSystem I).length ≤ I.length * (2 * 2 ^ maxArity I) := by
  induction I with
  | nil => simp [affineInstanceToXorSystem]
  | cons c rest ih =>
    have hsplit : (affineInstanceToXorSystem (c :: rest)).length =
        (affineToXorSystem c.rel).length + (affineInstanceToXorSystem rest).length := by
      simp [affineInstanceToXorSystem]
    rw [hsplit, List.length_cons]
    have h1 : (affineToXorSystem c.rel).length ≤ 2 * 2 ^ c.arity :=
      affineToXorSystem_length_le c.rel
    have hca : 2 ^ c.arity ≤ 2 ^ maxArity (c :: rest) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
    have hra : 2 ^ maxArity rest ≤ 2 ^ maxArity (c :: rest) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
    have h2 : (affineInstanceToXorSystem rest).length ≤
        rest.length * (2 * 2 ^ maxArity (c :: rest)) :=
      ih.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hra))
    nlinarith

/-- [PROVED] Polynomial operation count of `solveAffine`, reusing `XorSatClustering.solveCost_le`. -/
theorem solveAffineCost_le {n : ℕ} (I : CSPInstance n) :
    solveAffineCost I ≤ (I.length * (2 * 2 ^ maxArity I) + 1) ^ 2 * (n + 1) := by
  refine (XorSatClustering.solveCost_le (affineInstanceToXorSystem I)).trans ?_
  have hlen := affineInstanceToXorSystem_length_le I
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)

/-! ## Section 7: Unified Tractable Half of Schaefer's Dichotomy -/

/-- Dispatch solver for a known Schaefer polymorphism tag. -/
def solveSchaeferByTag {n : ℕ} (tag : SchaeferTag) (I : CSPInstance n) :
    Option (Fin n → Bool) :=
  match tag with
  | .zeroValid  => solveZeroValid I
  | .oneValid   => solveOneValid I
  | .horn       => solveHorn I
  | .dualHorn   => solveDualHorn I
  | .bijunctive => solveBijunctive I
  | .affine     => solveAffine I

/-- Explicit operation count of `solveSchaeferByTag`. -/
def solveSchaeferCost {n : ℕ} (tag : SchaeferTag) (I : CSPInstance n) : ℕ :=
  match tag with
  | .zeroValid  => 1
  | .oneValid   => 1
  | .horn       => solveHornCost I
  | .dualHorn   => solveDualHornCost I
  | .bijunctive => solveBijunctiveCost I
  | .affine     => solveAffineCost I

/-- Automatically detect a Schaefer polymorphism class satisfied by every constraint in `I`. -/
def detectSchaeferTag {n : ℕ} (I : CSPInstance n) : Option SchaeferTag :=
  allSchaeferTags.find? fun tag => decide (∀ c ∈ I, SatisfiesTag tag c.rel)

/-- Unified Schaefer tractable solver: detects a valid Schaefer polymorphism class and invokes
the corresponding verified polynomial-time decider. -/
def solveSchaefer {n : ℕ} (I : CSPInstance n) : Option (Fin n → Bool) :=
  (detectSchaeferTag I).bind fun tag => solveSchaeferByTag tag I

/-- [PROVED] Soundness of `solveSchaeferByTag`. -/
theorem solveSchaeferByTag_sound {n : ℕ} {tag : SchaeferTag} {I : CSPInstance n}
    (htag : ∀ c ∈ I, SatisfiesTag tag c.rel) {α : Fin n → Bool}
    (hs : solveSchaeferByTag tag I = some α) : CSPSat α I := by
  cases tag with
  | zeroValid  => exact solveZeroValid_sound htag hs
  | oneValid   => exact solveOneValid_sound htag hs
  | horn       => exact solveHorn_sound htag hs
  | dualHorn   => exact solveDualHorn_sound htag hs
  | bijunctive => exact solveBijunctive_sound htag hs
  | affine     => exact solveAffine_sound htag hs

/-- [PROVED] Completeness of `solveSchaeferByTag`. -/
theorem solveSchaeferByTag_complete {n : ℕ} {tag : SchaeferTag} {I : CSPInstance n}
    (htag : ∀ c ∈ I, SatisfiesTag tag c.rel) (hsat : CSPSatisfiable I) :
    (solveSchaeferByTag tag I).isSome := by
  cases tag with
  | zeroValid  => exact solveZeroValid_complete I
  | oneValid   => exact solveOneValid_complete I
  | horn       => exact solveHorn_complete hsat
  | dualHorn   => exact solveDualHorn_complete hsat
  | bijunctive => exact solveBijunctive_complete htag hsat
  | affine     => exact solveAffine_complete htag hsat

/-- [PROVED] Decision equivalence of `solveSchaeferByTag`. -/
theorem solveSchaeferByTag_isSome_iff {n : ℕ} {tag : SchaeferTag} {I : CSPInstance n}
    (htag : ∀ c ∈ I, SatisfiesTag tag c.rel) :
    (solveSchaeferByTag tag I).isSome ↔ CSPSatisfiable I := by
  constructor
  · intro h
    obtain ⟨α, hα⟩ := Option.isSome_iff_exists.mp h
    exact ⟨α, solveSchaeferByTag_sound htag hα⟩
  · exact solveSchaeferByTag_complete htag

/-- [PROVED] Unified polynomial work bound across all six Schaefer classes (polynomial in `n`
and `|I|` for any fixed constraint-arity bound `maxArity I`). -/
theorem solveSchaeferCost_le {n : ℕ} (tag : SchaeferTag) (I : CSPInstance n) :
    solveSchaeferCost tag I ≤
      1 + (n + 1) * I.length +
      (3 * n) * (2 * n * (2 * (I.length * (4 * maxArity I * maxArity I + 1)) + n)) +
      (I.length * (2 * 2 ^ maxArity I) + 1) ^ 2 * (n + 1) := by
  cases tag with
  | zeroValid =>
    simp only [solveSchaeferCost]
    omega
  | oneValid =>
    simp only [solveSchaeferCost]
    omega
  | horn =>
    have h := solveHornCost_le I
    simp only [solveSchaeferCost]
    omega
  | dualHorn =>
    have h := solveDualHornCost_le I
    simp only [solveSchaeferCost]
    omega
  | bijunctive =>
    have h := solveBijunctiveCost_le I
    simp only [solveSchaeferCost]
    omega
  | affine =>
    have h := solveAffineCost_le I
    simp only [solveSchaeferCost]
    omega

/-- [PROVED] **Unified Tractable Half of Schaefer's Dichotomy**: any CSP instance belonging to
one of the six Schaefer polymorphism classes is decided soundly and completely by
`solveSchaefer` with an explicit polynomial operation-count bound. -/
theorem schaefer_tractable_solver {n : ℕ} {I : CSPInstance n} (hS : IsSchaeferClass I) :
    (∀ α, solveSchaefer I = some α → CSPSat α I) ∧
    ((solveSchaefer I).isSome ↔ CSPSatisfiable I) ∧
    ∃ tag : SchaeferTag,
      detectSchaeferTag I = some tag ∧
      (∀ c ∈ I, SatisfiesTag tag c.rel) ∧
      solveSchaeferCost tag I ≤
        1 + (n + 1) * I.length +
        (3 * n) * (2 * n * (2 * (I.length * (4 * maxArity I * maxArity I + 1)) + n)) +
        (I.length * (2 * 2 ^ maxArity I) + 1) ^ 2 * (n + 1) := by
  obtain ⟨tag₀, htag₀⟩ := hS
  have hmem₀ : tag₀ ∈ allSchaeferTags := by
    cases tag₀ <;> simp [allSchaeferTags]
  cases htag_eq : detectSchaeferTag I with
  | none =>
    exfalso
    rw [detectSchaeferTag, List.find?_eq_none] at htag_eq
    have hfalse := htag_eq tag₀ hmem₀
    exact hfalse (decide_eq_true htag₀)
  | some tag =>
    have htag_sat : ∀ c ∈ I, SatisfiesTag tag c.rel := by
      have hfind := List.find?_some htag_eq
      simpa using hfind
    refine ⟨?_, ?_, tag, rfl, htag_sat, solveSchaeferCost_le tag I⟩
    · intro α hα
      simp only [solveSchaefer, htag_eq, Option.bind_some] at hα
      exact solveSchaeferByTag_sound htag_sat hα
    · simp only [solveSchaefer, htag_eq, Option.bind_some]
      exact solveSchaeferByTag_isSome_iff htag_sat

/-! ## Section 8: Non-Schaefer Hardness Half (`3-SAT ≤_p 1-in-3 SAT` & `3-SAT ≤_p NAE-3SAT`) -/

/-- The canonical ternary **1-in-3 SAT** relation: exactly one of the three coordinates is `true`. -/
def oneInThreeRel : BoolRel 3 :=
  fun t => (t 0 && !t 1 && !t 2) || (!t 0 && t 1 && !t 2) || (!t 0 && !t 1 && t 2)

/-- The canonical ternary **NAE-3SAT** (Not-All-Equal 3-SAT) relation: the three coordinates
are not all equal. -/
def nae3Rel : BoolRel 3 :=
  fun t => !((t 0 == t 1) && (t 1 == t 2))

/-- [PROVED] `oneInThreeRel` is not 0-valid (`(F, F, F) ∉ R`). -/
theorem oneInThreeRel_not_zeroValid : ¬ IsZeroValid oneInThreeRel := by
  intro h
  have h0 := (isZeroValid_iff oneInThreeRel).mp h
  revert h0; decide

/-- [PROVED] `oneInThreeRel` is not 1-valid (`(T, T, T) ∉ R`). -/
theorem oneInThreeRel_not_oneValid : ¬ IsOneValid oneInThreeRel := by
  intro h
  have h1 := (isOneValid_iff oneInThreeRel).mp h
  revert h1; decide

/-- [PROVED] `oneInThreeRel` is not Horn: `(T, F, F) ∧ (F, T, F) = (F, F, F) ∉ R`. -/
theorem oneInThreeRel_not_horn : ¬ IsHorn oneInThreeRel := by
  intro h
  have hbad := (isHorn_iff oneInThreeRel).mp h ![true, false, false] ![false, true, false]
    (by decide) (by decide)
  revert hbad; decide

/-- [PROVED] `oneInThreeRel` is not Dual-Horn: `(T, F, F) ∨ (F, T, F) = (T, T, F) ∉ R`. -/
theorem oneInThreeRel_not_dualHorn : ¬ IsDualHorn oneInThreeRel := by
  intro h
  have hbad := (isDualHorn_iff oneInThreeRel).mp h ![true, false, false] ![false, true, false]
    (by decide) (by decide)
  revert hbad; decide

/-- [PROVED] `oneInThreeRel` is not Bijunctive:
`MAJ((T, F, F), (F, T, F), (F, F, T)) = (F, F, F) ∉ R`. -/
theorem oneInThreeRel_not_bijunctive : ¬ IsBijunctive oneInThreeRel := by
  intro h
  have hbad := (isBijunctive_iff oneInThreeRel).mp h
    ![true, false, false] ![false, true, false] ![false, false, true]
    (by decide) (by decide) (by decide)
  revert hbad; decide

/-- [PROVED] `oneInThreeRel` is not Affine:
`(T, F, F) ⊕ (F, T, F) ⊕ (F, F, T) = (T, T, T) ∉ R`. -/
theorem oneInThreeRel_not_affine : ¬ IsAffine oneInThreeRel := by
  intro h
  have hbad := (isAffine_iff oneInThreeRel).mp h
    ![true, false, false] ![false, true, false] ![false, false, true]
    (by decide) (by decide) (by decide)
  revert hbad; decide

/-- [PROVED] `oneInThreeRel` violates all six Schaefer polymorphism conditions. -/
theorem oneInThreeRel_not_schaefer : ¬ IsSchaeferRel oneInThreeRel := by
  rintro ⟨tag, htag⟩
  cases tag with
  | zeroValid  => exact oneInThreeRel_not_zeroValid htag
  | oneValid   => exact oneInThreeRel_not_oneValid htag
  | horn       => exact oneInThreeRel_not_horn htag
  | dualHorn   => exact oneInThreeRel_not_dualHorn htag
  | bijunctive => exact oneInThreeRel_not_bijunctive htag
  | affine     => exact oneInThreeRel_not_affine htag

/-- [PROVED] `nae3Rel` is not 0-valid (`(F, F, F) ∉ R`). -/
theorem nae3Rel_not_zeroValid : ¬ IsZeroValid nae3Rel := by
  intro h
  have h0 := (isZeroValid_iff nae3Rel).mp h
  revert h0; decide

/-- [PROVED] `nae3Rel` is not 1-valid (`(T, T, T) ∉ R`). -/
theorem nae3Rel_not_oneValid : ¬ IsOneValid nae3Rel := by
  intro h
  have h1 := (isOneValid_iff nae3Rel).mp h
  revert h1; decide

/-- [PROVED] `nae3Rel` is not Horn: `(T, F, F) ∧ (F, T, F) = (F, F, F) ∉ R`. -/
theorem nae3Rel_not_horn : ¬ IsHorn nae3Rel := by
  intro h
  have hbad := (isHorn_iff nae3Rel).mp h ![true, false, false] ![false, true, false]
    (by decide) (by decide)
  revert hbad; decide

/-- [PROVED] `nae3Rel` is not Dual-Horn: `(T, T, F) ∨ (F, T, T) = (T, T, T) ∉ R`. -/
theorem nae3Rel_not_dualHorn : ¬ IsDualHorn nae3Rel := by
  intro h
  have hbad := (isDualHorn_iff nae3Rel).mp h ![true, true, false] ![false, true, true]
    (by decide) (by decide)
  revert hbad; decide

/-- [PROVED] `nae3Rel` is not Bijunctive:
`MAJ((T, F, F), (F, T, F), (F, F, T)) = (F, F, F) ∉ R`. -/
theorem nae3Rel_not_bijunctive : ¬ IsBijunctive nae3Rel := by
  intro h
  have hbad := (isBijunctive_iff nae3Rel).mp h
    ![true, false, false] ![false, true, false] ![false, false, true]
    (by decide) (by decide) (by decide)
  revert hbad; decide

/-- [PROVED] `nae3Rel` is not Affine:
`(T, F, F) ⊕ (F, T, F) ⊕ (F, F, T) = (T, T, T) ∉ R`. -/
theorem nae3Rel_not_affine : ¬ IsAffine nae3Rel := by
  intro h
  have hbad := (isAffine_iff nae3Rel).mp h
    ![true, false, false] ![false, true, false] ![false, false, true]
    (by decide) (by decide) (by decide)
  revert hbad; decide

/-- [PROVED] `nae3Rel` violates all six Schaefer polymorphism conditions. -/
theorem nae3Rel_not_schaefer : ¬ IsSchaeferRel nae3Rel := by
  rintro ⟨tag, htag⟩
  cases tag with
  | zeroValid  => exact nae3Rel_not_zeroValid htag
  | oneValid   => exact nae3Rel_not_oneValid htag
  | horn       => exact nae3Rel_not_horn htag
  | dualHorn   => exact nae3Rel_not_dualHorn htag
  | bijunctive => exact nae3Rel_not_bijunctive htag
  | affine     => exact nae3Rel_not_affine htag

/-! ### 3-SAT Formulas -/

/-- A 3-SAT clause `ℓ₁ ∨ ℓ₂ ∨ ℓ₃` on `n` variables. -/
structure Clause3 (n : ℕ) where
  lit1 : Lit n
  lit2 : Lit n
  lit3 : Lit n

/-- A 3-SAT formula on `n` variables. -/
abbrev Sat3Formula (n : ℕ) := List (Clause3 n)

/-- Satisfaction of a 3-SAT clause. -/
def Clause3.Sat {n : ℕ} (α : Fin n → Bool) (c : Clause3 n) : Prop :=
  satLit α c.lit1 = true ∨ satLit α c.lit2 = true ∨ satLit α c.lit3 = true

/-- Satisfaction of a 3-SAT formula. -/
def Sat3Sat {n : ℕ} (α : Fin n → Bool) (F : Sat3Formula n) : Prop :=
  ∀ c ∈ F, c.Sat α

/-- Satisfiability of a 3-SAT formula. -/
def Sat3Satisfiable {n : ℕ} (F : Sat3Formula n) : Prop :=
  ∃ α : Fin n → Bool, Sat3Sat α F

/-! ### Concrete Linear-Size Reduction `3-SAT ≤_p 1-in-3 SAT` -/

/-- Helper to construct a ternary `oneInThreeRel` constraint from three variable indices. -/
def mkOneInThree {N : ℕ} (a b c : Fin N) : CSPConstraint N :=
  ⟨3, oneInThreeRel, ![a, b, c]⟩

private theorem mkOneInThree_sat_iff {N : ℕ} (β : Fin N → Bool) (a b c : Fin N) :
    (mkOneInThree a b c).Sat β ↔ oneInThreeRel ![β a, β b, β c] = true := by
  unfold CSPConstraint.Sat mkOneInThree
  have h : (fun i : Fin 3 => β (![a, b, c] i)) = ![β a, β b, β c] := by
    funext i
    fin_cases i <;> rfl
  rw [h]

/-- Local 4-variable gadget witness for `x ∨ y ∨ w` in `1-in-3 SAT`:
`R(!x, a, b) ∧ R(y, b, c) ∧ R(!w, c, d)`. -/
def oneInThreeGadgetAux (x y w : Bool) : Bool × Bool × Bool × Bool :=
  match x, y, w with
  | true,  false, false => (false, true,  false, false)
  | false, true,  false => (false, false, false, false)
  | false, false, true  => (false, false, true,  false)
  | true,  true,  false => (true,  false, false, false)
  | true,  false, true  => (false, true,  false, true)
  | false, true,  true  => (false, false, false, true)
  | true,  true,  true  => (true,  false, false, true)
  | false, false, false => (false, false, false, false)

private theorem oneInThreeGadget_fwd (x y w : Bool) (h : (x || y || w) = true) :
    let (a, b, c, d) := oneInThreeGadgetAux x y w
    oneInThreeRel ![!x, a, b] = true ∧
    oneInThreeRel ![y, b, c] = true ∧
    oneInThreeRel ![!w, c, d] = true := by
  revert x y w h
  decide

private theorem oneInThreeGadget_bwd (x y w a b c d : Bool)
    (h1 : oneInThreeRel ![!x, a, b] = true)
    (h2 : oneInThreeRel ![y, b, c] = true)
    (h3 : oneInThreeRel ![!w, c, d] = true) :
    (x || y || w) = true := by
  revert x y w a b c d h1 h2 h3
  decide

private theorem oneInThree_const_gadget (z o : Bool)
    (h : oneInThreeRel ![z, z, o] = true) : z = false ∧ o = true := by
  revert z o h
  decide

private theorem oneInThree_neg_gadget (x nx : Bool)
    (h : oneInThreeRel ![x, nx, false] = true) : nx = !x := by
  revert x nx h
  decide

/-- Variable count of the `1-in-3 SAT` reduction for a 3-SAT formula with `n` variables and
`m` clauses: `2n + 2 + 4m`. -/
abbrev oneInThreeVars (n m : ℕ) : ℕ := 2 * n + 2 + 4 * m

def oitPosVar {n m : ℕ} (v : Fin n) : Fin (oneInThreeVars n m) :=
  ⟨v.1, by dsimp [oneInThreeVars]; omega⟩

def oitNegVar {n m : ℕ} (v : Fin n) : Fin (oneInThreeVars n m) :=
  ⟨n + v.1, by dsimp [oneInThreeVars]; omega⟩

def oitZeroVar {n m : ℕ} : Fin (oneInThreeVars n m) :=
  ⟨2 * n, by dsimp [oneInThreeVars]; omega⟩

def oitOneVar {n m : ℕ} : Fin (oneInThreeVars n m) :=
  ⟨2 * n + 1, by dsimp [oneInThreeVars]; omega⟩

def oitAuxVar {n m : ℕ} (j : Fin m) (r : Fin 4) : Fin (oneInThreeVars n m) :=
  ⟨2 * n + 2 + 4 * j.1 + r.1, by dsimp [oneInThreeVars]; omega⟩

def oitLitVar {n m : ℕ} (ℓ : Lit n) : Fin (oneInThreeVars n m) :=
  if ℓ.2 then oitPosVar ℓ.1 else oitNegVar ℓ.1

/-- Concrete polynomial-size reduction from `3-SAT` to pure positive `1-in-3 SAT`:
produces `n + 1 + 3 * F.length` constraints over `2 * n + 2 + 4 * F.length` variables,
every single one using `oneInThreeRel`. -/
def sat3ToOneInThree {n : ℕ} (F : Sat3Formula n) :
    CSPInstance (oneInThreeVars n F.length) :=
  let constConstraint : CSPConstraint (oneInThreeVars n F.length) :=
    mkOneInThree oitZeroVar oitZeroVar oitOneVar
  let negConstraints : CSPInstance (oneInThreeVars n F.length) :=
    (List.finRange n).map fun v =>
      mkOneInThree (oitPosVar v) (oitNegVar v) oitZeroVar
  let clauseConstraints : CSPInstance (oneInThreeVars n F.length) :=
    (List.finRange F.length).flatMap fun j =>
      let c := F.get j
      let a := oitAuxVar j 0
      let b := oitAuxVar j 1
      let d1 := oitAuxVar j 2
      let d2 := oitAuxVar j 3
      [ mkOneInThree (oitLitVar c.lit1.neg) a b,
        mkOneInThree (oitLitVar c.lit2) b d1,
        mkOneInThree (oitLitVar c.lit3.neg) d1 d2 ]
  constConstraint :: (negConstraints ++ clauseConstraints)

/-- [PROVED] Every constraint in `sat3ToOneInThree F` is a pure `oneInThreeRel` constraint. -/
theorem sat3ToOneInThree_all_oneInThree {n : ℕ} (F : Sat3Formula n) :
    ∀ c ∈ sat3ToOneInThree F, c.arity = 3 ∧ HEq c.rel oneInThreeRel := by
  intro c hc
  simp only [sat3ToOneInThree, List.mem_cons, List.mem_append, List.mem_map,
    List.mem_flatMap] at hc
  rcases hc with rfl | ⟨v, _, rfl⟩ | ⟨j, _, hmem⟩
  · exact ⟨rfl, HEq.rfl⟩
  · exact ⟨rfl, HEq.rfl⟩
  · simp only [List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> exact ⟨rfl, HEq.rfl⟩

/-- [PROVED] Exact linear constraint count of `sat3ToOneInThree F`: `1 + n + 3 * F.length`. -/
theorem sat3ToOneInThree_length {n : ℕ} (F : Sat3Formula n) :
    (sat3ToOneInThree F).length = 1 + n + 3 * F.length := by
  simp only [sat3ToOneInThree, List.length_cons, List.length_append, List.length_map,
    List.length_finRange, List.length_flatMap, List.length_nil]
  have hconst : ((List.finRange F.length).map fun _ => 0 + 1 + 1 + 1) =
      List.replicate F.length 3 := by
    rw [List.map_const', List.length_finRange]
  rw [hconst, List.sum_replicate, smul_eq_mul]
  omega

/-- [PROVED] Exact satisfiability equivalence `3-SAT ↔ 1-in-3 SAT`. -/
theorem sat3_iff_oneInThree {n : ℕ} (F : Sat3Formula n) :
    Sat3Satisfiable F ↔ CSPSatisfiable (sat3ToOneInThree F) := by
  constructor
  · rintro ⟨α, hα⟩
    let β : Fin (oneInThreeVars n F.length) → Bool := fun idx =>
      if h1 : idx.1 < n then α ⟨idx.1, h1⟩
      else if h2 : idx.1 < 2 * n then !(α ⟨idx.1 - n, by omega⟩)
      else if idx.1 = 2 * n then false
      else if idx.1 = 2 * n + 1 then true
      else
        let off := idx.1 - (2 * n + 2)
        let jVal := off / 4
        let rVal := off % 4
        if hj : jVal < F.length then
          let c := F.get ⟨jVal, hj⟩
          let g := oneInThreeGadgetAux (satLit α c.lit1) (satLit α c.lit2) (satLit α c.lit3)
          if rVal = 0 then g.1
          else if rVal = 1 then g.2.1
          else if rVal = 2 then g.2.2.1
          else g.2.2.2
        else false
    have hβPos : ∀ v : Fin n, β (oitPosVar v) = α v := fun v => by
      simp [β, oitPosVar, v.2]
    have hβNeg : ∀ v : Fin n, β (oitNegVar v) = !(α v) := fun v => by
      have h1 : ¬ (n + v.1 < n) := by omega
      have h2 : n + v.1 < 2 * n := by omega
      simp [β, oitNegVar, h1, h2]
    have hβZero : β oitZeroVar = false := by
      have h1 : ¬ (2 * n < n) := by omega
      simp [β, oitZeroVar, h1]
    have hβOne : β oitOneVar = true := by
      have h1 : ¬ (2 * n + 1 < n) := by omega
      have h2 : ¬ (2 * n + 1 < 2 * n) := by omega
      simp [β, oitOneVar, h1, h2]
    have hβLit : ∀ ℓ : Lit n, β (oitLitVar ℓ) = satLit α ℓ := fun ℓ => by
      cases ℓ with
      | mk v p =>
        cases p
        · simp [oitLitVar, hβNeg, satLit]
        · simp [oitLitVar, hβPos, satLit]
    have hβAux : ∀ (j : Fin F.length) (r : Fin 4),
        let c := F.get j
        let g := oneInThreeGadgetAux (satLit α c.lit1) (satLit α c.lit2) (satLit α c.lit3)
        β (oitAuxVar j r) =
          if r.1 = 0 then g.1
          else if r.1 = 1 then g.2.1
          else if r.1 = 2 then g.2.2.1
          else g.2.2.2 := fun j r => by
      have h1 : ¬ (2 * n + 2 + 4 * j.1 + r.1 < n) := by omega
      have h2 : ¬ (2 * n + 2 + 4 * j.1 + r.1 < 2 * n) := by omega
      have h3 : ¬ (2 * n + 2 + 4 * j.1 + r.1 = 2 * n) := by omega
      have h4 : ¬ (2 * n + 2 + 4 * j.1 + r.1 = 2 * n + 1) := by omega
      have hoff : 2 * n + 2 + 4 * j.1 + r.1 - (2 * n + 2) = 4 * j.1 + r.1 := by omega
      have hdiv : (4 * j.1 + r.1) / 4 = j.1 := by omega
      have hmod : (4 * j.1 + r.1) % 4 = r.1 := by omega
      simp only [β, oitAuxVar, h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte, hoff, hdiv, hmod, j.2]
    refine ⟨β, fun c hc => ?_⟩
    simp only [sat3ToOneInThree, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_flatMap] at hc
    rcases hc with rfl | ⟨v, _, rfl⟩ | ⟨j, _, hmem⟩
    · rw [mkOneInThree_sat_iff, hβZero, hβOne]
      decide
    · rw [mkOneInThree_sat_iff, hβPos, hβNeg, hβZero]
      cases α v <;> decide
    · have hcj : (F.get j).Sat α := hα (F.get j) (List.get_mem F j)
      have hor : (satLit α (F.get j).lit1 || satLit α (F.get j).lit2 ||
          satLit α (F.get j).lit3) = true := by
        rcases hcj with h1 | h2 | h3
        · rw [h1]; rfl
        · rw [h2]; cases satLit α (F.get j).lit1 <;> rfl
        · rw [h3]; cases satLit α (F.get j).lit1 <;> cases satLit α (F.get j).lit2 <;> rfl
      have hgad := oneInThreeGadget_fwd _ _ _ hor
      have ha0 := hβAux j 0
      have ha1 := hβAux j 1
      have ha2 := hβAux j 2
      have ha3 := hβAux j 3
      dsimp only at ha0 ha1 ha2 ha3
      simp only [Fin.val_zero, ↓reduceIte] at ha0
      simp only [Fin.val_one, one_ne_zero, ↓reduceIte] at ha1
      simp only [Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] at ha2
      have h3ne0 : (3 : Fin 4).1 ≠ 0 := by decide
      have h3ne1 : (3 : Fin 4).1 ≠ 1 := by decide
      have h3ne2 : (3 : Fin 4).1 ≠ 2 := by decide
      simp only [h3ne0, h3ne1, h3ne2, ↓reduceIte] at ha3
      simp only [List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · rw [mkOneInThree_sat_iff, hβLit, satLit_neg, ha0, ha1]
        exact hgad.1
      · rw [mkOneInThree_sat_iff, hβLit, ha1, ha2]
        exact hgad.2.1
      · rw [mkOneInThree_sat_iff, hβLit, satLit_neg, ha2, ha3]
        exact hgad.2.2
  · rintro ⟨β, hβ⟩
    have hconst : β oitZeroVar = false ∧ β oitOneVar = true := by
      have hc := hβ (mkOneInThree oitZeroVar oitZeroVar oitOneVar)
        (by unfold sat3ToOneInThree; exact List.mem_cons_self)
      rw [mkOneInThree_sat_iff] at hc
      exact oneInThree_const_gadget _ _ hc
    have hneg : ∀ v : Fin n, β (oitNegVar v) = !(β (oitPosVar v)) := fun v => by
      have hc := hβ (mkOneInThree (oitPosVar v) (oitNegVar v) oitZeroVar) (by
        simp only [sat3ToOneInThree, List.mem_cons, List.mem_append, List.mem_map]
        exact Or.inr (Or.inl ⟨v, List.mem_finRange v, rfl⟩))
      rw [mkOneInThree_sat_iff, hconst.1] at hc
      exact oneInThree_neg_gadget _ _ hc
    let α : Fin n → Bool := fun v => β (oitPosVar v)
    have hlit : ∀ ℓ : Lit n, β (oitLitVar ℓ) = satLit α ℓ := fun ℓ => by
      cases ℓ with
      | mk v p =>
        cases p
        · simp [oitLitVar, hneg, α, satLit]
        · simp [oitLitVar, α, satLit]
    refine ⟨α, fun c hc => ?_⟩
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hc
    have hmem_clause : ∀ C ∈
        [ mkOneInThree (oitLitVar (F.get j).lit1.neg) (oitAuxVar j 0) (oitAuxVar j 1),
          mkOneInThree (oitLitVar (F.get j).lit2) (oitAuxVar j 1) (oitAuxVar j 2),
          mkOneInThree (oitLitVar (F.get j).lit3.neg) (oitAuxVar j 2) (oitAuxVar j 3) ],
        C ∈ sat3ToOneInThree F := by
      intro C hC
      unfold sat3ToOneInThree
      exact List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hC⟩))
    have hc1 := hβ (mkOneInThree (oitLitVar (F.get j).lit1.neg) (oitAuxVar j 0) (oitAuxVar j 1))
      (hmem_clause _ (by simp))
    have hc2 := hβ (mkOneInThree (oitLitVar (F.get j).lit2) (oitAuxVar j 1) (oitAuxVar j 2))
      (hmem_clause _ (by simp))
    have hc3 := hβ (mkOneInThree (oitLitVar (F.get j).lit3.neg) (oitAuxVar j 2) (oitAuxVar j 3))
      (hmem_clause _ (by simp))
    rw [mkOneInThree_sat_iff, hlit, satLit_neg] at hc1
    rw [mkOneInThree_sat_iff, hlit] at hc2
    rw [mkOneInThree_sat_iff, hlit, satLit_neg] at hc3
    have hor := oneInThreeGadget_bwd _ _ _ _ _ _ _ hc1 hc2 hc3
    simp only [Bool.or_eq_true] at hor
    rcases hor with (h1 | h2) | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)

/-- [PROVED] **Concrete Polynomial-Size Reduction `3-SAT ≤_p 1-in-3 SAT`**: packages pure
`oneInThreeRel` constraints, exact satisfiability equivalence, and linear variable/clause
blowup. -/
theorem sat3_reduces_to_oneInThree {n : ℕ} (F : Sat3Formula n) :
    (∀ c ∈ sat3ToOneInThree F, c.arity = 3 ∧ HEq c.rel oneInThreeRel) ∧
    (Sat3Satisfiable F ↔ CSPSatisfiable (sat3ToOneInThree F)) ∧
    oneInThreeVars n F.length = 2 * n + 2 + 4 * F.length ∧
    (sat3ToOneInThree F).length = 1 + n + 3 * F.length :=
  ⟨sat3ToOneInThree_all_oneInThree F, sat3_iff_oneInThree F, rfl, sat3ToOneInThree_length F⟩

/-! ### Concrete Linear-Size Reduction `3-SAT ≤_p NAE-3SAT` -/

/-- Helper to construct a ternary `nae3Rel` constraint from three variable indices. -/
def mkNae3 {N : ℕ} (a b c : Fin N) : CSPConstraint N :=
  ⟨3, nae3Rel, ![a, b, c]⟩

private theorem mkNae3_sat_iff {N : ℕ} (β : Fin N → Bool) (a b c : Fin N) :
    (mkNae3 a b c).Sat β ↔ nae3Rel ![β a, β b, β c] = true := by
  unfold CSPConstraint.Sat mkNae3
  have h : (fun i : Fin 3 => β (![a, b, c] i)) = ![β a, β b, β c] := by
    funext i
    fin_cases i <;> rfl
  rw [h]

def nae3GadgetAux (x y _w : Bool) : Bool × Bool :=
  if x || y then (false, true) else (true, false)

private theorem nae3Gadget_fwd (x y w : Bool) (h : (x || y || w) = true) :
    let (u, nu) := nae3GadgetAux x y w
    nae3Rel ![u, u, nu] = true ∧
    nae3Rel ![x, y, u] = true ∧
    nae3Rel ![w, false, nu] = true := by
  revert x y w h
  decide

private theorem nae3Gadget_bwd (x y w s u nu : Bool)
    (h0 : nae3Rel ![u, u, nu] = true)
    (h1 : nae3Rel ![x, y, u] = true)
    (h2 : nae3Rel ![w, s, nu] = true) :
    (xor x s || xor y s || xor w s) = true := by
  revert x y w s u nu h0 h1 h2
  decide

private theorem nae3_neg_gadget (x nx : Bool)
    (h : nae3Rel ![x, x, nx] = true) : nx = !x := by
  revert x nx h
  decide

private theorem xor_neg_eq_decide (a s : Bool) :
    xor (!a) s = decide (xor a s = false) := by
  revert a s; decide

private theorem xor_pos_eq_decide (a s : Bool) :
    xor a s = decide (xor a s = true) := by
  revert a s; decide

/-- Variable count of the `NAE-3SAT` reduction for a 3-SAT formula with `n` variables and
`m` clauses: `2n + 1 + 2m`. -/
abbrev nae3Vars (n m : ℕ) : ℕ := 2 * n + 1 + 2 * m

def naePosVar {n m : ℕ} (v : Fin n) : Fin (nae3Vars n m) :=
  ⟨v.1, by dsimp [nae3Vars]; omega⟩

def naeNegVar {n m : ℕ} (v : Fin n) : Fin (nae3Vars n m) :=
  ⟨n + v.1, by dsimp [nae3Vars]; omega⟩

def naeRefVar {n m : ℕ} : Fin (nae3Vars n m) :=
  ⟨2 * n, by dsimp [nae3Vars]; omega⟩

def naeAuxVar {n m : ℕ} (j : Fin m) (r : Fin 2) : Fin (nae3Vars n m) :=
  ⟨2 * n + 1 + 2 * j.1 + r.1, by dsimp [nae3Vars]; omega⟩

def naeLitVar {n m : ℕ} (ℓ : Lit n) : Fin (nae3Vars n m) :=
  if ℓ.2 then naePosVar ℓ.1 else naeNegVar ℓ.1

/-- Concrete polynomial-size reduction from `3-SAT` to pure positive `NAE-3SAT`:
produces `n + 3 * F.length` constraints over `2 * n + 1 + 2 * F.length` variables,
every single one using `nae3Rel`. -/
def sat3ToNae3 {n : ℕ} (F : Sat3Formula n) :
    CSPInstance (nae3Vars n F.length) :=
  let negConstraints : CSPInstance (nae3Vars n F.length) :=
    (List.finRange n).map fun v =>
      mkNae3 (naePosVar v) (naePosVar v) (naeNegVar v)
  let clauseConstraints : CSPInstance (nae3Vars n F.length) :=
    (List.finRange F.length).flatMap fun j =>
      let c := F.get j
      let u := naeAuxVar j 0
      let nu := naeAuxVar j 1
      [ mkNae3 u u nu,
        mkNae3 (naeLitVar c.lit1) (naeLitVar c.lit2) u,
        mkNae3 (naeLitVar c.lit3) naeRefVar nu ]
  negConstraints ++ clauseConstraints

/-- [PROVED] Every constraint in `sat3ToNae3 F` is a pure `nae3Rel` constraint. -/
theorem sat3ToNae3_all_nae3 {n : ℕ} (F : Sat3Formula n) :
    ∀ c ∈ sat3ToNae3 F, c.arity = 3 ∧ HEq c.rel nae3Rel := by
  intro c hc
  simp only [sat3ToNae3, List.mem_append, List.mem_map, List.mem_flatMap] at hc
  rcases hc with ⟨v, _, rfl⟩ | ⟨j, _, hmem⟩
  · exact ⟨rfl, HEq.rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> exact ⟨rfl, HEq.rfl⟩

/-- [PROVED] Exact linear constraint count of `sat3ToNae3 F`: `n + 3 * F.length`. -/
theorem sat3ToNae3_length {n : ℕ} (F : Sat3Formula n) :
    (sat3ToNae3 F).length = n + 3 * F.length := by
  simp only [sat3ToNae3, List.length_append, List.length_map, List.length_finRange,
    List.length_flatMap, List.length_cons, List.length_nil]
  have hconst : ((List.finRange F.length).map fun _ => 0 + 1 + 1 + 1) =
      List.replicate F.length 3 := by
    rw [List.map_const', List.length_finRange]
  rw [hconst, List.sum_replicate, smul_eq_mul]
  omega

/-- [PROVED] Exact satisfiability equivalence `3-SAT ↔ NAE-3SAT`. -/
theorem sat3_iff_nae3 {n : ℕ} (F : Sat3Formula n) :
    Sat3Satisfiable F ↔ CSPSatisfiable (sat3ToNae3 F) := by
  constructor
  · rintro ⟨α, hα⟩
    let β : Fin (nae3Vars n F.length) → Bool := fun idx =>
      if h1 : idx.1 < n then α ⟨idx.1, h1⟩
      else if h2 : idx.1 < 2 * n then !(α ⟨idx.1 - n, by omega⟩)
      else if idx.1 = 2 * n then false
      else
        let off := idx.1 - (2 * n + 1)
        let jVal := off / 2
        let rVal := off % 2
        if hj : jVal < F.length then
          let c := F.get ⟨jVal, hj⟩
          let g := nae3GadgetAux (satLit α c.lit1) (satLit α c.lit2) (satLit α c.lit3)
          if rVal = 0 then g.1 else g.2
        else false
    have hβPos : ∀ v : Fin n, β (naePosVar v) = α v := fun v => by
      simp [β, naePosVar, v.2]
    have hβNeg : ∀ v : Fin n, β (naeNegVar v) = !(α v) := fun v => by
      have h1 : ¬ (n + v.1 < n) := by omega
      have h2 : n + v.1 < 2 * n := by omega
      simp [β, naeNegVar, h1, h2]
    have hβRef : β naeRefVar = false := by
      have h1 : ¬ (2 * n < n) := by omega
      simp [β, naeRefVar, h1]
    have hβLit : ∀ ℓ : Lit n, β (naeLitVar ℓ) = satLit α ℓ := fun ℓ => by
      cases ℓ with
      | mk v p =>
        cases p
        · simp [naeLitVar, hβNeg, satLit]
        · simp [naeLitVar, hβPos, satLit]
    have hβAux : ∀ (j : Fin F.length) (r : Fin 2),
        let c := F.get j
        let g := nae3GadgetAux (satLit α c.lit1) (satLit α c.lit2) (satLit α c.lit3)
        β (naeAuxVar j r) = if r.1 = 0 then g.1 else g.2 := fun j r => by
      have h1 : ¬ (2 * n + 1 + 2 * j.1 + r.1 < n) := by omega
      have h2 : ¬ (2 * n + 1 + 2 * j.1 + r.1 < 2 * n) := by omega
      have h3 : ¬ (2 * n + 1 + 2 * j.1 + r.1 = 2 * n) := by omega
      have hoff : 2 * n + 1 + 2 * j.1 + r.1 - (2 * n + 1) = 2 * j.1 + r.1 := by omega
      have hdiv : (2 * j.1 + r.1) / 2 = j.1 := by omega
      have hmod : (2 * j.1 + r.1) % 2 = r.1 := by omega
      simp only [β, naeAuxVar, h1, h2, h3, ↓reduceDIte, ↓reduceIte, hoff, hdiv, hmod, j.2]
    refine ⟨β, fun c hc => ?_⟩
    simp only [sat3ToNae3, List.mem_append, List.mem_map, List.mem_flatMap] at hc
    rcases hc with ⟨v, _, rfl⟩ | ⟨j, _, hmem⟩
    · rw [mkNae3_sat_iff, hβPos, hβNeg]
      cases α v <;> decide
    · have hcj : (F.get j).Sat α := hα (F.get j) (List.get_mem F j)
      have hor : (satLit α (F.get j).lit1 || satLit α (F.get j).lit2 ||
          satLit α (F.get j).lit3) = true := by
        rcases hcj with h1 | h2 | h3
        · rw [h1]; rfl
        · rw [h2]; cases satLit α (F.get j).lit1 <;> rfl
        · rw [h3]; cases satLit α (F.get j).lit1 <;> cases satLit α (F.get j).lit2 <;> rfl
      have hgad := nae3Gadget_fwd _ _ _ hor
      have ha0 := hβAux j 0
      have ha1 := hβAux j 1
      dsimp only at ha0 ha1
      simp only [Fin.val_zero, ↓reduceIte] at ha0
      simp only [Fin.val_one, one_ne_zero, ↓reduceIte] at ha1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · rw [mkNae3_sat_iff, ha0, ha1]
        exact hgad.1
      · rw [mkNae3_sat_iff, hβLit, hβLit, ha0]
        exact hgad.2.1
      · rw [mkNae3_sat_iff, hβLit, hβRef, ha1]
        exact hgad.2.2
  · rintro ⟨β, hβ⟩
    let s : Bool := β naeRefVar
    have hneg : ∀ v : Fin n, β (naeNegVar v) = !(β (naePosVar v)) := fun v => by
      have hc := hβ (mkNae3 (naePosVar v) (naePosVar v) (naeNegVar v)) (by
        simp only [sat3ToNae3, List.mem_append, List.mem_map]
        exact Or.inl ⟨v, List.mem_finRange v, rfl⟩)
      rw [mkNae3_sat_iff] at hc
      exact nae3_neg_gadget _ _ hc
    let α : Fin n → Bool := fun v => xor (β (naePosVar v)) s
    have hlit : ∀ ℓ : Lit n, xor (β (naeLitVar ℓ)) s = satLit α ℓ := fun ℓ => by
      cases ℓ with
      | mk v p =>
        cases p
        · simp only [naeLitVar, Bool.false_eq_true, ↓reduceIte, hneg, α, satLit]
          exact xor_neg_eq_decide (β (naePosVar v)) s
        · simp only [naeLitVar, ↓reduceIte, α, satLit]
          exact xor_pos_eq_decide (β (naePosVar v)) s
    refine ⟨α, fun c hc => ?_⟩
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hc
    have hmem_clause : ∀ C ∈
        [ mkNae3 (naeAuxVar j 0) (naeAuxVar j 0) (naeAuxVar j 1),
          mkNae3 (naeLitVar (F.get j).lit1) (naeLitVar (F.get j).lit2) (naeAuxVar j 0),
          mkNae3 (naeLitVar (F.get j).lit3) naeRefVar (naeAuxVar j 1) ],
        C ∈ sat3ToNae3 F := by
      intro C hC
      unfold sat3ToNae3
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hC⟩)
    have hc0 := hβ (mkNae3 (naeAuxVar j 0) (naeAuxVar j 0) (naeAuxVar j 1))
      (hmem_clause _ (by simp))
    have hc1 := hβ (mkNae3 (naeLitVar (F.get j).lit1) (naeLitVar (F.get j).lit2) (naeAuxVar j 0))
      (hmem_clause _ (by simp))
    have hc2 := hβ (mkNae3 (naeLitVar (F.get j).lit3) naeRefVar (naeAuxVar j 1))
      (hmem_clause _ (by simp))
    rw [mkNae3_sat_iff] at hc0 hc1 hc2
    have hor := nae3Gadget_bwd _ _ _ s _ _ hc0 hc1 hc2
    rw [hlit, hlit, hlit] at hor
    simp only [Bool.or_eq_true] at hor
    rcases hor with (h1 | h2) | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)

/-- [PROVED] **Concrete Polynomial-Size Reduction `3-SAT ≤_p NAE-3SAT`**: packages pure
`nae3Rel` constraints, exact satisfiability equivalence, and linear variable/clause blowup. -/
theorem sat3_reduces_to_nae3 {n : ℕ} (F : Sat3Formula n) :
    (∀ c ∈ sat3ToNae3 F, c.arity = 3 ∧ HEq c.rel nae3Rel) ∧
    (Sat3Satisfiable F ↔ CSPSatisfiable (sat3ToNae3 F)) ∧
    nae3Vars n F.length = 2 * n + 1 + 2 * F.length ∧
    (sat3ToNae3 F).length = n + 3 * F.length :=
  ⟨sat3ToNae3_all_nae3 F, sat3_iff_nae3 F, rfl, sat3ToNae3_length F⟩

/-! ## Section 9: Schaefer Polymorphism Separation & Concrete Solver Witnesses -/

/-- Horn implication relation `(x₀ ∧ x₁) → x₂`. -/
def hornImplRel : BoolRel 3 := fun t => !(t 0 && t 1) || t 2

/-- Unary `true` relation `x₀ = true` (Horn and Dual-Horn, Bijunctive, Affine). -/
def unitTrueRel : BoolRel 1 := fun t => t 0

/-- Unary `false` relation `x₀ = false` (Horn and Dual-Horn, Bijunctive, Affine). -/
def unitFalseRel : BoolRel 1 := fun t => !(t 0)

/-- Dual-Horn relation `x₀ ∨ x₁ ∨ ¬x₂`. -/
def dualHornClauseRel : BoolRel 3 := fun t => t 0 || t 1 || !(t 2)

/-- Bijunctive binary inequality `x₀ ≠ x₁` (2-SAT and Affine, neither Horn nor Dual-Horn). -/
def neqRel : BoolRel 2 := fun t => xor (t 0) (t 1)

/-- Ternary even-parity relation `x₀ ⊕ x₁ ⊕ x₂ = false` (Affine, not Bijunctive/Horn/Dual-Horn). -/
def evenXor3Rel : BoolRel 3 := fun t => !(xor (xor (t 0) (t 1)) (t 2))

/-- Ternary odd-parity relation `x₀ ⊕ x₁ ⊕ x₂ = true` (Affine, not 0-valid). -/
def oddXor3Rel : BoolRel 3 := fun t => xor (xor (t 0) (t 1)) (t 2)

private theorem hornImplRel_isHorn : IsHorn hornImplRel := by
  rw [isHorn_iff]
  intro x y hx hy
  simp only [hornImplRel] at hx hy ⊢
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
    cases k0 : y 0 <;> cases k1 : y 1 <;> cases k2 : y 2 <;> simp_all

private theorem dualHornClauseRel_isDualHorn : IsDualHorn dualHornClauseRel := by
  rw [isDualHorn_iff]
  intro x y hx hy
  simp only [dualHornClauseRel] at hx hy ⊢
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
    cases k0 : y 0 <;> cases k1 : y 1 <;> cases k2 : y 2 <;> simp_all

private theorem neqRel_isBijunctive : IsBijunctive neqRel := by
  rw [isBijunctive_iff]
  intro x y z hx hy hz
  simp only [neqRel] at hx hy hz ⊢
  cases x0 : x 0 <;> cases x1 : x 1 <;> cases y0 : y 0 <;> cases y1 : y 1 <;>
    cases z0 : z 0 <;> cases z1 : z 1 <;> simp_all [maj3]

private theorem xor_reassoc_3x3 (a0 a1 a2 b0 b1 b2 c0 c1 c2 : Bool) :
    xor (xor (xor (xor a0 b0) c0) (xor (xor a1 b1) c1)) (xor (xor a2 b2) c2) =
    xor (xor (xor (xor a0 a1) a2) (xor (xor b0 b1) b2)) (xor (xor c0 c1) c2) := by
  have h : bv (xor (xor (xor (xor a0 b0) c0) (xor (xor a1 b1) c1)) (xor (xor a2 b2) c2)) =
      bv (xor (xor (xor (xor a0 a1) a2) (xor (xor b0 b1) b2)) (xor (xor c0 c1) c2)) := by
    simp only [bv_xor_eq]
    ring
  have hinj : ∀ p q : Bool, bv p = bv q → p = q := by decide
  exact hinj _ _ h

private theorem evenXor3Rel_isAffine : IsAffine evenXor3Rel := by
  rw [isAffine_iff]
  intro x y z hx hy hz
  simp only [evenXor3Rel] at hx hy hz ⊢
  rw [xor_reassoc_3x3]
  have hx' : xor (xor (x 0) (x 1)) (x 2) = false := by
    cases h : xor (xor (x 0) (x 1)) (x 2)
    · rfl
    · rw [h] at hx; exact Bool.noConfusion hx
  have hy' : xor (xor (y 0) (y 1)) (y 2) = false := by
    cases h : xor (xor (y 0) (y 1)) (y 2)
    · rfl
    · rw [h] at hy; exact Bool.noConfusion hy
  have hz' : xor (xor (z 0) (z 1)) (z 2) = false := by
    cases h : xor (xor (z 0) (z 1)) (z 2)
    · rfl
    · rw [h] at hz; exact Bool.noConfusion hz
  rw [hx', hy', hz']
  rfl

private theorem oddXor3Rel_isAffine : IsAffine oddXor3Rel := by
  rw [isAffine_iff]
  intro x y z hx hy hz
  simp only [oddXor3Rel] at hx hy hz ⊢
  rw [xor_reassoc_3x3, hx, hy, hz]
  rfl

/-- Concrete satisfiable 0-valid instance on 3 variables. -/
def zeroValidWitness : CSPInstance 3 :=
  [⟨3, hornImplRel, ![0, 1, 2]⟩, ⟨3, evenXor3Rel, ![0, 1, 2]⟩]

/-- Concrete satisfiable 1-valid instance on 3 variables. -/
def oneValidWitness : CSPInstance 3 :=
  [⟨3, hornImplRel, ![0, 1, 2]⟩, ⟨3, oddXor3Rel, ![0, 1, 2]⟩]

/-- Concrete satisfiable Horn instance (`x₀ = T`, `x₁ = T`, `(x₀ ∧ x₁) → x₂`). -/
def hornWitness : CSPInstance 3 :=
  [⟨1, unitTrueRel, ![0]⟩, ⟨1, unitTrueRel, ![1]⟩, ⟨3, hornImplRel, ![0, 1, 2]⟩]

/-- Concrete unsatisfiable Horn instance (`x₀ = T`, `x₁ = T`, `(x₀ ∧ x₁) → x₂`, `x₂ = F`). -/
def hornUnsatWitness : CSPInstance 3 :=
  ⟨1, unitFalseRel, ![2]⟩ :: hornWitness

/-- Concrete satisfiable Dual-Horn instance (`x₂ = T`, `x₀ = F`, `x₀ ∨ x₁ ∨ ¬x₂`). -/
def dualHornWitness : CSPInstance 3 :=
  [⟨1, unitTrueRel, ![2]⟩, ⟨1, unitFalseRel, ![0]⟩, ⟨3, dualHornClauseRel, ![0, 1, 2]⟩]

/-- Concrete unsatisfiable Dual-Horn instance (`x₁ = F` added to `dualHornWitness`). -/
def dualHornUnsatWitness : CSPInstance 3 :=
  ⟨1, unitFalseRel, ![1]⟩ :: dualHornWitness

/-- Concrete satisfiable Bijunctive instance (`x₀ ≠ x₁`, `x₁ ≠ x₂`). -/
def bijunctiveWitness : CSPInstance 3 :=
  [⟨2, neqRel, ![0, 1]⟩, ⟨2, neqRel, ![1, 2]⟩]

/-- Concrete unsatisfiable Bijunctive instance (odd inequality cycle `x₀ ≠ x₁ ≠ x₂ ≠ x₀`). -/
def bijunctiveUnsatWitness : CSPInstance 3 :=
  ⟨2, neqRel, ![2, 0]⟩ :: bijunctiveWitness

/-- Concrete satisfiable Affine instance (`x₀ ⊕ x₁ ⊕ x₂ = 1`, `x₀ = 1`). -/
def affineWitness : CSPInstance 3 :=
  [⟨3, oddXor3Rel, ![0, 1, 2]⟩, ⟨1, unitTrueRel, ![0]⟩]

/-- Concrete unsatisfiable Affine instance (`x₀ ⊕ x₁ ⊕ x₂ = 0` and `x₀ ⊕ x₁ ⊕ x₂ = 1`). -/
def affineUnsatWitness : CSPInstance 3 :=
  [⟨3, evenXor3Rel, ![0, 1, 2]⟩, ⟨3, oddXor3Rel, ![0, 1, 2]⟩]

/-- Concrete satisfiable `1-in-3 SAT` instance. -/
def oneInThreeWitness : CSPInstance 3 :=
  [mkOneInThree 0 1 2]

/-- Concrete unsatisfiable `1-in-3 SAT` instance (`R(x₀, x₀, x₀)`). -/
def oneInThreeUnsatWitness : CSPInstance 1 :=
  [mkOneInThree 0 0 0]

/-- Concrete satisfiable `NAE-3SAT` instance. -/
def nae3Witness : CSPInstance 3 :=
  [mkNae3 0 1 2]

/-- Concrete unsatisfiable `NAE-3SAT` instance (`NAE(x₀, x₀, x₀)`). -/
def nae3UnsatWitness : CSPInstance 1 :=
  [mkNae3 0 0 0]

/-- [PROVED] `zeroValidWitness` is 0-valid and solved by `solveZeroValid`. -/
theorem zeroValidWitness_verified :
    (∀ c ∈ zeroValidWitness, IsZeroValid c.rel) ∧ (solveZeroValid zeroValidWitness).isSome := by
  refine ⟨?_, rfl⟩
  intro c hc
  simp only [zeroValidWitness, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> rw [isZeroValid_iff] <;> decide

/-- [PROVED] `oneValidWitness` is 1-valid and solved by `solveOneValid`. -/
theorem oneValidWitness_verified :
    (∀ c ∈ oneValidWitness, IsOneValid c.rel) ∧ (solveOneValid oneValidWitness).isSome := by
  refine ⟨?_, rfl⟩
  intro c hc
  simp only [oneValidWitness, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> rw [isOneValid_iff] <;> decide

/-- [PROVED] `hornWitness` is Horn and solved by `solveHorn`; `hornUnsatWitness` is Horn and
refuted (`none`) by `solveHorn`. -/
theorem hornWitness_verified :
    (∀ c ∈ hornWitness, IsHorn c.rel) ∧
    (solveHorn hornWitness).isSome ∧
    (∀ c ∈ hornUnsatWitness, IsHorn c.rel) ∧
    solveHorn hornUnsatWitness = none := by
  have hH : ∀ c ∈ hornWitness, IsHorn c.rel := by
    intro c hc
    simp only [hornWitness, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · decide
    · decide
    · exact hornImplRel_isHorn
  have hHU : ∀ c ∈ hornUnsatWitness, IsHorn c.rel := by
    intro c hc
    simp only [hornUnsatWitness, hornWitness, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · exact hornImplRel_isHorn
  refine ⟨hH, ?_, hHU, ?_⟩
  · exact solveHorn_complete ⟨![true, true, true], by decide⟩
  · cases hs : solveHorn hornUnsatWitness with
    | none => rfl
    | some α =>
      exfalso
      have hsat := solveHorn_sound hHU hs
      have h0 := hsat ⟨1, unitTrueRel, ![0]⟩ (by simp [hornUnsatWitness, hornWitness])
      have h1 := hsat ⟨1, unitTrueRel, ![1]⟩ (by simp [hornUnsatWitness, hornWitness])
      have h2 := hsat ⟨1, unitFalseRel, ![2]⟩ (by simp [hornUnsatWitness])
      have h3 := hsat ⟨3, hornImplRel, ![0, 1, 2]⟩ (by simp [hornUnsatWitness, hornWitness])
      simp only [CSPConstraint.Sat, unitTrueRel, unitFalseRel, hornImplRel,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
      simp only [h0, h1, Bool.and_self, Bool.not_true, Bool.false_or] at h3
      rw [h3] at h2
      exact Bool.noConfusion h2

/-- [PROVED] `dualHornWitness` is Dual-Horn and solved by `solveDualHorn`;
`dualHornUnsatWitness` is Dual-Horn and refuted (`none`) by `solveDualHorn`. -/
theorem dualHornWitness_verified :
    (∀ c ∈ dualHornWitness, IsDualHorn c.rel) ∧
    (solveDualHorn dualHornWitness).isSome ∧
    (∀ c ∈ dualHornUnsatWitness, IsDualHorn c.rel) ∧
    solveDualHorn dualHornUnsatWitness = none := by
  have hD : ∀ c ∈ dualHornWitness, IsDualHorn c.rel := by
    intro c hc
    simp only [dualHornWitness, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · decide
    · decide
    · exact dualHornClauseRel_isDualHorn
  have hDU : ∀ c ∈ dualHornUnsatWitness, IsDualHorn c.rel := by
    intro c hc
    simp only [dualHornUnsatWitness, dualHornWitness, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · exact dualHornClauseRel_isDualHorn
  refine ⟨hD, ?_, hDU, ?_⟩
  · exact solveDualHorn_complete ⟨![false, true, true], by decide⟩
  · cases hs : solveDualHorn dualHornUnsatWitness with
    | none => rfl
    | some α =>
      exfalso
      have hsat := solveDualHorn_sound hDU hs
      have h0 := hsat ⟨1, unitFalseRel, ![0]⟩ (by simp [dualHornUnsatWitness, dualHornWitness])
      have h1 := hsat ⟨1, unitFalseRel, ![1]⟩ (by simp [dualHornUnsatWitness])
      have h2 := hsat ⟨1, unitTrueRel, ![2]⟩ (by simp [dualHornUnsatWitness, dualHornWitness])
      have h3 := hsat ⟨3, dualHornClauseRel, ![0, 1, 2]⟩
        (by simp [dualHornUnsatWitness, dualHornWitness])
      simp only [CSPConstraint.Sat, unitTrueRel, unitFalseRel, dualHornClauseRel,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
      simp only [h2, Bool.not_true, Bool.or_false, Bool.or_eq_true] at h3
      rcases h3 with ha | hb
      · rw [ha] at h0; exact Bool.noConfusion h0
      · rw [hb] at h1; exact Bool.noConfusion h1

/-- [PROVED] `bijunctiveWitness` is Bijunctive and solved by `solveBijunctive`;
`bijunctiveUnsatWitness` is Bijunctive and refuted (`none`) by `solveBijunctive`. -/
theorem bijunctiveWitness_verified :
    (∀ c ∈ bijunctiveWitness, IsBijunctive c.rel) ∧
    (solveBijunctive bijunctiveWitness).isSome ∧
    (∀ c ∈ bijunctiveUnsatWitness, IsBijunctive c.rel) ∧
    solveBijunctive bijunctiveUnsatWitness = none := by
  have hB : ∀ c ∈ bijunctiveWitness, IsBijunctive c.rel := by
    intro c hc
    simp only [bijunctiveWitness, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> exact neqRel_isBijunctive
  have hBU : ∀ c ∈ bijunctiveUnsatWitness, IsBijunctive c.rel := by
    intro c hc
    simp only [bijunctiveUnsatWitness, bijunctiveWitness, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with rfl | rfl | rfl <;> exact neqRel_isBijunctive
  refine ⟨hB, ?_, hBU, ?_⟩
  · exact solveBijunctive_complete hB ⟨![true, false, true], by decide⟩
  · cases hs : solveBijunctive bijunctiveUnsatWitness with
    | none => rfl
    | some α =>
      exfalso
      have hsat := solveBijunctive_sound hBU hs
      have h01 := hsat ⟨2, neqRel, ![0, 1]⟩ (by simp [bijunctiveUnsatWitness, bijunctiveWitness])
      have h12 := hsat ⟨2, neqRel, ![1, 2]⟩ (by simp [bijunctiveUnsatWitness, bijunctiveWitness])
      have h20 := hsat ⟨2, neqRel, ![2, 0]⟩ (by simp [bijunctiveUnsatWitness])
      simp only [CSPConstraint.Sat, neqRel, Matrix.cons_val_zero, Matrix.cons_val_one] at h01 h12 h20
      cases a0 : α 0 <;> cases a1 : α 1 <;> cases a2 : α 2 <;> simp_all

/-- [PROVED] `affineWitness` is Affine and solved by `solveAffine`;
`affineUnsatWitness` is Affine and refuted (`none`) by `solveAffine`. -/
theorem affineWitness_verified :
    (∀ c ∈ affineWitness, IsAffine c.rel) ∧
    (solveAffine affineWitness).isSome ∧
    (∀ c ∈ affineUnsatWitness, IsAffine c.rel) ∧
    solveAffine affineUnsatWitness = none := by
  have hAff : ∀ c ∈ affineWitness, IsAffine c.rel := by
    intro c hc
    simp only [affineWitness, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact oddXor3Rel_isAffine
    · decide
  have hAffU : ∀ c ∈ affineUnsatWitness, IsAffine c.rel := by
    intro c hc
    simp only [affineUnsatWitness, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact evenXor3Rel_isAffine
    · exact oddXor3Rel_isAffine
  refine ⟨hAff, ?_, hAffU, ?_⟩
  · exact solveAffine_complete hAff ⟨![true, false, false], by decide⟩
  · cases hs : solveAffine affineUnsatWitness with
    | none => rfl
    | some α =>
      exfalso
      have hsat := solveAffine_sound hAffU hs
      have h1 := hsat ⟨3, evenXor3Rel, ![0, 1, 2]⟩ (by simp [affineUnsatWitness])
      have h2 := hsat ⟨3, oddXor3Rel, ![0, 1, 2]⟩ (by simp [affineUnsatWitness])
      simp only [CSPConstraint.Sat, evenXor3Rel, oddXor3Rel] at h1 h2
      rw [h2] at h1
      exact Bool.noConfusion h1

/-- [PROVED] `oneInThreeWitness` is satisfiable, `oneInThreeUnsatWitness` is unsatisfiable,
and neither belongs to any Schaefer polymorphism class. -/
theorem oneInThreeWitness_verified :
    CSPSatisfiable oneInThreeWitness ∧
    ¬ CSPSatisfiable oneInThreeUnsatWitness ∧
    ¬ IsSchaeferClass oneInThreeWitness := by
  refine ⟨⟨![true, false, false], by decide⟩, ?_, ?_⟩
  · rintro ⟨α, hα⟩
    have hc := hα (mkOneInThree 0 0 0) (by simp [oneInThreeUnsatWitness])
    rw [mkOneInThree_sat_iff] at hc
    cases h : α 0 <;> simp [h, oneInThreeRel] at hc
  · rintro ⟨tag, htag⟩
    exact oneInThreeRel_not_schaefer ⟨tag, htag (mkOneInThree 0 1 2) (by simp [oneInThreeWitness])⟩

/-- [PROVED] `nae3Witness` is satisfiable, `nae3UnsatWitness` is unsatisfiable,
and neither belongs to any Schaefer polymorphism class. -/
theorem nae3Witness_verified :
    CSPSatisfiable nae3Witness ∧
    ¬ CSPSatisfiable nae3UnsatWitness ∧
    ¬ IsSchaeferClass nae3Witness := by
  refine ⟨⟨![true, false, false], by decide⟩, ?_, ?_⟩
  · rintro ⟨α, hα⟩
    have hc := hα (mkNae3 0 0 0) (by simp [nae3UnsatWitness])
    rw [mkNae3_sat_iff] at hc
    cases h : α 0 <;> simp [h, nae3Rel] at hc
  · rintro ⟨tag, htag⟩
    exact nae3Rel_not_schaefer ⟨tag, htag (mkNae3 0 1 2) (by simp [nae3Witness])⟩

end ComplexityTheory.SchaeferDichotomy
