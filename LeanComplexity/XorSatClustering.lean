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

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Order.SymmDiff
import Mathlib.Tactic.Linarith

/-!
# XORSAT: Clustered Solution Spaces Co-Exist with Polynomial-Time Solvability

## Context

In 2010 V. Deolalikar circulated a claimed proof of `P ≠ NP` (catalogued, together with
many other attempts, on G. Woeginger's "P-versus-NP page"). A central ingredient of that
argument was that the solution space of hard random `k`-SAT instances is *clustered*:
solutions split into many far-apart groups with frozen variables, and the claim was that
such geometry is incompatible with polynomial-time algorithms.

A classical objection raised immediately is **XORSAT**: systems of parity (XOR) equations
over `GF(2)`. Random `k`-XORSAT is known (non-rigorously by Mézard, Ricci-Tersenghi and
Zecchina, J. Stat. Phys. 111 (2003), and in related rigorous work, e.g. Achlioptas and
Molloy 2015) to exhibit the same clustering phenomenology as random `k`-SAT, yet every
XORSAT instance is solvable in polynomial time by Gaussian elimination (XORSAT is one of
the tractable cases of Schaefer's dichotomy, STOC 1978). Hence solution-space geometry
*alone* cannot separate `P` from `NP`.

This file formalizes a **deterministic, structural** version of that objection. It does not
prove, refute, or make progress on `P` vs `NP`, and it proves nothing about *random*
instances (those results are only cited above).

## Main results

* [PROVED] `solve`: a computable Gaussian-elimination solver over `GF(2)` (variable
  elimination plus back-substitution), with `solve_sound`, `solve_complete`,
  `solve_isSome_iff` and `solve_eq_none_iff` (it decides satisfiability).
* [PROVED] `solveCost_le`: the explicit operation count `solveCost`, defined by the same
  recursion as `solve`, satisfies `solveCost S ≤ (S.length + 1) ^ 2 * (n + 1)`. The cost
  model charges `n + 1` units for each pivot scan, each row operation on an `n`-bit row and
  each back-substitution step; it is an operation count of this algorithm, **not** a
  Turing-machine time bound.
* [PROVED] `sat_iff_exists_homogeneous`, `homogeneous_sat_bxor`: the solution set of a
  satisfiable system is a coset (under pointwise XOR `bxor`) of the solution set of the
  homogeneous system `S.homog`, which corresponds to the `GF(2)`-subspace `homSpace S`;
  `card_solutions`: the number of solutions is `0` or `2 ^ m` with `m ≤ n`.
* [PROVED] Hadamard 3-XOR family `hadamardSystem k` on `2 ^ k` variables indexed (via the
  base-2 digit equivalence `idx`) by `x ∈ GF(2)^k`, with equations `y_0 = 0` and
  `y_{x ⊕ x'} ⊕ y_x ⊕ y_{x'} = 0`: its solutions are exactly the `2 ^ k` Hadamard codewords
  `y_x = ⟨c, x⟩` (`hadamard_sat_iff`, `hadamard_card_solutions`); any two distinct solutions
  differ in exactly `2 ^ (k - 1)` of the `2 ^ k` coordinates (`hadamard_pairwise_far`); for
  every `x ≠ 0` there are solutions with `y_x = 0` and with `y_x = 1`
  (`hadamard_not_frozen`); and `solve` finds a solution (`hadamard_solve_isSome`).
* [PROVED] Concrete `decide`-checked instances: `solve` succeeds on `hadamardSystem 2`
  (`hadamardSystem_two_solve`) and returns `none` on the 3-variable unsatisfiable cycle
  `triSystem` (`triSystem_solve`, hence `triSystem_unsat`).

## [BARRIER] Interpretation

For every `k` the Hadamard system is a satisfiable 3-XORSAT instance on `N = 2 ^ k`
variables whose `N` solutions are pairwise at relative Hamming distance exactly `1/2` (so
they are "maximally spread out") and no variable other than `y_0` takes the same value in
all solutions, while the polynomial-operation-count solver `solve` handles every XORSAT
instance. This is the deterministic, structural core of the XORSAT objection to
Deolalikar's 2010 argument raised in the public critiques of that manuscript (e.g. in the
discussions on R. Lipton and K. Regan's blog and the associated Polymath wiki page): an
argument that infers hardness only from such solution-space geometry would equally apply to
XORSAT, which `solve` decides. Caveats: the Hadamard family is a structured family with
only `N` (not `exp(N)`) solutions; nothing is proved here about clusters, frozen variables
or thresholds of *random* `k`-SAT or `k`-XORSAT instances (those are only cited above), and
nothing here is progress on `P` vs `NP`.
-/

@[expose] public section

namespace ComplexityTheory.XorSatClustering

open scoped symmDiff

/-! ### Booleans as elements of `GF(2)` -/

/-- The embedding `Bool → ZMod 2` (`true ↦ 1`, `false ↦ 0`). -/
def bv (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem bv_xor (a b : Bool) : bv (xor a b) = bv a + bv b := by
  cases a <;> cases b <;> decide

private theorem bv_inj {a b : Bool} : bv a = bv b ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem zmod2_add_self (z : ZMod 2) : z + z = 0 := by
  revert z; decide

private theorem zmod2_ne_add_one {z w : ZMod 2} (h : z ≠ w) : z + 1 = w := by
  revert z w; decide

private theorem zmod2_eq_of_add3 {a b c : ZMod 2} (h : a + b + c = 0) : a = b + c := by
  revert a b c; decide

private theorem bv_decide_eq_one (z : ZMod 2) : bv (decide (z = 1)) = z := by
  revert z; decide

/-- Pointwise XOR of Boolean vectors. -/
def bxor {ι : Type*} (α β : ι → Bool) : ι → Bool := fun i => xor (α i) (β i)

private theorem bxor_bxor_cancel {ι : Type*} (β δ : ι → Bool) : bxor β (bxor β δ) = δ := by
  funext i; simp [bxor]

/-- [PROVED] Over `GF(2)`, summing over a symmetric difference is the sum of the sums. -/
theorem sum_symmDiff_zmod2 {ι : Type*} [DecidableEq ι] (s t : Finset ι) (f : ι → ZMod 2) :
    ∑ i ∈ s ∆ t, f i = ∑ i ∈ s, f i + ∑ i ∈ t, f i := by
  have h1 : s ∪ t = s ∆ t ∪ s ∩ t := (symmDiff_sup_inf s t).symm
  have h2 : Disjoint (s ∆ t) (s ∩ t) := disjoint_symmDiff_inf s t
  rw [← Finset.sum_union_inter, h1, Finset.sum_union h2, add_assoc, zmod2_add_self, add_zero]

/-! ### XOR equations and systems -/

/-- A parity equation `⊕_{i ∈ vars} x_i = rhs` over `n` Boolean variables. -/
structure XorEq (n : ℕ) where
  /-- The variables occurring (with odd multiplicity) in the equation. -/
  vars : Finset (Fin n)
  /-- The right-hand side. -/
  rhs : Bool

namespace XorEq

variable {n : ℕ}

/-- The parity of `α` over `e.vars`, as an element of `GF(2)`. -/
def val (α : Fin n → Bool) (e : XorEq n) : ZMod 2 := ∑ i ∈ e.vars, bv (α i)

/-- `α` satisfies `e`: the XOR of `α` over `e.vars` equals `e.rhs`. -/
def Sat (α : Fin n → Bool) (e : XorEq n) : Prop := e.val α = bv e.rhs

instance (α : Fin n → Bool) (e : XorEq n) : Decidable (e.Sat α) :=
  inferInstanceAs (Decidable (_ = _))

end XorEq

/-- A system of XOR equations. -/
abbrev XorSystem (n : ℕ) := List (XorEq n)

/-- `α` satisfies every equation of `S`. -/
def XorSystem.Sat {n : ℕ} (α : Fin n → Bool) (S : XorSystem n) : Prop := ∀ e ∈ S, e.Sat α

instance {n : ℕ} (α : Fin n → Bool) (S : XorSystem n) : Decidable (S.Sat α) :=
  inferInstanceAs (Decidable (∀ e ∈ S, _))

variable {n : ℕ}

/-! ### Gaussian elimination over `GF(2)` -/

/-- The first variable (in index order) of a finite set of variables, if any. -/
def pivot (s : Finset (Fin n)) : Option (Fin n) :=
  (List.finRange n).find? fun i => decide (i ∈ s)

private theorem pivot_some {s : Finset (Fin n)} {v : Fin n} (h : pivot s = some v) :
    v ∈ s := by
  simpa using List.find?_some h

private theorem pivot_none {s : Finset (Fin n)} (h : pivot s = none) : s = ∅ := by
  rw [pivot, List.find?_eq_none] at h
  ext i
  simpa using h i (List.mem_finRange i)

/-- Eliminate pivot variable `v` from `e` using the pivot row `p` (a row operation). -/
def elimStep (v : Fin n) (p e : XorEq n) : XorEq n :=
  if v ∈ e.vars then ⟨p.vars ∆ e.vars, xor p.rhs e.rhs⟩ else e

private theorem sat_elimStep_iff {v : Fin n} {p e : XorEq n} {α : Fin n → Bool}
    (hp : p.Sat α) : (elimStep v p e).Sat α ↔ e.Sat α := by
  unfold elimStep
  split_ifs
  · simp only [XorEq.Sat, XorEq.val] at hp ⊢
    rw [sum_symmDiff_zmod2, hp, bv_xor]
    exact add_right_inj _
  · exact Iff.rfl

private theorem not_mem_elimStep {v : Fin n} {p e : XorEq n} (hv : v ∈ p.vars) :
    v ∉ (elimStep v p e).vars := by
  unfold elimStep
  split_ifs with h
  · simp [Finset.mem_symmDiff, hv, h]
  · exact h

private theorem val_update_of_not_mem {e : XorEq n} {v : Fin n} (h : v ∉ e.vars)
    (α : Fin n → Bool) (b : Bool) : e.val (Function.update α v b) = e.val α := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have : i ≠ v := fun hiv => h (hiv ▸ hi)
  simp [this]

private theorem bv_not (b : Bool) : bv (!b) = bv b + 1 := by
  cases b <;> decide

private theorem val_update_flip {e : XorEq n} {v : Fin n} (h : v ∈ e.vars)
    (α : Fin n → Bool) : e.val (Function.update α v (!α v)) = e.val α + 1 := by
  unfold XorEq.val
  rw [← Finset.add_sum_erase _ _ h, ← Finset.add_sum_erase _ _ h]
  have hrest : ∑ i ∈ e.vars.erase v, bv (Function.update α v (!α v) i) =
      ∑ i ∈ e.vars.erase v, bv (α i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [Finset.ne_of_mem_erase hi]
  rw [hrest, Function.update_self, bv_not]
  ring

/-- Back-substitution value for pivot `v` of row `e` given the rest of the assignment. -/
def backVal (α : Fin n → Bool) (v : Fin n) (e : XorEq n) : Bool :=
  if e.val α = bv e.rhs then α v else !α v

private theorem sat_update_backVal {e : XorEq n} {v : Fin n} (h : v ∈ e.vars)
    (α : Fin n → Bool) : e.Sat (Function.update α v (backVal α v e)) := by
  unfold backVal
  split_ifs with hs
  · rw [Function.update_eq_self]; exact hs
  · unfold XorEq.Sat
    rw [val_update_flip h]
    exact zmod2_ne_add_one hs

/-- Fuelled Gaussian elimination (structural recursion on the fuel, so it reduces in the
kernel). With fuel at least the number of equations it is a complete decision procedure. -/
def solveAux : ℕ → XorSystem n → Option (Fin n → Bool)
  | _, [] => some fun _ => false
  | 0, _ :: _ => none
  | k + 1, e :: S =>
    match pivot e.vars with
    | none => if e.rhs then none else solveAux k S
    | some v => (solveAux k (S.map (elimStep v e))).map
        fun α => Function.update α v (backVal α v e)

/-- Gaussian elimination over `GF(2)`: returns a satisfying assignment or `none`. -/
def solve (S : XorSystem n) : Option (Fin n → Bool) := solveAux S.length S

private theorem solveAux_sound :
    ∀ (k : ℕ) (S : XorSystem n) (α : Fin n → Bool), solveAux k S = some α → S.Sat α
  | _, [], _, _ => by intro e he; simp at he
  | 0, _ :: _, _, h => by simp [solveAux] at h
  | k + 1, e :: S, α, h => by
    simp only [solveAux] at h
    cases hp : pivot e.vars with
    | none =>
      rw [hp] at h
      have hE := pivot_none hp
      cases hr : e.rhs
      · rw [hr] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        have hS := solveAux_sound k S α h
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · simp [XorEq.Sat, XorEq.val, hE, hr, bv]
        · exact hS f hf
      · rw [hr] at h; simp at h
    | some v =>
      rw [hp] at h
      have hv := pivot_some hp
      obtain ⟨β, hβ, rfl⟩ := Option.map_eq_some_iff.mp h
      have hS := solveAux_sound k _ β hβ
      have he : e.Sat (Function.update β v (backVal β v e)) := sat_update_backVal hv β
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact he
      · have h1 := hS (elimStep v e f) (List.mem_map_of_mem hf)
        have h2 : (elimStep v e f).Sat (Function.update β v (backVal β v e)) := by
          unfold XorEq.Sat at h1 ⊢
          rw [val_update_of_not_mem (not_mem_elimStep hv)]
          exact h1
        exact (sat_elimStep_iff he).mp h2

private theorem solveAux_complete :
    ∀ (k : ℕ) (S : XorSystem n), S.length ≤ k → (∃ α, S.Sat α) → (solveAux k S).isSome
  | _, [], _, _ => by simp [solveAux]
  | 0, _ :: _, hk, _ => by simp at hk
  | k + 1, e :: S, hk, ⟨α, hα⟩ => by
    have hk' : S.length ≤ k := by simpa using hk
    have he : e.Sat α := hα e List.mem_cons_self
    have hS : XorSystem.Sat α S := fun f hf => hα f (List.mem_cons_of_mem _ hf)
    simp only [solveAux]
    cases hp : pivot e.vars with
    | none =>
      have hE := pivot_none hp
      have hr : e.rhs = false := by
        have h0 : (0 : ZMod 2) = bv e.rhs := by simpa [XorEq.Sat, XorEq.val, hE] using he
        cases h : e.rhs
        · rfl
        · rw [h] at h0; exact absurd h0 (by decide)
      simp only [hr, Bool.false_eq_true, ↓reduceIte]
      exact solveAux_complete k S hk' ⟨α, hS⟩
    | some v =>
      rw [Option.isSome_map]
      refine solveAux_complete k _ (by simpa using hk') ⟨α, fun f hf => ?_⟩
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
      exact (sat_elimStep_iff he).mpr (hS g hg)

/-- [PROVED] Soundness of the solver: any returned assignment satisfies the system. -/
theorem solve_sound {S : XorSystem n} {α : Fin n → Bool} (h : solve S = some α) : S.Sat α :=
  solveAux_sound _ _ _ h

/-- [PROVED] Completeness of the solver: on a satisfiable system it returns an assignment. -/
theorem solve_complete {S : XorSystem n} (h : ∃ α, S.Sat α) : (solve S).isSome :=
  solveAux_complete _ _ le_rfl h

/-- [PROVED] `solve` decides satisfiability. -/
theorem solve_isSome_iff (S : XorSystem n) : (solve S).isSome ↔ ∃ α, S.Sat α := by
  constructor
  · intro h
    obtain ⟨α, hα⟩ := Option.isSome_iff_exists.mp h
    exact ⟨α, solve_sound hα⟩
  · exact solve_complete

/-- [PROVED] `solve` returns `none` exactly on unsatisfiable systems. -/
theorem solve_eq_none_iff (S : XorSystem n) : solve S = none ↔ ∀ α, ¬ S.Sat α := by
  constructor
  · intro h α hα
    have hs := solve_complete ⟨α, hα⟩
    rw [h] at hs
    exact absurd hs (by simp)
  · intro h
    cases hs : solve S with
    | none => rfl
    | some α => exact absurd (solve_sound hs) (h α)

/-! ### Explicit operation count -/

/-- Operation count of `solveAux`, mirroring its recursion. A pivot scan, every row operation
(`elimStep` on an `n`-bit row) and every back-substitution step is charged `n + 1` units.
This is a step count of this particular algorithm, **not** a Turing-machine time bound. -/
def solveCostAux : ℕ → XorSystem n → ℕ
  | _, [] => 0
  | 0, _ :: _ => 0
  | k + 1, e :: S =>
    match pivot e.vars with
    | none => (n + 1) + solveCostAux k S
    | some v => (S.length + 2) * (n + 1) + solveCostAux k (S.map (elimStep v e))

/-- Operation count of `solve` (see `solveCostAux`). -/
def solveCost (S : XorSystem n) : ℕ := solveCostAux S.length S

private theorem step_le (L n : ℕ) :
    (L + 2) * (n + 1) + L * (L + 1) * (n + 1) ≤ (L + 1) * (L + 1 + 1) * (n + 1) := by
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ (by nlinarith)

private theorem solveCostAux_le :
    ∀ (k : ℕ) (S : XorSystem n), solveCostAux k S ≤ S.length * (S.length + 1) * (n + 1)
  | _, [] => by simp [solveCostAux]
  | 0, _ :: _ => by simp [solveCostAux]
  | k + 1, e :: S => by
    simp only [solveCostAux, List.length_cons]
    cases pivot e.vars with
    | none =>
      have h1 := solveCostAux_le k S
      have h2 := step_le S.length n
      have h3 : n + 1 ≤ (S.length + 2) * (n + 1) := Nat.le_mul_of_pos_left _ (by omega)
      dsimp only
      omega
    | some v =>
      have h1 := solveCostAux_le k (S.map (elimStep v e))
      rw [List.length_map] at h1
      have h2 := step_le S.length n
      dsimp only
      omega

/-- [PROVED] Polynomial operation count: `solveCost S ≤ (S.length + 1) ^ 2 * (n + 1)`.
(Operation count of this algorithm, not a Turing-machine time bound.) -/
theorem solveCost_le (S : XorSystem n) : solveCost S ≤ (S.length + 1) ^ 2 * (n + 1) := by
  refine (solveCostAux_le _ S).trans ?_
  rw [sq]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))

/-! ### Affine structure of the solution set -/

/-- The homogeneous system: same left-hand sides, every right-hand side `false`. -/
def XorSystem.homog (S : XorSystem n) : XorSystem n := S.map fun e => ⟨e.vars, false⟩

private theorem val_bxor (e : XorEq n) (α β : Fin n → Bool) :
    e.val (bxor α β) = e.val α + e.val β := by
  simp only [XorEq.val, bxor, bv_xor, Finset.sum_add_distrib]

private theorem homog_sat_iff {S : XorSystem n} {δ : Fin n → Bool} :
    S.homog.Sat δ ↔ ∀ e ∈ S, e.val δ = 0 := by
  unfold XorSystem.homog XorSystem.Sat
  rw [List.forall_mem_map]
  exact Iff.rfl

/-- [PROVED] A solution XOR a homogeneous solution is again a solution. -/
theorem homogeneous_sat_bxor {S : XorSystem n} {α δ : Fin n → Bool} (hα : S.Sat α)
    (hδ : S.homog.Sat δ) : S.Sat (bxor α δ) := by
  intro e he
  have h1 : e.val δ = 0 := homog_sat_iff.mp hδ e he
  have h2 : e.val α = bv e.rhs := hα e he
  show e.val (bxor α δ) = bv e.rhs
  rw [val_bxor, h1, h2, add_zero]

/-- [PROVED] Coset structure: if `α` is a solution, the solutions are exactly `α ⊕ δ` for
homogeneous solutions `δ`. -/
theorem sat_iff_exists_homogeneous {S : XorSystem n} {α : Fin n → Bool} (hα : S.Sat α)
    (β : Fin n → Bool) : S.Sat β ↔ ∃ δ, S.homog.Sat δ ∧ β = bxor α δ := by
  constructor
  · intro hβ
    refine ⟨bxor α β, homog_sat_iff.mpr fun e he => ?_, (bxor_bxor_cancel α β).symm⟩
    have h1 : e.val α = bv e.rhs := hα e he
    have h2 : e.val β = bv e.rhs := hβ e he
    rw [val_bxor, h1, h2, zmod2_add_self]
  · rintro ⟨δ, hδ, rfl⟩
    exact homogeneous_sat_bxor hα hδ

/-- The `GF(2)`-subspace of homogeneous solutions, as vectors in `(ZMod 2)^n`. -/
def homSpace (S : XorSystem n) : Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := {z | ∀ e ∈ S, ∑ i ∈ e.vars, z i = 0}
  add_mem' := by
    intro a b ha hb e he
    simp only [Pi.add_apply, Finset.sum_add_distrib, ha e he, hb e he, add_zero]
  zero_mem' := by
    intro e _
    simp
  smul_mem' := by
    intro c a ha e he
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ha e he, mul_zero]

/-- Boolean vector to `GF(2)` vector. -/
private def toZ (α : Fin n → Bool) : Fin n → ZMod 2 := fun i => bv (α i)

/-- `GF(2)` vector to Boolean vector. -/
private def fromZ (z : Fin n → ZMod 2) : Fin n → Bool := fun i => decide (z i = 1)

private theorem decide_bv (b : Bool) : decide (bv b = 1) = b := by
  cases b <;> decide

private theorem fromZ_toZ (α : Fin n → Bool) : fromZ (toZ α) = α := by
  funext i; exact decide_bv (α i)

private theorem toZ_fromZ (z : Fin n → ZMod 2) : toZ (fromZ z) = z := by
  funext i; exact bv_decide_eq_one (z i)

/-- Translation by a fixed solution `α₀` identifies solutions with homogeneous solutions. -/
private def solEquivHom {S : XorSystem n} {α₀ : Fin n → Bool} (h₀ : S.Sat α₀) :
    {β // S.Sat β} ≃ homSpace S where
  toFun β := ⟨toZ (bxor α₀ β.1), fun e he => by
    have h1 : e.val α₀ = bv e.rhs := h₀ e he
    have h2 : e.val β.1 = bv e.rhs := β.2 e he
    show e.val (bxor α₀ β.1) = 0
    rw [val_bxor, h1, h2, zmod2_add_self]⟩
  invFun z := ⟨bxor α₀ (fromZ z.1), fun e he => by
    have h1 : e.val α₀ = bv e.rhs := h₀ e he
    have h2 : e.val (fromZ z.1) = 0 := by
      have hz : ∑ i ∈ e.vars, z.1 i = 0 := z.2 e he
      simpa [XorEq.val, fromZ, bv_decide_eq_one] using hz
    show e.val (bxor α₀ (fromZ z.1)) = bv e.rhs
    rw [val_bxor, h1, h2, add_zero]⟩
  left_inv β := by
    apply Subtype.ext
    show bxor α₀ (fromZ (toZ (bxor α₀ β.1))) = β.1
    rw [fromZ_toZ, bxor_bxor_cancel]
  right_inv z := by
    apply Subtype.ext
    show toZ (bxor α₀ (bxor α₀ (fromZ z.1))) = z.1
    rw [bxor_bxor_cancel, toZ_fromZ]

/-- [PROVED] The number of solutions of an XOR system on `n` variables is `0` or a power
`2 ^ m` with `m ≤ n`. -/
theorem card_solutions (S : XorSystem n) :
    (Finset.univ.filter fun α => S.Sat α).card = 0 ∨
      ∃ m ≤ n, (Finset.univ.filter fun α => S.Sat α).card = 2 ^ m := by
  by_cases h : ∃ α, S.Sat α
  · obtain ⟨α₀, h₀⟩ := h
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    right
    refine ⟨Module.finrank (ZMod 2) (homSpace S), ?_, ?_⟩
    · calc Module.finrank (ZMod 2) (homSpace S)
          ≤ Module.finrank (ZMod 2) (Fin n → ZMod 2) := Submodule.finrank_le _
        _ = n := Module.finrank_fin_fun _
    · have h1 : (Finset.univ.filter fun α => S.Sat α).card = Nat.card {β // S.Sat β} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [h1, Nat.card_congr (solEquivHom h₀), Module.natCard_eq_pow_finrank (K := ZMod 2),
        Nat.card_eq_fintype_card, ZMod.card 2]
  · left
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro α _ hα
    exact h ⟨α, hα⟩

/-! ### The Hadamard 3-XOR family -/

/-- Indexing of the `2 ^ k` variables by bit vectors `x ∈ GF(2)^k` (base-2 digits). -/
def idx {k : ℕ} : (Fin k → ZMod 2) ≃ Fin (2 ^ k) := finFunctionFinEquiv

/-- Inner product mod 2: `⟨c, x⟩ = ∑ j, c j * x j` in `GF(2)`. -/
def dot {k : ℕ} (c x : Fin k → ZMod 2) : ZMod 2 := ∑ j, c j * x j

/-- Bitwise XOR of variable indices, transported through `idx`. -/
def ixor {k : ℕ} (a b : Fin (2 ^ k)) : Fin (2 ^ k) := idx (idx.symm a + idx.symm b)

/-- The 3-XOR equation `y_{a ⊕ b} ⊕ y_a ⊕ y_b = 0` (variables are combined by symmetric
difference, so repeated variables cancel as they do over `GF(2)`). -/
def hadamardEq (k : ℕ) (a b : Fin (2 ^ k)) : XorEq (2 ^ k) :=
  ⟨{ixor a b} ∆ {a} ∆ {b}, false⟩

/-- The Hadamard 3-XOR system on `2 ^ k` variables: `y_0 = 0` together with
`y_{x ⊕ x'} ⊕ y_x ⊕ y_{x'} = 0` for all `x, x'`. -/
def hadamardSystem (k : ℕ) : XorSystem (2 ^ k) :=
  ⟨{idx 0}, false⟩ ::
    (List.finRange (2 ^ k)).flatMap fun a => (List.finRange (2 ^ k)).map (hadamardEq k a)

/-- The Hadamard codeword of `c ∈ GF(2)^k`: `y_x = ⟨c, x⟩`. -/
def hadamardWord {k : ℕ} (c : Fin k → ZMod 2) : Fin (2 ^ k) → Bool :=
  fun i => decide (dot c (idx.symm i) = 1)

variable {k : ℕ}

private theorem bv_hadamardWord (c : Fin k → ZMod 2) (i : Fin (2 ^ k)) :
    bv (hadamardWord c i) = dot c (idx.symm i) :=
  bv_decide_eq_one _

private theorem dot_add (c x y : Fin k → ZMod 2) : dot c (x + y) = dot c x + dot c y := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem dot_add_left (c c' x : Fin k → ZMod 2) :
    dot (c + c') x = dot c x + dot c' x := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem dot_zero (c : Fin k → ZMod 2) : dot c 0 = 0 := by
  simp [dot]

private theorem dot_zero_left (x : Fin k → ZMod 2) : dot 0 x = 0 := by
  simp [dot]

private theorem dot_single (c : Fin k → ZMod 2) (j : Fin k) :
    dot c (fun j' => if j = j' then 1 else 0) = c j := by
  simp [dot]

private theorem dot_single_left (x : Fin k → ZMod 2) (j : Fin k) :
    dot (fun j' => if j = j' then 1 else 0) x = x j := by
  simp [dot]

private theorem idx_symm_ixor (a b : Fin (2 ^ k)) :
    idx.symm (ixor a b) = idx.symm a + idx.symm b := by
  simp [ixor]

private theorem val_hadamardEq (a b : Fin (2 ^ k)) (y : Fin (2 ^ k) → Bool) :
    (hadamardEq k a b).val y = bv (y (ixor a b)) + bv (y a) + bv (y b) := by
  simp only [XorEq.val, hadamardEq, sum_symmDiff_zmod2, Finset.sum_singleton]

private theorem zmod2_add4 (a b : ZMod 2) : a + b + a + b = 0 := by
  revert a b; decide

private theorem zmod2_add_eq_one_iff {z w : ZMod 2} : z + w = 1 ↔ z ≠ w := by
  revert z w; decide

private theorem zmod2_eq_one_of_ne_zero {z : ZMod 2} (h : z ≠ 0) : z = 1 := by
  revert z; decide

private theorem hadamardSystem_sat_iff (y : Fin (2 ^ k) → Bool) :
    (hadamardSystem k).Sat y ↔
      bv (y (idx 0)) = 0 ∧ ∀ a b, bv (y (ixor a b)) + bv (y a) + bv (y b) = 0 := by
  unfold hadamardSystem XorSystem.Sat
  simp only [List.forall_mem_cons, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and,
    forall_exists_index]
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨?_, fun a b => ?_⟩
    · have h0' : ∑ i ∈ ({idx 0} : Finset (Fin (2 ^ k))), bv (y i) = bv false := h0
      rw [Finset.sum_singleton] at h0'
      exact h0'
    have := h _ a b rfl
    rw [XorEq.Sat, val_hadamardEq] at this
    exact this
  · rintro ⟨h0, h⟩
    refine ⟨?_, ?_⟩
    · show ∑ i ∈ ({idx 0} : Finset (Fin (2 ^ k))), bv (y i) = bv false
      rw [Finset.sum_singleton]
      exact h0
    rintro e a b rfl
    rw [XorEq.Sat, val_hadamardEq]
    exact h a b

/-- [PROVED] The solutions of the Hadamard system are exactly the Hadamard codewords
`y_x = ⟨c, x⟩`, `c ∈ GF(2)^k`. -/
theorem hadamard_sat_iff (y : Fin (2 ^ k) → Bool) :
    (hadamardSystem k).Sat y ↔ ∃ c : Fin k → ZMod 2, y = hadamardWord c := by
  rw [hadamardSystem_sat_iff]
  constructor
  · rintro ⟨_, h⟩
    let f : (Fin k → ZMod 2) → ZMod 2 := fun x => bv (y (idx x))
    have hadd : ∀ x x', f (x + x') = f x + f x' := by
      intro x x'
      have := h (idx x) (idx x')
      simp only [ixor, Equiv.symm_apply_apply] at this
      exact zmod2_eq_of_add3 this
    let g : (Fin k → ZMod 2) →+ ZMod 2 := AddMonoidHom.mk' f hadd
    let L : (Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2 := g.toZModLinearMap 2
    refine ⟨fun j => f fun j' => if j = j' then 1 else 0, ?_⟩
    funext i
    apply bv_inj.mp
    rw [bv_hadamardWord]
    have h1 : bv (y i) = L (idx.symm i) := by
      show bv (y i) = bv (y (idx (idx.symm i)))
      rw [Equiv.apply_symm_apply]
    rw [h1, LinearMap.pi_apply_eq_sum_univ L (idx.symm i), dot]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_eq_mul, mul_comm]
    rfl
  · rintro ⟨c, rfl⟩
    refine ⟨?_, fun a b => ?_⟩
    · rw [bv_hadamardWord, Equiv.symm_apply_apply, dot_zero]
    · rw [bv_hadamardWord, bv_hadamardWord, bv_hadamardWord, idx_symm_ixor, dot_add,
        zmod2_add4]

private theorem hadamardWord_injective : Function.Injective (@hadamardWord k) := by
  intro c c' h
  funext j
  have := congrArg (fun y => bv (y (idx fun j' => if j = j' then 1 else 0))) h
  simpa only [bv_hadamardWord, Equiv.symm_apply_apply, dot_single] using this

/-- [PROVED] The Hadamard system has exactly `2 ^ k` solutions. -/
theorem hadamard_card_solutions :
    (Finset.univ.filter fun y => (hadamardSystem k).Sat y).card = 2 ^ k := by
  have h : (Finset.univ.filter fun y => (hadamardSystem k).Sat y) =
      Finset.univ.image hadamardWord := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      hadamard_sat_iff, eq_comm]
  rw [h, Finset.card_image_of_injective _ hadamardWord_injective, Finset.card_univ,
    Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- A nonzero linear functional on `GF(2)^k` takes the value `1` on exactly half the
vectors. -/
private theorem card_dot_eq_one {d : Fin k → ZMod 2} (hd : d ≠ 0) :
    (Finset.univ.filter fun x => dot d x = 1).card = 2 ^ (k - 1) := by
  obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := Function.ne_iff.mp hd
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by have := j.isLt; omega⟩
  let w : Fin (m + 1) → ZMod 2 := fun j' => if j = j' then 1 else 0
  have hw : dot d w = 1 := by rw [dot_single, zmod2_eq_one_of_ne_zero hj]
  have hww : ∀ x : Fin (m + 1) → ZMod 2, x + w + w = x := fun x => by
    funext i
    simp only [Pi.add_apply, add_assoc, zmod2_add_self, add_zero]
  have hcard : (Finset.univ.filter fun x => dot d x = 1).card =
      (Finset.univ.filter fun x => ¬ dot d x = 1).card := by
    apply Finset.card_nbij' (· + w) (· + w)
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      rw [dot_add, hx, hw]
      decide
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      rw [dot_add, hw]
      exact zmod2_ne_add_one hx
    · intro x _
      exact hww x
    · intro x _
      exact hww x
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (m + 1) → ZMod 2))) (fun x => dot d x = 1)
  rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_succ] at htot
  rw [Nat.add_sub_cancel]
  omega

/-- [PROVED] Any two distinct solutions of the Hadamard system differ in exactly
`2 ^ (k - 1)` of the `2 ^ k` coordinates (relative Hamming distance exactly `1/2`). -/
theorem hadamard_pairwise_far {y y' : Fin (2 ^ k) → Bool} (hy : (hadamardSystem k).Sat y)
    (hy' : (hadamardSystem k).Sat y') (hne : y ≠ y') :
    (Finset.univ.filter fun i => y i ≠ y' i).card = 2 ^ (k - 1) := by
  obtain ⟨c, rfl⟩ := (hadamard_sat_iff y).mp hy
  obtain ⟨c', rfl⟩ := (hadamard_sat_iff y').mp hy'
  have hd : c + c' ≠ 0 := by
    intro h
    apply hne
    congr 1
    funext j
    have := congrFun h j
    simp only [Pi.add_apply, Pi.zero_apply] at this
    exact (zmod2_eq_of_add3 (a := c j) (b := c' j) (c := 0) (by rw [this, add_zero])).trans
      (add_zero _)
  rw [← card_dot_eq_one hd]
  apply Finset.card_nbij' (fun i => idx.symm i) (fun x => idx x)
  · intro i hi
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
    rw [dot_add_left, zmod2_add_eq_one_iff]
    intro h
    apply hi
    apply bv_inj.mp
    rw [bv_hadamardWord, bv_hadamardWord, h]
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    rw [dot_add_left, zmod2_add_eq_one_iff] at hx
    intro h
    apply hx
    have := congrArg bv h
    rwa [bv_hadamardWord, bv_hadamardWord, Equiv.symm_apply_apply] at this
  · intro i _
    exact Equiv.apply_symm_apply _ _
  · intro x _
    exact Equiv.symm_apply_apply _ _

/-- [PROVED] No nontrivial coordinate is frozen: for every nonzero `x ∈ GF(2)^k` (which
forces `k ≥ 1`) there are solutions with `y_x = 0` and with `y_x = 1`. -/
theorem hadamard_not_frozen {x : Fin k → ZMod 2} (hx : x ≠ 0) :
    ∃ y₀ y₁ : Fin (2 ^ k) → Bool, (hadamardSystem k).Sat y₀ ∧ (hadamardSystem k).Sat y₁ ∧
      y₀ (idx x) = false ∧ y₁ (idx x) = true := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
  refine ⟨hadamardWord 0, hadamardWord fun j' => if j = j' then 1 else 0,
    (hadamard_sat_iff _).mpr ⟨_, rfl⟩, (hadamard_sat_iff _).mpr ⟨_, rfl⟩, ?_, ?_⟩
  · simp only [hadamardWord, Equiv.symm_apply_apply, dot_zero_left]
    decide
  · simp only [hadamardWord, Equiv.symm_apply_apply, dot_single_left,
      zmod2_eq_one_of_ne_zero hj]
    decide

/-- [PROVED] The polynomial-step solver `solve` finds a solution of every Hadamard system. -/
theorem hadamard_solve_isSome (k : ℕ) : (solve (hadamardSystem k)).isSome :=
  solve_complete ⟨_, (hadamard_sat_iff _).mpr ⟨0, rfl⟩⟩

/-! ### Concrete `decide`-checked instances -/

/-- [PROVED] `solve` succeeds on `hadamardSystem 2` (17 equations on 4 variables). -/
theorem hadamardSystem_two_solve : (solve (hadamardSystem 2)).isSome = true := by
  decide

/-- The unsatisfiable 3-cycle `x₀ ⊕ x₁ = 0`, `x₁ ⊕ x₂ = 0`, `x₀ ⊕ x₂ = 1`. -/
def triSystem : XorSystem 3 := [⟨{0, 1}, false⟩, ⟨{1, 2}, false⟩, ⟨{0, 2}, true⟩]

/-- [PROVED] `solve` returns `none` on `triSystem`. -/
theorem triSystem_solve : solve triSystem = none := by
  decide

/-- [PROVED] Hence `triSystem` is unsatisfiable. -/
theorem triSystem_unsat (α : Fin 3 → Bool) : ¬ triSystem.Sat α :=
  (solve_eq_none_iff triSystem).mp triSystem_solve α

end ComplexityTheory.XorSatClustering
