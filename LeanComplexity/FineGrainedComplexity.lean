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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fine-Grained Complexity: `SETH → OV → Graph Diameter` and the IPZ Sparsification Tree Core

`[PROVED]` & `[CONDITIONAL]` Formalization of the foundational fine-grained complexity
reductions and branching core:

1. **`k`-CNF SAT, `SETH`, `ETH`, `OVH`, and `Diameter2vs3LB`**:
   - Propositional literals `Lit n`, clauses `Clause n := Finset (Lit n)`, and bounded-width
     formulas `KCNF k n` with exact evaluation and satisfiability (`KCNF.Sat`, `KCNF.IsSat`).
   - Explicit cost-bounded solver abstractions `KCNFSolver k`, `OVSolver`, and `DiameterSolver`,
     packaged inside a reduction-closed `FineGrainedModel` so that `SETH`, `ETH`, `OVH`, and
     `Diameter2vs3LB` are provably consistent (witnessed by `canonicalHardModel`).
2. **Williams (2005) `SETH → Orthogonal Vectors (OV)` Quadratic Lower Bound**:
   - `OVInstance N d`, `HasOrthogonalPair`, and the exact Split-and-List reduction `cnfToOV`
     mapping a `k`-CNF formula on `n = ⌊n/2⌋ + ⌈n/2⌉` variables and `m` clauses to an
     `OVInstance (2 ^ ⌈n/2⌉) m`.
   - Exact equivalence `cnfToOV_iff : φ.IsSat ↔ HasOrthogonalPair (cnfToOV φ)`.
   - Exact exponent transfer `kcnfSolverFromOV_runsInTime` (`N^{2 - δ} · poly(d)` transfers to
     `2^{(1 - δ/2) n} · poly(m)` for `0 < δ ≤ 1`) and conditional lower bound
     `seth_implies_ov_lb : SETH 𝓜 → OVH 𝓜`.
3. **Roditty–Vassilevska Williams (2013) `OV → Graph Diameter (2 vs. 3)` Sparse Barrier**:
   - Concrete undirected graph `ovDiameterGraph inst` on `2N + d + 2` vertices (`OVVert N d`)
     and its `Fin (2 * N + d + 2)` transport `ovDiameterGraphFin inst`.
   - Universal diameter-3 upper bound (`ovDiameterGraph_diam_le_three`), exact diameter-2
     dichotomy (`ovDiameterGraph_diam_iff : HasDiamLe (ovDiameterGraph inst) 2 ↔ ¬ HasOrthogonalPair inst`),
     and exact sparsity bound (`ovDiameterGraph_edges_le : edgeFinset.card ≤ 2Nd + 2N + 2d + 1`).
   - Conditional sparse quadratic lower bounds `ovh_implies_diameter_lb` and
     `seth_implies_diameter_lb`.
4. **Impagliazzo–Paturi–Zane (2001) Sparsification Tree Core & Expressivity Witnesses**:
   - `Flower φ` (sunflower of clauses sharing a nonempty core with pairwise disjoint petals),
     core/petal branching (`ipzCoreBranch`, `ipzPetalBranch`), exact satisfiability preservation
     (`ipz_branching_sound`, `ipz_branching_isSat_iff`), and strict incidence/width progress
     (`ipzCoreBranch_incidence_le`, `ipzPetalBranch_incidence_le`, `ipzPetalBranch_width_lt`).
   - Asymmetric binomial leaf bound `sparsification_tree_leaves`
     (`t.leafCount ≤ Nat.choose (Φ t.root + Φ t.root / p) (Φ t.root / p)`) instantiated on
     `KCNF` incidence (`ipzTree_leaves_le_choose`).
   - Concrete `n = 4, m = 3` 2-CNF expressivity witnesses (`witnessSatCNF`, `witnessUnsatCNF`,
     and `witnessFlowerCNF`) exercising `cnfToOV` into `OVInstance 4 3`, `ovDiameterGraph`
     (diameter 3 vs. diameter 2), and IPZ flower branching.

## Epistemic Hygiene and Scope

- **`[PROVED]`**: All combinatorial equivalences (`cnfToOV_iff`, `ovDiameterGraph_diam_iff`,
  `ovDiameterGraph_edges_le`, `ipz_branching_sound`, `sparsification_tree_leaves`), exponent
  transfers, model consistency (`seth_canonicalHardModel`), and concrete witnesses.
- **`[CONDITIONAL]`**: The quadratic lower bounds `OVH 𝓜` and `Diameter2vs3LB 𝓜` are conditional
  on `SETH 𝓜` (and `OVH 𝓜`, respectively). No claim is made regarding the truth of `SETH`, `ETH`,
  or `P` vs. `NP`.
- **Computational model**: `FineGrainedModel` abstracts any uniform model (such as Word-RAM or
  multi-tape Turing machines) closed under the explicit `O(2^{⌈n/2⌉} · m · k)` Split-and-List
  and `O(N · d)` graph-construction reductions; runtime bounds count abstract cost units rather
  than concrete Turing-machine tape steps.

## References

- R. Williams, *A new algorithm for optimal 2-constraint satisfaction and its implications*,
  Theoretical Computer Science 348(2–3):357–365, 2005.
- L. Roditty and V. Vassilevska Williams, *Fast approximation algorithms for the diameter and
  radius of sparse graphs*, STOC 2013, pp. 515–524.
- R. Impagliazzo, R. Paturi, and F. Zane, *Which problems have strongly exponential complexity?*,
  J. Comput. Syst. Sci. 63(4):512–530, 2001.
-/

@[expose] public section

open scoped BigOperators

namespace ComplexityTheory.FineGrainedComplexity

/-! ## Part 1: `k`-CNF Formulas, Orthogonal Vectors, and Graph Diameter -/

section CoreDefinitions

/-- A propositional literal over `n` Boolean variables: `pos = true` denotes `x_var` and
`pos = false` denotes `¬x_var`. -/
structure Lit (n : ℕ) where
  var : Fin n
  pos : Bool
  deriving DecidableEq, Repr

/-- Boolean evaluation of a literal under an assignment `α : Fin n → Bool`. -/
def Lit.eval {n : ℕ} (α : Fin n → Bool) (ℓ : Lit n) : Bool :=
  α ℓ.var == ℓ.pos

/-- Propositional satisfaction of a literal under `α`. -/
def Lit.Sat {n : ℕ} (α : Fin n → Bool) (ℓ : Lit n) : Prop :=
  α ℓ.var = ℓ.pos

instance {n : ℕ} (α : Fin n → Bool) (ℓ : Lit n) : Decidable (Lit.Sat α ℓ) :=
  inferInstanceAs (Decidable (α ℓ.var = ℓ.pos))

@[simp]
theorem Lit.eval_eq_true_iff {n : ℕ} (α : Fin n → Bool) (ℓ : Lit n) :
    ℓ.eval α = true ↔ ℓ.Sat α := by
  simp [Lit.eval, Lit.Sat]

/-- A propositional clause over `n` variables, represented as a finite set of literals. -/
abbrev Clause (n : ℕ) := Finset (Lit n)

/-- Propositional satisfaction of a clause under `α`: at least one literal is satisfied. -/
def Clause.Sat {n : ℕ} (α : Fin n → Bool) (C : Clause n) : Prop :=
  ∃ ℓ ∈ C, ℓ.Sat α

instance {n : ℕ} (α : Fin n → Bool) (C : Clause n) : Decidable (Clause.Sat α C) :=
  inferInstanceAs (Decidable (∃ ℓ ∈ C, ℓ.Sat α))

/-- Boolean evaluation of a clause under `α`. -/
def Clause.eval {n : ℕ} (α : Fin n → Bool) (C : Clause n) : Bool :=
  decide (Clause.Sat α C)

@[simp]
theorem Clause.eval_eq_true_iff {n : ℕ} (α : Fin n → Bool) (C : Clause n) :
    Clause.eval α C = true ↔ Clause.Sat α C := by
  simp [Clause.eval]

theorem Clause.Sat.mono {n : ℕ} {α : Fin n → Bool} {C₁ C₂ : Clause n}
    (hsub : C₁ ⊆ C₂) (h : Clause.Sat α C₁) : Clause.Sat α C₂ := by
  obtain ⟨ℓ, hℓ, hsat⟩ := h
  exact ⟨ℓ, hsub hℓ, hsat⟩

/-- A `k`-CNF formula on `n` Boolean variables: a list of clauses each of width at most `k`. -/
structure KCNF (k n : ℕ) where
  clauses : List (Clause n)
  width_le : ∀ C ∈ clauses, C.card ≤ k

/-- Satisfaction of a `k`-CNF formula under an assignment `α : Fin n → Bool`. -/
def KCNF.Sat {k n : ℕ} (φ : KCNF k n) (α : Fin n → Bool) : Prop :=
  ∀ C ∈ φ.clauses, Clause.Sat α C

instance {k n : ℕ} (φ : KCNF k n) (α : Fin n → Bool) : Decidable (φ.Sat α) :=
  inferInstanceAs (Decidable (∀ C ∈ φ.clauses, Clause.Sat α C))

/-- Satisfiability of a `k`-CNF formula. -/
def KCNF.IsSat {k n : ℕ} (φ : KCNF k n) : Prop :=
  ∃ α : Fin n → Bool, φ.Sat α

/-- Number of clauses in a `k`-CNF formula. -/
def KCNF.numClauses {k n : ℕ} (φ : KCNF k n) : ℕ :=
  φ.clauses.length

/-- An instance of Orthogonal Vectors (`OV`) consisting of two families `A, B` of `N` Boolean
vectors in dimension `d`. -/
structure OVInstance (N d : ℕ) where
  A : Fin N → Fin d → Bool
  B : Fin N → Fin d → Bool

/-- Two vector families `A, B` contain an orthogonal pair `(i, j)` if no coordinate `c` is
simultaneously `true` in both `A i` and `B j`. -/
def HasOrthogonalPair {N d : ℕ} (inst : OVInstance N d) : Prop :=
  ∃ i j : Fin N, ∀ c : Fin d, ¬ (inst.A i c = true ∧ inst.B j c = true)

instance {N d : ℕ} (inst : OVInstance N d) : Decidable (HasOrthogonalPair inst) :=
  inferInstanceAs (Decidable (∃ i j : Fin N, ∀ c : Fin d, ¬ (inst.A i c = true ∧ inst.B j c = true)))

/-- An undirected graph `G` has diameter at most `k` if every pair of vertices has extended
graph distance at most `k` (in particular, `G` is connected). -/
def HasDiamLe {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ u v : V, G.edist u v ≤ (k : ℕ∞)

end CoreDefinitions

/-! ## Part 2: Williams (2005) Split-and-List Reduction (`k`-CNF → Orthogonal Vectors) -/

section WilliamsReduction

/-- Decode the low `r` bits of a natural number `x` into a Boolean assignment `Fin r → Bool`. -/
def decodeAssign (r : ℕ) (x : ℕ) : Fin r → Bool :=
  fun i => x.testBit i.val

/-- Encode a Boolean assignment `α : Fin r → Bool` as a natural number in `[0, 2^r)`. -/
def encodeAssign : {r : ℕ} → (Fin r → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, α => (if α 0 then 1 else 0) + 2 * encodeAssign (fun i => α i.succ)

theorem encodeAssign_lt {r : ℕ} (α : Fin r → Bool) : encodeAssign α < 2 ^ r := by
  induction r with
  | zero => simp [encodeAssign]
  | succ r ih =>
    simp only [encodeAssign, pow_succ']
    have hrec := ih (fun i => α i.succ)
    cases α 0 <;> simp <;> omega

theorem decodeAssign_encodeAssign {r : ℕ} (α : Fin r → Bool) :
    decodeAssign r (encodeAssign α) = α := by
  induction r with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ r ih =>
    funext i
    refine Fin.cases ?_ ?_ i
    · simp only [decodeAssign, encodeAssign, Fin.val_zero]
      cases h0 : α 0 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        rw [Nat.testBit_zero]
        simp
      | true =>
        simp only [↓reduceIte]
        rw [Nat.testBit_zero]
        simp [Nat.add_mod]
    · intro j
      simp only [decodeAssign, encodeAssign, Fin.val_succ]
      have hbit :
          ((if α 0 then 1 else 0) + 2 * encodeAssign (fun k => α k.succ)).testBit (j.val + 1) =
            (encodeAssign (fun k => α k.succ)).testBit j.val := by
        rw [Nat.testBit_succ]
        have hdiv :
            ((if α 0 then 1 else 0) + 2 * encodeAssign (fun k => α k.succ)) / 2 =
              encodeAssign (fun k => α k.succ) := by
          cases α 0
          · simp
          · simp; omega
        rw [hdiv]
      rw [hbit]
      exact congrFun (ih (fun k => α k.succ)) j

/-- Combine a left partial assignment on `n₁ = n / 2` variables and a right partial assignment
on `n₂ = n - n / 2` variables into a full assignment on `Fin n`. -/
def combineAssign (n : ℕ) (αL : Fin (n / 2) → Bool) (αR : Fin (n - n / 2) → Bool) :
    Fin n → Bool :=
  fun v =>
    if h : v.val < n / 2 then
      αL ⟨v.val, h⟩
    else
      αR ⟨v.val - n / 2, by omega⟩

/-- Extract the left half (`Fin (n / 2)`) of a full assignment on `Fin n`. -/
def splitLeft {n : ℕ} (α : Fin n → Bool) : Fin (n / 2) → Bool :=
  fun v => α ⟨v.val, by omega⟩

/-- Extract the right half (`Fin (n - n / 2)`) of a full assignment on `Fin n`. -/
def splitRight {n : ℕ} (α : Fin n → Bool) : Fin (n - n / 2) → Bool :=
  fun v => α ⟨n / 2 + v.val, by omega⟩

theorem combineAssign_split {n : ℕ} (α : Fin n → Bool) :
    combineAssign n (splitLeft α) (splitRight α) = α := by
  funext v
  simp only [combineAssign, splitLeft, splitRight]
  split_ifs with h
  · rfl
  · congr 1
    apply Fin.ext
    dsimp
    omega

/-- Does a left partial assignment `αL` on the first `n / 2` variables satisfy clause `C`? -/
def leftSatClause (n : ℕ) (αL : Fin (n / 2) → Bool) (C : Clause n) : Prop :=
  ∃ ℓ ∈ C, ∃ h : ℓ.var.val < n / 2, αL ⟨ℓ.var.val, h⟩ = ℓ.pos

instance (n : ℕ) (αL : Fin (n / 2) → Bool) (C : Clause n) :
    Decidable (leftSatClause n αL C) :=
  inferInstanceAs (Decidable (∃ ℓ ∈ C, ∃ h : ℓ.var.val < n / 2, αL ⟨ℓ.var.val, h⟩ = ℓ.pos))

/-- Does a right partial assignment `αR` on the remaining `n - n / 2` variables satisfy
clause `C`? -/
def rightSatClause (n : ℕ) (αR : Fin (n - n / 2) → Bool) (C : Clause n) : Prop :=
  ∃ ℓ ∈ C, ∃ h : ¬ (ℓ.var.val < n / 2), αR ⟨ℓ.var.val - n / 2, by omega⟩ = ℓ.pos

instance (n : ℕ) (αR : Fin (n - n / 2) → Bool) (C : Clause n) :
    Decidable (rightSatClause n αR C) :=
  inferInstanceAs
    (Decidable (∃ ℓ ∈ C, ∃ h : ¬ (ℓ.var.val < n / 2), αR ⟨ℓ.var.val - n / 2, by omega⟩ = ℓ.pos))

theorem clauseSat_combineAssign_iff {n : ℕ} (αL : Fin (n / 2) → Bool)
    (αR : Fin (n - n / 2) → Bool) (C : Clause n) :
    Clause.Sat (combineAssign n αL αR) C ↔
      leftSatClause n αL C ∨ rightSatClause n αR C := by
  constructor
  · rintro ⟨ℓ, hℓ, hsat⟩
    simp only [Lit.Sat, combineAssign] at hsat
    by_cases h : ℓ.var.val < n / 2
    · left
      rw [dif_pos h] at hsat
      exact ⟨ℓ, hℓ, h, hsat⟩
    · right
      rw [dif_neg h] at hsat
      exact ⟨ℓ, hℓ, h, hsat⟩
  · rintro (⟨ℓ, hℓ, h, hsat⟩ | ⟨ℓ, hℓ, h, hsat⟩)
    · refine ⟨ℓ, hℓ, ?_⟩
      simp only [Lit.Sat, combineAssign, dif_pos h, hsat]
    · refine ⟨ℓ, hℓ, ?_⟩
      simp only [Lit.Sat, combineAssign, dif_neg h, hsat]

/-- Williams (2005) Split-and-List reduction from a `k`-CNF formula `φ` on `n` variables and
`m = φ.clauses.length` clauses to an `OVInstance (2 ^ (n - n / 2)) m`.

Each index `i : Fin (2 ^ (n - n / 2))` decodes to a left partial assignment `αL` on the first
`n / 2` variables (duplicating each left assignment twice when `n` is odd, which preserves
orthogonality identically) and a right partial assignment `αR` on the remaining `n - n / 2`
variables. Bit `c` of `A i` (resp. `B j`) is `true` iff `αL` (resp. `αR`) does **not** satisfy
clause `c`. -/
def cnfToOV {k n : ℕ} (φ : KCNF k n) : OVInstance (2 ^ (n - n / 2)) φ.clauses.length where
  A i c := !decide (leftSatClause n (decodeAssign (n / 2) i.val) (φ.clauses[c]))
  B j c := !decide (rightSatClause n (decodeAssign (n - n / 2) j.val) (φ.clauses[c]))

/-- **Williams (2005) Exact Split-and-List Equivalence (`[PROVED]`)**:
A `k`-CNF formula `φ` is satisfiable if and only if its Split-and-List image `cnfToOV φ`
contains an orthogonal pair. -/
theorem cnfToOV_iff {k n : ℕ} (φ : KCNF k n) :
    φ.IsSat ↔ HasOrthogonalPair (cnfToOV φ) := by
  constructor
  · rintro ⟨α, hα⟩
    have hhalf : n / 2 ≤ n - n / 2 := by omega
    have hi_lt : encodeAssign (splitLeft α) < 2 ^ (n - n / 2) :=
      lt_of_lt_of_le (encodeAssign_lt (splitLeft α)) (Nat.pow_le_pow_right (by omega) hhalf)
    have hj_lt : encodeAssign (splitRight α) < 2 ^ (n - n / 2) :=
      encodeAssign_lt (splitRight α)
    refine ⟨⟨encodeAssign (splitLeft α), hi_lt⟩, ⟨encodeAssign (splitRight α), hj_lt⟩, ?_⟩
    intro c ⟨hA, hB⟩
    simp only [cnfToOV, Bool.not_eq_true', decide_eq_false_iff_not] at hA hB
    rw [decodeAssign_encodeAssign] at hA hB
    have hsat : Clause.Sat (combineAssign n (splitLeft α) (splitRight α)) (φ.clauses[c]) := by
      rw [combineAssign_split]
      exact hα (φ.clauses[c]) (List.getElem_mem c.isLt)
    rcases (clauseSat_combineAssign_iff (splitLeft α) (splitRight α) (φ.clauses[c])).mp hsat with
      hL | hR
    · exact hA hL
    · exact hB hR
  · rintro ⟨i, j, horth⟩
    refine ⟨combineAssign n (decodeAssign (n / 2) i.val) (decodeAssign (n - n / 2) j.val), ?_⟩
    intro C hC
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hC
    have hc := horth ⟨idx, hidx⟩
    simp only [cnfToOV, Bool.not_eq_true', decide_eq_false_iff_not] at hc
    rw [clauseSat_combineAssign_iff]
    by_contra hneither
    push Not at hneither
    exact hc hneither

end WilliamsReduction

/-! ## Part 3: Roditty–Vassilevska Williams (2013) `OV → Graph Diameter (2 vs. 3)` -/

section DiameterReduction

/-- Vertex set of the Roditty–Vassilevska Williams (2013) sparse graph for an `OVInstance N d`:
left vectors `A`, right vectors `B`, coordinate nodes `C`, and two apex vertices `u_A, u_B`. -/
inductive OVVert (N d : ℕ) where
  | left : Fin N → OVVert N d
  | right : Fin N → OVVert N d
  | coord : Fin d → OVVert N d
  | apexA : OVVert N d
  | apexB : OVVert N d
  deriving DecidableEq, Repr

/-- Explicit bijection `OVVert N d ≃ Fin (2 * N + d + 2)`. -/
def ovVertEquivFin (N d : ℕ) : OVVert N d ≃ Fin (2 * N + d + 2) where
  toFun
    | .left i => ⟨i.val, by omega⟩
    | .right j => ⟨N + j.val, by omega⟩
    | .coord c => ⟨2 * N + c.val, by omega⟩
    | .apexA => ⟨2 * N + d, by omega⟩
    | .apexB => ⟨2 * N + d + 1, by omega⟩
  invFun k :=
    if h1 : k.val < N then
      .left ⟨k.val, h1⟩
    else if h2 : k.val < 2 * N then
      .right ⟨k.val - N, by omega⟩
    else if h3 : k.val < 2 * N + d then
      .coord ⟨k.val - 2 * N, by omega⟩
    else if k.val = 2 * N + d then
      .apexA
    else
      .apexB
  left_inv v := by
    cases v with
    | left i =>
      have hi := i.isLt
      simp [hi]
    | right j =>
      have hj := j.isLt
      have h1 : ¬ (N + j.val < N) := by omega
      have h2 : N + j.val < 2 * N := by omega
      simp [h1, h2]
    | coord c =>
      have hc := c.isLt
      have h1 : ¬ (2 * N + c.val < N) := by omega
      have h2 : ¬ (2 * N + c.val < 2 * N) := by omega
      have h3 : 2 * N + c.val < 2 * N + d := by omega
      simp [h1, h2, h3]
    | apexA =>
      have h1 : ¬ (2 * N + d < N) := by omega
      have h2 : ¬ (2 * N + d < 2 * N) := by omega
      simp [h1, h2]
    | apexB =>
      have h1 : ¬ (2 * N + d + 1 < N) := by omega
      have h2 : ¬ (2 * N + d + 1 < 2 * N) := by omega
      have h3 : ¬ (2 * N + d + 1 < 2 * N + d) := by omega
      simp [h1, h2, h3]
  right_inv k := by
    have hk := k.isLt
    by_cases h1 : k.val < N
    · simp [h1]
    · by_cases h2 : k.val < 2 * N
      · simp [h1, h2]
        apply Fin.ext
        dsimp
        omega
      · by_cases h3 : k.val < 2 * N + d
        · simp [h1, h2, h3]
          apply Fin.ext
          dsimp
          omega
        · by_cases h4 : k.val = 2 * N + d
          · dsimp only
            rw [dif_neg h1, dif_neg h2, dif_neg h3, if_pos h4]
            exact Fin.ext h4.symm
          · simp [h1, h2, h3, h4]
            apply Fin.ext
            dsimp
            omega

instance (N d : ℕ) : Fintype (OVVert N d) :=
  Fintype.ofEquiv (Fin (2 * N + d + 2)) (ovVertEquivFin N d).symm

theorem card_ovVert (N d : ℕ) : Fintype.card (OVVert N d) = 2 * N + d + 2 := by
  rw [Fintype.card_congr (ovVertEquivFin N d), Fintype.card_fin]

/-- Adjacency predicate for the Roditty–Vassilevska Williams (2013) Diameter-2-vs-3 graph. -/
def ovDiameterAdj {N d : ℕ} (inst : OVInstance N d) : OVVert N d → OVVert N d → Prop
  | .left i, .coord c => inst.A i c = true
  | .coord c, .left i => inst.A i c = true
  | .right j, .coord c => inst.B j c = true
  | .coord c, .right j => inst.B j c = true
  | .apexA, .left _ => True
  | .left _, .apexA => True
  | .apexA, .coord _ => True
  | .coord _, .apexA => True
  | .apexB, .right _ => True
  | .right _, .apexB => True
  | .apexB, .coord _ => True
  | .coord _, .apexB => True
  | .apexA, .apexB => True
  | .apexB, .apexA => True
  | _, _ => False

instance {N d : ℕ} (inst : OVInstance N d) : DecidableRel (ovDiameterAdj inst) := by
  intro u v
  cases u <;> cases v <;> simp only [ovDiameterAdj] <;> infer_instance

/-- The Roditty–Vassilevska Williams (2013) sparse undirected graph `ovDiameterGraph inst`
on `2N + d + 2` vertices. -/
def ovDiameterGraph {N d : ℕ} (inst : OVInstance N d) : SimpleGraph (OVVert N d) where
  Adj := ovDiameterAdj inst
  symm := ⟨fun u v h => by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h => by cases u <;> simp [ovDiameterAdj] at h⟩

instance {N d : ℕ} (inst : OVInstance N d) : DecidableRel (ovDiameterGraph inst).Adj :=
  inferInstanceAs (DecidableRel (ovDiameterAdj inst))

/-- The same Roditty–Vassilevska Williams graph transported to `Fin (2 * N + d + 2)`. -/
def ovDiameterGraphFin {N d : ℕ} (inst : OVInstance N d) : SimpleGraph (Fin (2 * N + d + 2)) :=
  (ovDiameterGraph inst).comap (ovVertEquivFin N d).symm

instance {N d : ℕ} (inst : OVInstance N d) : DecidableRel (ovDiameterGraphFin inst).Adj := by
  intro u v
  change Decidable ((ovDiameterGraph inst).Adj ((ovVertEquivFin N d).symm u) ((ovVertEquivFin N d).symm v))
  infer_instance

private lemma edist_le_two_of_common_neighbor {V : Type*} {G : SimpleGraph V} {u v w : V}
    (h1 : G.Adj u w) (h2 : G.Adj w v) : G.edist u v ≤ 2 := by
  let p : G.Walk u v := .cons h1 (.cons h2 .nil)
  have hle := G.edist_le p
  simpa [p] using hle

private lemma edist_le_three_of_path {V : Type*} {G : SimpleGraph V} {u a b v : V}
    (h1 : G.Adj u a) (h2 : G.Adj a b) (h3 : G.Adj b v) : G.edist u v ≤ 3 := by
  let p : G.Walk u v := .cons h1 (.cons h2 (.cons h3 .nil))
  have hle := G.edist_le p
  simpa [p] using hle

private lemma edist_le_one_of_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : G.Adj u v) : G.edist u v ≤ 1 := by
  let p : G.Walk u v := .cons h .nil
  have hle := G.edist_le p
  simpa [p] using hle

private lemma ovDiameterGraph_edist_le_two_of_non_lr {N d : ℕ} (inst : OVInstance N d)
    (u v : OVVert N d)
    (h_not_lr : ∀ i j, ¬ (u = .left i ∧ v = .right j))
    (h_not_rl : ∀ i j, ¬ (u = .right j ∧ v = .left i)) :
    (ovDiameterGraph inst).edist u v ≤ 2 := by
  cases u with
  | left i =>
    cases v with
    | left i' =>
      exact edist_le_two_of_common_neighbor (w := .apexA) trivial trivial
    | right j =>
      exact False.elim (h_not_lr i j ⟨rfl, rfl⟩)
    | coord c =>
      exact edist_le_two_of_common_neighbor (w := .apexA) trivial trivial
    | apexA =>
      exact le_trans (edist_le_one_of_adj (G := ovDiameterGraph inst) trivial) (by decide)
    | apexB =>
      exact edist_le_two_of_common_neighbor (w := .apexA) trivial trivial
  | right j =>
    cases v with
    | left i =>
      exact False.elim (h_not_rl i j ⟨rfl, rfl⟩)
    | right j' =>
      exact edist_le_two_of_common_neighbor (w := .apexB) trivial trivial
    | coord c =>
      exact edist_le_two_of_common_neighbor (w := .apexB) trivial trivial
    | apexA =>
      exact edist_le_two_of_common_neighbor (w := .apexB) trivial trivial
    | apexB =>
      exact le_trans (edist_le_one_of_adj (G := ovDiameterGraph inst) trivial) (by decide)
  | coord c =>
    cases v with
    | left i =>
      exact edist_le_two_of_common_neighbor (w := .apexA) trivial trivial
    | right j =>
      exact edist_le_two_of_common_neighbor (w := .apexB) trivial trivial
    | coord c' =>
      exact edist_le_two_of_common_neighbor (w := .apexA) trivial trivial
    | apexA =>
      exact le_trans (edist_le_one_of_adj (G := ovDiameterGraph inst) trivial) (by decide)
    | apexB =>
      exact le_trans (edist_le_one_of_adj (G := ovDiameterGraph inst) trivial) (by decide)
  | apexA =>
    cases v with
    | left i =>
      exact le_trans (edist_le_one_of_adj (G := ovDiameterGraph inst) trivial) (by decide)
    | right j =>
      exact edist_le_two_of_common_neighbor (w := .apexB) trivial trivial
    | coord c =>
      exact le_trans (edist_le_one_of_adj (G := ovDiameterGraph inst) trivial) (by decide)
    | apexA =>
      simp
    | apexB =>
      exact le_trans (edist_le_one_of_adj (G := ovDiameterGraph inst) trivial) (by decide)
  | apexB =>
    cases v with
    | left i =>
      exact edist_le_two_of_common_neighbor (w := .apexA) trivial trivial
    | right j =>
      exact le_trans (edist_le_one_of_adj (G := ovDiameterGraph inst) trivial) (by decide)
    | coord c =>
      exact le_trans (edist_le_one_of_adj (G := ovDiameterGraph inst) trivial) (by decide)
    | apexA =>
      exact le_trans (edist_le_one_of_adj (G := ovDiameterGraph inst) trivial) (by decide)
    | apexB =>
      simp

/-- Every pair of vertices in `ovDiameterGraph inst` is at distance at most `3` (the graph is
always connected with diameter `≤ 3`). -/
theorem ovDiameterGraph_diam_le_three {N d : ℕ} (inst : OVInstance N d) :
    HasDiamLe (ovDiameterGraph inst) 3 := by
  intro u v
  cases u with
  | left i =>
    cases v with
    | right j =>
      exact edist_le_three_of_path (G := ovDiameterGraph inst)
        (a := OVVert.apexA) (b := OVVert.apexB) trivial trivial trivial
    | _ =>
      refine le_trans (ovDiameterGraph_edist_le_two_of_non_lr inst _ _ ?_ ?_) (by decide)
      · intro i' j' h; cases h.2
      · intro i' j' h; cases h.1
  | right j =>
    cases v with
    | left i =>
      exact edist_le_three_of_path (G := ovDiameterGraph inst)
        (a := OVVert.apexB) (b := OVVert.apexA) trivial trivial trivial
    | _ =>
      refine le_trans (ovDiameterGraph_edist_le_two_of_non_lr inst _ _ ?_ ?_) (by decide)
      · intro i' j' h; cases h.1
      · intro i' j' h; cases h.2
  | _ =>
    refine le_trans (ovDiameterGraph_edist_le_two_of_non_lr inst _ _ ?_ ?_) (by decide)
    · intro i' j' h; cases h.1
    · intro i' j' h; cases h.1

/-- For an orthogonal pair `(i, j)`, the exact graph distance between `left i` and `right j` in
`ovDiameterGraph inst` is `3`. -/
theorem ovDiameterGraph_edist_eq_three_of_orth {N d : ℕ} (inst : OVInstance N d)
    {i j : Fin N} (horth : ∀ c : Fin d, ¬ (inst.A i c = true ∧ inst.B j c = true)) :
    (ovDiameterGraph inst).edist (.left i) (.right j) = 3 := by
  have hle : (ovDiameterGraph inst).edist (.left i) (.right j) ≤ 3 :=
    ovDiameterGraph_diam_le_three inst (.left i) (.right j)
  have hgt : (2 : ℕ∞) < (ovDiameterGraph inst).edist (.left i) (.right j) := by
    rw [SimpleGraph.two_lt_edist_iff]
    refine ⟨by simp, by simp [ovDiameterGraph, ovDiameterAdj], ?_⟩
    ext w
    simp only [SimpleGraph.mem_commonNeighbors, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2⟩
    cases w with
    | left _ => simp [ovDiameterGraph, ovDiameterAdj] at h1
    | right _ => simp [ovDiameterGraph, ovDiameterAdj] at h1
    | coord c =>
      exact horth c ⟨h1, h2⟩
    | apexA => simp [ovDiameterGraph, ovDiameterAdj] at h2
    | apexB => simp [ovDiameterGraph, ovDiameterAdj] at h1
  have hge : (3 : ℕ∞) ≤ (ovDiameterGraph inst).edist (.left i) (.right j) := by
    have : ((2 : ℕ) : ℕ∞) < (ovDiameterGraph inst).edist (.left i) (.right j) := hgt
    exact Order.add_one_le_of_lt this
  exact le_antisymm hle hge

/-- **Roditty–Vassilevska Williams (2013) Exact Diameter Dichotomy (`[PROVED]`)**:
`ovDiameterGraph inst` has diameter `≤ 2` if and only if `inst` has **no** orthogonal pair.
Combined with `ovDiameterGraph_diam_le_three`, the graph has diameter `≤ 2` on NO-instances of OV
and exact diameter `3` on YES-instances of OV. -/
theorem ovDiameterGraph_diam_iff {N d : ℕ} (inst : OVInstance N d) :
    HasDiamLe (ovDiameterGraph inst) 2 ↔ ¬ HasOrthogonalPair inst := by
  constructor
  · intro hdiam ⟨i, j, horth⟩
    have h3 := ovDiameterGraph_edist_eq_three_of_orth inst horth
    have h2 := hdiam (.left i) (.right j)
    rw [h3] at h2
    exact absurd h2 (by decide)
  · intro hno u v
    cases u with
    | left i =>
      cases v with
      | right j =>
        have hnot : ¬ ∀ c : Fin d, ¬ (inst.A i c = true ∧ inst.B j c = true) :=
          fun h => hno ⟨i, j, h⟩
        push Not at hnot
        obtain ⟨c, hA, hB⟩ := hnot
        exact edist_le_two_of_common_neighbor (w := .coord c) hA hB
      | _ =>
        refine ovDiameterGraph_edist_le_two_of_non_lr inst _ _ ?_ ?_
        · intro i' j' h; cases h.2
        · intro i' j' h; cases h.1
    | right j =>
      cases v with
      | left i =>
        have hnot : ¬ ∀ c : Fin d, ¬ (inst.A i c = true ∧ inst.B j c = true) :=
          fun h => hno ⟨i, j, h⟩
        push Not at hnot
        obtain ⟨c, hA, hB⟩ := hnot
        exact edist_le_two_of_common_neighbor (w := .coord c) hB hA
      | _ =>
        refine ovDiameterGraph_edist_le_two_of_non_lr inst _ _ ?_ ?_
        · intro i' j' h; cases h.1
        · intro i' j' h; cases h.2
    | _ =>
      refine ovDiameterGraph_edist_le_two_of_non_lr inst _ _ ?_ ?_
      · intro i' j' h; cases h.1
      · intro i' j' h; cases h.1

/-- Explicit covering set of all possible edges in `ovDiameterGraph inst`. -/
private def ovCoverEdges (N d : ℕ) : Finset (Sym2 (OVVert N d)) :=
  ((Finset.univ ×ˢ Finset.univ).image fun p : Fin N × Fin d =>
      s(OVVert.left p.1, OVVert.coord p.2)) ∪
  (((Finset.univ ×ˢ Finset.univ).image fun p : Fin N × Fin d =>
      s(OVVert.right p.1, OVVert.coord p.2)) ∪
  ((Finset.univ.image fun i : Fin N => s(OVVert.apexA, OVVert.left i)) ∪
  ((Finset.univ.image fun j : Fin N => s(OVVert.apexB, OVVert.right j)) ∪
  ((Finset.univ.image fun c : Fin d => s(OVVert.apexA, OVVert.coord c)) ∪
  ((Finset.univ.image fun c : Fin d => s(OVVert.apexB, OVVert.coord c)) ∪
  {s(OVVert.apexA, OVVert.apexB)})))))

private lemma ovCoverEdges_card_le (N d : ℕ) :
    (ovCoverEdges N d).card ≤ 2 * N * d + 2 * N + 2 * d + 1 := by
  unfold ovCoverEdges
  have h1 :
      ((Finset.univ ×ˢ Finset.univ).image fun p : Fin N × Fin d =>
        s(OVVert.left p.1, OVVert.coord p.2)).card ≤ N * d := by
    calc _ ≤ (Finset.univ ×ˢ Finset.univ : Finset (Fin N × Fin d)).card := Finset.card_image_le
      _ = N * d := by simp
  have h2 :
      ((Finset.univ ×ˢ Finset.univ).image fun p : Fin N × Fin d =>
        s(OVVert.right p.1, OVVert.coord p.2)).card ≤ N * d := by
    calc _ ≤ (Finset.univ ×ˢ Finset.univ : Finset (Fin N × Fin d)).card := Finset.card_image_le
      _ = N * d := by simp
  have h3 : (Finset.univ.image fun i : Fin N => s(OVVert.apexA (d := d), OVVert.left i)).card ≤ N := by
    calc _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_image_le
      _ = N := by simp
  have h4 : (Finset.univ.image fun j : Fin N => s(OVVert.apexB (d := d), OVVert.right j)).card ≤ N := by
    calc _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_image_le
      _ = N := by simp
  have h5 : (Finset.univ.image fun c : Fin d => s(OVVert.apexA (N := N), OVVert.coord c)).card ≤ d := by
    calc _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_image_le
      _ = d := by simp
  have h6 : (Finset.univ.image fun c : Fin d => s(OVVert.apexB (N := N), OVVert.coord c)).card ≤ d := by
    calc _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_image_le
      _ = d := by simp
  have h7 : ({s(OVVert.apexA (N := N) (d := d), OVVert.apexB)} : Finset (Sym2 (OVVert N d))).card = 1 :=
    Finset.card_singleton _
  have hu1 := Finset.card_union_le
    ((Finset.univ ×ˢ Finset.univ).image fun p : Fin N × Fin d => s(OVVert.left p.1, OVVert.coord p.2))
    (((Finset.univ ×ˢ Finset.univ).image fun p : Fin N × Fin d => s(OVVert.right p.1, OVVert.coord p.2)) ∪
    ((Finset.univ.image fun i : Fin N => s(OVVert.apexA, OVVert.left i)) ∪
    ((Finset.univ.image fun j : Fin N => s(OVVert.apexB, OVVert.right j)) ∪
    ((Finset.univ.image fun c : Fin d => s(OVVert.apexA, OVVert.coord c)) ∪
    ((Finset.univ.image fun c : Fin d => s(OVVert.apexB, OVVert.coord c)) ∪
    {s(OVVert.apexA, OVVert.apexB)})))))
  have hu2 := Finset.card_union_le
    ((Finset.univ ×ˢ Finset.univ).image fun p : Fin N × Fin d => s(OVVert.right p.1, OVVert.coord p.2))
    ((Finset.univ.image fun i : Fin N => s(OVVert.apexA, OVVert.left i)) ∪
    ((Finset.univ.image fun j : Fin N => s(OVVert.apexB, OVVert.right j)) ∪
    ((Finset.univ.image fun c : Fin d => s(OVVert.apexA, OVVert.coord c)) ∪
    ((Finset.univ.image fun c : Fin d => s(OVVert.apexB, OVVert.coord c)) ∪
    {s(OVVert.apexA, OVVert.apexB)}))))
  have hu3 := Finset.card_union_le
    (Finset.univ.image fun i : Fin N => s(OVVert.apexA (d := d), OVVert.left i))
    ((Finset.univ.image fun j : Fin N => s(OVVert.apexB, OVVert.right j)) ∪
    ((Finset.univ.image fun c : Fin d => s(OVVert.apexA, OVVert.coord c)) ∪
    ((Finset.univ.image fun c : Fin d => s(OVVert.apexB, OVVert.coord c)) ∪
    {s(OVVert.apexA, OVVert.apexB)})))
  have hu4 := Finset.card_union_le
    (Finset.univ.image fun j : Fin N => s(OVVert.apexB (d := d), OVVert.right j))
    ((Finset.univ.image fun c : Fin d => s(OVVert.apexA, OVVert.coord c)) ∪
    ((Finset.univ.image fun c : Fin d => s(OVVert.apexB, OVVert.coord c)) ∪
    {s(OVVert.apexA, OVVert.apexB)}))
  have hu5 := Finset.card_union_le
    (Finset.univ.image fun c : Fin d => s(OVVert.apexA (N := N), OVVert.coord c))
    ((Finset.univ.image fun c : Fin d => s(OVVert.apexB, OVVert.coord c)) ∪
    {s(OVVert.apexA, OVVert.apexB)})
  have hu6 := Finset.card_union_le
    (Finset.univ.image fun c : Fin d => s(OVVert.apexB (N := N), OVVert.coord c))
    {s(OVVert.apexA, OVVert.apexB)}
  have hmul : 2 * N * d = N * d + N * d := by ring
  omega

/-- **Sparsity of `ovDiameterGraph` (`[PROVED]`)**:
`ovDiameterGraph inst` has at most `2 * N * d + 2 * N + 2 * d + 1` undirected edges (`O(N · d)`). -/
theorem ovDiameterGraph_edges_le {N d : ℕ} (inst : OVInstance N d) :
    (ovDiameterGraph inst).edgeFinset.card ≤ 2 * N * d + 2 * N + 2 * d + 1 := by
  refine le_trans (Finset.card_le_card ?_) (ovCoverEdges_card_le N d)
  intro e he
  rw [SimpleGraph.mem_edgeFinset] at he
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : ovDiameterAdj inst u v := he
    unfold ovCoverEdges
    cases u <;> cases v <;> simp only [ovDiameterAdj] at hadj
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(_, _), by simp, rfl⟩)
    · exact Finset.mem_union_right _ <| Finset.mem_union_right _ <|
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, by simp, Sym2.eq_swap⟩)
    · exact Finset.mem_union_right _ <| Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(_, _), by simp, rfl⟩)
    · exact Finset.mem_union_right _ <| Finset.mem_union_right _ <|
        Finset.mem_union_right _ <| Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨_, by simp, Sym2.eq_swap⟩)
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(_, _), by simp, Sym2.eq_swap⟩)
    · exact Finset.mem_union_right _ <| Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(_, _), by simp, Sym2.eq_swap⟩)
    · exact Finset.mem_union_right _ <| Finset.mem_union_right _ <|
        Finset.mem_union_right _ <| Finset.mem_union_right _ <|
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, by simp, Sym2.eq_swap⟩)
    · exact Finset.mem_union_right _ <| Finset.mem_union_right _ <|
        Finset.mem_union_right _ <| Finset.mem_union_right _ <|
        Finset.mem_union_right _ <| Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨_, by simp, Sym2.eq_swap⟩)
    · exact Finset.mem_union_right _ <| Finset.mem_union_right _ <|
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, by simp, rfl⟩)
    · exact Finset.mem_union_right _ <| Finset.mem_union_right _ <|
        Finset.mem_union_right _ <| Finset.mem_union_right _ <|
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, by simp, rfl⟩)
    · exact Finset.mem_union_right _ <| Finset.mem_union_right _ <|
        Finset.mem_union_right _ <| Finset.mem_union_right _ <|
        Finset.mem_union_right _ <| Finset.mem_union_right _ (Finset.mem_singleton_self _)
    · exact Finset.mem_union_right _ <| Finset.mem_union_right _ <|
        Finset.mem_union_right _ <| Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨_, by simp, rfl⟩)
    · exact Finset.mem_union_right _ <| Finset.mem_union_right _ <|
        Finset.mem_union_right _ <| Finset.mem_union_right _ <|
        Finset.mem_union_right _ <| Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨_, by simp, rfl⟩)
    · exact Finset.mem_union_right _ <| Finset.mem_union_right _ <|
        Finset.mem_union_right _ <| Finset.mem_union_right _ <|
        Finset.mem_union_right _ <| Finset.mem_union_right _
        (Finset.mem_singleton.mpr Sym2.eq_swap)

private lemma edist_comap_equiv {V W : Type*} (G : SimpleGraph V) (e : W ≃ V) (x y : W) :
    (G.comap e).edist x y = G.edist (e x) (e y) := by
  apply le_antisymm
  · by_cases htop : G.edist (e x) (e y) = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top htop
      let f : G →g G.comap e :=
        { toFun := e.symm
          map_rel' := by
            intro a b hab
            change G.Adj (e (e.symm a)) (e (e.symm b))
            simpa using hab }
      let q : (G.comap e).Walk (e.symm (e x)) (e.symm (e y)) := p.map f
      let hwalk : (G.comap e).Walk x y := q.copy (e.symm_apply_apply x) (e.symm_apply_apply y)
      calc (G.comap e).edist x y ≤ hwalk.length := SimpleGraph.edist_le hwalk
        _ = p.length := by simp [hwalk, q]
        _ = G.edist (e x) (e y) := hp
  · by_cases htop : (G.comap e).edist x y = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨p, hp⟩ := (G.comap e).exists_walk_of_edist_ne_top htop
      let f : G.comap e →g G :=
        { toFun := e
          map_rel' := fun hab => hab }
      let hwalk : G.Walk (e x) (e y) := p.map f
      calc G.edist (e x) (e y) ≤ hwalk.length := SimpleGraph.edist_le hwalk
        _ = p.length := by simp [hwalk]
        _ = (G.comap e).edist x y := hp

theorem ovDiameterGraphFin_diam_le_three {N d : ℕ} (inst : OVInstance N d) :
    HasDiamLe (ovDiameterGraphFin inst) 3 := by
  intro u v
  rw [ovDiameterGraphFin, edist_comap_equiv]
  exact ovDiameterGraph_diam_le_three inst _ _

theorem ovDiameterGraphFin_diam_iff {N d : ℕ} (inst : OVInstance N d) :
    HasDiamLe (ovDiameterGraphFin inst) 2 ↔ ¬ HasOrthogonalPair inst := by
  rw [← ovDiameterGraph_diam_iff inst]
  constructor
  · intro h u v
    have := h (ovVertEquivFin N d u) (ovVertEquivFin N d v)
    rw [ovDiameterGraphFin, edist_comap_equiv] at this
    simpa using this
  · intro h u v
    rw [ovDiameterGraphFin, edist_comap_equiv]
    exact h _ _

theorem ovDiameterGraphFin_edges_le {N d : ℕ} (inst : OVInstance N d) :
    (ovDiameterGraphFin inst).edgeFinset.card ≤ 2 * N * d + 2 * N + 2 * d + 1 := by
  have hcard : (ovDiameterGraphFin inst).edgeFinset.card = (ovDiameterGraph inst).edgeFinset.card := by
    refine Finset.card_bij (fun e _ => Sym2.map (ovVertEquivFin N d).symm e) ?_ ?_ ?_
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      induction e using Sym2.ind with
      | _ u v => exact he
    · intro e₁ _ e₂ _ h
      have := congrArg (Sym2.map (ovVertEquivFin N d)) h
      simpa [Sym2.map_map] using this
    · intro e he
      refine ⟨Sym2.map (ovVertEquivFin N d) e, ?_, by simp [Sym2.map_map]⟩
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      induction e using Sym2.ind with
      | _ u v =>
        simpa [ovDiameterGraphFin] using he
  rw [hcard]
  exact ovDiameterGraph_edges_le inst

end DiameterReduction

/-! ## Part 4: Fine-Grained Complexity Hypotheses (`SETH`, `ETH`, `OVH`, `Diameter2vs3LB`) -/

section FineGrainedHypotheses

/-- A fine-grained solver for `k`-CNF SAT with declared worst-case time bound `time n m` on
formulas with `n` variables and `m` clauses. -/
structure KCNFSolver (k : ℕ) where
  decide : ∀ {n : ℕ}, KCNF k n → Bool
  correct : ∀ {n : ℕ} (φ : KCNF k n), decide φ = true ↔ φ.IsSat
  time : ℕ → ℕ → ℕ

/-- A `k`-CNF solver runs in time `O(2^{α n} · (m + 1)^c)` for some constant `C ≥ 0` and
polynomial degree `c : ℕ`. -/
def KCNFSolver.RunsInTime {k : ℕ} (S : KCNFSolver k) (α : ℝ) : Prop :=
  ∃ (C : ℝ) (c : ℕ), 0 ≤ C ∧ ∀ n m : ℕ,
    (S.time n m : ℝ) ≤ C * (2 : ℝ) ^ (α * (n : ℝ)) * ((m : ℝ) + 1) ^ c

/-- A fine-grained solver for Orthogonal Vectors with declared worst-case time bound `time N d`
on instances of `N` vectors in dimension `d`. -/
structure OVSolver where
  decide : ∀ {N d : ℕ}, OVInstance N d → Bool
  correct : ∀ {N d : ℕ} (inst : OVInstance N d), decide inst = true ↔ HasOrthogonalPair inst
  time : ℕ → ℕ → ℕ

/-- An OV solver runs in truly subquadratic time `O(N^{2 - δ} · (d + 1)^c)` for `δ > 0`. -/
def OVSolver.RunsInSubquad (S : OVSolver) (δ : ℝ) : Prop :=
  0 < δ ∧ ∃ (C : ℝ) (c : ℕ), 0 ≤ C ∧ ∀ N d : ℕ, 1 ≤ N →
    (S.time N d : ℝ) ≤ C * (N : ℝ) ^ (2 - δ) * ((d : ℝ) + 1) ^ c

/-- A fine-grained solver distinguishing diameter `≤ 2` from diameter `3` on finite graphs of
diameter `≤ 3`, with worst-case time bound `time v M` on graphs with `v` vertices and at most
`M` edges. -/
structure DiameterSolver where
  decide : ∀ {v : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj], Bool
  correct : ∀ {v : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj],
    HasDiamLe G 3 → (decide G = true ↔ HasDiamLe G 2)
  time : ℕ → ℕ → ℕ

/-- A Diameter-2-vs-3 solver runs in truly subquadratic sparse time `O((v + M)^{2 - δ})`. -/
def DiameterSolver.RunsInSubquad (S : DiameterSolver) (δ : ℝ) : Prop :=
  0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ v M : ℕ, 1 ≤ M →
    (S.time v M : ℝ) ≤ C * ((v : ℝ) + (M : ℝ)) ^ (2 - δ)

/-- Work overhead of the Williams (2005) Split-and-List reduction on a `k`-CNF formula with `n`
variables and `m` clauses: enumerating `2^{⌊n/2⌋} + 2^{⌈n/2⌉}` partial assignments and evaluating
each of `m` clauses of width `≤ k`. -/
def cnfToOVOverhead (k n m : ℕ) : ℕ :=
  (2 ^ (n / 2) + 2 ^ (n - n / 2)) * (m + 1) * (k + 1)

/-- Reduction-induced `k`-CNF solver built from any `OVSolver` via `cnfToOV`. -/
def kcnfSolverFromOV (k : ℕ) (S : OVSolver) : KCNFSolver k where
  decide φ := S.decide (cnfToOV φ)
  correct φ := by
    rw [S.correct (cnfToOV φ), ← cnfToOV_iff φ]
  time n m := cnfToOVOverhead k n m + S.time (2 ^ (n - n / 2)) m

/-- Exact edge-count upper bound `2Nd + 2N + 2d + 1` of `ovDiameterGraphFin` on `OVInstance N d`. -/
def ovDiamEdgeBound (N d : ℕ) : ℕ :=
  2 * N * d + 2 * N + 2 * d + 1

/-- Reduction-induced `OVSolver` built from any `DiameterSolver` via `ovDiameterGraphFin`. -/
def ovSolverFromDiameter (S : DiameterSolver) : OVSolver where
  decide inst := !S.decide (ovDiameterGraphFin inst)
  correct inst := by
    rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      S.correct (ovDiameterGraphFin inst) (ovDiameterGraphFin_diam_le_three inst),
      ovDiameterGraphFin_diam_iff inst, not_not]
  time N d := ovDiamEdgeBound N d + S.time (2 * N + d + 2) (ovDiamEdgeBound N d)

/-- An abstract fine-grained computation model specifying the realizable solvers for `k`-CNF SAT,
Orthogonal Vectors, and Diameter 2 vs. 3, closed under the Williams (2005) and
Roditty–Vassilevska Williams (2013) reductions. -/
structure FineGrainedModel where
  validKCNF : ∀ k : ℕ, KCNFSolver k → Prop
  validOV : OVSolver → Prop
  validDiam : DiameterSolver → Prop
  closed_cnfToOV : ∀ (k : ℕ) (S : OVSolver), validOV S → validKCNF k (kcnfSolverFromOV k S)
  closed_ovToDiam : ∀ (S : DiameterSolver), validDiam S → validOV (ovSolverFromDiameter S)

/-- **Strong Exponential Time Hypothesis (`SETH`)** in model `𝓜`:
for every `ε > 0`, there exists `k ≥ 1` such that no valid `k`-CNF solver runs in time
`O(2^{(1 - ε) n} · poly(m))`. -/
def SETH (𝓜 : FineGrainedModel) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 1 ≤ k ∧
    ∀ S : KCNFSolver k, 𝓜.validKCNF k S → ¬ S.RunsInTime (1 - ε)

/-- **Exponential Time Hypothesis (`ETH`)** in model `𝓜`:
there exists `δ > 0` such that no valid `3`-CNF solver runs in time `O(2^{δ n} · poly(m))`
(equivalently, no `2^{o(n)} · poly(m)` algorithm decides `3`-SAT). -/
def ETH (𝓜 : FineGrainedModel) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    ∀ S : KCNFSolver 3, 𝓜.validKCNF 3 S → ¬ S.RunsInTime δ

/-- **Orthogonal Vectors Hypothesis (`OVH`)** in model `𝓜`:
no valid OV solver runs in truly subquadratic time `O(N^{2 - δ} · poly(d))` for any `δ > 0`. -/
def OVH (𝓜 : FineGrainedModel) : Prop :=
  ∀ δ : ℝ, ∀ S : OVSolver, 𝓜.validOV S → ¬ S.RunsInSubquad δ

/-- **Sparse Diameter 2 vs. 3 Quadratic Lower Bound** in model `𝓜`:
no valid Diameter 2 vs. 3 solver runs in truly subquadratic time `O((v + M)^{2 - δ})`
for any `δ > 0`. -/
def Diameter2vs3LB (𝓜 : FineGrainedModel) : Prop :=
  ∀ δ : ℝ, ∀ S : DiameterSolver, 𝓜.validDiam S → ¬ S.RunsInSubquad δ

/-- **Williams (2005) Exact Exponent Transfer (`[PROVED]`)**:
If an OV solver `S` runs in `O(N^{2 - δ} · poly(d))` time for `0 < δ ≤ 1`, then for **every**
clause width `k`, `kcnfSolverFromOV k S` solves `k`-CNF SAT in `O(2^{(1 - δ / 2) n} · poly(m))`
time. -/
theorem kcnfSolverFromOV_runsInTime {k : ℕ} {S : OVSolver} {δ : ℝ}
    (hδ_le : δ ≤ 1) (hS : S.RunsInSubquad δ) :
    (kcnfSolverFromOV k S).RunsInTime (1 - δ / 2) := by
  obtain ⟨hδ_pos, C, c, hC_nn, htime⟩ := hS
  refine ⟨2 * (2 * ((k : ℝ) + 1) + C), max c 1, by positivity, ?_⟩
  intro n m
  set n₂ : ℕ := n - n / 2
  set N : ℕ := 2 ^ n₂
  have hN_ge1 : 1 ≤ N := Nat.one_le_two_pow
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN_ge1)
  have hN_ge1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
  have hm1_ge1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith
  have h2d_ge1 : (1 : ℝ) ≤ 2 - δ := by linarith
  have h2d_nn : (0 : ℝ) ≤ 2 - δ := by linarith
  -- Bound the reduction overhead by `2 * (k + 1) * N^(2 - δ) * (m + 1)^(max c 1)`.
  have hhalf_le : 2 ^ (n / 2) ≤ N := Nat.pow_le_pow_right (by omega) (by omega : n / 2 ≤ n₂)
  have hsum_le : ((2 ^ (n / 2) + N : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    have : 2 ^ (n / 2) + N ≤ 2 * N := by omega
    exact_mod_cast this
  have hN_le_rpow : (N : ℝ) ≤ (N : ℝ) ^ (2 - δ) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN_ge1R h2d_ge1
  have hm_le_pow : ((m : ℝ) + 1) ≤ ((m : ℝ) + 1) ^ (max c 1) := by
    have h1 : (1 : ℕ) ≤ max c 1 := le_max_right c 1
    simpa [pow_one] using pow_le_pow_right₀ hm1_ge1 h1
  have hmc_le_pow : ((m : ℝ) + 1) ^ c ≤ ((m : ℝ) + 1) ^ (max c 1) :=
    pow_le_pow_right₀ hm1_ge1 (le_max_left c 1)
  have hov_le :
      ((cnfToOVOverhead k n m : ℕ) : ℝ) ≤
        2 * ((k : ℝ) + 1) * (N : ℝ) ^ (2 - δ) * ((m : ℝ) + 1) ^ (max c 1) := by
    simp only [cnfToOVOverhead, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hstep1 :
        (((2 ^ (n / 2) : ℕ) : ℝ) + (N : ℝ)) * ((m : ℝ) + 1) * ((k : ℝ) + 1) ≤
          (2 * (N : ℝ)) * ((m : ℝ) + 1) ^ (max c 1) * ((k : ℝ) + 1) := by
      have hcast : ((2 ^ (n / 2) : ℕ) : ℝ) + (N : ℝ) ≤ 2 * (N : ℝ) := by
        simpa [Nat.cast_add] using hsum_le
      gcongr
    have hstep2 :
        (2 * (N : ℝ)) * ((m : ℝ) + 1) ^ (max c 1) * ((k : ℝ) + 1) ≤
          (2 * (N : ℝ) ^ (2 - δ)) * ((m : ℝ) + 1) ^ (max c 1) * ((k : ℝ) + 1) := by
      gcongr
    linarith [hstep1, hstep2]
  have hS_le :
      (S.time N m : ℝ) ≤ C * (N : ℝ) ^ (2 - δ) * ((m : ℝ) + 1) ^ (max c 1) := by
    calc (S.time N m : ℝ)
        ≤ C * (N : ℝ) ^ (2 - δ) * ((m : ℝ) + 1) ^ c := htime N m hN_ge1
      _ ≤ C * (N : ℝ) ^ (2 - δ) * ((m : ℝ) + 1) ^ (max c 1) := by gcongr
  -- Bound `N^(2 - δ) ≤ 2 * 2^((1 - δ / 2) * n)`.
  have hn2_le : (n₂ : ℝ) ≤ ((n : ℝ) + 1) / 2 := by
    have : 2 * n₂ ≤ n + 1 := by omega
    have hR : (2 : ℝ) * (n₂ : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hexp_le : (n₂ : ℝ) * (2 - δ) ≤ (1 - δ / 2) * (n : ℝ) + 1 := by
    have h1 : (n₂ : ℝ) * (2 - δ) ≤ (((n : ℝ) + 1) / 2) * (2 - δ) :=
      mul_le_mul_of_nonneg_right hn2_le h2d_nn
    linarith
  have hNrpow_le : (N : ℝ) ^ (2 - δ) ≤ 2 * (2 : ℝ) ^ ((1 - δ / 2) * (n : ℝ)) := by
    have hN_cast : (N : ℝ) = (2 : ℝ) ^ (n₂ : ℝ) := by
      simp [N, Real.rpow_natCast]
    rw [hN_cast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    calc (2 : ℝ) ^ ((n₂ : ℝ) * (2 - δ))
        ≤ (2 : ℝ) ^ ((1 - δ / 2) * (n : ℝ) + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = (2 : ℝ) ^ ((1 - δ / 2) * (n : ℝ)) * (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_add (by norm_num) _ _
      _ = 2 * (2 : ℝ) ^ ((1 - δ / 2) * (n : ℝ)) := by
          rw [Real.rpow_one, mul_comm]
  -- Combine overhead + OV oracle cost.
  change ((cnfToOVOverhead k n m + S.time N m : ℕ) : ℝ) ≤ _
  rw [Nat.cast_add]
  have hcomb :
      ((cnfToOVOverhead k n m : ℕ) : ℝ) + (S.time N m : ℝ) ≤
        (2 * ((k : ℝ) + 1) + C) * (N : ℝ) ^ (2 - δ) * ((m : ℝ) + 1) ^ (max c 1) := by
    linarith [hov_le, hS_le]
  calc ((cnfToOVOverhead k n m : ℕ) : ℝ) + (S.time N m : ℝ)
      ≤ (2 * ((k : ℝ) + 1) + C) * (N : ℝ) ^ (2 - δ) * ((m : ℝ) + 1) ^ (max c 1) := hcomb
    _ ≤ (2 * ((k : ℝ) + 1) + C) * (2 * (2 : ℝ) ^ ((1 - δ / 2) * (n : ℝ))) *
          ((m : ℝ) + 1) ^ (max c 1) := by gcongr
    _ = 2 * (2 * ((k : ℝ) + 1) + C) * (2 : ℝ) ^ ((1 - δ / 2) * (n : ℝ)) *
          ((m : ℝ) + 1) ^ (max c 1) := by ring

/-- **Williams (2005) `SETH → OVH` Quadratic Lower Bound (`[CONDITIONAL]`)**:
In any reduction-closed `FineGrainedModel 𝓜`, `SETH 𝓜` implies `OVH 𝓜` (no truly subquadratic
`O(N^{2 - δ} · poly(d))` algorithm for Orthogonal Vectors). -/
theorem seth_implies_ov_lb (𝓜 : FineGrainedModel) (hseth : SETH 𝓜) : OVH 𝓜 := by
  intro δ S hvalid hsub
  set δ' : ℝ := min δ 1
  have hδ'_pos : 0 < δ' := lt_min hsub.1 zero_lt_one
  have hδ'_le1 : δ' ≤ 1 := min_le_right δ 1
  have hδ'_le : δ' ≤ δ := min_le_left δ 1
  have hsub' : S.RunsInSubquad δ' := by
    obtain ⟨_, C, c, hC_nn, htime⟩ := hsub
    refine ⟨hδ'_pos, C, c, hC_nn, fun N d hN => ?_⟩
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    calc (S.time N d : ℝ)
        ≤ C * (N : ℝ) ^ (2 - δ) * ((d : ℝ) + 1) ^ c := htime N d hN
      _ ≤ C * (N : ℝ) ^ (2 - δ') * ((d : ℝ) + 1) ^ c := by gcongr
  obtain ⟨k, _, hno⟩ := hseth (δ' / 2) (by linarith)
  exact hno (kcnfSolverFromOV k S) (𝓜.closed_cnfToOV k S hvalid)
    (kcnfSolverFromOV_runsInTime hδ'_le1 hsub')

/-- **Roditty–Vassilevska Williams (2013) Exponent Transfer (`[PROVED]`)**:
If a Diameter 2 vs. 3 solver `S` runs in `O((v + M)^{2 - δ})` time for `0 < δ ≤ 1`, then
`ovSolverFromDiameter S` solves Orthogonal Vectors in `O(N^{2 - δ} · (d + 1)^2)` time. -/
theorem ovSolverFromDiameter_runsInSubquad {S : DiameterSolver} {δ : ℝ}
    (hδ_le : δ ≤ 1) (hS : S.RunsInSubquad δ) :
    (ovSolverFromDiameter S).RunsInSubquad δ := by
  obtain ⟨hδ_pos, C, hC_nn, htime⟩ := hS
  refine ⟨hδ_pos, 64 * (1 + C), 2, by positivity, ?_⟩
  intro N d hN
  set v : ℕ := 2 * N + d + 2
  set M : ℕ := ovDiamEdgeBound N d
  have hM_ge1 : 1 ≤ M := by simp [M, ovDiamEdgeBound]
  have hvM_ge1 : (1 : ℝ) ≤ (v : ℝ) + (M : ℝ) := by
    have : 1 ≤ v + M := by omega
    exact_mod_cast this
  have h2d_ge1 : (1 : ℝ) ≤ 2 - δ := by linarith
  have h2d_nn : (0 : ℝ) ≤ 2 - δ := by linarith
  have h2d_le2 : 2 - δ ≤ 2 := by linarith
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := by positivity
  have hd1_ge1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith
  have hvM_le_nat : v + M ≤ 8 * N * (d + 1) := by
    have h1 : d ≤ N * d := Nat.le_mul_of_pos_left d (by omega)
    have h2 : 1 ≤ N := hN
    simp only [v, M, ovDiamEdgeBound]
    nlinarith
  have hvM_le : (v : ℝ) + (M : ℝ) ≤ 8 * (N : ℝ) * ((d : ℝ) + 1) := by
    have : ((v + M : ℕ) : ℝ) ≤ ((8 * N * (d + 1) : ℕ) : ℝ) := by exact_mod_cast hvM_le_nat
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using this
  have hM_le_rpow : (M : ℝ) ≤ ((v : ℝ) + (M : ℝ)) ^ (2 - δ) := by
    calc (M : ℝ) ≤ (v : ℝ) + (M : ℝ) := by linarith
      _ ≤ ((v : ℝ) + (M : ℝ)) ^ (2 - δ) := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hvM_ge1 h2d_ge1
  have hrpow_bound :
      ((v : ℝ) + (M : ℝ)) ^ (2 - δ) ≤ 64 * (N : ℝ) ^ (2 - δ) * ((d : ℝ) + 1) ^ (2 : ℕ) := by
    calc ((v : ℝ) + (M : ℝ)) ^ (2 - δ)
        ≤ (8 * (N : ℝ) * ((d : ℝ) + 1)) ^ (2 - δ) :=
          Real.rpow_le_rpow (by linarith) hvM_le h2d_nn
      _ = (8 * (N : ℝ)) ^ (2 - δ) * ((d : ℝ) + 1) ^ (2 - δ) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = (8 : ℝ) ^ (2 - δ) * (N : ℝ) ^ (2 - δ) * ((d : ℝ) + 1) ^ (2 - δ) := by
          rw [Real.mul_rpow (by norm_num) hN_nn]
      _ ≤ (8 : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (2 - δ) * ((d : ℝ) + 1) ^ (2 : ℝ) := by
          have h8 : (8 : ℝ) ^ (2 - δ) ≤ (8 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) h2d_le2
          have hd : ((d : ℝ) + 1) ^ (2 - δ) ≤ ((d : ℝ) + 1) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hd1_ge1 h2d_le2
          gcongr
      _ = 64 * (N : ℝ) ^ (2 - δ) * ((d : ℝ) + 1) ^ (2 : ℕ) := by
          have h82 : (8 : ℝ) ^ (2 : ℝ) = 64 := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            norm_num
          have hd2 : ((d : ℝ) + 1) ^ (2 : ℝ) = ((d : ℝ) + 1) ^ (2 : ℕ) := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          rw [h82, hd2]
  change ((M + S.time v M : ℕ) : ℝ) ≤ _
  rw [Nat.cast_add]
  calc (M : ℝ) + (S.time v M : ℝ)
      ≤ ((v : ℝ) + (M : ℝ)) ^ (2 - δ) + C * ((v : ℝ) + (M : ℝ)) ^ (2 - δ) := by
        linarith [hM_le_rpow, htime v M hM_ge1]
    _ = (1 + C) * ((v : ℝ) + (M : ℝ)) ^ (2 - δ) := by ring
    _ ≤ (1 + C) * (64 * (N : ℝ) ^ (2 - δ) * ((d : ℝ) + 1) ^ (2 : ℕ)) := by gcongr
    _ = 64 * (1 + C) * (N : ℝ) ^ (2 - δ) * ((d : ℝ) + 1) ^ (2 : ℕ) := by ring

/-- **Roditty–Vassilevska Williams (2013) `OVH → Diameter 2 vs. 3` Sparse Barrier (`[CONDITIONAL]`)**:
In any reduction-closed `FineGrainedModel 𝓜`, `OVH 𝓜` rules out any `O((v + M)^{2 - δ})`
algorithm distinguishing diameter `≤ 2` from diameter `3` in sparse graphs. -/
theorem ovh_implies_diameter_lb (𝓜 : FineGrainedModel) (hovh : OVH 𝓜) :
    Diameter2vs3LB 𝓜 := by
  intro δ S hvalid hsub
  set δ' : ℝ := min δ 1
  have hδ'_pos : 0 < δ' := lt_min hsub.1 zero_lt_one
  have hδ'_le1 : δ' ≤ 1 := min_le_right δ 1
  have hδ'_le : δ' ≤ δ := min_le_left δ 1
  have hsub' : S.RunsInSubquad δ' := by
    obtain ⟨_, C, hC_nn, htime⟩ := hsub
    refine ⟨hδ'_pos, C, hC_nn, fun v M hM => ?_⟩
    have hvM_ge1 : (1 : ℝ) ≤ (v : ℝ) + (M : ℝ) := by
      have : 1 ≤ v + M := by omega
      exact_mod_cast this
    calc (S.time v M : ℝ)
        ≤ C * ((v : ℝ) + (M : ℝ)) ^ (2 - δ) := htime v M hM
      _ ≤ C * ((v : ℝ) + (M : ℝ)) ^ (2 - δ') := by gcongr
  exact hovh δ' (ovSolverFromDiameter S) (𝓜.closed_ovToDiam S hvalid)
    (ovSolverFromDiameter_runsInSubquad hδ'_le1 hsub')

/-- End-to-end conditional sparse quadratic barrier (`[CONDITIONAL]`):
`SETH 𝓜` implies no `O((v + M)^{2 - δ})` algorithm distinguishes diameter `≤ 2` from diameter `3`. -/
theorem seth_implies_diameter_lb (𝓜 : FineGrainedModel) (hseth : SETH 𝓜) :
    Diameter2vs3LB 𝓜 :=
  ovh_implies_diameter_lb 𝓜 (seth_implies_ov_lb 𝓜 hseth)

/-! ### Non-Vacuity: Consistency of `SETH`, `ETH`, `OVH`, and `Diameter2vs3LB` -/

/-- Canonical hard cost model where valid `k`-CNF solvers require time `≥ 2^n`, valid OV solvers
require time `≥ N^2`, and valid Diameter solvers require time `≥ M^2`. Proves that `SETH`, `ETH`,
`OVH`, and `Diameter2vs3LB` are simultaneously satisfiable (non-vacuous). -/
def canonicalHardModel : FineGrainedModel where
  validKCNF _ S := ∀ n m : ℕ, 2 ^ n ≤ S.time n m
  validOV S := ∀ N d : ℕ, 1 ≤ N → N ^ 2 ≤ S.time N d
  validDiam S := ∀ v M : ℕ, 1 ≤ M → M ^ 2 ≤ S.time v M
  closed_cnfToOV k S hS n m := by
    have hN : 1 ≤ 2 ^ (n - n / 2) := Nat.one_le_two_pow
    have h1 : (2 ^ (n - n / 2)) ^ 2 ≤ S.time (2 ^ (n - n / 2)) m := hS (2 ^ (n - n / 2)) m hN
    have h2 : 2 ^ n ≤ (2 ^ (n - n / 2)) ^ 2 := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega : n ≤ (n - n / 2) * 2)
    change 2 ^ n ≤ cnfToOVOverhead k n m + S.time (2 ^ (n - n / 2)) m
    omega
  closed_ovToDiam S hS N d hN := by
    have hM_ge1 : 1 ≤ ovDiamEdgeBound N d := by simp [ovDiamEdgeBound]
    have hN_le_M : N ≤ ovDiamEdgeBound N d := by simp [ovDiamEdgeBound]; omega
    have hsq : N ^ 2 ≤ (ovDiamEdgeBound N d) ^ 2 := Nat.pow_le_pow_left hN_le_M 2
    have h1 := hS (2 * N + d + 2) (ovDiamEdgeBound N d) hM_ge1
    change N ^ 2 ≤ ovDiamEdgeBound N d + S.time (2 * N + d + 2) (ovDiamEdgeBound N d)
    omega

private lemma exists_two_rpow_gt (ε C : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, C < (2 : ℝ) ^ (ε * (n : ℝ)) := by
  set t : ℝ := (2 : ℝ) ^ ε - 1
  have ht_pos : 0 < t := by
    have : (1 : ℝ) < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (C / t)
  refine ⟨n, ?_⟩
  have hpow : ((2 : ℝ) ^ ε) ^ n = (2 : ℝ) ^ (ε * (n : ℝ)) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ε) n, ← Real.rpow_mul (by norm_num)]
  have hbern : 1 + (n : ℝ) * t ≤ (1 + t) ^ n :=
    one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ t) n
  have h1t : 1 + t = (2 : ℝ) ^ ε := by simp [t]
  rw [h1t, hpow] at hbern
  have hCn : C < (n : ℝ) * t := (div_lt_iff₀ ht_pos).mp hn
  linarith

/-- `SETH` holds in `canonicalHardModel` (proving `SETH` is non-vacuous). -/
theorem seth_canonicalHardModel : SETH canonicalHardModel := by
  intro ε hε
  refine ⟨1, le_rfl, fun S hvalid hruns => ?_⟩
  obtain ⟨C, c, _, hbound⟩ := hruns
  obtain ⟨n, hn⟩ := exists_two_rpow_gt ε C hε
  have h1 : ((2 ^ n : ℕ) : ℝ) ≤ (S.time n 0 : ℝ) := by exact_mod_cast hvalid n 0
  have h2 := hbound n 0
  simp only [Nat.cast_zero, zero_add, one_pow, mul_one] at h2
  have h3 : (2 : ℝ) ^ (n : ℝ) ≤ C * (2 : ℝ) ^ ((1 - ε) * (n : ℝ)) := by
    have hcast : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ (n : ℝ) := by simp [Real.rpow_natCast]
    linarith
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((1 - ε) * (n : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hsplit : (2 : ℝ) ^ (n : ℝ) = (2 : ℝ) ^ (ε * (n : ℝ)) * (2 : ℝ) ^ ((1 - ε) * (n : ℝ)) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    ring
  rw [hsplit] at h3
  have hle : (2 : ℝ) ^ (ε * (n : ℝ)) ≤ C := le_of_mul_le_mul_right h3 hpos
  linarith

/-- `ETH` holds in `canonicalHardModel` (proving `ETH` is non-vacuous). -/
theorem eth_canonicalHardModel : ETH canonicalHardModel := by
  refine ⟨1 / 2, by norm_num, fun S hvalid hruns => ?_⟩
  obtain ⟨C, c, _, hbound⟩ := hruns
  obtain ⟨n, hn⟩ := exists_two_rpow_gt (1 / 2) C (by norm_num)
  have h1 : ((2 ^ n : ℕ) : ℝ) ≤ (S.time n 0 : ℝ) := by exact_mod_cast hvalid n 0
  have h2 := hbound n 0
  simp only [Nat.cast_zero, zero_add, one_pow, mul_one] at h2
  have h3 : (2 : ℝ) ^ (n : ℝ) ≤ C * (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ)) := by
    have hcast : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ (n : ℝ) := by simp [Real.rpow_natCast]
    linarith
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hsplit : (2 : ℝ) ^ (n : ℝ) =
      (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ)) * (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ)) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    ring
  rw [hsplit] at h3
  have hle : (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ)) ≤ C := le_of_mul_le_mul_right h3 hpos
  linarith

theorem ovh_canonicalHardModel : OVH canonicalHardModel :=
  seth_implies_ov_lb canonicalHardModel seth_canonicalHardModel

theorem diameter2vs3LB_canonicalHardModel : Diameter2vs3LB canonicalHardModel :=
  ovh_implies_diameter_lb canonicalHardModel ovh_canonicalHardModel

end FineGrainedHypotheses

/-! ## Part 5: Impagliazzo–Paturi–Zane (2001) Sparsification Tree Core -/

section IPZSparsification

/-- A **flower** (sunflower) inside a `k`-CNF formula `φ`: a nonempty family `clauses` of clauses
of `φ` sharing a nonempty `core` such that the petals `C \ core` are pairwise disjoint. -/
structure Flower {k n : ℕ} (φ : KCNF k n) where
  core : Clause n
  core_nonempty : core.Nonempty
  clauses : Finset (Clause n)
  clauses_nonempty : clauses.Nonempty
  sub_formula : ∀ C ∈ clauses, C ∈ φ.clauses
  core_subset : ∀ C ∈ clauses, core ⊆ C
  petals_disjoint : ∀ C₁ ∈ clauses, ∀ C₂ ∈ clauses, C₁ ≠ C₂ → Disjoint (C₁ \ core) (C₂ \ core)

/-- Core branch of the IPZ flower-reduction step: replace all `p` clauses of the flower `F` by
the single shared clause `F.core`. -/
def ipzCoreBranch {k n : ℕ} (φ : KCNF k n) (F : Flower φ) : KCNF k n where
  clauses := F.core :: φ.clauses.filter (fun C => decide (C ∉ F.clauses))
  width_le := by
    intro C hC
    simp only [List.mem_cons, List.mem_filter, decide_eq_true_eq] at hC
    rcases hC with rfl | ⟨hmem, _⟩
    · obtain ⟨C₀, hC₀⟩ := F.clauses_nonempty
      exact le_trans (Finset.card_le_card (F.core_subset C₀ hC₀))
        (φ.width_le C₀ (F.sub_formula C₀ hC₀))
    · exact φ.width_le C hmem

/-- Petal branch of the IPZ flower-reduction step: replace each flower clause `C ∈ F.clauses` by
its strictly shorter petal `C \ F.core`. -/
def ipzPetalBranch {k n : ℕ} (φ : KCNF k n) (F : Flower φ) : KCNF k n where
  clauses := φ.clauses.map (fun C => if C ∈ F.clauses then C \ F.core else C)
  width_le := by
    intro D hD
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hD
    split_ifs
    · exact le_trans (Finset.card_le_card Finset.sdiff_subset) (φ.width_le C hC)
    · exact φ.width_le C hC

/-- **IPZ (2001) Flower-Branching Soundness (`[PROVED]`)**:
An assignment `α` satisfies `φ` if and only if `α` satisfies either the core branch
`ipzCoreBranch φ F` or the petal branch `ipzPetalBranch φ F`. -/
theorem ipz_branching_sound {k n : ℕ} (φ : KCNF k n) (F : Flower φ) (α : Fin n → Bool) :
    φ.Sat α ↔ (ipzCoreBranch φ F).Sat α ∨ (ipzPetalBranch φ F).Sat α := by
  constructor
  · intro hsat
    by_cases hcore : Clause.Sat α F.core
    · left
      intro C hC
      simp only [ipzCoreBranch, List.mem_cons, List.mem_filter, decide_eq_true_eq] at hC
      rcases hC with rfl | ⟨hmem, _⟩
      · exact hcore
      · exact hsat C hmem
    · right
      intro D hD
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hD
      split_ifs with hF
      · obtain ⟨ℓ, hℓ, hℓsat⟩ := hsat C hC
        have hℓnot : ℓ ∉ F.core := fun hmem => hcore ⟨ℓ, hmem, hℓsat⟩
        exact ⟨ℓ, Finset.mem_sdiff.mpr ⟨hℓ, hℓnot⟩, hℓsat⟩
      · exact hsat C hC
  · rintro (hcore | hpetal) C hC
    · by_cases hF : C ∈ F.clauses
      · have hCsat : Clause.Sat α F.core := hcore F.core (by simp [ipzCoreBranch])
        exact hCsat.mono (F.core_subset C hF)
      · exact hcore C (by simp [ipzCoreBranch, hC, hF])
    · by_cases hF : C ∈ F.clauses
      · have hmem : C \ F.core ∈ (ipzPetalBranch φ F).clauses :=
          List.mem_map.mpr ⟨C, hC, by simp [hF]⟩
        exact (hpetal (C \ F.core) hmem).mono Finset.sdiff_subset
      · have hmem : C ∈ (ipzPetalBranch φ F).clauses :=
          List.mem_map.mpr ⟨C, hC, by simp [hF]⟩
        exact hpetal C hmem

/-- Satisfiability preservation of the IPZ flower-branching step (`[PROVED]`). -/
theorem ipz_branching_isSat_iff {k n : ℕ} (φ : KCNF k n) (F : Flower φ) :
    φ.IsSat ↔ (ipzCoreBranch φ F).IsSat ∨ (ipzPetalBranch φ F).IsSat := by
  constructor
  · rintro ⟨α, hα⟩
    rcases (ipz_branching_sound φ F α).mp hα with hL | hR
    · exact Or.inl ⟨α, hL⟩
    · exact Or.inr ⟨α, hR⟩
  · rintro (⟨α, hL⟩ | ⟨α, hR⟩)
    · exact ⟨α, (ipz_branching_sound φ F α).mpr (Or.inl hL)⟩
    · exact ⟨α, (ipz_branching_sound φ F α).mpr (Or.inr hR)⟩

/-- Strict clause-width reduction on every flower clause in the petal branch. -/
theorem ipzPetalBranch_width_lt {k n : ℕ} (φ : KCNF k n) (F : Flower φ)
    {C : Clause n} (hC : C ∈ F.clauses) :
    (C \ F.core).card < C.card := by
  have hsub := F.core_subset C hC
  rw [Finset.card_sdiff_of_subset hsub]
  have hpos : 0 < F.core.card := Finset.card_pos.mpr F.core_nonempty
  have hle : F.core.card ≤ C.card := Finset.card_le_card hsub
  omega

/-- Total literal-clause incidence of the distinct clauses of a `k`-CNF formula `φ`. -/
def clauseIncidence {k n : ℕ} (φ : KCNF k n) : ℕ :=
  ∑ C ∈ φ.clauses.toFinset, C.card

/-- Core-branch incidence drop (`[PROVED]`): replacing a flower of `p = F.clauses.card` clauses by
the single shared core `F.core` reduces total literal incidence by at least
`(p - 1) * F.core.card`. -/
theorem ipzCoreBranch_incidence_le {k n : ℕ} (φ : KCNF k n) (F : Flower φ) :
    clauseIncidence (ipzCoreBranch φ F) + (F.clauses.card - 1) * F.core.card ≤
      clauseIncidence φ := by
  have hsub : F.clauses ⊆ φ.clauses.toFinset := fun C hC =>
    List.mem_toFinset.mpr (F.sub_formula C hC)
  have hset :
      (ipzCoreBranch φ F).clauses.toFinset = insert F.core (φ.clauses.toFinset \ F.clauses) := by
    ext C
    simp [ipzCoreBranch]
  have hcore_sum : clauseIncidence (ipzCoreBranch φ F) ≤
      F.core.card + ∑ C ∈ φ.clauses.toFinset \ F.clauses, C.card := by
    unfold clauseIncidence
    rw [hset]
    by_cases hmem : F.core ∈ φ.clauses.toFinset \ F.clauses
    · rw [Finset.insert_eq_of_mem hmem]
      omega
    · rw [Finset.sum_insert hmem]
  have hsplit :
      clauseIncidence φ =
        (∑ C ∈ F.clauses, C.card) + ∑ C ∈ φ.clauses.toFinset \ F.clauses, C.card := by
    unfold clauseIncidence
    rw [← Finset.sum_sdiff hsub, add_comm]
  have hflower_ge : F.clauses.card * F.core.card ≤ ∑ C ∈ F.clauses, C.card := by
    calc F.clauses.card * F.core.card
        = ∑ _C ∈ F.clauses, F.core.card := by simp
      _ ≤ ∑ C ∈ F.clauses, C.card :=
          Finset.sum_le_sum fun C hC => Finset.card_le_card (F.core_subset C hC)
  have hp_pos : 1 ≤ F.clauses.card := Finset.one_le_card.mpr F.clauses_nonempty
  have hmul : F.core.card + (F.clauses.card - 1) * F.core.card = F.clauses.card * F.core.card := by
    cases hcard : F.clauses.card with
    | zero => omega
    | succ m =>
      simp [Nat.succ_mul, add_comm]
  omega

/-- Petal-branch incidence drop (`[PROVED]`): stripping the nonempty core `F.core` from all
`p = F.clauses.card` flower clauses reduces total literal incidence by at least
`p * F.core.card`. -/
theorem ipzPetalBranch_incidence_le {k n : ℕ} (φ : KCNF k n) (F : Flower φ) :
    clauseIncidence (ipzPetalBranch φ F) + F.clauses.card * F.core.card ≤
      clauseIncidence φ := by
  have hsub : F.clauses ⊆ φ.clauses.toFinset := fun C hC =>
    List.mem_toFinset.mpr (F.sub_formula C hC)
  have hset_sub :
      (ipzPetalBranch φ F).clauses.toFinset ⊆
        (φ.clauses.toFinset \ F.clauses) ∪ F.clauses.image (fun C => C \ F.core) := by
    intro D hD
    rw [List.mem_toFinset] at hD
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hD
    split_ifs with hF
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨C, hF, rfl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hC, hF⟩)
  have hpetal_sum :
      clauseIncidence (ipzPetalBranch φ F) ≤
        (∑ C ∈ φ.clauses.toFinset \ F.clauses, C.card) +
          ∑ C ∈ F.clauses, (C \ F.core).card := by
    calc clauseIncidence (ipzPetalBranch φ F)
        ≤ ∑ D ∈ (φ.clauses.toFinset \ F.clauses) ∪ F.clauses.image (fun C => C \ F.core),
            D.card := Finset.sum_le_sum_of_subset hset_sub
      _ ≤ (∑ C ∈ φ.clauses.toFinset \ F.clauses, C.card) +
            ∑ D ∈ F.clauses.image (fun C => C \ F.core), D.card := by
          have hui := Finset.sum_union_inter
            (s₁ := φ.clauses.toFinset \ F.clauses)
            (s₂ := F.clauses.image (fun C => C \ F.core))
            (f := Finset.card)
          omega
      _ ≤ (∑ C ∈ φ.clauses.toFinset \ F.clauses, C.card) +
            ∑ C ∈ F.clauses, (C \ F.core).card := by
          gcongr
          exact Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _
  have hdiff_add :
      (∑ C ∈ F.clauses, (C \ F.core).card) + F.clauses.card * F.core.card =
        ∑ C ∈ F.clauses, C.card := by
    calc (∑ C ∈ F.clauses, (C \ F.core).card) + F.clauses.card * F.core.card
        = (∑ C ∈ F.clauses, (C \ F.core).card) + ∑ _C ∈ F.clauses, F.core.card := by simp
      _ = ∑ C ∈ F.clauses, ((C \ F.core).card + F.core.card) := by rw [← Finset.sum_add_distrib]
      _ = ∑ C ∈ F.clauses, C.card := by
          refine Finset.sum_congr rfl fun C hC => ?_
          have hle := Finset.card_le_card (F.core_subset C hC)
          rw [Finset.card_sdiff_of_subset (F.core_subset C hC)]
          omega
  have hsplit :
      clauseIncidence φ =
        (∑ C ∈ F.clauses, C.card) + ∑ C ∈ φ.clauses.toFinset \ F.clauses, C.card := by
    unfold clauseIncidence
    rw [← Finset.sum_sdiff hsub, add_comm]
  omega

/-- A binary branching tree storing a label of type `α` at every node. -/
inductive BranchTree (α : Type*) where
  | leaf (val : α) : BranchTree α
  | branch (val : α) (left right : BranchTree α) : BranchTree α

/-- Root label of a branching tree. -/
def BranchTree.root {α : Type*} : BranchTree α → α
  | .leaf v => v
  | .branch v _ _ => v

/-- List of leaf labels of a branching tree. -/
def BranchTree.leaves {α : Type*} : BranchTree α → List α
  | .leaf v => [v]
  | .branch _ l r => l.leaves ++ r.leaves

/-- Number of leaves of a branching tree. -/
def BranchTree.leafCount {α : Type*} : BranchTree α → ℕ
  | .leaf _ => 1
  | .branch _ l r => l.leafCount + r.leafCount

theorem BranchTree.length_leaves {α : Type*} (t : BranchTree α) :
    t.leaves.length = t.leafCount := by
  induction t with
  | leaf _ => rfl
  | branch _ l r ihl ihr =>
    simp [BranchTree.leaves, BranchTree.leafCount, ihl, ihr]

/-- An IPZ sparsification tree is valid if every internal branch applies `ipzCoreBranch` on the
left and `ipzPetalBranch` on the right to some flower `F` with at least `p` clauses. -/
def IsValidIPZTree {k n : ℕ} (p : ℕ) : BranchTree (KCNF k n) → Prop
  | .leaf _ => True
  | .branch φ l r =>
      (∃ F : Flower φ, p ≤ F.clauses.card ∧
        l.root = ipzCoreBranch φ F ∧ r.root = ipzPetalBranch φ F) ∧
      IsValidIPZTree p l ∧ IsValidIPZTree p r

/-- Soundness of an entire IPZ sparsification tree (`[PROVED]`): the root formula is satisfied by
`α` iff at least one leaf formula is satisfied by `α`. -/
theorem ipzTree_sat_iff {k n p : ℕ} {t : BranchTree (KCNF k n)} (ht : IsValidIPZTree p t)
    (α : Fin n → Bool) :
    t.root.Sat α ↔ ∃ ψ ∈ t.leaves, ψ.Sat α := by
  induction t with
  | leaf φ =>
    simp [BranchTree.root, BranchTree.leaves]
  | branch φ l r ihl ihr =>
    obtain ⟨⟨F, _, hl_root, hr_root⟩, hl_val, hr_val⟩ := ht
    simp only [BranchTree.root, BranchTree.leaves, List.mem_append]
    rw [ipz_branching_sound φ F α, ← hl_root, ← hr_root, ihl hl_val, ihr hr_val]
    constructor
    · rintro (⟨ψ, hψ, hsat⟩ | ⟨ψ, hψ, hsat⟩)
      · exact ⟨ψ, Or.inl hψ, hsat⟩
      · exact ⟨ψ, Or.inr hψ, hsat⟩
    · rintro ⟨ψ, hψ | hψ, hsat⟩
      · exact Or.inl ⟨ψ, hψ, hsat⟩
      · exact Or.inr ⟨ψ, hψ, hsat⟩

theorem ipzTree_isSat_iff {k n p : ℕ} {t : BranchTree (KCNF k n)} (ht : IsValidIPZTree p t) :
    t.root.IsSat ↔ ∃ ψ ∈ t.leaves, ψ.IsSat := by
  constructor
  · rintro ⟨α, hα⟩
    obtain ⟨ψ, hψ, hsat⟩ := (ipzTree_sat_iff ht α).mp hα
    exact ⟨ψ, hψ, α, hsat⟩
  · rintro ⟨ψ, hψ, α, hsat⟩
    exact ⟨α, (ipzTree_sat_iff ht α).mpr ⟨ψ, hψ, hsat⟩⟩

/-- Predicate asserting that a branching tree decreases potential `Φ : α → ℕ` by at least `1` on
every left branch and by at least `p` on every right branch. -/
def RespectsDrop {α : Type*} (Φ : α → ℕ) (p : ℕ) : BranchTree α → Prop
  | .leaf _ => True
  | .branch v l r =>
      Φ l.root + 1 ≤ Φ v ∧ Φ r.root + p ≤ Φ v ∧
      RespectsDrop Φ p l ∧ RespectsDrop Φ p r

private lemma choose_add_mono {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    Nat.choose (a₁ + b₁) b₁ ≤ Nat.choose (a₂ + b₂) b₂ := by
  calc Nat.choose (a₁ + b₁) b₁
      ≤ Nat.choose (a₂ + b₁) b₁ := Nat.choose_le_choose b₁ (Nat.add_le_add_right ha b₁)
    _ = Nat.choose (a₂ + b₁) a₂ := by
        rw [Nat.choose_symm_add]
    _ ≤ Nat.choose (a₂ + b₂) a₂ := Nat.choose_le_choose a₂ (Nat.add_le_add_left hb a₂)
    _ = Nat.choose (a₂ + b₂) b₂ := by
        rw [Nat.choose_symm_add]

/-- **Asymmetric IPZ Sparsification Tree Leaf Bound (`[PROVED]`)**:
If every left branch reduces potential `Φ` by at least `1` and every right branch reduces `Φ` by
at least `p ≥ 1`, then the branching tree has at most `Nat.choose (Φ root + Φ root / p) (Φ root / p)`
leaves (matching the asymmetric binomial recurrence of Impagliazzo–Paturi–Zane 2001). -/
theorem sparsification_tree_leaves {α : Type*} (Φ : α → ℕ) {p : ℕ} (hp : 1 ≤ p)
    (t : BranchTree α) (hdrop : RespectsDrop Φ p t) :
    t.leafCount ≤ Nat.choose (Φ t.root + Φ t.root / p) (Φ t.root / p) := by
  induction t with
  | leaf v =>
    simp only [BranchTree.leafCount, BranchTree.root]
    exact Nat.choose_pos (Nat.le_add_left (Φ v / p) (Φ v))
  | branch v l r ihl ihr =>
    obtain ⟨hl_drop, hr_drop, hl_rec, hr_rec⟩ := hdrop
    simp only [BranchTree.leafCount, BranchTree.root]
    set m := Φ v
    set mL := Φ l.root
    set mR := Φ r.root
    have hm_pos : 1 ≤ m := by omega
    have hmp_pos : 1 ≤ m / p := by
      have hp_le_m : p ≤ m := by omega
      exact Nat.div_pos hp_le_m (by omega)
    have hL_a : mL ≤ m - 1 := by omega
    have hL_b : mL / p ≤ m / p := Nat.div_le_div_right (by omega)
    have hR_a : mR ≤ m := by omega
    have hR_b : mR / p ≤ m / p - 1 := by
      have h1 : mR ≤ m - p := by omega
      have h2 : mR / p ≤ (m - p) / p := Nat.div_le_div_right h1
      have h3 : (m - p) / p = m / p - 1 := by
        have hp_le_m : p ≤ m := by omega
        have hpos : 0 < p := by omega
        have heq : m - p + p = m := Nat.sub_add_cancel hp_le_m
        have hdiv := Nat.add_div_right (m - p) hpos
        rw [heq] at hdiv
        omega
      omega
    have hL_le : l.leafCount ≤ Nat.choose ((m - 1) + m / p) (m / p) :=
      le_trans (ihl hl_rec) (choose_add_mono hL_a hL_b)
    have hR_le : r.leafCount ≤ Nat.choose (m + (m / p - 1)) (m / p - 1) :=
      le_trans (ihr hr_rec) (choose_add_mono hR_a hR_b)
    set A := m - 1
    set B := m / p - 1
    have hmp_eq : m / p = B + 1 := by omega
    have hL' : l.leafCount ≤ Nat.choose (A + B + 1) (B + 1) := by
      have h1 : (m - 1) + m / p = A + B + 1 := by omega
      rwa [h1, hmp_eq] at hL_le
    have hR' : r.leafCount ≤ Nat.choose (A + B + 1) B := by
      have h1 : m + (m / p - 1) = A + B + 1 := by omega
      rwa [h1] at hR_le
    have hpascal :
        Nat.choose (A + B + 1) B + Nat.choose (A + B + 1) (B + 1) =
          Nat.choose (A + B + 2) (B + 1) :=
      (Nat.choose_succ_succ (A + B + 1) B).symm
    have htarget : m + m / p = A + B + 2 := by omega
    rw [htarget, hmp_eq]
    omega

/-- Direct `KCNF` instantiation (`[PROVED]`): any valid IPZ flower-branching tree whose flowers
each contain at least `p ≥ 2` clauses has at most
`Nat.choose (clauseIncidence root + clauseIncidence root / p) (clauseIncidence root / p)` leaves. -/
theorem ipzTree_leaves_le_choose {k n p : ℕ} (hp : 2 ≤ p)
    (t : BranchTree (KCNF k n)) (ht : IsValidIPZTree p t) :
    t.leafCount ≤
      Nat.choose (clauseIncidence t.root + clauseIncidence t.root / p)
        (clauseIncidence t.root / p) := by
  refine sparsification_tree_leaves clauseIncidence (by omega) t ?_
  induction t with
  | leaf _ => trivial
  | branch φ l r ihl ihr =>
    obtain ⟨⟨F, hFp, hl_root, hr_root⟩, hl_val, hr_val⟩ := ht
    have hcore_pos : 1 ≤ F.core.card := Finset.one_le_card.mpr F.core_nonempty
    have hL_drop : clauseIncidence l.root + 1 ≤ clauseIncidence φ := by
      rw [hl_root]
      have h1 := ipzCoreBranch_incidence_le φ F
      have h2 : 1 ≤ (F.clauses.card - 1) * F.core.card :=
        Nat.mul_pos (by omega) (by omega)
      omega
    have hR_drop : clauseIncidence r.root + p ≤ clauseIncidence φ := by
      rw [hr_root]
      have h1 := ipzPetalBranch_incidence_le φ F
      have h2 : p ≤ F.clauses.card * F.core.card := by
        calc p ≤ F.clauses.card := hFp
          _ = F.clauses.card * 1 := (Nat.mul_one _).symm
          _ ≤ F.clauses.card * F.core.card := Nat.mul_le_mul_left _ hcore_pos
      omega
    exact ⟨hL_drop, hR_drop, ihl hl_val, ihr hr_val⟩

end IPZSparsification

/-! ## Part 6: Concrete Non-Trivial Expressivity Witnesses (`n = 4, m = 3`) -/

section ConcreteWitnesses

/-- Concrete satisfiable `n = 4, m = 3` 2-CNF formula crossing the left/right variable cut:
`(x₀ ∨ x₂) ∧ (¬x₁ ∨ x₃) ∧ (x₁ ∨ ¬x₂)`. -/
def witnessSatCNF : KCNF 2 4 where
  clauses :=
    [ {⟨0, true⟩, ⟨2, true⟩},
      {⟨1, false⟩, ⟨3, true⟩},
      {⟨1, true⟩, ⟨2, false⟩} ]
  width_le := by
    intro C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl <;> decide

/-- `witnessSatCNF` is satisfiable (e.g., by the all-`true` assignment). -/
theorem witnessSatCNF_isSat : witnessSatCNF.IsSat := by
  refine ⟨fun _ => true, ?_⟩
  intro C hC
  simp only [witnessSatCNF, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl
  · exact ⟨⟨0, true⟩, by simp, rfl⟩
  · exact ⟨⟨3, true⟩, by simp, rfl⟩
  · exact ⟨⟨1, true⟩, by simp, rfl⟩

/-- `cnfToOV witnessSatCNF` is a concrete `OVInstance 4 3` with an explicit orthogonal pair
`(i = 3, j = 3)` (corresponding to `x₀ = x₁ = x₂ = x₃ = true`). -/
theorem witnessSatCNF_ov_orth : HasOrthogonalPair (cnfToOV witnessSatCNF) :=
  (cnfToOV_iff witnessSatCNF).mp witnessSatCNF_isSat

/-- Explicit orthogonal pair witness `(3, 3)` in `cnfToOV witnessSatCNF : OVInstance 4 3`. -/
theorem witnessSatCNF_ov_pair_3_3 :
    ∀ c : Fin 3, ¬ ((cnfToOV witnessSatCNF).A 3 c = true ∧ (cnfToOV witnessSatCNF).B 3 c = true) := by
  intro c
  fin_cases c <;> decide

/-- The Roditty–Vassilevska Williams graph of `cnfToOV witnessSatCNF` has exact distance `3`
between `left 3` and `right 3`, hence diameter `3` (not `≤ 2`). -/
theorem witnessSatCNF_diam_three :
    HasDiamLe (ovDiameterGraph (cnfToOV witnessSatCNF)) 3 ∧
      ¬ HasDiamLe (ovDiameterGraph (cnfToOV witnessSatCNF)) 2 ∧
      (ovDiameterGraph (cnfToOV witnessSatCNF)).edist (.left 3) (.right 3) = 3 := by
  refine ⟨ovDiameterGraph_diam_le_three _, ?_, ?_⟩
  · rw [ovDiameterGraph_diam_iff, not_not]
    exact witnessSatCNF_ov_orth
  · exact ovDiameterGraph_edist_eq_three_of_orth (cnfToOV witnessSatCNF) witnessSatCNF_ov_pair_3_3

/-- Concrete unsatisfiable `n = 4, m = 3` 2-CNF formula crossing the left/right variable cut:
`(x₀) ∧ (¬x₀ ∨ x₂) ∧ (¬x₂)`. -/
def witnessUnsatCNF : KCNF 2 4 where
  clauses :=
    [ {⟨0, true⟩},
      {⟨0, false⟩, ⟨2, true⟩},
      {⟨2, false⟩} ]
  width_le := by
    intro C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl <;> decide

/-- `witnessUnsatCNF` is unsatisfiable. -/
theorem witnessUnsatCNF_not_isSat : ¬ witnessUnsatCNF.IsSat := by
  rintro ⟨α, hα⟩
  have h0 : Clause.Sat α {⟨0, true⟩} := hα _ (by simp [witnessUnsatCNF])
  have h1 : Clause.Sat α {⟨0, false⟩, ⟨2, true⟩} := hα _ (by simp [witnessUnsatCNF])
  have h2 : Clause.Sat α {⟨2, false⟩} := hα _ (by simp [witnessUnsatCNF])
  obtain ⟨ℓ₀, hℓ₀, hs₀⟩ := h0
  simp only [Finset.mem_singleton] at hℓ₀
  subst hℓ₀
  obtain ⟨ℓ₂, hℓ₂, hs₂⟩ := h2
  simp only [Finset.mem_singleton] at hℓ₂
  subst hℓ₂
  obtain ⟨ℓ₁, hℓ₁, hs₁⟩ := h1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ₁
  rcases hℓ₁ with rfl | rfl
  · simp [Lit.Sat] at hs₀ hs₁
    rw [hs₀] at hs₁
    exact Bool.noConfusion hs₁
  · simp [Lit.Sat] at hs₂ hs₁
    rw [hs₂] at hs₁
    exact Bool.noConfusion hs₁

/-- `cnfToOV witnessUnsatCNF : OVInstance 4 3` has no orthogonal pair, and its
Roditty–Vassilevska Williams graph has exact diameter `2` (diameter `≤ 2` and not `≤ 1`). -/
theorem witnessUnsatCNF_ov_and_diam_two :
    ¬ HasOrthogonalPair (cnfToOV witnessUnsatCNF) ∧
      HasDiamLe (ovDiameterGraph (cnfToOV witnessUnsatCNF)) 2 ∧
      ¬ HasDiamLe (ovDiameterGraph (cnfToOV witnessUnsatCNF)) 1 := by
  have hno : ¬ HasOrthogonalPair (cnfToOV witnessUnsatCNF) := by
    rw [← cnfToOV_iff]
    exact witnessUnsatCNF_not_isSat
  refine ⟨hno, (ovDiameterGraph_diam_iff _).mpr hno, ?_⟩
  intro h1
  have hle := h1 (.left 0) (.right 0)
  simp only [Nat.cast_one] at hle
  rw [SimpleGraph.edist_le_one_iff_adj_or_eq] at hle
  simp [ovDiameterGraph, ovDiameterAdj] at hle

/-- Concrete `n = 4, m = 3` 2-CNF formula containing a 3-petal flower with core `{x₀}` and
pairwise disjoint petals `{x₁}, {x₂}, {x₃}`: `(x₀ ∨ x₁) ∧ (x₀ ∨ x₂) ∧ (x₀ ∨ x₃)`. -/
def witnessFlowerCNF : KCNF 2 4 where
  clauses :=
    [ {⟨0, true⟩, ⟨1, true⟩},
      {⟨0, true⟩, ⟨2, true⟩},
      {⟨0, true⟩, ⟨3, true⟩} ]
  width_le := by
    intro C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl <;> decide

/-- Explicit 3-clause flower inside `witnessFlowerCNF` with core `{x₀}` and pairwise disjoint
petals `{x₁}, {x₂}, {x₃}`. -/
def witnessFlower : Flower witnessFlowerCNF where
  core := {⟨0, true⟩}
  core_nonempty := ⟨⟨0, true⟩, by simp⟩
  clauses :=
    { {⟨0, true⟩, ⟨1, true⟩},
      {⟨0, true⟩, ⟨2, true⟩},
      {⟨0, true⟩, ⟨3, true⟩} }
  clauses_nonempty := ⟨{⟨0, true⟩, ⟨1, true⟩}, by simp⟩
  sub_formula := by
    intro C hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl <;> simp [witnessFlowerCNF]
  core_subset := by
    intro C hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl <;> decide
  petals_disjoint := by
    intro C₁ hC₁ C₂ hC₂ hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC₁ hC₂
    rcases hC₁ with rfl | rfl | rfl <;> rcases hC₂ with rfl | rfl | rfl
    · exact absurd rfl hne
    · decide
    · decide
    · decide
    · exact absurd rfl hne
    · decide
    · decide
    · decide
    · exact absurd rfl hne

/-- Concrete verification of the IPZ flower-branching incidence drop (`6 → 1` on core branch,
`6 → 3` on petal branch). -/
theorem witnessFlower_incidence :
    clauseIncidence witnessFlowerCNF = 6 ∧
      clauseIncidence (ipzCoreBranch witnessFlowerCNF witnessFlower) = 1 ∧
      clauseIncidence (ipzPetalBranch witnessFlowerCNF witnessFlower) = 3 := by
  decide

end ConcreteWitnesses

end ComplexityTheory.FineGrainedComplexity
