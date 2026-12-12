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

public import LeanComplexity.PCPTheorem
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hardness of Approximation & Gap-Preserving Reductions

This module formalizes the foundational mathematical machinery of hardness of approximation,
gap-preserving reductions, probabilistic and combinatorial approximation upper bounds, and
classical inapproximability reductions, building directly on `LeanComplexity.PCPTheorem`.

All results are labeled with their epistemic status (`[PROVED]` for unconditional mathematical
theorems; `[CONDITIONAL]` for implications conditioned on hardness of a gap problem or decision
problem). No assumptions about `P ≠ NP` are made or claimed.

## Main Components

1. **Gap Optimization & Approximation Framework**:
   - `MaxOptInstance`, `MinOptInstance`, `IsMaxAlphaApprox`, `IsMinAlphaApprox`,
     `MaxApproxAlg`, `MinApproxAlg`.
   - `GapProblem`, `DecidesGap`, `GapPreservingReduction`, and composition/pullback lemmas.
   - `[PROVED]` `decidesGap_of_maxApproxAlg` / `no_max_approx_of_gap_hard`: Any `α`-approximation
     for a maximization problem with `α > s / c` decides the `(c, s)`-gap problem.
   - `[PROVED]` `decidesGap_of_minApproxAlg` / `no_min_approx_of_gap_hard`: Any `α`-approximation
     for a minimization problem with `α < s / c` decides the `(c, s)`-gap problem.

2. **MAX-3SAT & MAX-3LIN (Upper Bounds & Håstad 2001 `7/8` Gap Reduction)**:
   - Explicit `CNF3Formula n` (3-clauses with pairwise distinct variables) and `Lin3System n`
     (`ZMod 2` 3-variable linear equations with pairwise distinct variables).
   - `[PROVED]` `max3sat_seven_eighths_exists`: Every `CNF3Formula` has an assignment satisfying
     at least `7 / 8` of its clauses (via exact double-counting over `2^n` assignments).
   - `[PROVED]` `max3lin_half_exists`: Every `Lin3System` has an assignment satisfying at least
     `1 / 2` of its equations.
   - `[PROVED]` `lin3ToCnf3_satCount` & `gap3lin_to_gap3sat`: Håstad's exact 4-clause reduction
     `lin3ToCnf3` satisfies `cnf3SatCount (lin3ToCnf3 L) a = 3 * |L| + lin3SatCount L (zmod2 ∘ a)`
     for every assignment `a`, reducing `Gap-3LIN(1 - ε, 1/2 + ε)` deterministically to
     `Gap-3SAT(1 - ε/4, 7/8 + ε/4)`.

3. **FGLSS Reduction & Clique Gap Amplification (Feige–Goldwasser–Lovász–Safra–Szegedy 1996)**:
   - Graph invariants `cliqueNum`, `indepNum`, `vertexCoverNum` on Mathlib's `SimpleGraph`.
   - `fglssGraph` constructed directly from `PCPTheorem.ConstraintGraph V Alph`.
   - `[PROVED]` `fglss_cliqueNum_eq`: Exact equality `cliqueNum (fglssGraph G) = optSatCount G`
     (handling arbitrary parallel edges and self-loops).
   - `[PROVED]` `fglss_gap_of_reducesToGap2CSP`: Connects `PCPTheorem.ReducesToGap2CSP` directly
     to constant-factor clique gaps.
   - `[PROVED]` `cliqueNum_lexProd`, `cliqueNum_lexPow`, `clique_gap_amplification`: Lexicographic
     graph product satisfies `cliqueNum (lexProd G H) = cliqueNum G * cliqueNum H` and
     `cliqueNum (lexPow G k) = (cliqueNum G) ^ k`, amplifying any constant clique gap `(c, s)`
     (`0 < s < c`) to ratio `(s / c) ^ k → 0`.

4. **Vertex Cover, Independent Set, MAX-CUT & General TSP**:
   - `[PROVED]` `indepNum_add_vertexCoverNum`: Gallai duality
     `indepNum G + vertexCoverNum G = Fintype.card V`.
   - `[PROVED]` `indepNum_cnf3ToIndepGraph` & `vertexCoverNum_cnf3ToIndepGraph`: Standard
     clause-triple conflict graph gives `indepNum (cnf3ToIndepGraph φ) = cnf3OptSatCount φ` and
     `vertexCoverNum (cnf3ToIndepGraph φ) = 3 * |φ| - cnf3OptSatCount φ`, preserving explicit
     constant gaps (`gap3sat_to_gapIndepSet`, `gap3sat_to_gapVertexCover`).
   - `[PROVED]` `vertexCover_two_approx_of_maximal_matching`: Endpoints of any maximal matching
     form a vertex cover of size `2 * |M| ≤ 2 * vertexCoverNum G`.
   - `[PROVED]` `maxCut_half_probabilistic`, `maxCut_half_of_local_opt`, and
     `maxCut_half_exists`: Every finite graph has a cut crossing at least half of
     all edges (directed and unordered), proved both by exact probabilistic averaging and by
     1-flip local-search optimality.
   - `[PROVED]` `tsp_gap_of_hamCycle` & `[CONDITIONAL]` `no_tsp_approx_of_hamCycle_hard`:
     For any `α ≥ 1` and `n ≥ 3`, reducing Hamiltonian Cycle via `{1, α * n + 1}` edge weights
     rules out any `α`-approximation for General TSP whenever Hamiltonian Cycle is hard.

5. **Concrete Expressivity Witnesses**:
   - Verified finite witnesses for `lin3ToCnf3` (simultaneous `1/2` and `7/8` tightness),
     `fglssGraph`, `lexProd`/`lexPow`, `vertexCover_two_approx_of_maximal_matching` (tight
     factor `2`), `maxCut_half_exists`, and `tsp_gap_of_hamCycle`.
-/

@[expose] public section

namespace ComplexityTheory.ApproximationHardness

open ComplexityTheory

/-! ## Part 1: Gap Optimization & Approximation Framework -/

section GapFramework

/-- A maximization optimization instance with feasible solutions, real objective value, and
attained maximum `opt`. -/
structure MaxOptInstance where
  Solution : Type
  feasible : Solution → Prop
  value : Solution → ℝ
  opt : ℝ
  opt_achieved : ∃ s : Solution, feasible s ∧ value s = opt
  value_le_opt : ∀ s : Solution, feasible s → value s ≤ opt

/-- A minimization optimization instance with feasible solutions, real objective value, and
attained minimum `opt`. -/
structure MinOptInstance where
  Solution : Type
  feasible : Solution → Prop
  value : Solution → ℝ
  opt : ℝ
  opt_achieved : ∃ s : Solution, feasible s ∧ value s = opt
  opt_le_value : ∀ s : Solution, feasible s → opt ≤ value s

/-- A feasible solution `s` is an `α`-approximation for a maximization instance if
`value s ≥ α * opt`. -/
def IsMaxAlphaApprox (I : MaxOptInstance) (α : ℝ) (s : I.Solution) : Prop :=
  I.feasible s ∧ α * I.opt ≤ I.value s

/-- A feasible solution `s` is an `α`-approximation for a minimization instance if
`value s ≤ α * opt`. -/
def IsMinAlphaApprox (I : MinOptInstance) (α : ℝ) (s : I.Solution) : Prop :=
  I.feasible s ∧ I.value s ≤ α * I.opt

/-- An algorithm `A` is an `α`-approximation algorithm for a family of maximization instances `P`. -/
def MaxApproxAlg {Inst : Type*} (P : Inst → MaxOptInstance) (α : ℝ)
    (A : (x : Inst) → (P x).Solution) : Prop :=
  ∀ x : Inst, IsMaxAlphaApprox (P x) α (A x)

/-- An algorithm `A` is an `α`-approximation algorithm for a family of minimization instances `P`. -/
def MinApproxAlg {Inst : Type*} (P : Inst → MinOptInstance) (α : ℝ)
    (A : (x : Inst) → (P x).Solution) : Prop :=
  ∀ x : Inst, IsMinAlphaApprox (P x) α (A x)

/-- A promise / gap decision problem consisting of disjoint YES and NO instance sets. -/
structure GapProblem (Inst : Type*) where
  yesSet : Inst → Prop
  noSet : Inst → Prop
  disjoint : ∀ x : Inst, ¬ (yesSet x ∧ noSet x)

/-- A Boolean decider `D` solves a `GapProblem` if it accepts all YES instances and rejects all
NO instances. -/
def DecidesGap {Inst : Type*} (G : GapProblem Inst) (D : Inst → Bool) : Prop :=
  (∀ x, G.yesSet x → D x = true) ∧ (∀ x, G.noSet x → D x = false)

/-- A map `f : Inst₁ → Inst₂` is a gap-preserving reduction from `G₁` to `G₂` if it maps YES
instances to YES instances and NO instances to NO instances. -/
def GapPreservingReduction {Inst₁ Inst₂ : Type*}
    (G₁ : GapProblem Inst₁) (G₂ : GapProblem Inst₂) (f : Inst₁ → Inst₂) : Prop :=
  (∀ x, G₁.yesSet x → G₂.yesSet (f x)) ∧ (∀ x, G₁.noSet x → G₂.noSet (f x))

/-- `[PROVED]` Gap-preserving reductions compose. -/
theorem GapPreservingReduction.comp {Inst₁ Inst₂ Inst₃ : Type*}
    {G₁ : GapProblem Inst₁} {G₂ : GapProblem Inst₂} {G₃ : GapProblem Inst₃}
    {f : Inst₁ → Inst₂} {g : Inst₂ → Inst₃}
    (hf : GapPreservingReduction G₁ G₂ f) (hg : GapPreservingReduction G₂ G₃ g) :
    GapPreservingReduction G₁ G₃ (g ∘ f) :=
  ⟨fun x hx => hg.1 (f x) (hf.1 x hx), fun x hx => hg.2 (f x) (hf.2 x hx)⟩

/-- `[PROVED]` Pulling back a decider along a gap-preserving reduction decides the source gap
problem. -/
theorem DecidesGap.pullback {Inst₁ Inst₂ : Type*}
    {G₁ : GapProblem Inst₁} {G₂ : GapProblem Inst₂}
    {f : Inst₁ → Inst₂} {D : Inst₂ → Bool}
    (hf : GapPreservingReduction G₁ G₂ f) (hD : DecidesGap G₂ D) :
    DecidesGap G₁ (D ∘ f) :=
  ⟨fun x hx => hD.1 (f x) (hf.1 x hx), fun x hx => hD.2 (f x) (hf.2 x hx)⟩

/-- Canonical `(c, s)`-gap problem for a maximization problem `P` with thresholds `s x < c x`. -/
def maxGapProblem {Inst : Type*} (P : Inst → MaxOptInstance)
    (c s : Inst → ℝ) (hcs : ∀ x, s x < c x) : GapProblem Inst where
  yesSet x := c x ≤ (P x).opt
  noSet x := (P x).opt ≤ s x
  disjoint x h := not_lt_of_ge (le_trans h.1 h.2) (hcs x)

/-- Canonical `(c, s)`-gap problem for a minimization problem `P` with thresholds `c x < s x`. -/
def minGapProblem {Inst : Type*} (P : Inst → MinOptInstance)
    (c s : Inst → ℝ) (hcs : ∀ x, c x < s x) : GapProblem Inst where
  yesSet x := (P x).opt ≤ c x
  noSet x := s x ≤ (P x).opt
  disjoint x h := not_lt_of_ge (le_trans h.2 h.1) (hcs x)

/-- `[PROVED]` Any `α`-approximation algorithm for a maximization problem with `0 ≤ α` and
`s x / c x < α` (for `0 < c x`) yields a decider for `maxGapProblem P c s` via thresholding
the returned solution value at `s x`. -/
theorem decidesGap_of_maxApproxAlg {Inst : Type*} (P : Inst → MaxOptInstance)
    (c s : Inst → ℝ) (hc : ∀ x, 0 < c x) (hcs : ∀ x, s x < c x)
    (α : ℝ) (hα0 : 0 ≤ α) (hα : ∀ x, s x / c x < α)
    (A : (x : Inst) → (P x).Solution) (hA : MaxApproxAlg P α A) :
    letI := Classical.decPred (fun x : Inst => s x < (P x).value (A x))
    DecidesGap (maxGapProblem P c s hcs) (fun x => decide (s x < (P x).value (A x))) := by
  classical
  constructor
  · intro x hx
    rw [decide_eq_true_eq]
    have h1 : α * (P x).opt ≤ (P x).value (A x) := (hA x).2
    have h2 : α * c x ≤ α * (P x).opt := mul_le_mul_of_nonneg_left hx hα0
    have h3 : s x < α * c x := (div_lt_iff₀ (hc x)).mp (hα x)
    linarith
  · intro x hx
    rw [decide_eq_false_iff_not]
    have hfeas : (P x).value (A x) ≤ (P x).opt := (P x).value_le_opt (A x) (hA x).1
    exact not_lt_of_ge (le_trans hfeas hx)

/-- `[PROVED]` Fundamental maximization inapproximability bridge: if the threshold decider
induced by `A` cannot decide `maxGapProblem P c s`, then `A` cannot be an `α`-approximation
algorithm for any `0 ≤ α` with `s / c < α`. -/
theorem no_max_approx_of_gap_hard {Inst : Type*} (P : Inst → MaxOptInstance)
    (c s : Inst → ℝ) (hc : ∀ x, 0 < c x) (hcs : ∀ x, s x < c x)
    (α : ℝ) (hα0 : 0 ≤ α) (hα : ∀ x, s x / c x < α)
    (A : (x : Inst) → (P x).Solution)
    (hhard : letI := Classical.decPred (fun x : Inst => s x < (P x).value (A x))
      ¬ DecidesGap (maxGapProblem P c s hcs) (fun x => decide (s x < (P x).value (A x)))) :
    ¬ MaxApproxAlg P α A := by
  intro hA
  exact hhard (decidesGap_of_maxApproxAlg P c s hc hcs α hα0 hα A hA)

/-- `[PROVED]` Any `α`-approximation algorithm for a minimization problem with `0 ≤ α` and
`α < s x / c x` (for `0 < c x`) yields a decider for `minGapProblem P c s` via thresholding
the returned solution value at `s x`. -/
theorem decidesGap_of_minApproxAlg {Inst : Type*} (P : Inst → MinOptInstance)
    (c s : Inst → ℝ) (hc : ∀ x, 0 < c x) (hcs : ∀ x, c x < s x)
    (α : ℝ) (hα0 : 0 ≤ α) (hα : ∀ x, α < s x / c x)
    (A : (x : Inst) → (P x).Solution) (hA : MinApproxAlg P α A) :
    letI := Classical.decPred (fun x : Inst => (P x).value (A x) < s x)
    DecidesGap (minGapProblem P c s hcs) (fun x => decide ((P x).value (A x) < s x)) := by
  classical
  constructor
  · intro x hx
    rw [decide_eq_true_eq]
    have h1 : (P x).value (A x) ≤ α * (P x).opt := (hA x).2
    have h2 : α * (P x).opt ≤ α * c x := mul_le_mul_of_nonneg_left hx hα0
    have h3 : α * c x < s x := (lt_div_iff₀ (hc x)).mp (hα x)
    linarith
  · intro x hx
    rw [decide_eq_false_iff_not]
    have hfeas : (P x).opt ≤ (P x).value (A x) := (P x).opt_le_value (A x) (hA x).1
    exact not_lt_of_ge (le_trans hx hfeas)

/-- `[PROVED]` Fundamental minimization inapproximability bridge: if the induced threshold
decider cannot decide `minGapProblem P c s`, then `A` cannot be an `α`-approximation algorithm
for any `0 ≤ α < s / c`. -/
theorem no_min_approx_of_gap_hard {Inst : Type*} (P : Inst → MinOptInstance)
    (c s : Inst → ℝ) (hc : ∀ x, 0 < c x) (hcs : ∀ x, c x < s x)
    (α : ℝ) (hα0 : 0 ≤ α) (hα : ∀ x, α < s x / c x)
    (A : (x : Inst) → (P x).Solution)
    (hhard : letI := Classical.decPred (fun x : Inst => (P x).value (A x) < s x)
      ¬ DecidesGap (minGapProblem P c s hcs) (fun x => decide ((P x).value (A x) < s x))) :
    ¬ MinApproxAlg P α A := by
  intro hA
  exact hhard (decidesGap_of_minApproxAlg P c s hc hcs α hα0 hα A hA)

end GapFramework

/-! ## Part 2: MAX-3SAT & MAX-3LIN (Upper Bounds & Håstad 2001 `7/8` Gap Reduction) -/

section Max3SatAndMax3Lin

/-- A Boolean literal over `n` variables (`neg = false` is `x_v`, `neg = true` is `¬ x_v`). -/
structure Literal (n : ℕ) where
  var : Fin n
  neg : Bool
  deriving DecidableEq

/-- Evaluate a literal under a Boolean assignment `a : Fin n → Bool`. -/
def Literal.eval {n : ℕ} (l : Literal n) (a : Fin n → Bool) : Bool :=
  if l.neg then !(a l.var) else a l.var

lemma Literal.eval_eq_false_iff {n : ℕ} (l : Literal n) (a : Fin n → Bool) :
    l.eval a = false ↔ a l.var = l.neg := by
  unfold Literal.eval
  cases h1 : l.neg <;> cases h2 : a l.var <;> simp

lemma Literal.eval_eq_true_iff {n : ℕ} (l : Literal n) (a : Fin n → Bool) :
    l.eval a = true ↔ a l.var = !l.neg := by
  unfold Literal.eval
  cases h1 : l.neg <;> cases h2 : a l.var <;> simp

/-- A 3-CNF clause with three literals on pairwise distinct variables. -/
structure Clause3 (n : ℕ) where
  l1 : Literal n
  l2 : Literal n
  l3 : Literal n
  h12 : l1.var ≠ l2.var
  h13 : l1.var ≠ l3.var
  h23 : l2.var ≠ l3.var

/-- Access the `p`-th literal (`p : Fin 3`) of a 3-clause. -/
def Clause3.lit {n : ℕ} (c : Clause3 n) : Fin 3 → Literal n
  | ⟨0, _⟩ => c.l1
  | ⟨1, _⟩ => c.l2
  | ⟨2, _⟩ => c.l3

/-- Evaluate a 3-clause under a Boolean assignment. -/
def Clause3.eval {n : ℕ} (c : Clause3 n) (a : Fin n → Bool) : Bool :=
  c.l1.eval a || c.l2.eval a || c.l3.eval a

lemma Clause3.eval_eq_false_iff {n : ℕ} (c : Clause3 n) (a : Fin n → Bool) :
    c.eval a = false ↔ a c.l1.var = c.l1.neg ∧ a c.l2.var = c.l2.neg ∧ a c.l3.var = c.l3.neg := by
  unfold Clause3.eval
  simp only [Bool.or_eq_false_iff, Literal.eval_eq_false_iff, and_assoc]

lemma Clause3.eval_eq_true_iff {n : ℕ} (c : Clause3 n) (a : Fin n → Bool) :
    c.eval a = true ↔ ∃ p : Fin 3, (c.lit p).eval a = true := by
  constructor
  · intro h
    unfold Clause3.eval at h
    rcases Bool.or_eq_true_iff.mp h with h12 | h3
    · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
      · exact ⟨⟨0, by decide⟩, h1⟩
      · exact ⟨⟨1, by decide⟩, h2⟩
    · exact ⟨⟨2, by decide⟩, h3⟩
  · rintro ⟨p, hp⟩
    unfold Clause3.eval
    fin_cases p <;> simp [Clause3.lit] at hp <;> simp [hp]

/-- A 3-CNF formula over `n` variables is a list of 3-clauses with distinct variables per clause. -/
abbrev CNF3Formula (n : ℕ) := List (Clause3 n)

/-- Number of clauses of `φ` satisfied by assignment `a`. -/
def cnf3SatCount {n : ℕ} (φ : CNF3Formula n) (a : Fin n → Bool) : ℕ :=
  (φ.filter (fun c => c.eval a)).length

lemma cnf3SatCount_nil {n : ℕ} (a : Fin n → Bool) : cnf3SatCount ([] : CNF3Formula n) a = 0 := rfl

lemma cnf3SatCount_cons {n : ℕ} (c : Clause3 n) (φ : CNF3Formula n) (a : Fin n → Bool) :
    cnf3SatCount (c :: φ) a = (if c.eval a = true then 1 else 0) + cnf3SatCount φ a := by
  unfold cnf3SatCount
  cases hc : c.eval a <;> simp [hc]
  omega

lemma cnf3SatCount_append {n : ℕ} (φ₁ φ₂ : CNF3Formula n) (a : Fin n → Bool) :
    cnf3SatCount (φ₁ ++ φ₂) a = cnf3SatCount φ₁ a + cnf3SatCount φ₂ a := by
  unfold cnf3SatCount
  rw [List.filter_append, List.length_append]

lemma cnf3SatCount_le_length {n : ℕ} (φ : CNF3Formula n) (a : Fin n → Bool) :
    cnf3SatCount φ a ≤ φ.length :=
  List.length_filter_le _ _

/-- Equivalent Finset-index characterization of `cnf3SatCount`. -/
lemma cnf3SatCount_eq_card_fin {n : ℕ} (φ : CNF3Formula n) (a : Fin n → Bool) :
    cnf3SatCount φ a =
    (Finset.univ.filter (fun i : Fin φ.length => (φ[i]).eval a = true)).card := by
  induction φ with
  | nil =>
    simp [cnf3SatCount_nil]
  | cons c rest ih =>
    rw [cnf3SatCount_cons, ih]
    have hsplit :
        (Finset.univ.filter (fun i : Fin (rest.length + 1) => ((c :: rest)[i]).eval a = true)).card =
        (if c.eval a = true then 1 else 0) +
        (Finset.univ.filter (fun j : Fin rest.length => (rest[j]).eval a = true)).card := by
      have hsum : ∀ {m : ℕ} (p : Fin m → Prop) [DecidablePred p],
          (Finset.univ.filter p).card = ∑ i : Fin m, if p i then 1 else 0 := by
        intro m p _
        simp [Finset.sum_boole]
      rw [hsum, Fin.sum_univ_succ, hsum]
      rfl
    exact hsplit.symm

/-- Maximum number of satisfiable clauses in `φ`. -/
def cnf3OptSatCount {n : ℕ} (φ : CNF3Formula n) : ℕ :=
  Finset.univ.sup (fun a : Fin n → Bool => cnf3SatCount φ a)

lemma cnf3SatCount_le_opt {n : ℕ} (φ : CNF3Formula n) (a : Fin n → Bool) :
    cnf3SatCount φ a ≤ cnf3OptSatCount φ :=
  Finset.le_sup (f := fun a : Fin n → Bool => cnf3SatCount φ a) (Finset.mem_univ a)

lemma exists_cnf3_opt_assign {n : ℕ} (φ : CNF3Formula n) :
    ∃ a : Fin n → Bool, cnf3SatCount φ a = cnf3OptSatCount φ := by
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ
    (fun a : Fin n → Bool => cnf3SatCount φ a) Finset.univ_nonempty
  refine ⟨a, le_antisymm (cnf3SatCount_le_opt φ a) ?_⟩
  unfold cnf3OptSatCount
  rw [Finset.sup_le_iff]
  intro b _
  exact ha b (Finset.mem_univ b)

lemma cnf3OptSatCount_le_length {n : ℕ} (φ : CNF3Formula n) :
    cnf3OptSatCount φ ≤ φ.length := by
  obtain ⟨a, ha⟩ := exists_cnf3_opt_assign φ
  rw [← ha]
  exact cnf3SatCount_le_length φ a

/-- Optimal fraction of satisfiable clauses of `φ` (defined as `1` if `φ` is empty). -/
noncomputable def cnf3OptVal {n : ℕ} (φ : CNF3Formula n) : ℝ :=
  if φ.length = 0 then 1 else (cnf3OptSatCount φ : ℝ) / (φ.length : ℝ)

/-- A 3-LIN equation `x_i + x_j + x_k = rhs` over `ZMod 2` with pairwise distinct indices. -/
structure Lin3Eq (n : ℕ) where
  i : Fin n
  j : Fin n
  k : Fin n
  rhs : ZMod 2
  hij : i ≠ j
  hik : i ≠ k
  hjk : j ≠ k

/-- Evaluate a 3-LIN equation under `x : Fin n → ZMod 2`. -/
def Lin3Eq.eval {n : ℕ} (e : Lin3Eq n) (x : Fin n → ZMod 2) : Bool :=
  decide (x e.i + x e.j + x e.k = e.rhs)

/-- A system of 3-LIN equations over `ZMod 2`. -/
abbrev Lin3System (n : ℕ) := List (Lin3Eq n)

/-- Number of equations of `L` satisfied by `x : Fin n → ZMod 2`. -/
def lin3SatCount {n : ℕ} (L : Lin3System n) (x : Fin n → ZMod 2) : ℕ :=
  (L.filter (fun e => e.eval x)).length

lemma lin3SatCount_nil {n : ℕ} (x : Fin n → ZMod 2) : lin3SatCount ([] : Lin3System n) x = 0 := rfl

lemma lin3SatCount_cons {n : ℕ} (e : Lin3Eq n) (L : Lin3System n) (x : Fin n → ZMod 2) :
    lin3SatCount (e :: L) x = (if e.eval x = true then 1 else 0) + lin3SatCount L x := by
  unfold lin3SatCount
  cases he : e.eval x <;> simp [he]
  omega

lemma lin3SatCount_le_length {n : ℕ} (L : Lin3System n) (x : Fin n → ZMod 2) :
    lin3SatCount L x ≤ L.length :=
  List.length_filter_le _ _

/-- Maximum number of satisfiable equations in `L`. -/
def lin3OptSatCount {n : ℕ} (L : Lin3System n) : ℕ :=
  Finset.univ.sup (fun x : Fin n → ZMod 2 => lin3SatCount L x)

lemma lin3SatCount_le_opt {n : ℕ} (L : Lin3System n) (x : Fin n → ZMod 2) :
    lin3SatCount L x ≤ lin3OptSatCount L :=
  Finset.le_sup (f := fun x : Fin n → ZMod 2 => lin3SatCount L x) (Finset.mem_univ x)

lemma exists_lin3_opt_assign {n : ℕ} (L : Lin3System n) :
    ∃ x : Fin n → ZMod 2, lin3SatCount L x = lin3OptSatCount L := by
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ
    (fun x : Fin n → ZMod 2 => lin3SatCount L x) Finset.univ_nonempty
  refine ⟨x, le_antisymm (lin3SatCount_le_opt L x) ?_⟩
  unfold lin3OptSatCount
  rw [Finset.sup_le_iff]
  intro y _
  exact hx y (Finset.mem_univ y)

/-- Optimal fraction of satisfiable equations of `L` (defined as `1` if `L` is empty). -/
noncomputable def lin3OptVal {n : ℕ} (L : Lin3System n) : ℝ :=
  if L.length = 0 then 1 else (lin3OptSatCount L : ℝ) / (L.length : ℝ)

/-! ### Exact Double-Counting & Probabilistic-Method Upper Bounds -/

private lemma card_bool_assign (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by
  simp [Fintype.card_pi]

private lemma card_zmod2_assign (n : ℕ) : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by
  simp [Fintype.card_pi, ZMod.card]

/-- Flipping specified coordinates `{i, j, k}` according to `(b1, b2, b3)` gives an involution on
`Fin n → Bool` witnessing that all 8 fibers of `a ↦ (a i, a j, a k)` have equal cardinality. -/
private def flipTriple {n : ℕ} (i j k : Fin n) (b1 b2 b3 : Bool)
    (a : Fin n → Bool) : Fin n → Bool :=
  fun m =>
    if m = i then xor (a m) b1
    else if m = j then xor (a m) b2
    else if m = k then xor (a m) b3
    else a m

private lemma flipTriple_invol {n : ℕ} (i j k : Fin n) (b1 b2 b3 : Bool)
    (a : Fin n → Bool) :
    flipTriple i j k b1 b2 b3 (flipTriple i j k b1 b2 b3 a) = a := by
  funext m
  unfold flipTriple
  split_ifs <;> cases a m <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

private lemma card_triple_fiber_eq {n : ℕ} (i j k : Fin n)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (b1 b2 b3 : Bool) :
    (Finset.univ.filter (fun a : Fin n → Bool => a i = b1 ∧ a j = b2 ∧ a k = b3)).card =
    (Finset.univ.filter (fun a : Fin n → Bool => a i = false ∧ a j = false ∧ a k = false)).card := by
  refine Finset.card_bij (fun a _ => flipTriple i j k b1 b2 b3 a) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rcases ha with ⟨hi, hj, hk⟩
    unfold flipTriple
    simp only [↓reduceIte, hij.symm, hik.symm, hjk.symm, hi, hj, hk]
    refine ⟨?_, ?_, ?_⟩ <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl
  · intro a₁ _ a₂ _ h
    have h1 := congrArg (flipTriple i j k b1 b2 b3) h
    rwa [flipTriple_invol, flipTriple_invol] at h1
  · intro a ha
    refine ⟨flipTriple i j k b1 b2 b3 a, ?_, flipTriple_invol i j k b1 b2 b3 a⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rcases ha with ⟨hi, hj, hk⟩
    unfold flipTriple
    simp only [↓reduceIte, hij.symm, hik.symm, hjk.symm, hi, hj, hk]
    refine ⟨?_, ?_, ?_⟩ <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

/-- `[PROVED]` Exact fiber count: for any 3 distinct variables `i, j, k` and any target bits
`(b1, b2, b3)`, exactly `1 / 8` of all `2^n` assignments match `(b1, b2, b3)` on `(i, j, k)`. -/
lemma eight_mul_card_triple_fiber {n : ℕ} (i j k : Fin n)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (b1 b2 b3 : Bool) :
    8 * (Finset.univ.filter (fun a : Fin n → Bool => a i = b1 ∧ a j = b2 ∧ a k = b3)).card =
    2 ^ n := by
  let F : Bool × Bool × Bool → Finset (Fin n → Bool) :=
    fun t => Finset.univ.filter (fun a : Fin n → Bool => a i = t.1 ∧ a j = t.2.1 ∧ a k = t.2.2)
  have hpart : (Finset.univ : Finset (Fin n → Bool)).card =
      ∑ t : Bool × Bool × Bool, (F t).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext a
      simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, true_iff]
      exact ⟨(a i, a j, a k), by simp [F]⟩
    · intro t₁ _ t₂ _ hne
      change Disjoint (F t₁) (F t₂)
      rw [Finset.disjoint_left]
      intro a h1 h2
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      apply hne
      ext
      · exact h1.1.symm.trans h2.1
      · exact h1.2.1.symm.trans h2.2.1
      · exact h1.2.2.symm.trans h2.2.2
  have hsum : ∑ t : Bool × Bool × Bool, (F t).card =
      8 * (F (false, false, false)).card := by
    have hconst : ∀ t : Bool × Bool × Bool, (F t).card = (F (false, false, false)).card :=
      fun ⟨x1, x2, x3⟩ => card_triple_fiber_eq i j k hij hik hjk x1 x2 x3
    simp only [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hcard8 : Fintype.card (Bool × Bool × Bool) = 8 := by decide
    rw [hcard8]
  have hfeq : (F (b1, b2, b3)).card = (F (false, false, false)).card :=
    card_triple_fiber_eq i j k hij hik hjk b1 b2 b3
  have hcard_univ : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
    rw [Finset.card_univ, card_bool_assign]
  change 8 * (F (b1, b2, b3)).card = 2 ^ n
  omega

/-- `[PROVED]` Exact counting identity for a single 3-clause: `8` times the number of satisfying
assignments equals `7 * 2^n`. -/
theorem eight_mul_clause3_sat_card {n : ℕ} (c : Clause3 n) :
    8 * (Finset.univ.filter (fun a : Fin n → Bool => c.eval a = true)).card = 7 * 2 ^ n := by
  have hunsat :
      8 * (Finset.univ.filter (fun a : Fin n → Bool => c.eval a = false)).card = 2 ^ n := by
    have heq :
        Finset.univ.filter (fun a : Fin n → Bool => c.eval a = false) =
        Finset.univ.filter (fun a : Fin n → Bool =>
          a c.l1.var = c.l1.neg ∧ a c.l2.var = c.l2.neg ∧ a c.l3.var = c.l3.neg) := by
      ext a
      simp [Clause3.eval_eq_false_iff]
    rw [heq]
    exact eight_mul_card_triple_fiber c.l1.var c.l2.var c.l3.var c.h12 c.h13 c.h23
      c.l1.neg c.l2.neg c.l3.neg
  have hpart := PCPTheorem.card_filter_add_card_filter_not
    (Finset.univ : Finset (Fin n → Bool)) (fun a => c.eval a = true)
  have hnot :
      Finset.univ.filter (fun a : Fin n → Bool => ¬ c.eval a = true) =
      Finset.univ.filter (fun a : Fin n → Bool => c.eval a = false) := by
    ext a
    simp [Bool.not_eq_true]
  rw [hnot, Finset.card_univ, card_bool_assign] at hpart
  omega

/-- `[PROVED]` Exact double-counting identity for `CNF3Formula`:
`8 * ∑ a, cnf3SatCount φ a = 7 * φ.length * 2^n`. -/
theorem eight_mul_sum_cnf3SatCount {n : ℕ} (φ : CNF3Formula n) :
    8 * ∑ a : Fin n → Bool, cnf3SatCount φ a = 7 * φ.length * 2 ^ n := by
  induction φ with
  | nil =>
    simp [cnf3SatCount_nil]
  | cons c rest ih =>
    simp only [cnf3SatCount_cons, Finset.sum_add_distrib, List.length_cons]
    rw [mul_add, ih]
    have hsingle :
        ∑ a : Fin n → Bool, (if c.eval a = true then 1 else 0) =
        (Finset.univ.filter (fun a : Fin n → Bool => c.eval a = true)).card := by
      simp [Finset.sum_boole]
    rw [hsingle, eight_mul_clause3_sat_card c]
    ring

/-- `[PROVED]` Probabilistic-method `7/8`-approximation existence theorem for MAX-3SAT
(exact integer form `7 * φ.length ≤ 8 * cnf3SatCount φ a`). -/
theorem max3sat_seven_eighths_nat {n : ℕ} (φ : CNF3Formula n) :
    ∃ a : Fin n → Bool, 7 * φ.length ≤ 8 * cnf3SatCount φ a := by
  by_contra h
  push Not at h
  have hsum : ∑ a : Fin n → Bool, 8 * cnf3SatCount φ a <
      ∑ _a : Fin n → Bool, 7 * φ.length := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty ?_
    intro a _
    exact h a
  rw [← Finset.mul_sum, eight_mul_sum_cnf3SatCount φ, Finset.sum_const, Finset.card_univ,
    card_bool_assign, smul_eq_mul, mul_comm (2 ^ n)] at hsum
  exact lt_irrefl _ hsum

/-- `[PROVED]` Real-valued `7/8` upper bound for MAX-3SAT: every `CNF3Formula` has an
assignment satisfying at least `(7 / 8) * |φ|` clauses. -/
theorem max3sat_seven_eighths_exists {n : ℕ} (φ : CNF3Formula n) :
    ∃ a : Fin n → Bool, (7 / 8 : ℝ) * (φ.length : ℝ) ≤ (cnf3SatCount φ a : ℝ) := by
  obtain ⟨a, ha⟩ := max3sat_seven_eighths_nat φ
  refine ⟨a, ?_⟩
  have hreal : (7 : ℝ) * (φ.length : ℝ) ≤ (8 : ℝ) * (cnf3SatCount φ a : ℝ) := by
    exact_mod_cast ha
  linarith

/-- `[PROVED]` Every `CNF3Formula` has optimal satisfaction fraction at least `7 / 8`. -/
theorem seven_eighths_le_cnf3OptVal {n : ℕ} (φ : CNF3Formula n) :
    (7 / 8 : ℝ) ≤ cnf3OptVal φ := by
  unfold cnf3OptVal
  split_ifs with h0
  · norm_num
  · obtain ⟨a, ha⟩ := max3sat_seven_eighths_exists φ
    have hpos : (0 : ℝ) < (φ.length : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    rw [le_div_iff₀ hpos]
    have hopt : (cnf3SatCount φ a : ℝ) ≤ (cnf3OptSatCount φ : ℝ) :=
      Nat.cast_le.mpr (cnf3SatCount_le_opt φ a)
    linarith

/-- `[PROVED]` Exact counting identity for a single 3-LIN equation: flipping variable `e.i`
pairs every satisfying assignment bijectively with an unsatisfying assignment, so
`2 * satCard = 2^n`. -/
theorem two_mul_lin3Eq_sat_card {n : ℕ} (e : Lin3Eq n) :
    2 * (Finset.univ.filter (fun x : Fin n → ZMod 2 => e.eval x = true)).card = 2 ^ n := by
  let flipI : (Fin n → ZMod 2) → (Fin n → ZMod 2) :=
    fun x => Function.update x e.i (x e.i + 1)
  have hflip_invol : ∀ x, flipI (flipI x) = x := by
    intro x
    funext m
    unfold flipI
    by_cases hm : m = e.i
    · subst hm
      simp only [Function.update_self]
      have h2 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [add_assoc, h2, add_zero]
    · simp [Function.update_of_ne hm]
  have hflip_eval : ∀ x, e.eval (flipI x) = !(e.eval x) := by
    intro x
    unfold Lin3Eq.eval flipI
    rw [Function.update_self, Function.update_of_ne e.hij.symm, Function.update_of_ne e.hik.symm]
    have hsum : x e.i + 1 + x e.j + x e.k = (x e.i + x e.j + x e.k) + 1 := by ring
    rw [hsum]
    generalize x e.i + x e.j + x e.k = s
    generalize e.rhs = r
    fin_cases s <;> fin_cases r <;> decide
  have hcard_eq :
      (Finset.univ.filter (fun x : Fin n → ZMod 2 => e.eval x = true)).card =
      (Finset.univ.filter (fun x : Fin n → ZMod 2 => e.eval x = false)).card := by
    refine Finset.card_bij (fun x _ => flipI x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [hflip_eval, hx]
      rfl
    · intro x₁ _ x₂ _ h
      have h1 := congrArg flipI h
      rwa [hflip_invol, hflip_invol] at h1
    · intro x hx
      refine ⟨flipI x, ?_, hflip_invol x⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [hflip_eval, hx]
      rfl
  have hpart := PCPTheorem.card_filter_add_card_filter_not
    (Finset.univ : Finset (Fin n → ZMod 2)) (fun x => e.eval x = true)
  have hnot :
      Finset.univ.filter (fun x : Fin n → ZMod 2 => ¬ e.eval x = true) =
      Finset.univ.filter (fun x : Fin n → ZMod 2 => e.eval x = false) := by
    ext x
    simp [Bool.not_eq_true]
  rw [hnot, Finset.card_univ, card_zmod2_assign] at hpart
  omega

/-- `[PROVED]` Exact double-counting identity for `Lin3System`:
`2 * ∑ x, lin3SatCount L x = L.length * 2^n`. -/
theorem two_mul_sum_lin3SatCount {n : ℕ} (L : Lin3System n) :
    2 * ∑ x : Fin n → ZMod 2, lin3SatCount L x = L.length * 2 ^ n := by
  induction L with
  | nil =>
    simp [lin3SatCount_nil]
  | cons e rest ih =>
    simp only [lin3SatCount_cons, Finset.sum_add_distrib, List.length_cons]
    rw [mul_add, ih]
    have hsingle :
        ∑ x : Fin n → ZMod 2, (if e.eval x = true then 1 else 0) =
        (Finset.univ.filter (fun x : Fin n → ZMod 2 => e.eval x = true)).card := by
      simp [Finset.sum_boole]
    rw [hsingle, two_mul_lin3Eq_sat_card e]
    ring

/-- `[PROVED]` Exact integer `1/2`-approximation existence theorem for MAX-3LIN. -/
theorem max3lin_half_nat {n : ℕ} (L : Lin3System n) :
    ∃ x : Fin n → ZMod 2, L.length ≤ 2 * lin3SatCount L x := by
  by_contra h
  push Not at h
  have hsum : ∑ x : Fin n → ZMod 2, 2 * lin3SatCount L x <
      ∑ _x : Fin n → ZMod 2, L.length := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty ?_
    intro x _
    exact h x
  rw [← Finset.mul_sum, two_mul_sum_lin3SatCount L, Finset.sum_const, Finset.card_univ,
    card_zmod2_assign, smul_eq_mul, mul_comm (2 ^ n)] at hsum
  exact lt_irrefl _ hsum

/-- `[PROVED]` Real-valued `1/2` upper bound for MAX-3LIN: every `Lin3System` has an assignment
satisfying at least `(1 / 2) * |L|` equations. -/
theorem max3lin_half_exists {n : ℕ} (L : Lin3System n) :
    ∃ x : Fin n → ZMod 2, (1 / 2 : ℝ) * (L.length : ℝ) ≤ (lin3SatCount L x : ℝ) := by
  obtain ⟨x, hx⟩ := max3lin_half_nat L
  refine ⟨x, ?_⟩
  have hreal : (L.length : ℝ) ≤ (2 : ℝ) * (lin3SatCount L x : ℝ) := by
    exact_mod_cast hx
  linarith

/-- `[PROVED]` Every `Lin3System` has optimal satisfaction fraction at least `1 / 2`. -/
theorem half_le_lin3OptVal {n : ℕ} (L : Lin3System n) :
    (1 / 2 : ℝ) ≤ lin3OptVal L := by
  unfold lin3OptVal
  split_ifs with h0
  · norm_num
  · obtain ⟨x, hx⟩ := max3lin_half_exists L
    have hpos : (0 : ℝ) < (L.length : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    rw [le_div_iff₀ hpos]
    have hopt : (lin3SatCount L x : ℝ) ≤ (lin3OptSatCount L : ℝ) :=
      Nat.cast_le.mpr (lin3SatCount_le_opt L x)
    linarith

/-! ### Håstad (2001) `3-LIN → 3-SAT` Exact Gap-Preserving Reduction -/

/-- Canonical embedding `Bool → ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
def boolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Canonical inverse `ZMod 2 → Bool` (`0 ↦ false`, `1 ↦ true`). -/
def zmod2ToBool (z : ZMod 2) : Bool := decide (z = 1)

lemma boolToZMod2_zmod2ToBool (z : ZMod 2) : boolToZMod2 (zmod2ToBool z) = z := by
  fin_cases z <;> rfl

lemma zmod2ToBool_boolToZMod2 (b : Bool) : zmod2ToBool (boolToZMod2 b) = b := by
  cases b <;> decide

/-- Construct a 3-clause forbidding exactly the assignment `(b1, b2, b3)` on `(e.i, e.j, e.k)`. -/
def forbidTripleClause {n : ℕ} (e : Lin3Eq n) (b1 b2 b3 : Bool) : Clause3 n where
  l1 := ⟨e.i, b1⟩
  l2 := ⟨e.j, b2⟩
  l3 := ⟨e.k, b3⟩
  h12 := e.hij
  h13 := e.hik
  h23 := e.hjk

/-- Håstad's canonical 4-clause encoding of a single `ZMod 2` 3-LIN equation `x_i + x_j + x_k = b`:
each clause forbids one of the 4 assignments of opposite parity to `b`. -/
def lin3EqToClauses {n : ℕ} (e : Lin3Eq n) : CNF3Formula n :=
  if e.rhs = 0 then
    [ forbidTripleClause e true false false,
      forbidTripleClause e false true false,
      forbidTripleClause e false false true,
      forbidTripleClause e true true true ]
  else
    [ forbidTripleClause e false false false,
      forbidTripleClause e true true false,
      forbidTripleClause e true false true,
      forbidTripleClause e false true true ]

lemma lin3EqToClauses_length {n : ℕ} (e : Lin3Eq n) : (lin3EqToClauses e).length = 4 := by
  unfold lin3EqToClauses
  split_ifs <;> rfl

/-- `[PROVED]` Exact 4-vs-3 clause count identity for a single 3-LIN equation:
for EVERY assignment `a`, `lin3EqToClauses e` has `4` satisfied clauses if `e` is satisfied by
`boolToZMod2 ∘ a`, and exactly `3` satisfied clauses otherwise. -/
lemma lin3EqToClauses_satCount {n : ℕ} (e : Lin3Eq n) (a : Fin n → Bool) :
    cnf3SatCount (lin3EqToClauses e) a =
    3 + (if e.eval (fun v => boolToZMod2 (a v)) = true then 1 else 0) := by
  rcases e with ⟨i, j, k, rhs, hij, hik, hjk⟩
  rcases PCPTheorem.zmod2_eq_zero_or_one rhs with rfl | rfl
  · simp only [lin3EqToClauses, ↓reduceIte, cnf3SatCount_cons, cnf3SatCount_nil,
      forbidTripleClause, Clause3.eval, Literal.eval, Lin3Eq.eval]
    rcases Bool.eq_false_or_eq_true (a i) with hi | hi <;>
    rcases Bool.eq_false_or_eq_true (a j) with hj | hj <;>
    rcases Bool.eq_false_or_eq_true (a k) with hk | hk <;>
    (simp [hi, hj, hk, boolToZMod2]; try decide)
  · have hne0 : (1 : ZMod 2) ≠ 0 := by decide
    simp only [lin3EqToClauses, hne0, ↓reduceIte, cnf3SatCount_cons, cnf3SatCount_nil,
      forbidTripleClause, Clause3.eval, Literal.eval, Lin3Eq.eval]
    rcases Bool.eq_false_or_eq_true (a i) with hi | hi <;>
    rcases Bool.eq_false_or_eq_true (a j) with hj | hj <;>
    rcases Bool.eq_false_or_eq_true (a k) with hk | hk <;>
    (simp [hi, hj, hk, boolToZMod2]; try decide)

/-- Håstad's deterministic reduction `3-LIN → 3-SAT` mapping each equation to its 4 canonical
3-clauses. -/
def lin3ToCnf3 {n : ℕ} (L : Lin3System n) : CNF3Formula n :=
  L.flatMap lin3EqToClauses

lemma lin3ToCnf3_length {n : ℕ} (L : Lin3System n) :
    (lin3ToCnf3 L).length = 4 * L.length := by
  induction L with
  | nil => rfl
  | cons e rest ih =>
    simp only [lin3ToCnf3, List.flatMap_cons, List.length_append, lin3EqToClauses_length,
      List.length_cons]
    change 4 + (lin3ToCnf3 rest).length = 4 * (rest.length + 1)
    omega

/-- `[PROVED]` Exact Håstad clause-count identity (`lin3ToCnf3_satCount`):
for EVERY Boolean assignment `a`,
`cnf3SatCount (lin3ToCnf3 L) a = 3 * L.length + lin3SatCount L (boolToZMod2 ∘ a)`. -/
theorem lin3ToCnf3_satCount {n : ℕ} (L : Lin3System n) (a : Fin n → Bool) :
    cnf3SatCount (lin3ToCnf3 L) a =
    3 * L.length + lin3SatCount L (fun v => boolToZMod2 (a v)) := by
  induction L with
  | nil =>
    simp [lin3ToCnf3, cnf3SatCount_nil, lin3SatCount_nil]
  | cons e rest ih =>
    simp only [lin3ToCnf3, List.flatMap_cons]
    rw [cnf3SatCount_append]
    change cnf3SatCount (lin3EqToClauses e) a + cnf3SatCount (lin3ToCnf3 rest) a = _
    rw [lin3EqToClauses_satCount, ih, lin3SatCount_cons, List.length_cons]
    omega

/-- `[PROVED]` Exact optimal satisfaction count preservation for `lin3ToCnf3`. -/
theorem lin3ToCnf3_optSatCount {n : ℕ} (L : Lin3System n) :
    cnf3OptSatCount (lin3ToCnf3 L) = 3 * L.length + lin3OptSatCount L := by
  apply le_antisymm
  · obtain ⟨a, ha⟩ := exists_cnf3_opt_assign (lin3ToCnf3 L)
    rw [← ha, lin3ToCnf3_satCount]
    exact Nat.add_le_add_left (lin3SatCount_le_opt L _) _
  · obtain ⟨x, hx⟩ := exists_lin3_opt_assign L
    let a : Fin n → Bool := fun v => zmod2ToBool (x v)
    have hcomp : (fun v => boolToZMod2 (a v)) = x := by
      funext v
      exact boolToZMod2_zmod2ToBool (x v)
    calc
      3 * L.length + lin3OptSatCount L
        = 3 * L.length + lin3SatCount L x := by rw [hx]
      _ = 3 * L.length + lin3SatCount L (fun v => boolToZMod2 (a v)) := by rw [hcomp]
      _ = cnf3SatCount (lin3ToCnf3 L) a := (lin3ToCnf3_satCount L a).symm
      _ ≤ cnf3OptSatCount (lin3ToCnf3 L) := cnf3SatCount_le_opt _ a

/-- `[PROVED]` Exact optimal satisfaction fraction affine relation for nonempty `L`:
`cnf3OptVal (lin3ToCnf3 L) = (3 + lin3OptVal L) / 4`. -/
theorem lin3ToCnf3_optVal {n : ℕ} (L : Lin3System n) (hL : L.length ≠ 0) :
    cnf3OptVal (lin3ToCnf3 L) = (3 + lin3OptVal L) / 4 := by
  unfold cnf3OptVal lin3OptVal
  have hlen : (lin3ToCnf3 L).length = 4 * L.length := lin3ToCnf3_length L
  have hlen4 : 4 * L.length ≠ 0 := by omega
  rw [hlen]
  simp only [hlen4, hL, ↓reduceIte, lin3ToCnf3_optSatCount]
  have hpos : (L.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL
  push_cast
  field_simp [hpos]

/-- Nonempty 3-LIN instance bundled with its variable count. -/
structure NonemptyLin3 where
  n : ℕ
  sys : Lin3System n
  nonempty : sys.length ≠ 0

/-- Nonempty 3-CNF instance bundled with its variable count. -/
structure NonemptyCNF3 where
  n : ℕ
  formula : CNF3Formula n
  nonempty : formula.length ≠ 0

/-- `NonemptyLin3` viewed as a `MaxOptInstance` maximizing the fraction of satisfied equations. -/
noncomputable def max3LinOpt (I : NonemptyLin3) : MaxOptInstance where
  Solution := Fin I.n → ZMod 2
  feasible _ := True
  value x := (lin3SatCount I.sys x : ℝ) / (I.sys.length : ℝ)
  opt := lin3OptVal I.sys
  opt_achieved := by
    obtain ⟨x, hx⟩ := exists_lin3_opt_assign I.sys
    refine ⟨x, trivial, ?_⟩
    simp [lin3OptVal, I.nonempty, hx]
  value_le_opt x _ := by
    simp only [lin3OptVal, I.nonempty, ↓reduceIte]
    have hpos : (0 : ℝ) < (I.sys.length : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero I.nonempty)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (lin3SatCount_le_opt I.sys x)) (le_of_lt hpos)

/-- `NonemptyCNF3` viewed as a `MaxOptInstance` maximizing the fraction of satisfied clauses. -/
noncomputable def max3SatOpt (I : NonemptyCNF3) : MaxOptInstance where
  Solution := Fin I.n → Bool
  feasible _ := True
  value a := (cnf3SatCount I.formula a : ℝ) / (I.formula.length : ℝ)
  opt := cnf3OptVal I.formula
  opt_achieved := by
    obtain ⟨a, ha⟩ := exists_cnf3_opt_assign I.formula
    refine ⟨a, trivial, ?_⟩
    simp [cnf3OptVal, I.nonempty, ha]
  value_le_opt a _ := by
    simp only [cnf3OptVal, I.nonempty, ↓reduceIte]
    have hpos : (0 : ℝ) < (I.formula.length : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero I.nonempty)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (cnf3SatCount_le_opt I.formula a)) (le_of_lt hpos)

/-- Lifted Håstad reduction on nonempty instances. -/
def lin3ToCnf3Inst (I : NonemptyLin3) : NonemptyCNF3 where
  n := I.n
  formula := lin3ToCnf3 I.sys
  nonempty := by
    rw [lin3ToCnf3_length]
    have := I.nonempty
    omega

/-- `[PROVED]` **Håstad (2001) `Gap-3LIN → Gap-3SAT` Reduction (`gap3lin_to_gap3sat`)**:
For every `ε < 1 / 4`, the deterministic reduction `lin3ToCnf3Inst` is a gap-preserving
reduction from `Gap-3LIN(1 - ε, 1/2 + ε)` to `Gap-3SAT(1 - ε/4, 7/8 + ε/4)`. -/
theorem gap3lin_to_gap3sat (ε : ℝ) (hε : ε < 1 / 4) :
    GapPreservingReduction
      (maxGapProblem max3LinOpt (fun _ => 1 - ε) (fun _ => 1 / 2 + ε) (fun _ => by linarith))
      (maxGapProblem max3SatOpt (fun _ => 1 - ε / 4) (fun _ => 7 / 8 + ε / 4)
        (fun _ => by linarith))
      lin3ToCnf3Inst := by
  constructor
  · intro I hI
    change 1 - ε / 4 ≤ cnf3OptVal (lin3ToCnf3 I.sys)
    change 1 - ε ≤ lin3OptVal I.sys at hI
    rw [lin3ToCnf3_optVal I.sys I.nonempty]
    linarith
  · intro I hI
    change cnf3OptVal (lin3ToCnf3 I.sys) ≤ 7 / 8 + ε / 4
    change lin3OptVal I.sys ≤ 1 / 2 + ε at hI
    rw [lin3ToCnf3_optVal I.sys I.nonempty]
    linarith

end Max3SatAndMax3Lin

/-! ## Part 3: Graph Invariants, FGLSS Reduction & Clique Gap Amplification -/

section GraphInvariants

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finset `S` is a vertex cover of `G` if every edge of `G` has at least one endpoint in `S`. -/
def IsVertexCover (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u v : V, G.Adj u v → u ∈ S ∨ v ∈ S

omit [DecidableEq V] in
lemma isVertexCover_univ (G : SimpleGraph V) : IsVertexCover G Finset.univ :=
  fun u _ _ => Or.inl (Finset.mem_univ u)

/-- Maximum clique size `ω(G)` of a finite simple graph `G`. -/
noncomputable def cliqueNum (G : SimpleGraph V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun S : Finset V => G.IsClique (S : Set V))).sup Finset.card

/-- Maximum independent set size `α(G)` of a finite simple graph `G`. -/
noncomputable def indepNum (G : SimpleGraph V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun S : Finset V => G.IsIndepSet (S : Set V))).sup Finset.card

/-- Finset of all vertex covers of `G`. -/
noncomputable def vertexCoverFinset (G : SimpleGraph V) : Finset (Finset V) :=
  @Finset.filter (Finset V) (IsVertexCover G) (Classical.decPred _) Finset.univ

omit [DecidableEq V] in
lemma mem_vertexCoverFinset (G : SimpleGraph V) (S : Finset V) :
    S ∈ vertexCoverFinset G ↔ IsVertexCover G S := by
  unfold vertexCoverFinset
  rw [@Finset.mem_filter (Finset V) (IsVertexCover G) (Classical.decPred _) Finset.univ S]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ S, h⟩⟩

omit [DecidableEq V] in
lemma vertexCoverFinset_nonempty (G : SimpleGraph V) : (vertexCoverFinset G).Nonempty :=
  ⟨Finset.univ, (mem_vertexCoverFinset G Finset.univ).mpr (isVertexCover_univ G)⟩

/-- Minimum vertex cover size `τ(G)` of a finite simple graph `G`. -/
noncomputable def vertexCoverNum (G : SimpleGraph V) : ℕ :=
  (vertexCoverFinset G).inf' (vertexCoverFinset_nonempty G) Finset.card

lemma le_cliqueNum_of_isClique (G : SimpleGraph V) {S : Finset V}
    (hS : G.IsClique (S : Set V)) : S.card ≤ cliqueNum G := by
  classical
  unfold cliqueNum
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)

lemma cliqueNum_le_iff (G : SimpleGraph V) (k : ℕ) :
    cliqueNum G ≤ k ↔ ∀ S : Finset V, G.IsClique (S : Set V) → S.card ≤ k := by
  classical
  unfold cliqueNum
  rw [Finset.sup_le_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma exists_clique_card_eq_cliqueNum (G : SimpleGraph V) :
    ∃ S : Finset V, G.IsClique (S : Set V) ∧ S.card = cliqueNum G := by
  classical
  have hne : (Finset.univ.filter (fun S : Finset V => G.IsClique (S : Set V))).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, by simp⟩⟩
  obtain ⟨S, hSmem, hSmax⟩ := Finset.exists_max_image _ Finset.card hne
  have hS : G.IsClique (S : Set V) := (Finset.mem_filter.mp hSmem).2
  refine ⟨S, hS, le_antisymm (le_cliqueNum_of_isClique G hS) ?_⟩
  rw [cliqueNum_le_iff]
  intro T hT
  exact hSmax T (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩)

lemma le_indepNum_of_isIndepSet (G : SimpleGraph V) {S : Finset V}
    (hS : G.IsIndepSet (S : Set V)) : S.card ≤ indepNum G := by
  classical
  unfold indepNum
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)

lemma indepNum_le_iff (G : SimpleGraph V) (k : ℕ) :
    indepNum G ≤ k ↔ ∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ k := by
  classical
  unfold indepNum
  rw [Finset.sup_le_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma exists_indepSet_card_eq_indepNum (G : SimpleGraph V) :
    ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧ S.card = indepNum G := by
  classical
  have hne : (Finset.univ.filter (fun S : Finset V => G.IsIndepSet (S : Set V))).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, by simp⟩⟩
  obtain ⟨S, hSmem, hSmax⟩ := Finset.exists_max_image _ Finset.card hne
  have hS : G.IsIndepSet (S : Set V) := (Finset.mem_filter.mp hSmem).2
  refine ⟨S, hS, le_antisymm (le_indepNum_of_isIndepSet G hS) ?_⟩
  rw [indepNum_le_iff]
  intro T hT
  exact hSmax T (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩)

omit [DecidableEq V] in
lemma vertexCoverNum_le_of_isVertexCover (G : SimpleGraph V) {S : Finset V}
    (hS : IsVertexCover G S) : vertexCoverNum G ≤ S.card := by
  unfold vertexCoverNum
  exact Finset.inf'_le Finset.card ((mem_vertexCoverFinset G S).mpr hS)

omit [DecidableEq V] in
lemma le_vertexCoverNum_iff (G : SimpleGraph V) (k : ℕ) :
    k ≤ vertexCoverNum G ↔ ∀ S : Finset V, IsVertexCover G S → k ≤ S.card := by
  unfold vertexCoverNum
  rw [Finset.le_inf'_iff]
  constructor
  · intro h S hS
    exact h S ((mem_vertexCoverFinset G S).mpr hS)
  · intro h S hS
    exact h S ((mem_vertexCoverFinset G S).mp hS)

omit [DecidableEq V] in
lemma exists_vertexCover_card_eq_vertexCoverNum (G : SimpleGraph V) :
    ∃ S : Finset V, IsVertexCover G S ∧ S.card = vertexCoverNum G := by
  obtain ⟨S, hSmem, hSmin⟩ := Finset.exists_min_image (vertexCoverFinset G) Finset.card
    (vertexCoverFinset_nonempty G)
  have hS : IsVertexCover G S := (mem_vertexCoverFinset G S).mp hSmem
  refine ⟨S, hS, le_antisymm ?_ (vertexCoverNum_le_of_isVertexCover G hS)⟩
  rw [le_vertexCoverNum_iff]
  intro T hT
  exact hSmin T ((mem_vertexCoverFinset G T).mpr hT)

/-- `[PROVED]` Complement duality between cliques and independent sets: `ω(Gᶜ) = α(G)`. -/
theorem cliqueNum_compl (G : SimpleGraph V) : cliqueNum Gᶜ = indepNum G := by
  apply le_antisymm
  · rw [cliqueNum_le_iff]
    intro S hS
    apply le_indepNum_of_isIndepSet
    intro u hu v hv hne hadj
    exact (hS hu hv hne).2 hadj
  · rw [indepNum_le_iff]
    intro S hS
    apply le_cliqueNum_of_isClique
    intro u hu v hv hne
    exact ⟨hne, hS hu hv hne⟩

end GraphInvariants

section FGLSS

variable {V Alph : Type*}

/-- Number of constraints of `G : PCPTheorem.ConstraintGraph V Alph` satisfied by `σ`. -/
def cspSatCount (G : PCPTheorem.ConstraintGraph V Alph) (σ : V → Alph) : ℕ :=
  (Finset.univ.filter (fun e : Fin G.numEdges =>
    G.pred e (σ (G.src e)) (σ (G.dst e)) = true)).card

/-- `[PROVED]` Complementarity between `cspSatCount` and `PCPTheorem.unsatCount`. -/
lemma cspSatCount_add_unsatCount (G : PCPTheorem.ConstraintGraph V Alph) (σ : V → Alph) :
    cspSatCount G σ + PCPTheorem.unsatCount G σ = G.numEdges := by
  unfold cspSatCount PCPTheorem.unsatCount
  have hpart := PCPTheorem.card_filter_add_card_filter_not
    (Finset.univ : Finset (Fin G.numEdges))
    (fun e => G.pred e (σ (G.src e)) (σ (G.dst e)) = true)
  have hfalse :
      Finset.univ.filter (fun e : Fin G.numEdges =>
        ¬ G.pred e (σ (G.src e)) (σ (G.dst e)) = true) =
      Finset.univ.filter (fun e : Fin G.numEdges =>
        G.pred e (σ (G.src e)) (σ (G.dst e)) = false) := by
    ext e
    simp [Bool.not_eq_true]
  rw [hfalse, Finset.card_univ, Fintype.card_fin] at hpart
  exact hpart

/-- Maximum number of simultaneously satisfiable constraints in `G`. -/
def optSatCount [Fintype V] [DecidableEq V] [Fintype Alph]
    (G : PCPTheorem.ConstraintGraph V Alph) : ℕ :=
  Finset.univ.sup (fun σ : V → Alph => cspSatCount G σ)

lemma cspSatCount_le_optSatCount [Fintype V] [DecidableEq V] [Fintype Alph]
    (G : PCPTheorem.ConstraintGraph V Alph) (σ : V → Alph) :
    cspSatCount G σ ≤ optSatCount G :=
  Finset.le_sup (f := fun σ : V → Alph => cspSatCount G σ) (Finset.mem_univ σ)

lemma exists_optSatCount [Fintype V] [DecidableEq V] [Fintype Alph] [Nonempty Alph]
    (G : PCPTheorem.ConstraintGraph V Alph) :
    ∃ σ : V → Alph, cspSatCount G σ = optSatCount G := by
  obtain ⟨σ, _, hσ⟩ := Finset.exists_max_image Finset.univ
    (fun σ : V → Alph => cspSatCount G σ) Finset.univ_nonempty
  refine ⟨σ, le_antisymm (cspSatCount_le_optSatCount G σ) ?_⟩
  unfold optSatCount
  rw [Finset.sup_le_iff]
  intro τ _
  exact hσ τ (Finset.mem_univ τ)

/-- `[PROVED]` Exact bridge between `optSatCount G` and `PCPTheorem.optUnsat G`:
for `0 < G.numEdges`, `(optSatCount G : ℝ) / G.numEdges = 1 - PCPTheorem.optUnsat G`. -/
theorem optSatCount_div_eq_one_sub_optUnsat [Fintype V] [DecidableEq V] [Fintype Alph]
    [Nonempty Alph] (G : PCPTheorem.ConstraintGraph V Alph) (hpos : 0 < G.numEdges) :
    (optSatCount G : ℝ) / (G.numEdges : ℝ) = 1 - PCPTheorem.optUnsat G := by
  have hne_nat : G.numEdges ≠ 0 := Nat.ne_of_gt hpos
  have hpos_r : (0 : ℝ) < (G.numEdges : ℝ) := Nat.cast_pos.mpr hpos
  have hunsat_rel : ∀ σ : V → Alph,
      PCPTheorem.unsat G σ = 1 - (cspSatCount G σ : ℝ) / (G.numEdges : ℝ) := by
    intro σ
    unfold PCPTheorem.unsat
    simp only [hne_nat, ↓reduceIte]
    have hadd : (cspSatCount G σ : ℝ) + (PCPTheorem.unsatCount G σ : ℝ) = (G.numEdges : ℝ) := by
      exact_mod_cast cspSatCount_add_unsatCount G σ
    field_simp [ne_of_gt hpos_r]
    linarith
  apply le_antisymm
  · obtain ⟨σ, hσ⟩ := exists_optSatCount G
    have hle := PCPTheorem.optUnsat_le G σ
    rw [hunsat_rel σ, hσ] at hle
    linarith
  · obtain ⟨σ, hσ⟩ := PCPTheorem.exists_optUnsat G
    rw [← hσ, hunsat_rel σ]
    have hle : (cspSatCount G σ : ℝ) / (G.numEdges : ℝ) ≤ (optSatCount G : ℝ) / (G.numEdges : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (cspSatCount_le_optSatCount G σ)) (le_of_lt hpos_r)
    linarith

/-- Vertex type of the FGLSS graph for `G`: accepting local transcripts `(e, a, b)` that are
self-consistent whenever `e` is a self-loop (`G.src e = G.dst e → a = b`). -/
abbrev FglssVert (G : PCPTheorem.ConstraintGraph V Alph) :=
  { t : Fin G.numEdges × Alph × Alph //
    G.pred t.1 t.2.1 t.2.2 = true ∧ (G.src t.1 = G.dst t.1 → t.2.1 = t.2.2) }

/-- FGLSS consistency graph (`Feige–Goldwasser–Lovász–Safra–Szegedy 1996`):
two accepting transcripts `(e₁, a₁, b₁)` and `(e₂, a₂, b₂)` are adjacent iff they refer to
distinct constraints (`e₁ ≠ e₂`) and agree on every shared variable. -/
def fglssGraph (G : PCPTheorem.ConstraintGraph V Alph) : SimpleGraph (FglssVert G) where
  Adj t₁ t₂ :=
    t₁.1.1 ≠ t₂.1.1 ∧
    (G.src t₁.1.1 = G.src t₂.1.1 → t₁.1.2.1 = t₂.1.2.1) ∧
    (G.src t₁.1.1 = G.dst t₂.1.1 → t₁.1.2.1 = t₂.1.2.2) ∧
    (G.dst t₁.1.1 = G.src t₂.1.1 → t₁.1.2.2 = t₂.1.2.1) ∧
    (G.dst t₁.1.1 = G.dst t₂.1.1 → t₁.1.2.2 = t₂.1.2.2)
  symm := ⟨fun _ _ ⟨hne, h1, h2, h3, h4⟩ =>
    ⟨hne.symm,
      fun h => (h1 h.symm).symm,
      fun h => (h3 h.symm).symm,
      fun h => (h2 h.symm).symm,
      fun h => (h4 h.symm).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `[PROVED]` **FGLSS Exact Clique Theorem (`fglss_cliqueNum_eq`)**:
For every finite 2-CSP constraint graph `G` over a nonempty finite alphabet `Alph`,
`cliqueNum (fglssGraph G) = optSatCount G`. -/
theorem fglss_cliqueNum_eq [Fintype V] [DecidableEq V] [Fintype Alph] [DecidableEq Alph]
    [Nonempty Alph] (G : PCPTheorem.ConstraintGraph V Alph) :
    cliqueNum (fglssGraph G) = optSatCount G := by
  classical
  apply le_antisymm
  · rw [cliqueNum_le_iff]
    intro C hC
    obtain ⟨a0⟩ := ‹Nonempty Alph›
    let σ : V → Alph := fun v =>
      if h1 : ∃ t ∈ C, G.src t.1.1 = v then (Classical.choose h1).1.2.1
      else if h2 : ∃ t ∈ C, G.dst t.1.1 = v then (Classical.choose h2).1.2.2
      else a0
    have hσ_src : ∀ t ∈ C, σ (G.src t.1.1) = t.1.2.1 := by
      intro t ht
      have hex : ∃ t' ∈ C, G.src t'.1.1 = G.src t.1.1 := ⟨t, ht, rfl⟩
      simp only [σ, dif_pos hex]
      have ht'spec := Classical.choose_spec hex
      rcases eq_or_ne (Classical.choose hex) t with heq | hne
      · rw [heq]
      · exact (hC ht'spec.1 ht hne).2.1 ht'spec.2
    have hσ_dst : ∀ t ∈ C, σ (G.dst t.1.1) = t.1.2.2 := by
      intro t ht
      by_cases h1 : ∃ t' ∈ C, G.src t'.1.1 = G.dst t.1.1
      · simp only [σ, dif_pos h1]
        have ht'spec := Classical.choose_spec h1
        rcases eq_or_ne (Classical.choose h1) t with heq | hne
        · rw [heq]
          have hsrc : G.src t.1.1 = G.dst t.1.1 :=
            (congrArg (fun x : FglssVert G => G.src x.1.1) heq.symm).trans ht'spec.2
          exact t.2.2 hsrc
        · exact (hC ht'spec.1 ht hne).2.2.1 ht'spec.2
      · have h2 : ∃ t' ∈ C, G.dst t'.1.1 = G.dst t.1.1 := ⟨t, ht, rfl⟩
        simp only [σ, dif_neg h1, dif_pos h2]
        have ht'spec := Classical.choose_spec h2
        rcases eq_or_ne (Classical.choose h2) t with heq | hne
        · rw [heq]
        · exact (hC ht'spec.1 ht hne).2.2.2.2 ht'spec.2
    have hcard_le : C.card ≤ cspSatCount G σ := by
      unfold cspSatCount
      refine Finset.card_le_card_of_injOn (fun t : FglssVert G => t.1.1) ?_ ?_
      · intro t ht
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [hσ_src t ht, hσ_dst t ht]
        exact t.2.1
      · intro t₁ ht₁ t₂ ht₂ heq
        by_contra hne
        exact (hC ht₁ ht₂ hne).1 heq
    exact le_trans hcard_le (cspSatCount_le_optSatCount G σ)
  · obtain ⟨σ, hσ⟩ := exists_optSatCount G
    let satEdges := Finset.univ.filter (fun e : Fin G.numEdges =>
      G.pred e (σ (G.src e)) (σ (G.dst e)) = true)
    let C : Finset (FglssVert G) :=
      Finset.univ.filter (fun t : FglssVert G =>
        t.1.2.1 = σ (G.src t.1.1) ∧ t.1.2.2 = σ (G.dst t.1.1))
    have hC_clique : (fglssGraph G).IsClique (C : Set (FglssVert G)) := by
      intro t₁ ht₁ t₂ ht₂ hne
      rw [Finset.mem_coe, Finset.mem_filter] at ht₁ ht₂
      have ht₁' := ht₁.2
      have ht₂' := ht₂.2
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro heq
        apply hne
        apply Subtype.ext
        apply Prod.ext heq
        apply Prod.ext
        · rw [ht₁'.1, ht₂'.1, heq]
        · rw [ht₁'.2, ht₂'.2, heq]
      · intro h; rw [ht₁'.1, ht₂'.1, h]
      · intro h; rw [ht₁'.1, ht₂'.2, h]
      · intro h; rw [ht₁'.2, ht₂'.1, h]
      · intro h; rw [ht₁'.2, ht₂'.2, h]
    have hcard : C.card = satEdges.card := by
      refine Finset.card_bij (fun (t : FglssVert G) _ => t.1.1) ?_ ?_ ?_
      · intro t ht
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        simp only [satEdges, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← ht.1, ← ht.2]
        exact t.2.1
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
        apply Subtype.ext
        apply Prod.ext heq
        apply Prod.ext
        · rw [ht₁.1, ht₂.1, heq]
        · rw [ht₁.2, ht₂.2, heq]
      · intro e he
        simp only [satEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
        refine ⟨⟨(e, σ (G.src e), σ (G.dst e)), ⟨he, fun h => by rw [h]⟩⟩, ?_, rfl⟩
        simp only [C, Finset.mem_filter, Finset.mem_univ, and_self]
    have hopt : optSatCount G = C.card := by
      rw [← hσ, hcard]
      rfl
    rw [hopt]
    exact le_cliqueNum_of_isClique (fglssGraph G) hC_clique

/-- `[PROVED]` FGLSS transforms a `PCPTheorem.ReducesToGap2CSP` gap `(1, 1 - ε)` directly into
a clique-number gap `(m, (1 - ε) * m)` on graphs of size at most `m * |Alph|^2`. -/
theorem fglss_gap_of_reducesToGap2CSP {Input : Type*} (L : Input → Prop) (size : Input → ℕ)
    (Alph : Type*) [Fintype Alph] [DecidableEq Alph] [Nonempty Alph] (ε : ℝ)
    (hred : PCPTheorem.ReducesToGap2CSP L size Alph ε) :
    ∃ (n : Input → ℕ) (G : (x : Input) → PCPTheorem.ConstraintGraph (Fin (n x)) Alph) (k : ℕ),
      (∀ x, 0 < (G x).numEdges) ∧
      (∀ x, Fintype.card (FglssVert (G x)) ≤ (size x + 2) ^ k * (Fintype.card Alph) ^ 2) ∧
      (∀ x, L x → cliqueNum (fglssGraph (G x)) = (G x).numEdges) ∧
      (∀ x, ¬ L x → (cliqueNum (fglssGraph (G x)) : ℝ) ≤ (1 - ε) * ((G x).numEdges : ℝ)) := by
  rcases hred with ⟨n, G, k, hpos, hpoly, hcomp, hsound⟩
  refine ⟨n, G, k, hpos, ?_, ?_, ?_⟩
  · intro x
    calc
      Fintype.card (FglssVert (G x))
        ≤ Fintype.card (Fin (G x).numEdges × Alph × Alph) := Fintype.card_subtype_le _
      _ = (G x).numEdges * (Fintype.card Alph * Fintype.card Alph) := by
          simp [Fintype.card_prod]
      _ = (G x).numEdges * (Fintype.card Alph) ^ 2 := by ring
      _ ≤ (size x + 2) ^ k * (Fintype.card Alph) ^ 2 :=
          Nat.mul_le_mul_right _ (hpoly x).2
  · intro x hx
    rw [fglss_cliqueNum_eq]
    have hdiv := optSatCount_div_eq_one_sub_optUnsat (G x) (hpos x)
    rw [hcomp x hx, sub_zero] at hdiv
    have hpos_r : (0 : ℝ) < ((G x).numEdges : ℝ) := Nat.cast_pos.mpr (hpos x)
    have hEqR : (optSatCount (G x) : ℝ) = ((G x).numEdges : ℝ) := by
      have := (div_eq_one_iff_eq (ne_of_gt hpos_r)).mp hdiv
      exact this
    exact_mod_cast hEqR
  · intro x hx
    rw [fglss_cliqueNum_eq]
    have hdiv := optSatCount_div_eq_one_sub_optUnsat (G x) (hpos x)
    have hpos_r : (0 : ℝ) < ((G x).numEdges : ℝ) := Nat.cast_pos.mpr (hpos x)
    have hle : (optSatCount (G x) : ℝ) / ((G x).numEdges : ℝ) ≤ 1 - ε := by
      rw [hdiv]
      linarith [hsound x hx]
    exact (div_le_iff₀ hpos_r).mp hle

end FGLSS

/-! ### Graph Lexicographic Product & Clique Gap Amplification -/

section CliqueAmplification

/-- Lexicographic product `G ∘ H` of two simple graphs: `(u₁, w₁)` and `(u₂, w₂)` are adjacent
iff `G.Adj u₁ u₂` or (`u₁ = u₂` and `H.Adj w₁ w₂`). -/
def lexProd {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj p q := G.Adj p.1 q.1 ∨ (p.1 = q.1 ∧ H.Adj p.2 q.2)
  symm := ⟨fun _ _ h => by
    rcases h with hG | ⟨heq, hH⟩
    · exact Or.inl hG.symm
    · exact Or.inr ⟨heq.symm, hH.symm⟩⟩
  loopless := ⟨fun p h => by
    rcases h with hG | ⟨_, hH⟩
    · exact G.loopless.irrefl p.1 hG
    · exact H.loopless.irrefl p.2 hH⟩

/-- `[PROVED]` **Multiplicativity of Clique Number under Lexicographic Product**:
`cliqueNum (lexProd G H) = cliqueNum G * cliqueNum H`. -/
theorem cliqueNum_lexProd {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    cliqueNum (lexProd G H) = cliqueNum G * cliqueNum H := by
  apply le_antisymm
  · rw [cliqueNum_le_iff]
    intro C hC
    let S : Finset V := C.image Prod.fst
    have hS_clique : G.IsClique (S : Set V) := by
      intro u₁ hu₁ u₂ hu₂ hne
      simp only [S, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hu₁ hu₂
      rcases hu₁ with ⟨p₁, hp₁, rfl⟩
      rcases hu₂ with ⟨p₂, hp₂, rfl⟩
      have hpne : p₁ ≠ p₂ := fun heq => hne (congrArg Prod.fst heq)
      rcases hC hp₁ hp₂ hpne with hG | ⟨heq, _⟩
      · exact hG
      · exact False.elim (hne heq)
    have hS_le : S.card ≤ cliqueNum G := le_cliqueNum_of_isClique G hS_clique
    have hfiber_le : ∀ u ∈ S, (C.filter (fun p => p.1 = u)).card ≤ cliqueNum H := by
      intro u _
      let Fu : Finset W := (C.filter (fun p => p.1 = u)).image Prod.snd
      have hFu_clique : H.IsClique (Fu : Set W) := by
        intro w₁ hw₁ w₂ hw₂ hne
        simp only [Fu, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter] at hw₁ hw₂
        rcases hw₁ with ⟨p₁, ⟨hp₁, hp₁u⟩, rfl⟩
        rcases hw₂ with ⟨p₂, ⟨hp₂, hp₂u⟩, rfl⟩
        have hpne : p₁ ≠ p₂ := fun heq => hne (congrArg Prod.snd heq)
        rcases hC hp₁ hp₂ hpne with hG | ⟨_, hH⟩
        · rw [hp₁u, hp₂u] at hG
          exact False.elim (G.loopless.irrefl u hG)
        · exact hH
      have hcard_eq : (C.filter (fun p => p.1 = u)).card = Fu.card := by
        refine (Finset.card_image_of_injOn ?_).symm
        intro p₁ hp₁ p₂ hp₂ hsnd
        rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext (hp₁.2.trans hp₂.2.symm) hsnd
      rw [hcard_eq]
      exact le_cliqueNum_of_isClique H hFu_clique
    have hC_sum : C.card = ∑ u ∈ S, (C.filter (fun p => p.1 = u)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext p
        simp only [S, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
        constructor
        · intro hp
          exact ⟨p.1, ⟨p, hp, rfl⟩, hp, rfl⟩
        · rintro ⟨_, _, hp, _⟩
          exact hp
      · intro u₁ _ u₂ _ hne
        change Disjoint (C.filter (fun p => p.1 = u₁)) (C.filter (fun p => p.1 = u₂))
        rw [Finset.disjoint_left]
        intro p h1 h2
        simp only [Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    calc
      C.card = ∑ u ∈ S, (C.filter (fun p => p.1 = u)).card := hC_sum
      _ ≤ ∑ _u ∈ S, cliqueNum H := Finset.sum_le_sum hfiber_le
      _ = S.card * cliqueNum H := by simp
      _ ≤ cliqueNum G * cliqueNum H := Nat.mul_le_mul_right _ hS_le
  · obtain ⟨CG, hCG, hCGcard⟩ := exists_clique_card_eq_cliqueNum G
    obtain ⟨CH, hCH, hCHcard⟩ := exists_clique_card_eq_cliqueNum H
    have hprod_clique : (lexProd G H).IsClique ((CG ×ˢ CH : Finset (V × W)) : Set (V × W)) := by
      intro p₁ hp₁ p₂ hp₂ hne
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hp₁ hp₂
      by_cases h1 : p₁.1 = p₂.1
      · right
        refine ⟨h1, hCH hp₁.2 hp₂.2 ?_⟩
        intro h2
        exact hne (Prod.ext h1 h2)
      · left
        exact hCG hp₁.1 hp₂.1 h1
    have hle := le_cliqueNum_of_isClique (lexProd G H) hprod_clique
    rw [Finset.card_product, hCGcard, hCHcard] at hle
    exact hle

/-- Vertex type for the `k`-fold lexicographic power `G^k` (staying in the same universe as `V`). -/
def LexPowVert.{u} (V : Type u) : ℕ → Type u
  | 0 => PUnit.{u + 1}
  | k + 1 => V × LexPowVert V k

instance instFintypeLexPowVert.{u} (V : Type u) [Fintype V] : (k : ℕ) → Fintype (LexPowVert V k)
  | 0 => PUnit.fintype
  | k + 1 =>
    letI := instFintypeLexPowVert V k
    instFintypeProd V (LexPowVert V k)

instance instDecidableEqLexPowVert.{u} (V : Type u) [DecidableEq V] :
    (k : ℕ) → DecidableEq (LexPowVert V k)
  | 0 => instDecidableEqPUnit
  | k + 1 =>
    letI := instDecidableEqLexPowVert V k
    instDecidableEqProd

/-- `k`-fold lexicographic graph power `lexPow G k`. -/
def lexPow.{u} {V : Type u} (G : SimpleGraph V) : (k : ℕ) → SimpleGraph (LexPowVert V k)
  | 0 => ⊥
  | k + 1 => lexProd G (lexPow G k)

lemma card_lexPowVert.{u} (V : Type u) [Fintype V] (k : ℕ) :
    Fintype.card (LexPowVert V k) = (Fintype.card V) ^ k := by
  induction k with
  | zero =>
    change Fintype.card PUnit.{u + 1} = (Fintype.card V) ^ 0
    simp
  | succ k ih =>
    change Fintype.card (V × LexPowVert V k) = (Fintype.card V) ^ (k + 1)
    rw [Fintype.card_prod, ih, pow_succ']

lemma cliqueNum_bot_punit.{u} : cliqueNum (⊥ : SimpleGraph PUnit.{u + 1}) = 1 := by
  apply le_antisymm
  · rw [cliqueNum_le_iff]
    intro S _
    calc
      S.card ≤ (Finset.univ : Finset PUnit.{u + 1}).card := Finset.card_le_univ S
      _ = 1 := by simp
  · have hclique :
        (⊥ : SimpleGraph PUnit.{u + 1}).IsClique
          (({PUnit.unit} : Finset PUnit.{u + 1}) : Set PUnit.{u + 1}) := by
      intro u _ v _ hne
      exact False.elim (hne (Subsingleton.elim u v))
    have hle := le_cliqueNum_of_isClique (⊥ : SimpleGraph PUnit.{u + 1}) hclique
    simpa using hle

/-- `[PROVED]` **Exact Clique Power Identity (`cliqueNum_lexPow`)**:
`cliqueNum (lexPow G k) = (cliqueNum G) ^ k` for all `k : ℕ`. -/
theorem cliqueNum_lexPow.{u} {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) :
    cliqueNum (lexPow G k) = (cliqueNum G) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero]
    convert cliqueNum_bot_punit.{u}
    · rfl
    · exact HEq.rfl
  | succ k ih =>
    change cliqueNum (lexProd G (lexPow G k)) = (cliqueNum G) ^ (k + 1)
    rw [cliqueNum_lexProd, ih, pow_succ']

/-- `[PROVED]` **Clique Gap Amplification (`clique_gap_amplification`)**:
Any constant clique gap `(c, s)` with `0 < s < c` amplifies under `lexPow · k` to gap
`(c^k, s^k)` with ratio `(s / c)^k`, and for every target approximation ratio `α > 0`
there exists `k ≥ 1` such that `(s / c)^k < α`. -/
theorem clique_gap_amplification {V : Type*} [Fintype V] [DecidableEq V]
    (c s : ℝ) (hs0 : 0 < s) (hsc : s < c) :
    (∀ (k : ℕ) (G : SimpleGraph V),
      (c ≤ (cliqueNum G : ℝ) → c ^ k ≤ (cliqueNum (lexPow G k) : ℝ)) ∧
      ((cliqueNum G : ℝ) ≤ s → (cliqueNum (lexPow G k) : ℝ) ≤ s ^ k)) ∧
    (∀ α : ℝ, 0 < α → ∃ k : ℕ, 1 ≤ k ∧ (s / c) ^ k < α) := by
  have hc0 : 0 < c := lt_trans hs0 hsc
  constructor
  · intro k G
    rw [cliqueNum_lexPow, Nat.cast_pow]
    constructor
    · intro hge
      exact pow_le_pow_left₀ (le_of_lt hc0) hge k
    · intro hle
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hle k
  · intro α hα
    have hratio_lt : s / c < 1 := (div_lt_one hc0).mpr hsc
    have hratio_nonneg : 0 ≤ s / c := div_nonneg (le_of_lt hs0) (le_of_lt hc0)
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hα hratio_lt
    refine ⟨k + 1, Nat.succ_le_succ (Nat.zero_le k), ?_⟩
    calc
      (s / c) ^ (k + 1) = (s / c) ^ k * (s / c) := pow_succ (s / c) k
      _ ≤ (s / c) ^ k * 1 := mul_le_mul_of_nonneg_left (le_of_lt hratio_lt)
          (pow_nonneg hratio_nonneg k)
      _ = (s / c) ^ k := mul_one _
      _ < α := hk

end CliqueAmplification

/-! ## Part 4: Vertex Cover, Independent Set, MAX-CUT & General TSP -/

section GallaiAndCNF3Graph

/-- `[PROVED]` Complement bijection between independent sets and vertex covers:
`S` is an independent set in `G` iff `Sᶜ` is a vertex cover of `G`. -/
lemma isIndepSet_iff_isVertexCover_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    G.IsIndepSet (S : Set V) ↔ IsVertexCover G Sᶜ := by
  constructor
  · intro hS u v hadj
    by_contra h
    push Not at h
    simp only [Finset.mem_compl, not_not] at h
    exact hS h.1 h.2 (G.ne_of_adj hadj) hadj
  · intro hC u hu v hv _ hadj
    rcases hC u v hadj with hu' | hv'
    · exact (Finset.mem_compl.mp hu') hu
    · exact (Finset.mem_compl.mp hv') hv

/-- `[PROVED]` **Gallai Duality (`indepNum_add_vertexCoverNum`)**:
For every finite simple graph `G` on `V`, `indepNum G + vertexCoverNum G = Fintype.card V`. -/
theorem indepNum_add_vertexCoverNum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    indepNum G + vertexCoverNum G = Fintype.card V := by
  apply le_antisymm
  · obtain ⟨I, hI, hIcard⟩ := exists_indepSet_card_eq_indepNum G
    have hC : IsVertexCover G Iᶜ := (isIndepSet_iff_isVertexCover_compl G I).mp hI
    have hle : vertexCoverNum G ≤ Iᶜ.card := vertexCoverNum_le_of_isVertexCover G hC
    have hcomp : I.card + Iᶜ.card = Fintype.card V := Finset.card_add_card_compl I
    omega
  · obtain ⟨C, hC, hCcard⟩ := exists_vertexCover_card_eq_vertexCoverNum G
    have hI : G.IsIndepSet ((Cᶜ : Finset V) : Set V) := by
      rw [isIndepSet_iff_isVertexCover_compl, compl_compl]
      exact hC
    have hle : Cᶜ.card ≤ indepNum G := le_indepNum_of_isIndepSet G hI
    have hcomp : C.card + Cᶜ.card = Fintype.card V := Finset.card_add_card_compl C
    omega

/-- Standard 3-SAT → Independent Set / Vertex Cover conflict graph:
vertices are literal occurrences `(i, p) : Fin φ.length × Fin 3`; edges connect literal
occurrences within the same clause (forming a triangle per clause) or contradictory literals
(`l1.var = l2.var ∧ l1.neg ≠ l2.neg`). -/
def cnf3ToIndepGraph {n : ℕ} (φ : CNF3Formula n) : SimpleGraph (Fin φ.length × Fin 3) where
  Adj v₁ v₂ :=
    (v₁.1 = v₂.1 ∧ v₁.2 ≠ v₂.2) ∨
    (let l₁ := (φ[v₁.1]).lit v₁.2
     let l₂ := (φ[v₂.1]).lit v₂.2
     l₁.var = l₂.var ∧ l₁.neg ≠ l₂.neg)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2⟩ | ⟨hv, hn⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨hv.symm, hn.symm⟩⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨_, hne⟩ | ⟨_, hne⟩
    · exact hne rfl
    · exact hne rfl⟩

/-- `[PROVED]` Exact Independent Set reduction from MAX-3SAT:
`indepNum (cnf3ToIndepGraph φ) = cnf3OptSatCount φ`. -/
theorem indepNum_cnf3ToIndepGraph {n : ℕ} (φ : CNF3Formula n) :
    indepNum (cnf3ToIndepGraph φ) = cnf3OptSatCount φ := by
  classical
  apply le_antisymm
  · rw [indepNum_le_iff]
    intro I hI
    -- Build an assignment a making every literal occurrence in I evaluate to true
    let a : Fin n → Bool := fun v =>
      if h : ∃ u ∈ I, ((φ[u.1]).lit u.2).var = v then
        !((φ[(Classical.choose h).1]).lit (Classical.choose h).2).neg
      else false
    have hI_true : ∀ u ∈ I, ((φ[u.1]).lit u.2).eval a = true := by
      intro u hu
      rw [Literal.eval_eq_true_iff]
      have hex : ∃ u' ∈ I, ((φ[u'.1]).lit u'.2).var = ((φ[u.1]).lit u.2).var := ⟨u, hu, rfl⟩
      simp only [a, dif_pos hex]
      have hu'spec := Classical.choose_spec hex
      have hneg_eq : ((φ[(Classical.choose hex).1]).lit (Classical.choose hex).2).neg =
          ((φ[u.1]).lit u.2).neg := by
        by_contra hne
        have hu_ne : Classical.choose hex ≠ u := by
          intro heq
          exact hne (congrArg (fun x : Fin φ.length × Fin 3 => ((φ[x.1]).lit x.2).neg) heq)
        exact hI hu'spec.1 hu hu_ne (Or.inr ⟨hu'spec.2, hne⟩)
      rw [hneg_eq]
    have hcard : I.card ≤ cnf3SatCount φ a := by
      rw [cnf3SatCount_eq_card_fin]
      refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
      · intro u hu
        rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, (Clause3.eval_eq_true_iff (φ[u.1]) a).mpr ⟨u.2, hI_true u hu⟩⟩
      · intro u₁ hu₁ u₂ hu₂ hfst
        by_contra hne
        have hsnd : u₁.2 ≠ u₂.2 := fun h2 => hne (Prod.ext hfst h2)
        exact hI hu₁ hu₂ hne (Or.inl ⟨hfst, hsnd⟩)
    exact le_trans hcard (cnf3SatCount_le_opt φ a)
  · obtain ⟨a, ha⟩ := exists_cnf3_opt_assign φ
    -- For each satisfied clause i, choose one literal index p_i that evaluates to true
    let satClauses : Finset (Fin φ.length) :=
      Finset.univ.filter (fun i : Fin φ.length => (φ[i]).eval a = true)
    let pickLit (i : Fin φ.length) : Fin 3 :=
      if h : ∃ p : Fin 3, ((φ[i]).lit p).eval a = true then Classical.choose h else ⟨0, by decide⟩
    let I : Finset (Fin φ.length × Fin 3) := satClauses.image (fun i => (i, pickLit i))
    have hI_indep : (cnf3ToIndepGraph φ).IsIndepSet (I : Set (Fin φ.length × Fin 3)) := by
      intro u₁ hu₁ u₂ hu₂ hne hadj
      simp only [I, Finset.coe_image, Set.mem_image, Finset.mem_coe, satClauses,
        Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
      rcases hu₁ with ⟨i₁, hi₁, rfl⟩
      rcases hu₂ with ⟨i₂, hi₂, rfl⟩
      rcases hadj with ⟨hfst, hsnd⟩ | ⟨hvar, hneg⟩
      · dsimp only at hfst hsnd
        subst hfst
        exact hsnd rfl
      · have hex₁ : ∃ p : Fin 3, ((φ[i₁]).lit p).eval a = true :=
          (Clause3.eval_eq_true_iff (φ[i₁]) a).mp hi₁
        have hex₂ : ∃ p : Fin 3, ((φ[i₂]).lit p).eval a = true :=
          (Clause3.eval_eq_true_iff (φ[i₂]) a).mp hi₂
        have ht₁ : ((φ[i₁]).lit (pickLit i₁)).eval a = true := by
          simp only [pickLit, dif_pos hex₁]
          exact Classical.choose_spec hex₁
        have ht₂ : ((φ[i₂]).lit (pickLit i₂)).eval a = true := by
          simp only [pickLit, dif_pos hex₂]
          exact Classical.choose_spec hex₂
        rw [Literal.eval_eq_true_iff] at ht₁ ht₂
        dsimp only at hvar hneg
        rw [hvar] at ht₁
        have hbn : (!((φ[i₁]).lit (pickLit i₁)).neg) = (!((φ[i₂]).lit (pickLit i₂)).neg) :=
          ht₁.symm.trans ht₂
        exact hneg (Bool.not_inj hbn)
    have hI_card : I.card = satClauses.card := by
      refine Finset.card_image_of_injOn ?_
      intro i₁ _ i₂ _ h
      exact congrArg Prod.fst h
    calc
      cnf3OptSatCount φ = cnf3SatCount φ a := ha.symm
      _ = satClauses.card := cnf3SatCount_eq_card_fin φ a
      _ = I.card := hI_card.symm
      _ ≤ indepNum (cnf3ToIndepGraph φ) := le_indepNum_of_isIndepSet _ hI_indep

/-- `[PROVED]` Exact Vertex Cover reduction from MAX-3SAT via Gallai duality:
`vertexCoverNum (cnf3ToIndepGraph φ) = 3 * φ.length - cnf3OptSatCount φ`. -/
theorem vertexCoverNum_cnf3ToIndepGraph {n : ℕ} (φ : CNF3Formula n) :
    vertexCoverNum (cnf3ToIndepGraph φ) = 3 * φ.length - cnf3OptSatCount φ := by
  have hgallai := indepNum_add_vertexCoverNum (cnf3ToIndepGraph φ)
  rw [indepNum_cnf3ToIndepGraph φ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hgallai
  omega

/-- Bundled finite simple graph instance on `Fin m` (`m > 0`). -/
structure FiniteGraphInst where
  m : ℕ
  hm : m ≠ 0
  graph : SimpleGraph (Fin m)

/-- Maximum Independent Set (fraction of vertices `α(G) / m`) as a `MaxOptInstance`. -/
noncomputable def maxIndepFracOpt (I : FiniteGraphInst) : MaxOptInstance where
  Solution := Finset (Fin I.m)
  feasible S := I.graph.IsIndepSet (S : Set (Fin I.m))
  value S := (S.card : ℝ) / (I.m : ℝ)
  opt := (indepNum I.graph : ℝ) / (I.m : ℝ)
  opt_achieved := by
    obtain ⟨S, hS, hScard⟩ := exists_indepSet_card_eq_indepNum I.graph
    exact ⟨S, hS, by rw [hScard]⟩
  value_le_opt S hS := by
    have hpos : (0 : ℝ) < (I.m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero I.hm)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_indepNum_of_isIndepSet I.graph hS))
      (le_of_lt hpos)

/-- Minimum Vertex Cover (fraction of vertices `τ(G) / m`) as a `MinOptInstance`. -/
noncomputable def minVertexCoverFracOpt (I : FiniteGraphInst) : MinOptInstance where
  Solution := Finset (Fin I.m)
  feasible S := IsVertexCover I.graph S
  value S := (S.card : ℝ) / (I.m : ℝ)
  opt := (vertexCoverNum I.graph : ℝ) / (I.m : ℝ)
  opt_achieved := by
    obtain ⟨S, hS, hScard⟩ := exists_vertexCover_card_eq_vertexCoverNum I.graph
    exact ⟨S, hS, by rw [hScard]⟩
  opt_le_value S hS := by
    have hpos : (0 : ℝ) < (I.m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero I.hm)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (vertexCoverNum_le_of_isVertexCover I.graph hS))
      (le_of_lt hpos)

/-- Reindex `cnf3ToIndepGraph` onto `Fin (3 * I.formula.length)`. -/
def cnf3ToGraphInst (I : NonemptyCNF3) : FiniteGraphInst where
  m := 3 * I.formula.length
  hm := by have := I.nonempty; omega
  graph :=
    let e : Fin (3 * I.formula.length) ≃ Fin I.formula.length × Fin 3 :=
      (finCongr (Nat.mul_comm 3 I.formula.length)).trans finProdFinEquiv.symm
    SimpleGraph.comap e (cnf3ToIndepGraph I.formula)

lemma indepNum_comap_equiv {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (e : V ≃ W) (G : SimpleGraph W) :
    indepNum (SimpleGraph.comap e G) = indepNum G := by
  apply le_antisymm
  · rw [indepNum_le_iff]
    intro S hS
    have hImg : G.IsIndepSet ((S.image e : Finset W) : Set W) := by
      intro w₁ hw₁ w₂ hw₂ hne hadj
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hw₁ hw₂
      rcases hw₁ with ⟨v₁, hv₁, rfl⟩
      rcases hw₂ with ⟨v₂, hv₂, rfl⟩
      exact hS hv₁ hv₂ (fun h => hne (congrArg e h)) hadj
    have hcard : (S.image e).card = S.card := Finset.card_image_of_injective S e.injective
    rw [← hcard]
    exact le_indepNum_of_isIndepSet G hImg
  · rw [indepNum_le_iff]
    intro S hS
    have hImg : (SimpleGraph.comap e G).IsIndepSet ((S.image e.symm : Finset V) : Set V) := by
      intro v₁ hv₁ v₂ hv₂ hne hadj
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hv₁ hv₂
      rcases hv₁ with ⟨w₁, hw₁, rfl⟩
      rcases hv₂ with ⟨w₂, hw₂, rfl⟩
      have hadj' : G.Adj w₁ w₂ := by simpa [SimpleGraph.comap] using hadj
      exact hS hw₁ hw₂ (fun h => hne (congrArg e.symm h)) hadj'
    have hcard : (S.image e.symm).card = S.card :=
      Finset.card_image_of_injective S e.symm.injective
    rw [← hcard]
    exact le_indepNum_of_isIndepSet (SimpleGraph.comap e G) hImg

lemma indepNum_cnf3ToGraphInst (I : NonemptyCNF3) :
    indepNum (cnf3ToGraphInst I).graph = cnf3OptSatCount I.formula := by
  let e : Fin (3 * I.formula.length) ≃ Fin I.formula.length × Fin 3 :=
    (finCongr (Nat.mul_comm 3 I.formula.length)).trans finProdFinEquiv.symm
  exact (indepNum_comap_equiv e (cnf3ToIndepGraph I.formula)).trans
    (indepNum_cnf3ToIndepGraph I.formula)

/-- `[PROVED]` **MAX-3SAT → Independent Set Constant-Gap Reduction (`gap3sat_to_gapIndepSet`)**:
`Gap-3SAT(c, s)` reduces deterministically to `Gap-IS(c / 3, s / 3)`. -/
theorem gap3sat_to_gapIndepSet (c s : ℝ) (hcs : s < c) :
    GapPreservingReduction
      (maxGapProblem max3SatOpt (fun _ => c) (fun _ => s) (fun _ => hcs))
      (maxGapProblem maxIndepFracOpt (fun _ => c / 3) (fun _ => s / 3) (fun _ => by linarith))
      cnf3ToGraphInst := by
  have hopt_eq : ∀ I : NonemptyCNF3,
      (maxIndepFracOpt (cnf3ToGraphInst I)).opt = cnf3OptVal I.formula / 3 := by
    intro I
    dsimp only [maxIndepFracOpt]
    rw [indepNum_cnf3ToGraphInst I]
    change (cnf3OptSatCount I.formula : ℝ) / ((3 * I.formula.length : ℕ) : ℝ) = _
    unfold cnf3OptVal
    simp only [I.nonempty, ↓reduceIte]
    push_cast
    ring
  constructor
  · intro I hI
    change c / 3 ≤ (maxIndepFracOpt (cnf3ToGraphInst I)).opt
    change c ≤ cnf3OptVal I.formula at hI
    rw [hopt_eq I]
    linarith
  · intro I hI
    change (maxIndepFracOpt (cnf3ToGraphInst I)).opt ≤ s / 3
    change cnf3OptVal I.formula ≤ s at hI
    rw [hopt_eq I]
    linarith

/-- `[PROVED]` **MAX-3SAT → Vertex Cover Constant-Gap Reduction (`gap3sat_to_gapVertexCover`)**:
`Gap-3SAT(c, s)` reduces deterministically to `Gap-VC((3 - c) / 3, (3 - s) / 3)` (yielding
Vertex Cover inapproximability ratio `(3 - s) / (3 - c)`, e.g. `17 / 16` from `7 / 8`-3SAT). -/
theorem gap3sat_to_gapVertexCover (c s : ℝ) (hcs : s < c) :
    GapPreservingReduction
      (maxGapProblem max3SatOpt (fun _ => c) (fun _ => s) (fun _ => hcs))
      (minGapProblem minVertexCoverFracOpt (fun _ => (3 - c) / 3) (fun _ => (3 - s) / 3)
        (fun _ => by linarith))
      cnf3ToGraphInst := by
  have hopt_eq : ∀ I : NonemptyCNF3,
      (minVertexCoverFracOpt (cnf3ToGraphInst I)).opt = (3 - cnf3OptVal I.formula) / 3 := by
    intro I
    have hgallai := indepNum_add_vertexCoverNum (cnf3ToGraphInst I).graph
    rw [Fintype.card_fin] at hgallai
    have hind : indepNum (cnf3ToGraphInst I).graph = cnf3OptSatCount I.formula :=
      indepNum_cnf3ToGraphInst I
    have hvc : (vertexCoverNum (cnf3ToGraphInst I).graph : ℝ) =
        (3 * I.formula.length : ℝ) - (cnf3OptSatCount I.formula : ℝ) := by
      have hnat0 : cnf3OptSatCount I.formula + vertexCoverNum (cnf3ToGraphInst I).graph =
          3 * I.formula.length := by
        rw [← hind]
        exact hgallai
      have hnat : (cnf3OptSatCount I.formula : ℝ) + (vertexCoverNum (cnf3ToGraphInst I).graph : ℝ) =
          (3 * I.formula.length : ℝ) := by
        exact_mod_cast hnat0
      linarith
    dsimp only [minVertexCoverFracOpt]
    change (vertexCoverNum (cnf3ToGraphInst I).graph : ℝ) / ((3 * I.formula.length : ℕ) : ℝ) = _
    rw [hvc]
    unfold cnf3OptVal
    simp only [I.nonempty, ↓reduceIte]
    have hpos : (I.formula.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr I.nonempty
    push_cast
    field_simp [hpos]
  constructor
  · intro I hI
    change (minVertexCoverFracOpt (cnf3ToGraphInst I)).opt ≤ (3 - c) / 3
    change c ≤ cnf3OptVal I.formula at hI
    rw [hopt_eq I]
    linarith
  · intro I hI
    change (3 - s) / 3 ≤ (minVertexCoverFracOpt (cnf3ToGraphInst I)).opt
    change cnf3OptVal I.formula ≤ s at hI
    rw [hopt_eq I]
    linarith

end GallaiAndCNF3Graph

/-! ### Vertex Cover 2-Approximation via Maximal Matching -/

section VertexCoverTwoApprox

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A set `M` of ordered edges `(u, v)` is a matching in `G` if every pair is an edge of `G` and
distinct pairs share no endpoints. -/
def IsMatching (G : SimpleGraph V) (M : Finset (V × V)) : Prop :=
  (∀ e ∈ M, G.Adj e.1 e.2) ∧
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
    e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2)

/-- The set of endpoints covered by a matching `M`. -/
def matchingEndpoints (M : Finset (V × V)) : Finset V :=
  M.image Prod.fst ∪ M.image Prod.snd

/-- A matching `M` is maximal if every edge of `G` has at least one endpoint in `M`. -/
def IsMaximalMatching (G : SimpleGraph V) (M : Finset (V × V)) : Prop :=
  IsMatching G M ∧ ∀ u v : V, G.Adj u v → u ∈ matchingEndpoints M ∨ v ∈ matchingEndpoints M

omit [Fintype V] in
/-- `[PROVED]` Every matching `M` covers exactly `2 * M.card` vertices. -/
lemma card_matchingEndpoints_eq (G : SimpleGraph V) {M : Finset (V × V)} (hM : IsMatching G M) :
    (matchingEndpoints M).card = 2 * M.card := by
  unfold matchingEndpoints
  have hdisj : Disjoint (M.image Prod.fst) (M.image Prod.snd) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_image.mp hv1 with ⟨e₁, he₁, rfl⟩
    rcases Finset.mem_image.mp hv2 with ⟨e₂, he₂, heq⟩
    by_cases h : e₁ = e₂
    · subst h
      exact G.ne_of_adj (hM.1 e₁ he₁) heq.symm
    · exact (hM.2 e₁ he₁ e₂ he₂ h).2.1 heq.symm
  have hfst : (M.image Prod.fst).card = M.card := by
    refine Finset.card_image_of_injOn ?_
    intro e₁ he₁ e₂ he₂ h
    by_contra hne
    exact (hM.2 e₁ he₁ e₂ he₂ hne).1 h
  have hsnd : (M.image Prod.snd).card = M.card := by
    refine Finset.card_image_of_injOn ?_
    intro e₁ he₁ e₂ he₂ h
    by_contra hne
    exact (hM.2 e₁ he₁ e₂ he₂ hne).2.2.2 h
  rw [Finset.card_union_of_disjoint hdisj, hfst, hsnd, two_mul]

omit [Fintype V] in
/-- `[PROVED]` Weak duality between matchings and vertex covers: for every matching `M` and every
vertex cover `C` of `G`, `M.card ≤ C.card`. -/
theorem matching_card_le_vertexCover (G : SimpleGraph V) {M : Finset (V × V)} {C : Finset V}
    (hM : IsMatching G M) (hC : IsVertexCover G C) :
    M.card ≤ C.card := by
  classical
  let pick : V × V → V := fun e => if e.1 ∈ C then e.1 else e.2
  refine Finset.card_le_card_of_injOn pick ?_ ?_
  · intro e he
    have hadj := hM.1 e he
    rcases hC e.1 e.2 hadj with h1 | h2
    · simp [pick, h1]
    · by_cases h1 : e.1 ∈ C
      · simp [pick, h1]
      · simp [pick, h1, h2]
  · intro e₁ he₁ e₂ he₂ hpick
    by_contra hne
    have hd := hM.2 e₁ he₁ e₂ he₂ hne
    unfold pick at hpick
    split_ifs at hpick
    · exact hd.1 hpick
    · exact hd.2.1 hpick
    · exact hd.2.2.1 hpick
    · exact hd.2.2.2 hpick

/-- `[PROVED]` Every matching has cardinality at most `vertexCoverNum G`. -/
theorem matching_card_le_vertexCoverNum (G : SimpleGraph V) {M : Finset (V × V)}
    (hM : IsMatching G M) : M.card ≤ vertexCoverNum G := by
  obtain ⟨C, hC, hCcard⟩ := exists_vertexCover_card_eq_vertexCoverNum G
  rw [← hCcard]
  exact matching_card_le_vertexCover G hM hC

/-- `[PROVED]` **Vertex Cover 2-Approximation Upper Bound
(`vertexCover_two_approx_of_maximal_matching`)**:
For any maximal matching `M` of `G`, its endpoints `matchingEndpoints M` form a valid vertex
cover of size `2 * M.card ≤ 2 * vertexCoverNum G`. -/
theorem vertexCover_two_approx_of_maximal_matching (G : SimpleGraph V) {M : Finset (V × V)}
    (hM : IsMaximalMatching G M) :
    IsVertexCover G (matchingEndpoints M) ∧
    (matchingEndpoints M).card = 2 * M.card ∧
    (matchingEndpoints M).card ≤ 2 * vertexCoverNum G := by
  refine ⟨hM.2, card_matchingEndpoints_eq G hM.1, ?_⟩
  rw [card_matchingEndpoints_eq G hM.1]
  exact Nat.mul_le_mul_left 2 (matching_card_le_vertexCoverNum G hM.1)

/-- `[PROVED]` Every finite graph has a maximal matching. -/
theorem exists_maximal_matching (G : SimpleGraph V) :
    ∃ M : Finset (V × V), IsMaximalMatching G M := by
  classical
  have hne : (Finset.univ.filter (fun M : Finset (V × V) => IsMatching G M)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, ⟨by simp, by simp⟩⟩⟩
  obtain ⟨M, hMmem, hMmax⟩ := Finset.exists_max_image _ Finset.card hne
  have hM : IsMatching G M := (Finset.mem_filter.mp hMmem).2
  refine ⟨M, hM, ?_⟩
  intro u v hadj
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hu, hv⟩
  have hnotmem : (u, v) ∉ M := by
    intro hmem
    exact hu (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(u, v), hmem, rfl⟩))
  have hM' : IsMatching G (insert (u, v) M) := by
    refine ⟨?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | heM
      · exact hadj
      · exact hM.1 e heM
    · intro e₁ he₁ e₂ he₂ hne_e
      have hdisj_uv : ∀ e ∈ M, u ≠ e.1 ∧ u ≠ e.2 ∧ v ≠ e.1 ∧ v ≠ e.2 := by
        intro e he
        refine ⟨?_, ?_, ?_, ?_⟩
        · rintro rfl; exact hu (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, he, rfl⟩))
        · rintro rfl; exact hu (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, he, rfl⟩))
        · rintro rfl; exact hv (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, he, rfl⟩))
        · rintro rfl; exact hv (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, he, rfl⟩))
      rcases Finset.mem_insert.mp he₁ with rfl | he₁M <;>
      rcases Finset.mem_insert.mp he₂ with rfl | he₂M
      · exact False.elim (hne_e rfl)
      · exact hdisj_uv e₂ he₂M
      · rcases hdisj_uv e₁ he₁M with ⟨h1, h2, h3, h4⟩
        exact ⟨h1.symm, h3.symm, h2.symm, h4.symm⟩
      · exact hM.2 e₁ he₁M e₂ he₂M hne_e
  have hle := hMmax (insert (u, v) M) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM'⟩)
  rw [Finset.card_insert_of_notMem hnotmem] at hle
  omega

/-- `[PROVED]` Every finite graph has a 2-approximate vertex cover. -/
theorem exists_vertexCover_two_approx (G : SimpleGraph V) :
    ∃ S : Finset V, IsVertexCover G S ∧ S.card ≤ 2 * vertexCoverNum G := by
  obtain ⟨M, hM⟩ := exists_maximal_matching G
  obtain ⟨hvc, _, hle⟩ := vertexCover_two_approx_of_maximal_matching G hM
  exact ⟨matchingEndpoints M, hvc, hle⟩

end VertexCoverTwoApprox

/-! ### MAX-CUT `1/2`-Approximation (Probabilistic Averaging & 1-Flip Local Search) -/

section MaxCut

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of ordered adjacent pairs `(u, v)` in `G` (equals `2 * |E(G)|`). -/
noncomputable def dirEdgeCount (G : SimpleGraph V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)).card

/-- Number of ordered adjacent pairs `(u, v)` crossing cut `S : V → Bool` (equals `2 * |E(S, Sᶜ)|`). -/
noncomputable def cutDirEdgeCount (G : SimpleGraph V) (S : V → Bool) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ S p.1 ≠ S p.2)).card

/-- Number of unordered edges `|E(G)|`. -/
noncomputable def totalEdgeCount (G : SimpleGraph V) : ℕ := by
  classical
  exact G.edgeFinset.card

/-- Number of unordered edges crossing cut `S : V → Bool`. -/
noncomputable def cutEdgeCount (G : SimpleGraph V) (S : V → Bool) : ℕ := by
  classical
  let crosses : Sym2 V → Prop :=
    Sym2.lift ⟨fun u v => S u ≠ S v, fun _ _ => propext ne_comm⟩
  exact (G.edgeFinset.filter crosses).card

/-- `[PROVED]` Double-counting relation between directed and undirected edge counts:
`dirEdgeCount G = 2 * totalEdgeCount G`. -/
lemma dirEdgeCount_eq_two_mul_totalEdgeCount (G : SimpleGraph V) :
    dirEdgeCount G = 2 * totalEdgeCount G := by
  classical
  unfold dirEdgeCount totalEdgeCount
  have hsum :
      (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)).card =
      ∑ e ∈ G.edgeFinset,
        (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ s(p.1, p.2) = e)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        SimpleGraph.mem_edgeFinset]
      constructor
      · intro hp
        exact ⟨s(p.1, p.2), hp, hp, rfl⟩
      · rintro ⟨_, _, hp, _⟩
        exact hp
    · intro e₁ _ e₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.2.symm.trans h2.2.2)
  rw [hsum]
  have hfiber : ∀ e ∈ G.edgeFinset,
      (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ s(p.1, p.2) = e)).card = 2 := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
      have hne : u ≠ v := G.ne_of_adj hadj
      have hset :
          Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ s(p.1, p.2) = s(u, v)) =
          {(u, v), (v, u)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
        constructor
        · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · left; exact ⟨rfl, rfl⟩
          · right; exact ⟨rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hadj, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨hadj.symm, Or.inr ⟨rfl, rfl⟩⟩
      rw [hset, Finset.card_pair]
      intro hp
      exact hne (congrArg Prod.fst hp)
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]

/-- `[PROVED]` Double-counting relation between directed and undirected cut edge counts:
`cutDirEdgeCount G S = 2 * cutEdgeCount G S`. -/
lemma cutDirEdgeCount_eq_two_mul_cutEdgeCount (G : SimpleGraph V) (S : V → Bool) :
    cutDirEdgeCount G S = 2 * cutEdgeCount G S := by
  classical
  unfold cutDirEdgeCount cutEdgeCount
  let crosses : Sym2 V → Prop :=
    Sym2.lift ⟨fun u v => S u ≠ S v, fun _ _ => propext ne_comm⟩
  have hsum :
      (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ S p.1 ≠ S p.2)).card =
      ∑ e ∈ G.edgeFinset.filter crosses,
        (Finset.univ.filter (fun p : V × V =>
          (G.Adj p.1 p.2 ∧ S p.1 ≠ S p.2) ∧ s(p.1, p.2) = e)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        SimpleGraph.mem_edgeFinset]
      constructor
      · intro ⟨hadj, hcut⟩
        exact ⟨s(p.1, p.2), ⟨hadj, hcut⟩, ⟨hadj, hcut⟩, rfl⟩
      · rintro ⟨_, _, hp, _⟩
        exact hp
    · intro e₁ _ e₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.2.symm.trans h2.2.2)
  rw [hsum]
  have hfiber : ∀ e ∈ G.edgeFinset.filter crosses,
      (Finset.univ.filter (fun p : V × V =>
        (G.Adj p.1 p.2 ∧ S p.1 ≠ S p.2) ∧ s(p.1, p.2) = e)).card = 2 := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rcases Finset.mem_filter.mp he with ⟨hadj', hcut'⟩
      have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp hadj'
      have hcut : S u ≠ S v := hcut'
      have hne : u ≠ v := G.ne_of_adj hadj
      have hset :
          Finset.univ.filter (fun p : V × V =>
            (G.Adj p.1 p.2 ∧ S p.1 ≠ S p.2) ∧ s(p.1, p.2) = s(u, v)) =
          {(u, v), (v, u)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
        constructor
        · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · left; exact ⟨rfl, rfl⟩
          · right; exact ⟨rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨hadj, hcut⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨hadj.symm, hcut.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [hset, Finset.card_pair]
      intro hp
      exact hne (congrArg Prod.fst hp)
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]

/-- `[PROVED]` Exact probabilistic averaging identity for MAX-CUT:
`2 * ∑ S : V → Bool, cutDirEdgeCount G S = dirEdgeCount G * 2^(Fintype.card V)`. -/
theorem two_mul_sum_cutDirEdgeCount (G : SimpleGraph V) :
    2 * ∑ S : V → Bool, cutDirEdgeCount G S = dirEdgeCount G * 2 ^ Fintype.card V := by
  classical
  have hsingle : ∀ u v : V, u ≠ v →
      2 * (Finset.univ.filter (fun S : V → Bool => S u ≠ S v)).card = 2 ^ Fintype.card V := by
    intro u v huv
    let flipU : (V → Bool) → (V → Bool) := fun S => Function.update S u (!S u)
    have hinv : ∀ S, flipU (flipU S) = S := by
      intro S; funext x; unfold flipU
      by_cases hx : x = u
      · subst hx; simp
      · simp [Function.update_of_ne hx]
    have hbij :
        (Finset.univ.filter (fun S : V → Bool => S u ≠ S v)).card =
        (Finset.univ.filter (fun S : V → Bool => S u = S v)).card := by
      refine Finset.card_bij (fun S _ => flipU S) ?_ ?_ ?_
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
        unfold flipU
        rw [Function.update_self, Function.update_of_ne huv.symm]
        cases hSu : S u <;> cases hSv : S v <;> simp_all
      · intro S₁ _ S₂ _ h
        have h1 := congrArg flipU h
        rwa [hinv, hinv] at h1
      · intro S hS
        refine ⟨flipU S, ?_, hinv S⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
        unfold flipU
        rw [Function.update_self, Function.update_of_ne huv.symm]
        cases hSu : S u <;> cases hSv : S v <;> simp_all
    have hpart := PCPTheorem.card_filter_add_card_filter_not
      (Finset.univ : Finset (V → Bool)) (fun S => S u ≠ S v)
    have hnot :
        Finset.univ.filter (fun S : V → Bool => ¬ S u ≠ S v) =
        Finset.univ.filter (fun S : V → Bool => S u = S v) := by
      ext S; simp
    rw [hnot, Finset.card_univ, Fintype.card_pi] at hpart
    simp only [Fintype.card_bool, Finset.prod_const, Finset.card_univ] at hpart
    omega
  unfold cutDirEdgeCount dirEdgeCount
  have hswap :
      ∑ S : V → Bool, (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ S p.1 ≠ S p.2)).card =
      ∑ p ∈ Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2),
        (Finset.univ.filter (fun S : V → Bool => S p.1 ≠ S p.2)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro p _
    by_cases hp : G.Adj p.1 p.2
    · simp [hp]
    · simp [hp]
  rw [hswap, Finset.mul_sum]
  have hterm : ∀ p ∈ Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2),
      2 * (Finset.univ.filter (fun S : V → Bool => S p.1 ≠ S p.2)).card = 2 ^ Fintype.card V := by
    intro p hp
    exact hsingle p.1 p.2 (G.ne_of_adj (Finset.mem_filter.mp hp).2)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]

/-- `[PROVED]` **MAX-CUT `1/2`-Approximation (Probabilistic Averaging Proof)**:
Every finite graph `G` has a cut `S` with `dirEdgeCount G ≤ 2 * cutDirEdgeCount G S`. -/
theorem maxCut_half_probabilistic (G : SimpleGraph V) :
    ∃ S : V → Bool, dirEdgeCount G ≤ 2 * cutDirEdgeCount G S := by
  by_contra h
  push Not at h
  have hsum : ∑ S : V → Bool, 2 * cutDirEdgeCount G S <
      ∑ _S : V → Bool, dirEdgeCount G := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty ?_
    intro S _
    exact h S
  rw [← Finset.mul_sum, two_mul_sum_cutDirEdgeCount G, Finset.sum_const, Finset.card_univ,
    Fintype.card_pi] at hsum
  simp only [Fintype.card_bool, Finset.prod_const, Finset.card_univ, smul_eq_mul] at hsum
  rw [mul_comm (2 ^ Fintype.card V)] at hsum
  exact lt_irrefl _ hsum

/-- A cut `S : V → Bool` is 1-flip locally optimal if flipping no single vertex strictly increases
the number of cut edges. -/
def IsLocalOptCut (G : SimpleGraph V) (S : V → Bool) : Prop :=
  ∀ v : V, cutDirEdgeCount G (Function.update S v (!S v)) ≤ cutDirEdgeCount G S

/-- `[PROVED]` Every finite graph has a 1-flip locally optimal cut. -/
theorem exists_localOptCut (G : SimpleGraph V) :
    ∃ S : V → Bool, IsLocalOptCut G S := by
  obtain ⟨S, _, hSmax⟩ := Finset.exists_max_image Finset.univ
    (fun S : V → Bool => cutDirEdgeCount G S) Finset.univ_nonempty
  exact ⟨S, fun v => hSmax _ (Finset.mem_univ _)⟩

/-- `[PROVED]` **MAX-CUT `1/2`-Approximation (1-Flip Local-Search Proof)**:
Every 1-flip locally optimal cut `S` satisfies `dirEdgeCount G ≤ 2 * cutDirEdgeCount G S`. -/
theorem maxCut_half_of_local_opt (G : SimpleGraph V) {S : V → Bool} (hS : IsLocalOptCut G S) :
    dirEdgeCount G ≤ 2 * cutDirEdgeCount G S := by
  classical
  -- Degree, cut-degree, and same-side-degree at each vertex v
  let degV (v : V) : ℕ := (Finset.univ.filter (fun w : V => G.Adj v w)).card
  let cutDeg (v : V) : ℕ := (Finset.univ.filter (fun w : V => G.Adj v w ∧ S v ≠ S w)).card
  let sameDeg (v : V) : ℕ := (Finset.univ.filter (fun w : V => G.Adj v w ∧ S v = S w)).card
  have hdeg_split : ∀ v : V, cutDeg v + sameDeg v = degV v := by
    intro v
    have hpart := PCPTheorem.card_filter_add_card_filter_not
      (Finset.univ.filter (fun w : V => G.Adj v w)) (fun w => S v ≠ S w)
    have h1 : (Finset.univ.filter (fun w : V => G.Adj v w)).filter (fun w => S v ≠ S w) =
        Finset.univ.filter (fun w : V => G.Adj v w ∧ S v ≠ S w) := by
      ext w; simp
    have h2 : (Finset.univ.filter (fun w : V => G.Adj v w)).filter (fun w => ¬ S v ≠ S w) =
        Finset.univ.filter (fun w : V => G.Adj v w ∧ S v = S w) := by
      ext w; simp
    rw [h1, h2] at hpart
    exact hpart
  -- Key 1-flip identity: flipping v changes cutDirEdgeCount by replacing 2*cutDeg v with 2*sameDeg v
  have hlocal_v : ∀ v : V, sameDeg v ≤ cutDeg v := by
    intro v
    let S' : V → Bool := Function.update S v (!S v)
    have hstep := hS v
    -- Partition ordered pairs (a, b) into incident-to-v and non-incident-to-v
    let inc (p : V × V) : Prop := p.1 = v ∨ p.2 = v
    have hsplit_fn : ∀ T : V → Bool,
        cutDirEdgeCount G T =
        (Finset.univ.filter (fun p : V × V => (G.Adj p.1 p.2 ∧ T p.1 ≠ T p.2) ∧ inc p)).card +
        (Finset.univ.filter (fun p : V × V => (G.Adj p.1 p.2 ∧ T p.1 ≠ T p.2) ∧ ¬ inc p)).card := by
      intro T
      unfold cutDirEdgeCount
      have hp := PCPTheorem.card_filter_add_card_filter_not
        (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ T p.1 ≠ T p.2)) inc
      have ha : (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ T p.1 ≠ T p.2)).filter inc =
          Finset.univ.filter (fun p : V × V => (G.Adj p.1 p.2 ∧ T p.1 ≠ T p.2) ∧ inc p) := by
        ext p; simp
      have hb : (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ T p.1 ≠ T p.2)).filter (fun p => ¬ inc p) =
          Finset.univ.filter (fun p : V × V => (G.Adj p.1 p.2 ∧ T p.1 ≠ T p.2) ∧ ¬ inc p) := by
        ext p; simp
      rw [ha, hb] at hp
      exact hp.symm
    have hnoninc_eq :
        (Finset.univ.filter (fun p : V × V => (G.Adj p.1 p.2 ∧ S' p.1 ≠ S' p.2) ∧ ¬ inc p)).card =
        (Finset.univ.filter (fun p : V × V => (G.Adj p.1 p.2 ∧ S p.1 ≠ S p.2) ∧ ¬ inc p)).card := by
      congr 1
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, inc, not_or]
      constructor <;> rintro ⟨⟨hadj, hneq⟩, ha, hb⟩ <;> refine ⟨⟨hadj, ?_⟩, ha, hb⟩
      · simpa [S', Function.update_of_ne ha, Function.update_of_ne hb] using hneq
      · simpa [S', Function.update_of_ne ha, Function.update_of_ne hb] using hneq
    have hinc_count : ∀ T : V → Bool,
        (Finset.univ.filter (fun p : V × V => (G.Adj p.1 p.2 ∧ T p.1 ≠ T p.2) ∧ inc p)).card =
        2 * (Finset.univ.filter (fun w : V => G.Adj v w ∧ T v ≠ T w)).card := by
      intro T
      let A := Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ T p.1 ≠ T p.2 ∧ p.1 = v)
      let B := Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ T p.1 ≠ T p.2 ∧ p.2 = v)
      have hunion :
          Finset.univ.filter (fun p : V × V => (G.Adj p.1 p.2 ∧ T p.1 ≠ T p.2) ∧ inc p) = A ∪ B := by
        ext p
        simp only [A, B, inc, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        tauto
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro p h1 h2
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact G.ne_of_adj h1.1 (h1.2.2.trans h2.2.2.symm)
      have hA : A.card = (Finset.univ.filter (fun w : V => G.Adj v w ∧ T v ≠ T w)).card := by
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          rcases hp with ⟨hadj, hneq, rfl⟩
          exact ⟨hadj, hneq⟩
        · intro p₁ hp₁ p₂ hp₂ hsnd
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          exact Prod.ext (hp₁.2.2.trans hp₂.2.2.symm) hsnd
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          exact ⟨(v, w), by simp [A, hw.1, hw.2], rfl⟩
      have hB : B.card = (Finset.univ.filter (fun w : V => G.Adj v w ∧ T v ≠ T w)).card := by
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p hp
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          rcases hp with ⟨hadj, hneq, rfl⟩
          exact ⟨hadj.symm, hneq.symm⟩
        · intro p₁ hp₁ p₂ hp₂ hfst
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          exact Prod.ext hfst (hp₁.2.2.trans hp₂.2.2.symm)
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          exact ⟨(w, v), by simp [B, hw.1.symm, hw.2.symm], rfl⟩
      rw [hunion, Finset.card_union_of_disjoint hdisj, hA, hB, two_mul]
    have hS'_inc :
        (Finset.univ.filter (fun w : V => G.Adj v w ∧ S' v ≠ S' w)).card = sameDeg v := by
      congr 1
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hadj, hneq⟩
        refine ⟨hadj, ?_⟩
        have hvw : w ≠ v := (G.ne_of_adj hadj).symm
        simp only [S', Function.update_self, Function.update_of_ne hvw] at hneq
        cases hSv : S v <;> cases hSw : S w <;> simp_all
      · rintro ⟨hadj, heq⟩
        refine ⟨hadj, ?_⟩
        have hvw : w ≠ v := (G.ne_of_adj hadj).symm
        simp only [S', Function.update_self, Function.update_of_ne hvw]
        rw [heq]
        cases S w <;> decide
    rw [hsplit_fn S', hsplit_fn S, hnoninc_eq, hinc_count S', hinc_count S, hS'_inc] at hstep
    change 2 * sameDeg v + _ ≤ 2 * cutDeg v + _ at hstep
    omega
  -- Sum 2 * cutDeg v ≥ degV v over all vertices v
  have hsum_deg : ∑ v : V, degV v = dirEdgeCount G := by
    unfold dirEdgeCount
    simp only [degV, Finset.card_filter]
    rw [← Fintype.sum_prod_type']
  have hsum_cut : ∑ v : V, cutDeg v = cutDirEdgeCount G S := by
    unfold cutDirEdgeCount
    simp only [cutDeg, Finset.card_filter]
    rw [← Fintype.sum_prod_type']
  rw [← hsum_deg, ← hsum_cut, Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro v _
  have h1 := hdeg_split v
  have h2 := hlocal_v v
  omega

/-- `[PROVED]` **MAX-CUT `1/2`-Approximation Existence (`maxCut_half_exists`)**:
Every finite graph `G` has a cut `S` crossing at least half of all directed edges
(`dirEdgeCount G ≤ 2 * cutDirEdgeCount G S`) AND at least half of all unordered edges
(`totalEdgeCount G ≤ 2 * cutEdgeCount G S`). -/
theorem maxCut_half_exists (G : SimpleGraph V) :
    ∃ S : V → Bool,
      dirEdgeCount G ≤ 2 * cutDirEdgeCount G S ∧
      totalEdgeCount G ≤ 2 * cutEdgeCount G S := by
  obtain ⟨S, hloc⟩ := exists_localOptCut G
  have hdir := maxCut_half_of_local_opt G hloc
  refine ⟨S, hdir, ?_⟩
  rw [dirEdgeCount_eq_two_mul_totalEdgeCount, cutDirEdgeCount_eq_two_mul_cutEdgeCount] at hdir
  omega

end MaxCut

/-! ### General TSP Inapproximability (`tsp_gap_of_hamCycle`) -/

section GeneralTSP

/-- Cyclic successor `(i + 1) mod n` on `Fin n` for `0 < n`. -/
def nextIdx {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩

/-- Total weight of a Hamiltonian tour `π : Equiv.Perm (Fin n)` under edge weights `w`. -/
def tourWeight {n : ℕ} (hn : 0 < n) (w : Fin n → Fin n → ℝ) (π : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i : Fin n, w (π i) (π (nextIdx hn i))

/-- Optimal TSP tour weight over all cyclic orderings `π : Equiv.Perm (Fin n)`. -/
noncomputable def optTourWeight {n : ℕ} (hn : 0 < n) (w : Fin n → Fin n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (tourWeight hn w)

lemma optTourWeight_le {n : ℕ} (hn : 0 < n) (w : Fin n → Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) :
    optTourWeight hn w ≤ tourWeight hn w π :=
  Finset.inf'_le (tourWeight hn w) (Finset.mem_univ π)

lemma exists_optTour {n : ℕ} (hn : 0 < n) (w : Fin n → Fin n → ℝ) :
    ∃ π : Equiv.Perm (Fin n), tourWeight hn w π = optTourWeight hn w := by
  obtain ⟨π, _, hmin⟩ := Finset.exists_min_image Finset.univ (tourWeight hn w) Finset.univ_nonempty
  refine ⟨π, le_antisymm ?_ (optTourWeight_le hn w π)⟩
  unfold optTourWeight
  rw [Finset.le_inf'_iff]
  intro σ _
  exact hmin σ (Finset.mem_univ σ)

/-- A simple graph `G` on `Fin n` (`0 < n`) has a Hamiltonian cycle if there is a permutation
`π : Equiv.Perm (Fin n)` whose cyclic consecutive vertices are all adjacent in `G`. -/
def HasHamCycle {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ π : Equiv.Perm (Fin n), ∀ i : Fin n, G.Adj (π i) (π (nextIdx hn i))

/-- Classic Sahni–Gonzalez (1976) TSP gap weight function for approximation ratio `α`:
edges present in `G` have weight `1`, and non-edges have weight `α * n + 1`. -/
noncomputable def tspWeight {n : ℕ} (G : SimpleGraph (Fin n)) (α : ℝ) (u v : Fin n) : ℝ := by
  classical
  exact if G.Adj u v then 1 else α * (n : ℝ) + 1

/-- `[PROVED]` **General TSP Gap Theorem (`tsp_gap_of_hamCycle`)**:
For any `n ≥ 3`, `α ≥ 1`, and graph `G` on `Fin n`:
1. If `G` has a Hamiltonian cycle, then `optTourWeight (tspWeight G α) = n` (hence `≤ n`).
2. If `G` has no Hamiltonian cycle, then EVERY tour `π` has weight
   `tourWeight (tspWeight G α) π ≥ α * n + n > α * n` (hence `α * n < optTourWeight`).
3. Consequently, `HasHamCycle G ↔ optTourWeight (tspWeight G α) ≤ n`. -/
theorem tsp_gap_of_hamCycle {n : ℕ} (hn3 : 3 ≤ n) (G : SimpleGraph (Fin n))
    (α : ℝ) (hα : 1 ≤ α) :
    let hn : 0 < n := by omega
    (HasHamCycle hn G → optTourWeight hn (tspWeight G α) = (n : ℝ)) ∧
    (¬ HasHamCycle hn G →
      ∀ π : Equiv.Perm (Fin n),
        α * (n : ℝ) + (n : ℝ) ≤ tourWeight hn (tspWeight G α) π ∧
        α * (n : ℝ) < tourWeight hn (tspWeight G α) π) ∧
    (HasHamCycle hn G ↔ optTourWeight hn (tspWeight G α) ≤ (n : ℝ)) := by
  classical
  have hn : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hαn_nonneg : 0 ≤ α * (n : ℝ) := mul_nonneg (by linarith) (le_of_lt hn_pos)
  have hge_one : ∀ u v : Fin n, (1 : ℝ) ≤ tspWeight G α u v := by
    intro u v
    unfold tspWeight
    split_ifs
    · exact le_rfl
    · linarith
  have htour_ge_n : ∀ π : Equiv.Perm (Fin n), (n : ℝ) ≤ tourWeight hn (tspWeight G α) π := by
    intro π
    unfold tourWeight
    calc
      (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by simp
      _ ≤ ∑ i : Fin n, tspWeight G α (π i) (π (nextIdx hn i)) :=
          Finset.sum_le_sum (fun i _ => hge_one _ _)
  have hcomp : HasHamCycle hn G → optTourWeight hn (tspWeight G α) = (n : ℝ) := by
    rintro ⟨π, hπ⟩
    apply le_antisymm
    · calc
        optTourWeight hn (tspWeight G α) ≤ tourWeight hn (tspWeight G α) π :=
          optTourWeight_le hn _ π
        _ = ∑ i : Fin n, (1 : ℝ) := by
            unfold tourWeight
            refine Finset.sum_congr rfl ?_
            intro i _
            unfold tspWeight
            simp [hπ i]
        _ = (n : ℝ) := by simp
    · obtain ⟨σ, hσ⟩ := exists_optTour hn (tspWeight G α)
      rw [← hσ]
      exact htour_ge_n σ
  have hsound : ¬ HasHamCycle hn G →
      ∀ π : Equiv.Perm (Fin n),
        α * (n : ℝ) + (n : ℝ) ≤ tourWeight hn (tspWeight G α) π ∧
        α * (n : ℝ) < tourWeight hn (tspWeight G α) π := by
    intro hno π
    have hex : ∃ i₀ : Fin n, ¬ G.Adj (π i₀) (π (nextIdx hn i₀)) := by
      by_contra hall
      push Not at hall
      exact hno ⟨π, hall⟩
    rcases hex with ⟨i₀, hi₀⟩
    have hsplit :
        tourWeight hn (tspWeight G α) π =
        tspWeight G α (π i₀) (π (nextIdx hn i₀)) +
        ∑ i ∈ Finset.univ.erase i₀, tspWeight G α (π i) (π (nextIdx hn i)) := by
      unfold tourWeight
      exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)).symm
    have hbad : tspWeight G α (π i₀) (π (nextIdx hn i₀)) = α * (n : ℝ) + 1 := by
      unfold tspWeight
      simp [hi₀]
    have hrest : ((n - 1 : ℕ) : ℝ) ≤
        ∑ i ∈ Finset.univ.erase i₀, tspWeight G α (π i) (π (nextIdx hn i)) := by
      calc
        ((n - 1 : ℕ) : ℝ) = ∑ _i ∈ Finset.univ.erase i₀, (1 : ℝ) := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ i₀)]
        _ ≤ ∑ i ∈ Finset.univ.erase i₀, tspWeight G α (π i) (π (nextIdx hn i)) :=
          Finset.sum_le_sum (fun i _ => hge_one _ _)
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      have : (n - 1) + 1 = n := Nat.sub_add_cancel (by omega)
      exact_mod_cast this
    have hge : α * (n : ℝ) + (n : ℝ) ≤ tourWeight hn (tspWeight G α) π := by
      rw [hsplit, hbad]
      linarith
    exact ⟨hge, by linarith⟩
  refine ⟨hcomp, hsound, ?_⟩
  constructor
  · intro h
    rw [hcomp h]
  · intro hle
    by_contra hno
    obtain ⟨π, hπ⟩ := exists_optTour hn (tspWeight G α)
    have hgt := (hsound hno π).2
    rw [hπ] at hgt
    have : (n : ℝ) ≤ α * (n : ℝ) := by
      calc
        (n : ℝ) = 1 * (n : ℝ) := (one_mul _).symm
        _ ≤ α * (n : ℝ) := mul_le_mul_of_nonneg_right hα (le_of_lt hn_pos)
    linarith

/-- Bundled undirected nonnegative General TSP instance on `Fin n` (`n ≥ 3`). -/
structure GeneralTSPInst where
  n : ℕ
  hn3 : 3 ≤ n
  weight : Fin n → Fin n → ℝ
  nonneg : ∀ u v : Fin n, 0 ≤ weight u v
  symm : ∀ u v : Fin n, weight u v = weight v u

/-- General TSP viewed as a `MinOptInstance`. -/
noncomputable def generalTSPOpt (I : GeneralTSPInst) : MinOptInstance where
  Solution := Equiv.Perm (Fin I.n)
  feasible _ := True
  value π := tourWeight (by have := I.hn3; omega) I.weight π
  opt := optTourWeight (by have := I.hn3; omega) I.weight
  opt_achieved := by
    obtain ⟨π, hπ⟩ := exists_optTour (by have := I.hn3; omega) I.weight
    exact ⟨π, trivial, hπ⟩
  opt_le_value π _ := optTourWeight_le (by have := I.hn3; omega) I.weight π

/-- `[PROVED]` Non-vacuity of `MinApproxAlg generalTSPOpt α` for every `α ≥ 1`:
because every `GeneralTSPInst` has nonnegative edge weights, an exact optimal tour achieves
`value ≤ opt ≤ α * opt`, witnessing that `MinApproxAlg generalTSPOpt α` is inhabited. -/
theorem exists_exact_generalTSPOpt_approx (α : ℝ) (hα : 1 ≤ α) :
    ∃ A : (I : GeneralTSPInst) → (generalTSPOpt I).Solution,
      MinApproxAlg generalTSPOpt α A := by
  classical
  refine ⟨fun I => Classical.choose (exists_optTour (by have := I.hn3; omega) I.weight), ?_⟩
  intro I
  refine ⟨trivial, ?_⟩
  have hopt : (generalTSPOpt I).value
      (Classical.choose (exists_optTour (by have := I.hn3; omega) I.weight)) =
      (generalTSPOpt I).opt :=
    Classical.choose_spec (exists_optTour (by have := I.hn3; omega) I.weight)
  have hnonneg : 0 ≤ (generalTSPOpt I).opt := by
    rw [← hopt]
    dsimp only [generalTSPOpt]
    unfold tourWeight
    exact Finset.sum_nonneg fun i _ => I.nonneg _ _
  rw [hopt]
  calc
    (generalTSPOpt I).opt = 1 * (generalTSPOpt I).opt := (one_mul _).symm
    _ ≤ α * (generalTSPOpt I).opt := mul_le_mul_of_nonneg_right hα hnonneg

/-- Bundled Hamiltonian Cycle graph instance on `Fin n` (`n ≥ 3`). -/
structure HamCycleInst where
  n : ℕ
  hn3 : 3 ≤ n
  graph : SimpleGraph (Fin n)

/-- Hamiltonian Cycle decision problem phrased as an exact `GapProblem`. -/
def hamCycleGapProblem : GapProblem HamCycleInst where
  yesSet I := HasHamCycle (by have := I.hn3; omega) I.graph
  noSet I := ¬ HasHamCycle (by have := I.hn3; omega) I.graph
  disjoint _ h := h.2 h.1

/-- Reduction from `HamCycleInst` to `GeneralTSPInst` for any target ratio `α ≥ 0`. -/
noncomputable def hamCycleToTSP (α : ℝ) (hα : 0 ≤ α) (I : HamCycleInst) : GeneralTSPInst where
  n := I.n
  hn3 := I.hn3
  weight := tspWeight I.graph α
  nonneg u v := by
    unfold tspWeight
    split_ifs
    · norm_num
    · have : 0 ≤ α * (I.n : ℝ) := mul_nonneg hα (Nat.cast_nonneg I.n)
      linarith
  symm u v := by
    unfold tspWeight
    by_cases h : I.graph.Adj u v
    · have h' : I.graph.Adj v u := (I.graph.adj_comm u v).mp h
      simp [h, h']
    · have h' : ¬ I.graph.Adj v u := fun hv => h ((I.graph.adj_comm u v).mpr hv)
      simp [h, h']

/-- `[PROVED]` & `[CONDITIONAL]` **No Constant-Factor Approximation for General TSP
(`no_tsp_approx_of_hamCycle_hard`)**:
For any `α ≥ 1`, `hamCycleToTSP α` is a gap-preserving reduction from `HamCycle` to
`Min-TSP(n, α * n + n)`, and consequently any `α`-approximation algorithm for General TSP
induces a decider for `HamCycle`. Thus if no algorithm in a class decides `HamCycle`, no
algorithm in that class `α`-approximates General TSP. -/
theorem no_tsp_approx_of_hamCycle_hard (α : ℝ) (hα : 1 ≤ α)
    (A : (I : GeneralTSPInst) → (generalTSPOpt I).Solution)
    (hA : MinApproxAlg generalTSPOpt α A) :
    letI := Classical.decPred (fun I : GeneralTSPInst =>
      (generalTSPOpt I).value (A I) < α * (I.n : ℝ) + (I.n : ℝ))
    DecidesGap hamCycleGapProblem
      ((fun I : GeneralTSPInst =>
        decide ((generalTSPOpt I).value (A I) < α * (I.n : ℝ) + (I.n : ℝ))) ∘
        hamCycleToTSP α (by linarith)) := by
  classical
  have hc : ∀ I : GeneralTSPInst, (0 : ℝ) < (I.n : ℝ) := fun I => by
    have : 0 < I.n := by have := I.hn3; omega
    exact Nat.cast_pos.mpr this
  have hcs : ∀ I : GeneralTSPInst, (I.n : ℝ) < α * (I.n : ℝ) + (I.n : ℝ) := fun I => by
    have hpos := hc I
    have : 0 < α * (I.n : ℝ) := mul_pos (by linarith) hpos
    linarith
  have hα_lt : ∀ I : GeneralTSPInst, α < (α * (I.n : ℝ) + (I.n : ℝ)) / (I.n : ℝ) := fun I => by
    have hpos := hc I
    rw [lt_div_iff₀ hpos]
    linarith
  have hdec := decidesGap_of_minApproxAlg generalTSPOpt
    (fun I => (I.n : ℝ)) (fun I => α * (I.n : ℝ) + (I.n : ℝ))
    hc hcs α (by linarith) hα_lt A hA
  have hred : GapPreservingReduction hamCycleGapProblem
      (minGapProblem generalTSPOpt (fun I => (I.n : ℝ))
        (fun I => α * (I.n : ℝ) + (I.n : ℝ)) hcs)
      (hamCycleToTSP α (by linarith)) := by
    constructor
    · intro I hI
      change optTourWeight _ (tspWeight I.graph α) ≤ (I.n : ℝ)
      rw [(tsp_gap_of_hamCycle I.hn3 I.graph α hα).1 hI]
    · intro I hI
      change α * (I.n : ℝ) + (I.n : ℝ) ≤ optTourWeight _ (tspWeight I.graph α)
      obtain ⟨π, hπ⟩ := exists_optTour (by have := I.hn3; omega) (tspWeight I.graph α)
      rw [← hπ]
      exact ((tsp_gap_of_hamCycle I.hn3 I.graph α hα).2.1 hI π).1
  exact hdec.pullback hred

end GeneralTSP

/-! ## Part 5: Non-Trivial Expressivity Witnesses -/

section ExpressivityWitnesses

/-! ### Witness 1: `lin3ToCnf3` Simultaneous Tightness of `1/2` (MAX-3LIN) and `7/8` (MAX-3SAT) -/

/-- Two contradictory 3-LIN equations on `Fin 3`: `x₀ + x₁ + x₂ = 0` and `x₀ + x₁ + x₂ = 1`. -/
def witnessLin3Sys : Lin3System 3 :=
  [ ⟨0, 1, 2, 0, by decide, by decide, by decide⟩,
    ⟨0, 1, 2, 1, by decide, by decide, by decide⟩ ]

/-- `[PROVED]` Witness 1: `witnessLin3Sys` achieves `lin3OptSatCount = 1` out of `2` (exact
tightness of `max3lin_half_exists`), and its Håstad image `lin3ToCnf3 witnessLin3Sys` has `8`
clauses with `cnf3OptSatCount = 7` (exact tightness of `max3sat_seven_eighths_exists` and
`lin3ToCnf3_optSatCount`). -/
theorem witness_lin3ToCnf3_tight :
    witnessLin3Sys.length = 2 ∧
    lin3OptSatCount witnessLin3Sys = 1 ∧
    (lin3ToCnf3 witnessLin3Sys).length = 8 ∧
    cnf3OptSatCount (lin3ToCnf3 witnessLin3Sys) = 7 := by
  have hopt_lin : lin3OptSatCount witnessLin3Sys = 1 := by
    apply le_antisymm
    · unfold lin3OptSatCount
      rw [Finset.sup_le_iff]
      intro x _
      unfold lin3SatCount witnessLin3Sys Lin3Eq.eval
      simp only [List.filter_cons, List.filter_nil]
      generalize x 0 + x 1 + x 2 = s
      fin_cases s <;> decide
    · have h0 : lin3SatCount witnessLin3Sys (fun _ => 0) = 1 := by decide
      rw [← h0]
      exact lin3SatCount_le_opt witnessLin3Sys (fun _ => 0)
  refine ⟨rfl, hopt_lin, by rw [lin3ToCnf3_length]; rfl, ?_⟩
  rw [lin3ToCnf3_optSatCount, hopt_lin]
  rfl

/-! ### Witness 2: `fglssGraph` on Triangle `K₃` Inequality 2-CSP -/

/-- A 2-CSP on `Fin 3` over `Bool` requiring `x₀ ≠ x₁`, `x₁ ≠ x₂`, `x₂ ≠ x₀`. -/
def witnessTriangleCSP : PCPTheorem.ConstraintGraph (Fin 3) Bool where
  numEdges := 3
  src
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 2
  dst
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 0
  pred _ a b := decide (a ≠ b)

/-- `[PROVED]` Witness 2: `witnessTriangleCSP` has `optSatCount = 2` (impossible to 2-color `K₃`,
2 of 3 edges satisfiable) and `cliqueNum (fglssGraph witnessTriangleCSP) = 2`. -/
theorem witness_fglss_triangle :
    optSatCount witnessTriangleCSP = 2 ∧
    cliqueNum (fglssGraph witnessTriangleCSP) = 2 := by
  have hopt : optSatCount witnessTriangleCSP = 2 := by
    apply le_antisymm
    · unfold optSatCount
      rw [Finset.sup_le_iff]
      intro σ _
      unfold cspSatCount witnessTriangleCSP
      have hcard :
          (Finset.univ.filter (fun e : Fin 3 =>
            decide (σ (match e with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2) ≠
                    σ (match e with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 0)) = true)).card ≤ 2 := by
        have hlt :
            (Finset.univ.filter (fun e : Fin 3 =>
              decide (σ (match e with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2) ≠
                      σ (match e with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 0)) = true)) ≠
            Finset.univ := by
          intro hall
          have h0 : σ 0 ≠ σ 1 := by
            have := (Finset.mem_filter.mp (hall ▸ Finset.mem_univ (0 : Fin 3))).2
            simpa using this
          have h1 : σ 1 ≠ σ 2 := by
            have := (Finset.mem_filter.mp (hall ▸ Finset.mem_univ (1 : Fin 3))).2
            simpa using this
          have h2 : σ 2 ≠ σ 0 := by
            have := (Finset.mem_filter.mp (hall ▸ Finset.mem_univ (2 : Fin 3))).2
            simpa using this
          cases hσ0 : σ 0 <;> cases hσ1 : σ 1 <;> cases hσ2 : σ 2 <;> simp_all
        have hss :
            Finset.univ.filter (fun e : Fin 3 =>
              decide (σ (match e with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2) ≠
                      σ (match e with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 0)) = true) ⊂
            Finset.univ :=
          ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, hlt⟩
        have hlt_card := Finset.card_lt_card hss
        simp only [Finset.card_univ, Fintype.card_fin] at hlt_card
        omega
      exact hcard
    · let σ : Fin 3 → Bool := fun i => decide (i = 0)
      have h2 : cspSatCount witnessTriangleCSP σ = 2 := by decide
      rw [← h2]
      exact cspSatCount_le_optSatCount witnessTriangleCSP σ
  exact ⟨hopt, by rw [fglss_cliqueNum_eq, hopt]⟩

/-! ### Witness 3: `lexProd` and `lexPow` Clique Amplification on `K₂` -/

/-- Complete graph `K₂` on `Fin 2`. -/
def witnessK2 : SimpleGraph (Fin 2) := ⊤

lemma cliqueNum_witnessK2 : cliqueNum witnessK2 = 2 := by
  apply le_antisymm
  · rw [cliqueNum_le_iff]
    intro S _
    calc
      S.card ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_le_univ S
      _ = 2 := by decide
  · have htop : witnessK2.IsClique ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) := by
      intro u _ v _ hne
      exact hne
    have hle := le_cliqueNum_of_isClique witnessK2 htop
    simpa using hle

/-- `[PROVED]` Witness 3: `cliqueNum (lexProd K₂ K₂) = 4` and `cliqueNum (lexPow K₂ 3) = 8`. -/
theorem witness_lexProd_lexPow :
    cliqueNum (lexProd witnessK2 witnessK2) = 4 ∧
    cliqueNum (lexPow witnessK2 3) = 8 := by
  rw [cliqueNum_lexProd, cliqueNum_lexPow, cliqueNum_witnessK2]
  exact ⟨rfl, rfl⟩

/-! ### Witness 4: Vertex Cover 2-Approximation Tightness on Star `K_{1,3}` -/

/-- Star graph `K_{1,3}` on `Fin 4` centered at vertex `0`. -/
def witnessStar4 : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

/-- `[PROVED]` Witness 4: On star `K_{1,3}`, `vertexCoverNum = 1` (center `{0}`), while the
single-edge maximal matching `{(0, 1)}` produces a vertex cover of size `2 = 2 * 1`, proving
exact tightness of `vertexCover_two_approx_of_maximal_matching`. -/
theorem witness_vertexCover_two_approx_tight :
    vertexCoverNum witnessStar4 = 1 ∧
    IsMaximalMatching witnessStar4 ({((0 : Fin 4), (1 : Fin 4))} : Finset (Fin 4 × Fin 4)) ∧
    (matchingEndpoints ({((0 : Fin 4), (1 : Fin 4))} : Finset (Fin 4 × Fin 4))).card =
      2 * vertexCoverNum witnessStar4 := by
  have hvc1 : vertexCoverNum witnessStar4 = 1 := by
    apply le_antisymm
    · have h0 : IsVertexCover witnessStar4 {0} := by
        intro u v hadj
        rcases hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inl (Finset.mem_singleton_self 0)
        · exact Or.inr (Finset.mem_singleton_self 0)
      simpa using vertexCoverNum_le_of_isVertexCover witnessStar4 h0
    · rw [le_vertexCoverNum_iff]
      intro S hS
      have hadj : witnessStar4.Adj 0 1 := Or.inl ⟨rfl, by decide⟩
      rcases hS 0 1 hadj with h0 | h1
      · exact Finset.card_pos.mpr ⟨0, h0⟩
      · exact Finset.card_pos.mpr ⟨1, h1⟩
  have hM : IsMaximalMatching witnessStar4 {((0 : Fin 4), (1 : Fin 4))} := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro e he
      rw [Finset.mem_singleton.mp he]
      exact Or.inl ⟨rfl, by decide⟩
    · intro e₁ he₁ e₂ he₂ hne
      rw [Finset.mem_singleton.mp he₁, Finset.mem_singleton.mp he₂] at hne
      exact False.elim (hne rfl)
    · intro u v hadj
      rcases hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · left; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(0, 1), by simp, rfl⟩)
      · right; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(0, 1), by simp, rfl⟩)
  refine ⟨hvc1, hM, ?_⟩
  rw [(vertexCover_two_approx_of_maximal_matching witnessStar4 hM).2.1, hvc1]
  decide

/-! ### Witness 5: MAX-CUT `1/2`-Approximation on Triangle `K₃` -/

/-- Complete graph `K₃` on `Fin 3`. -/
def witnessK3 : SimpleGraph (Fin 3) := ⊤

/-- `[PROVED]` Witness 5: On `K₃`, `dirEdgeCount = 6`, `totalEdgeCount = 3`, and the cut
`S = (· = 0)` crosses `2` unordered (`4` directed) edges, strictly exceeding `1/2`. -/
theorem witness_maxCut_K3 :
    dirEdgeCount witnessK3 = 6 ∧
    totalEdgeCount witnessK3 = 3 ∧
    let S : Fin 3 → Bool := fun i => decide (i = 0)
    cutDirEdgeCount witnessK3 S = 4 ∧
    cutEdgeCount witnessK3 S = 2 ∧
    totalEdgeCount witnessK3 ≤ 2 * cutEdgeCount witnessK3 S := by
  have hdir : dirEdgeCount witnessK3 = 6 := by
    have hcard : dirEdgeCount witnessK3 =
        (Finset.univ.filter (fun p : Fin 3 × Fin 3 => p.1 ≠ p.2)).card := by
      unfold dirEdgeCount witnessK3
      congr 1
      ext p
      simp
    rw [hcard]
    decide
  have htot : totalEdgeCount witnessK3 = 3 := by
    have h2 := dirEdgeCount_eq_two_mul_totalEdgeCount witnessK3
    omega
  let S : Fin 3 → Bool := fun i => decide (i = 0)
  have hcutdir : cutDirEdgeCount witnessK3 S = 4 := by
    have hcard : cutDirEdgeCount witnessK3 S =
        (Finset.univ.filter (fun p : Fin 3 × Fin 3 => p.1 ≠ p.2 ∧ S p.1 ≠ S p.2)).card := by
      unfold cutDirEdgeCount witnessK3
      congr 1
      ext p
      simp
    rw [hcard]
    decide
  have hcut : cutEdgeCount witnessK3 S = 2 := by
    have h2 := cutDirEdgeCount_eq_two_mul_cutEdgeCount witnessK3 S
    omega
  refine ⟨hdir, htot, hcutdir, hcut, ?_⟩
  change totalEdgeCount witnessK3 ≤ 2 * cutEdgeCount witnessK3 S
  rw [htot, hcut]
  decide

/-! ### Witness 6: General TSP Gap on `C₄` (Hamiltonian) vs Star `K_{1,3}` (Non-Hamiltonian) -/

/-- 4-cycle graph `C₄` on `Fin 4`: `0 - 1 - 2 - 3 - 0`. -/
def witnessC4 : SimpleGraph (Fin 4) where
  Adj u v := (u.1 + 1) % 4 = v.1 ∨ (v.1 + 1) % 4 = u.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by fin_cases u <;> simp at h⟩

/-- `[PROVED]` Witness 6: For every `α ≥ 1`:
- `C₄` has a Hamiltonian cycle (`Equiv.refl (Fin 4)`), so `optTourWeight (tspWeight C₄ α) = 4`.
- Star `K_{1,3}` has NO Hamiltonian cycle, so `optTourWeight (tspWeight K_{1,3} α) ≥ 4 * α + 4 > 4 * α`. -/
theorem witness_tsp_gap (α : ℝ) (hα : 1 ≤ α) :
    HasHamCycle (by decide : 0 < 4) witnessC4 ∧
    optTourWeight (by decide : 0 < 4) (tspWeight witnessC4 α) = 4 ∧
    ¬ HasHamCycle (by decide : 0 < 4) witnessStar4 ∧
    α * 4 < optTourWeight (by decide : 0 < 4) (tspWeight witnessStar4 α) := by
  have hC4 : HasHamCycle (by decide : 0 < 4) witnessC4 := by
    refine ⟨Equiv.refl (Fin 4), fun i => ?_⟩
    left
    rfl
  have hStar : ¬ HasHamCycle (by decide : 0 < 4) witnessStar4 := by
    rintro ⟨π, hπ⟩
    have hstep1 : ∀ m : Fin 4, nextIdx (by decide : 0 < 4) m ≠ m := by
      intro m; fin_cases m <;> decide
    have hstep2 : ∀ m : Fin 4,
        nextIdx (by decide : 0 < 4) (nextIdx (by decide : 0 < 4) m) ≠ m := by
      intro m; fin_cases m <;> decide
    let k : Fin 4 := π.symm 0
    let k1 : Fin 4 := nextIdx (by decide : 0 < 4) k
    let k2 : Fin 4 := nextIdx (by decide : 0 < 4) k1
    have hπk1 : π k1 ≠ 0 := by
      intro h
      exact hstep1 k (π.injective (h.trans (Equiv.apply_symm_apply π 0).symm))
    have hπk2 : π k2 ≠ 0 := by
      intro h
      exact hstep2 k (π.injective (h.trans (Equiv.apply_symm_apply π 0).symm))
    rcases hπ k1 with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact hπk1 h1
    · exact hπk2 h2
  have hC4_w := (tsp_gap_of_hamCycle (by decide : 3 ≤ 4) witnessC4 α hα).1 hC4
  obtain ⟨π, hπ⟩ := exists_optTour (by decide : 0 < 4) (tspWeight witnessStar4 α)
  have hStar_w := ((tsp_gap_of_hamCycle (by decide : 3 ≤ 4) witnessStar4 α hα).2.1 hStar π).2
  rw [hπ] at hStar_w
  exact ⟨hC4, by simpa using hC4_w, hStar, by simpa using hStar_w⟩

end ExpressivityWitnesses

end ComplexityTheory.ApproximationHardness
