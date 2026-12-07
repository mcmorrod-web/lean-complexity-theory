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

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples to Greedy, Local-Search, and Necessary-Condition Graph Heuristics (`[PROVED]`, `[BARRIER]`)

This file formalizes concrete and parametric counterexamples refuting classical greedy,
iterative degree-peeling, bounded-swap local-search, and necessary-condition heuristics for
`Maximum Clique`, `Maximum Independent Set`, `Minimum Vertex Cover`, and `Hamiltonian Cycle`:

1. **Part 1 — Max-Degree & Min-Degree Greedy Clique / MIS Heuristics Fail Arbitrarily Badly**
   (`Section 1`–`Section 4`, `[PROVED → BARRIER]`):
   - General deterministic greedy algorithms parameterized over *arbitrary* tie-breaking rules
     (`MaxDegRule`, `MinDegRule`, plus concrete computable canonical rules for `[LinearOrder V]`):
     * `greedyMaxDegClique` (repeatedly pick a highest-degree vertex among remaining common
       neighbors);
     * `greedyMinDegElimClique` (core-peeling / iterative minimum-degree vertex elimination
       until the remaining subgraph is a clique);
     * `greedyMinDegIS` (repeatedly pick a lowest-degree vertex and remove its closed
       neighborhood).
   - **Counterexample 1 (`starPlusClique k`)**: A `K_k` disjoint from a star `K_{1, k}`. For every
     `k ≥ 3` and every tie-breaking rule, `greedyMaxDegClique` picks the star center (degree `k > k - 1`)
     and terminates with a `K_2` of size `2`, while `ω(starPlusClique k) = k`
     (`greedyMaxDegClique_unbounded_gap`, concrete witness `maxDegClique_fails` at `k = 4`).
   - **Counterexample 2 (`corePeelingTrap k`)**: A complete bipartite graph `K_{k, k}` (regular of
     degree `k`) disjoint from a `K_k` (regular of degree `k - 1`). For every `k ≥ 3` and every
     tie-breaking rule, `greedyMinDegElimClique` peels away the entire `K_k` first and terminates
     at a `K_2` of size `2` inside `K_{k, k}`, while `ω(corePeelingTrap k) = k`
     (`minDegElim_unbounded_gap`, concrete witness `minDegElim_fails` at `k = 4`).
   - **Counterexample 3 (`misTrap d`)**: A degree-`d` trap vertex adjacent to an independent set `A`
     of size `d`, completely joined to a `(d + 1)`-clique `C`. For every `d ≥ 3` and every
     tie-breaking rule, `greedyMinDegIS` picks the unique minimum-degree trap vertex, deleting all
     of `A`, and returns an independent set of size `2`, while `α(misTrap d) = d`
     (`greedyMinDegIS_unbounded_gap`, concrete witness `greedyMinDegIS_fails` at `d = 4`).

2. **Part 2 — Local-Search `t`-Swap Clique & Greedy Max-Degree Vertex-Cover Counterexamples**
   (`Section 5`–`Section 6`, `[PROVED → BARRIER]`):
   - **Local-search `t`-swap trap (`bridgeCliqueTrap t k`)**: A connected graph formed by joining a
     `K_{t+1}` and a `K_k` by a single bridge edge. The `K_{t+1}` is a maximal clique and a
     `t`-swap local optimum (no clique deleting at most `t` vertices from it has strictly larger
     size), yet the graph has a `k`-clique (`tSwapLocalSearchClique_trap`, with connected `1`-swap
     size-`2` specialization `localSearchClique_trap` and `2`-swap size-`3` specialization
     `twoSwapLocalSearchClique_trap`).
   - **Greedy max-degree Vertex Cover (`vcStarMatchTrap k` & `chvatalVCGraph m`)**:
     * Concrete 7-vertex counterexample `vcTrap7 = vcStarMatchTrap 3` where every max-degree greedy
       run picks at least `4` vertices while the optimum is `3` (`greedyMaxDegVC_vcTrap7_fails`).
     * Chvátal–Johnson harmonic-ratio bipartite family `chvatalVCGraph m` (`m ≥ 2`): every
       max-degree greedy run picks `∑_{d=2}^m (m! / d)` vertices while an optimal vertex cover has
       size `≤ m!`, yielding an unbounded multiplicative ratio `≥ C` for every `C : ℕ`
       (`greedyMaxDegVC_chvatal_card`, `greedyMaxDegVC_harmonic_unbounded_gap`).

3. **Part 3 — The Petersen Graph & Hamiltonian Cycle Necessary-Condition Barrier**
   (`Section 7`, `[PROVED → BARRIER]`):
   - Explicit definition of the Petersen graph `petersenGraph : SimpleGraph (Fin 10)`.
   - Every necessary condition checked by classic polynomial-time Hamiltonian heuristics holds:
     * `petersen_three_regular`: 3-regular (no degree `< 3` vertices);
     * `petersen_no_triangle`, `petersen_no_four_cycle`: girth at least `5`;
     * `petersen_has_2factor`: admits a 2-factor (two vertex-disjoint 5-cycles);
     * `petersen_hypohamiltonian`: deleting *any* single vertex leaves a Hamiltonian 9-vertex graph;
     * `petersen_vertex_deleted_connected` & `petersen_connected`: connected and 2-connected.
   - Yet **`petersen_not_hamiltonian`**: `petersenGraph` has **no** Hamiltonian cycle (proved
     algebraically via the perfect-matching complement disconnectivity theorem
     `petersen_matching_complement_disconnected`, without brute-force enumeration of `10!`).

4. **Part 4 — Concrete Witness Summary** (`Section 8`, `[PROVED]`):
   - Explicit concrete checks on `starPlusClique 4`, `corePeelingTrap 4`, `misTrap 4`,
     `vcTrap7`, `chvatalVCGraph 4`, and `petersenGraph`.

## Epistemic Status and Scope

- **`[PROVED]` / `[BARRIER]`**: Every theorem in this file is a proved combinatorial counterexample
  showing that specific polynomial-time heuristic families are non-exact (and in the parametric
  cases have unbounded approximation ratio).
- **What this rules out**: Exactness of max-degree greedy clique, iterative min-degree elimination
  / core-peeling clique, min-degree greedy MIS, bounded-swap local search for clique, max-degree
  greedy vertex cover, and Hamiltonian-cycle criteria relying on 3-regularity, 2-connectivity,
  2-factors, or hypohamiltonicity — motifs recurring across Woeginger's `P`-versus-`NP` list
  (#2, #3, #32, #36, #37, #38, #47, #58, #77, #94, #98, #99, #103, #104) and analyzed in
  Cardenas–Holtz–Janczak–Meyer–Newman (`arXiv:1504.06890`).
- **What this does NOT prove**: These counterexamples refute only these specific heuristic classes
  and imply nothing about whether `P = NP` or `P ≠ NP`.

## References

- Gerhard J. Woeginger. *The P-versus-NP page* (entries #2, #3, #32, #36, #37, #38, #47, #58,
  #77, #94, #98, #99, #103, #104).
- Richard Cardenas, Christopher Holtz, Marc Janczak, Philip Meyer, and Alantha Newman.
  *Critique of "A Polynomial Time Algorithm for the Maximum Clique Problem"* (LaPlante 2015),
  `arXiv:1504.06890`, 2015.
- Vašek Chvátal. *A greedy heuristic for the set-covering problem*. Mathematics of Operations
  Research, 4(3):233–235, 1979.
- David S. Johnson. *Approximation algorithms for combinatorial problems*. Journal of Computer
  and System Sciences, 9(3):256–278, 1974.
- Julius Petersen. *Sur le théorème de Tait*. L'Intermédiaire des Mathématiciens, 5:225–227, 1898.
-/

@[expose] public section

namespace ComplexityTheory.CliqueHeuristicCounterexamples

open SimpleGraph

/-! ## Section 1: Induced Degrees, Selection Rules, and Greedy Graph Heuristics -/

/-- Induced degree of vertex `v` inside the subset `S : Finset V`. -/
def degIn {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : V) : ℕ :=
  (S.filter (G.Adj v)).card

theorem degIn_univ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    degIn G Finset.univ v = G.degree v := by
  unfold degIn SimpleGraph.degree
  congr 1
  ext u
  simp [SimpleGraph.mem_neighborFinset]

theorem card_filter_adj_lt {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {v : V} (hv : v ∈ S) :
    (S.filter (G.Adj v)).card < S.card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro heq
  have hmem : v ∈ S.filter (G.Adj v) := heq.symm ▸ hv
  exact G.loopless.irrefl v (Finset.mem_filter.mp hmem).2

theorem card_filter_nonadj_lt {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {v : V} (hv : v ∈ S) :
    (S.filter (fun u => u ≠ v ∧ ¬ G.Adj v u)).card < S.card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro heq
  have hmem : v ∈ S.filter (fun u => u ≠ v ∧ ¬ G.Adj v u) := heq.symm ▸ hv
  exact (Finset.mem_filter.mp hmem).2.1 rfl

/-- An arbitrary deterministic tie-breaking rule choosing a vertex of maximum induced degree
from any nonempty subset `S`. -/
structure MaxDegRule {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] where
  pick : (S : Finset V) → S.Nonempty → V
  pick_mem : ∀ S hS, pick S hS ∈ S
  pick_max : ∀ S hS v, v ∈ S → degIn G S v ≤ degIn G S (pick S hS)

/-- An arbitrary deterministic tie-breaking rule choosing a vertex of minimum induced degree
from any nonempty subset `S`. -/
structure MinDegRule {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] where
  pick : (S : Finset V) → S.Nonempty → V
  pick_mem : ∀ S hS, pick S hS ∈ S
  pick_min : ∀ S hS v, v ∈ S → degIn G S (pick S hS) ≤ degIn G S v

/-- Every finite graph admits a `MaxDegRule`. -/
theorem nonempty_maxDegRule {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Nonempty (MaxDegRule G) := by
  refine ⟨⟨fun S hS => Classical.choose (Finset.exists_max_image S (degIn G S) hS), ?_, ?_⟩⟩
  · intro S hS
    exact (Classical.choose_spec (Finset.exists_max_image S (degIn G S) hS)).1
  · intro S hS v hv
    exact (Classical.choose_spec (Finset.exists_max_image S (degIn G S) hS)).2 v hv

/-- Every finite graph admits a `MinDegRule`. -/
theorem nonempty_minDegRule {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Nonempty (MinDegRule G) := by
  refine ⟨⟨fun S hS => Classical.choose (Finset.exists_min_image S (degIn G S) hS), ?_, ?_⟩⟩
  · intro S hS
    exact (Classical.choose_spec (Finset.exists_min_image S (degIn G S) hS)).1
  · intro S hS v hv
    exact (Classical.choose_spec (Finset.exists_min_image S (degIn G S) hS)).2 v hv

/-- Constructive canonical `MaxDegRule` for any linearly ordered vertex type: picks the
order-smallest vertex attaining the maximum induced degree. -/
def canonicalMaxDegRule {V : Type*} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    MaxDegRule G where
  pick S hS :=
    let M := (S.image (degIn G S)).max' (hS.image _)
    (S.filter (fun v => degIn G S v = M)).min' (by
      have hM : M ∈ S.image (degIn G S) := Finset.max'_mem _ _
      rcases Finset.mem_image.mp hM with ⟨v, hv, hdv⟩
      exact ⟨v, Finset.mem_filter.mpr ⟨hv, hdv⟩⟩)
  pick_mem S hS := (Finset.mem_filter.mp (Finset.min'_mem _ _)).1
  pick_max S hS v hv := by
    have hspec := (Finset.mem_filter.mp (Finset.min'_mem
      (S.filter (fun u => degIn G S u = (S.image (degIn G S)).max' (hS.image _)))
      (by
        have hM := Finset.max'_mem (S.image (degIn G S)) (hS.image _)
        rcases Finset.mem_image.mp hM with ⟨u, hu, hdu⟩
        exact ⟨u, Finset.mem_filter.mpr ⟨hu, hdu⟩⟩))).2
    rw [hspec]
    exact Finset.le_max' (S.image (degIn G S)) (degIn G S v) (Finset.mem_image_of_mem _ hv)

/-- Constructive canonical `MinDegRule` for any linearly ordered vertex type: picks the
order-smallest vertex attaining the minimum induced degree. -/
def canonicalMinDegRule {V : Type*} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    MinDegRule G where
  pick S hS :=
    let m := (S.image (degIn G S)).min' (hS.image _)
    (S.filter (fun v => degIn G S v = m)).min' (by
      have hm : m ∈ S.image (degIn G S) := Finset.min'_mem _ _
      rcases Finset.mem_image.mp hm with ⟨v, hv, hdv⟩
      exact ⟨v, Finset.mem_filter.mpr ⟨hv, hdv⟩⟩)
  pick_mem S hS := (Finset.mem_filter.mp (Finset.min'_mem _ _)).1
  pick_min S hS v hv := by
    have hspec := (Finset.mem_filter.mp (Finset.min'_mem
      (S.filter (fun u => degIn G S u = (S.image (degIn G S)).min' (hS.image _)))
      (by
        have hm := Finset.min'_mem (S.image (degIn G S)) (hS.image _)
        rcases Finset.mem_image.mp hm with ⟨u, hu, hdu⟩
        exact ⟨u, Finset.mem_filter.mpr ⟨hu, hdu⟩⟩))).2
    rw [hspec]
    exact Finset.min'_le (S.image (degIn G S)) (degIn G S v) (Finset.mem_image_of_mem _ hv)

/-- Helper recursion for **Max-Degree Greedy Clique**: repeatedly pick a maximum-degree vertex
in the remaining common-neighbor set `S` and restrict `S` to its neighbors. -/
def greedyMaxDegCliqueAux {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (rule : MaxDegRule G) (S : Finset V) : Finset V :=
  if hS : S.Nonempty then
    let v := rule.pick S hS
    insert v (greedyMaxDegCliqueAux G rule (S.filter (G.Adj v)))
  else
    ∅
termination_by S.card
decreasing_by
  exact card_filter_adj_lt G (rule.pick_mem S hS)

/-- **Max-Degree Greedy Clique** heuristic starting from all vertices. -/
def greedyMaxDegClique {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (rule : MaxDegRule G) : Finset V :=
  greedyMaxDegCliqueAux G rule Finset.univ

theorem greedyMaxDegCliqueAux_subset {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (rule : MaxDegRule G) (S : Finset V) :
    greedyMaxDegCliqueAux G rule S ⊆ S := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    rw [greedyMaxDegCliqueAux]
    split_ifs with hS
    · set v := rule.pick S hS
      have hv : v ∈ S := rule.pick_mem S hS
      have hlt : (S.filter (G.Adj v)).card < n := hn ▸ card_filter_adj_lt G hv
      have hsub := ih _ hlt _ rfl
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hv
      · exact (Finset.mem_filter.mp (hsub hx')).1
    · exact Finset.empty_subset S

/-- Soundness (`[PROVED]`): `greedyMaxDegCliqueAux` always returns a valid clique. -/
theorem greedyMaxDegCliqueAux_isClique {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (rule : MaxDegRule G) (S : Finset V) :
    G.IsClique (greedyMaxDegCliqueAux G rule S : Set V) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    rw [greedyMaxDegCliqueAux]
    split_ifs with hS
    · set v := rule.pick S hS
      have hv : v ∈ S := rule.pick_mem S hS
      have hlt : (S.filter (G.Adj v)).card < n := hn ▸ card_filter_adj_lt G hv
      have hclq := ih _ hlt _ rfl
      have hsub := greedyMaxDegCliqueAux_subset G rule (S.filter (G.Adj v))
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
      rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
      · exact absurd rfl hab
      · exact (Finset.mem_filter.mp (hsub hb')).2
      · exact G.symm.symm _ _ (Finset.mem_filter.mp (hsub ha')).2
      · exact hclq ha' hb' hab
    · simp

theorem greedyMaxDegClique_isClique {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (rule : MaxDegRule G) :
    G.IsClique (greedyMaxDegClique G rule : Set V) :=
  greedyMaxDegCliqueAux_isClique G rule Finset.univ

/-- Helper recursion for **Min-Degree Elimination / Core-Peeling Clique**: while the remaining
vertex set `S` is not a clique, delete a vertex of minimum induced degree in `S`. -/
def greedyMinDegElimAux {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (rule : MinDegRule G) (S : Finset V) : Finset V :=
  if hC : G.IsClique (S : Set V) then
    S
  else
    have hS : S.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact hC (by simp)
    greedyMinDegElimAux G rule (S.erase (rule.pick S hS))
termination_by S.card
decreasing_by
  exact Finset.card_erase_lt_of_mem (rule.pick_mem S hS)

/-- **Min-Degree Elimination / Core-Peeling Clique** heuristic (the core primitive of
LaPlante 2015, Tamta–Pande–Dhami, and related iterative peeling clique heuristics). -/
def greedyMinDegElimClique {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (rule : MinDegRule G) : Finset V :=
  greedyMinDegElimAux G rule Finset.univ

/-- Soundness (`[PROVED]`): `greedyMinDegElimAux` always returns a valid clique. -/
theorem greedyMinDegElimAux_isClique {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (rule : MinDegRule G) (S : Finset V) :
    G.IsClique (greedyMinDegElimAux G rule S : Set V) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    rw [greedyMinDegElimAux]
    split_ifs with hC
    · exact hC
    · have hS : S.Nonempty := by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne
        exact hC (by simp)
      have hlt : (S.erase (rule.pick S hS)).card < n :=
        hn ▸ Finset.card_erase_lt_of_mem (rule.pick_mem S hS)
      exact ih _ hlt _ rfl

theorem greedyMinDegElimClique_isClique {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (rule : MinDegRule G) :
    G.IsClique (greedyMinDegElimClique G rule : Set V) :=
  greedyMinDegElimAux_isClique G rule Finset.univ

/-- Helper recursion for **Min-Degree Greedy Maximum Independent Set**: repeatedly pick a
minimum-degree vertex `v` in `S`, add `v`, and delete its closed neighborhood from `S`. -/
def greedyMinDegISAux {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (rule : MinDegRule G) (S : Finset V) : Finset V :=
  if hS : S.Nonempty then
    let v := rule.pick S hS
    insert v (greedyMinDegISAux G rule (S.filter (fun u => u ≠ v ∧ ¬ G.Adj v u)))
  else
    ∅
termination_by S.card
decreasing_by
  exact card_filter_nonadj_lt G (rule.pick_mem S hS)

/-- **Min-Degree Greedy MIS** heuristic starting from all vertices. -/
def greedyMinDegIS {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (rule : MinDegRule G) : Finset V :=
  greedyMinDegISAux G rule Finset.univ

theorem greedyMinDegISAux_subset {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (rule : MinDegRule G) (S : Finset V) :
    greedyMinDegISAux G rule S ⊆ S := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    rw [greedyMinDegISAux]
    split_ifs with hS
    · set v := rule.pick S hS
      have hv : v ∈ S := rule.pick_mem S hS
      have hlt : (S.filter (fun u => u ≠ v ∧ ¬ G.Adj v u)).card < n :=
        hn ▸ card_filter_nonadj_lt G hv
      have hsub := ih _ hlt _ rfl
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hv
      · exact (Finset.mem_filter.mp (hsub hx')).1
    · exact Finset.empty_subset S

/-- Soundness (`[PROVED]`): `greedyMinDegISAux` always returns a valid independent set. -/
theorem greedyMinDegISAux_isIndepSet {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (rule : MinDegRule G) (S : Finset V) :
    G.IsIndepSet (greedyMinDegISAux G rule S : Set V) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    rw [greedyMinDegISAux]
    split_ifs with hS
    · set v := rule.pick S hS
      have hv : v ∈ S := rule.pick_mem S hS
      have hlt : (S.filter (fun u => u ≠ v ∧ ¬ G.Adj v u)).card < n :=
        hn ▸ card_filter_nonadj_lt G hv
      have hind := ih _ hlt _ rfl
      have hsub := greedyMinDegISAux_subset G rule (S.filter (fun u => u ≠ v ∧ ¬ G.Adj v u))
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
      rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
      · exact absurd rfl hab
      · exact (Finset.mem_filter.mp (hsub hb')).2.2
      · intro hadj
        exact (Finset.mem_filter.mp (hsub ha')).2.2 (G.symm.symm _ _ hadj)
      · exact hind ha' hb' hab
    · simp

theorem greedyMinDegIS_isIndepSet {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (rule : MinDegRule G) :
    G.IsIndepSet (greedyMinDegIS G rule : Set V) :=
  greedyMinDegISAux_isIndepSet G rule Finset.univ

/-! ## Section 2: Counterexample 1 — Max-Degree Greedy Clique Fails Arbitrarily Badly -/

/-- Vertex type of `starPlusClique k`: a star `K_{1, k}` (`hub` + `k` leaves) disjoint from a
`k`-clique (`k` vertices), total `2k + 1` vertices. -/
inductive StarCliqueVert (k : ℕ) where
  | hub : StarCliqueVert k
  | leaf : Fin k → StarCliqueVert k
  | clq : Fin k → StarCliqueVert k
  deriving DecidableEq

/-- Equivalence `StarCliqueVert k ≃ Unit ⊕ Fin k ⊕ Fin k` providing `Fintype`. -/
def starCliqueVertEquiv (k : ℕ) : StarCliqueVert k ≃ Unit ⊕ Fin k ⊕ Fin k where
  toFun
    | .hub => Sum.inl ()
    | .leaf i => Sum.inr (Sum.inl i)
    | .clq i => Sum.inr (Sum.inr i)
  invFun
    | Sum.inl () => .hub
    | Sum.inr (Sum.inl i) => .leaf i
    | Sum.inr (Sum.inr i) => .clq i
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro (⟨⟩ | i | i) <;> rfl

instance instFintypeStarCliqueVert (k : ℕ) : Fintype (StarCliqueVert k) :=
  Fintype.ofEquiv _ (starCliqueVertEquiv k).symm

theorem card_starCliqueVert (k : ℕ) : Fintype.card (StarCliqueVert k) = 2 * k + 1 := by
  rw [Fintype.card_congr (starCliqueVertEquiv k)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  omega

/-- Adjacency relation of `starPlusClique k`. -/
def starPlusCliqueAdj (k : ℕ) : StarCliqueVert k → StarCliqueVert k → Prop
  | .hub, .leaf _ => True
  | .leaf _, .hub => True
  | .clq i, .clq j => i ≠ j
  | _, _ => False

instance instDecidableRelStarPlusCliqueAdj (k : ℕ) : DecidableRel (starPlusCliqueAdj k) := by
  intro u v
  cases u <;> cases v <;> simp only [starPlusCliqueAdj] <;> infer_instance

/-- The parametric trap graph `starPlusClique k`: disjoint union of star `K_{1, k}` and `K_k`. -/
def starPlusClique (k : ℕ) : SimpleGraph (StarCliqueVert k) where
  Adj := starPlusCliqueAdj k
  symm := ⟨fun u v h => by cases u <;> cases v <;> simp_all [starPlusCliqueAdj, ne_comm]⟩
  loopless := ⟨fun u => by cases u <;> simp [starPlusCliqueAdj]⟩

instance instDecidableRelStarPlusClique (k : ℕ) : DecidableRel (starPlusClique k).Adj :=
  instDecidableRelStarPlusCliqueAdj k

theorem starPlusClique_filter_hub (k : ℕ) :
    Finset.univ.filter ((starPlusClique k).Adj .hub) = Finset.univ.image StarCliqueVert.leaf := by
  ext v
  rw [Finset.mem_filter]
  cases v <;> simp [starPlusClique, starPlusCliqueAdj]

theorem starPlusClique_deg_hub (k : ℕ) :
    degIn (starPlusClique k) Finset.univ .hub = k := by
  unfold degIn
  rw [starPlusClique_filter_hub]
  rw [Finset.card_image_of_injective _ (fun _ _ h => StarCliqueVert.leaf.inj h)]
  simp

theorem starPlusClique_deg_leaf (k : ℕ) (i : Fin k) :
    degIn (starPlusClique k) Finset.univ (.leaf i) = 1 := by
  unfold degIn
  have h : Finset.univ.filter ((starPlusClique k).Adj (.leaf i)) = {.hub} := by
    ext v
    rw [Finset.mem_filter]
    cases v <;> simp [starPlusClique, starPlusCliqueAdj]
  rw [h, Finset.card_singleton]

theorem starPlusClique_deg_clq (k : ℕ) (i : Fin k) :
    degIn (starPlusClique k) Finset.univ (.clq i) = k - 1 := by
  unfold degIn
  have h : Finset.univ.filter ((starPlusClique k).Adj (.clq i)) =
      (Finset.univ.erase i).image StarCliqueVert.clq := by
    ext v
    rw [Finset.mem_filter]
    cases v with
    | hub => simp [starPlusClique, starPlusCliqueAdj]
    | leaf _ => simp [starPlusClique, starPlusCliqueAdj]
    | clq j => simp [starPlusClique, starPlusCliqueAdj, ne_comm]
  rw [h, Finset.card_image_of_injective _ (fun _ _ h' => StarCliqueVert.clq.inj h'),
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]

/-- The `K_k` component of `starPlusClique k` is an explicit `k`-clique (`[PROVED]`). -/
theorem starPlusClique_has_kClique (k : ℕ) :
    (starPlusClique k).IsNClique k (Finset.univ.image StarCliqueVert.clq) := by
  refine ⟨?_, ?_⟩
  · intro u hu v hv huv
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hu hv
    rcases hu with ⟨i, rfl⟩
    rcases hv with ⟨j, rfl⟩
    simp only [starPlusClique, starPlusCliqueAdj]
    intro h
    exact huv (congrArg StarCliqueVert.clq h)
  · rw [Finset.card_image_of_injective _ (fun _ _ h => StarCliqueVert.clq.inj h), Finset.card_fin]

/-- No clique of `starPlusClique k` has size greater than `k` (for `k ≥ 2`), so `ω = k`. -/
theorem starPlusClique_clique_card_le {k : ℕ} (hk : 2 ≤ k) {C : Finset (StarCliqueVert k)}
    (hC : (starPlusClique k).IsClique (C : Set (StarCliqueVert k))) :
    C.card ≤ k := by
  by_cases hsub : C ⊆ Finset.univ.image StarCliqueVert.clq
  · calc C.card ≤ (Finset.univ.image StarCliqueVert.clq).card := Finset.card_le_card hsub
      _ = k := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => StarCliqueVert.clq.inj h),
          Finset.card_fin]
  · rw [Finset.not_subset] at hsub
    rcases hsub with ⟨u, huC, huNotClq⟩
    have hcard2 : C.card ≤ 2 := by
      cases u with
      | clq i =>
        exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ i)) huNotClq
      | leaf i =>
        have hCsub : C ⊆ {.leaf i, .hub} := by
          intro v hv
          by_cases hveq : v = .leaf i
          · simp [hveq]
          · have hadj := hC huC hv (Ne.symm hveq)
            cases v <;> simp_all [starPlusClique, starPlusCliqueAdj]
        calc C.card ≤ ({.leaf i, .hub} : Finset (StarCliqueVert k)).card :=
              Finset.card_le_card hCsub
          _ ≤ 2 := Finset.card_le_two
      | hub =>
        by_cases hleaf : ∃ i, StarCliqueVert.leaf i ∈ C
        · rcases hleaf with ⟨i, hiC⟩
          have hCsub : C ⊆ {.hub, .leaf i} := by
            intro v hv
            by_cases hveq : v = .hub
            · simp [hveq]
            · have hadj1 := hC huC hv (Ne.symm hveq)
              cases v with
              | hub => exact absurd rfl hveq
              | clq _ => simp [starPlusClique, starPlusCliqueAdj] at hadj1
              | leaf j =>
                by_cases hij : j = i
                · simp [hij]
                · have hadj2 := hC hiC hv (by intro h; exact hij (StarCliqueVert.leaf.inj h).symm)
                  simp [starPlusClique, starPlusCliqueAdj] at hadj2
          calc C.card ≤ ({.hub, .leaf i} : Finset (StarCliqueVert k)).card :=
                Finset.card_le_card hCsub
            _ ≤ 2 := Finset.card_le_two
        · have hCsub : C ⊆ {.hub} := by
            intro v hv
            by_cases hveq : v = .hub
            · simp [hveq]
            · have hadj := hC huC hv (Ne.symm hveq)
              cases v with
              | hub => exact absurd rfl hveq
              | clq _ => simp [starPlusClique, starPlusCliqueAdj] at hadj
              | leaf j => exact absurd ⟨j, hv⟩ hleaf
          calc C.card ≤ ({.hub} : Finset (StarCliqueVert k)).card := Finset.card_le_card hCsub
            _ ≤ 2 := by simp
    omega

/-- **Unbounded approximation failure of Max-Degree Greedy Clique** (`[PROVED → BARRIER]`):
for every `k ≥ 3` and every tie-breaking rule `rule`, `greedyMaxDegClique` returns a clique of
size `2` on `starPlusClique k`, whereas `starPlusClique k` contains a `k`-clique (and `ω = k`). -/
theorem greedyMaxDegClique_unbounded_gap {k : ℕ} (hk : 3 ≤ k)
    (rule : MaxDegRule (starPlusClique k)) :
    (greedyMaxDegClique (starPlusClique k) rule).card = 2 ∧
      ∃ C : Finset (StarCliqueVert k), (starPlusClique k).IsNClique k C := by
  refine ⟨?_, Finset.univ.image StarCliqueVert.clq, starPlusClique_has_kClique k⟩
  unfold greedyMaxDegClique
  rw [greedyMaxDegCliqueAux]
  have huniv : (Finset.univ : Finset (StarCliqueVert k)).Nonempty := ⟨.hub, Finset.mem_univ _⟩
  rw [dif_pos huniv]
  have hpick0 : rule.pick Finset.univ huniv = .hub := by
    have hmax := rule.pick_max Finset.univ huniv .hub (Finset.mem_univ _)
    rw [starPlusClique_deg_hub] at hmax
    cases h : rule.pick Finset.univ huniv with
    | hub => rfl
    | leaf i =>
      rw [h, starPlusClique_deg_leaf] at hmax
      omega
    | clq i =>
      rw [h, starPlusClique_deg_clq] at hmax
      omega
  dsimp only
  rw [hpick0, starPlusClique_filter_hub]
  have hS1 : (Finset.univ.image (StarCliqueVert.leaf (k := k))).Nonempty :=
    ⟨.leaf ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  rw [greedyMaxDegCliqueAux, dif_pos hS1]
  have hmem1 := rule.pick_mem _ hS1
  rcases Finset.mem_image.mp hmem1 with ⟨i, -, hi⟩
  dsimp only
  rw [← hi]
  have hS2 : (Finset.univ.image StarCliqueVert.leaf).filter
      ((starPlusClique k).Adj (.leaf i)) = ∅ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false, not_and]
    rintro ⟨j, rfl⟩
    simp [starPlusClique, starPlusCliqueAdj]
  rw [hS2, greedyMaxDegCliqueAux, dif_neg (by simp)]
  simp

/-! ## Section 3: Counterexample 2 — Min-Degree Elimination / Core-Peeling Fails Arbitrarily Badly -/

/-- Vertex type of `corePeelingTrap k`: a complete bipartite graph `K_{k, k}` (`bipL`, `bipR`)
disjoint from a `K_k` (`clq`), total `3k` vertices. -/
inductive CorePeelVert (k : ℕ) where
  | bipL : Fin k → CorePeelVert k
  | bipR : Fin k → CorePeelVert k
  | clq : Fin k → CorePeelVert k
  deriving DecidableEq

/-- Equivalence `CorePeelVert k ≃ Fin k ⊕ Fin k ⊕ Fin k` providing `Fintype`. -/
def corePeelVertEquiv (k : ℕ) : CorePeelVert k ≃ Fin k ⊕ Fin k ⊕ Fin k where
  toFun
    | .bipL i => Sum.inl i
    | .bipR i => Sum.inr (Sum.inl i)
    | .clq i => Sum.inr (Sum.inr i)
  invFun
    | Sum.inl i => .bipL i
    | Sum.inr (Sum.inl i) => .bipR i
    | Sum.inr (Sum.inr i) => .clq i
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro (i | i | i) <;> rfl

instance instFintypeCorePeelVert (k : ℕ) : Fintype (CorePeelVert k) :=
  Fintype.ofEquiv _ (corePeelVertEquiv k).symm

theorem card_corePeelVert (k : ℕ) : Fintype.card (CorePeelVert k) = 3 * k := by
  rw [Fintype.card_congr (corePeelVertEquiv k)]
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- Adjacency relation of `corePeelingTrap k`. -/
def corePeelingAdj (k : ℕ) : CorePeelVert k → CorePeelVert k → Prop
  | .bipL _, .bipR _ => True
  | .bipR _, .bipL _ => True
  | .clq i, .clq j => i ≠ j
  | _, _ => False

instance instDecidableRelCorePeelingAdj (k : ℕ) : DecidableRel (corePeelingAdj k) := by
  intro u v
  cases u <;> cases v <;> simp only [corePeelingAdj] <;> infer_instance

/-- The parametric core-peeling trap `corePeelingTrap k`: disjoint union of `K_{k, k}` and `K_k`. -/
def corePeelingTrap (k : ℕ) : SimpleGraph (CorePeelVert k) where
  Adj := corePeelingAdj k
  symm := ⟨fun u v h => by cases u <;> cases v <;> simp_all [corePeelingAdj, ne_comm]⟩
  loopless := ⟨fun u => by cases u <;> simp [corePeelingAdj]⟩

instance instDecidableRelCorePeelingTrap (k : ℕ) : DecidableRel (corePeelingTrap k).Adj :=
  instDecidableRelCorePeelingAdj k

/-- Predicate identifying left bipartite vertices. -/
def CorePeelVert.isBipL {k : ℕ} : CorePeelVert k → Bool
  | .bipL _ => true
  | _ => false

/-- Predicate identifying right bipartite vertices. -/
def CorePeelVert.isBipR {k : ℕ} : CorePeelVert k → Bool
  | .bipR _ => true
  | _ => false

theorem corePeelingTrap_has_kClique (k : ℕ) :
    (corePeelingTrap k).IsNClique k (Finset.univ.image CorePeelVert.clq) := by
  refine ⟨?_, ?_⟩
  · intro u hu v hv huv
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hu hv
    rcases hu with ⟨i, rfl⟩
    rcases hv with ⟨j, rfl⟩
    simp only [corePeelingTrap, corePeelingAdj]
    intro h
    exact huv (congrArg CorePeelVert.clq h)
  · rw [Finset.card_image_of_injective _ (fun _ _ h => CorePeelVert.clq.inj h), Finset.card_fin]

/-- No clique of `corePeelingTrap k` has size greater than `k` (for `k ≥ 2`), so `ω = k`. -/
theorem corePeelingTrap_clique_card_le {k : ℕ} (hk : 2 ≤ k) {C : Finset (CorePeelVert k)}
    (hC : (corePeelingTrap k).IsClique (C : Set (CorePeelVert k))) :
    C.card ≤ k := by
  by_cases hsub : C ⊆ Finset.univ.image CorePeelVert.clq
  · calc C.card ≤ (Finset.univ.image CorePeelVert.clq).card := Finset.card_le_card hsub
      _ = k := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => CorePeelVert.clq.inj h),
          Finset.card_fin]
  · rw [Finset.not_subset] at hsub
    rcases hsub with ⟨u, huC, huNotClq⟩
    have hnoClq : ∀ i, CorePeelVert.clq i ∉ C := by
      intro i hiC
      have hne : u ≠ .clq i := fun heq =>
        huNotClq (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have hadj := hC huC hiC hne
      cases u <;> simp [corePeelingTrap, corePeelingAdj] at hadj
      exact huNotClq (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have hL1 : (C.filter (fun v => v.isBipL = true)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      rcases Finset.mem_filter.mp ha with ⟨haC, haL⟩
      rcases Finset.mem_filter.mp hb with ⟨hbC, hbL⟩
      by_contra hne
      have hadj := hC haC hbC hne
      cases a <;> cases b <;> simp [CorePeelVert.isBipL, corePeelingTrap, corePeelingAdj] at haL hbL hadj
    have hR1 : (C.filter (fun v => v.isBipR = true)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      rcases Finset.mem_filter.mp ha with ⟨haC, haR⟩
      rcases Finset.mem_filter.mp hb with ⟨hbC, hbR⟩
      by_contra hne
      have hadj := hC haC hbC hne
      cases a <;> cases b <;> simp [CorePeelVert.isBipR, corePeelingTrap, corePeelingAdj] at haR hbR hadj
    have hCeq : C = C.filter (fun v => v.isBipL = true) ∪ C.filter (fun v => v.isBipR = true) := by
      ext v
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hv
        cases v with
        | bipL _ => exact Or.inl ⟨hv, rfl⟩
        | bipR _ => exact Or.inr ⟨hv, rfl⟩
        | clq i => exact absurd hv (hnoClq i)
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    have hcard2 : C.card ≤ 2 := by
      rw [hCeq]
      exact (Finset.card_union_le _ _).trans (by omega)
    omega

/-- Phase 2 invariant for `corePeelingTrap`: once all `clq` vertices are gone and both sides of
`K_{k, k}` remain nonempty, `greedyMinDegElimAux` always terminates with a `K_2` of size `2`. -/
theorem corePeeling_phase2 {k : ℕ} (rule : MinDegRule (corePeelingTrap k))
    (S : Finset (CorePeelVert k))
    (hnoClq : ∀ i, CorePeelVert.clq i ∉ S)
    (hLne : ∃ i, CorePeelVert.bipL i ∈ S)
    (hRne : ∃ j, CorePeelVert.bipR j ∈ S) :
    (greedyMinDegElimAux (corePeelingTrap k) rule S).card = 2 := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    let L := S.filter (fun v => v.isBipL = true)
    let R := S.filter (fun v => v.isBipR = true)
    have hdisj : Disjoint L R := by
      rw [Finset.disjoint_left]
      intro v hvL hvR
      rw [Finset.mem_filter] at hvL hvR
      cases v <;> simp [CorePeelVert.isBipL, CorePeelVert.isBipR] at hvL hvR
    have hSunion : S = L ∪ R := by
      ext v
      simp only [L, R, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hv
        cases v with
        | bipL _ => exact Or.inl ⟨hv, rfl⟩
        | bipR _ => exact Or.inr ⟨hv, rfl⟩
        | clq i => exact absurd hv (hnoClq i)
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    have hScard : S.card = L.card + R.card := by
      rw [hSunion, Finset.card_union_of_disjoint hdisj]
    rcases hLne with ⟨i0, hi0⟩
    rcases hRne with ⟨j0, hj0⟩
    have hLpos : 1 ≤ L.card :=
      Finset.card_pos.mpr ⟨.bipL i0, Finset.mem_filter.mpr ⟨hi0, rfl⟩⟩
    have hRpos : 1 ≤ R.card :=
      Finset.card_pos.mpr ⟨.bipR j0, Finset.mem_filter.mpr ⟨hj0, rfl⟩⟩
    have hdegL : ∀ i, degIn (corePeelingTrap k) S (.bipL i) = R.card := by
      intro i
      unfold degIn
      congr 1
      ext v
      rw [Finset.mem_filter, Finset.mem_filter]
      cases v <;> simp [CorePeelVert.isBipR, corePeelingTrap, corePeelingAdj]
    have hdegR : ∀ j, degIn (corePeelingTrap k) S (.bipR j) = L.card := by
      intro j
      unfold degIn
      congr 1
      ext v
      rw [Finset.mem_filter, Finset.mem_filter]
      cases v <;> simp [CorePeelVert.isBipL, corePeelingTrap, corePeelingAdj]
    rw [greedyMinDegElimAux]
    by_cases h11 : L.card = 1 ∧ R.card = 1
    · have hclq : (corePeelingTrap k).IsClique (S : Set (CorePeelVert k)) := by
        intro u hu v hv huv
        have hu' : u ∈ S := hu
        have hv' : v ∈ S := hv
        cases u with
        | clq i => exact absurd hu' (hnoClq i)
        | bipL i =>
          cases v with
          | clq j => exact absurd hv' (hnoClq j)
          | bipR j => simp [corePeelingTrap, corePeelingAdj]
          | bipL j =>
            have h1L : CorePeelVert.bipL i ∈ L := Finset.mem_filter.mpr ⟨hu', rfl⟩
            have h2L : CorePeelVert.bipL j ∈ L := Finset.mem_filter.mpr ⟨hv', rfl⟩
            have hle := Finset.card_le_one.mp (le_of_eq h11.1) _ h1L _ h2L
            exact absurd hle huv
        | bipR i =>
          cases v with
          | clq j => exact absurd hv' (hnoClq j)
          | bipL j => simp [corePeelingTrap, corePeelingAdj]
          | bipR j =>
            have h1R : CorePeelVert.bipR i ∈ R := Finset.mem_filter.mpr ⟨hu', rfl⟩
            have h2R : CorePeelVert.bipR j ∈ R := Finset.mem_filter.mpr ⟨hv', rfl⟩
            have hle := Finset.card_le_one.mp (le_of_eq h11.2) _ h1R _ h2R
            exact absurd hle huv
      rw [dif_pos hclq, hScard, h11.1, h11.2]
    · have hnotClq : ¬ (corePeelingTrap k).IsClique (S : Set (CorePeelVert k)) := by
        intro hclq
        have hLle : L.card ≤ 1 := by
          rw [Finset.card_le_one]
          intro a ha b hb
          rcases Finset.mem_filter.mp ha with ⟨haS, haL⟩
          rcases Finset.mem_filter.mp hb with ⟨hbS, hbL⟩
          by_contra hne
          have hadj := hclq haS hbS hne
          cases a <;> cases b <;>
            simp [CorePeelVert.isBipL, corePeelingTrap, corePeelingAdj] at haL hbL hadj
        have hRle : R.card ≤ 1 := by
          rw [Finset.card_le_one]
          intro a ha b hb
          rcases Finset.mem_filter.mp ha with ⟨haS, haR⟩
          rcases Finset.mem_filter.mp hb with ⟨hbS, hbR⟩
          by_contra hne
          have hadj := hclq haS hbS hne
          cases a <;> cases b <;>
            simp [CorePeelVert.isBipR, corePeelingTrap, corePeelingAdj] at haR hbR hadj
        exact h11 ⟨by omega, by omega⟩
      rw [dif_neg hnotClq]
      have hS : S.Nonempty := ⟨.bipL i0, hi0⟩
      set v := rule.pick S hS with hv_def
      have hvMem : v ∈ S := rule.pick_mem S hS
      have hlt : (S.erase v).card < n := hn ▸ Finset.card_erase_lt_of_mem hvMem
      have hnoClq' : ∀ i, CorePeelVert.clq i ∉ S.erase v :=
        fun i h => hnoClq i (Finset.mem_of_mem_erase h)
      cases hv : v with
      | clq i =>
        exact absurd (hv ▸ hvMem) (hnoClq i)
      | bipL i =>
        have hmin := rule.pick_min S hS (.bipR j0) hj0
        rw [← hv_def, hv, hdegL, hdegR] at hmin
        have hLge2 : 2 ≤ L.card := by omega
        have hLerase : 1 ≤ (L.erase (.bipL i)).card := by
          have hmemL : CorePeelVert.bipL i ∈ L := Finset.mem_filter.mpr ⟨hv ▸ hvMem, rfl⟩
          rw [Finset.card_erase_of_mem hmemL]
          omega
        rcases Finset.card_pos.mp (by omega : 0 < (L.erase (.bipL i)).card) with ⟨w, hw⟩
        rcases Finset.mem_erase.mp hw with ⟨hwne, hwL⟩
        rcases Finset.mem_filter.mp hwL with ⟨hwS, hwIsL⟩
        have hLne' : ∃ i', CorePeelVert.bipL i' ∈ S.erase v := by
          cases w with
          | bipL i' => exact ⟨i', Finset.mem_erase.mpr ⟨hv ▸ hwne, hwS⟩⟩
          | bipR _ => simp [CorePeelVert.isBipL] at hwIsL
          | clq _ => simp [CorePeelVert.isBipL] at hwIsL
        have hRne' : ∃ j', CorePeelVert.bipR j' ∈ S.erase v :=
          ⟨j0, Finset.mem_erase.mpr ⟨by rw [hv]; simp, hj0⟩⟩
        exact ih _ hlt (S.erase v) hnoClq' hLne' hRne' rfl
      | bipR j =>
        have hmin := rule.pick_min S hS (.bipL i0) hi0
        rw [← hv_def, hv, hdegR, hdegL] at hmin
        have hRge2 : 2 ≤ R.card := by omega
        have hRerase : 1 ≤ (R.erase (.bipR j)).card := by
          have hmemR : CorePeelVert.bipR j ∈ R := Finset.mem_filter.mpr ⟨hv ▸ hvMem, rfl⟩
          rw [Finset.card_erase_of_mem hmemR]
          omega
        rcases Finset.card_pos.mp (by omega : 0 < (R.erase (.bipR j)).card) with ⟨w, hw⟩
        rcases Finset.mem_erase.mp hw with ⟨hwne, hwR⟩
        rcases Finset.mem_filter.mp hwR with ⟨hwS, hwIsR⟩
        have hRne' : ∃ j', CorePeelVert.bipR j' ∈ S.erase v := by
          cases w with
          | bipR j' => exact ⟨j', Finset.mem_erase.mpr ⟨hv ▸ hwne, hwS⟩⟩
          | bipL _ => simp [CorePeelVert.isBipR] at hwIsR
          | clq _ => simp [CorePeelVert.isBipR] at hwIsR
        have hLne' : ∃ i', CorePeelVert.bipL i' ∈ S.erase v :=
          ⟨i0, Finset.mem_erase.mpr ⟨by rw [hv]; simp, hi0⟩⟩
        exact ih _ hlt (S.erase v) hnoClq' hLne' hRne' rfl

/-- Phase 1 invariant for `corePeelingTrap`: while all vertices of `K_{k, k}` remain in `S`,
every `clq` vertex has strictly smaller induced degree (`≤ k - 1 < k`), so the entire `K_k`
is peeled away before `K_{k, k}` is touched. -/
theorem corePeeling_phase1 {k : ℕ} (hk : 2 ≤ k) (rule : MinDegRule (corePeelingTrap k))
    (S : Finset (CorePeelVert k))
    (hLall : ∀ i, CorePeelVert.bipL i ∈ S)
    (hRall : ∀ j, CorePeelVert.bipR j ∈ S) :
    (greedyMinDegElimAux (corePeelingTrap k) rule S).card = 2 := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hclqMem : ∃ i, CorePeelVert.clq i ∈ S
    · rcases hclqMem with ⟨i0, hi0⟩
      have hnotClq : ¬ (corePeelingTrap k).IsClique (S : Set (CorePeelVert k)) := by
        intro hclq
        have hadj := hclq (hLall ⟨0, by omega⟩) (hLall ⟨1, by omega⟩) (by
          intro h
          have := Fin.ext_iff.mp (CorePeelVert.bipL.inj h)
          dsimp at this
          omega)
        simp [corePeelingTrap, corePeelingAdj] at hadj
      rw [greedyMinDegElimAux, dif_neg hnotClq]
      have hS : S.Nonempty := ⟨.clq i0, hi0⟩
      set v := rule.pick S hS with hv_def
      have hvMem : v ∈ S := rule.pick_mem S hS
      have hlt : (S.erase v).card < n := hn ▸ Finset.card_erase_lt_of_mem hvMem
      have hdegClq : degIn (corePeelingTrap k) S (.clq i0) ≤ k - 1 := by
        unfold degIn
        have hsub : S.filter ((corePeelingTrap k).Adj (.clq i0)) ⊆
            (Finset.univ.erase i0).image CorePeelVert.clq := by
          intro u hu
          have hadj := (Finset.mem_filter.mp hu).2
          cases u with
          | bipL _ => simp [corePeelingTrap, corePeelingAdj] at hadj
          | bipR _ => simp [corePeelingTrap, corePeelingAdj] at hadj
          | clq j =>
            simp only [corePeelingTrap, corePeelingAdj] at hadj
            exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨Ne.symm hadj, Finset.mem_univ _⟩)
        calc (S.filter ((corePeelingTrap k).Adj (.clq i0))).card
            ≤ ((Finset.univ.erase i0).image CorePeelVert.clq).card := Finset.card_le_card hsub
          _ = k - 1 := by
            rw [Finset.card_image_of_injective _ (fun _ _ h => CorePeelVert.clq.inj h),
              Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_fin]
      have hdegL : ∀ i, degIn (corePeelingTrap k) S (.bipL i) = k := by
        intro i
        unfold degIn
        have heq : S.filter ((corePeelingTrap k).Adj (.bipL i)) =
            Finset.univ.image CorePeelVert.bipR := by
          ext u
          rw [Finset.mem_filter]
          cases u with
          | bipL _ => simp [corePeelingTrap, corePeelingAdj]
          | clq _ => simp [corePeelingTrap, corePeelingAdj]
          | bipR j => simp [corePeelingTrap, corePeelingAdj, hRall j]
        rw [heq, Finset.card_image_of_injective _ (fun _ _ h => CorePeelVert.bipR.inj h),
          Finset.card_fin]
      have hdegR : ∀ j, degIn (corePeelingTrap k) S (.bipR j) = k := by
        intro j
        unfold degIn
        have heq : S.filter ((corePeelingTrap k).Adj (.bipR j)) =
            Finset.univ.image CorePeelVert.bipL := by
          ext u
          rw [Finset.mem_filter]
          cases u with
          | bipR _ => simp [corePeelingTrap, corePeelingAdj]
          | clq _ => simp [corePeelingTrap, corePeelingAdj]
          | bipL i => simp [corePeelingTrap, corePeelingAdj, hLall i]
        rw [heq, Finset.card_image_of_injective _ (fun _ _ h => CorePeelVert.bipL.inj h),
          Finset.card_fin]
      have hmin := rule.pick_min S hS (.clq i0) hi0
      rw [← hv_def] at hmin
      cases hv : v with
      | bipL i =>
        rw [hv, hdegL] at hmin
        omega
      | bipR j =>
        rw [hv, hdegR] at hmin
        omega
      | clq i =>
        have hLall' : ∀ i', CorePeelVert.bipL i' ∈ S.erase v :=
          fun i' => Finset.mem_erase.mpr ⟨by rw [hv]; simp, hLall i'⟩
        have hRall' : ∀ j', CorePeelVert.bipR j' ∈ S.erase v :=
          fun j' => Finset.mem_erase.mpr ⟨by rw [hv]; simp, hRall j'⟩
        exact ih _ hlt (S.erase v) hLall' hRall' rfl
    · push Not at hclqMem
      exact corePeeling_phase2 rule S hclqMem ⟨⟨0, by omega⟩, hLall _⟩ ⟨⟨0, by omega⟩, hRall _⟩

/-- **Unbounded approximation failure of Min-Degree Elimination / Core-Peeling Clique**
(`[PROVED → BARRIER]`): for every `k ≥ 3` and every tie-breaking rule `rule`,
`greedyMinDegElimClique` peels away the entire `K_k` and outputs a clique of size `2` on
`corePeelingTrap k`, while `ω(corePeelingTrap k) = k`. Refutes iterative minimum-degree
elimination clique heuristics (LaPlante 2015, Tamta–Pande–Dhami, Woeginger #99/#104,
Cardenas et al. `arXiv:1504.06890`). -/
theorem minDegElim_unbounded_gap {k : ℕ} (hk : 3 ≤ k)
    (rule : MinDegRule (corePeelingTrap k)) :
    (greedyMinDegElimClique (corePeelingTrap k) rule).card = 2 ∧
      ∃ C : Finset (CorePeelVert k), (corePeelingTrap k).IsNClique k C := by
  refine ⟨?_, Finset.univ.image CorePeelVert.clq, corePeelingTrap_has_kClique k⟩
  exact corePeeling_phase1 (by omega) rule Finset.univ (fun _ => Finset.mem_univ _)
    (fun _ => Finset.mem_univ _)

/-! ## Section 4: Counterexample 3 — Min-Degree Greedy MIS Fails Arbitrarily Badly -/

/-- Vertex type of `misTrap d`: one degree-`d` `trap` vertex, an independent set `ind` of size `d`,
and a `(d + 1)`-clique `clq`, total `2d + 2` vertices. -/
inductive MISTrapVert (d : ℕ) where
  | trap : MISTrapVert d
  | ind : Fin d → MISTrapVert d
  | clq : Fin (d + 1) → MISTrapVert d
  deriving DecidableEq

/-- Equivalence `MISTrapVert d ≃ Unit ⊕ Fin d ⊕ Fin (d + 1)` providing `Fintype`. -/
def misTrapVertEquiv (d : ℕ) : MISTrapVert d ≃ Unit ⊕ Fin d ⊕ Fin (d + 1) where
  toFun
    | .trap => Sum.inl ()
    | .ind i => Sum.inr (Sum.inl i)
    | .clq j => Sum.inr (Sum.inr j)
  invFun
    | Sum.inl () => .trap
    | Sum.inr (Sum.inl i) => .ind i
    | Sum.inr (Sum.inr j) => .clq j
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro (⟨⟩ | i | j) <;> rfl

instance instFintypeMISTrapVert (d : ℕ) : Fintype (MISTrapVert d) :=
  Fintype.ofEquiv _ (misTrapVertEquiv d).symm

theorem card_misTrapVert (d : ℕ) : Fintype.card (MISTrapVert d) = 2 * d + 2 := by
  rw [Fintype.card_congr (misTrapVertEquiv d)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  omega

/-- Adjacency relation of `misTrap d`: `trap` connects to all `ind`, every `ind` connects to all
`clq`, and `clq` forms a complete graph `K_{d+1}`. -/
def misTrapAdj (d : ℕ) : MISTrapVert d → MISTrapVert d → Prop
  | .trap, .ind _ => True
  | .ind _, .trap => True
  | .ind _, .clq _ => True
  | .clq _, .ind _ => True
  | .clq i, .clq j => i ≠ j
  | _, _ => False

instance instDecidableRelMISTrapAdj (d : ℕ) : DecidableRel (misTrapAdj d) := by
  intro u v
  cases u <;> cases v <;> simp only [misTrapAdj] <;> infer_instance

/-- Parametric trap graph `misTrap d` defeating min-degree greedy MIS with ratio `d / 2`. -/
def misTrap (d : ℕ) : SimpleGraph (MISTrapVert d) where
  Adj := misTrapAdj d
  symm := ⟨fun u v h => by cases u <;> cases v <;> simp_all [misTrapAdj, ne_comm]⟩
  loopless := ⟨fun u => by cases u <;> simp [misTrapAdj]⟩

instance instDecidableRelMISTrap (d : ℕ) : DecidableRel (misTrap d).Adj :=
  instDecidableRelMISTrapAdj d

theorem misTrap_deg_trap (d : ℕ) :
    degIn (misTrap d) Finset.univ .trap = d := by
  unfold degIn
  have h : Finset.univ.filter ((misTrap d).Adj .trap) = Finset.univ.image MISTrapVert.ind := by
    ext v
    rw [Finset.mem_filter]
    cases v <;> simp [misTrap, misTrapAdj]
  rw [h, Finset.card_image_of_injective _ (fun _ _ h' => MISTrapVert.ind.inj h'), Finset.card_fin]

theorem misTrap_deg_ind (d : ℕ) (i : Fin d) :
    degIn (misTrap d) Finset.univ (.ind i) = d + 2 := by
  unfold degIn
  have h : Finset.univ.filter ((misTrap d).Adj (.ind i)) =
      insert .trap (Finset.univ.image MISTrapVert.clq) := by
    ext v
    rw [Finset.mem_filter]
    cases v <;> simp [misTrap, misTrapAdj]
  rw [h, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (fun _ _ h' => MISTrapVert.clq.inj h'), Finset.card_fin]

theorem misTrap_deg_clq (d : ℕ) (j : Fin (d + 1)) :
    degIn (misTrap d) Finset.univ (.clq j) = 2 * d := by
  unfold degIn
  have h : Finset.univ.filter ((misTrap d).Adj (.clq j)) =
      Finset.univ.image MISTrapVert.ind ∪ (Finset.univ.erase j).image MISTrapVert.clq := by
    ext v
    rw [Finset.mem_filter]
    cases v with
    | trap => simp [misTrap, misTrapAdj]
    | ind _ => simp [misTrap, misTrapAdj]
    | clq j' => simp [misTrap, misTrapAdj, ne_comm]
  have hdisj : Disjoint (Finset.univ.image (MISTrapVert.ind (d := d)))
      ((Finset.univ.erase j).image MISTrapVert.clq) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_image.mp hv1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hv2 with ⟨_, _, h'⟩
    cases h'
  rw [h, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h' => MISTrapVert.ind.inj h'),
    Finset.card_image_of_injective _ (fun _ _ h' => MISTrapVert.clq.inj h'),
    Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin, Finset.card_fin]
  omega

/-- The `ind` vertices of `misTrap d` form an independent set of size `d` (`[PROVED]`). -/
theorem misTrap_has_dIndepSet (d : ℕ) :
    (misTrap d).IsNIndepSet d (Finset.univ.image MISTrapVert.ind) := by
  refine ⟨?_, ?_⟩
  · intro u hu v hv _
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hu hv
    rcases hu with ⟨i, rfl⟩
    rcases hv with ⟨j, rfl⟩
    simp [misTrap, misTrapAdj]
  · rw [Finset.card_image_of_injective _ (fun _ _ h => MISTrapVert.ind.inj h), Finset.card_fin]

/-- No independent set of `misTrap d` has size greater than `d` (for `d ≥ 2`), so `α = d`. -/
theorem misTrap_indepSet_card_le {d : ℕ} (hd : 2 ≤ d) {I : Finset (MISTrapVert d)}
    (hI : (misTrap d).IsIndepSet (I : Set (MISTrapVert d))) :
    I.card ≤ d := by
  by_cases hsub : I ⊆ Finset.univ.image MISTrapVert.ind
  · calc I.card ≤ (Finset.univ.image MISTrapVert.ind).card := Finset.card_le_card hsub
      _ = d := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => MISTrapVert.ind.inj h), Finset.card_fin]
  · rw [Finset.not_subset] at hsub
    rcases hsub with ⟨u, huI, huNotInd⟩
    have hnoInd : ∀ i, MISTrapVert.ind i ∉ I := by
      intro i hiI
      have hne : u ≠ .ind i := fun heq =>
        huNotInd (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have hnadj := hI huI hiI hne
      cases u with
      | trap => exact hnadj (by simp [misTrap, misTrapAdj])
      | clq _ => exact hnadj (by simp [misTrap, misTrapAdj])
      | ind _ => exact huNotInd (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have hclqLe1 : (I ∩ Finset.univ.image MISTrapVert.clq).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      rcases Finset.mem_inter.mp ha with ⟨haI, haC⟩
      rcases Finset.mem_inter.mp hb with ⟨hbI, hbC⟩
      rcases Finset.mem_image.mp haC with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hbC with ⟨j, _, rfl⟩
      by_contra hne
      have hij : i ≠ j := fun h => hne (congrArg MISTrapVert.clq h)
      exact hI haI hbI hne (by simp [misTrap, misTrapAdj, hij])
    have hIsub : I ⊆ insert .trap (I ∩ Finset.univ.image MISTrapVert.clq) := by
      intro v hv
      cases v with
      | trap => simp
      | ind i => exact absurd hv (hnoInd i)
      | clq j =>
        exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr
          ⟨hv, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
    have hcard2 : I.card ≤ 2 := by
      calc I.card ≤ (insert .trap (I ∩ Finset.univ.image MISTrapVert.clq)).card :=
            Finset.card_le_card hIsub
        _ ≤ (I ∩ Finset.univ.image MISTrapVert.clq).card + 1 := Finset.card_insert_le _ _
        _ ≤ 2 := by omega
    omega

/-- **Unbounded approximation failure of Min-Degree Greedy MIS** (`[PROVED → BARRIER]`):
for every `d ≥ 3` and every tie-breaking rule `rule`, `greedyMinDegIS` selects the unique
minimum-degree vertex `trap` (eliminating all of `A`) and returns an independent set of size `2`,
while `α(misTrap d) = d`. -/
theorem greedyMinDegIS_unbounded_gap {d : ℕ} (hd : 3 ≤ d)
    (rule : MinDegRule (misTrap d)) :
    (greedyMinDegIS (misTrap d) rule).card = 2 ∧
      ∃ I : Finset (MISTrapVert d), (misTrap d).IsNIndepSet d I := by
  refine ⟨?_, Finset.univ.image MISTrapVert.ind, misTrap_has_dIndepSet d⟩
  unfold greedyMinDegIS
  rw [greedyMinDegISAux]
  have huniv : (Finset.univ : Finset (MISTrapVert d)).Nonempty := ⟨.trap, Finset.mem_univ _⟩
  rw [dif_pos huniv]
  have hpick0 : rule.pick Finset.univ huniv = .trap := by
    have hmin := rule.pick_min Finset.univ huniv .trap (Finset.mem_univ _)
    rw [misTrap_deg_trap] at hmin
    cases h : rule.pick Finset.univ huniv with
    | trap => rfl
    | ind i =>
      rw [h, misTrap_deg_ind] at hmin
      omega
    | clq j =>
      rw [h, misTrap_deg_clq] at hmin
      omega
  dsimp only
  rw [hpick0]
  have hS1eq : Finset.univ.filter (fun u => u ≠ MISTrapVert.trap ∧ ¬ (misTrap d).Adj .trap u) =
      Finset.univ.image MISTrapVert.clq := by
    ext v
    rw [Finset.mem_filter]
    cases v <;> simp [misTrap, misTrapAdj]
  rw [hS1eq]
  have hS1 : (Finset.univ.image (MISTrapVert.clq (d := d))).Nonempty :=
    ⟨.clq ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  rw [greedyMinDegISAux, dif_pos hS1]
  have hmem1 := rule.pick_mem _ hS1
  rcases Finset.mem_image.mp hmem1 with ⟨j, -, hj⟩
  dsimp only
  rw [← hj]
  have hS2 : (Finset.univ.image MISTrapVert.clq).filter
      (fun u => u ≠ MISTrapVert.clq j ∧ ¬ (misTrap d).Adj (.clq j) u) = ∅ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false, not_and]
    rintro ⟨j', rfl⟩ hne hnadj
    apply hnadj
    simp only [misTrap, misTrapAdj]
    intro heq
    exact hne (congrArg MISTrapVert.clq heq.symm)
  rw [hS2, greedyMinDegISAux, dif_neg (by simp)]
  simp

/-! ## Section 5: Part 2A — Bounded-Swap Local-Search Clique Counterexamples -/

/-- A clique `C` is a **`t`-swap local optimum** for Maximum Clique if no clique `C'` formed by
deleting at most `t` vertices from `C` (and adding arbitrarily many vertices) is strictly larger
than `C`. -/
def IsTSwapLocalOptClique {V : Type*} [DecidableEq V] (G : SimpleGraph V) (t : ℕ)
    (C : Finset V) : Prop :=
  G.IsClique (C : Set V) ∧
    ∀ C' : Finset V, G.IsClique (C' : Set V) → (C \ C').card ≤ t → C'.card ≤ C.card

/-- A clique `C` is **maximal** if no vertex outside `C` can be added to form a larger clique. -/
def IsMaximalCliqueFinset {V : Type*} [DecidableEq V] (G : SimpleGraph V) (C : Finset V) : Prop :=
  G.IsClique (C : Set V) ∧ ∀ v, v ∉ C → ¬ G.IsClique ((insert v C : Finset V) : Set V)

/-- Every `t`-swap local optimum is in particular a maximal clique. -/
theorem isMaximal_of_isTSwapLocalOpt {V : Type*} [DecidableEq V] {G : SimpleGraph V} {t : ℕ}
    {C : Finset V} (h : IsTSwapLocalOptClique G t C) :
    IsMaximalCliqueFinset G C := by
  refine ⟨h.1, ?_⟩
  intro v hv hclq
  have hdiff : (C \ insert v C).card ≤ t := by
    have : C \ insert v C = ∅ := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.notMem_empty, iff_false, not_and,
        not_not]
      intro hx
      exact Or.inr hx
    rw [this]
    simp
  have hle := h.2 (insert v C) hclq hdiff
  rw [Finset.card_insert_of_notMem hv] at hle
  omega

/-- Adjacency of the connected bridged-clique trap `bridgeCliqueTrap t k`: a `K_{t+1}` and a
`K_k` joined by the single bridge edge `(inl 0, inr 0)`. -/
def bridgeCliqueAdj (t k : ℕ) : Fin (t + 1) ⊕ Fin k → Fin (t + 1) ⊕ Fin k → Prop
  | Sum.inl i, Sum.inl j => i ≠ j
  | Sum.inr i, Sum.inr j => i ≠ j
  | Sum.inl i, Sum.inr j => i.val = 0 ∧ j.val = 0
  | Sum.inr j, Sum.inl i => i.val = 0 ∧ j.val = 0

/-- Connected local-search trap `bridgeCliqueTrap t k` on `t + 1 + k` vertices. -/
def bridgeCliqueTrap (t k : ℕ) : SimpleGraph (Fin (t + 1) ⊕ Fin k) where
  Adj := bridgeCliqueAdj t k
  symm := ⟨fun u v h => by cases u <;> cases v <;> simp_all [bridgeCliqueAdj, ne_comm]⟩
  loopless := ⟨fun u => by cases u <;> simp [bridgeCliqueAdj]⟩

/-- `bridgeCliqueTrap t k` is connected for all `k ≥ 1`. -/
theorem bridgeCliqueTrap_connected {t k : ℕ} (hk : 1 ≤ k) :
    (bridgeCliqueTrap t k).Connected := by
  have : Nonempty (Fin (t + 1) ⊕ Fin k) := ⟨Sum.inl ⟨0, Nat.succ_pos t⟩⟩
  refine SimpleGraph.Connected.mk ?_
  have hbridge : (bridgeCliqueTrap t k).Reachable (Sum.inl ⟨0, Nat.succ_pos t⟩)
      (Sum.inr ⟨0, hk⟩) :=
    SimpleGraph.Adj.reachable ⟨rfl, rfl⟩
  have hreachL : ∀ i : Fin (t + 1),
      (bridgeCliqueTrap t k).Reachable (Sum.inl ⟨0, Nat.succ_pos t⟩) (Sum.inl i) := by
    intro i
    by_cases hi : i = ⟨0, Nat.succ_pos t⟩
    · rw [hi]
    · exact SimpleGraph.Adj.reachable (Ne.symm hi)
  have hreachR : ∀ j : Fin k,
      (bridgeCliqueTrap t k).Reachable (Sum.inr ⟨0, hk⟩) (Sum.inr j) := by
    intro j
    by_cases hj : j = ⟨0, hk⟩
    · rw [hj]
    · exact SimpleGraph.Adj.reachable (Ne.symm hj)
  have hto0 : ∀ u, (bridgeCliqueTrap t k).Reachable (Sum.inl ⟨0, Nat.succ_pos t⟩) u := by
    rintro (i | j)
    · exact hreachL i
    · exact hbridge.trans (hreachR j)
  intro u v
  exact (hto0 u).symm.trans (hto0 v)

/-- **Connected `t`-Swap Local-Search Clique Barrier** (`[PROVED → BARRIER]`):
for every `t ≥ 1` and `k ≥ 1`, `bridgeCliqueTrap t k` is connected, its left `K_{t+1}` is both
a maximal clique and a `t`-swap local optimum of size `t + 1`, and its right `K_k` is a `k`-clique
(arbitrary gap `k / (t + 1)`). -/
theorem tSwapLocalSearchClique_trap {t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k) :
    (bridgeCliqueTrap t k).Connected ∧
      IsTSwapLocalOptClique (bridgeCliqueTrap t k) t (Finset.univ.image Sum.inl) ∧
      (Finset.univ.image (Sum.inl : Fin (t + 1) → Fin (t + 1) ⊕ Fin k)).card = t + 1 ∧
      (bridgeCliqueTrap t k).IsNClique k (Finset.univ.image Sum.inr) := by
  set L : Finset (Fin (t + 1) ⊕ Fin k) := Finset.univ.image Sum.inl
  set R : Finset (Fin (t + 1) ⊕ Fin k) := Finset.univ.image Sum.inr
  have hLcard : L.card = t + 1 := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin]
  have hLclq : (bridgeCliqueTrap t k).IsClique (L : Set _) := by
    intro u hu v hv huv
    simp only [L, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hu hv
    rcases hu with ⟨i, rfl⟩
    rcases hv with ⟨j, rfl⟩
    exact fun h => huv (congrArg Sum.inl h)
  have hRclq : (bridgeCliqueTrap t k).IsNClique k R := by
    refine ⟨?_, ?_⟩
    · intro u hu v hv huv
      simp only [R, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hu hv
      rcases hu with ⟨i, rfl⟩
      rcases hv with ⟨j, rfl⟩
      exact fun h => huv (congrArg Sum.inr h)
    · rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_fin]
  refine ⟨bridgeCliqueTrap_connected hk, ⟨hLclq, ?_⟩, hLcard, hRclq⟩
  intro C' hC' hdiff
  have hinter : (L ∩ C').Nonempty := by
    have hsum : (L ∩ C').card + (L \ C').card = L.card := Finset.card_inter_add_card_sdiff L C'
    exact Finset.card_pos.mp (by omega)
  rcases hinter with ⟨a, ha⟩
  rcases Finset.mem_inter.mp ha with ⟨haL, haC'⟩
  rcases Finset.mem_image.mp haL with ⟨i, _, rfl⟩
  by_cases hsub : C' ⊆ L
  · exact Finset.card_le_card hsub
  · rw [Finset.not_subset] at hsub
    rcases hsub with ⟨b, hbC', hbNotL⟩
    cases b with
    | inl i' =>
      exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ i')) hbNotL
    | inr j =>
      have hadjAB : (bridgeCliqueTrap t k).Adj (Sum.inl i) (Sum.inr j) :=
        hC' haC' hbC' (by simp)
      have hi0 : i = ⟨0, Nat.succ_pos t⟩ := Fin.ext hadjAB.1
      have hj0 : j = ⟨0, hk⟩ := Fin.ext hadjAB.2
      have hC'sub : C' ⊆ {Sum.inl i, Sum.inr j} := by
        intro x hx
        by_cases hxa : x = Sum.inl i
        · simp [hxa]
        · by_cases hxb : x = Sum.inr j
          · simp [hxb]
          · have hadj1 := hC' haC' hx (Ne.symm hxa)
            have hadj2 := hC' hbC' hx (Ne.symm hxb)
            cases x with
            | inl i' =>
              have hi'0 : i' = ⟨0, Nat.succ_pos t⟩ := Fin.ext hadj2.1
              exact absurd (by rw [hi'0, hi0]) hxa
            | inr j' =>
              have hj'0 : j' = ⟨0, hk⟩ := Fin.ext hadj1.2
              exact absurd (by rw [hj'0, hj0]) hxb
      calc C'.card ≤ ({Sum.inl i, Sum.inr j} : Finset (Fin (t + 1) ⊕ Fin k)).card :=
            Finset.card_le_card hC'sub
        _ ≤ 2 := Finset.card_le_two
        _ ≤ L.card := by omega

/-- **Connected `1`-Swap Local-Search Clique Trap** (`[PROVED → BARRIER]`): for every `k ≥ 3`,
there is a connected graph with a maximal `1`-swap locally optimal clique of size `2` and a
`k`-clique. -/
theorem localSearchClique_trap {k : ℕ} (hk : 3 ≤ k) :
    (bridgeCliqueTrap 1 k).Connected ∧
      IsMaximalCliqueFinset (bridgeCliqueTrap 1 k) (Finset.univ.image Sum.inl) ∧
      IsTSwapLocalOptClique (bridgeCliqueTrap 1 k) 1 (Finset.univ.image Sum.inl) ∧
      (Finset.univ.image (Sum.inl : Fin 2 → Fin 2 ⊕ Fin k)).card = 2 ∧
      (bridgeCliqueTrap 1 k).IsNClique k (Finset.univ.image Sum.inr) := by
  have ⟨hconn, hopt, hcard, hclq⟩ := tSwapLocalSearchClique_trap (t := 1) (k := k) le_rfl (by omega)
  exact ⟨hconn, isMaximal_of_isTSwapLocalOpt hopt, hopt, hcard, hclq⟩

/-- **Connected `2`-Swap Local-Search Clique Trap** (`[PROVED → BARRIER]`): for every `k ≥ 4`,
there is a connected graph with a maximal `2`-swap locally optimal clique of size `3` and a
`k`-clique. -/
theorem twoSwapLocalSearchClique_trap {k : ℕ} (hk : 4 ≤ k) :
    (bridgeCliqueTrap 2 k).Connected ∧
      IsMaximalCliqueFinset (bridgeCliqueTrap 2 k) (Finset.univ.image Sum.inl) ∧
      IsTSwapLocalOptClique (bridgeCliqueTrap 2 k) 2 (Finset.univ.image Sum.inl) ∧
      (Finset.univ.image (Sum.inl : Fin 3 → Fin 3 ⊕ Fin k)).card = 3 ∧
      (bridgeCliqueTrap 2 k).IsNClique k (Finset.univ.image Sum.inr) := by
  have ⟨hconn, hopt, hcard, hclq⟩ :=
    tSwapLocalSearchClique_trap (t := 2) (k := k) (by omega) (by omega)
  exact ⟨hconn, isMaximal_of_isTSwapLocalOpt hopt, hopt, hcard, hclq⟩

/-! ## Section 6: Part 2B — Greedy Max-Degree Vertex Cover Counterexamples (7-Vertex & Harmonic) -/

/-- A vertex set `C : Finset V` is a **vertex cover** of `G` if every edge has at least one
endpoint in `C`. -/
def IsVertexCover {V : Type*} (G : SimpleGraph V) (C : Finset V) : Prop :=
  ∀ u v, G.Adj u v → u ∈ C ∨ v ∈ C

/-- Helper recursion for **Max-Degree Greedy Vertex Cover**: while the uncovered vertex set `R`
still spans an edge (is not an independent set), add a vertex of maximum induced degree in `R`
to the cover and remove it from `R`. -/
def greedyMaxDegVCAux {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (rule : MaxDegRule G) (R : Finset V) : Finset V :=
  if hI : G.IsIndepSet (R : Set V) then
    ∅
  else
    have hR : R.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact hI (by simp)
    let v := rule.pick R hR
    insert v (greedyMaxDegVCAux G rule (R.erase v))
termination_by R.card
decreasing_by
  exact Finset.card_erase_lt_of_mem (rule.pick_mem R hR)

/-- **Max-Degree Greedy Vertex Cover** heuristic starting from all vertices. -/
def greedyMaxDegVC {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (rule : MaxDegRule G) : Finset V :=
  greedyMaxDegVCAux G rule Finset.univ

theorem greedyMaxDegVCAux_covers {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (rule : MaxDegRule G) (R : Finset V) :
    ∀ u ∈ R, ∀ v ∈ R, G.Adj u v →
      u ∈ greedyMaxDegVCAux G rule R ∨ v ∈ greedyMaxDegVCAux G rule R := by
  induction hn : R.card using Nat.strong_induction_on generalizing R with
  | h n ih =>
    rw [greedyMaxDegVCAux]
    split_ifs with hI
    · intro u hu v hv hadj
      exact absurd hadj (hI hu hv (G.ne_of_adj hadj))
    · have hR : R.Nonempty := by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne
        exact hI (by simp)
      dsimp only
      set w := rule.pick R hR
      have hlt : (R.erase w).card < n := hn ▸ Finset.card_erase_lt_of_mem (rule.pick_mem R hR)
      intro u hu v hv hadj
      by_cases huw : u = w
      · exact Or.inl (by simp [huw])
      · by_cases hvw : v = w
        · exact Or.inr (by simp [hvw])
        · rcases ih _ hlt (R.erase w) rfl u (Finset.mem_erase.mpr ⟨huw, hu⟩)
            v (Finset.mem_erase.mpr ⟨hvw, hv⟩) hadj with h1 | h2
          · exact Or.inl (Finset.mem_insert_of_mem h1)
          · exact Or.inr (Finset.mem_insert_of_mem h2)

/-- Soundness (`[PROVED]`): `greedyMaxDegVC` always returns a valid vertex cover. -/
theorem greedyMaxDegVC_isVertexCover {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (rule : MaxDegRule G) :
    IsVertexCover G (greedyMaxDegVC G rule) :=
  fun u v hadj => greedyMaxDegVCAux_covers G rule Finset.univ u (Finset.mem_univ _)
    v (Finset.mem_univ _) hadj

/-! ### Section 6.1: Concrete 7-Vertex Counterexample (`vcStarMatchTrap 3`) -/

/-- Vertex type of `vcStarMatchTrap k`: a `hub` connected to `k` `left` vertices, each matched to
a distinct `right` leaf (`2k + 1` vertices; `7` vertices when `k = 3`). -/
inductive VCStarMatchVert (k : ℕ) where
  | hub : VCStarMatchVert k
  | left : Fin k → VCStarMatchVert k
  | right : Fin k → VCStarMatchVert k
  deriving DecidableEq

def vcStarMatchVertEquiv (k : ℕ) : VCStarMatchVert k ≃ Unit ⊕ Fin k ⊕ Fin k where
  toFun
    | .hub => Sum.inl ()
    | .left i => Sum.inr (Sum.inl i)
    | .right i => Sum.inr (Sum.inr i)
  invFun
    | Sum.inl () => .hub
    | Sum.inr (Sum.inl i) => .left i
    | Sum.inr (Sum.inr i) => .right i
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro (⟨⟩ | i | i) <;> rfl

instance instFintypeVCStarMatchVert (k : ℕ) : Fintype (VCStarMatchVert k) :=
  Fintype.ofEquiv _ (vcStarMatchVertEquiv k).symm

theorem card_vcStarMatchVert (k : ℕ) : Fintype.card (VCStarMatchVert k) = 2 * k + 1 := by
  rw [Fintype.card_congr (vcStarMatchVertEquiv k)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  omega

def vcStarMatchAdj (k : ℕ) : VCStarMatchVert k → VCStarMatchVert k → Prop
  | .hub, .left _ => True
  | .left _, .hub => True
  | .left i, .right j => i = j
  | .right j, .left i => i = j
  | _, _ => False

instance instDecidableRelVCStarMatchAdj (k : ℕ) : DecidableRel (vcStarMatchAdj k) := by
  intro u v
  cases u <;> cases v <;> simp only [vcStarMatchAdj] <;> infer_instance

/-- Star-plus-matching trap `vcStarMatchTrap k` on `2k + 1` vertices. -/
def vcStarMatchTrap (k : ℕ) : SimpleGraph (VCStarMatchVert k) where
  Adj := vcStarMatchAdj k
  symm := ⟨fun u v h => by cases u <;> cases v <;> simp_all [vcStarMatchAdj]⟩
  loopless := ⟨fun u => by cases u <;> simp [vcStarMatchAdj]⟩

instance instDecidableRelVCStarMatchTrap (k : ℕ) : DecidableRel (vcStarMatchTrap k).Adj :=
  instDecidableRelVCStarMatchAdj k

/-- The 7-vertex greedy Vertex Cover counterexample. -/
abbrev vcTrap7 : SimpleGraph (VCStarMatchVert 3) := vcStarMatchTrap 3

theorem vcStarMatchTrap_left_isVertexCover (k : ℕ) :
    IsVertexCover (vcStarMatchTrap k) (Finset.univ.image VCStarMatchVert.left) := by
  intro u v hadj
  cases u <;> cases v <;> simp [vcStarMatchTrap, vcStarMatchAdj] at hadj ⊢

theorem vcStarMatchTrap_deg_hub (k : ℕ) :
    degIn (vcStarMatchTrap k) Finset.univ .hub = k := by
  unfold degIn
  have h : Finset.univ.filter ((vcStarMatchTrap k).Adj .hub) =
      Finset.univ.image VCStarMatchVert.left := by
    ext v
    rw [Finset.mem_filter]
    cases v <;> simp [vcStarMatchTrap, vcStarMatchAdj]
  rw [h, Finset.card_image_of_injective _ (fun _ _ h' => VCStarMatchVert.left.inj h'),
    Finset.card_fin]

theorem vcStarMatchTrap_deg_left (k : ℕ) (i : Fin k) :
    degIn (vcStarMatchTrap k) Finset.univ (.left i) = 2 := by
  unfold degIn
  have h : Finset.univ.filter ((vcStarMatchTrap k).Adj (.left i)) = {.hub, .right i} := by
    ext v
    rw [Finset.mem_filter]
    cases v <;> simp [vcStarMatchTrap, vcStarMatchAdj, eq_comm]
  rw [h, Finset.card_pair (by simp)]

theorem vcStarMatchTrap_deg_right (k : ℕ) (i : Fin k) :
    degIn (vcStarMatchTrap k) Finset.univ (.right i) = 1 := by
  unfold degIn
  have h : Finset.univ.filter ((vcStarMatchTrap k).Adj (.right i)) = {.left i} := by
    ext v
    rw [Finset.mem_filter]
    cases v <;> simp [vcStarMatchTrap, vcStarMatchAdj]
  rw [h, Finset.card_singleton]

/-- Every vertex cover of `vcStarMatchTrap k` has cardinality at least `k` (due to the `k`
vertex-disjoint matching edges `(left i, right i)`). -/
theorem vcStarMatchTrap_vc_ge (k : ℕ) {C : Finset (VCStarMatchVert k)}
    (hC : IsVertexCover (vcStarMatchTrap k) C) :
    k ≤ C.card := by
  let f : Fin k → VCStarMatchVert k := fun i =>
    if VCStarMatchVert.left i ∈ C then .left i else .right i
  have hf_mem : ∀ i, f i ∈ C := by
    intro i
    dsimp [f]
    split_ifs with h
    · exact h
    · rcases hC (.left i) (.right i) (by simp [vcStarMatchTrap, vcStarMatchAdj]) with hl | hr
      · exact absurd hl h
      · exact hr
  have hf_inj : Function.Injective f := by
    intro i j hij
    dsimp [f] at hij
    split_ifs at hij <;> simp_all
  calc k = (Finset.univ.image f).card := by
        rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
    _ ≤ C.card := Finset.card_le_card (by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
        exact hf_mem i)

/-- On `vcStarMatchTrap k` (`k ≥ 3`), every max-degree greedy VC run picks `hub` first and then
must still cover all `k` disjoint matching edges, outputting at least `k + 1` vertices (strictly
more than the optimal vertex cover of size `k`). -/
theorem greedyMaxDegVC_vcStarMatch_fails {k : ℕ} (hk : 3 ≤ k)
    (rule : MaxDegRule (vcStarMatchTrap k)) :
    k + 1 ≤ (greedyMaxDegVC (vcStarMatchTrap k) rule).card ∧
      ∃ Copt : Finset (VCStarMatchVert k),
        IsVertexCover (vcStarMatchTrap k) Copt ∧ Copt.card = k := by
  refine ⟨?_, Finset.univ.image VCStarMatchVert.left, vcStarMatchTrap_left_isVertexCover k, by
    rw [Finset.card_image_of_injective _ (fun _ _ h => VCStarMatchVert.left.inj h),
      Finset.card_fin]⟩
  unfold greedyMaxDegVC
  rw [greedyMaxDegVCAux]
  have hnotInd : ¬ (vcStarMatchTrap k).IsIndepSet
      ((Finset.univ : Finset (VCStarMatchVert k)) : Set _) := by
    intro hI
    exact hI (Finset.mem_univ (.hub)) (Finset.mem_univ (.left ⟨0, by omega⟩)) (by simp)
      (by simp [vcStarMatchTrap, vcStarMatchAdj])
  rw [dif_neg hnotInd]
  have huniv : (Finset.univ : Finset (VCStarMatchVert k)).Nonempty := ⟨.hub, Finset.mem_univ _⟩
  have hpick0 : rule.pick Finset.univ huniv = .hub := by
    have hmax := rule.pick_max Finset.univ huniv .hub (Finset.mem_univ _)
    rw [vcStarMatchTrap_deg_hub] at hmax
    cases h : rule.pick Finset.univ huniv with
    | hub => rfl
    | left i =>
      rw [h, vcStarMatchTrap_deg_left] at hmax
      omega
    | right i =>
      rw [h, vcStarMatchTrap_deg_right] at hmax
      omega
  dsimp only
  rw [hpick0]
  set Ctail := greedyMaxDegVCAux (vcStarMatchTrap k) rule (Finset.univ.erase .hub)
  have hhubNotMem : VCStarMatchVert.hub ∉ Ctail := by
    have hsub : ∀ R, greedyMaxDegVCAux (vcStarMatchTrap k) rule R ⊆ R := by
      intro R
      induction hn : R.card using Nat.strong_induction_on generalizing R with
      | h n ih =>
        rw [greedyMaxDegVCAux]
        split_ifs with hI
        · exact Finset.empty_subset _
        · have hR : R.Nonempty := by
            by_contra hne
            rw [Finset.not_nonempty_iff_eq_empty] at hne
            subst hne
            exact hI (by simp)
          have hlt := hn ▸ Finset.card_erase_lt_of_mem (rule.pick_mem R hR)
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact rule.pick_mem R hR
          · exact Finset.mem_of_mem_erase (ih _ hlt _ rfl hx')
    intro hmem
    exact (Finset.notMem_erase _ _) (hsub _ hmem)
  rw [Finset.card_insert_of_notMem hhubNotMem]
  have htailCovers : ∀ i : Fin k, VCStarMatchVert.left i ∈ Ctail ∨ VCStarMatchVert.right i ∈ Ctail := by
    intro i
    exact greedyMaxDegVCAux_covers (vcStarMatchTrap k) rule (Finset.univ.erase .hub)
      (.left i) (Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩)
      (.right i) (Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩)
      (by simp [vcStarMatchTrap, vcStarMatchAdj])
  let f : Fin k → VCStarMatchVert k := fun i =>
    if VCStarMatchVert.left i ∈ Ctail then .left i else .right i
  have hf_mem : ∀ i, f i ∈ Ctail := by
    intro i
    dsimp [f]
    split_ifs with h
    · exact h
    · rcases htailCovers i with hl | hr
      · exact absurd hl h
      · exact hr
  have hf_inj : Function.Injective f := by
    intro i j hij
    dsimp [f] at hij
    split_ifs at hij <;> simp_all
  have hk_le : k ≤ Ctail.card := by
    calc k = (Finset.univ.image f).card := by
          rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
      _ ≤ Ctail.card := Finset.card_le_card (by
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
          exact hf_mem i)
  omega

/-- Concrete 7-vertex greedy Vertex Cover failure (`[PROVED → BARRIER]`): on `vcTrap7`, every
max-degree greedy run picks at least `4` vertices while the optimal vertex cover has size `3`. -/
theorem greedyMaxDegVC_vcTrap7_fails (rule : MaxDegRule vcTrap7) :
    Fintype.card (VCStarMatchVert 3) = 7 ∧
      4 ≤ (greedyMaxDegVC vcTrap7 rule).card ∧
      ∃ Copt : Finset (VCStarMatchVert 3), IsVertexCover vcTrap7 Copt ∧ Copt.card = 3 := by
  have ⟨h1, h2⟩ := greedyMaxDegVC_vcStarMatch_fails (k := 3) le_rfl rule
  exact ⟨card_vcStarMatchVert 3, h1, h2⟩

/-! ### Section 6.2: Chvátal–Johnson Harmonic-Ratio Unbounded Vertex-Cover Gap -/

/-- Vertex type of the Chvátal–Johnson harmonic-ratio bipartite graph `chvatalVCGraph m`:
- Left side: `m!` vertices `Sum.inl x` (forming a vertex cover of size `m!`).
- Right side: for each level `d : Fin (m - 1)` representing degree `D = d.val + 2 ∈ {2, ..., m}`,
  there are `m! / D` vertices `Sum.inr ⟨d, b⟩`, each adjacent to a disjoint block of `D` left
  vertices. -/
abbrev ChvatalVert (m : ℕ) :=
  Fin m.factorial ⊕ Σ d : Fin (m - 1), Fin (m.factorial / (d.val + 2))

/-- Adjacency of `chvatalVCGraph m`: `Sum.inl x` is adjacent to `Sum.inr ⟨d, b⟩` iff `x` falls in
block `b` of size `d.val + 2`. -/
def chvatalVCAdj (m : ℕ) : ChvatalVert m → ChvatalVert m → Prop
  | Sum.inl x, Sum.inr ⟨d, b⟩ => x.val / (d.val + 2) = b.val
  | Sum.inr ⟨d, b⟩, Sum.inl x => x.val / (d.val + 2) = b.val
  | _, _ => False

instance instDecidableRelChvatalVCAdj (m : ℕ) : DecidableRel (chvatalVCAdj m) := by
  intro u v
  cases u <;> cases v <;> simp only [chvatalVCAdj] <;> infer_instance

/-- The Chvátal–Johnson harmonic-ratio bipartite graph `chvatalVCGraph m`. -/
def chvatalVCGraph (m : ℕ) : SimpleGraph (ChvatalVert m) where
  Adj := chvatalVCAdj m
  symm := ⟨fun u v h => by cases u <;> cases v <;> simp_all [chvatalVCAdj]⟩
  loopless := ⟨fun u => by cases u <;> simp [chvatalVCAdj]⟩

instance instDecidableRelChvatalVCGraph (m : ℕ) : DecidableRel (chvatalVCGraph m).Adj :=
  instDecidableRelChvatalVCAdj m

theorem chvatal_dvd_factorial {m : ℕ} (d : Fin (m - 1)) :
    (d.val + 2) ∣ m.factorial :=
  Nat.dvd_factorial (by omega) (by omega)

theorem chvatal_left_isVertexCover (m : ℕ) :
    IsVertexCover (chvatalVCGraph m) (Finset.univ.image Sum.inl) := by
  intro u v hadj
  cases u <;> cases v <;> simp [chvatalVCGraph, chvatalVCAdj] at hadj ⊢

theorem chvatal_deg_right {m : ℕ} {R : Finset (ChvatalVert m)}
    (hLall : ∀ x : Fin m.factorial, Sum.inl x ∈ R)
    (d : Fin (m - 1)) (b : Fin (m.factorial / (d.val + 2))) :
    degIn (chvatalVCGraph m) R (Sum.inr ⟨d, b⟩) = d.val + 2 := by
  unfold degIn
  have hdvd : (d.val + 2) ∣ m.factorial := chvatal_dvd_factorial d
  have hmul : (d.val + 2) * (m.factorial / (d.val + 2)) = m.factorial :=
    Nat.mul_div_cancel' hdvd
  let f : Fin (d.val + 2) → ChvatalVert m := fun r =>
    Sum.inl ⟨b.val * (d.val + 2) + r.val, by
      have hb := b.isLt
      have hr := r.isLt
      have h1 : (b.val + 1) * (d.val + 2) ≤ (m.factorial / (d.val + 2)) * (d.val + 2) :=
        Nat.mul_le_mul_right _ hb
      rw [Nat.mul_comm (m.factorial / (d.val + 2))] at h1
      rw [hmul] at h1
      nlinarith⟩
  have hf_inj : Function.Injective f := by
    intro r1 r2 h
    have hval := Fin.ext_iff.mp (Sum.inl_injective h)
    dsimp [f] at hval
    exact Fin.ext (by omega)
  have heq : R.filter ((chvatalVCGraph m).Adj (Sum.inr ⟨d, b⟩)) = Finset.univ.image f := by
    ext u
    constructor
    · intro hu
      rcases Finset.mem_filter.mp hu with ⟨_, hadj⟩
      cases u with
      | inr _ => simp [chvatalVCGraph, chvatalVCAdj] at hadj
      | inl x =>
        simp only [chvatalVCGraph, chvatalVCAdj] at hadj
        refine Finset.mem_image.mpr ⟨⟨x.val % (d.val + 2), Nat.mod_lt _ (by omega)⟩,
          Finset.mem_univ _, ?_⟩
        apply congrArg Sum.inl
        apply Fin.ext
        dsimp [f]
        have hdiv := Nat.div_add_mod x.val (d.val + 2)
        rw [hadj, Nat.mul_comm] at hdiv
        exact hdiv
    · intro hu
      rcases Finset.mem_image.mp hu with ⟨r, _, rfl⟩
      refine Finset.mem_filter.mpr ⟨hLall _, ?_⟩
      simp only [chvatalVCGraph, chvatalVCAdj, f]
      rw [Nat.mul_comm b.val, Nat.mul_add_div (by omega : 0 < d.val + 2), Nat.div_eq_of_lt r.isLt, Nat.add_zero]
  rw [heq, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]

theorem chvatal_deg_left_le {m : ℕ} {R : Finset (ChvatalVert m)} {s : ℕ}
    (hBound : ∀ (d : Fin (m - 1)) (b : Fin (m.factorial / (d.val + 2))),
      Sum.inr ⟨d, b⟩ ∈ R → d.val + 2 ≤ s)
    (x : Fin m.factorial) :
    degIn (chvatalVCGraph m) R (Sum.inl x) ≤ s - 1 := by
  unfold degIn
  have hsub : R.filter ((chvatalVCGraph m).Adj (Sum.inl x)) ⊆
      (Finset.univ.filter (fun d : Fin (m - 1) => d.val + 2 ≤ s)).image (fun d =>
        Sum.inr ⟨d, ⟨x.val / (d.val + 2), by
          have hdvd := chvatal_dvd_factorial d
          have hmul : (d.val + 2) * (m.factorial / (d.val + 2)) = m.factorial :=
            Nat.mul_div_cancel' hdvd
          exact (Nat.div_lt_iff_lt_mul (by omega : 0 < d.val + 2)).mpr (by
            rw [Nat.mul_comm, hmul]; exact x.isLt)⟩⟩) := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huR, hadj⟩
    cases u with
    | inl _ => simp [chvatalVCGraph, chvatalVCAdj] at hadj
    | inr p =>
      rcases p with ⟨d, b⟩
      simp only [chvatalVCGraph, chvatalVCAdj] at hadj
      refine Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBound d b huR⟩, ?_⟩
      exact congrArg Sum.inr (congrArg (Sigma.mk d) (Fin.ext hadj))
  have hcard1 : (R.filter ((chvatalVCGraph m).Adj (Sum.inl x))).card ≤
      (Finset.univ.filter (fun d : Fin (m - 1) => d.val + 2 ≤ s)).card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  have hcard2 : (Finset.univ.filter (fun d : Fin (m - 1) => d.val + 2 ≤ s)).card ≤ s - 1 := by
    have hinj : (Finset.univ.filter (fun d : Fin (m - 1) => d.val + 2 ≤ s)).card =
        ((Finset.univ.filter (fun d : Fin (m - 1) => d.val + 2 ≤ s)).image Fin.val).card :=
      (Finset.card_image_of_injective _ Fin.val_injective).symm
    rw [hinj]
    have hsubRange : (Finset.univ.filter (fun d : Fin (m - 1) => d.val + 2 ≤ s)).image Fin.val ⊆
        Finset.range (s - 1) := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨d, hd, rfl⟩
      have hds := (Finset.mem_filter.mp hd).2
      rw [Finset.mem_range]
      omega
    exact (Finset.card_le_card hsubRange).trans (by simp)
  exact hcard1.trans hcard2

def isChvatalRight {m : ℕ} : ChvatalVert m → Bool
  | Sum.inr _ => true
  | Sum.inl _ => false

/-- Every max-degree greedy VC run on `chvatalVCGraph m` selects *every* right vertex and *no*
left vertex, returning the exact right side of the bipartition. -/
theorem greedyMaxDegVCAux_chvatal_eq_right {m : ℕ} (rule : MaxDegRule (chvatalVCGraph m))
    (R : Finset (ChvatalVert m))
    (hLall : ∀ x : Fin m.factorial, Sum.inl x ∈ R) :
    greedyMaxDegVCAux (chvatalVCGraph m) rule R =
      R.filter (fun u => isChvatalRight u = true) := by
  induction hn : R.card using Nat.strong_induction_on generalizing R with
  | h n ih =>
    set Rright := R.filter (fun u => isChvatalRight u = true)
    by_cases hRright : Rright.Nonempty
    · have hnotInd : ¬ (chvatalVCGraph m).IsIndepSet (R : Set (ChvatalVert m)) := by
        intro hI
        rcases hRright with ⟨u, hu⟩
        rcases Finset.mem_filter.mp hu with ⟨huR, huIsR⟩
        cases u with
        | inl _ => simp [isChvatalRight] at huIsR
        | inr p =>
          rcases p with ⟨d, b⟩
          have hdvd := chvatal_dvd_factorial d
          have hmul : (d.val + 2) * (m.factorial / (d.val + 2)) = m.factorial :=
            Nat.mul_div_cancel' hdvd
          let x : Fin m.factorial := ⟨b.val * (d.val + 2), by
            have h1 : (b.val + 1) * (d.val + 2) ≤ (m.factorial / (d.val + 2)) * (d.val + 2) :=
              Nat.mul_le_mul_right _ b.isLt
            rw [Nat.mul_comm (m.factorial / (d.val + 2))] at h1
            rw [hmul] at h1
            nlinarith⟩
          have hadj : (chvatalVCGraph m).Adj (Sum.inl x) (Sum.inr ⟨d, b⟩) := by
            simp only [chvatalVCGraph, chvatalVCAdj, x]
            exact Nat.mul_div_cancel _ (by omega)
          exact hI (hLall x) huR (by simp) hadj
      rw [greedyMaxDegVCAux, dif_neg hnotInd]
      dsimp only
      have hRne : R.Nonempty := ⟨Sum.inl ⟨0, Nat.factorial_pos m⟩, hLall _⟩
      set w := rule.pick R hRne with hw_def
      have hwMem : w ∈ R := rule.pick_mem R hRne
      have hlt : (R.erase w).card < n := hn ▸ Finset.card_erase_lt_of_mem hwMem
      -- Let `s` be the maximum degree `d.val + 2` among all right vertices currently in `R`.
      let degR : ChvatalVert m → ℕ := fun u =>
        match u with | Sum.inr ⟨d, _⟩ => d.val + 2 | Sum.inl _ => 0
      rcases Finset.exists_max_image Rright degR hRright with ⟨uMax, huMax, huMaxSpec⟩
      rcases Finset.mem_filter.mp huMax with ⟨huMaxR, huMaxIsR⟩
      cases huMaxEq : uMax with
      | inl _ =>
        rw [huMaxEq] at huMaxIsR
        simp [isChvatalRight] at huMaxIsR
      | inr pMax =>
        rcases pMax with ⟨dMax, bMax⟩
        have hBound : ∀ (d : Fin (m - 1)) (b : Fin (m.factorial / (d.val + 2))),
            Sum.inr ⟨d, b⟩ ∈ R → d.val + 2 ≤ dMax.val + 2 := by
          intro d b hdb
          have hmem : Sum.inr ⟨d, b⟩ ∈ Rright := Finset.mem_filter.mpr ⟨hdb, rfl⟩
          have hle := huMaxSpec _ hmem
          rw [huMaxEq] at hle
          exact hle
        have hwIsRight : ∃ p, w = Sum.inr p := by
          cases hw : w with
          | inr p => exact ⟨p, rfl⟩
          | inl x =>
            have hmax := rule.pick_max R hRne (Sum.inr ⟨dMax, bMax⟩) (huMaxEq ▸ huMaxR)
            rw [← hw_def, hw, chvatal_deg_right hLall] at hmax
            have hle := chvatal_deg_left_le hBound x
            omega
        rcases hwIsRight with ⟨p, hwp⟩
        have hLall' : ∀ x : Fin m.factorial, Sum.inl x ∈ R.erase w :=
          fun x => Finset.mem_erase.mpr ⟨by rw [hwp]; simp, hLall x⟩
        rw [ih _ hlt (R.erase w) hLall' rfl]
        ext v
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_erase, Rright]
        constructor
        · rintro (rfl | ⟨⟨_, hvR⟩, hvIsR⟩)
          · exact ⟨hwMem, by rw [hwp]; rfl⟩
          · exact ⟨hvR, hvIsR⟩
        · rintro ⟨hvR, hvIsR⟩
          by_cases hvw : v = w
          · exact Or.inl hvw
          · exact Or.inr ⟨⟨hvw, hvR⟩, hvIsR⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hRright
      have hInd : (chvatalVCGraph m).IsIndepSet (R : Set (ChvatalVert m)) := by
        intro u hu v hv _ hadj
        cases u with
        | inl _ =>
          cases v with
          | inl _ => simp [chvatalVCGraph, chvatalVCAdj] at hadj
          | inr p =>
            have hmem : Sum.inr p ∈ Rright := Finset.mem_filter.mpr ⟨hv, rfl⟩
            rw [hRright] at hmem
            exact Finset.notMem_empty _ hmem
        | inr p =>
          have hmem : Sum.inr p ∈ Rright := Finset.mem_filter.mpr ⟨hu, rfl⟩
          rw [hRright] at hmem
          exact Finset.notMem_empty _ hmem
      rw [greedyMaxDegVCAux, dif_pos hInd]
      exact hRright.symm

/-- **Exact cardinality of Greedy Max-Degree VC on `chvatalVCGraph m`** (`[PROVED → BARRIER]`):
for every `m ≥ 2` and every tie-breaking rule `rule`, `greedyMaxDegVC` outputs exactly
`∑_{d=2}^{m} (m! / d)` vertices, while the left side is a vertex cover of size `m!`. -/
theorem greedyMaxDegVC_chvatal_card (m : ℕ) (rule : MaxDegRule (chvatalVCGraph m)) :
    (greedyMaxDegVC (chvatalVCGraph m) rule).card =
      ∑ d : Fin (m - 1), m.factorial / (d.val + 2) ∧
    ∃ Copt : Finset (ChvatalVert m),
      IsVertexCover (chvatalVCGraph m) Copt ∧ Copt.card = m.factorial := by
  refine ⟨?_, Finset.univ.image Sum.inl, chvatal_left_isVertexCover m, by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin]⟩
  unfold greedyMaxDegVC
  rw [greedyMaxDegVCAux_chvatal_eq_right rule Finset.univ (fun _ => Finset.mem_univ _)]
  have heq : Finset.univ.filter (fun u : ChvatalVert m => isChvatalRight u = true) =
      Finset.univ.image Sum.inr := by
    ext u
    rw [Finset.mem_filter]
    cases u <;> simp [isChvatalRight]
  rw [heq, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_sigma]
  simp only [Fintype.card_fin]

/-- Cauchy condensation lower bound for integer harmonic sums: if `N` is divisible by all
`d ∈ {1, ..., 2^r}`, then `r * N ≤ 2 * ∑_{d=2}^{2^r} (N / d)`. -/
theorem harmonic_sum_pow_two_ge (r N : ℕ) (hdvd : ∀ d, 1 ≤ d → d ≤ 2 ^ r → d ∣ N) :
    r * N ≤ 2 * ∑ d ∈ Finset.Icc 2 (2 ^ r), N / d := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hpow : 2 ^ r ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ r)
    have hsplit : Finset.Icc 2 (2 ^ (r + 1)) =
        Finset.Icc 2 (2 ^ r) ∪ Finset.Icc (2 ^ r + 1) (2 ^ (r + 1)) := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_union]
      have hpos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
      omega
    have hdisj : Disjoint (Finset.Icc 2 (2 ^ r)) (Finset.Icc (2 ^ r + 1) (2 ^ (r + 1))) := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      simp only [Finset.mem_Icc] at hd1 hd2
      omega
    rw [hsplit, Finset.sum_union hdisj, Nat.mul_add]
    have hih : r * N ≤ 2 * ∑ d ∈ Finset.Icc 2 (2 ^ r), N / d :=
      ih (fun d h1 h2 => hdvd d h1 (h2.trans hpow))
    have hblock : N ≤ 2 * ∑ d ∈ Finset.Icc (2 ^ r + 1) (2 ^ (r + 1)), N / d := by
      have hterm : ∀ d ∈ Finset.Icc (2 ^ r + 1) (2 ^ (r + 1)), N / (2 ^ (r + 1)) ≤ N / d := by
        intro d hd
        simp only [Finset.mem_Icc] at hd
        exact Nat.div_le_div_left hd.2 (by omega)
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul] at hsum
      have hcard : 2 ^ (r + 1) + 1 - (2 ^ r + 1) = 2 ^ r := by
        rw [Nat.pow_succ]
        omega
      rw [hcard] at hsum
      have hdvdPow : 2 ^ (r + 1) ∣ N := hdvd (2 ^ (r + 1)) (Nat.one_le_pow _ 2 (by omega)) le_rfl
      calc N = 2 ^ (r + 1) * (N / 2 ^ (r + 1)) := (Nat.mul_div_cancel' hdvdPow).symm
        _ = 2 * (2 ^ r * (N / 2 ^ (r + 1))) := by rw [Nat.pow_succ]; ring
        _ ≤ 2 * ∑ d ∈ Finset.Icc (2 ^ r + 1) (2 ^ (r + 1)), N / d := Nat.mul_le_mul_left 2 hsum
    calc (r + 1) * N = r * N + N := by ring
      _ ≤ 2 * ∑ d ∈ Finset.Icc 2 (2 ^ r), N / d +
          2 * ∑ d ∈ Finset.Icc (2 ^ r + 1) (2 ^ (r + 1)), N / d := Nat.add_le_add hih hblock

theorem chvatal_sum_eq_Icc (m : ℕ) (hm : 1 ≤ m) :
    (∑ d : Fin (m - 1), m.factorial / (d.val + 2)) =
      ∑ d ∈ Finset.Icc 2 m, m.factorial / d := by
  refine Finset.sum_bij (fun d _ => d.val + 2) ?_ ?_ ?_ ?_
  · intro d _
    simp only [Finset.mem_Icc]
    omega
  · intro d1 _ d2 _ h
    exact Fin.ext (by omega)
  · intro d hd
    simp only [Finset.mem_Icc] at hd
    exact ⟨⟨d - 2, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  · intro d _
    rfl

/-- **Unbounded Harmonic Approximation Failure of Greedy Max-Degree Vertex Cover**
(`[PROVED → BARRIER]`): for every target multiplicative factor `C : ℕ`, choosing `m = 2 ^ (2 * C)`
yields a bipartite graph `chvatalVCGraph m` with a vertex cover `Copt` of size `m! > 0` such that
*every* max-degree greedy vertex cover run outputs at least `C * Copt.card` vertices. -/
theorem greedyMaxDegVC_harmonic_unbounded_gap (C : ℕ) :
    let m := 2 ^ (2 * C)
    ∃ Copt : Finset (ChvatalVert m),
      IsVertexCover (chvatalVCGraph m) Copt ∧
      0 < Copt.card ∧
      ∀ rule : MaxDegRule (chvatalVCGraph m),
        C * Copt.card ≤ (greedyMaxDegVC (chvatalVCGraph m) rule).card := by
  intro m
  refine ⟨Finset.univ.image Sum.inl, chvatal_left_isVertexCover m, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin]
    exact Nat.factorial_pos m
  · intro rule
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin]
    rw [(greedyMaxDegVC_chvatal_card m rule).1]
    have hm1 : 1 ≤ m := Nat.one_le_pow _ 2 (by omega)
    rw [chvatal_sum_eq_Icc m hm1]
    have hhar := harmonic_sum_pow_two_ge (2 * C) m.factorial
      (fun d h1 h2 => Nat.dvd_factorial h1 h2)
    have h2C : 2 * (C * m.factorial) ≤ 2 * ∑ d ∈ Finset.Icc 2 m, m.factorial / d := by
      calc 2 * (C * m.factorial) = (2 * C) * m.factorial := by ring
        _ ≤ 2 * ∑ d ∈ Finset.Icc 2 m, m.factorial / d := hhar
    omega

/-! ## Section 7: Part 3 — The Petersen Graph & Hamiltonian Cycle Necessary-Condition Barrier -/

/-- A graph `G` on a finite vertex set `V` is **Hamiltonian** if `|V| ≥ 3` and there exists a
cyclic ordering `e : Fin |V| ≃ V` whose consecutive vertices (wrapping around modulo `|V|`) are
adjacent in `G`. -/
def IsHamiltonian {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ (hn : 3 ≤ Fintype.card V) (e : Fin (Fintype.card V) ≃ V),
    ∀ i : Fin (Fintype.card V),
      G.Adj (e i) (e ⟨(i.val + 1) % Fintype.card V, Nat.mod_lt _ (by omega)⟩)

/-- Every Hamiltonian graph is connected. -/
theorem isHamiltonian_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hH : IsHamiltonian G) : G.Connected := by
  rcases hH with ⟨hn, e, hadj⟩
  have : Nonempty V := ⟨e ⟨0, by omega⟩⟩
  refine SimpleGraph.Connected.mk ?_
  have hstep : ∀ k : ℕ, (hk : k < Fintype.card V) →
      G.Reachable (e ⟨0, by omega⟩) (e ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      have hk' : k < Fintype.card V := by omega
      have h1 := ih hk'
      have h2 := hadj ⟨k, hk'⟩
      have hmod : (k + 1) % Fintype.card V = k + 1 := Nat.mod_eq_of_lt hk
      have h2' : G.Adj (e ⟨k, hk'⟩) (e ⟨k + 1, hk⟩) := by
        simpa [Fin.ext_iff, hmod] using h2
      exact h1.trans h2'.reachable
  intro u v
  have hu := hstep (e.symm u).val (e.symm u).isLt
  have hv := hstep (e.symm v).val (e.symm v).isLt
  simp only [Fin.eta, Equiv.apply_symm_apply] at hu hv
  exact hu.symm.trans hv

/-- Boolean adjacency function of the Petersen graph on `Fin 10`:
- Outer 5-cycle: `0 - 1 - 2 - 3 - 4 - 0`;
- Inner 5-star: `5 - 7 - 9 - 6 - 8 - 5`;
- Spokes: `i - (i + 5)` for `i ∈ {0, 1, 2, 3, 4}`. -/
def petersenAdjBool (u v : Fin 10) : Bool :=
  if u.val < 5 && v.val < 5 then
    ((u.val + 1) % 5 == v.val) || ((v.val + 1) % 5 == u.val)
  else if 5 ≤ u.val && 5 ≤ v.val then
    (((u.val - 5) + 2) % 5 == (v.val - 5)) || (((v.val - 5) + 2) % 5 == (u.val - 5))
  else
    (u.val + 5 == v.val) || (v.val + 5 == u.val)

/-- The **Petersen graph** `petersenGraph : SimpleGraph (Fin 10)`. -/
def petersenGraph : SimpleGraph (Fin 10) where
  Adj u v := petersenAdjBool u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instDecidableRelPetersenGraph : DecidableRel petersenGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (petersenAdjBool u v = true))

/-- **3-Regularity of the Petersen graph** (`[PROVED]`): every vertex has degree `3`. -/
theorem petersen_three_regular : ∀ v : Fin 10, petersenGraph.degree v = 3 := by
  decide

/-- **Triangle-freeness of the Petersen graph** (`[PROVED]`): no 3-cycles. -/
theorem petersen_no_triangle :
    ∀ u v w : Fin 10,
      ¬ (petersenGraph.Adj u v ∧ petersenGraph.Adj v w ∧ petersenGraph.Adj w u) := by
  decide

/-- **4-cycle-freeness of the Petersen graph** (`[PROVED]`): girth is at least `5`. -/
theorem petersen_no_four_cycle :
    ∀ a b c d : Fin 10, a ≠ c → b ≠ d →
      ¬ (petersenGraph.Adj a b ∧ petersenGraph.Adj b c ∧
         petersenGraph.Adj c d ∧ petersenGraph.Adj d a) := by
  decide

/-- **2-Factor of the Petersen graph** (`[PROVED]`): `petersenGraph` decomposes into two
vertex-disjoint 5-cycles (outer `C_5` and inner `C_5`), so any heuristic testing only for a
spanning 2-factor passes on `petersenGraph`. -/
theorem petersen_has_2factor :
    ∃ (c₁ c₂ : Fin 5 → Fin 10),
      Function.Injective c₁ ∧ Function.Injective c₂ ∧
      (∀ i j, c₁ i ≠ c₂ j) ∧
      (∀ v : Fin 10, (∃ i, c₁ i = v) ∨ (∃ j, c₂ j = v)) ∧
      (∀ i : Fin 5, petersenGraph.Adj (c₁ i) (c₁ ⟨(i.val + 1) % 5, Nat.mod_lt _ (by omega)⟩)) ∧
      (∀ i : Fin 5, petersenGraph.Adj (c₂ i) (c₂ ⟨(i.val + 1) % 5, Nat.mod_lt _ (by omega)⟩)) := by
  refine ⟨fun i => ⟨i.val, by omega⟩, fun i => ⟨5 + (2 * i.val) % 5, by omega⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

/-! ### Section 7.1: Hypohamiltonicity and 2-Connectivity of the Petersen Graph -/

/-- Order-5 rotational automorphism of `petersenGraph`: shifts both outer and inner rings by `+1`
modulo `5`. -/
def petersenRotFun (v : Fin 10) : Fin 10 :=
  if v.val < 5 then ⟨(v.val + 1) % 5, by omega⟩
  else ⟨5 + ((v.val - 5) + 1) % 5, by omega⟩

def petersenRotInvFun (v : Fin 10) : Fin 10 :=
  if v.val < 5 then ⟨(v.val + 4) % 5, by omega⟩
  else ⟨5 + ((v.val - 5) + 4) % 5, by omega⟩

def petersenRot : Fin 10 ≃ Fin 10 where
  toFun := petersenRotFun
  invFun := petersenRotInvFun
  left_inv := by decide
  right_inv := by decide

theorem petersenRot_adj : ∀ u v : Fin 10,
    petersenGraph.Adj (petersenRot u) (petersenRot v) ↔ petersenGraph.Adj u v := by
  decide

theorem petersenRot_pow_adj (k : ℕ) (u v : Fin 10) :
    petersenGraph.Adj ((petersenRot ^ k) u) ((petersenRot ^ k) v) ↔ petersenGraph.Adj u v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, petersenRot_adj, ih]

/-- Explicit Hamiltonian 9-cycle of `petersenGraph - 0`: `1 - 2 - 7 - 5 - 8 - 3 - 4 - 9 - 6 - 1`. -/
def petersenCycleAvoid0 : Fin 9 → Fin 10
  | 0 => 1
  | 1 => 2
  | 2 => 7
  | 3 => 5
  | 4 => 8
  | 5 => 3
  | 6 => 4
  | 7 => 9
  | 8 => 6

/-- Explicit Hamiltonian 9-cycle of `petersenGraph - 5`: `0 - 1 - 6 - 8 - 3 - 2 - 7 - 9 - 4 - 0`. -/
def petersenCycleAvoid5 : Fin 9 → Fin 10
  | 0 => 0
  | 1 => 1
  | 2 => 6
  | 3 => 8
  | 4 => 3
  | 5 => 2
  | 6 => 7
  | 7 => 9
  | 8 => 4

theorem petersenCycleAvoid0_spec :
    Function.Injective petersenCycleAvoid0 ∧
    (∀ i : Fin 9, petersenCycleAvoid0 i ≠ 0) ∧
    (∀ i : Fin 9, petersenGraph.Adj (petersenCycleAvoid0 i)
      (petersenCycleAvoid0 ⟨(i.val + 1) % 9, Nat.mod_lt _ (by omega)⟩)) := by
  decide

theorem petersenCycleAvoid5_spec :
    Function.Injective petersenCycleAvoid5 ∧
    (∀ i : Fin 9, petersenCycleAvoid5 i ≠ 5) ∧
    (∀ i : Fin 9, petersenGraph.Adj (petersenCycleAvoid5 i)
      (petersenCycleAvoid5 ⟨(i.val + 1) % 9, Nat.mod_lt _ (by omega)⟩)) := by
  decide

/-- Helper: build `IsHamiltonian` on `petersenGraph.induce {u | u ≠ v}` from an injective 9-cycle
avoiding `v`. -/
theorem petersen_induce_hamiltonian_of_cycle {v : Fin 10} (f : Fin 9 → Fin 10)
    (hinj : Function.Injective f) (havoid : ∀ i, f i ≠ v)
    (hadj : ∀ i : Fin 9, petersenGraph.Adj (f i)
      (f ⟨(i.val + 1) % 9, Nat.mod_lt _ (by omega)⟩)) :
    IsHamiltonian (petersenGraph.induce {u : Fin 10 | u ≠ v}) := by
  have hcard : Fintype.card {u : Fin 10 | u ≠ v} = 9 := by
    rw [Fintype.card_of_subtype (Finset.univ.erase v) (fun x => by simp)]
    simp
  let g : Fin 9 → {u : Fin 10 | u ≠ v} := fun i => ⟨f i, havoid i⟩
  have hginj : Function.Injective g := fun i j hij =>
    hinj (congrArg Subtype.val hij)
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, by simp [hcard]⟩
  let e9 : Fin 9 ≃ {u : Fin 10 | u ≠ v} := Equiv.ofBijective g hg_bij
  let e : Fin (Fintype.card {u : Fin 10 | u ≠ v}) ≃ {u : Fin 10 | u ≠ v} :=
    (finCongr hcard).trans e9
  refine ⟨by omega, e, ?_⟩
  intro i
  have hstep := hadj (finCongr hcard i)
  have hidx : finCongr hcard ⟨(i.val + 1) % Fintype.card {u : Fin 10 | u ≠ v},
      Nat.mod_lt _ (by omega)⟩ =
      ⟨((finCongr hcard i).val + 1) % 9, Nat.mod_lt _ (by omega)⟩ := by
    apply Fin.ext
    simp [hcard]
  change petersenGraph.Adj (e i).val
    (e ⟨(i.val + 1) % Fintype.card {u : Fin 10 | u ≠ v}, Nat.mod_lt _ (by omega)⟩).val
  simp only [e, Equiv.trans_apply, e9, Equiv.ofBijective_apply, g, hidx]
  exact hstep

theorem petersenRot_pow_zero :
    ∀ k : Fin 5, (petersenRot ^ k.val) 0 = ⟨k.val, by omega⟩ := by
  decide

theorem petersenRot_pow_five :
    ∀ k : Fin 5, (petersenRot ^ k.val) 5 = ⟨5 + k.val, by omega⟩ := by
  decide

/-- **Hypohamiltonicity of the Petersen graph** (`[PROVED]`): deleting *any* single vertex `v`
from `petersenGraph` leaves a Hamiltonian 9-vertex graph! -/
theorem petersen_hypohamiltonian (v : Fin 10) :
    IsHamiltonian (petersenGraph.induce {u : Fin 10 | u ≠ v}) := by
  by_cases hv : v.val < 5
  · let k := v.val
    have hrot0 : (petersenRot ^ k) 0 = v :=
      (petersenRot_pow_zero ⟨v.val, hv⟩).trans (Fin.ext rfl)
    refine petersen_induce_hamiltonian_of_cycle
      (fun i => (petersenRot ^ k) (petersenCycleAvoid0 i)) ?_ ?_ ?_
    · exact (petersenRot ^ k).injective.comp petersenCycleAvoid0_spec.1
    · intro i heq
      rw [← hrot0] at heq
      exact petersenCycleAvoid0_spec.2.1 i ((petersenRot ^ k).injective heq)
    · intro i
      rw [petersenRot_pow_adj]
      exact petersenCycleAvoid0_spec.2.2 i
  · let k := v.val - 5
    have hrot5 : (petersenRot ^ k) 5 = v :=
      (petersenRot_pow_five ⟨v.val - 5, by omega⟩).trans (Fin.ext (by dsimp; omega))
    refine petersen_induce_hamiltonian_of_cycle
      (fun i => (petersenRot ^ k) (petersenCycleAvoid5 i)) ?_ ?_ ?_
    · exact (petersenRot ^ k).injective.comp petersenCycleAvoid5_spec.1
    · intro i heq
      rw [← hrot5] at heq
      exact petersenCycleAvoid5_spec.2.1 i ((petersenRot ^ k).injective heq)
    · intro i
      rw [petersenRot_pow_adj]
      exact petersenCycleAvoid5_spec.2.2 i

/-- **2-Connectivity / 1-Toughness on single-vertex deletions** (`[PROVED]`): deleting any single
vertex from `petersenGraph` leaves a connected graph. -/
theorem petersen_vertex_deleted_connected (v : Fin 10) :
    (petersenGraph.induce {u : Fin 10 | u ≠ v}).Connected :=
  isHamiltonian_connected (petersen_hypohamiltonian v)

/-- **Connectivity of the Petersen graph** (`[PROVED]`). -/
theorem petersen_connected : petersenGraph.Connected := by
  have : Nonempty (Fin 10) := ⟨0⟩
  refine SimpleGraph.Connected.mk ?_
  have hdel := petersen_vertex_deleted_connected 9
  have hreach_lt9 : ∀ u : Fin 10, u ≠ 9 → petersenGraph.Reachable 0 u := by
    intro u hu
    have hr := hdel.preconnected ⟨0, by decide⟩ ⟨u, hu⟩
    rcases hr with ⟨w⟩
    exact ⟨w.map (SimpleGraph.Embedding.induce {x : Fin 10 | x ≠ 9}).toHom⟩
  have h09 : petersenGraph.Reachable 0 9 :=
    (hreach_lt9 4 (by decide)).trans (SimpleGraph.Adj.reachable (by decide : petersenGraph.Adj 4 9))
  have h0 : ∀ u : Fin 10, petersenGraph.Reachable 0 u := by
    intro u
    by_cases hu : u = 9
    · exact hu ▸ h09
    · exact hreach_lt9 u hu
  intro u v
  exact (h0 u).symm.trans (h0 v)

/-! ### Section 7.2: Non-Hamiltonicity of the Petersen Graph (Algebraic Matching-Complement Proof) -/

/-- A **perfect matching** of `G` represented as a fixed-point-free adjacent involution `m`. -/
def IsPerfectMatching {V : Type*} (G : SimpleGraph V) (m : V → V) : Prop :=
  (∀ v, m (m v) = v) ∧ (∀ v, G.Adj v (m v))

/-- A finite set admitting a fixed-point-free involution has even cardinality. -/
theorem even_card_of_involutive_no_fixed {α : Type*} [DecidableEq α] (T : Finset α) (m : α → α)
    (hmem : ∀ x ∈ T, m x ∈ T) (hinv : ∀ x ∈ T, m (m x) = x) (hne : ∀ x ∈ T, m x ≠ x) :
    Even T.card := by
  induction hn : T.card using Nat.strong_induction_on generalizing T with
  | h n ih =>
    by_cases hT : T.Nonempty
    · rcases hT with ⟨x, hx⟩
      have hmx : m x ∈ T := hmem x hx
      have hxne : m x ≠ x := hne x hx
      set T' := (T.erase x).erase (m x)
      have hmx_in : m x ∈ T.erase x := Finset.mem_erase.mpr ⟨hxne, hmx⟩
      have hcard' : T'.card + 2 = T.card := by
        have h1 : T'.card = (T.erase x).card - 1 := Finset.card_erase_of_mem hmx_in
        have h2 : (T.erase x).card = T.card - 1 := Finset.card_erase_of_mem hx
        have hpos : 2 ≤ T.card := by
          have : ({x, m x} : Finset α) ⊆ T := by
            intro y hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl <;> assumption
          have hpair : ({x, m x} : Finset α).card = 2 := Finset.card_pair hxne.symm
          exact hpair ▸ Finset.card_le_card this
        omega
      have hT'lt : T'.card < n := by omega
      have hmem' : ∀ y ∈ T', m y ∈ T' := by
        intro y hy
        rcases Finset.mem_erase.mp hy with ⟨hy_mx, hy1⟩
        rcases Finset.mem_erase.mp hy1 with ⟨hy_x, hyT⟩
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem y hyT⟩⟩
        · intro heq
          apply hy_x
          have := congrArg m heq
          rw [hinv y hyT, hinv x hx] at this
          exact this
        · intro heq
          apply hy_mx
          have := congrArg m heq
          rw [hinv y hyT] at this
          exact this
      have hinv' : ∀ y ∈ T', m (m y) = y :=
        fun y hy => hinv y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
      have hne' : ∀ y ∈ T', m y ≠ y :=
        fun y hy => hne y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
      rcases ih _ hT'lt T' hmem' hinv' hne' rfl with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      subst hT
      exact ⟨0, by simp [← hn]⟩

/-- No pair of indices `(a, b) : Fin 5 × Fin 5` is adjacent in *both* the outer 5-cycle and the
inner 5-star of `petersenGraph`. -/
theorem petersen_outer_inner_disjoint_adj :
    ∀ a b : Fin 5,
      ¬ (petersenGraph.Adj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ ∧
         petersenGraph.Adj ⟨a.val + 5, by omega⟩ ⟨b.val + 5, by omega⟩) := by
  decide

/-- Outer vertex neighbors in `petersenGraph`: either the spoke `a + 5` or another outer vertex. -/
theorem petersen_outer_adj_cases :
    ∀ (a : Fin 5) (v : Fin 10),
      petersenGraph.Adj ⟨a.val, by omega⟩ v →
      v = ⟨a.val + 5, by omega⟩ ∨ v.val < 5 := by
  decide

/-- Inner vertex neighbors in `petersenGraph`: either the spoke `a` or another inner vertex. -/
theorem petersen_inner_adj_cases :
    ∀ (a : Fin 5) (v : Fin 10),
      petersenGraph.Adj ⟨a.val + 5, by omega⟩ v →
      v = ⟨a.val, by omega⟩ ∨ 5 ≤ v.val := by
  decide

/-- For a unique spoke `u : Fin 5`, the closed 5-vertex set of `petersenGraph \ M` is
`{(u+2)%5, (u+3)%5, (u+2)%5 + 5, (u+3)%5 + 5, u + 5}`. -/
def petersenUniqueSpokeMatching (u : Fin 5) (v : Fin 10) : Fin 10 :=
  let u0 := u.val
  let u1 := (u0 + 1) % 5
  let u2 := (u0 + 2) % 5
  let u3 := (u0 + 3) % 5
  let u4 := (u0 + 4) % 5
  if v.val = u0 then ⟨u0 + 5, by omega⟩
  else if v.val = u0 + 5 then ⟨u0, by omega⟩
  else if v.val = u1 then ⟨u2, by omega⟩
  else if v.val = u2 then ⟨u1, by omega⟩
  else if v.val = u3 then ⟨u4, by omega⟩
  else if v.val = u4 then ⟨u3, by omega⟩
  else if v.val = u1 + 5 then ⟨u3 + 5, by omega⟩
  else if v.val = u3 + 5 then ⟨u1 + 5, by omega⟩
  else if v.val = u2 + 5 then ⟨u4 + 5, by omega⟩
  else ⟨u2 + 5, by omega⟩

def petersenUniqueSpokeClosedSet (u : Fin 5) : Finset (Fin 10) :=
  let u0 := u.val
  let u2 := (u0 + 2) % 5
  let u3 := (u0 + 3) % 5
  {⟨u2, by omega⟩, ⟨u3, by omega⟩, ⟨u2 + 5, by omega⟩, ⟨u3 + 5, by omega⟩, ⟨u0 + 5, by omega⟩}

theorem petersenUniqueSpokeClosedSet_spec :
    ∀ u : Fin 5,
      (petersenUniqueSpokeClosedSet u).Nonempty ∧
      petersenUniqueSpokeClosedSet u ≠ Finset.univ ∧
      ∀ a ∈ petersenUniqueSpokeClosedSet u, ∀ b : Fin 10,
        petersenGraph.Adj a b → b ≠ petersenUniqueSpokeMatching u a →
        b ∈ petersenUniqueSpokeClosedSet u := by
  decide

/-- Helper: if `m` is a perfect matching of `petersenGraph` whose unique spoke is `u : Fin 5`,
then `m` agrees identically with `petersenUniqueSpokeMatching u`. -/
theorem petersen_matching_eq_of_unique_spoke {m : Fin 10 → Fin 10}
    (hm : IsPerfectMatching petersenGraph m) (u : Fin 5)
    (hspoke : ∀ i : Fin 5, m ⟨i.val, by omega⟩ = ⟨i.val + 5, by omega⟩ ↔ i = u) :
    ∀ v : Fin 10, m v = petersenUniqueSpokeMatching u v := by
  have houter_adj : ∀ a : Fin 5, a ≠ u →
      m ⟨a.val, by omega⟩ = ⟨(a.val + 1) % 5, by omega⟩ ∨
      m ⟨a.val, by omega⟩ = ⟨(a.val + 4) % 5, by omega⟩ := by
    intro a ha
    have hadj := hm.2 ⟨a.val, by omega⟩
    have hnot : m ⟨a.val, by omega⟩ ≠ ⟨a.val + 5, by omega⟩ := fun h => ha ((hspoke a).mp h)
    have hcases : ∀ (a : Fin 5) (v : Fin 10),
        petersenGraph.Adj ⟨a.val, by omega⟩ v →
        v ≠ ⟨a.val + 5, by omega⟩ →
        v = ⟨(a.val + 1) % 5, by omega⟩ ∨ v = ⟨(a.val + 4) % 5, by omega⟩ := by decide
    exact hcases a (m ⟨a.val, by omega⟩) hadj hnot
  have hinner_adj : ∀ a : Fin 5, a ≠ u →
      m ⟨a.val + 5, by omega⟩ = ⟨((a.val + 2) % 5) + 5, by omega⟩ ∨
      m ⟨a.val + 5, by omega⟩ = ⟨((a.val + 3) % 5) + 5, by omega⟩ := by
    intro a ha
    have hadj := hm.2 ⟨a.val + 5, by omega⟩
    have hnot : m ⟨a.val + 5, by omega⟩ ≠ ⟨a.val, by omega⟩ := by
      intro h
      have := congrArg m h
      rw [hm.1] at this
      exact ha ((hspoke a).mp this.symm)
    have hcases : ∀ (a : Fin 5) (v : Fin 10),
        petersenGraph.Adj ⟨a.val + 5, by omega⟩ v →
        v ≠ ⟨a.val, by omega⟩ →
        v = ⟨((a.val + 2) % 5) + 5, by omega⟩ ∨ v = ⟨((a.val + 3) % 5) + 5, by omega⟩ := by decide
    exact hcases a (m ⟨a.val + 5, by omega⟩) hadj hnot
  have hu0 : m ⟨u.val, by omega⟩ = ⟨u.val + 5, by omega⟩ := (hspoke u).mpr rfl
  have hu0_5 : m ⟨u.val + 5, by omega⟩ = ⟨u.val, by omega⟩ := by
    rw [← hu0, hm.1]
  have hne_of_inv : ∀ x y : Fin 10, m x = y → ∀ z : Fin 10, z ≠ x → m z ≠ y := by
    intro x y hxy z hzx hzy
    apply hzx
    have := congrArg m (hzy.trans hxy.symm)
    rwa [hm.1, hm.1] at this
  -- Determine all remaining 8 values of `m` from `u0`, `u0 + 5`, and involutivity!
  let i1 : Fin 5 := ⟨(u.val + 1) % 5, Nat.mod_lt _ (by omega)⟩
  let i2 : Fin 5 := ⟨(u.val + 2) % 5, Nat.mod_lt _ (by omega)⟩
  let i3 : Fin 5 := ⟨(u.val + 3) % 5, Nat.mod_lt _ (by omega)⟩
  let i4 : Fin 5 := ⟨(u.val + 4) % 5, Nat.mod_lt _ (by omega)⟩
  have hi1_ne : i1 ≠ u := by intro h; have := Fin.ext_iff.mp h; dsimp [i1] at this; omega
  have hi2_ne : i2 ≠ u := by intro h; have := Fin.ext_iff.mp h; dsimp [i2] at this; omega
  have hi3_ne : i3 ≠ u := by intro h; have := Fin.ext_iff.mp h; dsimp [i3] at this; omega
  have hi4_ne : i4 ≠ u := by intro h; have := Fin.ext_iff.mp h; dsimp [i4] at this; omega
  have hm_i1 : m ⟨i1.val, by omega⟩ = ⟨i2.val, by omega⟩ := by
    rcases houter_adj i1 hi1_ne with h | h
    · exact h.trans (Fin.ext (by dsimp [i1, i2]; omega))
    · exfalso
      have heq : (⟨(i1.val + 4) % 5, by omega⟩ : Fin 10) = ⟨u.val, by omega⟩ :=
        Fin.ext (by dsimp [i1]; omega)
      rw [heq] at h
      exact hne_of_inv ⟨u.val + 5, by omega⟩ ⟨u.val, by omega⟩ hu0_5 ⟨i1.val, by omega⟩
        (by intro h'; have := Fin.ext_iff.mp h'; dsimp [i1] at this; omega) h
  have hm_i2 : m ⟨i2.val, by omega⟩ = ⟨i1.val, by omega⟩ := by rw [← hm_i1, hm.1]
  have hm_i4 : m ⟨i4.val, by omega⟩ = ⟨i3.val, by omega⟩ := by
    rcases houter_adj i4 hi4_ne with h | h
    · exfalso
      have heq : (⟨(i4.val + 1) % 5, by omega⟩ : Fin 10) = ⟨u.val, by omega⟩ :=
        Fin.ext (by dsimp [i4]; omega)
      rw [heq] at h
      exact hne_of_inv ⟨u.val + 5, by omega⟩ ⟨u.val, by omega⟩ hu0_5 ⟨i4.val, by omega⟩
        (by intro h'; have := Fin.ext_iff.mp h'; dsimp [i4] at this; omega) h
    · exact h.trans (Fin.ext (by dsimp [i3, i4]; omega))
  have hm_i3 : m ⟨i3.val, by omega⟩ = ⟨i4.val, by omega⟩ := by rw [← hm_i4, hm.1]
  have hm_i2_5 : m ⟨i2.val + 5, by omega⟩ = ⟨i4.val + 5, by omega⟩ := by
    rcases hinner_adj i2 hi2_ne with h | h
    · exact h.trans (Fin.ext (by dsimp [i2, i4]; omega))
    · exfalso
      have heq : (⟨((i2.val + 3) % 5) + 5, by omega⟩ : Fin 10) = ⟨u.val + 5, by omega⟩ :=
        Fin.ext (by dsimp [i2]; omega)
      rw [heq] at h
      exact hne_of_inv ⟨u.val, by omega⟩ ⟨u.val + 5, by omega⟩ hu0 ⟨i2.val + 5, by omega⟩
        (by intro h'; have := Fin.ext_iff.mp h'; dsimp [i2] at this; omega) h
  have hm_i4_5 : m ⟨i4.val + 5, by omega⟩ = ⟨i2.val + 5, by omega⟩ := by rw [← hm_i2_5, hm.1]
  have hm_i3_5 : m ⟨i3.val + 5, by omega⟩ = ⟨i1.val + 5, by omega⟩ := by
    rcases hinner_adj i3 hi3_ne with h | h
    · exfalso
      have heq : (⟨((i3.val + 2) % 5) + 5, by omega⟩ : Fin 10) = ⟨u.val + 5, by omega⟩ :=
        Fin.ext (by dsimp [i3]; omega)
      rw [heq] at h
      exact hne_of_inv ⟨u.val, by omega⟩ ⟨u.val + 5, by omega⟩ hu0 ⟨i3.val + 5, by omega⟩
        (by intro h'; have := Fin.ext_iff.mp h'; dsimp [i3] at this; omega) h
    · exact h.trans (Fin.ext (by dsimp [i1, i3]; omega))
  have hm_i1_5 : m ⟨i1.val + 5, by omega⟩ = ⟨i3.val + 5, by omega⟩ := by rw [← hm_i3_5, hm.1]
  intro v
  unfold petersenUniqueSpokeMatching
  dsimp only
  split_ifs with h0 h05 h1 h2 h3 h4 h15 h35 h25
  · exact (congrArg m (Fin.ext h0)).trans hu0
  · exact (congrArg m (Fin.ext h05)).trans hu0_5
  · exact (congrArg m (Fin.ext h1)).trans hm_i1
  · exact (congrArg m (Fin.ext h2)).trans hm_i2
  · exact (congrArg m (Fin.ext h3)).trans hm_i3
  · exact (congrArg m (Fin.ext h4)).trans hm_i4
  · exact (congrArg m (Fin.ext h15)).trans hm_i1_5
  · exact (congrArg m (Fin.ext h35)).trans hm_i3_5
  · exact (congrArg m (Fin.ext h25)).trans hm_i2_5
  · have hv45 : v.val = i4.val + 5 := by dsimp [i4]; omega
    exact (congrArg m (Fin.ext hv45)).trans hm_i4_5

/-- **Perfect-Matching Complement Disconnectivity of the Petersen Graph** (`[PROVED]`):
for *every* perfect matching `m` of `petersenGraph`, the complementary 2-factor `petersenGraph \ m`
is disconnected (it admits a nonempty proper closed subset `S` of size `5`). -/
theorem petersen_matching_complement_disconnected {m : Fin 10 → Fin 10}
    (hm : IsPerfectMatching petersenGraph m) :
    ∃ S : Finset (Fin 10),
      S.Nonempty ∧ S ≠ Finset.univ ∧
      ∀ a ∈ S, ∀ b : Fin 10, petersenGraph.Adj a b → b ≠ m a → b ∈ S := by
  set spokes : Finset (Fin 5) :=
    Finset.univ.filter (fun i : Fin 5 => m ⟨i.val, by omega⟩ = ⟨i.val + 5, by omega⟩)
  set nonSpokes : Finset (Fin 5) :=
    Finset.univ.filter (fun i : Fin 5 => m ⟨i.val, by omega⟩ ≠ ⟨i.val + 5, by omega⟩)
  have hsum : spokes.card + nonSpokes.card = 5 := by
    have hdisj : Disjoint spokes nonSpokes := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : spokes ∪ nonSpokes = Finset.univ := by
      ext i
      simp only [spokes, nonSpokes, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact em _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
  -- `m` restricts to a fixed-point-free involution on `nonSpokes`, so `nonSpokes.card` is even.
  let m5 : Fin 5 → Fin 5 := fun i =>
    if h : (m ⟨i.val, by omega⟩).val < 5 then ⟨(m ⟨i.val, by omega⟩).val, h⟩ else i
  have hm5_val : ∀ i ∈ nonSpokes, (m5 i).val = (m ⟨i.val, by omega⟩).val := by
    intro i hi
    have hne := (Finset.mem_filter.mp hi).2
    have hlt : (m ⟨i.val, by omega⟩).val < 5 :=
      (petersen_outer_adj_cases i _ (hm.2 _)).resolve_left hne
    simp [m5, hlt]
  have hm5_mem : ∀ i ∈ nonSpokes, m5 i ∈ nonSpokes := by
    intro i hi
    have hval := hm5_val i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro hsp
    have h1 : (⟨(m5 i).val, by omega⟩ : Fin 10) = m ⟨i.val, by omega⟩ := Fin.ext hval
    rw [h1, hm.1] at hsp
    have hvalEq := Fin.ext_iff.mp hsp
    dsimp at hvalEq
    omega
  have hm5_inv : ∀ i ∈ nonSpokes, m5 (m5 i) = i := by
    intro i hi
    have hval1 := hm5_val i hi
    have hval2 := hm5_val (m5 i) (hm5_mem i hi)
    apply Fin.ext
    rw [hval2]
    have h1 : (⟨(m5 i).val, by omega⟩ : Fin 10) = m ⟨i.val, by omega⟩ := Fin.ext hval1
    rw [h1, hm.1]
  have hm5_ne : ∀ i ∈ nonSpokes, m5 i ≠ i := by
    intro i hi heq
    have hval := hm5_val i hi
    have hfix : m ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ :=
      Fin.ext (hval.symm.trans (congrArg Fin.val heq))
    have hadj := hm.2 ⟨i.val, by omega⟩
    rw [hfix] at hadj
    exact petersenGraph.loopless.irrefl _ hadj
  have heven : Even nonSpokes.card :=
    even_card_of_involutive_no_fixed nonSpokes m5 hm5_mem hm5_inv hm5_ne
  rcases heven with ⟨r, hr⟩
  have hcases : spokes.card = 5 ∨ spokes.card = 3 ∨ spokes.card = 1 := by omega
  rcases hcases with h5 | h3 | h1
  · -- Case 1: All 5 spokes are in `m`, so the outer 5-cycle `{0, 1, 2, 3, 4}` is closed.
    have hall : ∀ i : Fin 5, m ⟨i.val, by omega⟩ = ⟨i.val + 5, by omega⟩ := by
      have heq : spokes = Finset.univ := Finset.eq_univ_of_card spokes (by simp [h5])
      intro i
      have hi : i ∈ spokes := heq.symm ▸ Finset.mem_univ i
      exact (Finset.mem_filter.mp hi).2
    set S : Finset (Fin 10) := Finset.univ.filter (fun v : Fin 10 => v.val < 5)
    refine ⟨S, ⟨0, by decide⟩, by decide, ?_⟩
    intro a ha b hadj hne
    have halt : a.val < 5 := (Finset.mem_filter.mp ha).2
    have hma : m a = ⟨a.val + 5, by omega⟩ := hall ⟨a.val, halt⟩
    have hcase := petersen_outer_adj_cases ⟨a.val, halt⟩ b hadj
    rcases hcase with rfl | hblt
    · exact absurd hma.symm hne
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hblt⟩
  · -- Case 2: Exactly 3 spokes are in `m` → impossible!
    exfalso
    have hns2 : nonSpokes.card = 2 := by omega
    rcases Finset.card_eq_two.mp hns2 with ⟨a, b, hab, hns_eq⟩
    have haMem : a ∈ nonSpokes := hns_eq ▸ by simp
    have hbMem : b ∈ nonSpokes := hns_eq ▸ by simp
    have hma_mem : m5 a ∈ nonSpokes := hm5_mem a haMem
    have hma_eq_b : m5 a = b := by
      rw [hns_eq] at hma_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hma_mem
      exact hma_mem.resolve_left (hm5_ne a haMem)
    have hma : m ⟨a.val, by omega⟩ = ⟨b.val, by omega⟩ :=
      Fin.ext ((hm5_val a haMem).symm.trans (congrArg Fin.val hma_eq_b))
    have hadjOuter : petersenGraph.Adj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ := by
      rw [← hma]; exact hm.2 _
    -- Now check `m (a + 5)`: it cannot be `a` (since `a ∉ spokes`), and cannot be `c + 5` for
    -- `c ∈ spokes` (since `m c = c + 5`), so `m (a + 5)` must be `b + 5`!
    have hadjIn := hm.2 ⟨a.val + 5, by omega⟩
    have hnotA : m ⟨a.val + 5, by omega⟩ ≠ ⟨a.val, by omega⟩ := by
      intro h
      have := congrArg m h
      rw [hm.1] at this
      exact (Finset.mem_filter.mp haMem).2 this.symm
    have hge5 : 5 ≤ (m ⟨a.val + 5, by omega⟩).val :=
      (petersen_inner_adj_cases a _ hadjIn).resolve_left hnotA
    let c : Fin 5 := ⟨(m ⟨a.val + 5, by omega⟩).val - 5, by omega⟩
    have hma5_eq : m ⟨a.val + 5, by omega⟩ = ⟨c.val + 5, by omega⟩ :=
      Fin.ext (by dsimp [c]; omega)
    have hc_not_spoke : c ∉ spokes := by
      intro hcSp
      have hmc : m ⟨c.val, by omega⟩ = ⟨c.val + 5, by omega⟩ := (Finset.mem_filter.mp hcSp).2
      have := congrArg m (hma5_eq.trans hmc.symm)
      rw [hm.1, hm.1] at this
      have hvalEq := Fin.ext_iff.mp this
      dsimp at hvalEq
      omega
    have hc_mem : c ∈ nonSpokes := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hc_not_spoke
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
    have hc_ne_a : c ≠ a := by
      intro hca
      have hma5_a : m ⟨a.val + 5, by omega⟩ = ⟨a.val + 5, by omega⟩ :=
        hma5_eq.trans (Fin.ext (by simp [hca]))
      exact petersenGraph.loopless.irrefl _ (hma5_a ▸ hadjIn)
    have hc_eq_b : c = b := by
      rw [hns_eq] at hc_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc_mem
      exact hc_mem.resolve_left hc_ne_a
    have hadjInner : petersenGraph.Adj ⟨a.val + 5, by omega⟩ ⟨b.val + 5, by omega⟩ := by
      have hma5_b : m ⟨a.val + 5, by omega⟩ = ⟨b.val + 5, by omega⟩ :=
        hma5_eq.trans (Fin.ext (by simp [hc_eq_b]))
      exact hma5_b ▸ hadjIn
    exact petersen_outer_inner_disjoint_adj a b ⟨hadjOuter, hadjInner⟩
  · -- Case 3: Exactly 1 spoke `u` is in `m` → `petersenUniqueSpokeClosedSet u` is closed!
    rcases Finset.card_eq_one.mp h1 with ⟨u, hu_eq⟩
    have hspoke : ∀ i : Fin 5, m ⟨i.val, by omega⟩ = ⟨i.val + 5, by omega⟩ ↔ i = u := by
      intro i
      constructor
      · intro hi
        have hmem : i ∈ spokes := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        rw [hu_eq, Finset.mem_singleton] at hmem
        exact hmem
      · intro hi
        rw [hi]
        have hmem : u ∈ spokes := hu_eq ▸ Finset.mem_singleton_self u
        exact (Finset.mem_filter.mp hmem).2
    have hmeq := petersen_matching_eq_of_unique_spoke hm u hspoke
    have ⟨hne, hnu, hclosed⟩ := petersenUniqueSpokeClosedSet_spec u
    refine ⟨petersenUniqueSpokeClosedSet u, hne, hnu, ?_⟩
    intro a ha b hadj hne_m
    exact hclosed a ha b hadj (by rwa [← hmeq a])

/-- Every Hamiltonian cycle in a 3-regular graph on `Fin 10` induces a complementary perfect
matching `m` disjoint from all cycle edges. -/
theorem hamiltonian_induces_matching {e : Equiv.Perm (Fin 10)}
    (he : ∀ i : Fin 10, petersenGraph.Adj (e i) (e ⟨(i.val + 1) % 10, Nat.mod_lt _ (by omega)⟩)) :
    ∃ m : Fin 10 → Fin 10,
      IsPerfectMatching petersenGraph m ∧
      ∀ i : Fin 10, e ⟨(i.val + 1) % 10, Nat.mod_lt _ (by omega)⟩ ≠ m (e i) := by
  let nxt : Fin 10 → Fin 10 := fun v =>
    e ⟨((e.symm v).val + 1) % 10, Nat.mod_lt _ (by omega)⟩
  let prv : Fin 10 → Fin 10 := fun v =>
    e ⟨((e.symm v).val + 9) % 10, Nat.mod_lt _ (by omega)⟩
  have hnxt_adj : ∀ v : Fin 10, petersenGraph.Adj v (nxt v) := by
    intro v
    have h := he (e.symm v)
    simpa [nxt] using h
  have hprv_nxt : ∀ v : Fin 10, nxt (prv v) = v := by
    intro v
    dsimp only [nxt, prv]
    rw [Equiv.symm_apply_apply]
    have hidx : (⟨(((e.symm v).val + 9) % 10 + 1) % 10, Nat.mod_lt _ (by omega)⟩ : Fin 10) =
        e.symm v := by
      apply Fin.ext
      dsimp
      omega
    rw [hidx, Equiv.apply_symm_apply]
  have hnxt_prv : ∀ v : Fin 10, prv (nxt v) = v := by
    intro v
    dsimp only [nxt, prv]
    rw [Equiv.symm_apply_apply]
    have hidx : (⟨(((e.symm v).val + 1) % 10 + 9) % 10, Nat.mod_lt _ (by omega)⟩ : Fin 10) =
        e.symm v := by
      apply Fin.ext
      dsimp
      omega
    rw [hidx, Equiv.apply_symm_apply]
  have hprv_adj : ∀ v : Fin 10, petersenGraph.Adj v (prv v) := by
    intro v
    have h := hnxt_adj (prv v)
    rw [hprv_nxt] at h
    exact petersenGraph.symm.symm _ _ h
  have hprv_ne_nxt : ∀ v : Fin 10, prv v ≠ nxt v := by
    intro v heq
    have h := e.injective heq
    have hv := Fin.ext_iff.mp h
    dsimp at hv
    omega
  -- For each vertex `v`, the remaining neighbor set `N(v) \ {prv v, nxt v}` has cardinality `1`.
  have hrem_card : ∀ v : Fin 10,
      ((petersenGraph.neighborFinset v).erase (prv v) |>.erase (nxt v)).card = 1 := by
    intro v
    have hdeg : (petersenGraph.neighborFinset v).card = 3 := petersen_three_regular v
    have hprv_mem : prv v ∈ petersenGraph.neighborFinset v :=
      (SimpleGraph.mem_neighborFinset petersenGraph v (prv v)).mpr (hprv_adj v)
    have hnxt_mem : nxt v ∈ (petersenGraph.neighborFinset v).erase (prv v) :=
      Finset.mem_erase.mpr ⟨(hprv_ne_nxt v).symm,
        (SimpleGraph.mem_neighborFinset petersenGraph v (nxt v)).mpr (hnxt_adj v)⟩
    rw [Finset.card_erase_of_mem hnxt_mem, Finset.card_erase_of_mem hprv_mem, hdeg]
  have hexists : ∀ v : Fin 10, ∃! w : Fin 10,
      petersenGraph.Adj v w ∧ w ≠ prv v ∧ w ≠ nxt v := by
    intro v
    rcases Finset.card_eq_one.mp (hrem_card v) with ⟨w, hw⟩
    refine ⟨w, ?_, ?_⟩
    · have hwmem : w ∈ ((petersenGraph.neighborFinset v).erase (prv v)).erase (nxt v) :=
        hw ▸ Finset.mem_singleton_self w
      rcases Finset.mem_erase.mp hwmem with ⟨hn1, h1⟩
      rcases Finset.mem_erase.mp h1 with ⟨hn2, h2⟩
      exact ⟨(SimpleGraph.mem_neighborFinset petersenGraph v w).mp h2, hn2, hn1⟩
    · intro w' ⟨hadj', hne1, hne2⟩
      have hw'mem : w' ∈ ((petersenGraph.neighborFinset v).erase (prv v)).erase (nxt v) :=
        Finset.mem_erase.mpr ⟨hne2, Finset.mem_erase.mpr ⟨hne1,
          (SimpleGraph.mem_neighborFinset petersenGraph v w').mpr hadj'⟩⟩
      rw [hw, Finset.mem_singleton] at hw'mem
      exact hw'mem
  let m : Fin 10 → Fin 10 := fun v => Classical.choose (hexists v)
  have hm_spec : ∀ v : Fin 10,
      (petersenGraph.Adj v (m v) ∧ m v ≠ prv v ∧ m v ≠ nxt v) ∧
      ∀ w : Fin 10, (petersenGraph.Adj v w ∧ w ≠ prv v ∧ w ≠ nxt v) → w = m v :=
    fun v => Classical.choose_spec (hexists v)
  refine ⟨m, ⟨?_, fun v => (hm_spec v).1.1⟩, ?_⟩
  · intro v
    have h1 := (hm_spec v).1
    have hv_ne_prv : v ≠ prv (m v) := by
      intro h
      have := congrArg nxt h
      rw [hprv_nxt] at this
      exact h1.2.2 this.symm
    have hv_ne_nxt : v ≠ nxt (m v) := by
      intro h
      have := congrArg prv h
      rw [hnxt_prv] at this
      exact h1.2.1 this.symm
    exact ((hm_spec (m v)).2 v ⟨petersenGraph.symm.symm _ _ h1.1, hv_ne_prv, hv_ne_nxt⟩).symm
  · intro i
    have h := (hm_spec (e i)).1.2.2
    simpa [nxt] using h.symm

/-- **Non-Hamiltonicity of the Petersen Graph** (`[PROVED → BARRIER]`): `petersenGraph` has **no**
Hamiltonian cycle. -/
theorem petersen_not_hamiltonian : ¬ IsHamiltonian petersenGraph := by
  rintro ⟨_, e, he⟩
  have hcard : Fintype.card (Fin 10) = 10 := Fintype.card_fin 10
  let p : Equiv.Perm (Fin 10) := (finCongr hcard.symm).trans e
  have hp : ∀ i : Fin 10,
      petersenGraph.Adj (p i) (p ⟨(i.val + 1) % 10, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    have hstep := he (finCongr hcard.symm i)
    have hidx : finCongr hcard.symm ⟨(i.val + 1) % 10, Nat.mod_lt _ (by omega)⟩ =
        ⟨((finCongr hcard.symm i).val + 1) % Fintype.card (Fin 10), Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext
      simp [hcard]
    simpa only [p, Equiv.trans_apply, hidx] using hstep
  rcases hamiltonian_induces_matching hp with ⟨m, hm, hdisj⟩
  rcases petersen_matching_complement_disconnected hm with ⟨S, hSne, hSuniv, hclosed⟩
  rcases hSne with ⟨v0, hv0⟩
  have hstep : ∀ k : ℕ, p ⟨((p.symm v0).val + k) % 10, Nat.mod_lt _ (by omega)⟩ ∈ S := by
    intro k
    induction k with
    | zero =>
      have hidx : (⟨((p.symm v0).val + 0) % 10, Nat.mod_lt _ (by omega)⟩ : Fin 10) = p.symm v0 := by
        apply Fin.ext
        simp [Nat.mod_eq_of_lt (p.symm v0).isLt]
      rw [hidx, Equiv.apply_symm_apply]
      exact hv0
    | succ k ih =>
      let idx : Fin 10 := ⟨((p.symm v0).val + k) % 10, Nat.mod_lt _ (by omega)⟩
      have hnext := hclosed (p idx) ih (p ⟨(idx.val + 1) % 10, Nat.mod_lt _ (by omega)⟩)
        (hp idx) (hdisj idx)
      have hidxEq : (⟨(idx.val + 1) % 10, Nat.mod_lt _ (by omega)⟩ : Fin 10) =
          ⟨((p.symm v0).val + (k + 1)) % 10, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext
        dsimp [idx]
        omega
      rwa [hidxEq] at hnext
  apply hSuniv
  ext v
  simp only [Finset.mem_univ, iff_true]
  let k := (10 + (p.symm v).val - (p.symm v0).val) % 10
  have hk := hstep k
  have hidx : (⟨((p.symm v0).val + k) % 10, Nat.mod_lt _ (by omega)⟩ : Fin 10) = p.symm v := by
    apply Fin.ext
    dsimp [k]
    omega
  simpa [hidx] using hk

/-- **Summary Barrier for Necessary-Condition Hamiltonian Heuristics** (`[PROVED → BARRIER]`):
the Petersen graph simultaneously passes 3-regularity, girth `≥ 5`, spanning 2-factor existence,
connectivity, 2-connectivity (`G - v` connected for every `v`), and hypohamiltonicity (`G - v`
Hamiltonian for every `v`), yet is **not** Hamiltonian. Refutes Hamiltonian-cycle heuristics
relying on these necessary conditions (Woeginger #32/#36/#38/#58/#94/#98/#103). -/
theorem petersen_hamiltonian_heuristic_barrier :
    (∀ v : Fin 10, petersenGraph.degree v = 3) ∧
    petersenGraph.Connected ∧
    (∀ v : Fin 10, (petersenGraph.induce {u : Fin 10 | u ≠ v}).Connected) ∧
    (∀ v : Fin 10, IsHamiltonian (petersenGraph.induce {u : Fin 10 | u ≠ v})) ∧
    ¬ IsHamiltonian petersenGraph :=
  ⟨petersen_three_regular, petersen_connected, petersen_vertex_deleted_connected,
    petersen_hypohamiltonian, petersen_not_hamiltonian⟩

/-! ## Section 8: Concrete Witness Checks (`[PROVED]`) -/

/-- Concrete Counterexample 1 (`k = 4`, 9 vertices, `[PROVED → BARRIER]`): `greedyMaxDegClique`
returns size `2` on `starPlusClique 4`, which contains an explicit `K_4`. -/
theorem maxDegClique_fails (rule : MaxDegRule (starPlusClique 4)) :
    Fintype.card (StarCliqueVert 4) = 9 ∧
      (greedyMaxDegClique (starPlusClique 4) rule).card = 2 ∧
      (starPlusClique 4).IsNClique 4 (Finset.univ.image StarCliqueVert.clq) :=
  ⟨card_starCliqueVert 4, (greedyMaxDegClique_unbounded_gap (k := 4) (by omega) rule).1,
    starPlusClique_has_kClique 4⟩

/-- Concrete Counterexample 2 (`k = 4`, 12 vertices, `[PROVED → BARRIER]`):
`greedyMinDegElimClique` peels away the entire `K_4` and returns size `2` on `corePeelingTrap 4`. -/
theorem minDegElim_fails (rule : MinDegRule (corePeelingTrap 4)) :
    Fintype.card (CorePeelVert 4) = 12 ∧
      (greedyMinDegElimClique (corePeelingTrap 4) rule).card = 2 ∧
      (corePeelingTrap 4).IsNClique 4 (Finset.univ.image CorePeelVert.clq) :=
  ⟨card_corePeelVert 4, (minDegElim_unbounded_gap (k := 4) (by omega) rule).1,
    corePeelingTrap_has_kClique 4⟩

/-- Concrete Counterexample 3 (`d = 4`, 10 vertices, `[PROVED → BARRIER]`):
`greedyMinDegIS` returns an independent set of size `2` on `misTrap 4`, which has an
independent set of size `4`. -/
theorem greedyMinDegIS_fails (rule : MinDegRule (misTrap 4)) :
    Fintype.card (MISTrapVert 4) = 10 ∧
      (greedyMinDegIS (misTrap 4) rule).card = 2 ∧
      (misTrap 4).IsNIndepSet 4 (Finset.univ.image MISTrapVert.ind) :=
  ⟨card_misTrapVert 4, (greedyMinDegIS_unbounded_gap (d := 4) (by omega) rule).1,
    misTrap_has_dIndepSet 4⟩

/-- Concrete Chvátal–Johnson harmonic VC witness at `m = 4` (`[PROVED → BARRIER]`):
`greedyMaxDegVC` selects `24/2 + 24/3 + 24/4 = 26` vertices while `left` is a vertex cover of
size `4! = 24`. -/
theorem chvatalVCGraph4_fails (rule : MaxDegRule (chvatalVCGraph 4)) :
    (greedyMaxDegVC (chvatalVCGraph 4) rule).card = 26 ∧
      ∃ Copt : Finset (ChvatalVert 4),
        IsVertexCover (chvatalVCGraph 4) Copt ∧ Copt.card = 24 := by
  have ⟨hcard, hopt⟩ := greedyMaxDegVC_chvatal_card 4 rule
  have hsum : (∑ d : Fin (4 - 1), (4 : ℕ).factorial / (d.val + 2)) = 26 := by decide
  rw [hsum] at hcard
  exact ⟨hcard, hopt⟩

end ComplexityTheory.CliqueHeuristicCounterexamples
