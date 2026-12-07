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

public import LeanComplexity.ExtendedFormulations
public import LeanComplexity.KannanAndAsymmetricLP
public import LeanComplexity.StableSetExtendedFormulation
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Sym.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exponential Extension Complexity of the Asymmetric and Symmetric TSP Polytopes (FMPTW)

This file formalizes the Traveling Salesman Polytope (`ATSP` and symmetric `TSP`) exponential
extended-formulation lower bounds of Fiorini, Massar, Pokutta, Tiwary, and de Wolf,
*Exponential lower bounds for polytopes in combinatorial optimization* (STOC 2012;
J. ACM 62(2):17, 2015), Section 5.

## Construction Overview

Starting from the FMPTW stable-set graph `G_n = fmptwGraph n` on `2 n²` vertices and
`7 n² - 6 n` undirected edges (`LeanComplexity.StableSetExtendedFormulation`), we perform two
explicit, polynomial-size reductions:

1. **Karp-buffer directed rail reduction `STAB(G_n) → ATSP(K_N)`** (`N = 55 n² - 42 n + 3`):
   - Each vertex `v : FVert n` of degree `d(v)` becomes a bidirectional rail of `3 d(v) + 3`
     vertices with degree-2 buffer vertices separating consecutive edge-conflict slots.
   - Each edge `e : FEdge n` of `G_n` becomes a conflict vertex `w_e` reachable only via one-way
     detours on left-to-right traversals of its two endpoint rails.
   - Three anchor vertices close the ring of rails so `N ≥ 3` for all `n : ℕ`.
   - In **any** directed Hamiltonian cycle `σ` of `D_n`, the buffer-propagation lemma forces every
     rail whose indicator edge `rail v 1 → rail v 0` is used to run entirely right-to-left and skip
     all conflict detours; hence `S(σ) = {v | σ (rail v 1) = rail v 0}` is a stable set of `G_n`.
   - Conversely, every stable set `S` of `G_n` lifts to an explicit directed Hamiltonian cycle
     `atspTourOfStable n S` of `D_n` with `S(σ) = S`.

2. **Three-vertex undirected expansion `ATSP(K_N) → TSP(K_{3N})`** (`3N = 165 n² - 126 n + 9`):
   - Replace every directed vertex `u` with `(u, 0) — (u, 1) — (u, 2)` and every directed edge
     `u → v` with the undirected edge `(u, 2) — (v, 0)`.
   - Every undirected Hamiltonian cycle of `H_n` traverses all degree-2 middle vertices `(u, 1)`
     consistently in one global orientation (`Forward` or `Backward`), inducing a directed
     Hamiltonian cycle `σ` of `D_n` with `s((u, 2), (w, 0)) ∈ T ↔ σ u = w`.

3. **Penalized valid inequalities over ALL Hamiltonian cycles of `K_N` and `K_{3N}`**:
   - Subtracting `4 n²` per edge outside `D_n` (resp. `H_n`) extends the FMPTW inequalities
     `corRow a` to valid linear inequalities over **all** Hamiltonian cycles of the complete
     directed graph `K_N` and the complete undirected graph `K_{3N}`, preserving exact slack
     `(1 - ⟨x, a⟩)²` on the `2^n` face tours built from `faceVertex x`.
   - Applying `extensionComplexity_ge_exp_of_cor_submatrix` (`KannanAndAsymmetricLP`) yields
     `3 ^ n ≤ 2 ^ n * extensionComplexity` for both `ATSP(K_N)` and symmetric `TSP(K_{3N})`.

`[PROVED]` / `[BARRIER]`: Classical result (FMPTW 2012/2015 with Kaibel–Weltge 2015 constant
`3/2`). This rules out polynomial-size linear programming extended formulations of the symmetric
and asymmetric TSP polytopes (directly blocking LP-based `P = NP` attempts catalogued on
Woeginger's page, including those of Swart, Diaby, and Gubin). Formally, this is an unconditional
lower bound on `extensionComplexity` for the polytope pair `(atspA, atspB, atspV)` and
`(tspA, tspB, tspV)` (passing from a projection-only extended formulation of `TSP(K_{3N})` to a
certified `ExtendedFormulation` uses the affine Farkas lemma, which is standard and not
formalized in `ExtendedFormulations.lean`), and makes no claim about `P` versus `NP`.

## Main Results

* `card_atspVert`: `Fintype.card (ATSPVert n) + 42 * n = 55 * n ^ 2 + 3`.
* `card_tspVert`: `Fintype.card (TSPVert n) + 126 * n = 165 * n ^ 2 + 9`.
* `atsp_tour_induces_stable`, `tsp_tour_induces_stable`: soundness of both reductions.
* `atsp_valid`, `tsp_valid`: validity over all Hamiltonian cycles of `K_N` and `K_{3N}`.
* `atsp_slack_submatrix`, `tsp_slack_submatrix`: `corrSlackMatrix K n` embeds as a submatrix.
* `atsp_xc_ge`, `atsp_xc_ge_graph`: `3 ^ n ≤ 2 ^ n * xc(ATSP(K_N))` with `N = O(n²)`.
* `tsp_xc_ge`, `tsp_xc_ge_graph`, `tsp_xc_ge_quadratic`: `3 ^ n ≤ 2 ^ n * xc(TSP(K_{3N}))`
  with `3N = O(n²)`.
-/

@[expose] public section

namespace ComplexityTheory.TSPExtendedFormulation

open ComplexityTheory.ExtendedFormulations
open ComplexityTheory.KannanAndAsymmetricLP
open ComplexityTheory.StableSetExtendedFormulation
open Finset Matrix

/-! ### Section 1: Concrete Directed and Undirected Hamiltonian Tours -/

/-- Directed edges (loopless ordered pairs) of the complete directed graph on `V`. -/
abbrev DirEdge (V : Type*) := { p : V × V // p.1 ≠ p.2 }

/-- Undirected edges (loopless unordered pairs) of the complete simple graph on `V`. -/
abbrev SymEdge (V : Type*) := { e : Sym2 V // ¬ e.IsDiag }

/-- A permutation `σ : Equiv.Perm V` is a single Hamiltonian cycle if it acts transitively on `V`
by non-negative iteration. -/
def IsHamCycle {V : Type*} (σ : Equiv.Perm V) : Prop :=
  ∀ u v : V, ∃ k : ℕ, (σ^[k]) u = v

/-- The type of all directed Hamiltonian cycles of the complete directed graph `K_V`. -/
abbrev DirHamTour (V : Type*) := { σ : Equiv.Perm V // IsHamCycle σ }

theorem IsHamCycle.inv {V : Type*} {σ : Equiv.Perm V} (h : IsHamCycle σ) :
    IsHamCycle σ⁻¹ := by
  intro u v
  obtain ⟨k, hk⟩ := h v u
  refine ⟨k, ?_⟩
  have hinv : ∀ m : ℕ, ∀ x : V, ((σ⁻¹ : Equiv.Perm V)^[m]) ((σ^[m]) x) = x := by
    intro m
    induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih]
      exact σ.symm_apply_apply x
  rw [← hk]
  exact hinv k v

theorem IsHamCycle.ne_self {V : Type*} [Fintype V] {σ : Equiv.Perm V}
    (h : IsHamCycle σ) (hcard : 2 ≤ Fintype.card V) (u : V) : σ u ≠ u := by
  intro hfix
  have hiter : ∀ k : ℕ, (σ^[k]) u = u := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hfix]
  have hne : ∃ v : V, v ≠ u := by
    by_contra hall
    push Not at hall
    have hle : Fintype.card V ≤ 1 := by
      rw [Fintype.card_le_one_iff]
      intro a b
      rw [hall a, hall b]
    omega
  obtain ⟨v, hv⟩ := hne
  obtain ⟨k, hk⟩ := h u v
  rw [hiter k] at hk
  exact hv hk.symm

theorem IsHamCycle.sq_ne_self {V : Type*} [Fintype V] [DecidableEq V] {σ : Equiv.Perm V}
    (h : IsHamCycle σ) (hcard : 3 ≤ Fintype.card V) (u : V) : σ (σ u) ≠ u := by
  intro h2
  have hiter : ∀ k : ℕ, (σ^[k]) u = u ∨ (σ^[k]) u = σ u := by
    intro k
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h1 | h1
      · exact Or.inr (congrArg σ h1)
      · exact Or.inl (by rw [h1, h2])
  have hsub : (Finset.univ : Finset V) ⊆ {u, σ u} := by
    intro v _
    obtain ⟨k, hk⟩ := h u v
    rcases hiter k with h1 | h1
    · rw [← hk, h1]; simp
    · rw [← hk, h1]; simp
  have hle : Fintype.card V ≤ 2 := by
    calc
      Fintype.card V = (Finset.univ : Finset V).card := rfl
      _ ≤ ({u, σ u} : Finset V).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  omega

/-- The undirected edge set of a permutation `σ` (as a finite set of unordered pairs). -/
def undirTourEdges {V : Type*} [Fintype V] [DecidableEq V] (σ : Equiv.Perm V) :
    Finset (Sym2 V) :=
  Finset.univ.image (fun u => s(u, σ u))

theorem mem_undirTourEdges_iff {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (u v : V) :
    s(u, v) ∈ undirTourEdges σ ↔ σ u = v ∨ σ v = u := by
  simp only [undirTourEdges, Finset.mem_image, Finset.mem_univ, true_and, Sym2.eq_iff]
  constructor
  · rintro ⟨w, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨u, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨v, Or.inr ⟨rfl, rfl⟩⟩

theorem undirTourEdges_inv {V : Type*} [Fintype V] [DecidableEq V] (σ : Equiv.Perm V) :
    undirTourEdges σ⁻¹ = undirTourEdges σ := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_undirTourEdges_iff, mem_undirTourEdges_iff]
    constructor
    · rintro (h | h)
      · exact Or.inr ((Equiv.symm_apply_eq σ).mp h).symm
      · exact Or.inl ((Equiv.symm_apply_eq σ).mp h).symm
    · rintro (h | h)
      · exact Or.inr ((Equiv.symm_apply_eq σ).mpr h.symm)
      · exact Or.inl ((Equiv.symm_apply_eq σ).mpr h.symm)

/-- The type of all distinct undirected Hamiltonian cycle edge sets of the complete simple graph
`K_V` (the vertices of the symmetric TSP polytope `TSP(K_V)`). -/
abbrev UndirHamTour (V : Type*) [Fintype V] [DecidableEq V] :=
  { T : Finset (Sym2 V) // ∃ σ : DirHamTour V, T = undirTourEdges σ.1 }

/-- Edge-indicator vector of a directed Hamiltonian cycle over `DirEdge V`. -/
def dirTourIndicator (K : Type*) [Zero K] [One K] {V : Type*} [DecidableEq V]
    (σ : DirHamTour V) : DirEdge V → K :=
  fun e => if σ.1 e.1.1 = e.1.2 then 1 else 0

/-- Edge-indicator vector of an undirected Hamiltonian cycle over `SymEdge V`. -/
def undirTourIndicator (K : Type*) [Zero K] [One K] {V : Type*} [Fintype V] [DecidableEq V]
    (T : UndirHamTour V) : SymEdge V → K :=
  fun e => if e.1 ∈ T.1 then 1 else 0

/-! ### Cyclic Permutation from an Exhaustive `Nodup` List -/

/-- A list `L` is a path chain for `R` if every consecutive pair satisfies `R`. -/
def IsPathChain {α : Type*} (R : α → α → Prop) (L : List α) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < L.length), R L[i] L[i + 1]

/-- A list `L` is a cyclic chain for `R` if every cyclically consecutive pair satisfies `R`. -/
def IsCyclicChain {α : Type*} (R : α → α → Prop) (L : List α) : Prop :=
  ∀ (i : ℕ) (hi : i < L.length),
    R L[i] (L[(i + 1) % L.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)))

theorem isCyclicChain_of_isPathChain {α : Type*} {R : α → α → Prop} {L : List α}
    (hne : L ≠ []) (hpath : IsPathChain R L)
    (hwrap : R (L.getLast hne) (L.head hne)) : IsCyclicChain R L := by
  intro i hi
  by_cases hlt : i + 1 < L.length
  · have hmod : (i + 1) % L.length = i + 1 := Nat.mod_eq_of_lt hlt
    have h2 : L[(i + 1) % L.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)) =
        L[i + 1]'hlt := by
      congr 1
    rw [h2]
    exact hpath i hlt
  · have heq : i + 1 = L.length := by omega
    have hmod : (i + 1) % L.length = 0 := by rw [heq, Nat.mod_self]
    have h1 : L[i]'hi = L.getLast hne := by
      rw [List.getLast_eq_getElem]
      congr 1
      omega
    have h2 : L[(i + 1) % L.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)) =
        L.head hne := by
      rw [List.head_eq_getElem_zero]
      congr 1
    rw [h1, h2]
    exact hwrap

theorem isPathChain_append {α : Type*} {R : α → α → Prop} {L₁ L₂ : List α}
    (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ [])
    (hp₁ : IsPathChain R L₁) (hp₂ : IsPathChain R L₂)
    (hbridge : R (L₁.getLast h₁) (L₂.head h₂)) :
    IsPathChain R (L₁ ++ L₂) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases hlt : i + 1 < L₁.length
  · have hlt' : i < L₁.length := by omega
    rw [List.getElem_append_left hlt', List.getElem_append_left hlt]
    exact hp₁ i hlt
  · by_cases heq : i + 1 = L₁.length
    · have hlt' : i < L₁.length := by omega
      have hge : L₁.length ≤ i + 1 := by omega
      rw [List.getElem_append_left hlt', List.getElem_append_right hge]
      have hlast : L₁[i]'hlt' = L₁.getLast h₁ := by
        rw [List.getLast_eq_getElem]
        congr 1
        omega
      have hhead : L₂[i + 1 - L₁.length]'(by omega) = L₂.head h₂ := by
        rw [List.head_eq_getElem_zero]
        congr 1
        omega
      rw [hlast, hhead]
      exact hbridge
    · have hge : L₁.length ≤ i := by omega
      have hge' : L₁.length ≤ i + 1 := by omega
      rw [List.getElem_append_right hge, List.getElem_append_right hge']
      have hsub : i + 1 - L₁.length = (i - L₁.length) + 1 := by omega
      have hi₂ : (i - L₁.length) + 1 < L₂.length := by omega
      have hstep := hp₂ (i - L₁.length) hi₂
      convert hstep using 2

/-- Cyclic shift `+1 mod m` on `Fin m`. -/
def finShift (m : ℕ) : Equiv.Perm (Fin m) where
  toFun i := ⟨(i.1 + 1) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩
  invFun i := ⟨(i.1 + m - 1) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩
  left_inv i := by
    ext
    have hi := i.2
    rcases m with _ | m
    · exact absurd hi (Nat.not_lt_zero _)
    · dsimp only
      by_cases h : i.1 + 1 < m + 1
      · rw [Nat.mod_eq_of_lt h]
        have h1 : i.1 + 1 + (m + 1) - 1 = i.1 + (m + 1) := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      · have heq : i.1 = m := by omega
        rw [heq, Nat.mod_self]
        simp
  right_inv i := by
    ext
    have hi := i.2
    rcases m with _ | m
    · exact absurd hi (Nat.not_lt_zero _)
    · dsimp only
      by_cases h0 : i.1 = 0
      · rw [h0]
        simp
      · have hsub : i.1 + (m + 1) - 1 = (i.1 - 1) + (m + 1) := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.1 - 1 < m + 1)]
        have hback : i.1 - 1 + 1 = i.1 := by omega
        rw [hback, Nat.mod_eq_of_lt hi]

theorem finShift_iterate {m : ℕ} (k : ℕ) (i : Fin m) :
    ((finShift m)^[k] i).1 = (i.1 + k) % m := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.2]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change (((finShift m)^[k] i).1 + 1) % m = (i.1 + (k + 1)) % m
    rw [ih, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

theorem finShift_isHamCycle (m : ℕ) : IsHamCycle (finShift m) := by
  intro i j
  have hi := i.2
  have hj := j.2
  refine ⟨j.1 + m - i.1, ?_⟩
  ext
  rw [finShift_iterate]
  have h1 : i.1 + (j.1 + m - i.1) = j.1 + m := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

/-- Equivalence between `α` and `Fin L.length` induced by a `Nodup` exhaustive list `L`. -/
def listEquiv {α : Type*} [DecidableEq α] (L : List α)
    (hnodup : L.Nodup) (hmem : ∀ x : α, x ∈ L) : α ≃ Fin L.length where
  toFun x := ⟨L.idxOf x, List.idxOf_lt_length_iff.mpr (hmem x)⟩
  invFun i := L[i.1]
  left_inv x := by simp [List.getElem_idxOf]
  right_inv i := by
    ext
    exact List.Nodup.idxOf_getElem hnodup i.1 i.2

/-- The single-cycle permutation walking through a `Nodup` exhaustive list `L` cyclically. -/
def cycleOfList {α : Type*} [DecidableEq α] (L : List α)
    (hnodup : L.Nodup) (hmem : ∀ x : α, x ∈ L) : DirHamTour α :=
  let e := listEquiv L hnodup hmem
  let σ : Equiv.Perm α := e.trans ((finShift L.length).trans e.symm)
  ⟨σ, by
    intro u v
    obtain ⟨k, hk⟩ := finShift_isHamCycle L.length (e u) (e v)
    refine ⟨k, ?_⟩
    have hconj : ∀ m : ℕ, (σ^[m]) u = e.symm (((finShift L.length)^[m]) (e u)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
        simp [σ]
    rw [hconj k, hk, Equiv.symm_apply_apply]⟩

theorem cycleOfList_apply_getElem {α : Type*} [DecidableEq α] (L : List α)
    (hnodup : L.Nodup) (hmem : ∀ x : α, x ∈ L) (i : ℕ) (hi : i < L.length) :
    (cycleOfList L hnodup hmem).1 L[i] =
      L[(i + 1) % L.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)) := by
  simp [cycleOfList, listEquiv, finShift, List.Nodup.idxOf_getElem hnodup i hi]

theorem cycleOfList_adj_of_cyclicChain {α : Type*} [DecidableEq α] {R : α → α → Prop}
    (L : List α) (hnodup : L.Nodup) (hmem : ∀ x : α, x ∈ L)
    (hchain : IsCyclicChain R L) :
    ∀ u : α, R u ((cycleOfList L hnodup hmem).1 u) := by
  intro u
  have hi : L.idxOf u < L.length := List.idxOf_lt_length_iff.mpr (hmem u)
  have hu : L[L.idxOf u] = u := List.getElem_idxOf hi
  conv_lhs => rw [← hu]
  conv_rhs => rw [← hu]
  rw [cycleOfList_apply_getElem L hnodup hmem (L.idxOf u) hi]
  exact hchain (L.idxOf u) hi

/-! ### Section 2: Explicit Edge Representation of `fmptwGraph n` (`FEdge n`) -/

/-- The six unordered edges of `K₄` on `Bool × Bool`. -/
def pairCliqueEnd : Fin 6 → (Bool × Bool) × (Bool × Bool)
  | ⟨0, _⟩ => ((false, false), (false, true))
  | ⟨1, _⟩ => ((false, false), (true, false))
  | ⟨2, _⟩ => ((false, false), (true, true))
  | ⟨3, _⟩ => ((false, true), (true, false))
  | ⟨4, _⟩ => ((false, true), (true, true))
  | ⟨5, _⟩ => ((true, false), (true, true))

theorem pairCliqueEnd_ne (k : Fin 6) : (pairCliqueEnd k).1 ≠ (pairCliqueEnd k).2 := by
  fin_cases k <;> decide

theorem exists_pairCliqueEnd {ab cd : Bool × Bool} (hne : ab ≠ cd) :
    ∃ k : Fin 6, pairCliqueEnd k = (ab, cd) ∨ pairCliqueEnd k = (cd, ab) := by
  rcases ab with ⟨a, b⟩
  rcases cd with ⟨c, d⟩
  revert hne
  decide +revert

/-- Explicit edge index type of `fmptwGraph n`:
* `inl i`: the literal edge `{lit i false, lit i true}` (`n` edges);
* `inr (inl (p, a, b, side))`: conflict edge between `pair p (a, b)` and `lit p.1 (!a)` or
  `lit p.2 (!b)` (`8 C(n, 2)` edges);
* `inr (inr (p, k))`: the `k`-th edge of the `K₄` clique on pair `p` (`6 C(n, 2)` edges). -/
abbrev FEdge (n : ℕ) :=
  Fin n ⊕ ((PairIdx n × Bool × Bool × Bool) ⊕ (PairIdx n × Fin 6))

scoped instance instDecidableEqFEdge (n : ℕ) : DecidableEq (FEdge n) :=
  letI : DecidableEq ((PairIdx n × Bool × Bool × Bool) ⊕ (PairIdx n × Fin 6)) :=
    fun a b => instDecidableEqSum a b
  fun a b => instDecidableEqSum a b

/-- First endpoint of an edge of `fmptwGraph n`. -/
def edgeFst {n : ℕ} : FEdge n → FVert n
  | .inl i => lit i false
  | .inr (.inl (p, a, b, _)) => Sum.inr (p, (a, b))
  | .inr (.inr (p, k)) => Sum.inr (p, (pairCliqueEnd k).1)

/-- Second endpoint of an edge of `fmptwGraph n`. -/
def edgeSnd {n : ℕ} : FEdge n → FVert n
  | .inl i => lit i true
  | .inr (.inl (p, a, _, false)) => lit p.1.1 (!a)
  | .inr (.inl (p, _, b, true)) => lit p.1.2 (!b)
  | .inr (.inr (p, k)) => Sum.inr (p, (pairCliqueEnd k).2)

theorem edgeFst_ne_edgeSnd {n : ℕ} (e : FEdge n) : edgeFst e ≠ edgeSnd e := by
  rcases e with i | ⟨p, a, b, side⟩ | ⟨p, k⟩
  · simp [edgeFst, edgeSnd]
  · cases side <;> simp [edgeFst, edgeSnd]
  · simp only [edgeFst, edgeSnd, ne_eq, Sum.inr.injEq, Prod.mk.injEq, true_and]
    exact pairCliqueEnd_ne k

theorem fmptwAdj_of_edge {n : ℕ} (e : FEdge n) : fmptwAdj (edgeFst e) (edgeSnd e) := by
  rcases e with i | ⟨p, a, b, side⟩ | ⟨p, k⟩
  · simp [edgeFst, edgeSnd, fmptwAdj]
  · cases side <;> simp [edgeFst, edgeSnd, fmptwAdj]
  · exact ⟨rfl, pairCliqueEnd_ne k⟩

theorem fmptwAdj_iff_exists_edge {n : ℕ} (u v : FVert n) :
    fmptwAdj u v ↔
      ∃ e : FEdge n, (edgeFst e = u ∧ edgeSnd e = v) ∨ (edgeFst e = v ∧ edgeSnd e = u) := by
  constructor
  · intro h
    rcases u with ⟨i, b⟩ | ⟨p, a, b⟩ <;> rcases v with ⟨j, c⟩ | ⟨q, c, d⟩
    · simp only [fmptwAdj] at h
      obtain ⟨rfl, hne⟩ := h
      refine ⟨Sum.inl i, ?_⟩
      cases b <;> cases c <;> simp_all [edgeFst, edgeSnd]
    · simp only [fmptwAdj] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Sum.inr (Sum.inl (q, c, d, false)), Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨Sum.inr (Sum.inl (q, c, d, true)), Or.inr ⟨rfl, rfl⟩⟩
    · simp only [fmptwAdj] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Sum.inr (Sum.inl (p, a, b, false)), Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨Sum.inr (Sum.inl (p, a, b, true)), Or.inl ⟨rfl, rfl⟩⟩
    · simp only [fmptwAdj] at h
      obtain ⟨rfl, hne⟩ := h
      obtain ⟨k, hk | hk⟩ := exists_pairCliqueEnd hne
      · exact ⟨Sum.inr (Sum.inr (p, k)), Or.inl ⟨by simp [edgeFst, hk], by simp [edgeSnd, hk]⟩⟩
      · exact ⟨Sum.inr (Sum.inr (p, k)), Or.inr ⟨by simp [edgeFst, hk], by simp [edgeSnd, hk]⟩⟩
  · rintro ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact fmptwAdj_of_edge e
    · exact fmptwAdj_symm (fmptwAdj_of_edge e)

private theorem two_mul_card_pairIdx_add_eq (n : ℕ) :
    2 * Fintype.card (PairIdx n) + n = n ^ 2 := by
  have h := card_fVert n
  simp only [FVert, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h
  omega

/-- [PROVED] `G_n` has exactly `7 n² - 6 n` edges (`Fintype.card (FEdge n) + 6 n = 7 n²`). -/
theorem card_fEdge (n : ℕ) : Fintype.card (FEdge n) + 6 * n = 7 * n ^ 2 := by
  have h := two_mul_card_pairIdx_add_eq n
  simp only [FEdge, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

/-- Edges of `G_n` incident to a vertex `v`. -/
abbrev IncVert (n : ℕ) (v : FVert n) := { e : FEdge n // edgeFst e = v ∨ edgeSnd e = v }

/-- Degree of `v` in `G_n` (number of incident edges in `FEdge n`). -/
def fDeg (n : ℕ) (v : FVert n) : ℕ := Fintype.card (IncVert n v)

/-- Enumeration of edges incident to `v`. -/
noncomputable def incEquiv (n : ℕ) (v : FVert n) : Fin (fDeg n v) ≃ IncVert n v :=
  (Fintype.equivFin (IncVert n v)).symm

/-- The `k`-th edge incident to `v`. -/
noncomputable def incEdge (n : ℕ) (v : FVert n) (k : Fin (fDeg n v)) : FEdge n :=
  (incEquiv n v k).1

theorem incEdge_mem (n : ℕ) (v : FVert n) (k : Fin (fDeg n v)) :
    edgeFst (incEdge n v k) = v ∨ edgeSnd (incEdge n v k) = v :=
  (incEquiv n v k).2

theorem incEdge_injective (n : ℕ) (v : FVert n) : Function.Injective (incEdge n v) := by
  intro k₁ k₂ h
  apply (incEquiv n v).injective
  exact Subtype.ext h

/-- Handshaking identity: the sum of degrees equals `2 |FEdge n|`. -/
theorem sum_fDeg (n : ℕ) : ∑ v : FVert n, fDeg n v = 2 * Fintype.card (FEdge n) := by
  have hL : ∑ v : FVert n, fDeg n v =
      @Fintype.card (Σ v : FVert n, IncVert n v) Sigma.instFintype :=
    (Fintype.card_sigma (α := IncVert n)).symm
  rw [hL]
  let φ : (Σ v : FVert n, IncVert n v) ≃ Bool × FEdge n :=
    { toFun := fun ⟨v, ⟨e, _⟩⟩ => (decide (edgeSnd e = v), e)
      invFun := fun ⟨b, e⟩ =>
        if b then ⟨edgeSnd e, ⟨e, Or.inr rfl⟩⟩ else ⟨edgeFst e, ⟨e, Or.inl rfl⟩⟩
      left_inv := by
        rintro ⟨v, ⟨e, h | h⟩⟩
        · have hne : edgeSnd e ≠ v := by rw [← h]; exact (edgeFst_ne_edgeSnd e).symm
          simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
          refine Sigma.ext h ?_
          subst h
          rfl
        · simp only [decide_eq_true h, ↓reduceIte]
          refine Sigma.ext h ?_
          subst h
          rfl
      right_inv := by
        rintro ⟨b, e⟩
        cases b
        · have hne : edgeSnd e ≠ edgeFst e := (edgeFst_ne_edgeSnd e).symm
          simp [hne]
        · simp }
  rw [@Fintype.card_congr _ _ Sigma.instFintype _ φ, Fintype.card_prod, Fintype.card_bool]

/-! ### Section 3: The Karp-Buffer Directed Rail Graph `D_n` (`ATSP`) -/

/-- Vertex type of the directed reduction graph `D_n`:
* `inl j` (`j : Fin 3`): three anchor vertices closing the rail ring;
* `inr (inl ⟨v, t⟩)`: the `t`-th vertex (`0 ≤ t ≤ 3 d(v) + 2`) on rail `v`;
* `inr (inr e)`: the conflict vertex `w_e` for edge `e : FEdge n`. -/
abbrev ATSPVert (n : ℕ) :=
  Fin 3 ⊕ ((Σ v : FVert n, Fin (3 * fDeg n v + 3)) ⊕ FEdge n)

scoped instance instDecidableEqATSPVert (n : ℕ) : DecidableEq (ATSPVert n) :=
  letI : DecidableEq (Σ v : FVert n, Fin (3 * fDeg n v + 3)) :=
    fun a b => a.instDecidableEqSigma b
  letI : DecidableEq ((Σ v : FVert n, Fin (3 * fDeg n v + 3)) ⊕ FEdge n) :=
    fun a b => instDecidableEqSum a b
  fun a b => instDecidableEqSum a b

/-- Anchor vertex `j ∈ {0, 1, 2}` of `D_n`. -/
abbrev ancV {n : ℕ} (j : Fin 3) : ATSPVert n := Sum.inl j

/-- Vertex `t` on rail `v` of `D_n`. -/
abbrev railV {n : ℕ} (v : FVert n) (t : Fin (3 * fDeg n v + 3)) : ATSPVert n :=
  Sum.inr (Sum.inl ⟨v, t⟩)

/-- Conflict vertex `w_e` of `D_n` for edge `e : FEdge n`. -/
abbrev conflictV {n : ℕ} (e : FEdge n) : ATSPVert n := Sum.inr (Sum.inr e)

/-- [PROVED] Exact vertex count of `D_n`: `|V(D_n)| = 55 n² - 42 n + 3`. -/
theorem card_atspVert (n : ℕ) :
    Fintype.card (ATSPVert n) + 42 * n = 55 * n ^ 2 + 3 := by
  have hv := card_fVert n
  have he := card_fEdge n
  have hd := sum_fDeg n
  change Fintype.card (Fin 3 ⊕ ((Σ v : FVert n, Fin (3 * fDeg n v + 3)) ⊕ FEdge n)) + 42 * n =
    55 * n ^ 2 + 3
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
  have hsum : ∑ v : FVert n, Fintype.card (Fin (3 * fDeg n v + 3)) =
      3 * (∑ v : FVert n, fDeg n v) + 3 * Fintype.card (FVert n) := by
    simp only [Fintype.card_fin]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_comm (Fintype.card (FVert n)) 3]
  rw [hsum, hd, hv]
  omega

theorem three_le_card_atspVert (n : ℕ) : 3 ≤ Fintype.card (ATSPVert n) := by
  have h := card_atspVert n
  rcases n with _ | n
  · omega
  · have hsq : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
    omega

/-- Endpoints `0` and `3 d(v) + 2` of rail `v`, where inter-rail ring edges attach. -/
def isRailEnd {n : ℕ} (v : FVert n) (t : Fin (3 * fDeg n v + 3)) : Prop :=
  t.1 = 0 ∨ t.1 = 3 * fDeg n v + 2

instance {n : ℕ} (v : FVert n) (t : Fin (3 * fDeg n v + 3)) : Decidable (isRailEnd v t) :=
  inferInstanceAs (Decidable (t.1 = 0 ∨ t.1 = 3 * fDeg n v + 2))

/-- Directed adjacency relation of the Karp-buffer rail graph `D_n`. -/
noncomputable def atspAdj (n : ℕ) : ATSPVert n → ATSPVert n → Prop
  | .inl i, .inl j =>
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (n = 0 ∧ i = 2 ∧ j = 0)
  | .inl i, .inr (.inl ⟨v, t⟩) =>
      0 < n ∧ i = 2 ∧ (fvEquiv n v).1 = 0 ∧ isRailEnd v t
  | .inr (.inl ⟨v, t⟩), .inl j =>
      0 < n ∧ j = 0 ∧ (fvEquiv n v).1 + 1 = 2 * n ^ 2 ∧ isRailEnd v t
  | .inr (.inl ⟨u, t₁⟩), .inr (.inl ⟨v, t₂⟩) =>
      (u = v ∧ (t₁.1 + 1 = t₂.1 ∨ t₂.1 + 1 = t₁.1)) ∨
      ((fvEquiv n u).1 + 1 = (fvEquiv n v).1 ∧ isRailEnd u t₁ ∧ isRailEnd v t₂)
  | .inr (.inl ⟨v, t⟩), .inr (.inr e) =>
      ∃ k : Fin (fDeg n v), t.1 = 3 * k.1 + 2 ∧ incEdge n v k = e
  | .inr (.inr e), .inr (.inl ⟨v, t⟩) =>
      ∃ k : Fin (fDeg n v), t.1 = 3 * k.1 + 3 ∧ incEdge n v k = e
  | _, _ => False

theorem atspAdj_irrefl (n : ℕ) (u : ATSPVert n) : ¬ atspAdj n u u := by
  rcases u with i | ⟨v, t⟩ | e
  · simp only [atspAdj]
    fin_cases i <;> simp
  · simp only [atspAdj]
    rintro (⟨_, h | h⟩ | ⟨h, _, _⟩) <;> omega
  · simp [atspAdj]

/-- The single directed indicator edge `railV v 1 → railV v 0` detecting `v ∈ S`. -/
def inDirEdge (n : ℕ) (v : FVert n) : DirEdge (ATSPVert n) :=
  ⟨(railV v ⟨1, by omega⟩, railV v ⟨0, by omega⟩), by
    intro h
    have hfin := congrArg (fun x : ATSPVert n => match x with
      | .inr (.inl ⟨_, t⟩) => t.1
      | _ => 0) h
    simp at hfin⟩

theorem inDirEdge_injective (n : ℕ) : Function.Injective (inDirEdge n) := by
  intro v₁ v₂ h
  have h1 := congrArg (fun e : DirEdge (ATSPVert n) => e.1.1) h
  simp only [inDirEdge, Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.inj_iff] at h1
  exact h1.1

theorem atspAdj_inDirEdge (n : ℕ) (v : FVert n) :
    atspAdj n (inDirEdge n v).1.1 (inDirEdge n v).1.2 := by
  exact Or.inl ⟨rfl, Or.inr rfl⟩

/-! #### Soundness of `D_n`: Every Hamiltonian Cycle of `D_n` Induces a Stable Set of `G_n` -/

/-- Out-neighbors of a buffer vertex `railV v (3k + 1)` are solely `3k` and `3k + 2`. -/
private theorem atspAdj_from_buf {n : ℕ} (v : FVert n) (k : ℕ) (hk : k ≤ fDeg n v)
    {w : ATSPVert n} (hadj : atspAdj n (railV v ⟨3 * k + 1, by omega⟩) w) :
    w = railV v ⟨3 * k, by omega⟩ ∨ w = railV v ⟨3 * k + 2, by omega⟩ := by
  rcases w with j | ⟨v', t'⟩ | e
  · simp only [atspAdj, isRailEnd] at hadj
    omega
  · simp only [atspAdj] at hadj
    rcases hadj with ⟨rfl, h | h⟩ | ⟨_, hend, _⟩
    · exact Or.inr (congrArg (railV v) (Fin.ext (show t'.1 = 3 * k + 2 by omega)))
    · exact Or.inl (congrArg (railV v) (Fin.ext (show t'.1 = 3 * k by omega)))
    · simp only [isRailEnd] at hend; omega
  · simp only [atspAdj] at hadj
    obtain ⟨k', hk', _⟩ := hadj
    omega

/-- In-neighbors of a buffer vertex `railV v (3k + 1)` are solely `3k` and `3k + 2`. -/
private theorem atspAdj_to_buf {n : ℕ} (v : FVert n) (k : ℕ) (hk : k ≤ fDeg n v)
    {u : ATSPVert n} (hadj : atspAdj n u (railV v ⟨3 * k + 1, by omega⟩)) :
    u = railV v ⟨3 * k, by omega⟩ ∨ u = railV v ⟨3 * k + 2, by omega⟩ := by
  rcases u with i | ⟨v', t'⟩ | e
  · simp only [atspAdj, isRailEnd] at hadj
    omega
  · simp only [atspAdj] at hadj
    rcases hadj with ⟨rfl, h | h⟩ | ⟨_, _, hend⟩
    · exact Or.inl (congrArg (railV v') (Fin.ext (show t'.1 = 3 * k by omega)))
    · exact Or.inr (congrArg (railV v') (Fin.ext (show t'.1 = 3 * k + 2 by omega)))
    · simp only [isRailEnd] at hend; omega
  · simp only [atspAdj] at hadj
    obtain ⟨k', hk', _⟩ := hadj
    omega

/-- In-neighbors of a slot vertex `a_k = railV v (3k + 2)` (`k < d(v)`) are solely `3k + 1` and
`3k + 3`. -/
private theorem atspAdj_to_slotA {n : ℕ} (v : FVert n) (k : ℕ) (hk : k < fDeg n v)
    {u : ATSPVert n} (hadj : atspAdj n u (railV v ⟨3 * k + 2, by omega⟩)) :
    u = railV v ⟨3 * k + 1, by omega⟩ ∨ u = railV v ⟨3 * k + 3, by omega⟩ := by
  rcases u with i | ⟨v', t'⟩ | e
  · simp only [atspAdj, isRailEnd] at hadj
    omega
  · simp only [atspAdj] at hadj
    rcases hadj with ⟨rfl, h | h⟩ | ⟨_, _, hend⟩
    · exact Or.inl (congrArg (railV v') (Fin.ext (show t'.1 = 3 * k + 1 by omega)))
    · exact Or.inr (congrArg (railV v') (Fin.ext (show t'.1 = 3 * k + 3 by omega)))
    · simp only [isRailEnd] at hend; omega
  · simp only [atspAdj] at hadj
    obtain ⟨k', hk', _⟩ := hadj
    omega

/-- Inductive rail-direction propagation: if buffer `k` steps left (`3k + 1 → 3k`), then
`a_k` steps left (`3k + 2 → 3k + 1`) and buffer `k + 1` also steps left (`3k + 4 → 3k + 3`). -/
private theorem rail_left_step {n : ℕ} {σ : DirHamTour (ATSPVert n)}
    (hsub : ∀ u, atspAdj n u (σ.1 u)) (v : FVert n) (k : ℕ) (hk : k < fDeg n v)
    (hleft : σ.1 (railV v ⟨3 * k + 1, by omega⟩) = railV v ⟨3 * k, by omega⟩) :
    σ.1 (railV v ⟨3 * k + 2, by omega⟩) = railV v ⟨3 * k + 1, by omega⟩ ∧
    σ.1 (railV v ⟨3 * k + 4, by omega⟩) = railV v ⟨3 * k + 3, by omega⟩ := by
  have hsq := σ.2.sq_ne_self (three_le_card_atspVert n)
  -- Step 1: preimage of `buf_k = 3k + 1` must be `a_k = 3k + 2`.
  let bufK : ATSPVert n := railV v ⟨3 * k + 1, by omega⟩
  let preBuf : ATSPVert n := σ.1⁻¹ bufK
  have hpreBuf_eq : σ.1 preBuf = bufK := Equiv.apply_symm_apply σ.1 bufK
  have hpreBuf_adj : atspAdj n preBuf bufK := hpreBuf_eq ▸ hsub preBuf
  have hA_to_buf : σ.1 (railV v ⟨3 * k + 2, by omega⟩) = bufK := by
    rcases atspAdj_to_buf v k (Nat.le_of_lt hk) hpreBuf_adj with h | h
    · exfalso
      have h2 : σ.1 (σ.1 bufK) = bufK := by rw [hleft, ← h, hpreBuf_eq]
      exact hsq bufK h2
    · rw [← h, hpreBuf_eq]
  -- Step 2: preimage of `a_k = 3k + 2` must be `b_k = 3k + 3`.
  let slotA : ATSPVert n := railV v ⟨3 * k + 2, by omega⟩
  let preA : ATSPVert n := σ.1⁻¹ slotA
  have hpreA_eq : σ.1 preA = slotA := Equiv.apply_symm_apply σ.1 slotA
  have hpreA_adj : atspAdj n preA slotA := hpreA_eq ▸ hsub preA
  have hB_to_A : σ.1 (railV v ⟨3 * k + 3, by omega⟩) = slotA := by
    rcases atspAdj_to_slotA v k hk hpreA_adj with h | h
    · exfalso
      have heq : railV v ⟨3 * k, by omega⟩ = slotA := by
        rw [← hleft, ← h, hpreA_eq]
      have hidx : 3 * k = 3 * k + 2 := congrArg (fun x : ATSPVert n => match x with
        | .inr (.inl ⟨_, t⟩) => t.1
        | _ => 0) heq
      omega
    · rw [← h, hpreA_eq]
  -- Step 3: `buf_{k+1} = 3k + 4` must step left to `b_k = 3k + 3`.
  let bufNext : ATSPVert n := railV v ⟨3 * (k + 1) + 1, by omega⟩
  have hbufNext_adj : atspAdj n bufNext (σ.1 bufNext) := hsub bufNext
  have hnextLeft : σ.1 bufNext = railV v ⟨3 * (k + 1), by omega⟩ := by
    rcases atspAdj_from_buf v (k + 1) (by omega) hbufNext_adj with h | h
    · exact h
    · exfalso
      let preNext : ATSPVert n := σ.1⁻¹ bufNext
      have hpreNext_eq : σ.1 preNext = bufNext := Equiv.apply_symm_apply σ.1 bufNext
      have hpreNext_adj : atspAdj n preNext bufNext := hpreNext_eq ▸ hsub preNext
      rcases atspAdj_to_buf v (k + 1) (by omega) hpreNext_adj with h' | h'
      · have hB_eq : σ.1 (railV v ⟨3 * k + 3, by omega⟩) = bufNext := by
          have : railV v ⟨3 * k + 3, by omega⟩ = preNext :=
            (congrArg (railV v) (Fin.ext (show 3 * k + 3 = 3 * (k + 1) by omega))).trans h'.symm
          rw [this, hpreNext_eq]
        have hcontr : slotA = bufNext := hB_to_A.symm.trans hB_eq
        have hidx : 3 * k + 2 = 3 * (k + 1) + 1 := congrArg (fun x : ATSPVert n => match x with
          | .inr (.inl ⟨_, t⟩) => t.1
          | _ => 0) hcontr
        omega
      · have h2 : σ.1 (σ.1 bufNext) = bufNext := by rw [h, ← h', hpreNext_eq]
        exact hsq bufNext h2
  refine ⟨hA_to_buf, ?_⟩
  have h1 : railV v ⟨3 * k + 4, by omega⟩ = bufNext :=
    congrArg (railV v) (Fin.ext (show 3 * k + 4 = 3 * (k + 1) + 1 by omega))
  have h2 : railV v ⟨3 * (k + 1), by omega⟩ = railV v ⟨3 * k + 3, by omega⟩ :=
    congrArg (railV v) (Fin.ext (show 3 * (k + 1) = 3 * k + 3 by omega))
  rw [h1, hnextLeft, h2]

private theorem rail_left_all {n : ℕ} {σ : DirHamTour (ATSPVert n)}
    (hsub : ∀ u, atspAdj n u (σ.1 u)) (v : FVert n)
    (h0 : σ.1 (railV v ⟨1, by omega⟩) = railV v ⟨0, by omega⟩) :
    ∀ k : ℕ, (hk : k ≤ fDeg n v) →
      σ.1 (railV v ⟨3 * k + 1, by omega⟩) = railV v ⟨3 * k, by omega⟩ := by
  intro k
  induction k with
  | zero => intro _; exact h0
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    have hstep := (rail_left_step hsub v k (by omega) hprev).2
    have h1 : railV v ⟨3 * (k + 1) + 1, by omega⟩ = railV v ⟨3 * k + 4, by omega⟩ :=
      congrArg (railV v) (Fin.ext (show 3 * (k + 1) + 1 = 3 * k + 4 by omega))
    have h2 : railV v ⟨3 * (k + 1), by omega⟩ = railV v ⟨3 * k + 3, by omega⟩ :=
      congrArg (railV v) (Fin.ext (show 3 * (k + 1) = 3 * k + 3 by omega))
    rw [h1, h2]
    exact hstep

/-- The vertex subset of `G_n` selected by a directed tour `σ` of `K_{V(D_n)}`. -/
noncomputable def atspSelectedSet (n : ℕ) (σ : DirHamTour (ATSPVert n)) : Finset (FVert n) :=
  Finset.univ.filter fun v => σ.1 (inDirEdge n v).1.1 = (inDirEdge n v).1.2

private theorem not_both_edge_endpoints_selected {n : ℕ} {σ : DirHamTour (ATSPVert n)}
    (hsub : ∀ u, atspAdj n u (σ.1 u)) (e : FEdge n)
    (h1 : edgeFst e ∈ atspSelectedSet n σ) (h2 : edgeSnd e ∈ atspSelectedSet n σ) : False := by
  let pre := σ.1⁻¹ (conflictV e)
  have hpre_eq : σ.1 pre = conflictV e := Equiv.apply_symm_apply σ.1 (conflictV e)
  have hpre_adj : atspAdj n pre (conflictV e) := hpre_eq ▸ hsub pre
  rcases pre with i | ⟨w, t⟩ | e'
  · simp [atspAdj] at hpre_adj
  · simp only [atspAdj] at hpre_adj
    obtain ⟨k, ht, hinc⟩ := hpre_adj
    have hw_mem : w ∈ atspSelectedSet n σ := by
      rcases incEdge_mem n w k with hw | hw
      · rw [hinc] at hw; exact hw ▸ h1
      · rw [hinc] at hw; exact hw ▸ h2
    simp only [atspSelectedSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw_mem
    have hleftK := rail_left_all hsub w hw_mem k.1 (Nat.le_of_lt k.2)
    have hA := (rail_left_step hsub w k.1 k.2 hleftK).1
    have hteq : t = ⟨3 * k.1 + 2, by omega⟩ := Fin.ext ht
    have hpre_eq' : σ.1 (railV w ⟨3 * k.1 + 2, by omega⟩) = conflictV e := by
      rw [← hteq]
      exact hpre_eq
    rw [hA] at hpre_eq'
    have hcon := Sum.inr.inj hpre_eq'
    cases hcon
  · simp [atspAdj] at hpre_adj

/-- [PROVED] **Soundness of the Karp-buffer rail reduction**: every directed Hamiltonian cycle `σ`
staying inside `D_n` selects a stable set of `fmptwGraph n`. -/
theorem atsp_tour_induces_stable {n : ℕ} {σ : DirHamTour (ATSPVert n)}
    (hsub : ∀ u, atspAdj n u (σ.1 u)) :
    IsStable (atspSelectedSet n σ) := by
  intro u hu v hv hadj
  obtain ⟨e, ⟨hfst, hsnd⟩ | ⟨hfst, hsnd⟩⟩ := (fmptwAdj_iff_exists_edge u v).mp hadj
  · exact not_both_edge_endpoints_selected hsub e (hfst.symm ▸ hu) (hsnd.symm ▸ hv)
  · exact not_both_edge_endpoints_selected hsub e (hfst.symm ▸ hv) (hsnd.symm ▸ hu)

/-! #### Completeness of `D_n`: Every Stable Set of `G_n` Lifts to a Hamiltonian Cycle of `D_n` -/

/-- For a stable set `S`, assign every edge `e : FEdge n` to an endpoint outside `S`. -/
def edgeOwner {n : ℕ} (S : Finset (FVert n)) (e : FEdge n) : FVert n :=
  if edgeFst e ∉ S then edgeFst e else edgeSnd e

theorem edgeOwner_not_mem {n : ℕ} {S : Finset (FVert n)} (hS : IsStable S) (e : FEdge n) :
    edgeOwner S e ∉ S := by
  unfold edgeOwner
  by_cases h : edgeFst e ∉ S
  · rw [if_pos h]; exact h
  · rw [if_neg h]
    have hmem : edgeFst e ∈ S := Classical.byContradiction h
    intro h2
    exact hS _ hmem _ h2 (fmptwAdj_of_edge e)

theorem edgeOwner_incident {n : ℕ} (S : Finset (FVert n)) (e : FEdge n) :
    edgeFst e = edgeOwner S e ∨ edgeSnd e = edgeOwner S e := by
  unfold edgeOwner
  by_cases h : edgeFst e ∉ S
  · rw [if_pos h]; exact Or.inl rfl
  · rw [if_neg h]; exact Or.inr rfl

/-- Vertices visited in slot `k` of a right-going rail `v ∉ S`. -/
noncomputable def slotChunk (n : ℕ) (S : Finset (FVert n)) (v : FVert n)
    (k : Fin (fDeg n v)) : List (ATSPVert n) :=
  if edgeOwner S (incEdge n v k) = v then
    [railV v ⟨3 * k.1 + 2, by omega⟩, conflictV (incEdge n v k),
      railV v ⟨3 * k.1 + 3, by omega⟩, railV v ⟨3 * k.1 + 4, by omega⟩]
  else
    [railV v ⟨3 * k.1 + 2, by omega⟩,
      railV v ⟨3 * k.1 + 3, by omega⟩, railV v ⟨3 * k.1 + 4, by omega⟩]

private theorem slotChunk_ne_nil (n : ℕ) (S : Finset (FVert n)) (v : FVert n)
    (k : Fin (fDeg n v)) : slotChunk n S v k ≠ [] := by
  unfold slotChunk
  split_ifs <;> simp

private theorem slotChunk_head (n : ℕ) (S : Finset (FVert n)) (v : FVert n)
    (k : Fin (fDeg n v)) :
    (slotChunk n S v k).head (slotChunk_ne_nil n S v k) = railV v ⟨3 * k.1 + 2, by omega⟩ := by
  unfold slotChunk
  split_ifs <;> rfl

private theorem slotChunk_getLast (n : ℕ) (S : Finset (FVert n)) (v : FVert n)
    (k : Fin (fDeg n v)) :
    (slotChunk n S v k).getLast (slotChunk_ne_nil n S v k) =
      railV v ⟨3 * k.1 + 4, by omega⟩ := by
  unfold slotChunk
  split_ifs <;> rfl

private theorem slotChunk_isPathChain (n : ℕ) (S : Finset (FVert n)) (v : FVert n)
    (k : Fin (fDeg n v)) : IsPathChain (atspAdj n) (slotChunk n S v k) := by
  unfold slotChunk
  split_ifs
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    match i with
    | 0 => exact ⟨k, rfl, rfl⟩
    | 1 => exact ⟨k, rfl, rfl⟩
    | 2 => exact Or.inl ⟨rfl, Or.inl rfl⟩
    | i + 3 => omega
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    match i with
    | 0 => exact Or.inl ⟨rfl, Or.inl rfl⟩
    | 1 => exact Or.inl ⟨rfl, Or.inl rfl⟩
    | i + 2 => omega

private theorem slotChunk_nodup (n : ℕ) (S : Finset (FVert n)) (v : FVert n)
    (k : Fin (fDeg n v)) : (slotChunk n S v k).Nodup := by
  unfold slotChunk
  split_ifs <;> simp [Fin.ext_iff]

private theorem mem_slotChunk_iff (n : ℕ) (S : Finset (FVert n)) (v : FVert n)
    (k : Fin (fDeg n v)) (x : ATSPVert n) :
    x ∈ slotChunk n S v k ↔
      x = railV v ⟨3 * k.1 + 2, by omega⟩ ∨
      x = railV v ⟨3 * k.1 + 3, by omega⟩ ∨
      x = railV v ⟨3 * k.1 + 4, by omega⟩ ∨
      (edgeOwner S (incEdge n v k) = v ∧ x = conflictV (incEdge n v k)) := by
  unfold slotChunk
  split_ifs with h
  · simp [h]; tauto
  · simp [h]

/-- Generic path-chain lemma for flattening a `List.finRange m` of nonempty chunks whose adjacent
endpoints bridge. -/
private theorem isPathChain_flatMap_finRange {α : Type*} {R : α → α → Prop}
    {m : ℕ} (f : Fin m → List α)
    (hne : ∀ i, f i ≠ [])
    (hpath : ∀ i, IsPathChain R (f i))
    (hbridge : ∀ (i : ℕ) (hi : i + 1 < m),
      R ((f ⟨i, by omega⟩).getLast (hne _)) ((f ⟨i + 1, hi⟩).head (hne _))) :
    IsPathChain R ((List.finRange m).flatMap f) := by
  suffices h : ∀ (k : ℕ) (hk : k ≤ m),
      IsPathChain R (((List.finRange m).take k).flatMap f) ∧
      (∀ _hpos : 0 < k, ∃ hnn : (((List.finRange m).take k).flatMap f) ≠ [],
        (((List.finRange m).take k).flatMap f).getLast hnn =
          (f ⟨k - 1, by omega⟩).getLast (hne _)) by
    have htakeM : (List.finRange m).take m = List.finRange m := List.take_of_length_le (by simp)
    rw [← htakeM]
    exact (h m le_rfl).1
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun i hi => by simp at hi, fun h0 => by omega⟩
  | succ k ih =>
    intro hk
    obtain ⟨ihPath, ihLast⟩ := ih (by omega)
    have htake : (List.finRange m).take (k + 1) =
        (List.finRange m).take k ++ [⟨k, by omega⟩] := by
      rw [List.take_add_one]
      have hlen : k < (List.finRange m).length := by simp; omega
      rw [List.getElem?_eq_getElem hlen]
      simp
    rw [htake, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp only [List.take_zero, List.flatMap_nil, List.nil_append]
      exact ⟨hpath ⟨0, hk⟩, fun _ => ⟨hne ⟨0, hk⟩, by simp⟩⟩
    · obtain ⟨hnn, hlast⟩ := ihLast hkpos
      have hbr : R ((((List.finRange m).take k).flatMap f).getLast hnn)
          ((f ⟨k, hk⟩).head (hne _)) := by
        rw [hlast]
        have hkm : k - 1 + 1 = k := by omega
        have h1 := hbridge (k - 1) (by omega)
        have hfin : (⟨k - 1 + 1, by omega⟩ : Fin m) = ⟨k, hk⟩ := Fin.ext hkm
        rwa [hfin] at h1
      have hp := isPathChain_append hnn (hne ⟨k, hk⟩) ihPath (hpath ⟨k, hk⟩) hbr
      refine ⟨hp, fun _ => ?_⟩
      have hnn' : (((List.finRange m).take k).flatMap f ++ f ⟨k, hk⟩) ≠ [] :=
        List.append_ne_nil_of_right_ne_nil _ (hne ⟨k, hk⟩)
      refine ⟨hnn', ?_⟩
      exact List.getLast_append_of_ne_nil _ (hne ⟨k, hk⟩)

private theorem flatMap_finRange_head {α : Type*} {m : ℕ} (hm : 0 < m)
    (f : Fin m → List α) (hne : ∀ i, f i ≠ []) :
    ∃ hnn : ((List.finRange m).flatMap f) ≠ [],
      ((List.finRange m).flatMap f).head hnn = (f ⟨0, hm⟩).head (hne _) := by
  have hcons : List.finRange m = ⟨0, hm⟩ :: (List.finRange m).tail := by
    cases h : List.finRange m with
    | nil =>
      have := congrArg List.length h
      simp at this
      omega
    | cons a l =>
      have ha : a = ⟨0, hm⟩ := by
        have h0 : (List.finRange m)[0]'(by simp; omega) = a := by simp [h]
        simpa using h0.symm
      simp [ha]
  have hflat : (List.finRange m).flatMap f = f ⟨0, hm⟩ ++ (List.finRange m).tail.flatMap f := by
    conv_lhs => rw [hcons]
    rfl
  have hnn : ((List.finRange m).flatMap f) ≠ [] := by
    rw [hflat]
    exact List.append_ne_nil_of_left_ne_nil (hne ⟨0, hm⟩) _
  refine ⟨hnn, ?_⟩
  have hnn' : f ⟨0, hm⟩ ++ (List.finRange m).tail.flatMap f ≠ [] := hflat ▸ hnn
  have h1 : ((List.finRange m).flatMap f).head hnn =
      (f ⟨0, hm⟩ ++ (List.finRange m).tail.flatMap f).head hnn' := by
    simp [List.head_eq_getElem_zero, hflat]
  rw [h1]
  exact List.head_append_of_ne_nil (hne ⟨0, hm⟩)

private theorem flatMap_finRange_getLast {α : Type*} {m : ℕ} (hm : 0 < m)
    (f : Fin m → List α) (hne : ∀ i, f i ≠ []) :
    ∃ hnn : ((List.finRange m).flatMap f) ≠ [],
      ((List.finRange m).flatMap f).getLast hnn = (f ⟨m - 1, by omega⟩).getLast (hne _) := by
  have htake : List.finRange m = (List.finRange m).take (m - 1) ++ [⟨m - 1, by omega⟩] := by
    have h1 : (List.finRange m).take m = List.finRange m := List.take_of_length_le (by simp)
    have h2 : (List.finRange m).take m = (List.finRange m).take ((m - 1) + 1) :=
      congrArg (fun k => (List.finRange m).take k) (by omega)
    rw [← h1, h2, List.take_add_one]
    have hlen : m - 1 < (List.finRange m).length := by simp; omega
    rw [List.getElem?_eq_getElem hlen]
    simp
  have hflat : (List.finRange m).flatMap f =
      ((List.finRange m).take (m - 1)).flatMap f ++ f ⟨m - 1, by omega⟩ := by
    conv_lhs => rw [htake]
    rw [List.flatMap_append, List.flatMap_singleton]
  have hnn : ((List.finRange m).flatMap f) ≠ [] := by
    rw [hflat]
    exact List.append_ne_nil_of_right_ne_nil _ (hne ⟨m - 1, by omega⟩)
  refine ⟨hnn, ?_⟩
  have hnn' : ((List.finRange m).take (m - 1)).flatMap f ++ f ⟨m - 1, by omega⟩ ≠ [] :=
    hflat ▸ hnn
  have h1 : ((List.finRange m).flatMap f).getLast hnn =
      (((List.finRange m).take (m - 1)).flatMap f ++ f ⟨m - 1, by omega⟩).getLast hnn' := by
    simp [List.getLast_eq_getElem, hflat]
  rw [h1]
  exact List.getLast_append_of_ne_nil _ (hne ⟨m - 1, by omega⟩)

/-- Vertices visited along rail `v` for a stable set `S`. -/
noncomputable def railChunk (n : ℕ) (S : Finset (FVert n)) (v : FVert n) : List (ATSPVert n) :=
  if v ∈ S then
    (List.finRange (3 * fDeg n v + 3)).reverse.map (railV v)
  else
    [railV v ⟨0, by omega⟩, railV v ⟨1, by omega⟩] ++
      (List.finRange (fDeg n v)).flatMap (slotChunk n S v) ++
      [railV v ⟨3 * fDeg n v + 2, by omega⟩]

private theorem railChunk_ne_nil (n : ℕ) (S : Finset (FVert n)) (v : FVert n) :
    railChunk n S v ≠ [] := by
  unfold railChunk
  split_ifs
  · intro h
    have hlen := congrArg List.length h
    simp at hlen
  · simp

private theorem railChunk_head_isRailEnd (n : ℕ) (S : Finset (FVert n)) (v : FVert n) :
    ∃ t : Fin (3 * fDeg n v + 3),
      (railChunk n S v).head (railChunk_ne_nil n S v) = railV v t ∧ isRailEnd v t := by
  unfold railChunk
  split_ifs
  · refine ⟨⟨3 * fDeg n v + 2, by omega⟩, ?_, Or.inr rfl⟩
    rw [List.head_eq_getElem_zero]
    simp [List.getElem_reverse]
  · refine ⟨⟨0, by omega⟩, ?_, Or.inl rfl⟩
    rfl

private theorem railChunk_getLast_isRailEnd (n : ℕ) (S : Finset (FVert n)) (v : FVert n) :
    ∃ t : Fin (3 * fDeg n v + 3),
      (railChunk n S v).getLast (railChunk_ne_nil n S v) = railV v t ∧ isRailEnd v t := by
  unfold railChunk
  split_ifs
  · refine ⟨⟨0, by omega⟩, ?_, Or.inl rfl⟩
    rw [List.getLast_eq_getElem]
    simp [List.getElem_reverse]
  · refine ⟨⟨3 * fDeg n v + 2, by omega⟩, ?_, Or.inr rfl⟩
    simp

private theorem railChunk_isPathChain (n : ℕ) (S : Finset (FVert n)) (v : FVert n) :
    IsPathChain (atspAdj n) (railChunk n S v) := by
  unfold railChunk
  split_ifs
  · intro i hi
    simp only [List.length_map, List.length_reverse, List.length_finRange] at hi
    simp only [List.getElem_map, List.getElem_reverse, List.length_finRange, List.getElem_finRange]
    exact Or.inl ⟨rfl, Or.inr (by simp only [Fin.val_cast]; omega)⟩
  · have hp01 : IsPathChain (atspAdj n)
        [railV v ⟨0, by omega⟩, railV v ⟨1, by omega⟩] := by
      intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      match i with
      | 0 => exact Or.inl ⟨rfl, Or.inl rfl⟩
      | i + 1 => omega
    have hplast : IsPathChain (atspAdj n) [railV v ⟨3 * fDeg n v + 2, by omega⟩] := by
      intro i hi; simp at hi
    rcases Nat.eq_zero_or_pos (fDeg n v) with hd0 | hdpos
    · have hnil : (List.finRange (fDeg n v)).flatMap (slotChunk n S v) = [] :=
        List.flatMap_eq_nil_iff.mpr fun k _ => absurd k.2 (by omega)
      rw [hnil, List.append_nil]
      refine isPathChain_append (by simp) (by simp) hp01 hplast ?_
      exact Or.inl ⟨rfl, Or.inl (by dsimp only; omega)⟩
    · have hmid := isPathChain_flatMap_finRange (slotChunk n S v)
        (slotChunk_ne_nil n S v) (slotChunk_isPathChain n S v) (fun i hi => by
          rw [slotChunk_getLast, slotChunk_head]
          exact Or.inl ⟨rfl, Or.inl (by dsimp only; omega)⟩)
      obtain ⟨hnnMid, hheadMid⟩ :=
        flatMap_finRange_head hdpos (slotChunk n S v) (slotChunk_ne_nil n S v)
      obtain ⟨_, hlastMid⟩ :=
        flatMap_finRange_getLast hdpos (slotChunk n S v) (slotChunk_ne_nil n S v)
      have hp12 : IsPathChain (atspAdj n)
          ([railV v ⟨0, by omega⟩, railV v ⟨1, by omega⟩] ++
            (List.finRange (fDeg n v)).flatMap (slotChunk n S v)) := by
        refine isPathChain_append (by simp) hnnMid hp01 hmid ?_
        rw [hheadMid, slotChunk_head]
        exact Or.inl ⟨rfl, Or.inl rfl⟩
      have hnn12 : [railV v ⟨0, by omega⟩, railV v ⟨1, by omega⟩] ++
          (List.finRange (fDeg n v)).flatMap (slotChunk n S v) ≠ [] := by simp
      refine isPathChain_append hnn12 (by simp) hp12 hplast ?_
      rw [List.getLast_append_of_ne_nil _ hnnMid, hlastMid, slotChunk_getLast]
      exact Or.inl ⟨rfl, Or.inl (by dsimp only; omega)⟩

private theorem railChunk_nodup (n : ℕ) (S : Finset (FVert n)) (v : FVert n) :
    (railChunk n S v).Nodup := by
  unfold railChunk
  split_ifs
  · refine (List.nodup_reverse.mpr (List.nodup_finRange _)).map ?_
    intro t₁ t₂ h
    simpa using h
  · have hflat : ((List.finRange (fDeg n v)).flatMap (slotChunk n S v)).Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun k _ => slotChunk_nodup n S v k, ?_⟩
      refine (List.nodup_finRange (fDeg n v)).pairwise_of_forall_ne fun k₁ _ k₂ _ hne => ?_
      intro x hx₁ hx₂
      rw [mem_slotChunk_iff] at hx₁ hx₂
      rcases hx₁ with rfl | rfl | rfl | ⟨_, rfl⟩ <;>
        rcases hx₂ with h | h | h | ⟨_, h⟩
      all_goals
        try (simp only [Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and,
          Fin.ext_iff] at h; omega)
        try (cases h)
      · have he : incEdge n v k₁ = incEdge n v k₂ := by simpa using h
        exact hne (incEdge_injective n v he)
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨?_, hflat, ?_⟩, List.nodup_singleton _, ?_⟩
    · simp
    · intro x hx₁ y hy₂ heq
      subst heq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁
      rw [List.mem_flatMap] at hy₂
      obtain ⟨k, _, hk⟩ := hy₂
      rw [mem_slotChunk_iff] at hk
      rcases hx₁ with rfl | rfl <;> rcases hk with h | h | h | ⟨_, h⟩
      all_goals
        try (simp only [Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and,
          Fin.ext_iff] at h; omega)
        try (cases h)
    · intro x hx₁ y hy₂ heq
      subst heq
      simp only [List.mem_singleton] at hy₂
      subst hy₂
      rw [List.mem_append] at hx₁
      rcases hx₁ with hx₁ | hx₁
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁
        rcases hx₁ with h | h <;>
          (simp only [Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and,
            Fin.ext_iff] at h; omega)
      · rw [List.mem_flatMap] at hx₁
        obtain ⟨k, _, hk⟩ := hx₁
        rw [mem_slotChunk_iff] at hk
        rcases hk with h | h | h | ⟨_, h⟩
        all_goals
          try (simp only [Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and,
            Fin.ext_iff] at h; omega)
          try (cases h)

private theorem mem_railChunk_iff (n : ℕ) (S : Finset (FVert n)) (v : FVert n)
    (x : ATSPVert n) :
    x ∈ railChunk n S v ↔
      (∃ t : Fin (3 * fDeg n v + 3), x = railV v t) ∨
      (v ∉ S ∧ ∃ e : FEdge n, edgeOwner S e = v ∧ x = conflictV e) := by
  unfold railChunk
  split_ifs with hv
  · constructor
    · intro hx
      rw [List.mem_map] at hx
      obtain ⟨t, _, rfl⟩ := hx
      exact Or.inl ⟨t, rfl⟩
    · rintro (⟨t, rfl⟩ | ⟨hnot, _⟩)
      · rw [List.mem_map]
        exact ⟨t, List.mem_reverse.mpr (List.mem_finRange t), rfl⟩
      · exact absurd hv hnot
  · constructor
    · intro hx
      rw [List.mem_append, List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact Or.inl ⟨⟨0, by omega⟩, rfl⟩
        · exact Or.inl ⟨⟨1, by omega⟩, rfl⟩
      · rw [List.mem_flatMap] at hx
        obtain ⟨k, _, hk⟩ := hx
        rw [mem_slotChunk_iff] at hk
        rcases hk with rfl | rfl | rfl | ⟨hown, rfl⟩
        · exact Or.inl ⟨_, rfl⟩
        · exact Or.inl ⟨_, rfl⟩
        · exact Or.inl ⟨_, rfl⟩
        · exact Or.inr ⟨hv, incEdge n v k, hown, rfl⟩
      · simp only [List.mem_singleton] at hx
        exact Or.inl ⟨_, hx⟩
    · rintro (⟨t, rfl⟩ | ⟨_, e, hown, rfl⟩)
      · by_cases h0 : t.1 = 0
        · have ht : t = ⟨0, by omega⟩ := Fin.ext h0
          rw [ht]; simp
        · by_cases h1 : t.1 = 1
          · have ht : t = ⟨1, by omega⟩ := Fin.ext h1
            rw [ht]; simp
          · by_cases hend : t.1 = 3 * fDeg n v + 2
            · have ht : t = ⟨3 * fDeg n v + 2, by omega⟩ := Fin.ext hend
              rw [ht]; simp
            · rw [List.mem_append, List.mem_append]
              left; right
              rw [List.mem_flatMap]
              have hklt : (t.1 - 2) / 3 < fDeg n v := by omega
              refine ⟨⟨(t.1 - 2) / 3, hklt⟩, List.mem_finRange _, ?_⟩
              rw [mem_slotChunk_iff]
              have hrem : (t.1 - 2) % 3 = 0 ∨ (t.1 - 2) % 3 = 1 ∨ (t.1 - 2) % 3 = 2 := by omega
              rcases hrem with hr | hr | hr
              · left; congr 2; ext; dsimp only; omega
              · right; left; congr 2; ext; dsimp only; omega
              · right; right; left; congr 2; ext; dsimp only; omega
      · rw [List.mem_append, List.mem_append]
        left; right
        rw [List.mem_flatMap]
        have hinc : edgeFst e = v ∨ edgeSnd e = v := hown ▸ edgeOwner_incident S e
        let k : Fin (fDeg n v) := (incEquiv n v).symm ⟨e, hinc⟩
        refine ⟨k, List.mem_finRange k, ?_⟩
        rw [mem_slotChunk_iff]
        have hk : incEdge n v k = e := by
          simp [incEdge, k]
        exact Or.inr (Or.inr (Or.inr ⟨by rw [hk]; exact hown, by rw [hk]⟩))

/-- The full cyclic tour list of `D_n` associated to a stable set `S` of `G_n`. -/
noncomputable def tourList (n : ℕ) (S : Finset (FVert n)) : List (ATSPVert n) :=
  [ancV 0, ancV 1, ancV 2] ++
    (List.finRange (2 * n ^ 2)).flatMap (fun i => railChunk n S ((fvEquiv n).symm i))

theorem tourList_nodup (n : ℕ) (S : Finset (FVert n)) :
    (tourList n S).Nodup := by
  unfold tourList
  rw [List.nodup_append]
  refine ⟨by simp [Fin.ext_iff], ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun i _ => railChunk_nodup n S ((fvEquiv n).symm i), ?_⟩
    refine (List.nodup_finRange _).pairwise_of_forall_ne fun i _ j _ hne => ?_
    intro x hx₁ hx₂
    rw [mem_railChunk_iff] at hx₁ hx₂
    have hvne : (fvEquiv n).symm i ≠ (fvEquiv n).symm j := fun h => hne ((fvEquiv n).symm.injective h)
    rcases hx₁ with ⟨t₁, rfl⟩ | ⟨_, e₁, hown₁, rfl⟩ <;>
      rcases hx₂ with ⟨t₂, h⟩ | ⟨_, e₂, hown₂, h⟩
    · simp only [Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.inj_iff] at h
      exact hvne h.1
    · cases h
    · cases h
    · simp only [Sum.inr.injEq] at h
      subst h
      exact hvne (hown₁.symm.trans hown₂)
  · intro x hx₁ y hy₂ heq
    subst heq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁
    rw [List.mem_flatMap] at hy₂
    obtain ⟨i, _, hi⟩ := hy₂
    rw [mem_railChunk_iff] at hi
    rcases hx₁ with rfl | rfl | rfl <;> rcases hi with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> cases h

theorem mem_tourList (n : ℕ) {S : Finset (FVert n)} (hS : IsStable S)
    (x : ATSPVert n) : x ∈ tourList n S := by
  unfold tourList
  rw [List.mem_append]
  rcases x with j | ⟨v, t⟩ | e
  · left
    fin_cases j <;> simp
  · right
    rw [List.mem_flatMap]
    refine ⟨fvEquiv n v, List.mem_finRange _, ?_⟩
    rw [Equiv.symm_apply_apply, mem_railChunk_iff]
    exact Or.inl ⟨t, rfl⟩
  · right
    rw [List.mem_flatMap]
    refine ⟨fvEquiv n (edgeOwner S e), List.mem_finRange _, ?_⟩
    rw [Equiv.symm_apply_apply, mem_railChunk_iff]
    exact Or.inr ⟨edgeOwner_not_mem hS e, e, rfl, rfl⟩

theorem tourList_isCyclicChain (n : ℕ) (S : Finset (FVert n)) :
    IsCyclicChain (atspAdj n) (tourList n S) := by
  have hne : tourList n S ≠ [] := by unfold tourList; simp
  have hpAnc : IsPathChain (atspAdj n) ([ancV 0, ancV 1, ancV 2] : List (ATSPVert n)) := by
    intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    match i with
    | 0 => exact Or.inl ⟨rfl, rfl⟩
    | 1 => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | i + 2 => omega
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hEq : tourList 0 S = [ancV 0, ancV 1, ancV 2] := by
      unfold tourList; simp
    refine isCyclicChain_of_isPathChain hne ?_ ?_
    · rw [hEq]; exact hpAnc
    · simp only [hEq, List.getLast_cons_cons, List.getLast_singleton, List.head_cons]
      exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
  · have hm : 0 < 2 * n ^ 2 := by nlinarith
    let f : Fin (2 * n ^ 2) → List (ATSPVert n) := fun i => railChunk n S ((fvEquiv n).symm i)
    have hfne : ∀ i, f i ≠ [] := fun i => railChunk_ne_nil n S ((fvEquiv n).symm i)
    have hpMid : IsPathChain (atspAdj n) ((List.finRange (2 * n ^ 2)).flatMap f) := by
      refine isPathChain_flatMap_finRange f hfne (fun i => railChunk_isPathChain n S _)
        (fun i hi => ?_)
      obtain ⟨t₁, ht₁, hend₁⟩ := railChunk_getLast_isRailEnd n S ((fvEquiv n).symm ⟨i, by omega⟩)
      obtain ⟨t₂, ht₂, hend₂⟩ := railChunk_head_isRailEnd n S ((fvEquiv n).symm ⟨i + 1, hi⟩)
      rw [ht₁, ht₂]
      exact Or.inr ⟨by simp, hend₁, hend₂⟩
    obtain ⟨hnnMid, hheadMid⟩ := flatMap_finRange_head hm f hfne
    obtain ⟨_, hlastMid⟩ := flatMap_finRange_getLast hm f hfne
    have hpath : IsPathChain (atspAdj n) (tourList n S) := by
      refine isPathChain_append (by simp) hnnMid hpAnc hpMid ?_
      rw [hheadMid]
      obtain ⟨t, ht, hend⟩ := railChunk_head_isRailEnd n S ((fvEquiv n).symm ⟨0, hm⟩)
      rw [ht]
      exact ⟨hn, rfl, by simp, hend⟩
    refine isCyclicChain_of_isPathChain hne hpath ?_
    have hne' : [ancV 0, ancV 1, ancV 2] ++ (List.finRange (2 * n ^ 2)).flatMap f ≠ [] := by simp
    have hlast : (tourList n S).getLast hne =
        (f ⟨2 * n ^ 2 - 1, by omega⟩).getLast (hfne _) := by
      have h1 : (tourList n S).getLast hne =
          ([ancV 0, ancV 1, ancV 2] ++ (List.finRange (2 * n ^ 2)).flatMap f).getLast hne' := rfl
      rw [h1, List.getLast_append_of_ne_nil _ hnnMid, hlastMid]
    have hhead : (tourList n S).head hne = ancV 0 := by
      unfold tourList; rfl
    rw [hlast, hhead]
    obtain ⟨t, ht, hend⟩ := railChunk_getLast_isRailEnd n S ((fvEquiv n).symm ⟨2 * n ^ 2 - 1, by omega⟩)
    rw [ht]
    exact ⟨hn, rfl, by simp; omega, hend⟩

/-- Explicit directed Hamiltonian cycle of `D_n` constructed from any stable set `S` of `G_n`. -/
noncomputable def atspTourOfStable (n : ℕ) (S : StableSet n) : DirHamTour (ATSPVert n) :=
  cycleOfList (tourList n S.1) (tourList_nodup n S.1) (mem_tourList n S.2)

theorem atspTourOfStable_adj (n : ℕ) (S : StableSet n) (u : ATSPVert n) :
    atspAdj n u ((atspTourOfStable n S).1 u) :=
  cycleOfList_adj_of_cyclicChain (tourList n S.1) (tourList_nodup n S.1) (mem_tourList n S.2)
    (tourList_isCyclicChain n S.1) u

/-- Helper: if `[a, b]` is a contiguous sublist of a `Nodup` exhaustive list `L`, then
`cycleOfList L a = b`. -/
private theorem cycleOfList_of_sublist_pair {α : Type*} [DecidableEq α]
    {L : List α} (hnodup : L.Nodup) (hmem : ∀ x : α, x ∈ L) {a b : α}
    (hpair : ∃ p s : List α, L = p ++ a :: b :: s) :
    (cycleOfList L hnodup hmem).1 a = b := by
  obtain ⟨p, s, hL⟩ := hpair
  have hi : p.length < L.length := by rw [hL]; simp
  have hi1 : p.length + 1 < L.length := by rw [hL]; simp
  have ha : L[p.length]'hi = a := by simp [hL]
  have hb : L[p.length + 1]'hi1 = b := by simp [hL]
  have hmod : (p.length + 1) % L.length = p.length + 1 := Nat.mod_eq_of_lt hi1
  rw [← ha, cycleOfList_apply_getElem L hnodup hmem p.length hi]
  have hidx : L[(p.length + 1) % L.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)) =
      L[p.length + 1]'hi1 := by
    congr 1
  rw [hidx, hb]

private theorem railChunk_in_tourList (n : ℕ) (S : Finset (FVert n)) (v : FVert n) :
    ∃ p s : List (ATSPVert n), tourList n S = p ++ railChunk n S v ++ s := by
  let idx := fvEquiv n v
  have hmem : idx ∈ List.finRange (2 * n ^ 2) := List.mem_finRange idx
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hmem
  refine ⟨[ancV 0, ancV 1, ancV 2] ++ l₁.flatMap (fun i => railChunk n S ((fvEquiv n).symm i)),
    l₂.flatMap (fun i => railChunk n S ((fvEquiv n).symm i)), ?_⟩
  unfold tourList
  rw [hl, List.flatMap_append, List.flatMap_cons]
  simp [idx, List.append_assoc]

/-- [PROVED] **Exact indicator match**: `atspTourOfStable n S` uses the indicator edge of `v`
if and only if `v ∈ S`. -/
theorem atspTourOfStable_selected (n : ℕ) (S : StableSet n) (v : FVert n) :
    (atspTourOfStable n S).1 (inDirEdge n v).1.1 = (inDirEdge n v).1.2 ↔ v ∈ S.1 := by
  obtain ⟨p, s, hsplit⟩ := railChunk_in_tourList n S.1 v
  by_cases hv : v ∈ S.1
  · simp only [hv, iff_true]
    have hchunk : ∃ p' s' : List (ATSPVert n),
        railChunk n S.1 v = p' ++ railV v ⟨1, by omega⟩ :: railV v ⟨0, by omega⟩ :: s' := by
      unfold railChunk
      rw [if_pos hv]
      have hrev : (List.finRange (3 * fDeg n v + 3)).reverse =
          ((List.finRange (3 * fDeg n v + 3)).reverse.take (3 * fDeg n v + 1)) ++
            [⟨1, by omega⟩, ⟨0, by omega⟩] := by
        apply List.ext_getElem
        · simp
        · intro i hi₁ hi₂
          simp only [List.length_reverse, List.length_finRange] at hi₁
          by_cases hlt : i < 3 * fDeg n v + 1
          · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
          · rw [List.getElem_append_right (by simp; omega)]
            have hcases : i = 3 * fDeg n v + 1 ∨ i = 3 * fDeg n v + 2 := by omega
            rcases hcases with rfl | rfl
            · simp [List.getElem_reverse]
            · simp [List.getElem_reverse]
      refine ⟨((List.finRange (3 * fDeg n v + 3)).reverse.take (3 * fDeg n v + 1)).map (railV v),
        [], ?_⟩
      rw [hrev, List.map_append]
      simp
    obtain ⟨p', s', hrc⟩ := hchunk
    show (atspTourOfStable n S).1 (railV v ⟨1, by omega⟩) = railV v ⟨0, by omega⟩
    exact cycleOfList_of_sublist_pair (tourList_nodup n S.1) (mem_tourList n S.2)
      ⟨p ++ p', s' ++ s, by rw [hsplit, hrc]; simp [List.append_assoc]⟩
  · simp only [hv, iff_false]
    have hchunk : ∃ p' s' : List (ATSPVert n),
        railChunk n S.1 v = p' ++ railV v ⟨1, by omega⟩ :: railV v ⟨2, by omega⟩ :: s' := by
      unfold railChunk
      rw [if_neg hv]
      rcases Nat.eq_zero_or_pos (fDeg n v) with hd0 | hdpos
      · refine ⟨[railV v ⟨0, by omega⟩], [], ?_⟩
        have hnil : (List.finRange (fDeg n v)).flatMap (slotChunk n S.1 v) = [] :=
          List.flatMap_eq_nil_iff.mpr fun k _ => absurd k.2 (by omega)
        rw [hnil, List.append_nil]
        have h2 : (⟨3 * fDeg n v + 2, by omega⟩ : Fin (3 * fDeg n v + 3)) = ⟨2, by omega⟩ := by
          ext; dsimp only; omega
        simp [h2]
      · obtain ⟨hnn, hhead⟩ :=
          flatMap_finRange_head hdpos (slotChunk n S.1 v) (slotChunk_ne_nil n S.1 v)
        cases hfl : (List.finRange (fDeg n v)).flatMap (slotChunk n S.1 v) with
        | nil => exact absurd hfl hnn
        | cons a rest =>
          have ha : a = railV v ⟨2, by omega⟩ := by
            have h1 : a = ((List.finRange (fDeg n v)).flatMap (slotChunk n S.1 v)).head hnn := by
              simp [hfl]
            rw [h1, hhead, slotChunk_head]
            exact congrArg (railV v) (Fin.ext (by simp))
          subst ha
          exact ⟨[railV v ⟨0, by omega⟩], rest ++ [railV v ⟨3 * fDeg n v + 2, by omega⟩], by simp⟩
    obtain ⟨p', s', hrc⟩ := hchunk
    have hstep : (atspTourOfStable n S).1 (railV v ⟨1, by omega⟩) = railV v ⟨2, by omega⟩ :=
      cycleOfList_of_sublist_pair (tourList_nodup n S.1) (mem_tourList n S.2)
        ⟨p ++ p', s' ++ s, by rw [hsplit, hrc]; simp [List.append_assoc]⟩
    intro hbad
    have hcontr : railV v ⟨2, by omega⟩ = railV v ⟨0, by omega⟩ := hstep.symm.trans hbad
    have hidx := congrArg (fun x : ATSPVert n => match x with
      | .inr (.inl ⟨_, t⟩) => t.1
      | _ => 0) hcontr
    simp at hidx

theorem atspSelectedSet_of_stable (n : ℕ) (S : StableSet n) :
    atspSelectedSet n (atspTourOfStable n S) = S.1 := by
  ext v
  simp [atspSelectedSet, atspTourOfStable_selected]

/-! ### Section 4: Three-Vertex Undirected Expansion `H_n` (`Symmetric TSP`) -/

/-- Vertex type of the undirected reduction graph `H_n`: three vertices `(u, 0), (u, 1), (u, 2)`
for every directed vertex `u : ATSPVert n`. -/
abbrev TSPVert (n : ℕ) := ATSPVert n × Fin 3

/-- [PROVED] Exact vertex count of `H_n`: `|V(H_n)| = 165 n² - 126 n + 9`. -/
theorem card_tspVert (n : ℕ) :
    Fintype.card (TSPVert n) + 126 * n = 165 * n ^ 2 + 9 := by
  have h := card_atspVert n
  simp only [TSPVert, Fintype.card_prod, Fintype.card_fin]
  omega

theorem nine_le_card_tspVert (n : ℕ) : 9 ≤ Fintype.card (TSPVert n) := by
  have h := three_le_card_atspVert n
  simp only [TSPVert, Fintype.card_prod, Fintype.card_fin]
  omega

/-- Undirected adjacency relation of the 3-vertex expansion graph `H_n`. -/
noncomputable def tspAdj (n : ℕ) : TSPVert n → TSPVert n → Prop
  | (u, a), (v, b) =>
      (u = v ∧ ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1))) ∨
      (a = 2 ∧ b = 0 ∧ atspAdj n u v) ∨
      (a = 0 ∧ b = 2 ∧ atspAdj n v u)

theorem tspAdj_symm {n : ℕ} {x y : TSPVert n} (h : tspAdj n x y) : tspAdj n y x := by
  rcases x with ⟨u, a⟩
  rcases y with ⟨v, b⟩
  rcases h with ⟨rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩
  · exact Or.inl ⟨rfl, by tauto⟩
  · exact Or.inr (Or.inr ⟨rfl, rfl, h⟩)
  · exact Or.inr (Or.inl ⟨rfl, rfl, h⟩)

theorem tspAdj_irrefl (n : ℕ) (x : TSPVert n) : ¬ tspAdj n x x := by
  rcases x with ⟨u, a⟩
  rintro (⟨_, h⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩)
  · fin_cases a <;> simp at h
  · rw [h1] at h2; exact absurd h2 (by decide)
  · rw [h1] at h2; exact absurd h2 (by decide)

/-- The undirected reduction graph `H_n` as a Mathlib `SimpleGraph`. -/
noncomputable def tspGraph (n : ℕ) : SimpleGraph (TSPVert n) where
  Adj := tspAdj n
  symm := ⟨fun _ _ h => tspAdj_symm h⟩
  loopless := ⟨tspAdj_irrefl n⟩

/-- The single undirected indicator edge `s((railV v 1, 2), (railV v 0, 0))` detecting `v ∈ S`. -/
def inSymEdge (n : ℕ) (v : FVert n) : SymEdge (TSPVert n) :=
  ⟨s((railV v ⟨1, by omega⟩, 2), (railV v ⟨0, by omega⟩, 0)), by simp⟩

theorem inSymEdge_injective (n : ℕ) : Function.Injective (inSymEdge n) := by
  intro v₁ v₂ h
  have h1 := congrArg Subtype.val h
  simp only [inSymEdge, Sym2.eq_iff, Prod.mk.injEq] at h1
  rcases h1 with ⟨⟨hv, _⟩, _⟩ | ⟨⟨_, h20⟩, _⟩
  · simp only [Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.inj_iff] at hv
    exact hv.1
  · exact absurd h20 (by decide)

theorem inSymEdge_mem_edgeSet (n : ℕ) (v : FVert n) :
    (inSymEdge n v).1 ∈ (tspGraph n).edgeSet := by
  show tspAdj n (railV v ⟨1, by omega⟩, 2) (railV v ⟨0, by omega⟩, 0)
  exact Or.inr (Or.inl ⟨rfl, rfl, atspAdj_inDirEdge n v⟩)

/-! #### Soundness of the 3-Vertex Expansion: Undirected Tours of `H_n` Induce Directed Tours of `D_n` -/

private theorem tspAdj_from_mid {n : ℕ} (u : ATSPVert n) {y : TSPVert n}
    (h : tspAdj n (u, 1) y) : y = (u, 0) ∨ y = (u, 2) := by
  rcases y with ⟨v, b⟩
  rcases h with ⟨rfl, h⟩ | ⟨h2, _⟩ | ⟨h0, _⟩
  · rcases h with ⟨h0, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h2, _⟩
    · exact absurd h0 (by decide)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd h2 (by decide)
  · exact absurd h2 (by decide)
  · exact absurd h0 (by decide)

private theorem tspAdj_from_out {n : ℕ} (u : ATSPVert n) {y : TSPVert n}
    (h : tspAdj n (u, 2) y) : y = (u, 1) ∨ (y.2 = 0 ∧ atspAdj n u y.1) := by
  rcases y with ⟨v, b⟩
  rcases h with ⟨rfl, h⟩ | ⟨_, rfl, hadj⟩ | ⟨h0, _⟩
  · rcases h with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, rfl⟩
    · exact absurd h0 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact Or.inl rfl
  · exact Or.inr ⟨rfl, hadj⟩
  · exact absurd h0 (by decide)

/-- If a directed Hamiltonian cycle `τ` of `H_n` traverses `(u, 1) → (u, 2)` at one vertex `u₀`,
then it traverses every 3-vertex gadget forward (`(u, 0) → (u, 1) → (u, 2) → (σ u, 0)`). -/
private theorem forward_propagation {n : ℕ} {τ : DirHamTour (TSPVert n)}
    (hsub : ∀ x, tspAdj n x (τ.1 x))
    (u₀ : ATSPVert n) (h0 : τ.1 (u₀, 1) = (u₀, 2)) :
    ∀ u : ATSPVert n,
      τ.1 (u, 0) = (u, 1) ∧ τ.1 (u, 1) = (u, 2) ∧
        (τ.1 (u, 2)).2 = 0 ∧ atspAdj n u (τ.1 (u, 2)).1 := by
  have hsq := τ.2.sq_ne_self (by have := nine_le_card_tspVert n; omega)
  have hstep : ∀ u : ATSPVert n, τ.1 (u, 1) = (u, 2) →
      (τ.1 (u, 0) = (u, 1) ∧ (τ.1 (u, 2)).2 = 0 ∧ atspAdj n u (τ.1 (u, 2)).1 ∧
        τ.1 ((τ.1 (u, 2)).1, 1) = ((τ.1 (u, 2)).1, 2)) := by
    intro u hu
    have h01 : τ.1 (u, 0) = (u, 1) := by
      let pre := τ.1⁻¹ (u, 1)
      have hpre_eq : τ.1 pre = (u, 1) := Equiv.apply_symm_apply τ.1 (u, 1)
      have hpre_adj : tspAdj n (u, 1) pre := tspAdj_symm (hpre_eq ▸ hsub pre)
      rcases tspAdj_from_mid u hpre_adj with h | h
      · rw [← h, hpre_eq]
      · exfalso
        have h2 : τ.1 (τ.1 (u, 1)) = (u, 1) := by rw [hu, ← h, hpre_eq]
        exact hsq (u, 1) h2
    have hout : (τ.1 (u, 2)).2 = 0 ∧ atspAdj n u (τ.1 (u, 2)).1 := by
      rcases tspAdj_from_out u (hsub (u, 2)) with h | h
      · exfalso
        have h2 : τ.1 (τ.1 (u, 1)) = (u, 1) := by rw [hu, h]
        exact hsq (u, 1) h2
      · exact h
    let v := (τ.1 (u, 2)).1
    have hv_eq : τ.1 (u, 2) = (v, 0) := Prod.ext rfl hout.1
    have hv1 : τ.1 (v, 1) = (v, 2) := by
      rcases tspAdj_from_mid v (hsub (v, 1)) with h | h
      · exfalso
        have hinj : ((v, (1 : Fin 3)) : TSPVert n) = (u, 2) := τ.1.injective (h.trans hv_eq.symm)
        have h12 : (1 : Fin 3) = 2 := congrArg Prod.snd hinj
        exact absurd h12 (by decide)
      · exact h
    exact ⟨h01, hout.1, hout.2, hv1⟩
  have hiter : ∀ k : ℕ, τ.1 (((τ.1^[k]) (u₀, 1)).1, 1) = (((τ.1^[k]) (u₀, 1)).1, 2) := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      set x := (τ.1^[k]) (u₀, 1) with hx
      obtain ⟨h01, _, _, hv1⟩ := hstep x.1 ih
      rcases x with ⟨w, a⟩
      fin_cases a
      · simpa [h01] using ih
      · simp [ih]
      · exact hv1
  intro u
  obtain ⟨k, hk⟩ := τ.2 (u₀, 1) (u, 1)
  have hu : τ.1 (u, 1) = (u, 2) := by
    have := hiter k
    rw [hk] at this
    exact this
  obtain ⟨h01, h20, hadj, _⟩ := hstep u hu
  exact ⟨h01, hu, h20, hadj⟩

/-- [PROVED] **3-Vertex Expansion Soundness**: every undirected Hamiltonian cycle `T` staying
inside `H_n` corresponds to a directed Hamiltonian cycle `σ` of `D_n` with exact edge matching
`s((u, 2), (w, 0)) ∈ T ↔ σ u = w`. -/
theorem tsp_tour_extract_atsp {n : ℕ} {T : UndirHamTour (TSPVert n)}
    (hsub : ∀ e ∈ T.1, e ∈ (tspGraph n).edgeSet) :
    ∃ σ : DirHamTour (ATSPVert n),
      (∀ u, atspAdj n u (σ.1 u)) ∧
      (∀ u w : ATSPVert n, s((u, 2), (w, 0)) ∈ T.1 ↔ σ.1 u = w) := by
  obtain ⟨τ, hT⟩ := T.2
  have hτ_adj : ∀ x : TSPVert n, tspAdj n x (τ.1 x) := by
    intro x
    have hmem : s(x, τ.1 x) ∈ T.1 := by
      rw [hT, mem_undirTourEdges_iff]
      exact Or.inl rfl
    exact hsub _ hmem
  have hexOrient : ∃ τ' : DirHamTour (TSPVert n),
      T.1 = undirTourEdges τ'.1 ∧
      (∀ x, tspAdj n x (τ'.1 x)) ∧
      τ'.1 (ancV 0, 1) = (ancV 0, 2) := by
    rcases tspAdj_from_mid (ancV 0) (hτ_adj (ancV 0, 1)) with hback | hfwd
    · let τ' : DirHamTour (TSPVert n) := ⟨τ.1⁻¹, τ.2.inv⟩
      have hT' : T.1 = undirTourEdges τ'.1 := by
        rw [hT, undirTourEdges_inv]
      have hτ'_adj : ∀ x, tspAdj n x (τ'.1 x) := by
        intro x
        have hmem : s(x, τ'.1 x) ∈ T.1 := by
          rw [hT', mem_undirTourEdges_iff]
          exact Or.inl rfl
        exact hsub _ hmem
      have hsq := τ.2.sq_ne_self (by have := nine_le_card_tspVert n; omega)
      have hfwd' : τ'.1 (ancV 0, 1) = (ancV 0, 2) := by
        rcases tspAdj_from_mid (ancV 0) (hτ'_adj (ancV 0, 1)) with h | h
        · exfalso
          have h1 : τ.1 (ancV 0, 0) = (ancV 0, 1) := ((Equiv.symm_apply_eq τ.1).mp h).symm
          have h2 : τ.1 (τ.1 (ancV 0, 1)) = (ancV 0, 1) := by rw [hback, h1]
          exact hsq (ancV 0, 1) h2
        · exact h
      exact ⟨τ', hT', hτ'_adj, hfwd'⟩
    · exact ⟨τ, hT, hτ_adj, hfwd⟩
  obtain ⟨τ', hT', hτ'_adj, hfwd0⟩ := hexOrient
  have hfwd := forward_propagation hτ'_adj (ancV 0) hfwd0
  let toF : ATSPVert n → ATSPVert n := fun u => (τ'.1 (u, 2)).1
  have htoF_eq : ∀ u, τ'.1 (u, 2) = (toF u, 0) := fun u => Prod.ext rfl (hfwd u).2.2.1
  have htoF_inj : Function.Injective toF := by
    intro u₁ u₂ h
    have heq : τ'.1 (u₁, 2) = τ'.1 (u₂, 2) := by rw [htoF_eq, htoF_eq, h]
    exact congrArg Prod.fst (τ'.1.injective heq)
  let σPerm : Equiv.Perm (ATSPVert n) :=
    Equiv.ofBijective toF (Finite.injective_iff_bijective.mp htoF_inj)
  have hσ_apply : ∀ u, σPerm u = toF u := fun _ => rfl
  have hiter3 : ∀ k : ℕ, ∀ u : ATSPVert n, (τ'.1^[3 * k]) (u, 0) = ((σPerm^[k]) u, 0) := by
    intro k
    induction k with
    | zero => intro u; rfl
    | succ k ih =>
      intro u
      have h3 : 3 * (k + 1) = 3 + 3 * k := by omega
      rw [h3, Function.iterate_add_apply, ih]
      conv_rhs => rw [Function.iterate_succ_apply']
      change τ'.1 (τ'.1 (τ'.1 ((σPerm^[k]) u, 0))) = (σPerm ((σPerm^[k]) u), 0)
      rw [(hfwd _).1, (hfwd _).2.1, htoF_eq]
      rfl
  have hham : IsHamCycle σPerm := by
    intro u v
    obtain ⟨m, hm⟩ := τ'.2 (u, 0) (v, 0)
    have hrem : ∀ q : ℕ, ∀ r : ℕ, r < 3 → ((τ'.1^[r + 3 * q]) (u, 0)).2.1 = r := by
      intro q r hr
      rw [Function.iterate_add_apply, hiter3]
      match r with
      | 0 => rfl
      | 1 => change (τ'.1 ((σPerm^[q]) u, 0)).2.1 = 1; rw [(hfwd _).1]; rfl
      | 2 =>
        change (τ'.1 (τ'.1 ((σPerm^[q]) u, 0))).2.1 = 2
        rw [(hfwd _).1, (hfwd _).2.1]; rfl
      | r + 3 => omega
    have hm_mod : m % 3 = 0 := by
      have hdiv : m % 3 + 3 * (m / 3) = m := by omega
      have h2 := hrem (m / 3) (m % 3) (Nat.mod_lt m (by decide))
      rw [hdiv, hm] at h2
      exact h2.symm
    refine ⟨m / 3, ?_⟩
    have hm3 : 3 * (m / 3) = m := by omega
    have h0 := hiter3 (m / 3) u
    rw [hm3, hm] at h0
    exact congrArg Prod.fst h0.symm
  refine ⟨⟨σPerm, hham⟩, fun u => (hfwd u).2.2.2, fun u w => ?_⟩
  rw [hT', mem_undirTourEdges_iff]
  constructor
  · rintro (h | h)
    · rw [htoF_eq] at h
      exact congrArg Prod.fst h
    · exfalso
      rw [(hfwd w).1] at h
      have h12 : (1 : Fin 3) = 2 := congrArg Prod.snd h
      exact absurd h12 (by decide)
  · intro h
    left
    rw [htoF_eq, ← hσ_apply, h]

/-- The vertex subset of `G_n` selected by an undirected tour `T` of `K_{V(H_n)}`. -/
noncomputable def tspSelectedSet (n : ℕ) (T : UndirHamTour (TSPVert n)) : Finset (FVert n) :=
  Finset.univ.filter fun v => (inSymEdge n v).1 ∈ T.1

/-- [PROVED] **Soundness of the symmetric TSP reduction**: every undirected Hamiltonian cycle `T`
staying inside `H_n` selects a stable set of `fmptwGraph n`. -/
theorem tsp_tour_induces_stable {n : ℕ} {T : UndirHamTour (TSPVert n)}
    (hsub : ∀ e ∈ T.1, e ∈ (tspGraph n).edgeSet) :
    IsStable (tspSelectedSet n T) := by
  obtain ⟨σ, hσ_adj, hσ_edge⟩ := tsp_tour_extract_atsp hsub
  have heq : tspSelectedSet n T = atspSelectedSet n σ := by
    ext v
    rw [tspSelectedSet, atspSelectedSet, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, inSymEdge, inDirEdge]
    exact hσ_edge (railV v ⟨1, by omega⟩) (railV v ⟨0, by omega⟩)
  rw [heq]
  exact atsp_tour_induces_stable hσ_adj

/-! #### Completeness of the 3-Vertex Expansion: Directed Tours Lift Directly to Undirected Tours -/

/-- The 3-vertex forward expansion permutation of a directed permutation `σ`. -/
def expandPerm {V : Type*} (σ : Equiv.Perm V) : Equiv.Perm (V × Fin 3) where
  toFun
    | (u, ⟨0, _⟩) => (u, 1)
    | (u, ⟨1, _⟩) => (u, 2)
    | (u, ⟨2, _⟩) => (σ u, 0)
  invFun
    | (u, ⟨0, _⟩) => (σ⁻¹ u, 2)
    | (u, ⟨1, _⟩) => (u, 0)
    | (u, ⟨2, _⟩) => (u, 1)
  left_inv x := by
    rcases x with ⟨u, a⟩
    fin_cases a <;> simp
  right_inv x := by
    rcases x with ⟨u, a⟩
    fin_cases a <;> simp

private theorem expandPerm_iterate_three {V : Type*} (σ : Equiv.Perm V) (k : ℕ) (u : V) :
    ((expandPerm σ)^[3 * k]) (u, 0) = ((σ^[k]) u, 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h3 : 3 * (k + 1) = 3 + 3 * k := by omega
    rw [h3, Function.iterate_add_apply, ih]
    conv_rhs => rw [Function.iterate_succ_apply']
    rfl

theorem expandPerm_isHamCycle {V : Type*} {σ : Equiv.Perm V} (h : IsHamCycle σ) :
    IsHamCycle (expandPerm σ) := by
  intro x y
  rcases x with ⟨u, a⟩
  rcases y with ⟨v, b⟩
  have hto0 : ∃ r₁ : ℕ, ∃ u' : V, ((expandPerm σ)^[r₁]) (u, a) = (u', 0) := by
    fin_cases a
    · exact ⟨0, u, rfl⟩
    · exact ⟨2, σ u, rfl⟩
    · exact ⟨1, σ u, rfl⟩
  obtain ⟨r₁, u', hr₁⟩ := hto0
  obtain ⟨k, hk⟩ := h u' v
  have hfrom0 : ∃ r₂ : ℕ, ((expandPerm σ)^[r₂]) (v, 0) = (v, b) := by
    fin_cases b
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  obtain ⟨r₂, hr₂⟩ := hfrom0
  refine ⟨r₂ + 3 * k + r₁, ?_⟩
  rw [Function.iterate_add_apply, hr₁, Function.iterate_add_apply,
    expandPerm_iterate_three, hk, hr₂]

/-- Lift a directed Hamiltonian cycle `σ` of `D_n` to an undirected Hamiltonian cycle of `K_{V(H_n)}`. -/
def tspTourOfDirTour (n : ℕ) (σ : DirHamTour (ATSPVert n)) : UndirHamTour (TSPVert n) :=
  ⟨undirTourEdges (expandPerm σ.1), ⟨⟨expandPerm σ.1, expandPerm_isHamCycle σ.2⟩, rfl⟩⟩

theorem tspTourOfDirTour_sub {n : ℕ} {σ : DirHamTour (ATSPVert n)}
    (hsub : ∀ u, atspAdj n u (σ.1 u)) :
    ∀ e ∈ (tspTourOfDirTour n σ).1, e ∈ (tspGraph n).edgeSet := by
  intro e he
  simp only [tspTourOfDirTour, undirTourEdges, Finset.mem_image, Finset.mem_univ, true_and] at he
  obtain ⟨⟨u, a⟩, rfl⟩ := he
  show tspAdj n (u, a) (expandPerm σ.1 (u, a))
  fin_cases a
  · exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  · exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl, hsub u⟩)

theorem tspTourOfDirTour_selected (n : ℕ) (σ : DirHamTour (ATSPVert n)) (v : FVert n) :
    (inSymEdge n v).1 ∈ (tspTourOfDirTour n σ).1 ↔
      σ.1 (inDirEdge n v).1.1 = (inDirEdge n v).1.2 := by
  simp only [tspTourOfDirTour, inSymEdge, inDirEdge, mem_undirTourEdges_iff]
  constructor
  · rintro (h | h)
    · exact congrArg Prod.fst h
    · exfalso
      have h12 : (1 : Fin 3) = 2 := congrArg Prod.snd h
      exact absurd h12 (by decide)
  · intro h
    left
    exact Prod.ext h rfl

/-- Explicit undirected Hamiltonian cycle of `H_n` associated to a stable set `S` of `G_n`. -/
noncomputable def tspTourOfStable (n : ℕ) (S : StableSet n) : UndirHamTour (TSPVert n) :=
  tspTourOfDirTour n (atspTourOfStable n S)

theorem tspTourOfStable_sub (n : ℕ) (S : StableSet n) :
    ∀ e ∈ (tspTourOfStable n S).1, e ∈ (tspGraph n).edgeSet :=
  tspTourOfDirTour_sub (atspTourOfStable_adj n S)

theorem tspSelectedSet_of_stable (n : ℕ) (S : StableSet n) :
    tspSelectedSet n (tspTourOfStable n S) = S.1 := by
  ext v
  simp only [tspSelectedSet, Finset.mem_filter, Finset.mem_univ, true_and, tspTourOfStable,
    tspTourOfDirTour_selected, atspTourOfStable_selected]

/-! ### Section 5: Polytope Data, Validity, COR-Submatrix, and Exponential Lower Bounds -/

section PolytopeBounds

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Classical `{0, 1}`-indicator of an arbitrary proposition in `K` (avoids opening `Classical`
typeclass search over finite edge types). -/
private noncomputable def propInd (K : Type*) [Zero K] [One K] (P : Prop) : K :=
  @ite K P (Classical.propDecidable P) 1 0

private theorem propInd_pos {K : Type*} [Zero K] [One K] {P : Prop} (h : P) :
    propInd K P = 1 :=
  if_pos h

private theorem propInd_neg {K : Type*} [Zero K] [One K] {P : Prop} (h : ¬ P) :
    propInd K P = 0 :=
  if_neg h

private theorem propInd_nonneg {P : Prop} : (0 : K) ≤ propInd K P := by
  by_cases h : P
  · rw [propInd_pos h]; norm_num
  · rw [propInd_neg h]

private theorem corCoef_le_two {n : ℕ} (a : Fin n → Bool) (v : FVert n) :
    corCoef K a v ≤ 2 := by
  rcases v with ⟨i, b⟩ | ⟨p, a', b'⟩ <;> simp only [corCoef] <;> split_ifs <;> norm_num

private theorem corCoef_nonneg {n : ℕ} (a : Fin n → Bool) (v : FVert n) :
    0 ≤ corCoef K a v := by
  rcases v with ⟨i, b⟩ | ⟨p, a', b'⟩ <;> simp only [corCoef] <;> split_ifs <;> norm_num

private theorem one_le_corRhs {n : ℕ} (a : Fin n → Bool) : (1 : K) ≤ corRhs K a := by
  unfold corRhs
  have h : (0 : K) ≤ ((suppCard a).choose 2 : K) := Nat.cast_nonneg _
  linarith

private theorem sum_corCoef_le {n : ℕ} (a : Fin n → Bool) (S : Finset (FVert n)) :
    ∑ v ∈ S, corCoef K a v ≤ 4 * (n : K) ^ 2 := by
  calc
    ∑ v ∈ S, corCoef K a v
      ≤ ∑ v : FVert n, corCoef K a v :=
        Finset.sum_le_univ_sum_of_nonneg (corCoef_nonneg (K := K) a)
    _ ≤ ∑ _v : FVert n, (2 : K) :=
        Finset.sum_le_sum fun v _ => corCoef_le_two (K := K) a v
    _ = (Fintype.card (FVert n) : K) * 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = 4 * (n : K) ^ 2 := by
        rw [card_fVert n]
        push_cast
        ring

/-! #### Part 5A: Asymmetric TSP Polytope `ATSP(K_N)` -/

/-- Kernel-opaque wrapper around `Fintype.card` (equal to `Fintype.card α` by `opaqueCard_eq`) so
concrete instantiations such as `n = 2` (`86,736` edges in `K_417`) do not trigger kernel Finset
reduction during `isDefEq`. -/
noncomputable def opaqueCard (α : Type*) [Fintype α] : ℕ :=
  Classical.choose (⟨Fintype.card α, rfl⟩ : ∃ m : ℕ, m = Fintype.card α)

theorem opaqueCard_eq (α : Type*) [Fintype α] : opaqueCard α = Fintype.card α :=
  Classical.choose_spec (⟨Fintype.card α, rfl⟩ : ∃ m : ℕ, m = Fintype.card α)

/-- Ambient edge-space dimension `N (N - 1)` of `ATSP(K_N)`. -/
noncomputable def atspDim (n : ℕ) : ℕ := opaqueCard (DirEdge (ATSPVert n))

theorem atspDim_eq (n : ℕ) : atspDim n = Fintype.card (DirEdge (ATSPVert n)) :=
  opaqueCard_eq _

/-- Enumeration of directed edges of `K_{V(D_n)}`. -/
noncomputable def atspEdgeEquiv (n : ℕ) : DirEdge (ATSPVert n) ≃ Fin (atspDim n) :=
  Fintype.equivFinOfCardEq (atspDim_eq n).symm

/-- Edge coefficient of the penalized FMPTW inequality indexed by `a` on `ATSP(K_N)`:
* `corCoef K a v` on the indicator edge `inDirEdge n v`;
* `-(4 n²)` on every edge outside `D_n`;
* `0` on all other edges of `D_n`. -/
noncomputable def atspCoef (K : Type*) [Ring K] (n : ℕ) (a : Fin n → Bool)
    (e : DirEdge (ATSPVert n)) : K :=
  @dite K (∃ v : FVert n, e = inDirEdge n v) (Classical.propDecidable _)
    (fun h => corCoef K a (Classical.choose h))
    (fun _ => @ite K (atspAdj n e.1.1 e.1.2) (Classical.propDecidable _) 0 (-(4 * (n : K) ^ 2)))

/-- Constraint matrix for `ATSP(K_N)`: one valid linear inequality per `a : Fin n → Bool`. -/
noncomputable def atspA (K : Type*) [Ring K] (n : ℕ) :
    Matrix (Fin n → Bool) (Fin (atspDim n)) K :=
  Matrix.of fun a t => atspCoef K n a ((atspEdgeEquiv n).symm t)

/-- Right-hand sides of the `ATSP(K_N)` inequalities. -/
def atspB (K : Type*) [Ring K] (n : ℕ) : (Fin n → Bool) → K :=
  fun a => corRhs K a

/-- Vertices of `ATSP(K_N)`: edge-indicator vectors of **all** directed Hamiltonian cycles of
`K_{V(D_n)}`. -/
noncomputable def atspV (K : Type*) [Ring K] (n : ℕ) :
    DirHamTour (ATSPVert n) → Fin (atspDim n) → K :=
  fun σ t => dirTourIndicator K σ ((atspEdgeEquiv n).symm t)

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem atspCoef_inDirEdge {n : ℕ} (a : Fin n → Bool) (v : FVert n) :
    atspCoef K n a (inDirEdge n v) = corCoef K a v := by
  unfold atspCoef
  have hex : ∃ w : FVert n, inDirEdge n v = inDirEdge n w := ⟨v, rfl⟩
  rw [dif_pos hex]
  congr 1
  exact (inDirEdge_injective n (Classical.choose_spec hex)).symm

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem atsp_dot_split {n : ℕ} (a : Fin n → Bool) (σ : DirHamTour (ATSPVert n)) :
    (atspA K n *ᵥ atspV K n σ) a =
      (∑ v ∈ atspSelectedSet n σ, corCoef K a v) -
      (4 * (n : K) ^ 2) *
        (∑ e : DirEdge (ATSPVert n),
          propInd K (¬ atspAdj n e.1.1 e.1.2 ∧ σ.1 e.1.1 = e.1.2)) := by
  have h1 : (atspA K n *ᵥ atspV K n σ) a =
      ∑ e : DirEdge (ATSPVert n),
        atspCoef K n a e * (if σ.1 e.1.1 = e.1.2 then (1 : K) else 0) := by
    simp only [Matrix.mulVec, dotProduct, atspA, atspV, Matrix.of_apply, dirTourIndicator]
    exact (atspEdgeEquiv n).symm.sum_comp
      (fun e => atspCoef K n a e * (if σ.1 e.1.1 = e.1.2 then (1 : K) else 0))
  rw [h1]
  have hterm : ∀ e : DirEdge (ATSPVert n),
      atspCoef K n a e * (if σ.1 e.1.1 = e.1.2 then (1 : K) else 0) =
        (if e ∈ Finset.univ.image (inDirEdge n) then
          if σ.1 e.1.1 = e.1.2 then atspCoef K n a e else 0
        else 0) -
        (4 * (n : K) ^ 2) *
          propInd K (¬ atspAdj n e.1.1 e.1.2 ∧ σ.1 e.1.1 = e.1.2) := by
    intro e
    by_cases h1 : ∃ v : FVert n, e = inDirEdge n v
    · obtain ⟨v, rfl⟩ := h1
      have hmem : inDirEdge n v ∈ Finset.univ.image (inDirEdge n) :=
        Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
      have hnot : ¬ (¬ atspAdj n (inDirEdge n v).1.1 (inDirEdge n v).1.2 ∧
          σ.1 (inDirEdge n v).1.1 = (inDirEdge n v).1.2) :=
        fun h => h.1 (atspAdj_inDirEdge n v)
      rw [if_pos hmem, propInd_neg hnot, mul_zero, sub_zero]
      by_cases hσ : σ.1 (inDirEdge n v).1.1 = (inDirEdge n v).1.2 <;> simp [hσ]
    · have hmem : e ∉ Finset.univ.image (inDirEdge n) := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        rintro ⟨v, rfl⟩
        exact h1 ⟨v, rfl⟩
      rw [if_neg hmem]
      unfold atspCoef
      rw [dif_neg h1]
      by_cases h2 : atspAdj n e.1.1 e.1.2
      · rw [if_pos h2, propInd_neg (fun h => h.1 h2)]
        ring
      · rw [if_neg h2]
        by_cases hσ : σ.1 e.1.1 = e.1.2
        · rw [if_pos hσ, propInd_pos ⟨h2, hσ⟩]
          ring
        · rw [if_neg hσ, propInd_neg (fun h => hσ h.2)]
          ring
  rw [Finset.sum_congr rfl fun e _ => hterm e, Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_image (fun v₁ _ v₂ _ h => inDirEdge_injective n h)]
  simp only [atspCoef_inDirEdge, atspSelectedSet, Finset.sum_filter]

/-- [PROVED] **Validity on `ATSP(K_N)`**: every penalized FMPTW inequality holds for **all**
directed Hamiltonian cycles of the complete directed graph `K_{V(D_n)}`. -/
theorem atsp_valid (n : ℕ) (σ : DirHamTour (ATSPVert n)) (a : Fin n → Bool) :
    (atspA K n *ᵥ atspV K n σ) a ≤ atspB K n a := by
  rw [atsp_dot_split, atspB]
  by_cases hsub : ∀ u : ATSPVert n, atspAdj n u (σ.1 u)
  · have hpen : (∑ e : DirEdge (ATSPVert n),
        propInd K (¬ atspAdj n e.1.1 e.1.2 ∧ σ.1 e.1.1 = e.1.2)) = 0 := by
      refine Finset.sum_eq_zero fun e _ => ?_
      exact propInd_neg fun h => h.1 (h.2 ▸ hsub e.1.1)
    rw [hpen, mul_zero, sub_zero, ← corRow_dot_indicator_eq_sum]
    exact corRow_valid (K := K) (atsp_tour_induces_stable hsub) a
  · push Not at hsub
    obtain ⟨u, hu⟩ := hsub
    have hne : u ≠ σ.1 u := (σ.2.ne_self (by have := three_le_card_atspVert n; omega) u).symm
    let e₀ : DirEdge (ATSPVert n) := ⟨(u, σ.1 u), hne⟩
    have hpen : (1 : K) ≤ ∑ e : DirEdge (ATSPVert n),
        propInd K (¬ atspAdj n e.1.1 e.1.2 ∧ σ.1 e.1.1 = e.1.2) := by
      calc
        (1 : K) = propInd K (¬ atspAdj n e₀.1.1 e₀.1.2 ∧ σ.1 e₀.1.1 = e₀.1.2) :=
          (propInd_pos ⟨hu, rfl⟩).symm
        _ ≤ ∑ e : DirEdge (ATSPVert n),
            propInd K (¬ atspAdj n e.1.1 e.1.2 ∧ σ.1 e.1.1 = e.1.2) :=
          Finset.single_le_sum
            (f := fun e : DirEdge (ATSPVert n) =>
              propInd K (¬ atspAdj n e.1.1 e.1.2 ∧ σ.1 e.1.1 = e.1.2))
            (fun _ _ => propInd_nonneg (K := K)) (Finset.mem_univ e₀)
    have hsum := sum_corCoef_le (K := K) a (atspSelectedSet n σ)
    have hnonneg : (0 : K) ≤ 4 * (n : K) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hpen hnonneg
    rw [mul_one] at hmul
    have hrhs := one_le_corRhs (K := K) a
    linarith

/-- The directed face tour encoding `x ∈ {0, 1}^n` in `ATSP(K_N)`. -/
noncomputable def atspFaceTour (n : ℕ) (x : Fin n → Bool) : DirHamTour (ATSPVert n) :=
  atspTourOfStable n (faceStable x)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- [PROVED] Exact slack preservation for every stable set `S` of `G_n` under `atspTourOfStable`:
the slack of `atspTourOfStable n S` in row `a` equals `corRhs K a - ∑ v ∈ S, corCoef K a v`. -/
theorem atsp_slack_of_stable (n : ℕ) (S : StableSet n) (a : Fin n → Bool) :
    slackMatrix (atspA K n) (atspB K n) (atspV K n) (atspTourOfStable n S) a =
      corRhs K a - ∑ v ∈ S.1, corCoef K a v := by
  rw [slackMatrix_apply]
  change atspB K n a - (atspA K n *ᵥ atspV K n (atspTourOfStable n S)) a =
    corRhs K a - ∑ v ∈ S.1, corCoef K a v
  rw [atsp_dot_split, atspB]
  have hpen : (∑ e : DirEdge (ATSPVert n),
      propInd K (¬ atspAdj n e.1.1 e.1.2 ∧ (atspTourOfStable n S).1 e.1.1 = e.1.2)) = 0 := by
    refine Finset.sum_eq_zero fun e _ => ?_
    exact propInd_neg fun h => h.1 (h.2 ▸ atspTourOfStable_adj n S e.1.1)
  rw [hpen, mul_zero, sub_zero, atspSelectedSet_of_stable]

/-- [PROVED] `corrSlackMatrix K n` appears identically as a submatrix of the slack matrix of
`ATSP(K_N)`. -/
theorem atsp_slack_submatrix (n : ℕ) :
    (slackMatrix (atspA K n) (atspB K n) (atspV K n)).submatrix (atspFaceTour n) id =
      corrSlackMatrix K n := by
  ext x a
  simp only [Matrix.submatrix_apply, id, corrSlackMatrix, Matrix.of_apply]
  rw [atspFaceTour, atsp_slack_of_stable, faceStable, ← corRow_dot_indicator_eq_sum]
  exact slack_faceVertex (K := K) x a

/-- [PROVED] **FMPTW (2012) exponential extended-formulation lower bound for the Asymmetric TSP
polytope `ATSP(K_N)`** (`N = 55 n² - 42 n + 3`): `3 ^ n ≤ 2 ^ n * xc`, i.e., every asymmetric
extended formulation has size at least `(3 / 2) ^ n = 2 ^ Ω(√N)`. -/
theorem atsp_xc_ge (n : ℕ) :
    3 ^ n ≤ 2 ^ n * extensionComplexity (atspA K n) (atspB K n) (atspV K n) :=
  extensionComplexity_ge_exp_of_cor_submatrix (atsp_valid n) (atspFaceTour n) id
    (atsp_slack_submatrix n)

/-- [PROVED] `ATSP(K_N)` exponential bound paired with the exact quadratic vertex count
`N + 42 n = 55 n² + 3`. -/
theorem atsp_xc_ge_graph (n : ℕ) :
    Fintype.card (ATSPVert n) + 42 * n = 55 * n ^ 2 + 3 ∧
      3 ^ n ≤ 2 ^ n * extensionComplexity (atspA K n) (atspB K n) (atspV K n) :=
  ⟨card_atspVert n, atsp_xc_ge n⟩

/-! #### Part 5B: Symmetric TSP Polytope `TSP(K_{3N})` -/

/-- Ambient edge-space dimension `C(3N, 2)` of symmetric `TSP(K_{3N})`. -/
noncomputable def tspDim (n : ℕ) : ℕ := opaqueCard (SymEdge (TSPVert n))

theorem tspDim_eq (n : ℕ) : tspDim n = Fintype.card (SymEdge (TSPVert n)) :=
  opaqueCard_eq _

/-- Enumeration of undirected edges of `K_{V(H_n)}`. -/
noncomputable def tspEdgeEquiv (n : ℕ) : SymEdge (TSPVert n) ≃ Fin (tspDim n) :=
  Fintype.equivFinOfCardEq (tspDim_eq n).symm

/-- Edge coefficient of the penalized FMPTW inequality indexed by `a` on symmetric `TSP(K_{3N})`:
* `corCoef K a v` on the undirected indicator edge `inSymEdge n v`;
* `-(4 n²)` on every undirected edge outside `H_n`;
* `0` on all other edges of `H_n`. -/
noncomputable def tspCoef (K : Type*) [Ring K] (n : ℕ) (a : Fin n → Bool)
    (e : SymEdge (TSPVert n)) : K :=
  @dite K (∃ v : FVert n, e = inSymEdge n v) (Classical.propDecidable _)
    (fun h => corCoef K a (Classical.choose h))
    (fun _ => @ite K (e.1 ∈ (tspGraph n).edgeSet) (Classical.propDecidable _)
      0 (-(4 * (n : K) ^ 2)))

/-- Constraint matrix for symmetric `TSP(K_{3N})`: one valid linear inequality per `a : Fin n → Bool`. -/
noncomputable def tspA (K : Type*) [Ring K] (n : ℕ) :
    Matrix (Fin n → Bool) (Fin (tspDim n)) K :=
  Matrix.of fun a t => tspCoef K n a ((tspEdgeEquiv n).symm t)

/-- Right-hand sides of the symmetric `TSP(K_{3N})` inequalities. -/
def tspB (K : Type*) [Ring K] (n : ℕ) : (Fin n → Bool) → K :=
  fun a => corRhs K a

/-- Vertices of symmetric `TSP(K_{3N})`: edge-indicator vectors of **all** undirected Hamiltonian
cycles of `K_{V(H_n)}`. -/
noncomputable def tspV (K : Type*) [Ring K] (n : ℕ) :
    UndirHamTour (TSPVert n) → Fin (tspDim n) → K :=
  fun T t => undirTourIndicator K T ((tspEdgeEquiv n).symm t)

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem tspCoef_inSymEdge {n : ℕ} (a : Fin n → Bool) (v : FVert n) :
    tspCoef K n a (inSymEdge n v) = corCoef K a v := by
  unfold tspCoef
  have hex : ∃ w : FVert n, inSymEdge n v = inSymEdge n w := ⟨v, rfl⟩
  rw [dif_pos hex]
  congr 1
  exact (inSymEdge_injective n (Classical.choose_spec hex)).symm

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem tsp_dot_split {n : ℕ} (a : Fin n → Bool) (T : UndirHamTour (TSPVert n)) :
    (tspA K n *ᵥ tspV K n T) a =
      (∑ v ∈ tspSelectedSet n T, corCoef K a v) -
      (4 * (n : K) ^ 2) *
        (∑ e : SymEdge (TSPVert n),
          propInd K (e.1 ∉ (tspGraph n).edgeSet ∧ e.1 ∈ T.1)) := by
  have h1 : (tspA K n *ᵥ tspV K n T) a =
      ∑ e : SymEdge (TSPVert n),
        tspCoef K n a e * (if e.1 ∈ T.1 then (1 : K) else 0) := by
    simp only [Matrix.mulVec, dotProduct, tspA, tspV, Matrix.of_apply, undirTourIndicator]
    exact (tspEdgeEquiv n).symm.sum_comp
      (fun e => tspCoef K n a e * (if e.1 ∈ T.1 then (1 : K) else 0))
  rw [h1]
  have hterm : ∀ e : SymEdge (TSPVert n),
      tspCoef K n a e * (if e.1 ∈ T.1 then (1 : K) else 0) =
        (if e ∈ Finset.univ.image (inSymEdge n) then
          if e.1 ∈ T.1 then tspCoef K n a e else 0
        else 0) -
        (4 * (n : K) ^ 2) *
          propInd K (e.1 ∉ (tspGraph n).edgeSet ∧ e.1 ∈ T.1) := by
    intro e
    by_cases h1 : ∃ v : FVert n, e = inSymEdge n v
    · obtain ⟨v, rfl⟩ := h1
      have hmem : inSymEdge n v ∈ Finset.univ.image (inSymEdge n) :=
        Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
      have hnot : ¬ ((inSymEdge n v).1 ∉ (tspGraph n).edgeSet ∧ (inSymEdge n v).1 ∈ T.1) :=
        fun h => h.1 (inSymEdge_mem_edgeSet n v)
      rw [if_pos hmem, propInd_neg hnot, mul_zero, sub_zero]
      by_cases hT : (inSymEdge n v).1 ∈ T.1 <;> simp [hT]
    · have hmem : e ∉ Finset.univ.image (inSymEdge n) := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        rintro ⟨v, rfl⟩
        exact h1 ⟨v, rfl⟩
      rw [if_neg hmem]
      unfold tspCoef
      rw [dif_neg h1]
      by_cases h2 : e.1 ∈ (tspGraph n).edgeSet
      · rw [if_pos h2, propInd_neg (fun h => h.1 h2)]
        ring
      · rw [if_neg h2]
        by_cases hT : e.1 ∈ T.1
        · rw [if_pos hT, propInd_pos ⟨h2, hT⟩]
          ring
        · rw [if_neg hT, propInd_neg (fun h => hT h.2)]
          ring
  rw [Finset.sum_congr rfl fun e _ => hterm e, Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_image (fun v₁ _ v₂ _ h => inSymEdge_injective n h)]
  simp only [tspCoef_inSymEdge, tspSelectedSet, Finset.sum_filter]

/-- Every edge of an undirected Hamiltonian cycle is non-diagonal (when `|V| ≥ 2`). -/
private theorem not_isDiag_of_mem_undirHamTour {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : 2 ≤ Fintype.card V) (T : UndirHamTour V) {e : Sym2 V} (he : e ∈ T.1) :
    ¬ e.IsDiag := by
  obtain ⟨σ, hT⟩ := T.2
  rw [hT] at he
  simp only [undirTourEdges, Finset.mem_image, Finset.mem_univ, true_and] at he
  obtain ⟨u, rfl⟩ := he
  simp only [Sym2.mk_isDiag_iff]
  exact (σ.2.ne_self hcard u).symm

/-- [PROVED] **Validity on symmetric `TSP(K_{3N})`**: every penalized FMPTW inequality holds for
**all** undirected Hamiltonian cycles of the complete simple graph `K_{V(H_n)}`. -/
theorem tsp_valid (n : ℕ) (T : UndirHamTour (TSPVert n)) (a : Fin n → Bool) :
    (tspA K n *ᵥ tspV K n T) a ≤ tspB K n a := by
  rw [tsp_dot_split, tspB]
  by_cases hsub : ∀ e ∈ T.1, e ∈ (tspGraph n).edgeSet
  · have hpen : (∑ e : SymEdge (TSPVert n),
        propInd K (e.1 ∉ (tspGraph n).edgeSet ∧ e.1 ∈ T.1)) = 0 := by
      refine Finset.sum_eq_zero fun e _ => ?_
      exact propInd_neg fun h => h.1 (hsub e.1 h.2)
    rw [hpen, mul_zero, sub_zero, ← corRow_dot_indicator_eq_sum]
    exact corRow_valid (K := K) (tsp_tour_induces_stable hsub) a
  · push Not at hsub
    obtain ⟨e, heT, heNot⟩ := hsub
    have hnd : ¬ e.IsDiag :=
      not_isDiag_of_mem_undirHamTour (by have := nine_le_card_tspVert n; omega) T heT
    let e₀ : SymEdge (TSPVert n) := ⟨e, hnd⟩
    have hpen : (1 : K) ≤ ∑ e' : SymEdge (TSPVert n),
        propInd K (e'.1 ∉ (tspGraph n).edgeSet ∧ e'.1 ∈ T.1) := by
      calc
        (1 : K) = propInd K (e₀.1 ∉ (tspGraph n).edgeSet ∧ e₀.1 ∈ T.1) :=
          (propInd_pos ⟨heNot, heT⟩).symm
        _ ≤ ∑ e' : SymEdge (TSPVert n),
            propInd K (e'.1 ∉ (tspGraph n).edgeSet ∧ e'.1 ∈ T.1) :=
          Finset.single_le_sum
            (f := fun e' : SymEdge (TSPVert n) =>
              propInd K (e'.1 ∉ (tspGraph n).edgeSet ∧ e'.1 ∈ T.1))
            (fun _ _ => propInd_nonneg (K := K)) (Finset.mem_univ e₀)
    have hsum := sum_corCoef_le (K := K) a (tspSelectedSet n T)
    have hnonneg : (0 : K) ≤ 4 * (n : K) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hpen hnonneg
    rw [mul_one] at hmul
    have hrhs := one_le_corRhs (K := K) a
    linarith

/-- The undirected face tour encoding `x ∈ {0, 1}^n` in symmetric `TSP(K_{3N})`. -/
noncomputable def tspFaceTour (n : ℕ) (x : Fin n → Bool) : UndirHamTour (TSPVert n) :=
  tspTourOfStable n (faceStable x)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- [PROVED] Exact slack preservation for every stable set `S` of `G_n` under `tspTourOfStable`:
the slack of `tspTourOfStable n S` in row `a` equals `corRhs K a - ∑ v ∈ S, corCoef K a v`. -/
theorem tsp_slack_of_stable (n : ℕ) (S : StableSet n) (a : Fin n → Bool) :
    slackMatrix (tspA K n) (tspB K n) (tspV K n) (tspTourOfStable n S) a =
      corRhs K a - ∑ v ∈ S.1, corCoef K a v := by
  rw [slackMatrix_apply]
  change tspB K n a - (tspA K n *ᵥ tspV K n (tspTourOfStable n S)) a =
    corRhs K a - ∑ v ∈ S.1, corCoef K a v
  rw [tsp_dot_split, tspB]
  have hpen : (∑ e : SymEdge (TSPVert n),
      propInd K (e.1 ∉ (tspGraph n).edgeSet ∧ e.1 ∈ (tspTourOfStable n S).1)) = 0 := by
    refine Finset.sum_eq_zero fun e _ => ?_
    exact propInd_neg fun h => h.1 (tspTourOfStable_sub n S e.1 h.2)
  rw [hpen, mul_zero, sub_zero, tspSelectedSet_of_stable]

/-- [PROVED] `corrSlackMatrix K n` appears identically as a submatrix of the slack matrix of
symmetric `TSP(K_{3N})`. -/
theorem tsp_slack_submatrix (n : ℕ) :
    (slackMatrix (tspA K n) (tspB K n) (tspV K n)).submatrix (tspFaceTour n) id =
      corrSlackMatrix K n := by
  ext x a
  simp only [Matrix.submatrix_apply, id, corrSlackMatrix, Matrix.of_apply]
  rw [tspFaceTour, tsp_slack_of_stable, faceStable, ← corRow_dot_indicator_eq_sum]
  exact slack_faceVertex (K := K) x a

/-- [PROVED] **FMPTW (2012) exponential extended-formulation lower bound for the Symmetric TSP
polytope `TSP(K_{3N})`** (`3N = 165 n² - 126 n + 9`): `3 ^ n ≤ 2 ^ n * xc`, i.e., every
asymmetric linear extended formulation of `TSP(K_{3N})` (and every polyhedron sandwiched between
`TSP(K_{3N})` and the penalized FMPTW inequalities) requires at least `(3 / 2) ^ n = 2 ^ Ω(√(3N))`
inequalities. -/
theorem tsp_xc_ge (n : ℕ) :
    3 ^ n ≤ 2 ^ n * extensionComplexity (tspA K n) (tspB K n) (tspV K n) :=
  extensionComplexity_ge_exp_of_cor_submatrix (tsp_valid n) (tspFaceTour n) id
    (tsp_slack_submatrix n)

/-- [PROVED] Symmetric `TSP(K_{3N})` exponential lower bound paired with its exact quadratic vertex
count `3N + 126 n = 165 n² + 9`. -/
theorem tsp_xc_ge_graph (n : ℕ) :
    Fintype.card (TSPVert n) + 126 * n = 165 * n ^ 2 + 9 ∧
      3 ^ n ≤ 2 ^ n * extensionComplexity (tspA K n) (tspB K n) (tspV K n) :=
  ⟨card_tspVert n, tsp_xc_ge n⟩

/-- [PROVED] Symmetric `TSP(K_{3N})` exponential lower bound with explicit quadratic upper bound
`|V| ≤ 165 n² + 9`. -/
theorem tsp_xc_ge_quadratic (n : ℕ) :
    Fintype.card (TSPVert n) ≤ 165 * n ^ 2 + 9 ∧
      3 ^ n ≤ 2 ^ n * extensionComplexity (tspA K n) (tspB K n) (tspV K n) :=
  ⟨by have := card_tspVert n; omega, tsp_xc_ge n⟩

end PolytopeBounds

/-! ### Section 6: Concrete Small-Instance Witnesses (`n = 0, 1, 2`) -/

section Witnesses

theorem card_atspVert_zero : Fintype.card (ATSPVert 0) = 3 :=
  Nat.add_right_cancel (m := 42 * 0) (card_atspVert 0)

theorem card_tspVert_zero : Fintype.card (TSPVert 0) = 9 :=
  Nat.add_right_cancel (m := 126 * 0) (card_tspVert 0)

theorem card_atspVert_one : Fintype.card (ATSPVert 1) = 16 :=
  Nat.add_right_cancel (m := 42 * 1) (card_atspVert 1)

theorem card_tspVert_one : Fintype.card (TSPVert 1) = 48 :=
  Nat.add_right_cancel (m := 126 * 1) (card_tspVert 1)

theorem card_atspVert_two : Fintype.card (ATSPVert 2) = 139 :=
  Nat.add_right_cancel (m := 42 * 2) (card_atspVert 2)

theorem card_tspVert_two : Fintype.card (TSPVert 2) = 417 :=
  Nat.add_right_cancel (m := 126 * 2) (card_tspVert 2)

/-- [PROVED] Witness (`n = 2`, 417-vertex complete graph `K_417`): the face tour `tspFaceTour 2 (1, 1)`
has slack exactly `1 = (1 - 2)²` in row `a = (1, 1)`. -/
theorem tsp_slack_faceVertex_two :
    slackMatrix (tspA ℚ 2) (tspB ℚ 2) (tspV ℚ 2)
      (tspFaceTour 2 fun _ => true) (fun _ => true) = 1 := by
  have h := congr_fun (congr_fun (tsp_slack_submatrix (K := ℚ) 2) fun _ => true) fun _ => true
  simp only [Matrix.submatrix_apply, id] at h
  rw [h, corrSlackMatrix, Matrix.of_apply]
  simp
  norm_num

/-- [PROVED] Witness (`n = 2`, 139-vertex complete digraph): the directed face tour
`atspFaceTour 2 (1, 1)` has slack `1 = (1 - 2)²` in row `a = (1, 1)`. -/
theorem atsp_slack_faceVertex_two :
    slackMatrix (atspA ℚ 2) (atspB ℚ 2) (atspV ℚ 2)
      (atspFaceTour 2 fun _ => true) (fun _ => true) = 1 := by
  have h := congr_fun (congr_fun (atsp_slack_submatrix (K := ℚ) 2) fun _ => true) fun _ => true
  simp only [Matrix.submatrix_apply, id] at h
  rw [h, corrSlackMatrix, Matrix.of_apply]
  simp
  norm_num

/-- [PROVED] Witness (`n = 2`, `K_417`): the undirected tour lifting the empty stable set
(off the COR face) has strictly positive slack `3` in row `a = (1, 1)`. -/
theorem tsp_slack_empty_two :
    slackMatrix (tspA ℚ 2) (tspB ℚ 2) (tspV ℚ 2)
      (tspTourOfStable 2 ⟨∅, empty_isStable_two⟩) (fun _ => true) = 3 := by
  rw [tsp_slack_of_stable]
  simp [corRhs, suppCard]
  norm_num

/-- [PROVED] Concrete numerical lower-bound witness at `n = 2`: every extended formulation of
symmetric `TSP(K_417)` (and asymmetric `ATSP(K_139)`) requires at least `3` inequalities. -/
theorem tsp_xc_ge_two_witness :
    3 ≤ extensionComplexity (tspA ℚ 2) (tspB ℚ 2) (tspV ℚ 2) ∧
    3 ≤ extensionComplexity (atspA ℚ 2) (atspB ℚ 2) (atspV ℚ 2) := by
  have h1 := tsp_xc_ge (K := ℚ) 2
  have h2 := atsp_xc_ge (K := ℚ) 2
  omega

end Witnesses

end ComplexityTheory.TSPExtendedFormulation
