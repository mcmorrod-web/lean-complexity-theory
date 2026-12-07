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
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 1-Dimensional Weisfeiler–Leman Refinement and the Cai–Fürer–Immerman Barrier (`[PROVED]`, `[BARRIER]`, `[OPEN]`)

This file formalizes exact 1-dimensional Weisfeiler–Leman (1-WL) color refinement and the
Cai–Fürer–Immerman (1992) parity-gadget barrier for Graph Isomorphism (Woeginger's list #39):

1. **Exact 1-WL Color Refinement** (`[PROVED]`):
   - `WLColor`, `WLColor.base`, `WLColor.refine`: Canonical recursive color trees with
     decidable equality, linear order, and injective multiset refinement (`WLColor.refine_inj`).
   - `wl1Step`, `wl1Color`, `wl1Histogram`, `WL1Indistinguishable`: Iterative neighborhood
     color refinement and round-by-round color histograms over any finite simple graph.
   - `wl1Color_iso`, `wl1_iso_invariant`: Isomorphic graphs have identical 1-WL colorings and
     histograms at every round.
   - `wl1_card_eq_of_indistinguishable`, `wl1_degree_multiset_eq_of_indistinguishable`:
     1-WL preserves vertex count and the full degree sequence (already at round 1).
   - `wl1_regular_constant`, `wl1_indistinguishable_of_regular`: On any `d`-regular graph,
     all vertices receive the exact same canonical color `wl1RegularColor d r` at every round `r`;
     consequently, any two equinumerous `d`-regular graphs are 1-WL indistinguishable.

2. **Concrete 1-WL Barrier Witness (`C₆` vs. `K₃ ⊔ K₃`)** (`[PROVED]`, `[BARRIER]`):
   - `cycle6`, `twoTriangles`: Explicit 2-regular simple graphs on `Fin 6`.
   - `cycle6_wl1_indistinguishable_twoTriangles`: Both are 2-regular on 6 vertices, hence
     1-WL indistinguishable for all refinement rounds.
   - `cycle6_not_iso_twoTriangles`: Non-isomorphic because `twoTriangles` contains a triangle
     while `cycle6` is triangle-free.

3. **Cai–Fürer–Immerman (1992) Twist Construction & Local Automorphism Barrier** (`[PROVED]`, `[BARRIER]`):
   - `CFIVertex`, `cfiGraph`, `twistParity`: The general CFI parity-gadget graph `CFI(G, f)`
     over any finite simple graph `G : SimpleGraph V` and edge-twist vector `f : Sym2 V → Bool`,
     with even-parity inner gadget vertices `inner v S` (`S ⊆ N(v)`, `Even S.card`) and
     edge-endpoint port vertices `port v u b`, twisted across each edge `{u, v}` by `f s(u, v)`.
   - `cfi_iso_of_flipEvenSet`, `cfi_iso_of_flipCut_even`, `cfi_iso_of_flipPair`:
     Swapping ports on any even-sized neighborhood subset `S ⊆ N(v)` (in particular, across
     any pair of incident edges, or along the full cut of any even-degree vertex) yields an
     explicit color-preserving graph isomorphism.
   - `cfi_iso_of_path_move`, `cfi_iso_of_same_parity`: Moving a twist along any walk in `G`
     yields an explicit isomorphism; on any connected base graph `G`, `CFI(G, f)` depends up
     to color-preserving isomorphism ONLY on the global parity `twistParity G f ∈ ZMod 2`.
   - `cfi_not_colorIso_of_ne_parity`: Over ANY finite simple graph `G`, twists of opposite
     global parity have NO color-preserving isomorphism (proved via `ZMod 2` double counting
     between directed edges and `Sym2` edges).
   - `cfi_local_iso`, `cfi_local_iso_deleteEdge`: Removing ANY single base vertex `w` (with
     at least one incident edge) or ANY single base edge `e` makes `CFI(G, f₁)` and
     `CFI(G, f₂)` isomorphic on the entire remaining graph, regardless of global parity —
     formalizing the Cai–Fürer–Immerman local-twist / Duplicator-strategy mechanism.
   - `cfiGraph_three_regular`, `cfi_wl1_indistinguishable`,
     `cfi_not_iso_of_ne_parity_three_regular`: Over any 3-regular base graph `G`, `CFI(G, f)`
     is itself 3-regular (hence 1-WL indistinguishable across all twists `f`), yet any two
     twists of opposite global parity are non-isomorphic even as UNCOLORED simple graphs
     (proved conceptually via the 6-cycle characterization of inner vs. port vertices).
   - Concrete `K₄` witness: `completeK4`, `cfiK4Even`, `cfiK4Odd`, `cfi_even_not_iso_odd`,
     `cfiK4_wl1_indistinguishable`, `cfiK4_local_iso`, `cfiK4_local_iso_deleteEdge`.

## Epistemic Status and Scope

- **`[PROVED]` / `[BARRIER]`**: All theorems in this file are completely proved without
  additional axioms. They establish classical algorithmic and logical barriers explaining why
  1-WL color refinement and local twist-blind combinatorial invariants (including fixed-`k`
  Weisfeiler–Leman / bounded-variable counting logic `C^k`) cannot decide Graph Isomorphism
  in general.
- **`[OPEN]`**: Whether Graph Isomorphism lies in `P` (`GI ∈ P`, Woeginger #39) remains open.
  Babai's quasipolynomial-time (`exp(O((log n)^c))`) algorithm is not formalized here and
  does not resolve `GI ∈ P`. Nothing in this file claims to resolve `GI ∈ P` or `P vs NP`.

## References

- Boris Weisfeiler and Andrei Leman. *The reduction of a graph to canonical form and the
  algebra which appears therein*. Nauchno-Technicheskaya Informatsia, Series 2, 9:12–16, 1968.
- Jin-Yi Cai, Martin Fürer, and Neil Immerman. *An optimal lower bound on the number of
  variables for graph identification*. Combinatorica, 12(4):389–410, 1992.
- László Babai. *Graph isomorphism in quasipolynomial time*. STOC 2016, pp. 684–697.
-/

@[expose] public section

open scoped BigOperators

namespace ComplexityTheory.WeisfeilerLemanCFI

/-! ## Section 1: Exact 1-Dimensional Weisfeiler–Leman Color Refinement (`[PROVED]`) -/

/-- Recursive color trees produced by 1-dimensional Weisfeiler–Leman color refinement.
Canonical multiset refinement is provided by `WLColor.refine`, which stores sorted child
lists under the canonical linear order induced by `WLColor.encode`. -/
inductive WLColor : Type where
  /-- Initial uniform color assigned to all vertices at round `0`. -/
  | base : WLColor
  /-- Refined color node pairing a previous color with a list of neighbor colors. -/
  | node : WLColor → List WLColor → WLColor

namespace WLColor

/-- Injective natural-number encoding of `WLColor` trees via Cantor pairing `Nat.pair`. -/
def encode : WLColor → ℕ
  | .base => 0
  | .node c cs => Nat.pair (encode c) (encodeList cs) + 1
where
  /-- Injective natural-number encoding of lists of `WLColor` trees. -/
  encodeList : List WLColor → ℕ
    | [] => 0
    | x :: xs => Nat.pair (encode x) (encodeList xs) + 1

private theorem encode_injective_aux :
    (∀ c₁ c₂ : WLColor, encode c₁ = encode c₂ → c₁ = c₂) ∧
    (∀ l₁ l₂ : List WLColor, encode.encodeList l₁ = encode.encodeList l₂ → l₁ = l₂) := by
  have h : ∀ n : ℕ,
      (∀ c₁ c₂ : WLColor, encode c₁ < n → encode c₁ = encode c₂ → c₁ = c₂) ∧
      (∀ l₁ l₂ : List WLColor, encode.encodeList l₁ < n →
        encode.encodeList l₁ = encode.encodeList l₂ → l₁ = l₂) := by
    intro n
    induction n with
    | zero =>
      exact ⟨fun _ _ hlt => by omega, fun _ _ hlt => by omega⟩
    | succ n ih =>
      constructor
      · intro c₁ c₂ hlt heq
        cases c₁ with
        | base =>
          cases c₂ with
          | base => rfl
          | node _ _ => simp [encode] at heq
        | node a₁ l₁ =>
          cases c₂ with
          | base => simp [encode] at heq
          | node a₂ l₂ =>
            simp only [encode, Nat.add_right_cancel_iff, Nat.pair_eq_pair] at heq
            have ha_le : encode a₁ ≤ Nat.pair (encode a₁) (encode.encodeList l₁) :=
              Nat.left_le_pair _ _
            have hl_le : encode.encodeList l₁ ≤ Nat.pair (encode a₁) (encode.encodeList l₁) :=
              Nat.right_le_pair _ _
            simp only [encode] at hlt
            have ha : a₁ = a₂ := ih.1 a₁ a₂ (by omega) heq.1
            have hl : l₁ = l₂ := ih.2 l₁ l₂ (by omega) heq.2
            rw [ha, hl]
      · intro l₁ l₂ hlt heq
        cases l₁ with
        | nil =>
          cases l₂ with
          | nil => rfl
          | cons _ _ => simp [encode.encodeList] at heq
        | cons x₁ xs₁ =>
          cases l₂ with
          | nil => simp [encode.encodeList] at heq
          | cons x₂ xs₂ =>
            simp only [encode.encodeList, Nat.add_right_cancel_iff, Nat.pair_eq_pair] at heq
            have hx_le : encode x₁ ≤ Nat.pair (encode x₁) (encode.encodeList xs₁) :=
              Nat.left_le_pair _ _
            have hxs_le :
                encode.encodeList xs₁ ≤ Nat.pair (encode x₁) (encode.encodeList xs₁) :=
              Nat.right_le_pair _ _
            simp only [encode.encodeList] at hlt
            have hx : x₁ = x₂ := ih.1 x₁ x₂ (by omega) heq.1
            have hxs : xs₁ = xs₂ := ih.2 xs₁ xs₂ (by omega) heq.2
            rw [hx, hxs]
  exact ⟨fun c₁ c₂ heq => (h (encode c₁ + 1)).1 c₁ c₂ (Nat.lt_succ_self _) heq,
    fun l₁ l₂ heq => (h (encode.encodeList l₁ + 1)).2 l₁ l₂ (Nat.lt_succ_self _) heq⟩

/-- `WLColor.encode` is injective. -/
theorem encode_injective : Function.Injective encode :=
  fun _ _ heq => encode_injective_aux.1 _ _ heq

/-- Canonical linear order on `WLColor` pulled back from `ℕ` via `encode`. -/
instance : LinearOrder WLColor :=
  LinearOrder.lift' encode encode_injective

/-- Canonical 1-WL color refinement constructor: pairs the previous color `c` with the
sorted representation of the neighbor color multiset `ms`. -/
def refine (c : WLColor) (ms : Multiset WLColor) : WLColor :=
  .node c (ms.sort (· ≤ ·))

/-- `base` is never equal to any refined color. -/
theorem base_ne_refine (c : WLColor) (ms : Multiset WLColor) :
    WLColor.base ≠ WLColor.refine c ms := by
  simp [WLColor.refine]

/-- `WLColor.refine` is injective in both the previous color and the neighbor color multiset. -/
theorem refine_inj {c₁ c₂ : WLColor} {ms₁ ms₂ : Multiset WLColor} :
    WLColor.refine c₁ ms₁ = WLColor.refine c₂ ms₂ ↔ c₁ = c₂ ∧ ms₁ = ms₂ := by
  constructor
  · intro h
    simp only [WLColor.refine, WLColor.node.injEq] at h
    refine ⟨h.1, ?_⟩
    have hcoe : ((ms₁.sort (· ≤ ·) : List WLColor) : Multiset WLColor) =
        ((ms₂.sort (· ≤ ·) : List WLColor) : Multiset WLColor) :=
      congrArg (fun l : List WLColor => (l : Multiset WLColor)) h.2
    simpa [Multiset.sort_eq] using hcoe
  · rintro ⟨rfl, rfl⟩
    rfl

end WLColor

section WL1

variable {V W U : Type*} [Fintype V] [Fintype W] [Fintype U]

/-- One step of 1-WL color refinement on a finite simple graph `G`: each vertex `v` updates
its color `col v` with the multiset of colors of its neighbors in `G`. -/
def wl1Step (G : SimpleGraph V) [DecidableRel G.Adj] (col : V → WLColor) (v : V) : WLColor :=
  WLColor.refine (col v) ((G.neighborFinset v).val.map col)

/-- The 1-WL color of vertex `v` in graph `G` after `r` rounds of color refinement. -/
def wl1Color (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ → V → WLColor
  | 0, _ => WLColor.base
  | r + 1, v => wl1Step G (wl1Color G r) v

/-- The 1-WL color histogram (multiset of vertex colors) of graph `G` after `r` rounds. -/
def wl1Histogram (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) : Multiset WLColor :=
  Finset.univ.val.map (wl1Color G r)

/-- Two finite simple graphs `G` and `H` are **1-WL indistinguishable** if they produce the
exact same color histogram at every refinement round `r : ℕ`. -/
def WL1Indistinguishable (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj] : Prop :=
  ∀ r : ℕ, wl1Histogram G r = wl1Histogram H r

theorem WL1Indistinguishable.refl (G : SimpleGraph V) [DecidableRel G.Adj] :
    WL1Indistinguishable G G :=
  fun _ => rfl

theorem WL1Indistinguishable.symm {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (h : WL1Indistinguishable G H) :
    WL1Indistinguishable H G :=
  fun r => (h r).symm

theorem WL1Indistinguishable.trans {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] {K : SimpleGraph U} [DecidableRel K.Adj]
    (h₁ : WL1Indistinguishable G H) (h₂ : WL1Indistinguishable H K) :
    WL1Indistinguishable G K :=
  fun r => (h₁ r).trans (h₂ r)

/-- Under a graph isomorphism `φ : G ≃g H`, the neighborhood finset of `φ v` is the image
of the neighborhood finset of `v` under `φ`. -/
theorem neighborFinset_map_iso {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (φ : G ≃g H) (v : V) :
    H.neighborFinset (φ v) = (G.neighborFinset v).map φ.toEquiv.toEmbedding := by
  ext w
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · intro hadj
    refine ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩
    have h' : H.Adj (φ v) (φ (φ.symm w)) := by simpa [φ.apply_symm_apply] using hadj
    exact φ.map_rel_iff.mp h'
  · rintro ⟨u, hu, rfl⟩
    exact φ.map_rel_iff.mpr hu

/-- **1-WL Vertex-Color Isomorphism Equivariance** (`[PROVED]`): Any graph isomorphism
`φ : G ≃g H` preserves 1-WL vertex colors at every refinement round `r`. -/
theorem wl1Color_iso {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (φ : G ≃g H) (r : ℕ) (v : V) :
    wl1Color H r (φ v) = wl1Color G r v := by
  induction r generalizing v with
  | zero => rfl
  | succ r ih =>
    simp only [wl1Color, wl1Step, ih v, neighborFinset_map_iso φ v]
    congr 1
    rw [Finset.map_val, Multiset.map_map]
    exact Multiset.map_congr rfl fun u _ => ih u

/-- **1-WL Isomorphism Invariance** (`[PROVED]`): Isomorphic finite simple graphs are
1-WL indistinguishable across all refinement rounds. -/
theorem wl1_iso_invariant {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (φ : G ≃g H) :
    WL1Indistinguishable G H := by
  intro r
  unfold wl1Histogram
  have huniv : (Finset.univ : Finset W) =
      (Finset.univ : Finset V).map φ.toEquiv.toEmbedding := by
    ext w
    simp only [Finset.mem_univ, Finset.mem_map, Equiv.coe_toEmbedding, true_iff]
    exact ⟨φ.symm w, trivial, φ.apply_symm_apply w⟩
  rw [huniv, Finset.map_val, Multiset.map_map]
  symm
  exact Multiset.map_congr rfl fun v _ => wl1Color_iso φ r v

/-- The cardinality of the 1-WL color histogram equals the number of vertices. -/
theorem wl1Histogram_card (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) :
    (wl1Histogram G r).card = Fintype.card V := by
  simp [wl1Histogram]

/-- 1-WL indistinguishable graphs have the same number of vertices. -/
theorem wl1_card_eq_of_indistinguishable {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (h : WL1Indistinguishable G H) :
    Fintype.card V = Fintype.card W := by
  have h0 := congrArg Multiset.card (h 0)
  simpa [wl1Histogram_card] using h0

/-- After 1 refinement round, each vertex's 1-WL color encodes its exact degree. -/
theorem wl1Color_one (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    wl1Color G 1 v = WLColor.refine WLColor.base (Multiset.replicate (G.degree v) WLColor.base) := by
  simp only [wl1Color, wl1Step]
  congr 1
  rw [Multiset.map_const']
  simp [SimpleGraph.card_neighborFinset_eq_degree]

/-- 1-WL indistinguishable graphs have the exact same degree multiset (already determined
at refinement round `1`). -/
theorem wl1_degree_multiset_eq_of_indistinguishable {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (h : WL1Indistinguishable G H) :
    Finset.univ.val.map (fun v => G.degree v) = Finset.univ.val.map (fun w => H.degree w) := by
  let extractDeg : WLColor → ℕ
    | .base => 0
    | .node _ cs => cs.length
  have h1 := congrArg (Multiset.map extractDeg) (h 1)
  have hG : (wl1Histogram G 1).map extractDeg = Finset.univ.val.map (fun v => G.degree v) := by
    unfold wl1Histogram
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun v _ => ?_
    simp only [Function.comp_apply, wl1Color_one, WLColor.refine, extractDeg]
    rw [Multiset.length_sort, Multiset.card_replicate]
  have hH : (wl1Histogram H 1).map extractDeg = Finset.univ.val.map (fun w => H.degree w) := by
    unfold wl1Histogram
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun w _ => ?_
    simp only [Function.comp_apply, wl1Color_one, WLColor.refine, extractDeg]
    rw [Multiset.length_sort, Multiset.card_replicate]
  rw [hG, hH] at h1
  exact h1

/-- Canonical 1-WL color assigned to every vertex of a `d`-regular graph after `r` rounds. -/
def wl1RegularColor (d : ℕ) : ℕ → WLColor
  | 0 => WLColor.base
  | r + 1 => WLColor.refine (wl1RegularColor d r) (Multiset.replicate d (wl1RegularColor d r))

/-- **Regular-Graph 1-WL Collapse** (`[PROVED]`): If `G` is `d`-regular, then at every round
`r`, every vertex of `G` receives the exact same canonical color `wl1RegularColor d r`. -/
theorem wl1_regular_constant {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hG : G.IsRegularOfDegree d) (r : ℕ) (v : V) :
    wl1Color G r v = wl1RegularColor d r := by
  induction r generalizing v with
  | zero => rfl
  | succ r ih =>
    simp only [wl1Color, wl1Step, wl1RegularColor, ih v]
    congr 1
    have hmap : (G.neighborFinset v).val.map (wl1Color G r) =
        (G.neighborFinset v).val.map (fun _ => wl1RegularColor d r) :=
      Multiset.map_congr rfl fun u _ => ih u
    rw [hmap, Multiset.map_const']
    simp [SimpleGraph.card_neighborFinset_eq_degree, hG v]

/-- The 1-WL histogram of a `d`-regular graph on `n` vertices is purely uniform. -/
theorem wl1Histogram_regular {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hG : G.IsRegularOfDegree d) (r : ℕ) :
    wl1Histogram G r = Multiset.replicate (Fintype.card V) (wl1RegularColor d r) := by
  unfold wl1Histogram
  have hmap : Finset.univ.val.map (wl1Color G r) =
      Finset.univ.val.map (fun _ => wl1RegularColor d r) :=
    Multiset.map_congr rfl fun v _ => wl1_regular_constant hG r v
  rw [hmap, Multiset.map_const']
  rfl

/-- **1-WL Regular-Graph Barrier** (`[PROVED]`, `[BARRIER]`): Any two `d`-regular finite
simple graphs with the same number of vertices are 1-WL indistinguishable, regardless of
whether they are isomorphic. -/
theorem wl1_indistinguishable_of_regular {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] {d : ℕ}
    (hG : G.IsRegularOfDegree d) (hH : H.IsRegularOfDegree d)
    (hcard : Fintype.card V = Fintype.card W) :
    WL1Indistinguishable G H := by
  intro r
  rw [wl1Histogram_regular hG r, wl1Histogram_regular hH r, hcard]

end WL1

/-! ## Section 2: Concrete 1-WL Counterexample (`C₆` vs. `K₃ ⊔ K₃`) (`[PROVED]`, `[BARRIER]`) -/

/-- The 6-cycle `C₆` on `Fin 6`. -/
def cycle6 : SimpleGraph (Fin 6) where
  Adj i j := (i.val + 1) % 6 = j.val ∨ (j.val + 1) % 6 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by rcases h with h | h <;> omega⟩

instance : DecidableRel cycle6.Adj := fun _ _ => by
  unfold cycle6; dsimp; infer_instance

/-- The disjoint union of two triangles `K₃ ⊔ K₃` on `Fin 6` (`{0,1,2}` and `{3,4,5}`). -/
def twoTriangles : SimpleGraph (Fin 6) where
  Adj i j := i ≠ j ∧ (i.val < 3 ↔ j.val < 3)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel twoTriangles.Adj := fun _ _ => by
  unfold twoTriangles; dsimp; infer_instance

/-- `C₆` is 2-regular. -/
theorem cycle6_regular : cycle6.IsRegularOfDegree 2 := by
  intro v
  fin_cases v <;> decide

/-- `K₃ ⊔ K₃` is 2-regular. -/
theorem twoTriangles_regular : twoTriangles.IsRegularOfDegree 2 := by
  intro v
  fin_cases v <;> decide

/-- **Concrete 1-WL Failure (`C₆` vs. `K₃ ⊔ K₃`)** (`[PROVED]`, `[BARRIER]`):
`cycle6` and `twoTriangles` have identical 1-WL color histograms at every refinement round. -/
theorem cycle6_wl1_indistinguishable_twoTriangles :
    WL1Indistinguishable cycle6 twoTriangles :=
  wl1_indistinguishable_of_regular cycle6_regular twoTriangles_regular rfl

/-- `C₆` is triangle-free. -/
theorem cycle6_triangle_free :
    ∀ u v w : Fin 6, ¬ (cycle6.Adj u v ∧ cycle6.Adj v w ∧ cycle6.Adj w u) := by
  decide

/-- `K₃ ⊔ K₃` contains the triangle `0 - 1 - 2`. -/
theorem twoTriangles_has_triangle :
    twoTriangles.Adj 0 1 ∧ twoTriangles.Adj 1 2 ∧ twoTriangles.Adj 2 0 := by
  decide

/-- **Concrete Non-Isomorphism (`C₆ ≇ K₃ ⊔ K₃`)** (`[PROVED]`): `cycle6` and `twoTriangles`
are not isomorphic, witnessing that 1-WL fails to separate non-isomorphic graphs. -/
theorem cycle6_not_iso_twoTriangles : ¬ Nonempty (cycle6 ≃g twoTriangles) := by
  rintro ⟨φ⟩
  obtain ⟨h01, h12, h20⟩ := twoTriangles_has_triangle
  exact cycle6_triangle_free (φ.symm 0) (φ.symm 1) (φ.symm 2)
    ⟨φ.symm.map_rel_iff.mpr h01, φ.symm.map_rel_iff.mpr h12, φ.symm.map_rel_iff.mpr h20⟩

/-! ## Section 3: Cai–Fürer–Immerman (1992) Gadget Construction & Twist Algebra (`[PROVED]`) -/

/-- Embedding of `Bool` into `ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
def boolToZ2 (b : Bool) : ZMod 2 := if b then 1 else 0

theorem boolToZ2_false : boolToZ2 false = 0 := rfl
theorem boolToZ2_true : boolToZ2 true = 1 := rfl

theorem boolToZ2_not (b : Bool) : boolToZ2 (!b) = boolToZ2 b + 1 := by
  cases b <;> decide

theorem boolToZ2_xor (a b : Bool) : boolToZ2 (a ^^ b) = boolToZ2 a + boolToZ2 b := by
  cases a <;> cases b <;> decide

theorem boolToZ2_injective : Function.Injective boolToZ2 := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem sum_boolToZ2_eq_card_filter {α : Type*} (s : Finset α) (p : α → Bool) :
    ∑ x ∈ s, boolToZ2 (p x) = ((s.filter (fun x => p x = true)).card : ZMod 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.filter_insert]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, boolToZ2_false, zero_add, ih]
    · simp only [↓reduceIte, boolToZ2_true]
      rw [Finset.card_insert_of_notMem (by simp [ha]), Nat.cast_add, Nat.cast_one, ih, add_comm]

theorem even_card_iff_zmod2_eq_zero (n : ℕ) : Even n ↔ (n : ZMod 2) = 0 := by
  rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

/-- Flip the twist bit on a single unordered edge `e : Sym2 V`. -/
def flipEdge {V : Type*} [DecidableEq V] (f : Sym2 V → Bool) (e : Sym2 V) : Sym2 V → Bool :=
  fun e' => if e' = e then !f e' else f e'

theorem flipEdge_self {V : Type*} [DecidableEq V] (f : Sym2 V → Bool) (e : Sym2 V) :
    flipEdge (flipEdge f e) e = f := by
  funext e'
  by_cases h : e' = e <;> simp [flipEdge, h]

theorem flipEdge_comm {V : Type*} [DecidableEq V] (f : Sym2 V → Bool) (e₁ e₂ : Sym2 V) :
    flipEdge (flipEdge f e₁) e₂ = flipEdge (flipEdge f e₂) e₁ := by
  funext e'
  by_cases h1 : e' = e₁
  · subst h1
    by_cases h2 : e' = e₂
    · subst h2; simp [flipEdge]
    · simp [flipEdge, h2]
  · by_cases h2 : e' = e₂
    · subst h2; simp [flipEdge, h1]
    · simp [flipEdge, h1, h2]

/-- Flip the twist bit on all edges incident to vertex `v` whose opposite endpoint lies in `T`. -/
def flipEdges {V : Type*} [DecidableEq V] (f : Sym2 V → Bool) (v : V) (T : Finset V) :
    Sym2 V → Bool :=
  fun e => if ∃ u ∈ T, e = s(v, u) then !f e else f e

/-- Flip the twist bit on ALL edges incident to vertex `v` (the cut around `v`). -/
def flipCut {V : Type*} [DecidableEq V] (f : Sym2 V → Bool) (v : V) : Sym2 V → Bool :=
  fun e => if v ∈ e then !f e else f e

/-- Global `ZMod 2` twist parity `∑_{e ∈ E(G)} f(e)` of an edge-twist assignment `f` on `G`. -/
def twistParity {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : Sym2 V → Bool) : ZMod 2 :=
  ∑ e ∈ G.edgeFinset, boolToZ2 (f e)

theorem twistParity_flipEdge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : Sym2 V → Bool) {e : Sym2 V}
    (he : e ∈ G.edgeFinset) :
    twistParity G (flipEdge f e) = twistParity G f + 1 := by
  unfold twistParity
  rw [← Finset.add_sum_erase _ _ he, ← Finset.add_sum_erase _ (fun e' => boolToZ2 (f e')) he]
  have hrest :
      ∑ x ∈ G.edgeFinset.erase e, boolToZ2 (flipEdge f e x) =
      ∑ x ∈ G.edgeFinset.erase e, boolToZ2 (f x) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hne : x ≠ e := (Finset.mem_erase.mp hx).1
    simp [flipEdge, hne]
  rw [hrest]
  simp only [flipEdge, ↓reduceIte, boolToZ2_not]
  ring

theorem twistParity_flipEdge_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : Sym2 V → Bool) {e₁ e₂ : Sym2 V}
    (h1 : e₁ ∈ G.edgeFinset) (h2 : e₂ ∈ G.edgeFinset) :
    twistParity G (flipEdge (flipEdge f e₁) e₂) = twistParity G f := by
  rw [twistParity_flipEdge G _ h2, twistParity_flipEdge G _ h1]
  have h2z : (1 : ZMod 2) + 1 = 0 := by decide
  rw [add_assoc, h2z, add_zero]

/-- Double-counting lemma over `ZMod 2`: summing a function `g v u` over all directed edges
`(v, u)` of `G` equals summing `h e` over undirected edges `e = s(v, u) ∈ G.edgeFinset`
whenever `g v u + g u v = h s(v, u)` on every edge. -/
theorem sum_directed_edges_eq_sum_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (g : V → V → ZMod 2) (h : Sym2 V → ZMod 2)
    (hpair : ∀ u v : V, G.Adj u v → g u v + g v u = h s(u, v)) :
    ∑ v : V, ∑ u ∈ G.neighborFinset v, g v u = ∑ e ∈ G.edgeFinset, h e := by
  let darts : Finset (V × V) := Finset.univ.filter (fun p => G.Adj p.1 p.2)
  have h1 : ∑ v : V, ∑ u ∈ G.neighborFinset v, g v u = ∑ p ∈ darts, g p.1 p.2 := by
    calc
      ∑ v : V, ∑ u ∈ G.neighborFinset v, g v u
          = ∑ v : V, ∑ u : V, if G.Adj v u then g v u else 0 := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext u
            simp [SimpleGraph.mem_neighborFinset]
      _ = ∑ p : V × V, if G.Adj p.1 p.2 then g p.1 p.2 else 0 := by
            rw [Fintype.sum_prod_type]
      _ = ∑ p ∈ darts, g p.1 p.2 := by
            rw [← Finset.sum_filter]
  rw [h1]
  have hmaps : ∀ p ∈ darts, s(p.1, p.2) ∈ G.edgeFinset := by
    intro p hp
    have hadj : G.Adj p.1 p.2 := (Finset.mem_filter.mp hp).2
    simpa [SimpleGraph.mem_edgeFinset] using hadj
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun e he => ?_
  induction e using Sym2.ind with
  | _ a b =>
    have hadj : G.Adj a b := (SimpleGraph.mem_edgeFinset).mp he
    have hne : a ≠ b := G.ne_of_adj hadj
    have hfiber :
        darts.filter (fun p => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [darts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
      constructor
      · rintro ⟨_, hxy⟩
        exact hxy
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hadj, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨hadj.symm, Or.inr ⟨rfl, rfl⟩⟩
    rw [hfiber, Finset.sum_pair]
    · exact hpair a b hadj
    · intro hEq
      exact hne (Prod.mk.inj hEq).1

/-- Even cardinality is preserved under symmetric difference of finite sets. -/
theorem even_card_symmDiff {α : Type*} [DecidableEq α] {S T : Finset α}
    (hS : Even S.card) (hT : Even T.card) : Even (symmDiff S T).card := by
  have hsd : (symmDiff S T).card = (S \ T).card + (T \ S).card := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have h1 : (S \ T).card + (S ∩ T).card = S.card := Finset.card_sdiff_add_card_inter S T
  have h2 : (T \ S).card + (T ∩ S).card = T.card := Finset.card_sdiff_add_card_inter T S
  have hcomm : (T ∩ S).card = (S ∩ T).card := by rw [Finset.inter_comm]
  rcases hS with ⟨k, hk⟩
  rcases hT with ⟨m, hm⟩
  refine ⟨k + m - (S ∩ T).card, ?_⟩
  omega

/-- Vertex set of the Cai–Fürer–Immerman (1992) gadget graph `CFI(G, f)` over a finite
simple graph `G : SimpleGraph V`:
- `inner v S hsub heven`: an inner parity-gadget vertex at base vertex `v`, labeled by an
  even-cardinality subset `S ⊆ N(v)` of neighbors of `v`;
- `port v u hadj b`: one of the two outer port vertices (`b ∈ {false, true}`) at base vertex
  `v` facing adjacent base vertex `u`. -/
inductive CFIVertex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Type _ where
  | inner (v : V) (S : Finset V) (hsub : S ⊆ G.neighborFinset v) (heven : Even S.card) :
      CFIVertex G
  | port (v u : V) (hadj : G.Adj v u) (b : Bool) : CFIVertex G

namespace CFIVertex

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The base graph vertex `v ∈ V` to which a CFI vertex belongs. -/
def base : CFIVertex G → V
  | .inner v _ _ _ => v
  | .port v _ _ _ => v

/-- Whether a CFI vertex is an inner parity-gadget vertex. -/
def isInner : CFIVertex G → Bool
  | .inner _ _ _ _ => true
  | .port _ _ _ _ => false

/-- Whether a CFI vertex is a port belonging to the base edge `e : Sym2 V`. -/
def isPortOf (e : Sym2 V) : CFIVertex G → Prop
  | .inner _ _ _ _ => False
  | .port v u _ _ => s(v, u) = e

instance (e : Sym2 V) (x : CFIVertex G) : Decidable (x.isPortOf e) := by
  cases x <;> unfold isPortOf <;> infer_instance

/-- Canonical all-empty (zero-parity) inner vertex at base vertex `v`. -/
def zeroInner (v : V) : CFIVertex G :=
  .inner v ∅ (Finset.empty_subset _) ⟨0, rfl⟩

/-- Explicit decidable equality for `CFIVertex G`. -/
instance : DecidableEq (CFIVertex G) := fun x y =>
  match x, y with
  | .inner v₁ S₁ _ _, .inner v₂ S₂ _ _ =>
    if hv : v₁ = v₂ then
      if hS : S₁ = S₂ then
        isTrue (by subst hv; subst hS; rfl)
      else
        isFalse (fun h => hS (by cases h; rfl))
    else
      isFalse (fun h => hv (by cases h; rfl))
  | .port v₁ u₁ _ b₁, .port v₂ u₂ _ b₂ =>
    if hv : v₁ = v₂ then
      if hu : u₁ = u₂ then
        if hb : b₁ = b₂ then
          isTrue (by subst hv; subst hu; subst hb; rfl)
        else
          isFalse (fun h => hb (by cases h; rfl))
      else
        isFalse (fun h => hu (by cases h; rfl))
    else
      isFalse (fun h => hv (by cases h; rfl))
  | .inner _ _ _ _, .port _ _ _ _ => isFalse (fun h => by cases h)
  | .port _ _ _ _, .inner _ _ _ _ => isFalse (fun h => by cases h)

/-- Explicit equivalence witnessing `Fintype (CFIVertex G)`. -/
def equivSum :
    CFIVertex G ≃
      (Σ v : V, { S : Finset V // S ⊆ G.neighborFinset v ∧ Even S.card }) ⊕
      (Σ _ : { p : V × V // G.Adj p.1 p.2 }, Bool) where
  toFun
    | .inner v S hsub heven => Sum.inl ⟨v, ⟨S, hsub, heven⟩⟩
    | .port v u hadj b => Sum.inr ⟨⟨(v, u), hadj⟩, b⟩
  invFun
    | Sum.inl ⟨v, ⟨S, hsub, heven⟩⟩ => .inner v S hsub heven
    | Sum.inr ⟨⟨(v, u), hadj⟩, b⟩ => .port v u hadj b
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨v, ⟨S, hsub, heven⟩⟩ | ⟨⟨⟨v, u⟩, hadj⟩, b⟩ <;> rfl

instance : Fintype (CFIVertex G) :=
  Fintype.ofEquiv _ equivSum.symm

end CFIVertex

/-- Adjacency relation of the Cai–Fürer–Immerman graph `CFI(G, f)`:
- Inner-to-port edges: `inner v S` is adjacent to `port v u b` iff `b = decide (u ∈ S)`.
- Port-to-port (twisted) edges: `port v u b₁` is adjacent to `port u v b₂` iff
  `b₂ = (b₁ ^^ f s(v, u))`. -/
def cfiAdj {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : Sym2 V → Bool) : CFIVertex G → CFIVertex G → Prop
  | .inner v₁ S _ _, .port v₂ u _ b => v₁ = v₂ ∧ b = decide (u ∈ S)
  | .port v₁ u _ b, .inner v₂ S _ _ => v₂ = v₁ ∧ b = decide (u ∈ S)
  | .port v₁ u₁ _ b₁, .port v₂ u₂ _ b₂ => v₁ = u₂ ∧ u₁ = v₂ ∧ b₂ = (b₁ ^^ f s(v₁, u₁))
  | .inner _ _ _ _, .inner _ _ _ _ => False

instance {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : Sym2 V → Bool) : DecidableRel (cfiAdj G f) := fun x y => by
  cases x <;> cases y <;> unfold cfiAdj <;> infer_instance

/-- The Cai–Fürer–Immerman simple graph `CFI(G, f)` over base graph `G` and edge-twist `f`. -/
def cfiGraph {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : Sym2 V → Bool) : SimpleGraph (CFIVertex G) where
  Adj := cfiAdj G f
  symm := ⟨fun x y h => by
    cases x with
    | inner v₁ S₁ hsub₁ heven₁ =>
      cases y with
      | inner _ _ _ _ => exact h
      | port v₂ u₂ hadj₂ b₂ => exact h
    | port v₁ u₁ hadj₁ b₁ =>
      cases y with
      | inner v₂ S₂ hsub₂ heven₂ => exact h
      | port v₂ u₂ hadj₂ b₂ =>
        rcases h with ⟨rfl, rfl, hb⟩
        refine ⟨rfl, rfl, ?_⟩
        rw [hb, Sym2.eq_swap]
        cases b₁ <;> cases f s(u₁, v₁) <;> rfl⟩
  loopless := ⟨fun x h => by
    cases x with
    | inner _ _ _ _ => exact h
    | port v u hadj _ =>
      exact G.ne_of_adj hadj h.1⟩

instance {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : Sym2 V → Bool) : DecidableRel (cfiGraph G f).Adj :=
  inferInstanceAs (DecidableRel (cfiAdj G f))

/-- Base-color class of a CFI vertex: inner vertices at `v` share a color class, and each
directed port pair `{port v u false, port v u true}` forms a 2-element color class. -/
inductive CFIColor (V : Type*) where
  | inner (v : V) : CFIColor V
  | port (v u : V) : CFIColor V
  deriving DecidableEq

/-- The canonical CFI base color of a vertex in `CFIVertex G`. -/
def CFIVertex.color {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] : CFIVertex G → CFIColor V
  | .inner v _ _ _ => .inner v
  | .port v u _ _ => .port v u

/-- A **color-preserving CFI isomorphism** between `CFI(G, f₁)` and `CFI(G, f₂)`: a graph
isomorphism that maps every vertex to a vertex of the same base color class. -/
structure CFIColorIso {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f₁ f₂ : Sym2 V → Bool) where
  /-- Underlying graph isomorphism `CFI(G, f₁) ≃g CFI(G, f₂)`. -/
  iso : cfiGraph G f₁ ≃g cfiGraph G f₂
  /-- Preservation of CFI color classes. -/
  color_eq : ∀ x : CFIVertex G, (iso x).color = x.color

namespace CFIColorIso

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Identity color-preserving isomorphism. -/
def refl (f : Sym2 V → Bool) : CFIColorIso G f f where
  iso := SimpleGraph.Iso.refl
  color_eq _ := rfl

/-- Composition of color-preserving CFI isomorphisms. -/
def trans {f₁ f₂ f₃ : Sym2 V → Bool} (φ : CFIColorIso G f₁ f₂) (ψ : CFIColorIso G f₂ f₃) :
    CFIColorIso G f₁ f₃ where
  iso := φ.iso.trans ψ.iso
  color_eq x := by
    change (ψ.iso (φ.iso x)).color = x.color
    rw [ψ.color_eq, φ.color_eq]

/-- Inverse of a color-preserving CFI isomorphism. -/
def symm {f₁ f₂ : Sym2 V → Bool} (φ : CFIColorIso G f₁ f₂) : CFIColorIso G f₂ f₁ where
  iso := φ.iso.symm
  color_eq x := by
    have h := φ.color_eq (φ.iso.symm x)
    simpa [φ.iso.apply_symm_apply] using h.symm

/-- If two twists `f₁, f₂` agree on all edges of `G`, `CFI(G, f₁)` and `CFI(G, f₂)` are
color-preservingly isomorphic via the identity map. -/
def of_eq_on_edges {f₁ f₂ : Sym2 V → Bool} (heq : ∀ e ∈ G.edgeFinset, f₁ e = f₂ e) :
    CFIColorIso G f₁ f₂ where
  iso :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := by
        intro x y
        cases x with
        | inner _ _ _ _ => cases y <;> rfl
        | port v₁ u₁ hadj₁ b₁ =>
          cases y with
          | inner _ _ _ _ => rfl
          | port v₂ u₂ hadj₂ b₂ =>
            have hmem : s(v₁, u₁) ∈ G.edgeFinset := (SimpleGraph.mem_edgeFinset).mpr hadj₁
            simp [cfiGraph, cfiAdj, heq s(v₁, u₁) hmem] }
  color_eq _ := rfl

/-- Color-preserving isomorphisms preserve the base vertex `x.base`. -/
theorem base_eq {f₁ f₂ : Sym2 V → Bool} (φ : CFIColorIso G f₁ f₂) (x : CFIVertex G) :
    (φ.iso x).base = x.base := by
  have hc := φ.color_eq x
  cases hx : φ.iso x <;> cases x <;> simp [CFIVertex.color, CFIVertex.base, hx] at hc ⊢
  · exact hc
  · exact hc.1

/-- Color-preserving isomorphisms preserve the predicate `isPortOf e`. -/
theorem isPortOf_iff {f₁ f₂ : Sym2 V → Bool} (φ : CFIColorIso G f₁ f₂) (e : Sym2 V)
    (x : CFIVertex G) :
    (φ.iso x).isPortOf e ↔ x.isPortOf e := by
  have hc := φ.color_eq x
  cases hx : φ.iso x <;> cases x <;> simp [CFIVertex.color, CFIVertex.isPortOf, hx] at hc ⊢
  rcases hc with ⟨rfl, rfl⟩
  rfl

end CFIColorIso

/-! ### Section 3.1: CFI Twist-Invariance & Path-Move Lemmas (`[PROVED]`) -/

section TwistInvariance

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Local port-and-inner flip map at a single base vertex `v` over an even-cardinality
subset `T ⊆ N(v)`: flips `S ↦ symmDiff S T` on inner vertices at `v` and swaps the port
bit `b ↦ !b` on ports `(v, u)` with `u ∈ T`. -/
def cfiFlipMap (v : V) (T : Finset V) (hTsub : T ⊆ G.neighborFinset v) (hTeven : Even T.card) :
    CFIVertex G → CFIVertex G
  | .inner w S hsub heven =>
    if hw : w = v then
      .inner w (symmDiff S T)
        (by
          subst hw
          intro u hu
          rcases Finset.mem_symmDiff.mp hu with ⟨hS, _⟩ | ⟨hT, _⟩
          · exact hsub hS
          · exact hTsub hT)
        (even_card_symmDiff heven hTeven)
    else
      .inner w S hsub heven
  | .port w u hadj b =>
    if w = v ∧ u ∈ T then .port w u hadj (!b) else .port w u hadj b

theorem cfiFlipMap_involutive (v : V) (T : Finset V) (hTsub : T ⊆ G.neighborFinset v)
    (hTeven : Even T.card) (x : CFIVertex G) :
    cfiFlipMap v T hTsub hTeven (cfiFlipMap v T hTsub hTeven x) = x := by
  cases x with
  | inner w S hsub heven =>
    by_cases hw : w = v
    · simp only [cfiFlipMap, hw, ↓reduceDIte]
      congr 1
      exact symmDiff_symmDiff_cancel_right T S
    · simp [cfiFlipMap, hw]
  | port w u hadj b =>
    by_cases h : w = v ∧ u ∈ T
    · simp [cfiFlipMap, h]
    · simp [cfiFlipMap, h]

omit [Fintype V] [DecidableEq V] in
/-- Helper equivalence for `flipEdges`: for an edge `s(w, u)` of a simple graph, `s(w, u)`
has the form `s(v, t)` with `t ∈ T` iff either (`w = v` and `u ∈ T`) or (`u = v` and `w ∈ T`). -/
private theorem exists_mem_sym2_eq_iff {w u v : V} {T : Finset V} :
    (∃ t ∈ T, s(w, u) = s(v, t)) ↔ (w = v ∧ u ∈ T) ∨ (u = v ∧ w ∈ T) := by
  constructor
  · rintro ⟨t, ht, hEq⟩
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, ht⟩
    · exact Or.inr ⟨rfl, ht⟩
  · rintro (⟨rfl, hu⟩ | ⟨rfl, hw⟩)
    · exact ⟨u, hu, rfl⟩
    · exact ⟨w, hw, Sym2.eq_swap⟩

/-- **CFI Even-Subset Flip Lemma** (`[PROVED]`): Swapping the ports on ANY even-cardinality
subset `T ⊆ N(v)` at base vertex `v` yields an explicit color-preserving graph isomorphism
`CFI(G, f) ≃g CFI(G, flipEdges f v T)`. -/
def cfi_iso_of_flipEvenSet (f : Sym2 V → Bool) (v : V) (T : Finset V)
    (hTsub : T ⊆ G.neighborFinset v) (hTeven : Even T.card) :
    CFIColorIso G f (flipEdges f v T) where
  iso :=
    { toEquiv :=
        { toFun := cfiFlipMap v T hTsub hTeven
          invFun := cfiFlipMap v T hTsub hTeven
          left_inv := cfiFlipMap_involutive v T hTsub hTeven
          right_inv := cfiFlipMap_involutive v T hTsub hTeven }
      map_rel_iff' := by
        intro x y
        cases x with
        | inner w₁ S₁ hsub₁ heven₁ =>
          cases y with
          | inner w₂ S₂ hsub₂ heven₂ =>
            by_cases h1 : w₁ = v <;> by_cases h2 : w₂ = v <;>
              simp [cfiFlipMap, h1, h2, cfiGraph, cfiAdj]
          | port w₂ u₂ hadj₂ b₂ =>
            by_cases h1 : w₁ = v <;> by_cases h2 : w₂ = v ∧ u₂ ∈ T
            · simp only [Equiv.coe_fn_mk, cfiFlipMap, dif_pos h1, if_pos h2, cfiGraph, cfiAdj]
              have hmem : decide (u₂ ∈ symmDiff S₁ T) = !(decide (u₂ ∈ S₁)) := by
                by_cases hu : u₂ ∈ S₁ <;> simp [Finset.mem_symmDiff, hu, h2.2]
              rw [hmem]
              cases b₂ <;> cases decide (u₂ ∈ S₁) <;> simp
            · simp only [Equiv.coe_fn_mk, cfiFlipMap, dif_pos h1, if_neg h2, cfiGraph, cfiAdj]
              constructor
              · rintro ⟨hw, hb⟩
                have huT : u₂ ∉ T := fun hu => h2 ⟨hw.symm.trans h1, hu⟩
                exact ⟨hw, by simpa [Finset.mem_symmDiff, huT] using hb⟩
              · rintro ⟨hw, hb⟩
                have huT : u₂ ∉ T := fun hu => h2 ⟨hw.symm.trans h1, hu⟩
                exact ⟨hw, by simpa [Finset.mem_symmDiff, huT] using hb⟩
            · simp only [Equiv.coe_fn_mk, cfiFlipMap, dif_neg h1, if_pos h2, cfiGraph, cfiAdj]
              constructor
              · rintro ⟨hw, _⟩; exact absurd (hw.trans h2.1) h1
              · rintro ⟨hw, _⟩; exact absurd (hw.trans h2.1) h1
            · simp only [Equiv.coe_fn_mk, cfiFlipMap, dif_neg h1, if_neg h2, cfiGraph, cfiAdj]
        | port w₁ u₁ hadj₁ b₁ =>
          cases y with
          | inner w₂ S₂ hsub₂ heven₂ =>
            by_cases h1 : w₁ = v ∧ u₁ ∈ T <;> by_cases h2 : w₂ = v
            · simp only [Equiv.coe_fn_mk, cfiFlipMap, if_pos h1, dif_pos h2, cfiGraph, cfiAdj]
              have hmem : decide (u₁ ∈ symmDiff S₂ T) = !(decide (u₁ ∈ S₂)) := by
                by_cases hu : u₁ ∈ S₂ <;> simp [Finset.mem_symmDiff, hu, h1.2]
              rw [hmem]
              cases b₁ <;> cases decide (u₁ ∈ S₂) <;> simp
            · simp only [Equiv.coe_fn_mk, cfiFlipMap, if_pos h1, dif_neg h2, cfiGraph, cfiAdj]
              constructor
              · rintro ⟨hw, _⟩; exact absurd (hw.trans h1.1) h2
              · rintro ⟨hw, _⟩; exact absurd (hw.trans h1.1) h2
            · simp only [Equiv.coe_fn_mk, cfiFlipMap, if_neg h1, dif_pos h2, cfiGraph, cfiAdj]
              constructor
              · rintro ⟨hw, hb⟩
                have huT : u₁ ∉ T := fun hu => h1 ⟨hw.symm.trans h2, hu⟩
                exact ⟨hw, by simpa [Finset.mem_symmDiff, huT] using hb⟩
              · rintro ⟨hw, hb⟩
                have huT : u₁ ∉ T := fun hu => h1 ⟨hw.symm.trans h2, hu⟩
                exact ⟨hw, by simpa [Finset.mem_symmDiff, huT] using hb⟩
            · simp only [Equiv.coe_fn_mk, cfiFlipMap, if_neg h1, dif_neg h2, cfiGraph, cfiAdj]
          | port w₂ u₂ hadj₂ b₂ =>
            by_cases h1 : w₁ = v ∧ u₁ ∈ T <;> by_cases h2 : w₂ = v ∧ u₂ ∈ T
            · simp only [Equiv.coe_fn_mk, cfiFlipMap, if_pos h1, if_pos h2, cfiGraph, cfiAdj]
              constructor
              · rintro ⟨_, hu, _⟩
                exact absurd (h1.1.trans (h2.1.symm.trans hu.symm)) (G.ne_of_adj hadj₁)
              · rintro ⟨_, hu, _⟩
                exact absurd (h1.1.trans (h2.1.symm.trans hu.symm)) (G.ne_of_adj hadj₁)
            · simp only [Equiv.coe_fn_mk, cfiFlipMap, if_pos h1, if_neg h2, cfiGraph, cfiAdj]
              have hex : ∃ t ∈ T, s(w₁, u₁) = s(v, t) :=
                exists_mem_sym2_eq_iff.mpr (Or.inl h1)
              have hflip : flipEdges f v T s(w₁, u₁) = !f s(w₁, u₁) := if_pos hex
              rw [hflip]
              constructor
              · rintro ⟨hw, hu, hb⟩
                refine ⟨hw, hu, ?_⟩
                rw [hb]
                cases b₁ <;> cases f s(w₁, u₁) <;> rfl
              · rintro ⟨hw, hu, hb⟩
                refine ⟨hw, hu, ?_⟩
                rw [hb]
                cases b₁ <;> cases f s(w₁, u₁) <;> rfl
            · simp only [Equiv.coe_fn_mk, cfiFlipMap, if_neg h1, if_pos h2, cfiGraph, cfiAdj]
              constructor
              · rintro ⟨hw, hu, hb⟩
                refine ⟨hw, hu, ?_⟩
                have hex : ∃ t ∈ T, s(w₁, u₁) = s(v, t) :=
                  exists_mem_sym2_eq_iff.mpr (Or.inr ⟨hu.trans h2.1, hw ▸ h2.2⟩)
                have hflip : flipEdges f v T s(w₁, u₁) = !f s(w₁, u₁) := if_pos hex
                rw [hflip] at hb
                cases b₁ <;> cases b₂ <;> cases hfv : f s(w₁, u₁) <;> simp_all
              · rintro ⟨hw, hu, hb⟩
                refine ⟨hw, hu, ?_⟩
                have hex : ∃ t ∈ T, s(w₁, u₁) = s(v, t) :=
                  exists_mem_sym2_eq_iff.mpr (Or.inr ⟨hu.trans h2.1, hw ▸ h2.2⟩)
                have hflip : flipEdges f v T s(w₁, u₁) = !f s(w₁, u₁) := if_pos hex
                rw [hflip, hb]
                cases b₁ <;> cases f s(w₁, u₁) <;> rfl
            · simp only [Equiv.coe_fn_mk, cfiFlipMap, if_neg h1, if_neg h2, cfiGraph, cfiAdj]
              constructor
              · rintro ⟨hw, hu, hb⟩
                refine ⟨hw, hu, ?_⟩
                have hnex : ¬ ∃ t ∈ T, s(w₁, u₁) = s(v, t) := by
                  rw [exists_mem_sym2_eq_iff]
                  rintro (h | ⟨hu', hw'⟩)
                  · exact h1 h
                  · exact h2 ⟨hu.symm.trans hu', hw.symm ▸ hw'⟩
                have hflip : flipEdges f v T s(w₁, u₁) = f s(w₁, u₁) := if_neg hnex
                rwa [hflip] at hb
              · rintro ⟨hw, hu, hb⟩
                refine ⟨hw, hu, ?_⟩
                have hnex : ¬ ∃ t ∈ T, s(w₁, u₁) = s(v, t) := by
                  rw [exists_mem_sym2_eq_iff]
                  rintro (h | ⟨hu', hw'⟩)
                  · exact h1 h
                  · exact h2 ⟨hu.symm.trans hu', hw.symm ▸ hw'⟩
                have hflip : flipEdges f v T s(w₁, u₁) = f s(w₁, u₁) := if_neg hnex
                rwa [hflip] }
  color_eq x := by
    cases x with
    | inner w S hsub heven =>
      by_cases hw : w = v <;> simp [cfiFlipMap, hw, CFIVertex.color]
    | port w u hadj b =>
      by_cases h : w = v ∧ u ∈ T <;> simp [cfiFlipMap, h, CFIVertex.color]

/-- **CFI Cut-Flip Lemma at Even-Degree Vertices** (`[PROVED]`): If vertex `v` has even
degree in `G`, then flipping `f` on ALL edges incident to `v` (`flipCut f v`) yields an
explicit color-preserving graph isomorphism `CFI(G, f) ≃g CFI(G, flipCut f v)`. -/
def cfi_iso_of_flipCut_even (f : Sym2 V → Bool) (v : V) (heven : Even (G.degree v)) :
    CFIColorIso G f (flipCut f v) :=
  (cfi_iso_of_flipEvenSet f v (G.neighborFinset v) (Finset.Subset.refl _)
    (by rwa [SimpleGraph.card_neighborFinset_eq_degree])).trans
  (CFIColorIso.of_eq_on_edges fun e he => by
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : G.Adj a b := (SimpleGraph.mem_edgeFinset).mp he
      have hiff : (∃ u ∈ G.neighborFinset v, s(a, b) = s(v, u)) ↔ v ∈ s(a, b) := by
        rw [exists_mem_sym2_eq_iff, Sym2.mem_iff]
        constructor
        · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact Or.inl ⟨rfl, (SimpleGraph.mem_neighborFinset G _ _).mpr hadj⟩
          · exact Or.inr ⟨rfl, (SimpleGraph.mem_neighborFinset G _ _).mpr hadj.symm⟩
      by_cases hv : v ∈ s(a, b)
      · have hex : ∃ u ∈ G.neighborFinset v, s(a, b) = s(v, u) := hiff.mpr hv
        simp only [flipEdges, flipCut, hv, hex, ↓reduceIte]
      · have hnex : ¬ ∃ u ∈ G.neighborFinset v, s(a, b) = s(v, u) := fun h => hv (hiff.mp h)
        simp only [flipEdges, flipCut, hv, hnex, ↓reduceIte])

/-- **CFI Adjacent-Edge Twist Swap** (`[PROVED]`): Moving a twist across a vertex `v` from
incident edge `s(v, u₁)` to incident edge `s(v, u₂)` yields an explicit color-preserving
graph isomorphism. -/
def cfi_iso_of_flipPair (f : Sym2 V → Bool) {v u₁ u₂ : V}
    (h1 : G.Adj v u₁) (h2 : G.Adj v u₂) :
    CFIColorIso G f (flipEdge (flipEdge f s(v, u₁)) s(v, u₂)) :=
  if hne : u₁ = u₂ then
    by
      subst hne
      rw [flipEdge_self]
      exact CFIColorIso.refl f
  else
    let T : Finset V := {u₁, u₂}
    have hTsub : T ⊆ G.neighborFinset v := by
      intro u hu
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact (SimpleGraph.mem_neighborFinset G _ _).mpr h1
      · exact (SimpleGraph.mem_neighborFinset G _ _).mpr h2
    have hTeven : Even T.card := by
      refine ⟨1, ?_⟩
      simp [T, Finset.card_pair hne]
    (cfi_iso_of_flipEvenSet f v T hTsub hTeven).trans
    (CFIColorIso.of_eq_on_edges fun e _ => by
      have h12 : s(v, u₁) ≠ s(v, u₂) := by
        intro hEq
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact hne rfl
        · exact G.ne_of_adj h2 rfl
      by_cases he1 : e = s(v, u₁)
      · subst he1
        have hex : ∃ t ∈ T, s(v, u₁) = s(v, t) := ⟨u₁, by simp [T], rfl⟩
        simp only [flipEdges, flipEdge, hex, h12, ↓reduceIte]
      · by_cases he2 : e = s(v, u₂)
        · subst he2
          have hex : ∃ t ∈ T, s(v, u₂) = s(v, t) := ⟨u₂, by simp [T], rfl⟩
          simp only [flipEdges, flipEdge, hex, Ne.symm h12, ↓reduceIte]
        · have hnex : ¬ ∃ t ∈ T, e = s(v, t) := by
            rintro ⟨t, ht, rfl⟩
            simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl
            · exact he1 rfl
            · exact he2 rfl
          simp only [flipEdges, flipEdge, hnex, he1, he2, ↓reduceIte])

/-- **CFI Path-Move Lemma** (`[PROVED]`): Moving a single twist along ANY walk `p : G.Walk u w`
from an edge `s(u, a)` incident to `u` to an edge `s(w, b)` incident to `w` yields an
explicit color-preserving graph isomorphism `CFI(G, f) ≃g CFI(G, flipEdge (flipEdge f s(u,a)) s(w,b))`. -/
def cfi_iso_of_path_move (f : Sym2 V → Bool) {u w a b : V}
    (ha : G.Adj u a) (hb : G.Adj w b) (p : G.Walk u w) :
    CFIColorIso G f (flipEdge (flipEdge f s(u, a)) s(w, b)) :=
  match p with
  | .nil => cfi_iso_of_flipPair f ha hb
  | .cons (v := x) hux q =>
    let φ₁ := cfi_iso_of_flipPair f ha hux
    let f' := flipEdge (flipEdge f s(u, a)) s(u, x)
    let φ₂ := cfi_iso_of_path_move f' hux.symm hb q
    have hcancel :
        flipEdge (flipEdge f' s(x, u)) s(w, b) =
        flipEdge (flipEdge f s(u, a)) s(w, b) := by
      dsimp only [f']
      rw [Sym2.eq_swap (a := x) (b := u), flipEdge_self]
    φ₁.trans (hcancel ▸ φ₂)

/-- On a connected base graph `G`, flipping any two edges `e₁, e₂ ∈ G.edgeFinset` yields a
color-preserving graph isomorphism. -/
theorem cfi_iso_of_flip_two_edges (hG : G.Connected) (f : Sym2 V → Bool) {e₁ e₂ : Sym2 V}
    (h1 : e₁ ∈ G.edgeFinset) (h2 : e₂ ∈ G.edgeFinset) :
    Nonempty (CFIColorIso G f (flipEdge (flipEdge f e₁) e₂)) := by
  induction e₁ using Sym2.ind with
  | _ u a =>
    induction e₂ using Sym2.ind with
    | _ w b =>
      have ha : G.Adj u a := (SimpleGraph.mem_edgeFinset).mp h1
      have hb : G.Adj w b := (SimpleGraph.mem_edgeFinset).mp h2
      obtain ⟨p⟩ := hG.preconnected u w
      exact ⟨cfi_iso_of_path_move f ha hb p⟩

/-- **CFI Twist-Invariance Theorem** (`[PROVED]`): Over any connected finite simple graph `G`,
two edge-twist vectors `f₁, f₂` with the SAME global parity `twistParity G f₁ = twistParity G f₂`
produce color-preservingly isomorphic CFI graphs `CFI(G, f₁) ≃g CFI(G, f₂)`. -/
theorem cfi_colorIso_of_same_parity (hG : G.Connected) {f₁ f₂ : Sym2 V → Bool}
    (hp : twistParity G f₁ = twistParity G f₂) :
    Nonempty (CFIColorIso G f₁ f₂) := by
  have hmain : ∀ n : ℕ, ∀ f₁ f₂ : Sym2 V → Bool,
      twistParity G f₁ = twistParity G f₂ →
      (G.edgeFinset.filter (fun e => f₁ e ≠ f₂ e)).card = n →
      Nonempty (CFIColorIso G f₁ f₂) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro f₁ f₂ hp hcard
      let D := G.edgeFinset.filter (fun e => f₁ e ≠ f₂ e)
      have hDeven : Even D.card := by
        rw [even_card_iff_zmod2_eq_zero]
        have hsum : ∑ e ∈ G.edgeFinset, boolToZ2 (f₁ e ^^ f₂ e) = (D.card : ZMod 2) := by
          rw [sum_boolToZ2_eq_card_filter]
          congr 2
          ext e
          simp only [D, Finset.mem_filter]
          cases f₁ e <;> cases f₂ e <;> simp
        rw [← hsum]
        have hxor :
            ∑ e ∈ G.edgeFinset, boolToZ2 (f₁ e ^^ f₂ e) =
            twistParity G f₁ + twistParity G f₂ := by
          unfold twistParity
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => boolToZ2_xor _ _
        rw [hxor, hp]
        have hself : ∀ x : ZMod 2, x + x = 0 := by decide
        exact hself _
      rcases D.eq_empty_or_nonempty with hDempty | ⟨e₁, he₁⟩
      · refine ⟨CFIColorIso.of_eq_on_edges fun e he => ?_⟩
        by_contra hne
        have hmem : e ∈ D := Finset.mem_filter.mpr ⟨he, hne⟩
        rw [hDempty] at hmem
        exact Finset.notMem_empty e hmem
      · have hDne1 : D.card ≠ 1 := by
          intro h1
          rw [h1] at hDeven
          exact absurd hDeven (by decide)
        have hgt1 : 1 < D.card := by
          have hpos : 0 < D.card := Finset.card_pos.mpr ⟨e₁, he₁⟩
          omega
        obtain ⟨e₂, he₂, hne12⟩ : ∃ e₂ ∈ D, e₂ ≠ e₁ := by
          have hpos : 0 < (D.erase e₁).card := by
            rw [Finset.card_erase_of_mem he₁]
            omega
          obtain ⟨e₂, he₂'⟩ := Finset.card_pos.mp hpos
          exact ⟨e₂, (Finset.mem_erase.mp he₂').2, (Finset.mem_erase.mp he₂').1⟩
        have he₁E : e₁ ∈ G.edgeFinset := (Finset.mem_filter.mp he₁).1
        have he₂E : e₂ ∈ G.edgeFinset := (Finset.mem_filter.mp he₂).1
        have hne1 : f₁ e₁ ≠ f₂ e₁ := (Finset.mem_filter.mp he₁).2
        have hne2 : f₁ e₂ ≠ f₂ e₂ := (Finset.mem_filter.mp he₂).2
        let f₁' := flipEdge (flipEdge f₁ e₁) e₂
        obtain ⟨φ₁⟩ := cfi_iso_of_flip_two_edges hG f₁ he₁E he₂E
        have hp' : twistParity G f₁' = twistParity G f₂ := by
          rw [← hp]
          exact twistParity_flipEdge_two G f₁ he₁E he₂E
        have hD' : G.edgeFinset.filter (fun e => f₁' e ≠ f₂ e) = (D.erase e₁).erase e₂ := by
          ext e
          simp only [D, f₁', Finset.mem_erase, Finset.mem_filter]
          by_cases h2 : e = e₂
          · rw [h2]
            have heq2 : (!f₁ e₂) = f₂ e₂ := by cases h1v : f₁ e₂ <;> cases h2v : f₂ e₂ <;> simp_all
            simp [flipEdge, hne12, heq2]
          · by_cases h1 : e = e₁
            · rw [h1]
              have heq1 : (!f₁ e₁) = f₂ e₁ := by cases h1v : f₁ e₁ <;> cases h2v : f₂ e₁ <;> simp_all
              simp [flipEdge, hne12.symm, heq1]
            · simp [flipEdge, h1, h2]
        have hcard' : (G.edgeFinset.filter (fun e => f₁' e ≠ f₂ e)).card = n - 2 := by
          rw [hD', Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne12, he₂⟩),
            Finset.card_erase_of_mem he₁, hcard]
          omega
        have hn_gt1 : 1 < n := by rw [← hcard]; exact hgt1
        have hlt : n - 2 < n := by omega
        obtain ⟨φ₂⟩ := ih (n - 2) hlt f₁' f₂ hp' hcard'
        exact ⟨φ₁.trans φ₂⟩
  exact hmain _ f₁ f₂ hp rfl

/-- Graph-isomorphism corollary of `cfi_colorIso_of_same_parity`: over any connected graph `G`,
two twists of the same global parity produce isomorphic CFI graphs. -/
theorem cfi_iso_of_same_parity (hG : G.Connected) {f₁ f₂ : Sym2 V → Bool}
    (hp : twistParity G f₁ = twistParity G f₂) :
    Nonempty (cfiGraph G f₁ ≃g cfiGraph G f₂) := by
  obtain ⟨φ⟩ := cfi_colorIso_of_same_parity hG hp
  exact ⟨φ.iso⟩

end TwistInvariance

/-! ### Section 3.2: Color-Preserving CFI Separation via `ZMod 2` Double Counting (`[PROVED]`) -/

section ColorSeparation

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Helper extracting the port flip bit of a color-preserving CFI isomorphism on a directed
edge `(v, u)`: `φ` maps `port v u b` to `port v u (b ^^ s)`. -/
private theorem colorIso_port_image {f₁ f₂ : Sym2 V → Bool} (φ : CFIColorIso G f₁ f₂)
    {v u : V} (hadj : G.Adj v u) (b : Bool) :
    ∃ b' : Bool, φ.iso (.port v u hadj b) = .port v u hadj b' := by
  have hc := φ.color_eq (.port v u hadj b)
  cases hx : φ.iso (.port v u hadj b) with
  | inner _ _ _ _ =>
    rw [hx] at hc
    simp [CFIVertex.color] at hc
  | port v' u' hadj' b' =>
    rw [hx] at hc
    simp only [CFIVertex.color, CFIColor.port.injEq] at hc
    rcases hc with ⟨rfl, rfl⟩
    exact ⟨b', rfl⟩

/-- **Color-Preserving CFI Separation Theorem** (`[PROVED]`, `[BARRIER]`): Over ANY finite
simple graph `G`, if two edge-twist vectors `f₁, f₂` have opposite global parities
(`twistParity G f₁ ≠ twistParity G f₂`), then there is NO color-preserving isomorphism
between `CFI(G, f₁)` and `CFI(G, f₂)`. -/
theorem cfi_not_colorIso_of_ne_parity {f₁ f₂ : Sym2 V → Bool}
    (hne : twistParity G f₁ ≠ twistParity G f₂) :
    IsEmpty (CFIColorIso G f₁ f₂) := by
  refine ⟨fun φ => hne ?_⟩
  -- For each directed edge (v, u), record the bit `s v u` to which `port v u false` is mapped.
  let s : V → V → Bool := fun v u =>
    if hadj : G.Adj v u then
      match φ.iso (.port v u hadj false) with
      | .port _ _ _ b => b
      | .inner _ _ _ _ => false
    else false
  have hport_false : ∀ (v u : V) (hadj : G.Adj v u),
      φ.iso (.port v u hadj false) = .port v u hadj (s v u) := by
    intro v u hadj
    obtain ⟨b', hb'⟩ := colorIso_port_image φ hadj false
    have hs : s v u = b' := by simp [s, hadj, hb']
    rw [hs, hb']
  have hport_true : ∀ (v u : V) (hadj : G.Adj v u),
      φ.iso (.port v u hadj true) = .port v u hadj (!(s v u)) := by
    intro v u hadj
    obtain ⟨b', hb'⟩ := colorIso_port_image φ hadj true
    have hne_pt : φ.iso (.port v u hadj true) ≠ φ.iso (.port v u hadj false) :=
      fun h => by cases φ.iso.injective h
    rw [hb', hport_false v u hadj] at hne_pt
    have hbne : b' ≠ s v u := fun h => hne_pt (by rw [h])
    have hb_eq : b' = !(s v u) := by cases hb : b' <;> cases hs : s v u <;> simp_all
    rw [hb', hb_eq]
  have hport_any : ∀ (v u : V) (hadj : G.Adj v u) (b : Bool),
      φ.iso (.port v u hadj b) = .port v u hadj (b ^^ s v u) := by
    intro v u hadj b
    cases b
    · simpa using hport_false v u hadj
    · simpa using hport_true v u hadj
  -- Vertex parity constraint: at every vertex `v`, `∑_{u ∈ N(v)} s(v, u) = 0` in `ZMod 2`.
  have hvertex : ∀ v : V, ∑ u ∈ G.neighborFinset v, boolToZ2 (s v u) = 0 := by
    intro v
    have hc := φ.color_eq (CFIVertex.zeroInner (G := G) v)
    cases hx : φ.iso (CFIVertex.zeroInner (G := G) v) with
    | port _ _ _ _ =>
      rw [hx] at hc
      simp [CFIVertex.zeroInner, CFIVertex.color] at hc
    | inner v' S hsub heven =>
      rw [hx] at hc
      simp only [CFIVertex.zeroInner, CFIVertex.color, CFIColor.inner.injEq] at hc
      subst v'
      have hS_eq : S = (G.neighborFinset v).filter (fun u => s v u = true) := by
        ext u
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        constructor
        · intro huS
          have hadj : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp (hsub huS)
          refine ⟨hadj, ?_⟩
          have hadj1 : (cfiGraph G f₁).Adj (CFIVertex.zeroInner v) (.port v u hadj false) := by
            simp [cfiGraph, cfiAdj, CFIVertex.zeroInner]
          have hadj2 := φ.iso.map_rel_iff.mpr hadj1
          rw [hx, hport_false v u hadj] at hadj2
          simp only [cfiGraph, cfiAdj, huS, decide_true, true_and] at hadj2
          exact hadj2
        · rintro ⟨hadj, hs⟩
          have hadj1 : (cfiGraph G f₁).Adj (CFIVertex.zeroInner v) (.port v u hadj false) := by
            simp [cfiGraph, cfiAdj, CFIVertex.zeroInner]
          have hadj2 := φ.iso.map_rel_iff.mpr hadj1
          rw [hx, hport_false v u hadj] at hadj2
          simp only [cfiGraph, cfiAdj, hs, true_and] at hadj2
          exact of_decide_eq_true hadj2.symm
      rw [sum_boolToZ2_eq_card_filter, ← hS_eq, ← even_card_iff_zmod2_eq_zero]
      exact heven
  -- Edge twist constraint: on every edge `(v, u)`, `s(v, u) + s(u, v) = f₁(v,u) + f₂(v,u)`.
  have hedge : ∀ v u : V, G.Adj v u →
      boolToZ2 (s v u) + boolToZ2 (s u v) =
      boolToZ2 (f₁ s(v, u)) + boolToZ2 (f₂ s(v, u)) := by
    intro v u hadj
    have hadj1 :
        (cfiGraph G f₁).Adj (.port v u hadj false) (.port u v hadj.symm (f₁ s(v, u))) := by
      simp [cfiGraph, cfiAdj]
    have hadj2 := φ.iso.map_rel_iff.mpr hadj1
    rw [hport_any v u hadj false, hport_any u v hadj.symm (f₁ s(v, u))] at hadj2
    simp only [cfiGraph, cfiAdj, Bool.false_xor, true_and] at hadj2
    have hZ := congrArg boolToZ2 hadj2
    simp only [boolToZ2_xor] at hZ
    have hself : ∀ x : ZMod 2, x + x = 0 := by decide
    calc
      boolToZ2 (s v u) + boolToZ2 (s u v)
          = boolToZ2 (s v u) + (boolToZ2 (f₁ s(v, u)) + boolToZ2 (s u v)) +
              boolToZ2 (f₁ s(v, u)) := by
            rw [show boolToZ2 (s v u) + (boolToZ2 (f₁ s(v, u)) + boolToZ2 (s u v)) +
                boolToZ2 (f₁ s(v, u)) =
                boolToZ2 (s v u) + boolToZ2 (s u v) +
                  (boolToZ2 (f₁ s(v, u)) + boolToZ2 (f₁ s(v, u))) by ring,
              hself, add_zero]
      _ = boolToZ2 (s v u) + (boolToZ2 (s v u) + boolToZ2 (f₂ s(v, u))) +
            boolToZ2 (f₁ s(v, u)) := by rw [hZ]
      _ = (boolToZ2 (s v u) + boolToZ2 (s v u)) +
            (boolToZ2 (f₁ s(v, u)) + boolToZ2 (f₂ s(v, u))) := by ring
      _ = boolToZ2 (f₁ s(v, u)) + boolToZ2 (f₂ s(v, u)) := by rw [hself, zero_add]
  -- Double counting: `0 = ∑_v ∑_{u ∈ N(v)} s(v, u) = twistParity G f₁ + twistParity G f₂`.
  have hdouble :
      ∑ v : V, ∑ u ∈ G.neighborFinset v, boolToZ2 (s v u) =
      ∑ e ∈ G.edgeFinset, (boolToZ2 (f₁ e) + boolToZ2 (f₂ e)) :=
    sum_directed_edges_eq_sum_edgeFinset G (fun v u => boolToZ2 (s v u))
      (fun e => boolToZ2 (f₁ e) + boolToZ2 (f₂ e)) hedge
  have hzero : ∑ v : V, ∑ u ∈ G.neighborFinset v, boolToZ2 (s v u) = 0 :=
    Finset.sum_eq_zero fun v _ => hvertex v
  rw [hzero, Finset.sum_add_distrib] at hdouble
  change (0 : ZMod 2) = twistParity G f₁ + twistParity G f₂ at hdouble
  have hself : ∀ x : ZMod 2, x + x = 0 := by decide
  calc
    twistParity G f₁
        = twistParity G f₁ + (twistParity G f₂ + twistParity G f₂) := by rw [hself, add_zero]
    _ = (twistParity G f₁ + twistParity G f₂) + twistParity G f₂ := by ring
    _ = 0 + twistParity G f₂ := by rw [← hdouble]
    _ = twistParity G f₂ := zero_add _

end ColorSeparation

/-! ### Section 3.3: CFI Local Indistinguishability (`[PROVED]`, `[BARRIER]`) -/

section LocalIndistinguishability

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem zmod2_eq_add_one_of_ne {a b : ZMod 2} (h : a ≠ b) : a = b + 1 := by
  revert a b h
  decide

/-- **CFI Local Indistinguishability (Base-Vertex Deletion)** (`[PROVED]`, `[BARRIER]`):
For any connected graph `G` and any base vertex `w` having at least one neighbor in `G`,
removing the gadget of `w` (`{ x : CFIVertex G | x.base ≠ w }`) makes `CFI(G, f₁)` and
`CFI(G, f₂)` isomorphic on the ENTIRE remaining graph — even when `f₁` and `f₂` have
opposite global parity! This formalizes the Cai–Fürer–Immerman local-twist mechanism
underlying Duplicator's winning strategy in bounded-pebble / `k`-WL games. -/
theorem cfi_local_iso (hG : G.Connected) (f₁ f₂ : Sym2 V → Bool) {w u : V}
    (hadj : G.Adj w u) :
    Nonempty
      ((cfiGraph G f₁).induce { x : CFIVertex G | x.base ≠ w } ≃g
       (cfiGraph G f₂).induce { x : CFIVertex G | x.base ≠ w }) := by
  let e : Sym2 V := s(w, u)
  have he : e ∈ G.edgeFinset := (SimpleGraph.mem_edgeFinset).mpr hadj
  let f₂' : Sym2 V → Bool :=
    if twistParity G f₁ = twistParity G f₂ then f₂ else flipEdge f₂ e
  have hp : twistParity G f₁ = twistParity G f₂' := by
    dsimp only [f₂']
    split_ifs with h
    · exact h
    · rw [twistParity_flipEdge G f₂ he]
      exact zmod2_eq_add_one_of_ne h
  obtain ⟨φ⟩ := cfi_colorIso_of_same_parity hG hp
  refine ⟨{
    toEquiv :=
      { toFun := fun x => ⟨φ.iso x.1, by change (φ.iso x.1).base ≠ w; rw [φ.base_eq x.1]; exact x.2⟩
        invFun := fun y =>
          ⟨φ.iso.symm y.1, by change (φ.symm.iso y.1).base ≠ w; rw [φ.symm.base_eq y.1]; exact y.2⟩
        left_inv := fun x => Subtype.ext (φ.iso.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (φ.iso.apply_symm_apply y.1) }
    map_rel_iff' := by
      intro x y
      change (cfiGraph G f₂).Adj (φ.iso x.1) (φ.iso y.1) ↔ (cfiGraph G f₁).Adj x.1 y.1
      rw [← φ.iso.map_rel_iff]
      have hneX : (φ.iso x.1).base ≠ w := by rw [φ.base_eq x.1]; exact x.2
      have hneY : (φ.iso y.1).base ≠ w := by rw [φ.base_eq y.1]; exact y.2
      cases hx : φ.iso x.1 with
      | inner _ _ _ _ => cases hy : φ.iso y.1 <;> rfl
      | port v₁ u₁ hadj₁ b₁ =>
        cases hy : φ.iso y.1 with
        | inner _ _ _ _ => rfl
        | port v₂ u₂ hadj₂ b₂ =>
          rw [hx] at hneX
          rw [hy] at hneY
          simp only [CFIVertex.base] at hneX hneY
          have hfeq : v₁ = u₂ → u₁ = v₂ → f₂' s(v₁, u₁) = f₂ s(v₁, u₁) := by
            rintro rfl rfl
            have hne_e : s(v₁, u₁) ≠ e := by
              intro hEq
              rw [Sym2.eq_iff] at hEq
              rcases hEq with ⟨rfl, _⟩ | ⟨_, rfl⟩
              · exact hneX rfl
              · exact hneY rfl
            dsimp only [f₂']
            split_ifs
            · rfl
            · simp [flipEdge, hne_e]
          simp only [cfiGraph, cfiAdj]
          constructor
          · rintro ⟨h1, h2, hb⟩
            exact ⟨h1, h2, by rw [hfeq h1 h2]; exact hb⟩
          · rintro ⟨h1, h2, hb⟩
            exact ⟨h1, h2, by rw [← hfeq h1 h2]; exact hb⟩ }⟩

/-- **CFI Local Indistinguishability (Base-Edge Deletion)** (`[PROVED]`, `[BARRIER]`):
For any connected graph `G` and ANY base edge `e ∈ G.edgeFinset`, removing the port pair
of `e` (`{ x : CFIVertex G | ¬ x.isPortOf e }`) makes `CFI(G, f₁)` and `CFI(G, f₂)`
isomorphic on the entire remaining graph, regardless of global parity. -/
theorem cfi_local_iso_deleteEdge (hG : G.Connected) (f₁ f₂ : Sym2 V → Bool) {e : Sym2 V}
    (he : e ∈ G.edgeFinset) :
    Nonempty
      ((cfiGraph G f₁).induce { x : CFIVertex G | ¬ x.isPortOf e } ≃g
       (cfiGraph G f₂).induce { x : CFIVertex G | ¬ x.isPortOf e }) := by
  let f₂' : Sym2 V → Bool :=
    if twistParity G f₁ = twistParity G f₂ then f₂ else flipEdge f₂ e
  have hp : twistParity G f₁ = twistParity G f₂' := by
    dsimp only [f₂']
    split_ifs with h
    · exact h
    · rw [twistParity_flipEdge G f₂ he]
      exact zmod2_eq_add_one_of_ne h
  obtain ⟨φ⟩ := cfi_colorIso_of_same_parity hG hp
  refine ⟨{
    toEquiv :=
      { toFun := fun x =>
          ⟨φ.iso x.1, by change ¬ (φ.iso x.1).isPortOf e; rw [φ.isPortOf_iff e x.1]; exact x.2⟩
        invFun := fun y =>
          ⟨φ.iso.symm y.1, by
            change ¬ (φ.symm.iso y.1).isPortOf e
            rw [φ.symm.isPortOf_iff e y.1]
            exact y.2⟩
        left_inv := fun x => Subtype.ext (φ.iso.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (φ.iso.apply_symm_apply y.1) }
    map_rel_iff' := by
      intro x y
      change (cfiGraph G f₂).Adj (φ.iso x.1) (φ.iso y.1) ↔ (cfiGraph G f₁).Adj x.1 y.1
      rw [← φ.iso.map_rel_iff]
      have hneX : ¬ (φ.iso x.1).isPortOf e := by rw [φ.isPortOf_iff e x.1]; exact x.2
      cases hx : φ.iso x.1 with
      | inner _ _ _ _ => cases hy : φ.iso y.1 <;> rfl
      | port v₁ u₁ hadj₁ b₁ =>
        cases hy : φ.iso y.1 with
        | inner _ _ _ _ => rfl
        | port v₂ u₂ hadj₂ b₂ =>
          rw [hx] at hneX
          simp only [CFIVertex.isPortOf] at hneX
          have hfeq : f₂' s(v₁, u₁) = f₂ s(v₁, u₁) := by
            dsimp only [f₂']
            split_ifs
            · rfl
            · simp [flipEdge, hneX]
          simp [cfiGraph, cfiAdj, hfeq] }⟩

end LocalIndistinguishability

/-! ### Section 3.4: 3-Regular CFI Graphs — 1-WL Indistinguishability & Uncolored Separation (`[PROVED]`) -/

section ThreeRegularCFI

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Lifting a base graph isomorphism `π : G ≃g H` to an isomorphism of CFI graphs
`CFI(G, f ∘ Sym2.map π) ≃g CFI(H, f)`. -/
def cfiIsoOfBaseIso {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (π : G ≃g H) (f : Sym2 W → Bool) :
    cfiGraph G (fun e => f (Sym2.map π e)) ≃g cfiGraph H f where
  toEquiv :=
    { toFun := fun x =>
        match x with
        | .inner v S hsub heven =>
          .inner (π v) (S.map π.toEquiv.toEmbedding)
            (by
              rw [neighborFinset_map_iso π v]
              exact Finset.map_subset_map.mpr hsub)
            (by simpa [Finset.card_map] using heven)
        | .port v u hadj b =>
          .port (π v) (π u) (π.map_rel_iff.mpr hadj) b
      invFun := fun y =>
        match y with
        | .inner w S hsub heven =>
          .inner (π.symm w) (S.map π.symm.toEquiv.toEmbedding)
            (by
              rw [neighborFinset_map_iso π.symm w]
              exact Finset.map_subset_map.mpr hsub)
            (by simpa [Finset.card_map] using heven)
        | .port w u hadj b =>
          .port (π.symm w) (π.symm u) (π.symm.map_rel_iff.mpr hadj) b
      left_inv := fun x => by
        cases x with
        | inner v S hsub heven =>
          simp only [CFIVertex.inner.injEq]
          refine ⟨π.symm_apply_apply v, ?_⟩
          ext u
          simp only [Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨w, ⟨a, ha, rfl⟩, hEq⟩
            have : a = u := by simpa [π.symm_apply_apply] using hEq
            rwa [← this]
          · intro hu
            exact ⟨π u, ⟨u, hu, rfl⟩, π.symm_apply_apply u⟩
        | port v u hadj b =>
          simp
      right_inv := fun y => by
        cases y with
        | inner w S hsub heven =>
          simp only [CFIVertex.inner.injEq]
          refine ⟨π.apply_symm_apply w, ?_⟩
          ext u
          simp only [Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨v, ⟨a, ha, rfl⟩, hEq⟩
            have : a = u := by simpa [π.apply_symm_apply] using hEq
            rwa [← this]
          · intro hu
            exact ⟨π.symm u, ⟨u, hu, rfl⟩, π.apply_symm_apply u⟩
        | port w u hadj b =>
          simp }
  map_rel_iff' := by
    intro x y
    cases x with
    | inner v₁ S₁ hsub₁ heven₁ =>
      cases y with
      | inner _ _ _ _ => rfl
      | port v₂ u₂ hadj₂ b₂ =>
        simp only [Equiv.coe_fn_mk, cfiGraph, cfiAdj, EmbeddingLike.apply_eq_iff_eq]
        have hmem : π u₂ ∈ S₁.map π.toEquiv.toEmbedding ↔ u₂ ∈ S₁ :=
          ⟨fun h => by rcases Finset.mem_map.mp h with ⟨a, ha, hEq⟩; exact π.injective hEq ▸ ha,
           fun h => Finset.mem_map.mpr ⟨u₂, h, rfl⟩⟩
        simp only [hmem]
    | port v₁ u₁ hadj₁ b₁ =>
      cases y with
      | inner v₂ S₂ hsub₂ heven₂ =>
        simp only [Equiv.coe_fn_mk, cfiGraph, cfiAdj, EmbeddingLike.apply_eq_iff_eq]
        have hmem : π u₁ ∈ S₂.map π.toEquiv.toEmbedding ↔ u₁ ∈ S₂ :=
          ⟨fun h => by rcases Finset.mem_map.mp h with ⟨a, ha, hEq⟩; exact π.injective hEq ▸ ha,
           fun h => Finset.mem_map.mpr ⟨u₁, h, rfl⟩⟩
        simp only [hmem]
      | port v₂ u₂ hadj₂ b₂ =>
        simp only [Equiv.coe_fn_mk, cfiGraph, cfiAdj, EmbeddingLike.apply_eq_iff_eq,
          Sym2.map_mk]

/-- A base graph automorphism `π : G ≃g G` preserves `twistParity`. -/
theorem twistParity_comp_iso {G : SimpleGraph V} [DecidableRel G.Adj]
    (π : G ≃g G) (f : Sym2 V → Bool) :
    twistParity G (fun e => f (Sym2.map π e)) = twistParity G f := by
  unfold twistParity
  let eEquiv : Sym2 V ≃ Sym2 V :=
    { toFun := Sym2.map π
      invFun := Sym2.map π.symm
      left_inv := fun e => by induction e using Sym2.ind with | _ a b => simp
      right_inv := fun e => by induction e using Sym2.ind with | _ a b => simp }
  have hmap : G.edgeFinset.map eEquiv.toEmbedding = G.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, SimpleGraph.mem_edgeFinset]
      constructor
      · rintro ⟨e', he', hEq⟩
        induction e' using Sym2.ind with
        | _ x y =>
          have hxy : G.Adj x y := he'
          change s(π x, π y) = s(a, b) at hEq
          rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact π.map_rel_iff.mpr hxy
          · exact (π.map_rel_iff.mpr hxy).symm
      · intro hab
        refine ⟨s(π.symm a, π.symm b), π.symm.map_rel_iff.mpr hab, ?_⟩
        change s(π (π.symm a), π (π.symm b)) = s(a, b)
        simp
  conv_rhs => rw [← hmap, Finset.sum_map]
  rfl

/-- An edge `x ~ y` in a graph `H` lies on a 6-cycle (specifically a closed 6-walk with
non-backtracking distinctness conditions `x₂ ≠ x`, `x₅ ≠ y`, `x₃ ≠ y`). -/
def EdgeOnSixCycle {α : Type*} (H : SimpleGraph α) (x y : α) : Prop :=
  ∃ x₂ x₃ x₄ x₅ : α,
    H.Adj x y ∧ H.Adj y x₂ ∧ H.Adj x₂ x₃ ∧ H.Adj x₃ x₄ ∧ H.Adj x₄ x₅ ∧ H.Adj x₅ x ∧
    x₂ ≠ x ∧ x₅ ≠ y ∧ x₃ ≠ y

/-- `EdgeOnSixCycle` is preserved by graph isomorphisms. -/
theorem edgeOnSixCycle_iso {α β : Type*} {H₁ : SimpleGraph α} {H₂ : SimpleGraph β}
    (φ : H₁ ≃g H₂) {x y : α} :
    EdgeOnSixCycle H₂ (φ x) (φ y) ↔ EdgeOnSixCycle H₁ x y := by
  constructor
  · rintro ⟨x₂, x₃, x₄, x₅, h01, h12, h23, h34, h45, h50, hne20, hne51, hne31⟩
    refine ⟨φ.symm x₂, φ.symm x₃, φ.symm x₄, φ.symm x₅, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact φ.map_rel_iff.mp h01
    · simpa [φ.apply_symm_apply] using φ.symm.map_rel_iff.mpr h12
    · exact φ.symm.map_rel_iff.mpr h23
    · exact φ.symm.map_rel_iff.mpr h34
    · exact φ.symm.map_rel_iff.mpr h45
    · simpa [φ.apply_symm_apply] using φ.symm.map_rel_iff.mpr h50
    · intro h; exact hne20 (by simpa [φ.apply_symm_apply] using congrArg φ h)
    · intro h; exact hne51 (by simpa [φ.apply_symm_apply] using congrArg φ h)
    · intro h; exact hne31 (by simpa [φ.apply_symm_apply] using congrArg φ h)
  · rintro ⟨x₂, x₃, x₄, x₅, h01, h12, h23, h34, h45, h50, hne20, hne51, hne31⟩
    exact ⟨φ x₂, φ x₃, φ x₄, φ x₅,
      φ.map_rel_iff.mpr h01, φ.map_rel_iff.mpr h12, φ.map_rel_iff.mpr h23,
      φ.map_rel_iff.mpr h34, φ.map_rel_iff.mpr h45, φ.map_rel_iff.mpr h50,
      fun h => hne20 (φ.injective h), fun h => hne51 (φ.injective h),
      fun h => hne31 (φ.injective h)⟩

/-- **No Port-Port Edge Lies on a 6-Cycle** (`[PROVED]`): In `CFI(G, f)` over ANY simple
graph `G` and ANY twist `f`, no port-to-port edge lies on a 6-cycle satisfying `EdgeOnSixCycle`. -/
theorem cfi_no_six_cycle_with_port_edge {G : SimpleGraph V} [DecidableRel G.Adj]
    (f : Sym2 V → Bool) {v u : V} (hadj : G.Adj v u) (b : Bool) :
    ¬ EdgeOnSixCycle (cfiGraph G f)
        (.port v u hadj b) (.port u v hadj.symm (b ^^ f s(v, u))) := by
  rintro ⟨x₂, x₃, x₄, x₅, _, h12, h23, h34, h45, h50, hne20, hne51, hne31⟩
  -- `x₂` is adjacent to `port u v (b ^^ f s(v, u))` and `x₂ ≠ port v u b`, so `x₂` must be inner at `u`.
  cases x₂ with
  | port v₂ u₂ hadj₂ b₂ =>
    simp only [cfiGraph, cfiAdj] at h12
    rcases h12 with ⟨rfl, rfl, hb₂⟩
    have hb_eq : b₂ = b := by
      rw [hb₂, Sym2.eq_swap]
      cases b <;> cases f s(u, v) <;> rfl
    subst hb_eq
    exact hne20 rfl
  | inner w₂ S₂ hsub₂ heven₂ =>
    simp only [cfiGraph, cfiAdj] at h12
    rcases h12 with ⟨rfl, hb_u⟩
    -- `x₃` is adjacent to inner `x₂`, so `x₃` must be a port at `u`.
    cases x₃ with
    | inner _ _ _ _ => exact h23
    | port v₃ u₃ hadj₃ b₃ =>
      simp only [cfiGraph, cfiAdj] at h23
      rcases h23 with ⟨rfl, hb₃⟩
      -- `x₅` is adjacent to `port v u b` and `x₅ ≠ port u v (b ^^ f s(v,u))`, so `x₅` must be inner at `v`.
      cases x₅ with
      | port v₅ u₅ hadj₅ b₅ =>
        simp only [cfiGraph, cfiAdj] at h50
        rcases h50 with ⟨rfl, rfl, hb₅⟩
        have hb_eq : b₅ = (b ^^ f s(u₅, v₅)) := by
          rw [hb₅, Sym2.eq_swap]
          cases b₅ <;> cases f s(u₅, v₅) <;> rfl
        subst hb_eq
        exact hne51 rfl
      | inner w₅ S₅ hsub₅ heven₅ =>
        simp only [cfiGraph, cfiAdj] at h50
        rcases h50 with ⟨rfl, _⟩
        -- `x₄` is adjacent to inner `x₅`, so `x₄` must be a port at `v`.
        cases x₄ with
        | inner _ _ _ _ => exact h45
        | port v₄ u₄ hadj₄ b₄ =>
          simp only [cfiGraph, cfiAdj] at h45
          rcases h45 with ⟨rfl, _⟩
          -- `x₃` (port at `u`) is adjacent to `x₄` (port at `v`), forcing `u₃ = v`.
          simp only [cfiGraph, cfiAdj] at h34
          rcases h34 with ⟨_, rfl, _⟩
          have hb3_eq : b₃ = (b ^^ f s(u₃, w₂)) := hb₃.trans hb_u.symm
          subst hb3_eq
          exact hne31 rfl

/-- In `CFI(G, f)`, if `G.degree v ≥ 3`, then EVERY edge incident to an inner vertex at `v`
lies on a 6-cycle inside the gadget of `v`. -/
theorem cfi_inner_edge_on_six_cycle {G : SimpleGraph V} [DecidableRel G.Adj]
    (f : Sym2 V → Bool) {v : V} (hdeg : 3 ≤ G.degree v)
    (S : Finset V) (hsub : S ⊆ G.neighborFinset v) (heven : Even S.card)
    {y : CFIVertex G} (hxy : (cfiGraph G f).Adj (.inner v S hsub heven) y) :
    EdgeOnSixCycle (cfiGraph G f) (.inner v S hsub heven) y := by
  cases y with
  | inner _ _ _ _ => exact absurd hxy id
  | port v' u₁ hadj₁ b₁ =>
    simp only [cfiGraph, cfiAdj] at hxy
    rcases hxy with ⟨rfl, rfl⟩
    have hu₁mem : u₁ ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v u₁).mpr hadj₁
    have hcard_er1 : 2 ≤ ((G.neighborFinset v).erase u₁).card := by
      rw [Finset.card_erase_of_mem hu₁mem, SimpleGraph.card_neighborFinset_eq_degree]
      omega
    obtain ⟨u₂, hu₂er1⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset v).erase u₁).card)
    have hcard_er2 : 1 ≤ (((G.neighborFinset v).erase u₁).erase u₂).card := by
      rw [Finset.card_erase_of_mem hu₂er1]
      omega
    obtain ⟨u₃, hu₃er2⟩ :=
      Finset.card_pos.mp (by omega : 0 < (((G.neighborFinset v).erase u₁).erase u₂).card)
    have hne21 : u₂ ≠ u₁ := (Finset.mem_erase.mp hu₂er1).1
    have hu₂mem : u₂ ∈ G.neighborFinset v := (Finset.mem_erase.mp hu₂er1).2
    have hne32 : u₃ ≠ u₂ := (Finset.mem_erase.mp hu₃er2).1
    have hne31 : u₃ ≠ u₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hu₃er2).2).1
    have hu₃mem : u₃ ∈ G.neighborFinset v := (Finset.mem_erase.mp (Finset.mem_erase.mp hu₃er2).2).2
    have hadj₂ : G.Adj v u₂ := (SimpleGraph.mem_neighborFinset G v u₂).mp hu₂mem
    have hadj₃ : G.Adj v u₃ := (SimpleGraph.mem_neighborFinset G v u₃).mp hu₃mem
    let T₂₃ : Finset V := {u₂, u₃}
    let T₁₃ : Finset V := {u₁, u₃}
    have hT₂₃sub : T₂₃ ⊆ G.neighborFinset v := by
      intro w hw; simp only [T₂₃, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    have hT₁₃sub : T₁₃ ⊆ G.neighborFinset v := by
      intro w hw; simp only [T₁₃, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    have hT₂₃even : Even T₂₃.card := ⟨1, by simp [T₂₃, Finset.card_pair hne32.symm]⟩
    have hT₁₃even : Even T₁₃.card := ⟨1, by simp [T₁₃, Finset.card_pair hne31.symm]⟩
    let S₁ := symmDiff S T₂₃
    let S₂ := symmDiff S T₁₃
    have hS₁sub : S₁ ⊆ G.neighborFinset v := fun w hw => by
      rcases Finset.mem_symmDiff.mp hw with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact hsub h1
      · exact hT₂₃sub h2
    have hS₂sub : S₂ ⊆ G.neighborFinset v := fun w hw => by
      rcases Finset.mem_symmDiff.mp hw with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact hsub h1
      · exact hT₁₃sub h2
    have hu₁_S₁ : decide (u₁ ∈ S₁) = decide (u₁ ∈ S) := by
      have hu₁T : u₁ ∉ T₂₃ := by simp [T₂₃, hne21.symm, hne31.symm]
      simp [S₁, Finset.mem_symmDiff, hu₁T]
    have hu₃_S₁ : decide (u₃ ∈ S₁) = !(decide (u₃ ∈ S)) := by
      have hu₃T : u₃ ∈ T₂₃ := by simp [T₂₃]
      by_cases h : u₃ ∈ S <;> simp [S₁, Finset.mem_symmDiff, hu₃T, h]
    have hu₃_S₂ : decide (u₃ ∈ S₂) = !(decide (u₃ ∈ S)) := by
      have hu₃T : u₃ ∈ T₁₃ := by simp [T₁₃]
      by_cases h : u₃ ∈ S <;> simp [S₂, Finset.mem_symmDiff, hu₃T, h]
    have hu₂_S₂ : decide (u₂ ∈ S₂) = decide (u₂ ∈ S) := by
      have hu₂T : u₂ ∉ T₁₃ := by simp [T₁₃, hne21, hne32.symm]
      simp [S₂, Finset.mem_symmDiff, hu₂T]
    refine ⟨.inner v S₁ hS₁sub (even_card_symmDiff heven hT₂₃even),
            .port v u₃ hadj₃ (!(decide (u₃ ∈ S))),
            .inner v S₂ hS₂sub (even_card_symmDiff heven hT₁₃even),
            .port v u₂ hadj₂ (decide (u₂ ∈ S)),
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [cfiGraph, cfiAdj]
    · simp [cfiGraph, cfiAdj, hu₁_S₁]
    · simp [cfiGraph, cfiAdj, hu₃_S₁]
    · simp [cfiGraph, cfiAdj, hu₃_S₂]
    · simp [cfiGraph, cfiAdj, hu₂_S₂]
    · simp [cfiGraph, cfiAdj]
    · intro hEq
      have hS_eq : S₁ = S := (CFIVertex.inner.inj hEq).2
      have hcontra := congrArg (fun A : Finset V => decide (u₃ ∈ A)) hS_eq
      rw [hu₃_S₁] at hcontra
      cases h : decide (u₃ ∈ S) <;> simp [h] at hcontra
    · intro hEq
      exact hne21 (CFIVertex.port.inj hEq).2.1
    · intro hEq
      exact hne31 (CFIVertex.port.inj hEq).2.1

/-- **Structural Characterization of Inner Vertices** (`[PROVED]`): Whenever `G` has minimum
degree `≥ 3`, a vertex `x` of `CFI(G, f)` is an inner vertex iff every edge incident to `x`
lies on a 6-cycle. -/
theorem cfi_isInner_iff_all_edges_on_six_cycle {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 3 ≤ G.degree v) (f : Sym2 V → Bool) (x : CFIVertex G) :
    x.isInner = true ↔ ∀ y, (cfiGraph G f).Adj x y → EdgeOnSixCycle (cfiGraph G f) x y := by
  cases x with
  | inner v S hsub heven =>
    simp only [CFIVertex.isInner, true_iff]
    intro y hxy
    exact cfi_inner_edge_on_six_cycle f (hdeg v) S hsub heven hxy
  | port v u hadj b =>
    simp only [CFIVertex.isInner, Bool.false_eq_true, false_iff, not_forall]
    refine ⟨.port u v hadj.symm (b ^^ f s(v, u)), ?_, cfi_no_six_cycle_with_port_edge f hadj b⟩
    simp [cfiGraph, cfiAdj]

/-- Any two inner vertices at the same odd-degree base vertex `v` share a common port neighbor. -/
theorem cfi_inner_common_neighbor_of_odd_deg {G : SimpleGraph V} [DecidableRel G.Adj]
    (f : Sym2 V → Bool) {v : V} (hodd : Odd (G.degree v))
    {S₁ S₂ : Finset V} (hsub₁ : S₁ ⊆ G.neighborFinset v) (heven₁ : Even S₁.card)
    (hsub₂ : S₂ ⊆ G.neighborFinset v) (heven₂ : Even S₂.card) :
    ∃ p : CFIVertex G,
      (cfiGraph G f).Adj (.inner v S₁ hsub₁ heven₁) p ∧
      (cfiGraph G f).Adj (.inner v S₂ hsub₂ heven₂) p := by
  by_contra hno
  push Not at hno
  have hcomp : S₂ = G.neighborFinset v \ S₁ := by
    ext u
    simp only [Finset.mem_sdiff]
    constructor
    · intro hu₂
      refine ⟨hsub₂ hu₂, fun hu₁ => ?_⟩
      have hadj : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp (hsub₂ hu₂)
      exact hno (.port v u hadj true)
        (by simp [cfiGraph, cfiAdj, hu₁]) (by simp [cfiGraph, cfiAdj, hu₂])
    · rintro ⟨huN, hu₁⟩
      by_contra hu₂
      have hadj : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp huN
      exact hno (.port v u hadj false)
        (by simp [cfiGraph, cfiAdj, hu₁]) (by simp [cfiGraph, cfiAdj, hu₂])
  have hsum : S₂.card + S₁.card = G.degree v := by
    rw [hcomp, Finset.card_sdiff_add_card_eq_card hsub₁, SimpleGraph.card_neighborFinset_eq_degree]
  have heven_deg : Even (G.degree v) := hsum ▸ heven₂.add heven₁
  exact Nat.not_even_iff_odd.mpr hodd heven_deg

/-- In `CFI(G, f)`, if two inner vertices share a common neighbor, they lie at the same base
vertex. -/
theorem cfi_inner_eq_base_of_common_neighbor {G : SimpleGraph V} [DecidableRel G.Adj]
    (f : Sym2 V → Bool) {v₁ v₂ : V}
    {S₁ S₂ : Finset V} {hsub₁ : S₁ ⊆ G.neighborFinset v₁} {heven₁ : Even S₁.card}
    {hsub₂ : S₂ ⊆ G.neighborFinset v₂} {heven₂ : Even S₂.card}
    {p : CFIVertex G}
    (h1 : (cfiGraph G f).Adj (.inner v₁ S₁ hsub₁ heven₁) p)
    (h2 : (cfiGraph G f).Adj (.inner v₂ S₂ hsub₂ heven₂) p) :
    v₁ = v₂ := by
  cases p with
  | inner _ _ _ _ => exact absurd h1 id
  | port v u hadj b =>
    simp only [cfiGraph, cfiAdj] at h1 h2
    exact h1.1.trans h2.1.symm

/-- Every port vertex at a base vertex `v` of degree `≥ 2` is adjacent to at least one inner
vertex at `v`. -/
theorem cfi_port_has_inner_neighbor {G : SimpleGraph V} [DecidableRel G.Adj]
    (f : Sym2 V → Bool) {v u : V} (hadj : G.Adj v u) (hdeg : 2 ≤ G.degree v) (b : Bool) :
    ∃ (S : Finset V) (hsub : S ⊆ G.neighborFinset v) (heven : Even S.card),
      (cfiGraph G f).Adj (.inner v S hsub heven) (.port v u hadj b) := by
  cases b with
  | false =>
    exact ⟨∅, Finset.empty_subset _, ⟨0, rfl⟩, by simp [cfiGraph, cfiAdj]⟩
  | true =>
    have humem : u ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v u).mpr hadj
    have hpos : 0 < ((G.neighborFinset v).erase u).card := by
      rw [Finset.card_erase_of_mem humem, SimpleGraph.card_neighborFinset_eq_degree]
      omega
    obtain ⟨u', hu'⟩ := Finset.card_pos.mp hpos
    have hne : u' ≠ u := (Finset.mem_erase.mp hu').1
    have hu'mem : u' ∈ G.neighborFinset v := (Finset.mem_erase.mp hu').2
    refine ⟨{u, u'}, ?_, ⟨1, by simp [Finset.card_pair hne.symm]⟩, ?_⟩
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    · simp [cfiGraph, cfiAdj]

/-- **3-Regularity of CFI Graphs** (`[PROVED]`): If the base graph `G` is 3-regular, then
`CFI(G, f)` is ALSO 3-regular for EVERY edge-twist assignment `f`. -/
theorem cfiGraph_three_regular {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsRegularOfDegree 3) (f : Sym2 V → Bool) :
    (cfiGraph G f).IsRegularOfDegree 3 := by
  intro x
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  cases x with
  | inner v S hsub heven =>
    -- The neighbors of `inner v S` are in bijection with `G.neighborFinset v` (card 3).
    have hbij :
        ((cfiGraph G f).neighborFinset (.inner v S hsub heven)).card =
        (G.neighborFinset v).card := by
      refine Finset.card_bij
        (fun y _ => match y with | .port _ u _ _ => u | .inner w _ _ _ => w)
        ?hi ?hinj ?hsurj
      · intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy
        cases y with
        | inner _ _ _ _ => exact absurd hy id
        | port v' u hadj b =>
          simp only [cfiGraph, cfiAdj] at hy
          rcases hy with ⟨rfl, _⟩
          exact (SimpleGraph.mem_neighborFinset G v u).mpr hadj
      · intro y₁ hy₁ y₂ hy₂ hEq
        rw [SimpleGraph.mem_neighborFinset] at hy₁ hy₂
        cases y₁ with
        | inner _ _ _ _ => exact absurd hy₁ id
        | port v₁ u₁ hadj₁ b₁ =>
          cases y₂ with
          | inner _ _ _ _ => exact absurd hy₂ id
          | port v₂ u₂ hadj₂ b₂ =>
            simp only [cfiGraph, cfiAdj] at hy₁ hy₂
            rcases hy₁ with ⟨rfl, rfl⟩
            rcases hy₂ with ⟨rfl, rfl⟩
            dsimp at hEq
            subst hEq
            rfl
      · intro u hu
        have hadj : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp hu
        refine ⟨.port v u hadj (decide (u ∈ S)), ?_, rfl⟩
        rw [SimpleGraph.mem_neighborFinset]
        simp [cfiGraph, cfiAdj]
    rw [hbij, SimpleGraph.card_neighborFinset_eq_degree, hG v]
  | port v u hadj b =>
    -- `port v u b` has 1 port neighbor and 2 inner neighbors (the other two neighbors of `v`
    -- determine the 2 valid even subsets of `N(v)` agreeing with `b` at `u`).
    have humem : u ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v u).mpr hadj
    have her1 : ((G.neighborFinset v).erase u).card = 2 := by
      rw [Finset.card_erase_of_mem humem, SimpleGraph.card_neighborFinset_eq_degree, hG v]
    obtain ⟨u₁, u₂, hne12, hpair⟩ := Finset.card_eq_two.mp her1
    have hu₁er : u₁ ∈ (G.neighborFinset v).erase u := by rw [hpair]; simp
    have hu₂er : u₂ ∈ (G.neighborFinset v).erase u := by rw [hpair]; simp
    have hne1u : u₁ ≠ u := (Finset.mem_erase.mp hu₁er).1
    have hne2u : u₂ ≠ u := (Finset.mem_erase.mp hu₂er).1
    have hu₁mem : u₁ ∈ G.neighborFinset v := (Finset.mem_erase.mp hu₁er).2
    have hu₂mem : u₂ ∈ G.neighborFinset v := (Finset.mem_erase.mp hu₂er).2
    have hNv : G.neighborFinset v = {u, u₁, u₂} := by
      rw [← Finset.insert_erase humem, hpair]
    let pOpp : CFIVertex G := .port u v hadj.symm (b ^^ f s(v, u))
    cases b with
    | false =>
      have hS1sub : (∅ : Finset V) ⊆ G.neighborFinset v := Finset.empty_subset _
      have hS2sub : ({u₁, u₂} : Finset V) ⊆ G.neighborFinset v := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      let i₁ : CFIVertex G := .inner v ∅ hS1sub ⟨0, rfl⟩
      let i₂ : CFIVertex G := .inner v {u₁, u₂} hS2sub ⟨1, by simp [Finset.card_pair hne12]⟩
      have hnb : (cfiGraph G f).neighborFinset (.port v u hadj false) = {pOpp, i₁, i₂} := by
        ext y
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hy
          cases y with
          | port v' u' hadj' b' =>
            simp only [cfiGraph, cfiAdj] at hy
            rcases hy with ⟨rfl, rfl, rfl⟩
            exact Or.inl rfl
          | inner w S hsub heven =>
            simp only [cfiGraph, cfiAdj] at hy
            rcases hy with ⟨rfl, huS⟩
            have huNot : u ∉ S := of_decide_eq_false huS.symm
            have hSsub' : S ⊆ {u₁, u₂} := by
              intro z hz
              have hzN := hsub hz
              rw [hNv] at hzN
              simp only [Finset.mem_insert, Finset.mem_singleton] at hzN ⊢
              rcases hzN with rfl | h
              · exact absurd hz huNot
              · exact h
            have hcardle : S.card ≤ 2 := by
              calc S.card ≤ ({u₁, u₂} : Finset V).card := Finset.card_le_card hSsub'
                _ = 2 := Finset.card_pair hne12
            rcases heven with ⟨k, hk⟩
            have hk01 : k = 0 ∨ k = 1 := by omega
            rcases hk01 with rfl | rfl
            · have hS0 : S = ∅ := Finset.card_eq_zero.mp hk
              subst hS0
              exact Or.inr (Or.inl rfl)
            · have hS2 : S = {u₁, u₂} :=
                Finset.eq_of_subset_of_card_le hSsub' (by rw [Finset.card_pair hne12]; omega)
              subst hS2
              exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · simp [pOpp, cfiGraph, cfiAdj]
          · simp [i₁, cfiGraph, cfiAdj]
          · simp [i₂, cfiGraph, cfiAdj, hne1u.symm, hne2u.symm]
      rw [hnb, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]
        intro hEq
        have hS : (∅ : Finset V) = {u₁, u₂} := (CFIVertex.inner.inj hEq).2
        exact Finset.insert_ne_empty u₁ {u₂} hS.symm
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        constructor
        · intro h; dsimp only [pOpp, i₁] at h; cases h
        · intro h; dsimp only [pOpp, i₂] at h; cases h
    | true =>
      have hS1sub : ({u, u₁} : Finset V) ⊆ G.neighborFinset v := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      have hS2sub : ({u, u₂} : Finset V) ⊆ G.neighborFinset v := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      let i₁ : CFIVertex G := .inner v {u, u₁} hS1sub ⟨1, by simp [Finset.card_pair hne1u.symm]⟩
      let i₂ : CFIVertex G := .inner v {u, u₂} hS2sub ⟨1, by simp [Finset.card_pair hne2u.symm]⟩
      have hnb : (cfiGraph G f).neighborFinset (.port v u hadj true) = {pOpp, i₁, i₂} := by
        ext y
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hy
          cases y with
          | port v' u' hadj' b' =>
            simp only [cfiGraph, cfiAdj] at hy
            rcases hy with ⟨rfl, rfl, rfl⟩
            exact Or.inl rfl
          | inner w S hsub heven =>
            simp only [cfiGraph, cfiAdj] at hy
            rcases hy with ⟨rfl, huS⟩
            have huIn : u ∈ S := of_decide_eq_true huS.symm
            have hSsub' : S.erase u ⊆ {u₁, u₂} := by
              intro z hz
              have hzN := hsub (Finset.mem_erase.mp hz).2
              rw [hNv] at hzN
              simp only [Finset.mem_insert, Finset.mem_singleton] at hzN ⊢
              rcases hzN with rfl | h
              · exact absurd rfl (Finset.mem_erase.mp hz).1
              · exact h
            have hcardle : S.card ≤ 3 := by
              calc S.card ≤ (G.neighborFinset w).card := Finset.card_le_card hsub
                _ = 3 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hG w]
            have hpos : 0 < S.card := Finset.card_pos.mpr ⟨u, huIn⟩
            rcases heven with ⟨k, hk⟩
            have hk1 : S.card = 2 := by omega
            have her_card : (S.erase u).card = 1 := by
              rw [Finset.card_erase_of_mem huIn, hk1]
            obtain ⟨z, hzEq⟩ := Finset.card_eq_one.mp her_card
            have hzIn : z ∈ ({u₁, u₂} : Finset V) := hSsub' (by rw [hzEq]; simp)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzIn
            have hS_eq : S = insert u {z} := by rw [← hzEq, Finset.insert_erase huIn]
            rcases hzIn with rfl | rfl
            · subst hS_eq
              exact Or.inr (Or.inl rfl)
            · subst hS_eq
              exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · simp [pOpp, cfiGraph, cfiAdj]
          · simp [i₁, cfiGraph, cfiAdj]
          · simp [i₂, cfiGraph, cfiAdj]
      rw [hnb, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]
        intro hEq
        have hS : ({u, u₁} : Finset V) = {u, u₂} := (CFIVertex.inner.inj hEq).2
        have hu₁in : u₁ ∈ ({u, u₂} : Finset V) := by rw [← hS]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁in
        rcases hu₁in with h | h
        · exact hne1u h
        · exact hne12 h
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        constructor
        · intro h; dsimp only [pOpp, i₁] at h; cases h
        · intro h; dsimp only [pOpp, i₂] at h; cases h

/-- **1-WL Indistinguishability of All 3-Regular CFI Pairs** (`[PROVED]`, `[BARRIER]`):
For ANY 3-regular base graph `G` and ANY two edge-twist vectors `f₁, f₂`, the graphs
`CFI(G, f₁)` and `CFI(G, f₂)` are 1-WL indistinguishable at every refinement round. -/
theorem cfi_wl1_indistinguishable {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsRegularOfDegree 3) (f₁ f₂ : Sym2 V → Bool) :
    WL1Indistinguishable (cfiGraph G f₁) (cfiGraph G f₂) :=
  wl1_indistinguishable_of_regular (cfiGraph_three_regular hG f₁) (cfiGraph_three_regular hG f₂) rfl

/-- **Uncolored CFI Non-Isomorphism over Any 3-Regular Base Graph** (`[PROVED]`, `[BARRIER]`):
If `G` is 3-regular and `twistParity G f₁ ≠ twistParity G f₂`, then `CFI(G, f₁)` and
`CFI(G, f₂)` are NOT isomorphic even as uncolored simple graphs! -/
theorem cfi_not_iso_of_ne_parity_three_regular {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsRegularOfDegree 3) {f₁ f₂ : Sym2 V → Bool}
    (hne : twistParity G f₁ ≠ twistParity G f₂) :
    ¬ Nonempty (cfiGraph G f₁ ≃g cfiGraph G f₂) := by
  rintro ⟨φ⟩
  have hdeg3 : ∀ v : V, 3 ≤ G.degree v := fun v => by rw [hG v]
  have hodd : ∀ v : V, Odd (G.degree v) := fun v => by rw [hG v]; exact ⟨1, rfl⟩
  -- Step 1: `φ` and `φ.symm` preserve inner vs. port vertices via the 6-cycle characterization.
  have hφ_inner : ∀ x : CFIVertex G, (φ x).isInner = x.isInner := by
    intro x
    apply Bool.eq_iff_iff.mpr
    rw [cfi_isInner_iff_all_edges_on_six_cycle hdeg3 f₂ (φ x),
      cfi_isInner_iff_all_edges_on_six_cycle hdeg3 f₁ x]
    constructor
    · intro h y hxy
      exact (edgeOnSixCycle_iso φ).mp (h (φ y) (φ.map_rel_iff.mpr hxy))
    · intro h y hxy
      have hxy' : (cfiGraph G f₁).Adj x (φ.symm y) := by
        simpa [φ.apply_symm_apply] using φ.symm.map_rel_iff.mpr hxy
      simpa [φ.apply_symm_apply] using (edgeOnSixCycle_iso φ).mpr (h (φ.symm y) hxy')
  have hφs_inner : ∀ y : CFIVertex G, (φ.symm y).isInner = y.isInner := by
    intro y
    have h := hφ_inner (φ.symm y)
    simpa [φ.apply_symm_apply] using h.symm
  -- Step 2: Define the induced base-vertex bijection `πFun` / `πInv`.
  let πFun : V → V := fun v => (φ (CFIVertex.zeroInner v)).base
  let πInv : V → V := fun w => (φ.symm (CFIVertex.zeroInner w)).base
  have hφ_inner_base : ∀ (v : V) (S : Finset V) (hsub : S ⊆ G.neighborFinset v)
      (heven : Even S.card), (φ (.inner v S hsub heven)).base = πFun v := by
    intro v S hsub heven
    obtain ⟨p, hp1, hp2⟩ :=
      cfi_inner_common_neighbor_of_odd_deg f₁ (hodd v) hsub heven
        (Finset.empty_subset _) ⟨0, rfl⟩
    have hi1 : (φ (.inner v S hsub heven)).isInner = true := by
      simpa [CFIVertex.isInner] using hφ_inner (.inner v S hsub heven)
    have hi2 : (φ (CFIVertex.zeroInner v)).isInner = true := by
      simpa [CFIVertex.zeroInner, CFIVertex.isInner] using hφ_inner (CFIVertex.zeroInner v)
    cases hx1 : φ (.inner v S hsub heven) with
    | port _ _ _ _ => simp [hx1, CFIVertex.isInner] at hi1
    | inner w₁ S₁ hsub₁ heven₁ =>
      cases hx2 : φ (CFIVertex.zeroInner v) with
      | port _ _ _ _ => simp [hx2, CFIVertex.isInner] at hi2
      | inner w₂ S₂ hsub₂ heven₂ =>
        have hq1 : (cfiGraph G f₂).Adj (.inner w₁ S₁ hsub₁ heven₁) (φ p) := by
          rw [← hx1]; exact φ.map_rel_iff.mpr hp1
        have hq2 : (cfiGraph G f₂).Adj (.inner w₂ S₂ hsub₂ heven₂) (φ p) := by
          rw [← hx2]; exact φ.map_rel_iff.mpr hp2
        have hw := cfi_inner_eq_base_of_common_neighbor f₂ hq1 hq2
        simp [πFun, hx2, CFIVertex.base, hw]
  have hφs_inner_base : ∀ (w : V) (S : Finset V) (hsub : S ⊆ G.neighborFinset w)
      (heven : Even S.card), (φ.symm (.inner w S hsub heven)).base = πInv w := by
    intro w S hsub heven
    obtain ⟨p, hp1, hp2⟩ :=
      cfi_inner_common_neighbor_of_odd_deg f₂ (hodd w) hsub heven
        (Finset.empty_subset _) ⟨0, rfl⟩
    have hi1 : (φ.symm (.inner w S hsub heven)).isInner = true := by
      simpa [CFIVertex.isInner] using hφs_inner (.inner w S hsub heven)
    have hi2 : (φ.symm (CFIVertex.zeroInner w)).isInner = true := by
      simpa [CFIVertex.zeroInner, CFIVertex.isInner] using hφs_inner (CFIVertex.zeroInner w)
    cases hx1 : φ.symm (.inner w S hsub heven) with
    | port _ _ _ _ => simp [hx1, CFIVertex.isInner] at hi1
    | inner v₁ S₁ hsub₁ heven₁ =>
      cases hx2 : φ.symm (CFIVertex.zeroInner w) with
      | port _ _ _ _ => simp [hx2, CFIVertex.isInner] at hi2
      | inner v₂ S₂ hsub₂ heven₂ =>
        have hq1 : (cfiGraph G f₁).Adj (.inner v₁ S₁ hsub₁ heven₁) (φ.symm p) := by
          rw [← hx1]; exact φ.symm.map_rel_iff.mpr hp1
        have hq2 : (cfiGraph G f₁).Adj (.inner v₂ S₂ hsub₂ heven₂) (φ.symm p) := by
          rw [← hx2]; exact φ.symm.map_rel_iff.mpr hp2
        have hv := cfi_inner_eq_base_of_common_neighbor f₁ hq1 hq2
        simp [πInv, hx2, CFIVertex.base, hv]
  have hleft : ∀ v : V, πInv (πFun v) = v := by
    intro v
    have hi : (φ (CFIVertex.zeroInner v)).isInner = true := by
      simpa [CFIVertex.zeroInner, CFIVertex.isInner] using hφ_inner (CFIVertex.zeroInner v)
    cases hx : φ (CFIVertex.zeroInner v) with
    | port _ _ _ _ => simp [hx, CFIVertex.isInner] at hi
    | inner w S hsub heven =>
      have hw : πFun v = w := by simp [πFun, hx, CFIVertex.base]
      rw [hw, ← hφs_inner_base w S hsub heven, ← hx, φ.symm_apply_apply]
      rfl
  have hright : ∀ w : V, πFun (πInv w) = w := by
    intro w
    have hi : (φ.symm (CFIVertex.zeroInner w)).isInner = true := by
      simpa [CFIVertex.zeroInner, CFIVertex.isInner] using hφs_inner (CFIVertex.zeroInner w)
    cases hx : φ.symm (CFIVertex.zeroInner w) with
    | port _ _ _ _ => simp [hx, CFIVertex.isInner] at hi
    | inner v S hsub heven =>
      have hv : πInv w = v := by simp [πInv, hx, CFIVertex.base]
      rw [hv, ← hφ_inner_base v S hsub heven, ← hx, φ.apply_symm_apply]
      rfl
  -- Step 3: `φ` maps ports at `(v, u)` to ports at `(πFun v, πFun u)`.
  have hφ_port_base : ∀ (v u : V) (hadj : G.Adj v u) (b : Bool),
      (φ (.port v u hadj b)).base = πFun v := by
    intro v u hadj b
    obtain ⟨S, hsub, heven, hiAdj⟩ :=
      cfi_port_has_inner_neighbor f₁ hadj (by rw [hG v]; omega) b
    have hi : (φ (.inner v S hsub heven)).isInner = true := by
      simpa [CFIVertex.isInner] using hφ_inner (.inner v S hsub heven)
    have hp : (φ (.port v u hadj b)).isInner = false := by
      simpa [CFIVertex.isInner] using hφ_inner (.port v u hadj b)
    have hbase := hφ_inner_base v S hsub heven
    cases hx : φ (.inner v S hsub heven) with
    | port _ _ _ _ => simp [hx, CFIVertex.isInner] at hi
    | inner w₁ S₁ hsub₁ heven₁ =>
      cases hy : φ (.port v u hadj b) with
      | inner _ _ _ _ => simp [hy, CFIVertex.isInner] at hp
      | port w₂ u₂ hadj₂ b₂ =>
        have hAdj2 : (cfiGraph G f₂).Adj (.inner w₁ S₁ hsub₁ heven₁) (.port w₂ u₂ hadj₂ b₂) := by
          rw [← hx, ← hy]; exact φ.map_rel_iff.mpr hiAdj
        simp only [cfiGraph, cfiAdj] at hAdj2
        simp only [hx, CFIVertex.base] at hbase
        simp [CFIVertex.base, ← hAdj2.1, hbase]
  have hφ_port_color : ∀ (v u : V) (hadj : G.Adj v u) (b : Bool),
      (φ (.port v u hadj b)).color = .port (πFun v) (πFun u) ∧ G.Adj (πFun v) (πFun u) := by
    intro v u hadj b
    have hAdj1 :
        (cfiGraph G f₁).Adj (.port v u hadj b) (.port u v hadj.symm (b ^^ f₁ s(v, u))) := by
      simp [cfiGraph, cfiAdj]
    have hAdj2 := φ.map_rel_iff.mpr hAdj1
    have hp1 : (φ (.port v u hadj b)).isInner = false := by
      simpa [CFIVertex.isInner] using hφ_inner (.port v u hadj b)
    have hp2 : (φ (.port u v hadj.symm (b ^^ f₁ s(v, u)))).isInner = false := by
      simpa [CFIVertex.isInner] using hφ_inner (.port u v hadj.symm (b ^^ f₁ s(v, u)))
    have hb1 := hφ_port_base v u hadj b
    have hb2 := hφ_port_base u v hadj.symm (b ^^ f₁ s(v, u))
    cases hx : φ (.port v u hadj b) with
    | inner _ _ _ _ => simp [hx, CFIVertex.isInner] at hp1
    | port w₁ z₁ hadj₁ b₁ =>
      cases hy : φ (.port u v hadj.symm (b ^^ f₁ s(v, u))) with
      | inner _ _ _ _ => simp [hy, CFIVertex.isInner] at hp2
      | port w₂ z₂ hadj₂ b₂ =>
        rw [hx, hy] at hAdj2
        simp only [cfiGraph, cfiAdj] at hAdj2
        simp only [hx, CFIVertex.base] at hb1
        simp only [hy, CFIVertex.base] at hb2
        rcases hAdj2 with ⟨_, rfl, _⟩
        rw [hb1, hb2] at hadj₁
        exact ⟨by simp [CFIVertex.color, hb1, hb2], hadj₁⟩
  -- Symmetric adjacency preservation for `πInv`.
  have hφs_port_base : ∀ (v u : V) (hadj : G.Adj v u) (b : Bool),
      (φ.symm (.port v u hadj b)).base = πInv v := by
    intro v u hadj b
    obtain ⟨S, hsub, heven, hiAdj⟩ :=
      cfi_port_has_inner_neighbor f₂ hadj (by rw [hG v]; omega) b
    have hi : (φ.symm (.inner v S hsub heven)).isInner = true := by
      simpa [CFIVertex.isInner] using hφs_inner (.inner v S hsub heven)
    have hp : (φ.symm (.port v u hadj b)).isInner = false := by
      simpa [CFIVertex.isInner] using hφs_inner (.port v u hadj b)
    have hbase := hφs_inner_base v S hsub heven
    cases hx : φ.symm (.inner v S hsub heven) with
    | port _ _ _ _ => simp [hx, CFIVertex.isInner] at hi
    | inner w₁ S₁ hsub₁ heven₁ =>
      cases hy : φ.symm (.port v u hadj b) with
      | inner _ _ _ _ => simp [hy, CFIVertex.isInner] at hp
      | port w₂ u₂ hadj₂ b₂ =>
        have hAdj2 : (cfiGraph G f₁).Adj (.inner w₁ S₁ hsub₁ heven₁) (.port w₂ u₂ hadj₂ b₂) := by
          rw [← hx, ← hy]; exact φ.symm.map_rel_iff.mpr hiAdj
        simp only [cfiGraph, cfiAdj] at hAdj2
        simp only [hx, CFIVertex.base] at hbase
        simp [CFIVertex.base, ← hAdj2.1, hbase]
  have hπInv_adj : ∀ {v u : V}, G.Adj v u → G.Adj (πInv v) (πInv u) := by
    intro v u hadj
    have hAdj1 :
        (cfiGraph G f₂).Adj (.port v u hadj false) (.port u v hadj.symm (f₂ s(v, u))) := by
      simp [cfiGraph, cfiAdj]
    have hAdj2 := φ.symm.map_rel_iff.mpr hAdj1
    have hp1 : (φ.symm (.port v u hadj false)).isInner = false := by
      simpa [CFIVertex.isInner] using hφs_inner (.port v u hadj false)
    have hp2 : (φ.symm (.port u v hadj.symm (f₂ s(v, u)))).isInner = false := by
      simpa [CFIVertex.isInner] using hφs_inner (.port u v hadj.symm (f₂ s(v, u)))
    have hb1 := hφs_port_base v u hadj false
    have hb2 := hφs_port_base u v hadj.symm (f₂ s(v, u))
    cases hx : φ.symm (.port v u hadj false) with
    | inner _ _ _ _ => simp [hx, CFIVertex.isInner] at hp1
    | port w₁ z₁ hadj₁ b₁ =>
      cases hy : φ.symm (.port u v hadj.symm (f₂ s(v, u))) with
      | inner _ _ _ _ => simp [hy, CFIVertex.isInner] at hp2
      | port w₂ z₂ hadj₂ b₂ =>
        rw [hx, hy] at hAdj2
        simp only [cfiGraph, cfiAdj] at hAdj2
        simp only [hx, CFIVertex.base] at hb1
        simp only [hy, CFIVertex.base] at hb2
        rcases hAdj2 with ⟨_, rfl, _⟩
        rwa [hb1, hb2] at hadj₁
  -- Step 4: Assemble the base graph automorphism `π : G ≃g G` and pull back `φ` to a
  -- color-preserving isomorphism `CFI(G, f₁) ≃g CFI(G, f₂ ∘ Sym2.map π)`.
  let π : G ≃g G :=
    { toEquiv :=
        { toFun := πFun
          invFun := πInv
          left_inv := hleft
          right_inv := hright }
      map_rel_iff' := by
        intro u v
        constructor
        · intro h
          have h' := hπInv_adj h
          simpa [hleft u, hleft v] using h'
        · intro h
          exact (hφ_port_color u v h false).2 }
  let ψ : CFIColorIso G f₁ (fun e => f₂ (Sym2.map π e)) :=
    { iso := φ.trans (cfiIsoOfBaseIso π f₂).symm
      color_eq := fun x => by
        cases x with
        | inner v S hsub heven =>
          have hi : (φ (.inner v S hsub heven)).isInner = true := by
            simpa [CFIVertex.isInner] using hφ_inner (.inner v S hsub heven)
          have hb := hφ_inner_base v S hsub heven
          change ((cfiIsoOfBaseIso π f₂).symm (φ (.inner v S hsub heven))).color = .inner v
          cases hx : φ (.inner v S hsub heven) with
          | port _ _ _ _ => simp [hx, CFIVertex.isInner] at hi
          | inner w S' hsub' heven' =>
            simp only [hx, CFIVertex.base] at hb
            change CFIColor.inner (π.symm w) = CFIColor.inner v
            rw [hb]
            exact congrArg CFIColor.inner (hleft v)
        | port v u hadj b =>
          have hc := (hφ_port_color v u hadj b).1
          change ((cfiIsoOfBaseIso π f₂).symm (φ (.port v u hadj b))).color = .port v u
          cases hx : φ (.port v u hadj b) with
          | inner _ _ _ _ => simp [hx, CFIVertex.color] at hc
          | port w z hadj' b' =>
            simp only [hx, CFIVertex.color, CFIColor.port.injEq] at hc
            rcases hc with ⟨rfl, rfl⟩
            change CFIColor.port (π.symm (πFun v)) (π.symm (πFun u)) = CFIColor.port v u
            rw [show π.symm (πFun v) = v from hleft v, show π.symm (πFun u) = u from hleft u] }
  -- Step 5: Contradict `cfi_not_colorIso_of_ne_parity`!
  have hne' : twistParity G f₁ ≠ twistParity G (fun e => f₂ (Sym2.map π e)) := by
    rw [twistParity_comp_iso π f₂]
    exact hne
  exact (cfi_not_colorIso_of_ne_parity hne').false ψ

end ThreeRegularCFI

/-! ## Section 4: Concrete CFI Instance over `K₄` (`[PROVED]`, `[BARRIER]`) -/

/-- The complete graph `K₄` on `Fin 4` (3-regular, connected, 4 vertices, 6 edges). -/
def completeK4 : SimpleGraph (Fin 4) := ⊤

instance : DecidableRel completeK4.Adj := fun _ _ => by
  unfold completeK4; infer_instance

/-- `K₄` is 3-regular. -/
theorem completeK4_regular : completeK4.IsRegularOfDegree 3 := by
  intro v
  fin_cases v <;> decide

/-- `K₄` is connected. -/
theorem completeK4_connected : completeK4.Connected where
  preconnected u v := by
    by_cases h : u = v
    · subst h; exact ⟨SimpleGraph.Walk.nil⟩
    · exact ⟨SimpleGraph.Walk.cons h SimpleGraph.Walk.nil⟩
  nonempty := ⟨0⟩

/-- Untwisted (even-parity) CFI twist on `K₄`: all edges untwisted. -/
def cfiK4EvenTwist : Sym2 (Fin 4) → Bool := fun _ => false

/-- Single-twisted (odd-parity) CFI twist on `K₄`: only edge `{0, 1}` is twisted. -/
def cfiK4OddTwist : Sym2 (Fin 4) → Bool :=
  flipEdge cfiK4EvenTwist s((0 : Fin 4), (1 : Fin 4))

/-- The even-parity CFI graph `CFI(K₄, 0)` (40 vertices, 3-regular). -/
abbrev cfiK4Even : SimpleGraph (CFIVertex completeK4) := cfiGraph completeK4 cfiK4EvenTwist

/-- The odd-parity CFI graph `CFI(K₄, 1)` (40 vertices, 3-regular). -/
abbrev cfiK4Odd : SimpleGraph (CFIVertex completeK4) := cfiGraph completeK4 cfiK4OddTwist

/-- `CFI(K₄, 0)` has global twist parity `0 ∈ ZMod 2`. -/
theorem twistParity_cfiK4Even : twistParity completeK4 cfiK4EvenTwist = 0 := by
  simp [twistParity, cfiK4EvenTwist, boolToZ2]

/-- `CFI(K₄, 1)` has global twist parity `1 ∈ ZMod 2`. -/
theorem twistParity_cfiK4Odd : twistParity completeK4 cfiK4OddTwist = 1 := by
  have he : s((0 : Fin 4), (1 : Fin 4)) ∈ completeK4.edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset]
    change (0 : Fin 4) ≠ 1
    decide
  rw [cfiK4OddTwist, twistParity_flipEdge completeK4 cfiK4EvenTwist he,
    twistParity_cfiK4Even, zero_add]

/-- **Concrete CFI Non-Isomorphism (`CFI(K₄, even) ≇ CFI(K₄, odd)`)** (`[PROVED]`, `[BARRIER]`):
The untwisted and single-twisted CFI graphs over `K₄` are NOT isomorphic even as uncolored
simple graphs. -/
theorem cfi_even_not_iso_odd : ¬ Nonempty (cfiK4Even ≃g cfiK4Odd) :=
  cfi_not_iso_of_ne_parity_three_regular completeK4_regular (by
    rw [twistParity_cfiK4Even, twistParity_cfiK4Odd]
    decide)

/-- **Concrete CFI 1-WL Indistinguishability** (`[PROVED]`, `[BARRIER]`): Both `CFI(K₄, even)`
and `CFI(K₄, odd)` are 3-regular on the same vertex set, hence 1-WL indistinguishable across
all refinement rounds. -/
theorem cfiK4_wl1_indistinguishable : WL1Indistinguishable cfiK4Even cfiK4Odd :=
  cfi_wl1_indistinguishable completeK4_regular cfiK4EvenTwist cfiK4OddTwist

/-- **Concrete CFI Local Indistinguishability (Any Base Vertex Removed)** (`[PROVED]`, `[BARRIER]`):
Removing ANY single base vertex `w : Fin 4` makes `CFI(K₄, even)` and `CFI(K₄, odd)`
isomorphic on the entire remaining 30-vertex graph. -/
theorem cfiK4_local_iso (w : Fin 4) :
    Nonempty
      (cfiK4Even.induce { x : CFIVertex completeK4 | x.base ≠ w } ≃g
       cfiK4Odd.induce { x : CFIVertex completeK4 | x.base ≠ w }) := by
  obtain ⟨u, hu⟩ : ∃ u : Fin 4, completeK4.Adj w u := by
    fin_cases w
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
  exact cfi_local_iso completeK4_connected cfiK4EvenTwist cfiK4OddTwist hu

/-- **Concrete CFI Local Indistinguishability (Any Base Edge Removed)** (`[PROVED]`, `[BARRIER]`):
Removing the ports of ANY single edge `e ∈ completeK4.edgeFinset` makes `CFI(K₄, even)` and
`CFI(K₄, odd)` isomorphic on the entire remaining graph. -/
theorem cfiK4_local_iso_deleteEdge {e : Sym2 (Fin 4)} (he : e ∈ completeK4.edgeFinset) :
    Nonempty
      (cfiK4Even.induce { x : CFIVertex completeK4 | ¬ x.isPortOf e } ≃g
       cfiK4Odd.induce { x : CFIVertex completeK4 | ¬ x.isPortOf e }) :=
  cfi_local_iso_deleteEdge completeK4_connected cfiK4EvenTwist cfiK4OddTwist he

end ComplexityTheory.WeisfeilerLemanCFI
