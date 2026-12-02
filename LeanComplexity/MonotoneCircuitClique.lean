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
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Erdős–Rado Sunflower Lemma and Razborov's Monotone Circuit Lower Bound for CLIQUE

This file formalizes:

1. **The Erdős–Rado Sunflower Lemma (1960)** (`erdos_rado_sunflower`):
   Every family `F` of finite sets of cardinality at most `l` with
   `F.card > l.factorial * (p - 1) ^ l` (for `p ≥ 2`) contains a `p`-sunflower.
2. **Concrete Straight-Line DAG Monotone Circuits** (`MonotoneCircuit`) and the
   **`k`-CLIQUE** Boolean function (`cliqueFunc`) on simple graphs over `Fin n`.
3. **Razborov's Approximation Method (1985) / Alon–Boppana (1987)**:
   Approximators (families of vertex subsets of size `≤ l` and total size `≤ l! * (p - 1)^l`),
   sunflower plucking (`pluck`), approximate `OR` and `AND` gates (`approxOr`, `approxAnd`),
   exact positive test (`k`-clique) false-negative bounds, and exact negative test
   (`(k - 1)`-coloring) false-positive bounds.
4. **Main Quantitative and Asymptotic Lower Bounds**:
   - `razborov_monotone_clique_lower_bound`: general parameter inequality for any `(n, k, l, p)`.
   - `razborov_exponential_clique_lower_bound`: for all `l ≥ 30`, `n ≥ 6 * l ^ 8`, and
     `k = 2 * l ^ 2 + 1`, every monotone circuit computing `k`-CLIQUE on `n` vertices has
     size at least `2 ^ l` (an explicit `2 ^ Ω(n ^ (1 / 8))` exponential lower bound).
   - `razborov_superpolynomial_clique_lower_bound` and
     `razborov_superpolynomial_clique_for_all_large_n`: super-polynomial lower bounds
     against all polynomials `n ^ c`.

*References:*
- P. Erdős and R. Rado, *Intersection theorems for systems of sets*, J. London Math. Soc.
  35 (1960), 85–90.
- A. A. Razborov, *Lower bounds on the monotone complexity of some Boolean functions*,
  Dokl. Akad. Nauk SSSR 281 (1985), 798–801.
- N. Alon and R. B. Boppana, *The monotone circuit complexity of Boolean functions*,
  Combinatorica 7 (1987), 1–22.
- S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Springer, 2012, Chapter 9.
-/

@[expose] public section

namespace ComplexityTheory.MonotoneCircuitClique

open scoped BigOperators

/-! ## Section 1: The Erdős–Rado Sunflower Lemma (1960) -/

/-- A finite family `F` of finite sets is a *sunflower* with *core* `core` if every pair of
distinct sets in `F` has intersection equal to `core`. -/
def IsSunflower {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (core : Finset α) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ≠ B → A ∩ B = core

/-- The Erdős–Rado sunflower threshold `l! * (p - 1) ^ l`. -/
def sunflowerBound (l p : ℕ) : ℕ :=
  l.factorial * (p - 1) ^ l

lemma sunflowerBound_pos (l p : ℕ) (hp : 2 ≤ p) : 0 < sunflowerBound l p := by
  unfold sunflowerBound
  exact Nat.mul_pos (Nat.factorial_pos l) (Nat.pow_pos (by omega))

lemma IsSunflower.subset_of_mem {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {core : Finset α} (hF : IsSunflower F core) (hcard : 2 ≤ F.card)
    {A : Finset α} (hA : A ∈ F) : core ⊆ A := by
  have hne : (F.erase A).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h1 : (F.erase A).card = 0 := by simp [hemp]
    rw [Finset.card_erase_of_mem hA] at h1
    omega
  obtain ⟨B, hB⟩ := hne
  have hBA : B ≠ A := (Finset.mem_erase.mp hB).1
  have hBF : B ∈ F := (Finset.mem_erase.mp hB).2
  have hinter : A ∩ B = core := hF A hA B hBF hBA.symm
  rw [← hinter]
  exact Finset.inter_subset_left

lemma IsSunflower.disjoint_sdiff {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {core : Finset α} (hF : IsSunflower F core)
    {A B : Finset α} (hA : A ∈ F) (hB : B ∈ F) (hAB : A ≠ B) :
    Disjoint (A \ core) (B \ core) := by
  rw [Finset.disjoint_left]
  intro x hxA hxB
  have hx1 : x ∈ A := (Finset.mem_sdiff.mp hxA).1
  have hx2 : x ∉ core := (Finset.mem_sdiff.mp hxA).2
  have hx3 : x ∈ B := (Finset.mem_sdiff.mp hxB).1
  have hx4 : x ∈ A ∩ B := Finset.mem_inter.mpr ⟨hx1, hx3⟩
  rw [hF A hA B hB hAB] at hx4
  exact hx2 hx4

/-- **Erdős–Rado Sunflower Lemma (1960).**
Every family `F` of finite sets of cardinality at most `l` with
`F.card > l.factorial * (p - 1) ^ l` (for `p ≥ 2`) contains a `p`-sunflower. -/
theorem erdos_rado_sunflower {α : Type*} [DecidableEq α] :
    ∀ (l : ℕ) {p : ℕ}, 2 ≤ p →
      ∀ (F : Finset (Finset α)),
        (∀ A ∈ F, A.card ≤ l) →
        sunflowerBound l p < F.card →
        ∃ S ⊆ F, S.card = p ∧ ∃ core : Finset α, IsSunflower S core
  | 0, p, _hp, F, hle, hgt => by
      have hsub : F ⊆ {∅} := by
        intro A hA
        have h0 : A.card = 0 := Nat.le_zero.mp (hle A hA)
        simp [Finset.card_eq_zero.mp h0]
      have hcard : F.card ≤ 1 := by
        calc F.card ≤ ({∅} : Finset (Finset α)).card := Finset.card_le_card hsub
          _ = 1 := by simp
      simp [sunflowerBound] at hgt
      omega
  | l + 1, p, hp, F, hle, hgt => by
      classical
      let cands : Finset (Finset (Finset α)) :=
        F.powerset.filter fun D => (D : Set (Finset α)).PairwiseDisjoint id
      have hempty_mem : (∅ : Finset (Finset α)) ∈ cands := by
        simp [cands]
      obtain ⟨D, hD_mem, hD_max⟩ := Finset.exists_max_image cands Finset.card ⟨∅, hempty_mem⟩
      have hD_sub : D ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp hD_mem).1
      have hD_disj : (D : Set (Finset α)).PairwiseDisjoint id := (Finset.mem_filter.mp hD_mem).2
      by_cases hDp : p ≤ D.card
      · obtain ⟨S, hSD, hScard⟩ := Finset.exists_subset_card_eq hDp
        refine ⟨S, hSD.trans hD_sub, hScard, ∅, ?_⟩
        intro A hA B hB hAB
        have hdisj : Disjoint A B := hD_disj (hSD hA) (hSD hB) hAB
        exact Finset.disjoint_iff_inter_eq_empty.mp hdisj
      · have hD_lt : D.card < p := Nat.lt_of_not_ge hDp
        let U : Finset α := D.biUnion id
        have hU_eq : U = (D.erase ∅).biUnion id := by
          ext x
          simp only [U, Finset.mem_biUnion, id_eq, Finset.mem_erase]
          constructor
          · rintro ⟨A, hAD, hxA⟩
            exact ⟨A, ⟨fun h => by subst h; simp at hxA, hAD⟩, hxA⟩
          · rintro ⟨A, ⟨_, hAD⟩, hxA⟩
            exact ⟨A, hAD, hxA⟩
        have hU_card : U.card ≤ (D.erase ∅).card * (l + 1) := by
          rw [hU_eq]
          calc ((D.erase ∅).biUnion id).card
              ≤ ∑ A ∈ D.erase ∅, A.card := Finset.card_biUnion_le
            _ ≤ ∑ _A ∈ D.erase ∅, (l + 1) := by
                apply Finset.sum_le_sum
                intro A hA
                exact hle A (hD_sub (Finset.mem_of_mem_erase hA))
            _ = (D.erase ∅).card * (l + 1) := by simp
        have h_hit : ∀ A ∈ F.erase ∅, ∃ x ∈ U, x ∈ A := by
          intro A hA
          have hAne : A ≠ ∅ := (Finset.mem_erase.mp hA).1
          have hAF : A ∈ F := (Finset.mem_erase.mp hA).2
          by_contra hno
          push Not at hno
          have hA_disj_U : Disjoint A U := by
            rw [Finset.disjoint_right]
            exact hno
          have hA_not_D : A ∉ D := by
            intro hAD
            obtain ⟨x, hxA⟩ := Finset.nonempty_iff_ne_empty.mpr hAne
            have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨A, hAD, hxA⟩
            exact hno x hxU hxA
          have h_ins_mem : insert A D ∈ cands := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
            · exact Finset.insert_subset_iff.mpr ⟨hAF, hD_sub⟩
            · intro X hX Y hY hXY
              simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hX hY
              rcases hX with rfl | hXD <;> rcases hY with rfl | hYD
              · exact absurd rfl hXY
              · exact Disjoint.mono_right (Finset.subset_biUnion_of_mem id hYD) hA_disj_U
              · exact (Disjoint.mono_right (Finset.subset_biUnion_of_mem id hXD) hA_disj_U).symm
              · exact hD_disj hXD hYD hXY
          have hle_max := hD_max (insert A D) h_ins_mem
          rw [Finset.card_insert_of_notMem hA_not_D] at hle_max
          omega
        have h_empty_in_D : ∅ ∈ F → ∅ ∈ D := by
          intro hempF
          by_contra hempD
          have h_ins_mem : insert (∅ : Finset α) D ∈ cands := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
            · exact Finset.insert_subset_iff.mpr ⟨hempF, hD_sub⟩
            · intro X hX Y hY hXY
              simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hX hY
              rcases hX with rfl | hXD <;> rcases hY with rfl | hYD
              · exact absurd rfl hXY
              · exact Finset.disjoint_empty_left _
              · exact Finset.disjoint_empty_right _
              · exact hD_disj hXD hYD hXY
          have hle_max := hD_max (insert ∅ D) h_ins_mem
          rw [Finset.card_insert_of_notMem hempD] at hle_max
          omega
        have h_strict : U.card * sunflowerBound l p < (F.erase ∅).card := by
          have hsb : sunflowerBound (l + 1) p = (p - 1) * (l + 1) * sunflowerBound l p := by
            unfold sunflowerBound
            rw [Nat.factorial_succ, pow_succ]
            ring
          by_cases hemp : ∅ ∈ F
          · have hempD : ∅ ∈ D := h_empty_in_D hemp
            have hD_er : (D.erase ∅).card ≤ p - 2 := by
              rw [Finset.card_erase_of_mem hempD]
              omega
            have hF_er : sunflowerBound (l + 1) p ≤ (F.erase ∅).card := by
              rw [Finset.card_erase_of_mem hemp]
              omega
            have hpos : 0 < (l + 1) * sunflowerBound l p :=
              Nat.mul_pos (Nat.succ_pos l) (sunflowerBound_pos l p hp)
            calc U.card * sunflowerBound l p
                ≤ ((D.erase ∅).card * (l + 1)) * sunflowerBound l p :=
                  Nat.mul_le_mul_right _ hU_card
              _ ≤ ((p - 2) * (l + 1)) * sunflowerBound l p :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hD_er)
              _ = (p - 2) * ((l + 1) * sunflowerBound l p) := by ring
              _ < (p - 1) * ((l + 1) * sunflowerBound l p) :=
                  Nat.mul_lt_mul_of_pos_right (by omega) hpos
              _ = sunflowerBound (l + 1) p := by rw [hsb]; ring
              _ ≤ (F.erase ∅).card := hF_er
          · have hD_er : (D.erase ∅).card ≤ p - 1 := by
              calc (D.erase ∅).card ≤ D.card := Finset.card_erase_le
                _ ≤ p - 1 := by omega
            have hF_er : (F.erase ∅).card = F.card := by
              rw [Finset.erase_eq_of_notMem hemp]
            calc U.card * sunflowerBound l p
                ≤ ((D.erase ∅).card * (l + 1)) * sunflowerBound l p :=
                  Nat.mul_le_mul_right _ hU_card
              _ ≤ ((p - 1) * (l + 1)) * sunflowerBound l p :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hD_er)
              _ = sunflowerBound (l + 1) p := by rw [hsb]
              _ < F.card := hgt
              _ = (F.erase ∅).card := hF_er.symm
        have h_sum_ge : (F.erase ∅).card ≤ ∑ x ∈ U, ((F.erase ∅).filter (x ∈ ·)).card := by
          have hsub : F.erase ∅ ⊆ U.biUnion (fun x => (F.erase ∅).filter (x ∈ ·)) := by
            intro A hA
            obtain ⟨x, hxU, hxA⟩ := h_hit A hA
            exact Finset.mem_biUnion.mpr ⟨x, hxU, Finset.mem_filter.mpr ⟨hA, hxA⟩⟩
          exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        have hex : ∃ x ∈ U, sunflowerBound l p < ((F.erase ∅).filter (x ∈ ·)).card := by
          by_contra hall
          push Not at hall
          have hle_sum : ∑ x ∈ U, ((F.erase ∅).filter (x ∈ ·)).card ≤
              U.card * sunflowerBound l p := by
            calc ∑ x ∈ U, ((F.erase ∅).filter (x ∈ ·)).card
                ≤ ∑ _x ∈ U, sunflowerBound l p := Finset.sum_le_sum hall
              _ = U.card * sunflowerBound l p := by simp
          omega
        obtain ⟨x, _hxU, hx_gt⟩ := hex
        let Fx : Finset (Finset α) := (F.erase ∅).filter (x ∈ ·)
        let F' : Finset (Finset α) := Fx.image (fun A => A.erase x)
        have hF'_card : F'.card = Fx.card := by
          apply Finset.card_image_of_injOn
          intro A hA B hB hEq
          have hxA : x ∈ A := (Finset.mem_filter.mp hA).2
          have hxB : x ∈ B := (Finset.mem_filter.mp hB).2
          have := congrArg (insert x) hEq
          simpa [Finset.insert_erase hxA, Finset.insert_erase hxB] using this
        have hF'_le : ∀ A' ∈ F', A'.card ≤ l := by
          intro A' hA'
          obtain ⟨A, hAFx, rfl⟩ := Finset.mem_image.mp hA'
          have hAF : A ∈ F := Finset.mem_of_mem_erase (Finset.mem_filter.mp hAFx).1
          have hxA : x ∈ A := (Finset.mem_filter.mp hAFx).2
          have hAl : A.card ≤ l + 1 := hle A hAF
          rw [Finset.card_erase_of_mem hxA]
          omega
        have hF'_gt : sunflowerBound l p < F'.card := by
          rw [hF'_card]
          exact hx_gt
        obtain ⟨S', hS'_sub, hS'_card, C', hS'_sf⟩ :=
          erdos_rado_sunflower l hp F' hF'_le hF'_gt
        let S : Finset (Finset α) := S'.image (insert x)
        have hS_sub : S ⊆ F := by
          intro B hB
          obtain ⟨A', hA'S', rfl⟩ := Finset.mem_image.mp hB
          obtain ⟨A, hAFx, rfl⟩ := Finset.mem_image.mp (hS'_sub hA'S')
          have hxA : x ∈ A := (Finset.mem_filter.mp hAFx).2
          rw [Finset.insert_erase hxA]
          exact Finset.mem_of_mem_erase (Finset.mem_filter.mp hAFx).1
        have hS_card : S.card = p := by
          rw [← hS'_card]
          apply Finset.card_image_of_injOn
          intro A' hA' B' hB' hEq
          obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp (hS'_sub hA')
          obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp (hS'_sub hB')
          have hxA' : x ∉ A.erase x := Finset.notMem_erase x A
          have hxB' : x ∉ B.erase x := Finset.notMem_erase x B
          have := congrArg (fun T => T.erase x) hEq
          simpa [Finset.erase_insert hxA', Finset.erase_insert hxB'] using this
        refine ⟨S, hS_sub, hS_card, insert x C', ?_⟩
        intro A hA B hB hAB
        obtain ⟨A', hA'S', rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨B', hB'S', rfl⟩ := Finset.mem_image.mp hB
        have hA'B' : A' ≠ B' := fun h => hAB (by rw [h])
        have hinter : A' ∩ B' = C' := hS'_sf A' hA'S' B' hB'S' hA'B'
        ext y
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hyx | hyA', hyx' | hyB'⟩
          · exact Or.inl hyx
          · exact Or.inl hyx
          · exact Or.inl hyx'
          · right
            rw [← hinter]
            exact Finset.mem_inter.mpr ⟨hyA', hyB'⟩
        · rintro (rfl | hyC')
          · exact ⟨Or.inl rfl, Or.inl rfl⟩
          · rw [← hinter] at hyC'
            exact ⟨Or.inr (Finset.mem_inter.mp hyC').1, Or.inr (Finset.mem_inter.mp hyC').2⟩

/-! ## Section 2: Concrete Monotone Circuits and `k`-CLIQUE -/

/-- A single gate in a fan-in-2 straight-line monotone Boolean circuit over `w` available wires. -/
inductive MonotoneGate (w : ℕ) where
  | const (b : Bool) : MonotoneGate w
  | and (i j : Fin w) : MonotoneGate w
  | or (i j : Fin w) : MonotoneGate w
  deriving DecidableEq

/-- Evaluate a single monotone gate on the current wire values. -/
def MonotoneGate.eval {w : ℕ} (g : MonotoneGate w) (wires : Fin w → Bool) : Bool :=
  match g with
  | .const b => b
  | .and i j => wires i && wires j
  | .or i j => wires i || wires j

lemma MonotoneGate.eval_mono {w : ℕ} (g : MonotoneGate w) {u v : Fin w → Bool} (huv : u ≤ v) :
    g.eval u ≤ g.eval v := by
  cases g with
  | const b => exact le_refl b
  | and i j =>
      simp only [MonotoneGate.eval]
      have hi := huv i
      have hj := huv j
      cases hu1 : u i <;> cases hv1 : v i <;> cases hu2 : u j <;> cases hv2 : v j <;>
        simp_all
  | or i j =>
      simp only [MonotoneGate.eval]
      have hi := huv i
      have hj := huv j
      cases hu1 : u i <;> cases hv1 : v i <;> cases hu2 : u j <;> cases hv2 : v j <;>
        simp_all

/-- A straight-line DAG sequence of `s` monotone gates over `m` input wires.
Wires `0, ..., m - 1` carry the inputs, and wire `m + t` carries the output of gate `t`. -/
inductive MonotoneGateSeq (m : ℕ) : ℕ → Type where
  | empty : MonotoneGateSeq m 0
  | snoc {s : ℕ} (prev : MonotoneGateSeq m s) (g : MonotoneGate (m + s)) :
      MonotoneGateSeq m (s + 1)

/-- Evaluate all `m + s` wires of a `MonotoneGateSeq m s` on input `x : Fin m → Bool`. -/
def MonotoneGateSeq.evalWire {m : ℕ} :
    ∀ {s : ℕ}, MonotoneGateSeq m s → (Fin m → Bool) → (Fin (m + s) → Bool)
  | _, .empty, x => x
  | _, .snoc prev g, x => Fin.snoc (prev.evalWire x) (g.eval (prev.evalWire x))

lemma MonotoneGateSeq.evalWire_snoc_castSucc {m s : ℕ} (prev : MonotoneGateSeq m s)
    (g : MonotoneGate (m + s)) (x : Fin m → Bool) (i : Fin (m + s)) :
    (MonotoneGateSeq.snoc prev g).evalWire x i.castSucc = prev.evalWire x i :=
  Fin.snoc_castSucc _ _ _

lemma MonotoneGateSeq.evalWire_snoc_last {m s : ℕ} (prev : MonotoneGateSeq m s)
    (g : MonotoneGate (m + s)) (x : Fin m → Bool) :
    (MonotoneGateSeq.snoc prev g).evalWire x (Fin.last (m + s)) = g.eval (prev.evalWire x) :=
  Fin.snoc_last _ _

lemma MonotoneGateSeq.evalWire_mono {m : ℕ} :
    ∀ {s : ℕ} (seq : MonotoneGateSeq m s) {x y : Fin m → Bool},
      x ≤ y → seq.evalWire x ≤ seq.evalWire y
  | 0, .empty, _x, _y, hxy => hxy
  | s + 1, .snoc prev g, x, y, hxy => by
      intro w
      have hprev := prev.evalWire_mono hxy
      refine Fin.lastCases ?_ ?_ w
      · change (MonotoneGateSeq.snoc prev g).evalWire x (Fin.last (m + s)) ≤
          (MonotoneGateSeq.snoc prev g).evalWire y (Fin.last (m + s))
        rw [evalWire_snoc_last, evalWire_snoc_last]
        exact g.eval_mono hprev
      · intro i
        change (MonotoneGateSeq.snoc prev g).evalWire x i.castSucc ≤
          (MonotoneGateSeq.snoc prev g).evalWire y i.castSucc
        rw [evalWire_snoc_castSucc, evalWire_snoc_castSucc]
        exact hprev i

/-- A concrete fan-in-2 monotone straight-line DAG Boolean circuit on `m` input variables. -/
structure MonotoneCircuit (m : ℕ) where
  size : ℕ
  gates : MonotoneGateSeq m size
  output : Fin (m + size)

/-- Evaluate a monotone circuit on an input assignment `x : Fin m → Bool`. -/
def MonotoneCircuit.eval {m : ℕ} (C : MonotoneCircuit m) (x : Fin m → Bool) : Bool :=
  C.gates.evalWire x C.output

/-- Every `MonotoneCircuit` computes a monotone Boolean function. -/
theorem MonotoneCircuit.eval_monotone {m : ℕ} (C : MonotoneCircuit m) :
    Monotone C.eval := by
  intro x y hxy
  exact C.gates.evalWire_mono hxy C.output

/-- Undirected edges of a simple graph on `Fin n`, represented as ordered pairs `u < v`. -/
abbrev Edge (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 }

/-- The number of unordered edges in the complete graph `K_n`. -/
def numEdges (n : ℕ) : ℕ := Fintype.card (Edge n)

/-- Fixed enumeration of the unordered edges on `Fin n`. -/
noncomputable def edgeEquiv (n : ℕ) : Edge n ≃ Fin (numEdges n) :=
  Fintype.equivFin (Edge n)

/-- Decode a Boolean input vector over `Fin (numEdges n)` into a symmetric irreflexive
adjacency matrix on `Fin n`. -/
noncomputable def inputToGraph (n : ℕ) (x : Fin (numEdges n) → Bool) (u v : Fin n) : Bool :=
  if h : u < v then x (edgeEquiv n ⟨(u, v), h⟩)
  else if h' : v < u then x (edgeEquiv n ⟨(v, u), h'⟩)
  else false

/-- Encode an adjacency matrix on `Fin n` as a Boolean vector over `Fin (numEdges n)`. -/
noncomputable def graphToInput (n : ℕ) (G : Fin n → Fin n → Bool) : Fin (numEdges n) → Bool :=
  fun idx =>
    let e := (edgeEquiv n).symm idx
    G e.1.1 e.1.2

lemma inputToGraph_graphToInput {n : ℕ} (G : Fin n → Fin n → Bool)
    (hsym : ∀ u v, G u v = G v u) {u v : Fin n} (huv : u ≠ v) :
    inputToGraph n (graphToInput n G) u v = G u v := by
  unfold inputToGraph graphToInput
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · simp [hlt]
  · exact absurd rfl huv
  · have hnlt : ¬ u < v := not_lt_of_gt hgt
    simp [hnlt, hgt, hsym u v]

/-- Predicate that a vertex subset `A` forms a clique in graph `G`. -/
def isClique {n : ℕ} (G : Fin n → Fin n → Bool) (A : Finset (Fin n)) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, u ≠ v → G u v = true

instance {n : ℕ} (G : Fin n → Fin n → Bool) (A : Finset (Fin n)) : Decidable (isClique G A) := by
  unfold isClique
  infer_instance

/-- Predicate that a graph `G` on `Fin n` contains a `k`-clique. -/
def hasClique (n k : ℕ) (G : Fin n → Fin n → Bool) : Prop :=
  ∃ S : Finset (Fin n), S.card = k ∧ isClique G S

instance (n k : ℕ) (G : Fin n → Fin n → Bool) : Decidable (hasClique n k G) := by
  unfold hasClique
  infer_instance

/-- The `k`-CLIQUE Boolean function on simple graphs with `n` vertices. -/
noncomputable def cliqueFunc (n k : ℕ) (x : Fin (numEdges n) → Bool) : Bool :=
  decide (hasClique n k (inputToGraph n x))

/-- A monotone circuit `C` computes `k`-CLIQUE on `n` vertices. -/
def ComputesClique (n k : ℕ) (C : MonotoneCircuit (numEdges n)) : Prop :=
  ∀ x : Fin (numEdges n) → Bool, C.eval x = cliqueFunc n k x

/-- Positive test graph: the graph whose edges are precisely the pairs inside `K`. -/
def cliqueGraph {n : ℕ} (K : Finset (Fin n)) (u v : Fin n) : Bool :=
  decide (u ∈ K ∧ v ∈ K ∧ u ≠ v)

lemma cliqueGraph_symm {n : ℕ} (K : Finset (Fin n)) (u v : Fin n) :
    cliqueGraph K u v = cliqueGraph K v u := by
  unfold cliqueGraph
  by_cases hu : u ∈ K <;> by_cases hv : v ∈ K <;> by_cases huv : u = v <;> simp_all [eq_comm]

lemma isClique_cliqueGraph_iff {n : ℕ} {K A : Finset (Fin n)} (hne1 : A.card ≠ 1) :
    isClique (cliqueGraph K) A ↔ A ⊆ K := by
  constructor
  · intro hA u huA
    have h2 : 2 ≤ A.card := by
      have hpos : 0 < A.card := Finset.card_pos.mpr ⟨u, huA⟩
      omega
    have hne : (A.erase u).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have h0 : (A.erase u).card = 0 := by simp [hemp]
      rw [Finset.card_erase_of_mem huA] at h0
      omega
    obtain ⟨v, hv⟩ := hne
    have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
    have hvA : v ∈ A := (Finset.mem_erase.mp hv).2
    have hedge := hA u huA v hvA hvu.symm
    simp only [cliqueGraph, decide_eq_true_eq] at hedge
    exact hedge.1
  · intro hAK u huA v hvA huv
    simp [cliqueGraph, hAK huA, hAK hvA, huv]

lemma cliqueFunc_cliqueGraph {n k : ℕ} {K : Finset (Fin n)} (hK : K.card = k) :
    cliqueFunc n k (graphToInput n (cliqueGraph K)) = true := by
  unfold cliqueFunc
  rw [decide_eq_true_eq]
  refine ⟨K, hK, ?_⟩
  intro u hu v hv huv
  rw [inputToGraph_graphToInput (cliqueGraph K) (cliqueGraph_symm K) huv]
  simp [cliqueGraph, hu, hv, huv]

/-- Negative test graph: the complete `(k - 1)`-partite graph defined by a coloring `χ`. -/
def coloringGraph {n m : ℕ} (χ : Fin n → Fin m) (u v : Fin n) : Bool :=
  decide (χ u ≠ χ v)

lemma coloringGraph_symm {n m : ℕ} (χ : Fin n → Fin m) (u v : Fin n) :
    coloringGraph χ u v = coloringGraph χ v u := by
  unfold coloringGraph
  by_cases h : χ u = χ v <;> simp [h, eq_comm]

lemma isClique_coloringGraph_iff {n m : ℕ} (χ : Fin n → Fin m) (A : Finset (Fin n)) :
    isClique (coloringGraph χ) A ↔ (A : Set (Fin n)).InjOn χ := by
  unfold isClique coloringGraph Set.InjOn
  constructor
  · intro h u hu v hv hEq
    by_contra huv
    have := h u hu v hv huv
    simp [hEq] at this
  · intro h u hu v hv huv
    simp only [decide_eq_true_eq]
    intro hEq
    exact huv (h hu hv hEq)

lemma cliqueFunc_coloringGraph {n k : ℕ} (hk : 2 ≤ k) (χ : Fin n → Fin (k - 1)) :
    cliqueFunc n k (graphToInput n (coloringGraph χ)) = false := by
  unfold cliqueFunc
  rw [decide_eq_false_iff_not]
  rintro ⟨S, hScard, hSclique⟩
  have hinj : (S : Set (Fin n)).InjOn χ := by
    rw [← isClique_coloringGraph_iff]
    intro u hu v hv huv
    have := hSclique u hu v hv huv
    rwa [inputToGraph_graphToInput (coloringGraph χ) (coloringGraph_symm χ) huv] at this
  have hcard_eq : (S.image χ).card = S.card := Finset.card_image_of_injOn hinj
  have hcard_le : (S.image χ).card ≤ k - 1 := by
    calc (S.image χ).card ≤ Fintype.card (Fin (k - 1)) := Finset.card_le_univ _
      _ = k - 1 := Fintype.card_fin (k - 1)
  omega

/-! ## Section 3: Combinatorial Counting Lemmas -/

lemma choose_sub_mul_pow_le :
    ∀ (r n k : ℕ), r ≤ k → k ≤ n →
      n ^ r * Nat.choose (n - r) (k - r) ≤ k ^ r * Nat.choose n k
  | 0, n, k, _, _ => by simp
  | r + 1, n, k, hrk, hkn => by
      have ih := choose_sub_mul_pow_le r n k (by omega) hkn
      have hnr_pos : 0 < n - r := by omega
      have hkr_pos : 0 < k - r := by omega
      have hstep : (n - r) * Nat.choose (n - (r + 1)) (k - (r + 1)) =
          (k - r) * Nat.choose (n - r) (k - r) := by
        have hn1 : n - r = (n - (r + 1)) + 1 := by omega
        have hk1 : k - r = (k - (r + 1)) + 1 := by omega
        rw [hn1, hk1]
        have h := Nat.add_one_mul_choose_eq (n - (r + 1)) (k - (r + 1))
        linarith
      have hnk_mul : n * (k - r) ≤ k * (n - r) := by
        zify [show r ≤ k by omega, show r ≤ n by omega]
        nlinarith
      have hstep_le : n * Nat.choose (n - (r + 1)) (k - (r + 1)) ≤
          k * Nat.choose (n - r) (k - r) := by
        apply Nat.le_of_mul_le_mul_left _ hnr_pos
        calc (n - r) * (n * Nat.choose (n - (r + 1)) (k - (r + 1)))
            = n * ((n - r) * Nat.choose (n - (r + 1)) (k - (r + 1))) := by ring
          _ = n * ((k - r) * Nat.choose (n - r) (k - r)) := by rw [hstep]
          _ = (n * (k - r)) * Nat.choose (n - r) (k - r) := by ring
          _ ≤ (k * (n - r)) * Nat.choose (n - r) (k - r) :=
              Nat.mul_le_mul_right _ hnk_mul
          _ = (n - r) * (k * Nat.choose (n - r) (k - r)) := by ring
      calc n ^ (r + 1) * Nat.choose (n - (r + 1)) (k - (r + 1))
          = n ^ r * (n * Nat.choose (n - (r + 1)) (k - (r + 1))) := by rw [pow_succ]; ring
        _ ≤ n ^ r * (k * Nat.choose (n - r) (k - r)) := Nat.mul_le_mul_left _ hstep_le
        _ = k * (n ^ r * Nat.choose (n - r) (k - r)) := by ring
        _ ≤ k * (k ^ r * Nat.choose n k) := Nat.mul_le_mul_left _ ih
        _ = k ^ (r + 1) * Nat.choose n k := by rw [pow_succ]; ring

/-- The number of `k`-element subsets of `Fin n` containing a fixed set `X` of size `≥ r`
is at most `Nat.choose (n - r) (k - r)`. -/
lemma cliques_containing_card_le {n k r : ℕ} (hrk : r ≤ k)
    {X : Finset (Fin n)} (hXr : r ≤ X.card) :
    ((Finset.univ.powersetCard k).filter fun K => X ⊆ K).card ≤
      Nat.choose (n - r) (k - r) := by
  obtain ⟨X', hX'X, hX'card⟩ := Finset.exists_subset_card_eq hXr
  have hsub : ((Finset.univ.powersetCard k).filter fun K => X ⊆ K) ⊆
      ((Finset.univ.powersetCard k).filter fun K => X' ⊆ K) := by
    intro K hK
    simp only [Finset.mem_filter] at hK ⊢
    exact ⟨hK.1, hX'X.trans hK.2⟩
  have hcard_eq :
      ((Finset.univ.powersetCard k).filter fun K => X' ⊆ K).card =
        ((Finset.univ \ X').powersetCard (k - r)).card := by
    refine Finset.card_bij (fun K _ => K \ X') ?_ ?_ ?_
    · intro K hK
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hK ⊢
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢
        exact hx.2
      · rw [Finset.card_sdiff_of_subset hK.2, hK.1.2, hX'card]
    · intro K₁ hK₁ K₂ hK₂ hEq
      have h1 : X' ⊆ K₁ := (Finset.mem_filter.mp hK₁).2
      have h2 : X' ⊆ K₂ := (Finset.mem_filter.mp hK₂).2
      rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, hEq]
    · intro T hT
      simp only [Finset.mem_powersetCard] at hT
      refine ⟨T ∪ X', ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powersetCard]
        have hdisj : Disjoint T X' := by
          rw [Finset.disjoint_left]
          intro x hxT hxX'
          have := hT.1 hxT
          simp [hxX'] at this
        refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩
        rw [Finset.card_union_of_disjoint hdisj, hT.2, hX'card]
        omega
      · have hdisj : Disjoint T X' := by
          rw [Finset.disjoint_left]
          intro x hxT hxX'
          have := hT.1 hxT
          simp [hxX'] at this
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hxT | hxX', hnx⟩
          · exact hxT
          · exact absurd hxX' hnx
        · intro hxT
          exact ⟨Or.inl hxT, Finset.disjoint_left.mp hdisj hxT⟩
  calc ((Finset.univ.powersetCard k).filter fun K => X ⊆ K).card
      ≤ ((Finset.univ.powersetCard k).filter fun K => X' ⊆ K).card := Finset.card_le_card hsub
    _ = ((Finset.univ \ X').powersetCard (k - r)).card := hcard_eq
    _ = Nat.choose (Finset.univ \ X').card (k - r) := Finset.card_powersetCard _ _
    _ = Nat.choose (n - r) (k - r) := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ X'), Finset.card_univ,
            Fintype.card_fin, hX'card]

/-- Merge a fixed background coloring `χ₀` with a coloring `f` of a vertex subset `P`. -/
def mergeColoring {n m : ℕ} {P : Finset (Fin n)}
    (χ₀ : Fin n → Fin m) (f : P → Fin m) (v : Fin n) : Fin m :=
  if h : v ∈ P then f ⟨v, h⟩ else χ₀ v

/-- Single-petal bound: given `C ⊆ A` with `A.card ≤ l` and a coloring `χ₀` that is injective
on `C`, the number of colorings `f` of the petal `P = A \ C` for which `mergeColoring χ₀ f`
fails to be injective on `A` satisfies `(k - 1) * count ≤ Nat.choose l 2 * (k - 1) ^ P.card`. -/
lemma petal_bad_coloring_card_le {n k l : ℕ} (_hk : 2 ≤ k)
    {A C : Finset (Fin n)} (_hCA : C ⊆ A) (hAl : A.card ≤ l)
    (χ₀ : Fin n → Fin (k - 1)) (hCinj : (C : Set (Fin n)).InjOn χ₀) :
    (k - 1) *
      (Finset.univ.filter fun f : (A \ C : Finset (Fin n)) → Fin (k - 1) =>
        ¬ (A : Set (Fin n)).InjOn (mergeColoring χ₀ f)).card ≤
      Nat.choose l 2 * (k - 1) ^ (A \ C).card := by
  classical
  let P : Finset (Fin n) := A \ C
  let badPair (e : Finset (Fin n)) : Finset (P → Fin (k - 1)) :=
    Finset.univ.filter fun f =>
      ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧ mergeColoring χ₀ f u = mergeColoring χ₀ f v
  have hsub :
      (Finset.univ.filter fun f : P → Fin (k - 1) =>
        ¬ (A : Set (Fin n)).InjOn (mergeColoring χ₀ f)) ⊆
      (A.powersetCard 2).biUnion badPair := by
    intro f hf
    have hnot : ¬ (A : Set (Fin n)).InjOn (mergeColoring χ₀ f) := (Finset.mem_filter.mp hf).2
    unfold Set.InjOn at hnot
    push Not at hnot
    obtain ⟨u, huA, v, hvA, hEq, huv⟩ := hnot
    refine Finset.mem_biUnion.mpr ⟨{u, v}, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair huv⟩
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    · simp only [badPair, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨u, by simp, v, by simp, huv, hEq⟩
  have hpair_bound : ∀ e ∈ A.powersetCard 2,
      (k - 1) * (badPair e).card ≤ (k - 1) ^ P.card := by
    intro e he
    have hesub : e ⊆ A := (Finset.mem_powersetCard.mp he).1
    have hecard : e.card = 2 := (Finset.mem_powersetCard.mp he).2
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hecard
    have huA : u ∈ A := hesub (by simp)
    have hvA : v ∈ A := hesub (by simp)
    have hbad_eq : ∀ f : P → Fin (k - 1),
        f ∈ badPair {u, v} → mergeColoring χ₀ f u = mergeColoring χ₀ f v := by
      intro f hf
      simp only [badPair, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      obtain ⟨x, hx, y, hy, hxy, hEq⟩ := hf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact hEq
      · exact hEq.symm
      · exact absurd rfl hxy
    have hbound_of_mem : ∀ (a b : Fin n), a ≠ b → a ∈ P →
        (∀ f ∈ badPair {u, v}, mergeColoring χ₀ f a = mergeColoring χ₀ f b) →
        (k - 1) * (badPair {u, v}).card ≤ (k - 1) ^ P.card := by
      intro a b hab haP heq_ab
      let a' : P := ⟨a, haP⟩
      let restrict : (P → Fin (k - 1)) → ({ x : P // x ≠ a' } → Fin (k - 1)) :=
        fun f x => f x.1
      have hinj : Set.InjOn restrict (badPair {u, v} : Set (P → Fin (k - 1))) := by
        intro f₁ hf₁ f₂ hf₂ hEq
        funext x
        by_cases hx : x = a'
        · subst hx
          have h1 := heq_ab f₁ hf₁
          have h2 := heq_ab f₂ hf₂
          have ha1 : mergeColoring χ₀ f₁ a = f₁ a' := dif_pos haP
          have ha2 : mergeColoring χ₀ f₂ a = f₂ a' := dif_pos haP
          have hbEq : mergeColoring χ₀ f₁ b = mergeColoring χ₀ f₂ b := by
            unfold mergeColoring
            split_ifs with hbP
            · have hne : (⟨b, hbP⟩ : P) ≠ a' := fun h => hab (congrArg Subtype.val h).symm
              exact congrFun hEq ⟨⟨b, hbP⟩, hne⟩
            · rfl
          rw [← ha1, h1, hbEq, ← h2, ha2]
        · exact congrFun hEq ⟨x, hx⟩
      have hcard_le : (badPair {u, v}).card ≤
          Fintype.card ({ x : P // x ≠ a' } → Fin (k - 1)) := by
        calc (badPair {u, v}).card
            = ((badPair {u, v}).image restrict).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ Fintype.card ({ x : P // x ≠ a' } → Fin (k - 1)) := Finset.card_le_univ _
      have hsubcard : Fintype.card { x : P // x ≠ a' } = P.card - 1 := by
        rw [Fintype.card_subtype]
        have heq : Finset.univ.filter (fun x : P => x ≠ a') = Finset.univ.erase a' := by
          ext x; simp
        rw [heq, Finset.card_erase_of_mem (Finset.mem_univ a'), Finset.card_univ, Fintype.card_coe]
      rw [Fintype.card_fun, Fintype.card_fin, hsubcard] at hcard_le
      have hPpos : 1 ≤ P.card := Finset.card_pos.mpr ⟨a, haP⟩
      calc (k - 1) * (badPair {u, v}).card
          ≤ (k - 1) * (k - 1) ^ (P.card - 1) := Nat.mul_le_mul_left _ hcard_le
        _ = (k - 1) ^ P.card := by
            conv_rhs => rw [show P.card = (P.card - 1) + 1 by omega]
            rw [pow_succ']
    by_cases huP : u ∈ P
    · exact hbound_of_mem u v huv huP hbad_eq
    · by_cases hvP : v ∈ P
      · exact hbound_of_mem v u huv.symm hvP (fun f hf => (hbad_eq f hf).symm)
      · have huC : u ∈ C := by
          by_contra hnuC
          exact huP (Finset.mem_sdiff.mpr ⟨huA, hnuC⟩)
        have hvC : v ∈ C := by
          by_contra hnvC
          exact hvP (Finset.mem_sdiff.mpr ⟨hvA, hnvC⟩)
        have hemp : badPair {u, v} = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro f hf
          have hEq := hbad_eq f hf
          rw [mergeColoring, dif_neg huP, mergeColoring, dif_neg hvP] at hEq
          exact huv (hCinj huC hvC hEq)
        simp [hemp]
  calc (k - 1) *
        (Finset.univ.filter fun f : P → Fin (k - 1) =>
          ¬ (A : Set (Fin n)).InjOn (mergeColoring χ₀ f)).card
      ≤ (k - 1) * ((A.powersetCard 2).biUnion badPair).card :=
        Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
    _ ≤ (k - 1) * ∑ e ∈ A.powersetCard 2, (badPair e).card :=
        Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = ∑ e ∈ A.powersetCard 2, (k - 1) * (badPair e).card := Finset.mul_sum _ _ _
    _ ≤ ∑ _e ∈ A.powersetCard 2, (k - 1) ^ P.card := Finset.sum_le_sum hpair_bound
    _ = (A.powersetCard 2).card * (k - 1) ^ P.card := by simp
    _ = Nat.choose A.card 2 * (k - 1) ^ P.card := by rw [Finset.card_powersetCard]
    _ ≤ Nat.choose l 2 * (k - 1) ^ P.card :=
        Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 hAl)

/-- Fraction of `(k - 1)`-colorings that are injective on a set `A` of size `≤ l`:
if `2 * Nat.choose l 2 ≤ k - 1`, at least half of all `(k - 1)^n` colorings are injective on `A`. -/
lemma injOn_coloring_card_ge {n k l : ℕ} (hk : 2 ≤ k)
    {A : Finset (Fin n)} (hAl : A.card ≤ l) (hkl : 2 * Nat.choose l 2 ≤ k - 1) :
    (k - 1) ^ n ≤
      2 * (Finset.univ.filter fun χ : Fin n → Fin (k - 1) => (A : Set (Fin n)).InjOn χ).card := by
  classical
  let good : Finset (Fin n → Fin (k - 1)) :=
    Finset.univ.filter fun χ => (A : Set (Fin n)).InjOn χ
  let bad : Finset (Fin n → Fin (k - 1)) :=
    Finset.univ.filter fun χ => ¬ (A : Set (Fin n)).InjOn χ
  have hsum : good.card + bad.card = (k - 1) ^ n := by
    have hdisj : Disjoint good bad := by
      rw [Finset.disjoint_left]
      intro χ hg hb
      exact (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hg).2
    have hunion : good ∪ bad = Finset.univ := by
      ext χ
      simp only [good, bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact Classical.em _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin]
  let P : Finset (Fin n) := A \ ∅
  have hPA : P = A := Finset.sdiff_empty
  let Rest : Finset (Fin n) := Finset.univ \ P
  let decomp : (Fin n → Fin (k - 1)) ≃ (Rest → Fin (k - 1)) × (P → Fin (k - 1)) :=
    { toFun := fun χ => (fun v => χ v.1, fun v => χ v.1)
      invFun := fun p v =>
        if h : v ∈ P then p.2 ⟨v, h⟩
        else p.1 ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, h⟩⟩
      left_inv := fun χ => by
        funext v
        dsimp
        split_ifs <;> rfl
      right_inv := fun ⟨f1, f2⟩ => by
        refine Prod.ext ?_ ?_
        · funext v
          have hv : v.1 ∉ P := (Finset.mem_sdiff.mp v.2).2
          simp [hv]
        · funext v
          simp [v.2] }
  let S2 : Finset (P → Fin (k - 1)) :=
    Finset.univ.filter fun f =>
      ¬ (A : Set (Fin n)).InjOn (mergeColoring (fun _ => ⟨0, by omega⟩) f)
  have hbad_eq : bad.card = Fintype.card (Rest → Fin (k - 1)) * S2.card := by
    have hbij : bad.card = ((Finset.univ : Finset (Rest → Fin (k - 1))) ×ˢ S2).card := by
      refine Finset.card_bij (fun χ _ => decomp χ) ?_ ?_ ?_
      · intro χ hχ
        have hnot : ¬ (A : Set (Fin n)).InjOn χ := (Finset.mem_filter.mp hχ).2
        simp only [Finset.mem_product, Finset.mem_univ, true_and, S2, Finset.mem_filter]
        refine fun hinj => hnot ?_
        intro u hu v hv hEq
        have huP : u ∈ P := hPA ▸ hu
        have hvP : v ∈ P := hPA ▸ hv
        apply hinj hu hv
        unfold mergeColoring
        rw [dif_pos huP, dif_pos hvP]
        exact hEq
      · intro χ₁ _ χ₂ _ hEq
        exact decomp.injective hEq
      · intro p hp
        refine ⟨decomp.symm p, ?_, decomp.apply_symm_apply p⟩
        have hnot : ¬ (A : Set (Fin n)).InjOn (mergeColoring (fun _ => ⟨0, by omega⟩) p.2) :=
          (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
        simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
        refine fun hinj => hnot ?_
        intro u hu v hv hEq
        have huP : u ∈ P := hPA ▸ hu
        have hvP : v ∈ P := hPA ▸ hv
        apply hinj hu hv
        have hEq' : p.2 ⟨u, huP⟩ = p.2 ⟨v, hvP⟩ := by
          unfold mergeColoring at hEq
          rwa [dif_pos huP, dif_pos hvP] at hEq
        change (if h : u ∈ P then p.2 ⟨u, h⟩ else _) = (if h : v ∈ P then p.2 ⟨v, h⟩ else _)
        rw [dif_pos huP, dif_pos hvP]
        exact hEq'
    rw [hbij, Finset.card_product, Finset.card_univ]
  have hpetal : (k - 1) * S2.card ≤ Nat.choose l 2 * (k - 1) ^ P.card :=
    petal_bad_coloring_card_le hk (Finset.empty_subset A) hAl
      (fun _ => ⟨0, by omega⟩) (by simp [Set.InjOn])
  have hbad_le : (k - 1) * bad.card ≤ Nat.choose l 2 * (k - 1) ^ n := by
    rw [hbad_eq, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    have hrest : Rest.card + P.card = n := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ P), Finset.card_univ, Fintype.card_fin]
      have hPn : P.card ≤ n := by
        calc P.card ≤ Fintype.card (Fin n) := Finset.card_le_univ P
          _ = n := Fintype.card_fin n
      omega
    calc (k - 1) * ((k - 1) ^ Rest.card * S2.card)
        = (k - 1) ^ Rest.card * ((k - 1) * S2.card) := by ring
      _ ≤ (k - 1) ^ Rest.card * (Nat.choose l 2 * (k - 1) ^ P.card) :=
          Nat.mul_le_mul_left _ hpetal
      _ = Nat.choose l 2 * ((k - 1) ^ Rest.card * (k - 1) ^ P.card) := by ring
      _ = Nat.choose l 2 * (k - 1) ^ (Rest.card + P.card) := by rw [pow_add]
      _ = Nat.choose l 2 * (k - 1) ^ n := by rw [hrest]
  have h2bad : 2 * bad.card ≤ (k - 1) ^ n := by
    have hk1 : 0 < k - 1 := by omega
    apply Nat.le_of_mul_le_mul_left _ hk1
    calc (k - 1) * (2 * bad.card)
        = 2 * ((k - 1) * bad.card) := by ring
      _ ≤ 2 * (Nat.choose l 2 * (k - 1) ^ n) := Nat.mul_le_mul_left 2 hbad_le
      _ = (2 * Nat.choose l 2) * (k - 1) ^ n := by ring
      _ ≤ (k - 1) * (k - 1) ^ n := Nat.mul_le_mul_right _ hkl
  change (k - 1) ^ n ≤ 2 * good.card
  omega

/-- **Sunflower Coloring Deception Bound.**
For a `p`-sunflower `S` with core `C` whose members each have size `≤ l`, the number of
`(k - 1)`-colorings `χ` that are injective on `C` yet fail to be injective on every `A ∈ S`
satisfies `(k - 1) ^ p * count ≤ (Nat.choose l 2) ^ p * (k - 1) ^ n`. -/
lemma sunflower_coloring_deceived_card_le {n k l p : ℕ} (hk : 2 ≤ k) (hp : 2 ≤ p)
    {S : Finset (Finset (Fin n))} {C : Finset (Fin n)}
    (hS_card : S.card = p) (hS_sf : IsSunflower S C) (hS_le : ∀ A ∈ S, A.card ≤ l) :
    (k - 1) ^ p *
      (Finset.univ.filter fun χ : Fin n → Fin (k - 1) =>
        (C : Set (Fin n)).InjOn χ ∧ ∀ A ∈ S, ¬ (A : Set (Fin n)).InjOn χ).card ≤
      (Nat.choose l 2) ^ p * (k - 1) ^ n := by
  classical
  have hC_sub : ∀ A ∈ S, C ⊆ A := fun A hA => hS_sf.subset_of_mem (by omega) hA
  let Ptot : Finset (Fin n) := S.biUnion (fun A => A \ C)
  let Rest : Finset (Fin n) := Finset.univ \ Ptot
  have hC_sub_Rest : C ⊆ Rest := by
    intro v hvC
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, ?_⟩
    simp only [Ptot, Finset.mem_biUnion, Finset.mem_sdiff, not_exists, not_and]
    intro A _ _ hnotC
    exact hnotC hvC
  let PetalColor := ∀ A : S, { v : Fin n // v ∈ A.1 \ C } → Fin (k - 1)
  let extendRest (χr : Rest → Fin (k - 1)) (v : Fin n) : Fin (k - 1) :=
    if h : v ∈ Rest then χr ⟨v, h⟩ else ⟨0, by omega⟩
  have h_unique_petal : ∀ {v : Fin n} {A B : Finset (Fin n)},
      A ∈ S → B ∈ S → v ∈ A \ C → v ∈ B \ C → A = B := by
    intro v A B hA hB hvA hvB
    by_contra hAB
    exact Finset.disjoint_left.mp (hS_sf.disjoint_sdiff hA hB hAB) hvA hvB
  have hf_congr : ∀ (f : PetalColor) {A₁ A₂ : Finset (Fin n)} (h₁ : A₁ ∈ S) (h₂ : A₂ ∈ S)
      {w : Fin n} (hw₁ : w ∈ A₁ \ C) (hw₂ : w ∈ A₂ \ C),
      A₁ = A₂ → f ⟨A₁, h₁⟩ ⟨w, hw₁⟩ = f ⟨A₂, h₂⟩ ⟨w, hw₂⟩ := by
    rintro f A₁ _ h₁ h₂ w hw₁ hw₂ rfl
    rfl
  let decomp : (Fin n → Fin (k - 1)) ≃ (Rest → Fin (k - 1)) × PetalColor :=
    { toFun := fun χ => (fun v => χ v.1, fun A v => χ v.1)
      invFun := fun ⟨χr, f⟩ v =>
        if h : v ∈ Ptot then
          let hEx := Finset.mem_biUnion.mp h
          let A := Classical.choose hEx
          let hspec := Classical.choose_spec hEx
          f ⟨A, hspec.1⟩ ⟨v, hspec.2⟩
        else
          χr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, h⟩⟩
      left_inv := fun χ => by
        funext v
        dsimp
        split_ifs <;> rfl
      right_inv := fun ⟨χr, f⟩ => by
        refine Prod.ext ?_ ?_
        · funext v
          have hv : v.1 ∉ Ptot := (Finset.mem_sdiff.mp v.2).2
          simp [hv]
        · funext A v
          have hvP : v.1 ∈ Ptot := Finset.mem_biUnion.mpr ⟨A.1, A.2, v.2⟩
          dsimp
          rw [dif_pos hvP]
          set hEx := Finset.mem_biUnion.mp hvP
          set A' := Classical.choose hEx
          have hspec := Classical.choose_spec hEx
          exact hf_congr f hspec.1 A.2 hspec.2 v.2 (h_unique_petal hspec.1 A.2 hspec.2 v.2) }
  -- Characterize the deceived colorings in the decomposed coordinates.
  let badForRest (χr : Rest → Fin (k - 1)) (A : S) :
      Finset ({ v : Fin n // v ∈ A.1 \ C } → Fin (k - 1)) :=
    Finset.univ.filter fun fA => ¬ (A.1 : Set (Fin n)).InjOn (mergeColoring (extendRest χr) fA)
  let goodRest : Finset (Rest → Fin (k - 1)) :=
    Finset.univ.filter fun χr => (C : Set (Fin n)).InjOn (extendRest χr)
  let target : Finset ((Rest → Fin (k - 1)) × PetalColor) :=
    goodRest.biUnion fun χr =>
      (Fintype.piFinset (badForRest χr)).image (fun f => (χr, f))
  have hcard_eq :
      (Finset.univ.filter fun χ : Fin n → Fin (k - 1) =>
        (C : Set (Fin n)).InjOn χ ∧ ∀ A ∈ S, ¬ (A : Set (Fin n)).InjOn χ).card =
      target.card := by
    refine Finset.card_bij (fun χ _ => decomp χ) ?_ ?_ ?_
    · intro χ hχ
      obtain ⟨hCinj, hSbad⟩ := (Finset.mem_filter.mp hχ).2
      refine Finset.mem_biUnion.mpr ⟨(decomp χ).1, ?_, ?_⟩
      · simp only [goodRest, Finset.mem_filter, Finset.mem_univ, true_and]
        intro u hu v hv hEq
        have huR : u ∈ Rest := hC_sub_Rest hu
        have hvR : v ∈ Rest := hC_sub_Rest hv
        apply hCinj hu hv
        simpa [extendRest, dif_pos huR, dif_pos hvR, decomp] using hEq
      · refine Finset.mem_image.mpr ⟨(decomp χ).2, ?_, rfl⟩
        rw [Fintype.mem_piFinset]
        intro A
        simp only [badForRest, Finset.mem_filter, Finset.mem_univ, true_and]
        intro hinj
        apply hSbad A.1 A.2
        intro u hu v hv hEq
        apply hinj hu hv
        have hagree : ∀ w ∈ A.1, mergeColoring (extendRest (decomp χ).1) ((decomp χ).2 A) w = χ w := by
          intro w hw
          unfold mergeColoring
          split_ifs with hwP
          · rfl
          · have hwC : w ∈ C := by
              by_contra hnwC
              exact hwP (Finset.mem_sdiff.mpr ⟨hw, hnwC⟩)
            simp [extendRest, dif_pos (hC_sub_Rest hwC), decomp]
        rw [hagree u hu, hagree v hv]
        exact hEq
    · intro χ₁ _ χ₂ _ hEq
      exact decomp.injective hEq
    · intro p hp
      obtain ⟨χr, hχr, hp'⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hp'
      refine ⟨decomp.symm (χr, f), ?_, decomp.apply_symm_apply (χr, f)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hχr_inj : (C : Set (Fin n)).InjOn (extendRest χr) := (Finset.mem_filter.mp hχr).2
      have h_on_C : ∀ v ∈ C, decomp.symm (χr, f) v = extendRest χr v := by
        intro v hvC
        have hvR : v ∈ Rest := hC_sub_Rest hvC
        have hvNP : v ∉ Ptot := (Finset.mem_sdiff.mp hvR).2
        simp [decomp, extendRest, dif_neg hvNP, dif_pos hvR]
      refine ⟨?_, ?_⟩
      · intro u hu v hv hEq
        apply hχr_inj hu hv
        rw [← h_on_C u hu, ← h_on_C v hv]
        exact hEq
      · intro A hAS hinj
        have hfA := (Fintype.mem_piFinset.mp hf) ⟨A, hAS⟩
        have hnot : ¬ (A : Set (Fin n)).InjOn (mergeColoring (extendRest χr) (f ⟨A, hAS⟩)) :=
          (Finset.mem_filter.mp hfA).2
        apply hnot
        intro u hu v hv hEq
        apply hinj hu hv
        have h_on_A : ∀ w ∈ A, decomp.symm (χr, f) w =
            mergeColoring (extendRest χr) (f ⟨A, hAS⟩) w := by
          intro w hw
          unfold mergeColoring
          split_ifs with hwP
          · have hwPt : w ∈ Ptot := Finset.mem_biUnion.mpr ⟨A, hAS, hwP⟩
            simp only [decomp, Equiv.coe_fn_symm_mk, dif_pos hwPt]
            set hEx := Finset.mem_biUnion.mp hwPt
            set A' := Classical.choose hEx
            have hspec := Classical.choose_spec hEx
            exact hf_congr f hspec.1 hAS hspec.2 hwP (h_unique_petal hspec.1 hAS hspec.2 hwP)
          · have hwC : w ∈ C := by
              by_contra hnwC
              exact hwP (Finset.mem_sdiff.mpr ⟨hw, hnwC⟩)
            exact h_on_C w hwC
        rw [h_on_A u hu, h_on_A v hv]
        exact hEq
  have htarget_card : target.card ≤ ∑ χr ∈ goodRest, ∏ A : S, (badForRest χr A).card := by
    calc target.card
        ≤ ∑ χr ∈ goodRest, ((Fintype.piFinset (badForRest χr)).image (fun f => (χr, f))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ χr ∈ goodRest, (Fintype.piFinset (badForRest χr)).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = ∑ χr ∈ goodRest, ∏ A : S, (badForRest χr A).card := by
          congr 1; ext χr; exact Fintype.card_piFinset _
  have hPtot_card : Ptot.card = ∑ A : S, (A.1 \ C).card := by
    have hdisj : (S : Set (Finset (Fin n))).PairwiseDisjoint (fun A => A \ C) := by
      intro A hA B hB hAB
      exact hS_sf.disjoint_sdiff hA hB hAB
    rw [Finset.card_biUnion hdisj]
    exact (Finset.sum_coe_sort S (fun A => (A \ C).card)).symm
  have hRest_add : Rest.card + Ptot.card = n := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Ptot), Finset.card_univ, Fintype.card_fin]
    have hle : Ptot.card ≤ n := by
      calc Ptot.card ≤ Fintype.card (Fin n) := Finset.card_le_univ Ptot
        _ = n := Fintype.card_fin n
    omega
  have hS_fintype : Fintype.card S = p := by
    rw [Fintype.card_coe, hS_card]
  have h_per_rest : ∀ χr ∈ goodRest,
      (k - 1) ^ p * ∏ A : S, (badForRest χr A).card ≤
        (Nat.choose l 2) ^ p * (k - 1) ^ Ptot.card := by
    intro χr hχr
    have hχr_inj : (C : Set (Fin n)).InjOn (extendRest χr) := (Finset.mem_filter.mp hχr).2
    calc (k - 1) ^ p * ∏ A : S, (badForRest χr A).card
        = (∏ _A : S, (k - 1)) * ∏ A : S, (badForRest χr A).card := by
          rw [Finset.prod_const, Finset.card_univ, hS_fintype]
      _ = ∏ A : S, ((k - 1) * (badForRest χr A).card) := by
          rw [← Finset.prod_mul_distrib]
      _ ≤ ∏ A : S, (Nat.choose l 2 * (k - 1) ^ (A.1 \ C).card) := by
          apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
          intro A _
          exact petal_bad_coloring_card_le hk (hC_sub A.1 A.2) (hS_le A.1 A.2)
            (extendRest χr) hχr_inj
      _ = (∏ _A : S, Nat.choose l 2) * ∏ A : S, (k - 1) ^ (A.1 \ C).card :=
          Finset.prod_mul_distrib
      _ = (Nat.choose l 2) ^ p * (k - 1) ^ Ptot.card := by
          rw [Finset.prod_const, Finset.card_univ, hS_fintype,
              Finset.prod_pow_eq_pow_sum, hPtot_card]
  calc (k - 1) ^ p *
        (Finset.univ.filter fun χ : Fin n → Fin (k - 1) =>
          (C : Set (Fin n)).InjOn χ ∧ ∀ A ∈ S, ¬ (A : Set (Fin n)).InjOn χ).card
      = (k - 1) ^ p * target.card := by rw [hcard_eq]
    _ ≤ (k - 1) ^ p * ∑ χr ∈ goodRest, ∏ A : S, (badForRest χr A).card :=
        Nat.mul_le_mul_left _ htarget_card
    _ = ∑ χr ∈ goodRest, (k - 1) ^ p * ∏ A : S, (badForRest χr A).card :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ _χr ∈ goodRest, ((Nat.choose l 2) ^ p * (k - 1) ^ Ptot.card) :=
        Finset.sum_le_sum h_per_rest
    _ = goodRest.card * ((Nat.choose l 2) ^ p * (k - 1) ^ Ptot.card) := by simp
    _ ≤ (k - 1) ^ Rest.card * ((Nat.choose l 2) ^ p * (k - 1) ^ Ptot.card) := by
        apply Nat.mul_le_mul_right
        calc goodRest.card ≤ Fintype.card (Rest → Fin (k - 1)) := Finset.card_le_univ _
          _ = (k - 1) ^ Rest.card := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    _ = (Nat.choose l 2) ^ p * ((k - 1) ^ Rest.card * (k - 1) ^ Ptot.card) := by ring
    _ = (Nat.choose l 2) ^ p * (k - 1) ^ (Rest.card + Ptot.card) := by rw [pow_add]
    _ = (Nat.choose l 2) ^ p * (k - 1) ^ n := by rw [hRest_add]

/-! ## Section 4: Razborov's Approximators, Plucking, and Approximate Gates -/

/-- Evaluate a family of vertex subsets `F` on a graph `G`: outputs `true` iff `G` contains a
clique on at least one `A ∈ F`. -/
def evalApprox {n : ℕ} (F : Finset (Finset (Fin n))) (G : Fin n → Fin n → Bool) : Bool :=
  decide (∃ A ∈ F, isClique G A)

lemma evalApprox_eq_true_iff {n : ℕ} (F : Finset (Finset (Fin n))) (G : Fin n → Fin n → Bool) :
    evalApprox F G = true ↔ ∃ A ∈ F, isClique G A := by
  simp [evalApprox]

lemma evalApprox_eq_false_iff {n : ℕ} (F : Finset (Finset (Fin n))) (G : Fin n → Fin n → Bool) :
    evalApprox F G = false ↔ ∀ A ∈ F, ¬ isClique G A := by
  simp [evalApprox]

lemma evalApprox_empty {n : ℕ} (G : Fin n → Fin n → Bool) :
    evalApprox (∅ : Finset (Finset (Fin n))) G = false := by
  simp [evalApprox]

lemma evalApprox_singleton_empty {n : ℕ} (G : Fin n → Fin n → Bool) :
    evalApprox ({∅} : Finset (Finset (Fin n))) G = true := by
  simp [evalApprox, isClique]

lemma evalApprox_union {n : ℕ} (F₁ F₂ : Finset (Finset (Fin n))) (G : Fin n → Fin n → Bool) :
    evalApprox (F₁ ∪ F₂) G = (evalApprox F₁ G || evalApprox F₂ G) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, evalApprox_eq_true_iff, Finset.mem_union]
  constructor
  · rintro ⟨A, hA | hA, hcl⟩
    · exact Or.inl ⟨A, hA, hcl⟩
    · exact Or.inr ⟨A, hA, hcl⟩
  · rintro (⟨A, hA, hcl⟩ | ⟨A, hA, hcl⟩)
    · exact ⟨A, Or.inl hA, hcl⟩
    · exact ⟨A, Or.inr hA, hcl⟩

lemma isClique_mono_subset {n : ℕ} {G : Fin n → Fin n → Bool} {A B : Finset (Fin n)}
    (hAB : A ⊆ B) (hB : isClique G B) : isClique G A :=
  fun u hu v hv huv => hB u (hAB hu) v (hAB hv) huv

/-- Normalize a sunflower core so that singletons collapse to `∅`. On every graph, both `{v}`
and `∅` have identically true clique indicators, while forbidding singletons guarantees that
`isClique (cliqueGraph K) A ↔ A ⊆ K` for every `A` in an approximator. -/
def normCore {n : ℕ} (C : Finset (Fin n)) : Finset (Fin n) :=
  if C.card ≤ 1 then ∅ else C

lemma normCore_subset {n : ℕ} (C : Finset (Fin n)) : normCore C ⊆ C := by
  unfold normCore
  split_ifs
  · exact Finset.empty_subset C
  · exact Finset.Subset.refl C

lemma normCore_card_le {n : ℕ} (C : Finset (Fin n)) : (normCore C).card ≤ C.card :=
  Finset.card_le_card (normCore_subset C)

lemma normCore_card_ne_one {n : ℕ} (C : Finset (Fin n)) : (normCore C).card ≠ 1 := by
  unfold normCore
  split_ifs with h
  · simp
  · omega

lemma isClique_normCore_iff {n : ℕ} (G : Fin n → Fin n → Bool) (C : Finset (Fin n)) :
    isClique G (normCore C) ↔ isClique G C := by
  unfold normCore
  split_ifs with h
  · constructor
    · intro _ u hu v hv huv
      have h2 : 2 ≤ C.card := by
        have hsub : ({u, v} : Finset (Fin n)) ⊆ C := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_pair huv] at hcard
        exact hcard
      omega
    · intro _ u hu
      simp at hu
  · rfl

/-- A Razborov approximator with parameters `(n, l, p)`: a family of at most
`sunflowerBound l p = l! * (p - 1)^l` subsets of `Fin n`, each of size `≤ l` and `≠ 1`. -/
structure Approximator (n l p : ℕ) where
  family : Finset (Finset (Fin n))
  card_le : family.card ≤ sunflowerBound l p
  mem_card_le : ∀ A ∈ family, A.card ≤ l
  mem_card_ne_one : ∀ A ∈ family, A.card ≠ 1

/-- **Plucking Operation (`pluckAux`)** using `erdos_rado_sunflower`:
Repeatedly finds a `p`-sunflower `S ⊆ F` with core `C` whenever `F.card > sunflowerBound l p`
and replaces `S` with `{normCore C}`, strictly reducing cardinality while introducing zero
false negatives on all graphs and at most `(F.card - sunflowerBound l p)` sunflower-step false
positives on `(k - 1)`-colorings. -/
noncomputable def pluckAux (n l p : ℕ) (hp : 2 ≤ p)
    (F : Finset (Finset (Fin n)))
    (hsize : ∀ A ∈ F, A.card ≤ l)
    (hne1 : ∀ A ∈ F, A.card ≠ 1) :
    { G : Finset (Finset (Fin n)) //
      G.card ≤ sunflowerBound l p ∧
      (∀ A ∈ G, A.card ≤ l) ∧
      (∀ A ∈ G, A.card ≠ 1) ∧
      (∀ gr : Fin n → Fin n → Bool, evalApprox F gr = true → evalApprox G gr = true) ∧
      ∀ k : ℕ, 2 ≤ k →
        (k - 1) ^ p *
          (Finset.univ.filter fun χ : Fin n → Fin (k - 1) =>
            evalApprox G (coloringGraph χ) = true ∧
            evalApprox F (coloringGraph χ) = false).card ≤
        (F.card - sunflowerBound l p) * (Nat.choose l 2) ^ p * (k - 1) ^ n } :=
  if hle : F.card ≤ sunflowerBound l p then
    ⟨F, hle, hsize, hne1, fun _ h => h, fun _ _ => by simp⟩
  else
    let hgt : sunflowerBound l p < F.card := Nat.lt_of_not_ge hle
    let hEx := erdos_rado_sunflower l hp F hsize hgt
    let S := Classical.choose hEx
    let hSspec := Classical.choose_spec hEx
    let hS_sub : S ⊆ F := hSspec.1
    let hS_card : S.card = p := hSspec.2.1
    let C := Classical.choose hSspec.2.2
    let hS_sf : IsSunflower S C := Classical.choose_spec hSspec.2.2
    let C' := normCore C
    let F₁ := insert C' (F \ S)
    have hS_le_F : p ≤ F.card := hS_card ▸ Finset.card_le_card hS_sub
    have hF₁_le : F₁.card ≤ F.card - 1 := by
      have hsdiff : (F \ S).card = F.card - p := by
        rw [Finset.card_sdiff_of_subset hS_sub, hS_card]
      have hins : F₁.card ≤ (F \ S).card + 1 := Finset.card_insert_le _ _
      omega
    have hF₁_lt : F₁.card < F.card := by omega
    have hC_sub_all : ∀ A ∈ S, C ⊆ A := fun A hA => hS_sf.subset_of_mem (by omega) hA
    have hC'_le : C'.card ≤ l := by
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨B, hBS⟩ := hSne
      calc C'.card ≤ C.card := normCore_card_le C
        _ ≤ B.card := Finset.card_le_card (hC_sub_all B hBS)
        _ ≤ l := hsize B (hS_sub hBS)
    have hF₁_size : ∀ A ∈ F₁, A.card ≤ l := by
      intro A hA
      simp only [F₁, Finset.mem_insert, Finset.mem_sdiff] at hA
      rcases hA with rfl | ⟨hAF, _⟩
      · exact hC'_le
      · exact hsize A hAF
    have hF₁_ne1 : ∀ A ∈ F₁, A.card ≠ 1 := by
      intro A hA
      simp only [F₁, Finset.mem_insert, Finset.mem_sdiff] at hA
      rcases hA with rfl | ⟨hAF, _⟩
      · exact normCore_card_ne_one C
      · exact hne1 A hAF
    have h_step_fn : ∀ gr : Fin n → Fin n → Bool,
        evalApprox F gr = true → evalApprox F₁ gr = true := by
      intro gr hF
      rw [evalApprox_eq_true_iff] at hF ⊢
      obtain ⟨A, hAF, hclA⟩ := hF
      by_cases hAS : A ∈ S
      · refine ⟨C', Finset.mem_insert_self _ _, ?_⟩
        exact isClique_mono_subset ((normCore_subset C).trans (hC_sub_all A hAS)) hclA
      · exact ⟨A, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hAF, hAS⟩), hclA⟩
    let rec_res := pluckAux n l p hp F₁ hF₁_size hF₁_ne1
    ⟨rec_res.1, rec_res.2.1, rec_res.2.2.1, rec_res.2.2.2.1,
      fun gr hF => rec_res.2.2.2.2.1 gr (h_step_fn gr hF),
      fun k hk => by
        classical
        let badTotal : Finset (Fin n → Fin (k - 1)) :=
          Finset.univ.filter fun χ =>
            evalApprox rec_res.1 (coloringGraph χ) = true ∧
            evalApprox F (coloringGraph χ) = false
        let badStep : Finset (Fin n → Fin (k - 1)) :=
          Finset.univ.filter fun χ =>
            evalApprox F₁ (coloringGraph χ) = true ∧
            evalApprox F (coloringGraph χ) = false
        let badRec : Finset (Fin n → Fin (k - 1)) :=
          Finset.univ.filter fun χ =>
            evalApprox rec_res.1 (coloringGraph χ) = true ∧
            evalApprox F₁ (coloringGraph χ) = false
        have hbad_sub : badTotal ⊆ badStep ∪ badRec := by
          intro χ hχ
          simp only [badTotal, badStep, badRec, Finset.mem_union, Finset.mem_filter,
            Finset.mem_univ, true_and] at hχ ⊢
          cases h1 : evalApprox F₁ (coloringGraph χ)
          · exact Or.inr ⟨hχ.1, rfl⟩
          · exact Or.inl ⟨rfl, hχ.2⟩
        have hstep_sub : badStep ⊆
            Finset.univ.filter fun χ : Fin n → Fin (k - 1) =>
              (C : Set (Fin n)).InjOn χ ∧ ∀ A ∈ S, ¬ (A : Set (Fin n)).InjOn χ := by
          intro χ hχ
          simp only [badStep, Finset.mem_filter, Finset.mem_univ, true_and] at hχ ⊢
          obtain ⟨hF₁_true, hF_false⟩ := hχ
          rw [evalApprox_eq_true_iff] at hF₁_true
          rw [evalApprox_eq_false_iff] at hF_false
          obtain ⟨B, hBF₁, hclB⟩ := hF₁_true
          have hB_eq : B = C' := by
            simp only [F₁, Finset.mem_insert, Finset.mem_sdiff] at hBF₁
            rcases hBF₁ with rfl | ⟨hBF, _⟩
            · rfl
            · exact absurd hclB (hF_false B hBF)
          subst hB_eq
          refine ⟨?_, ?_⟩
          · rw [← isClique_coloringGraph_iff, ← isClique_normCore_iff]
            exact hclB
          · intro A hAS
            rw [← isClique_coloringGraph_iff]
            exact hF_false A (hS_sub hAS)
        have hstep_le : (k - 1) ^ p * badStep.card ≤ (Nat.choose l 2) ^ p * (k - 1) ^ n := by
          calc (k - 1) ^ p * badStep.card
              ≤ (k - 1) ^ p *
                  (Finset.univ.filter fun χ : Fin n → Fin (k - 1) =>
                    (C : Set (Fin n)).InjOn χ ∧ ∀ A ∈ S, ¬ (A : Set (Fin n)).InjOn χ).card :=
                Nat.mul_le_mul_left _ (Finset.card_le_card hstep_sub)
            _ ≤ (Nat.choose l 2) ^ p * (k - 1) ^ n :=
                sunflower_coloring_deceived_card_le hk hp hS_card hS_sf
                  (fun A hA => hsize A (hS_sub hA))
        have hrec_le : (k - 1) ^ p * badRec.card ≤
            (F₁.card - sunflowerBound l p) * (Nat.choose l 2) ^ p * (k - 1) ^ n :=
          rec_res.2.2.2.2.2 k hk
        have hdiff_le : 1 + (F₁.card - sunflowerBound l p) ≤ F.card - sunflowerBound l p := by
          omega
        calc (k - 1) ^ p * badTotal.card
            ≤ (k - 1) ^ p * (badStep ∪ badRec).card :=
              Nat.mul_le_mul_left _ (Finset.card_le_card hbad_sub)
          _ ≤ (k - 1) ^ p * (badStep.card + badRec.card) :=
              Nat.mul_le_mul_left _ (Finset.card_union_le _ _)
          _ = (k - 1) ^ p * badStep.card + (k - 1) ^ p * badRec.card := Nat.mul_add _ _ _
          _ ≤ (Nat.choose l 2) ^ p * (k - 1) ^ n +
              (F₁.card - sunflowerBound l p) * (Nat.choose l 2) ^ p * (k - 1) ^ n :=
              Nat.add_le_add hstep_le hrec_le
          _ = (1 + (F₁.card - sunflowerBound l p)) * (Nat.choose l 2) ^ p * (k - 1) ^ n := by
              ring
          _ ≤ (F.card - sunflowerBound l p) * (Nat.choose l 2) ^ p * (k - 1) ^ n :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hdiff_le)⟩
termination_by F.card

/-- Pluck a family of `≤ l`-sets (none of size `1`) down to an `Approximator n l p`. -/
noncomputable def pluck (n l p : ℕ) (hp : 2 ≤ p)
    (F : Finset (Finset (Fin n)))
    (hsize : ∀ A ∈ F, A.card ≤ l)
    (hne1 : ∀ A ∈ F, A.card ≠ 1) : Approximator n l p :=
  let res := pluckAux n l p hp F hsize hne1
  ⟨res.1, res.2.1, res.2.2.1, res.2.2.2.1⟩

lemma pluck_no_false_negatives {n l p : ℕ} (hp : 2 ≤ p)
    (F : Finset (Finset (Fin n))) (hsize : ∀ A ∈ F, A.card ≤ l) (hne1 : ∀ A ∈ F, A.card ≠ 1)
    (gr : Fin n → Fin n → Bool) (h : evalApprox F gr = true) :
    evalApprox (pluck n l p hp F hsize hne1).family gr = true :=
  (pluckAux n l p hp F hsize hne1).2.2.2.2.1 gr h

lemma pluck_false_positives_le {n l p k : ℕ} (hp : 2 ≤ p) (hk : 2 ≤ k)
    (F : Finset (Finset (Fin n))) (hsize : ∀ A ∈ F, A.card ≤ l) (hne1 : ∀ A ∈ F, A.card ≠ 1) :
    (k - 1) ^ p *
      (Finset.univ.filter fun χ : Fin n → Fin (k - 1) =>
        evalApprox (pluck n l p hp F hsize hne1).family (coloringGraph χ) = true ∧
        evalApprox F (coloringGraph χ) = false).card ≤
      (F.card - sunflowerBound l p) * (Nat.choose l 2) ^ p * (k - 1) ^ n :=
  (pluckAux n l p hp F hsize hne1).2.2.2.2.2 k hk

/-- Constant approximator (`false` ↦ `∅`, `true` ↦ `{∅}`). -/
def approxConst (n l p : ℕ) (hp : 2 ≤ p) (b : Bool) : Approximator n l p :=
  if b then
    { family := {∅}
      card_le := by simpa using Nat.succ_le_of_lt (sunflowerBound_pos l p hp)
      mem_card_le := by intro A hA; simp at hA; subst hA; simp
      mem_card_ne_one := by intro A hA; simp at hA; subst hA; simp }
  else
    { family := ∅
      card_le := by simp
      mem_card_le := by intro A hA; simp at hA
      mem_card_ne_one := by intro A hA; simp at hA }

lemma evalApprox_approxConst {n l p : ℕ} (hp : 2 ≤ p) (b : Bool) (G : Fin n → Fin n → Bool) :
    evalApprox (approxConst n l p hp b).family G = b := by
  cases b
  · simp [approxConst, evalApprox_empty]
  · simp [approxConst, evalApprox_singleton_empty]

/-- Input edge approximator: edge `idx = {u, v}` is represented by `{{u, v}}`. -/
noncomputable def approxEdge (n l p : ℕ) (hl : 2 ≤ l) (hp : 2 ≤ p)
    (idx : Fin (numEdges n)) : Approximator n l p :=
  let e := (edgeEquiv n).symm idx
  { family := {{e.1.1, e.1.2}}
    card_le := by simpa using Nat.succ_le_of_lt (sunflowerBound_pos l p hp)
    mem_card_le := by
      intro A hA
      simp only [Finset.mem_singleton] at hA
      subst hA
      rw [Finset.card_pair (ne_of_lt e.2)]
      exact hl
    mem_card_ne_one := by
      intro A hA
      simp only [Finset.mem_singleton] at hA
      subst hA
      rw [Finset.card_pair (ne_of_lt e.2)]
      omega }

lemma evalApprox_approxEdge {n l p : ℕ} (hl : 2 ≤ l) (hp : 2 ≤ p)
    (idx : Fin (numEdges n)) (G : Fin n → Fin n → Bool) (hsym : ∀ u v, G u v = G v u) :
    evalApprox (approxEdge n l p hl hp idx).family G = graphToInput n G idx := by
  unfold approxEdge graphToInput
  set e := (edgeEquiv n).symm idx
  have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2
  apply Bool.eq_iff_iff.mpr
  rw [evalApprox_eq_true_iff]
  constructor
  · rintro ⟨A, hA, hcl⟩
    simp only [Finset.mem_singleton] at hA
    subst hA
    exact hcl e.1.1 (by simp [e]) e.1.2 (by simp [e]) hne
  · intro hG
    refine ⟨{e.1.1, e.1.2}, Finset.mem_singleton_self _, ?_⟩
    intro u hu v hv huv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · exact hG
    · rw [hsym]; exact hG
    · exact absurd rfl huv

/-- Approximate `OR` gate: union followed by sunflower plucking. -/
noncomputable def approxOr {n l p : ℕ} (hp : 2 ≤ p)
    (F₁ F₂ : Approximator n l p) : Approximator n l p :=
  pluck n l p hp (F₁.family ∪ F₂.family)
    (fun A hA => by
      rcases Finset.mem_union.mp hA with h1 | h2
      · exact F₁.mem_card_le A h1
      · exact F₂.mem_card_le A h2)
    (fun A hA => by
      rcases Finset.mem_union.mp hA with h1 | h2
      · exact F₁.mem_card_ne_one A h1
      · exact F₂.mem_card_ne_one A h2)

/-- `approxOr` introduces zero false negatives on every graph. -/
lemma approxOr_no_false_negatives {n l p : ℕ} (hp : 2 ≤ p)
    (F₁ F₂ : Approximator n l p) (G : Fin n → Fin n → Bool)
    (h : (evalApprox F₁.family G || evalApprox F₂.family G) = true) :
    evalApprox (approxOr hp F₁ F₂).family G = true := by
  apply pluck_no_false_negatives
  rwa [evalApprox_union]

/-- False-positive bound for `approxOr` on `(k - 1)`-colorings. -/
lemma approxOr_false_positives_le {n l p k : ℕ} (hp : 2 ≤ p) (hk : 2 ≤ k)
    (F₁ F₂ : Approximator n l p) :
    (k - 1) ^ p *
      (Finset.univ.filter fun χ : Fin n → Fin (k - 1) =>
        evalApprox (approxOr hp F₁ F₂).family (coloringGraph χ) = true ∧
        (evalApprox F₁.family (coloringGraph χ) || evalApprox F₂.family (coloringGraph χ)) =
          false).card ≤
      (sunflowerBound l p) ^ 2 * (Nat.choose l 2) ^ p * (k - 1) ^ n := by
  have heq :
      (Finset.univ.filter fun χ : Fin n → Fin (k - 1) =>
        evalApprox (approxOr hp F₁ F₂).family (coloringGraph χ) = true ∧
        (evalApprox F₁.family (coloringGraph χ) || evalApprox F₂.family (coloringGraph χ)) =
          false) =
      (Finset.univ.filter fun χ : Fin n → Fin (k - 1) =>
        evalApprox (approxOr hp F₁ F₂).family (coloringGraph χ) = true ∧
        evalApprox (F₁.family ∪ F₂.family) (coloringGraph χ) = false) := by
    ext χ
    simp [evalApprox_union]
  rw [heq]
  have hpluck := pluck_false_positives_le hp hk (F₁.family ∪ F₂.family)
    (fun A hA => by
      rcases Finset.mem_union.mp hA with h1 | h2
      · exact F₁.mem_card_le A h1
      · exact F₂.mem_card_le A h2)
    (fun A hA => by
      rcases Finset.mem_union.mp hA with h1 | h2
      · exact F₁.mem_card_ne_one A h1
      · exact F₂.mem_card_ne_one A h2)
  have hcard : (F₁.family ∪ F₂.family).card - sunflowerBound l p ≤ (sunflowerBound l p) ^ 2 := by
    have h1 : (F₁.family ∪ F₂.family).card ≤ F₁.family.card + F₂.family.card :=
      Finset.card_union_le _ _
    have h2 : F₁.family.card ≤ sunflowerBound l p := F₁.card_le
    have h3 : F₂.family.card ≤ sunflowerBound l p := F₂.card_le
    have hpos : 1 ≤ sunflowerBound l p := sunflowerBound_pos l p hp
    have hsq : sunflowerBound l p ≤ (sunflowerBound l p) ^ 2 := by
      nlinarith
    omega
  exact hpluck.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcard))

/-- Pairwise union of two approximator families before truncation and plucking. -/
def pairwiseUnion {n : ℕ} (F₁ F₂ : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  (F₁ ×ˢ F₂).image (fun ab => ab.1 ∪ ab.2)

/-- Approximate `AND` gate: pairwise unions, truncated to size `≤ l`, followed by plucking. -/
noncomputable def approxAnd {n l p : ℕ} (hp : 2 ≤ p)
    (F₁ F₂ : Approximator n l p) : Approximator n l p :=
  pluck n l p hp ((pairwiseUnion F₁.family F₂.family).filter (fun X => X.card ≤ l))
    (fun X hX => (Finset.mem_filter.mp hX).2)
    (fun X hX => by
      have hmem := (Finset.mem_filter.mp hX).1
      obtain ⟨⟨A, B⟩, hAB, rfl⟩ := Finset.mem_image.mp hmem
      have hA : A ∈ F₁.family := (Finset.mem_product.mp hAB).1
      have hB : B ∈ F₂.family := (Finset.mem_product.mp hAB).2
      have hAne : A.card ≠ 1 := F₁.mem_card_ne_one A hA
      have hBne : B.card ≠ 1 := F₂.mem_card_ne_one B hB
      by_cases hA0 : A.card = 0
      · have hAe : A = ∅ := Finset.card_eq_zero.mp hA0
        simpa [hAe] using hBne
      · have hA2 : 2 ≤ A.card := by omega
        have hle : A.card ≤ (A ∪ B).card := Finset.card_le_card Finset.subset_union_left
        dsimp only
        omega)

/-- False-negative bound for `approxAnd` on `k`-cliques. -/
lemma approxAnd_false_negatives_le {n l p k : ℕ} (hp : 2 ≤ p) (hlk : l + 1 ≤ k)
    (F₁ F₂ : Approximator n l p) :
    ((Finset.univ.powersetCard k).filter fun K : Finset (Fin n) =>
      (evalApprox F₁.family (cliqueGraph K) && evalApprox F₂.family (cliqueGraph K)) = true ∧
      evalApprox (approxAnd hp F₁ F₂).family (cliqueGraph K) = false).card ≤
      (sunflowerBound l p) ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1)) := by
  let W := pairwiseUnion F₁.family F₂.family
  let Wtrunc := W.filter (fun X => X.card ≤ l)
  let Wbig := W.filter (fun X => l + 1 ≤ X.card)
  have hsub :
      ((Finset.univ.powersetCard k).filter fun K : Finset (Fin n) =>
        (evalApprox F₁.family (cliqueGraph K) && evalApprox F₂.family (cliqueGraph K)) = true ∧
        evalApprox (approxAnd hp F₁ F₂).family (cliqueGraph K) = false) ⊆
      Wbig.biUnion (fun X => (Finset.univ.powersetCard k).filter fun K => X ⊆ K) := by
    intro K hK
    have hKcard : K ∈ Finset.univ.powersetCard k := (Finset.mem_filter.mp hK).1
    obtain ⟨hboth, hfalse⟩ := (Finset.mem_filter.mp hK).2
    simp only [Bool.and_eq_true, evalApprox_eq_true_iff] at hboth
    obtain ⟨⟨A, hA, hclA⟩, ⟨B, hB, hclB⟩⟩ := hboth
    have hAK : A ⊆ K := (isClique_cliqueGraph_iff (F₁.mem_card_ne_one A hA)).mp hclA
    have hBK : B ⊆ K := (isClique_cliqueGraph_iff (F₂.mem_card_ne_one B hB)).mp hclB
    have hABK : A ∪ B ⊆ K := Finset.union_subset hAK hBK
    have hAB_W : A ∪ B ∈ W :=
      Finset.mem_image.mpr ⟨(A, B), Finset.mem_product.mpr ⟨hA, hB⟩, rfl⟩
    have hnot_trunc : A ∪ B ∉ Wtrunc := by
      intro htr
      have hclAB : isClique (cliqueGraph K) (A ∪ B) := by
        intro u hu v hv huv
        simp [cliqueGraph, hABK hu, hABK hv, huv]
      have hWtr_true : evalApprox Wtrunc (cliqueGraph K) = true :=
        (evalApprox_eq_true_iff _ _).mpr ⟨A ∪ B, htr, hclAB⟩
      have hres_true : evalApprox (approxAnd hp F₁ F₂).family (cliqueGraph K) = true :=
        pluck_no_false_negatives hp Wtrunc _ _ (cliqueGraph K) hWtr_true
      rw [hfalse] at hres_true
      exact Bool.false_ne_true hres_true
    have hbig : l + 1 ≤ (A ∪ B).card := by
      by_contra hlt
      exact hnot_trunc (Finset.mem_filter.mpr ⟨hAB_W, by omega⟩)
    exact Finset.mem_biUnion.mpr
      ⟨A ∪ B, Finset.mem_filter.mpr ⟨hAB_W, hbig⟩, Finset.mem_filter.mpr ⟨hKcard, hABK⟩⟩
  have hWbig_card : Wbig.card ≤ (sunflowerBound l p) ^ 2 := by
    calc Wbig.card ≤ W.card := Finset.card_filter_le _ _
      _ ≤ (F₁.family ×ˢ F₂.family).card := Finset.card_image_le
      _ = F₁.family.card * F₂.family.card := Finset.card_product _ _
      _ ≤ sunflowerBound l p * sunflowerBound l p :=
          Nat.mul_le_mul F₁.card_le F₂.card_le
      _ = (sunflowerBound l p) ^ 2 := (sq _).symm
  calc ((Finset.univ.powersetCard k).filter fun K : Finset (Fin n) =>
          (evalApprox F₁.family (cliqueGraph K) && evalApprox F₂.family (cliqueGraph K)) = true ∧
          evalApprox (approxAnd hp F₁ F₂).family (cliqueGraph K) = false).card
      ≤ (Wbig.biUnion (fun X => (Finset.univ.powersetCard k).filter fun K => X ⊆ K)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ X ∈ Wbig, ((Finset.univ.powersetCard k).filter fun K => X ⊆ K).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _X ∈ Wbig, Nat.choose (n - (l + 1)) (k - (l + 1)) := by
        apply Finset.sum_le_sum
        intro X hX
        exact cliques_containing_card_le hlk (Finset.mem_filter.mp hX).2
    _ = Wbig.card * Nat.choose (n - (l + 1)) (k - (l + 1)) := by simp
    _ ≤ (sunflowerBound l p) ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1)) :=
        Nat.mul_le_mul_right _ hWbig_card

/-- False-positive bound for `approxAnd` on `(k - 1)`-colorings. -/
lemma approxAnd_false_positives_le {n l p k : ℕ} (hp : 2 ≤ p) (hk : 2 ≤ k)
    (F₁ F₂ : Approximator n l p) :
    (k - 1) ^ p *
      (Finset.univ.filter fun χ : Fin n → Fin (k - 1) =>
        evalApprox (approxAnd hp F₁ F₂).family (coloringGraph χ) = true ∧
        (evalApprox F₁.family (coloringGraph χ) && evalApprox F₂.family (coloringGraph χ)) =
          false).card ≤
      (sunflowerBound l p) ^ 2 * (Nat.choose l 2) ^ p * (k - 1) ^ n := by
  let W := pairwiseUnion F₁.family F₂.family
  let Wtrunc := W.filter (fun X => X.card ≤ l)
  have hsub :
      (Finset.univ.filter fun χ : Fin n → Fin (k - 1) =>
        evalApprox (approxAnd hp F₁ F₂).family (coloringGraph χ) = true ∧
        (evalApprox F₁.family (coloringGraph χ) && evalApprox F₂.family (coloringGraph χ)) =
          false) ⊆
      (Finset.univ.filter fun χ : Fin n → Fin (k - 1) =>
        evalApprox (approxAnd hp F₁ F₂).family (coloringGraph χ) = true ∧
        evalApprox Wtrunc (coloringGraph χ) = false) := by
    intro χ hχ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hχ ⊢
    refine ⟨hχ.1, ?_⟩
    rw [evalApprox_eq_false_iff]
    intro X hX hclX
    have hXW : X ∈ W := (Finset.mem_filter.mp hX).1
    obtain ⟨⟨A, B⟩, hAB, rfl⟩ := Finset.mem_image.mp hXW
    have hA : A ∈ F₁.family := (Finset.mem_product.mp hAB).1
    have hB : B ∈ F₂.family := (Finset.mem_product.mp hAB).2
    have h1 : evalApprox F₁.family (coloringGraph χ) = true :=
      (evalApprox_eq_true_iff _ _).mpr ⟨A, hA, isClique_mono_subset Finset.subset_union_left hclX⟩
    have h2 : evalApprox F₂.family (coloringGraph χ) = true :=
      (evalApprox_eq_true_iff _ _).mpr ⟨B, hB, isClique_mono_subset Finset.subset_union_right hclX⟩
    rw [h1, h2] at hχ
    simp at hχ
  have hpluck := pluck_false_positives_le hp hk Wtrunc
    (fun X hX => (Finset.mem_filter.mp hX).2)
    (fun X hX => by
      have hmem := (Finset.mem_filter.mp hX).1
      obtain ⟨⟨A, B⟩, hAB, rfl⟩ := Finset.mem_image.mp hmem
      have hA : A ∈ F₁.family := (Finset.mem_product.mp hAB).1
      have hB : B ∈ F₂.family := (Finset.mem_product.mp hAB).2
      have hAne : A.card ≠ 1 := F₁.mem_card_ne_one A hA
      have hBne : B.card ≠ 1 := F₂.mem_card_ne_one B hB
      by_cases hA0 : A.card = 0
      · have hAe : A = ∅ := Finset.card_eq_zero.mp hA0
        simpa [hAe] using hBne
      · have hA2 : 2 ≤ A.card := by omega
        have hle : A.card ≤ (A ∪ B).card := Finset.card_le_card Finset.subset_union_left
        dsimp only
        omega)
  have hcard : Wtrunc.card - sunflowerBound l p ≤ (sunflowerBound l p) ^ 2 := by
    calc Wtrunc.card - sunflowerBound l p
        ≤ Wtrunc.card := Nat.sub_le _ _
      _ ≤ W.card := Finset.card_filter_le _ _
      _ ≤ (F₁.family ×ˢ F₂.family).card := Finset.card_image_le
      _ = F₁.family.card * F₂.family.card := Finset.card_product _ _
      _ ≤ sunflowerBound l p * sunflowerBound l p := Nat.mul_le_mul F₁.card_le F₂.card_le
      _ = (sunflowerBound l p) ^ 2 := (sq _).symm
  calc (k - 1) ^ p *
        (Finset.univ.filter fun χ : Fin n → Fin (k - 1) =>
          evalApprox (approxAnd hp F₁ F₂).family (coloringGraph χ) = true ∧
          (evalApprox F₁.family (coloringGraph χ) && evalApprox F₂.family (coloringGraph χ)) =
            false).card
      ≤ (k - 1) ^ p *
        (Finset.univ.filter fun χ : Fin n → Fin (k - 1) =>
          evalApprox (approxAnd hp F₁ F₂).family (coloringGraph χ) = true ∧
          evalApprox Wtrunc (coloringGraph χ) = false).card :=
        Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
    _ ≤ (Wtrunc.card - sunflowerBound l p) * (Nat.choose l 2) ^ p * (k - 1) ^ n := hpluck
    _ ≤ (sunflowerBound l p) ^ 2 * (Nat.choose l 2) ^ p * (k - 1) ^ n :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcard)

/-! ## Section 5: Circuit Approximation and Razborov / Alon–Boppana Main Theorems -/

/-- Approximate a single monotone gate over `w` wire approximators. -/
noncomputable def approxGate {n l p w : ℕ} (hp : 2 ≤ p)
    (g : MonotoneGate w) (wires : Fin w → Approximator n l p) : Approximator n l p :=
  match g with
  | .const b => approxConst n l p hp b
  | .and i j => approxAnd hp (wires i) (wires j)
  | .or i j => approxOr hp (wires i) (wires j)

/-- Associate an `Approximator n l p` to every wire of a straight-line monotone gate sequence. -/
noncomputable def approxWire {n l p : ℕ} (hl : 2 ≤ l) (hp : 2 ≤ p) :
    ∀ {s : ℕ}, MonotoneGateSeq (numEdges n) s → Fin (numEdges n + s) → Approximator n l p
  | _, .empty => approxEdge n l p hl hp
  | _, .snoc prev g =>
      Fin.snoc (approxWire hl hp prev) (approxGate hp g (approxWire hl hp prev))

lemma approxWire_snoc_castSucc {n l p s : ℕ} (hl : 2 ≤ l) (hp : 2 ≤ p)
    (prev : MonotoneGateSeq (numEdges n) s) (g : MonotoneGate (numEdges n + s))
    (i : Fin (numEdges n + s)) :
    approxWire hl hp (MonotoneGateSeq.snoc prev g) i.castSucc = approxWire hl hp prev i :=
  Fin.snoc_castSucc _ _ _

lemma approxWire_snoc_last {n l p s : ℕ} (hl : 2 ≤ l) (hp : 2 ≤ p)
    (prev : MonotoneGateSeq (numEdges n) s) (g : MonotoneGate (numEdges n + s)) :
    approxWire hl hp (MonotoneGateSeq.snoc prev g) (Fin.last (numEdges n + s)) =
      approxGate hp g (approxWire hl hp prev) :=
  Fin.snoc_last _ _

/-- The set of `k`-cliques on which a single gate step introduces a false negative. -/
noncomputable def fnSingle {n k l p w : ℕ} (hp : 2 ≤ p)
    (g : MonotoneGate w) (wires : Fin w → Approximator n l p) : Finset (Finset (Fin n)) :=
  (Finset.univ.powersetCard k).filter fun K =>
    g.eval (fun i => evalApprox (wires i).family (cliqueGraph K)) = true ∧
    evalApprox (approxGate hp g wires).family (cliqueGraph K) = false

lemma fnSingle_card_le {n k l p w : ℕ} (hp : 2 ≤ p) (hlk : l + 1 ≤ k)
    (g : MonotoneGate w) (wires : Fin w → Approximator n l p) :
    (fnSingle (k := k) hp g wires).card ≤
      (sunflowerBound l p) ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1)) := by
  cases g with
  | const b =>
      have hemp : fnSingle (k := k) hp (.const b) wires = ∅ := by
        ext K
        simp [fnSingle, MonotoneGate.eval, approxGate, evalApprox_approxConst]
      simp [hemp]
  | and i j =>
      exact approxAnd_false_negatives_le hp hlk (wires i) (wires j)
  | or i j =>
      have hemp : fnSingle (k := k) hp (.or i j) wires = ∅ := by
        ext K
        simp only [fnSingle, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ hor hfalse
        have htrue := approxOr_no_false_negatives hp (wires i) (wires j) (cliqueGraph K) hor
        rw [approxGate] at hfalse
        rw [hfalse] at htrue
        exact Bool.false_ne_true htrue
      simp [hemp]

/-- Cumulative set of `k`-cliques on which any gate of `seq` introduces a false negative. -/
noncomputable def fnSet {n l p : ℕ} (k : ℕ) (hl : 2 ≤ l) (hp : 2 ≤ p) :
    ∀ {s : ℕ}, MonotoneGateSeq (numEdges n) s → Finset (Finset (Fin n))
  | _, .empty => ∅
  | _, .snoc prev g => fnSet k hl hp prev ∪ fnSingle (k := k) hp g (approxWire hl hp prev)

lemma fnSet_card_le {n l p : ℕ} (k : ℕ) (hl : 2 ≤ l) (hp : 2 ≤ p) (hlk : l + 1 ≤ k) :
    ∀ {s : ℕ} (seq : MonotoneGateSeq (numEdges n) s),
      (fnSet k hl hp seq).card ≤
        s * ((sunflowerBound l p) ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1)))
  | 0, .empty => by simp [fnSet]
  | s + 1, .snoc prev g => by
      have hprev := fnSet_card_le k hl hp hlk prev
      have hsingle := fnSingle_card_le (k := k) hp hlk g (approxWire hl hp prev)
      calc (fnSet k hl hp (.snoc prev g)).card
          ≤ (fnSet k hl hp prev).card +
              (fnSingle (k := k) hp g (approxWire hl hp prev)).card := Finset.card_union_le _ _
        _ ≤ s * ((sunflowerBound l p) ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1))) +
              (sunflowerBound l p) ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1)) :=
            Nat.add_le_add hprev hsingle
        _ = (s + 1) * ((sunflowerBound l p) ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1))) := by
            ring

lemma fnSet_sound {n l p : ℕ} (k : ℕ) (hl : 2 ≤ l) (hp : 2 ≤ p) :
    ∀ {s : ℕ} (seq : MonotoneGateSeq (numEdges n) s) {K : Finset (Fin n)},
      K ∈ Finset.univ.powersetCard k →
      K ∉ fnSet k hl hp seq →
      ∀ w : Fin (numEdges n + s),
        seq.evalWire (graphToInput n (cliqueGraph K)) w ≤
          evalApprox (approxWire hl hp seq w).family (cliqueGraph K)
  | 0, .empty, K, _, _, w => by
      change graphToInput n (cliqueGraph K) w ≤
        evalApprox (approxEdge n l p hl hp w).family (cliqueGraph K)
      rw [evalApprox_approxEdge hl hp w (cliqueGraph K) (cliqueGraph_symm K)]
  | s + 1, .snoc prev g, K, hK, hnot, w => by
      have hnot_prev : K ∉ fnSet k hl hp prev := fun h =>
        hnot (Finset.mem_union_left _ h)
      have hnot_single : K ∉ fnSingle (k := k) hp g (approxWire hl hp prev) := fun h =>
        hnot (Finset.mem_union_right _ h)
      have hih := fnSet_sound k hl hp prev hK hnot_prev
      refine Fin.lastCases ?_ ?_ w
      · change (MonotoneGateSeq.snoc prev g).evalWire (graphToInput n (cliqueGraph K))
            (Fin.last (numEdges n + s)) ≤
          evalApprox (approxWire hl hp (MonotoneGateSeq.snoc prev g) (Fin.last (numEdges n + s))).family
            (cliqueGraph K)
        rw [MonotoneGateSeq.evalWire_snoc_last, approxWire_snoc_last]
        have hmono : g.eval (prev.evalWire (graphToInput n (cliqueGraph K))) ≤
            g.eval (fun i => evalApprox (approxWire hl hp prev i).family (cliqueGraph K)) :=
          g.eval_mono hih
        cases hg : g.eval (prev.evalWire (graphToInput n (cliqueGraph K)))
        · exact Bool.false_le _
        · have happrox_g :
              g.eval (fun i => evalApprox (approxWire hl hp prev i).family (cliqueGraph K)) = true := by
            rw [hg] at hmono
            cases hval : g.eval (fun i => evalApprox (approxWire hl hp prev i).family (cliqueGraph K))
            · rw [hval] at hmono; exact absurd hmono (by decide)
            · rfl
          cases hout : evalApprox (approxGate hp g (approxWire hl hp prev)).family (cliqueGraph K)
          · exfalso
            exact hnot_single (Finset.mem_filter.mpr ⟨hK, happrox_g, hout⟩)
          · exact le_refl true
      · intro i
        change (MonotoneGateSeq.snoc prev g).evalWire (graphToInput n (cliqueGraph K)) i.castSucc ≤
          evalApprox (approxWire hl hp (MonotoneGateSeq.snoc prev g) i.castSucc).family
            (cliqueGraph K)
        rw [MonotoneGateSeq.evalWire_snoc_castSucc, approxWire_snoc_castSucc]
        exact hih i

/-- The set of `(k - 1)`-colorings on which a single gate step introduces a false positive. -/
noncomputable def fpSingle {n k l p w : ℕ} (hp : 2 ≤ p)
    (g : MonotoneGate w) (wires : Fin w → Approximator n l p) :
    Finset (Fin n → Fin (k - 1)) :=
  Finset.univ.filter fun χ =>
    evalApprox (approxGate hp g wires).family (coloringGraph χ) = true ∧
    g.eval (fun i => evalApprox (wires i).family (coloringGraph χ)) = false

lemma fpSingle_card_le {n k l p w : ℕ} (hp : 2 ≤ p) (hk : 2 ≤ k)
    (g : MonotoneGate w) (wires : Fin w → Approximator n l p) :
    (k - 1) ^ p * (fpSingle (k := k) hp g wires).card ≤
      (sunflowerBound l p) ^ 2 * (Nat.choose l 2) ^ p * (k - 1) ^ n := by
  cases g with
  | const b =>
      have hemp : fpSingle (k := k) hp (.const b) wires = ∅ := by
        ext χ
        simp [fpSingle, MonotoneGate.eval, approxGate, evalApprox_approxConst]
      simp [hemp]
  | and i j =>
      exact approxAnd_false_positives_le hp hk (wires i) (wires j)
  | or i j =>
      exact approxOr_false_positives_le hp hk (wires i) (wires j)

/-- Cumulative set of `(k - 1)`-colorings on which any gate of `seq` introduces a false positive. -/
noncomputable def fpSet {n l p : ℕ} (k : ℕ) (hl : 2 ≤ l) (hp : 2 ≤ p) :
    ∀ {s : ℕ}, MonotoneGateSeq (numEdges n) s → Finset (Fin n → Fin (k - 1))
  | _, .empty => ∅
  | _, .snoc prev g => fpSet k hl hp prev ∪ fpSingle (k := k) hp g (approxWire hl hp prev)

lemma fpSet_card_le {n l p : ℕ} (k : ℕ) (hl : 2 ≤ l) (hp : 2 ≤ p) (hk : 2 ≤ k) :
    ∀ {s : ℕ} (seq : MonotoneGateSeq (numEdges n) s),
      (k - 1) ^ p * (fpSet k hl hp seq).card ≤
        s * ((sunflowerBound l p) ^ 2 * (Nat.choose l 2) ^ p * (k - 1) ^ n)
  | 0, .empty => by simp [fpSet]
  | s + 1, .snoc prev g => by
      have hprev := fpSet_card_le k hl hp hk prev
      have hsingle := fpSingle_card_le (k := k) hp hk g (approxWire hl hp prev)
      calc (k - 1) ^ p * (fpSet k hl hp (.snoc prev g)).card
          ≤ (k - 1) ^ p * ((fpSet k hl hp prev).card +
              (fpSingle (k := k) hp g (approxWire hl hp prev)).card) :=
            Nat.mul_le_mul_left _ (Finset.card_union_le _ _)
        _ = (k - 1) ^ p * (fpSet k hl hp prev).card +
              (k - 1) ^ p * (fpSingle (k := k) hp g (approxWire hl hp prev)).card :=
            Nat.mul_add _ _ _
        _ ≤ s * ((sunflowerBound l p) ^ 2 * (Nat.choose l 2) ^ p * (k - 1) ^ n) +
              (sunflowerBound l p) ^ 2 * (Nat.choose l 2) ^ p * (k - 1) ^ n :=
            Nat.add_le_add hprev hsingle
        _ = (s + 1) * ((sunflowerBound l p) ^ 2 * (Nat.choose l 2) ^ p * (k - 1) ^ n) := by
            ring

lemma fpSet_sound {n l p : ℕ} (k : ℕ) (hl : 2 ≤ l) (hp : 2 ≤ p) :
    ∀ {s : ℕ} (seq : MonotoneGateSeq (numEdges n) s) {χ : Fin n → Fin (k - 1)},
      χ ∉ fpSet k hl hp seq →
      ∀ w : Fin (numEdges n + s),
        evalApprox (approxWire hl hp seq w).family (coloringGraph χ) ≤
          seq.evalWire (graphToInput n (coloringGraph χ)) w
  | 0, .empty, χ, _, w => by
      change evalApprox (approxEdge n l p hl hp w).family (coloringGraph χ) ≤
        graphToInput n (coloringGraph χ) w
      rw [evalApprox_approxEdge hl hp w (coloringGraph χ) (coloringGraph_symm χ)]
  | s + 1, .snoc prev g, χ, hnot, w => by
      have hnot_prev : χ ∉ fpSet k hl hp prev := fun h =>
        hnot (Finset.mem_union_left _ h)
      have hnot_single : χ ∉ fpSingle (k := k) hp g (approxWire hl hp prev) := fun h =>
        hnot (Finset.mem_union_right _ h)
      have hih := fpSet_sound k hl hp prev hnot_prev
      refine Fin.lastCases ?_ ?_ w
      · change evalApprox (approxWire hl hp (MonotoneGateSeq.snoc prev g)
              (Fin.last (numEdges n + s))).family (coloringGraph χ) ≤
          (MonotoneGateSeq.snoc prev g).evalWire (graphToInput n (coloringGraph χ))
            (Fin.last (numEdges n + s))
        rw [MonotoneGateSeq.evalWire_snoc_last, approxWire_snoc_last]
        cases hout : evalApprox (approxGate hp g (approxWire hl hp prev)).family (coloringGraph χ)
        · exact Bool.false_le _
        · have hg_true :
              g.eval (fun i => evalApprox (approxWire hl hp prev i).family (coloringGraph χ)) = true := by
            cases hval : g.eval (fun i => evalApprox (approxWire hl hp prev i).family (coloringGraph χ))
            · exfalso
              exact hnot_single (Finset.mem_filter.mpr ⟨Finset.mem_univ χ, hout, hval⟩)
            · rfl
          have hmono := g.eval_mono hih
          rw [hg_true] at hmono
          exact hmono
      · intro i
        change evalApprox (approxWire hl hp (MonotoneGateSeq.snoc prev g) i.castSucc).family
            (coloringGraph χ) ≤
          (MonotoneGateSeq.snoc prev g).evalWire (graphToInput n (coloringGraph χ)) i.castSucc
        rw [MonotoneGateSeq.evalWire_snoc_castSucc, approxWire_snoc_castSucc]
        exact hih i

/-- **Razborov's (1985) / Alon–Boppana (1987) General Monotone Circuit Lower Bound for CLIQUE.**
For any parameters `n, k, l, p` with `2 ≤ l`, `l + 1 ≤ k ≤ n`, `2 ≤ p`, and
`2 * Nat.choose l 2 ≤ k - 1`, every monotone circuit `C` computing `k`-CLIQUE on `n` vertices
satisfies one of the two quantitative lower bounds (from false negatives on `k`-cliques or
false positives on `(k - 1)`-colorings):
- `n ^ (l + 1) ≤ C.size * (sunflowerBound l p) ^ 2 * k ^ (l + 1)`, or
- `(k - 1) ^ p ≤ 2 * C.size * (sunflowerBound l p) ^ 2 * (Nat.choose l 2) ^ p`. -/
theorem razborov_monotone_clique_lower_bound
    (n k l p : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) (hl : 2 ≤ l) (hlk : l + 1 ≤ k) (hp : 2 ≤ p)
    (hkl : 2 * Nat.choose l 2 ≤ k - 1)
    (C : MonotoneCircuit (numEdges n))
    (hC : ComputesClique n k C) :
    n ^ (l + 1) ≤ C.size * (sunflowerBound l p) ^ 2 * k ^ (l + 1) ∨
    (k - 1) ^ p ≤ 2 * C.size * (sunflowerBound l p) ^ 2 * (Nat.choose l 2) ^ p := by
  let Fout := approxWire hl hp C.gates C.output
  by_cases hne : Fout.family.Nonempty
  · right
    obtain ⟨A, hAF⟩ := hne
    have hgood_sub :
        (Finset.univ.filter fun χ : Fin n → Fin (k - 1) => (A : Set (Fin n)).InjOn χ) ⊆
        fpSet k hl hp C.gates := by
      intro χ hχ
      by_contra hnot
      have hinj : (A : Set (Fin n)).InjOn χ := (Finset.mem_filter.mp hχ).2
      have hcl : isClique (coloringGraph χ) A := (isClique_coloringGraph_iff χ A).mpr hinj
      have happrox_true : evalApprox Fout.family (coloringGraph χ) = true :=
        (evalApprox_eq_true_iff _ _).mpr ⟨A, hAF, hcl⟩
      have hle := fpSet_sound k hl hp C.gates hnot C.output
      have hC_false : C.eval (graphToInput n (coloringGraph χ)) = false := by
        rw [hC, cliqueFunc_coloringGraph hk χ]
      change evalApprox Fout.family (coloringGraph χ) ≤
        C.eval (graphToInput n (coloringGraph χ)) at hle
      rw [happrox_true, hC_false] at hle
      exact absurd hle (by decide)
    have hcard_ge : (k - 1) ^ n ≤ 2 * (fpSet k hl hp C.gates).card := by
      calc (k - 1) ^ n
          ≤ 2 * (Finset.univ.filter fun χ : Fin n → Fin (k - 1) =>
              (A : Set (Fin n)).InjOn χ).card :=
            injOn_coloring_card_ge hk (Fout.mem_card_le A hAF) hkl
        _ ≤ 2 * (fpSet k hl hp C.gates).card :=
            Nat.mul_le_mul_left 2 (Finset.card_le_card hgood_sub)
    have hfp := fpSet_card_le k hl hp hk C.gates
    have hmul : (k - 1) ^ p * (k - 1) ^ n ≤
        (2 * C.size * (sunflowerBound l p) ^ 2 * (Nat.choose l 2) ^ p) * (k - 1) ^ n := by
      calc (k - 1) ^ p * (k - 1) ^ n
          ≤ (k - 1) ^ p * (2 * (fpSet k hl hp C.gates).card) :=
            Nat.mul_le_mul_left _ hcard_ge
        _ = 2 * ((k - 1) ^ p * (fpSet k hl hp C.gates).card) := by ring
        _ ≤ 2 * (C.size * ((sunflowerBound l p) ^ 2 * (Nat.choose l 2) ^ p * (k - 1) ^ n)) :=
            Nat.mul_le_mul_left 2 hfp
        _ = (2 * C.size * (sunflowerBound l p) ^ 2 * (Nat.choose l 2) ^ p) * (k - 1) ^ n := by
            ring
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by omega))
  · left
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hall_sub : Finset.univ.powersetCard k ⊆ fnSet k hl hp C.gates := by
      intro K hK
      by_contra hnot
      have hKcard : K.card = k := (Finset.mem_powersetCard.mp hK).2
      have hC_true : C.eval (graphToInput n (cliqueGraph K)) = true := by
        rw [hC, cliqueFunc_cliqueGraph hKcard]
      have hle := fnSet_sound k hl hp C.gates hK hnot C.output
      change C.eval (graphToInput n (cliqueGraph K)) ≤
        evalApprox Fout.family (cliqueGraph K) at hle
      rw [hC_true, hne, evalApprox_empty] at hle
      exact absurd hle (by decide)
    have hchoose_le : Nat.choose n k ≤ (fnSet k hl hp C.gates).card := by
      calc Nat.choose n k
          = (Finset.univ.powersetCard k : Finset (Finset (Fin n))).card := by
            rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        _ ≤ (fnSet k hl hp C.gates).card := Finset.card_le_card hall_sub
    have hfn := fnSet_card_le k hl hp hlk C.gates
    have hcomb : Nat.choose n k ≤
        C.size * ((sunflowerBound l p) ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1))) :=
      hchoose_le.trans hfn
    have hmul : n ^ (l + 1) * Nat.choose n k ≤
        (C.size * (sunflowerBound l p) ^ 2 * k ^ (l + 1)) * Nat.choose n k := by
      calc n ^ (l + 1) * Nat.choose n k
          ≤ n ^ (l + 1) *
              (C.size * ((sunflowerBound l p) ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1)))) :=
            Nat.mul_le_mul_left _ hcomb
        _ = C.size * (sunflowerBound l p) ^ 2 *
              (n ^ (l + 1) * Nat.choose (n - (l + 1)) (k - (l + 1))) := by ring
        _ ≤ C.size * (sunflowerBound l p) ^ 2 * (k ^ (l + 1) * Nat.choose n k) :=
            Nat.mul_le_mul_left _ (choose_sub_mul_pow_le (l + 1) n k hlk hkn)
        _ = (C.size * (sunflowerBound l p) ^ 2 * k ^ (l + 1)) * Nat.choose n k := by ring
    exact Nat.le_of_mul_le_mul_right hmul (Nat.choose_pos hkn)

/-! ### Arithmetic Helper Lemmas for Explicit Exponential and Super-Polynomial Bounds -/

private lemma factorial_le_pow_self : ∀ l : ℕ, l.factorial ≤ l ^ l
  | 0 => by simp
  | l + 1 => by
      rw [Nat.factorial_succ, pow_succ']
      apply Nat.mul_le_mul_left
      calc l.factorial ≤ l ^ l := factorial_le_pow_self l
        _ ≤ (l + 1) ^ l := Nat.pow_le_pow_left (Nat.le_succ l) l

private lemma two_mul_choose_two (l : ℕ) : 2 * Nat.choose l 2 = l * (l - 1) := by
  induction l with
  | zero => simp
  | succ m ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      simp only [Nat.add_sub_cancel]
      cases m with
      | zero => simp
      | succ r =>
          simp only [Nat.add_sub_cancel] at ih
          linarith

private lemma pow_six_le_two_pow : ∀ {l : ℕ}, 30 ≤ l → l ^ 6 ≤ 2 ^ l := by
  intro l hl
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
      have hstep : (m + 1) ^ 6 ≤ 2 * m ^ 6 := by
        have h1 : (m + 1) ^ 6 =
            m ^ 6 + 6 * m ^ 5 + 15 * m ^ 4 + 20 * m ^ 3 + 15 * m ^ 2 + 6 * m + 1 := by ring
        have hm5 : 30 * m ^ 5 ≤ m ^ 6 := by
          calc 30 * m ^ 5 ≤ m * m ^ 5 := Nat.mul_le_mul_right _ hm
            _ = m ^ 6 := by ring
        have hm4 : 15 * m ^ 4 ≤ m ^ 5 := by
          calc 15 * m ^ 4 ≤ m * m ^ 4 := Nat.mul_le_mul_right _ (by omega)
            _ = m ^ 5 := by ring
        have hm3 : 20 * m ^ 3 ≤ m ^ 4 := by
          calc 20 * m ^ 3 ≤ m * m ^ 3 := Nat.mul_le_mul_right _ (by omega)
            _ = m ^ 4 := by ring
        have hm2 : 15 * m ^ 2 ≤ m ^ 3 := by
          calc 15 * m ^ 2 ≤ m * m ^ 2 := Nat.mul_le_mul_right _ (by omega)
            _ = m ^ 3 := by ring
        have hm1 : 6 * m + 1 ≤ m ^ 2 := by nlinarith
        have h45 : m ^ 4 ≤ m ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
        have h35 : m ^ 3 ≤ m ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
        have h25 : m ^ 2 ≤ m ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
        linarith
      calc (m + 1) ^ 6 ≤ 2 * m ^ 6 := hstep
        _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (m + 1) := by rw [pow_succ']

private lemma choose_le_two_pow (l r : ℕ) : Nat.choose l r ≤ 2 ^ l := by
  have hsub : (Finset.univ.powersetCard r : Finset (Finset (Fin l))) ⊆ Finset.univ.powerset := by
    intro s hs
    exact Finset.mem_powerset.mpr (Finset.subset_univ s)
  calc Nat.choose l r
      = (Finset.univ.powersetCard r : Finset (Finset (Fin l))).card := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    _ ≤ (Finset.univ.powerset : Finset (Finset (Fin l))).card := Finset.card_le_card hsub
    _ = 2 ^ l := by rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin]

private lemma pow_le_two_pow_mul_descFactorial (l : ℕ) :
    ∀ d : ℕ, 2 * d ≤ l → l ^ (d + 1) ≤ 2 ^ (d + 1) * l.descFactorial (d + 1)
  | 0, _ => by simp; omega
  | d + 1, hle => by
      have ih := pow_le_two_pow_mul_descFactorial l d (by omega)
      have hfac : l ≤ 2 * (l - (d + 1)) := by omega
      rw [Nat.descFactorial_succ]
      calc l ^ (d + 2)
          = l * l ^ (d + 1) := by rw [pow_succ']
        _ ≤ (2 * (l - (d + 1))) * (2 ^ (d + 1) * l.descFactorial (d + 1)) :=
            Nat.mul_le_mul hfac ih
        _ = 2 ^ (d + 2) * ((l - (d + 1)) * l.descFactorial (d + 1)) := by
            rw [pow_succ']; ring

private lemma exists_pow_lt_two_pow (d : ℕ) : ∃ L₀ : ℕ, ∀ l ≥ L₀, l ^ d < 2 ^ l := by
  refine ⟨max (2 * d) (2 ^ (d + 1) * (d + 1).factorial + 1), ?_⟩
  intro l hl
  have h1 : 2 * d ≤ l := le_trans (le_max_left _ _) hl
  have h2 : 2 ^ (d + 1) * (d + 1).factorial < l := by
    have := le_trans (le_max_right _ _) hl
    omega
  have hpos : 0 < 2 ^ (d + 1) * (d + 1).factorial :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.factorial_pos _)
  have hdesc : l.descFactorial (d + 1) = (d + 1).factorial * Nat.choose l (d + 1) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
  have hbound : l ^ (d + 1) ≤ (2 ^ (d + 1) * (d + 1).factorial) * 2 ^ l := by
    calc l ^ (d + 1)
        ≤ 2 ^ (d + 1) * l.descFactorial (d + 1) := pow_le_two_pow_mul_descFactorial l d h1
      _ = (2 ^ (d + 1) * (d + 1).factorial) * Nat.choose l (d + 1) := by rw [hdesc]; ring
      _ ≤ (2 ^ (d + 1) * (d + 1).factorial) * 2 ^ l :=
          Nat.mul_le_mul_left _ (choose_le_two_pow l (d + 1))
  have hl_pos : 0 < l ^ d := Nat.pow_pos (by omega)
  have hstrict : (2 ^ (d + 1) * (d + 1).factorial) * l ^ d <
      (2 ^ (d + 1) * (d + 1).factorial) * 2 ^ l := by
    calc (2 ^ (d + 1) * (d + 1).factorial) * l ^ d
        < l * l ^ d := Nat.mul_lt_mul_of_pos_right h2 hl_pos
      _ = l ^ (d + 1) := by rw [pow_succ']
      _ ≤ (2 ^ (d + 1) * (d + 1).factorial) * 2 ^ l := hbound
  exact Nat.lt_of_mul_lt_mul_left hstrict

/-- **Explicit Exponential Monotone Circuit Lower Bound for CLIQUE (Razborov / Alon–Boppana).**
For every `l ≥ 30` and every `n ≥ 6 * l ^ 8`, taking `k = 2 * l ^ 2 + 1`, every monotone
circuit computing `k`-CLIQUE on `n` vertices has size at least `2 ^ l` (i.e., `2 ^ Ω(n^(1/8))`). -/
theorem razborov_exponential_clique_lower_bound
    (l n : ℕ) (hl : 30 ≤ l) (hn : 6 * l ^ 8 ≤ n)
    (C : MonotoneCircuit (numEdges n))
    (hC : ComputesClique n (2 * l ^ 2 + 1) C) :
    2 ^ l ≤ C.size := by
  set k : ℕ := 2 * l ^ 2 + 1
  set p : ℕ := l ^ 2
  set M : ℕ := sunflowerBound l p
  have hk : 2 ≤ k := by
    have : 900 ≤ l ^ 2 := by nlinarith
    omega
  have hkn : k ≤ n := by
    have h1 : l ^ 2 ≤ l ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 1 ≤ l ^ 8 := Nat.one_le_pow 8 l (by omega)
    omega
  have hl2 : 2 ≤ l := by omega
  have hlk : l + 1 ≤ k := by
    have : l ≤ l ^ 2 := Nat.le_self_pow (by omega) l
    omega
  have hp : 2 ≤ p := by
    have : 900 ≤ l ^ 2 := by nlinarith
    omega
  have h4choose : 4 * Nat.choose l 2 ≤ k - 1 := by
    have h2c := two_mul_choose_two l
    have hll : l * (l - 1) ≤ l ^ 2 := by
      calc l * (l - 1) ≤ l * l := Nat.mul_le_mul_left l (Nat.sub_le l 1)
        _ = l ^ 2 := (sq l).symm
    have : k - 1 = 2 * l ^ 2 := by omega
    omega
  have hkl : 2 * Nat.choose l 2 ≤ k - 1 := by omega
  have hM_pos : 0 < M := sunflowerBound_pos l p hp
  have hM_le : M ≤ l ^ (3 * l) := by
    unfold M sunflowerBound
    calc l.factorial * (p - 1) ^ l
        ≤ l ^ l * p ^ l :=
          Nat.mul_le_mul (factorial_le_pow_self l) (Nat.pow_le_pow_left (Nat.sub_le p 1) l)
      _ = l ^ l * l ^ (2 * l) := by rw [← pow_mul]
      _ = l ^ (l + 2 * l) := (pow_add l l (2 * l)).symm
      _ = l ^ (3 * l) := by ring_nf
  have hM2_le : M ^ 2 ≤ l ^ (6 * l) := by
    calc M ^ 2 ≤ (l ^ (3 * l)) ^ 2 := Nat.pow_le_pow_left hM_le 2
      _ = l ^ (6 * l) := by rw [← pow_mul]; ring_nf
  rcases razborov_monotone_clique_lower_bound n k l p hk hkn hl2 hlk hp hkl C hC with h1 | h2
  · have h2kl6 : 2 * k * l ^ 6 ≤ n := by
      have hpow : l ^ 6 ≤ l ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
      calc 2 * k * l ^ 6 = 4 * l ^ 8 + 2 * l ^ 6 := by simp [k]; ring
        _ ≤ 4 * l ^ 8 + 2 * l ^ 8 := by linarith
        _ = 6 * l ^ 8 := by ring
        _ ≤ n := hn
    have hM2_le' : M ^ 2 ≤ l ^ (6 * (l + 1)) := by
      calc M ^ 2 ≤ l ^ (6 * l) := hM2_le
        _ ≤ l ^ (6 * (l + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
    have hmul : 2 ^ l * (M ^ 2 * k ^ (l + 1)) ≤ C.size * (M ^ 2 * k ^ (l + 1)) := by
      calc 2 ^ l * (M ^ 2 * k ^ (l + 1))
          ≤ 2 ^ (l + 1) * (l ^ (6 * (l + 1)) * k ^ (l + 1)) := by
            apply Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (Nat.le_succ l))
            exact Nat.mul_le_mul_right _ hM2_le'
        _ = (2 * k * l ^ 6) ^ (l + 1) := by
            rw [mul_pow, mul_pow, ← pow_mul]
            ring
        _ ≤ n ^ (l + 1) := Nat.pow_le_pow_left h2kl6 (l + 1)
        _ ≤ C.size * M ^ 2 * k ^ (l + 1) := h1
        _ = C.size * (M ^ 2 * k ^ (l + 1)) := by ring
    exact Nat.le_of_mul_le_mul_right hmul
      (Nat.mul_pos (Nat.pow_pos hM_pos) (Nat.pow_pos (by omega)))
  · have hch_pos : 0 < Nat.choose l 2 := by
      have h2c := two_mul_choose_two l
      have hprod : 2 * 1 ≤ l * (l - 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    have h4p_le : 4 ^ p ≤ 2 * C.size * M ^ 2 := by
      have hmul : 4 ^ p * (Nat.choose l 2) ^ p ≤ (2 * C.size * M ^ 2) * (Nat.choose l 2) ^ p := by
        calc 4 ^ p * (Nat.choose l 2) ^ p
            = (4 * Nat.choose l 2) ^ p := (mul_pow _ _ _).symm
          _ ≤ (k - 1) ^ p := Nat.pow_le_pow_left h4choose p
          _ ≤ 2 * C.size * M ^ 2 * (Nat.choose l 2) ^ p := h2
      exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos hch_pos)
    have hM2_two : M ^ 2 ≤ 2 ^ (l ^ 2) := by
      calc M ^ 2 ≤ l ^ (6 * l) := hM2_le
        _ = (l ^ 6) ^ l := by rw [← pow_mul]
        _ ≤ (2 ^ l) ^ l := Nat.pow_le_pow_left (pow_six_le_two_pow hl) l
        _ = 2 ^ (l ^ 2) := by rw [← pow_mul, sq]
    have h4p_eq : 4 ^ p = 2 ^ (2 * l ^ 2) := by
      have : (4 : ℕ) = 2 ^ 2 := by norm_num
      rw [this, ← pow_mul]
    have hexp : l ^ 2 + l + 1 ≤ 2 * l ^ 2 := by nlinarith
    have hmul : 2 ^ l * (2 * M ^ 2) ≤ C.size * (2 * M ^ 2) := by
      calc 2 ^ l * (2 * M ^ 2)
          = 2 ^ (l + 1) * M ^ 2 := by rw [pow_succ]; ring
        _ ≤ 2 ^ (l + 1) * 2 ^ (l ^ 2) := Nat.mul_le_mul_left _ hM2_two
        _ = 2 ^ (l ^ 2 + l + 1) := by rw [← pow_add]; ring_nf
        _ ≤ 2 ^ (2 * l ^ 2) := Nat.pow_le_pow_right (by omega) hexp
        _ = 4 ^ p := h4p_eq.symm
        _ ≤ 2 * C.size * M ^ 2 := h4p_le
        _ = C.size * (2 * M ^ 2) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos (by omega) (Nat.pow_pos hM_pos))

/-- **Asymptotic Super-Polynomial Monotone Circuit Lower Bound for CLIQUE.**
For every degree `c : ℕ`, there exist `n` and `k` (`2 ≤ k ≤ n`) such that every monotone
circuit computing `k`-CLIQUE on `n` vertices has size strictly greater than `n ^ c`. -/
theorem razborov_superpolynomial_clique_lower_bound (c : ℕ) :
    ∃ n k : ℕ, 2 ≤ k ∧ k ≤ n ∧
      ∀ C : MonotoneCircuit (numEdges n), ComputesClique n k C → n ^ c < C.size := by
  obtain ⟨L₀, hL₀⟩ := exists_pow_lt_two_pow (9 * c)
  let l : ℕ := max 30 L₀
  let n : ℕ := 6 * l ^ 8
  let k : ℕ := 2 * l ^ 2 + 1
  have hl30 : 30 ≤ l := le_max_left _ _
  have hlL₀ : L₀ ≤ l := le_max_right _ _
  refine ⟨n, k, ?_, ?_, ?_⟩
  · have : 900 ≤ l ^ 2 := by nlinarith
    omega
  · have h1 : l ^ 2 ≤ l ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 1 ≤ l ^ 8 := Nat.one_le_pow 8 l (by omega)
    omega
  · intro C hC
    have hge : 2 ^ l ≤ C.size := razborov_exponential_clique_lower_bound l n hl30 le_rfl C hC
    have hn_le : n ≤ l ^ 9 := by
      calc n = 6 * l ^ 8 := rfl
        _ ≤ l * l ^ 8 := Nat.mul_le_mul_right _ (by omega)
        _ = l ^ 9 := by ring
    have hnc_lt : n ^ c < 2 ^ l := by
      calc n ^ c ≤ (l ^ 9) ^ c := Nat.pow_le_pow_left hn_le c
        _ = l ^ (9 * c) := by rw [← pow_mul]
        _ < 2 ^ l := hL₀ l hlL₀
    exact lt_of_lt_of_le hnc_lt hge

/-- **Strong Asymptotic Lower Bound (For All Sufficiently Large `n`).**
For every degree `c : ℕ`, there exists `N₀` such that for **every** `n ≥ N₀`, there exists
`k` (`2 ≤ k ≤ n`) for which every monotone circuit computing `k`-CLIQUE on `n` vertices has
size strictly greater than `n ^ c`. -/
theorem razborov_superpolynomial_clique_for_all_large_n (c : ℕ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ k : ℕ, 2 ≤ k ∧ k ≤ n ∧
      ∀ C : MonotoneCircuit (numEdges n), ComputesClique n k C → n ^ c < C.size := by
  obtain ⟨L₀, hL₀⟩ := exists_pow_lt_two_pow (10 * c)
  let L : ℕ := max 40 L₀
  refine ⟨6 * L ^ 8, ?_⟩
  intro n hn
  -- Choose the largest `l` such that `6 * l ^ 8 ≤ n`.
  let valid : Finset ℕ := (Finset.range (n + 1)).filter (fun l => 6 * l ^ 8 ≤ n)
  have hL_le_n : L ≤ n := by
    have : L ≤ L ^ 8 := Nat.le_self_pow (by omega) L
    omega
  have hL_mem : L ∈ valid :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hn⟩
  obtain ⟨l, hl_mem, hl_max⟩ := Finset.exists_max_image valid id ⟨L, hL_mem⟩
  have hl_valid : 6 * l ^ 8 ≤ n := (Finset.mem_filter.mp hl_mem).2
  have hl_ge_L : L ≤ l := hl_max L hL_mem
  have hl40 : 40 ≤ l := le_trans (le_max_left _ _) hl_ge_L
  have hl30 : 30 ≤ l := by omega
  have hlL₀ : L₀ ≤ l := le_trans (le_max_right _ _) hl_ge_L
  have hn_lt_next : n < 6 * (l + 1) ^ 8 := by
    by_contra hge
    push Not at hge
    have hl1_le_n : l + 1 ≤ n := by
      have : l + 1 ≤ (l + 1) ^ 8 := Nat.le_self_pow (by omega) (l + 1)
      omega
    have hmem : l + 1 ∈ valid :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hge⟩
    have := hl_max (l + 1) hmem
    dsimp at this
    omega
  refine ⟨2 * l ^ 2 + 1, ?_, ?_, ?_⟩
  · have : 900 ≤ l ^ 2 := by nlinarith
    omega
  · have h1 : l ^ 2 ≤ l ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 1 ≤ l ^ 8 := Nat.one_le_pow 8 l (by omega)
    omega
  · intro C hC
    have hge : 2 ^ l ≤ C.size := razborov_exponential_clique_lower_bound l n hl30 hl_valid C hC
    have hn_le : n ≤ l ^ 10 := by
      have h2l : l + 1 ≤ 2 * l := by omega
      have h1536 : 1536 ≤ l ^ 2 := by nlinarith
      calc n ≤ 6 * (l + 1) ^ 8 := Nat.le_of_lt hn_lt_next
        _ ≤ 6 * (2 * l) ^ 8 := Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left h2l 8)
        _ = 1536 * l ^ 8 := by ring
        _ ≤ l ^ 2 * l ^ 8 := Nat.mul_le_mul_right _ h1536
        _ = l ^ 10 := by ring
    have hnc_lt : n ^ c < 2 ^ l := by
      calc n ^ c ≤ (l ^ 10) ^ c := Nat.pow_le_pow_left hn_le c
        _ = l ^ (10 * c) := by rw [← pow_mul]
        _ < 2 ^ l := hL₀ l hlL₀
    exact lt_of_lt_of_le hnc_lt hge

end ComplexityTheory.MonotoneCircuitClique
