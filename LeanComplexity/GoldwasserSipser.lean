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

public import LeanComplexity.LeftoverHashLemma
public import LeanComplexity.ValiantVazirani
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Embedding.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Goldwasser–Sipser (1986) Set Lower-Bound, Graph Non-Isomorphism, & Babai's `MA ⊆ AM` Collapse

This file formalizes the Goldwasser–Sipser (1986) set lower-bound protocol via pairwise-independent
hashing, the crown-jewel private-to-public coin simulation for Graph Non-Isomorphism (`GNI` in
genuine `r`-blind private-coin `IP[2]` and in public-coin `AM` via Orbit-Stabilizer), and Babai's
(1985) `MA ⊆ AM` quantifier-swap collapse, reusing the concrete affine `𝔽₂` hash family from
`ValiantVazirani` and bridging to the `IsAlmostUniversal` interface in `LeftoverHashLemma`.

## Main Definitions and Theorems

1. **Pairwise-Independent Hash Families & Exact Set-Lower-Bound Inclusion-Exclusion**:
   - `PairwiseIndepFamily`: finite uniform, pairwise-independent hash family, with pullback along
     embeddings (`PairwiseIndepFamily.compEmb`) and bridge to `IsAlmostUniversal`
     (`PairwiseIndepFamily.isAlmostUniversal`).
   - `affineHashFamily` and `affineHash_isPairwiseIndep`: concrete pairwise-independent family
     `h_{A,b}(x) = A *ᵥ x + b` from `𝔽₂ⁿ` to `𝔽₂ᵐ`.
   - `hitProb_le_union_bound`: exact union-bound soundness `Pr_h[∃ x ∈ S, h x = y] ≤ |S| / |Y|`,
     plus empty-set sanity lemma `hitProb_empty`.
   - `hitCount_ge_bonferroni` and `hitProb_ge_bonferroni`: exact 2nd-order Bonferroni
     inclusion-exclusion completeness
     `Pr_h[∃ x ∈ S, h x = y] ≥ |S| / |Y| - |S| * (|S| - 1) / (2 * |Y|²)`.
   - `goldwasser_sipser_constant_gap`: for `2 * K ≤ |Y|`, `|S| ≥ K` implies
     `Pr_h[∃ x ∈ S, h x = y] ≥ (3 / 4) * (K / |Y|)` while `2 * |S| ≤ K` implies
     `Pr_h[∃ x ∈ S, h x = y] ≤ (1 / 2) * (K / |Y|)`.
   - `goldwasser_sipser_amplified_gap`: combining `4`-fold direct product `S⁴` with `6`-fold
     parallel OR amplification amplifies any factor-2 size gap (`|S| ≥ K` vs. `2 * |S| ≤ K`)
     to completeness `≥ 2 / 3` versus soundness `≤ 1 / 3`.

2. **Goldwasser–Sipser Set Lower-Bound Protocol for NP-Certifiable Sets & Graph Non-Isomorphism**:
   - `PublicCoinAM` and `NPCertifiableSet`: abstract finite-domain 2-message Arthur–Merlin
     protocols and NP-certifiable finite set families `S_x = {r ∈ R | ∃ m ∈ M, certify x r m}`.
   - `goldwasser_sipser_set_lower_bound_protocol` and `goldwasser_sipser_single_hash_protocol`:
     certifying `|S| ≥ K` vs. `2 * |S| ≤ K` for `S ⊆ 𝔽₂ⁿ` has an explicit 2-message public-coin
     `AM` protocol (`setLowerBoundAM`) using concrete `AffineHash` with completeness `≥ 2 / 3`
     and soundness `≤ 1 / 3`.
   - `set_lower_bound_np_certifiable_in_am`: certifying `|S_x| ≥ K` vs. `2 * |S_x| ≤ K` for any
     `NPCertifiableSet` (even when `K ≪ |R|`) reduces to `setLowerBoundNPAM` with completeness
     `≥ 2 / 3` and soundness `≤ 1 / 3`.
   - `PrivateCoinIP2`: genuine 1-round (2-message) **private-coin** interactive proof where the
     verifier sends `query x r : Q` (hiding `r` from the prover) and the prover is an `r`-blind
     strategy `prover : Q → A`.
   - `gni_private_coin_ip2`: the textbook private-coin `IP[2]` protocol for Graph Non-Isomorphism
     (`GNI n`) over `SimpleGraph (Fin n)` has completeness `1` (`gni_private_coin_completeness`)
     and exact soundness `1 / 2` against every `r`-blind prover (`gni_private_coin_soundness`).
   - `gni_in_am` and `gni_mem_inAM`: via an explicit Orbit-Stabilizer bijection (`card_orbitAutSet`,
     giving `|gniSet| = 2 * n!` for non-isomorphic pairs vs. `n!` for isomorphic pairs) and
     `set_lower_bound_np_certifiable_in_am`, `GNI n` has an explicit 2-message public-coin `AM`
     protocol (`gniAM n`) with completeness `≥ 2 / 3` and soundness `≤ 1 / 3`.

3. **Babai's `MA ⊆ AM` Collapse**:
   - `MAProtocol`, `InMA`, and `InAM` (abstract finite-domain interactive protocols).
   - `majority_error_bound`: elementary exponential tail bound `badCount * 9^t ≤ 8^t * |α|^(2t+1)`
     for `(2t + 1)`-fold majority voting.
   - `ma_subset_am_promise` and `ma_subset_am`: amplifying Arthur's coins `2t + 1` times with
     `t = 6 * (Nat.log 2 (3 * |W| + 3) + 1) = O(log |W|)` drives per-witness error below
     `1 / (3 * |W|)`, allowing Arthur to publish coins first (`maToAM`) while preserving
     completeness `≥ 2 / 3` and soundness `≤ 1 / 3` via a union bound over all witnesses `w ∈ W`,
     plus empty-proof sanity lemma `maToAM_empty_proof_acceptProb`.

4. **Concrete Expressivity Witnesses**:
   - `affineHash_2x2_gap_witness`: exact numerical verification on `AffineHash 2 2` (`|Y| = 4`)
     with `|S_yes| = 2` (`hitProb = 7 / 16`) vs. `|S_no| = 1` (`hitProb = 1 / 4`).
   - `gni_witness_n3`: concrete `n = 3` graph pairs (`edgeGraph3` vs. `triGraph3` non-isomorphic,
     and distinct isomorphic pair `edgeGraph3 ≠ edgeGraph3'`) verified under both
     `gniPrivateIP2 3` (exact `1` vs. `1 / 2`) and `gniAM 3` (`≥ 2 / 3` vs. `≤ 1 / 3`, with
     exact `gniSet` sizes `12` vs. `6`).
   - `ma_witness_in_am`: concrete non-constant, coin- and witness-dependent `MAProtocol` witness
     for `oddLang` demonstrating non-vacuous `MA ⊆ AM` collapse.

## Epistemic Status and Scope

- **`[PROVED]`**:
  - Pairwise-independent hashing (`PairwiseIndepFamily`, `affineHashFamily`,
    `affineHash_isPairwiseIndep`, bridge `PairwiseIndepFamily.isAlmostUniversal` to
    `LeftoverHashLemma.IsAlmostUniversal`), exact union-bound soundness
    (`hitProb_le_union_bound`), exact 2nd-order Bonferroni inclusion-exclusion completeness
    (`hitCount_ge_bonferroni`, `hitProb_ge_bonferroni`), constant-factor gap separation
    (`goldwasser_sipser_constant_gap`), and `S⁴` + `6`-fold parallel OR amplification
    (`goldwasser_sipser_amplified_gap`).
  - Concrete affine-`𝔽₂` Goldwasser–Sipser set lower-bound public-coin `AM` protocol
    (`goldwasser_sipser_set_lower_bound_protocol`, `goldwasser_sipser_single_hash_protocol`) and
    its lifting to NP-certifiable finite set families (`set_lower_bound_np_certifiable_in_am`).
  - Genuine `r`-blind 1-round private-coin `IP[2]` (`PrivateCoinIP2`) and the Goldwasser–Sipser
    (1986) theorem for Graph Non-Isomorphism (`gni_private_coin_ip2`, `card_orbitAutSet`,
    `gni_in_am`, `gni_mem_inAM`).
  - Babai's (1985) `MA ⊆ AM` collapse (`majority_error_bound`, `majVote_completeness`,
    `majVote_soundness`, `ma_subset_am_promise`, `ma_subset_am`) with explicit `O(log |W|)`
    amplification (`maAmpParam`, `maToAM`).
  - Concrete witnesses (`affineHash_2x2_gap_witness`, `gni_witness_n3`, `ma_witness_in_am`) and
    edge-case sanity lemmas (`hitProb_empty`, `maToAM_empty_proof_acceptProb`).
- **`[SCOPE / MODEL BOUNDARY]`**:
  - `PublicCoinAM`, `MAProtocol`, and `PrivateCoinIP2` model **abstract finite-domain
    (non-uniform) interactive protocols** over arbitrary `Fintype` coin and proof spaces without
    uniform `FinTM2` polynomial-time bounds (contrast with concrete `FinTM2` `AM` in
    `LeanComplexity.AMPerfectCompleteness`). The substantive complexity-theoretic content lives
    in the explicit constructive protocol transformations (`setLowerBoundAM`, `setLowerBoundNPAM`,
    `gniAM`, `maToAM`) together with their quantitative coin/proof overhead bounds (`O(log |W|)`
    parallel repetitions in Babai's `maToAM`, concrete `AffineHash` dimensions in
    Goldwasser–Sipser).
  - General multi-round private-to-public coin simulation (`IP[k] ⊆ AM[k + 2]`) and uniform
    `FinTM2` polynomial-time verification of `setLowerBoundAM` / `gniAM` / `maToAM` are outside
    the scope of this file.

## References

- Shafi Goldwasser and Michael Sipser. *Private coins versus public coins in interactive proof
  systems*. In Proceedings of the 18th Annual ACM Symposium on Theory of Computing (STOC),
  pages 59–68, 1986.
- László Babai. *Trading group theory for randomness*. In Proceedings of the 17th Annual ACM
  Symposium on Theory of Computing (STOC), pages 421–429, 1985.
- Sanjeev Arora and Boaz Barak. *Computational Complexity: A Modern Approach*.
  Cambridge University Press, 2009 (Chapter 8: Interactive Proofs).
-/

@[expose] public section

namespace ComplexityTheory.GoldwasserSipser

/-- Helper: complementary filter cardinalities sum to the cardinality of the ambient finset. -/
private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have h1 : ∀ x ∈ s, (if p x then (1 : ℕ) else 0) + (if ¬ p x then 1 else 0) = 1 := by
    intro x _
    by_cases hx : p x <;> simp [hx]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]

/-! ## Section 1: Pairwise-Independent Hash Families & Exact Set-Lower-Bound Inclusion-Exclusion -/

section PairwiseIndependent

/-- A finite hash family `H` of functions `X → Y` is **pairwise independent** (and uniform on
singletons) if for every `x : X`, `y : Y`, `Pr_h[h x = y] = 1 / |Y|`, and for all distinct
`x₁ ≠ x₂` and any `y₁, y₂ : Y`, `Pr_h[h x₁ = y₁ ∧ h x₂ = y₂] = 1 / |Y|²`. -/
structure PairwiseIndepFamily (H X Y : Type*)
    [Fintype H] [Nonempty H] [Fintype X] [Fintype Y] [Nonempty Y] [DecidableEq Y] where
  /-- Hash evaluation map `h ↦ (x ↦ h(x))`. -/
  eval : H → X → Y
  /-- Single-point uniformity in exact integer counting form: `|Y| * #{h | h x = y} = |H|`. -/
  uniform : ∀ (x : X) (y : Y),
    Fintype.card Y * (Finset.univ.filter fun h : H => eval h x = y).card = Fintype.card H
  /-- Pairwise independence in exact integer counting form:
  `|Y|² * #{h | h x₁ = y₁ ∧ h x₂ = y₂} = |H|` for `x₁ ≠ x₂`. -/
  pairwise : ∀ (x₁ x₂ : X), x₁ ≠ x₂ → ∀ (y₁ y₂ : Y),
    Fintype.card Y * Fintype.card Y *
      (Finset.univ.filter fun h : H => eval h x₁ = y₁ ∧ eval h x₂ = y₂).card = Fintype.card H

/-- Pulling back a pairwise-independent hash family along an injective embedding `X' ↪ X`
preserves uniformity and pairwise independence. -/
def PairwiseIndepFamily.compEmb {H X' X Y : Type*}
    [Fintype H] [Nonempty H] [Fintype X'] [Fintype X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (F : PairwiseIndepFamily H X Y) (emb : X' ↪ X) : PairwiseIndepFamily H X' Y where
  eval := fun h x' => F.eval h (emb x')
  uniform := fun x' y => F.uniform (emb x') y
  pairwise := fun x₁ x₂ hne y₁ y₂ => F.pairwise (emb x₁) (emb x₂) (emb.injective.ne hne) y₁ y₂

/-- Exact rational single-point uniformity: `Pr_h[h x = y] = 1 / |Y|`. -/
theorem PairwiseIndepFamily.prob_eq {H X Y : Type*}
    [Fintype H] [Nonempty H] [Fintype X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (F : PairwiseIndepFamily H X Y) (x : X) (y : Y) :
    ((Finset.univ.filter fun h : H => F.eval h x = y).card : ℚ) / (Fintype.card H : ℚ) =
      1 / (Fintype.card Y : ℚ) := by
  have hH_pos : (0 : ℚ) < (Fintype.card H : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hY_pos : (0 : ℚ) < (Fintype.card Y : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hu : (Fintype.card Y : ℚ) *
      ((Finset.univ.filter fun h : H => F.eval h x = y).card : ℚ) = (Fintype.card H : ℚ) := by
    exact_mod_cast F.uniform x y
  rw [div_eq_div_iff (ne_of_gt hH_pos) (ne_of_gt hY_pos)]
  linarith

/-- Exact rational pairwise independence: for `x₁ ≠ x₂`,
`Pr_h[h x₁ = y₁ ∧ h x₂ = y₂] = 1 / |Y|²`. -/
theorem PairwiseIndepFamily.prob_pair_eq {H X Y : Type*}
    [Fintype H] [Nonempty H] [Fintype X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (F : PairwiseIndepFamily H X Y) {x₁ x₂ : X} (hne : x₁ ≠ x₂) (y₁ y₂ : Y) :
    ((Finset.univ.filter fun h : H => F.eval h x₁ = y₁ ∧ F.eval h x₂ = y₂).card : ℚ) /
        (Fintype.card H : ℚ) =
      1 / ((Fintype.card Y : ℚ) ^ 2) := by
  have hH_pos : (0 : ℚ) < (Fintype.card H : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hY_pos : (0 : ℚ) < (Fintype.card Y : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hY2_pos : (0 : ℚ) < (Fintype.card Y : ℚ) ^ 2 := pow_pos hY_pos 2
  have hp : (Fintype.card Y : ℚ) * (Fintype.card Y : ℚ) *
      ((Finset.univ.filter fun h : H => F.eval h x₁ = y₁ ∧ F.eval h x₂ = y₂).card : ℚ) =
      (Fintype.card H : ℚ) := by
    exact_mod_cast F.pairwise x₁ x₂ hne y₁ y₂
  rw [div_eq_div_iff (ne_of_gt hH_pos) (ne_of_gt hY2_pos)]
  nlinarith

/-- Bridge to `LeftoverHashLemma.IsAlmostUniversal`: every pairwise-independent hash family is
2-universal (`|Y|⁻¹`-almost universal). -/
theorem PairwiseIndepFamily.isAlmostUniversal {H X Y : Type*}
    [Fintype H] [Nonempty H] [Fintype X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (F : PairwiseIndepFamily H X Y) :
    ComplexityTheory.IsAlmostUniversal F.eval (Fintype.card Y : ℝ)⁻¹ := by
  classical
  intro x₁ x₂ hne
  have hpart : (Finset.univ.filter fun h : H => F.eval h x₁ = F.eval h x₂) =
      Finset.univ.biUnion (fun y : Y =>
        Finset.univ.filter fun h : H => F.eval h x₁ = y ∧ F.eval h x₂ = y) := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · intro heq; exact ⟨F.eval h x₁, rfl, heq.symm⟩
    · rintro ⟨y, h1, h2⟩; exact h1.trans h2.symm
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset Y)
      (fun y : Y => Finset.univ.filter fun h : H => F.eval h x₁ = y ∧ F.eval h x₂ = y) := by
    intro y₁ _ y₂ _ hy
    refine Finset.disjoint_left.mpr fun h h1 h2 => hy ?_
    rw [Finset.mem_filter] at h1 h2
    exact h1.2.1.symm.trans h2.2.1
  have hcard : (Finset.univ.filter fun h : H => F.eval h x₁ = F.eval h x₂).card =
      ∑ y : Y, (Finset.univ.filter fun h : H => F.eval h x₁ = y ∧ F.eval h x₂ = y).card := by
    rw [hpart, Finset.card_biUnion hdisj]
  have hmul : Fintype.card Y * Fintype.card Y *
      (Finset.univ.filter fun h : H => F.eval h x₁ = F.eval h x₂).card =
      Fintype.card Y * Fintype.card H := by
    rw [hcard, Finset.mul_sum]
    have hterm : ∀ y : Y,
        Fintype.card Y * Fintype.card Y *
          (Finset.univ.filter fun h : H => F.eval h x₁ = y ∧ F.eval h x₂ = y).card =
          Fintype.card H :=
      fun y => F.pairwise x₁ x₂ hne y y
    simp_rw [hterm]
    simp [Finset.sum_const, smul_eq_mul]
  have hcoll : Fintype.card Y *
      (Finset.univ.filter fun h : H => F.eval h x₁ = F.eval h x₂).card = Fintype.card H := by
    have h1 : Fintype.card Y * (Fintype.card Y *
        (Finset.univ.filter fun h : H => F.eval h x₁ = F.eval h x₂).card) =
        Fintype.card Y * Fintype.card H := by
      linarith
    exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos h1
  have hcollR : (Fintype.card Y : ℝ) *
      ((Finset.univ.filter fun h : H => F.eval h x₁ = F.eval h x₂).card : ℝ) =
      (Fintype.card H : ℝ) := by
    exact_mod_cast hcoll
  have hH_pos : (0 : ℝ) < (Fintype.card H : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hY_ne : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [div_le_iff₀ hH_pos, ← hcollR]
  have heq : (Fintype.card Y : ℝ)⁻¹ * ((Fintype.card Y : ℝ) *
      ((Finset.univ.filter fun h : H => F.eval h x₁ = F.eval h x₂).card : ℝ)) =
      ((Finset.univ.filter fun h : H => F.eval h x₁ = F.eval h x₂).card : ℝ) := by
    field_simp [hY_ne]
  linarith

/-- Concrete pairwise-independent hash family of affine `𝔽₂`-linear maps
`h_{A,b}(x) = A *ᵥ x + b` from `𝔽₂ⁿ` to `𝔽₂ᵐ`, reusing `ComplexityTheory.AffineHash`
from `ValiantVazirani`. -/
def affineHashFamily (n m : ℕ) :
    PairwiseIndepFamily (AffineHash n m) (Fin n → ZMod 2) (Fin m → ZMod 2) where
  eval := fun h x => h.eval x
  uniform := fun x y => by
    have hcard : Fintype.card (Fin m → ZMod 2) = 2 ^ m := by simp [ZMod.card]
    rw [hcard]
    exact affineHash_uniform n m x y
  pairwise := fun x₁ x₂ hne y₁ y₂ => by
    have hcard : Fintype.card (Fin m → ZMod 2) = 2 ^ m := by simp [ZMod.card]
    rw [hcard]
    exact affineHash_pairwise_indep n m hne y₁ y₂

/-- Concrete theorem certifying that affine `𝔽₂` hashes `x ↦ A *ᵥ x + b` are strictly
pairwise independent (`Pr_h[h x = y] = 1 / 2^m` and `Pr_h[h x₁ = y₁ ∧ h x₂ = y₂] = 1 / 2^(2m)`). -/
theorem affineHash_isPairwiseIndep (n m : ℕ) :
    (∀ (x : Fin n → ZMod 2) (y : Fin m → ZMod 2),
      ((Finset.univ.filter fun h : AffineHash n m => h.eval x = y).card : ℚ) /
          (Fintype.card (AffineHash n m) : ℚ) =
        1 / ((2 : ℚ) ^ m)) ∧
    (∀ (x₁ x₂ : Fin n → ZMod 2), x₁ ≠ x₂ → ∀ (y₁ y₂ : Fin m → ZMod 2),
      ((Finset.univ.filter fun h : AffineHash n m => h.eval x₁ = y₁ ∧ h.eval x₂ = y₂).card : ℚ) /
          (Fintype.card (AffineHash n m) : ℚ) =
        1 / (((2 : ℚ) ^ m) ^ 2)) := by
  have hcard : (Fintype.card (Fin m → ZMod 2) : ℚ) = (2 : ℚ) ^ m := by
    simp [ZMod.card]
  refine ⟨fun x y => ?_, fun x₁ x₂ hne y₁ y₂ => ?_⟩
  · have h := (affineHashFamily n m).prob_eq x y
    rw [hcard] at h
    exact h
  · have h := (affineHashFamily n m).prob_pair_eq hne y₁ y₂
    rw [hcard] at h
    exact h

/-! ### Exact Set-Lower-Bound Inclusion-Exclusion (Goldwasser–Sipser 1986) -/

/-- Number of hash functions `h : H` that map some element `x ∈ S` to target `y`. -/
def hitCount {H X Y : Type*} [Fintype H] [DecidableEq Y]
    (eval : H → X → Y) (S : Finset X) (y : Y) : ℕ :=
  (Finset.univ.filter fun h : H => ∃ x ∈ S, eval h x = y).card

/-- Exact rational probability `Pr_h[∃ x ∈ S, eval h x = y]`. -/
def hitProb {H X Y : Type*} [Fintype H] [DecidableEq Y]
    (eval : H → X → Y) (S : Finset X) (y : Y) : ℚ :=
  (hitCount eval S y : ℚ) / (Fintype.card H : ℚ)

lemma hitCount_mono {H X Y : Type*} [Fintype H] [DecidableEq Y]
    (eval : H → X → Y) {S₁ S₂ : Finset X} (hsub : S₁ ⊆ S₂) (y : Y) :
    hitCount eval S₁ y ≤ hitCount eval S₂ y := by
  apply Finset.card_le_card
  intro h hh
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
  obtain ⟨x, hx, hev⟩ := hh
  exact ⟨x, hsub hx, hev⟩

lemma hitProb_mono {H X Y : Type*} [Fintype H] [DecidableEq Y]
    (eval : H → X → Y) {S₁ S₂ : Finset X} (hsub : S₁ ⊆ S₂) (y : Y) :
    hitProb eval S₁ y ≤ hitProb eval S₂ y := by
  unfold hitProb
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hitCount_mono eval hsub y))
    (Nat.cast_nonneg _)

lemma hitProb_nonneg {H X Y : Type*} [Fintype H] [DecidableEq Y]
    (eval : H → X → Y) (S : Finset X) (y : Y) :
    0 ≤ hitProb eval S y :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma hitProb_le_one {H X Y : Type*} [Fintype H] [Nonempty H] [DecidableEq Y]
    (eval : H → X → Y) (S : Finset X) (y : Y) :
    hitProb eval S y ≤ 1 := by
  unfold hitProb hitCount
  have hH_pos : (0 : ℚ) < (Fintype.card H : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_one hH_pos]
  exact_mod_cast Finset.card_filter_le Finset.univ (fun h : H => ∃ x ∈ S, eval h x = y)

/-- Edge-case sanity lemma: hashing the empty set `S = ∅` has hit probability `0`. -/
lemma hitProb_empty {H X Y : Type*} [Fintype H] [DecidableEq Y]
    (eval : H → X → Y) (y : Y) :
    hitProb eval (∅ : Finset X) y = 0 := by
  simp [hitProb, hitCount]

/-- **Goldwasser–Sipser Soundness (Union Bound, Integer Form):**
`|Y| * #{h | ∃ x ∈ S, h x = y} ≤ |S| * |H|`. -/
theorem hitCount_le_union_bound {H X Y : Type*}
    [Fintype H] [Nonempty H] [Fintype X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (F : PairwiseIndepFamily H X Y) (S : Finset X) (y : Y) :
    Fintype.card Y * hitCount F.eval S y ≤ S.card * Fintype.card H := by
  classical
  have hbi : (Finset.univ.filter fun h : H => ∃ x ∈ S, F.eval h x = y) =
      S.biUnion (fun x => Finset.univ.filter fun h : H => F.eval h x = y) := by
    ext h
    simp [Finset.mem_biUnion]
  have hle : hitCount F.eval S y ≤
      ∑ x ∈ S, (Finset.univ.filter fun h : H => F.eval h x = y).card := by
    unfold hitCount
    rw [hbi]
    exact Finset.card_biUnion_le
  calc Fintype.card Y * hitCount F.eval S y
      ≤ Fintype.card Y * ∑ x ∈ S, (Finset.univ.filter fun h : H => F.eval h x = y).card :=
          Nat.mul_le_mul_left _ hle
    _ = ∑ x ∈ S, Fintype.card Y * (Finset.univ.filter fun h : H => F.eval h x = y).card :=
          Finset.mul_sum _ _ _
    _ = ∑ _x ∈ S, Fintype.card H := Finset.sum_congr rfl fun x _ => F.uniform x y
    _ = S.card * Fintype.card H := by simp [Finset.sum_const, smul_eq_mul]

/-- **Goldwasser–Sipser Soundness (Union Bound, Exact Rational Form):**
`Pr_h[∃ x ∈ S, h x = y] ≤ |S| / |Y|`. -/
theorem hitProb_le_union_bound {H X Y : Type*}
    [Fintype H] [Nonempty H] [Fintype X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (F : PairwiseIndepFamily H X Y) (S : Finset X) (y : Y) :
    hitProb F.eval S y ≤ (S.card : ℚ) / (Fintype.card Y : ℚ) := by
  have hH_pos : (0 : ℚ) < (Fintype.card H : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hY_pos : (0 : ℚ) < (Fintype.card Y : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold hitProb
  rw [div_le_div_iff₀ hH_pos hY_pos]
  have hnat : ((Fintype.card Y * hitCount F.eval S y : ℕ) : ℚ) ≤
      ((S.card * Fintype.card H : ℕ) : ℚ) :=
    Nat.cast_le.mpr (hitCount_le_union_bound F S y)
  push_cast at hnat
  linarith

/-- Pointwise 2nd-order Bonferroni inequality on natural numbers:
for every `c : ℕ`, `2 * c ≤ 2 * (if 0 < c then 1 else 0) + c * (c - 1)`. -/
private lemma two_mul_le_bonferroni_nat (c : ℕ) :
    2 * c ≤ 2 * (if 0 < c then 1 else 0) + c * (c - 1) := by
  cases c with
  | zero => simp
  | succ k =>
      have hk : k ≤ k * k := Nat.le_mul_self k
      simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]
      nlinarith

/-- **Goldwasser–Sipser Completeness (2nd-Order Bonferroni Inclusion-Exclusion, Integer Form):**
For any pairwise-independent family `F` with codomain size `M = |Y|`,
`2 * M * |S| * |H| ≤ 2 * M² * #{h | ∃ x ∈ S, h x = y} + |S| * (|S| - 1) * |H|`. -/
theorem hitCount_ge_bonferroni {H X Y : Type*}
    [Fintype H] [Nonempty H] [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (F : PairwiseIndepFamily H X Y) (S : Finset X) (y : Y) :
    2 * Fintype.card Y * S.card * Fintype.card H ≤
      2 * Fintype.card Y * Fintype.card Y * hitCount F.eval S y +
        S.card * (S.card - 1) * Fintype.card H := by
  let c : H → ℕ := fun h => (S.filter fun x => F.eval h x = y).card
  have hpt : ∀ h : H,
      2 * c h ≤ 2 * (if ∃ x ∈ S, F.eval h x = y then 1 else 0) + c h * (c h - 1) := by
    intro h
    have hiff : (0 < c h) ↔ (∃ x ∈ S, F.eval h x = y) := by
      simp [c, Finset.card_pos, Finset.Nonempty]
    simpa [hiff] using two_mul_le_bonferroni_nat (c h)
  have hsum := Finset.sum_le_sum fun h (_ : h ∈ Finset.univ) => hpt h
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hterm_hit :
      (∑ h : H, if ∃ x ∈ S, F.eval h x = y then 1 else 0) = hitCount F.eval S y := by
    simp [hitCount, Finset.sum_boole]
  have hterm_first :
      ∑ h : H, c h = ∑ x ∈ S, (Finset.univ.filter fun h : H => F.eval h x = y).card := by
    calc ∑ h : H, c h
        = ∑ h : H, ∑ x ∈ S, (if F.eval h x = y then 1 else 0) := by
            refine Finset.sum_congr rfl fun h _ => ?_
            simp [c, Finset.sum_boole]
      _ = ∑ x ∈ S, ∑ h : H, (if F.eval h x = y then 1 else 0) := Finset.sum_comm
      _ = ∑ x ∈ S, (Finset.univ.filter fun h : H => F.eval h x = y).card := by
            refine Finset.sum_congr rfl fun x _ => ?_
            simp [Finset.sum_boole]
  have hterm_second :
      ∑ h : H, c h * (c h - 1) =
        ∑ x ∈ S, ∑ x' ∈ S.erase x,
          (Finset.univ.filter fun h : H => F.eval h x = y ∧ F.eval h x' = y).card := by
    have hinner : ∀ h : H,
        c h * (c h - 1) =
          ∑ x ∈ S, ∑ x' ∈ S.erase x, if F.eval h x = y ∧ F.eval h x' = y then 1 else 0 := by
      intro h
      let T := S.filter fun x => F.eval h x = y
      have hT : c h * (c h - 1) = ∑ x ∈ T, (T.erase x).card := by
        calc c h * (c h - 1)
            = T.card * (T.card - 1) := rfl
          _ = ∑ _x ∈ T, (T.card - 1) := by simp [Finset.sum_const, smul_eq_mul]
          _ = ∑ x ∈ T, (T.erase x).card :=
                Finset.sum_congr rfl fun x hx => (Finset.card_erase_of_mem hx).symm
      rw [hT]
      have hT_eq : ∑ x ∈ T, (T.erase x).card =
          ∑ x ∈ S, if F.eval h x = y then (T.erase x).card else 0 := by
        rw [Finset.sum_filter]
      rw [hT_eq]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : F.eval h x = y
      · rw [if_pos hx]
        have herase : T.erase x = (S.erase x).filter (fun x' => F.eval h x' = y) := by
          ext x'
          simp only [T, Finset.mem_erase, Finset.mem_filter]
          tauto
        rw [herase, Finset.card_filter]
        refine Finset.sum_congr rfl fun x' _ => ?_
        simp [hx]
      · rw [if_neg hx]
        symm
        refine Finset.sum_eq_zero fun x' _ => ?_
        simp [hx]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => ?_
    simp [Finset.sum_boole]
  rw [hterm_hit, hterm_first, hterm_second] at hsum
  have hM2_first :
      Fintype.card Y * Fintype.card Y *
        ∑ x ∈ S, (Finset.univ.filter fun h : H => F.eval h x = y).card =
        Fintype.card Y * S.card * Fintype.card H := by
    rw [Finset.mul_sum]
    have hterm : ∀ x ∈ S,
        Fintype.card Y * Fintype.card Y *
          (Finset.univ.filter fun h : H => F.eval h x = y).card =
          Fintype.card Y * Fintype.card H := by
      intro x _
      calc Fintype.card Y * Fintype.card Y *
              (Finset.univ.filter fun h : H => F.eval h x = y).card
          = Fintype.card Y *
              (Fintype.card Y * (Finset.univ.filter fun h : H => F.eval h x = y).card) := by ring
        _ = Fintype.card Y * Fintype.card H := by rw [F.uniform x y]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    ring
  have hM2_second :
      Fintype.card Y * Fintype.card Y *
        ∑ x ∈ S, ∑ x' ∈ S.erase x,
          (Finset.univ.filter fun h : H => F.eval h x = y ∧ F.eval h x' = y).card =
        S.card * (S.card - 1) * Fintype.card H := by
    rw [Finset.mul_sum]
    have houter : ∀ x ∈ S,
        Fintype.card Y * Fintype.card Y *
          ∑ x' ∈ S.erase x,
            (Finset.univ.filter fun h : H => F.eval h x = y ∧ F.eval h x' = y).card =
          (S.card - 1) * Fintype.card H := by
      intro x hx
      rw [Finset.mul_sum]
      have hinner : ∀ x' ∈ S.erase x,
          Fintype.card Y * Fintype.card Y *
            (Finset.univ.filter fun h : H => F.eval h x = y ∧ F.eval h x' = y).card =
            Fintype.card H := by
        intro x' hx'
        exact F.pairwise x x' (Finset.ne_of_mem_erase hx').symm y y
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hx]
    rw [Finset.sum_congr rfl houter, Finset.sum_const, smul_eq_mul]
    ring
  have hmul := Nat.mul_le_mul_left (Fintype.card Y * Fintype.card Y) hsum
  rw [mul_add] at hmul
  have hlhs : Fintype.card Y * Fintype.card Y *
      (2 * ∑ x ∈ S, (Finset.univ.filter fun h : H => F.eval h x = y).card) =
      2 * Fintype.card Y * S.card * Fintype.card H := by
    calc Fintype.card Y * Fintype.card Y *
            (2 * ∑ x ∈ S, (Finset.univ.filter fun h : H => F.eval h x = y).card)
        = 2 * (Fintype.card Y * Fintype.card Y *
            ∑ x ∈ S, (Finset.univ.filter fun h : H => F.eval h x = y).card) := by ring
      _ = 2 * (Fintype.card Y * S.card * Fintype.card H) := by rw [hM2_first]
      _ = 2 * Fintype.card Y * S.card * Fintype.card H := by ring
  rw [hlhs, hM2_second] at hmul
  linarith

/-- **Goldwasser–Sipser Completeness (2nd-Order Bonferroni Inclusion-Exclusion, Exact `ℚ` Form):**
`Pr_h[∃ x ∈ S, h x = y] ≥ |S| / |Y| - |S| * (|S| - 1) / (2 * |Y|²)`. -/
theorem hitProb_ge_bonferroni {H X Y : Type*}
    [Fintype H] [Nonempty H] [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (F : PairwiseIndepFamily H X Y) (S : Finset X) (y : Y) :
    (S.card : ℚ) / (Fintype.card Y : ℚ) -
        (S.card : ℚ) * ((S.card : ℚ) - 1) / (2 * (Fintype.card Y : ℚ) ^ 2) ≤
      hitProb F.eval S y := by
  have hH_pos : (0 : ℚ) < (Fintype.card H : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hY_pos : (0 : ℚ) < (Fintype.card Y : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsub_cast : ((S.card * (S.card - 1) : ℕ) : ℚ) =
      (S.card : ℚ) * ((S.card : ℚ) - 1) := by
    cases hS : S.card with
    | zero => simp
    | succ k =>
        simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        ring
  have hnat' :
      2 * (Fintype.card Y : ℚ) * (S.card : ℚ) * (Fintype.card H : ℚ) ≤
        2 * (Fintype.card Y : ℚ) * (Fintype.card Y : ℚ) * (hitCount F.eval S y : ℚ) +
          (S.card : ℚ) * ((S.card : ℚ) - 1) * (Fintype.card H : ℚ) := by
    have hmul_cast : ((S.card * (S.card - 1) * Fintype.card H : ℕ) : ℚ) =
        (S.card : ℚ) * ((S.card : ℚ) - 1) * (Fintype.card H : ℚ) := by
      rw [Nat.cast_mul, hsub_cast]
    have h0 : ((2 * Fintype.card Y * S.card * Fintype.card H : ℕ) : ℚ) ≤
        ((2 * Fintype.card Y * Fintype.card Y * hitCount F.eval S y : ℕ) : ℚ) +
        ((S.card * (S.card - 1) * Fintype.card H : ℕ) : ℚ) := by
      exact_mod_cast hitCount_ge_bonferroni F S y
    rw [hmul_cast] at h0
    push_cast at h0
    exact h0
  have hden_pos : (0 : ℚ) < 2 * (Fintype.card Y : ℚ) ^ 2 * (Fintype.card H : ℚ) := by positivity
  unfold hitProb
  rw [sub_le_iff_le_add]
  have hcomb :
      (S.card : ℚ) / (Fintype.card Y : ℚ) -
        ((hitCount F.eval S y : ℚ) / (Fintype.card H : ℚ) +
          (S.card : ℚ) * ((S.card : ℚ) - 1) / (2 * (Fintype.card Y : ℚ) ^ 2)) ≤ 0 := by
    have hY_ne : (Fintype.card Y : ℚ) ≠ 0 := ne_of_gt hY_pos
    have hH_ne : (Fintype.card H : ℚ) ≠ 0 := ne_of_gt hH_pos
    have hfrac :
        (S.card : ℚ) / (Fintype.card Y : ℚ) -
          ((hitCount F.eval S y : ℚ) / (Fintype.card H : ℚ) +
            (S.card : ℚ) * ((S.card : ℚ) - 1) / (2 * (Fintype.card Y : ℚ) ^ 2)) =
        (2 * (Fintype.card Y : ℚ) * (S.card : ℚ) * (Fintype.card H : ℚ) -
          (2 * (Fintype.card Y : ℚ) * (Fintype.card Y : ℚ) * (hitCount F.eval S y : ℚ) +
            (S.card : ℚ) * ((S.card : ℚ) - 1) * (Fintype.card H : ℚ))) /
          (2 * (Fintype.card Y : ℚ) ^ 2 * (Fintype.card H : ℚ)) := by
      field_simp [hY_ne, hH_ne]
    rw [hfrac]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hden_pos)
  linarith

/-- **Constant-Factor Completeness Lower Bound (`|S| ≥ K`, `|Y| ≥ 2 * K`):**
By passing to a subset `S' ⊆ S` of exact cardinality `K` and applying Bonferroni inclusion-exclusion,
`Pr_h[∃ x ∈ S, h x = y] ≥ (3 / 4) * (K / |Y|)`. -/
theorem hitProb_ge_of_card_ge {H X Y : Type*}
    [Fintype H] [Nonempty H] [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (F : PairwiseIndepFamily H X Y) (S : Finset X) (y : Y) {K : ℕ}
    (hK : K ≤ S.card) (hM : 2 * K ≤ Fintype.card Y) :
    (3 / 4 : ℚ) * ((K : ℚ) / (Fintype.card Y : ℚ)) ≤ hitProb F.eval S y := by
  obtain ⟨S', hS'_sub, hS'_card⟩ := Finset.exists_subset_card_eq hK
  have hmono : hitProb F.eval S' y ≤ hitProb F.eval S y := hitProb_mono F.eval hS'_sub y
  have hbonf := hitProb_ge_bonferroni F S' y
  rw [hS'_card] at hbonf
  have hY_pos : (0 : ℚ) < (Fintype.card Y : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hM_q : 2 * (K : ℚ) ≤ (Fintype.card Y : ℚ) := by exact_mod_cast hM
  have hK_nonneg : (0 : ℚ) ≤ (K : ℚ) := Nat.cast_nonneg K
  have hstep :
      (3 / 4 : ℚ) * ((K : ℚ) / (Fintype.card Y : ℚ)) ≤
        (K : ℚ) / (Fintype.card Y : ℚ) -
          (K : ℚ) * ((K : ℚ) - 1) / (2 * (Fintype.card Y : ℚ) ^ 2) := by
    have hY_ne : (Fintype.card Y : ℚ) ≠ 0 := ne_of_gt hY_pos
    have hden_pos : (0 : ℚ) < 4 * (Fintype.card Y : ℚ) ^ 2 := by positivity
    rw [← sub_nonneg]
    have hfrac :
        ((K : ℚ) / (Fintype.card Y : ℚ) -
          (K : ℚ) * ((K : ℚ) - 1) / (2 * (Fintype.card Y : ℚ) ^ 2)) -
          (3 / 4 : ℚ) * ((K : ℚ) / (Fintype.card Y : ℚ)) =
        ((K : ℚ) * ((Fintype.card Y : ℚ) - 2 * (K : ℚ)) + 2 * (K : ℚ)) /
          (4 * (Fintype.card Y : ℚ) ^ 2) := by
      field_simp [hY_ne]
      ring
    rw [hfrac]
    exact div_nonneg (by nlinarith) (le_of_lt hden_pos)
  exact hstep.trans (hbonf.trans hmono)

/-- **Constant-Factor Soundness Upper Bound (`2 * |S| ≤ K`):**
`Pr_h[∃ x ∈ S, h x = y] ≤ (1 / 2) * (K / |Y|)`. -/
theorem hitProb_le_of_two_mul_card_le {H X Y : Type*}
    [Fintype H] [Nonempty H] [Fintype X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (F : PairwiseIndepFamily H X Y) (S : Finset X) (y : Y) {K : ℕ}
    (hK : 2 * S.card ≤ K) :
    hitProb F.eval S y ≤ (1 / 2 : ℚ) * ((K : ℚ) / (Fintype.card Y : ℚ)) := by
  have hub := hitProb_le_union_bound F S y
  have hY_pos : (0 : ℚ) < (Fintype.card Y : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hK_q : 2 * (S.card : ℚ) ≤ (K : ℚ) := by exact_mod_cast hK
  have hle : (S.card : ℚ) / (Fintype.card Y : ℚ) ≤
      (1 / 2 : ℚ) * ((K : ℚ) / (Fintype.card Y : ℚ)) := by
    rw [show (1 / 2 : ℚ) * ((K : ℚ) / (Fintype.card Y : ℚ)) =
        ((K : ℚ) / 2) / (Fintype.card Y : ℚ) by ring]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hY_pos)
  exact hub.trans hle

/-- **Goldwasser–Sipser Constant-Factor Gap Separation (`K` vs. `K / 2`):**
When `2 * K ≤ |Y|`:
- if `|S| ≥ K`, then `hitProb ≥ (3 / 4) * (K / |Y|)`;
- if `2 * |S| ≤ K`, then `hitProb ≤ (1 / 2) * (K / |Y|)`;
yielding an explicit positive separation `(3 / 4 - 1 / 2) * (K / |Y|) = (1 / 4) * (K / |Y|)`. -/
theorem goldwasser_sipser_constant_gap {H X Y : Type*}
    [Fintype H] [Nonempty H] [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (F : PairwiseIndepFamily H X Y) (y : Y) {K : ℕ}
    (hM_lo : 2 * K ≤ Fintype.card Y) :
    (∀ S : Finset X, K ≤ S.card →
      (3 / 4 : ℚ) * ((K : ℚ) / (Fintype.card Y : ℚ)) ≤ hitProb F.eval S y) ∧
    (∀ S : Finset X, 2 * S.card ≤ K →
      hitProb F.eval S y ≤ (1 / 2 : ℚ) * ((K : ℚ) / (Fintype.card Y : ℚ))) ∧
    ((3 / 4 : ℚ) * ((K : ℚ) / (Fintype.card Y : ℚ)) -
        (1 / 2 : ℚ) * ((K : ℚ) / (Fintype.card Y : ℚ)) =
      (1 / 4 : ℚ) * ((K : ℚ) / (Fintype.card Y : ℚ))) :=
  ⟨fun S hS => hitProb_ge_of_card_ge F S y hS hM_lo,
   fun S hS => hitProb_le_of_two_mul_card_le F S y hS,
   by ring⟩

/-! ### Direct-Product & Parallel-OR Amplification (`≥ 2 / 3` vs. `≤ 1 / 3`) -/

/-- The `t`-fold Cartesian power `S^t ⊆ (Fin t → X)` amplifying any factor-2 size gap to `2^t`. -/
def powSet {X : Type*} (S : Finset X) (t : ℕ) : Finset (Fin t → X) :=
  Fintype.piFinset fun _ : Fin t => S

lemma card_powSet {X : Type*} (S : Finset X) (t : ℕ) :
    (powSet S t).card = S.card ^ t := by
  simp [powSet, Fintype.card_piFinset]

/-- Number of `r`-tuples of hash functions `(h₁, …, hᵣ)` for which at least one `hᵢ` hits `y`
on `S`. -/
def parallelHitCount {H X Y : Type*} [Fintype H] [DecidableEq Y]
    (eval : H → X → Y) (S : Finset X) (y : Y) (r : ℕ) : ℕ :=
  (Finset.univ.filter fun hs : Fin r → H => ∃ i : Fin r, ∃ x ∈ S, eval (hs i) x = y).card

/-- Exact rational probability that at least one of `r` independent uniform hashes hits `y` on `S`. -/
def parallelHitProb {H X Y : Type*} [Fintype H] [DecidableEq Y]
    (eval : H → X → Y) (S : Finset X) (y : Y) (r : ℕ) : ℚ :=
  (parallelHitCount eval S y r : ℚ) / (Fintype.card (Fin r → H) : ℚ)

/-- Exact parallel-OR probability identity: `Pr[∃ i, hit(hᵢ)] = 1 - (1 - Pr[hit(h)])^r`. -/
theorem parallelHitProb_eq_one_sub_pow {H X Y : Type*} [Fintype H] [Nonempty H] [DecidableEq Y]
    (eval : H → X → Y) (S : Finset X) (y : Y) (r : ℕ) :
    parallelHitProb eval S y r = 1 - (1 - hitProb eval S y) ^ r := by
  let Hit : Finset H := Finset.univ.filter fun h : H => ∃ x ∈ S, eval h x = y
  let Miss : Finset H := Finset.univ.filter fun h : H => ¬ ∃ x ∈ S, eval h x = y
  let ParHit : Finset (Fin r → H) :=
    Finset.univ.filter fun hs : Fin r → H => ∃ i : Fin r, ∃ x ∈ S, eval (hs i) x = y
  let ParMiss : Finset (Fin r → H) :=
    Finset.univ.filter fun hs : Fin r → H => ¬ ∃ i : Fin r, ∃ x ∈ S, eval (hs i) x = y
  have hHM : Hit.card + Miss.card = Fintype.card H := by
    simpa [Hit, Miss] using
      card_filter_add_not (Finset.univ : Finset H) (fun h : H => ∃ x ∈ S, eval h x = y)
  have hPHM : ParHit.card + ParMiss.card = Fintype.card (Fin r → H) := by
    simpa [ParHit, ParMiss] using
      card_filter_add_not (Finset.univ : Finset (Fin r → H))
        (fun hs : Fin r → H => ∃ i : Fin r, ∃ x ∈ S, eval (hs i) x = y)
  have hParMiss_eq : ParMiss = Fintype.piFinset (fun _ : Fin r => Miss) := by
    ext hs
    simp [ParMiss, Miss, Fintype.mem_piFinset]
  have hParMiss_card : ParMiss.card = Miss.card ^ r := by
    rw [hParMiss_eq, Fintype.card_piFinset]
    simp
  have hcard_fun : Fintype.card (Fin r → H) = (Fintype.card H) ^ r := by
    simp
  have hH_pos : (0 : ℚ) < (Fintype.card H : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hH_ne : (Fintype.card H : ℚ) ≠ 0 := ne_of_gt hH_pos
  have hHr_ne : ((Fintype.card H : ℚ) ^ r) ≠ 0 := pow_ne_zero r hH_ne
  have hMiss_q : (Miss.card : ℚ) = (Fintype.card H : ℚ) - (Hit.card : ℚ) := by
    have hq : (Hit.card : ℚ) + (Miss.card : ℚ) = (Fintype.card H : ℚ) := by exact_mod_cast hHM
    linarith
  have hParHit_q : (ParHit.card : ℚ) = (Fintype.card H : ℚ) ^ r - (Miss.card : ℚ) ^ r := by
    have hq : (ParHit.card : ℚ) + (ParMiss.card : ℚ) = (Fintype.card (Fin r → H) : ℚ) := by
      exact_mod_cast hPHM
    rw [hParMiss_card, hcard_fun] at hq
    push_cast at hq
    linarith
  have h1sub : 1 - hitProb eval S y = (Miss.card : ℚ) / (Fintype.card H : ℚ) := by
    unfold hitProb hitCount
    change 1 - (Hit.card : ℚ) / (Fintype.card H : ℚ) = (Miss.card : ℚ) / (Fintype.card H : ℚ)
    rw [hMiss_q]
    field_simp [hH_ne]
  unfold parallelHitProb parallelHitCount
  change (ParHit.card : ℚ) / (Fintype.card (Fin r → H) : ℚ) = 1 - (1 - hitProb eval S y) ^ r
  rw [h1sub, hParHit_q, hcard_fun, Nat.cast_pow, div_pow]
  field_simp [hHr_ne]

/-- Elementary Bernoulli upper bound: for `p ≤ 1` and any `r : ℕ`, `1 - (1 - p)^r ≤ r * p`. -/
private lemma one_sub_pow_le_mul {p : ℚ} (hp1 : p ≤ 1) (r : ℕ) :
    1 - (1 - p) ^ r ≤ (r : ℚ) * p := by
  induction r with
  | zero => simp
  | succ k ih =>
      have h1 : 1 - (k : ℚ) * p ≤ (1 - p) ^ k := by linarith
      have hmul : (1 - (k : ℚ) * p) * (1 - p) ≤ (1 - p) ^ k * (1 - p) :=
        mul_le_mul_of_nonneg_right h1 (by linarith)
      have hsq : 0 ≤ (k : ℚ) * p ^ 2 := by positivity
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      nlinarith

/-- Union-bound upper estimate for `r`-fold parallel OR: `parallelHitProb ≤ r * hitProb`. -/
theorem parallelHitProb_le_mul {H X Y : Type*} [Fintype H] [Nonempty H] [DecidableEq Y]
    (eval : H → X → Y) (S : Finset X) (y : Y) (r : ℕ) :
    parallelHitProb eval S y r ≤ (r : ℚ) * hitProb eval S y := by
  rw [parallelHitProb_eq_one_sub_pow]
  exact one_sub_pow_le_mul (hitProb_le_one eval S y) r

/-- **Goldwasser–Sipser Amplified Completeness (`≥ 2 / 3`):**
For `K ≥ 1`, `|S| ≥ K`, and any pairwise-independent family on `Fin 4 → X` with codomain size
`2 * K⁴ ≤ |Y| ≤ 4 * K⁴`, `6`-fold parallel OR achieves hit probability at least `2 / 3`. -/
theorem goldwasser_sipser_amplified_completeness {H X Y : Type*}
    [Fintype H] [Nonempty H] [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (F : PairwiseIndepFamily H (Fin 4 → X) Y) (S : Finset X) (y : Y) {K : ℕ}
    (hK_pos : 0 < K) (hS : K ≤ S.card)
    (hM_lo : 2 * K ^ 4 ≤ Fintype.card Y) (hM_hi : Fintype.card Y ≤ 4 * K ^ 4) :
    (2 / 3 : ℚ) ≤ parallelHitProb F.eval (powSet S 4) y 6 := by
  have hpow_card : K ^ 4 ≤ (powSet S 4).card := by
    rw [card_powSet]
    exact Nat.pow_le_pow_left hS 4
  have hsingle : (3 / 4 : ℚ) * (((K ^ 4 : ℕ) : ℚ) / (Fintype.card Y : ℚ)) ≤
      hitProb F.eval (powSet S 4) y :=
    hitProb_ge_of_card_ge F (powSet S 4) y hpow_card hM_lo
  have hY_pos : (0 : ℚ) < (Fintype.card Y : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hM_hi_q : (Fintype.card Y : ℚ) ≤ 4 * ((K ^ 4 : ℕ) : ℚ) := by exact_mod_cast hM_hi
  have hK4_pos : (0 : ℚ) < ((K ^ 4 : ℕ) : ℚ) := Nat.cast_pos.mpr (pow_pos hK_pos 4)
  have hratio : (1 / 4 : ℚ) ≤ ((K ^ 4 : ℕ) : ℚ) / (Fintype.card Y : ℚ) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 4) hY_pos]
    linarith
  have hp_ge : (3 / 16 : ℚ) ≤ hitProb F.eval (powSet S 4) y := by
    calc (3 / 16 : ℚ) = (3 / 4 : ℚ) * (1 / 4 : ℚ) := by norm_num
      _ ≤ (3 / 4 : ℚ) * (((K ^ 4 : ℕ) : ℚ) / (Fintype.card Y : ℚ)) :=
          mul_le_mul_of_nonneg_left hratio (by norm_num)
      _ ≤ hitProb F.eval (powSet S 4) y := hsingle
  have h1p_nonneg : 0 ≤ 1 - hitProb F.eval (powSet S 4) y := by
    linarith [hitProb_le_one F.eval (powSet S 4) y]
  have h1p_le : 1 - hitProb F.eval (powSet S 4) y ≤ (13 / 16 : ℚ) := by linarith
  have hpow6 : (1 - hitProb F.eval (powSet S 4) y) ^ 6 ≤ (13 / 16 : ℚ) ^ 6 :=
    pow_le_pow_left₀ h1p_nonneg h1p_le 6
  rw [parallelHitProb_eq_one_sub_pow]
  have hnum : (13 / 16 : ℚ) ^ 6 ≤ 1 / 3 := by norm_num
  linarith

/-- **Goldwasser–Sipser Amplified Soundness (`≤ 1 / 3`):**
For `K ≥ 1`, `2 * |S| ≤ K`, and any pairwise-independent family on `Fin 4 → X` with codomain size
`2 * K⁴ ≤ |Y|`, `6`-fold parallel OR has hit probability at most `3 / 16 ≤ 1 / 3`. -/
theorem goldwasser_sipser_amplified_soundness {H X Y : Type*}
    [Fintype H] [Nonempty H] [Fintype X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (F : PairwiseIndepFamily H (Fin 4 → X) Y) (S : Finset X) (y : Y) {K : ℕ}
    (hK_pos : 0 < K) (hS : 2 * S.card ≤ K)
    (hM_lo : 2 * K ^ 4 ≤ Fintype.card Y) :
    parallelHitProb F.eval (powSet S 4) y 6 ≤ (1 / 3 : ℚ) := by
  have hpow_le : 16 * (powSet S 4).card ≤ K ^ 4 := by
    rw [card_powSet]
    have h4 : (2 * S.card) ^ 4 ≤ K ^ 4 := Nat.pow_le_pow_left hS 4
    have hl : (2 * S.card) ^ 4 = 16 * S.card ^ 4 := by ring
    omega
  have hub := hitProb_le_union_bound F (powSet S 4) y
  have hY_pos : (0 : ℚ) < (Fintype.card Y : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hK4_pos : (0 : ℚ) < (K : ℚ) ^ 4 := pow_pos (Nat.cast_pos.mpr hK_pos) 4
  have hpow_q : 16 * ((powSet S 4).card : ℚ) ≤ (K : ℚ) ^ 4 := by exact_mod_cast hpow_le
  have hM_lo_q : 2 * (K : ℚ) ^ 4 ≤ (Fintype.card Y : ℚ) := by exact_mod_cast hM_lo
  have hsingle_le : hitProb F.eval (powSet S 4) y ≤ (1 / 32 : ℚ) := by
    have hdiv : ((powSet S 4).card : ℚ) / (Fintype.card Y : ℚ) ≤ (1 / 32 : ℚ) := by
      rw [div_le_div_iff₀ hY_pos (by norm_num : (0 : ℚ) < 32)]
      linarith
    exact hub.trans hdiv
  have hpar := parallelHitProb_le_mul F.eval (powSet S 4) y 6
  calc parallelHitProb F.eval (powSet S 4) y 6
      ≤ (6 : ℚ) * hitProb F.eval (powSet S 4) y := hpar
    _ ≤ (6 : ℚ) * (1 / 32 : ℚ) := mul_le_mul_of_nonneg_left hsingle_le (by norm_num)
    _ ≤ (1 / 3 : ℚ) := by norm_num

/-- **Combined Goldwasser–Sipser Amplified Gap (`≥ 2 / 3` vs. `≤ 1 / 3`):** -/
theorem goldwasser_sipser_amplified_gap {H X Y : Type*}
    [Fintype H] [Nonempty H] [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (F : PairwiseIndepFamily H (Fin 4 → X) Y) (y : Y) {K : ℕ}
    (hK_pos : 0 < K)
    (hM_lo : 2 * K ^ 4 ≤ Fintype.card Y) (hM_hi : Fintype.card Y ≤ 4 * K ^ 4) :
    (∀ S : Finset X, K ≤ S.card → (2 / 3 : ℚ) ≤ parallelHitProb F.eval (powSet S 4) y 6) ∧
    (∀ S : Finset X, 2 * S.card ≤ K → parallelHitProb F.eval (powSet S 4) y 6 ≤ (1 / 3 : ℚ)) :=
  ⟨fun S hS => goldwasser_sipser_amplified_completeness F S y hK_pos hS hM_lo hM_hi,
   fun S hS => goldwasser_sipser_amplified_soundness F S y hK_pos hS hM_lo⟩

end PairwiseIndependent

/-! ## Section 2: Goldwasser–Sipser Set Lower-Bound, Genuine Private-Coin `IP[2]`, & Graph Non-Isomorphism -/

section SetLowerBoundAndGNI

/-- An abstract finite-domain (non-uniform) 2-message public-coin Arthur–Merlin (`AM`) protocol
on input space `X`: Arthur samples public coins `r : Coins` uniformly, Merlin sends a proof
`w : Proof` after observing `r`, and the deterministic verifier checks `verify x r w`.
(No uniform polynomial-time TM bound is imposed here; see `LeanComplexity.AMPerfectCompleteness`
for concrete `FinTM2` `AM`.) -/
structure PublicCoinAM (X : Type*) where
  /-- Public coin space sampled uniformly by Arthur. -/
  Coins : Type
  /-- Proof space sent by Merlin after observing Arthur's coins. -/
  Proof : Type
  [fintypeCoins : Fintype Coins]
  [nonemptyCoins : Nonempty Coins]
  [fintypeProof : Fintype Proof]
  /-- Deterministic verifier predicate. -/
  verify : X → Coins → Proof → Bool

attribute [instance] PublicCoinAM.fintypeCoins PublicCoinAM.nonemptyCoins PublicCoinAM.fintypeProof

/-- The set of public coins for which Merlin possesses an accepting proof on input `x`. -/
def PublicCoinAM.acceptingCoins {X : Type*} (P : PublicCoinAM X) (x : X) : Finset P.Coins :=
  Finset.univ.filter fun r : P.Coins => ∃ w : P.Proof, P.verify x r w = true

/-- Exact rational acceptance probability `Pr_r[∃ w, V(x, r, w) = true]` of an `AM` protocol. -/
def PublicCoinAM.acceptProb {X : Type*} (P : PublicCoinAM X) (x : X) : ℚ :=
  ((P.acceptingCoins x).card : ℚ) / (Fintype.card P.Coins : ℚ)

/-- `P` decides the promise problem `(Yes, No)` with completeness `≥ c` and soundness `≤ s`. -/
def PublicCoinAM.DecidesPromise {X : Type*} (P : PublicCoinAM X)
    (Yes No : X → Prop) (c s : ℚ) : Prop :=
  (∀ x, Yes x → c ≤ P.acceptProb x) ∧ (∀ x, No x → P.acceptProb x ≤ s)

/-- `P` decides the language `L` with completeness `≥ c` and soundness `≤ s`. -/
def PublicCoinAM.Decides {X : Type*} (P : PublicCoinAM X) (L : X → Prop) (c s : ℚ) : Prop :=
  P.DecidesPromise L (fun x => ¬ L x) c s

/-- Abstract finite-domain (non-uniform) 2-message Arthur–Merlin predicate `InAM` with
`(2/3, 1/3)` acceptance thresholds. -/
def InAM {X : Type*} (L : X → Prop) : Prop :=
  ∃ P : PublicCoinAM X, P.Decides L (2 / 3) (1 / 3)

/-- An **NP-certifiable family of finite subsets** `S_x ⊆ R` parameterized by input `x : X`:
membership `r ∈ S_x` is witnessed by a certificate `m : M` via `certify x r m = true`.
Certifying a lower bound `|S_x| ≥ K` versus `2 * |S_x| ≤ K` is non-trivial whenever `K ≪ |R|`
(for example, `|S_x| ∈ {n!, 2 * n!}` inside `|SimpleGraph (Fin n) × Perm (Fin n)|` for GNI). -/
structure NPCertifiableSet (X : Type*) where
  /-- Ambient finite universe containing the family of subsets `S_x`. -/
  R : Type
  /-- Certificate space witnessing membership in `S_x`. -/
  M : Type
  [fintypeR : Fintype R]
  [nonemptyR : Nonempty R]
  [decidableEqR : DecidableEq R]
  [fintypeM : Fintype M]
  /-- Membership certification predicate on `(input, candidate element, certificate)`. -/
  certify : X → R → M → Bool

attribute [instance] NPCertifiableSet.fintypeR NPCertifiableSet.nonemptyR
  NPCertifiableSet.decidableEqR NPCertifiableSet.fintypeM

/-- The NP-certifiable subset `S_x = {r ∈ R | ∃ m ∈ M, certify x r m = true}`. -/
def NPCertifiableSet.set {X : Type*} (C : NPCertifiableSet X) (x : X) : Finset C.R :=
  Finset.univ.filter fun r : C.R => ∃ m : C.M, C.certify x r m = true

/-- Equivalence flattening `t`-tuples of `n`-bit `𝔽₂` vectors into `t * n`-bit `𝔽₂` vectors. -/
def flattenTupleEquiv (t n : ℕ) : (Fin t → Fin n → ZMod 2) ≃ (Fin (t * n) → ZMod 2) where
  toFun f idx := f (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  invFun g i j := g (finProdFinEquiv (i, j))
  left_inv f := by ext i j; simp
  right_inv g := by
    ext idx
    change g (finProdFinEquiv (finProdFinEquiv.symm idx)) = g idx
    rw [Equiv.apply_symm_apply]

/-- Optimal hash output dimension `k = Nat.log 2 (K^4) + 2` placing `2^k ∈ [2 * K^4, 4 * K^4]`. -/
def gsHashDim (K : ℕ) : ℕ := Nat.log 2 (K ^ 4) + 2

lemma gsHashDim_bounds {K : ℕ} (hK : 0 < K) :
    2 * K ^ 4 ≤ 2 ^ gsHashDim K ∧ 2 ^ gsHashDim K ≤ 4 * K ^ 4 := by
  have hK4_pos : 0 < K ^ 4 := pow_pos hK 4
  have hK4_ne : K ^ 4 ≠ 0 := Nat.pos_iff_ne_zero.mp hK4_pos
  have hpow_le : 2 ^ Nat.log 2 (K ^ 4) ≤ K ^ 4 := Nat.pow_log_le_self 2 hK4_ne
  have hlt_pow : K ^ 4 < 2 ^ (Nat.log 2 (K ^ 4) + 1) :=
    Nat.lt_pow_succ_log_self (by decide) (K ^ 4)
  constructor
  · have h1 : 2 ^ gsHashDim K = 2 * 2 ^ (Nat.log 2 (K ^ 4) + 1) := by
      unfold gsHashDim
      rw [show Nat.log 2 (K ^ 4) + 2 = (Nat.log 2 (K ^ 4) + 1) + 1 by omega, pow_succ]
      ring
    rw [h1]
    exact Nat.mul_le_mul_left 2 (Nat.le_of_lt hlt_pow)
  · have h2 : 2 ^ gsHashDim K = 4 * 2 ^ Nat.log 2 (K ^ 4) := by
      unfold gsHashDim
      rw [pow_add]
      ring
    rw [h2]
    exact Nat.mul_le_mul_left 4 hpow_le

/-- Concrete 2-message public-coin `AM` protocol for the Goldwasser–Sipser set lower-bound
promise problem (`|S| ≥ K` vs. `2 * |S| ≤ K`) over `𝔽₂ⁿ`, using `6` parallel affine `𝔽₂` hashes
on `4`-tuples in `S⁴`. -/
def setLowerBoundAM (n K : ℕ) : PublicCoinAM (Finset (Fin n → ZMod 2)) where
  Coins := Fin 6 → AffineHash (4 * n) (gsHashDim K)
  Proof := Fin 6 × (Fin 4 → Fin n → ZMod 2)
  verify := fun S hs w =>
    decide ((∀ j : Fin 4, w.2 j ∈ S) ∧
      (hs w.1).eval (flattenTupleEquiv 4 n w.2) = 0)

/-- **Goldwasser–Sipser (1986) Set Lower-Bound Protocol (Concrete Affine `𝔽₂` `AM`):**
Certifying `|S| ≥ K` versus `2 * |S| ≤ K` for subsets `S ⊆ 𝔽₂ⁿ` (`K > 0`) has an explicit
2-message public-coin `AM` protocol using concrete affine `𝔽₂` hashing with completeness `≥ 2 / 3`
and soundness `≤ 1 / 3`. -/
theorem goldwasser_sipser_set_lower_bound_protocol (n K : ℕ) (hK : 0 < K) :
    (setLowerBoundAM n K).DecidesPromise
      (fun S => K ≤ S.card) (fun S => 2 * S.card ≤ K) (2 / 3) (1 / 3) := by
  let F : PairwiseIndepFamily (AffineHash (4 * n) (gsHashDim K))
      (Fin 4 → Fin n → ZMod 2) (Fin (gsHashDim K) → ZMod 2) :=
    (affineHashFamily (4 * n) (gsHashDim K)).compEmb (flattenTupleEquiv 4 n).toEmbedding
  have hcardY : Fintype.card (Fin (gsHashDim K) → ZMod 2) = 2 ^ gsHashDim K := by
    simp [ZMod.card]
  obtain ⟨hlo, hhi⟩ := gsHashDim_bounds hK
  have hlo' : 2 * K ^ 4 ≤ Fintype.card (Fin (gsHashDim K) → ZMod 2) := by rwa [hcardY]
  have hhi' : Fintype.card (Fin (gsHashDim K) → ZMod 2) ≤ 4 * K ^ 4 := by rwa [hcardY]
  have hgap := goldwasser_sipser_amplified_gap F 0 hK hlo' hhi'
  have hprob_eq : ∀ S : Finset (Fin n → ZMod 2),
      (setLowerBoundAM n K).acceptProb S = parallelHitProb F.eval (powSet S 4) 0 6 := by
    intro S
    dsimp only [PublicCoinAM.acceptProb, PublicCoinAM.acceptingCoins, setLowerBoundAM,
      parallelHitProb, parallelHitCount]
    have hset :
        (Finset.univ.filter fun r : Fin 6 → AffineHash (4 * n) (gsHashDim K) =>
          ∃ w : Fin 6 × (Fin 4 → Fin n → ZMod 2),
            decide ((∀ j : Fin 4, w.2 j ∈ S) ∧
              (r w.1).eval (flattenTupleEquiv 4 n w.2) = 0) = true) =
        (Finset.univ.filter fun hs : Fin 6 → AffineHash (4 * n) (gsHashDim K) =>
          ∃ i : Fin 6, ∃ xs ∈ powSet S 4, F.eval (hs i) xs = 0) := by
      ext hs
      simp only [F, PairwiseIndepFamily.compEmb, affineHashFamily, Equiv.coe_toEmbedding,
        powSet, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        Fintype.mem_piFinset]
      constructor
      · rintro ⟨⟨i, xs⟩, hmem, hev⟩
        exact ⟨i, xs, hmem, hev⟩
      · rintro ⟨i, xs, hmem, hev⟩
        exact ⟨⟨i, xs⟩, hmem, hev⟩
    rw [hset]
  refine ⟨fun S hS => ?_, fun S hS => ?_⟩
  · rw [hprob_eq S]
    exact hgap.1 S hS
  · rw [hprob_eq S]
    exact hgap.2 S hS

/-- Single-hash constant-gap version of the Goldwasser–Sipser set lower-bound protocol using one
affine `𝔽₂` hash `AffineHash n k` (`2 * K ≤ 2^k`). -/
def setLowerBoundSingleHashAM (n k : ℕ) : PublicCoinAM (Finset (Fin n → ZMod 2)) where
  Coins := AffineHash n k
  Proof := Fin n → ZMod 2
  verify := fun S h x => decide (x ∈ S ∧ h.eval x = 0)

/-- Single-hash Goldwasser–Sipser protocol achieves completeness `≥ (3 / 4) * (K / 2^k)` and
soundness `≤ (1 / 2) * (K / 2^k)` whenever `2 * K ≤ 2^k`. -/
theorem goldwasser_sipser_single_hash_protocol (n k K : ℕ) (hM : 2 * K ≤ 2 ^ k) :
    (setLowerBoundSingleHashAM n k).DecidesPromise
      (fun S => K ≤ S.card) (fun S => 2 * S.card ≤ K)
      ((3 / 4 : ℚ) * ((K : ℚ) / ((2 : ℚ) ^ k)))
      ((1 / 2 : ℚ) * ((K : ℚ) / ((2 : ℚ) ^ k))) := by
  have hcardY : Fintype.card (Fin k → ZMod 2) = 2 ^ k := by simp [ZMod.card]
  have hM' : 2 * K ≤ Fintype.card (Fin k → ZMod 2) := by rwa [hcardY]
  have hgap := goldwasser_sipser_constant_gap (affineHashFamily n k) 0 hM'
  have hprob_eq : ∀ S : Finset (Fin n → ZMod 2),
      (setLowerBoundSingleHashAM n k).acceptProb S =
        hitProb (affineHashFamily n k).eval S 0 := by
    intro S
    dsimp only [PublicCoinAM.acceptProb, PublicCoinAM.acceptingCoins, setLowerBoundSingleHashAM,
      hitProb, hitCount]
    have hset :
        (Finset.univ.filter fun r : AffineHash n k =>
          ∃ w : Fin n → ZMod 2, decide (w ∈ S ∧ r.eval w = 0) = true) =
        (Finset.univ.filter fun h : AffineHash n k =>
          ∃ x ∈ S, (affineHashFamily n k).eval h x = 0) := by
      ext h
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [affineHashFamily, Finset.mem_univ, true_and, decide_eq_true_eq]
    rw [hset]
  have hcardY_q : (Fintype.card (Fin k → ZMod 2) : ℚ) = (2 : ℚ) ^ k := by
    exact_mod_cast hcardY
  refine ⟨fun S hS => ?_, fun S hS => ?_⟩
  · rw [hprob_eq S]
    simpa [hcardY_q] using hgap.1 S hS
  · rw [hprob_eq S]
    simpa [hcardY_q] using hgap.2.1 S hS

/-- Binary bit-vector encoding `a ↦ (bit_0(a), …, bit_{n-1}(a))` in `𝔽₂ⁿ`. -/
def natToBits (n : ℕ) (a : ℕ) : Fin n → ZMod 2 :=
  fun i => if a.testBit i.val then 1 else 0

private lemma natToBits_inj {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (heq : natToBits n a = natToBits n b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · have hi := congrFun heq ⟨k, hk⟩
    simp only [natToBits] at hi
    cases hta : a.testBit k <;> cases htb : b.testBit k
    · rfl
    · simp [hta, htb] at hi
    · simp [hta, htb] at hi
    · rfl
  · have hle : n ≤ k := Nat.le_of_not_lt hk
    have hpow : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hle
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha hpow),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb hpow)]

/-- Canonical binary embedding of any finite type `R` into `𝔽₂ⁿ` with
`n = Nat.log 2 |R| + 1`. -/
noncomputable def fintypeBitEmbedding (R : Type*) [Fintype R] :
    R ↪ (Fin (Nat.log 2 (Fintype.card R) + 1) → ZMod 2) where
  toFun r := natToBits (Nat.log 2 (Fintype.card R) + 1) (Fintype.equivFin R r).val
  inj' r₁ r₂ h := by
    have hlt : Fintype.card R < 2 ^ (Nat.log 2 (Fintype.card R) + 1) :=
      Nat.lt_pow_succ_log_self (by decide) (Fintype.card R)
    have h1 : (Fintype.equivFin R r₁).val < 2 ^ (Nat.log 2 (Fintype.card R) + 1) :=
      lt_trans (Fintype.equivFin R r₁).isLt hlt
    have h2 : (Fintype.equivFin R r₂).val < 2 ^ (Nat.log 2 (Fintype.card R) + 1) :=
      lt_trans (Fintype.equivFin R r₂).isLt hlt
    have hval := natToBits_inj h1 h2 h
    exact (Fintype.equivFin R).injective (Fin.ext hval)

/-- Embedding `4`-tuples of `R` into `𝔽₂^(4 * n)` where `n = Nat.log 2 |R| + 1`. -/
noncomputable def fintypeTuple4Embedding (R : Type*) [Fintype R] :
    (Fin 4 → R) ↪ (Fin (4 * (Nat.log 2 (Fintype.card R) + 1)) → ZMod 2) where
  toFun rs := flattenTupleEquiv 4 (Nat.log 2 (Fintype.card R) + 1)
    (fun j => fintypeBitEmbedding R (rs j))
  inj' rs₁ rs₂ h := by
    have h1 := (flattenTupleEquiv 4 (Nat.log 2 (Fintype.card R) + 1)).injective h
    ext j
    exact (fintypeBitEmbedding R).injective (congrFun h1 j)

/-- Public-coin `AM` set lower-bound protocol for an NP-certifiable family `C` at size threshold
`K`: Arthur sends `6` independent affine `𝔽₂` hashes; Merlin sends an index `i : Fin 6`, four
elements `rs : Fin 4 → C.R`, and four membership certificates `ms : Fin 4 → C.M` certifying
`rs ∈ (C.set x)⁴` and `(hs i) (encode rs) = 0`. -/
noncomputable def setLowerBoundNPAM {X : Type*} (C : NPCertifiableSet X) (K : ℕ) :
    PublicCoinAM X where
  Coins := Fin 6 → AffineHash (4 * (Nat.log 2 (Fintype.card C.R) + 1)) (gsHashDim K)
  Proof := Fin 6 × (Fin 4 → C.R) × (Fin 4 → C.M)
  verify := fun x hs w =>
    decide ((∀ j : Fin 4, C.certify x (w.2.1 j) (w.2.2 j) = true) ∧
      (hs w.1).eval (fintypeTuple4Embedding C.R w.2.1) = 0)

/-- **Goldwasser–Sipser (1986) Set Lower-Bound Protocol for NP-Certifiable Sets:**
For any `NPCertifiableSet C` and any positive threshold `K > 0` (potentially `K ≪ |C.R|`),
certifying `|C.set x| ≥ K` on YES instances versus `2 * |C.set x| ≤ K` on NO instances reduces
to the 2-message public-coin `AM` protocol `setLowerBoundNPAM C K` with completeness `≥ 2 / 3`
and soundness `≤ 1 / 3`. -/
theorem set_lower_bound_np_certifiable_in_am {X : Type*} (C : NPCertifiableSet X)
    (Yes No : X → Prop) {K : ℕ} (hK : 0 < K)
    (hYes : ∀ x, Yes x → K ≤ (C.set x).card)
    (hNo : ∀ x, No x → 2 * (C.set x).card ≤ K) :
    (setLowerBoundNPAM C K).DecidesPromise Yes No (2 / 3) (1 / 3) := by
  let n := Nat.log 2 (Fintype.card C.R) + 1
  let F : PairwiseIndepFamily (AffineHash (4 * n) (gsHashDim K))
      (Fin 4 → C.R) (Fin (gsHashDim K) → ZMod 2) :=
    (affineHashFamily (4 * n) (gsHashDim K)).compEmb (fintypeTuple4Embedding C.R)
  have hcardY : Fintype.card (Fin (gsHashDim K) → ZMod 2) = 2 ^ gsHashDim K := by
    simp [ZMod.card]
  obtain ⟨hlo, hhi⟩ := gsHashDim_bounds hK
  have hlo' : 2 * K ^ 4 ≤ Fintype.card (Fin (gsHashDim K) → ZMod 2) := by rwa [hcardY]
  have hhi' : Fintype.card (Fin (gsHashDim K) → ZMod 2) ≤ 4 * K ^ 4 := by rwa [hcardY]
  have hgap := goldwasser_sipser_amplified_gap F 0 hK hlo' hhi'
  have hprob_eq : ∀ x : X,
      (setLowerBoundNPAM C K).acceptProb x =
        parallelHitProb F.eval (powSet (C.set x) 4) 0 6 := by
    intro x
    dsimp only [PublicCoinAM.acceptProb, PublicCoinAM.acceptingCoins, setLowerBoundNPAM,
      parallelHitProb, parallelHitCount]
    have hset :
        (Finset.univ.filter fun r : Fin 6 → AffineHash (4 * n) (gsHashDim K) =>
          ∃ w : Fin 6 × (Fin 4 → C.R) × (Fin 4 → C.M),
            decide ((∀ j : Fin 4, C.certify x (w.2.1 j) (w.2.2 j) = true) ∧
              (r w.1).eval (fintypeTuple4Embedding C.R w.2.1) = 0) = true) =
        (Finset.univ.filter fun hs : Fin 6 → AffineHash (4 * n) (gsHashDim K) =>
          ∃ i : Fin 6, ∃ rs ∈ powSet (C.set x) 4, F.eval (hs i) rs = 0) := by
      ext hs
      simp only [F, PairwiseIndepFamily.compEmb, affineHashFamily, powSet,
        NPCertifiableSet.set, Finset.mem_filter, Finset.mem_univ,
        true_and, decide_eq_true_eq, Fintype.mem_piFinset]
      constructor
      · rintro ⟨⟨i, rs, ms⟩, hacc, hev⟩
        exact ⟨i, rs, fun j => ⟨ms j, hacc j⟩, hev⟩
      · rintro ⟨i, rs, hmem, hev⟩
        have hex : ∀ j : Fin 4, ∃ m : C.M, C.certify x (rs j) m = true := hmem
        choose ms hms using hex
        exact ⟨⟨i, rs, ms⟩, hms, hev⟩
    rw [hset]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [hprob_eq x]
    exact hgap.1 (C.set x) (hYes x hx)
  · rw [hprob_eq x]
    exact hgap.2 (C.set x) (hNo x hx)

/-! ### Genuine `r`-Blind 1-Round Private-Coin `IP[2]` & Graph Non-Isomorphism (`GNI`) -/

/-- A genuine 1-round (2-message) **private-coin** interactive proof (`IP[2]`) on input space `X`:
1. The verifier samples private coins `r : R` uniformly and sends `query x r : Q` to the prover
   (hiding `r` from the prover).
2. The prover is an `r`-blind strategy `prover : Q → A` whose reply depends *only* on `query x r`.
3. The verifier deterministically checks `verify x r (prover (query x r))`.
(Abstract finite-domain, non-uniform protocol model; see module docstring for scope.) -/
structure PrivateCoinIP2 (X : Type*) where
  /-- Private coin space sampled uniformly by the verifier (hidden from the prover). -/
  R : Type
  /-- Verifier query space sent to the prover. -/
  Q : Type
  /-- Prover answer space sent back to the verifier. -/
  A : Type
  [fintypeR : Fintype R]
  [nonemptyR : Nonempty R]
  /-- Query function computed from input and private coins. -/
  query : X → R → Q
  /-- Verifier acceptance predicate given `(input, private coins, prover answer)`. -/
  verify : X → R → A → Bool

attribute [instance] PrivateCoinIP2.fintypeR PrivateCoinIP2.nonemptyR

/-- Exact rational acceptance probability `Pr_r[verify x r (prover (query x r)) = true]` of an
`r`-blind prover strategy `prover : P.Q → P.A` on input `x`. -/
def PrivateCoinIP2.acceptProbFor {X : Type*} (P : PrivateCoinIP2 X) (x : X)
    (prover : P.Q → P.A) : ℚ :=
  ((Finset.univ.filter fun r : P.R => P.verify x r (prover (P.query x r)) = true).card : ℚ) /
    (Fintype.card P.R : ℚ)

/-- `P` decides `(Yes, No)` as a genuine private-coin `IP[2]` with completeness `≥ c` (for some
`r`-blind prover) and soundness `≤ s` (against *every* `r`-blind prover `Q → A`). -/
def PrivateCoinIP2.DecidesPromise {X : Type*} (P : PrivateCoinIP2 X)
    (Yes No : X → Prop) (c s : ℚ) : Prop :=
  (∀ x, Yes x → ∃ prover : P.Q → P.A, c ≤ P.acceptProbFor x prover) ∧
  (∀ x, No x → ∀ prover : P.Q → P.A, P.acceptProbFor x prover ≤ s)

/-- `P` decides the language `L` as a genuine private-coin `IP[2]` with thresholds `(c, s)`. -/
def PrivateCoinIP2.Decides {X : Type*} (P : PrivateCoinIP2 X)
    (L : X → Prop) (c s : ℚ) : Prop :=
  P.DecidesPromise L (fun x => ¬ L x) c s

/-- Left action of `Equiv.Perm (Fin n)` on `SimpleGraph (Fin n)` by relabeling vertices:
`(permuteGraph π G).Adj u v ↔ G.Adj (π⁻¹ u) (π⁻¹ v)`. -/
def permuteGraph {n : ℕ} (π : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) :
    SimpleGraph (Fin n) where
  Adj u v := G.Adj (π.symm u) (π.symm v)
  symm := ⟨fun _ _ h => G.symm.symm _ _ h⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩

lemma permuteGraph_one {n : ℕ} (G : SimpleGraph (Fin n)) :
    permuteGraph 1 G = G := by
  ext u v
  rfl

lemma permuteGraph_mul {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) :
    permuteGraph π₁ (permuteGraph π₂ G) = permuteGraph (π₁ * π₂) G := by
  ext u v
  rfl

lemma permuteGraph_inv_cancel {n : ℕ} (π : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) :
    permuteGraph π⁻¹ (permuteGraph π G) = G := by
  rw [permuteGraph_mul, inv_mul_cancel, permuteGraph_one]

lemma permuteGraph_cancel_inv {n : ℕ} (π : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) :
    permuteGraph π (permuteGraph π⁻¹ G) = G := by
  rw [permuteGraph_mul, mul_inv_cancel, permuteGraph_one]

/-- Two `n`-vertex simple graphs are isomorphic iff one is a vertex permutation of the other. -/
lemma iso_iff_exists_permuteGraph {n : ℕ} (G H : SimpleGraph (Fin n)) :
    Nonempty (G ≃g H) ↔ ∃ π : Equiv.Perm (Fin n), permuteGraph π G = H := by
  constructor
  · rintro ⟨φ⟩
    refine ⟨φ.toEquiv, ?_⟩
    ext u v
    change G.Adj (φ.symm u) (φ.symm v) ↔ H.Adj u v
    have h := φ.map_rel_iff (a := φ.symm u) (b := φ.symm v)
    simpa using h.symm
  · rintro ⟨π, rfl⟩
    exact ⟨{
      toEquiv := π
      map_rel_iff' := by
        intro a b
        change G.Adj (π.symm (π a)) (π.symm (π b)) ↔ G.Adj a b
        simp
    }⟩

/-- **Graph Non-Isomorphism (`GNI`)** on pairs of `n`-vertex simple graphs. -/
def GNI (n : ℕ) (p : SimpleGraph (Fin n) × SimpleGraph (Fin n)) : Prop :=
  ¬ Nonempty (p.1 ≃g p.2)

/-- Textbook 1-round **private-coin `IP[2]` protocol for Graph Non-Isomorphism**:
the verifier flips a private bit `b : Bool` and a private random permutation
`π : Equiv.Perm (Fin n)`, sends `permuteGraph π (if b then G₁ else G₀)` to the prover,
and accepts iff the prover's reply `a : Bool` equals `b`. -/
def gniPrivateIP2 (n : ℕ) :
    PrivateCoinIP2 (SimpleGraph (Fin n) × SimpleGraph (Fin n)) where
  R := Bool × Equiv.Perm (Fin n)
  Q := SimpleGraph (Fin n)
  A := Bool
  query := fun p r => permuteGraph r.2 (if r.1 then p.2 else p.1)
  verify := fun _ r a => decide (a = r.1)

/-- **GNI Private-Coin Completeness (`1`):**
When `G₀ ≇ G₁`, there exists an `r`-blind prover `Q → Bool` winning with probability `1`. -/
theorem gni_private_coin_completeness (n : ℕ)
    (p : SimpleGraph (Fin n) × SimpleGraph (Fin n)) (h : GNI n p) :
    ∃ prover : (gniPrivateIP2 n).Q → (gniPrivateIP2 n).A,
      (gniPrivateIP2 n).acceptProbFor p prover = 1 := by
  let prover : SimpleGraph (Fin n) → Bool :=
    fun H => @decide (∃ π : Equiv.Perm (Fin n), permuteGraph π p.2 = H) (Classical.propDecidable _)
  refine ⟨prover, ?_⟩
  dsimp only [PrivateCoinIP2.acceptProbFor, gniPrivateIP2]
  have hall : (Finset.univ.filter fun r : Bool × Equiv.Perm (Fin n) =>
      decide (prover (permuteGraph r.2 (if r.1 then p.2 else p.1)) = r.1) = true) =
      Finset.univ := by
    ext ⟨b, π⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, iff_true]
    cases b with
    | true =>
        simp only [↓reduceIte, prover, decide_eq_true_eq]
        exact ⟨π, rfl⟩
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, prover, decide_eq_false_iff_not]
        rintro ⟨π', hπ'⟩
        apply h
        rw [iso_iff_exists_permuteGraph]
        refine ⟨π'⁻¹ * π, ?_⟩
        rw [← permuteGraph_mul, ← hπ', permuteGraph_inv_cancel]
  rw [hall, Finset.card_univ]
  have hne : (Fintype.card (Bool × Equiv.Perm (Fin n)) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact div_self hne

/-- **GNI Private-Coin Exact Soundness (`1 / 2`):**
When `G₀ ≅ G₁`, *every* `r`-blind prover strategy `prover : SimpleGraph (Fin n) → Bool`
achieves acceptance probability **exactly `1 / 2`**. -/
theorem gni_private_coin_soundness (n : ℕ)
    (p : SimpleGraph (Fin n) × SimpleGraph (Fin n)) (h : ¬ GNI n p)
    (prover : (gniPrivateIP2 n).Q → (gniPrivateIP2 n).A) :
    (gniPrivateIP2 n).acceptProbFor p prover = 1 / 2 := by
  dsimp only [PrivateCoinIP2.acceptProbFor, gniPrivateIP2] at prover ⊢
  have hiso : Nonempty (p.1 ≃g p.2) := Classical.not_not.mp h
  obtain ⟨ψ, hψ⟩ := (iso_iff_exists_permuteGraph p.1 p.2).mp hiso
  let swap : Bool × Equiv.Perm (Fin n) ≃ Bool × Equiv.Perm (Fin n) :=
    { toFun := fun r => (!r.1, if r.1 then r.2 * ψ else r.2 * ψ⁻¹)
      invFun := fun r => (!r.1, if r.1 then r.2 * ψ else r.2 * ψ⁻¹)
      left_inv := fun ⟨b, π⟩ => by cases b <;> simp [mul_assoc]
      right_inv := fun ⟨b, π⟩ => by cases b <;> simp [mul_assoc] }
  have hquery_swap : ∀ r : Bool × Equiv.Perm (Fin n),
      permuteGraph (swap r).2 (if (swap r).1 then p.2 else p.1) =
        permuteGraph r.2 (if r.1 then p.2 else p.1) := by
    rintro ⟨b, π⟩
    cases b with
    | true =>
        simp only [swap, Equiv.coe_fn_mk, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [← permuteGraph_mul, hψ]
    | false =>
        simp only [swap, Equiv.coe_fn_mk, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
        rw [← permuteGraph_mul, ← hψ, permuteGraph_inv_cancel]
  let acc := Finset.univ.filter fun r : Bool × Equiv.Perm (Fin n) =>
    decide (prover (permuteGraph r.2 (if r.1 then p.2 else p.1)) = r.1) = true
  let rej := Finset.univ.filter fun r : Bool × Equiv.Perm (Fin n) =>
    ¬ decide (prover (permuteGraph r.2 (if r.1 then p.2 else p.1)) = r.1) = true
  have hcard_eq : acc.card = rej.card := by
    refine Finset.card_bij (fun r _ => swap r) ?_ ?_ ?_
    · intro r hr
      simp only [acc, rej, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hr ⊢
      rw [hquery_swap r, hr]
      cases hb : r.1 <;> simp [swap, hb]
    · intro r₁ _ r₂ _ heq
      exact swap.injective heq
    · intro r hr
      refine ⟨swap r, ?_, swap.apply_symm_apply r⟩
      simp only [acc, rej, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hr ⊢
      rw [hquery_swap r]
      cases hb : r.1 <;> cases hp : prover (permuteGraph r.2 (if r.1 then p.2 else p.1)) <;>
        simp_all [swap]
  have hsum : acc.card + rej.card = Fintype.card (Bool × Equiv.Perm (Fin n)) := by
    simpa [acc, rej] using
      card_filter_add_not (Finset.univ : Finset (Bool × Equiv.Perm (Fin n)))
        (fun r : Bool × Equiv.Perm (Fin n) =>
          decide (prover (permuteGraph r.2 (if r.1 then p.2 else p.1)) = r.1) = true)
  have h2 : 2 * acc.card = Fintype.card (Bool × Equiv.Perm (Fin n)) := by omega
  have hR_pos : (0 : ℚ) < (Fintype.card (Bool × Equiv.Perm (Fin n)) : ℚ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have h2q : 2 * (acc.card : ℚ) = (Fintype.card (Bool × Equiv.Perm (Fin n)) : ℚ) := by
    exact_mod_cast h2
  change (acc.card : ℚ) / (Fintype.card (Bool × Equiv.Perm (Fin n)) : ℚ) = 1 / 2
  rw [div_eq_div_iff (ne_of_gt hR_pos) (by norm_num : (2 : ℚ) ≠ 0)]
  linarith

/-- **Graph Non-Isomorphism lies in Genuine Private-Coin `IP[2]`** with completeness `1` and
exact soundness `1 / 2` against all `r`-blind provers. -/
theorem gni_private_coin_ip2 (n : ℕ) :
    (gniPrivateIP2 n).Decides (GNI n) 1 (1 / 2) :=
  ⟨fun p hp => by
     obtain ⟨prover, h1⟩ := gni_private_coin_completeness n p hp
     exact ⟨prover, le_of_eq h1.symm⟩,
   fun p hp prover => le_of_eq (gni_private_coin_soundness n p hp prover)⟩

/-! ### Orbit-Stabilizer Counting & Goldwasser–Sipser Public-Coin `AM` for `GNI` -/

/-- The orbit-stabilizer pair set `{(H, σ) | H ≅ G ∧ σ ∈ Aut(H)}` for an `n`-vertex graph `G`. -/
noncomputable def orbitAutSet {n : ℕ} (G : SimpleGraph (Fin n)) :
    Finset (SimpleGraph (Fin n) × Equiv.Perm (Fin n)) :=
  @Finset.filter _
    (fun p : SimpleGraph (Fin n) × Equiv.Perm (Fin n) =>
      (∃ π : Equiv.Perm (Fin n), permuteGraph π G = p.1) ∧ permuteGraph p.2 p.1 = p.1)
    (Classical.decPred _) Finset.univ

private noncomputable def orbitRep {n : ℕ} (G H : SimpleGraph (Fin n))
    (h : ∃ π : Equiv.Perm (Fin n), permuteGraph π G = H) : Equiv.Perm (Fin n) :=
  Classical.choose h

private lemma orbitRep_spec {n : ℕ} (G H : SimpleGraph (Fin n))
    (h : ∃ π : Equiv.Perm (Fin n), permuteGraph π G = H) :
    permuteGraph (orbitRep G H h) G = H :=
  Classical.choose_spec h

/-- **Exact Orbit-Stabilizer Counting (`|{(H, σ) | H ≅ G ∧ σ ∈ Aut(H)}| = n!`):**
Proved directly via the explicit bijection `(H, σ) ↦ σ * rep(H)` onto `Equiv.Perm (Fin n)`. -/
theorem card_orbitAutSet {n : ℕ} (G : SimpleGraph (Fin n)) :
    (orbitAutSet G).card = Nat.factorial n := by
  let P : SimpleGraph (Fin n) × Equiv.Perm (Fin n) → Prop :=
    fun p => (∃ π : Equiv.Perm (Fin n), permuteGraph π G = p.1) ∧ permuteGraph p.2 p.1 = p.1
  let _ : DecidablePred P := Classical.decPred P
  let Φ : {p : SimpleGraph (Fin n) × Equiv.Perm (Fin n) // P p} ≃ Equiv.Perm (Fin n) :=
    { toFun := fun ⟨⟨H, σ⟩, h⟩ => σ * orbitRep G H h.1
      invFun := fun τ =>
        let H := permuteGraph τ G
        let hOrb : ∃ π : Equiv.Perm (Fin n), permuteGraph π G = H := ⟨τ, rfl⟩
        let σ := τ * (orbitRep G H hOrb)⁻¹
        ⟨(H, σ), ⟨hOrb, by
          show permuteGraph (τ * (orbitRep G H hOrb)⁻¹) H = H
          rw [← permuteGraph_mul]
          have h1 : permuteGraph (orbitRep G H hOrb)⁻¹ H = G := by
            calc permuteGraph (orbitRep G H hOrb)⁻¹ H
                = permuteGraph (orbitRep G H hOrb)⁻¹ (permuteGraph (orbitRep G H hOrb) G) :=
                    congrArg (permuteGraph (orbitRep G H hOrb)⁻¹) (orbitRep_spec G H hOrb).symm
              _ = G := permuteGraph_inv_cancel _ _
          rw [h1]⟩⟩
      left_inv := by
        rintro ⟨⟨H, σ⟩, ⟨hOrb, hAut⟩⟩
        apply Subtype.ext
        dsimp only
        let τ := σ * orbitRep G H hOrb
        have hH : permuteGraph τ G = H := by
          change permuteGraph (σ * orbitRep G H hOrb) G = H
          rw [← permuteGraph_mul, orbitRep_spec G H hOrb, hAut]
        have hrep : ∀ (H' : SimpleGraph (Fin n)) (_ : H' = H)
            (h' : ∃ π : Equiv.Perm (Fin n), permuteGraph π G = H'),
            orbitRep G H' h' = orbitRep G H hOrb := by
          rintro _ rfl _
          rfl
        have hσ : τ * (orbitRep G (permuteGraph τ G) ⟨τ, rfl⟩)⁻¹ = σ := by
          rw [hrep (permuteGraph τ G) hH ⟨τ, rfl⟩]
          exact mul_inv_cancel_right σ (orbitRep G H hOrb)
        exact Prod.ext hH hσ
      right_inv := by
        intro τ
        dsimp only
        exact inv_mul_cancel_right τ _ }
  have hcard : (orbitAutSet G).card = Fintype.card {p // P p} := by
    rw [Fintype.card_subtype]
    rfl
  rw [hcard, Fintype.card_congr Φ, Fintype.card_perm, Fintype.card_fin]

/-- NP-certifiable Goldwasser–Sipser set family for Graph Non-Isomorphism:
`gniSet (G₀, G₁) = {(H, σ) | (H ≅ G₀ ∨ H ≅ G₁) ∧ σ ∈ Aut(H)}`. -/
noncomputable def gniNPCert (n : ℕ) :
    NPCertifiableSet (SimpleGraph (Fin n) × SimpleGraph (Fin n)) where
  R := SimpleGraph (Fin n) × Equiv.Perm (Fin n)
  M := Bool × Equiv.Perm (Fin n)
  fintypeR := inferInstance
  nonemptyR := ⟨(⊥, 1)⟩
  decidableEqR := Classical.decEq _
  fintypeM := inferInstance
  certify := fun p r m =>
    @decide (permuteGraph m.2 (if m.1 then p.2 else p.1) = r.1 ∧ permuteGraph r.2 r.1 = r.1)
      (Classical.propDecidable _)

private lemma gniNPCert_set_card_eq_union {n : ℕ}
    [DecidableEq (SimpleGraph (Fin n) × Equiv.Perm (Fin n))]
    (p : SimpleGraph (Fin n) × SimpleGraph (Fin n)) :
    ((gniNPCert n).set p).card = (orbitAutSet p.1 ∪ orbitAutSet p.2).card := by
  dsimp only [NPCertifiableSet.set, gniNPCert]
  refine congrArg Finset.card ?_
  ext ⟨H, σ⟩
  simp only [orbitAutSet, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨b, π⟩, h1, h2⟩
    cases b with
    | false => exact Or.inl ⟨⟨π, h1⟩, h2⟩
    | true => exact Or.inr ⟨⟨π, h1⟩, h2⟩
  · rintro (⟨⟨π, h1⟩, h2⟩ | ⟨⟨π, h1⟩, h2⟩)
    · exact ⟨(false, π), h1, h2⟩
    · exact ⟨(true, π), h1, h2⟩

/-- When `G₀ ≇ G₁`, the orbit-automorphism sets are disjoint and `|gniSet (G₀, G₁)| = 2 * n!`. -/
theorem gniNPCert_card_of_not_iso {n : ℕ}
    (p : SimpleGraph (Fin n) × SimpleGraph (Fin n)) (h : GNI n p) :
    ((gniNPCert n).set p).card = 2 * Nat.factorial n := by
  let _ : DecidableEq (SimpleGraph (Fin n) × Equiv.Perm (Fin n)) := Classical.decEq _
  rw [gniNPCert_set_card_eq_union]
  have hdisj : Disjoint (orbitAutSet p.1) (orbitAutSet p.2) := by
    rw [Finset.disjoint_left]
    intro ⟨H, σ⟩ h1 h2
    simp only [orbitAutSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨π₁, hπ₁⟩ := h1.1
    obtain ⟨π₂, hπ₂⟩ := h2.1
    apply h
    rw [iso_iff_exists_permuteGraph]
    refine ⟨π₂⁻¹ * π₁, ?_⟩
    rw [← permuteGraph_mul, hπ₁, ← hπ₂, permuteGraph_inv_cancel]
  rw [Finset.card_union_of_disjoint hdisj, card_orbitAutSet, card_orbitAutSet, two_mul]

/-- When `G₀ ≅ G₁`, the orbit-automorphism sets coincide and `|gniSet (G₀, G₁)| = n!`. -/
theorem gniNPCert_card_of_iso {n : ℕ}
    (p : SimpleGraph (Fin n) × SimpleGraph (Fin n)) (h : ¬ GNI n p) :
    ((gniNPCert n).set p).card = Nat.factorial n := by
  let _ : DecidableEq (SimpleGraph (Fin n) × Equiv.Perm (Fin n)) := Classical.decEq _
  have hiso : Nonempty (p.1 ≃g p.2) := Classical.not_not.mp h
  obtain ⟨ψ, hψ⟩ := (iso_iff_exists_permuteGraph p.1 p.2).mp hiso
  have heq : orbitAutSet p.1 = orbitAutSet p.2 := by
    ext ⟨H, σ⟩
    simp only [orbitAutSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨π, hπ⟩, hAut⟩
      refine ⟨⟨π * ψ⁻¹, ?_⟩, hAut⟩
      rw [← permuteGraph_mul, ← hψ, permuteGraph_inv_cancel, hπ]
    · rintro ⟨⟨π, hπ⟩, hAut⟩
      refine ⟨⟨π * ψ, ?_⟩, hAut⟩
      rw [← permuteGraph_mul, hψ, hπ]
  rw [gniNPCert_set_card_eq_union, heq, Finset.union_idempotent, card_orbitAutSet]

/-- **Goldwasser–Sipser (1986) 2-Message Public-Coin `AM` Protocol for Graph Non-Isomorphism:**
Instantiates `setLowerBoundNPAM` on `gniNPCert n` at threshold `K = 2 * n!`. -/
noncomputable def gniAM (n : ℕ) :
    PublicCoinAM (SimpleGraph (Fin n) × SimpleGraph (Fin n)) :=
  setLowerBoundNPAM (gniNPCert n) (2 * Nat.factorial n)

/-- **Crown-Jewel Goldwasser–Sipser (1986) Theorem (`GNI ∈ AM`):**
Graph Non-Isomorphism on `n`-vertex simple graphs is decided by the explicit 2-message public-coin
protocol `gniAM n` (using concrete affine `𝔽₂` hashing on `4`-tuples of `(H, σ)` pairs) with
completeness `≥ 2 / 3` and soundness `≤ 1 / 3`. -/
theorem gni_in_am (n : ℕ) :
    (gniAM n).Decides (GNI n) (2 / 3) (1 / 3) := by
  have hK : 0 < 2 * Nat.factorial n := Nat.mul_pos (by decide) (Nat.factorial_pos n)
  exact set_lower_bound_np_certifiable_in_am (gniNPCert n) (GNI n) (fun p => ¬ GNI n p) hK
    (fun p hp => le_of_eq (gniNPCert_card_of_not_iso p hp).symm)
    (fun p hp => le_of_eq (by rw [gniNPCert_card_of_iso p hp]))

/-- Corollary: `GNI n` belongs to `InAM`. -/
theorem gni_mem_inAM (n : ℕ) : InAM (GNI n) :=
  ⟨gniAM n, gni_in_am n⟩

end SetLowerBoundAndGNI

/-! ## Section 3: Babai's `MA ⊆ AM` Collapse (Swapping Merlin and Arthur) -/

section BabaiMAtoAM

/-- An abstract finite-domain (non-uniform) 2-message Merlin–Arthur (`MA`) protocol on input
space `X`: Merlin first sends a witness `w : Proof`, then Arthur samples random coins `r : Coins`
and deterministically checks `verify x w r`. (No uniform polynomial-time TM bound is imposed here;
see module docstring for scope.) -/
structure MAProtocol (X : Type*) where
  /-- Witness space sent first by Merlin. -/
  Proof : Type
  /-- Random coin space sampled afterward by Arthur. -/
  Coins : Type
  [fintypeProof : Fintype Proof]
  [fintypeCoins : Fintype Coins]
  [nonemptyCoins : Nonempty Coins]
  /-- Deterministic verifier predicate. -/
  verify : X → Proof → Coins → Bool

attribute [instance] MAProtocol.fintypeProof MAProtocol.fintypeCoins MAProtocol.nonemptyCoins

/-- Exact rational acceptance probability of Arthur for a fixed Merlin witness `w`. -/
def MAProtocol.acceptProbFor {X : Type*} (P : MAProtocol X) (x : X) (w : P.Proof) : ℚ :=
  ((Finset.univ.filter fun r : P.Coins => P.verify x w r = true).card : ℚ) /
    (Fintype.card P.Coins : ℚ)

/-- `P` decides the promise problem `(Yes, No)` in `MA` with completeness `≥ c` and
soundness `≤ s`. -/
def MAProtocol.DecidesPromise {X : Type*} (P : MAProtocol X)
    (Yes No : X → Prop) (c s : ℚ) : Prop :=
  (∀ x, Yes x → ∃ w : P.Proof, c ≤ P.acceptProbFor x w) ∧
  (∀ x, No x → ∀ w : P.Proof, P.acceptProbFor x w ≤ s)

/-- `P` decides the language `L` in `MA` with completeness `≥ c` and soundness `≤ s`. -/
def MAProtocol.Decides {X : Type*} (P : MAProtocol X) (L : X → Prop) (c s : ℚ) : Prop :=
  P.DecidesPromise L (fun x => ¬ L x) c s

/-- Abstract finite-domain (non-uniform) Merlin–Arthur predicate `InMA` with `(2/3, 1/3)`
acceptance thresholds. -/
def InMA {X : Type*} (L : X → Prop) : Prop :=
  ∃ P : MAProtocol X, P.Decides L (2 / 3) (1 / 3)

/-- Elementary exponential majority-amplification tail bound in `ℕ`:
if `good : α → Bool` holds on at least `2 / 3` of `α`, then among all `(2 * t + 1)`-tuples
`rs : Fin (2 * t + 1) → α`, the number of tuples where `good` fails on at least `t + 1`
coordinates satisfies `badCount * 9^t ≤ 8^t * |α|^(2 * t + 1)`. -/
theorem majority_error_bound {α : Type*} [Fintype α] (good : α → Bool)
    (hgood : 2 * Fintype.card α ≤ 3 * (Finset.univ.filter fun a => good a = true).card)
    (t : ℕ) :
    (Finset.univ.filter fun rs : Fin (2 * t + 1) → α =>
        t + 1 ≤ (Finset.univ.filter fun j : Fin (2 * t + 1) => good (rs j) = false).card).card *
      9 ^ t ≤ 8 ^ t * (Fintype.card α) ^ (2 * t + 1) := by
  let _ : DecidableEq α := Classical.decEq α
  let k := 2 * t + 1
  let badTuples := Finset.univ.filter fun rs : Fin k → α =>
    t + 1 ≤ (Finset.univ.filter fun j : Fin k => good (rs j) = false).card
  let Sgood := Finset.univ.filter fun a : α => good a = true
  let Sbad := Finset.univ.filter fun a : α => good a = false
  let a := Sgood.card
  let b := Sbad.card
  let M := Fintype.card α
  have hdisj : Disjoint Sgood Sbad := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2
    rw [h1] at h2
    exact Bool.noConfusion h2
  have hunion : Sgood ∪ Sbad = Finset.univ := by
    ext x
    simp only [Sgood, Sbad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases good x <;> simp
  have hab : a + b = M := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ] at this
    exact this.symm
  have hb_le : 3 * b ≤ M := by
    change 2 * M ≤ 3 * a at hgood
    omega
  let w : α → ℕ := fun x => if good x = false then 2 else 1
  have hsum_w : ∑ x : α, w x = a + 2 * b := by
    have hsplit : ∑ x : α, w x = (∑ x ∈ Sgood, w x) + (∑ x ∈ Sbad, w x) := by
      rw [← Finset.sum_union hdisj, hunion]
    rw [hsplit]
    have h1 : ∑ x ∈ Sgood, w x = a := by
      calc ∑ x ∈ Sgood, w x = ∑ _x ∈ Sgood, (1 : ℕ) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            simp only [Sgood, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            simp [w, hx]
        _ = a := by simp [a]
    have h2 : ∑ x ∈ Sbad, w x = 2 * b := by
      calc ∑ x ∈ Sbad, w x = ∑ _x ∈ Sbad, (2 : ℕ) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            simp only [Sbad, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            simp [w, hx]
        _ = 2 * b := by simp [b, mul_comm]
    rw [h1, h2]
  have hprod_eq : ∀ rs : Fin k → α,
      (∏ j : Fin k, w (rs j)) =
        2 ^ (Finset.univ.filter fun j : Fin k => good (rs j) = false).card := by
    intro rs
    let Jbad := Finset.univ.filter fun j : Fin k => good (rs j) = false
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => good (rs j) = false)]
    have h1 : (∏ j ∈ Jbad, w (rs j)) = 2 ^ Jbad.card := by
      calc (∏ j ∈ Jbad, w (rs j)) = ∏ _j ∈ Jbad, (2 : ℕ) := by
            refine Finset.prod_congr rfl fun j hj => ?_
            simp only [Jbad, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            simp [w, hj]
        _ = 2 ^ Jbad.card := by simp
    have h2 : (∏ j ∈ Finset.univ.filter (fun j => ¬ good (rs j) = false), w (rs j)) = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp [w, hj]
    rw [h1, h2, mul_one]
  have htot : ∑ rs : Fin k → α,
      2 ^ (Finset.univ.filter fun j : Fin k => good (rs j) = false).card = (a + 2 * b) ^ k := by
    calc ∑ rs : Fin k → α,
          2 ^ (Finset.univ.filter fun j : Fin k => good (rs j) = false).card
        = ∑ rs : Fin k → α, ∏ j : Fin k, w (rs j) :=
            Finset.sum_congr rfl fun rs _ => (hprod_eq rs).symm
      _ = ∏ _j : Fin k, ∑ x : α, w x := (Fintype.prod_sum fun (_ : Fin k) x => w x).symm
      _ = (a + 2 * b) ^ k := by simp [hsum_w]
  have hlow : badTuples.card * 2 ^ (t + 1) ≤ (a + 2 * b) ^ k := by
    calc badTuples.card * 2 ^ (t + 1)
        = ∑ _rs ∈ badTuples, 2 ^ (t + 1) := by simp
      _ ≤ ∑ rs ∈ badTuples,
            2 ^ (Finset.univ.filter fun j : Fin k => good (rs j) = false).card := by
          refine Finset.sum_le_sum fun rs hrs => ?_
          simp only [badTuples, Finset.mem_filter, Finset.mem_univ, true_and] at hrs
          exact Nat.pow_le_pow_right (by decide) hrs
      _ ≤ ∑ rs : Fin k → α,
            2 ^ (Finset.univ.filter fun j : Fin k => good (rs j) = false).card :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = (a + 2 * b) ^ k := htot
  have h3ab : 3 * (a + 2 * b) ≤ 4 * M := by omega
  have hmul3 : badTuples.card * 2 ^ (t + 1) * 3 ^ k ≤ (4 * M) ^ k := by
    calc badTuples.card * 2 ^ (t + 1) * 3 ^ k
        ≤ (a + 2 * b) ^ k * 3 ^ k := Nat.mul_le_mul_right _ hlow
      _ = (3 * (a + 2 * b)) ^ k := by rw [mul_comm, ← mul_pow]
      _ ≤ (4 * M) ^ k := Nat.pow_le_pow_left h3ab k
  have h_lhs : badTuples.card * 2 ^ (t + 1) * 3 ^ k = (badTuples.card * 9 ^ t) * (6 * 2 ^ t) := by
    have h3k : (3 : ℕ) ^ k = 9 ^ t * 3 := by
      change (3 : ℕ) ^ (2 * t + 1) = 9 ^ t * 3
      rw [pow_succ, pow_mul]
      norm_num
    rw [h3k, pow_succ]
    ring
  have h_rhs : (4 * M) ^ k = (8 ^ t * M ^ k) * (4 * 2 ^ t) := by
    rw [mul_pow]
    have h4 : (4 : ℕ) ^ k = 8 ^ t * (4 * 2 ^ t) := by
      change (4 : ℕ) ^ (2 * t + 1) = 8 ^ t * (4 * 2 ^ t)
      rw [pow_succ, pow_mul, show (4 : ℕ) ^ 2 = 8 * 2 by decide, mul_pow]
      ring
    rw [h4]
    ring
  rw [h_lhs, h_rhs] at hmul3
  have hpos : 0 < 2 ^ t := Nat.pos_of_ne_zero (by positivity)
  have h64 : (badTuples.card * 9 ^ t) * (4 * 2 ^ t) ≤ (badTuples.card * 9 ^ t) * (6 * 2 ^ t) :=
    Nat.mul_le_mul_left _ (by omega)
  exact Nat.le_of_mul_le_mul_right (le_trans h64 hmul3) (by omega)

/-- Majority vote over `2 * t + 1` independent trials of `f : α → Bool`. -/
def majVote {α : Type*} (t : ℕ) (f : α → Bool) (rs : Fin (2 * t + 1) → α) : Bool :=
  decide (t + 1 ≤ (Finset.univ.filter fun j : Fin (2 * t + 1) => f (rs j) = true).card)

/-- Rational majority-amplification completeness: if `Pr[f = true] ≥ 2 / 3`, then
`Pr[majVote t f = true] ≥ 1 - (8 / 9)^t`. -/
theorem majVote_completeness {α : Type*} [Fintype α] [Nonempty α] (f : α → Bool) (t : ℕ)
    (hf : (2 / 3 : ℚ) ≤
      ((Finset.univ.filter fun a : α => f a = true).card : ℚ) / (Fintype.card α : ℚ)) :
    1 - (8 / 9 : ℚ) ^ t ≤
      ((Finset.univ.filter fun rs : Fin (2 * t + 1) → α => majVote t f rs = true).card : ℚ) /
        (Fintype.card (Fin (2 * t + 1) → α) : ℚ) := by
  have hα_pos : (0 : ℚ) < (Fintype.card α : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hgood_nat : 2 * Fintype.card α ≤ 3 * (Finset.univ.filter fun a => f a = true).card := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 3) hα_pos] at hf
    exact_mod_cast (by linarith :
      2 * (Fintype.card α : ℚ) ≤ 3 * ((Finset.univ.filter fun a => f a = true).card : ℚ))
  have hbound := majority_error_bound f hgood_nat t
  have hbad_eq :
      (Finset.univ.filter fun rs : Fin (2 * t + 1) → α => majVote t f rs = false) =
      (Finset.univ.filter fun rs : Fin (2 * t + 1) → α =>
        t + 1 ≤ (Finset.univ.filter fun j : Fin (2 * t + 1) => f (rs j) = false).card) := by
    ext rs
    simp only [majVote, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not]
    have hsplit :
        (Finset.univ.filter fun j : Fin (2 * t + 1) => f (rs j) = true).card +
        (Finset.univ.filter fun j : Fin (2 * t + 1) => f (rs j) = false).card = 2 * t + 1 := by
      have h := card_filter_add_not (Finset.univ : Finset (Fin (2 * t + 1)))
        (fun j : Fin (2 * t + 1) => f (rs j) = true)
      have hneg : (Finset.univ.filter fun j : Fin (2 * t + 1) => ¬ f (rs j) = true) =
          (Finset.univ.filter fun j : Fin (2 * t + 1) => f (rs j) = false) := by
        ext j; simp
      rw [hneg] at h
      simpa using h
    omega
  have hpart :
      (Finset.univ.filter fun rs : Fin (2 * t + 1) → α => majVote t f rs = true).card +
      (Finset.univ.filter fun rs : Fin (2 * t + 1) → α => majVote t f rs = false).card =
        Fintype.card (Fin (2 * t + 1) → α) := by
    have h := card_filter_add_not (Finset.univ : Finset (Fin (2 * t + 1) → α))
      (fun rs : Fin (2 * t + 1) → α => majVote t f rs = true)
    have hneg : (Finset.univ.filter fun rs : Fin (2 * t + 1) → α => ¬ majVote t f rs = true) =
        (Finset.univ.filter fun rs : Fin (2 * t + 1) → α => majVote t f rs = false) := by
      ext rs; simp
    rw [hneg] at h
    simpa using h
  have hcard_fun : Fintype.card (Fin (2 * t + 1) → α) = (Fintype.card α) ^ (2 * t + 1) := by
    simp
  have hbad_q :
      ((Finset.univ.filter fun rs : Fin (2 * t + 1) → α => majVote t f rs = false).card : ℚ) *
        (9 : ℚ) ^ t ≤ (8 : ℚ) ^ t * ((Fintype.card α : ℚ) ^ (2 * t + 1)) := by
    rw [hbad_eq]
    exact_mod_cast hbound
  have hden_pos : (0 : ℚ) < (Fintype.card (Fin (2 * t + 1) → α) : ℚ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have h9_pos : (0 : ℚ) < (9 : ℚ) ^ t := by positivity
  have hbad_prob :
      ((Finset.univ.filter fun rs : Fin (2 * t + 1) → α => majVote t f rs = false).card : ℚ) /
          (Fintype.card (Fin (2 * t + 1) → α) : ℚ) ≤ (8 / 9 : ℚ) ^ t := by
    rw [div_pow, div_le_div_iff₀ hden_pos h9_pos]
    rw [hcard_fun, Nat.cast_pow]
    linarith
  have hsum_one :
      ((Finset.univ.filter fun rs : Fin (2 * t + 1) → α => majVote t f rs = true).card : ℚ) /
          (Fintype.card (Fin (2 * t + 1) → α) : ℚ) +
      ((Finset.univ.filter fun rs : Fin (2 * t + 1) → α => majVote t f rs = false).card : ℚ) /
          (Fintype.card (Fin (2 * t + 1) → α) : ℚ) = 1 := by
    rw [← add_div]
    have hq :
        ((Finset.univ.filter fun rs : Fin (2 * t + 1) → α => majVote t f rs = true).card : ℚ) +
        ((Finset.univ.filter fun rs : Fin (2 * t + 1) → α => majVote t f rs = false).card : ℚ) =
          (Fintype.card (Fin (2 * t + 1) → α) : ℚ) := by
      exact_mod_cast hpart
    rw [hq, div_self (ne_of_gt hden_pos)]
  linarith

/-- Rational majority-amplification soundness: if `Pr[f = true] ≤ 1 / 3`, then
`Pr[majVote t f = true] ≤ (8 / 9)^t`. -/
theorem majVote_soundness {α : Type*} [Fintype α] [Nonempty α] (f : α → Bool) (t : ℕ)
    (hf : ((Finset.univ.filter fun a : α => f a = true).card : ℚ) / (Fintype.card α : ℚ) ≤
      (1 / 3 : ℚ)) :
    ((Finset.univ.filter fun rs : Fin (2 * t + 1) → α => majVote t f rs = true).card : ℚ) /
        (Fintype.card (Fin (2 * t + 1) → α) : ℚ) ≤ (8 / 9 : ℚ) ^ t := by
  have hα_pos : (0 : ℚ) < (Fintype.card α : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hf_nat : 3 * (Finset.univ.filter fun a => f a = true).card ≤ Fintype.card α := by
    rw [div_le_div_iff₀ hα_pos (by norm_num : (0 : ℚ) < 3)] at hf
    exact_mod_cast (by linarith :
      3 * ((Finset.univ.filter fun a => f a = true).card : ℚ) ≤ (Fintype.card α : ℚ))
  have hsplit :
      (Finset.univ.filter fun a : α => f a = true).card +
      (Finset.univ.filter fun a : α => (!f a) = true).card = Fintype.card α := by
    have h := card_filter_add_not (Finset.univ : Finset α) (fun a : α => f a = true)
    have hneg : (Finset.univ.filter fun a : α => ¬ f a = true) =
        (Finset.univ.filter fun a : α => (!f a) = true) := by
      ext a; cases f a <;> simp
    rw [hneg] at h
    simpa using h
  have hgood_neg : 2 * Fintype.card α ≤ 3 * (Finset.univ.filter fun a : α => (!f a) = true).card := by
    omega
  have hbound := majority_error_bound (fun a => !f a) hgood_neg t
  have heq_filter :
      (Finset.univ.filter fun rs : Fin (2 * t + 1) → α => majVote t f rs = true) =
      (Finset.univ.filter fun rs : Fin (2 * t + 1) → α =>
        t + 1 ≤ (Finset.univ.filter fun j : Fin (2 * t + 1) => (!f (rs j)) = false).card) := by
    ext rs
    simp only [majVote, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    have hinner : (Finset.univ.filter fun j : Fin (2 * t + 1) => f (rs j) = true) =
        (Finset.univ.filter fun j : Fin (2 * t + 1) => (!f (rs j)) = false) := by
      ext j; cases f (rs j) <;> simp
    rw [hinner]
  have hcard_fun : Fintype.card (Fin (2 * t + 1) → α) = (Fintype.card α) ^ (2 * t + 1) := by
    simp
  have hden_pos : (0 : ℚ) < (Fintype.card (Fin (2 * t + 1) → α) : ℚ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have h9_pos : (0 : ℚ) < (9 : ℚ) ^ t := by positivity
  have hbound_q :
      ((Finset.univ.filter fun rs : Fin (2 * t + 1) → α => majVote t f rs = true).card : ℚ) *
        (9 : ℚ) ^ t ≤ (8 : ℚ) ^ t * ((Fintype.card α : ℚ) ^ (2 * t + 1)) := by
    rw [heq_filter]
    exact_mod_cast hbound
  rw [div_pow, div_le_div_iff₀ hden_pos h9_pos, hcard_fun, Nat.cast_pow]
  linarith

/-- Amplification parameter `t(W) = 6 * (Nat.log 2 (3 * |W| + 3) + 1) = O(log |W|)` sufficient
to drive majority-voting error strictly below `1 / (3 * |W|)` and below `1 / 3`. -/
def maAmpParam (numWitnesses : ℕ) : ℕ :=
  6 * (Nat.log 2 (3 * numWitnesses + 3) + 1)

lemma maAmpParam_error_bound (numWitnesses : ℕ) :
    (3 * numWitnesses + 3) * 8 ^ maAmpParam numWitnesses < 9 ^ maAmpParam numWitnesses := by
  let m := Nat.log 2 (3 * numWitnesses + 3) + 1
  have hlt : 3 * numWitnesses + 3 < 2 ^ m :=
    Nat.lt_pow_succ_log_self (by decide) (3 * numWitnesses + 3)
  have h6 : 2 * 8 ^ 6 ≤ 9 ^ 6 := by norm_num
  have hpow : 2 ^ m * (8 ^ 6) ^ m ≤ (9 ^ 6) ^ m := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left h6 m
  have h8 : 8 ^ (6 * m) = (8 ^ 6) ^ m := pow_mul 8 6 m
  have h9 : 9 ^ (6 * m) = (9 ^ 6) ^ m := pow_mul 9 6 m
  change (3 * numWitnesses + 3) * 8 ^ (6 * m) < 9 ^ (6 * m)
  rw [h8, h9]
  have h8m_pos : 0 < (8 ^ 6) ^ m := by positivity
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt h8m_pos) hpow

/-- **Babai's `MA → AM` Transformation:**
Amplify Arthur's verification via `2 * t + 1` majority trials (with `t = maAmpParam |W|`), then
publish the `2 * t + 1` coin strings FIRST and let Merlin choose his witness `w` afterward. -/
def maToAM {X : Type*} (P : MAProtocol X) : PublicCoinAM X where
  Coins := Fin (2 * maAmpParam (Fintype.card P.Proof) + 1) → P.Coins
  Proof := P.Proof
  verify := fun x rs w => majVote (maAmpParam (Fintype.card P.Proof)) (P.verify x w) rs

/-- **Babai's `MA ⊆ AM` Collapse (Promise Problem Form):**
For any `MA` protocol `P` deciding `(Yes, No)` with completeness `≥ 2 / 3` and soundness `≤ 1 / 3`,
the quantifier-swapped public-coin protocol `maToAM P` decides `(Yes, No)` in `AM` with
completeness `≥ 2 / 3` and soundness `≤ 1 / 3`. -/
theorem ma_subset_am_promise {X : Type*} (P : MAProtocol X) (Yes No : X → Prop)
    (hP : P.DecidesPromise Yes No (2 / 3) (1 / 3)) :
    (maToAM P).DecidesPromise Yes No (2 / 3) (1 / 3) := by
  let t := maAmpParam (Fintype.card P.Proof)
  have herr_nat : (3 * Fintype.card P.Proof + 3) * 8 ^ t < 9 ^ t :=
    maAmpParam_error_bound (Fintype.card P.Proof)
  have h9_pos : (0 : ℚ) < (9 : ℚ) ^ t := by positivity
  have h8_nonneg : (0 : ℚ) ≤ (8 : ℚ) ^ t := by positivity
  have hW_nonneg : (0 : ℚ) ≤ (Fintype.card P.Proof : ℚ) := Nat.cast_nonneg _
  have herr_q : (3 * (Fintype.card P.Proof : ℚ) + 3) * (8 : ℚ) ^ t < (9 : ℚ) ^ t := by
    exact_mod_cast herr_nat
  have hprod_nonneg : 0 ≤ 3 * (Fintype.card P.Proof : ℚ) * (8 : ℚ) ^ t := by positivity
  have h3_8_nonneg : 0 ≤ 3 * (8 : ℚ) ^ t := by positivity
  have hexpand : (3 * (Fintype.card P.Proof : ℚ) + 3) * (8 : ℚ) ^ t =
      3 * (Fintype.card P.Proof : ℚ) * (8 : ℚ) ^ t + 3 * (8 : ℚ) ^ t := by ring
  have hsingle_err : (8 / 9 : ℚ) ^ t ≤ (1 / 3 : ℚ) := by
    rw [div_pow, div_le_div_iff₀ h9_pos (by norm_num : (0 : ℚ) < 3)]
    linarith
  have hunion_err : (Fintype.card P.Proof : ℚ) * (8 / 9 : ℚ) ^ t ≤ (1 / 3 : ℚ) := by
    rw [div_pow, mul_div_assoc', div_le_div_iff₀ h9_pos (by norm_num : (0 : ℚ) < 3)]
    linarith
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · -- Completeness: fix an honest witness `w₀` for `x`.
    obtain ⟨w₀, hw₀⟩ := hP.1 x hx
    have hcomp := majVote_completeness (P.verify x w₀) t hw₀
    dsimp only [PublicCoinAM.acceptProb, PublicCoinAM.acceptingCoins, maToAM]
    have hsub :
        (Finset.univ.filter fun rs : Fin (2 * t + 1) → P.Coins =>
          majVote t (P.verify x w₀) rs = true) ⊆
        (Finset.univ.filter fun r : Fin (2 * t + 1) → P.Coins =>
          ∃ w : P.Proof, majVote t (P.verify x w) r = true) := by
      intro rs hrs
      rw [Finset.mem_filter] at hrs ⊢
      exact ⟨Finset.mem_univ rs, w₀, hrs.2⟩
    have hmono :
        ((Finset.univ.filter fun rs : Fin (2 * t + 1) → P.Coins =>
            majVote t (P.verify x w₀) rs = true).card : ℚ) /
          (Fintype.card (Fin (2 * t + 1) → P.Coins) : ℚ) ≤
        ((Finset.univ.filter fun r : Fin (2 * t + 1) → P.Coins =>
            ∃ w : P.Proof, majVote t (P.verify x w) r = true).card : ℚ) /
          (Fintype.card (Fin (2 * t + 1) → P.Coins) : ℚ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub))
        (Nat.cast_nonneg _)
    linarith
  · -- Soundness: union bound over all witnesses `w : P.Proof`.
    dsimp only [PublicCoinAM.acceptProb, PublicCoinAM.acceptingCoins, maToAM]
    let _ : DecidableEq (Fin (2 * t + 1) → P.Coins) := Classical.decEq _
    have hbi :
        (Finset.univ.filter fun r : Fin (2 * t + 1) → P.Coins =>
          ∃ w : P.Proof, majVote t (P.verify x w) r = true) =
        Finset.univ.biUnion (fun w : P.Proof =>
          Finset.univ.filter fun rs : Fin (2 * t + 1) → P.Coins =>
            majVote t (P.verify x w) rs = true) := by
      ext rs
      simp [Finset.mem_biUnion]
    have hcard_le :
        (Finset.univ.filter fun r : Fin (2 * t + 1) → P.Coins =>
          ∃ w : P.Proof, majVote t (P.verify x w) r = true).card ≤
        ∑ w : P.Proof,
          (Finset.univ.filter fun rs : Fin (2 * t + 1) → P.Coins =>
            majVote t (P.verify x w) rs = true).card := by
      rw [hbi]
      exact Finset.card_biUnion_le
    have hden_nonneg : (0 : ℚ) ≤ (Fintype.card (Fin (2 * t + 1) → P.Coins) : ℚ) :=
      Nat.cast_nonneg _
    have hsum_le :
        ((Finset.univ.filter fun r : Fin (2 * t + 1) → P.Coins =>
            ∃ w : P.Proof, majVote t (P.verify x w) r = true).card : ℚ) /
          (Fintype.card (Fin (2 * t + 1) → P.Coins) : ℚ) ≤
        ∑ w : P.Proof,
          ((Finset.univ.filter fun rs : Fin (2 * t + 1) → P.Coins =>
              majVote t (P.verify x w) rs = true).card : ℚ) /
            (Fintype.card (Fin (2 * t + 1) → P.Coins) : ℚ) := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) hden_nonneg
    have hterm_le : ∀ w : P.Proof,
        ((Finset.univ.filter fun rs : Fin (2 * t + 1) → P.Coins =>
            majVote t (P.verify x w) rs = true).card : ℚ) /
          (Fintype.card (Fin (2 * t + 1) → P.Coins) : ℚ) ≤ (8 / 9 : ℚ) ^ t :=
      fun w => majVote_soundness (P.verify x w) t (hP.2 x hx w)
    calc ((Finset.univ.filter fun r : Fin (2 * t + 1) → P.Coins =>
            ∃ w : P.Proof, majVote t (P.verify x w) r = true).card : ℚ) /
          (Fintype.card (Fin (2 * t + 1) → P.Coins) : ℚ)
        ≤ ∑ w : P.Proof,
            ((Finset.univ.filter fun rs : Fin (2 * t + 1) → P.Coins =>
                majVote t (P.verify x w) rs = true).card : ℚ) /
              (Fintype.card (Fin (2 * t + 1) → P.Coins) : ℚ) := hsum_le
      _ ≤ ∑ _w : P.Proof, (8 / 9 : ℚ) ^ t := Finset.sum_le_sum fun w _ => hterm_le w
      _ = (Fintype.card P.Proof : ℚ) * (8 / 9 : ℚ) ^ t := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (1 / 3 : ℚ) := hunion_err

/-- **Babai's Theorem (1985): `MA ⊆ AM` (Abstract Finite-Domain Form):**
Every language in `InMA` lies in `InAM` via the constructive quantifier-swap transformation
`maToAM` using `2 * maAmpParam |W| + 1 = O(log |W|)` majority-amplified coin trials. -/
theorem ma_subset_am {X : Type*} {L : X → Prop} (h : InMA L) : InAM L := by
  obtain ⟨P, hP⟩ := h
  exact ⟨maToAM P, ma_subset_am_promise P L (fun x => ¬ L x) hP⟩

/-- Edge-case sanity lemma: when `P.Proof` is empty, `(maToAM P).acceptProb x = 0`. -/
lemma maToAM_empty_proof_acceptProb {X : Type*} (P : MAProtocol X) [IsEmpty P.Proof] (x : X) :
    (maToAM P).acceptProb x = 0 := by
  dsimp only [PublicCoinAM.acceptProb, PublicCoinAM.acceptingCoins, maToAM]
  simp

end BabaiMAtoAM

/-! ## Section 4: Non-Trivial Expressivity Witnesses -/

section ExpressivityWitnesses

/-- Concrete witness subset of size `2` in `𝔽₂²`: `{![0, 0], ![1, 0]}`. -/
def witnessSetYes : Finset (Fin 2 → ZMod 2) :=
  {![0, 0], ![1, 0]}

/-- Concrete witness subset of size `1` in `𝔽₂²`: `{![0, 0]}`. -/
def witnessSetNo : Finset (Fin 2 → ZMod 2) :=
  {![0, 0]}

private lemma witnessVec_ne : (![0, 0] : Fin 2 → ZMod 2) ≠ ![1, 0] := by
  intro h
  have h0 := congrFun h 0
  simp at h0

lemma card_witnessSetYes : witnessSetYes.card = 2 := by
  simp [witnessSetYes]

lemma card_witnessSetNo : witnessSetNo.card = 1 := by
  simp [witnessSetNo]

/-- **Concrete Witness 1 (`AffineHash 2 2`, `|Y| = 4`, `|S_yes| = 2` vs. `|S_no| = 1`):**
Verifies exact numerical hit probabilities on `AffineHash 2 2` at target `0`:
- `hitProb (affineHashFamily 2 2).eval witnessSetYes 0 = 7 / 16` (tight with the Bonferroni bound
  `2/4 - 2*1/(2*16) = 7/16 ≥ 3/8`);
- `hitProb (affineHashFamily 2 2).eval witnessSetNo 0 = 1 / 4` (tight with the union bound
  `1/4`);
giving an explicit numerical gap `7 / 16 - 1 / 4 = 3 / 16 > 0`. -/
theorem affineHash_2x2_gap_witness :
    hitProb (affineHashFamily 2 2).eval witnessSetYes 0 = (7 / 16 : ℚ) ∧
    hitProb (affineHashFamily 2 2).eval witnessSetNo 0 = (1 / 4 : ℚ) ∧
    hitProb (affineHashFamily 2 2).eval witnessSetNo 0 <
      hitProb (affineHashFamily 2 2).eval witnessSetYes 0 := by
  let F := affineHashFamily 2 2
  let x₀ : Fin 2 → ZMod 2 := ![0, 0]
  let x₁ : Fin 2 → ZMod 2 := ![1, 0]
  let E₀ : Finset (AffineHash 2 2) := Finset.univ.filter fun h => F.eval h x₀ = 0
  let E₁ : Finset (AffineHash 2 2) := Finset.univ.filter fun h => F.eval h x₁ = 0
  have hH_ne : (Fintype.card (AffineHash 2 2) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcardY : (Fintype.card (Fin 2 → ZMod 2) : ℚ) = 4 := by
    simp [ZMod.card]
  have hE₀ : (E₀.card : ℚ) / (Fintype.card (AffineHash 2 2) : ℚ) = 1 / 4 := by
    have h := F.prob_eq x₀ 0
    rw [hcardY] at h
    exact h
  have hE₁ : (E₁.card : ℚ) / (Fintype.card (AffineHash 2 2) : ℚ) = 1 / 4 := by
    have h := F.prob_eq x₁ 0
    rw [hcardY] at h
    exact h
  have hE₀₁_eq : E₀ ∩ E₁ = Finset.univ.filter fun h : AffineHash 2 2 =>
      F.eval h x₀ = 0 ∧ F.eval h x₁ = 0 := by
    ext h; simp [E₀, E₁]
  have hE₀₁ : ((E₀ ∩ E₁).card : ℚ) / (Fintype.card (AffineHash 2 2) : ℚ) = 1 / 16 := by
    rw [hE₀₁_eq]
    have hp := F.prob_pair_eq witnessVec_ne 0 0
    rw [hcardY] at hp
    exact hp.trans (by norm_num)
  have hNo_set : (Finset.univ.filter fun h : AffineHash 2 2 =>
      ∃ x ∈ witnessSetNo, F.eval h x = 0) = E₀ := by
    ext h
    simp [witnessSetNo, E₀, x₀]
  have hYes_set : (Finset.univ.filter fun h : AffineHash 2 2 =>
      ∃ x ∈ witnessSetYes, F.eval h x = 0) = E₀ ∪ E₁ := by
    ext h
    simp [witnessSetYes, E₀, E₁, x₀, x₁]
  have hYes_prob : hitProb F.eval witnessSetYes 0 = (7 / 16 : ℚ) := by
    unfold hitProb hitCount
    rw [hYes_set]
    have hie : ((E₀ ∪ E₁).card : ℚ) + ((E₀ ∩ E₁).card : ℚ) = (E₀.card : ℚ) + (E₁.card : ℚ) := by
      exact_mod_cast Finset.card_union_add_card_inter E₀ E₁
    have hdiv : ((E₀ ∪ E₁).card : ℚ) / (Fintype.card (AffineHash 2 2) : ℚ) =
        (E₀.card : ℚ) / (Fintype.card (AffineHash 2 2) : ℚ) +
        (E₁.card : ℚ) / (Fintype.card (AffineHash 2 2) : ℚ) -
        ((E₀ ∩ E₁).card : ℚ) / (Fintype.card (AffineHash 2 2) : ℚ) := by
      field_simp [hH_ne]
      linarith
    rw [hdiv, hE₀, hE₁, hE₀₁]
    norm_num
  have hNo_prob : hitProb F.eval witnessSetNo 0 = (1 / 4 : ℚ) := by
    unfold hitProb hitCount
    rw [hNo_set]
    exact hE₀
  exact ⟨hYes_prob, hNo_prob, by rw [hYes_prob, hNo_prob]; norm_num⟩

/-- Non-constant target language on `ℕ` (odd natural numbers) for the concrete `MA ⊆ AM` witness. -/
def oddLang (n : ℕ) : Prop := n % 2 = 1

/-- Concrete non-trivial `MAProtocol ℕ` for `oddLang` using genuine witnesses (`Fin 2`) and
genuine randomness (`Fin 3`) with exact completeness `2 / 3` and exact soundness `1 / 3`. -/
def maWitnessProtocol : MAProtocol ℕ where
  Proof := Fin 2
  Coins := Fin 3
  verify := fun n w r =>
    if n % 2 = 1 then decide (w.val = 1 ∧ r.val < 2) else decide (r.val = 0)

theorem maWitnessProtocol_decides : maWitnessProtocol.Decides oddLang (2 / 3) (1 / 3) := by
  refine ⟨fun n hn => ?_, fun n hn w => ?_⟩
  · refine ⟨⟨1, by decide⟩, ?_⟩
    dsimp only [MAProtocol.acceptProbFor, maWitnessProtocol]
    have hcard : (Finset.univ.filter fun r : Fin 3 =>
        (if n % 2 = 1 then decide ((1 : ℕ) = 1 ∧ r.val < 2) else decide (r.val = 0)) = true).card =
        2 := by
      have h : (Finset.univ.filter fun r : Fin 3 =>
          (if n % 2 = 1 then decide ((1 : ℕ) = 1 ∧ r.val < 2) else decide (r.val = 0)) = true) =
          Finset.univ.filter fun r : Fin 3 => r.val < 2 := by
        ext r
        simp [show n % 2 = 1 from hn]
      rw [h]
      decide
    rw [hcard, Fintype.card_fin]
    norm_num
  · dsimp only [MAProtocol.acceptProbFor, maWitnessProtocol]
    have hcard : (Finset.univ.filter fun r : Fin 3 =>
        (if n % 2 = 1 then decide (w.val = 1 ∧ r.val < 2) else decide (r.val = 0)) = true).card =
        1 := by
      have h : (Finset.univ.filter fun r : Fin 3 =>
          (if n % 2 = 1 then decide (w.val = 1 ∧ r.val < 2) else decide (r.val = 0)) = true) =
          Finset.univ.filter fun r : Fin 3 => r.val = 0 := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hne : ¬ (n % 2 = 1) := hn
        simp only [hne, ↓reduceIte, decide_eq_true_eq]
      rw [h]
      decide
    rw [hcard, Fintype.card_fin]
    norm_num

/-- **Concrete Witness 2 (`ma_witness_in_am`):**
Demonstrates non-vacuous `MA ⊆ AM` collapse on the non-constant language `oddLang`
(`oddLang 1` holds and `¬ oddLang 0` holds). -/
theorem ma_witness_in_am : InAM oddLang ∧ oddLang 1 ∧ ¬ oddLang 0 :=
  ⟨ma_subset_am ⟨maWitnessProtocol, maWitnessProtocol_decides⟩,
   show 1 % 2 = 1 by decide,
   show ¬ (0 % 2 = 1) by decide⟩

/-- 3-vertex simple graph with single edge `{0, 1}` (vertex `2` isolated). -/
def edgeGraph3 : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
  symm := ⟨by intro u v h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨by intro u h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all⟩

/-- Distinct 3-vertex simple graph with single edge `{1, 2}` (isomorphic to `edgeGraph3` via
swapping vertices `0` and `2`). -/
def edgeGraph3' : SimpleGraph (Fin 3) where
  Adj u v := (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨by intro u v h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨by intro u h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all⟩

/-- Complete 3-vertex graph `K₃` (triangle), non-isomorphic to `edgeGraph3`. -/
def triGraph3 : SimpleGraph (Fin 3) := ⊤

lemma edgeGraph3_ne_edgeGraph3' : edgeGraph3 ≠ edgeGraph3' := by
  intro h
  have hadj : edgeGraph3.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  rw [h] at hadj
  rcases hadj with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd h1 (by decide)

lemma edgeGraph3_iso_edgeGraph3' : Nonempty (edgeGraph3 ≃g edgeGraph3') :=
  ⟨{
    toEquiv := Equiv.swap (0 : Fin 3) 2
    map_rel_iff' := by
      intro u v
      change ((Equiv.swap (0 : Fin 3) 2 u = 1 ∧ Equiv.swap (0 : Fin 3) 2 v = 2) ∨
          (Equiv.swap (0 : Fin 3) 2 u = 2 ∧ Equiv.swap (0 : Fin 3) 2 v = 1)) ↔
        ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))
      fin_cases u <;> fin_cases v <;> decide
  }⟩

lemma edgeGraph3_not_iso_triGraph3 : ¬ Nonempty (edgeGraph3 ≃g triGraph3) := by
  rintro ⟨φ⟩
  let y : Fin 3 := if φ 2 = 0 then 1 else 0
  have hne : φ 2 ≠ y := by
    dsimp only [y]
    split_ifs with h
    · rw [h]; decide
    · exact h
  have htri : triGraph3.Adj (φ 2) (φ (φ.symm y)) := by
    rw [φ.apply_symm_apply]
    exact hne
  have hedge : edgeGraph3.Adj 2 (φ.symm y) := φ.map_rel_iff.mp htri
  rcases hedge with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd h1 (by decide)

/-- **Concrete Witness 3 (`gni_witness_n3`):**
Non-trivial `n = 3` Graph Non-Isomorphism witness exercising both the genuine `r`-blind
private-coin protocol `gniPrivateIP2 3` and the Goldwasser–Sipser public-coin protocol `gniAM 3`:
- `edgeGraph3` and `triGraph3` are non-isomorphic (`|gniSet| = 12 = 2 * 3!`), with private-coin
  completeness `1` and public-coin `AM` acceptance `≥ 2 / 3`;
- `edgeGraph3 ≠ edgeGraph3'` are distinct yet isomorphic (`|gniSet| = 6 = 3!`), with exact
  private-coin soundness `1 / 2` against every `r`-blind prover and public-coin `AM` acceptance
  `≤ 1 / 3`. -/
theorem gni_witness_n3 :
    GNI 3 (edgeGraph3, triGraph3) ∧
    ¬ GNI 3 (edgeGraph3, edgeGraph3') ∧
    edgeGraph3 ≠ edgeGraph3' ∧
    ((gniNPCert 3).set (edgeGraph3, triGraph3)).card = 12 ∧
    ((gniNPCert 3).set (edgeGraph3, edgeGraph3')).card = 6 ∧
    (∃ prover, (gniPrivateIP2 3).acceptProbFor (edgeGraph3, triGraph3) prover = 1) ∧
    (∀ prover, (gniPrivateIP2 3).acceptProbFor (edgeGraph3, edgeGraph3') prover = 1 / 2) ∧
    (2 / 3 : ℚ) ≤ (gniAM 3).acceptProb (edgeGraph3, triGraph3) ∧
    (gniAM 3).acceptProb (edgeGraph3, edgeGraph3') ≤ (1 / 3 : ℚ) := by
  have hYes : GNI 3 (edgeGraph3, triGraph3) := edgeGraph3_not_iso_triGraph3
  have hNo : ¬ GNI 3 (edgeGraph3, edgeGraph3') := fun h => h edgeGraph3_iso_edgeGraph3'
  refine ⟨hYes, hNo, edgeGraph3_ne_edgeGraph3', ?_, ?_,
    gni_private_coin_completeness 3 (edgeGraph3, triGraph3) hYes,
    gni_private_coin_soundness 3 (edgeGraph3, edgeGraph3') hNo,
    (gni_in_am 3).1 (edgeGraph3, triGraph3) hYes,
    (gni_in_am 3).2 (edgeGraph3, edgeGraph3') hNo⟩
  · rw [gniNPCert_card_of_not_iso (edgeGraph3, triGraph3) hYes]; decide
  · rw [gniNPCert_card_of_iso (edgeGraph3, edgeGraph3') hNo]; decide

end ExpressivityWitnesses

end ComplexityTheory.GoldwasserSipser
