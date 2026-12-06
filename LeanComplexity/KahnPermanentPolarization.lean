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

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.RingTheory.Ideal.Span
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Permanent Polarization and the Cubic Ideal Criterion (`[PROVED]`, `[OPEN]`)

This file formalizes the polynomial-to-permanent polarization theorem underlying the
algebraic reduction of Kahn's permanent conjecture (also known in algebraic combinatorics
as the Alon–Tarsi / Rota-basis style permanent nonvanishing problem for doubled matrices):

Given an invertible `n × n` matrix `A` over a field `F`, consider the product of its row
linear forms
`P(X) = ∏ i, ∑ j, A i j • X j ∈ F[X₀, …, X_{n-1}]`
and the cubic ideal `I₃ = ⟨X₀³, …, X_{n-1}³⟩`.

- **Characteristic 2** (`permanent_eq_det_of_two_eq_zero`): When `(2 : F) = 0`, the permanent
  coincides with the determinant, so choosing the left copy `c := Sum.inl` of `[A A]` gives
  `A.permanent = A.det ≠ 0`.
- **Characteristic ≠ 2** (`exists_submatrix_permanent_ne_zero`): Non-membership `P ∉ I₃`
  implies the existence of a multi-index `d : Fin n →₀ ℕ` with `P.coeff d ≠ 0` and
  `∀ j, d j ≤ 2` (`mem_cubeIdeal_iff`). Selecting `d j` copies of column `j` from the
  doubled column set `Fin n ⊕ Fin n` yields an injective column selection
  `c : Fin n → Fin n ⊕ Fin n` whose resulting `n × n` submatrix `B` satisfies
  `B.permanent = (∏ j, (d j)!) * P.coeff d ≠ 0`.
- **Concrete Witness** (`hadamard2_submatrix_permanent_ne_zero`): Over `ℚ`, the invertible
  `2 × 2` matrix `A = !![1, 1; 1, -1]` satisfies `A.permanent = 0` (`hadamard2_permanent_eq_zero`),
  yet its row-form product `(X 0 + X 1)(X 0 - X 1) = X 0² - X 1²` lies outside `cubeIdeal ℚ (Fin 2)`
  and `[A A]` admits an injective `2 × 2` column selection with nonzero permanent.

## Epistemic Status and Scope

- **`[PROVED]`**: The exact cubic-ideal characterization (`mem_cubeIdeal_iff`), the
  characteristic-2 identity (`permanent_eq_det_of_two_eq_zero`), the full polarization
  theorem (`exists_submatrix_permanent_ne_zero`), and the `2 × 2` concrete witness.
- **`[OPEN]`**: Kahn's permanent conjecture itself — asserting that every invertible `n × n`
  matrix `A` over every field `F` has an `n × n` submatrix of `[A A]` with nonzero permanent
  (equivalently, via this polarization criterion, that `∏ i, rawForm (A i) ∉ cubeIdeal F (Fin n)`
  whenever `IsUnit A.det`) — remains open in full generality. Nothing in this file claims to
  resolve Kahn's permanent conjecture.

## References

- Jeff Kahn (communicated via Alon–Tarsi / combinatorial Nullstellensatz literature on
  permanent nonvanishing of doubled invertible matrices `[A A]`).
- Noga Alon. *Combinatorial Nullstellensatz*. Combinatorics, Probability and Computing,
  8(1–2):7–29, 1999.
-/

@[expose] public section

open scoped BigOperators

namespace ComplexityTheory.KahnPermanentPolarization

/-- The linear form in `MvPolynomial J F` associated with a row vector `a : J → F`. -/
noncomputable def rawForm {F J : Type*} [Field F] [Fintype J]
    (a : J → F) : MvPolynomial J F :=
  ∑ j : J, a j • MvPolynomial.X j

/-- The cubic ideal `⟨X j ^ 3 : j ∈ J⟩` in `MvPolynomial J F`. -/
noncomputable def cubeIdeal (F J : Type*) [Field F] : Ideal (MvPolynomial J F) :=
  Ideal.span (Set.range fun j : J => (MvPolynomial.X j : MvPolynomial J F) ^ 3)

private lemma prod_monomial {ι σ R : Type*} [CommSemiring R]
    (s : Finset ι) (e : ι → σ →₀ ℕ) (a : ι → R) :
    ∏ i ∈ s, MvPolynomial.monomial (e i) (a i) =
      MvPolynomial.monomial (∑ i ∈ s, e i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [MvPolynomial.monomial_zero']
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, ih, MvPolynomial.monomial_mul,
      Finset.sum_insert hi, Finset.prod_insert hi]

private lemma mem_cubeIdeal_of_forall_coeff {F J : Type*} [Field F]
    (P : MvPolynomial J F)
    (h : ∀ d : J →₀ ℕ, P.coeff d ≠ 0 → ∃ j : J, 3 ≤ d j) :
    P ∈ cubeIdeal F J := by
  classical
  rw [P.as_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hd_nz : P.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  obtain ⟨j, hj⟩ := h d hd_nz
  have hadd : Finsupp.single j 3 + (d - Finsupp.single j 3) = d := by
    ext k
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with hjk
    · subst hjk; omega
    · omega
  have hmul :
      MvPolynomial.monomial d (P.coeff d) =
        ((MvPolynomial.X j : MvPolynomial J F) ^ 3) *
          MvPolynomial.monomial (d - Finsupp.single j 3) (P.coeff d) := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul, hadd]
  rw [hmul]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩)

/-- A multivariate polynomial lies in `cubeIdeal F J` if and only if every monomial in its
support has exponent at least `3` in some variable. -/
theorem mem_cubeIdeal_iff {F J : Type*} [Field F] (P : MvPolynomial J F) :
    P ∈ cubeIdeal F J ↔ ∀ d : J →₀ ℕ, P.coeff d ≠ 0 → ∃ j : J, 3 ≤ d j := by
  classical
  constructor
  · intro hP
    let I : Ideal (MvPolynomial J F) :=
      { carrier := {Q | ∀ d : J →₀ ℕ, (∀ j : J, d j ≤ 2) → Q.coeff d = 0}
        zero_mem' := fun _ _ => MvPolynomial.coeff_zero _
        add_mem' := fun ha hb d hd => by
          rw [MvPolynomial.coeff_add, ha d hd, hb d hd, add_zero]
        smul_mem' := fun Q R hR d hd => by
          rw [smul_eq_mul, MvPolynomial.coeff_mul]
          refine Finset.sum_eq_zero fun x hx => ?_
          have hsum : x.1 + x.2 = d := Finset.mem_antidiagonal.mp hx
          have hx2 : ∀ j : J, x.2 j ≤ 2 := fun j => by
            have := congrArg (fun f : J →₀ ℕ => f j) hsum
            simp only [Finsupp.add_apply] at this
            have := hd j
            omega
          rw [hR x.2 hx2, mul_zero] }
    have hle : cubeIdeal F J ≤ I := by
      rw [cubeIdeal, Ideal.span_le]
      rintro _ ⟨j, rfl⟩ d hd
      dsimp only
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      split_ifs with h
      · have hj := congrArg (fun f : J →₀ ℕ => f j) h
        simp only [Finsupp.single_eq_same] at hj
        have := hd j
        omega
      · rfl
    intro d hd
    by_contra h
    push Not at h
    exact hd (hle hP d fun j => by have := h j; omega)
  · exact mem_cubeIdeal_of_forall_coeff P

/-- Over a field of characteristic `2` (where `(2 : F) = 0`), the permanent and determinant
of every square matrix coincide. -/
theorem permanent_eq_det_of_two_eq_zero {F : Type*} [Field F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) (h2 : (2 : F) = 0) :
    A.permanent = A.det := by
  have hneg : ∀ x : F, -x = x := by
    intro x
    have hx : x + x = 0 := by
      calc x + x = (1 + 1) * x := by ring
        _ = (2 : F) * x := by norm_num
        _ = 0 := by rw [h2, zero_mul]
    exact neg_eq_iff_add_eq_zero.mpr hx
  rw [Matrix.permanent, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ
  · simp [hσ]
  · simp [hσ, hneg]

private lemma weight_apply {n : ℕ} (f : Fin n → Fin n) (j : Fin n) :
    (∑ i : Fin n, Finsupp.single (f i) (1 : ℕ)) j =
      Fintype.card {i : Fin n // f i = j} := by
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
  rw [Fintype.card_subtype, Finset.card_filter]

private lemma weight_sum {n : ℕ} (f : Fin n → Fin n) :
    ∑ j : Fin n, (∑ i : Fin n, Finsupp.single (f i) (1 : ℕ)) j = n := by
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
  rw [Finset.sum_comm]
  simp [Finsupp.single_apply]

private def fiberEquiv {n : ℕ} (f g : Fin n → Fin n) :
    {σ : Equiv.Perm (Fin n) // g ∘ σ = f} ≃
      ∀ j : Fin n, ({i : Fin n // f i = j} ≃ {k : Fin n // g k = j}) where
  toFun := fun ⟨σ, hσ⟩ j =>
    { toFun := fun ⟨i, hi⟩ =>
        ⟨σ i, by simpa [Function.comp_apply] using (congrFun hσ i).trans hi⟩
      invFun := fun ⟨k, hk⟩ =>
        ⟨σ.symm k, by
          have hk' := congrFun hσ (σ.symm k)
          simp only [Function.comp_apply, Equiv.apply_symm_apply] at hk'
          exact hk'.symm.trans hk⟩
      left_inv := fun ⟨i, _⟩ => Subtype.ext (σ.symm_apply_apply i)
      right_inv := fun ⟨k, _⟩ => Subtype.ext (σ.apply_symm_apply k) }
  invFun := fun φ =>
    ⟨{ toFun := fun i => (φ (f i) ⟨i, rfl⟩).1
       invFun := fun k => ((φ (g k)).symm ⟨k, rfl⟩).1
       left_inv := fun i => by
         have hleft : ∀ (j : Fin n) (x : {i // f i = j}) (y : {k // g k = j}),
             φ j x = y → ((φ (g y.1)).symm ⟨y.1, rfl⟩).1 = x.1 := by
           rintro _ x ⟨k, rfl⟩ hxy
           exact congrArg Subtype.val ((Equiv.symm_apply_eq (φ (g k))).mpr hxy.symm)
         exact hleft (f i) ⟨i, rfl⟩ (φ (f i) ⟨i, rfl⟩) rfl
       right_inv := fun k => by
         have hright : ∀ (j : Fin n) (y : {k // g k = j}) (x : {i // f i = j}),
             (φ j).symm y = x → (φ (f x.1) ⟨x.1, rfl⟩).1 = y.1 := by
           rintro _ y ⟨i, rfl⟩ hxy
           have h := congrArg (φ (f i)) hxy
           rw [Equiv.apply_symm_apply] at h
           exact congrArg Subtype.val h.symm
         exact hright (g k) ⟨k, rfl⟩ ((φ (g k)).symm ⟨k, rfl⟩) rfl },
     funext fun i => (φ (f i) ⟨i, rfl⟩).2⟩
  left_inv := fun ⟨_, _⟩ => by
    ext i
    rfl
  right_inv := fun _ => by
    funext j
    ext ⟨i, hi⟩
    rcases hi with rfl
    rfl

/-- **Permanent Polarization Theorem**: If `A` is an invertible `n × n` matrix over a field `F`
whose row-form product `∏ i, rawForm (A i)` does not lie in the cubic ideal `cubeIdeal F (Fin n)`,
then there exists an injective column selection `c : Fin n → Fin n ⊕ Fin n` from the doubled
matrix `[A A]` whose `n × n` submatrix has nonzero permanent. -/
theorem exists_submatrix_permanent_ne_zero {F : Type*} [Field F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F)
    (hdet : IsUnit A.det)
    (hmem : (∏ i : Fin n, rawForm (A i)) ∉ cubeIdeal F (Fin n)) :
    ∃ c : Fin n → Fin n ⊕ Fin n, Function.Injective c ∧
      (Matrix.of fun i j => Matrix.fromCols A A i (c j)).permanent ≠ 0 := by
  classical
  by_cases h2 : (2 : F) = 0
  · refine ⟨Sum.inl, Sum.inl_injective, ?_⟩
    have hmat : (Matrix.of fun i j => Matrix.fromCols A A i (Sum.inl j)) = A := by
      ext i j
      simp
    rw [hmat, permanent_eq_det_of_two_eq_zero A h2]
    exact hdet.ne_zero
  · let P : MvPolynomial (Fin n) F := ∏ i : Fin n, rawForm (A i)
    have hex : ∃ d : Fin n →₀ ℕ, P.coeff d ≠ 0 ∧ ∀ j : Fin n, d j ≤ 2 := by
      by_contra h
      push Not at h
      apply hmem
      exact mem_cubeIdeal_of_forall_coeff P fun d hd => by
        obtain ⟨j, hj⟩ := h d hd
        exact ⟨j, by omega⟩
    obtain ⟨d, hd_nz, hd_le⟩ := hex
    have hP_expand :
        P = ∑ f : Fin n → Fin n,
          MvPolynomial.monomial (∑ i : Fin n, Finsupp.single (f i) (1 : ℕ)) (∏ i : Fin n, A i (f i)) := by
      dsimp [P, rawForm]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      have hterm : ∀ i : Fin n,
          A i (f i) • (MvPolynomial.X (f i) : MvPolynomial (Fin n) F) =
            MvPolynomial.monomial (Finsupp.single (f i) 1) (A i (f i)) := by
        intro i
        rw [MvPolynomial.X, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      simp_rw [hterm]
      exact prod_monomial Finset.univ (fun i => Finsupp.single (f i) 1) (fun i => A i (f i))
    let F_d : Finset (Fin n → Fin n) :=
      Finset.univ.filter fun f : Fin n → Fin n => (∑ i : Fin n, Finsupp.single (f i) (1 : ℕ)) = d
    have hP_coeff : P.coeff d = ∑ f ∈ F_d, ∏ i : Fin n, A i (f i) := by
      rw [hP_expand, MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_monomial, F_d, Finset.sum_filter]
    have hF_d_nonempty : F_d.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hP_coeff
      exact hd_nz hP_coeff
    obtain ⟨f₀, hf₀⟩ := hF_d_nonempty
    have hd_sum : ∑ j : Fin n, d j = n := by
      have hf₀' : (∑ i : Fin n, Finsupp.single (f₀ i) (1 : ℕ)) = d := (Finset.mem_filter.mp hf₀).2
      rw [← hf₀']
      exact weight_sum f₀
    let S : Finset (Fin n ⊕ Fin n) :=
      Finset.univ.filter fun p : Fin n ⊕ Fin n =>
        match p with
        | .inl j => 1 ≤ d j
        | .inr j => 2 ≤ d j
    have hS_card : S.card = n := by
      rw [Finset.card_filter, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      trans (∑ j : Fin n, d j)
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hdj := hd_le j
        dsimp only
        split_ifs <;> omega
      · exact hd_sum
    have hcard_eq : Fintype.card {p // p ∈ S} = n := by
      rw [Fintype.card_coe, hS_card]
    let e : {p // p ∈ S} ≃ Fin n := Fintype.equivFinOfCardEq hcard_eq
    let c : Fin n → Fin n ⊕ Fin n := fun k => (e.symm k).1
    have hc_inj : Function.Injective c := Subtype.val_injective.comp e.symm.injective
    let proj : Fin n ⊕ Fin n → Fin n := Sum.elim id id
    let g : Fin n → Fin n := proj ∘ c
    have hg_card : ∀ j : Fin n, Fintype.card {k : Fin n // g k = j} = d j := by
      intro j
      have h1 : Fintype.card {k : Fin n // g k = j} =
          Fintype.card {p : {p // p ∈ S} // proj p.1 = j} := by
        refine Fintype.card_congr ?_
        exact
          { toFun := fun ⟨k, hk⟩ => ⟨e.symm k, hk⟩
            invFun := fun ⟨p, hp⟩ => ⟨e p, by simpa [g, c] using hp⟩
            left_inv := fun ⟨k, _⟩ => Subtype.ext (e.apply_symm_apply k)
            right_inv := fun ⟨p, _⟩ => Subtype.ext (e.symm_apply_apply p) }
      rw [h1, Fintype.card_subtype]
      have h2' :
          (Finset.univ.filter fun p : {p // p ∈ S} => proj p.1 = j).card =
            (S.filter fun p : Fin n ⊕ Fin n => proj p = j).card := by
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p hp
          exact Finset.mem_filter.mpr ⟨p.2, (Finset.mem_filter.mp hp).2⟩
        · intro p₁ _ p₂ _ h
          exact Subtype.ext h
        · intro p hp
          obtain ⟨hpS, hpj⟩ := Finset.mem_filter.mp hp
          exact ⟨⟨p, hpS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpj⟩, rfl⟩
      have h3 : (S.filter fun p : Fin n ⊕ Fin n => proj p = j) =
          (Finset.univ.filter fun p : Fin n ⊕ Fin n =>
            (match p with | .inl j' => 1 ≤ d j' | .inr j' => 2 ≤ d j') ∧ proj p = j) := by
        ext p
        simp [S]
      rw [h2', h3, Finset.card_filter, Fintype.sum_sum_type]
      simp only [proj, Sum.elim_inl, Sum.elim_inr, id_eq]
      rw [Finset.sum_eq_single j, Finset.sum_eq_single j]
      · have hdj := hd_le j
        simp only [and_true]
        split_ifs <;> omega
      · intro x _ hxj; simp [hxj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro x _ hxj; simp [hxj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hg_weight : (∑ k : Fin n, Finsupp.single (g k) (1 : ℕ)) = d := by
      ext j
      rw [weight_apply, hg_card j]
    refine ⟨c, hc_inj, ?_⟩
    let B : Matrix (Fin n) (Fin n) F := Matrix.of fun i k => Matrix.fromCols A A i (c k)
    have hB_apply : ∀ i k : Fin n, B i k = A i (g k) := by
      intro i k
      dsimp [B, g, proj]
      cases hc : c k <;> simp
    have hB_perm : B.permanent = ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, A i (g (σ i)) := by
      rw [Matrix.permanent]
      have hstep1 : ∀ σ : Equiv.Perm (Fin n),
          (∏ k : Fin n, B (σ k) k) = ∏ i : Fin n, A i (g (σ⁻¹ i)) := by
        intro σ
        simp_rw [hB_apply]
        refine (Equiv.prod_comp σ.symm (fun k => A (σ k) (g k))).symm.trans ?_
        refine Finset.prod_congr rfl fun i _ => ?_
        simp
      simp_rw [hstep1]
      exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))
        (fun σ : Equiv.Perm (Fin n) => ∏ i : Fin n, A i (g (σ i)))
    have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), g ∘ σ ∈ F_d := by
      intro σ _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have : (∑ i : Fin n, Finsupp.single (g (σ i)) (1 : ℕ)) =
          ∑ k : Fin n, Finsupp.single (g k) (1 : ℕ) :=
        Equiv.sum_comp σ (fun k => Finsupp.single (g k) (1 : ℕ))
      simpa [Function.comp_apply, this] using hg_weight
    have hfiber_card : ∀ f ∈ F_d,
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => g ∘ σ = f).card =
          ∏ j : Fin n, (d j).factorial := by
      intro f hf
      have hf_eq : (∑ i : Fin n, Finsupp.single (f i) (1 : ℕ)) = d :=
        (Finset.mem_filter.mp hf).2
      rw [← Fintype.card_subtype]
      rw [Fintype.card_congr (fiberEquiv f g), Fintype.card_pi]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hcard_f : Fintype.card {i : Fin n // f i = j} = d j := by
        rw [← weight_apply, hf_eq]
      have hcard_g : Fintype.card {k : Fin n // g k = j} = d j := hg_card j
      let ef : {i : Fin n // f i = j} ≃ Fin (d j) := Fintype.equivFinOfCardEq hcard_f
      let eg : {k : Fin n // g k = j} ≃ Fin (d j) := Fintype.equivFinOfCardEq hcard_g
      rw [Fintype.card_congr (Equiv.equivCongr ef eg), Fintype.card_perm, Fintype.card_fin]
    have hperm_eq :
        B.permanent = (∏ j : Fin n, ((d j).factorial : F)) * P.coeff d := by
      rw [hB_perm, hP_coeff, Finset.mul_sum]
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun f hf => ?_
      have hconst : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => g ∘ σ = f),
          (∏ i : Fin n, A i (g (σ i))) = ∏ i : Fin n, A i (f i) := by
        intro σ hσ
        have hσ' : g ∘ σ = f := (Finset.mem_filter.mp hσ).2
        refine Finset.prod_congr rfl fun i _ => ?_
        have hi := congrFun hσ' i
        simpa [Function.comp_apply] using congrArg (A i) hi
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfiber_card f hf,
        Nat.cast_prod]
    rw [hperm_eq]
    refine mul_ne_zero ?_ hd_nz
    rw [Finset.prod_ne_zero_iff]
    intro j _
    have hdj := hd_le j
    interval_cases d j
    · simp
    · simp
    · simpa [Nat.factorial] using h2

/-! ## Concrete `2 × 2` Witness -/

/-- The `2 × 2` Hadamard matrix `[[1, 1], [1, -1]]` over `ℚ`: invertible, yet with zero permanent. -/
def hadamard2 : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j => if i = 1 ∧ j = 1 then -1 else 1

theorem hadamard2_isUnit_det : IsUnit hadamard2.det := by
  rw [isUnit_iff_ne_zero, Matrix.det_fin_two]
  norm_num [hadamard2]

theorem hadamard2_permanent_eq_zero : hadamard2.permanent = 0 := by
  rw [Matrix.permanent]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h : σ 0 = 0
    · left
      ext i
      fin_cases i
      · simp [h]
      · have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
        rw [h] at hne
        have : σ 1 = 0 ∨ σ 1 = 1 := by omega
        rcases this with h0 | h1
        · exact absurd h0 hne
        · simp [h1]
    · right
      have h0 : σ 0 = 1 := by omega
      ext i
      fin_cases i
      · simp [h0]
      · have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
        rw [h0] at hne
        have : σ 1 = 0 ∨ σ 1 = 1 := by omega
        rcases this with h1 | h1
        · simp [h1]
        · exact absurd h1 hne
  rw [huniv, Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1)]
  simp [Fin.prod_univ_two, hadamard2]

theorem hadamard2_rawForm_not_mem_cubeIdeal :
    (∏ i : Fin 2, rawForm (hadamard2 i)) ∉ cubeIdeal ℚ (Fin 2) := by
  intro hmem
  have hzero : (∏ i : Fin 2, rawForm (hadamard2 i)).coeff (Finsupp.single (0 : Fin 2) 2) = 0 := by
    by_contra hne
    obtain ⟨j, hj⟩ := (mem_cubeIdeal_iff _).mp hmem (Finsupp.single (0 : Fin 2) 2) hne
    fin_cases j <;> simp at hj
  have hone : (∏ i : Fin 2, rawForm (hadamard2 i)).coeff (Finsupp.single (0 : Fin 2) 2) = 1 := by
    have hprod :
        (∏ i : Fin 2, rawForm (hadamard2 i)) =
          (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2 -
            (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2 := by
      simp only [Fin.prod_univ_two, rawForm, Fin.sum_univ_two, hadamard2, Matrix.of_apply]
      norm_num
      ring
    rw [hprod, MvPolynomial.coeff_sub, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    have hne01 : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single (0 : Fin 2) 2 := by
      intro h
      have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
      simp at this
    simp [hne01]
  linarith

/-- Concrete non-trivial witness: although `hadamard2.permanent = 0`, the polarization theorem
yields an injective `2 × 2` column selection from `[hadamard2 hadamard2]` with nonzero permanent. -/
theorem hadamard2_submatrix_permanent_ne_zero :
    ∃ c : Fin 2 → Fin 2 ⊕ Fin 2, Function.Injective c ∧
      (Matrix.of fun i j => Matrix.fromCols hadamard2 hadamard2 i (c j)).permanent ≠ 0 :=
  exists_submatrix_permanent_ne_zero hadamard2 hadamard2_isUnit_det
    hadamard2_rawForm_not_mem_cubeIdeal

end ComplexityTheory.KahnPermanentPolarization
