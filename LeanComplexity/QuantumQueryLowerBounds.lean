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

public import LeanComplexity.PolynomialMethod
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantum Query Complexity Lower Bounds via the Polynomial Method (BBCMW)

This file formalizes the polynomial method for quantum query algorithms introduced by
Beals, Buhrman, Cleve, Mosca, and de Wolf (1998, 2001).

## Main Definitions

* `ComplexityTheory.QuantumQueryLowerBounds.IsUnitary`: unitarity condition `Uᴴ * U = 1`.
* `ComplexityTheory.QuantumQueryLowerBounds.QuantumQueryAlg`: a `T`-query quantum algorithm
  on an `M`-dimensional state space with phase-oracle access to an `n`-bit Boolean input.
* `ComplexityTheory.QuantumQueryLowerBounds.oracleApply`, `stateAt`, `finalState`, `acceptProb`:
  execution semantics and acceptance probability.
* `ComplexityTheory.QuantumQueryLowerBounds.trivialAlg`: explicit non-vacuity witness.

## Main Results

* `ComplexityTheory.QuantumQueryLowerBounds.bbcmw_degree_bound`: the acceptance probability of any
  `T`-query quantum algorithm is represented on `{0, 1}^n` by a real multilinear polynomial of
  degree at most `2 * T`.
* `ComplexityTheory.QuantumQueryLowerBounds.parity_bounded_error_quantum_query_lower_bound`:
  any bounded-error quantum query algorithm approximating `PARITY_n` within `ε < 1 / 2` satisfies
  `n ≤ 2 * T`, proved via Minsky–Papert symmetrization and intermediate-value root counting.
* `ComplexityTheory.QuantumQueryLowerBounds.or_exact_quantum_query_lower_bound`:
  any exact quantum query algorithm computing `OR_n` satisfies `n ≤ 2 * T`.

*References:*
* Robert Beals, Harry Buhrman, Richard Cleve, Michele Mosca, and Ronald de Wolf.
  *Quantum Lower Bounds by Polynomials*. J. ACM 48(4):778–797, 2001 (FOCS 1998).
* Marvin Minsky and Seymour Papert. *Perceptrons*. MIT Press, 1969.
-/

@[expose] public section

namespace ComplexityTheory.QuantumQueryLowerBounds

open ComplexityTheory.PolynomialMethod

section QuantumQueryModel

/-- Unitarity condition `Uᴴ * U = 1` for a complex `M × M` matrix. -/
def IsUnitary {M : ℕ} (U : Matrix (Fin M) (Fin M) ℂ) : Prop :=
  U.conjTranspose * U = 1

/-- A `T`-query quantum algorithm on an `M`-dimensional state space with phase-oracle access
to an `n`-bit Boolean input. -/
structure QuantumQueryAlg (n M T : ℕ) where
  ψ₀ : Fin M → ℂ
  hψ₀ : ∑ s : Fin M, Complex.normSq (ψ₀ s) = 1
  U : Fin T → Matrix (Fin M) (Fin M) ℂ
  hU : ∀ t : Fin T, IsUnitary (U t)
  qIdx : Fin M → Option (Fin n)
  Acc : Finset (Fin M)

/-- Phase oracle action on a state vector: basis state `s` with `qIdx s = some i` receives
phase `bitPM ℂ (x i) ∈ {-1, 1}`, while `qIdx s = none` leaves the amplitude unchanged. -/
def oracleApply {n M : ℕ} (qIdx : Fin M → Option (Fin n)) (x : Fin n → Bool)
    (v : Fin M → ℂ) : Fin M → ℂ :=
  fun s =>
    match qIdx s with
    | none => v s
    | some i => bitPM ℂ (x i) * v s

/-- State vector of algorithm `A` on input `x` after `k ≤ T` oracle queries and unitaries. -/
def stateAt {n M T : ℕ} (A : QuantumQueryAlg n M T) (x : Fin n → Bool) :
    (k : ℕ) → k ≤ T → (Fin M → ℂ)
  | 0, _ => A.ψ₀
  | k + 1, hk =>
      (A.U ⟨k, hk⟩).mulVec (oracleApply A.qIdx x (stateAt A x k (Nat.le_of_succ_le hk)))

/-- Final quantum state after all `T` queries. -/
def finalState {n M T : ℕ} (A : QuantumQueryAlg n M T) (x : Fin n → Bool) : Fin M → ℂ :=
  stateAt A x T le_rfl

/-- Acceptance probability of algorithm `A` on input `x`. -/
noncomputable def acceptProb {n M T : ℕ} (A : QuantumQueryAlg n M T) (x : Fin n → Bool) : ℝ :=
  ∑ s ∈ A.Acc, Complex.normSq (finalState A x s)

lemma isUnitary_one (M : ℕ) : IsUnitary (1 : Matrix (Fin M) (Fin M) ℂ) := by
  simp [IsUnitary]

/-- Explicit non-vacuity witness showing `QuantumQueryAlg n M T` is inhabited whenever `0 < M`. -/
def trivialAlg (n M T : ℕ) (hM : 0 < M) : QuantumQueryAlg n M T where
  ψ₀ s := if s = ⟨0, hM⟩ then 1 else 0
  hψ₀ := by simp
  U _ := 1
  hU _ := isUnitary_one M
  qIdx _ := none
  Acc := ∅

private lemma unitary_mulVec_normSq_sum {M : ℕ} {U : Matrix (Fin M) (Fin M) ℂ}
    (hU : IsUnitary U) (v : Fin M → ℂ) :
    ∑ s : Fin M, Complex.normSq (U.mulVec v s) = ∑ s : Fin M, Complex.normSq (v s) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_sum]
  have hnorm : ∀ w : Fin M → ℂ,
      (∑ s : Fin M, (Complex.normSq (w s) : ℂ)) = dotProduct (star w) w := fun w =>
    Finset.sum_congr rfl fun s _ => by
      rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]
  rw [hnorm, hnorm, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU,
    Matrix.one_mulVec]

private lemma oracleApply_normSq {n M : ℕ} (qIdx : Fin M → Option (Fin n)) (x : Fin n → Bool)
    (v : Fin M → ℂ) (s : Fin M) :
    Complex.normSq (oracleApply qIdx x v s) = Complex.normSq (v s) := by
  unfold oracleApply
  cases qIdx s with
  | none => rfl
  | some i => rw [map_mul]; cases x i <;> simp

private lemma stateAt_normSq_sum {n M T : ℕ} (A : QuantumQueryAlg n M T) (x : Fin n → Bool) :
    ∀ (k : ℕ) (hk : k ≤ T), ∑ s : Fin M, Complex.normSq (stateAt A x k hk s) = 1
  | 0, _ => A.hψ₀
  | k + 1, hk => by
    simp only [stateAt]
    rw [unitary_mulVec_normSq_sum (A.hU ⟨k, hk⟩)]
    simp_rw [oracleApply_normSq]
    exact stateAt_normSq_sum A x k (Nat.le_of_succ_le hk)

lemma finalState_normSq_sum {n M T : ℕ} (A : QuantumQueryAlg n M T) (x : Fin n → Bool) :
    ∑ s : Fin M, Complex.normSq (finalState A x s) = 1 :=
  stateAt_normSq_sum A x T le_rfl

lemma acceptProb_nonneg {n M T : ℕ} (A : QuantumQueryAlg n M T) (x : Fin n → Bool) :
    0 ≤ acceptProb A x :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma acceptProb_le_one {n M T : ℕ} (A : QuantumQueryAlg n M T) (x : Fin n → Bool) :
    acceptProb A x ≤ 1 :=
  (Finset.sum_le_univ_sum_of_nonneg fun s => Complex.normSq_nonneg (finalState A x s)).trans_eq
    (finalState_normSq_sum A x)

end QuantumQueryModel

section BBCMWDegreeBound

private def mulPM {K : Type*} [CommRing K] {n : ℕ}
    (P Q : MultilinearPoly K n) : MultilinearPoly K n :=
  ∑ S : Finset (Fin n), P S • Q.mulMonomialPM S

private lemma mulPM_evalPM {K : Type*} [CommRing K] {n : ℕ}
    (P Q : MultilinearPoly K n) (x : Fin n → Bool) :
    (mulPM P Q).evalPM x = P.evalPM x * Q.evalPM x := by
  unfold mulPM
  rw [MultilinearPoly.evalPM_sum]
  simp_rw [MultilinearPoly.evalPM_smul, MultilinearPoly.mulMonomialPM_evalPM, ← mul_assoc,
    ← Finset.sum_mul]
  rfl

private lemma mulPM_isDegLe {K : Type*} [CommRing K] {n d₁ d₂ : ℕ}
    {P Q : MultilinearPoly K n} (hP : P.IsDegLe d₁) (hQ : Q.IsDegLe d₂) :
    (mulPM P Q).IsDegLe (d₁ + d₂) := by
  refine MultilinearPoly.IsDegLe.sum Finset.univ _ fun S _ => ?_
  by_cases hPS : P S = 0
  · simp [hPS, MultilinearPoly.isDegLe_zero]
  · exact ((MultilinearPoly.mulMonomialPM_isDegLe S hQ).mono
      (Nat.add_le_add_right (hP S hPS) d₂)).smul (P S)

private def conjPoly {n : ℕ} (P : MultilinearPoly ℂ n) : MultilinearPoly ℂ n :=
  fun S => starRingEnd ℂ (P S)

private lemma conjPoly_isDegLe {n d : ℕ} {P : MultilinearPoly ℂ n} (hP : P.IsDegLe d) :
    (conjPoly P).IsDegLe d :=
  fun S hS => hP S fun h => hS (by simp [conjPoly, h])

private lemma conjPoly_evalPM {n : ℕ} (P : MultilinearPoly ℂ n) (x : Fin n → Bool) :
    (conjPoly P).evalPM x = starRingEnd ℂ (P.evalPM x) := by
  unfold MultilinearPoly.evalPM conjPoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [map_mul]
  congr 1
  unfold monomialPM
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => by cases x i <;> simp

private def rePoly {n : ℕ} (P : MultilinearPoly ℂ n) : MultilinearPoly ℝ n :=
  fun S => (P S).re

private lemma rePoly_isDegLe {n d : ℕ} {P : MultilinearPoly ℂ n} (hP : P.IsDegLe d) :
    (rePoly P).IsDegLe d :=
  fun S hS => hP S fun h => hS (by simp [rePoly, h])

private lemma rePoly_evalPM {n : ℕ} (P : MultilinearPoly ℂ n) (x : Fin n → Bool) :
    (rePoly P).evalPM x = (P.evalPM x).re := by
  unfold MultilinearPoly.evalPM rePoly
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hmon : monomialPM ℂ S x = (monomialPM ℝ S x : ℂ) := by
    unfold monomialPM
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun i _ => by cases x i <;> simp
  rw [hmon, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private lemma stateAt_poly_rep {n M T : ℕ} (A : QuantumQueryAlg n M T) :
    ∀ (k : ℕ) (hk : k ≤ T),
      ∃ P : Fin M → MultilinearPoly ℂ n,
        (∀ s : Fin M, (P s).IsDegLe k) ∧
        ∀ (x : Fin n → Bool) (s : Fin M), (P s).evalPM x = stateAt A x k hk s
  | 0, _ => by
    refine ⟨fun s => Pi.single ∅ (A.ψ₀ s),
      fun s => MultilinearPoly.isDegLe_single ∅ (A.ψ₀ s) (by simp), fun x s => ?_⟩
    rw [MultilinearPoly.evalPM_single]; simp [monomialPM, stateAt]
  | k + 1, hk => by
    obtain ⟨P, hPdeg, hPeval⟩ := stateAt_poly_rep A k (Nat.le_of_succ_le hk)
    let Q : Fin M → MultilinearPoly ℂ n := fun s =>
      match A.qIdx s with
      | none => P s
      | some i => (P s).mulMonomialPM {i}
    have hQdeg : ∀ s : Fin M, (Q s).IsDegLe (k + 1) := fun s => by
      dsimp only [Q]
      cases hq : A.qIdx s with
      | none => exact (hPdeg s).mono (Nat.le_succ k)
      | some i => simpa [Nat.add_comm] using MultilinearPoly.mulMonomialPM_isDegLe {i} (hPdeg s)
    have hQeval : ∀ (x : Fin n → Bool) (s : Fin M),
        (Q s).evalPM x = oracleApply A.qIdx x (stateAt A x k (Nat.le_of_succ_le hk)) s := by
      intro x s; dsimp only [Q, oracleApply]
      cases hq : A.qIdx s with
      | none => exact hPeval x s
      | some i => rw [MultilinearPoly.mulMonomialPM_evalPM, hPeval x s]; simp [monomialPM]
    refine ⟨fun s => ∑ r : Fin M, A.U ⟨k, hk⟩ s r • Q r,
      fun s => MultilinearPoly.IsDegLe.sum Finset.univ _ fun r _ => (hQdeg r).smul _,
      fun x s => ?_⟩
    rw [MultilinearPoly.evalPM_sum]
    simp_rw [MultilinearPoly.evalPM_smul, hQeval]; rfl

/-- **BBCMW Polynomial Degree Bound (Beals–Buhrman–Cleve–Mosca–de Wolf, 1998/2001)**:
The acceptance probability of any `T`-query quantum algorithm is represented exactly on
`{0, 1}^n` by a real multilinear polynomial of degree at most `2 * T`. -/
theorem bbcmw_degree_bound {n M T : ℕ} (A : QuantumQueryAlg n M T) :
    ∃ P : MultilinearPoly ℝ n,
      P.IsDegLe (2 * T) ∧ ∀ x : Fin n → Bool, P.eval01 x = acceptProb A x := by
  obtain ⟨P, hPdeg, hPeval⟩ := stateAt_poly_rep A T le_rfl
  let R : MultilinearPoly ℝ n :=
    ∑ s ∈ A.Acc, rePoly (mulPM (P s) (conjPoly (P s)))
  have hRdeg : R.IsDegLe (2 * T) :=
    MultilinearPoly.IsDegLe.sum A.Acc _ fun s _ => by
      have hmul := mulPM_isDegLe (hPdeg s) (conjPoly_isDegLe (hPdeg s))
      rw [← two_mul] at hmul
      exact rePoly_isDegLe hmul
  refine ⟨R.toPoly01, MultilinearPoly.toPoly01_isDegLe hRdeg, fun x => ?_⟩
  rw [MultilinearPoly.toPoly01_eval01]
  dsimp only [R, acceptProb, finalState]
  rw [MultilinearPoly.evalPM_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [rePoly_evalPM, mulPM_evalPM, conjPoly_evalPM, hPeval x s, Complex.mul_conj,
    Complex.ofReal_re]

end BBCMWDegreeBound

section SymmetrizationAndLowerBounds

/-- Falling-factorial polynomial evaluating to `k.choose d` at every natural number `k`. -/
private noncomputable def binomPoly (d : ℕ) : Polynomial ℝ :=
  Polynomial.C ((d.factorial : ℝ)⁻¹) *
    ∏ j ∈ Finset.range d, (Polynomial.X - Polynomial.C (j : ℝ))

private lemma binomPoly_natDegree_le (d : ℕ) : (binomPoly d).natDegree ≤ d := by
  unfold binomPoly
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le (Finset.range d)
    fun j => Polynomial.X - Polynomial.C (j : ℝ)).trans ?_
  have hle : ∑ j ∈ Finset.range d, (Polynomial.X - Polynomial.C (j : ℝ)).natDegree ≤
      ∑ _j ∈ Finset.range d, 1 := Finset.sum_le_sum fun j _ => by
    have hsub : (Polynomial.X - Polynomial.C (j : ℝ)).natDegree ≤
        max (Polynomial.X : Polynomial ℝ).natDegree (Polynomial.C (j : ℝ)).natDegree :=
      Polynomial.natDegree_sub_le _ _
    simpa using hsub
  simpa using hle

private lemma binomPoly_eval_nat (d k : ℕ) :
    (binomPoly d).eval (k : ℝ) = (k.choose d : ℝ) := by
  unfold binomPoly
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  simp_rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  by_cases hkd : d ≤ k
  · have hprod : ∀ m, m ≤ k →
        ∏ j ∈ Finset.range m, ((k : ℝ) - (j : ℝ)) = (k.descFactorial m : ℝ) := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [Finset.prod_range_succ, ih (Nat.le_of_succ_le hm), Nat.descFactorial_succ,
          Nat.cast_mul, Nat.cast_sub (Nat.le_of_succ_le hm)]
        ring
    rw [hprod d hkd, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    have hfac : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    field_simp [hfac]
  · have hlt : k < d := Nat.lt_of_not_ge hkd
    rw [Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (sub_self (k : ℝ)), mul_zero,
      Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]

/-- Minsky–Papert symmetrization of a multilinear `{0, 1}`-polynomial `P`. -/
private noncomputable def symPoly {n : ℕ} (P : MultilinearPoly ℝ n) : Polynomial ℝ :=
  ∑ S : Finset (Fin n), Polynomial.C (P S / (n.choose S.card : ℝ)) * binomPoly S.card

private lemma symPoly_natDegree_le {n D : ℕ} {P : MultilinearPoly ℝ n} (hP : P.IsDegLe D) :
    (symPoly P).natDegree ≤ D := by
  unfold symPoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le D, fun S _ => ?_⟩
  by_cases hPS : P S = 0
  · simp [hPS]
  · exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((binomPoly_natDegree_le S.card).trans (hP S hPS))

private lemma card_powersetCard_filter_subset {n k : ℕ} (S : Finset (Fin n)) :
    (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun B => S ⊆ B)).card =
      if S.card ≤ k then (n - S.card).choose (k - S.card) else 0 := by
  split_ifs with hSk
  · have hbij :
        (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun B => S ⊆ B)).card =
          (Sᶜ.powersetCard (k - S.card)).card := by
      refine Finset.card_bij (fun B _ => B \ S) ?_ ?_ ?_
      · intro B hB
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hB
        exact Finset.mem_powersetCard.mpr
          ⟨fun i hi => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2,
            by rw [Finset.card_sdiff_of_subset hB.2, hB.1]⟩
      · intro B₁ hB₁ B₂ hB₂ heq
        simp only [Finset.mem_filter] at hB₁ hB₂
        rw [← Finset.sdiff_union_of_subset hB₁.2, ← Finset.sdiff_union_of_subset hB₂.2, heq]
      · intro R hR
        rw [Finset.mem_powersetCard] at hR
        have hdisj : Disjoint R S := Finset.disjoint_left.mpr fun i hiR hiS =>
          (Finset.mem_compl.mp (hR.1 hiR)) hiS
        refine ⟨R ∪ S, ?_, Finset.union_sdiff_cancel_right hdisj⟩
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        exact ⟨by rw [Finset.card_union_of_disjoint hdisj, hR.2]; omega, Finset.subset_union_right⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin]
  · exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun B hB hSB =>
      hSk ((Finset.card_le_card hSB).trans_eq (Finset.mem_powersetCard.mp hB).2))

/-- **Minsky–Papert Symmetrization Identity**: at every Hamming weight `k ≤ n`,
`(symPoly P).eval k` equals the average of `P.eval01` over all weight-`k` Boolean inputs. -/
private lemma symPoly_eval_nat {n : ℕ} (P : MultilinearPoly ℝ n) {k : ℕ} (hk : k ≤ n) :
    (symPoly P).eval (k : ℝ) =
      (∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard k, P.eval01 (boolOfFinset B)) /
        (n.choose k : ℝ) := by
  let W := (Finset.univ : Finset (Fin n)).powersetCard k
  have hnk : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  rw [eq_div_iff hnk]
  have hsum : ∑ B ∈ W, P.eval01 (boolOfFinset B) =
      ∑ S : Finset (Fin n), P S * ((W.filter (fun B => S ⊆ B)).card : ℝ) := by
    calc
      ∑ B ∈ W, P.eval01 (boolOfFinset B)
        = ∑ B ∈ W, ∑ S : Finset (Fin n), if S ⊆ B then P S else 0 :=
          Finset.sum_congr rfl fun B _ => by
            rw [eval01_eq_sum_powerset, supportSet_boolOfFinset, ← Finset.sum_filter]
            congr 1; ext S; simp
      _ = ∑ S : Finset (Fin n), ∑ B ∈ W, if S ⊆ B then P S else 0 := Finset.sum_comm
      _ = ∑ S : Finset (Fin n), P S * ((W.filter (fun B => S ⊆ B)).card : ℝ) :=
          Finset.sum_congr rfl fun S _ => by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  change (symPoly P).eval (k : ℝ) * (n.choose k : ℝ) = ∑ B ∈ W, P.eval01 (boolOfFinset B)
  rw [hsum]; unfold symPoly
  rw [Polynomial.eval_finsetSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, binomPoly_eval_nat, card_powersetCard_filter_subset]
  have hSn : S.card ≤ n := by simpa using Finset.card_le_univ S
  have hnS : (n.choose S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hSn).ne'
  by_cases hSk : S.card ≤ k
  · simp only [hSk, ↓reduceIte]
    have hchR : (n.choose k : ℝ) * (k.choose S.card : ℝ) =
        (n.choose S.card : ℝ) * ((n - S.card).choose (k - S.card) : ℝ) := by
      exact_mod_cast Nat.choose_mul (n := n) hSk
    field_simp [hnS]
    rw [mul_assoc, mul_comm (k.choose S.card : ℝ), hchR, ← mul_assoc]
  · simp only [hSk, ↓reduceIte, Nat.cast_zero, mul_zero]
    rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hSk)]; simp

private lemma parity01_boolOfFinset {n : ℕ} (B : Finset (Fin n)) :
    parity01 ℝ n (boolOfFinset B) = if Even B.card then 0 else 1 := by
  have hpm : parityPM ℝ n (boolOfFinset B) = (-1 : ℝ) ^ B.card := by
    unfold parityPM boolOfFinset
    rw [← Finset.prod_const, ← Finset.prod_filter]
    congr 1; ext i; simp
  unfold parity01; rw [hpm]
  split_ifs with h
  · rw [h.neg_one_pow]; norm_num
  · rw [(Nat.not_even_iff_odd.mp h).neg_one_pow]; norm_num

private lemma exists_root_Ioo_of_sign_change (r : Polynomial ℝ) {a b : ℝ} (hab : a ≤ b)
    (h : (r.eval a < 0 ∧ 0 < r.eval b) ∨ (0 < r.eval a ∧ r.eval b < 0)) :
    ∃ z ∈ Set.Ioo a b, r.eval z = 0 := by
  have hcont : ContinuousOn (fun x => r.eval x) (Set.Icc a b) := r.continuous.continuousOn
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨z, hz, hzeq⟩ := intermediate_value_Icc hab hcont ⟨le_of_lt ha, le_of_lt hb⟩
    exact ⟨z, ⟨lt_of_le_of_ne hz.1 fun e => by rw [← e] at hzeq; linarith,
      lt_of_le_of_ne hz.2 fun e => by rw [e] at hzeq; linarith⟩, hzeq⟩
  · obtain ⟨z, hz, hzeq⟩ := intermediate_value_Icc' hab hcont ⟨le_of_lt hb, le_of_lt ha⟩
    exact ⟨z, ⟨lt_of_le_of_ne hz.1 fun e => by rw [← e] at hzeq; linarith,
      lt_of_le_of_ne hz.2 fun e => by rw [e] at hzeq; linarith⟩, hzeq⟩

/-- **Bounded-Error Quantum Query Lower Bound for `PARITY_n`** (Beals et al., 1998/2001):
Any quantum algorithm making `T` queries that approximates `PARITY_n` within additive error
`ε < 1 / 2` on every input satisfies `n ≤ 2 * T`. -/
theorem parity_bounded_error_quantum_query_lower_bound {n M T : ℕ}
    (A : QuantumQueryAlg n M T) {ε : ℝ} (hε : ε < 1 / 2)
    (happrox : ∀ x : Fin n → Bool, |acceptProb A x - parity01 ℝ n x| ≤ ε) :
    n ≤ 2 * T := by
  obtain ⟨P, hPdeg, hPeval⟩ := bbcmw_degree_bound A
  let r : Polynomial ℝ := symPoly P - Polynomial.C (1 / 2 : ℝ)
  have hsign : ∀ k : ℕ, k ≤ n →
      (Even k → r.eval (k : ℝ) < 0) ∧ (Odd k → 0 < r.eval (k : ℝ)) := by
    intro k hk
    let W := (Finset.univ : Finset (Fin n)).powersetCard k
    have hnk_pos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
    have hcard : W.card = n.choose k := by simp [W]
    have hreval : r.eval (k : ℝ) = (∑ B ∈ W, P.eval01 (boolOfFinset B)) / (n.choose k : ℝ) - 1 / 2 := by
      simp [r, symPoly_eval_nat P hk, W]
    rw [hreval]
    constructor
    · intro hev
      have hsum : ∑ B ∈ W, P.eval01 (boolOfFinset B) ≤ (n.choose k : ℝ) * ε := by
        calc
          _ ≤ ∑ _B ∈ W, ε := Finset.sum_le_sum fun B hB => by
            have habs := happrox (boolOfFinset B)
            rw [← hPeval, parity01_boolOfFinset, (Finset.mem_powersetCard.mp hB).2,
              if_pos hev, sub_zero] at habs
            exact (abs_le.mp habs).2
          _ = (n.choose k : ℝ) * ε := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
      linarith [(div_le_iff₀ hnk_pos).mpr (by linarith : _ ≤ ε * (n.choose k : ℝ))]
    · intro hodd
      have hsum : (n.choose k : ℝ) * (1 - ε) ≤ ∑ B ∈ W, P.eval01 (boolOfFinset B) := by
        calc
          (n.choose k : ℝ) * (1 - ε) = ∑ _B ∈ W, (1 - ε) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
          _ ≤ _ := Finset.sum_le_sum fun B hB => by
            have habs := happrox (boolOfFinset B)
            rw [← hPeval, parity01_boolOfFinset, (Finset.mem_powersetCard.mp hB).2,
              if_neg (Nat.not_even_iff_odd.mpr hodd)] at habs
            linarith [(abs_le.mp habs).1]
      linarith [(le_div_iff₀ hnk_pos).mpr (by linarith : (1 - ε) * (n.choose k : ℝ) ≤ _)]
  have hr_ne : r ≠ 0 := by
    intro hzero
    have h0 : r.eval 0 < 0 := by simpa using (hsign 0 (Nat.zero_le n)).1 ⟨0, rfl⟩
    rw [hzero, Polynomial.eval_zero] at h0
    exact lt_irrefl 0 h0
  have hroot_ex : ∀ k : Fin n, ∃ z ∈ Set.Ioo (k.1 : ℝ) ((k.1 : ℝ) + 1), r.eval z = 0 := by
    intro k
    refine exists_root_Ioo_of_sign_change r (by linarith) ?_
    rcases Nat.even_or_odd k.1 with hev | hodd
    · exact Or.inl ⟨(hsign k.1 (Nat.le_of_lt k.2)).1 hev, by
        simpa [Nat.cast_add, Nat.cast_one] using (hsign (k.1 + 1) k.2).2 hev.add_one⟩
    · exact Or.inr ⟨(hsign k.1 (Nat.le_of_lt k.2)).2 hodd, by
        simpa [Nat.cast_add, Nat.cast_one] using (hsign (k.1 + 1) k.2).1 hodd.add_one⟩
  choose z hzIoo hzroot using hroot_ex
  have hz_inj : Function.Injective z := fun i j hij => by
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [(hzIoo i).2, (hzIoo j).1]
    · have : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith [(hzIoo j).2, (hzIoo i).1]
  have hsub : (Finset.univ.image z) ⊆ r.roots.toFinset := fun w hw => by
    rcases Finset.mem_image.mp hw with ⟨k, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hr_ne]
    exact hzroot k
  have hr_deg : r.natDegree ≤ 2 * T :=
    ((Polynomial.natDegree_sub_le _ _).trans (by simp)).trans (symPoly_natDegree_le hPdeg)
  calc
    n = (Finset.univ : Finset (Fin n)).card := (Finset.card_fin n).symm
    _ = (Finset.univ.image z).card := (Finset.card_image_of_injective _ hz_inj).symm
    _ ≤ r.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ r.roots.card := Multiset.toFinset_card_le _
    _ ≤ r.natDegree := Polynomial.card_roots' r
    _ ≤ 2 * T := hr_deg

/-- **Exact Quantum Query Lower Bound for `OR_n`** (Beals et al., 1998/2001):
Any exact quantum query algorithm computing `OR_n` makes at least `n / 2` queries
(`n ≤ 2 * T`). -/
theorem or_exact_quantum_query_lower_bound {n M T : ℕ}
    (A : QuantumQueryAlg n M T)
    (hexact : ∀ x : Fin n → Bool, acceptProb A x = orFunc ℝ n x) :
    n ≤ 2 * T := by
  obtain ⟨P, hPdeg, hPeval⟩ := bbcmw_degree_bound A
  have hEq : P.eval01 = orFunc ℝ n := funext fun x => (hPeval x).trans (hexact x)
  have hdeg_eq : P.degree = n := orFunc_degree_eq_n ℝ n P hEq
  have hdeg_le : P.degree ≤ 2 * T := (MultilinearPoly.isDegLe_iff_degree_le P).mp hPdeg
  omega

end SymmetrizationAndLowerBounds

end ComplexityTheory.QuantumQueryLowerBounds
