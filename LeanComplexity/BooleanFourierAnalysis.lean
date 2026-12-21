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

public import LeanComplexity.SwitchingLemma
public import LeanComplexity.AC0ParityLowerBound
public import LeanComplexity.PCPTheorem
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analysis of Boolean Functions: Walsh–Fourier Expansion, Hypercontractivity, KKL, Kalai–Arrow, and LMN (`[PROVED]`)

This module develops the classical real-valued Walsh–Fourier analysis of Boolean functions on the
hypercube `Fin n → Bool` (encoded in `{-1, +1}` via `pmOne`), building directly on
`LeanComplexity.SwitchingLemma`, `LeanComplexity.AC0ParityLowerBound`, and
`LeanComplexity.PCPTheorem`.

## Structure & Epistemic Status

All results formalized in this file are classical, previously published theorems (`[PROVED]`).
This module makes no claim of progress toward `P ≠ NP`.

1. **Section 1 — Walsh–Fourier Expansion & Bridge to `PCPTheorem.whCoeff` (`[PROVED]`):**
   - `pmOne`, `expect`, `expectedPow2`, `expectedPow4`, `variance`, `chi`, and `fourierCoeff`.
   - `chi_orthonormal`, `fourier_inversion`, `fourierCoeff_unique`, `plancherel`, `parseval`,
     `variance_eq_sum_nonempty`.
   - Exact agreement with `PCPTheorem.whChar` and `PCPTheorem.whCoeff` under the bijection
     `Bool ≃ ZMod 2`.

2. **Section 2 — Coordinate Influences & Poincaré Inequality (`[PROVED]`):**
   - `flipCoord`, `deriv`, `influence`, `totalInfluence`, `maxInfluence`.
   - `influence_eq_prob_diff_of_pmOne` (combinatorial edge-boundary interpretation for `±1`-valued
     functions).
   - `influence_eq_fourier`, `totalInfluence_eq_fourier`, and `poincare_inequality`
     (`variance f ≤ totalInfluence f`).

3. **Section 3 — Noise Operator, Bonami–Beckner `(2,4)`-Hypercontractivity, Bonami's Lemma, and KKL (1988) (`[PROVED]`):**
   - `noiseOp`, `fourierCoeff_noiseOp`, `noiseOp_one`, `noiseOp_zero`, `noiseOp_comp`, and the
     single-coordinate recursion on `Fin (n + 1) → Bool`.
   - `hypercontractivity_2_4`: `expectedPow4 (noiseOp ρ f) ≤ (expectedPow2 f) ^ 2` for `ρ ^ 2 ≤ 1 / 3`
     by induction on `n`.
   - `bonami_degree_d`: for degree-`≤ d` functions, `expectedPow4 f ≤ 9 ^ d * (expectedPow2 f) ^ 2`.
   - `kkl_talagrand_ineq` and `kkl_max_influence`: explicit constant lower bound
     `(1 / 32) * variance f * Real.log n / n ≤ maxInfluence f` for all `±1`-valued `f`.

4. **Section 4 — Kalai's (2002) Fourier Proof of Arrow's Theorem (`[PROVED]`):**
   - `ValidRanking`, `nae3`, `condorcetRationalProb`, `HasZeroCondorcetCycles`.
   - `kalai_nae_identity`: exact Fourier formula for the probability of a rational social outcome
     over all `6 ^ n` voter profiles.
   - `arrows_theorem_fourier`: every non-constant `±1`-valued social choice function with zero
     Condorcet cycles is a dictator or anti-dictator.

5. **Section 5 — LMN (1993) Fourier Concentration (`[PROVED]`):**
   - `dt_fourierCoeff_eq_zero_of_gt_depth` and `dt_fourierWeight_ge_depth_succ_eq_zero` on
     `ComplexityTheory.DecisionTree`.
   - `random_restriction_fourier_weight` and `random_restriction_fourier_tail_lower_bound` over
     `ComplexityTheory.restrictionsWithStars n s` (via hypergeometric variance and Chebyshev).
   - `lmn_dnf_fourier_tail_of_switching` and `lmn_dnf_fourier_tail` via
     `ComplexityTheory.switching_lemma_nat`.
   - `ac0_restricted_dnf_fourier_tail` bridging `AC0ParityLowerBound.AC0Circuit` via
     `AC0ParityLowerBound.hastad_iterated_collapse` and
     `AC0ParityLowerBound.output_to_dnf_of_collapsedAt`.

6. **Section 6 — Concrete Non-Vacuity & Tightness Witnesses (`[PROVED]`):**
   - `dictator_witness`, `parity_witness`, `maj3_fourier_witness`, and
     `hypercontractivity_tight_witness` (exact equality at `ρ = 1 / √3` plus sharpness showing
     violation for every `ρ ^ 2 > 1 / 3`).
-/

@[expose] public section

namespace ComplexityTheory.BooleanFourierAnalysis

open ComplexityTheory

/-! ## Section 1: Real-Valued Walsh–Fourier Expansion on `Fin n → Bool` -/

/-- Sign encoding of Booleans in `{-1, +1}`: `false ↦ 1`, `true ↦ -1`. -/
def pmOne (b : Bool) : ℝ :=
  if b then -1 else 1

@[simp]
lemma pmOne_false : pmOne false = 1 := rfl

@[simp]
lemma pmOne_true : pmOne true = -1 := rfl

lemma pmOne_not (b : Bool) : pmOne (!b) = -pmOne b := by
  cases b <;> norm_num [pmOne]

lemma pmOne_xor (a b : Bool) : pmOne (xor a b) = pmOne a * pmOne b := by
  cases a <;> cases b <;> norm_num [pmOne]

lemma pmOne_mul_self (b : Bool) : pmOne b * pmOne b = 1 := by
  cases b <;> norm_num [pmOne]

lemma pmOne_sq (b : Bool) : pmOne b ^ 2 = 1 := by
  cases b <;> norm_num [pmOne]

lemma pmOne_eq_one_or_neg_one (b : Bool) : pmOne b = 1 ∨ pmOne b = -1 := by
  cases b <;> simp [pmOne]

/-- A real-valued function on the hypercube is Boolean (`±1`-valued). -/
def IsPmOneValued {n : ℕ} (f : (Fin n → Bool) → ℝ) : Prop :=
  ∀ x, f x = 1 ∨ f x = -1

lemma IsPmOneValued.sq_eq_one {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsPmOneValued f)
    (x : Fin n → Bool) : f x ^ 2 = 1 := by
  rcases hf x with h | h <;> simp [h]

lemma IsPmOneValued.comp {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsPmOneValued f)
    (g : (Fin n → Bool) → (Fin n → Bool)) : IsPmOneValued (fun x => f (g x)) :=
  fun x => hf (g x)

lemma isPmOneValued_pmOne_comp {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsPmOneValued (fun x => pmOne (f x)) :=
  fun x => pmOne_eq_one_or_neg_one (f x)

/-- Expectation under the uniform distribution on `Fin n → Bool`. -/
noncomputable def expect {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  (∑ x : Fin n → Bool, f x) / (2 : ℝ) ^ n

/-- Second moment `E[f^2]`. -/
noncomputable def expectedPow2 {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  expect (fun x => f x ^ 2)

/-- Fourth moment `E[f^4]`. -/
noncomputable def expectedPow4 {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  expect (fun x => f x ^ 4)

/-- Variance `Var(f) = E[(f - E[f])^2]`. -/
noncomputable def variance {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  expect (fun x => (f x - expect f) ^ 2)

private lemma two_pow_pos_real (n : ℕ) : (0 : ℝ) < (2 : ℝ) ^ n := by positivity

private lemma two_pow_ne_zero_real (n : ℕ) : (2 : ℝ) ^ n ≠ 0 :=
  ne_of_gt (two_pow_pos_real n)

private lemma sum_div_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    (∑ i ∈ s, f i) / c = ∑ i ∈ s, f i / c := by
  simp_rw [div_eq_mul_inv, Finset.sum_mul]

@[simp]
lemma card_bool_fun (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by
  simp [Fintype.card_bool, Fintype.card_fin]

lemma expect_const {n : ℕ} (c : ℝ) : expect (fun _ : Fin n → Bool => c) = c := by
  simp only [expect, Finset.sum_const, Finset.card_univ, card_bool_fun, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  field_simp [two_pow_ne_zero_real n]

lemma expect_add {n : ℕ} (f g : (Fin n → Bool) → ℝ) :
    expect (fun x => f x + g x) = expect f + expect g := by
  simp only [expect, Finset.sum_add_distrib, add_div]

lemma expect_sub {n : ℕ} (f g : (Fin n → Bool) → ℝ) :
    expect (fun x => f x - g x) = expect f - expect g := by
  simp only [expect, Finset.sum_sub_distrib, sub_div]

lemma expect_neg {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    expect (fun x => -f x) = -expect f := by
  simp only [expect, Finset.sum_neg_distrib, neg_div]

lemma expect_const_mul {n : ℕ} (c : ℝ) (f : (Fin n → Bool) → ℝ) :
    expect (fun x => c * f x) = c * expect f := by
  simp only [expect, ← Finset.mul_sum, mul_div_assoc]

lemma expect_mul_const {n : ℕ} (f : (Fin n → Bool) → ℝ) (c : ℝ) :
    expect (fun x => f x * c) = expect f * c := by
  simp only [expect, ← Finset.sum_mul, mul_div_right_comm]

lemma expect_div_const {n : ℕ} (f : (Fin n → Bool) → ℝ) (c : ℝ) :
    expect (fun x => f x / c) = expect f / c := by
  simp only [expect, ← sum_div_eq]
  ring

lemma expect_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin n → Bool) → ℝ) :
    expect (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, expect (f i) := by
  simp only [expect, ← sum_div_eq]
  rw [Finset.sum_comm]

lemma expect_nonneg {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ expect f :=
  div_nonneg (Finset.sum_nonneg fun x _ => hf x) (le_of_lt (two_pow_pos_real n))

lemma expect_mono {n : ℕ} {f g : (Fin n → Bool) → ℝ} (hfg : ∀ x, f x ≤ g x) :
    expect f ≤ expect g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hfg x) (le_of_lt (two_pow_pos_real n))

lemma expectedPow2_nonneg {n : ℕ} (f : (Fin n → Bool) → ℝ) : 0 ≤ expectedPow2 f :=
  expect_nonneg fun x => sq_nonneg (f x)

lemma expectedPow4_nonneg {n : ℕ} (f : (Fin n → Bool) → ℝ) : 0 ≤ expectedPow4 f :=
  expect_nonneg fun x => by positivity

lemma variance_nonneg {n : ℕ} (f : (Fin n → Bool) → ℝ) : 0 ≤ variance f :=
  expect_nonneg fun _ => sq_nonneg _

lemma expectedPow2_eq_one_of_pmOne {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsPmOneValued f) :
    expectedPow2 f = 1 := by
  simp only [expectedPow2]
  have h : (fun x => f x ^ 2) = fun _ => (1 : ℝ) := funext hf.sq_eq_one
  rw [h, expect_const]

lemma variance_eq_expect_sq_sub_sq {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    variance f = expectedPow2 f - (expect f) ^ 2 := by
  simp only [variance, expectedPow2]
  have h : (fun x => (f x - expect f) ^ 2) =
      fun x => f x ^ 2 - (2 * expect f) * f x + (expect f) ^ 2 := by
    funext x; ring
  rw [h, expect_add, expect_sub, expect_const_mul, expect_const]
  ring

lemma variance_le_one_of_pmOne {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsPmOneValued f) :
    variance f ≤ 1 := by
  rw [variance_eq_expect_sq_sub_sq, expectedPow2_eq_one_of_pmOne hf]
  nlinarith [sq_nonneg (expect f)]

/-- Discrete Cauchy–Schwarz inequality for uniform expectations on `Fin n → Bool`. -/
lemma expect_mul_sq_le {n : ℕ} (f g : (Fin n → Bool) → ℝ) :
    (expect (fun x => f x * g x)) ^ 2 ≤ expectedPow2 f * expectedPow2 g := by
  simp only [expect, expectedPow2]
  rw [div_pow, div_mul_div_comm, ← pow_add, ← two_mul, mul_comm 2 n, pow_mul, ← pow_mul]
  have hcs : (∑ x : Fin n → Bool, f x * g x) ^ 2 ≤
      (∑ x : Fin n → Bool, f x ^ 2) * (∑ x : Fin n → Bool, g x ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  have hden : (0 : ℝ) ≤ ((2 : ℝ) ^ n) ^ 2 := sq_nonneg _
  have hden2 : (2 : ℝ) ^ (n * 2) = ((2 : ℝ) ^ n) ^ 2 := by rw [pow_mul]
  rw [hden2]
  exact div_le_div_of_nonneg_right hcs hden

/-- Decompose expectation on `Fin (n + 1) → Bool` by splitting on coordinate `0`. -/
lemma expect_succ {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    expect f = expect (fun y : Fin n → Bool => (f (Fin.cons false y) + f (Fin.cons true y)) / 2) := by
  let e : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun x => (x 0, fun i => x i.succ)
      left_inv := fun ⟨b, y⟩ => by simp
      right_inv := fun x => by
        funext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j; simp }
  simp only [expect]
  rw [← Fintype.sum_equiv e (fun p => f (e p)) f (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, e, Equiv.coe_fn_mk, ← Finset.sum_add_distrib, ← sum_div_eq]
  have hcomm : ∑ x : Fin n → Bool, (f (Fin.cons true x) + f (Fin.cons false x)) =
      ∑ x : Fin n → Bool, (f (Fin.cons false x) + f (Fin.cons true x)) :=
    Finset.sum_congr rfl fun _ _ => add_comm _ _
  rw [hcomm, pow_succ]
  ring

/-- Walsh–Fourier parity character `χ_S(x) = ∏_{i ∈ S} pmOne (x i)`. -/
def chi {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, pmOne (x i)

@[simp]
lemma chi_empty {n : ℕ} (x : Fin n → Bool) : chi (∅ : Finset (Fin n)) x = 1 := by
  simp [chi]

@[simp]
lemma chi_singleton {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    chi {i} x = pmOne (x i) := by
  simp [chi]

lemma chi_insert_of_notMem {n : ℕ} {i : Fin n} {S : Finset (Fin n)} (h : i ∉ S)
    (x : Fin n → Bool) : chi (insert i S) x = pmOne (x i) * chi S x := by
  simp [chi, Finset.prod_insert h]

lemma chi_sq {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : chi S x ^ 2 = 1 := by
  simp only [chi, ← Finset.prod_pow, pmOne_sq, Finset.prod_const_one]

lemma chi_mul_self {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    chi S x * chi S x = 1 := by
  simpa [sq] using chi_sq S x

lemma chi_mul_chi {n : ℕ} (S T : Finset (Fin n)) (x : Fin n → Bool) :
    chi S x * chi T x = chi (symmDiff S T) x := by
  classical
  have hS : S = (S \ T) ∪ (S ∩ T) := (Finset.sdiff_union_inter S T).symm
  have hT : T = (T \ S) ∪ (S ∩ T) := by rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter T S).symm
  have hSD : symmDiff S T = (S \ T) ∪ (T \ S) := Finset.symmDiff_def S T
  have hd1 : Disjoint (S \ T) (S ∩ T) := Finset.disjoint_sdiff_inter S T
  have hd2 : Disjoint (T \ S) (S ∩ T) := by rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter T S
  have hd3 : Disjoint (S \ T) (T \ S) := disjoint_sdiff_sdiff
  have h1 : chi S x = chi (S \ T) x * chi (S ∩ T) x := by
    conv_lhs => rw [hS]
    simp [chi, Finset.prod_union hd1]
  have h2 : chi T x = chi (T \ S) x * chi (S ∩ T) x := by
    conv_lhs => rw [hT]
    simp [chi, Finset.prod_union hd2]
  have h3 : chi (symmDiff S T) x = chi (S \ T) x * chi (T \ S) x := by
    rw [hSD]
    simp [chi, Finset.prod_union hd3]
  rw [h1, h2, h3]
  have hsq : chi (S ∩ T) x * chi (S ∩ T) x = 1 := chi_mul_self (S ∩ T) x
  calc
    chi (S \ T) x * chi (S ∩ T) x * (chi (T \ S) x * chi (S ∩ T) x)
        = chi (S \ T) x * chi (T \ S) x * (chi (S ∩ T) x * chi (S ∩ T) x) := by ring
    _ = chi (S \ T) x * chi (T \ S) x := by rw [hsq, mul_one]

lemma chi_xor {n : ℕ} (S : Finset (Fin n)) (x y : Fin n → Bool) :
    chi S (fun i => xor (x i) (y i)) = chi S x * chi S y := by
  simp only [chi, pmOne_xor, Finset.prod_mul_distrib]

/-- Flip coordinate `i` of a Boolean input vector `x`. -/
def flipCoord {n : ℕ} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update x i (!x i)

lemma flipCoord_involutive {n : ℕ} (i : Fin n) :
    Function.Involutive (fun x : Fin n → Bool => flipCoord x i) := by
  intro x
  funext j
  by_cases hj : j = i
  · subst hj; simp [flipCoord]
  · simp [flipCoord, hj]

lemma expect_flipCoord {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ) :
    expect (fun x => f (flipCoord x i)) = expect f := by
  let e : (Fin n → Bool) ≃ (Fin n → Bool) := (flipCoord_involutive i).toPerm
  simp only [expect]
  congr 1
  exact Fintype.sum_equiv e (fun x => f (e x)) f (fun _ => rfl)

lemma chi_flipCoord_of_mem {n : ℕ} {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S)
    (x : Fin n → Bool) : chi S (flipCoord x i) = -chi S x := by
  have hS : S = insert i (S.erase i) := (Finset.insert_erase hi).symm
  conv_lhs => rw [hS]
  conv_rhs => rw [hS]
  rw [chi_insert_of_notMem (Finset.notMem_erase i S),
      chi_insert_of_notMem (Finset.notMem_erase i S)]
  have hrest : chi (S.erase i) (flipCoord x i) = chi (S.erase i) x := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [flipCoord, hne]
  rw [hrest]
  simp [flipCoord, pmOne_not]

lemma chi_flipCoord_of_notMem {n : ℕ} {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S)
    (x : Fin n → Bool) : chi S (flipCoord x i) = chi S x := by
  refine Finset.prod_congr rfl fun j hj => ?_
  have hne : j ≠ i := fun h => hi (h ▸ hj)
  simp [flipCoord, hne]

lemma expect_chi_eq_ite {n : ℕ} (S : Finset (Fin n)) :
    expect (chi S) = if S = ∅ then 1 else 0 := by
  by_cases hS : S = ∅
  · subst hS
    simp only [ite_true]
    have h : chi (∅ : Finset (Fin n)) = fun _ => (1 : ℝ) := funext chi_empty
    rw [h, expect_const]
  · simp only [hS, ite_false]
    rcases Finset.nonempty_iff_ne_empty.mpr hS with ⟨i, hi⟩
    have h1 : expect (fun x => chi S (flipCoord x i)) = expect (chi S) := expect_flipCoord i (chi S)
    have h2 : expect (fun x => chi S (flipCoord x i)) = -expect (chi S) := by
      have heq : (fun x => chi S (flipCoord x i)) = fun x => -chi S x :=
        funext (chi_flipCoord_of_mem hi)
      rw [heq, expect_neg]
    linarith

/-- Orthonormality of the Walsh–Fourier characters under the uniform expectation. -/
theorem chi_orthonormal {n : ℕ} (S T : Finset (Fin n)) :
    expect (fun x => chi S x * chi T x) = if S = T then 1 else 0 := by
  have h : (fun x => chi S x * chi T x) = chi (symmDiff S T) := funext (chi_mul_chi S T)
  rw [h, expect_chi_eq_ite]
  by_cases hST : S = T
  · simp [hST]
  · have hne : symmDiff S T ≠ ∅ := by
      rw [← Finset.bot_eq_empty, ne_eq, symmDiff_eq_bot]; exact hST
    simp [hST, hne]

/-- Dual character sum orthogonality: `∑ S, χ_S(z) = 2 ^ n` if `z = 0`, else `0`. -/
lemma sum_chi_eq_ite {n : ℕ} (z : Fin n → Bool) :
    ∑ S : Finset (Fin n), chi S z = if z = fun _ => false then (2 : ℝ) ^ n else 0 := by
  by_cases hz : z = fun _ => false
  · subst hz
    simp only [ite_true, chi, pmOne_false, Finset.prod_const_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat]
  · simp only [hz, ite_false]
    have hex : ∃ i : Fin n, z i = true := by
      by_contra hall
      push Not at hall
      apply hz
      funext i
      cases h : z i <;> simp_all
    rcases hex with ⟨i, hi⟩
    let e : Finset (Fin n) ≃ Finset (Fin n) :=
      { toFun := fun S => symmDiff S {i}
        invFun := fun S => symmDiff S {i}
        left_inv := fun S => by simp
        right_inv := fun S => by simp }
    have h1 : ∑ S : Finset (Fin n), chi S z = ∑ S : Finset (Fin n), chi (symmDiff S {i}) z :=
      (Fintype.sum_equiv e (fun S => chi (e S) z) (fun S => chi S z) (fun _ => rfl)).symm
    have h2 : ∑ S : Finset (Fin n), chi (symmDiff S {i}) z =
        -∑ S : Finset (Fin n), chi S z := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← chi_mul_chi, chi_singleton, hi, pmOne_true]
      ring
    linarith

/-- The Walsh–Fourier coefficient `f̂(S) = E_x[f(x) χ_S(x)]`. -/
noncomputable def fourierCoeff {n : ℕ} (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  expect (fun x => f x * chi S x)

lemma fourierCoeff_empty {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    fourierCoeff f ∅ = expect f := by
  simp [fourierCoeff]

lemma fourierCoeff_const {n : ℕ} (c : ℝ) (S : Finset (Fin n)) :
    fourierCoeff (fun _ => c) S = if S = ∅ then c else 0 := by
  simp only [fourierCoeff, expect_const_mul, expect_chi_eq_ite]
  split_ifs <;> ring

lemma fourierCoeff_add {n : ℕ} (f g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (fun x => f x + g x) S = fourierCoeff f S + fourierCoeff g S := by
  simp only [fourierCoeff, add_mul, expect_add]

lemma fourierCoeff_sub {n : ℕ} (f g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (fun x => f x - g x) S = fourierCoeff f S - fourierCoeff g S := by
  simp only [fourierCoeff, sub_mul, expect_sub]

lemma fourierCoeff_neg {n : ℕ} (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (fun x => -f x) S = -fourierCoeff f S := by
  simp only [fourierCoeff, neg_mul, expect_neg]

lemma fourierCoeff_const_mul {n : ℕ} (c : ℝ) (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (fun x => c * f x) S = c * fourierCoeff f S := by
  simp only [fourierCoeff, mul_assoc, expect_const_mul]

lemma fourierCoeff_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin n → Bool) → ℝ)
    (S : Finset (Fin n)) :
    fourierCoeff (fun x => ∑ i ∈ s, f i x) S = ∑ i ∈ s, fourierCoeff (f i) S := by
  simp only [fourierCoeff, Finset.sum_mul, expect_sum]

lemma fourierCoeff_chi {n : ℕ} (T S : Finset (Fin n)) :
    fourierCoeff (chi T) S = if T = S then 1 else 0 :=
  chi_orthonormal T S

lemma fourierCoeff_mul_chi {n : ℕ} (f : (Fin n → Bool) → ℝ) (T S : Finset (Fin n)) :
    fourierCoeff (fun x => f x * chi T x) S = fourierCoeff f (symmDiff T S) := by
  simp only [fourierCoeff, mul_assoc, chi_mul_chi]

lemma fourierCoeff_congr {n : ℕ} {f g : (Fin n → Bool) → ℝ} (h : ∀ x, f x = g x)
    (S : Finset (Fin n)) : fourierCoeff f S = fourierCoeff g S := by
  have heq : f = g := funext h
  rw [heq]

/-- **Walsh–Fourier Inversion**: every `f : (Fin n → Bool) → ℝ` expands uniquely as
`f(x) = ∑ S, f̂(S) χ_S(x)`. -/
theorem fourier_inversion {n : ℕ} (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    f x = ∑ S : Finset (Fin n), fourierCoeff f S * chi S x := by
  symm
  simp only [fourierCoeff, expect, div_mul_eq_mul_div]
  simp_rw [Finset.sum_mul, ← sum_div_eq]
  rw [Finset.sum_comm]
  have hinner : ∀ y : Fin n → Bool,
      ∑ S : Finset (Fin n), f y * chi S y * chi S x =
        if y = x then f y * (2 : ℝ) ^ n else 0 := by
    intro y
    have hrew : ∑ S : Finset (Fin n), f y * chi S y * chi S x =
        f y * ∑ S : Finset (Fin n), chi S (fun i => xor (y i) (x i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [chi_xor, mul_assoc]
    rw [hrew, sum_chi_eq_ite]
    have hiff : (fun i : Fin n => xor (y i) (x i)) = (fun _ => false) ↔ y = x := by
      constructor
      · intro h
        funext i
        have hi := congrFun h i
        cases hy : y i <;> cases hx : x i <;> simp_all
      · rintro rfl
        funext i
        cases y i <;> rfl
    simp only [hiff]
    split_ifs <;> ring
  simp_rw [hinner]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp [two_pow_ne_zero_real n]

/-- Uniqueness of Fourier coefficients. -/
theorem fourierCoeff_unique {n : ℕ} {f : (Fin n → Bool) → ℝ} {c : Finset (Fin n) → ℝ}
    (hf : ∀ x, f x = ∑ S : Finset (Fin n), c S * chi S x) (T : Finset (Fin n)) :
    c T = fourierCoeff f T := by
  symm
  rw [fourierCoeff_congr hf, fourierCoeff_sum]
  simp only [fourierCoeff_const_mul, fourierCoeff_chi, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **Plancherel's Theorem**: `E[f g] = ∑ S, f̂(S) ĝ(S)`. -/
theorem plancherel {n : ℕ} (f g : (Fin n → Bool) → ℝ) :
    expect (fun x => f x * g x) =
      ∑ S : Finset (Fin n), fourierCoeff f S * fourierCoeff g S := by
  conv_lhs =>
    arg 1; ext x
    rw [fourier_inversion f x, Finset.sum_mul]
  rw [expect_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h : (fun x => fourierCoeff f S * chi S x * g x) =
      fun x => fourierCoeff f S * (g x * chi S x) := by
    funext x; ring
  rw [h, expect_const_mul]
  rfl

/-- **Parseval's Identity**: `E[f^2] = ∑ S, f̂(S)^2`. -/
theorem parseval {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    expectedPow2 f = ∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2 := by
  simp only [expectedPow2, sq]
  exact plancherel f f

lemma parseval_pmOne {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsPmOneValued f) :
    ∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2 = 1 := by
  rw [← parseval, expectedPow2_eq_one_of_pmOne hf]

/-- **Fourier formula for variance**: `Var(f) = ∑_{S ≠ ∅} f̂(S)^2`. -/
theorem variance_eq_sum_nonempty {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    variance f =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty),
        (fourierCoeff f S) ^ 2 := by
  rw [variance_eq_expect_sq_sub_sq, parseval, ← fourierCoeff_empty]
  have hfilt : Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty) =
      Finset.univ.erase (∅ : Finset (Fin n)) := by
    ext S
    simp [Finset.nonempty_iff_ne_empty]
  rw [hfilt]
  have hsplit := Finset.add_sum_erase Finset.univ (fun S : Finset (Fin n) => (fourierCoeff f S) ^ 2)
    (Finset.mem_univ (∅ : Finset (Fin n)))
  linarith

/-! ### Bridge to `PCPTheorem.whChar` and `PCPTheorem.whCoeff` -/

/-- Canonical equivalence between `Bool` and `ZMod 2`. -/
def boolEquivZMod2 : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun z := decide (z ≠ 0)
  left_inv b := by cases b <;> decide
  right_inv z := by
    rcases PCPTheorem.zmod2_eq_zero_or_one z with rfl | rfl
    · simp
    · simp [show (1 : ZMod 2) ≠ 0 by decide]

/-- Indicator vector of a subset `S ⊆ Fin n` in `Fin n → ZMod 2`. -/
def indicatorVec {n : ℕ} (S : Finset (Fin n)) : Fin n → ZMod 2 :=
  fun i => if i ∈ S then 1 else 0

lemma pmOne_eq_zmod2Sign (b : Bool) :
    pmOne b = (PCPTheorem.zmod2Sign (boolEquivZMod2 b) : ℝ) := by
  cases b <;> simp [pmOne, boolEquivZMod2, PCPTheorem.zmod2Sign_zero, PCPTheorem.zmod2Sign_one]

/-- Exact agreement between `chi` and `PCPTheorem.whChar` under `boolEquivZMod2`. -/
theorem chi_eq_whChar {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    chi S x = (PCPTheorem.whChar (indicatorVec S) (fun i => boolEquivZMod2 (x i)) : ℝ) := by
  induction S using Finset.induction_on with
  | empty =>
    have h0 : indicatorVec (∅ : Finset (Fin n)) = 0 := by funext i; simp [indicatorVec]
    simp [chi, h0, PCPTheorem.whChar_zero_left]
  | @insert i S hi ih =>
    rw [chi_insert_of_notMem hi, ih, pmOne_eq_zmod2Sign]
    have hadd : indicatorVec (insert i S) = PCPTheorem.stdBasis i + indicatorVec S := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [indicatorVec, PCPTheorem.stdBasis, hi]
      · simp [indicatorVec, PCPTheorem.stdBasis, hj]
    rw [hadd, PCPTheorem.whChar_add_left]
    push_cast
    congr 1
    simp only [PCPTheorem.whChar, PCPTheorem.dot_comm (PCPTheorem.stdBasis i),
      PCPTheorem.dot_stdBasis]

/-- Exact agreement between real-valued `fourierCoeff` and rational `PCPTheorem.whCoeff`. -/
theorem fourierCoeff_eq_whCoeff {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (S : Finset (Fin n)) :
    fourierCoeff (fun x => pmOne (boolEquivZMod2.symm (f (fun i => boolEquivZMod2 (x i))))) S =
      (PCPTheorem.whCoeff f (indicatorVec S) : ℝ) := by
  let e : (Fin n → Bool) ≃ (Fin n → ZMod 2) :=
    Equiv.arrowCongr (Equiv.refl (Fin n)) boolEquivZMod2
  simp only [fourierCoeff, expect, PCPTheorem.whCoeff, PCPTheorem.whSum]
  push_cast
  congr 1
  · refine Fintype.sum_equiv e _ _ fun x => ?_
    rw [pmOne_eq_zmod2Sign, Equiv.apply_symm_apply, chi_eq_whChar]
    rfl
  · simp [Fintype.card_fin]

/-! ## Section 2: Coordinate Influences & Poincaré Inequality -/

/-- The `i`-th discrete Boolean derivative `D_i f(x) = (f(x^{i↦0}) - f(x^{i↦1})) / 2`. -/
noncomputable def deriv {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  (f (Function.update x i false) - f (Function.update x i true)) / 2

/-- Influence of coordinate `i` on `f`: `Inf_i(f) = E[(D_i f)^2]`. -/
noncomputable def influence {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ) : ℝ :=
  expectedPow2 (deriv i f)

/-- Total influence (average sensitivity) of `f`: `I(f) = ∑_i Inf_i(f)`. -/
noncomputable def totalInfluence {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ i : Fin n, influence i f

/-- Maximum coordinate influence of `f` (`0` if `n = 0`). -/
noncomputable def maxInfluence {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then
    Finset.univ.sup' h (fun i => influence i f)
  else 0

lemma influence_nonneg {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ) :
    0 ≤ influence i f :=
  expectedPow2_nonneg (deriv i f)

lemma totalInfluence_nonneg {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    0 ≤ totalInfluence f :=
  Finset.sum_nonneg fun i _ => influence_nonneg i f

lemma influence_le_maxInfluence {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ) :
    influence i f ≤ maxInfluence f := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
  simp only [maxInfluence, hne, ↓reduceDIte]
  exact Finset.le_sup' (fun j => influence j f) (Finset.mem_univ i)

lemma exists_maxInfluence {n : ℕ} (hn : 1 ≤ n) (f : (Fin n → Bool) → ℝ) :
    ∃ i : Fin n, influence i f = maxInfluence f := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  simp only [maxInfluence, hne, ↓reduceDIte]
  rcases Finset.exists_mem_eq_sup' hne (fun j => influence j f) with ⟨i, _, hi⟩
  exact ⟨i, hi.symm⟩

lemma deriv_sq_eq_flip_sq {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    deriv i f x ^ 2 = ((f x - f (flipCoord x i)) / 2) ^ 2 := by
  simp only [deriv, flipCoord]
  cases hx : x i with
  | false =>
    have h1 : Function.update x i false = x := by
      funext j; by_cases hj : j = i <;> simp [hj, hx]
    rw [h1]; simp
  | true =>
    have h1 : Function.update x i true = x := by
      funext j; by_cases hj : j = i <;> simp [hj, hx]
    rw [h1]; simp; ring

/-- For `±1`-valued `f`, `Inf_i(f)` equals the exact fraction of inputs where flipping
coordinate `i` flips `f`. -/
theorem influence_eq_prob_diff_of_pmOne {n : ℕ} (i : Fin n) {f : (Fin n → Bool) → ℝ}
    (hf : IsPmOneValued f) :
    influence i f =
      ((Finset.univ.filter (fun x : Fin n → Bool => f x ≠ f (flipCoord x i))).card : ℝ) /
        (2 : ℝ) ^ n := by
  classical
  simp only [influence, expectedPow2, expect]
  congr 1
  have hrew : ∀ x : Fin n → Bool,
      deriv i f x ^ 2 = if f x ≠ f (flipCoord x i) then (1 : ℝ) else 0 := by
    intro x
    rw [deriv_sq_eq_flip_sq]
    rcases hf x with hx | hx <;> rcases hf (flipCoord x i) with hfx | hfx <;>
      simp [hx, hfx] <;> norm_num
  simp_rw [hrew, Finset.sum_boole]

lemma deriv_chi {n : ℕ} (i : Fin n) (S : Finset (Fin n)) (x : Fin n → Bool) :
    deriv i (chi S) x = if i ∈ S then chi (S.erase i) x else 0 := by
  by_cases hi : i ∈ S
  · simp only [hi, ite_true, deriv]
    have hS : S = insert i (S.erase i) := (Finset.insert_erase hi).symm
    conv_lhs =>
      arg 1
      rw [hS, chi_insert_of_notMem (Finset.notMem_erase i S),
          chi_insert_of_notMem (Finset.notMem_erase i S)]
    have h0 : chi (S.erase i) (Function.update x i false) = chi (S.erase i) x :=
      Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
    have h1 : chi (S.erase i) (Function.update x i true) = chi (S.erase i) x :=
      Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
    rw [h0, h1]
    simp only [Function.update_self, pmOne_false, pmOne_true]
    ring
  · simp only [hi, ite_false, deriv]
    have h0 : chi S (Function.update x i false) = chi S x :=
      Finset.prod_congr rfl fun j hj => by simp [show j ≠ i from fun h => hi (h ▸ hj)]
    have h1 : chi S (Function.update x i true) = chi S x :=
      Finset.prod_congr rfl fun j hj => by simp [show j ≠ i from fun h => hi (h ▸ hj)]
    rw [h0, h1]
    ring

lemma deriv_eq_sum_fourier {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    deriv i f x =
      ∑ S : Finset (Fin n),
        fourierCoeff f S * (if i ∈ S then chi (S.erase i) x else 0) := by
  simp only [deriv]
  rw [fourier_inversion f (Function.update x i false),
      fourier_inversion f (Function.update x i true),
      ← Finset.sum_sub_distrib, sum_div_eq]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hd := deriv_chi i S x
  simp only [deriv] at hd
  rw [← hd]
  ring

lemma fourierCoeff_deriv {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ) (T : Finset (Fin n)) :
    fourierCoeff (deriv i f) T = if i ∈ T then 0 else fourierCoeff f (insert i T) := by
  rw [fourierCoeff_congr (deriv_eq_sum_fourier i f), fourierCoeff_sum]
  by_cases hi : i ∈ T
  · simp only [hi, ite_true]
    refine Finset.sum_eq_zero fun S _ => ?_
    by_cases hiS : i ∈ S
    · simp only [hiS, ite_true, fourierCoeff_const_mul, fourierCoeff_chi]
      have hne : S.erase i ≠ T := fun h => (Finset.notMem_erase i S) (h ▸ hi)
      simp [hne]
    · simp [hiS, fourierCoeff, expect]
  · simp only [hi, ite_false]
    have hmem : insert i T ∈ (Finset.univ : Finset (Finset (Fin n))) := Finset.mem_univ _
    rw [Finset.sum_eq_single (insert i T)]
    · simp [Finset.erase_insert hi, fourierCoeff_const_mul, fourierCoeff_chi]
    · intro S _ hne
      by_cases hiS : i ∈ S
      · simp only [hiS, ite_true, fourierCoeff_const_mul, fourierCoeff_chi]
        have hne' : S.erase i ≠ T := by
          intro heq
          apply hne
          rw [← Finset.insert_erase hiS, heq]
        simp [hne']
      · simp [hiS, fourierCoeff, expect]
    · intro h; exact absurd hmem h

/-- **Fourier formula for coordinate influence**: `Inf_i(f) = ∑_{S ∋ i} f̂(S)^2`. -/
theorem influence_eq_fourier {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ) :
    influence i f =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S),
        (fourierCoeff f S) ^ 2 := by
  rw [influence, parseval]
  have hrew : ∑ T : Finset (Fin n), (fourierCoeff (deriv i f) T) ^ 2 =
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => i ∉ T),
        (fourierCoeff f (insert i T)) ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [fourierCoeff_deriv]
    split_ifs <;> simp
  rw [hrew]
  refine Finset.sum_bij (fun T _ => insert i T) ?_ ?_ ?_ ?_
  · intro T _
    simp
  · intro T₁ hT₁ T₂ hT₂ heq
    have h1 : i ∉ T₁ := (Finset.mem_filter.mp hT₁).2
    have h2 : i ∉ T₂ := (Finset.mem_filter.mp hT₂).2
    have := congrArg (fun S => S.erase i) heq
    simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
  · intro S hS
    have hiS : i ∈ S := (Finset.mem_filter.mp hS).2
    exact ⟨S.erase i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i S⟩,
      Finset.insert_erase hiS⟩
  · intro T _; rfl

/-- **Fourier formula for total influence**: `I(f) = ∑ S, |S| · f̂(S)^2`. -/
theorem totalInfluence_eq_fourier {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    totalInfluence f =
      ∑ S : Finset (Fin n), (S.card : ℝ) * (fourierCoeff f S) ^ 2 := by
  simp only [totalInfluence, influence_eq_fourier, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc : (Finset.univ.filter (fun i : Fin n => i ∈ S)).card = S.card := by
    congr 1; ext i; simp
  rw [hc]

/-- **Poincaré Inequality on the Boolean Hypercube**: `Var(f) ≤ I(f)`. -/
theorem poincare_inequality {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    variance f ≤ totalInfluence f := by
  rw [variance_eq_sum_nonempty, totalInfluence_eq_fourier, Finset.sum_filter]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hS : S.Nonempty
  · simp only [hS, ite_true]
    have hcard : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS.card_pos
    nlinarith [sq_nonneg (fourierCoeff f S)]
  · simp only [hS, ite_false]
    positivity

/-! ## Section 3: Noise Operator, `(2,4)`-Hypercontractivity, Bonami's Lemma, and KKL (1988) -/

/-- The Bonami–Beckner noise operator `T_ρ f(x) = ∑ S, ρ^{|S|} f̂(S) χ_S(x)`. -/
noncomputable def noiseOp {n : ℕ} (ρ : ℝ) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ S : Finset (Fin n), ρ ^ S.card * fourierCoeff f S * chi S x

theorem fourierCoeff_noiseOp {n : ℕ} (ρ : ℝ) (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (noiseOp ρ f) S = ρ ^ S.card * fourierCoeff f S := by
  symm
  exact fourierCoeff_unique (c := fun T => ρ ^ T.card * fourierCoeff f T) (fun _ => rfl) S

lemma noiseOp_one {n : ℕ} (f : (Fin n → Bool) → ℝ) : noiseOp 1 f = f := by
  funext x
  simp only [noiseOp, one_pow, one_mul]
  exact (fourier_inversion f x).symm

lemma noiseOp_zero {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    noiseOp 0 f = fun _ => expect f := by
  funext x
  simp only [noiseOp]
  rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
  · simp [fourierCoeff_empty]
  · intro S _ hne
    have hpos : S.card ≠ 0 := by
      intro h0; exact hne (Finset.card_eq_zero.mp h0)
    simp [zero_pow hpos]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma noiseOp_comp {n : ℕ} (ρ₁ ρ₂ : ℝ) (f : (Fin n → Bool) → ℝ) :
    noiseOp ρ₁ (noiseOp ρ₂ f) = noiseOp (ρ₁ * ρ₂) f := by
  funext x
  simp only [noiseOp, fourierCoeff_noiseOp, mul_pow]
  refine Finset.sum_congr rfl fun S _ => by ring

lemma noiseOp_self_adjoint {n : ℕ} (ρ : ℝ) (f g : (Fin n → Bool) → ℝ) :
    expect (fun x => f x * noiseOp ρ g x) = expect (fun x => noiseOp ρ f x * g x) := by
  rw [plancherel, plancherel]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [fourierCoeff_noiseOp, fourierCoeff_noiseOp]
  ring

private lemma expect_noiseOp_mul_noiseOp {n : ℕ} (ρ : ℝ) (f : (Fin n → Bool) → ℝ) :
    expectedPow2 (noiseOp ρ f) = expect (fun x => f x * noiseOp (ρ ^ 2) f x) := by
  rw [expectedPow2, parseval_eq]
  · exact (expect_noiseOp_rhs ρ f).symm
  where
    parseval_eq : expect (fun x => noiseOp ρ f x ^ 2) =
        ∑ S : Finset (Fin n), (ρ ^ 2) ^ S.card * (fourierCoeff f S) ^ 2 := by
      rw [show expect (fun x => noiseOp ρ f x ^ 2) = expectedPow2 (noiseOp ρ f) from rfl, parseval]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [fourierCoeff_noiseOp, mul_pow, ← pow_mul, mul_comm S.card 2, pow_mul]
    expect_noiseOp_rhs (ρ : ℝ) (f : (Fin n → Bool) → ℝ) :
        expect (fun x => f x * noiseOp (ρ ^ 2) f x) =
          ∑ S : Finset (Fin n), (ρ ^ 2) ^ S.card * (fourierCoeff f S) ^ 2 := by
      rw [plancherel]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [fourierCoeff_noiseOp]; ring

/-- Helper: even part `f₀(y) = (f(0, y) + f(1, y)) / 2` in coordinate `0`. -/
private noncomputable def evenPart {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) (y : Fin n → Bool) : ℝ :=
  (f (Fin.cons false y) + f (Fin.cons true y)) / 2

/-- Helper: odd part `f₁(y) = (f(0, y) - f(1, y)) / 2` in coordinate `0`. -/
private noncomputable def oddPart {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) (y : Fin n → Bool) : ℝ :=
  (f (Fin.cons false y) - f (Fin.cons true y)) / 2

private lemma chi_map_succ {n : ℕ} (T : Finset (Fin n)) (b : Bool) (y : Fin n → Bool) :
    chi (T.map (Fin.succEmb n)) (Fin.cons b y) = chi T y := by
  simp [chi, Finset.prod_map]

private lemma chi_insert_zero_map_succ {n : ℕ} (T : Finset (Fin n)) (b : Bool) (y : Fin n → Bool) :
    chi (insert 0 (T.map (Fin.succEmb n))) (Fin.cons b y) = pmOne b * chi T y := by
  have hnot : (0 : Fin (n + 1)) ∉ T.map (Fin.succEmb n) := by
    simp [Fin.succ_ne_zero]
  rw [chi_insert_of_notMem hnot, chi_map_succ]
  simp

private lemma fourierCoeff_evenPart {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) (T : Finset (Fin n)) :
    fourierCoeff (evenPart f) T = fourierCoeff f (T.map (Fin.succEmb n)) := by
  symm
  rw [fourierCoeff, expect_succ]
  refine congrArg expect (funext fun y => ?_)
  rw [chi_map_succ, chi_map_succ]
  simp only [evenPart]
  ring

private lemma fourierCoeff_oddPart {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) (T : Finset (Fin n)) :
    fourierCoeff (oddPart f) T = fourierCoeff f (insert 0 (T.map (Fin.succEmb n))) := by
  symm
  rw [fourierCoeff, expect_succ]
  refine congrArg expect (funext fun y => ?_)
  rw [chi_insert_zero_map_succ, chi_insert_zero_map_succ, pmOne_false, pmOne_true]
  simp only [oddPart]
  ring

private lemma sum_finset_succ {n : ℕ} (g : Finset (Fin (n + 1)) → ℝ) :
    ∑ S : Finset (Fin (n + 1)), g S =
      ∑ T : Finset (Fin n), (g (T.map (Fin.succEmb n)) + g (insert 0 (T.map (Fin.succEmb n)))) := by
  rw [Finset.sum_add_distrib]
  have hpart : ∑ S : Finset (Fin (n + 1)), g S =
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (n + 1)) => (0 : Fin (n + 1)) ∉ S), g S) +
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (n + 1)) => (0 : Fin (n + 1)) ∈ S), g S) := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => by by_cases h : (0 : Fin (n + 1)) ∈ S <;> simp [h]
  rw [hpart]
  congr 1
  · symm
    refine Finset.sum_bij (fun T _ => T.map (Fin.succEmb n)) ?_ ?_ ?_ ?_
    · intro T _; simp [Fin.succ_ne_zero]
    · intro T₁ _ T₂ _ heq
      ext i
      have := congrArg (fun S : Finset (Fin (n + 1)) => i.succ ∈ S) heq
      simpa using this
    · intro S hS
      have h0 : (0 : Fin (n + 1)) ∉ S := (Finset.mem_filter.mp hS).2
      refine ⟨Finset.univ.filter (fun i : Fin n => i.succ ∈ S), Finset.mem_univ _, ?_⟩
      ext j
      refine Fin.cases ?_ ?_ j
      · simp [h0, Fin.succ_ne_zero]
      · intro i; simp
    · intro T _; rfl
  · symm
    refine Finset.sum_bij (fun T _ => insert 0 (T.map (Fin.succEmb n))) ?_ ?_ ?_ ?_
    · intro T _; simp
    · intro T₁ _ T₂ _ heq
      ext i
      have := congrArg (fun S : Finset (Fin (n + 1)) => i.succ ∈ S) heq
      simpa [Fin.succ_ne_zero] using this
    · intro S hS
      have h0 : (0 : Fin (n + 1)) ∈ S := (Finset.mem_filter.mp hS).2
      refine ⟨Finset.univ.filter (fun i : Fin n => i.succ ∈ S), Finset.mem_univ _, ?_⟩
      ext j
      refine Fin.cases ?_ ?_ j
      · simp [h0]
      · intro i; simp [Fin.succ_ne_zero]
    · intro T _; rfl

private lemma noiseOp_cons {n : ℕ} (ρ : ℝ) (f : (Fin (n + 1) → Bool) → ℝ)
    (b : Bool) (y : Fin n → Bool) :
    noiseOp ρ f (Fin.cons b y) =
      noiseOp ρ (evenPart f) y + pmOne b * ρ * noiseOp ρ (oddPart f) y := by
  simp only [noiseOp]
  rw [sum_finset_succ, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.card_map, ← fourierCoeff_evenPart, chi_map_succ]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hnot : (0 : Fin (n + 1)) ∉ T.map (Fin.succEmb n) := by simp [Fin.succ_ne_zero]
    rw [Finset.card_insert_of_notMem hnot, Finset.card_map, pow_succ,
        ← fourierCoeff_oddPart, chi_insert_zero_map_succ]
    ring

private lemma expectedPow2_succ {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    expectedPow2 f = expectedPow2 (evenPart f) + expectedPow2 (oddPart f) := by
  simp only [expectedPow2]
  rw [expect_succ, ← expect_add]
  refine congrArg expect (funext fun y => ?_)
  simp only [evenPart, oddPart]
  ring

/-- **Bonami–Beckner `(2,4)`-Hypercontractivity**: for any `n : ℕ`, any `f : (Fin n → Bool) → ℝ`,
and any `ρ : ℝ` with `ρ ^ 2 ≤ 1 / 3`,
`E[(T_ρ f)^4] ≤ (E[f^2])^2`. -/
theorem hypercontractivity_2_4 :
    ∀ (n : ℕ) (f : (Fin n → Bool) → ℝ) {ρ : ℝ}, ρ ^ 2 ≤ 1 / 3 →
      expectedPow4 (noiseOp ρ f) ≤ (expectedPow2 f) ^ 2
  | 0, f, ρ, _ => by
    have hnoise : noiseOp ρ f = f := by
      funext x
      have hx : ∀ y : Fin 0 → Bool, y = x := fun y => funext fun i => Fin.elim0 i
      have hconst : f = fun _ => f x := funext fun y => congrArg f (hx y)
      rw [hconst, noiseOp, Finset.sum_eq_single (∅ : Finset (Fin 0))]
      · rw [fourierCoeff_const]; simp
      · intro S _ hne
        exfalso; apply hne
        ext i; exact Fin.elim0 i
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hnoise]
    have hpow : expectedPow4 f = (expectedPow2 f) ^ 2 := by
      have x0 : Fin 0 → Bool := Fin.elim0
      have hconst : f = fun _ => f x0 := funext fun y => congrArg f (funext fun i => Fin.elim0 i)
      simp only [expectedPow4, expectedPow2]
      rw [hconst, expect_const, expect_const]
      ring
    exact le_of_eq hpow
  | n + 1, f, ρ, hρ => by
    set g₀ := noiseOp ρ (evenPart f)
    set g₁ := noiseOp ρ (oddPart f)
    have hih₀ : expectedPow4 g₀ ≤ (expectedPow2 (evenPart f)) ^ 2 :=
      hypercontractivity_2_4 n (evenPart f) hρ
    have hih₁ : expectedPow4 g₁ ≤ (expectedPow2 (oddPart f)) ^ 2 :=
      hypercontractivity_2_4 n (oddPart f) hρ
    have hexpand : expectedPow4 (noiseOp ρ f) =
        expectedPow4 g₀ +
          6 * ρ ^ 2 * expect (fun y => g₀ y ^ 2 * g₁ y ^ 2) +
          ρ ^ 4 * expectedPow4 g₁ := by
      simp only [expectedPow4]
      rw [expect_succ]
      have hrew : (fun y : Fin n → Bool =>
            (noiseOp ρ f (Fin.cons false y) ^ 4 + noiseOp ρ f (Fin.cons true y) ^ 4) / 2) =
          fun y => g₀ y ^ 4 + (6 * ρ ^ 2) * (g₀ y ^ 2 * g₁ y ^ 2) + ρ ^ 4 * g₁ y ^ 4 := by
        funext y
        rw [noiseOp_cons ρ f false y, noiseOp_cons ρ f true y, pmOne_false, pmOne_true]
        dsimp only [g₀, g₁]
        ring
      rw [hrew, expect_add, expect_add, expect_const_mul, expect_const_mul]
    have hcs : expect (fun y => g₀ y ^ 2 * g₁ y ^ 2) ≤
        expectedPow2 (evenPart f) * expectedPow2 (oddPart f) := by
      have h1 : (expect (fun y => g₀ y ^ 2 * g₁ y ^ 2)) ^ 2 ≤
          expectedPow4 g₀ * expectedPow4 g₁ := by
        have hcs0 := expect_mul_sq_le (fun y => g₀ y ^ 2) (fun y => g₁ y ^ 2)
        have h40 : expectedPow2 (fun y => g₀ y ^ 2) = expectedPow4 g₀ := by
          simp only [expectedPow2, expectedPow4]; congr 1; funext y; ring
        have h41 : expectedPow2 (fun y => g₁ y ^ 2) = expectedPow4 g₁ := by
          simp only [expectedPow2, expectedPow4]; congr 1; funext y; ring
        rwa [h40, h41] at hcs0
      have h2 : expectedPow4 g₀ * expectedPow4 g₁ ≤
          (expectedPow2 (evenPart f) * expectedPow2 (oddPart f)) ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul hih₀ hih₁ (expectedPow4_nonneg g₁) (sq_nonneg _)
      have hnn : 0 ≤ expectedPow2 (evenPart f) * expectedPow2 (oddPart f) :=
        mul_nonneg (expectedPow2_nonneg _) (expectedPow2_nonneg _)
      nlinarith
    have hmid_nn : 0 ≤ expect (fun y => g₀ y ^ 2 * g₁ y ^ 2) :=
      expect_nonneg fun y => by positivity
    have hρ4 : ρ ^ 4 ≤ 1 := by
      have hsq : (ρ ^ 2) ^ 2 ≤ (1 / 3 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg ρ) hρ 2
      have heq : ρ ^ 4 = (ρ ^ 2) ^ 2 := by ring
      linarith
    rw [hexpand, expectedPow2_succ]
    have h6ρ : 6 * ρ ^ 2 ≤ 2 := by linarith
    have hg1_nn : 0 ≤ expectedPow4 g₁ := expectedPow4_nonneg g₁
    nlinarith

/-- Predicate stating that `f` has Fourier degree at most `d`. -/
def FourierDegLe {n : ℕ} (f : (Fin n → Bool) → ℝ) (d : ℕ) : Prop :=
  ∀ S : Finset (Fin n), d < S.card → fourierCoeff f S = 0

/-- **Bonami's Lemma**: if `f` has Fourier degree at most `d`, then
`E[f^4] ≤ 9^d · (E[f^2])^2`. -/
theorem bonami_degree_d {n d : ℕ} {f : (Fin n → Bool) → ℝ} (hf : FourierDegLe f d) :
    expectedPow4 f ≤ (9 : ℝ) ^ d * (expectedPow2 f) ^ 2 := by
  set s3 : ℝ := Real.sqrt 3
  have hs3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set g := noiseOp s3 f
  have hinv : noiseOp (1 / s3) g = f := by
    rw [noiseOp_comp, show (1 / s3) * s3 = 1 by field_simp [ne_of_gt hs3_pos], noiseOp_one]
  have hρ : (1 / s3) ^ 2 ≤ 1 / 3 := by
    rw [one_div_pow, hs3_sq]
  have hhc : expectedPow4 f ≤ (expectedPow2 g) ^ 2 := by
    rw [← hinv]
    exact hypercontractivity_2_4 n g hρ
  have hg2 : expectedPow2 g ≤ (3 : ℝ) ^ d * expectedPow2 f := by
    rw [parseval g, parseval f, Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    rw [fourierCoeff_noiseOp, mul_pow, ← pow_mul, mul_comm S.card 2, pow_mul, hs3_sq]
    by_cases hle : S.card ≤ d
    · exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hle) (sq_nonneg _)
    · have hgt : d < S.card := Nat.lt_of_not_ge hle
      simp [hf S hgt]
  have hg2_nn : 0 ≤ expectedPow2 g := expectedPow2_nonneg g
  calc
    expectedPow4 f ≤ (expectedPow2 g) ^ 2 := hhc
    _ ≤ ((3 : ℝ) ^ d * expectedPow2 f) ^ 2 := pow_le_pow_left₀ hg2_nn hg2 2
    _ = ((3 : ℝ) ^ 2) ^ d * (expectedPow2 f) ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm d 2, pow_mul]
    _ = (9 : ℝ) ^ d * (expectedPow2 f) ^ 2 := by norm_num

/-- Hypercontractivity consequence for `{-1, 0, +1}`-valued functions (avoiding fractional Hölder):
for any `g` taking values in `{-1, 0, +1}` and `ρ ^ 2 = 1 / 3`,
`(∑ S, (1 / 3)^{|S|} ĝ(S)^2)^2 ≤ (E[g^2])^3`. -/
private lemma noise_l2_sq_le_cube {n : ℕ} (g : (Fin n → Bool) → ℝ)
    (hg : ∀ x, g x = 0 ∨ g x = 1 ∨ g x = -1) :
    (∑ S : Finset (Fin n), (1 / 3 : ℝ) ^ S.card * (fourierCoeff g S) ^ 2) ^ 2 ≤
      (expectedPow2 g) ^ 3 := by
  set ρ : ℝ := 1 / Real.sqrt 3
  have hρ_sq : ρ ^ 2 = 1 / 3 := by
    simp only [ρ, one_div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  set h := noiseOp (ρ ^ 2) g
  set A := expectedPow2 (noiseOp ρ g)
  set p := expectedPow2 g
  have hA_eq : A = ∑ S : Finset (Fin n), (1 / 3 : ℝ) ^ S.card * (fourierCoeff g S) ^ 2 := by
    rw [show A = expectedPow2 (noiseOp ρ g) from rfl, parseval]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [fourierCoeff_noiseOp, mul_pow, ← pow_mul, mul_comm S.card 2, pow_mul, hρ_sq]
  rw [← hA_eq]
  have hA_nn : 0 ≤ A := expectedPow2_nonneg _
  have hp_nn : 0 ≤ p := expectedPow2_nonneg _
  have hA_inner : A = expect (fun x => g x * h x) := expect_noiseOp_mul_noiseOp ρ g
  have hg4 : ∀ x, (g x ^ 2) ^ 2 = g x ^ 2 := fun x => by
    rcases hg x with hx | hx | hx <;> simp [hx]
  have hcs1 : A ^ 2 ≤ p * expect (fun x => g x ^ 2 * h x ^ 2) := by
    have h1 := expect_mul_sq_le (fun x => g x ^ 2) (fun x => g x * h x)
    have hlhs : (fun x => g x ^ 2 * (g x * h x)) = fun x => g x * h x := by
      funext x
      rcases hg x with hx | hx | hx <;> simp [hx]
    have hsq1 : expectedPow2 (fun x => g x ^ 2) = p := by
      simp only [expectedPow2, p]
      congr 1; funext x; exact hg4 x
    have hsq2 : expectedPow2 (fun x => g x * h x) = expect (fun x => g x ^ 2 * h x ^ 2) := by
      simp only [expectedPow2]
      congr 1; funext x; ring
    rw [hlhs, ← hA_inner, hsq1, hsq2] at h1
    exact h1
  have hcs2 : (expect (fun x => g x ^ 2 * h x ^ 2)) ^ 2 ≤ p * expectedPow4 h := by
    have h2 := expect_mul_sq_le (fun x => g x ^ 2) (fun x => h x ^ 2)
    have hsq1 : expectedPow2 (fun x => g x ^ 2) = p := by
      simp only [expectedPow2, p]
      congr 1; funext x; exact hg4 x
    have hsq2 : expectedPow2 (fun x => h x ^ 2) = expectedPow4 h := by
      simp only [expectedPow2, expectedPow4]
      congr 1; funext x; ring
    rw [hsq1, hsq2] at h2
    exact h2
  have hhc : expectedPow4 h ≤ A ^ 2 := by
    have hcomp : h = noiseOp ρ (noiseOp ρ g) := by
      simp only [h, noiseOp_comp, sq]
    rw [hcomp]
    exact hypercontractivity_2_4 n (noiseOp ρ g) (le_of_eq hρ_sq)
  have hA4 : A ^ 4 ≤ p ^ 3 * A ^ 2 := by
    have h1_sq : (A ^ 2) ^ 2 ≤ (p * expect (fun x => g x ^ 2 * h x ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg A) hcs1 2
    calc
      A ^ 4 = (A ^ 2) ^ 2 := by ring
      _ ≤ p ^ 2 * (expect (fun x => g x ^ 2 * h x ^ 2)) ^ 2 := by rwa [mul_pow] at h1_sq
      _ ≤ p ^ 2 * (p * expectedPow4 h) := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg p)
      _ = p ^ 3 * expectedPow4 h := by ring
      _ ≤ p ^ 3 * A ^ 2 := mul_le_mul_of_nonneg_left hhc (by positivity)
  by_cases hA0 : A = 0
  · rw [hA0, show (0 : ℝ) ^ 2 = 0 by ring]; exact pow_nonneg hp_nn 3
  · have hA2_pos : 0 < A ^ 2 := sq_pos_of_ne_zero hA0
    nlinarith

/-- For a `±1`-valued function `f`, the level-weighted Fourier sum on coordinate `i` satisfies
`∑_{S ∋ i} (1/3)^{|S|-1} f̂(S)^2 ≤ √δ · Inf_i(f)` whenever `Inf_i(f) ≤ δ`. -/
private lemma coord_noise_influence_bound {n : ℕ} (i : Fin n) {f : (Fin n → Bool) → ℝ}
    (hf : IsPmOneValued f) {δ : ℝ} (hδ : influence i f ≤ δ) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S),
        (1 / 3 : ℝ) ^ (S.card - 1) * (fourierCoeff f S) ^ 2 ≤
      Real.sqrt δ * influence i f := by
  have hderiv_vals : ∀ x, deriv i f x = 0 ∨ deriv i f x = 1 ∨ deriv i f x = -1 := by
    intro x
    simp only [deriv]
    rcases hf (Function.update x i false) with h0 | h0 <;>
      rcases hf (Function.update x i true) with h1 | h1 <;>
      norm_num [h0, h1]
  have hbase := noise_l2_sq_le_cube (deriv i f) hderiv_vals
  have hsum_eq :
      ∑ T : Finset (Fin n), (1 / 3 : ℝ) ^ T.card * (fourierCoeff (deriv i f) T) ^ 2 =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S),
          (1 / 3 : ℝ) ^ (S.card - 1) * (fourierCoeff f S) ^ 2 := by
    have hrew :
        ∑ T : Finset (Fin n), (1 / 3 : ℝ) ^ T.card * (fourierCoeff (deriv i f) T) ^ 2 =
          ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => i ∉ T),
            (1 / 3 : ℝ) ^ T.card * (fourierCoeff f (insert i T)) ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [fourierCoeff_deriv]
      split_ifs <;> simp
    rw [hrew]
    refine Finset.sum_bij (fun T _ => insert i T) ?_ ?_ ?_ ?_
    · intro T _; simp
    · intro T₁ hT₁ T₂ hT₂ heq
      have h1 : i ∉ T₁ := (Finset.mem_filter.mp hT₁).2
      have h2 : i ∉ T₂ := (Finset.mem_filter.mp hT₂).2
      have := congrArg (fun S => S.erase i) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    · intro S hS
      have hiS : i ∈ S := (Finset.mem_filter.mp hS).2
      exact ⟨S.erase i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i S⟩,
        Finset.insert_erase hiS⟩
    · intro T hT
      have hnot : i ∉ T := (Finset.mem_filter.mp hT).2
      rw [Finset.card_insert_of_notMem hnot, Nat.add_sub_cancel]
  rw [hsum_eq] at hbase
  have hinf_nn : 0 ≤ influence i f := influence_nonneg i f
  have hδ_nn : 0 ≤ δ := le_trans hinf_nn hδ
  have hrhs_sq : (Real.sqrt δ * influence i f) ^ 2 = δ * (influence i f) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hδ_nn]
  have hcube_le : (influence i f) ^ 3 ≤ (Real.sqrt δ * influence i f) ^ 2 := by
    rw [hrhs_sq]
    have : (influence i f) ^ 3 = influence i f * (influence i f) ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hδ (sq_nonneg _)
  have hsq_le :
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S),
        (1 / 3 : ℝ) ^ (S.card - 1) * (fourierCoeff f S) ^ 2) ^ 2 ≤
        (Real.sqrt δ * influence i f) ^ 2 :=
    le_trans hbase hcube_le
  have hrhs_nn : 0 ≤ Real.sqrt δ * influence i f := mul_nonneg (Real.sqrt_nonneg δ) hinf_nn
  nlinarith

/-- **Talagrand-type KKL Inequality**: for every `±1`-valued `f` and any `δ ∈ (0, 1)` bounding
all coordinate influences (`∀ i, Inf_i(f) ≤ δ`),
`Var(f) · log(1 / δ) ≤ 8 · log 3 · I(f)`. -/
theorem kkl_talagrand_ineq {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsPmOneValued f)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1) (hδ_max : ∀ i : Fin n, influence i f ≤ δ) :
    variance f * Real.log (1 / δ) ≤ 8 * Real.log 3 * totalInfluence f := by
  have hlog3_gt_one : (1 : ℝ) < Real.log 3 := by
    have h : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hlog := Real.log_lt_log (Real.exp_pos 1) h
    rwa [Real.log_exp] at hlog
  have hlog3_pos : 0 < Real.log 3 := by linarith
  have hinv_gt_one : 1 < 1 / δ := by
    rw [one_lt_div hδ_pos]; exact hδ_lt
  have hlog_inv_pos : 0 < Real.log (1 / δ) := Real.log_pos hinv_gt_one
  set k : ℝ := Real.log (1 / δ) / (4 * Real.log 3)
  have hk_pos : 0 < k := div_pos hlog_inv_pos (by linarith)
  have hsum_coords :
      ∑ S : Finset (Fin n),
        (S.card : ℝ) * (1 / 3 : ℝ) ^ (S.card - 1) * (fourierCoeff f S) ^ 2 ≤
          Real.sqrt δ * totalInfluence f := by
    have h1 :
        ∑ i : Fin n,
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S),
            (1 / 3 : ℝ) ^ (S.card - 1) * (fourierCoeff f S) ^ 2 ≤
          ∑ i : Fin n, Real.sqrt δ * influence i f :=
      Finset.sum_le_sum fun i _ => coord_noise_influence_bound i hf (hδ_max i)
    rw [← Finset.mul_sum] at h1
    have hswap :
        ∑ i : Fin n,
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S),
            (1 / 3 : ℝ) ^ (S.card - 1) * (fourierCoeff f S) ^ 2 =
          ∑ S : Finset (Fin n),
            (S.card : ℝ) * (1 / 3 : ℝ) ^ (S.card - 1) * (fourierCoeff f S) ^ 2 := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hc : (Finset.univ.filter (fun i : Fin n => i ∈ S)).card = S.card := by
        congr 1; ext i; simp
      rw [hc, mul_assoc]
    rw [hswap] at h1
    exact h1
  set low := Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty ∧ (S.card : ℝ) ≤ k)
  set high := Finset.univ.filter (fun S : Finset (Fin n) => k < (S.card : ℝ))
  have hvar_split : variance f =
      (∑ S ∈ low, (fourierCoeff f S) ^ 2) + (∑ S ∈ high, (fourierCoeff f S) ^ 2) := by
    rw [variance_eq_sum_nonempty]
    have hdisj : Disjoint low high := by
      rw [Finset.disjoint_left]
      intro S hL hH
      have h1 := (Finset.mem_filter.mp hL).2.2
      have h2 := (Finset.mem_filter.mp hH).2
      linarith
    have hunion : low ∪ high = Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty) := by
      ext S
      simp only [low, high, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨hS, _⟩ | hklt)
        · exact hS
        · exact Finset.card_pos.mp (by
            by_contra hc
            push Not at hc
            have h0 : (S.card : ℝ) = 0 := by exact_mod_cast Nat.eq_zero_of_le_zero hc
            linarith)
      · intro hS
        by_cases hle : (S.card : ℝ) ≤ k
        · exact Or.inl ⟨hS, hle⟩
        · exact Or.inr (lt_of_not_ge hle)
    rw [← Finset.sum_union hdisj, hunion]
  have h3_pow_k : (3 : ℝ) ^ k = (1 / δ) ^ (1 / 4 : ℝ) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
        Real.rpow_def_of_pos (by positivity : 0 < 1 / δ)]
    congr 1
    simp only [k]
    field_simp [ne_of_gt hlog3_pos]
  have hlow_bound :
      ∑ S ∈ low, (fourierCoeff f S) ^ 2 ≤
        (3 : ℝ) ^ k / 3 * Real.sqrt δ * totalInfluence f := by
    have hstep :
        3 * (3 : ℝ) ^ (-k) * ∑ S ∈ low, (fourierCoeff f S) ^ 2 ≤
          ∑ S : Finset (Fin n),
            (S.card : ℝ) * (1 / 3 : ℝ) ^ (S.card - 1) * (fourierCoeff f S) ^ 2 := by
      rw [Finset.mul_sum]
      calc
        ∑ S ∈ low, 3 * (3 : ℝ) ^ (-k) * (fourierCoeff f S) ^ 2
            ≤ ∑ S ∈ low, (S.card : ℝ) * (1 / 3 : ℝ) ^ (S.card - 1) * (fourierCoeff f S) ^ 2 := by
                refine Finset.sum_le_sum fun S hS => ?_
                rcases (Finset.mem_filter.mp hS).2 with ⟨hne, hle⟩
                have hcard1 : 1 ≤ S.card := hne.card_pos
                have hcard1_r : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard1
                have hexp : 1 - k ≤ 1 - (S.card : ℝ) := by linarith
                have hpow_le : (3 : ℝ) ^ (1 - k) ≤ (3 : ℝ) ^ (1 - (S.card : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hexp
                have hlhs_eq : 3 * (3 : ℝ) ^ (-k) = (3 : ℝ) ^ (1 - k) := by
                  rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_one]
                have hrhs_eq : (1 / 3 : ℝ) ^ (S.card - 1) = (3 : ℝ) ^ (1 - (S.card : ℝ)) := by
                  have hsub : ((S.card - 1 : ℕ) : ℝ) = (S.card : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hcard1
                  rw [one_div_pow, one_div, ← Real.rpow_natCast, hsub,
                      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
                  congr 1; ring
                have hcoef : 3 * (3 : ℝ) ^ (-k) ≤ (S.card : ℝ) * (1 / 3 : ℝ) ^ (S.card - 1) := by
                  rw [hlhs_eq, hrhs_eq]
                  have hpos3 : 0 ≤ (3 : ℝ) ^ (1 - (S.card : ℝ)) :=
                    Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) _
                  nlinarith
                exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
        _ ≤ ∑ S : Finset (Fin n),
              (S.card : ℝ) * (1 / 3 : ℝ) ^ (S.card - 1) * (fourierCoeff f S) ^ 2 := by
              refine Finset.sum_le_univ_sum_of_nonneg fun S => by positivity
    have hcomb := le_trans hstep hsum_coords
    have hinv_pos : 0 < (3 : ℝ) ^ k / 3 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hcomb (le_of_lt hinv_pos)
    have hcancel : (3 : ℝ) ^ k / 3 * (3 * (3 : ℝ) ^ (-k)) = 1 := by
      have : (3 : ℝ) ^ k * (3 : ℝ) ^ (-k) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), add_neg_cancel, Real.rpow_zero]
      linarith
    calc
      ∑ S ∈ low, (fourierCoeff f S) ^ 2
          = (3 : ℝ) ^ k / 3 * (3 * (3 : ℝ) ^ (-k)) * ∑ S ∈ low, (fourierCoeff f S) ^ 2 := by
              rw [hcancel, one_mul]
      _ = (3 : ℝ) ^ k / 3 * (3 * (3 : ℝ) ^ (-k) * ∑ S ∈ low, (fourierCoeff f S) ^ 2) := by ring
      _ ≤ (3 : ℝ) ^ k / 3 * (Real.sqrt δ * totalInfluence f) := hmul
      _ = (3 : ℝ) ^ k / 3 * Real.sqrt δ * totalInfluence f := by ring
  have hhigh_bound :
      ∑ S ∈ high, (fourierCoeff f S) ^ 2 ≤ totalInfluence f / k := by
    have hstep : k * ∑ S ∈ high, (fourierCoeff f S) ^ 2 ≤ totalInfluence f := by
      rw [totalInfluence_eq_fourier, Finset.mul_sum]
      calc
        ∑ S ∈ high, k * (fourierCoeff f S) ^ 2
            ≤ ∑ S ∈ high, (S.card : ℝ) * (fourierCoeff f S) ^ 2 := by
                refine Finset.sum_le_sum fun S hS => ?_
                have hgt : k < (S.card : ℝ) := (Finset.mem_filter.mp hS).2
                exact mul_le_mul_of_nonneg_right (le_of_lt hgt) (sq_nonneg _)
        _ ≤ ∑ S : Finset (Fin n), (S.card : ℝ) * (fourierCoeff f S) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun S => by positivity
    rw [le_div_iff₀ hk_pos]
    linarith
  have hcoeff_le : (3 : ℝ) ^ k / 3 * Real.sqrt δ ≤ 1 / k := by
    set u : ℝ := (1 / δ) ^ (1 / 4 : ℝ)
    have hu_pos : 0 < u := Real.rpow_pos_of_pos (by positivity) _
    have hu_sq : u ^ 2 = (Real.sqrt δ)⁻¹ := by
      simp only [u, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 1 / δ)]
      norm_num
      rw [Real.sqrt_eq_rpow, one_div, Real.inv_rpow (le_of_lt hδ_pos)]
    have hprod_eq : (3 : ℝ) ^ k * Real.sqrt δ = u⁻¹ := by
      rw [h3_pow_k]
      have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ_pos
      have hu2_inv : u ^ 2 * Real.sqrt δ = 1 := by
        rw [hu_sq, inv_mul_cancel₀ (ne_of_gt hsqrt_pos)]
      have hmul : u * (u * Real.sqrt δ) = 1 := by linarith
      field_simp [ne_of_gt hu_pos]
      linarith
    have hlog_u : k = Real.log u / Real.log 3 := by
      simp only [u, k, Real.log_rpow (by positivity : 0 < 1 / δ)]
      ring
    have hku_le : k * u⁻¹ ≤ 1 := by
      rw [hlog_u]
      have hlu : Real.log u ≤ u := le_trans (Real.log_le_sub_one_of_pos hu_pos) (by linarith)
      rw [div_mul_eq_mul_div, div_le_one hlog3_pos]
      have h1 : Real.log u * u⁻¹ ≤ 1 := by
        calc
          Real.log u * u⁻¹ ≤ u * u⁻¹ := mul_le_mul_of_nonneg_right hlu (by positivity)
          _ = 1 := mul_inv_cancel₀ (ne_of_gt hu_pos)
      linarith
    rw [show (3 : ℝ) ^ k / 3 * Real.sqrt δ = (3 : ℝ) ^ k * Real.sqrt δ / 3 by ring, hprod_eq]
    rw [le_div_iff₀ hk_pos]
    have : u⁻¹ / 3 * k = k * u⁻¹ / 3 := by ring
    rw [this]
    linarith
  have hvar_le : variance f ≤ (2 / k) * totalInfluence f := by
    rw [hvar_split]
    have hI_nn : 0 ≤ totalInfluence f := totalInfluence_nonneg f
    have h1 := mul_le_mul_of_nonneg_right hcoeff_le hI_nn
    have h2 : (2 / k) * totalInfluence f = (1 / k) * totalInfluence f + totalInfluence f / k := by ring
    linarith
  have hmul_k := mul_le_mul_of_nonneg_right hvar_le (le_of_lt hk_pos)
  have hcancel : (2 / k) * totalInfluence f * k = 2 * totalInfluence f := by
    field_simp [ne_of_gt hk_pos]
  rw [hcancel] at hmul_k
  have hfinal := mul_le_mul_of_nonneg_right hmul_k (show (0 : ℝ) ≤ 4 * Real.log 3 by linarith)
  have hleft : variance f * k * (4 * Real.log 3) = variance f * Real.log (1 / δ) := by
    simp only [k]
    field_simp [ne_of_gt hlog3_pos]
  linarith

/-- **KKL (1988) Max Influence Theorem** (Kahn–Kalai–Linial):
for every `n : ℕ` and every `±1`-valued Boolean function `f : (Fin n → Bool) → ℝ`,
`max_i Inf_i(f) ≥ (1 / 32) · Var(f) · (log n) / n`.
Handles `n = 0`, `n = 1` (where `log 1 = 0`), and constant `f` (where `Var(f) = 0`). -/
theorem kkl_max_influence {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsPmOneValued f) :
    (1 / 32 : ℝ) * variance f * Real.log n / n ≤ maxInfluence f := by
  have hmax_nn : 0 ≤ maxInfluence f := by
    by_cases hn : 1 ≤ n
    · rcases exists_maxInfluence hn f with ⟨i, hi⟩
      rw [← hi]
      exact influence_nonneg i f
    · have h0 : n = 0 := by omega
      subst h0
      simp [maxInfluence]
  by_cases hn2 : 2 ≤ n
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    by_cases hvar : variance f = 0
    · simp [hvar, hmax_nn]
    · have hvar_pos : 0 < variance f := lt_of_le_of_ne (variance_nonneg f) (Ne.symm hvar)
      have hvar_le1 : variance f ≤ 1 := variance_le_one_of_pmOne hf
      set δ := maxInfluence f
      have hI_le : totalInfluence f ≤ (n : ℝ) * δ := by
        calc
          totalInfluence f = ∑ i : Fin n, influence i f := rfl
          _ ≤ ∑ _i : Fin n, δ := Finset.sum_le_sum fun i _ => influence_le_maxInfluence i f
          _ = (n : ℝ) * δ := by simp
      have hδ_pos : 0 < δ := by
        have hpoinc := poincare_inequality f
        nlinarith
      have hlog_n_pos : 0 < Real.log (n : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      by_cases hbig : (Real.sqrt (n : ℝ))⁻¹ ≤ δ
      · have hlog_le_2sqrt : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
          have h1 : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) :=
            le_trans (Real.log_le_sub_one_of_pos hsqrt_pos) (by linarith)
          rw [Real.log_sqrt (le_of_lt hn_pos)] at h1
          linarith
        have hdiv_le : Real.log (n : ℝ) / (n : ℝ) ≤ 2 * (Real.sqrt (n : ℝ))⁻¹ := by
          rw [div_le_iff₀ hn_pos]
          have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
            Real.mul_self_sqrt (le_of_lt hn_pos)
          have hcancel : (Real.sqrt (n : ℝ))⁻¹ * (n : ℝ) = Real.sqrt (n : ℝ) := by
            calc
              (Real.sqrt (n : ℝ))⁻¹ * (n : ℝ)
                  = (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by rw [hsq]
              _ = Real.sqrt (n : ℝ) := by
                    rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hsqrt_pos), one_mul]
          linarith
        have h1 : (1 / 32 : ℝ) * variance f * Real.log (n : ℝ) / (n : ℝ) ≤
            (1 / 32 : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) := by
          have : (1 / 32 : ℝ) * variance f * Real.log (n : ℝ) / (n : ℝ) =
              variance f * ((1 / 32 : ℝ) * (Real.log (n : ℝ) / (n : ℝ))) := by ring
          rw [this]
          have hnn : 0 ≤ (1 / 32 : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) := by positivity
          nlinarith
        linarith
      · push Not at hbig
        have hsqrt_gt1 : 1 < Real.sqrt (n : ℝ) := by
          rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
          norm_num
          exact_mod_cast (show 1 < n by omega)
        have hδ_lt1 : δ < 1 := lt_trans hbig (inv_lt_one_of_one_lt₀ hsqrt_gt1)
        have htal := kkl_talagrand_ineq hf hδ_pos hδ_lt1 (fun i => influence_le_maxInfluence i f)
        have hlog3_le2 : Real.log 3 ≤ 2 := by
          have he2 : (3 : ℝ) ≤ Real.exp 2 := by
            have h1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
            rw [show (2 : ℝ) = 1 + 1 by ring, Real.exp_add]
            nlinarith
          have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 3) he2
          rwa [Real.log_exp] at hlog
        have hlog_inv_ge : Real.log (n : ℝ) / 2 ≤ Real.log (1 / δ) := by
          have hle : Real.sqrt (n : ℝ) ≤ 1 / δ := by
            rw [le_div_iff₀ hδ_pos]
            have := mul_le_mul_of_nonneg_left (le_of_lt hbig) (le_of_lt hsqrt_pos)
            rwa [mul_inv_cancel₀ (ne_of_gt hsqrt_pos)] at this
          have hlog := Real.log_le_log hsqrt_pos hle
          rwa [Real.log_sqrt (le_of_lt hn_pos)] at hlog
        have hchain : variance f * (Real.log (n : ℝ) / 2) ≤ 16 * ((n : ℝ) * δ) := by
          have h1 : variance f * (Real.log (n : ℝ) / 2) ≤ variance f * Real.log (1 / δ) :=
            mul_le_mul_of_nonneg_left hlog_inv_ge (le_of_lt hvar_pos)
          have h2 : 8 * Real.log 3 * totalInfluence f ≤ 16 * ((n : ℝ) * δ) := by
            have hI_nn : 0 ≤ totalInfluence f := totalInfluence_nonneg f
            nlinarith
          linarith
        rw [div_le_iff₀ hn_pos]
        linarith
  · have hcases : n = 0 ∨ n = 1 := by omega
    rcases hcases with rfl | rfl <;> simp [hmax_nn]

/-- Existential form of KKL (1988) for `n ≥ 1`. -/
theorem kkl_exists_influential_coord {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → Bool) → ℝ}
    (hf : IsPmOneValued f) :
    ∃ i : Fin n, (1 / 32 : ℝ) * variance f * Real.log n / n ≤ influence i f := by
  rcases exists_maxInfluence hn f with ⟨i, hi⟩
  exact ⟨i, hi.symm ▸ kkl_max_influence hf⟩

/-! ## Section 4: Kalai's (2002) Fourier Proof of Arrow's Theorem -/

/-- A valid strict total ordering of 3 alternatives `{a, b, c}` encoded by its 3 pairwise
comparison bits `(a vs b, b vs c, c vs a)`, excluding the two cyclic triples `(T,T,T)` and
`(F,F,F)`. -/
abbrev ValidRanking := { t : Bool × Bool × Bool // ¬(t.1 = t.2.1 ∧ t.2.1 = t.2.2) }

/-- Real-valued Not-All-Equal predicate on `{-1, +1}^3`: equals `1` if not all equal, `0` if all
equal. -/
noncomputable def nae3 (x y z : ℝ) : ℝ :=
  (3 - (x * y + y * z + z * x)) / 4

lemma nae3_pmOne_eq_ite (a b c : Bool) :
    nae3 (pmOne a) (pmOne b) (pmOne c) = if a = b ∧ b = c then 0 else 1 := by
  cases a <;> cases b <;> cases c <;> norm_num [nae3, pmOne]

lemma nae3_eq_ite_of_pmOne {x y z : ℝ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1)
    (hz : z = 1 ∨ z = -1) :
    nae3 x y z = if x = y ∧ y = z then 0 else 1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    norm_num [nae3]

lemma card_validRanking : Fintype.card ValidRanking = 6 := by decide

/-- First pairwise comparison vector `(a vs b)` extracted from a voter profile. -/
def profileX {n : ℕ} (p : Fin n → ValidRanking) : Fin n → Bool := fun i => (p i).val.1

/-- Second pairwise comparison vector `(b vs c)` extracted from a voter profile. -/
def profileY {n : ℕ} (p : Fin n → ValidRanking) : Fin n → Bool := fun i => (p i).val.2.1

/-- Third pairwise comparison vector `(c vs a)` extracted from a voter profile. -/
def profileZ {n : ℕ} (p : Fin n → ValidRanking) : Fin n → Bool := fun i => (p i).val.2.2

/-- Probability that applying `f` symmetrically to all 3 pairs yields a rational (non-cyclic)
social outcome over the uniform distribution on all `6 ^ n` voter profiles. -/
noncomputable def condorcetRationalProb {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  (∑ p : Fin n → ValidRanking,
    nae3 (f (profileX p)) (f (profileY p)) (f (profileZ p))) / (6 : ℝ) ^ n

/-- `f` has zero Condorcet cycles if no valid voter profile produces all three pairwise outcomes
equal. -/
def HasZeroCondorcetCycles {n : ℕ} (f : (Fin n → Bool) → ℝ) : Prop :=
  ∀ p : Fin n → ValidRanking, ¬(f (profileX p) = f (profileY p) ∧ f (profileY p) = f (profileZ p))

private lemma validRanking_sum_pair_xy :
    ∑ t : ValidRanking, pmOne t.val.1 * pmOne t.val.2.1 = -2 := by
  have h : ∀ t : ValidRanking,
      pmOne t.val.1 * pmOne t.val.2.1 = ((if t.val.1 = t.val.2.1 then 1 else -1 : ℤ) : ℝ) := by
    intro ⟨⟨a, b, c⟩, _⟩; cases a <;> cases b <;> norm_num [pmOne]
  simp_rw [h, ← Int.cast_sum]
  have hsum : (∑ t : ValidRanking, if t.val.1 = t.val.2.1 then (1 : ℤ) else -1) = -2 := by decide
  rw [hsum]; norm_num

private lemma validRanking_sum_pair_yz :
    ∑ t : ValidRanking, pmOne t.val.2.1 * pmOne t.val.2.2 = -2 := by
  have h : ∀ t : ValidRanking,
      pmOne t.val.2.1 * pmOne t.val.2.2 = ((if t.val.2.1 = t.val.2.2 then 1 else -1 : ℤ) : ℝ) := by
    intro ⟨⟨a, b, c⟩, _⟩; cases b <;> cases c <;> norm_num [pmOne]
  simp_rw [h, ← Int.cast_sum]
  have hsum : (∑ t : ValidRanking, if t.val.2.1 = t.val.2.2 then (1 : ℤ) else -1) = -2 := by decide
  rw [hsum]; norm_num

private lemma validRanking_sum_pair_zx :
    ∑ t : ValidRanking, pmOne t.val.2.2 * pmOne t.val.1 = -2 := by
  have h : ∀ t : ValidRanking,
      pmOne t.val.2.2 * pmOne t.val.1 = ((if t.val.2.2 = t.val.1 then 1 else -1 : ℤ) : ℝ) := by
    intro ⟨⟨a, b, c⟩, _⟩; cases c <;> cases a <;> norm_num [pmOne]
  simp_rw [h, ← Int.cast_sum]
  have hsum : (∑ t : ValidRanking, if t.val.2.2 = t.val.1 then (1 : ℤ) else -1) = -2 := by decide
  rw [hsum]; norm_num

private lemma validRanking_sum_single_x :
    ∑ t : ValidRanking, pmOne t.val.1 = 0 := by
  have h : ∀ t : ValidRanking, pmOne t.val.1 = ((if t.val.1 then -1 else 1 : ℤ) : ℝ) := by
    intro ⟨⟨a, b, c⟩, _⟩; cases a <;> norm_num [pmOne]
  simp_rw [h, ← Int.cast_sum]
  have hsum : (∑ t : ValidRanking, if t.val.1 then (-1 : ℤ) else 1) = 0 := by decide
  rw [hsum]; norm_num

private lemma validRanking_sum_single_y :
    ∑ t : ValidRanking, pmOne t.val.2.1 = 0 := by
  have h : ∀ t : ValidRanking, pmOne t.val.2.1 = ((if t.val.2.1 then -1 else 1 : ℤ) : ℝ) := by
    intro ⟨⟨a, b, c⟩, _⟩; cases b <;> norm_num [pmOne]
  simp_rw [h, ← Int.cast_sum]
  have hsum : (∑ t : ValidRanking, if t.val.2.1 then (-1 : ℤ) else 1) = 0 := by decide
  rw [hsum]; norm_num

private lemma validRanking_sum_single_z :
    ∑ t : ValidRanking, pmOne t.val.2.2 = 0 := by
  have h : ∀ t : ValidRanking, pmOne t.val.2.2 = ((if t.val.2.2 then -1 else 1 : ℤ) : ℝ) := by
    intro ⟨⟨a, b, c⟩, _⟩; cases c <;> norm_num [pmOne]
  simp_rw [h, ← Int.cast_sum]
  have hsum : (∑ t : ValidRanking, if t.val.2.2 then (-1 : ℤ) else 1) = 0 := by decide
  rw [hsum]; norm_num

private lemma validRanking_sum_one : ∑ _t : ValidRanking, (1 : ℝ) = 6 := by
  simp only [Finset.sum_const, Finset.card_univ, card_validRanking, nsmul_eq_mul, mul_one,
    Nat.cast_ofNat]

private lemma expect_chi_pair_valid {n : ℕ}
    (u v : ValidRanking → Bool)
    (hxy : ∑ t : ValidRanking, pmOne (u t) * pmOne (v t) = -2)
    (hu : ∑ t : ValidRanking, pmOne (u t) = 0)
    (hv : ∑ t : ValidRanking, pmOne (v t) = 0)
    (S T : Finset (Fin n)) :
    (∑ p : Fin n → ValidRanking,
      chi S (fun i => u (p i)) * chi T (fun i => v (p i))) / (6 : ℝ) ^ n =
      if S = T then (-1 / 3 : ℝ) ^ S.card else 0 := by
  have hprod :
      ∑ p : Fin n → ValidRanking, chi S (fun i => u (p i)) * chi T (fun i => v (p i)) =
        ∏ i : Fin n,
          ∑ t : ValidRanking,
            (if i ∈ S then pmOne (u t) else 1) * (if i ∈ T then pmOne (v t) else 1) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.prod_mul_distrib]
    simp only [chi, Finset.prod_ite_mem, Finset.univ_inter]
  rw [hprod]
  have hfactor : ∀ i : Fin n,
      (∑ t : ValidRanking,
        (if i ∈ S then pmOne (u t) else 1) * (if i ∈ T then pmOne (v t) else 1)) / 6 =
        if i ∈ S then (if i ∈ T then (-1 / 3 : ℝ) else 0)
        else (if i ∈ T then 0 else 1) := by
    intro i
    by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T
    · simp only [hiS, hiT, ite_true, hxy]; norm_num
    · simp only [hiS, hiT, ite_true, ite_false, mul_one, hu]; norm_num
    · simp only [hiS, hiT, ite_true, ite_false, one_mul, hv]; norm_num
    · simp only [hiS, hiT, ite_false, mul_one, validRanking_sum_one]; norm_num
  have hdiv :
      (∏ i : Fin n,
        ∑ t : ValidRanking,
          (if i ∈ S then pmOne (u t) else 1) * (if i ∈ T then pmOne (v t) else 1)) / (6 : ℝ) ^ n =
        ∏ i : Fin n,
          ((∑ t : ValidRanking,
            (if i ∈ S then pmOne (u t) else 1) * (if i ∈ T then pmOne (v t) else 1)) / 6) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hdiv]
  simp_rw [hfactor]
  by_cases hST : S = T
  · subst hST
    simp only [ite_true]
    have hrew : ∀ i : Fin n,
        (if i ∈ S then if i ∈ S then (-1 / 3 : ℝ) else 0 else if i ∈ S then 0 else 1) =
          if i ∈ S then (-1 / 3 : ℝ) else 1 := by
      intro i; by_cases hi : i ∈ S <;> simp [hi]
    simp_rw [hrew]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  · simp only [hST, ite_false]
    have hex : ∃ i : Fin n, (i ∈ S ∧ i ∉ T) ∨ (i ∉ S ∧ i ∈ T) := by
      by_contra hall
      push Not at hall
      apply hST
      ext i
      constructor
      · intro hiS; exact (hall i).1 hiS
      · intro hiT; by_contra hiS; exact (hall i).2 hiS hiT
    rcases hex with ⟨i, ⟨hiS, hiT⟩ | ⟨hiS, hiT⟩⟩
    · exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hiS, hiT])
    · exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hiS, hiT])

private lemma expect_pair_fourier {n : ℕ} (f : (Fin n → Bool) → ℝ)
    (u v : ValidRanking → Bool)
    (hxy : ∑ t : ValidRanking, pmOne (u t) * pmOne (v t) = -2)
    (hu : ∑ t : ValidRanking, pmOne (u t) = 0)
    (hv : ∑ t : ValidRanking, pmOne (v t) = 0) :
    (∑ p : Fin n → ValidRanking,
      f (fun i => u (p i)) * f (fun i => v (p i))) / (6 : ℝ) ^ n =
      ∑ S : Finset (Fin n), (-1 / 3 : ℝ) ^ S.card * (fourierCoeff f S) ^ 2 := by
  have hrew :
      ∀ p : Fin n → ValidRanking,
        f (fun i => u (p i)) * f (fun i => v (p i)) =
          ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
            fourierCoeff f S * fourierCoeff f T *
              (chi S (fun i => u (p i)) * chi T (fun i => v (p i))) := by
    intro p
    rw [fourier_inversion f (fun i => u (p i)), fourier_inversion f (fun i => v (p i)),
        Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => by ring
  simp_rw [hrew]
  rw [Finset.sum_comm, sum_div_eq]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_comm, sum_div_eq]
  simp_rw [← Finset.mul_sum, mul_div_assoc, expect_chi_pair_valid u v hxy hu hv]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- **Kalai's (2002) NAE Fourier Identity**: for any `f : (Fin n → Bool) → ℝ`, the expected value
of `nae3 (f x) (f y) (f z)` over all `6 ^ n` valid 3-alternative voter profiles equals
`3 / 4 - (3 / 4) · ∑ S, (-1 / 3)^{|S|} f̂(S)^2`. -/
theorem kalai_nae_identity {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    condorcetRationalProb f =
      3 / 4 - (3 / 4) * ∑ S : Finset (Fin n), (-1 / 3 : ℝ) ^ S.card * (fourierCoeff f S) ^ 2 := by
  simp only [condorcetRationalProb, nae3, ← sum_div_eq, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  have hconst : (∑ _p : Fin n → ValidRanking, (3 : ℝ)) / (6 : ℝ) ^ n = 3 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, card_validRanking,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hne : (6 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [hne]
  have h1 := expect_pair_fourier f (fun t => t.val.1) (fun t => t.val.2.1)
    validRanking_sum_pair_xy validRanking_sum_single_x validRanking_sum_single_y
  have h2 := expect_pair_fourier f (fun t => t.val.2.1) (fun t => t.val.2.2)
    validRanking_sum_pair_yz validRanking_sum_single_y validRanking_sum_single_z
  have h3 := expect_pair_fourier f (fun t => t.val.2.2) (fun t => t.val.1)
    validRanking_sum_pair_zx validRanking_sum_single_z validRanking_sum_single_x
  change ((∑ _p : Fin n → ValidRanking, (3 : ℝ)) -
      ((∑ p : Fin n → ValidRanking, f (fun i => (p i).val.1) * f (fun i => (p i).val.2.1)) +
       (∑ p : Fin n → ValidRanking, f (fun i => (p i).val.2.1) * f (fun i => (p i).val.2.2)) +
       (∑ p : Fin n → ValidRanking, f (fun i => (p i).val.2.2) * f (fun i => (p i).val.1)))) /
      4 / (6 : ℝ) ^ n = _
  rw [div_right_comm, sub_div, add_div, add_div, hconst, h1, h2, h3]
  ring

lemma condorcetRationalProb_eq_one_of_zero_cycles {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsPmOneValued f) (hzc : HasZeroCondorcetCycles f) :
    condorcetRationalProb f = 1 := by
  simp only [condorcetRationalProb]
  have h1 : ∀ p : Fin n → ValidRanking,
      nae3 (f (profileX p)) (f (profileY p)) (f (profileZ p)) = 1 := by
    intro p
    rw [nae3_eq_ite_of_pmOne (hf _) (hf _) (hf _)]
    simp [hzc p]
  simp_rw [h1]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, card_validRanking,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  have hne : (6 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hne]

/-- A `±1`-valued linear function `f(x) = ∑_i a_i pmOne (x i)` is a dictator or anti-dictator. -/
private lemma pmOne_linear_is_dictator {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsPmOneValued f)
    (hdeg1 : ∀ S : Finset (Fin n), S.card ≠ 1 → fourierCoeff f S = 0) :
    ∃ i : Fin n, (∀ x, f x = pmOne (x i)) ∨ (∀ x, f x = -pmOne (x i)) := by
  set a : Fin n → ℝ := fun i => fourierCoeff f {i}
  have hlin : ∀ x : Fin n → Bool, f x = ∑ k : Fin n, a k * pmOne (x k) := by
    intro x
    rw [fourier_inversion f x]
    have hrew : ∑ S : Finset (Fin n), fourierCoeff f S * chi S x =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 1),
          fourierCoeff f S * chi S x := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases h1 : S.card = 1
      · simp [h1]
      · simp [h1, hdeg1 S h1]
    rw [hrew]
    symm
    refine Finset.sum_bij (fun k _ => ({k} : Finset (Fin n))) ?_ ?_ ?_ ?_
    · intro k _; simp
    · intro k₁ _ k₂ _ heq; exact Finset.singleton_injective heq
    · intro S hS
      rcases Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2 with ⟨k, rfl⟩
      exact ⟨k, Finset.mem_univ k, rfl⟩
    · intro k _; simp [a]
  have hsum_sq : ∑ k : Fin n, a k ^ 2 = 1 := by
    have hpar := parseval_pmOne hf
    rw [← hpar]
    have hrew : ∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2 =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 1),
          (fourierCoeff f S) ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases h1 : S.card = 1
      · simp [h1]
      · simp [h1, hdeg1 S h1]
    rw [hrew]
    refine Finset.sum_bij (fun k _ => ({k} : Finset (Fin n))) ?_ ?_ ?_ ?_
    · intro k _; simp
    · intro k₁ _ k₂ _ heq; exact Finset.singleton_injective heq
    · intro S hS
      rcases Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2 with ⟨k, rfl⟩
      exact ⟨k, Finset.mem_univ k, rfl⟩
    · intro k _; rfl
  have hdisj : ∀ i j : Fin n, i ≠ j → a i * a j = 0 := by
    intro i j hij
    let x0 : Fin n → Bool := fun _ => false
    let x00 := Function.update (Function.update x0 i false) j false
    let x01 := Function.update (Function.update x0 i false) j true
    let x10 := Function.update (Function.update x0 i true) j false
    let x11 := Function.update (Function.update x0 i true) j true
    set R : ℝ := ∑ k ∈ (Finset.univ.erase i).erase j, a k
    have heval : ∀ bi bj : Bool,
        f (Function.update (Function.update x0 i bi) j bj) =
          R + a i * pmOne bi + a j * pmOne bj := by
      intro bi bj
      rw [hlin]
      have h1 := Finset.add_sum_erase Finset.univ
        (fun k => a k * pmOne (Function.update (Function.update x0 i bi) j bj k))
        (Finset.mem_univ i)
      have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      have h2 := Finset.add_sum_erase (Finset.univ.erase i)
        (fun k => a k * pmOne (Function.update (Function.update x0 i bi) j bj k)) hjmem
      have hi_val : Function.update (Function.update x0 i bi) j bj i = bi := by
        simp [hij]
      have hj_val : Function.update (Function.update x0 i bi) j bj j = bj := by
        simp
      have hrest :
          ∑ k ∈ (Finset.univ.erase i).erase j,
            a k * pmOne (Function.update (Function.update x0 i bi) j bj k) = R := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [hkj, hki, x0]
      rw [← h1, ← h2, hi_val, hj_val, hrest]
      ring
    have s00 : (R + a i + a j) ^ 2 = 1 := by
      have h := hf.sq_eq_one x00
      have e := heval false false
      simp only [pmOne_false, mul_one] at e
      rwa [e] at h
    have s01 : (R + a i - a j) ^ 2 = 1 := by
      have h := hf.sq_eq_one x01
      have e := heval false true
      simp only [pmOne_false, pmOne_true, mul_one, mul_neg] at e
      rwa [show R + a i - a j = R + a i + -a j by ring, ← e]
    have s10 : (R - a i + a j) ^ 2 = 1 := by
      have h := hf.sq_eq_one x10
      have e := heval true false
      simp only [pmOne_false, pmOne_true, mul_one, mul_neg] at e
      rwa [show R - a i + a j = R + -a i + a j by ring, ← e]
    have s11 : (R - a i - a j) ^ 2 = 1 := by
      have h := hf.sq_eq_one x11
      have e := heval true true
      simp only [pmOne_true, mul_one, mul_neg] at e
      rwa [show R - a i - a j = R + -a i + -a j by ring, ← e]
    have hid :
        (R + a i + a j) ^ 2 - (R + a i - a j) ^ 2 - (R - a i + a j) ^ 2 + (R - a i - a j) ^ 2 =
          8 * (a i * a j) := by ring
    linarith
  have hex : ∃ i : Fin n, a i ≠ 0 := by
    by_contra hall
    push Not at hall
    have : ∑ k : Fin n, a k ^ 2 = 0 := Finset.sum_eq_zero fun k _ => by simp [hall k]
    linarith
  rcases hex with ⟨i, hi⟩
  have hzero : ∀ k : Fin n, k ≠ i → a k = 0 := by
    intro k hki
    have hmul := hdisj i k hki.symm
    exact (mul_eq_zero.mp hmul).resolve_left hi
  have hai_sq : a i ^ 2 = 1 := by
    have heq : ∑ k : Fin n, a k ^ 2 = a i ^ 2 := by
      rw [Finset.sum_eq_single i]
      · intro k _ hki; simp [hzero k hki]
      · intro h; exact absurd (Finset.mem_univ i) h
    linarith
  have hfx : ∀ x : Fin n → Bool, f x = a i * pmOne (x i) := by
    intro x
    rw [hlin, Finset.sum_eq_single i]
    · intro k _ hki; simp [hzero k hki]
    · intro h; exact absurd (Finset.mem_univ i) h
  rcases sq_eq_one_iff.mp hai_sq with h1 | hm1
  · exact ⟨i, Or.inl fun x => by rw [hfx, h1, one_mul]⟩
  · exact ⟨i, Or.inr fun x => by rw [hfx, hm1, neg_one_mul]⟩

/-- **Arrow's Impossibility Theorem (Kalai 2002 Fourier Proof)**:
every non-constant `±1`-valued symmetric social choice function with zero Condorcet cycles is
a dictator or an anti-dictator. -/
theorem arrows_theorem_fourier {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsPmOneValued f)
    (_hnc : ¬∃ c : ℝ, ∀ x, f x = c) (hzc : HasZeroCondorcetCycles f) :
    ∃ i : Fin n, (∀ x, f x = pmOne (x i)) ∨ (∀ x, f x = -pmOne (x i)) := by
  have hprob : condorcetRationalProb f = 1 := condorcetRationalProb_eq_one_of_zero_cycles hf hzc
  have hkalai := kalai_nae_identity f
  rw [hprob] at hkalai
  have hsum_neg :
      ∑ S : Finset (Fin n), (-1 / 3 : ℝ) ^ S.card * (fourierCoeff f S) ^ 2 = -1 / 3 := by
    linarith
  have hpar := parseval_pmOne hf
  have hdiff_zero :
      ∑ S : Finset (Fin n), ((-1 / 3 : ℝ) ^ S.card + 1 / 3) * (fourierCoeff f S) ^ 2 = 0 := by
    have hrew :
        ∑ S : Finset (Fin n), ((-1 / 3 : ℝ) ^ S.card + 1 / 3) * (fourierCoeff f S) ^ 2 =
          (∑ S : Finset (Fin n), (-1 / 3 : ℝ) ^ S.card * (fourierCoeff f S) ^ 2) +
          (1 / 3 : ℝ) * ∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => by ring
    rw [hrew, hsum_neg, hpar]
    ring
  have hcoef_pos : ∀ k : ℕ, k ≠ 1 → 0 < (-1 / 3 : ℝ) ^ k + 1 / 3 := by
    intro k hk
    match k with
    | 0 => norm_num
    | 1 => exact absurd rfl hk
    | k' + 2 =>
      have habs : |(-1 / 3 : ℝ) ^ (k' + 2)| ≤ 1 / 9 := by
        rw [abs_pow]
        have h1 : |(-1 / 3 : ℝ)| = 1 / 3 := by norm_num
        rw [h1]
        calc
          (1 / 3 : ℝ) ^ (k' + 2) ≤ (1 / 3 : ℝ) ^ 2 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ = 1 / 9 := by norm_num
      have hge : -(1 / 9 : ℝ) ≤ (-1 / 3 : ℝ) ^ (k' + 2) := (abs_le.mp habs).1
      linarith
  have hterm_nn : ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))),
      0 ≤ ((-1 / 3 : ℝ) ^ S.card + 1 / 3) * (fourierCoeff f S) ^ 2 := by
    intro S _
    by_cases h1 : S.card = 1
    · rw [h1]; norm_num
    · exact mul_nonneg (le_of_lt (hcoef_pos S.card h1)) (sq_nonneg _)
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hdiff_zero
  have hdeg1 : ∀ S : Finset (Fin n), S.card ≠ 1 → fourierCoeff f S = 0 := by
    intro S hS
    have htz := hall_zero S (Finset.mem_univ S)
    have hcp := hcoef_pos S.card hS
    have hsq0 : (fourierCoeff f S) ^ 2 = 0 := (mul_eq_zero.mp htz).resolve_left (ne_of_gt hcp)
    exact sq_eq_zero_iff.mp hsq0
  exact pmOne_linear_is_dictator hf hdeg1

/-! ## Section 5: LMN (1993) Fourier Concentration -/

/-- Exact degree bound for decision trees: every Fourier coefficient of `pmOne ∘ T.eval` on a
subset of size strictly greater than `T.depth` vanishes identically. -/
theorem dt_fourierCoeff_eq_zero_of_gt_depth {n : ℕ} :
    ∀ (T : DecisionTree n) (S : Finset (Fin n)),
      T.depth < S.card → fourierCoeff (fun x => pmOne (T.eval x)) S = 0
  | .leaf b, S, hgt => by
    have hne : S ≠ ∅ := by
      intro h0
      subst h0
      simp [DecisionTree.depth] at hgt
    rw [show (fun x : Fin n → Bool => pmOne ((DecisionTree.leaf b).eval x)) =
          fun _ => pmOne b from rfl]
    simp [fourierCoeff_const, hne]
  | .branch v t0 t1, S, hgt => by
    have hrew : (fun x : Fin n → Bool => pmOne ((DecisionTree.branch v t0 t1).eval x)) =
        fun x => (1 / 2 : ℝ) * pmOne (t0.eval x) +
                 (1 / 2 : ℝ) * (pmOne (t0.eval x) * chi {v} x) +
                 (1 / 2 : ℝ) * pmOne (t1.eval x) -
                 (1 / 2 : ℝ) * (pmOne (t1.eval x) * chi {v} x) := by
      funext x
      simp only [DecisionTree.eval, chi_singleton]
      cases hx : x v <;> cases h0 : t0.eval x <;> cases h1 : t1.eval x <;> norm_num [pmOne]
    rw [hrew, fourierCoeff_sub, fourierCoeff_add, fourierCoeff_add,
        fourierCoeff_const_mul, fourierCoeff_const_mul,
        fourierCoeff_const_mul, fourierCoeff_const_mul,
        fourierCoeff_mul_chi, fourierCoeff_mul_chi]
    have hsd_card : S.card - 1 ≤ (symmDiff {v} S).card := by
      by_cases hv : v ∈ S
      · have heq : symmDiff {v} S = S.erase v := by
          ext i; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
          by_cases hi : i = v <;> simp [hi, hv]
        rw [heq, Finset.card_erase_of_mem hv]
      · have heq : symmDiff {v} S = insert v S := by
          ext i; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
          by_cases hi : i = v <;> simp [hi, hv]
        rw [heq, Finset.card_insert_of_notMem hv]; omega
    simp only [DecisionTree.depth] at hgt
    have h0a := dt_fourierCoeff_eq_zero_of_gt_depth t0 S (by omega)
    have h0b := dt_fourierCoeff_eq_zero_of_gt_depth t0 (symmDiff {v} S) (by omega)
    have h1a := dt_fourierCoeff_eq_zero_of_gt_depth t1 S (by omega)
    have h1b := dt_fourierCoeff_eq_zero_of_gt_depth t1 (symmDiff {v} S) (by omega)
    rw [h0a, h0b, h1a, h1b]
    ring

/-- The Fourier weight of a real function `f` on subsets of cardinality at least `k`. -/
noncomputable def fourierTailWeight {n : ℕ} (k : ℕ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => k ≤ S.card), (fourierCoeff f S) ^ 2

lemma fourierTailWeight_nonneg {n : ℕ} (k : ℕ) (f : (Fin n → Bool) → ℝ) :
    0 ≤ fourierTailWeight k f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma fourierTailWeight_le_one_of_pmOne {n : ℕ} (k : ℕ) {f : (Fin n → Bool) → ℝ}
    (hf : IsPmOneValued f) : fourierTailWeight k f ≤ 1 := by
  calc
    fourierTailWeight k f ≤ ∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    _ = 1 := parseval_pmOne hf

lemma fourierTailWeight_neg {n : ℕ} (k : ℕ) (f : (Fin n → Bool) → ℝ) :
    fourierTailWeight k (fun x => -f x) = fourierTailWeight k f := by
  simp only [fourierTailWeight, fourierCoeff_neg, neg_sq]

lemma dt_fourierWeight_ge_depth_succ_eq_zero {n : ℕ} (T : DecisionTree n) {d : ℕ}
    (hd : T.depth < d) :
    fourierTailWeight d (fun x => pmOne (T.eval x)) = 0 := by
  refine Finset.sum_eq_zero fun S hS => ?_
  have hle : d ≤ S.card := (Finset.mem_filter.mp hS).2
  simp [dt_fourierCoeff_eq_zero_of_gt_depth T S (by omega)]

/-- Restriction of a real-valued function `f` by `ρ : ComplexityTheory.Restriction n`. -/
def restrictFn {n : ℕ} (ρ : Restriction n) (f : (Fin n → Bool) → ℝ) : (Fin n → Bool) → ℝ :=
  fun x => f (ρ.extend x)

/-- Build the restriction leaving `J` free and fixing coordinates outside `J` according to `z`. -/
private def restrictionOf {n : ℕ} (J : Finset (Fin n)) (z : Fin n → Bool) : Restriction n :=
  fun i => if i ∈ J then none else some (z i)

private lemma restrictionOf_stars {n : ℕ} (J : Finset (Fin n)) (z : Fin n → Bool) :
    (restrictionOf J z).stars = J := by
  ext i
  by_cases hi : i ∈ J <;> simp [Restriction.stars, restrictionOf, hi]

private lemma chi_extend_restrictionOf {n : ℕ} (S J : Finset (Fin n)) (z x : Fin n → Bool) :
    chi S ((restrictionOf J z).extend x) = chi (S ∩ J) x * chi (S \ J) z := by
  have hsplit : S = (S ∩ J) ∪ (S \ J) := by rw [Finset.union_comm]; exact (Finset.sdiff_union_inter S J).symm
  have hdisj : Disjoint (S ∩ J) (S \ J) := (Finset.disjoint_sdiff_inter S J).symm
  conv_lhs => rw [hsplit]
  simp only [chi, Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hiJ : i ∈ J := (Finset.mem_inter.mp hi).2
    simp [Restriction.extend, restrictionOf, hiJ]
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hiJ : i ∉ J := (Finset.mem_sdiff.mp hi).2
    simp [Restriction.extend, restrictionOf, hiJ]

private lemma fourierCoeff_restrictFn_of {n : ℕ} (J : Finset (Fin n)) (z : Fin n → Bool)
    (f : (Fin n → Bool) → ℝ) (T : Finset (Fin n)) :
    fourierCoeff (restrictFn (restrictionOf J z) f) T =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S ∩ J = T),
        fourierCoeff f S * chi (S \ J) z := by
  have hrew : restrictFn (restrictionOf J z) f =
      fun x => ∑ S : Finset (Fin n),
        (fourierCoeff f S * chi (S \ J) z) * chi (S ∩ J) x := by
    funext x
    simp only [restrictFn]
    rw [fourier_inversion f ((restrictionOf J z).extend x)]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [chi_extend_restrictionOf]
    ring
  rw [hrew, fourierCoeff_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [fourierCoeff_const_mul, fourierCoeff_chi]
  split_ifs <;> ring

private lemma expect_fourierCoeff_restrictFn_sq {n : ℕ} (J : Finset (Fin n))
    (f : (Fin n → Bool) → ℝ) (T : Finset (Fin n)) :
    expect (fun z => (fourierCoeff (restrictFn (restrictionOf J z) f) T) ^ 2) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S ∩ J = T),
        (fourierCoeff f S) ^ 2 := by
  simp_rw [fourierCoeff_restrictFn_of, sq, Finset.sum_mul, Finset.mul_sum]
  rw [expect_sum]
  refine Finset.sum_congr rfl fun S₁ hS₁ => ?_
  rw [expect_sum]
  have h1 : S₁ ∩ J = T := (Finset.mem_filter.mp hS₁).2
  rw [Finset.sum_eq_single S₁]
  · have hrew : (fun z => fourierCoeff f S₁ * chi (S₁ \ J) z *
        (fourierCoeff f S₁ * chi (S₁ \ J) z)) =
        fun _ => fourierCoeff f S₁ * fourierCoeff f S₁ := by
      funext z
      have hsq := chi_mul_self (S₁ \ J) z
      calc
        fourierCoeff f S₁ * chi (S₁ \ J) z * (fourierCoeff f S₁ * chi (S₁ \ J) z)
            = fourierCoeff f S₁ * fourierCoeff f S₁ * (chi (S₁ \ J) z * chi (S₁ \ J) z) := by ring
        _ = fourierCoeff f S₁ * fourierCoeff f S₁ := by rw [hsq, mul_one]
    rw [hrew, expect_const]
  · intro S₂ hS₂ hne
    have h2 : S₂ ∩ J = T := (Finset.mem_filter.mp hS₂).2
    have hdiff_ne : S₁ \ J ≠ S₂ \ J := by
      intro heq
      apply hne
      have e1 : S₁ = (S₁ \ J) ∪ (S₁ ∩ J) := (Finset.sdiff_union_inter S₁ J).symm
      have e2 : S₂ = (S₂ \ J) ∪ (S₂ ∩ J) := (Finset.sdiff_union_inter S₂ J).symm
      rw [e1, e2, heq, h1, h2]
    have hrew : (fun z => fourierCoeff f S₁ * chi (S₁ \ J) z *
        (fourierCoeff f S₂ * chi (S₂ \ J) z)) =
        fun z => (fourierCoeff f S₁ * fourierCoeff f S₂) * (chi (S₁ \ J) z * chi (S₂ \ J) z) := by
      funext z; ring
    rw [hrew, expect_const_mul, chi_orthonormal]
    simp [hdiff_ne]
  · intro h; exact absurd hS₁ h

private lemma expect_fourierTailWeight_fixedStars {n : ℕ} (J : Finset (Fin n)) (d : ℕ)
    (f : (Fin n → Bool) → ℝ) :
    expect (fun z => fourierTailWeight d (restrictFn (restrictionOf J z) f)) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => d ≤ (S ∩ J).card),
        (fourierCoeff f S) ^ 2 := by
  simp only [fourierTailWeight]
  rw [expect_sum]
  simp_rw [expect_fourierCoeff_restrictFn_sq]
  have hmap :
      ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => d ≤ (S ∩ J).card),
        S ∩ J ∈ Finset.univ.filter (fun T : Finset (Fin n) => d ≤ T.card) := by
    intro S hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hS).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap (fun S => (fourierCoeff f S) ^ 2)]
  refine Finset.sum_congr rfl fun T hT => ?_
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hdT : d ≤ T.card := (Finset.mem_filter.mp hT).2
  constructor
  · intro h; exact ⟨by rw [h]; exact hdT, h⟩
  · intro h; exact h.2

private lemma sum_fiber_restrictionsWithStars {n s : ℕ} (J : Finset (Fin n)) (hJ : J.card = s)
    (G : Restriction n → ℝ) :
    ∑ ρ ∈ (restrictionsWithStars n s).filter (fun ρ => ρ.stars = J), G ρ =
      (∑ z : Fin n → Bool, G (restrictionOf J z)) / (2 : ℝ) ^ s := by
  let fiber := (restrictionsWithStars n s).filter (fun ρ => ρ.stars = J)
  have hmap : ∀ z ∈ (Finset.univ : Finset (Fin n → Bool)), restrictionOf J z ∈ fiber := by
    intro z _
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      restrictionOf_stars J z⟩
    rw [Restriction.starCount, restrictionOf_stars, hJ]
  have hsplit := Finset.sum_fiberwise_of_maps_to hmap (fun z => G (restrictionOf J z))
  have hcard_fiber : ∀ ρ ∈ fiber,
      (Finset.univ.filter (fun z : Fin n → Bool => restrictionOf J z = ρ)).card = 2 ^ s := by
    intro ρ hρ
    have hstars : ρ.stars = J := (Finset.mem_filter.mp hρ).2
    let e : {z : Fin n → Bool // z ∈ Finset.univ.filter (fun z => restrictionOf J z = ρ)} ≃
        ({i : Fin n // i ∈ J} → Bool) :=
      { toFun := fun ⟨z, _⟩ ⟨i, _⟩ => z i
        invFun := fun g =>
          ⟨fun i => if hi : i ∈ J then g ⟨i, hi⟩ else (ρ i).getD false, by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            funext i
            by_cases hi : i ∈ J
            · have hnone : ρ i = none := Restriction.mem_stars_iff.mp (hstars ▸ hi)
              simp [restrictionOf, hi, hnone]
            · cases hρi : ρ i with
              | none => exact absurd (hstars ▸ Restriction.mem_stars_iff.mpr hρi) hi
              | some b => simp [restrictionOf, hi, hρi]⟩
        left_inv := fun ⟨z, hz⟩ => by
          apply Subtype.ext
          funext i
          have hrz : restrictionOf J z = ρ := (Finset.mem_filter.mp hz).2
          by_cases hi : i ∈ J
          · simp [hi]
          · have hρi : ρ i = some (z i) := by rw [← hrz]; simp [restrictionOf, hi]
            simp [hi, hρi]
        right_inv := fun g => by funext ⟨i, hi⟩; simp [hi] }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_coe, hJ]
  have htot :
      ∑ z : Fin n → Bool, G (restrictionOf J z) = (2 : ℝ) ^ s * ∑ ρ ∈ fiber, G ρ := by
    rw [← hsplit, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hconst :
        ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => restrictionOf J z = ρ),
          G (restrictionOf J z) =
        ∑ _z ∈ Finset.univ.filter (fun z : Fin n → Bool => restrictionOf J z = ρ), G ρ :=
      Finset.sum_congr rfl fun z hz => by rw [(Finset.mem_filter.mp hz).2]
    rw [hconst, Finset.sum_const, hcard_fiber ρ hρ, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  change ∑ ρ ∈ fiber, G ρ = _
  rw [htot]
  field_simp [two_pow_ne_zero_real s]

/-- **Random-Restriction Fourier Weight Identity**: averaging the Fourier weight above degree `d`
of `f ∘ ρ` over all restrictions `ρ` with `s` stars equals
`∑ S, f̂(S)^2 · Pr_{|J| = s}[|S ∩ J| ≥ d]`. -/
theorem random_restriction_fourier_weight {n s : ℕ} (hs : s ≤ n) (d : ℕ)
    (f : (Fin n → Bool) → ℝ) :
    (∑ ρ ∈ restrictionsWithStars n s, fourierTailWeight d (restrictFn ρ f)) /
        ((restrictionsWithStars n s).card : ℝ) =
      ∑ S : Finset (Fin n),
        (fourierCoeff f S) ^ 2 *
          ((((Finset.univ : Finset (Fin n)).powersetCard s).filter
              (fun J => d ≤ (S ∩ J).card)).card : ℝ) / (n.choose s : ℝ) := by
  set U := (Finset.univ : Finset (Fin n)).powersetCard s
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := by
    have : U.card = n.choose s := by simp [U]
    rw [this]; exact_mod_cast Nat.choose_pos hs
  have hRcard : ((restrictionsWithStars n s).card : ℝ) = (U.card : ℝ) * (2 : ℝ) ^ (n - s) := by
    rw [card_restrictionsWithStars]
    have : U.card = n.choose s := by simp [U]
    rw [this]; push_cast; rfl
  have hmap : ∀ ρ ∈ restrictionsWithStars n s, ρ.stars ∈ U := by
    intro ρ hρ
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hρ).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap
        (fun ρ => fourierTailWeight d (restrictFn ρ f))]
  have hpow_split : (2 : ℝ) ^ n = (2 : ℝ) ^ s * (2 : ℝ) ^ (n - s) := by
    rw [← pow_add, Nat.add_sub_cancel' hs]
  have hrew :
      (∑ J ∈ U, ∑ ρ ∈ (restrictionsWithStars n s).filter (fun ρ => ρ.stars = J),
        fourierTailWeight d (restrictFn ρ f)) / ((restrictionsWithStars n s).card : ℝ) =
      (∑ J ∈ U, expect (fun z => fourierTailWeight d (restrictFn (restrictionOf J z) f))) /
        (U.card : ℝ) := by
    have hinner : ∀ J ∈ U,
        ∑ ρ ∈ (restrictionsWithStars n s).filter (fun ρ => ρ.stars = J),
          fourierTailWeight d (restrictFn ρ f) =
        (2 : ℝ) ^ (n - s) *
          expect (fun z => fourierTailWeight d (restrictFn (restrictionOf J z) f)) := by
      intro J hJ
      have hcardJ : J.card = s := (Finset.mem_powersetCard.mp hJ).2
      rw [sum_fiber_restrictionsWithStars J hcardJ, expect, hpow_split]
      field_simp [two_pow_ne_zero_real s, two_pow_ne_zero_real (n - s)]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, hRcard]
    field_simp [two_pow_ne_zero_real (n - s), ne_of_gt hU_pos]
  rw [hrew]
  simp_rw [expect_fourierTailWeight_fixedStars, Finset.sum_filter]
  rw [Finset.sum_comm, sum_div_eq]
  have hU_eq : U.card = n.choose s := by simp [U]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hU_eq]
  ring

private lemma card_powersetCard_mem {n s : ℕ} (hs : s ≤ n) (i : Fin n) :
    (((Finset.univ : Finset (Fin n)).powersetCard s).filter (fun J => i ∈ J)).card =
      if s = 0 then 0 else (n - 1).choose (s - 1) := by
  by_cases hs0 : s = 0
  · subst hs0
    simp only [ite_true]
    rw [Finset.card_eq_zero]
    ext J
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.card_eq_zero,
      Finset.notMem_empty, iff_false, not_and]
    intro h
    rw [h.2]
    exact Finset.notMem_empty i
  · simp only [hs0, ite_false]
    have h1 :
        (((Finset.univ : Finset (Fin n)).powersetCard s).filter (fun J => i ∈ J)).card =
          ((Finset.univ.erase i).powersetCard (s - 1)).card := by
      refine Finset.card_bij (fun J _ => J.erase i) ?_ ?_ ?_
      · intro J hJ
        rcases Finset.mem_filter.mp hJ with ⟨hJp, hiJ⟩
        have hcard : J.card = s := (Finset.mem_powersetCard.mp hJp).2
        refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
        · intro j hj; exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ j⟩
        · rw [Finset.card_erase_of_mem hiJ, hcard]
      · intro J₁ hJ₁ J₂ hJ₂ heq
        have hi1 : i ∈ J₁ := (Finset.mem_filter.mp hJ₁).2
        have hi2 : i ∈ J₂ := (Finset.mem_filter.mp hJ₂).2
        have := congrArg (insert i) heq
        simpa [Finset.insert_erase hi1, Finset.insert_erase hi2] using this
      · intro K hK
        rcases Finset.mem_powersetCard.mp hK with ⟨hsub, hcard⟩
        have hiK : i ∉ K := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
        refine ⟨insert i K, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self i K⟩, Finset.erase_insert hiK⟩
        rw [Finset.card_insert_of_notMem hiK, hcard]
        omega
    rw [h1, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]

private lemma card_powersetCard_mem_two {n s : ℕ} (i j : Fin n) (hij : i ≠ j) :
    (((Finset.univ : Finset (Fin n)).powersetCard s).filter (fun J => i ∈ J ∧ j ∈ J)).card =
      if s < 2 then 0 else (n - 2).choose (s - 2) := by
  by_cases hs2 : s < 2
  · simp only [hs2, ite_true]
    rw [Finset.card_eq_zero]
    ext J
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.notMem_empty, iff_false, not_and]
    intro hJp hiJ hjJ
    have h2 : 2 ≤ J.card := by
      have hsub : ({i, j} : Finset (Fin n)) ⊆ J := by
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk'
        · exact hiJ
        · rw [Finset.mem_singleton.mp hk']; exact hjJ
      calc
        2 = ({i, j} : Finset (Fin n)).card := (Finset.card_pair hij).symm
        _ ≤ J.card := Finset.card_le_card hsub
    omega
  · simp only [hs2, ite_false]
    have h1 :
        (((Finset.univ : Finset (Fin n)).powersetCard s).filter
          (fun J => i ∈ J ∧ j ∈ J)).card =
          (((Finset.univ.erase i).erase j).powersetCard (s - 2)).card := by
      refine Finset.card_bij (fun J _ => (J.erase i).erase j) ?_ ?_ ?_
      · intro J hJ
        rcases Finset.mem_filter.mp hJ with ⟨hJp, hiJ, hjJ⟩
        have hcard : J.card = s := (Finset.mem_powersetCard.mp hJp).2
        refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
        · intro k hk
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          exact Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩
        · have hj' : j ∈ J.erase i := Finset.mem_erase.mpr ⟨hij.symm, hjJ⟩
          rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hiJ, hcard]
          omega
      · intro J₁ hJ₁ J₂ hJ₂ heq
        rcases Finset.mem_filter.mp hJ₁ with ⟨_, hi1, hj1⟩
        rcases Finset.mem_filter.mp hJ₂ with ⟨_, hi2, hj2⟩
        have hj1' : j ∈ J₁.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj1⟩
        have hj2' : j ∈ J₂.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj2⟩
        have h2 := congrArg (insert j) heq
        rw [Finset.insert_erase hj1', Finset.insert_erase hj2'] at h2
        have h3 := congrArg (insert i) h2
        simpa [Finset.insert_erase hi1, Finset.insert_erase hi2] using h3
      · intro K hK
        rcases Finset.mem_powersetCard.mp hK with ⟨hsub, hcard⟩
        have hjK : j ∉ K := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
        have hiK : i ∉ K := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hsub h)).2).1 rfl
        have hi_ins : i ∉ insert j K := by simp [hij, hiK]
        refine ⟨insert i (insert j K),
          Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
            Finset.mem_insert_self i _, Finset.mem_insert_of_mem (Finset.mem_insert_self j _)⟩,
          ?_⟩
        · rw [Finset.card_insert_of_notMem hi_ins, Finset.card_insert_of_notMem hjK, hcard]
          omega
        · rw [Finset.erase_insert hi_ins, Finset.erase_insert hjK]
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [h1, Finset.card_powersetCard, Finset.card_erase_of_mem hj_mem,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        Nat.sub_sub]

private lemma hypergeom_tail_half {n s k d : ℕ} (hs : s ≤ n) (hn : 1 ≤ n)
    (h8 : 8 * n ≤ k * s) (hd : 2 * d * n ≤ k * s) {S : Finset (Fin n)} (hS : k ≤ S.card) :
    (1 / 2 : ℝ) ≤
      ((((Finset.univ : Finset (Fin n)).powersetCard s).filter
          (fun J => d ≤ (S ∩ J).card)).card : ℝ) / (n.choose s : ℝ) := by
  set U := (Finset.univ : Finset (Fin n)).powersetCard s
  set m : ℕ := S.card
  set μ : ℝ := (m * s : ℝ) / (n : ℝ)
  have hU_card : U.card = n.choose s := by simp [U]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hch_pos : (0 : ℝ) < (n.choose s : ℝ) := by exact_mod_cast Nat.choose_pos hs
  have hμ_ge8 : (8 : ℝ) ≤ μ := by
    simp only [μ]
    rw [le_div_iff₀ hn_pos]
    have hnat : 8 * n ≤ m * s := le_trans h8 (Nat.mul_le_mul_right s hS)
    exact_mod_cast hnat
  have hd_le_half : (d : ℝ) ≤ μ / 2 := by
    simp only [μ]
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm, le_div_iff₀ hn_pos]
    have hnat : 2 * d * n ≤ m * s := le_trans hd (Nat.mul_le_mul_right s hS)
    have hcast : ((2 * d * n : ℕ) : ℝ) ≤ ((m * s : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    linarith
  have hm1_sum : ∑ J ∈ U, ((S ∩ J).card : ℝ) = (n.choose s : ℝ) * μ := by
    have hrew : ∀ J : Finset (Fin n),
        ((S ∩ J).card : ℝ) = ∑ i ∈ S, if i ∈ J then (1 : ℝ) else 0 := by
      intro J
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.filter_mem_eq_inter]
    simp_rw [hrew]
    rw [Finset.sum_comm]
    have hinner : ∀ i ∈ S,
        ∑ J ∈ U, (if i ∈ J then (1 : ℝ) else 0) = (n.choose s : ℝ) * ((s : ℝ) / (n : ℝ)) := by
      intro i _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
          card_powersetCard_mem hs i]
      by_cases hs0 : s = 0
      · simp [hs0]
      · simp only [hs0, ite_false]
        have hnat : (n - 1).choose (s - 1) * n = n.choose s * s := by
          have h1 := Nat.add_one_mul_choose_eq (n - 1) (s - 1)
          rw [show n - 1 + 1 = n by omega, show s - 1 + 1 = s by omega] at h1
          linarith
        have hcast : ((n - 1).choose (s - 1) : ℝ) * (n : ℝ) = (n.choose s : ℝ) * (s : ℝ) := by
          exact_mod_cast hnat
        field_simp [ne_of_gt hn_pos]
        exact hcast
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    simp only [m, μ]; ring
  have hm2_sum : ∑ J ∈ U, ((S ∩ J).card : ℝ) * (((S ∩ J).card : ℝ) - 1) ≤
      (n.choose s : ℝ) * μ ^ 2 := by
    have hrew : ∀ J : Finset (Fin n),
        ((S ∩ J).card : ℝ) * (((S ∩ J).card : ℝ) - 1) =
          ∑ i ∈ S, ∑ j ∈ S.erase i, if i ∈ J ∧ j ∈ J then (1 : ℝ) else 0 := by
      intro J
      have hsub : ∀ i ∈ S,
          ∑ j ∈ S.erase i, (if i ∈ J ∧ j ∈ J then (1 : ℝ) else 0) =
            if i ∈ J then (((S ∩ J).card : ℝ) - 1) else 0 := by
        intro i hiS
        by_cases hiJ : i ∈ J
        · simp only [hiJ, true_and, ite_true]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have heq : (S.erase i).filter (fun j => j ∈ J) = (S ∩ J).erase i := by
            ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter]; tauto
          have hiSJ : i ∈ S ∩ J := Finset.mem_inter.mpr ⟨hiS, hiJ⟩
          rw [heq, Finset.card_erase_of_mem hiSJ, Nat.cast_sub (Finset.card_pos.mpr ⟨i, hiSJ⟩)]
          simp
        · simp [hiJ]
      rw [Finset.sum_congr rfl hsub, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have heq : S.filter (fun i => i ∈ J) = S ∩ J := by ext i; simp
      rw [heq]
    simp_rw [hrew]
    rw [Finset.sum_comm]
    have hswap :
        ∑ i ∈ S, ∑ J ∈ U, ∑ j ∈ S.erase i, (if i ∈ J ∧ j ∈ J then (1 : ℝ) else 0) =
          ∑ i ∈ S, ∑ j ∈ S.erase i,
            ((U.filter (fun J => i ∈ J ∧ j ∈ J)).card : ℝ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hswap]
    have hpair_le : ∀ i ∈ S, ∀ j ∈ S.erase i,
        ((U.filter (fun J => i ∈ J ∧ j ∈ J)).card : ℝ) ≤
          (n.choose s : ℝ) * ((s : ℝ) / (n : ℝ)) ^ 2 := by
      intro i _ j hj
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      rw [card_powersetCard_mem_two i j hij]
      by_cases hs2 : s < 2
      · simp only [hs2, ite_true, Nat.cast_zero]
        exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      · simp only [hs2, ite_false]
        have hn2 : 2 ≤ n := by omega
        have hnat : (n - 2).choose (s - 2) * (n * (n - 1)) = n.choose s * (s * (s - 1)) := by
          have h1 := Nat.add_one_mul_choose_eq (n - 2) (s - 2)
          rw [show n - 2 + 1 = n - 1 by omega, show s - 2 + 1 = s - 1 by omega] at h1
          have h2 := Nat.add_one_mul_choose_eq (n - 1) (s - 1)
          rw [show n - 1 + 1 = n by omega, show s - 1 + 1 = s by omega] at h2
          calc
            (n - 2).choose (s - 2) * (n * (n - 1))
                = n * ((n - 1) * (n - 2).choose (s - 2)) := by ring
            _ = n * ((n - 1).choose (s - 1) * (s - 1)) := by rw [← h1]
            _ = (n * (n - 1).choose (s - 1)) * (s - 1) := by ring
            _ = (n.choose s * s) * (s - 1) := by rw [h2]
            _ = n.choose s * (s * (s - 1)) := by ring
        have hcast : ((n - 2).choose (s - 2) : ℝ) * ((n : ℝ) * ((n : ℝ) - 1)) =
            (n.choose s : ℝ) * ((s : ℝ) * ((s : ℝ) - 1)) := by
          have h := congrArg (Nat.cast (R := ℝ)) hnat
          push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 1 ≤ s by omega)] at h
          exact h
        have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          linarith
        have hsn_le : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs
        have hcross : (s : ℝ) * ((s : ℝ) - 1) * (n : ℝ) ^ 2 ≤
            (s : ℝ) ^ 2 * ((n : ℝ) * ((n : ℝ) - 1)) := by
          have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
          have hdiff : (s : ℝ) ^ 2 * ((n : ℝ) * ((n : ℝ) - 1)) -
              (s : ℝ) * ((s : ℝ) - 1) * (n : ℝ) ^ 2 = (s : ℝ) * (n : ℝ) * ((n : ℝ) - (s : ℝ)) := by
            ring
          have hnn : 0 ≤ (s : ℝ) * (n : ℝ) * ((n : ℝ) - (s : ℝ)) :=
            mul_nonneg (mul_nonneg hs_nn (le_of_lt hn_pos)) (by linarith)
          linarith
        have hden1 : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := mul_pos hn_pos hnm1_pos
        have hden2 : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
        have heq_r : ((n - 2).choose (s - 2) : ℝ) =
            (n.choose s : ℝ) * (((s : ℝ) * ((s : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1))) := by
          field_simp [ne_of_gt hden1]
          linarith
        rw [heq_r, div_pow]
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hch_pos)
        rw [div_le_div_iff₀ hden1 hden2]
        exact hcross
    calc
      ∑ i ∈ S, ∑ j ∈ S.erase i, ((U.filter (fun J => i ∈ J ∧ j ∈ J)).card : ℝ)
          ≤ ∑ i ∈ S, ∑ _j ∈ S.erase i, (n.choose s : ℝ) * ((s : ℝ) / (n : ℝ)) ^ 2 :=
            Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hpair_le i hi j hj
      _ ≤ ∑ _i ∈ S, (m : ℝ) * ((n.choose s : ℝ) * ((s : ℝ) / (n : ℝ)) ^ 2) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast Finset.card_erase_le (s := S) (a := i)
      _ = (n.choose s : ℝ) * μ ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
            simp only [m, μ]; ring
  have hvar_le : ∑ J ∈ U, (((S ∩ J).card : ℝ) - μ) ^ 2 ≤ (n.choose s : ℝ) * μ := by
    have hrew : ∀ J : Finset (Fin n),
        (((S ∩ J).card : ℝ) - μ) ^ 2 =
          ((S ∩ J).card : ℝ) * (((S ∩ J).card : ℝ) - 1) +
          (1 - 2 * μ) * ((S ∩ J).card : ℝ) + μ ^ 2 := fun J => by ring
    simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    rw [hm1_sum, hU_card]
    linarith
  set B := U.filter (fun J => (S ∩ J).card < d)
  set G := U.filter (fun J => d ≤ (S ∩ J).card)
  have hcheb : (B.card : ℝ) * (μ ^ 2 / 4) ≤ (n.choose s : ℝ) * μ := by
    calc
      (B.card : ℝ) * (μ ^ 2 / 4)
          = ∑ _J ∈ B, μ ^ 2 / 4 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ J ∈ B, (((S ∩ J).card : ℝ) - μ) ^ 2 := by
            refine Finset.sum_le_sum fun J hJ => ?_
            have hlt : ((S ∩ J).card : ℝ) < (d : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hJ).2
            nlinarith
      _ ≤ ∑ J ∈ U, (((S ∩ J).card : ℝ) - μ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
      _ ≤ (n.choose s : ℝ) * μ := hvar_le
  have hB_le : 2 * (B.card : ℝ) ≤ (n.choose s : ℝ) := by
    have h1 : (B.card : ℝ) * (2 * μ) ≤ (B.card : ℝ) * (μ ^ 2 / 4) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
    nlinarith
  have htot : (G.card : ℝ) + (B.card : ℝ) = (n.choose s : ℝ) := by
    have hnat : G.card + B.card = U.card := by
      simpa only [G, B, not_le] using
        PCPTheorem.card_filter_add_card_filter_not U (fun J => d ≤ (S ∩ J).card)
    rw [hU_card] at hnat
    exact_mod_cast hnat
  rw [le_div_iff₀ hch_pos]
  linarith

/-- **Random-Restriction Fourier Tail Lower Bound**: if `8 * n ≤ k * s` and `2 * d * n ≤ k * s`
(with `s ≤ n`, `1 ≤ n`), then at least half of the degree-`≥ k` Fourier weight survives above
degree `d` under a uniform `s`-star restriction. -/
theorem random_restriction_fourier_tail_lower_bound {n s k d : ℕ} (hs : s ≤ n) (hn : 1 ≤ n)
    (h8 : 8 * n ≤ k * s) (hd : 2 * d * n ≤ k * s) (f : (Fin n → Bool) → ℝ) :
    (1 / 2 : ℝ) * fourierTailWeight k f ≤
      (∑ ρ ∈ restrictionsWithStars n s, fourierTailWeight d (restrictFn ρ f)) /
        ((restrictionsWithStars n s).card : ℝ) := by
  rw [random_restriction_fourier_weight hs d f, fourierTailWeight, Finset.mul_sum]
  calc
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => k ≤ S.card),
        (1 / 2 : ℝ) * (fourierCoeff f S) ^ 2
        ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => k ≤ S.card),
            (fourierCoeff f S) ^ 2 *
              ((((Finset.univ : Finset (Fin n)).powersetCard s).filter
                  (fun J => d ≤ (S ∩ J).card)).card : ℝ) / (n.choose s : ℝ) := by
            refine Finset.sum_le_sum fun S hS => ?_
            have hp := hypergeom_tail_half hs hn h8 hd (Finset.mem_filter.mp hS).2
            rw [mul_div_assoc, mul_comm ((fourierCoeff f S) ^ 2)]
            exact mul_le_mul_of_nonneg_right hp (sq_nonneg _)
    _ ≤ ∑ S : Finset (Fin n),
          (fourierCoeff f S) ^ 2 *
            ((((Finset.univ : Finset (Fin n)).powersetCard s).filter
                (fun J => d ≤ (S ∩ J).card)).card : ℝ) / (n.choose s : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg fun S => by positivity

/-- **LMN (1993) DNF Fourier Tail Bound (Parametric Form via `SwitchingLemma.switching_lemma_nat`)**:
for any clean `w`-DNF `F` on `n ≥ 1` variables and parameters `s ≤ n`, `k`, `d` with
`8 * n ≤ k * s` and `2 * d * n ≤ k * s`, the Fourier weight above degree `d` vanishes on good
restrictions and is bounded via Håstad's Switching Lemma. -/
theorem lmn_dnf_fourier_tail_of_switching {n w s k d : ℕ} {F : DNF n} (hF : F.IsWidth w)
    (hs : s ≤ n) (hn : 1 ≤ n) (h8 : 8 * n ≤ k * s) (hd : 2 * d * n ≤ k * s) :
    fourierTailWeight k (fun x => pmOne (F.eval x)) ≤
      2 * ((8 * w * s : ℝ) / ((n - s + 1 : ℕ) : ℝ)) ^ d := by
  set f : (Fin n → Bool) → ℝ := fun x => pmOne (F.eval x)
  have hlb := random_restriction_fourier_tail_lower_bound hs hn h8 hd f
  have hub :
      (∑ ρ ∈ restrictionsWithStars n s, fourierTailWeight d (restrictFn ρ f)) /
          ((restrictionsWithStars n s).card : ℝ) ≤
        ((badRestrictions F s d).card : ℝ) / ((restrictionsWithStars n s).card : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    calc
      ∑ ρ ∈ restrictionsWithStars n s, fourierTailWeight d (restrictFn ρ f)
          ≤ ∑ ρ ∈ restrictionsWithStars n s,
              if d ≤ (canonicalDT F ρ).depth then (1 : ℝ) else 0 := by
              refine Finset.sum_le_sum fun ρ _ => ?_
              by_cases hbad : d ≤ (canonicalDT F ρ).depth
              · simp only [hbad, ite_true]
                exact fourierTailWeight_le_one_of_pmOne d
                  ((isPmOneValued_pmOne_comp F.eval).comp ρ.extend)
              · simp only [hbad, ite_false]
                have hlt : (canonicalDT F ρ).depth < d := Nat.lt_of_not_ge hbad
                have heq : restrictFn ρ f = fun x => pmOne ((canonicalDT F ρ).eval x) := by
                  funext x
                  simp only [restrictFn, f, canonicalDT_correct]
                rw [heq, dt_fourierWeight_ge_depth_succ_eq_zero (canonicalDT F ρ) hlt]
      _ = ((badRestrictions F s d).card : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            rfl
  have hsw_nat := switching_lemma_nat hF hs d
  have hR_pos : (0 : ℝ) < ((restrictionsWithStars n s).card : ℝ) := by
    rw [card_restrictionsWithStars]
    exact_mod_cast Nat.mul_pos (Nat.choose_pos hs) (by positivity : 0 < 2 ^ (n - s))
  have hD_pos : (0 : ℝ) < ((n - s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (n - s)
  have hsw : ((badRestrictions F s d).card : ℝ) / ((restrictionsWithStars n s).card : ℝ) ≤
      ((8 * w * s : ℝ) / ((n - s + 1 : ℕ) : ℝ)) ^ d := by
    rw [div_pow, div_le_div_iff₀ hR_pos (pow_pos hD_pos d)]
    have hcast :
        (((badRestrictions F s d).card * (n - s + 1) ^ d : ℕ) : ℝ) ≤
          (((restrictionsWithStars n s).card * (8 * w * s) ^ d : ℕ) : ℝ) := by
      exact_mod_cast hsw_nat
    push_cast at hcast ⊢
    linarith
  linarith

/-- **LMN (1993) DNF Fourier Concentration Theorem** (Linial–Mansour–Nisan):
for every `n : ℕ`, `w ≥ 1`, `k : ℕ`, and clean `w`-DNF `F : DNF n`, the Fourier weight of
`pmOne ∘ F.eval` on subsets of size `≥ k` decays exponentially in `k / w`:
`∑_{|S| ≥ k} f̂(S)^2 ≤ 4 · 2 ^ (-k / (256 · w))`. -/
theorem lmn_dnf_fourier_tail {n w k : ℕ} (hw : 1 ≤ w) {F : DNF n} (hF : F.IsWidth w) :
    fourierTailWeight k (fun x => pmOne (F.eval x)) ≤
      4 * (2 : ℝ) ^ (-(k : ℝ) / (256 * (w : ℝ))) := by
  have htriv_of_lt : k < 512 * w →
      fourierTailWeight k (fun x => pmOne (F.eval x)) ≤
        4 * (2 : ℝ) ^ (-(k : ℝ) / (256 * (w : ℝ))) := by
    intro hlt
    have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
    have hexp : -(2 : ℝ) ≤ -(k : ℝ) / (256 * (w : ℝ)) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 256 * (w : ℝ))]
      have hcast : (k : ℝ) ≤ 512 * (w : ℝ) := by exact_mod_cast le_of_lt hlt
      linarith
    have hpow : (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (-(k : ℝ) / (256 * (w : ℝ))) := by
      calc
        (1 / 4 : ℝ) = (2 : ℝ) ^ (-(2 : ℝ)) := by norm_num
        _ ≤ (2 : ℝ) ^ (-(k : ℝ) / (256 * (w : ℝ))) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
    calc
      fourierTailWeight k (fun x => pmOne (F.eval x)) ≤ 1 :=
        fourierTailWeight_le_one_of_pmOne k (isPmOneValued_pmOne_comp F.eval)
      _ ≤ 4 * (2 : ℝ) ^ (-(k : ℝ) / (256 * (w : ℝ))) := by linarith
  by_cases hkn : n < k
  · have hzero : fourierTailWeight k (fun x => pmOne (F.eval x)) = 0 := by
      refine Finset.sum_eq_zero fun S hS => ?_
      have hcard : S.card ≤ n := by
        simpa using Finset.card_le_univ S
      have hkS : k ≤ S.card := (Finset.mem_filter.mp hS).2
      omega
    rw [hzero]
    positivity
  · by_cases hksmall : k < 512 * w
    · exact htriv_of_lt hksmall
    · push Not at hkn hksmall
      have hn64 : 64 * w ≤ n := by omega
      have hn1 : 1 ≤ n := by omega
      set s : ℕ := n / (32 * w)
      have hs1 : 1 ≤ s := by
        rw [show s = n / (32 * w) from rfl, Nat.le_div_iff_mul_le (by omega)]
        omega
      have h32ws : 32 * w * s ≤ n := Nat.mul_div_le n (32 * w)
      have h64ws : n ≤ 64 * w * s := by
        have h1 : n < 32 * w * (s + 1) := by
          have hdiv := Nat.div_add_mod n (32 * w)
          have hmod := Nat.mod_lt n (show 0 < 32 * w by omega)
          have hexp : 32 * w * (s + 1) = 32 * w * s + 32 * w := by ring
          dsimp only [s] at hexp ⊢
          omega
        nlinarith
      have hsn : s ≤ n := by nlinarith
      set d : ℕ := k / (128 * w)
      have h128wd : 128 * w * d ≤ k := Nat.mul_div_le k (128 * w)
      have hd4 : 4 ≤ d := by
        rw [show d = k / (128 * w) from rfl, Nat.le_div_iff_mul_le (by omega)]
        omega
      have h2dn : 2 * d * n ≤ k * s := by
        have h1 : 2 * d * n ≤ 2 * d * (64 * w * s) := Nat.mul_le_mul_left _ h64ws
        have h2 : 2 * d * (64 * w * s) = (128 * w * d) * s := by ring
        calc
          2 * d * n ≤ (128 * w * d) * s := h2 ▸ h1
          _ ≤ k * s := Nat.mul_le_mul_right s h128wd
      have h8n : 8 * n ≤ k * s := by
        have : 8 * n ≤ 2 * d * n := Nat.mul_le_mul_right n (by omega)
        omega
      have htail := lmn_dnf_fourier_tail_of_switching hF hsn hn1 h8n h2dn
      have hbase_le : (8 * w * s : ℝ) / ((n - s + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
        have hD_pos : (0 : ℝ) < ((n - s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (n - s)
        rw [div_le_div_iff₀ hD_pos (by norm_num : (0 : ℝ) < 2)]
        have hnat : 16 * w * s ≤ n - s + 1 := by
          have h16 : 16 * w * s + s ≤ n := by nlinarith
          omega
        have hcast : ((16 * w * s : ℕ) : ℝ) ≤ ((n - s + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hcast ⊢
        linarith
      have hpow_half : ((8 * w * s : ℝ) / ((n - s + 1 : ℕ) : ℝ)) ^ d ≤ (1 / 2 : ℝ) ^ d :=
        pow_le_pow_left₀ (by positivity) hbase_le d
      have hexp_le : (k : ℝ) / (256 * (w : ℝ)) ≤ (d : ℝ) + 1 := by
        have hlt : k < 128 * w * (d + 1) := by
          have hdiv := Nat.div_add_mod k (128 * w)
          have hmod := Nat.mod_lt k (show 0 < 128 * w by omega)
          have hexp : 128 * w * (d + 1) = 128 * w * d + 128 * w := by ring
          dsimp only [d] at hexp ⊢
          omega
        have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 256 * (w : ℝ))]
        have hcast : (k : ℝ) ≤ 128 * (w : ℝ) * ((d : ℝ) + 1) := by
          exact_mod_cast le_of_lt hlt
        nlinarith
      have hhalf_eq : (1 / 2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (-((d : ℝ) + 1)) := by
        rw [one_div_pow, one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
            show -((d : ℝ) + 1) = -(d : ℝ) + (-1 : ℝ) by ring,
            Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        norm_num
        ring
      have hpow_exp : (2 : ℝ) ^ (-((d : ℝ) + 1)) ≤ (2 : ℝ) ^ (-(k : ℝ) / (256 * (w : ℝ))) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
        rw [neg_div]
        linarith
      calc
        fourierTailWeight k (fun x => pmOne (F.eval x))
            ≤ 2 * (1 / 2 : ℝ) ^ d := le_trans htail (mul_le_mul_of_nonneg_left hpow_half (by norm_num))
        _ = 4 * (2 : ℝ) ^ (-((d : ℝ) + 1)) := by rw [hhalf_eq]; ring
        _ ≤ 4 * (2 : ℝ) ^ (-(k : ℝ) / (256 * (w : ℝ))) :=
              mul_le_mul_of_nonneg_left hpow_exp (by norm_num)

/-- **AC⁰ Restricted Fourier Concentration Bridge**: combining
`AC0ParityLowerBound.hastad_iterated_collapse`, `AC0ParityLowerBound.output_to_dnf_of_collapsedAt`,
and `lmn_dnf_fourier_tail`, every depth-`d` `AC0Circuit n` of size `< 2 ^ t` (`d ≥ 1`, `t ≥ 1`)
yields a restriction `ρ` leaving `m = iteratedStars n t (d - 1)` free variables on which the
restricted circuit function satisfies the exponential LMN Fourier tail bound with width `t`. -/
theorem ac0_restricted_dnf_fourier_tail {n d t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t)
    {C : AC0ParityLowerBound.AC0Circuit n} (hdepth : C.DepthAtMost d) (hsize : C.size < 2 ^ t) :
    ∃ (ρ : Restriction n) (e : Fin (AC0ParityLowerBound.iteratedStars n t (d - 1)) ≃ ρ.stars),
      ρ.starCount = AC0ParityLowerBound.iteratedStars n t (d - 1) ∧
      ∀ k : ℕ,
        fourierTailWeight k
          (fun y => pmOne (C.eval (AC0ParityLowerBound.liftAssign ρ e y))) ≤
          4 * (2 : ℝ) ^ (-(k : ℝ) / (256 * (t : ℝ))) := by
  classical
  rcases AC0ParityLowerBound.hastad_iterated_collapse ht hsize (d - 1) with ⟨ρ, hstar, hcol⟩
  set m := AC0ParityLowerBound.iteratedStars n t (d - 1)
  have hcard : Fintype.card ρ.stars = m := by
    rw [Fintype.card_coe]; exact hstar
  let e : Fin m ≃ ρ.stars := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨ρ, e, hstar, fun k => ?_⟩
  rcases AC0ParityLowerBound.output_to_dnf_of_collapsedAt e hd ht hdepth hcol with
    ⟨flip, F, hFw, hFe⟩
  have htail := lmn_dnf_fourier_tail ht hFw (k := k)
  have hEq : fourierTailWeight k (fun y => pmOne (F.eval y)) =
      fourierTailWeight k (fun y => pmOne (C.eval (AC0ParityLowerBound.liftAssign ρ e y))) := by
    cases flip
    · have hfun : (fun y => pmOne (F.eval y)) =
          fun y => pmOne (C.eval (AC0ParityLowerBound.liftAssign ρ e y)) :=
        funext fun y => by simp [hFe y]
      rw [hfun]
    · have hfun : (fun y => pmOne (F.eval y)) =
          fun y => -pmOne (C.eval (AC0ParityLowerBound.liftAssign ρ e y)) :=
        funext fun y => by rw [hFe y]; simp [pmOne_not]
      rw [hfun, fourierTailWeight_neg]
  rwa [← hEq]

/-! ## Section 6: Concrete Non-Vacuity & Tightness Witnesses -/

/-- The `i`-th dictator function `x ↦ pmOne (x i)`. -/
def dictator {n : ℕ} (i : Fin n) (x : Fin n → Bool) : ℝ :=
  pmOne (x i)

/-- The `n`-bit parity function encoded in `{-1, +1}`. -/
def parityPm (n : ℕ) (x : Fin n → Bool) : ℝ :=
  pmOne (parity n x)

/-- The 3-bit majority function encoded in `{-1, +1}`. -/
def maj3 (x : Fin 3 → Bool) : ℝ :=
  if 2 ≤ (Finset.univ.filter (fun i : Fin 3 => x i = true)).card then -1 else 1

/-- **Dictator Witness**: exact Fourier spectrum, influences, variance (Poincaré equality), and
zero Condorcet cycles. -/
theorem dictator_witness {n : ℕ} (i : Fin n) :
    (∀ S : Finset (Fin n), fourierCoeff (dictator i) S = if S = {i} then 1 else 0) ∧
    (∀ j : Fin n, influence j (dictator i) = if j = i then 1 else 0) ∧
    totalInfluence (dictator i) = 1 ∧
    variance (dictator i) = 1 ∧
    condorcetRationalProb (dictator i) = 1 := by
  have hdict : dictator i = chi {i} := funext fun x => by simp [dictator]
  have hf : ∀ S : Finset (Fin n), fourierCoeff (dictator i) S = if S = {i} then 1 else 0 := by
    intro S
    rw [hdict, fourierCoeff_chi]
    by_cases h : S = {i} <;> simp [h, eq_comm]
  have hinf : ∀ j : Fin n, influence j (dictator i) = if j = i then 1 else 0 := by
    intro j
    rw [influence_eq_fourier]
    simp_rw [hf]
    by_cases h : j = i
    · subst h
      simp only [ite_true]
      rw [Finset.sum_eq_single ({j} : Finset (Fin n))]
      · simp
      · intro S _ hne; simp [hne]
      · intro hnot; exfalso; apply hnot; simp
    · simp only [h, ite_false]
      refine Finset.sum_eq_zero fun S hS => ?_
      have hjS : j ∈ S := (Finset.mem_filter.mp hS).2
      have hne : S ≠ {i} := by intro heq; subst heq; exact h (Finset.mem_singleton.mp hjS)
      simp [hne]
  have htot : totalInfluence (dictator i) = 1 := by
    simp [totalInfluence, hinf]
  have hvar : variance (dictator i) = 1 := by
    rw [variance_eq_sum_nonempty]
    simp_rw [hf]
    rw [Finset.sum_eq_single ({i} : Finset (Fin n))]
    · simp
    · intro S _ hne; simp [hne]
    · intro hnot; exfalso; apply hnot; simp
  have hkal : condorcetRationalProb (dictator i) = 1 := by
    rw [kalai_nae_identity]
    simp_rw [hf]
    rw [Finset.sum_eq_single ({i} : Finset (Fin n))]
    · norm_num
    · intro S _ hne; simp [hne]
    · intro hnot; exfalso; exact hnot (Finset.mem_univ _)
  exact ⟨hf, hinf, htot, hvar, hkal⟩

private lemma parityPm_eq_chi_univ (n : ℕ) (x : Fin n → Bool) :
    parityPm n x = chi Finset.univ x := by
  simp only [parityPm, parity, chi]
  have hprod : ∏ i : Fin n, pmOne (x i) =
      (-1 : ℝ) ^ (Finset.univ.filter (fun i : Fin n => x i = true)).card := by
    have hrew : ∀ i : Fin n, pmOne (x i) = if x i = true then (-1 : ℝ) else 1 := by
      intro i; cases x i <;> simp [pmOne]
    simp_rw [hrew]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rw [hprod]
  set c := (Finset.univ.filter (fun i : Fin n => x i = true)).card
  have hmod := Nat.mod_two_eq_zero_or_one c
  rcases hmod with h0 | h1
  · have hev : Even c := Nat.even_iff.mpr h0
    simp [h0, pmOne, hev.neg_one_pow]
  · have hodd : Odd c := Nat.odd_iff.mpr h1
    simp [h1, pmOne, hodd.neg_one_pow]

/-- **Parity Witness**: `parityPm n` equals `chi Finset.univ`, has full-degree spectrum,
every coordinate influence `1`, total influence `n`, and variance `0` (if `n = 0`) or `1`. -/
theorem parity_witness (n : ℕ) :
    (∀ S : Finset (Fin n), fourierCoeff (parityPm n) S = if S = Finset.univ then 1 else 0) ∧
    (∀ i : Fin n, influence i (parityPm n) = 1) ∧
    totalInfluence (parityPm n) = n ∧
    variance (parityPm n) = if n = 0 then 0 else 1 := by
  have hp : parityPm n = chi Finset.univ := funext (parityPm_eq_chi_univ n)
  have hf : ∀ S : Finset (Fin n),
      fourierCoeff (parityPm n) S = if S = Finset.univ then 1 else 0 := by
    intro S
    rw [hp, fourierCoeff_chi]
    by_cases h : S = Finset.univ <;> simp [h, eq_comm]
  have hinf : ∀ i : Fin n, influence i (parityPm n) = 1 := by
    intro i
    rw [influence_eq_fourier]
    simp_rw [hf]
    rw [Finset.sum_eq_single (Finset.univ : Finset (Fin n))]
    · simp
    · intro S _ hne; simp [hne]
    · intro hnot; exfalso; exact hnot (by simp)
  have htot : totalInfluence (parityPm n) = n := by
    simp [totalInfluence, hinf]
  have hvar : variance (parityPm n) = if n = 0 then 0 else 1 := by
    rw [variance_eq_sum_nonempty]
    simp_rw [hf]
    by_cases hn : n = 0
    · subst hn
      simp only [ite_true]
      refine Finset.sum_eq_zero fun S hS => ?_
      rcases (Finset.mem_filter.mp hS).2 with ⟨i, _⟩
      exact Fin.elim0 i
    · simp only [hn, ite_false]
      have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
      rw [Finset.sum_eq_single (Finset.univ : Finset (Fin n))]
      · simp
      · intro S _ hne; simp [hne]
      · intro hnot; exfalso; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_univ⟩)
  exact ⟨hf, hinf, htot, hvar⟩

/-- **Majority-3 Witness**: exact Fourier expansion of `maj3`, all influences `1 / 2`,
total influence `3 / 2`, variance `1`, and exact rational outcome probability `17 / 18`
(Condorcet paradox probability `1 / 18`). -/
theorem maj3_fourier_witness :
    (∀ S : Finset (Fin 3),
      fourierCoeff maj3 S =
        if S.card = 1 then (1 / 2 : ℝ) else if S.card = 3 then (-1 / 2 : ℝ) else 0) ∧
    (∀ i : Fin 3, influence i maj3 = 1 / 2) ∧
    totalInfluence maj3 = 3 / 2 ∧
    variance maj3 = 1 ∧
    condorcetRationalProb maj3 = 17 / 18 := by
  have hmaj_exp : ∀ x : Fin 3 → Bool,
      maj3 x = ∑ S : Finset (Fin 3),
        (if S.card = 1 then (1 / 2 : ℝ) else if S.card = 3 then (-1 / 2 : ℝ) else 0) * chi S x := by
    intro x
    have hsum :
        ∑ S : Finset (Fin 3),
          (if S.card = 1 then (1 / 2 : ℝ) else if S.card = 3 then (-1 / 2 : ℝ) else 0) * chi S x =
          (1 / 2 : ℝ) * (pmOne (x 0) + pmOne (x 1) + pmOne (x 2)) -
          (1 / 2 : ℝ) * (pmOne (x 0) * pmOne (x 1) * pmOne (x 2)) := by
      have hsub :
          ∑ S : Finset (Fin 3),
            (if S.card = 1 then (1 / 2 : ℝ) else if S.card = 3 then (-1 / 2 : ℝ) else 0) * chi S x =
          (1 / 2 : ℝ) * ∑ S ∈ ({({0} : Finset (Fin 3)), {1}, {2}} : Finset (Finset (Fin 3))),
              chi S x +
          (-1 / 2 : ℝ) * chi Finset.univ x := by
        have h1 : ∀ S : Finset (Fin 3),
            (if S.card = 1 then (1 / 2 : ℝ) else if S.card = 3 then (-1 / 2 : ℝ) else 0) * chi S x =
            (if S ∈ ({({0} : Finset (Fin 3)), {1}, {2}} : Finset (Finset (Fin 3)))
              then (1 / 2 : ℝ) * chi S x else 0) +
            (if S = Finset.univ then (-1 / 2 : ℝ) * chi S x else 0) := by
          intro S
          have hc1 : S.card = 1 ↔ S ∈ ({({0} : Finset (Fin 3)), {1}, {2}} : Finset (Finset (Fin 3))) := by
            constructor
            · intro hc
              rcases Finset.card_eq_one.mp hc with ⟨i, rfl⟩
              fin_cases i <;> simp
            · intro hm
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl | rfl <;> decide
          have hc3 : S.card = 3 ↔ S = Finset.univ := by
            constructor
            · intro hc
              exact Finset.eq_univ_of_card S (by simpa using hc)
            · rintro rfl; decide
          by_cases h1' : S.card = 1
          · have h3' : S.card ≠ 3 := by omega
            simp [h1', hc1.mp h1', mt hc3.mpr h3']
          · by_cases h3' : S.card = 3
            · have hnot1 : S ∉ ({({0} : Finset (Fin 3)), {1}, {2}} : Finset (Finset (Fin 3))) :=
                mt hc1.mpr h1'
              rw [if_neg h1', if_pos h3', if_neg hnot1, if_pos (hc3.mp h3')]
              ring
            · have hnot1 : S ∉ ({({0} : Finset (Fin 3)), {1}, {2}} : Finset (Finset (Fin 3))) :=
                mt hc1.mpr h1'
              have hnotu : S ≠ Finset.univ := mt hc3.mpr h3'
              rw [if_neg h1', if_neg h3', if_neg hnot1, if_neg hnotu]
              ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_filter]
        have hf1 : Finset.univ.filter
            (fun S : Finset (Fin 3) => S ∈ ({({0} : Finset (Fin 3)), {1}, {2}} : Finset (Finset (Fin 3)))) =
            {({0} : Finset (Fin 3)), {1}, {2}} := by ext S; simp
        have hfu : Finset.univ.filter (fun S : Finset (Fin 3) => S = Finset.univ) =
            {Finset.univ} := by ext S; simp
        rw [hf1, hfu, ← Finset.mul_sum, Finset.sum_singleton]
      rw [hsub]
      have h01 : ({0} : Finset (Fin 3)) ≠ {1} := by decide
      have h02 : ({0} : Finset (Fin 3)) ≠ {2} := by decide
      have h12 : ({1} : Finset (Fin 3)) ≠ {2} := by decide
      rw [Finset.sum_insert (by simp [h01, h02]),
          Finset.sum_insert (by simp [h12]),
          Finset.sum_singleton]
      have huniv : chi (Finset.univ : Finset (Fin 3)) x =
          pmOne (x 0) * pmOne (x 1) * pmOne (x 2) := by
        simp [chi, Fin.prod_univ_three]
      simp only [chi_singleton, huniv]
      ring
    rw [hsum]
    have hcard : (Finset.univ.filter (fun i : Fin 3 => x i = true)).card =
        (if x 0 then 1 else 0) + (if x 1 then 1 else 0) + (if x 2 then 1 else 0) := by
      rw [Finset.card_filter, Fin.sum_univ_three]
    simp only [maj3, hcard]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> norm_num [pmOne]
  have hf : ∀ S : Finset (Fin 3),
      fourierCoeff maj3 S =
        if S.card = 1 then (1 / 2 : ℝ) else if S.card = 3 then (-1 / 2 : ℝ) else 0 :=
    fun S => (fourierCoeff_unique hmaj_exp S).symm
  have hinf : ∀ i : Fin 3, influence i maj3 = 1 / 2 := by
    intro i
    rw [influence_eq_fourier]
    simp_rw [hf]
    have hsub : Finset.univ.filter (fun S : Finset (Fin 3) => i ∈ S) =
        {({i} : Finset (Fin 3)), Finset.univ} ∪
        ((Finset.univ.filter (fun S : Finset (Fin 3) => i ∈ S)).filter (fun S => S.card = 2)) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hi
        have hle : S.card ≤ 3 := by simpa using Finset.card_le_univ S
        have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨i, hi⟩
        by_cases h1 : S.card = 1
        · rcases Finset.card_eq_one.mp h1 with ⟨j, rfl⟩
          have : i = j := Finset.mem_singleton.mp hi
          subst this; left; left; rfl
        · by_cases h3 : S.card = 3
          · left; right; exact Finset.eq_univ_of_card S (by simpa using h3)
          · right; exact ⟨hi, by omega⟩
      · rintro ((rfl | rfl) | ⟨hi, _⟩)
        · exact Finset.mem_singleton_self i
        · exact Finset.mem_univ i
        · exact hi
    have hdisj : Disjoint ({({i} : Finset (Fin 3)), Finset.univ} : Finset (Finset (Fin 3)))
        ((Finset.univ.filter (fun S : Finset (Fin 3) => i ∈ S)).filter (fun S => S.card = 2)) := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      have hc2 : S.card = 2 := (Finset.mem_filter.mp h2).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl
      · simp at hc2
      · simp at hc2
    rw [hsub, Finset.sum_union hdisj]
    have hpair_ne : ({i} : Finset (Fin 3)) ≠ Finset.univ := by
      intro h; have := congrArg Finset.card h; simp at this
    rw [Finset.sum_pair hpair_ne]
    have hmid0 : ∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin 3) => i ∈ S)).filter
        (fun S => S.card = 2),
        (if S.card = 1 then (1 / 2 : ℝ) else if S.card = 3 then (-1 / 2 : ℝ) else 0) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun S hS => ?_
      have hc2 : S.card = 2 := (Finset.mem_filter.mp hS).2
      simp [hc2]
    rw [hmid0]; simp; norm_num
  have htot : totalInfluence maj3 = 3 / 2 := by
    simp [totalInfluence, hinf]; norm_num
  have hmaj_pm : IsPmOneValued maj3 := fun x => by
    simp only [maj3]; split_ifs <;> simp
  have hvar : variance maj3 = 1 := by
    rw [variance_eq_expect_sq_sub_sq, expectedPow2_eq_one_of_pmOne hmaj_pm,
        ← fourierCoeff_empty, hf]
    norm_num
  have hkal : condorcetRationalProb maj3 = 17 / 18 := by
    rw [kalai_nae_identity]
    simp_rw [hf]
    have hrew : ∀ S : Finset (Fin 3),
        (-1 / 3 : ℝ) ^ S.card *
          (if S.card = 1 then (1 / 2 : ℝ) else if S.card = 3 then (-1 / 2 : ℝ) else 0) ^ 2 =
        (if S.card = 1 then (-1 / 12 : ℝ) else 0) +
        (if S.card = 3 then (-1 / 108 : ℝ) else 0) := by
      intro S
      by_cases h1 : S.card = 1
      · simp [h1]; norm_num
      · by_cases h3 : S.card = 3
        · simp [h3]; norm_num
        · simp [h1, h3]
    simp_rw [hrew, Finset.sum_add_distrib, ← Finset.sum_filter]
    have hc1 : (Finset.univ.filter (fun S : Finset (Fin 3) => S.card = 1)).card = 3 := by decide
    have hc3 : (Finset.univ.filter (fun S : Finset (Fin 3) => S.card = 3)).card = 1 := by decide
    simp only [Finset.sum_const, nsmul_eq_mul, hc1, hc3]
    norm_num
  exact ⟨hf, hinf, htot, hvar, hkal⟩

/-- **Hypercontractivity Equality & Threshold Sharpness Witness**:
(1) At `ρ = 1 / √3`, `(2,4)`-hypercontractivity holds with equality for the constant function
`f ≡ 1` (which attains equality for every `ρ`).
(2) Sharpness of the threshold `ρ ^ 2 = 1 / 3`: for every `ρ : ℝ` with `1 / 3 < ρ ^ 2`, there
exists `f : (Fin 1 → Bool) → ℝ` strictly violating `(2,4)`-hypercontractivity
(`(E[f^2])^2 < E[(T_ρ f)^4]`). -/
theorem hypercontractivity_tight_witness :
    expectedPow4 (noiseOp (1 / Real.sqrt 3) (fun _ : Fin 1 → Bool => (1 : ℝ))) =
      (expectedPow2 (fun _ : Fin 1 → Bool => (1 : ℝ))) ^ 2 ∧
    ∀ ρ : ℝ, 1 / 3 < ρ ^ 2 →
      ∃ f : (Fin 1 → Bool) → ℝ, (expectedPow2 f) ^ 2 < expectedPow4 (noiseOp ρ f) := by
  constructor
  · have hnoise : noiseOp (1 / Real.sqrt 3) (fun _ : Fin 1 → Bool => (1 : ℝ)) =
        fun _ => (1 : ℝ) := by
      funext x
      simp only [noiseOp, fourierCoeff_const]
      rw [Finset.sum_eq_single (∅ : Finset (Fin 1))]
      · simp
      · intro S _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hnoise]
    simp [expectedPow4, expectedPow2, expect_const]
  · intro ρ hρ
    set δ : ℝ := 6 * ρ ^ 2 - 2
    have hδ_pos : 0 < δ := by linarith
    set ε : ℝ := Real.sqrt (δ / (2 * (1 + ρ ^ 4)))
    have hε_sq : ε ^ 2 = δ / (2 * (1 + ρ ^ 4)) :=
      Real.sq_sqrt (by positivity)
    have hε_sq_pos : 0 < ε ^ 2 := by rw [hε_sq]; positivity
    let f : (Fin 1 → Bool) → ℝ := fun x => 1 + ε * pmOne (x 0)
    refine ⟨f, ?_⟩
    have hf_exp : ∀ x : Fin 1 → Bool,
        f x = (1 : ℝ) * chi ∅ x + ε * chi {0} x := by
      intro x; simp [f]
    have hc_empty : fourierCoeff f ∅ = 1 := by
      rw [fourierCoeff_congr hf_exp, fourierCoeff_add, fourierCoeff_const_mul,
          fourierCoeff_const_mul, fourierCoeff_chi, fourierCoeff_chi]
      simp
    have hc_zero : fourierCoeff f {0} = ε := by
      rw [fourierCoeff_congr hf_exp, fourierCoeff_add, fourierCoeff_const_mul,
          fourierCoeff_const_mul, fourierCoeff_chi, fourierCoeff_chi]
      simp [show (∅ : Finset (Fin 1)) ≠ {0} by decide]
    have hnoise : ∀ x : Fin 1 → Bool, noiseOp ρ f x = 1 + ρ * ε * pmOne (x 0) := by
      intro x
      simp only [noiseOp]
      have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
      rw [huniv, Finset.sum_pair (by decide : (∅ : Finset (Fin 1)) ≠ {0}),
          hc_empty, hc_zero]
      simp
    have he2 : expectedPow2 f = 1 + ε ^ 2 := by
      rw [parseval f]
      have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
      rw [huniv, Finset.sum_pair (by decide : (∅ : Finset (Fin 1)) ≠ {0}),
          hc_empty, hc_zero]
      ring
    have he4 : expectedPow4 (noiseOp ρ f) = 1 + 6 * ρ ^ 2 * ε ^ 2 + ρ ^ 4 * ε ^ 4 := by
      simp only [expectedPow4]
      rw [expect_succ]
      have hrew : (fun y : Fin 0 → Bool =>
            (noiseOp ρ f (Fin.cons false y) ^ 4 + noiseOp ρ f (Fin.cons true y) ^ 4) / 2) =
          fun _ => 1 + 6 * ρ ^ 2 * ε ^ 2 + ρ ^ 4 * ε ^ 4 := by
        funext y
        rw [hnoise (Fin.cons false y), hnoise (Fin.cons true y)]
        simp [pmOne]
        ring
      rw [hrew, expect_const]
    rw [he2, he4]
    have hdiff :
        (1 + 6 * ρ ^ 2 * ε ^ 2 + ρ ^ 4 * ε ^ 4) - (1 + ε ^ 2) ^ 2 =
          ε ^ 2 * (δ - (1 - ρ ^ 4) * ε ^ 2) := by
      simp only [δ]; ring
    have hgap : (1 - ρ ^ 4) * ε ^ 2 < δ := by
      have h1 : (1 - ρ ^ 4) * ε ^ 2 ≤ (1 + ρ ^ 4) * ε ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (ρ ^ 2)]) (le_of_lt hε_sq_pos)
      have h2 : (1 + ρ ^ 4) * ε ^ 2 = δ / 2 := by
        rw [hε_sq]
        have hpos : (1 + ρ ^ 4 : ℝ) ≠ 0 := by positivity
        field_simp [hpos]
      linarith
    have hpos_diff : 0 < ε ^ 2 * (δ - (1 - ρ ^ 4) * ε ^ 2) :=
      mul_pos hε_sq_pos (by linarith)
    linarith

end ComplexityTheory.BooleanFourierAnalysis
