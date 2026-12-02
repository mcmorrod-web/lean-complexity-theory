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

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Pillars of the PCP Theorem

This module provides a complete, assumption-free formalization of the three core mathematical
pillars underlying the PCP Theorem (`NP = PCP[O(log n), O(1)]`):

1. **Walsh–Hadamard Fourier Analysis & BLR Linearity Testing (Blum–Luby–Rubinfeld 1993)**:
   - Over `I → ZMod 2` for any finite index type `I`, we define the Walsh–Hadamard characters
     `whChar`, integer sums `whSum`, and rational Fourier coefficients `whCoeff`, and prove
     character orthogonality, Fourier inversion, and Parseval's identity
     (`∑ α, (whCoeff f α)^2 = 1`).
   - `blr_acceptance_identity`: Exact Fourier identity for the BLR linearity test,
     `blrAcceptProb f = (1 + ∑ α, (whCoeff f α)^3) / 2`.
   - `blr_soundness` & `blr_soundness_card`: If `blrAcceptProb f ≥ 1 - δ`, then there exists
     a linear function `linearFunc α` with `hammingDist f α ≤ δ` (and exact counting form
     `agreeCard f α ≥ (1 - δ) * 2^|I|`).
   - `self_correct_soundness`: If `hammingDist f α ≤ δ`, then for every input `x`,
     `Pr_r[f (x + r) + f r = linearFunc α x] ≥ 1 - 2 * δ`.

2. **Hadamard PCP (`NP ⊆ PCP[poly(n), O(1)]` via Quadratic Equations over `𝔽₂`)**:
   - `QuadEqSystem n`: Systems of quadratic equations `∑_{i,j} A_{ij} x_i x_j = b` over `ZMod 2`,
     together with explicit Boolean gate (`NOT`, `AND`, `OR`) and `3-SAT` clause encodings.
   - `HadamardProof n` and constant-query non-adaptive PCP verifiers (combining BLR tests on
     `f` and `g`, Freivalds' bilinear tensor consistency test `g(u ⊗ v + R) + g(R) = f(u) f(v)`,
     and the random linear combination constraint test `g(∑ r_k A_k + R) + g(R) = ∑ r_k b_k`).
   - `hadamard_pcp_completeness`: Perfect completeness (`1`) for every satisfiable system.
   - `hadamard_pcp_soundness`: Constant soundness (`hadamardAcceptProb sys π ≤ 57 / 64 ≤ 15 / 16`,
     rejection probability `≥ 7 / 64 > 1 / 16`) for every unsatisfiable system and every
     purported proof `π` (plus `hadamard_mixture_pcp_soundness` for the 4-query mixture verifier
     with rejection probability `≥ 1 / 32`).

3. **2-CSP Graphs, Expander Mixing Lemma, Dinur's Gap Amplification, and Gap-2CSP ↔ PCP**:
   - `ConstraintGraph V Σ`, `unsat`, `optUnsat`, and rotation-map `d`-regular graphs
     `RegularGraph V d` with spectral expansion predicate `HasSpectralExpansion`.
   - `expander_mixing_lemma`: Exact spectral Expander Mixing Lemma
     `|e(S, T) - (d / |V|) * |S| * |T|| ≤ λ * √(|S| * |T|)`.
   - `dinurPower`: Dinur's `t`-step powered constraint graph `G^t` over local-view alphabet
     `LocalView d (2 * t) Σ`.
   - `dinur_power_completeness`: `optUnsat G = 0 → optUnsat (G^t) = 0`.
   - `dinur_gap_amplification_step`: Quantitative gap amplification via plurality decoding and
     expander random-walk second-moment hitting,
     `optUnsat (G^t) ≥ c * min (t * optUnsat G) 1` where
     `c = 1 / (4 * |Σ|^4 * (4 + 6 / (1 - λ / d))) > 0`.
   - `pcp_iff_gap_csp`: Equivalence between polynomial-size 2-query PCP verifiers with
     completeness `1` and soundness `1 - ε` and polynomial-size reductions to `Gap-2CSP(1, 1 - ε)`.
-/

@[expose] public section

namespace ComplexityTheory.PCPTheorem

/-- Partition of a finset by a decidable predicate and its negation. -/
lemma card_filter_add_card_filter_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  classical
  have hdisj : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
  have hunion : s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-! ## Part 1: Walsh–Hadamard Transform & BLR Linearity Test -/

section ZMod2Helpers

/-- Sign embedding of `ZMod 2` into `ℤ`: `0 ↦ 1`, `1 ↦ -1`. -/
def zmod2Sign (z : ZMod 2) : ℤ :=
  if z = 0 then 1 else -1

lemma zmod2Sign_zero : zmod2Sign 0 = 1 := rfl

lemma zmod2Sign_one : zmod2Sign 1 = -1 := by decide

lemma zmod2Sign_add (a b : ZMod 2) :
    zmod2Sign (a + b) = zmod2Sign a * zmod2Sign b := by
  fin_cases a <;> fin_cases b <;> decide

lemma zmod2Sign_sq (a : ZMod 2) : zmod2Sign a ^ 2 = 1 := by
  fin_cases a <;> decide

lemma zmod2Sign_mul_self (a : ZMod 2) : zmod2Sign a * zmod2Sign a = 1 := by
  fin_cases a <;> decide

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

lemma zmod2_neg_eq (a : ZMod 2) : -a = a := by
  fin_cases a <;> rfl

lemma zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  revert a b; decide

lemma zmod2_mul_self (a : ZMod 2) : a * a = a := by
  fin_cases a <;> rfl

lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

end ZMod2Helpers

section BasicDot

variable {I : Type*}

lemma vec_add_self (x : I → ZMod 2) : x + x = 0 := by
  ext i
  exact zmod2_add_self (x i)

lemma vec_add_eq_zero_iff (x y : I → ZMod 2) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    ext i
    have hi : x i + y i = 0 := congrFun h i
    exact (zmod2_add_eq_zero_iff (x i) (y i)).mp hi
  · rintro rfl
    exact vec_add_self x

/-- Standard basis vector `e_i : I → ZMod 2`. -/
def stdBasis [DecidableEq I] (i : I) : I → ZMod 2 :=
  fun j => if j = i then 1 else 0

/-- Standard inner product over `𝔽₂`: `⟨α, x⟩ = ∑ i, α i * x i`. -/
def dot [Fintype I] (α x : I → ZMod 2) : ZMod 2 :=
  ∑ i : I, α i * x i

lemma dot_comm [Fintype I] (α x : I → ZMod 2) : dot α x = dot x α := by
  unfold dot
  congr 1
  ext i
  exact mul_comm (α i) (x i)

lemma dot_zero_left [Fintype I] (x : I → ZMod 2) : dot (0 : I → ZMod 2) x = 0 := by
  simp [dot]

lemma dot_zero_right [Fintype I] (α : I → ZMod 2) : dot α (0 : I → ZMod 2) = 0 := by
  simp [dot]

lemma dot_add_right [Fintype I] (α x y : I → ZMod 2) : dot α (x + y) = dot α x + dot α y := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma dot_add_left [Fintype I] (α β x : I → ZMod 2) : dot (α + β) x = dot α x + dot β x := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma dot_stdBasis [Fintype I] [DecidableEq I] (α : I → ZMod 2) (i : I) :
    dot α (stdBasis i) = α i := by
  unfold dot stdBasis
  simp

/-- Linear function `x ↦ ⟨α, x⟩` over `I → ZMod 2`. -/
def linearFunc [Fintype I] (α : I → ZMod 2) (x : I → ZMod 2) : ZMod 2 :=
  dot α x

lemma linearFunc_add [Fintype I] (α x y : I → ZMod 2) :
    linearFunc α (x + y) = linearFunc α x + linearFunc α y :=
  dot_add_right α x y

/-- Walsh–Hadamard character `χ_α(x) = (-1)^{⟨α, x⟩} ∈ {-1, 1}`. -/
def whChar [Fintype I] (α x : I → ZMod 2) : ℤ :=
  zmod2Sign (dot α x)

lemma whChar_comm [Fintype I] (α x : I → ZMod 2) : whChar α x = whChar x α := by
  simp [whChar, dot_comm]

lemma whChar_zero_left [Fintype I] (x : I → ZMod 2) : whChar (0 : I → ZMod 2) x = 1 := by
  simp [whChar, dot_zero_left, zmod2Sign_zero]

lemma whChar_add_right [Fintype I] (α x y : I → ZMod 2) :
    whChar α (x + y) = whChar α x * whChar α y := by
  simp [whChar, dot_add_right, zmod2Sign_add]

lemma whChar_add_left [Fintype I] (α β x : I → ZMod 2) :
    whChar (α + β) x = whChar α x * whChar β x := by
  simp [whChar, dot_add_left, zmod2Sign_add]

lemma whChar_mul_self [Fintype I] (α x : I → ZMod 2) : whChar α x * whChar α x = 1 :=
  zmod2Sign_mul_self (dot α x)

lemma two_pow_card_pos_rat [Fintype I] : (0 : ℚ) < (2 ^ Fintype.card I : ℚ) := by
  positivity

lemma two_pow_card_ne_zero_rat [Fintype I] : (2 ^ Fintype.card I : ℚ) ≠ 0 :=
  ne_of_gt two_pow_card_pos_rat

end BasicDot

section WalshHadamardBLR

variable {I : Type*} [Fintype I] [DecidableEq I]

lemma card_vec_zmod2 : Fintype.card (I → ZMod 2) = 2 ^ Fintype.card I := by
  simp [Fintype.card_pi, ZMod.card]

/-- Character sum orthogonality: `∑ x, χ_α(x) = 2^|I|` if `α = 0`, else `0`. -/
theorem sum_whChar (α : I → ZMod 2) :
    ∑ x : I → ZMod 2, whChar α x = if α = 0 then (2 ^ Fintype.card I : ℤ) else 0 := by
  by_cases hα : α = 0
  · subst hα
    simp [whChar_zero_left]
  · simp only [hα, ite_false]
    have hex : ∃ i : I, α i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hα (funext hall)
    rcases hex with ⟨i, hi⟩
    have hi1 : α i = 1 := by
      rcases zmod2_eq_zero_or_one (α i) with h0 | h1
      · exact absurd h0 hi
      · exact h1
    let e : (I → ZMod 2) ≃ (I → ZMod 2) :=
      { toFun := fun x => x + stdBasis i
        invFun := fun x => x + stdBasis i
        left_inv := fun x => by dsimp only; rw [add_assoc, vec_add_self, add_zero]
        right_inv := fun x => by dsimp only; rw [add_assoc, vec_add_self, add_zero] }
    have hshift :
        ∑ x : I → ZMod 2, whChar α x = ∑ x : I → ZMod 2, whChar α (x + stdBasis i) :=
      (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
    have hneg :
        ∑ x : I → ZMod 2, whChar α (x + stdBasis i) = - ∑ x : I → ZMod 2, whChar α x := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [whChar_add_right]
      have hchi : whChar α (stdBasis i) = -1 := by
        simp [whChar, dot_stdBasis, hi1, zmod2Sign_one]
      rw [hchi]
      ring
    linarith

/-- Pairwise orthogonality of Walsh–Hadamard characters. -/
theorem sum_whChar_mul (α β : I → ZMod 2) :
    ∑ x : I → ZMod 2, whChar α x * whChar β x =
      if α = β then (2 ^ Fintype.card I : ℤ) else 0 := by
  have h :
      ∑ x : I → ZMod 2, whChar α x * whChar β x = ∑ x : I → ZMod 2, whChar (α + β) x :=
    Finset.sum_congr rfl (fun x _ => (whChar_add_left α β x).symm)
  rw [h, sum_whChar]
  simp only [vec_add_eq_zero_iff]

/-- Exact balancedness of every nonzero linear functional over `𝔽₂`:
half of all inputs evaluate to `1` and half evaluate to `0`. -/
theorem nonzero_dot_card (α : I → ZMod 2) (hα : α ≠ 0) :
    2 * (Finset.univ.filter (fun x : I → ZMod 2 => dot α x ≠ 0)).card = 2 ^ Fintype.card I := by
  have hsum : ∑ x : I → ZMod 2, whChar α x = 0 := by
    rw [sum_whChar]
    simp [hα]
  have hsplit :
      ∑ x : I → ZMod 2, whChar α x =
        ((Finset.univ.filter (fun x : I → ZMod 2 => dot α x = 0)).card : ℤ) -
        ((Finset.univ.filter (fun x : I → ZMod 2 => dot α x ≠ 0)).card : ℤ) := by
    have hrew : ∀ x : I → ZMod 2,
        whChar α x = (if dot α x = 0 then (1 : ℤ) else 0) -
                     (if dot α x ≠ 0 then (1 : ℤ) else 0) := by
      intro x
      unfold whChar zmod2Sign
      by_cases hx : dot α x = 0 <;> simp [hx]
    simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_boole]
  have htot :
      (Finset.univ.filter (fun x : I → ZMod 2 => dot α x = 0)).card +
      (Finset.univ.filter (fun x : I → ZMod 2 => dot α x ≠ 0)).card =
      2 ^ Fintype.card I := by
    rw [← card_vec_zmod2]
    simpa using card_filter_add_card_filter_not (Finset.univ : Finset (I → ZMod 2))
      (fun x => dot α x = 0)
  omega

/-- Unnormalized integer Walsh–Hadamard coefficient `∑ x, (-1)^{f(x)} χ_α(x)`. -/
def whSum (f : (I → ZMod 2) → ZMod 2) (α : I → ZMod 2) : ℤ :=
  ∑ x : I → ZMod 2, zmod2Sign (f x) * whChar α x

/-- Normalized rational Walsh–Hadamard coefficient `f̂(α) = (1 / 2^|I|) ∑ x, (-1)^{f(x)} χ_α(x)`. -/
def whCoeff (f : (I → ZMod 2) → ZMod 2) (α : I → ZMod 2) : ℚ :=
  (whSum f α : ℚ) / (2 ^ Fintype.card I : ℚ)

/-- Integer Fourier inversion formula: `∑ α, whSum f α * χ_α(x) = 2^|I| * (-1)^{f(x)}`. -/
theorem fourier_inversion_int (f : (I → ZMod 2) → ZMod 2) (x : I → ZMod 2) :
    ∑ α : I → ZMod 2, whSum f α * whChar α x =
      (2 ^ Fintype.card I : ℤ) * zmod2Sign (f x) := by
  unfold whSum
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ y : I → ZMod 2,
      ∑ α : I → ZMod 2, zmod2Sign (f y) * whChar α y * whChar α x =
        zmod2Sign (f y) * (if y = x then (2 ^ Fintype.card I : ℤ) else 0) := by
    intro y
    have hmul :
        ∑ α : I → ZMod 2, zmod2Sign (f y) * whChar α y * whChar α x =
          zmod2Sign (f y) * ∑ α : I → ZMod 2, whChar y α * whChar x α := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun α _ => ?_)
      rw [whChar_comm α y, whChar_comm α x]
      ring
    rw [hmul, sum_whChar_mul]
  simp_rw [hinner]
  simp [mul_comm]

/-- Rational Fourier inversion formula: `∑ α, whCoeff f α * χ_α(x) = (-1)^{f(x)}`. -/
theorem fourier_inversion (f : (I → ZMod 2) → ZMod 2) (x : I → ZMod 2) :
    ∑ α : I → ZMod 2, whCoeff f α * (whChar α x : ℚ) = (zmod2Sign (f x) : ℚ) := by
  have hne : (2 ^ Fintype.card I : ℚ) ≠ 0 := two_pow_card_ne_zero_rat
  have hcast :
      (∑ α : I → ZMod 2, (whSum f α : ℚ) * (whChar α x : ℚ)) =
        (2 ^ Fintype.card I : ℚ) * (zmod2Sign (f x) : ℚ) := by
    exact_mod_cast fourier_inversion_int f x
  calc
    ∑ α : I → ZMod 2, whCoeff f α * (whChar α x : ℚ)
        = (∑ α : I → ZMod 2, (whSum f α : ℚ) * (whChar α x : ℚ)) / (2 ^ Fintype.card I : ℚ) := by
          unfold whCoeff
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl (fun α _ => ?_)
          ring
    _ = ((2 ^ Fintype.card I : ℚ) * (zmod2Sign (f x) : ℚ)) / (2 ^ Fintype.card I : ℚ) := by
          rw [hcast]
    _ = (zmod2Sign (f x) : ℚ) := mul_div_cancel_left₀ _ hne

/-- Exact integer Parseval identity: `∑ α, (whSum f α)^2 = (2^|I|)^2`. -/
theorem parseval_whSum (f : (I → ZMod 2) → ZMod 2) :
    ∑ α : I → ZMod 2, (whSum f α) ^ 2 = ((2 ^ Fintype.card I : ℤ)) ^ 2 := by
  have hsq : ∀ α : I → ZMod 2,
      (whSum f α) ^ 2 =
        ∑ x : I → ZMod 2, zmod2Sign (f x) * (whSum f α * whChar α x) := by
    intro α
    have hmul : (whSum f α) ^ 2 =
        (∑ x : I → ZMod 2, zmod2Sign (f x) * whChar α x) * whSum f α := by
      rw [sq]
      rfl
    rw [hmul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => by ring)
  simp_rw [hsq]
  rw [Finset.sum_comm]
  have hinner : ∀ x : I → ZMod 2,
      ∑ α : I → ZMod 2, zmod2Sign (f x) * (whSum f α * whChar α x) =
        (2 ^ Fintype.card I : ℤ) := by
    intro x
    rw [← Finset.mul_sum, fourier_inversion_int]
    have : zmod2Sign (f x) * ((2 ^ Fintype.card I : ℤ) * zmod2Sign (f x)) =
        (2 ^ Fintype.card I : ℤ) * (zmod2Sign (f x) * zmod2Sign (f x)) := by ring
    rw [this, zmod2Sign_mul_self, mul_one]
  simp_rw [hinner]
  simp [sq]

/-- Parseval's identity in `ℚ`: `∑ α, (whCoeff f α)^2 = 1`. -/
theorem parseval_whCoeff (f : (I → ZMod 2) → ZMod 2) :
    ∑ α : I → ZMod 2, (whCoeff f α) ^ 2 = 1 := by
  have hne : ((2 ^ Fintype.card I : ℚ) ^ 2) ≠ 0 := by positivity
  have hcast :
      (∑ α : I → ZMod 2, (whSum f α : ℚ) ^ 2) = (2 ^ Fintype.card I : ℚ) ^ 2 := by
    exact_mod_cast parseval_whSum f
  calc
    ∑ α : I → ZMod 2, (whCoeff f α) ^ 2
        = (∑ α : I → ZMod 2, (whSum f α : ℚ) ^ 2) / ((2 ^ Fintype.card I : ℚ) ^ 2) := by
          unfold whCoeff
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl (fun α _ => ?_)
          rw [div_pow]
    _ = ((2 ^ Fintype.card I : ℚ) ^ 2) / ((2 ^ Fintype.card I : ℚ) ^ 2) := by rw [hcast]
    _ = 1 := div_self hne

/-- Number of inputs `x` where `f x = ⟨α, x⟩`. -/
def agreeCard (f : (I → ZMod 2) → ZMod 2) (α : I → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun x : I → ZMod 2 => f x = linearFunc α x)).card

/-- Number of inputs `x` where `f x ≠ ⟨α, x⟩`. -/
def disagreeCard (f : (I → ZMod 2) → ZMod 2) (α : I → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun x : I → ZMod 2 => f x ≠ linearFunc α x)).card

/-- Agreement fraction `Pr_x[f x = ⟨α, x⟩]`. -/
def agreeProb (f : (I → ZMod 2) → ZMod 2) (α : I → ZMod 2) : ℚ :=
  (agreeCard f α : ℚ) / (2 ^ Fintype.card I : ℚ)

/-- Relative Hamming distance `dist(f, χ_α) = Pr_x[f x ≠ ⟨α, x⟩]`. -/
def hammingDist (f : (I → ZMod 2) → ZMod 2) (α : I → ZMod 2) : ℚ :=
  (disagreeCard f α : ℚ) / (2 ^ Fintype.card I : ℚ)

lemma agreeCard_add_disagreeCard (f : (I → ZMod 2) → ZMod 2) (α : I → ZMod 2) :
    agreeCard f α + disagreeCard f α = 2 ^ Fintype.card I := by
  unfold agreeCard disagreeCard
  rw [← card_vec_zmod2]
  simpa using card_filter_add_card_filter_not (Finset.univ : Finset (I → ZMod 2))
    (fun x => f x = linearFunc α x)

lemma agreeProb_add_hammingDist (f : (I → ZMod 2) → ZMod 2) (α : I → ZMod 2) :
    agreeProb f α + hammingDist f α = 1 := by
  unfold agreeProb hammingDist
  rw [← add_div]
  have hcast : (agreeCard f α : ℚ) + (disagreeCard f α : ℚ) = (2 ^ Fintype.card I : ℚ) := by
    exact_mod_cast agreeCard_add_disagreeCard f α
  rw [hcast, div_self two_pow_card_ne_zero_rat]

lemma hammingDist_nonneg (f : (I → ZMod 2) → ZMod 2) (α : I → ZMod 2) :
    0 ≤ hammingDist f α := by
  unfold hammingDist
  positivity

lemma whSum_eq_two_agreeCard_sub (f : (I → ZMod 2) → ZMod 2) (α : I → ZMod 2) :
    whSum f α = 2 * (agreeCard f α : ℤ) - (2 ^ Fintype.card I : ℤ) := by
  unfold whSum
  have hrew : ∀ x : I → ZMod 2,
      zmod2Sign (f x) * whChar α x =
        (if f x = linearFunc α x then (1 : ℤ) else 0) -
        (if f x ≠ linearFunc α x then (1 : ℤ) else 0) := by
    intro x
    unfold whChar linearFunc
    rw [← zmod2Sign_add]
    unfold zmod2Sign
    have hiff := zmod2_add_eq_zero_iff (f x) (dot α x)
    by_cases h : f x = dot α x
    · simp [h, zmod2_add_self]
    · have h0 : f x + dot α x ≠ 0 := fun hz => h (hiff.mp hz)
      simp [h, h0]
  simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_boole]
  change (agreeCard f α : ℤ) - (disagreeCard f α : ℤ) =
    2 * (agreeCard f α : ℤ) - (2 ^ Fintype.card I : ℤ)
  have htot : (agreeCard f α : ℤ) + (disagreeCard f α : ℤ) = (2 ^ Fintype.card I : ℤ) := by
    exact_mod_cast agreeCard_add_disagreeCard f α
  linarith

lemma whCoeff_eq_two_agreeProb_sub_one (f : (I → ZMod 2) → ZMod 2) (α : I → ZMod 2) :
    whCoeff f α = 2 * agreeProb f α - 1 := by
  unfold whCoeff agreeProb
  have hcast : (whSum f α : ℚ) = 2 * (agreeCard f α : ℚ) - (2 ^ Fintype.card I : ℚ) := by
    exact_mod_cast whSum_eq_two_agreeCard_sub f α
  rw [hcast, sub_div, mul_div_assoc, div_self two_pow_card_ne_zero_rat]

lemma whCoeff_eq_one_sub_two_hammingDist (f : (I → ZMod 2) → ZMod 2) (α : I → ZMod 2) :
    whCoeff f α = 1 - 2 * hammingDist f α := by
  rw [whCoeff_eq_two_agreeProb_sub_one]
  linarith [agreeProb_add_hammingDist f α]

/-- Number of pairs `(x, y)` passing the BLR linearity test `f(x + y) = f(x) + f(y)`. -/
def blrAcceptCard (f : (I → ZMod 2) → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun p : (I → ZMod 2) × (I → ZMod 2) =>
    f (p.1 + p.2) = f p.1 + f p.2)).card

/-- BLR linearity test acceptance probability `Pr_{x, y}[f(x + y) = f(x) + f(y)]`. -/
def blrAcceptProb (f : (I → ZMod 2) → ZMod 2) : ℚ :=
  (blrAcceptCard f : ℚ) / ((2 ^ Fintype.card I : ℚ) ^ 2)

lemma blrAcceptProb_nonneg (f : (I → ZMod 2) → ZMod 2) : 0 ≤ blrAcceptProb f := by
  unfold blrAcceptProb
  positivity

lemma blrAcceptProb_le_one (f : (I → ZMod 2) → ZMod 2) : blrAcceptProb f ≤ 1 := by
  unfold blrAcceptProb blrAcceptCard
  have hle :
      (Finset.univ.filter (fun p : (I → ZMod 2) × (I → ZMod 2) =>
        f (p.1 + p.2) = f p.1 + f p.2)).card ≤
      (2 ^ Fintype.card I) ^ 2 := by
    calc
      (Finset.univ.filter _).card ≤ (Finset.univ : Finset ((I → ZMod 2) × (I → ZMod 2))).card :=
        Finset.card_filter_le _ _
      _ = (2 ^ Fintype.card I) ^ 2 := by
        simp [sq]
  have hcast : ((Finset.univ.filter (fun p : (I → ZMod 2) × (I → ZMod 2) =>
      f (p.1 + p.2) = f p.1 + f p.2)).card : ℚ) ≤ (2 ^ Fintype.card I : ℚ) ^ 2 := by
    exact_mod_cast hle
  exact (div_le_one (by positivity)).mpr hcast

lemma blrAcceptProb_linearFunc (α : I → ZMod 2) : blrAcceptProb (linearFunc α) = 1 := by
  unfold blrAcceptProb blrAcceptCard
  have hfilt :
      Finset.univ.filter (fun p : (I → ZMod 2) × (I → ZMod 2) =>
        linearFunc α (p.1 + p.2) = linearFunc α p.1 + linearFunc α p.2) = Finset.univ := by
    ext p
    simp [linearFunc_add]
  rw [hfilt]
  have hcard : ((Finset.univ : Finset ((I → ZMod 2) × (I → ZMod 2))).card : ℚ) =
      (2 ^ Fintype.card I : ℚ) ^ 2 := by
    have : (Finset.univ : Finset ((I → ZMod 2) × (I → ZMod 2))).card =
        (2 ^ Fintype.card I) ^ 2 := by
      simp [sq]
    exact_mod_cast this
  rw [hcard, div_self (by positivity)]

/-- Cubic Fourier identity in `ℤ`:
`2^|I| * ∑ x, ∑ y, (-1)^{f(x) + f(y) + f(x + y)} = ∑ α, (whSum f α)^3`. -/
theorem sum_triple_sign_eq_sum_whSum_cube (f : (I → ZMod 2) → ZMod 2) :
    (2 ^ Fintype.card I : ℤ) *
      ∑ x : I → ZMod 2, ∑ y : I → ZMod 2,
        zmod2Sign (f x) * zmod2Sign (f y) * zmod2Sign (f (x + y)) =
    ∑ α : I → ZMod 2, (whSum f α) ^ 3 := by
  have hstep1 :
      (2 ^ Fintype.card I : ℤ) *
        ∑ x : I → ZMod 2, ∑ y : I → ZMod 2,
          zmod2Sign (f x) * zmod2Sign (f y) * zmod2Sign (f (x + y)) =
      ∑ x : I → ZMod 2, ∑ y : I → ZMod 2,
        ∑ α : I → ZMod 2,
          whSum f α * (zmod2Sign (f x) * whChar α x) * (zmod2Sign (f y) * whChar α y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    have hinv := fourier_inversion_int f (x + y)
    calc
      (2 ^ Fintype.card I : ℤ) * (zmod2Sign (f x) * zmod2Sign (f y) * zmod2Sign (f (x + y)))
          = zmod2Sign (f x) * zmod2Sign (f y) *
              ((2 ^ Fintype.card I : ℤ) * zmod2Sign (f (x + y))) := by ring
      _ = zmod2Sign (f x) * zmod2Sign (f y) *
            ∑ α : I → ZMod 2, whSum f α * whChar α (x + y) := by rw [← hinv]
      _ = ∑ α : I → ZMod 2,
            whSum f α * (zmod2Sign (f x) * whChar α x) * (zmod2Sign (f y) * whChar α y) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun α _ => ?_)
          rw [whChar_add_right]
          ring
  rw [hstep1]
  have hswap1 :
      (∑ x : I → ZMod 2, ∑ y : I → ZMod 2, ∑ α : I → ZMod 2,
        whSum f α * (zmod2Sign (f x) * whChar α x) * (zmod2Sign (f y) * whChar α y)) =
      (∑ x : I → ZMod 2, ∑ α : I → ZMod 2, ∑ y : I → ZMod 2,
        whSum f α * (zmod2Sign (f x) * whChar α x) * (zmod2Sign (f y) * whChar α y)) :=
    Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  have hswap2 :
      (∑ x : I → ZMod 2, ∑ α : I → ZMod 2, ∑ y : I → ZMod 2,
        whSum f α * (zmod2Sign (f x) * whChar α x) * (zmod2Sign (f y) * whChar α y)) =
      (∑ α : I → ZMod 2, ∑ x : I → ZMod 2, ∑ y : I → ZMod 2,
        whSum f α * (zmod2Sign (f x) * whChar α x) * (zmod2Sign (f y) * whChar α y)) :=
    Finset.sum_comm
  rw [hswap1, hswap2]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  have hinner : ∀ x : I → ZMod 2,
      ∑ y : I → ZMod 2,
        whSum f α * (zmod2Sign (f x) * whChar α x) * (zmod2Sign (f y) * whChar α y) =
      whSum f α * (zmod2Sign (f x) * whChar α x) * whSum f α := by
    intro x
    rw [← Finset.mul_sum]
    rfl
  simp_rw [hinner]
  have houter :
      ∑ x : I → ZMod 2, whSum f α * (zmod2Sign (f x) * whChar α x) * whSum f α =
        (whSum f α * whSum f α) * whSum f α := by
    calc
      ∑ x : I → ZMod 2, whSum f α * (zmod2Sign (f x) * whChar α x) * whSum f α
          = ∑ x : I → ZMod 2, (whSum f α * whSum f α) * (zmod2Sign (f x) * whChar α x) := by
            refine Finset.sum_congr rfl (fun x _ => by ring)
      _ = (whSum f α * whSum f α) * ∑ x : I → ZMod 2, zmod2Sign (f x) * whChar α x := by
            rw [← Finset.mul_sum]
      _ = (whSum f α * whSum f α) * whSum f α := rfl
  rw [houter]
  ring

/-- **Exact BLR Acceptance Identity** (Blum–Luby–Rubinfeld 1993):
`Pr_{x, y}[f(x + y) = f(x) + f(y)] = (1 + ∑ α, (whCoeff f α)^3) / 2`. -/
theorem blr_acceptance_identity (f : (I → ZMod 2) → ZMod 2) :
    blrAcceptProb f = (1 + ∑ α : I → ZMod 2, (whCoeff f α) ^ 3) / 2 := by
  have hpair :
      2 * (blrAcceptCard f : ℤ) - ((2 ^ Fintype.card I : ℤ)) ^ 2 =
        ∑ x : I → ZMod 2, ∑ y : I → ZMod 2,
          zmod2Sign (f x) * zmod2Sign (f y) * zmod2Sign (f (x + y)) := by
    have hprod :
        ∑ x : I → ZMod 2, ∑ y : I → ZMod 2,
          zmod2Sign (f x) * zmod2Sign (f y) * zmod2Sign (f (x + y)) =
        ∑ p : (I → ZMod 2) × (I → ZMod 2),
          ((if f (p.1 + p.2) = f p.1 + f p.2 then (1 : ℤ) else 0) -
           (if f (p.1 + p.2) ≠ f p.1 + f p.2 then (1 : ℤ) else 0)) := by
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [← zmod2Sign_add, ← zmod2Sign_add]
      unfold zmod2Sign
      have hiff : f p.1 + f p.2 + f (p.1 + p.2) = 0 ↔ f (p.1 + p.2) = f p.1 + f p.2 := by
        rw [zmod2_add_eq_zero_iff, eq_comm]
      by_cases h : f (p.1 + p.2) = f p.1 + f p.2
      · simp [h, zmod2_add_self]
      · have h0 : f p.1 + f p.2 + f (p.1 + p.2) ≠ 0 := fun hz => h (hiff.mp hz)
        simp [h, h0]
    rw [hprod, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
    have htot :
        (Finset.univ.filter (fun p : (I → ZMod 2) × (I → ZMod 2) =>
          f (p.1 + p.2) = f p.1 + f p.2)).card +
        (Finset.univ.filter (fun p : (I → ZMod 2) × (I → ZMod 2) =>
          f (p.1 + p.2) ≠ f p.1 + f p.2)).card =
        (2 ^ Fintype.card I) ^ 2 := by
      have h1 := card_filter_add_card_filter_not
        (Finset.univ : Finset ((I → ZMod 2) × (I → ZMod 2)))
        (fun p => f (p.1 + p.2) = f p.1 + f p.2)
      have h2 : (Finset.univ : Finset ((I → ZMod 2) × (I → ZMod 2))).card =
          (2 ^ Fintype.card I) ^ 2 := by
        simp [sq]
      simpa [h2] using h1
    have htotZ :
        ((Finset.univ.filter (fun p : (I → ZMod 2) × (I → ZMod 2) =>
          f (p.1 + p.2) = f p.1 + f p.2)).card : ℤ) +
        ((Finset.univ.filter (fun p : (I → ZMod 2) × (I → ZMod 2) =>
          f (p.1 + p.2) ≠ f p.1 + f p.2)).card : ℤ) =
        ((2 ^ Fintype.card I : ℤ)) ^ 2 := by
      exact_mod_cast htot
    unfold blrAcceptCard
    linarith
  have hint :
      (2 ^ Fintype.card I : ℤ) * (2 * (blrAcceptCard f : ℤ) - ((2 ^ Fintype.card I : ℤ)) ^ 2) =
        ∑ α : I → ZMod 2, (whSum f α) ^ 3 := by
    rw [hpair, sum_triple_sign_eq_sum_whSum_cube]
  have hrat :
      (2 ^ Fintype.card I : ℚ) * (2 * (blrAcceptCard f : ℚ) - (2 ^ Fintype.card I : ℚ) ^ 2) =
        ∑ α : I → ZMod 2, (whSum f α : ℚ) ^ 3 := by
    exact_mod_cast hint
  have hsum_cube :
      ∑ α : I → ZMod 2, (whCoeff f α) ^ 3 =
        (∑ α : I → ZMod 2, (whSum f α : ℚ) ^ 3) / (2 ^ Fintype.card I : ℚ) ^ 3 := by
    unfold whCoeff
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun α _ => ?_)
    rw [div_pow]
  rw [hsum_cube, ← hrat]
  unfold blrAcceptProb
  have hne : (2 ^ Fintype.card I : ℚ) ≠ 0 := two_pow_card_ne_zero_rat
  field_simp [hne]
  ring

/-- **Exact BLR Linearity Soundness Theorem** (Blum–Luby–Rubinfeld 1993):
If `f` passes the BLR linearity test with probability `≥ 1 - δ`, then there exists a linear
function `linearFunc α` at relative Hamming distance at most `δ` from `f`. -/
theorem blr_soundness (f : (I → ZMod 2) → ZMod 2) (δ : ℚ)
    (h : 1 - δ ≤ blrAcceptProb f) :
    ∃ α : I → ZMod 2, hammingDist f α ≤ δ := by
  have hne : (Finset.univ : Finset (I → ZMod 2)).Nonempty := Finset.univ_nonempty
  obtain ⟨α, _, hmax⟩ := Finset.exists_max_image Finset.univ (whCoeff f) hne
  refine ⟨α, ?_⟩
  have hcube :
      ∑ β : I → ZMod 2, (whCoeff f β) ^ 3 ≤ whCoeff f α := by
    calc
      ∑ β : I → ZMod 2, (whCoeff f β) ^ 3
          = ∑ β : I → ZMod 2, whCoeff f β * (whCoeff f β) ^ 2 := by
            refine Finset.sum_congr rfl (fun β _ => by ring)
      _ ≤ ∑ β : I → ZMod 2, whCoeff f α * (whCoeff f β) ^ 2 := by
            refine Finset.sum_le_sum (fun β _ => ?_)
            exact mul_le_mul_of_nonneg_right (hmax β (Finset.mem_univ β)) (sq_nonneg _)
      _ = whCoeff f α * ∑ β : I → ZMod 2, (whCoeff f β) ^ 2 := by
            rw [← Finset.mul_sum]
      _ = whCoeff f α := by rw [parseval_whCoeff, mul_one]
  rw [blr_acceptance_identity] at h
  rw [whCoeff_eq_one_sub_two_hammingDist] at hcube
  linarith

/-- Exact counting form of BLR soundness: if `blrAcceptProb f ≥ 1 - δ`, then there exists `α`
whose linear function agrees with `f` on at least `(1 - δ) * 2^|I|` inputs. -/
theorem blr_soundness_card (f : (I → ZMod 2) → ZMod 2) (δ : ℚ)
    (h : 1 - δ ≤ blrAcceptProb f) :
    ∃ α : I → ZMod 2, (1 - δ) * (2 ^ Fintype.card I : ℚ) ≤ (agreeCard f α : ℚ) := by
  obtain ⟨α, hα⟩ := blr_soundness f δ h
  refine ⟨α, ?_⟩
  have hpos : (0 : ℚ) < (2 ^ Fintype.card I : ℚ) := two_pow_card_pos_rat
  have hprob : 1 - δ ≤ agreeProb f α := by
    linarith [agreeProb_add_hammingDist f α]
  unfold agreeProb at hprob
  exact (le_div_iff₀ hpos).mp hprob

/-- Number of random masks `r` for which self-correction `f(x + r) + f(r)` recovers `⟨α, x⟩`. -/
def selfCorrectCard (f : (I → ZMod 2) → ZMod 2) (α x : I → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun r : I → ZMod 2 => f (x + r) + f r = linearFunc α x)).card

/-- Self-correction success probability `Pr_r[f(x + r) + f(r) = ⟨α, x⟩]`. -/
def selfCorrectProb (f : (I → ZMod 2) → ZMod 2) (α x : I → ZMod 2) : ℚ :=
  (selfCorrectCard f α x : ℚ) / (2 ^ Fintype.card I : ℚ)

/-- **BLR Self-Correction Soundness**:
If `dist(f, linearFunc α) ≤ δ`, then for every input `x`,
`Pr_r[f(x + r) + f(r) = ⟨α, x⟩] ≥ 1 - 2 * δ`. -/
theorem self_correct_soundness (f : (I → ZMod 2) → ZMod 2) (α x : I → ZMod 2) (δ : ℚ)
    (hdist : hammingDist f α ≤ δ) :
    1 - 2 * δ ≤ selfCorrectProb f α x := by
  let S_fail := Finset.univ.filter (fun r : I → ZMod 2 => f (x + r) + f r ≠ linearFunc α x)
  let S_1 := Finset.univ.filter (fun r : I → ZMod 2 => f (x + r) ≠ linearFunc α (x + r))
  let S_2 := Finset.univ.filter (fun r : I → ZMod 2 => f r ≠ linearFunc α r)
  have hsub : S_fail ⊆ S_1 ∪ S_2 := by
    intro r hr
    simp only [S_fail, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    simp only [S_1, S_2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨h1, h2⟩
    apply hr
    rw [h1, h2, linearFunc_add, add_assoc, zmod2_add_self, add_zero]
  have hcard1 : S_1.card = disagreeCard f α := by
    unfold disagreeCard
    refine Finset.card_bij (fun r _ => x + r) ?_ ?_ ?_
    · intro r hr
      simp only [S_1, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact hr
    · intro r1 _ r2 _ heq
      have h' : x + (x + r1) = x + (x + r2) := congrArg (x + ·) heq
      simpa [← add_assoc, vec_add_self] using h'
    · intro y hy
      refine ⟨x + y, ?_, ?_⟩
      · simp only [S_1, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        have hxxy : x + (x + y) = y := by rw [← add_assoc, vec_add_self, zero_add]
        rw [hxxy]
        exact hy
      · rw [← add_assoc, vec_add_self, zero_add]
  have hcard2 : S_2.card = disagreeCard f α := rfl
  have hfail_le : S_fail.card ≤ 2 * disagreeCard f α := by
    calc
      S_fail.card ≤ (S_1 ∪ S_2).card := Finset.card_le_card hsub
      _ ≤ S_1.card + S_2.card := Finset.card_union_le S_1 S_2
      _ = 2 * disagreeCard f α := by rw [hcard1, hcard2]; omega
  have htot : selfCorrectCard f α x + S_fail.card = 2 ^ Fintype.card I := by
    unfold selfCorrectCard
    rw [← card_vec_zmod2]
    simpa [S_fail] using card_filter_add_card_filter_not (Finset.univ : Finset (I → ZMod 2))
      (fun r => f (x + r) + f r = linearFunc α x)
  have hfail_rat : (S_fail.card : ℚ) ≤ 2 * (disagreeCard f α : ℚ) := by
    exact_mod_cast hfail_le
  have htot_rat : (selfCorrectCard f α x : ℚ) + (S_fail.card : ℚ) = (2 ^ Fintype.card I : ℚ) := by
    exact_mod_cast htot
  have hpos : (0 : ℚ) < (2 ^ Fintype.card I : ℚ) := two_pow_card_pos_rat
  have hself : 1 - 2 * hammingDist f α ≤ selfCorrectProb f α x := by
    unfold selfCorrectProb hammingDist
    rw [le_div_iff₀ hpos]
    have hdiv : (1 - 2 * ((disagreeCard f α : ℚ) / (2 ^ Fintype.card I : ℚ))) *
        (2 ^ Fintype.card I : ℚ) =
        (2 ^ Fintype.card I : ℚ) - 2 * (disagreeCard f α : ℚ) := by
      have hne := two_pow_card_ne_zero_rat (I := I)
      field_simp [hne]
    rw [hdiv]
    linarith
  linarith

/-- Counting bound for self-correction failures: at most `2 * disagreeCard f α` masks fail. -/
lemma selfCorrect_fail_card_le (f : (I → ZMod 2) → ZMod 2) (α x : I → ZMod 2) :
    (Finset.univ.filter (fun r : I → ZMod 2 => f (x + r) + f r ≠ linearFunc α x)).card ≤
      2 * disagreeCard f α := by
  let S_fail := Finset.univ.filter (fun r : I → ZMod 2 => f (x + r) + f r ≠ linearFunc α x)
  let S_1 := Finset.univ.filter (fun r : I → ZMod 2 => f (x + r) ≠ linearFunc α (x + r))
  let S_2 := Finset.univ.filter (fun r : I → ZMod 2 => f r ≠ linearFunc α r)
  have hsub : S_fail ⊆ S_1 ∪ S_2 := by
    intro r hr
    simp only [S_fail, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    simp only [S_1, S_2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨h1, h2⟩
    apply hr
    rw [h1, h2, linearFunc_add, add_assoc, zmod2_add_self, add_zero]
  have hcard1 : S_1.card = disagreeCard f α := by
    unfold disagreeCard
    refine Finset.card_bij (fun r _ => x + r) ?_ ?_ ?_
    · intro r hr
      simp only [S_1, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact hr
    · intro r1 _ r2 _ heq
      have h' : x + (x + r1) = x + (x + r2) := congrArg (x + ·) heq
      simpa [← add_assoc, vec_add_self] using h'
    · intro y hy
      refine ⟨x + y, ?_, ?_⟩
      · simp only [S_1, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        have hxxy : x + (x + y) = y := by rw [← add_assoc, vec_add_self, zero_add]
        rw [hxxy]
        exact hy
      · rw [← add_assoc, vec_add_self, zero_add]
  have hcard2 : S_2.card = disagreeCard f α := rfl
  calc
    S_fail.card ≤ (S_1 ∪ S_2).card := Finset.card_le_card hsub
    _ ≤ S_1.card + S_2.card := Finset.card_union_le S_1 S_2
    _ = 2 * disagreeCard f α := by rw [hcard1, hcard2]; omega

end WalshHadamardBLR

/-! ## Part 2: Hadamard PCP (`NP ⊆ PCP[poly(n), O(1)]` via Quadratic Equations over `𝔽₂`) -/

section HadamardPCP

/-- Outer product `u ⊗ v : Fin n × Fin n → ZMod 2` defined by `(u ⊗ v)(i, j) = u i * v j`. -/
def outerProd {n : ℕ} (u v : Fin n → ZMod 2) : Fin n × Fin n → ZMod 2 :=
  fun p => u p.1 * v p.2

/-- Key bilinear identity: `⟨x ⊗ x, u ⊗ v⟩ = ⟨x, u⟩ * ⟨x, v⟩`. -/
lemma dot_outerProd_self {n : ℕ} (x u v : Fin n → ZMod 2) :
    dot (outerProd x x) (outerProd u v) = dot x u * dot x v := by
  unfold dot outerProd
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => by ring)

/-- Matrix-vector action `(D v)_i = ∑ j, D (i, j) * v j` over `𝔽₂`. -/
def matVec {n : ℕ} (D : Fin n × Fin n → ZMod 2) (v : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  fun i => ∑ j : Fin n, D (i, j) * v j

lemma dot_outerProd_eq_dot_matVec {n : ℕ} (D : Fin n × Fin n → ZMod 2)
    (u v : Fin n → ZMod 2) :
    dot D (outerProd u v) = dot u (matVec D v) := by
  unfold dot outerProd matVec
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => by ring)

/-- **Freivalds Bilinear Test**: For any nonzero matrix `D : Fin n × Fin n → ZMod 2`,
at least `1/4` of all pairs `(u, v) ∈ 𝔽₂ⁿ × 𝔽₂ⁿ` satisfy `uᵀ D v ≠ 0`. -/
theorem freivalds_bilinear_card {n : ℕ} (D : Fin n × Fin n → ZMod 2) (hD : D ≠ 0) :
    (2 ^ n) ^ 2 ≤
      4 * (Finset.univ.filter (fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) =>
        dot D (outerProd p.1 p.2) ≠ 0)).card := by
  have hex : ∃ p : Fin n × Fin n, D p ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hD (funext hall)
  rcases hex with ⟨⟨i₀, j₀⟩, hD0⟩
  let row0 : Fin n → ZMod 2 := fun j => D (i₀, j)
  have hrow0_ne : row0 ≠ 0 := by
    intro h0
    have : D (i₀, j₀) = 0 := congrFun h0 j₀
    exact hD0 this
  let V_good := Finset.univ.filter (fun v : Fin n → ZMod 2 => matVec D v ≠ 0)
  have hV_sub : Finset.univ.filter (fun v : Fin n → ZMod 2 => dot row0 v ≠ 0) ⊆ V_good := by
    intro v hv
    simp only [V_good, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    intro hmv
    apply hv
    have hi := congrFun hmv i₀
    exact hi
  have hV_card : 2 ^ n ≤ 2 * V_good.card := by
    have hbal := nonzero_dot_card row0 hrow0_ne
    have hle := Finset.card_le_card hV_sub
    have hcard_fin : Fintype.card (Fin n) = n := Fintype.card_fin n
    rw [hcard_fin] at hbal
    omega
  have hslice_eq :
      (Finset.univ.filter (fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) =>
        dot D (outerProd p.1 p.2) ≠ 0)).card =
      ∑ v : Fin n → ZMod 2,
        (Finset.univ.filter (fun u : Fin n → ZMod 2 => dot u (matVec D v) ≠ 0)).card := by
    have h1 :
        (Finset.univ.filter (fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) =>
          dot D (outerProd p.1 p.2) ≠ 0)).card =
        ∑ p : (Fin n → ZMod 2) × (Fin n → ZMod 2),
          if dot D (outerProd p.1 p.2) ≠ 0 then 1 else 0 := by
      rw [Finset.sum_boole]
      simp
    rw [h1, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    have h2 :
        ∑ u : Fin n → ZMod 2, (if dot D (outerProd u v) ≠ 0 then (1 : ℕ) else 0) =
        (Finset.univ.filter (fun u : Fin n → ZMod 2 => dot u (matVec D v) ≠ 0)).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      simp [dot_outerProd_eq_dot_matVec]
    exact h2
  rw [hslice_eq]
  have hsum_ge :
      ∑ v ∈ V_good,
        (Finset.univ.filter (fun u : Fin n → ZMod 2 => dot u (matVec D v) ≠ 0)).card ≤
      ∑ v : Fin n → ZMod 2,
        (Finset.univ.filter (fun u : Fin n → ZMod 2 => dot u (matVec D v) ≠ 0)).card :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hgood_sum :
      4 * ∑ v ∈ V_good,
        (Finset.univ.filter (fun u : Fin n → ZMod 2 => dot u (matVec D v) ≠ 0)).card =
      2 * V_good.card * 2 ^ n := by
    rw [Finset.mul_sum]
    have hterm : ∀ v ∈ V_good,
        4 * (Finset.univ.filter (fun u : Fin n → ZMod 2 => dot u (matVec D v) ≠ 0)).card =
          2 * 2 ^ n := by
      intro v hv
      simp only [V_good, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hbal := nonzero_dot_card (matVec D v) hv
      have hcard_fin : Fintype.card (Fin n) = n := Fintype.card_fin n
      rw [hcard_fin] at hbal
      have hcomm :
          (Finset.univ.filter (fun u : Fin n → ZMod 2 => dot u (matVec D v) ≠ 0)).card =
          (Finset.univ.filter (fun u : Fin n → ZMod 2 => dot (matVec D v) u ≠ 0)).card := by
        congr 1
        ext u
        simp [dot_comm]
      rw [hcomm]
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    ring
  calc
    (2 ^ n) ^ 2 = 2 ^ n * 2 ^ n := sq _
    _ ≤ (2 * V_good.card) * 2 ^ n := Nat.mul_le_mul_right _ hV_card
    _ = 4 * ∑ v ∈ V_good,
          (Finset.univ.filter (fun u : Fin n → ZMod 2 => dot u (matVec D v) ≠ 0)).card :=
        hgood_sum.symm
    _ ≤ 4 * ∑ v : Fin n → ZMod 2,
          (Finset.univ.filter (fun u : Fin n → ZMod 2 => dot u (matVec D v) ≠ 0)).card :=
        Nat.mul_le_mul_left 4 hsum_ge

/-- A quadratic equation `∑_{i,j} coeff(i,j) x_i x_j = rhs` over `𝔽₂`.
Because `x_i² = x_i` in `𝔽₂`, diagonal entries encode linear terms `x_i`. -/
structure QuadEq (n : ℕ) where
  coeff : Fin n × Fin n → ZMod 2
  rhs : ZMod 2

/-- Satisfaction of a single quadratic equation by `x : Fin n → ZMod 2`. -/
def QuadEq.satisfiedBy {n : ℕ} (eq : QuadEq n) (x : Fin n → ZMod 2) : Prop :=
  dot eq.coeff (outerProd x x) = eq.rhs

/-- A system of `numEqs` quadratic equations over `𝔽₂` (representing Circuit-SAT / 3-SAT). -/
structure QuadEqSystem (n : ℕ) where
  numEqs : ℕ
  eqs : Fin numEqs → QuadEq n

/-- Satisfaction of all equations in a quadratic system. -/
def QuadEqSystem.satisfiedBy {n : ℕ} (sys : QuadEqSystem n) (x : Fin n → ZMod 2) : Prop :=
  ∀ k : Fin sys.numEqs, (sys.eqs k).satisfiedBy x

/-- Satisfiability of a quadratic equation system over `𝔽₂`. -/
def QuadEqSystem.Satisfiable {n : ℕ} (sys : QuadEqSystem n) : Prop :=
  ∃ x : Fin n → ZMod 2, sys.satisfiedBy x

/-! ### Boolean Gate Encodings into `QuadEq` (Circuit-SAT Arithmetization over `𝔽₂`) -/

/-- Quadratic equation encoding `x_out = ¬ x_in` (i.e. `x_out + x_in = 1`, for `out ≠ inp`). -/
def notGateEq {n : ℕ} (inp out : Fin n) : QuadEq n where
  coeff := fun p => (if p = (inp, inp) then 1 else 0) + (if p = (out, out) then 1 else 0)
  rhs := 1

lemma notGateEq_satisfiedBy_iff {n : ℕ} (inp out : Fin n) (x : Fin n → ZMod 2) :
    (notGateEq inp out).satisfiedBy x ↔ x inp + x out = 1 := by
  unfold QuadEq.satisfiedBy notGateEq dot outerProd
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, zmod2_mul_self]

/-- Quadratic equation encoding `x_out = x_a ∧ x_b` (i.e. `x_a * x_b + x_out = 0`). -/
def andGateEq {n : ℕ} (a b out : Fin n) : QuadEq n where
  coeff := fun p => (if p = (a, b) then 1 else 0) + (if p = (out, out) then 1 else 0)
  rhs := 0

lemma andGateEq_satisfiedBy_iff {n : ℕ} (a b out : Fin n) (x : Fin n → ZMod 2) :
    (andGateEq a b out).satisfiedBy x ↔ x out = x a * x b := by
  unfold QuadEq.satisfiedBy andGateEq dot outerProd
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, zmod2_mul_self, zmod2_add_eq_zero_iff, eq_comm]

/-- Quadratic equation encoding `x_out = x_a ∨ x_b` (i.e. `x_a + x_b + x_a * x_b + x_out = 0`). -/
def orGateEq {n : ℕ} (a b out : Fin n) : QuadEq n where
  coeff := fun p =>
    (if p = (a, a) then 1 else 0) + (if p = (b, b) then 1 else 0) +
    (if p = (a, b) then 1 else 0) + (if p = (out, out) then 1 else 0)
  rhs := 0

lemma orGateEq_satisfiedBy_iff {n : ℕ} (a b out : Fin n) (x : Fin n → ZMod 2) :
    (orGateEq a b out).satisfiedBy x ↔ x out = x a + x b + x a * x b := by
  unfold QuadEq.satisfiedBy orGateEq dot outerProd
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, zmod2_mul_self, zmod2_add_eq_zero_iff, eq_comm]

/-! ### Hadamard PCP Proof & Constant-Query Non-Adaptive Verifier -/

/-- A purported Hadamard PCP proof `(f, g)` for an `n`-variable quadratic system, where
`f` purports to be the Walsh–Hadamard encoding of `x` and `g` of `x ⊗ x`. -/
structure HadamardProof (n : ℕ) where
  f : (Fin n → ZMod 2) → ZMod 2
  g : (Fin n × Fin n → ZMod 2) → ZMod 2

/-- The honest Hadamard PCP proof `(WH(x), WH(x ⊗ x))` for a witness `x : Fin n → ZMod 2`. -/
def honestHadamardProof {n : ℕ} (x : Fin n → ZMod 2) : HadamardProof n where
  f := linearFunc x
  g := linearFunc (outerProd x x)

/-- Tensor consistency test predicate (4 non-adaptive queries: `f(u), f(v), g(u⊗v + R), g(R)`). -/
def tensorTestAccepts {n : ℕ} (π : HadamardProof n)
    (u v : Fin n → ZMod 2) (R : Fin n × Fin n → ZMod 2) : Prop :=
  π.g (outerProd u v + R) + π.g R = π.f u * π.f v

instance {n : ℕ} (π : HadamardProof n) (u v : Fin n → ZMod 2) (R : Fin n × Fin n → ZMod 2) :
    Decidable (tensorTestAccepts π u v R) :=
  inferInstanceAs (Decidable (π.g (outerProd u v + R) + π.g R = π.f u * π.f v))

/-- Number of coin tuples `(u, v, R)` accepted by the tensor consistency test. -/
def tensorTestCard {n : ℕ} (π : HadamardProof n) : ℕ :=
  (Finset.univ.filter (fun c : (Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n × Fin n → ZMod 2) =>
    tensorTestAccepts π c.1 c.2.1 c.2.2)).card

/-- Acceptance probability of the tensor consistency test. -/
def tensorTestProb {n : ℕ} (π : HadamardProof n) : ℚ :=
  (tensorTestCard π : ℚ) / (((2 ^ n : ℚ) ^ 2) * (2 ^ (n * n) : ℚ))

lemma card_tensorCoins (n : ℕ) :
    Fintype.card ((Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n × Fin n → ZMod 2)) =
      (2 ^ n) ^ 2 * 2 ^ (n * n) := by
  simp [Fintype.card_prod, Fintype.card_fin, sq, mul_assoc]

lemma tensorTestProb_nonneg {n : ℕ} (π : HadamardProof n) : 0 ≤ tensorTestProb π := by
  unfold tensorTestProb
  positivity

lemma tensorTestProb_le_one {n : ℕ} (π : HadamardProof n) : tensorTestProb π ≤ 1 := by
  unfold tensorTestProb tensorTestCard
  have hle :
      (Finset.univ.filter (fun c : (Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n × Fin n → ZMod 2) =>
        tensorTestAccepts π c.1 c.2.1 c.2.2)).card ≤ (2 ^ n) ^ 2 * 2 ^ (n * n) := by
    calc
      (Finset.univ.filter _).card ≤ Finset.univ.card := Finset.card_filter_le _ _
      _ = (2 ^ n) ^ 2 * 2 ^ (n * n) := by
        simpa using card_tensorCoins n
  have hcast : ((Finset.univ.filter
      (fun c : (Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n × Fin n → ZMod 2) =>
        tensorTestAccepts π c.1 c.2.1 c.2.2)).card : ℚ) ≤
      ((2 ^ n : ℚ) ^ 2) * (2 ^ (n * n) : ℚ) := by
    exact_mod_cast hle
  exact (div_le_one (by positivity)).mpr hcast

lemma tensorTestProb_honest {n : ℕ} (x : Fin n → ZMod 2) :
    tensorTestProb (honestHadamardProof x) = 1 := by
  unfold tensorTestProb tensorTestCard
  have hfilt :
      Finset.univ.filter (fun c : (Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n × Fin n → ZMod 2) =>
        tensorTestAccepts (honestHadamardProof x) c.1 c.2.1 c.2.2) = Finset.univ := by
    ext ⟨u, v, R⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    unfold tensorTestAccepts honestHadamardProof linearFunc
    dsimp only
    rw [dot_add_right, add_assoc, zmod2_add_self, add_zero, dot_outerProd_self]
  rw [hfilt]
  have hcard : ((Finset.univ :
      Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n × Fin n → ZMod 2))).card : ℚ) =
      ((2 ^ n : ℚ) ^ 2) * (2 ^ (n * n) : ℚ) := by
    exact_mod_cast card_tensorCoins n
  rw [hcard, div_self (by positivity)]

/-- Soundness of the tensor consistency test: if `f` is `δ_f`-close to `linearFunc x`,
`g` is `δ_g`-close to `linearFunc M`, and `M ≠ x ⊗ x`, then
`tensorTestProb π ≤ 3 / 4 + 2 * δ_f + 2 * δ_g`. -/
theorem tensorTest_soundness {n : ℕ} (π : HadamardProof n)
    (x : Fin n → ZMod 2) (M : Fin n × Fin n → ZMod 2) (δ_f δ_g : ℚ)
    (hf : hammingDist π.f x ≤ δ_f) (hg : hammingDist π.g M ≤ δ_g)
    (hne : M ≠ outerProd x x) :
    tensorTestProb π ≤ 3 / 4 + 2 * δ_f + 2 * δ_g := by
  let Ω := (Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n × Fin n → ZMod 2)
  let B_bilin := Finset.univ.filter (fun c : Ω =>
    dot (M + outerProd x x) (outerProd c.1 c.2.1) ≠ 0)
  let Rej := Finset.univ.filter (fun c : Ω => ¬ tensorTestAccepts π c.1 c.2.1 c.2.2)
  let E_fu := Finset.univ.filter (fun c : Ω => π.f c.1 ≠ linearFunc x c.1)
  let E_fv := Finset.univ.filter (fun c : Ω => π.f c.2.1 ≠ linearFunc x c.2.1)
  let E_g := Finset.univ.filter (fun c : Ω =>
    π.g (outerProd c.1 c.2.1 + c.2.2) + π.g c.2.2 ≠ linearFunc M (outerProd c.1 c.2.1))
  have hsub : B_bilin ⊆ Rej ∪ E_fu ∪ E_fv ∪ E_g := by
    intro ⟨u, v, R⟩ hc
    simp only [B_bilin, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    simp only [Rej, E_fu, E_fv, E_g, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨⟨⟨hacc, hfu⟩, hfv⟩, hgv⟩
    apply hc
    rw [dot_add_left, dot_outerProd_self]
    have heq : dot M (outerProd u v) = dot x u * dot x v := by
      calc
        dot M (outerProd u v) = π.g (outerProd u v + R) + π.g R := hgv.symm
        _ = π.f u * π.f v := hacc
        _ = dot x u * dot x v := by rw [hfu, hfv]; rfl
    rw [heq, zmod2_add_self]
  have hD_ne : M + outerProd x x ≠ 0 := by
    intro h0
    exact hne ((vec_add_eq_zero_iff M (outerProd x x)).mp h0)
  have hB_card : (2 ^ n) ^ 2 * 2 ^ (n * n) ≤ 4 * B_bilin.card := by
    have hprod_card :
        B_bilin.card =
          (Finset.univ.filter (fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) =>
            dot (M + outerProd x x) (outerProd p.1 p.2) ≠ 0)).card * 2 ^ (n * n) := by
      have hsum :
          B_bilin.card =
            ∑ p : (Fin n → ZMod 2) × (Fin n → ZMod 2),
              ∑ _R : Fin n × Fin n → ZMod 2,
                if dot (M + outerProd x x) (outerProd p.1 p.2) ≠ 0 then 1 else 0 := by
        unfold B_bilin
        rw [Finset.card_filter, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
      rw [hsum]
      simp_rw [Finset.sum_const, Finset.card_univ, card_vec_zmod2, Fintype.card_prod,
        Fintype.card_fin, smul_eq_mul, mul_comm (2 ^ (n * n))]
      rw [← Finset.sum_mul, ← Finset.card_filter]
    rw [hprod_card]
    have hfr := freivalds_bilinear_card (M + outerProd x x) hD_ne
    calc
      (2 ^ n) ^ 2 * 2 ^ (n * n)
          ≤ (4 * (Finset.univ.filter (fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) =>
              dot (M + outerProd x x) (outerProd p.1 p.2) ≠ 0)).card) * 2 ^ (n * n) :=
            Nat.mul_le_mul_right _ hfr
      _ = 4 * ((Finset.univ.filter (fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) =>
              dot (M + outerProd x x) (outerProd p.1 p.2) ≠ 0)).card * 2 ^ (n * n)) := by ring
  have hEfu_card : E_fu.card = disagreeCard π.f x * 2 ^ n * 2 ^ (n * n) := by
    have hsum :
        E_fu.card =
          ∑ u : Fin n → ZMod 2,
            ∑ _v : Fin n → ZMod 2,
              ∑ _R : Fin n × Fin n → ZMod 2,
                if π.f u ≠ linearFunc x u then 1 else 0 := by
      unfold E_fu
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun u _ => Fintype.sum_prod_type _)
    rw [hsum]
    simp_rw [Finset.sum_const, Finset.card_univ, card_vec_zmod2, Fintype.card_prod,
      Fintype.card_fin, smul_eq_mul]
    have hpull :
        ∑ u : Fin n → ZMod 2,
          2 ^ n * (2 ^ (n * n) * if π.f u ≠ linearFunc x u then 1 else 0) =
        (∑ u : Fin n → ZMod 2, if π.f u ≠ linearFunc x u then 1 else 0) *
          (2 ^ n * 2 ^ (n * n)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun u _ => by ring)
    rw [hpull, ← Finset.card_filter]
    unfold disagreeCard
    ring
  have hEfv_card : E_fv.card = disagreeCard π.f x * 2 ^ n * 2 ^ (n * n) := by
    have hsum :
        E_fv.card =
          ∑ _u : Fin n → ZMod 2,
            ∑ v : Fin n → ZMod 2,
              ∑ _R : Fin n × Fin n → ZMod 2,
                if π.f v ≠ linearFunc x v then 1 else 0 := by
      unfold E_fv
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun u _ => Fintype.sum_prod_type _)
    rw [hsum]
    simp_rw [Finset.sum_const, Finset.card_univ, card_vec_zmod2, Fintype.card_prod,
      Fintype.card_fin, smul_eq_mul]
    have hinner :
        ∑ v : Fin n → ZMod 2,
          2 ^ (n * n) * (if π.f v ≠ linearFunc x v then 1 else 0) =
        disagreeCard π.f x * 2 ^ (n * n) := by
      rw [← Finset.mul_sum, ← Finset.card_filter]
      unfold disagreeCard
      ring
    rw [hinner]
    ring
  have hEg_card : E_g.card ≤ (2 ^ n) ^ 2 * (2 * disagreeCard π.g M) := by
    have hsum :
        E_g.card =
          ∑ u : Fin n → ZMod 2, ∑ v : Fin n → ZMod 2,
            (Finset.univ.filter (fun R : Fin n × Fin n → ZMod 2 =>
              π.g (outerProd u v + R) + π.g R ≠ linearFunc M (outerProd u v))).card := by
      unfold E_g
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [← Finset.card_filter]
    rw [hsum]
    have hle :
        ∑ u : Fin n → ZMod 2, ∑ v : Fin n → ZMod 2,
          (Finset.univ.filter (fun R : Fin n × Fin n → ZMod 2 =>
            π.g (outerProd u v + R) + π.g R ≠ linearFunc M (outerProd u v))).card ≤
        ∑ _u : Fin n → ZMod 2, ∑ _v : Fin n → ZMod 2, (2 * disagreeCard π.g M) := by
      refine Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => ?_))
      exact selfCorrect_fail_card_le π.g M (outerProd u v)
    refine le_trans hle ?_
    simp [Finset.sum_const, Fintype.card_fin, sq, mul_assoc]
  have hunion : B_bilin.card ≤ Rej.card + E_fu.card + E_fv.card + E_g.card := by
    calc
      B_bilin.card ≤ (Rej ∪ E_fu ∪ E_fv ∪ E_g).card := Finset.card_le_card hsub
      _ ≤ (Rej ∪ E_fu ∪ E_fv).card + E_g.card := Finset.card_union_le _ _
      _ ≤ (Rej ∪ E_fu).card + E_fv.card + E_g.card := by
            have := Finset.card_union_le (Rej ∪ E_fu) E_fv; omega
      _ ≤ Rej.card + E_fu.card + E_fv.card + E_g.card := by
            have := Finset.card_union_le Rej E_fu; omega
  have htot : tensorTestCard π + Rej.card = (2 ^ n) ^ 2 * 2 ^ (n * n) := by
    unfold tensorTestCard
    have hpart := card_filter_add_card_filter_not (Finset.univ : Finset Ω)
      (fun c => tensorTestAccepts π c.1 c.2.1 c.2.2)
    rw [Finset.card_univ, card_tensorCoins n] at hpart
    exact hpart
  have hnat :
      (2 ^ n) ^ 2 * 2 ^ (n * n) ≤
        4 * (Rej.card + disagreeCard π.f x * 2 ^ n * 2 ^ (n * n) +
             disagreeCard π.f x * 2 ^ n * 2 ^ (n * n) +
             (2 ^ n) ^ 2 * (2 * disagreeCard π.g M)) := by
    calc
      (2 ^ n) ^ 2 * 2 ^ (n * n) ≤ 4 * B_bilin.card := hB_card
      _ ≤ 4 * (Rej.card + E_fu.card + E_fv.card + E_g.card) := Nat.mul_le_mul_left 4 hunion
      _ ≤ 4 * (Rej.card + disagreeCard π.f x * 2 ^ n * 2 ^ (n * n) +
               disagreeCard π.f x * 2 ^ n * 2 ^ (n * n) +
               (2 ^ n) ^ 2 * (2 * disagreeCard π.g M)) := by
            rw [hEfu_card, hEfv_card]
            omega
  have hrat :
      ((2 ^ n : ℚ) ^ 2) * (2 ^ (n * n) : ℚ) ≤
        4 * ((Rej.card : ℚ) + (disagreeCard π.f x : ℚ) * (2 ^ n : ℚ) * (2 ^ (n * n) : ℚ) +
             (disagreeCard π.f x : ℚ) * (2 ^ n : ℚ) * (2 ^ (n * n) : ℚ) +
             ((2 ^ n : ℚ) ^ 2) * (2 * (disagreeCard π.g M : ℚ))) := by
    exact_mod_cast hnat
  have htot_rat :
      (tensorTestCard π : ℚ) + (Rej.card : ℚ) = ((2 ^ n : ℚ) ^ 2) * (2 ^ (n * n) : ℚ) := by
    exact_mod_cast htot
  have hf' : (disagreeCard π.f x : ℚ) ≤ δ_f * (2 ^ n : ℚ) := by
    unfold hammingDist at hf
    simp only [Fintype.card_fin] at hf
    exact (div_le_iff₀ (by positivity)).mp hf
  have hg' : (disagreeCard π.g M : ℚ) ≤ δ_g * (2 ^ (n * n) : ℚ) := by
    unfold hammingDist at hg
    simp only [Fintype.card_prod, Fintype.card_fin] at hg
    exact (div_le_iff₀ (by positivity)).mp hg
  have hpos1 : (0 : ℚ) < (2 ^ n : ℚ) := by positivity
  have hpos2 : (0 : ℚ) < (2 ^ (n * n) : ℚ) := by positivity
  have hdenom_pos : (0 : ℚ) < ((2 ^ n : ℚ) ^ 2) * (2 ^ (n * n) : ℚ) := by positivity
  have hbound :
      (tensorTestCard π : ℚ) ≤
        (3 / 4 + 2 * δ_f + 2 * δ_g) * (((2 ^ n : ℚ) ^ 2) * (2 ^ (n * n) : ℚ)) := by
    have h1 : (disagreeCard π.f x : ℚ) * (2 ^ n : ℚ) * (2 ^ (n * n) : ℚ) ≤
        δ_f * (((2 ^ n : ℚ) ^ 2) * (2 ^ (n * n) : ℚ)) := by
      have := mul_le_mul_of_nonneg_right hf' (le_of_lt (mul_pos hpos1 hpos2))
      nlinarith
    have h2 : ((2 ^ n : ℚ) ^ 2) * (2 * (disagreeCard π.g M : ℚ)) ≤
        2 * δ_g * (((2 ^ n : ℚ) ^ 2) * (2 ^ (n * n) : ℚ)) := by
      have := mul_le_mul_of_nonneg_left hg' (by positivity : (0 : ℚ) ≤ 2 * (2 ^ n : ℚ) ^ 2)
      nlinarith
    linarith
  unfold tensorTestProb
  exact (div_le_iff₀ hdenom_pos).mpr hbound

/-- Random linear combination matrix `∑ k, r_k A_k` of a quadratic system. -/
def combCoeff {n : ℕ} (sys : QuadEqSystem n) (r : Fin sys.numEqs → ZMod 2) :
    Fin n × Fin n → ZMod 2 :=
  fun p => ∑ k : Fin sys.numEqs, r k * (sys.eqs k).coeff p

/-- Random linear combination right-hand side `∑ k, r_k b_k` of a quadratic system. -/
def combRhs {n : ℕ} (sys : QuadEqSystem n) (r : Fin sys.numEqs → ZMod 2) : ZMod 2 :=
  ∑ k : Fin sys.numEqs, r k * (sys.eqs k).rhs

lemma dot_combCoeff {n : ℕ} (sys : QuadEqSystem n) (r : Fin sys.numEqs → ZMod 2)
    (M : Fin n × Fin n → ZMod 2) :
    dot (combCoeff sys r) M = ∑ k : Fin sys.numEqs, r k * dot (sys.eqs k).coeff M := by
  unfold dot combCoeff
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => by ring)

/-- Constraint satisfaction test predicate (2 non-adaptive queries: `g(∑ r_k A_k + R), g(R)`). -/
def constraintTestAccepts {n : ℕ} (sys : QuadEqSystem n) (π : HadamardProof n)
    (r : Fin sys.numEqs → ZMod 2) (R : Fin n × Fin n → ZMod 2) : Prop :=
  π.g (combCoeff sys r + R) + π.g R = combRhs sys r

instance {n : ℕ} (sys : QuadEqSystem n) (π : HadamardProof n)
    (r : Fin sys.numEqs → ZMod 2) (R : Fin n × Fin n → ZMod 2) :
    Decidable (constraintTestAccepts sys π r R) :=
  inferInstanceAs (Decidable (π.g (combCoeff sys r + R) + π.g R = combRhs sys r))

/-- Number of coin pairs `(r, R)` accepted by the random linear combination constraint test. -/
def constraintTestCard {n : ℕ} (sys : QuadEqSystem n) (π : HadamardProof n) : ℕ :=
  (Finset.univ.filter (fun c : (Fin sys.numEqs → ZMod 2) × (Fin n × Fin n → ZMod 2) =>
    constraintTestAccepts sys π c.1 c.2)).card

/-- Acceptance probability of the random linear combination constraint test. -/
def constraintTestProb {n : ℕ} (sys : QuadEqSystem n) (π : HadamardProof n) : ℚ :=
  (constraintTestCard sys π : ℚ) / ((2 ^ sys.numEqs : ℚ) * (2 ^ (n * n) : ℚ))

lemma card_constraintCoins {n : ℕ} (sys : QuadEqSystem n) :
    Fintype.card ((Fin sys.numEqs → ZMod 2) × (Fin n × Fin n → ZMod 2)) =
      2 ^ sys.numEqs * 2 ^ (n * n) := by
  simp [Fintype.card_prod, Fintype.card_fin]

lemma constraintTestProb_nonneg {n : ℕ} (sys : QuadEqSystem n) (π : HadamardProof n) :
    0 ≤ constraintTestProb sys π := by
  unfold constraintTestProb
  positivity

lemma constraintTestProb_le_one {n : ℕ} (sys : QuadEqSystem n) (π : HadamardProof n) :
    constraintTestProb sys π ≤ 1 := by
  unfold constraintTestProb constraintTestCard
  have hle :
      (Finset.univ.filter (fun c : (Fin sys.numEqs → ZMod 2) × (Fin n × Fin n → ZMod 2) =>
        constraintTestAccepts sys π c.1 c.2)).card ≤ 2 ^ sys.numEqs * 2 ^ (n * n) := by
    calc
      (Finset.univ.filter _).card ≤ Finset.univ.card := Finset.card_filter_le _ _
      _ = 2 ^ sys.numEqs * 2 ^ (n * n) := by simp [card_constraintCoins sys]
  have hcast : ((Finset.univ.filter
      (fun c : (Fin sys.numEqs → ZMod 2) × (Fin n × Fin n → ZMod 2) =>
        constraintTestAccepts sys π c.1 c.2)).card : ℚ) ≤
      (2 ^ sys.numEqs : ℚ) * (2 ^ (n * n) : ℚ) := by
    exact_mod_cast hle
  exact (div_le_one (by positivity)).mpr hcast

lemma constraintTestProb_honest {n : ℕ} (sys : QuadEqSystem n) (x : Fin n → ZMod 2)
    (hsat : sys.satisfiedBy x) :
    constraintTestProb sys (honestHadamardProof x) = 1 := by
  unfold constraintTestProb constraintTestCard
  have hfilt :
      Finset.univ.filter (fun c : (Fin sys.numEqs → ZMod 2) × (Fin n × Fin n → ZMod 2) =>
        constraintTestAccepts sys (honestHadamardProof x) c.1 c.2) = Finset.univ := by
    ext ⟨r, R⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    unfold constraintTestAccepts honestHadamardProof linearFunc
    dsimp only
    rw [dot_add_right, add_assoc, zmod2_add_self, add_zero, dot_comm, dot_combCoeff]
    unfold combRhs
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hsat k]
  rw [hfilt]
  have hcard : ((Finset.univ :
      Finset ((Fin sys.numEqs → ZMod 2) × (Fin n × Fin n → ZMod 2))).card : ℚ) =
      (2 ^ sys.numEqs : ℚ) * (2 ^ (n * n) : ℚ) := by
    exact_mod_cast card_constraintCoins sys
  rw [hcard, div_self (by positivity)]

/-- Soundness of the random linear combination constraint test: if `g` is `δ_g`-close to
`linearFunc (x ⊗ x)` and `x` does not satisfy `sys`, then
`constraintTestProb sys π ≤ 1 / 2 + 2 * δ_g`. -/
theorem constraintTest_soundness {n : ℕ} (sys : QuadEqSystem n) (π : HadamardProof n)
    (x : Fin n → ZMod 2) (δ_g : ℚ)
    (hg : hammingDist π.g (outerProd x x) ≤ δ_g) (hunsat : ¬ sys.satisfiedBy x) :
    constraintTestProb sys π ≤ 1 / 2 + 2 * δ_g := by
  have hex : ∃ k : Fin sys.numEqs, ¬ (sys.eqs k).satisfiedBy x := by
    by_contra hall
    push Not at hall
    exact hunsat hall
  rcases hex with ⟨k₀, hk₀⟩
  let errVec : Fin sys.numEqs → ZMod 2 :=
    fun k => dot (sys.eqs k).coeff (outerProd x x) + (sys.eqs k).rhs
  have herr_ne : errVec ≠ 0 := by
    intro h0
    have hval : dot (sys.eqs k₀).coeff (outerProd x x) + (sys.eqs k₀).rhs = 0 := congrFun h0 k₀
    exact hk₀ ((zmod2_add_eq_zero_iff _ _).mp hval)
  let Ω := (Fin sys.numEqs → ZMod 2) × (Fin n × Fin n → ZMod 2)
  let B_lin := Finset.univ.filter (fun c : Ω => dot errVec c.1 ≠ 0)
  let Rej := Finset.univ.filter (fun c : Ω => ¬ constraintTestAccepts sys π c.1 c.2)
  let E_g := Finset.univ.filter (fun c : Ω =>
    π.g (combCoeff sys c.1 + c.2) + π.g c.2 ≠ linearFunc (outerProd x x) (combCoeff sys c.1))
  have hdot_err : ∀ r : Fin sys.numEqs → ZMod 2,
      dot errVec r = dot (combCoeff sys r) (outerProd x x) + combRhs sys r := by
    intro r
    rw [dot_combCoeff]
    change (∑ k : Fin sys.numEqs, errVec k * r k) =
      (∑ k : Fin sys.numEqs, r k * dot (sys.eqs k).coeff (outerProd x x)) +
      (∑ k : Fin sys.numEqs, r k * (sys.eqs k).rhs)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    dsimp only [errVec]
    ring
  have hsub : B_lin ⊆ Rej ∪ E_g := by
    intro ⟨r, R⟩ hc
    simp only [B_lin, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    simp only [Rej, E_g, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hacc, hgv⟩
    apply hc
    rw [hdot_err r]
    have heq : dot (combCoeff sys r) (outerProd x x) = combRhs sys r := by
      calc
        dot (combCoeff sys r) (outerProd x x)
            = linearFunc (outerProd x x) (combCoeff sys r) := dot_comm _ _
        _ = π.g (combCoeff sys r + R) + π.g R := hgv.symm
        _ = combRhs sys r := hacc
    rw [heq, zmod2_add_self]
  have hB_card : 2 * B_lin.card = 2 ^ sys.numEqs * 2 ^ (n * n) := by
    have hprod_card :
        B_lin.card =
          (Finset.univ.filter (fun r : Fin sys.numEqs → ZMod 2 => dot errVec r ≠ 0)).card *
            2 ^ (n * n) := by
      unfold B_lin
      rw [Finset.card_filter, Fintype.sum_prod_type]
      have hconst : ∀ r : Fin sys.numEqs → ZMod 2,
          (∑ _R : Fin n × Fin n → ZMod 2, if dot errVec r ≠ 0 then 1 else 0) =
            (if dot errVec r ≠ 0 then 1 else 0) * 2 ^ (n * n) := by
        intro r
        rw [Finset.sum_const, Finset.card_univ, card_vec_zmod2, Fintype.card_prod,
          Fintype.card_fin, smul_eq_mul, mul_comm]
      simp_rw [hconst]
      rw [← Finset.sum_mul, ← Finset.card_filter]
    rw [hprod_card]
    have hbal := nonzero_dot_card errVec herr_ne
    rw [Fintype.card_fin] at hbal
    calc
      2 * ((Finset.univ.filter (fun r : Fin sys.numEqs → ZMod 2 => dot errVec r ≠ 0)).card *
            2 ^ (n * n))
          = (2 * (Finset.univ.filter (fun r : Fin sys.numEqs → ZMod 2 =>
              dot errVec r ≠ 0)).card) * 2 ^ (n * n) := by ring
      _ = 2 ^ sys.numEqs * 2 ^ (n * n) := by rw [hbal]
  have hEg_card : E_g.card ≤ 2 ^ sys.numEqs * (2 * disagreeCard π.g (outerProd x x)) := by
    have hsum :
        E_g.card =
          ∑ r : Fin sys.numEqs → ZMod 2,
            (Finset.univ.filter (fun R : Fin n × Fin n → ZMod 2 =>
              π.g (combCoeff sys r + R) + π.g R ≠
                linearFunc (outerProd x x) (combCoeff sys r))).card := by
      unfold E_g
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [← Finset.card_filter]
    rw [hsum]
    have hle :
        ∑ r : Fin sys.numEqs → ZMod 2,
          (Finset.univ.filter (fun R : Fin n × Fin n → ZMod 2 =>
            π.g (combCoeff sys r + R) + π.g R ≠
              linearFunc (outerProd x x) (combCoeff sys r))).card ≤
        ∑ _r : Fin sys.numEqs → ZMod 2, (2 * disagreeCard π.g (outerProd x x)) :=
      Finset.sum_le_sum (fun r _ => selfCorrect_fail_card_le π.g (outerProd x x) (combCoeff sys r))
    refine le_trans hle ?_
    simp [Finset.sum_const, Fintype.card_fin]
  have hunion : B_lin.card ≤ Rej.card + E_g.card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le Rej E_g)
  have htot : constraintTestCard sys π + Rej.card = 2 ^ sys.numEqs * 2 ^ (n * n) := by
    unfold constraintTestCard
    have hpart := card_filter_add_card_filter_not (Finset.univ : Finset Ω)
      (fun c => constraintTestAccepts sys π c.1 c.2)
    rw [Finset.card_univ, card_constraintCoins sys] at hpart
    exact hpart
  have hnat :
      2 ^ sys.numEqs * 2 ^ (n * n) ≤
        2 * (Rej.card + 2 ^ sys.numEqs * (2 * disagreeCard π.g (outerProd x x))) := by
    omega
  have hrat :
      (2 ^ sys.numEqs : ℚ) * (2 ^ (n * n) : ℚ) ≤
        2 * ((Rej.card : ℚ) +
          (2 ^ sys.numEqs : ℚ) * (2 * (disagreeCard π.g (outerProd x x) : ℚ))) := by
    exact_mod_cast hnat
  have htot_rat :
      (constraintTestCard sys π : ℚ) + (Rej.card : ℚ) =
        (2 ^ sys.numEqs : ℚ) * (2 ^ (n * n) : ℚ) := by
    exact_mod_cast htot
  have hg' : (disagreeCard π.g (outerProd x x) : ℚ) ≤ δ_g * (2 ^ (n * n) : ℚ) := by
    unfold hammingDist at hg
    simp only [Fintype.card_prod, Fintype.card_fin] at hg
    exact (div_le_iff₀ (by positivity)).mp hg
  have hdenom_pos : (0 : ℚ) < (2 ^ sys.numEqs : ℚ) * (2 ^ (n * n) : ℚ) := by positivity
  have h2 : (2 ^ sys.numEqs : ℚ) * (2 * (disagreeCard π.g (outerProd x x) : ℚ)) ≤
      2 * δ_g * ((2 ^ sys.numEqs : ℚ) * (2 ^ (n * n) : ℚ)) := by
    have := mul_le_mul_of_nonneg_left hg' (by positivity : (0 : ℚ) ≤ 2 * (2 ^ sys.numEqs : ℚ))
    nlinarith
  have hbound :
      (constraintTestCard sys π : ℚ) ≤
        (1 / 2 + 2 * δ_g) * ((2 ^ sys.numEqs : ℚ) * (2 ^ (n * n) : ℚ)) := by
    linarith
  unfold constraintTestProb
  exact (div_le_iff₀ hdenom_pos).mpr hbound

/-- Joint coin space of the 12-query non-adaptive Hadamard PCP verifier. -/
abbrev HadamardCoins (n m : ℕ) :=
  ((Fin n → ZMod 2) × (Fin n → ZMod 2)) ×
  ((Fin n × Fin n → ZMod 2) × (Fin n × Fin n → ZMod 2)) ×
  ((Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n × Fin n → ZMod 2)) ×
  ((Fin m → ZMod 2) × (Fin n × Fin n → ZMod 2))

/-- The 12-query non-adaptive Hadamard PCP verifier predicate (3 BLR queries on `f`,
3 BLR queries on `g`, 4 tensor-consistency queries, and 2 constraint queries). -/
abbrev hadamardAccepts {n : ℕ} (sys : QuadEqSystem n) (π : HadamardProof n)
    (c : HadamardCoins n sys.numEqs) : Prop :=
  (π.f (c.1.1 + c.1.2) = π.f c.1.1 + π.f c.1.2) ∧
  (π.g (c.2.1.1 + c.2.1.2) = π.g c.2.1.1 + π.g c.2.1.2) ∧
  tensorTestAccepts π c.2.2.1.1 c.2.2.1.2.1 c.2.2.1.2.2 ∧
  constraintTestAccepts sys π c.2.2.2.1 c.2.2.2.2

/-- Exact acceptance probability of the 12-query non-adaptive Hadamard PCP verifier over
uniform random coins `c : HadamardCoins n sys.numEqs`. -/
def hadamardAcceptProb {n : ℕ} (sys : QuadEqSystem n) (π : HadamardProof n) : ℚ :=
  ((Finset.univ.filter (fun c : HadamardCoins n sys.numEqs =>
      hadamardAccepts sys π c)).card : ℚ) /
    (Fintype.card (HadamardCoins n sys.numEqs) : ℚ)

/-- Factorization of a product-space filter cardinality for independent events. -/
lemma card_filter_prod_and {α β : Type*} [Fintype α] [Fintype β]
    (p : α → Prop) (q : β → Prop) [DecidablePred p] [DecidablePred q] :
    (Finset.univ.filter (fun x : α × β => p x.1 ∧ q x.2)).card =
      (Finset.univ.filter p).card * (Finset.univ.filter q).card := by
  have heq :
      Finset.univ.filter (fun x : α × β => p x.1 ∧ q x.2) =
        (Finset.univ.filter p) ×ˢ (Finset.univ.filter q) := by
    ext ⟨a, b⟩
    simp
  rw [heq, Finset.card_product]

/-- The 12-query Hadamard verifier's acceptance probability factors as the product of the
four independent sub-test acceptance probabilities. -/
theorem hadamardAcceptProb_eq_prod {n : ℕ} (sys : QuadEqSystem n) (π : HadamardProof n) :
    hadamardAcceptProb sys π =
      blrAcceptProb π.f * blrAcceptProb π.g * tensorTestProb π * constraintTestProb sys π := by
  unfold hadamardAcceptProb
  have hfac :
      (Finset.univ.filter (fun c : HadamardCoins n sys.numEqs =>
        hadamardAccepts sys π c)).card =
      blrAcceptCard π.f * blrAcceptCard π.g * tensorTestCard π * constraintTestCard sys π := by
    have heq :
        Finset.univ.filter (fun c : HadamardCoins n sys.numEqs => hadamardAccepts sys π c) =
        (Finset.univ.filter (fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) =>
            π.f (p.1 + p.2) = π.f p.1 + π.f p.2)) ×ˢ
        ((Finset.univ.filter (fun p : (Fin n × Fin n → ZMod 2) × (Fin n × Fin n → ZMod 2) =>
            π.g (p.1 + p.2) = π.g p.1 + π.g p.2)) ×ˢ
         ((Finset.univ.filter
            (fun c : (Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n × Fin n → ZMod 2) =>
              tensorTestAccepts π c.1 c.2.1 c.2.2)) ×ˢ
          (Finset.univ.filter
            (fun c : (Fin sys.numEqs → ZMod 2) × (Fin n × Fin n → ZMod 2) =>
              constraintTestAccepts sys π c.1 c.2)))) := by
      ext ⟨c1, c2, c3, c4⟩
      simp [hadamardAccepts]
    rw [heq, Finset.card_product, Finset.card_product, Finset.card_product]
    unfold blrAcceptCard tensorTestCard constraintTestCard
    ring
  rw [hfac]
  have hcard :
      Fintype.card (HadamardCoins n sys.numEqs) =
        (2 ^ n) ^ 2 * (2 ^ (n * n)) ^ 2 * ((2 ^ n) ^ 2 * 2 ^ (n * n)) *
          (2 ^ sys.numEqs * 2 ^ (n * n)) := by
    simp only [HadamardCoins, Fintype.card_prod, card_vec_zmod2, Fintype.card_fin]
    ring
  rw [hcard]
  unfold blrAcceptProb tensorTestProb constraintTestProb
  simp only [Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring

/-- **Hadamard PCP Perfect Completeness**:
If `x` satisfies `sys`, the honest Hadamard proof `(WH(x), WH(x ⊗ x))` is accepted with
probability `1`. -/
theorem hadamard_pcp_completeness {n : ℕ} (sys : QuadEqSystem n) (x : Fin n → ZMod 2)
    (hsat : sys.satisfiedBy x) :
    hadamardAcceptProb sys (honestHadamardProof x) = 1 := by
  rw [hadamardAcceptProb_eq_prod]
  have hf : blrAcceptProb (honestHadamardProof x).f = 1 := blrAcceptProb_linearFunc x
  have hg : blrAcceptProb (honestHadamardProof x).g = 1 := blrAcceptProb_linearFunc (outerProd x x)
  rw [hf, hg, tensorTestProb_honest x, constraintTestProb_honest sys x hsat]
  ring

/-- **Hadamard PCP Constant Soundness**:
If `sys` is unsatisfiable, then for **every** purported proof `π = (f, g)`, the 12-query
non-adaptive Hadamard verifier accepts with probability at most `57 / 64` (i.e., rejects with
probability at least `7 / 64 > 1 / 16`). -/
theorem hadamard_pcp_soundness {n : ℕ} (sys : QuadEqSystem n) (hunsat : ¬ sys.Satisfiable)
    (π : HadamardProof n) :
    hadamardAcceptProb sys π ≤ 57 / 64 := by
  rw [hadamardAcceptProb_eq_prod]
  set p1 := blrAcceptProb π.f
  set p2 := blrAcceptProb π.g
  set p3 := tensorTestProb π
  set p4 := constraintTestProb sys π
  have hp1_0 : 0 ≤ p1 := blrAcceptProb_nonneg π.f
  have hp1_1 : p1 ≤ 1 := blrAcceptProb_le_one π.f
  have hp2_0 : 0 ≤ p2 := blrAcceptProb_nonneg π.g
  have hp2_1 : p2 ≤ 1 := blrAcceptProb_le_one π.g
  have hp3_0 : 0 ≤ p3 := tensorTestProb_nonneg π
  have hp3_1 : p3 ≤ 1 := tensorTestProb_le_one π
  have hp4_0 : 0 ≤ p4 := constraintTestProb_nonneg sys π
  have hp4_1 : p4 ≤ 1 := constraintTestProb_le_one sys π
  obtain ⟨x, hx⟩ := blr_soundness π.f (1 - p1) (by ring_nf; exact le_rfl)
  obtain ⟨M, hM⟩ := blr_soundness π.g (1 - p2) (by ring_nf; exact le_rfl)
  by_cases hMeq : M = outerProd x x
  · subst hMeq
    have hnotx : ¬ sys.satisfiedBy x := fun h => hunsat ⟨x, h⟩
    have hc4 : p4 ≤ 1 / 2 + 2 * (1 - p2) :=
      constraintTest_soundness sys π x (1 - p2) hM hnotx
    have hprod_le : p1 * p2 * p3 * p4 ≤ p2 * p4 := by
      have h13 : p1 * p3 ≤ 1 := by nlinarith
      have h24 : 0 ≤ p2 * p4 := mul_nonneg hp2_0 hp4_0
      nlinarith
    by_cases hp2_low : p2 ≤ 1 / 2
    · nlinarith
    · push Not at hp2_low
      have : 1 - p2 * p4 = (1 - p2) + p2 * (1 - p4) := by ring
      nlinarith
  · have hc3 : p3 ≤ 3 / 4 + 2 * (1 - p1) + 2 * (1 - p2) :=
      tensorTest_soundness π x M (1 - p1) (1 - p2) hx hM hMeq
    have hprod_le : p1 * p2 * p3 * p4 ≤ p1 * p2 * p3 := by
      have h123 : 0 ≤ p1 * p2 * p3 := by positivity
      nlinarith
    by_cases hp1_low : p1 ≤ 7 / 8
    · have h23 : p2 * p3 ≤ 1 := by nlinarith
      nlinarith
    · push Not at hp1_low
      by_cases hp2_low : p2 ≤ 7 / 8
      · have h13 : p1 * p3 ≤ 1 := by nlinarith
        nlinarith
      · push Not at hp2_low
        have hdecomp : 1 - p1 * p2 * p3 = (1 - p1) + p1 * (1 - p2) + p1 * p2 * (1 - p3) := by ring
        have hp12 : 49 / 64 ≤ p1 * p2 := by nlinarith
        have h1 : 7 / 8 * (1 - p2) ≤ p1 * (1 - p2) :=
          mul_le_mul_of_nonneg_right (le_of_lt hp1_low) (by linarith)
        have h2 : 49 / 64 * (1 - p3) ≤ p1 * p2 * (1 - p3) :=
          mul_le_mul_of_nonneg_right hp12 (by linarith)
        linarith

/-- Corollary: the Hadamard PCP verifier rejects every proof of an unsatisfiable system with
probability at least `1 / 16` (`hadamardAcceptProb sys π ≤ 15 / 16`). -/
theorem hadamard_pcp_soundness_sixteenth {n : ℕ} (sys : QuadEqSystem n)
    (hunsat : ¬ sys.Satisfiable) (π : HadamardProof n) :
    hadamardAcceptProb sys π ≤ 15 / 16 :=
  le_trans (hadamard_pcp_soundness sys hunsat π) (by norm_num)

/-- Acceptance probability of the 4-query mixture Hadamard PCP verifier (chooses one of the
4 sub-tests uniformly at random, making at most 4 non-adaptive queries). -/
def hadamardMixtureAcceptProb {n : ℕ} (sys : QuadEqSystem n) (π : HadamardProof n) : ℚ :=
  (blrAcceptProb π.f + blrAcceptProb π.g + tensorTestProb π + constraintTestProb sys π) / 4

/-- Perfect completeness of the 4-query mixture Hadamard PCP verifier. -/
theorem hadamard_mixture_pcp_completeness {n : ℕ} (sys : QuadEqSystem n) (x : Fin n → ZMod 2)
    (hsat : sys.satisfiedBy x) :
    hadamardMixtureAcceptProb sys (honestHadamardProof x) = 1 := by
  unfold hadamardMixtureAcceptProb
  have hf : blrAcceptProb (honestHadamardProof x).f = 1 := blrAcceptProb_linearFunc x
  have hg : blrAcceptProb (honestHadamardProof x).g = 1 := blrAcceptProb_linearFunc (outerProd x x)
  rw [hf, hg, tensorTestProb_honest x, constraintTestProb_honest sys x hsat]
  norm_num

/-- Soundness of the 4-query mixture Hadamard PCP verifier: rejects with probability `≥ 1 / 32`. -/
theorem hadamard_mixture_pcp_soundness {n : ℕ} (sys : QuadEqSystem n)
    (hunsat : ¬ sys.Satisfiable) (π : HadamardProof n) :
    hadamardMixtureAcceptProb sys π ≤ 31 / 32 := by
  unfold hadamardMixtureAcceptProb
  set p1 := blrAcceptProb π.f
  set p2 := blrAcceptProb π.g
  set p3 := tensorTestProb π
  set p4 := constraintTestProb sys π
  have hp1_1 : p1 ≤ 1 := blrAcceptProb_le_one π.f
  have hp2_1 : p2 ≤ 1 := blrAcceptProb_le_one π.g
  have hp3_1 : p3 ≤ 1 := tensorTestProb_le_one π
  have hp4_1 : p4 ≤ 1 := constraintTestProb_le_one sys π
  obtain ⟨x, hx⟩ := blr_soundness π.f (1 - p1) (by ring_nf; exact le_rfl)
  obtain ⟨M, hM⟩ := blr_soundness π.g (1 - p2) (by ring_nf; exact le_rfl)
  by_cases hMeq : M = outerProd x x
  · subst hMeq
    have hnotx : ¬ sys.satisfiedBy x := fun h => hunsat ⟨x, h⟩
    have hc4 : p4 ≤ 1 / 2 + 2 * (1 - p2) :=
      constraintTest_soundness sys π x (1 - p2) hM hnotx
    linarith
  · have hc3 : p3 ≤ 3 / 4 + 2 * (1 - p1) + 2 * (1 - p2) :=
      tensorTest_soundness π x M (1 - p1) (1 - p2) hx hM hMeq
    linarith

end HadamardPCP

/-! ## Part 3: 2-CSP Graph Instances, Expander Mixing Lemma & Dinur's Gap Amplification -/

section ConstraintGraphs

/-- A 2-CSP constraint graph with vertex type `V`, alphabet `Alph`, and `numEdges` directed
constraints `(src e, dst e, pred e)`. Parallel edges and self-loops are permitted. -/
structure ConstraintGraph (V Alph : Type*) where
  numEdges : ℕ
  src : Fin numEdges → V
  dst : Fin numEdges → V
  pred : Fin numEdges → Alph → Alph → Bool

/-- Number of constraints violated by an assignment `σ : V → Alph`. -/
def unsatCount {V Alph : Type*} (G : ConstraintGraph V Alph) (σ : V → Alph) : ℕ :=
  (Finset.univ.filter (fun e : Fin G.numEdges =>
    G.pred e (σ (G.src e)) (σ (G.dst e)) = false)).card

/-- Exact fraction of constraints violated by `σ : V → Alph` (defined as `0` if `numEdges = 0`). -/
noncomputable def unsat {V Alph : Type*} (G : ConstraintGraph V Alph) (σ : V → Alph) : ℝ :=
  if G.numEdges = 0 then 0 else (unsatCount G σ : ℝ) / (G.numEdges : ℝ)

lemma unsat_nonneg {V Alph : Type*} (G : ConstraintGraph V Alph) (σ : V → Alph) :
    0 ≤ unsat G σ := by
  unfold unsat
  split_ifs
  · exact le_rfl
  · positivity

lemma unsat_le_one {V Alph : Type*} (G : ConstraintGraph V Alph) (σ : V → Alph) :
    unsat G σ ≤ 1 := by
  unfold unsat unsatCount
  split_ifs with h0
  · norm_num
  · have hpos : (0 : ℝ) < (G.numEdges : ℝ) := by positivity
    rw [div_le_one hpos]
    have hle :
        (Finset.univ.filter (fun e : Fin G.numEdges =>
          G.pred e (σ (G.src e)) (σ (G.dst e)) = false)).card ≤ G.numEdges := by
      calc
        (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin G.numEdges)).card :=
          Finset.card_filter_le _ _
        _ = G.numEdges := Fintype.card_fin G.numEdges
    exact_mod_cast hle

lemma unsat_eq_zero_iff {V Alph : Type*} (G : ConstraintGraph V Alph) (σ : V → Alph) :
    unsat G σ = 0 ↔ ∀ e : Fin G.numEdges, G.pred e (σ (G.src e)) (σ (G.dst e)) = true := by
  unfold unsat unsatCount
  by_cases h0 : G.numEdges = 0
  · simp only [h0, ↓reduceIte, true_iff]
    intro e
    exact Fin.elim0 (h0 ▸ e)
  · simp only [h0, ↓reduceIte]
    have hne : (G.numEdges : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
    rw [div_eq_zero_iff]
    simp only [hne, or_false, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
      Finset.mem_univ, forall_true_left, Bool.not_eq_false]

/-- Optimal unsatisfiability value `optUnsat(G) = min_{σ : V → Alph} unsat(G, σ)`. -/
noncomputable def optUnsat {V Alph : Type*} [Fintype V] [DecidableEq V] [Fintype Alph] [Nonempty Alph]
    (G : ConstraintGraph V Alph) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun σ : V → Alph => unsat G σ)

lemma optUnsat_le {V Alph : Type*} [Fintype V] [DecidableEq V] [Fintype Alph] [Nonempty Alph]
    (G : ConstraintGraph V Alph) (σ : V → Alph) :
    optUnsat G ≤ unsat G σ :=
  Finset.inf'_le (fun σ : V → Alph => unsat G σ) (Finset.mem_univ σ)

lemma le_optUnsat_iff {V Alph : Type*} [Fintype V] [DecidableEq V] [Fintype Alph] [Nonempty Alph]
    (G : ConstraintGraph V Alph) (c : ℝ) :
    c ≤ optUnsat G ↔ ∀ σ : V → Alph, c ≤ unsat G σ := by
  unfold optUnsat
  rw [Finset.le_inf'_iff]
  simp

lemma exists_optUnsat {V Alph : Type*} [Fintype V] [DecidableEq V] [Fintype Alph] [Nonempty Alph]
    (G : ConstraintGraph V Alph) :
    ∃ σ : V → Alph, unsat G σ = optUnsat G := by
  obtain ⟨σ, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun σ : V → Alph => unsat G σ)
    Finset.univ_nonempty
  refine ⟨σ, le_antisymm ?_ (optUnsat_le G σ)⟩
  rw [le_optUnsat_iff]
  intro τ
  exact hmin τ (Finset.mem_univ τ)

lemma optUnsat_nonneg {V Alph : Type*} [Fintype V] [DecidableEq V] [Fintype Alph] [Nonempty Alph]
    (G : ConstraintGraph V Alph) :
    0 ≤ optUnsat G := by
  rw [le_optUnsat_iff]
  exact fun σ => unsat_nonneg G σ

lemma optUnsat_eq_zero_iff {V Alph : Type*} [Fintype V] [DecidableEq V] [Fintype Alph] [Nonempty Alph]
    (G : ConstraintGraph V Alph) :
    optUnsat G = 0 ↔ ∃ σ : V → Alph, unsat G σ = 0 := by
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := exists_optUnsat G
    exact ⟨σ, hσ.trans h⟩
  · rintro ⟨σ, hσ⟩
    exact le_antisymm (hσ ▸ optUnsat_le G σ) (optUnsat_nonneg G)

/-- Construct a `ConstraintGraph` from any finite edge index type `E`. -/
noncomputable def ConstraintGraph.ofFintype {V Alph E : Type*} [Fintype E]
    (src dst : E → V) (pred : E → Alph → Alph → Bool) : ConstraintGraph V Alph :=
  let eqv := (Fintype.equivFin E).symm
  { numEdges := Fintype.card E
    src := fun i => src (eqv i)
    dst := fun i => dst (eqv i)
    pred := fun i => pred (eqv i) }

lemma unsat_ofFintype {V Alph E : Type*} [Fintype E]
    (src dst : E → V) (pred : E → Alph → Alph → Bool) (σ : V → Alph)
    (hcard : 0 < Fintype.card E) :
    unsat (ConstraintGraph.ofFintype src dst pred) σ =
      ((Finset.univ.filter (fun e : E => pred e (σ (src e)) (σ (dst e)) = false)).card : ℝ) /
        (Fintype.card E : ℝ) := by
  unfold unsat unsatCount ConstraintGraph.ofFintype
  dsimp only
  have hne : Fintype.card E ≠ 0 := Nat.ne_of_gt hcard
  simp only [hne, ↓reduceIte]
  congr 2
  let eqv := (Fintype.equivFin E).symm
  refine Finset.card_bij (fun i _ => eqv i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro i1 _ i2 _ heq
    exact eqv.injective heq
  · intro e he
    refine ⟨eqv.symm e, ?_, eqv.apply_symm_apply e⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    dsimp only [eqv]
    rw [Equiv.symm_symm, Equiv.symm_apply_apply]
    exact he

end ConstraintGraphs

/-! ### `d`-Regular Rotation-Map Graphs & Expander Mixing Lemma -/

section ExpanderMixing

/-- A `d`-regular undirected multigraph specified by an involutive rotation map
`rot : V × Fin d → V × Fin d` (the standard representation in expander theory and Dinur 2007). -/
structure RegularGraph (V : Type*) (d : ℕ) where
  rot : V × Fin d → V × Fin d
  rot_invol : ∀ p : V × Fin d, rot (rot p) = p

/-- The `i`-th neighbor of vertex `u` in `G`. -/
def RegularGraph.nbr {V : Type*} {d : ℕ} (G : RegularGraph V d) (u : V) (i : Fin d) : V :=
  (G.rot (u, i)).1

/-- The reverse port label at `G.nbr u i` pointing back to `u`. -/
def RegularGraph.revPort {V : Type*} {d : ℕ} (G : RegularGraph V d) (u : V) (i : Fin d) : Fin d :=
  (G.rot (u, i)).2

lemma RegularGraph.nbr_revPort {V : Type*} {d : ℕ} (G : RegularGraph V d) (u : V) (i : Fin d) :
    G.nbr (G.nbr u i) (G.revPort u i) = u := by
  unfold RegularGraph.nbr RegularGraph.revPort
  have h := G.rot_invol (u, i)
  exact congrArg Prod.fst h

lemma RegularGraph.revPort_revPort {V : Type*} {d : ℕ} (G : RegularGraph V d) (u : V) (i : Fin d) :
    G.revPort (G.nbr u i) (G.revPort u i) = i := by
  unfold RegularGraph.nbr RegularGraph.revPort
  have h := G.rot_invol (u, i)
  exact congrArg Prod.snd h

/-- The rotation map as an involutive equivalence on `V × Fin d`. -/
def RegularGraph.rotEquiv {V : Type*} {d : ℕ} (G : RegularGraph V d) :
    (V × Fin d) ≃ (V × Fin d) where
  toFun := G.rot
  invFun := G.rot
  left_inv := G.rot_invol
  right_inv := G.rot_invol

/-- Real inner product `⟪f, g⟫ = ∑ u, f u * g u` on `V → ℝ`. -/
def innerProd {V : Type*} [Fintype V] (f g : V → ℝ) : ℝ :=
  ∑ u : V, f u * g u

/-- Squared Euclidean norm `‖f‖² = ∑ u, (f u)²` on `V → ℝ`. -/
def normSq {V : Type*} [Fintype V] (f : V → ℝ) : ℝ :=
  ∑ u : V, (f u) ^ 2

lemma normSq_nonneg {V : Type*} [Fintype V] (f : V → ℝ) : 0 ≤ normSq f :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- Adjacency operator `(A f)(u) = ∑ i : Fin d, f (G.nbr u i)` on `V → ℝ`. -/
def adjOp {V : Type*} {d : ℕ} (G : RegularGraph V d) (f : V → ℝ) (u : V) : ℝ :=
  ∑ i : Fin d, f (G.nbr u i)

lemma adjOp_const {V : Type*} {d : ℕ} (G : RegularGraph V d) (c : ℝ) (u : V) :
    adjOp G (fun _ => c) u = (d : ℝ) * c := by
  simp [adjOp]

lemma adjOp_add {V : Type*} {d : ℕ} (G : RegularGraph V d) (f g : V → ℝ) (u : V) :
    adjOp G (fun x => f x + g x) u = adjOp G f u + adjOp G g u := by
  simp [adjOp, Finset.sum_add_distrib]

lemma adjOp_sub {V : Type*} {d : ℕ} (G : RegularGraph V d) (f g : V → ℝ) (u : V) :
    adjOp G (fun x => f x - g x) u = adjOp G f u - adjOp G g u := by
  simp [adjOp, Finset.sum_sub_distrib]

/-- Self-adjointness of `adjOp G`: `⟪f, A g⟫ = ⟪A f, g⟫`. -/
lemma adjOp_symm {V : Type*} [Fintype V] {d : ℕ} (G : RegularGraph V d) (f g : V → ℝ) :
    innerProd f (adjOp G g) = innerProd (adjOp G f) g := by
  unfold innerProd adjOp RegularGraph.nbr
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv G.rotEquiv _ _ (fun p => ?_)
  change f p.1 * g (G.rot p).1 = f (G.rot (G.rot p)).1 * g (G.rot p).1
  rw [G.rot_invol p]

/-- Stationarity / regularity sum identity: `∑ u, (A f)(u) = d * ∑ u, f u`. -/
lemma sum_adjOp {V : Type*} [Fintype V] {d : ℕ} (G : RegularGraph V d) (f : V → ℝ) :
    ∑ u : V, adjOp G f u = (d : ℝ) * ∑ u : V, f u := by
  have h := adjOp_symm G (fun _ => (1 : ℝ)) f
  unfold innerProd at h
  simp only [one_mul, adjOp_const, mul_one, ← Finset.mul_sum] at h
  exact h

/-- `k`-fold composition of the adjacency operator `A^k f`. -/
def adjOpIter {V : Type*} {d : ℕ} (G : RegularGraph V d) : ℕ → (V → ℝ) → (V → ℝ)
  | 0, f => f
  | k + 1, f => adjOp G (adjOpIter G k f)

lemma adjOpIter_const {V : Type*} {d : ℕ} (G : RegularGraph V d) (k : ℕ) (c : ℝ) (u : V) :
    adjOpIter G k (fun _ => c) u = (d : ℝ) ^ k * c := by
  induction k generalizing u with
  | zero => simp [adjOpIter]
  | succ k ih =>
    simp only [adjOpIter, adjOp]
    have hrew : ∀ i : Fin d, adjOpIter G k (fun _ => c) (G.nbr u i) = (d : ℝ) ^ k * c :=
      fun i => ih (G.nbr u i)
    simp_rw [hrew, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

lemma adjOpIter_add {V : Type*} {d : ℕ} (G : RegularGraph V d) (k : ℕ) (f g : V → ℝ) (u : V) :
    adjOpIter G k (fun x => f x + g x) u = adjOpIter G k f u + adjOpIter G k g u := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    simp only [adjOpIter, adjOp]
    have hrew : ∀ i : Fin d,
        adjOpIter G k (fun x => f x + g x) (G.nbr u i) =
          adjOpIter G k f (G.nbr u i) + adjOpIter G k g (G.nbr u i) :=
      fun i => ih (G.nbr u i)
    simp_rw [hrew, Finset.sum_add_distrib]

lemma sum_adjOpIter {V : Type*} [Fintype V] {d : ℕ} (G : RegularGraph V d) (k : ℕ) (f : V → ℝ) :
    ∑ u : V, adjOpIter G k f u = (d : ℝ) ^ k * ∑ u : V, f u := by
  induction k with
  | zero => simp [adjOpIter]
  | succ k ih =>
    simp only [adjOpIter]
    rw [sum_adjOp, ih]
    ring

/-- Spectral expansion bound `λ(G) ≤ lam`: on the subspace `𝟏^⊥` of zero-sum functions,
the adjacency operator has operator norm at most `lam` (i.e., `‖A f‖² ≤ lam² ‖f‖²`). -/
def HasSpectralExpansion {V : Type*} [Fintype V] {d : ℕ}
    (G : RegularGraph V d) (lam : ℝ) : Prop :=
  0 ≤ lam ∧ ∀ f : V → ℝ, (∑ u : V, f u) = 0 → normSq (adjOp G f) ≤ lam ^ 2 * normSq f

lemma normSq_adjOpIter_le {V : Type*} [Fintype V] {d : ℕ}
    (G : RegularGraph V d) (lam : ℝ) (hexp : HasSpectralExpansion G lam)
    (k : ℕ) (f : V → ℝ) (hf : ∑ u : V, f u = 0) :
    normSq (adjOpIter G k f) ≤ (lam ^ k) ^ 2 * normSq f := by
  induction k with
  | zero => simp [adjOpIter]
  | succ k ih =>
    simp only [adjOpIter]
    have hsum0 : ∑ u : V, adjOpIter G k f u = 0 := by
      rw [sum_adjOpIter, hf, mul_zero]
    have hstep := hexp.2 (adjOpIter G k f) hsum0
    have hmul : lam ^ 2 * normSq (adjOpIter G k f) ≤ lam ^ 2 * ((lam ^ k) ^ 2 * normSq f) :=
      mul_le_mul_of_nonneg_left ih (sq_nonneg lam)
    refine le_trans hstep (le_trans hmul ?_)
    have heq : lam ^ 2 * ((lam ^ k) ^ 2 * normSq f) = (lam ^ (k + 1)) ^ 2 * normSq f := by ring
    exact le_of_eq heq

/-- Cauchy–Schwarz spectral bound on `𝟏^⊥` for any power `A^k`:
`|⟪f, A^k g⟫| ≤ lam^k * √(‖f‖² * ‖g‖²)`. -/
lemma abs_innerProd_adjOpIter_le {V : Type*} [Fintype V] {d : ℕ}
    (G : RegularGraph V d) (lam : ℝ) (hexp : HasSpectralExpansion G lam)
    (k : ℕ) (f g : V → ℝ) (hg : ∑ u : V, g u = 0) :
    |innerProd f (adjOpIter G k g)| ≤ lam ^ k * Real.sqrt (normSq f * normSq g) := by
  have hcs : (innerProd f (adjOpIter G k g)) ^ 2 ≤ normSq f * normSq (adjOpIter G k g) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f (adjOpIter G k g)
  have hiter := normSq_adjOpIter_le G lam hexp k g hg
  have hsq :
      (innerProd f (adjOpIter G k g)) ^ 2 ≤ (lam ^ k * Real.sqrt (normSq f * normSq g)) ^ 2 := by
    have hnonneg : 0 ≤ normSq f * normSq g := mul_nonneg (normSq_nonneg f) (normSq_nonneg g)
    rw [mul_pow, Real.sq_sqrt hnonneg]
    calc
      (innerProd f (adjOpIter G k g)) ^ 2
          ≤ normSq f * normSq (adjOpIter G k g) := hcs
      _ ≤ normSq f * ((lam ^ k) ^ 2 * normSq g) :=
            mul_le_mul_of_nonneg_left hiter (normSq_nonneg f)
      _ = (lam ^ k) ^ 2 * (normSq f * normSq g) := by ring
  have hrhs_nonneg : 0 ≤ lam ^ k * Real.sqrt (normSq f * normSq g) :=
    mul_nonneg (pow_nonneg hexp.1 k) (Real.sqrt_nonneg _)
  have habs : |innerProd f (adjOpIter G k g)| ≤ |lam ^ k * Real.sqrt (normSq f * normSq g)| :=
    sq_le_sq.mp hsq
  rwa [abs_of_nonneg hrhs_nonneg] at habs

/-- Number of directed edges in `G` from vertex subset `S` to vertex subset `T`. -/
def edgeCount {V : Type*} [DecidableEq V] {d : ℕ} (G : RegularGraph V d) (S T : Finset V) : ℕ :=
  ∑ u ∈ S, (Finset.univ.filter (fun i : Fin d => G.nbr u i ∈ T)).card

/-- Real indicator function `1_S : V → ℝ`. -/
def indReal {V : Type*} [DecidableEq V] (S : Finset V) (u : V) : ℝ :=
  if u ∈ S then 1 else 0

lemma edgeCount_eq_innerProd {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : RegularGraph V d) (S T : Finset V) :
    (edgeCount G S T : ℝ) = innerProd (indReal S) (adjOp G (indReal T)) := by
  unfold edgeCount innerProd adjOp indReal
  push_cast
  have h1 : ∀ u : V,
      ((Finset.univ.filter (fun i : Fin d => G.nbr u i ∈ T)).card : ℝ) =
        ∑ i : Fin d, if G.nbr u i ∈ T then (1 : ℝ) else 0 := by
    intro u
    rw [Finset.sum_boole]
  simp_rw [h1]
  have h2 :
      ∑ u : V, (if u ∈ S then (1 : ℝ) else 0) * ∑ i : Fin d, (if G.nbr u i ∈ T then 1 else 0) =
      ∑ u ∈ S, ∑ i : Fin d, (if G.nbr u i ∈ T then (1 : ℝ) else 0) := by
    have hite : ∀ u : V,
        (if u ∈ S then (1 : ℝ) else 0) * ∑ i : Fin d, (if G.nbr u i ∈ T then 1 else 0) =
        if u ∈ S then ∑ i : Fin d, (if G.nbr u i ∈ T then (1 : ℝ) else 0) else 0 := by
      intro u
      split_ifs <;> ring
    simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
  exact h2.symm

lemma normSq_centered_le {V : Type*} [Fintype V] [Nonempty V] (f : V → ℝ) (B : ℝ)
    (h0 : ∀ u, 0 ≤ f u) (hB : ∀ u, f u ≤ B) :
    let μ := (∑ u : V, f u) / (Fintype.card V : ℝ)
    normSq (fun u => f u - μ) ≤ B * ∑ u : V, f u := by
  intro μ
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hexpand :
      normSq (fun u => f u - μ) =
        (∑ u : V, (f u) ^ 2) - (Fintype.card V : ℝ) * μ ^ 2 := by
    unfold normSq
    have hsub : ∀ u : V, (f u - μ) ^ 2 = (f u) ^ 2 - 2 * μ * f u + μ ^ 2 := fun u => by ring
    simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hsumf : ∑ u : V, f u = (Fintype.card V : ℝ) * μ := by
      dsimp only [μ]
      field_simp [hn_ne]
    rw [hsumf]
    ring
  rw [hexpand]
  have hsq_le : ∑ u : V, (f u) ^ 2 ≤ B * ∑ u : V, f u := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun u _ => ?_)
    have : (f u) ^ 2 = f u * f u := sq _
    rw [this]
    exact mul_le_mul_of_nonneg_right (hB u) (h0 u)
  have hnonneg : 0 ≤ (Fintype.card V : ℝ) * μ ^ 2 := by positivity
  linarith

/-- **Expander Mixing Lemma** (exact spectral form on `d`-regular graphs):
For any `d`-regular graph `G` with spectral expansion `λ` and any vertex subsets `S, T`,
`|e(S, T) - (d / |V|) * |S| * |T|| ≤ λ * √(|S| * |T|)`. -/
theorem expander_mixing_lemma {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {d : ℕ}
    (G : RegularGraph V d) (lam : ℝ) (hexp : HasSpectralExpansion G lam)
    (S T : Finset V) :
    |(edgeCount G S T : ℝ) -
      ((d : ℝ) / (Fintype.card V : ℝ)) * (S.card : ℝ) * (T.card : ℝ)| ≤
      lam * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := ne_of_gt hn_pos
  set α := (S.card : ℝ) / (Fintype.card V : ℝ)
  set β := (T.card : ℝ) / (Fintype.card V : ℝ)
  let fS : V → ℝ := fun u => indReal S u - α
  let fT : V → ℝ := fun u => indReal T u - β
  have hsumS : ∑ u : V, indReal S u = (S.card : ℝ) := by
    unfold indReal
    rw [Finset.sum_boole]
    have hfilt : Finset.univ.filter (fun u : V => u ∈ S) = S := by ext u; simp
    rw [hfilt]
  have hsumT : ∑ u : V, indReal T u = (T.card : ℝ) := by
    unfold indReal
    rw [Finset.sum_boole]
    have hfilt : Finset.univ.filter (fun u : V => u ∈ T) = T := by ext u; simp
    rw [hfilt]
  have hfS0 : ∑ u : V, fS u = 0 := by
    simp only [fS, Finset.sum_sub_distrib, hsumS, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp only [α]
    field_simp [hn_ne]
    ring
  have hfT0 : ∑ u : V, fT u = 0 := by
    simp only [fT, Finset.sum_sub_distrib, hsumT, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp only [β]
    field_simp [hn_ne]
    ring
  have hdiff :
      (edgeCount G S T : ℝ) - ((d : ℝ) / (Fintype.card V : ℝ)) * (S.card : ℝ) * (T.card : ℝ) =
        innerProd fS (adjOpIter G 1 fT) := by
    rw [edgeCount_eq_innerProd]
    have h1T : indReal T = fun u => β + fT u := by ext u; simp [fT]
    have h1S : indReal S = fun u => α + fS u := by ext u; simp [fS]
    change innerProd (indReal S) (adjOp G (indReal T)) -
        ((d : ℝ) / (Fintype.card V : ℝ)) * (S.card : ℝ) * (T.card : ℝ) =
      innerProd fS (adjOp G fT)
    have hA1T : ∀ u : V, adjOp G (indReal T) u = (d : ℝ) * β + adjOp G fT u := by
      intro u
      rw [h1T, adjOp_add, adjOp_const]
    have hexp1 :
        innerProd (indReal S) (adjOp G (indReal T)) =
          (d : ℝ) * β * (S.card : ℝ) + α * ∑ u : V, adjOp G fT u + innerProd fS (adjOp G fT) := by
      unfold innerProd
      have hterm : ∀ u : V,
          indReal S u * adjOp G (indReal T) u =
            (d : ℝ) * β * indReal S u + α * adjOp G fT u + fS u * adjOp G fT u := by
        intro u
        rw [hA1T u]
        have hS : indReal S u = α + fS u := by simp [fS]
        conv_lhs => rw [hS]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsumS]
    rw [hexp1, sum_adjOp G fT, hfT0, mul_zero, mul_zero, add_zero]
    dsimp only [β]
    field_simp [hn_ne]
    ring
  rw [hdiff]
  have hspec := abs_innerProd_adjOpIter_le G lam hexp 1 fS fT hfT0
  rw [pow_one] at hspec
  refine le_trans hspec ?_
  refine mul_le_mul_of_nonneg_left ?_ hexp.1
  refine Real.sqrt_le_sqrt ?_
  have hnS : normSq fS ≤ (S.card : ℝ) := by
    have h := normSq_centered_le (indReal S) 1
      (fun u => by unfold indReal; split_ifs <;> norm_num)
      (fun u => by unfold indReal; split_ifs <;> norm_num)
    simpa [hsumS, α, fS] using h
  have hnT : normSq fT ≤ (T.card : ℝ) := by
    have h := normSq_centered_le (indReal T) 1
      (fun u => by unfold indReal; split_ifs <;> norm_num)
      (fun u => by unfold indReal; split_ifs <;> norm_num)
    simpa [hsumT, β, fT] using h
  exact mul_le_mul hnS hnT (normSq_nonneg fT) (Nat.cast_nonneg _)

/-- Concrete expander instantiation: the `n`-regular complete graph (with self-loops) on `Fin n`
has exact spectral expansion `λ = 0`. -/
def completeRegularGraph (n : ℕ) : RegularGraph (Fin n) n where
  rot := fun p => (p.2, p.1)
  rot_invol := fun _ => rfl

theorem completeRegularGraph_spectralExpansion (n : ℕ) :
    HasSpectralExpansion (completeRegularGraph n) 0 := by
  refine ⟨le_rfl, fun f hf => ?_⟩
  have hzero : ∀ u : Fin n, adjOp (completeRegularGraph n) f u = 0 := by
    intro u
    unfold adjOp RegularGraph.nbr completeRegularGraph
    exact hf
  unfold normSq
  simp [hzero]

end ExpanderMixing

/-! ### Walks, Walk Reversal, and Expander Second-Moment Hitting Lemma -/

section WalkAnalysis

/-- Endpoint of an `L`-step walk `w : Fin L → Fin d` starting at `u`. -/
def walkEnd {V : Type*} {d : ℕ} (G : RegularGraph V d) :
    {L : ℕ} → V → (Fin L → Fin d) → V
  | 0, u, _ => u
  | _ + 1, u, w => walkEnd G (G.nbr u (w 0)) (fun j => w j.succ)

/-- Append a single step `i : Fin d` to the end of an `L`-step walk. -/
def snocWalk {d L : ℕ} (w : Fin L → Fin d) (i : Fin d) : Fin (L + 1) → Fin d :=
  fun j => if h : j.1 < L then w ⟨j.1, h⟩ else i

lemma walkEnd_snoc {V : Type*} {d : ℕ} (G : RegularGraph V d) :
    ∀ {L : ℕ} (u : V) (w : Fin L → Fin d) (i : Fin d),
      walkEnd G u (snocWalk w i) = G.nbr (walkEnd G u w) i
  | 0, u, _, i => by
    simp [walkEnd, snocWalk]
  | L + 1, u, w, i => by
    have h0 : snocWalk w i 0 = w 0 := by simp [snocWalk]
    have htail : (fun j : Fin (L + 1) => snocWalk w i j.succ) =
        snocWalk (fun j : Fin L => w j.succ) i := by
      ext j
      simp only [snocWalk, Fin.val_succ, Nat.add_lt_add_iff_right]
      split_ifs <;> rfl
    calc
      walkEnd G u (snocWalk w i)
          = walkEnd G (G.nbr u (snocWalk w i 0)) (fun j => snocWalk w i j.succ) := rfl
      _ = walkEnd G (G.nbr u (w 0)) (snocWalk (fun j => w j.succ) i) := by rw [h0, htail]
      _ = G.nbr (walkEnd G (G.nbr u (w 0)) (fun j => w j.succ)) i :=
            walkEnd_snoc G (G.nbr u (w 0)) (fun j => w j.succ) i
      _ = G.nbr (walkEnd G u w) i := rfl

/-- Canonical reverse of a walk `w : Fin L → Fin d` starting at `u`: traverses the exact same
edges in reverse order, starting at `walkEnd G u w` and ending at `u`. -/
def revWalk {V : Type*} {d : ℕ} (G : RegularGraph V d) :
    {L : ℕ} → V → (Fin L → Fin d) → (Fin L → Fin d)
  | 0, _, _ => Fin.elim0
  | _ + 1, u, w =>
      snocWalk (revWalk G (G.nbr u (w 0)) (fun j => w j.succ)) (G.revPort u (w 0))

lemma walkEnd_revWalk {V : Type*} {d : ℕ} (G : RegularGraph V d) :
    ∀ {L : ℕ} (u : V) (w : Fin L → Fin d),
      walkEnd G (walkEnd G u w) (revWalk G u w) = u
  | 0, u, _ => rfl
  | _ + 1, u, w => by
    calc
      walkEnd G (walkEnd G u w) (revWalk G u w)
          = walkEnd G (walkEnd G (G.nbr u (w 0)) (fun j => w j.succ))
              (snocWalk (revWalk G (G.nbr u (w 0)) (fun j => w j.succ)) (G.revPort u (w 0))) := rfl
      _ = G.nbr (walkEnd G (walkEnd G (G.nbr u (w 0)) (fun j => w j.succ))
              (revWalk G (G.nbr u (w 0)) (fun j => w j.succ))) (G.revPort u (w 0)) :=
            walkEnd_snoc G _ _ _
      _ = G.nbr (G.nbr u (w 0)) (G.revPort u (w 0)) := by rw [walkEnd_revWalk]
      _ = u := G.nbr_revPort u (w 0)

lemma revWalk_snoc {V : Type*} {d : ℕ} (G : RegularGraph V d) :
    ∀ {L : ℕ} (u : V) (w : Fin L → Fin d) (i : Fin d),
      revWalk G u (snocWalk w i) = Fin.cons (G.revPort (walkEnd G u w) i) (revWalk G u w)
  | 0, u, w, i => by
    ext j
    fin_cases j
    simp [revWalk, snocWalk, walkEnd]
  | L + 1, u, w, i => by
    have h0 : snocWalk w i 0 = w 0 := by simp [snocWalk]
    have htail : (fun j : Fin (L + 1) => snocWalk w i j.succ) =
        snocWalk (fun j : Fin L => w j.succ) i := by
      ext j
      simp only [snocWalk, Fin.val_succ, Nat.add_lt_add_iff_right]
      split_ifs <;> rfl
    calc
      revWalk G u (snocWalk w i)
          = snocWalk (revWalk G (G.nbr u (snocWalk w i 0)) (fun j => snocWalk w i j.succ))
              (G.revPort u (snocWalk w i 0)) := rfl
      _ = snocWalk (revWalk G (G.nbr u (w 0)) (snocWalk (fun j => w j.succ) i))
              (G.revPort u (w 0)) := by rw [h0, htail]
      _ = snocWalk (Fin.cons (G.revPort (walkEnd G (G.nbr u (w 0)) (fun j => w j.succ)) i)
              (revWalk G (G.nbr u (w 0)) (fun j => w j.succ))) (G.revPort u (w 0)) := by
            rw [revWalk_snoc G (G.nbr u (w 0)) (fun j => w j.succ) i]
      _ = Fin.cons (G.revPort (walkEnd G u w) i) (revWalk G u w) := by
            ext j
            refine Fin.cases ?_ ?_ j
            · simp [snocWalk, walkEnd]
            · intro k
              simp only [snocWalk, revWalk, Fin.val_succ, Nat.add_lt_add_iff_right, Fin.cons_succ]
              split_ifs <;> rfl

lemma revWalk_revWalk {V : Type*} {d : ℕ} (G : RegularGraph V d) :
    ∀ {L : ℕ} (u : V) (w : Fin L → Fin d),
      revWalk G (walkEnd G u w) (revWalk G u w) = w
  | 0, _, w => funext (fun j => Fin.elim0 j)
  | _ + 1, u, w => by
    calc
      revWalk G (walkEnd G u w) (revWalk G u w)
          = revWalk G (walkEnd G (G.nbr u (w 0)) (fun j => w j.succ))
              (snocWalk (revWalk G (G.nbr u (w 0)) (fun j => w j.succ)) (G.revPort u (w 0))) := rfl
      _ = Fin.cons
            (G.revPort (walkEnd G (walkEnd G (G.nbr u (w 0)) (fun j => w j.succ))
              (revWalk G (G.nbr u (w 0)) (fun j => w j.succ))) (G.revPort u (w 0)))
            (revWalk G (walkEnd G (G.nbr u (w 0)) (fun j => w j.succ))
              (revWalk G (G.nbr u (w 0)) (fun j => w j.succ))) :=
            revWalk_snoc G _ _ _
      _ = Fin.cons (G.revPort (G.nbr u (w 0)) (G.revPort u (w 0))) (fun j => w j.succ) := by
            rw [walkEnd_revWalk, revWalk_revWalk]
      _ = Fin.cons (w 0) (fun j => w j.succ) := by rw [G.revPort_revPort]
      _ = w := by ext j; refine Fin.cases rfl (fun _ => rfl) j

/-- Length-`k` prefix of a walk `w : Fin L → Fin d` (for `k ≤ L`). -/
def walkPrefix {d L : ℕ} (w : Fin L → Fin d) (k : ℕ) (hk : k ≤ L) : Fin k → Fin d :=
  fun j => w ⟨j.1, lt_of_lt_of_le j.2 hk⟩

/-- The `k`-th vertex along walk `w : Fin L → Fin d` starting at `u` (for `k ≤ L`). -/
def walkVertex {V : Type*} {d L : ℕ} (G : RegularGraph V d)
    (u : V) (w : Fin L → Fin d) (k : ℕ) (hk : k ≤ L) : V :=
  walkEnd G u (walkPrefix w k hk)

lemma walkVertex_zero {V : Type*} {d L : ℕ} (G : RegularGraph V d)
    (u : V) (w : Fin L → Fin d) :
    walkVertex G u w 0 (Nat.zero_le L) = u := rfl

lemma walkVertex_succ {V : Type*} {d L : ℕ} (G : RegularGraph V d)
    (u : V) (w : Fin L → Fin d) (k : ℕ) (hk : k < L) :
    walkVertex G u w (k + 1) hk = G.nbr (walkVertex G u w k (Nat.le_of_lt hk)) (w ⟨k, hk⟩) := by
  unfold walkVertex
  have hsnoc : walkPrefix w (k + 1) hk = snocWalk (walkPrefix w k (Nat.le_of_lt hk)) (w ⟨k, hk⟩) := by
    funext j
    unfold walkPrefix snocWalk
    split_ifs with hj
    · rfl
    · have hjk : (⟨j.1, lt_of_lt_of_le j.2 hk⟩ : Fin L) = ⟨k, hk⟩ := by
        apply Fin.ext
        dsimp only
        have := j.2
        omega
      rw [hjk]
  rw [hsnoc, walkEnd_snoc]

/-- Concatenate a length-`r1` walk `p1`, a single step `i`, and a length-`r2` walk `q2`
into a walk of length `r1 + 1 + r2`. -/
def joinWalk {d : ℕ} {r1 r2 : ℕ} (p1 : Fin r1 → Fin d) (i : Fin d) (q2 : Fin r2 → Fin d) :
    Fin (r1 + 1 + r2) → Fin d :=
  fun j =>
    if h1 : j.1 < r1 then p1 ⟨j.1, h1⟩
    else if h2 : j.1 = r1 then i
    else q2 ⟨j.1 - (r1 + 1), by omega⟩

lemma walkPrefix_joinWalk {d r1 r2 : ℕ}
    (p1 : Fin r1 → Fin d) (i : Fin d) (q2 : Fin r2 → Fin d) (h : r1 ≤ r1 + 1 + r2) :
    walkPrefix (joinWalk p1 i q2) r1 h = p1 := by
  funext j
  simp [walkPrefix, joinWalk, j.2]

lemma joinWalk_mid {d r1 r2 : ℕ}
    (p1 : Fin r1 → Fin d) (i : Fin d) (q2 : Fin r2 → Fin d) (h : r1 < r1 + 1 + r2) :
    joinWalk p1 i q2 ⟨r1, h⟩ = i := by
  simp [joinWalk]

lemma walkEnd_cast {V : Type*} {d : ℕ} (G : RegularGraph V d)
    {L1 L2 : ℕ} (hL : L1 = L2) (v : V) (w1 : Fin L1 → Fin d) (w2 : Fin L2 → Fin d)
    (hw : ∀ j : Fin L1, w1 j = w2 ⟨j.1, by omega⟩) :
    walkEnd G v w1 = walkEnd G v w2 := by
  subst hL
  congr 1
  exact funext hw

lemma finCons_val {d L : ℕ} (a : Fin d) (w : Fin L → Fin d) (k : ℕ) (hk : k + 1 < L + 1) :
    (Fin.cons a w : Fin (L + 1) → Fin d) ⟨k + 1, hk⟩ = w ⟨k, Nat.lt_of_succ_lt_succ hk⟩ :=
  Fin.cons_succ (α := fun _ => Fin d) a w ⟨k, Nat.lt_of_succ_lt_succ hk⟩

lemma walkEnd_joinWalk {V : Type*} {d : ℕ} (G : RegularGraph V d) :
    ∀ {r1 r2 : ℕ} (u : V) (p1 : Fin r1 → Fin d) (i : Fin d) (q2 : Fin r2 → Fin d),
      walkEnd G u (joinWalk p1 i q2) = walkEnd G (G.nbr (walkEnd G u p1) i) q2
  | 0, r2, u, p1, i, q2 => by
    have hrew := walkEnd_cast G (L1 := 0 + 1 + r2) (L2 := r2 + 1) (by omega) u
      (joinWalk p1 i q2) (Fin.cons i q2) (fun j => by
        by_cases hj : j.1 = 0
        · have h0 : (⟨j.1, by omega⟩ : Fin (r2 + 1)) = 0 := Fin.ext hj
          rw [h0, Fin.cons_zero]
          simp [joinWalk, hj]
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj
          have hk' : (⟨j.1, by omega⟩ : Fin (r2 + 1)) = ⟨k + 1, by omega⟩ := Fin.ext hk
          rw [hk', finCons_val]
          simp [joinWalk, hk])
    rw [hrew]
    rfl
  | r1 + 1, r2, u, p1, i, q2 => by
    have hstep := walkEnd_cast G (L1 := r1 + 1 + 1 + r2) (L2 := (r1 + 1 + r2) + 1) (by omega) u
      (joinWalk p1 i q2) (Fin.cons (p1 0) (joinWalk (fun j : Fin r1 => p1 j.succ) i q2))
      (fun j => by
        by_cases hj : j.1 = 0
        · have h0 : (⟨j.1, by omega⟩ : Fin ((r1 + 1 + r2) + 1)) = 0 := Fin.ext hj
          rw [h0, Fin.cons_zero]
          simp [joinWalk, hj]
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj
          have hk' : (⟨j.1, by omega⟩ : Fin ((r1 + 1 + r2) + 1)) = ⟨k + 1, by omega⟩ := Fin.ext hk
          rw [hk', finCons_val]
          by_cases hlt : k < r1
          · have hlt' : k.succ < r1 + 1 := by omega
            simp [joinWalk, hk, hlt, hlt']
          · by_cases heq : k = r1
            · simp [joinWalk, hk, heq]
            · have hlt' : ¬ k.succ < r1 + 1 := by omega
              have heq' : ¬ k.succ = r1 + 1 := by omega
              simp only [joinWalk, hk, hlt, heq, hlt', heq', ↓reduceDIte]
              congr 1
              exact Fin.ext (by change k.succ - (r1 + 1 + 1) = k - (r1 + 1); omega))
    rw [hstep]
    exact walkEnd_joinWalk G (G.nbr u (p1 0)) (fun j => p1 j.succ) i q2

lemma revWalk_cast {V : Type*} {d : ℕ} (G : RegularGraph V d)
    {L1 L2 : ℕ} (hL : L1 = L2) (u : V) (w1 : Fin L1 → Fin d) (w2 : Fin L2 → Fin d)
    (hw : ∀ j : Fin L1, w1 j = w2 ⟨j.1, by omega⟩) :
    ∀ j : Fin L1, revWalk G u w1 j = revWalk G u w2 ⟨j.1, by omega⟩ := by
  subst hL
  have h : w1 = w2 := funext hw
  subst h
  intro j
  rfl

lemma walkPrefix_revWalk_joinWalk {V : Type*} {d : ℕ} (G : RegularGraph V d) :
    ∀ {r1 r2 : ℕ} (u : V) (p1 : Fin r1 → Fin d) (i : Fin d) (q2 : Fin r2 → Fin d)
      (h : r2 ≤ r1 + 1 + r2),
      walkPrefix (revWalk G u (joinWalk p1 i q2)) r2 h =
        revWalk G (G.nbr (walkEnd G u p1) i) q2
  | 0, r2, u, p1, i, q2, h => by
    funext j
    unfold walkPrefix
    have hrc := revWalk_cast G (L1 := 0 + 1 + r2) (L2 := r2 + 1) (by omega) u
      (joinWalk p1 i q2) (Fin.cons i q2) (fun m => by
        by_cases hm : m.1 = 0
        · have h0 : (⟨m.1, by omega⟩ : Fin (r2 + 1)) = 0 := Fin.ext hm
          rw [h0, Fin.cons_zero]
          simp [joinWalk, hm]
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm
          have hk' : (⟨m.1, by omega⟩ : Fin (r2 + 1)) = ⟨k + 1, by omega⟩ := Fin.ext hk
          rw [hk', finCons_val]
          simp [joinWalk, hk])
      ⟨j.1, lt_of_lt_of_le j.2 h⟩
    rw [hrc]
    simp [revWalk, snocWalk, walkEnd, j.2]
  | r1 + 1, r2, u, p1, i, q2, h => by
    funext j
    unfold walkPrefix
    have hrc := revWalk_cast G (L1 := r1 + 1 + 1 + r2) (L2 := (r1 + 1 + r2) + 1) (by omega) u
      (joinWalk p1 i q2) (Fin.cons (p1 0) (joinWalk (fun m : Fin r1 => p1 m.succ) i q2))
      (fun m => by
        by_cases hm : m.1 = 0
        · have h0 : (⟨m.1, by omega⟩ : Fin ((r1 + 1 + r2) + 1)) = 0 := Fin.ext hm
          rw [h0, Fin.cons_zero]
          simp [joinWalk, hm]
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm
          have hk' : (⟨m.1, by omega⟩ : Fin ((r1 + 1 + r2) + 1)) = ⟨k + 1, by omega⟩ := Fin.ext hk
          rw [hk', finCons_val]
          by_cases hlt : k < r1
          · have hlt' : k.succ < r1 + 1 := by omega
            simp [joinWalk, hk, hlt, hlt']
          · by_cases heq : k = r1
            · simp [joinWalk, hk, heq]
            · have hlt' : ¬ k.succ < r1 + 1 := by omega
              have heq' : ¬ k.succ = r1 + 1 := by omega
              simp only [joinWalk, hk, hlt, heq, hlt', heq', ↓reduceDIte]
              congr 1
              exact Fin.ext (by change k.succ - (r1 + 1 + 1) = k - (r1 + 1); omega))
      ⟨j.1, lt_of_lt_of_le j.2 h⟩
    rw [hrc]
    change snocWalk (revWalk G (G.nbr u (p1 0)) (joinWalk (fun m : Fin r1 => p1 m.succ) i q2))
        (G.revPort u (p1 0)) ⟨j.1, by omega⟩ =
      revWalk G (G.nbr (walkEnd G (G.nbr u (p1 0)) (fun m : Fin r1 => p1 m.succ)) i) q2 j
    unfold snocWalk
    have hjlt : j.1 < r1 + 1 + r2 := by omega
    simp only [hjlt, ↓reduceDIte]
    exact congrFun (walkPrefix_revWalk_joinWalk G (G.nbr u (p1 0))
      (fun m : Fin r1 => p1 m.succ) i q2 (by omega)) j

/-- Prefix-suffix characterization of a walk of length `L = r1 + 1 + r2`:
the vertex at step `r1 + 1` is reached from `walkEnd G u w` by taking the length-`r2` prefix
of `revWalk G u w`. -/
lemma walkEnd_prefix_revWalk {V : Type*} {d L : ℕ} (G : RegularGraph V d)
    (u : V) (w : Fin L → Fin d) (k : ℕ) (hk : k < L) :
    walkEnd G (walkEnd G u w) (walkPrefix (revWalk G u w) (L - 1 - k) (by omega)) =
      walkVertex G u w (k + 1) hk := by
  let p1 : Fin k → Fin d := walkPrefix w k (Nat.le_of_lt hk)
  let i : Fin d := w ⟨k, hk⟩
  let q2 : Fin (L - 1 - k) → Fin d := fun j => w ⟨k + 1 + j.1, by omega⟩
  have hL : L = k + 1 + (L - 1 - k) := by omega
  have hw_eq : ∀ j : Fin L, w j = joinWalk p1 i q2 ⟨j.1, by omega⟩ := by
    intro j
    unfold joinWalk p1 i q2 walkPrefix
    dsimp only
    split_ifs with h1 h2
    · rfl
    · congr 1; exact Fin.ext h2
    · congr 1; apply Fin.ext; dsimp only; omega
  have hend : walkEnd G u w = walkEnd G u (joinWalk p1 i q2) :=
    walkEnd_cast G hL u w (joinWalk p1 i q2) hw_eq
  have hpref : walkPrefix (revWalk G u w) (L - 1 - k) (by omega) =
      walkPrefix (revWalk G u (joinWalk p1 i q2)) (L - 1 - k) (by omega) := by
    funext j
    exact revWalk_cast G hL u w (joinWalk p1 i q2) hw_eq ⟨j.1, by omega⟩
  rw [hend, hpref, walkEnd_joinWalk, walkPrefix_revWalk_joinWalk, walkEnd_revWalk,
    walkVertex_succ]
  rfl

/-- Bijection between `(v₀, w)` of length `L = r1 + 1 + r2` and
`(x, i, q1, q2)` where `(x, i)` is the `r1`-th edge, `q1` goes backwards from `x` to `v₀`,
and `q2` goes forwards from `nbr x i` to `v_L`. -/
def splitWalkEquiv {V : Type*} {d : ℕ} (G : RegularGraph V d) (r1 r2 : ℕ) :
    (V × (Fin (r1 + 1 + r2) → Fin d)) ≃
      (V × Fin d × (Fin r1 → Fin d) × (Fin r2 → Fin d)) where
  toFun := fun ⟨v0, w⟩ =>
    let p1 := walkPrefix w r1 (by omega)
    let x := walkEnd G v0 p1
    let i := w ⟨r1, by omega⟩
    let q1 := revWalk G v0 p1
    let q2 := fun j : Fin r2 => w ⟨r1 + 1 + j.1, by omega⟩
    (x, i, q1, q2)
  invFun := fun ⟨x, i, q1, q2⟩ =>
    let v0 := walkEnd G x q1
    let p1 := revWalk G x q1
    (v0, joinWalk p1 i q2)
  left_inv := fun ⟨v0, w⟩ => by
    dsimp only
    have hv0 : walkEnd G (walkEnd G v0 (walkPrefix w r1 (by omega)))
        (revWalk G v0 (walkPrefix w r1 (by omega))) = v0 :=
      walkEnd_revWalk G v0 (walkPrefix w r1 (by omega))
    have hp1 : revWalk G (walkEnd G v0 (walkPrefix w r1 (by omega)))
        (revWalk G v0 (walkPrefix w r1 (by omega))) = walkPrefix w r1 (by omega) :=
      revWalk_revWalk G v0 (walkPrefix w r1 (by omega))
    refine Prod.ext hv0 ?_
    dsimp only
    rw [hp1]
    funext j
    unfold joinWalk walkPrefix
    dsimp only
    split_ifs with h1 h2
    · rfl
    · congr 1; exact Fin.ext h2.symm
    · congr 1; apply Fin.ext; dsimp only; omega
  right_inv := fun ⟨x, i, q1, q2⟩ => by
    dsimp only
    have hp : walkPrefix (joinWalk (revWalk G x q1) i q2) r1 (by omega) = revWalk G x q1 :=
      walkPrefix_joinWalk _ _ _ _
    have hx : walkEnd G (walkEnd G x q1) (walkPrefix (joinWalk (revWalk G x q1) i q2) r1 (by omega)) = x := by
      rw [hp, walkEnd_revWalk]
    have hi : joinWalk (revWalk G x q1) i q2 ⟨r1, by omega⟩ = i := joinWalk_mid _ _ _ _
    have hq1 : revWalk G (walkEnd G x q1)
        (walkPrefix (joinWalk (revWalk G x q1) i q2) r1 (by omega)) = q1 := by
      rw [hp, revWalk_revWalk]
    have hq2 : (fun j : Fin r2 => joinWalk (revWalk G x q1) i q2 ⟨r1 + 1 + j.1, by omega⟩) = q2 := by
      funext j
      unfold joinWalk
      dsimp only
      split_ifs with h1 h2
      · omega
      · omega
      · congr 1; apply Fin.ext; dsimp only; omega
    simp only [hx, hi, hq1, hq2]

/-- Stationarity of the uniform vertex distribution along any `j`-step walk. -/
lemma sum_walkEnd_prefix {V : Type*} [Fintype V] {d : ℕ} (G : RegularGraph V d)
    (f : V → ℝ) :
    ∀ j : ℕ, ∑ u : V, ∑ w : Fin j → Fin d, f (walkEnd G u w) = (d : ℝ) ^ j * ∑ x : V, f x
  | 0 => by
    simp [walkEnd]
  | j + 1 => by
    have hsplit : ∀ u : V,
        ∑ w : Fin (j + 1) → Fin d, f (walkEnd G u w) =
          ∑ i : Fin d, ∑ w' : Fin j → Fin d, f (walkEnd G (G.nbr u i) w') := by
      intro u
      let e : (Fin (j + 1) → Fin d) ≃ Fin d × (Fin j → Fin d) :=
        { toFun := fun w => (w 0, fun k => w k.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun w => by funext k; refine Fin.cases rfl (fun _ => rfl) k
          right_inv := fun ⟨i, w'⟩ => by ext <;> simp }
      calc
        ∑ w : Fin (j + 1) → Fin d, f (walkEnd G u w)
            = ∑ p : Fin d × (Fin j → Fin d), f (walkEnd G (G.nbr u p.1) p.2) :=
              Fintype.sum_equiv e _ _ (fun _ => rfl)
        _ = ∑ i : Fin d, ∑ w' : Fin j → Fin d, f (walkEnd G (G.nbr u i) w') :=
              Fintype.sum_prod_type _
    simp_rw [hsplit]
    let g : V → ℝ := fun v => ∑ w' : Fin j → Fin d, f (walkEnd G v w')
    change ∑ u : V, adjOp G g u = (d : ℝ) ^ (j + 1) * ∑ x : V, f x
    rw [sum_adjOp G g]
    have hih := sum_walkEnd_prefix G f j
    change (d : ℝ) * ∑ v : V, ∑ w' : Fin j → Fin d, f (walkEnd G v w') =
      (d : ℝ) ^ (j + 1) * ∑ x : V, f x
    rw [hih]
    ring

/-- The sum over `s`-step walks from `y` equals the `s`-th power of the adjacency operator. -/
lemma sum_walkEnd_eq_adjOpIter {V : Type*} {d : ℕ} (G : RegularGraph V d)
    (f : V → ℝ) :
    ∀ (s : ℕ) (y : V), ∑ w : Fin s → Fin d, f (walkEnd G y w) = adjOpIter G s f y
  | 0, y => by simp [walkEnd, adjOpIter]
  | s + 1, y => by
    let e : (Fin (s + 1) → Fin d) ≃ Fin d × (Fin s → Fin d) :=
      { toFun := fun w => (w 0, fun k => w k.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun w => by funext k; refine Fin.cases rfl (fun _ => rfl) k
        right_inv := fun ⟨i, w'⟩ => by ext <;> simp }
    calc
      ∑ w : Fin (s + 1) → Fin d, f (walkEnd G y w)
          = ∑ p : Fin d × (Fin s → Fin d), f (walkEnd G (G.nbr y p.1) p.2) :=
            Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = ∑ i : Fin d, ∑ w' : Fin s → Fin d, f (walkEnd G (G.nbr y i) w') :=
            Fintype.sum_prod_type _
      _ = ∑ i : Fin d, adjOpIter G s f (G.nbr y i) := by
            simp_rw [sum_walkEnd_eq_adjOpIter G f s]
      _ = adjOpIter G (s + 1) f y := rfl

/-- Number of edges in `F` leaving vertex `v`. -/
def outDegF {V : Type*} [DecidableEq V] {d : ℕ} (F : Finset (V × Fin d)) (v : V) : ℝ :=
  ∑ i : Fin d, if (v, i) ∈ F then (1 : ℝ) else 0

/-- Number of edges in `F` entering vertex `v` (via `G.rot`). -/
def inDegF {V : Type*} [DecidableEq V] {d : ℕ} (G : RegularGraph V d)
    (F : Finset (V × Fin d)) (v : V) : ℝ :=
  ∑ j : Fin d, if G.rot (v, j) ∈ F then (1 : ℝ) else 0

lemma outDegF_nonneg {V : Type*} [DecidableEq V] {d : ℕ} (F : Finset (V × Fin d)) (v : V) :
    0 ≤ outDegF F v :=
  Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)

lemma outDegF_le {V : Type*} [DecidableEq V] {d : ℕ} (F : Finset (V × Fin d)) (v : V) :
    outDegF F v ≤ (d : ℝ) := by
  unfold outDegF
  have h : ∑ i : Fin d, (if (v, i) ∈ F then (1 : ℝ) else 0) ≤ ∑ _i : Fin d, (1 : ℝ) :=
    Finset.sum_le_sum (fun _ _ => by split_ifs <;> norm_num)
  simpa using h

lemma inDegF_nonneg {V : Type*} [DecidableEq V] {d : ℕ} (G : RegularGraph V d)
    (F : Finset (V × Fin d)) (v : V) :
    0 ≤ inDegF G F v :=
  Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)

lemma inDegF_le {V : Type*} [DecidableEq V] {d : ℕ} (G : RegularGraph V d)
    (F : Finset (V × Fin d)) (v : V) :
    inDegF G F v ≤ (d : ℝ) := by
  unfold inDegF
  have h : ∑ j : Fin d, (if G.rot (v, j) ∈ F then (1 : ℝ) else 0) ≤ ∑ _j : Fin d, (1 : ℝ) :=
    Finset.sum_le_sum (fun _ _ => by split_ifs <;> norm_num)
  simpa using h

lemma sum_outDegF {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (F : Finset (V × Fin d)) :
    ∑ v : V, outDegF F v = (F.card : ℝ) := by
  unfold outDegF
  rw [← Fintype.sum_prod_type', Finset.sum_boole]
  have hfilt : Finset.univ.filter (fun p : V × Fin d => p ∈ F) = F := by ext p; simp
  rw [hfilt]

lemma sum_inDegF {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : RegularGraph V d) (F : Finset (V × Fin d)) :
    ∑ v : V, inDegF G F v = (F.card : ℝ) := by
  unfold inDegF
  rw [← Fintype.sum_prod_type']
  have hrew : ∑ p : V × Fin d, (if G.rot p ∈ F then (1 : ℝ) else 0) =
      ∑ p : V × Fin d, (if p ∈ F then (1 : ℝ) else 0) :=
    Fintype.sum_equiv G.rotEquiv _ (fun p => if p ∈ F then (1 : ℝ) else 0) (fun _ => rfl)
  rw [hrew, Finset.sum_boole]
  have hfilt : Finset.univ.filter (fun p : V × Fin d => p ∈ F) = F := by ext p; simp
  rw [hfilt]

lemma sum_edgeF_mul {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : RegularGraph V d) (F : Finset (V × Fin d)) (h : V → ℝ) :
    ∑ x : V, ∑ i : Fin d, (if (x, i) ∈ F then (1 : ℝ) else 0) * h (G.nbr x i) =
      innerProd (inDegF G F) h := by
  rw [← Fintype.sum_prod_type']
  have hrew :
      ∑ p : V × Fin d, (if p ∈ F then (1 : ℝ) else 0) * h (G.nbr p.1 p.2) =
      ∑ p : V × Fin d, (if G.rot p ∈ F then (1 : ℝ) else 0) * h p.1 :=
    Fintype.sum_equiv G.rotEquiv _ (fun p => (if G.rot p ∈ F then (1 : ℝ) else 0) * h p.1)
      (fun p => by
        change (if p ∈ F then (1 : ℝ) else 0) * h (G.rot p).1 =
          (if G.rot (G.rot p) ∈ F then (1 : ℝ) else 0) * h (G.rot p).1
        rw [G.rot_invol p])
  rw [hrew, Fintype.sum_prod_type]
  unfold innerProd inDegF
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [Finset.sum_mul]

/-- Exact single-step edge hitting count: every step `j < L` hits `F` on exactly
`|F| * d^(L - 1)` walks of length `L`. -/
lemma sum_walk_single_hit {V : Type*} [Fintype V] [DecidableEq V] {d L : ℕ}
    (G : RegularGraph V d) (F : Finset (V × Fin d)) (j : ℕ) (hj : j < L) :
    ∑ u : V, ∑ w : Fin L → Fin d,
      (if (walkVertex G u w j (Nat.le_of_lt hj), w ⟨j, hj⟩) ∈ F then (1 : ℝ) else 0) =
    (d : ℝ) ^ (L - 1) * (F.card : ℝ) := by
  let r := L - 1 - j
  have hL : L = j + 1 + r := by omega
  let eW : (Fin L → Fin d) ≃ (Fin j → Fin d) × Fin d × (Fin r → Fin d) :=
    { toFun := fun w =>
        (walkPrefix w j (Nat.le_of_lt hj), w ⟨j, hj⟩, fun m => w ⟨j + 1 + m.1, by omega⟩)
      invFun := fun ⟨w1, i, w2⟩ => fun m => joinWalk w1 i w2 ⟨m.1, by omega⟩
      left_inv := fun w => by
        funext m
        dsimp only [joinWalk, walkPrefix]
        split_ifs with h1 h2
        · rfl
        · congr 1; exact Fin.ext h2.symm
        · congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun ⟨w1, i, w2⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · funext m; simp [walkPrefix, joinWalk, m.2]
        · simp [joinWalk]
        · funext m
          dsimp only [joinWalk]
          split_ifs with h1 h2
          · omega
          · omega
          · congr 1; apply Fin.ext; dsimp only; omega }
  have hrew : ∀ u : V,
      ∑ w : Fin L → Fin d,
        (if (walkVertex G u w j (Nat.le_of_lt hj), w ⟨j, hj⟩) ∈ F then (1 : ℝ) else 0) =
      ∑ w1 : Fin j → Fin d, ∑ i : Fin d, ∑ _w2 : Fin r → Fin d,
        (if (walkEnd G u w1, i) ∈ F then (1 : ℝ) else 0) := by
    intro u
    calc
      ∑ w : Fin L → Fin d,
          (if (walkVertex G u w j (Nat.le_of_lt hj), w ⟨j, hj⟩) ∈ F then (1 : ℝ) else 0)
          = ∑ p : (Fin j → Fin d) × Fin d × (Fin r → Fin d),
              (if (walkEnd G u p.1, p.2.1) ∈ F then (1 : ℝ) else 0) :=
            Fintype.sum_equiv eW _ _ (fun _ => rfl)
      _ = ∑ w1 : Fin j → Fin d, ∑ i : Fin d, ∑ _w2 : Fin r → Fin d,
            (if (walkEnd G u w1, i) ∈ F then (1 : ℝ) else 0) := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl (fun w1 _ => Fintype.sum_prod_type _)
  simp_rw [hrew]
  have hinner : ∀ (u : V) (w1 : Fin j → Fin d),
      ∑ i : Fin d, ∑ _w2 : Fin r → Fin d, (if (walkEnd G u w1, i) ∈ F then (1 : ℝ) else 0) =
        (d : ℝ) ^ r * outDegF F (walkEnd G u w1) := by
    intro u w1
    unfold outDegF
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    rw [← Finset.mul_sum]
  simp_rw [hinner, ← Finset.mul_sum]
  rw [sum_walkEnd_prefix G (outDegF F) j, sum_outDegF]
  have hexp : r + j = L - 1 := by omega
  calc
    (d : ℝ) ^ r * ((d : ℝ) ^ j * (F.card : ℝ))
        = (d : ℝ) ^ (r + j) * (F.card : ℝ) := by rw [pow_add]; ring
    _ = (d : ℝ) ^ (L - 1) * (F.card : ℝ) := by rw [hexp]

/-- Exact pair-hitting sum on a `d`-regular graph: for `j < k < L` with gap `s = k - j - 1`,
`∑ u, ∑ w, 1[e_j ∈ F ∧ e_k ∈ F] = d^(L - 2 - s) * ⟪inDegF F, A^s (outDegF F)⟫`. -/
lemma sum_walk_pair_hit {V : Type*} [Fintype V] [DecidableEq V] {d L : ℕ}
    (G : RegularGraph V d) (F : Finset (V × Fin d)) (j k : ℕ) (hjk : j < k) (hk : k < L) :
    let s := k - j - 1
    ∑ u : V, ∑ w : Fin L → Fin d,
      (if (walkVertex G u w j (by omega), w ⟨j, by omega⟩) ∈ F ∧
          (walkVertex G u w k (Nat.le_of_lt hk), w ⟨k, hk⟩) ∈ F then (1 : ℝ) else 0) =
    (d : ℝ) ^ (L - 2 - s) * innerProd (inDegF G F) (adjOpIter G s (outDegF F)) := by
  intro s
  let r := L - 1 - k
  have hL : L = j + 1 + s + 1 + r := by omega
  let eW : (Fin L → Fin d) ≃
      (Fin j → Fin d) × Fin d × (Fin s → Fin d) × Fin d × (Fin r → Fin d) :=
    { toFun := fun w =>
        (walkPrefix w j (by omega),
         w ⟨j, by omega⟩,
         fun m => w ⟨j + 1 + m.1, by omega⟩,
         w ⟨k, hk⟩,
         fun m => w ⟨k + 1 + m.1, by omega⟩)
      invFun := fun ⟨w1, i1, w2, i2, w3⟩ => fun m =>
        if h1 : m.1 < j then w1 ⟨m.1, h1⟩
        else if h2 : m.1 = j then i1
        else if h3 : m.1 < k then w2 ⟨m.1 - (j + 1), by omega⟩
        else if h4 : m.1 = k then i2
        else w3 ⟨m.1 - (k + 1), by omega⟩
      left_inv := fun w => by
        funext m
        dsimp only [walkPrefix]
        split_ifs with h1 h2 h3 h4
        · rfl
        · have hm : (⟨j, by omega⟩ : Fin L) = m := Fin.ext h2.symm
          rw [hm]
        · have hm : (⟨j + 1 + (m.1 - (j + 1)), by omega⟩ : Fin L) = m := by
            apply Fin.ext; dsimp only; omega
          rw [hm]
        · have hm : (⟨k, hk⟩ : Fin L) = m := Fin.ext h4.symm
          rw [hm]
        · have hm : (⟨k + 1 + (m.1 - (k + 1)), by omega⟩ : Fin L) = m := by
            apply Fin.ext; dsimp only; omega
          rw [hm]
      right_inv := fun ⟨w1, i1, w2, i2, w3⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
        · funext m; simp [walkPrefix, m.2]
        · simp
        · funext m
          dsimp only
          split_ifs with h1 h2 h3 h4
          · omega
          · omega
          · have hm : (⟨j + 1 + m.1 - (j + 1), by omega⟩ : Fin s) = m := by
              apply Fin.ext; dsimp only; omega
            rw [hm]
          · omega
          · omega
        · dsimp only
          split_ifs with h1 h2 h3 h4
          · omega
          · omega
          · omega
          · rfl
          · omega
        · funext m
          dsimp only
          split_ifs with h1 h2 h3 h4
          · omega
          · omega
          · omega
          · omega
          · have hm : (⟨k + 1 + m.1 - (k + 1), by omega⟩ : Fin r) = m := by
              apply Fin.ext; dsimp only; omega
            rw [hm] }
  have hvk : ∀ (u : V) (w : Fin L → Fin d),
      walkVertex G u w k (Nat.le_of_lt hk) =
        walkEnd G (G.nbr (walkEnd G u (eW w).1) (eW w).2.1) (eW w).2.2.1 := by
    intro u w
    unfold walkVertex
    have heq := walkEnd_cast G (L1 := k) (L2 := j + 1 + s) (by omega) u
      (walkPrefix w k (Nat.le_of_lt hk)) (joinWalk (eW w).1 (eW w).2.1 (eW w).2.2.1) (fun m => by
        unfold walkPrefix joinWalk
        simp only [eW, Equiv.coe_fn_mk]
        split_ifs with h1 h2
        · rfl
        · have hm : (⟨m.1, lt_of_lt_of_le m.2 (Nat.le_of_lt hk)⟩ : Fin L) = ⟨j, by omega⟩ :=
            Fin.ext h2
          rw [hm]
        · have hm : (⟨m.1, lt_of_lt_of_le m.2 (Nat.le_of_lt hk)⟩ : Fin L) =
              ⟨j + 1 + (m.1 - (j + 1)), by omega⟩ := by
            apply Fin.ext; dsimp only; omega
          rw [hm])
    rw [heq, walkEnd_joinWalk]
  have hrew : ∀ u : V,
      ∑ w : Fin L → Fin d,
        (if (walkVertex G u w j (by omega), w ⟨j, by omega⟩) ∈ F ∧
            (walkVertex G u w k (Nat.le_of_lt hk), w ⟨k, hk⟩) ∈ F then (1 : ℝ) else 0) =
      ∑ w1 : Fin j → Fin d, ∑ i1 : Fin d, ∑ w2 : Fin s → Fin d, ∑ i2 : Fin d,
        ∑ _w3 : Fin r → Fin d,
          (if (walkEnd G u w1, i1) ∈ F ∧
              (walkEnd G (G.nbr (walkEnd G u w1) i1) w2, i2) ∈ F then (1 : ℝ) else 0) := by
    intro u
    calc
      ∑ w : Fin L → Fin d,
          (if (walkVertex G u w j (by omega), w ⟨j, by omega⟩) ∈ F ∧
              (walkVertex G u w k (Nat.le_of_lt hk), w ⟨k, hk⟩) ∈ F then (1 : ℝ) else 0)
          = ∑ p : (Fin j → Fin d) × Fin d × (Fin s → Fin d) × Fin d × (Fin r → Fin d),
              (if (walkEnd G u p.1, p.2.1) ∈ F ∧
                  (walkEnd G (G.nbr (walkEnd G u p.1) p.2.1) p.2.2.1, p.2.2.2.1) ∈ F
               then (1 : ℝ) else 0) :=
            Fintype.sum_equiv eW _ _ (fun w => by rw [hvk u w]; rfl)
      _ = ∑ w1 : Fin j → Fin d, ∑ i1 : Fin d, ∑ w2 : Fin s → Fin d, ∑ i2 : Fin d,
            ∑ _w3 : Fin r → Fin d,
              (if (walkEnd G u w1, i1) ∈ F ∧
                  (walkEnd G (G.nbr (walkEnd G u w1) i1) w2, i2) ∈ F then (1 : ℝ) else 0) := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl (fun w1 _ => ?_)
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl (fun i1 _ => ?_)
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl (fun w2 _ => Fintype.sum_prod_type _)
  simp_rw [hrew]
  have hinner : ∀ (x : V),
      ∑ i1 : Fin d, ∑ w2 : Fin s → Fin d, ∑ i2 : Fin d, ∑ _w3 : Fin r → Fin d,
        (if (x, i1) ∈ F ∧ (walkEnd G (G.nbr x i1) w2, i2) ∈ F then (1 : ℝ) else 0) =
      (d : ℝ) ^ r * ∑ i1 : Fin d,
        (if (x, i1) ∈ F then (1 : ℝ) else 0) * adjOpIter G s (outDegF F) (G.nbr x i1) := by
    intro x
    have hsplit : ∀ (i1 : Fin d) (w2 : Fin s → Fin d) (i2 : Fin d),
        (∑ _w3 : Fin r → Fin d,
          (if (x, i1) ∈ F ∧ (walkEnd G (G.nbr x i1) w2, i2) ∈ F then (1 : ℝ) else 0)) =
        (d : ℝ) ^ r * ((if (x, i1) ∈ F then (1 : ℝ) else 0) *
          (if (walkEnd G (G.nbr x i1) w2, i2) ∈ F then (1 : ℝ) else 0)) := by
      intro i1 w2 i2
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      congr 1
      by_cases h1 : (x, i1) ∈ F <;> by_cases h2 : (walkEnd G (G.nbr x i1) w2, i2) ∈ F <;>
        simp [h1, h2]
    simp_rw [hsplit, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun i1 _ => ?_)
    congr 1
    have hstep : ∀ w2 : Fin s → Fin d,
        ∑ i2 : Fin d, (if (walkEnd G (G.nbr x i1) w2, i2) ∈ F then (1 : ℝ) else 0) =
          outDegF F (walkEnd G (G.nbr x i1) w2) := fun _ => rfl
    simp_rw [hstep]
    exact sum_walkEnd_eq_adjOpIter G (outDegF F) s (G.nbr x i1)
  simp_rw [hinner, ← Finset.mul_sum]
  rw [sum_walkEnd_prefix G (fun x => ∑ i1 : Fin d,
    (if (x, i1) ∈ F then (1 : ℝ) else 0) * adjOpIter G s (outDegF F) (G.nbr x i1)) j]
  rw [sum_edgeF_mul G F (adjOpIter G s (outDegF F))]
  have hexp : r + j = L - 2 - s := by omega
  calc
    (d : ℝ) ^ r * ((d : ℝ) ^ j * innerProd (inDegF G F) (adjOpIter G s (outDegF F)))
        = (d : ℝ) ^ (r + j) * innerProd (inDegF G F) (adjOpIter G s (outDegF F)) := by
          rw [pow_add]; ring
    _ = (d : ℝ) ^ (L - 2 - s) * innerProd (inDegF G F) (adjOpIter G s (outDegF F)) := by
          rw [hexp]

/-- Spectral bound on the pair-hitting correlation:
`⟪inDegF F, A^s (outDegF F)⟫ ≤ |V| * d^(s+2) * μ² + lam^s * |V| * d² * μ`. -/
lemma innerProd_inDegF_adjOpIter_outDegF_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {d : ℕ} (hd : 0 < d) (G : RegularGraph V d) (lam : ℝ) (hexp : HasSpectralExpansion G lam)
    (F : Finset (V × Fin d)) (s : ℕ) :
    let μ := (F.card : ℝ) / ((Fintype.card V : ℝ) * (d : ℝ))
    innerProd (inDegF G F) (adjOpIter G s (outDegF F)) ≤
      (Fintype.card V : ℝ) * (d : ℝ) ^ (s + 2) * μ ^ 2 +
        lam ^ s * (Fintype.card V : ℝ) * (d : ℝ) ^ 2 * μ := by
  intro μ
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  set m := (F.card : ℝ) / (Fintype.card V : ℝ)
  have hm_eq : m = (d : ℝ) * μ := by
    dsimp only [m, μ]
    field_simp [hn_ne, hd_ne]
  let gIn : V → ℝ := fun v => inDegF G F v - m
  let gOut : V → ℝ := fun v => outDegF F v - m
  have hgIn0 : ∑ v : V, gIn v = 0 := by
    simp only [gIn, Finset.sum_sub_distrib, sum_inDegF, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    dsimp only [m]
    field_simp [hn_ne]
    ring
  have hgOut0 : ∑ v : V, gOut v = 0 := by
    simp only [gOut, Finset.sum_sub_distrib, sum_outDegF, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    dsimp only [m]
    field_simp [hn_ne]
    ring
  have hdecomp :
      innerProd (inDegF G F) (adjOpIter G s (outDegF F)) =
        (Fintype.card V : ℝ) * (d : ℝ) ^ (s + 2) * μ ^ 2 +
          innerProd gIn (adjOpIter G s gOut) := by
    have hOut : outDegF F = fun v => m + gOut v := by ext v; simp [gOut]
    have hAOut : ∀ v : V, adjOpIter G s (outDegF F) v = (d : ℝ) ^ s * m + adjOpIter G s gOut v := by
      intro v
      rw [hOut, adjOpIter_add, adjOpIter_const]
    have hexp1 :
        innerProd (inDegF G F) (adjOpIter G s (outDegF F)) =
          (d : ℝ) ^ s * m * (F.card : ℝ) + m * ∑ v : V, adjOpIter G s gOut v +
            innerProd gIn (adjOpIter G s gOut) := by
      unfold innerProd
      have hterm : ∀ v : V,
          inDegF G F v * adjOpIter G s (outDegF F) v =
            (d : ℝ) ^ s * m * inDegF G F v + m * adjOpIter G s gOut v +
              gIn v * adjOpIter G s gOut v := by
        intro v
        rw [hAOut v]
        have hIn : inDegF G F v = m + gIn v := by simp [gIn]
        conv_lhs => rw [hIn]
        ring
      rw [Finset.sum_congr rfl (fun v _ => hterm v), Finset.sum_add_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_inDegF]
    rw [hexp1, sum_adjOpIter, hgOut0, mul_zero, mul_zero, add_zero]
    congr 1
    have hF : (F.card : ℝ) = (Fintype.card V : ℝ) * (d : ℝ) * μ :=
      (mul_div_cancel₀ (F.card : ℝ) (mul_ne_zero hn_ne hd_ne)).symm
    rw [hm_eq, hF]
    ring
  rw [hdecomp]
  have hspec := abs_innerProd_adjOpIter_le G lam hexp s gIn gOut hgOut0
  have hle_abs : innerProd gIn (adjOpIter G s gOut) ≤ |innerProd gIn (adjOpIter G s gOut)| :=
    le_abs_self _
  have hF_d : (d : ℝ) * (F.card : ℝ) = (Fintype.card V : ℝ) * (d : ℝ) ^ 2 * μ := by
    have hF : (F.card : ℝ) = (Fintype.card V : ℝ) * (d : ℝ) * μ :=
      (mul_div_cancel₀ (F.card : ℝ) (mul_ne_zero hn_ne hd_ne)).symm
    rw [hF]
    ring
  have hnormIn : normSq gIn ≤ (Fintype.card V : ℝ) * (d : ℝ) ^ 2 * μ := by
    have h := normSq_centered_le (inDegF G F) (d : ℝ) (inDegF_nonneg G F) (inDegF_le G F)
    dsimp only at h
    rw [sum_inDegF] at h
    rw [← hF_d]
    exact h
  have hnormOut : normSq gOut ≤ (Fintype.card V : ℝ) * (d : ℝ) ^ 2 * μ := by
    have h := normSq_centered_le (outDegF F) (d : ℝ) (outDegF_nonneg F) (outDegF_le F)
    dsimp only at h
    rw [sum_outDegF] at h
    rw [← hF_d]
    exact h
  have hμ_nonneg : 0 ≤ μ := by dsimp only [μ]; positivity
  have hB_nonneg : 0 ≤ (Fintype.card V : ℝ) * (d : ℝ) ^ 2 * μ := by positivity
  have hsqrt :
      Real.sqrt (normSq gIn * normSq gOut) ≤ (Fintype.card V : ℝ) * (d : ℝ) ^ 2 * μ := by
    calc
      Real.sqrt (normSq gIn * normSq gOut)
          ≤ Real.sqrt (((Fintype.card V : ℝ) * (d : ℝ) ^ 2 * μ) *
              ((Fintype.card V : ℝ) * (d : ℝ) ^ 2 * μ)) :=
            Real.sqrt_le_sqrt (mul_le_mul hnormIn hnormOut (normSq_nonneg gOut) hB_nonneg)
      _ = (Fintype.card V : ℝ) * (d : ℝ) ^ 2 * μ := Real.sqrt_mul_self hB_nonneg
  have hbound :
      innerProd gIn (adjOpIter G s gOut) ≤
        lam ^ s * (Fintype.card V : ℝ) * (d : ℝ) ^ 2 * μ := by
    calc
      innerProd gIn (adjOpIter G s gOut)
          ≤ lam ^ s * Real.sqrt (normSq gIn * normSq gOut) := le_trans hle_abs hspec
      _ ≤ lam ^ s * ((Fintype.card V : ℝ) * (d : ℝ) ^ 2 * μ) :=
            mul_le_mul_of_nonneg_left hsqrt (pow_nonneg hexp.1 s)
      _ = lam ^ s * (Fintype.card V : ℝ) * (d : ℝ) ^ 2 * μ := by ring
  linarith

/-- Elementary finite geometric series bound: for `0 ≤ γ < 1`,
`∑ s ∈ range m, γ^s ≤ 1 / (1 - γ)`. -/
lemma geom_sum_le_inv_sub {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) (m : ℕ) :
    ∑ s ∈ Finset.range m, γ ^ s ≤ 1 / (1 - γ) := by
  have hpos : 0 < 1 - γ := sub_pos.mpr h1
  rw [le_div_iff₀ hpos]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul]
    have hstep : (∑ s ∈ Finset.range m, γ ^ s) * (1 - γ) = 1 - γ ^ m := by
      clear ih
      induction m with
      | zero => simp
      | succ k ihk =>
        rw [Finset.sum_range_succ, add_mul, ihk]
        ring
    rw [hstep]
    have hpow : 0 ≤ γ ^ (m + 1) := pow_nonneg h0 (m + 1)
    have : 1 - γ ^ m + γ ^ m * (1 - γ) = 1 - γ ^ (m + 1) := by ring
    linarith

/-- **Expander Random-Walk Second Moment Bound**:
For a length-`L` walk (`L ≥ 1`) on an expander `G` with `lam < d`, the second moment of the
number `Z` of hits to any edge subset `F` (of density `μ = |F| / (|V| d)`) satisfies
`∑ u, ∑ w, Z(u, w)² ≤ |V| * d^L * (L² μ² + (3 / (1 - lam / d)) * L * μ)`. -/
theorem sum_walk_hit_sq_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {d L : ℕ}
    (hd : 0 < d) (G : RegularGraph V d) (lam : ℝ) (hexp : HasSpectralExpansion G lam)
    (hlam_lt : lam < (d : ℝ)) (F : Finset (V × Fin d)) :
    let μ := (F.card : ℝ) / ((Fintype.card V : ℝ) * (d : ℝ))
    ∑ u : V, ∑ w : Fin L → Fin d,
      (∑ k : Fin L, if (walkVertex G u w k.1 (Nat.le_of_lt k.2), w k) ∈ F then (1 : ℝ) else 0) ^ 2 ≤
    (Fintype.card V : ℝ) * (d : ℝ) ^ L *
      ((L : ℝ) ^ 2 * μ ^ 2 + (3 / (1 - lam / (d : ℝ))) * (L : ℝ) * μ) := by
  intro μ
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hγ_nonneg : 0 ≤ lam / (d : ℝ) := div_nonneg hexp.1 (le_of_lt hd_pos)
  have hγ_lt : lam / (d : ℝ) < 1 := (div_lt_one hd_pos).mpr hlam_lt
  have h1mγ_pos : 0 < 1 - lam / (d : ℝ) := sub_pos.mpr hγ_lt
  have hμ_nonneg : 0 ≤ μ := by dsimp only [μ]; positivity
  let Y : V → (Fin L → Fin d) → Fin L → ℝ :=
    fun u w k => if (walkVertex G u w k.1 (Nat.le_of_lt k.2), w k) ∈ F then 1 else 0
  have hexpand : ∀ (u : V) (w : Fin L → Fin d),
      (∑ k : Fin L, Y u w k) ^ 2 =
        (∑ k : Fin L, Y u w k) +
        2 * ∑ j : Fin L, ∑ k ∈ Finset.univ.filter (fun k : Fin L => j.1 < k.1),
          Y u w j * Y u w k := by
    intro u w
    have hsq : (∑ k : Fin L, Y u w k) ^ 2 = ∑ j : Fin L, ∑ k : Fin L, Y u w j * Y u w k := by
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    rw [hsq]
    have hsplit : ∀ j : Fin L,
        ∑ k : Fin L, Y u w j * Y u w k =
          Y u w j * Y u w j +
          ∑ k ∈ Finset.univ.filter (fun k : Fin L => j.1 < k.1), Y u w j * Y u w k +
          ∑ k ∈ Finset.univ.filter (fun k : Fin L => k.1 < j.1), Y u w j * Y u w k := by
      intro j
      have hpart : ∀ k : Fin L,
          Y u w j * Y u w k =
            (if k = j then Y u w j * Y u w k else 0) +
            (if j.1 < k.1 then Y u w j * Y u w k else 0) +
            (if k.1 < j.1 then Y u w j * Y u w k else 0) := by
        intro k
        rcases lt_trichotomy j.1 k.1 with hlt | heq | hgt
        · have hne : k ≠ j := fun h => by subst h; omega
          have hngt : ¬ k.1 < j.1 := by omega
          simp [hne, hlt, hngt]
        · have hkj : k = j := Fin.ext heq.symm
          simp [hkj]
        · have hne : k ≠ j := fun h => by subst h; omega
          have hnlt : ¬ j.1 < k.1 := by omega
          simp [hne, hnlt, hgt]
      calc
        ∑ k : Fin L, Y u w j * Y u w k
            = ∑ k : Fin L, ((if k = j then Y u w j * Y u w k else 0) +
                (if j.1 < k.1 then Y u w j * Y u w k else 0) +
                (if k.1 < j.1 then Y u w j * Y u w k else 0)) :=
              Finset.sum_congr rfl (fun k _ => hpart k)
        _ = (∑ k : Fin L, if k = j then Y u w j * Y u w k else 0) +
            (∑ k : Fin L, if j.1 < k.1 then Y u w j * Y u w k else 0) +
            (∑ k : Fin L, if k.1 < j.1 then Y u w j * Y u w k else 0) := by
              simp only [Finset.sum_add_distrib]
        _ = Y u w j * Y u w j +
            ∑ k ∈ Finset.univ.filter (fun k : Fin L => j.1 < k.1), Y u w j * Y u w k +
            ∑ k ∈ Finset.univ.filter (fun k : Fin L => k.1 < j.1), Y u w j * Y u w k := by
              simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_filter]
    rw [Finset.sum_congr rfl (fun j _ => hsplit j), Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hdiag : ∑ j : Fin L, Y u w j * Y u w j = ∑ j : Fin L, Y u w j := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      dsimp only [Y]
      split_ifs <;> norm_num
    have hsymm :
        ∑ j : Fin L, ∑ k ∈ Finset.univ.filter (fun k : Fin L => k.1 < j.1), Y u w j * Y u w k =
        ∑ j : Fin L, ∑ k ∈ Finset.univ.filter (fun k : Fin L => j.1 < k.1), Y u w j * Y u w k := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => ?_))
      split_ifs <;> ring
    rw [hdiag, hsymm]
    ring
  change ∑ u : V, ∑ w : Fin L → Fin d, (∑ k : Fin L, Y u w k) ^ 2 ≤ _
  have hsum_expand :
      ∑ u : V, ∑ w : Fin L → Fin d, (∑ k : Fin L, Y u w k) ^ 2 =
        (∑ u : V, ∑ w : Fin L → Fin d, ∑ k : Fin L, Y u w k) +
        2 * ∑ u : V, ∑ w : Fin L → Fin d,
          ∑ j : Fin L, ∑ k ∈ Finset.univ.filter (fun k : Fin L => j.1 < k.1),
            Y u w j * Y u w k := by
    calc
      ∑ u : V, ∑ w : Fin L → Fin d, (∑ k : Fin L, Y u w k) ^ 2
          = ∑ u : V, ∑ w : Fin L → Fin d,
              ((∑ k : Fin L, Y u w k) +
               2 * ∑ j : Fin L, ∑ k ∈ Finset.univ.filter (fun k : Fin L => j.1 < k.1),
                 Y u w j * Y u w k) :=
            Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun w _ => hexpand u w))
      _ = (∑ u : V, ∑ w : Fin L → Fin d, ∑ k : Fin L, Y u w k) +
          ∑ u : V, ∑ w : Fin L → Fin d,
            2 * ∑ j : Fin L, ∑ k ∈ Finset.univ.filter (fun k : Fin L => j.1 < k.1),
              Y u w j * Y u w k := by
            simp_rw [Finset.sum_add_distrib]
      _ = (∑ u : V, ∑ w : Fin L → Fin d, ∑ k : Fin L, Y u w k) +
          2 * ∑ u : V, ∑ w : Fin L → Fin d,
            ∑ j : Fin L, ∑ k ∈ Finset.univ.filter (fun k : Fin L => j.1 < k.1),
              Y u w j * Y u w k := by
            congr 1
            simp_rw [← Finset.mul_sum]
  rw [hsum_expand]
  have hdiag_sum :
      ∑ u : V, ∑ w : Fin L → Fin d, ∑ k : Fin L, Y u w k =
        (Fintype.card V : ℝ) * (d : ℝ) ^ L * ((L : ℝ) * μ) := by
    have hswap :
        ∑ u : V, ∑ w : Fin L → Fin d, ∑ k : Fin L, Y u w k =
        ∑ k : Fin L, ∑ u : V, ∑ w : Fin L → Fin d, Y u w k := by
      trans ∑ u : V, ∑ k : Fin L, ∑ w : Fin L → Fin d, Y u w k
      · exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      · exact Finset.sum_comm
    rw [hswap]
    have hterm : ∀ k : Fin L,
        ∑ u : V, ∑ w : Fin L → Fin d, Y u w k = (d : ℝ) ^ (L - 1) * (F.card : ℝ) :=
      fun k => sum_walk_single_hit G F k.1 k.2
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    by_cases hL0 : L = 0
    · subst hL0; simp
    · have hL1 : L - 1 + 1 = L := by omega
      have hF : (F.card : ℝ) = (Fintype.card V : ℝ) * (d : ℝ) * μ := by
        dsimp only [μ]
        have hn_ne : (Fintype.card V : ℝ) ≠ 0 := ne_of_gt hn_pos
        have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
        field_simp [hn_ne, hd_ne]
      rw [hF]
      have hpow : (d : ℝ) ^ (L - 1) * (d : ℝ) = (d : ℝ) ^ L := by
        rw [← pow_succ, hL1]
      calc
        (L : ℝ) * ((d : ℝ) ^ (L - 1) * ((Fintype.card V : ℝ) * (d : ℝ) * μ))
            = (Fintype.card V : ℝ) * ((d : ℝ) ^ (L - 1) * (d : ℝ)) * ((L : ℝ) * μ) := by ring
        _ = (Fintype.card V : ℝ) * (d : ℝ) ^ L * ((L : ℝ) * μ) := by rw [hpow]
  have hoff_sum :
      ∑ u : V, ∑ w : Fin L → Fin d,
        ∑ j : Fin L, ∑ k ∈ Finset.univ.filter (fun k : Fin L => j.1 < k.1),
          Y u w j * Y u w k ≤
      (Fintype.card V : ℝ) * (d : ℝ) ^ L *
        ((L : ℝ) ^ 2 * μ ^ 2 / 2 + (L : ℝ) * μ / (1 - lam / (d : ℝ))) := by
    have hswap :
        ∑ u : V, ∑ w : Fin L → Fin d,
          ∑ j : Fin L, ∑ k ∈ Finset.univ.filter (fun k : Fin L => j.1 < k.1),
            Y u w j * Y u w k =
        ∑ j : Fin L, ∑ k ∈ Finset.univ.filter (fun k : Fin L => j.1 < k.1),
          ∑ u : V, ∑ w : Fin L → Fin d, Y u w j * Y u w k := by
      have h1 : ∀ u : V,
          ∑ w : Fin L → Fin d,
            ∑ j : Fin L, ∑ k ∈ Finset.univ.filter (fun k : Fin L => j.1 < k.1),
              Y u w j * Y u w k =
          ∑ j : Fin L, ∑ k ∈ Finset.univ.filter (fun k : Fin L => j.1 < k.1),
            ∑ w : Fin L → Fin d, Y u w j * Y u w k := by
        intro u
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      simp_rw [h1]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    rw [hswap]
    have hpair_le : ∀ (j : Fin L) (k : Fin L), j.1 < k.1 →
        ∑ u : V, ∑ w : Fin L → Fin d, Y u w j * Y u w k ≤
          (Fintype.card V : ℝ) * (d : ℝ) ^ L *
            (μ ^ 2 + (lam / (d : ℝ)) ^ (k.1 - j.1 - 1) * μ) := by
      intro j k hjk
      have hprod_eq : ∀ (u : V) (w : Fin L → Fin d),
          Y u w j * Y u w k =
            if (walkVertex G u w j.1 (by omega), w j) ∈ F ∧
               (walkVertex G u w k.1 (Nat.le_of_lt k.2), w k) ∈ F then 1 else 0 := by
        intro u w
        dsimp only [Y]
        split_ifs <;> simp_all
      simp_rw [hprod_eq]
      rw [sum_walk_pair_hit G F j.1 k.1 hjk k.2]
      have hspec := innerProd_inDegF_adjOpIter_outDegF_le hd G lam hexp F (k.1 - j.1 - 1)
      have hmul := mul_le_mul_of_nonneg_left hspec (pow_nonneg (le_of_lt hd_pos) (L - 2 - (k.1 - j.1 - 1)))
      refine le_trans hmul ?_
      have hs_le : k.1 - j.1 - 1 + 2 ≤ L := by omega
      have hpow1 : (d : ℝ) ^ (L - 2 - (k.1 - j.1 - 1)) * (d : ℝ) ^ (k.1 - j.1 - 1 + 2) =
          (d : ℝ) ^ L := by
        rw [← pow_add]
        congr 1
        omega
      have hpow2 : (d : ℝ) ^ (L - 2 - (k.1 - j.1 - 1)) * (lam ^ (k.1 - j.1 - 1) * (d : ℝ) ^ 2) =
          (d : ℝ) ^ L * (lam / (d : ℝ)) ^ (k.1 - j.1 - 1) := by
        rw [div_pow]
        have hd_ne : (d : ℝ) ^ (k.1 - j.1 - 1) ≠ 0 := ne_of_gt (pow_pos hd_pos _)
        have hpow_add : (d : ℝ) ^ (L - 2 - (k.1 - j.1 - 1)) * (d : ℝ) ^ 2 *
            (d : ℝ) ^ (k.1 - j.1 - 1) = (d : ℝ) ^ L := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega
        rw [mul_div_assoc', eq_div_iff hd_ne]
        calc
          (d : ℝ) ^ (L - 2 - (k.1 - j.1 - 1)) * (lam ^ (k.1 - j.1 - 1) * (d : ℝ) ^ 2) *
              (d : ℝ) ^ (k.1 - j.1 - 1)
              = lam ^ (k.1 - j.1 - 1) *
                  ((d : ℝ) ^ (L - 2 - (k.1 - j.1 - 1)) * (d : ℝ) ^ 2 *
                    (d : ℝ) ^ (k.1 - j.1 - 1)) := by ring
          _ = lam ^ (k.1 - j.1 - 1) * (d : ℝ) ^ L := by rw [hpow_add]
          _ = (d : ℝ) ^ L * lam ^ (k.1 - j.1 - 1) := by ring
      have heq_rhs :
          (d : ℝ) ^ (L - 2 - (k.1 - j.1 - 1)) *
            ((Fintype.card V : ℝ) * (d : ℝ) ^ (k.1 - j.1 - 1 + 2) * μ ^ 2 +
              lam ^ (k.1 - j.1 - 1) * (Fintype.card V : ℝ) * (d : ℝ) ^ 2 * μ) =
          (Fintype.card V : ℝ) * (d : ℝ) ^ L *
            (μ ^ 2 + (lam / (d : ℝ)) ^ (k.1 - j.1 - 1) * μ) := by
        calc
          _ = (Fintype.card V : ℝ) *
                ((d : ℝ) ^ (L - 2 - (k.1 - j.1 - 1)) * (d : ℝ) ^ (k.1 - j.1 - 1 + 2)) * μ ^ 2 +
              (Fintype.card V : ℝ) *
                ((d : ℝ) ^ (L - 2 - (k.1 - j.1 - 1)) * (lam ^ (k.1 - j.1 - 1) * (d : ℝ) ^ 2)) * μ := by
                ring
          _ = (Fintype.card V : ℝ) * (d : ℝ) ^ L * μ ^ 2 +
              (Fintype.card V : ℝ) * ((d : ℝ) ^ L * (lam / (d : ℝ)) ^ (k.1 - j.1 - 1)) * μ := by
                rw [hpow1, hpow2]
          _ = _ := by ring
      exact le_of_eq heq_rhs
    have hsum_le :
        ∑ j : Fin L, ∑ k ∈ Finset.univ.filter (fun k : Fin L => j.1 < k.1),
          ∑ u : V, ∑ w : Fin L → Fin d, Y u w j * Y u w k ≤
        ∑ j : Fin L, ∑ k ∈ Finset.univ.filter (fun k : Fin L => j.1 < k.1),
          (Fintype.card V : ℝ) * (d : ℝ) ^ L *
            (μ ^ 2 + (lam / (d : ℝ)) ^ (k.1 - j.1 - 1) * μ) :=
      Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun k hk =>
        hpair_le j k (Finset.mem_filter.mp hk).2))
    refine le_trans hsum_le ?_
    simp_rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp_rw [Finset.sum_add_distrib]
    have hcount_pairs :
        ∑ j : Fin L, ∑ _k ∈ Finset.univ.filter (fun k : Fin L => j.1 < k.1), μ ^ 2 ≤
          (L : ℝ) ^ 2 * μ ^ 2 / 2 := by
      have hcard_sum :
          2 * ∑ j : Fin L, (Finset.univ.filter (fun k : Fin L => j.1 < k.1)).card ≤ L * L := by
        have h1 :
            ∑ j : Fin L, (Finset.univ.filter (fun k : Fin L => j.1 < k.1)).card +
            ∑ j : Fin L, (Finset.univ.filter (fun k : Fin L => k.1 < j.1)).card ≤
            ∑ _j : Fin L, L := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum (fun j _ => ?_)
          have hdisj : Disjoint
              (Finset.univ.filter (fun k : Fin L => j.1 < k.1))
              (Finset.univ.filter (fun k : Fin L => k.1 < j.1)) := by
            rw [Finset.disjoint_left]
            intro k hk1 hk2
            have := (Finset.mem_filter.mp hk1).2
            have := (Finset.mem_filter.mp hk2).2
            omega
          rw [← Finset.card_union_of_disjoint hdisj]
          calc
            _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_univ _
            _ = L := Fintype.card_fin L
        have hsymm_nat :
            ∑ j : Fin L, (Finset.univ.filter (fun k : Fin L => k.1 < j.1)).card =
            ∑ j : Fin L, (Finset.univ.filter (fun k : Fin L => j.1 < k.1)).card := by
          simp_rw [Finset.card_filter]
          exact Finset.sum_comm
        rw [hsymm_nat] at h1
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
        omega
      have hcard_real :
          (∑ j : Fin L, ((Finset.univ.filter (fun k : Fin L => j.1 < k.1)).card : ℝ)) ≤
            (L : ℝ) ^ 2 / 2 := by
        have hcast : 2 * (∑ j : Fin L, ((Finset.univ.filter (fun k : Fin L => j.1 < k.1)).card : ℝ)) ≤
            (L : ℝ) * (L : ℝ) := by
          exact_mod_cast hcard_sum
        nlinarith
      simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
      have := mul_le_mul_of_nonneg_right hcard_real (sq_nonneg μ)
      linarith
    have hgeom_sum :
        ∑ j : Fin L, ∑ k ∈ Finset.univ.filter (fun k : Fin L => j.1 < k.1),
          (lam / (d : ℝ)) ^ (k.1 - j.1 - 1) * μ ≤
        (L : ℝ) * μ / (1 - lam / (d : ℝ)) := by
      have hinner_clean : ∀ j : Fin L,
          ∑ k ∈ Finset.univ.filter (fun k : Fin L => j.1 < k.1),
            (lam / (d : ℝ)) ^ (k.1 - j.1 - 1) * μ ≤
          (1 / (1 - lam / (d : ℝ))) * μ := by
        intro j
        rw [← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ hμ_nonneg
        let S := Finset.univ.filter (fun k : Fin L => j.1 < k.1)
        let f : Fin L → ℕ := fun k => k.1 - j.1 - 1
        have hfinj : Set.InjOn f S := by
          intro k1 hk1 k2 hk2 heq
          have h1 := (Finset.mem_filter.mp hk1).2
          have h2 := (Finset.mem_filter.mp hk2).2
          exact Fin.ext (by dsimp only [f] at heq; omega)
        have himg : ∑ k ∈ S, (lam / (d : ℝ)) ^ (f k) =
            ∑ s ∈ S.image f, (lam / (d : ℝ)) ^ s :=
          (Finset.sum_image (fun a ha b hb hab => hfinj ha hb hab)).symm
        have hsub : S.image f ⊆ Finset.range L := by
          intro s hs
          rcases Finset.mem_image.mp hs with ⟨k, hk, rfl⟩
          rw [Finset.mem_range]
          have := (Finset.mem_filter.mp hk).2
          dsimp only [f]
          omega
        rw [himg]
        exact le_trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => pow_nonneg hγ_nonneg s))
          (geom_sum_le_inv_sub hγ_nonneg hγ_lt L)
      calc
        ∑ j : Fin L, ∑ k ∈ Finset.univ.filter (fun k : Fin L => j.1 < k.1),
            (lam / (d : ℝ)) ^ (k.1 - j.1 - 1) * μ
            ≤ ∑ _j : Fin L, (1 / (1 - lam / (d : ℝ))) * μ :=
              Finset.sum_le_sum (fun j _ => hinner_clean j)
        _ = (L : ℝ) * ((1 / (1 - lam / (d : ℝ))) * μ) := by simp
        _ = (L : ℝ) * μ / (1 - lam / (d : ℝ)) := by ring
    linarith
  have hone_le_inv : (1 : ℝ) ≤ 1 / (1 - lam / (d : ℝ)) := by
    rw [le_div_iff₀ h1mγ_pos]
    linarith
  have hLμ_nonneg : 0 ≤ (L : ℝ) * μ := by positivity
  have h1le : (L : ℝ) * μ ≤ (1 / (1 - lam / (d : ℝ))) * ((L : ℝ) * μ) := by
    nlinarith
  have hfinal_inner :
      (L : ℝ) * μ + 2 * ((L : ℝ) ^ 2 * μ ^ 2 / 2 + (L : ℝ) * μ / (1 - lam / (d : ℝ))) ≤
        (L : ℝ) ^ 2 * μ ^ 2 + (3 / (1 - lam / (d : ℝ))) * (L : ℝ) * μ := by
    have : 2 * ((L : ℝ) ^ 2 * μ ^ 2 / 2 + (L : ℝ) * μ / (1 - lam / (d : ℝ))) =
        (L : ℝ) ^ 2 * μ ^ 2 + 2 * ((1 / (1 - lam / (d : ℝ))) * ((L : ℝ) * μ)) := by ring
    have : (3 / (1 - lam / (d : ℝ))) * (L : ℝ) * μ =
        3 * ((1 / (1 - lam / (d : ℝ))) * ((L : ℝ) * μ)) := by ring
    linarith
  rw [hdiag_sum]
  have h2 := mul_le_mul_of_nonneg_left hoff_sum (by norm_num : (0 : ℝ) ≤ 2)
  have hfac := mul_le_mul_of_nonneg_left hfinal_inner
    (by positivity : (0 : ℝ) ≤ (Fintype.card V : ℝ) * (d : ℝ) ^ L)
  linarith

end WalkAnalysis

/-! ### Dinur's `t`-Step Powered Constraint Graph `G^t` & Quantitative Gap Amplification -/

section DinurGapAmplification

/-- A `d`-regular 2-CSP constraint graph with underlying rotation-map graph `graph` and
edge constraints `pred u i : Alph → Alph → Bool`. -/
structure RegularCSP (V Alph : Type*) (d : ℕ) where
  graph : RegularGraph V d
  pred : V → Fin d → Alph → Alph → Bool

/-- Convert a `RegularCSP` into a `ConstraintGraph` with `|V| * d` edges. -/
noncomputable def RegularCSP.toConstraintGraph {V Alph : Type*} [Fintype V] {d : ℕ}
    (G : RegularCSP V Alph d) : ConstraintGraph V Alph :=
  ConstraintGraph.ofFintype (E := V × Fin d)
    (fun e => e.1) (fun e => G.graph.nbr e.1 e.2) (fun e => G.pred e.1 e.2)

/-- Index of all walks of length at most `M` in a `d`-regular graph.
Its cardinality is `∑_{k=0}^M d^k`, independent of `|V|`. -/
abbrev PathIdx (d M : ℕ) := Σ k : Fin (M + 1), (Fin k.1 → Fin d)

/-- Local-view alphabet `Alph^{ball(M)}` for Dinur's graph powering: assigns a `Alph`-value to every
walk of length `≤ M` from a vertex. -/
abbrev LocalView (d M : ℕ) (Alph : Type*) := PathIdx d M → Alph

/-- Honest lifted assignment `Φ = liftAssign G M σ`: vertex `u` labels every walk `p` of length
`≤ M` by `σ (walkEnd G u p)`. -/
def liftAssign {V Alph : Type*} {d : ℕ} (G : RegularGraph V d) (M : ℕ) (σ : V → Alph) :
    V → LocalView d M Alph :=
  fun u ⟨_, p⟩ => σ (walkEnd G u p)

/-- Truncate a length-`2*t` walk to length `L.1 + 1` (where `L : Fin (2 * t)`). -/
def truncWalk {d t : ℕ} (L : Fin (2 * t)) (w : Fin (2 * t) → Fin d) : Fin (L.1 + 1) → Fin d :=
  walkPrefix w (L.1 + 1) L.2

/-- The 2-variable consistency & constraint predicate on an edge `(L, u, w)` of `G^t`:
checks that for every step `k` along the walk `w_trunc` of length `len = L.1 + 1` from `u` to
`v = walkEnd G u w_trunc`, `u`'s opinion of `v_k` and `v`'s opinion of `v_{k+1}` satisfy the
constraint on edge `(v_k, w_trunc k)`. -/
def dinurEdgePred {V Alph : Type*} {d t : ℕ} (G : RegularCSP V Alph d)
    (L : Fin (2 * t)) (u : V) (w : Fin (2 * t) → Fin d)
    (a b : LocalView d (2 * t) Alph) : Bool :=
  let len := L.1 + 1
  let w_trunc : Fin len → Fin d := truncWalk L w
  let w_rev : Fin len → Fin d := revWalk G.graph u w_trunc
  decide (∀ k : Fin len,
    G.pred (walkVertex G.graph u w_trunc k.1 (Nat.le_of_lt k.2)) (w_trunc k)
      (a ⟨⟨k.1, by omega⟩, walkPrefix w_trunc k.1 (Nat.le_of_lt k.2)⟩)
      (b ⟨⟨len - 1 - k.1, by omega⟩, walkPrefix w_rev (len - 1 - k.1) (by omega)⟩) = true)

/-- **Dinur's `t`-Step Powered Constraint Graph `G^t`**:
Vertices `V`, alphabet `LocalView d (2 * t) Alph`, edges indexed by `(L : Fin (2 * t), u : V, w : Fin (2 * t) → Fin d)`
connecting `u` to `walkEnd G u (truncWalk L w)` with constraint `dinurEdgePred G L u w`. -/
noncomputable def dinurPower {V Alph : Type*} [Fintype V] {d : ℕ}
    (G : RegularCSP V Alph d) (t : ℕ) : ConstraintGraph V (LocalView d (2 * t) Alph) :=
  ConstraintGraph.ofFintype (E := Fin (2 * t) × V × (Fin (2 * t) → Fin d))
    (fun e => e.2.1)
    (fun e => walkEnd G.graph e.2.1 (truncWalk e.1 e.2.2))
    (fun e => dinurEdgePred G e.1 e.2.1 e.2.2)

/-- **Dinur Powering Completeness Preservation**:
If `optUnsat G = 0`, then `optUnsat (G^t) = 0`. -/
theorem dinur_power_completeness {V Alph : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype Alph] [DecidableEq Alph] [Nonempty Alph] {d : ℕ} (hd : 0 < d)
    (G : RegularCSP V Alph d) (t : ℕ) (ht : 0 < t)
    (hcomp : optUnsat G.toConstraintGraph = 0) :
    optUnsat (dinurPower G t) = 0 := by
  rw [optUnsat_eq_zero_iff] at hcomp ⊢
  rcases hcomp with ⟨σ, hσ⟩
  have hsat_all : ∀ (v : V) (i : Fin d), G.pred v i (σ v) (σ (G.graph.nbr v i)) = true := by
    have hcard_pos : 0 < Fintype.card (V × Fin d) := by
      have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      exact Fintype.card_pos
    rw [RegularCSP.toConstraintGraph, unsat_ofFintype _ _ _ σ hcard_pos] at hσ
    have hne : (Fintype.card (V × Fin d) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcard_pos)
    rw [div_eq_zero_iff] at hσ
    have hempty : (Finset.univ.filter (fun e : V × Fin d =>
        G.pred e.1 e.2 (σ e.1) (σ (G.graph.nbr e.1 e.2)) = false)).card = 0 := by
      rcases hσ with h0 | h0
      · exact Nat.cast_eq_zero.mp h0
      · exact absurd h0 hne
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hempty
    intro v i
    have := hempty (Finset.mem_univ (v, i))
    exact Bool.eq_true_of_not_eq_false this
  refine ⟨liftAssign G.graph (2 * t) σ, ?_⟩
  have hcard_pos : 0 < Fintype.card (Fin (2 * t) × V × (Fin (2 * t) → Fin d)) := by
    have : Nonempty (Fin (2 * t)) := ⟨⟨0, by omega⟩⟩
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    exact Fintype.card_pos
  rw [dinurPower, unsat_ofFintype _ _ _ _ hcard_pos]
  have hempty :
      Finset.univ.filter (fun e : Fin (2 * t) × V × (Fin (2 * t) → Fin d) =>
        dinurEdgePred G e.1 e.2.1 e.2.2
          (liftAssign G.graph (2 * t) σ e.2.1)
          (liftAssign G.graph (2 * t) σ (walkEnd G.graph e.2.1 (truncWalk e.1 e.2.2))) = false) =
      ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro ⟨L, u, w⟩ _
    rw [Bool.not_eq_false]
    unfold dinurEdgePred liftAssign
    rw [decide_eq_true_eq]
    intro k
    dsimp only
    rw [walkEnd_prefix_revWalk G.graph u (truncWalk L w) k.1 k.2]
    rw [walkVertex_succ G.graph u (truncWalk L w) k.1 k.2]
    exact hsat_all _ _
  rw [hempty]
  simp

/-- Vertex `u`'s opinion of `x` induced by an `r`-step walk `q` from `x` to `u = walkEnd G x q`. -/
def walkOpinion {V Alph : Type*} {d M : ℕ} (G : RegularGraph V d)
    (Φ : V → LocalView d M Alph) (x : V) (r : ℕ) (hr : r ≤ M) (q : Fin r → Fin d) : Alph :=
  Φ (walkEnd G x q) ⟨⟨r, Nat.lt_succ_of_le hr⟩, revWalk G x q⟩

lemma localView_congr {d M : ℕ} {Alph : Type*} (v : LocalView d M Alph)
    {k1 k2 : ℕ} (hk1 : k1 < M + 1) (hk2 : k2 < M + 1) (heq : k1 = k2)
    (p1 : Fin k1 → Fin d) (p2 : Fin k2 → Fin d)
    (hp : ∀ j : Fin k1, p1 j = p2 ⟨j.1, by omega⟩) :
    v ⟨⟨k1, hk1⟩, p1⟩ = v ⟨⟨k2, hk2⟩, p2⟩ := by
  subst heq
  congr 1
  congr 1
  exact funext hp

/-- Summing a function of the truncated length-`(L + 1)` prefix over all padded walks of length
`2 * t` introduces the exact multiplicity factor `d^(2 * t - (L + 1))`. -/
lemma dinur_pad_sum {V : Type*} [Fintype V] {d t : ℕ} (L : Fin (2 * t))
    (f : V → (Fin (L.1 + 1) → Fin d) → ℝ) :
    ∑ u : V, ∑ w : Fin (2 * t) → Fin d, f u (truncWalk L w) =
      (d : ℝ) ^ (2 * t - (L.1 + 1)) * ∑ u : V, ∑ w : Fin (L.1 + 1) → Fin d, f u w := by
  let r := 2 * t - (L.1 + 1)
  let ePad : (Fin (2 * t) → Fin d) ≃ (Fin (L.1 + 1) → Fin d) × (Fin r → Fin d) :=
    { toFun := fun w => (truncWalk L w, fun m => w ⟨L.1 + 1 + m.1, by omega⟩)
      invFun := fun ⟨w1, w2⟩ => fun m =>
        if hm : m.1 < L.1 + 1 then w1 ⟨m.1, hm⟩ else w2 ⟨m.1 - (L.1 + 1), by omega⟩
      left_inv := fun w => by
        funext m
        dsimp only [truncWalk, walkPrefix]
        split_ifs with hm
        · rfl
        · congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun ⟨w1, w2⟩ => by
        refine Prod.ext ?_ ?_
        · funext m; simp [truncWalk, walkPrefix, m.2]
        · funext m
          dsimp only
          split_ifs with hm
          · omega
          · congr 1; apply Fin.ext; dsimp only; omega }
  have hinner : ∀ u : V,
      ∑ w : Fin (2 * t) → Fin d, f u (truncWalk L w) =
        (d : ℝ) ^ r * ∑ w : Fin (L.1 + 1) → Fin d, f u w := by
    intro u
    calc
      ∑ w : Fin (2 * t) → Fin d, f u (truncWalk L w)
          = ∑ p : (Fin (L.1 + 1) → Fin d) × (Fin r → Fin d), f u p.1 :=
            Fintype.sum_equiv ePad _ _ (fun _ => rfl)
      _ = ∑ w1 : Fin (L.1 + 1) → Fin d, ∑ _w2 : Fin r → Fin d, f u w1 :=
            Fintype.sum_prod_type _
      _ = (d : ℝ) ^ r * ∑ w1 : Fin (L.1 + 1) → Fin d, f u w1 := by
            simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
              Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
            rw [← Finset.mul_sum]
  simp_rw [hinner, ← Finset.mul_sum]
  rfl

/-- Exact evaluation of the `(r1, r2)`-step detected-fault sum via `splitWalkEquiv`:
conditioning on the `r1`-th edge `e = (x, i)` makes the left `r1`-step walk from `x` and
the right `r2`-step walk from `nbr x i` completely independent. -/
lemma dinur_term_split {V Alph : Type*} [Fintype V] [DecidableEq V] [Fintype Alph] [DecidableEq Alph]
    {d t : ℕ} (hd : 0 < d) (G : RegularGraph V d)
    (Φ : V → LocalView d (2 * t) Alph) (σ : V → Alph) (F : Finset (V × Fin d))
    (r1 r2 : Fin t) :
    let len := r1.1 + r2.1 + 1
    let opinProb : V → Fin t → Alph → ℝ := fun x r a =>
      ((Finset.univ.filter (fun q : Fin r.1 → Fin d =>
        walkOpinion G Φ x r.1 (by omega) q = a)).card : ℝ) / ((d : ℝ) ^ r.1)
    (∑ u : V, ∑ w : Fin len → Fin d,
      if (walkVertex G u w r1.1 (by omega), w ⟨r1.1, by omega⟩) ∈ F ∧
         Φ u ⟨⟨r1.1, by omega⟩, walkPrefix w r1.1 (by omega)⟩ =
           σ (walkVertex G u w r1.1 (by omega)) ∧
         Φ (walkEnd G u w)
           ⟨⟨len - 1 - r1.1, by omega⟩,
             walkPrefix (revWalk G u w) (len - 1 - r1.1) (by omega)⟩ =
           σ (G.nbr (walkVertex G u w r1.1 (by omega)) (w ⟨r1.1, by omega⟩))
      then (1 : ℝ) else 0) =
    (d : ℝ) ^ (r1.1 + r2.1) *
      ∑ e ∈ F, opinProb e.1 r1 (σ e.1) * opinProb (G.nbr e.1 e.2) r2 (σ (G.nbr e.1 e.2)) := by
  intro len opinProb
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hlen_eq : len = r1.1 + 1 + r2.1 := by dsimp only [len]; omega
  let eCast : (V × (Fin len → Fin d)) ≃ (V × (Fin (r1.1 + 1 + r2.1) → Fin d)) :=
    Equiv.prodCongr (Equiv.refl V) (Equiv.arrowCongr (finCongr hlen_eq) (Equiv.refl (Fin d)))
  let eAll := eCast.trans (splitWalkEquiv G r1.1 r2.1)
  have hrew_fn : ∀ p : V × (Fin len → Fin d),
      (if (walkVertex G p.1 p.2 r1.1 (by omega), p.2 ⟨r1.1, by omega⟩) ∈ F ∧
          Φ p.1 ⟨⟨r1.1, by omega⟩, walkPrefix p.2 r1.1 (by omega)⟩ =
            σ (walkVertex G p.1 p.2 r1.1 (by omega)) ∧
          Φ (walkEnd G p.1 p.2)
            ⟨⟨len - 1 - r1.1, by omega⟩,
              walkPrefix (revWalk G p.1 p.2) (len - 1 - r1.1) (by omega)⟩ =
            σ (G.nbr (walkVertex G p.1 p.2 r1.1 (by omega)) (p.2 ⟨r1.1, by omega⟩))
       then (1 : ℝ) else 0) =
      (if ((eAll p).1, (eAll p).2.1) ∈ F ∧
          walkOpinion G Φ (eAll p).1 r1.1 (by omega) (eAll p).2.2.1 = σ (eAll p).1 ∧
          walkOpinion G Φ (G.nbr (eAll p).1 (eAll p).2.1) r2.1 (by omega)
            (eAll p).2.2.2 = σ (G.nbr (eAll p).1 (eAll p).2.1)
       then (1 : ℝ) else 0) := by
    intro p
    have hp := eAll.symm_apply_apply p
    generalize hq : eAll p = q at hp ⊢
    rcases q with ⟨x, i, q1, q2⟩
    rw [← hp]
    let w0 := joinWalk (revWalk G x q1) i q2
    let u0 := walkEnd G x q1
    let w_len : Fin len → Fin d := fun j => w0 ⟨j.1, by omega⟩
    have hsymm : eAll.symm (x, i, q1, q2) = (u0, w_len) := by
      refine Prod.ext rfl ?_
      funext j
      rfl
    rw [hsymm]
    dsimp only
    have hw_pref : walkPrefix w_len r1.1 (by omega) = revWalk G x q1 := by
      funext j
      simp [w_len, w0, walkPrefix, joinWalk, j.2]
    have hvert : walkVertex G u0 w_len r1.1 (by omega) = x := by
      unfold walkVertex
      rw [hw_pref]
      exact walkEnd_revWalk G x q1
    have hstep_i : w_len ⟨r1.1, by omega⟩ = i := by
      simp [w_len, w0, joinWalk]
    have hend : walkEnd G u0 w_len = walkEnd G (G.nbr x i) q2 := by
      rw [walkEnd_cast G hlen_eq u0 w_len w0 (fun _ => rfl)]
      rw [walkEnd_joinWalk, walkEnd_revWalk]
    have hrev_val :
        Φ (walkEnd G u0 w_len)
          ⟨⟨len - 1 - r1.1, by omega⟩,
            walkPrefix (revWalk G u0 w_len) (len - 1 - r1.1) (by omega)⟩ =
        walkOpinion G Φ (G.nbr x i) r2.1 (by omega) q2 := by
      rw [hend]
      unfold walkOpinion
      refine localView_congr (Φ (walkEnd G (G.nbr x i) q2)) (by omega) (by omega)
        (by dsimp only [len]; omega) _ _ (fun j => ?_)
      unfold walkPrefix
      rw [revWalk_cast G hlen_eq u0 w_len w0 (fun _ => rfl)]
      have hpr := congrFun (walkPrefix_revWalk_joinWalk G u0
        (revWalk G x q1) i q2 (by omega)) ⟨j.1, by dsimp only [len] at j; omega⟩
      have hpr' : revWalk G u0 w0 ⟨j.1, by omega⟩ = revWalk G (G.nbr x i) q2 ⟨j.1, by omega⟩ := by
        simpa [walkPrefix, w0, u0, walkEnd_revWalk] using hpr
      exact hpr'
    refine if_congr ?_ rfl rfl
    rw [hvert, hstep_i, hw_pref, hrev_val]
    rfl
  rw [← Fintype.sum_prod_type']
  have hsum_eq :
      ∑ p : V × (Fin len → Fin d),
        (if (walkVertex G p.1 p.2 r1.1 (by omega), p.2 ⟨r1.1, by omega⟩) ∈ F ∧
            Φ p.1 ⟨⟨r1.1, by omega⟩, walkPrefix p.2 r1.1 (by omega)⟩ =
              σ (walkVertex G p.1 p.2 r1.1 (by omega)) ∧
            Φ (walkEnd G p.1 p.2)
              ⟨⟨len - 1 - r1.1, by omega⟩,
                walkPrefix (revWalk G p.1 p.2) (len - 1 - r1.1) (by omega)⟩ =
              σ (G.nbr (walkVertex G p.1 p.2 r1.1 (by omega)) (p.2 ⟨r1.1, by omega⟩))
         then (1 : ℝ) else 0) =
      ∑ q : V × Fin d × (Fin r1.1 → Fin d) × (Fin r2.1 → Fin d),
        (if (q.1, q.2.1) ∈ F ∧
            walkOpinion G Φ q.1 r1.1 (by omega) q.2.2.1 = σ q.1 ∧
            walkOpinion G Φ (G.nbr q.1 q.2.1) r2.1 (by omega) q.2.2.2 =
              σ (G.nbr q.1 q.2.1)
         then (1 : ℝ) else 0) :=
    Fintype.sum_equiv eAll _ _ hrew_fn
  rw [hsum_eq, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [← Fintype.sum_prod_type']
  have hfactor : ∀ e : V × Fin d,
      (∑ q1 : Fin r1.1 → Fin d, ∑ q2 : Fin r2.1 → Fin d,
        if e ∈ F ∧
           walkOpinion G Φ e.1 r1.1 (by omega) q1 = σ e.1 ∧
           walkOpinion G Φ (G.nbr e.1 e.2) r2.1 (by omega) q2 =
             σ (G.nbr e.1 e.2)
        then (1 : ℝ) else 0) =
      if e ∈ F then
        (d : ℝ) ^ (r1.1 + r2.1) *
          (opinProb e.1 r1 (σ e.1) * opinProb (G.nbr e.1 e.2) r2 (σ (G.nbr e.1 e.2)))
      else 0 := by
    intro e
    by_cases he : e ∈ F
    · simp only [he, true_and, ↓reduceIte]
      have hmul : ∀ (q1 : Fin r1.1 → Fin d) (q2 : Fin r2.1 → Fin d),
          (if walkOpinion G Φ e.1 r1.1 (by omega) q1 = σ e.1 ∧
              walkOpinion G Φ (G.nbr e.1 e.2) r2.1 (by omega) q2 =
                σ (G.nbr e.1 e.2)
           then (1 : ℝ) else 0) =
          (if walkOpinion G Φ e.1 r1.1 (by omega) q1 = σ e.1 then (1 : ℝ) else 0) *
          (if walkOpinion G Φ (G.nbr e.1 e.2) r2.1 (by omega) q2 =
                σ (G.nbr e.1 e.2) then (1 : ℝ) else 0) := by
        intro q1 q2
        split_ifs <;> simp_all
      simp_rw [hmul, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_boole]
      dsimp only [opinProb]
      have hd1 : (d : ℝ) ^ r1.1 ≠ 0 := ne_of_gt (pow_pos hd_pos r1.1)
      have hd2 : (d : ℝ) ^ r2.1 ≠ 0 := ne_of_gt (pow_pos hd_pos r2.1)
      rw [pow_add]
      field_simp [hd1, hd2]
    · simp [he]
  simp_rw [hfactor]
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  congr 1
  have hfilt : Finset.univ.filter (fun e : V × Fin d => e ∈ F) = F := by ext e; simp
  rw [hfilt]

/-- Pure algebraic Paley–Zygmund conclusion for Dinur's gap amplification step:
combines the first-moment lower bound `E[N] ≥ (t / (2 a²)) μ` and second-moment upper bound
`E[Z²] ≤ 4 t² μ² + (6 / g) t μ` via Cauchy–Schwarz `(E[N])² ≤ p_rej * E[Z²]` to deduce
`c * min (t * opt) 1 ≤ p_rej`. -/
lemma dinur_pz_algebra {t μ opt a g sumN sumZsq rej Ωcard : ℝ}
    (ht : 0 < t) (hμ : 0 < μ) (ha : 0 < a) (hg : 0 < g) (hΩ : 0 < Ωcard)
    (hopt : opt ≤ μ) (hrej_nonneg : 0 ≤ rej)
    (hN_ge : (t / (2 * a ^ 2)) * μ * Ωcard ≤ sumN)
    (hZsq_le : sumZsq ≤ (4 * t ^ 2 * μ ^ 2 + (6 / g) * t * μ) * Ωcard)
    (hcs : sumN ^ 2 ≤ rej * sumZsq) :
    (1 / (4 * a ^ 4 * (4 + 6 / g))) * min (t * opt) 1 ≤ rej / Ωcard := by
  set A := (t / (2 * a ^ 2)) * μ
  set B := 4 * t ^ 2 * μ ^ 2 + (6 / g) * t * μ
  have hA_pos : 0 < A := by positivity
  have hB_pos : 0 < B := by positivity
  have hPZ : A ^ 2 / B ≤ rej / Ωcard := by
    have h1 : (A * Ωcard) ^ 2 ≤ sumN ^ 2 := pow_le_pow_left₀ (by positivity) hN_ge 2
    have h2 : rej * sumZsq ≤ rej * (B * Ωcard) :=
      mul_le_mul_of_nonneg_left hZsq_le hrej_nonneg
    have h3 : A ^ 2 * Ωcard ^ 2 ≤ rej * B * Ωcard := by
      have := le_trans h1 (le_trans hcs h2)
      nlinarith
    have h4 : A ^ 2 * Ωcard ≤ rej * B := by nlinarith
    rw [div_le_div_iff₀ hB_pos hΩ]
    exact h4
  refine le_trans ?_ hPZ
  have hc_pos : 0 < 1 / (4 * a ^ 4 * (4 + 6 / g)) := by positivity
  have hmin_le : min (t * opt) 1 ≤ min (t * μ) 1 :=
    min_le_min (mul_le_mul_of_nonneg_left hopt (le_of_lt ht)) le_rfl
  refine le_trans (mul_le_mul_of_nonneg_left hmin_le (le_of_lt hc_pos)) ?_
  set x := t * μ
  have hx_pos : 0 < x := mul_pos ht hμ
  have hA2_div_B : A ^ 2 / B = x / (4 * a ^ 4 * (4 * x + 6 / g)) := by
    dsimp only [A, B, x]
    have ha_ne : a ≠ 0 := ne_of_gt ha
    have hg_ne : g ≠ 0 := ne_of_gt hg
    have hx_ne : t * μ ≠ 0 := ne_of_gt hx_pos
    have hB_ne : 4 * t ^ 2 * μ ^ 2 + 6 / g * t * μ ≠ 0 := ne_of_gt hB_pos
    have hden_ne : 4 * a ^ 4 * (4 * (t * μ) + 6 / g) ≠ 0 := by positivity
    field_simp [ha_ne, hg_ne, hx_ne, hB_ne, hden_ne]
    ring
  rw [hA2_div_B]
  have hD1_pos : 0 < 4 * a ^ 4 * (4 + 6 / g) := by positivity
  have hD2_pos : 0 < 4 * a ^ 4 * (4 * x + 6 / g) := by positivity
  by_cases hx1 : x ≤ 1
  · rw [min_eq_left hx1, one_div_mul_eq_div, div_le_div_iff₀ hD1_pos hD2_pos]
    have hden_le : 4 * a ^ 4 * (4 * x + 6 / g) ≤ 4 * a ^ 4 * (4 + 6 / g) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact mul_le_mul_of_nonneg_left hden_le (le_of_lt hx_pos)
  · push Not at hx1
    rw [min_eq_right (le_of_lt hx1), mul_one, div_le_div_iff₀ hD1_pos hD2_pos, one_mul]
    have h6_pos : 0 < 6 / g := by positivity
    have hlin : 4 * x + 6 / g ≤ x * (4 + 6 / g) := by nlinarith
    calc
      4 * a ^ 4 * (4 * x + 6 / g)
          ≤ 4 * a ^ 4 * (x * (4 + 6 / g)) := mul_le_mul_of_nonneg_left hlin (by positivity)
      _ = x * (4 * a ^ 4 * (4 + 6 / g)) := by ring

/-- **Dinur's Quantitative Gap Amplification Step** (Dinur 2007):
On a `d`-regular expander CSP `G` with spectral expansion `λ < d`, for every powering
parameter `t ≥ 1`,
`optUnsat (G^t) ≥ c * min (t * optUnsat G) 1`,
where `c = 1 / (4 * |Alph|^4 * (4 + 6 / (1 - λ / d))) > 0` depends only on `|Alph|` and the
spectral gap `1 - λ / d`. -/
theorem dinur_gap_amplification_step {V Alph : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype Alph] [DecidableEq Alph] [Nonempty Alph] {d : ℕ} (hd : 0 < d)
    (G : RegularCSP V Alph d) (lam : ℝ) (hexp : HasSpectralExpansion G.graph lam)
    (hlam_lt : lam < (d : ℝ)) (t : ℕ) (ht : 0 < t) :
    let c : ℝ := 1 / (4 * (Fintype.card Alph : ℝ) ^ 4 * (4 + 6 / (1 - lam / (d : ℝ))))
    c * min ((t : ℝ) * optUnsat G.toConstraintGraph) 1 ≤ optUnsat (dinurPower G t) := by
  intro c
  rw [le_optUnsat_iff]
  intro Φ
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hAlph_pos : (0 : ℝ) < (Fintype.card Alph : ℝ) := by positivity
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have h1mγ_pos : 0 < 1 - lam / (d : ℝ) := sub_pos.mpr ((div_lt_one hd_pos).mpr hlam_lt)
  -- Step 1: Plurality decoding `σ : V → Alph` over `r ∈ {0, ..., t - 1}` and `q : Fin r → Fin d`.
  let opinProb : V → Fin t → Alph → ℝ := fun x r a =>
    ((Finset.univ.filter (fun q : Fin r.1 → Fin d =>
      walkOpinion G.graph Φ x r.1 (by omega) q = a)).card : ℝ) / ((d : ℝ) ^ r.1)
  let score : V → Alph → ℝ := fun x a =>
    (∑ r : Fin t, opinProb x r a) / (t : ℝ)
  have hsum_score : ∀ x : V, ∑ a : Alph, score x a = 1 := by
    intro x
    unfold score
    rw [← Finset.sum_div, Finset.sum_comm]
    have hinner : ∀ r : Fin t, ∑ a : Alph, opinProb x r a = 1 := by
      intro r
      unfold opinProb
      rw [← Finset.sum_div]
      have hcard_sum :
          ∑ a : Alph, (Finset.univ.filter (fun q : Fin r.1 → Fin d =>
            walkOpinion G.graph Φ x r.1 (by omega) q = a)).card = d ^ r.1 := by
        have hpart := Finset.card_eq_sum_card_fiberwise
          (f := fun q : Fin r.1 → Fin d => walkOpinion G.graph Φ x r.1 (by omega) q)
          (s := (Finset.univ : Finset (Fin r.1 → Fin d)))
          (t := (Finset.univ : Finset Alph))
          (fun _ _ => Finset.mem_univ _)
        rw [Finset.card_univ, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin] at hpart
        exact hpart.symm
      have hcast :
          ∑ a : Alph, ((Finset.univ.filter (fun q : Fin r.1 → Fin d =>
            walkOpinion G.graph Φ x r.1 (by omega) q = a)).card : ℝ) = (d : ℝ) ^ r.1 := by
        exact_mod_cast hcard_sum
      rw [hcast, div_self (ne_of_gt (pow_pos hd_pos r.1))]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact div_self (ne_of_gt ht_pos)
  have hex_plurality : ∀ x : V, ∃ a : Alph, 1 / (Fintype.card Alph : ℝ) ≤ score x a := by
    intro x
    obtain ⟨a, _, hmax⟩ := Finset.exists_max_image Finset.univ (score x) Finset.univ_nonempty
    refine ⟨a, ?_⟩
    have hle : (1 : ℝ) ≤ (Fintype.card Alph : ℝ) * score x a := by
      calc
        (1 : ℝ) = ∑ b : Alph, score x b := (hsum_score x).symm
        _ ≤ ∑ _b : Alph, score x a := Finset.sum_le_sum (fun b _ => hmax b (Finset.mem_univ b))
        _ = (Fintype.card Alph : ℝ) * score x a := by simp
    exact (div_le_iff₀ hAlph_pos).mpr (by linarith)
  choose σ hσ_plur using hex_plurality
  have hsum_opin_ge : ∀ x : V, (t : ℝ) / (Fintype.card Alph : ℝ) ≤ ∑ r : Fin t, opinProb x r (σ x) := by
    intro x
    have h := hσ_plur x
    dsimp only [score] at h
    rw [le_div_iff₀ ht_pos] at h
    have heq : 1 / (Fintype.card Alph : ℝ) * (t : ℝ) = (t : ℝ) / (Fintype.card Alph : ℝ) := by ring
    linarith
  -- Step 2: Faulty edge set `F` violated by `σ`, with density `μ ≥ optUnsat G`.
  let F : Finset (V × Fin d) :=
    Finset.univ.filter (fun e : V × Fin d => G.pred e.1 e.2 (σ e.1) (σ (G.graph.nbr e.1 e.2)) = false)
  let μ : ℝ := (F.card : ℝ) / ((Fintype.card V : ℝ) * (d : ℝ))
  have hμ_ge_opt : optUnsat G.toConstraintGraph ≤ μ := by
    have hcard_pos : 0 < Fintype.card (V × Fin d) := by
      have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      exact Fintype.card_pos
    have hunsat : unsat G.toConstraintGraph σ = μ := by
      rw [RegularCSP.toConstraintGraph, unsat_ofFintype _ _ _ σ hcard_pos]
      simp [F, μ, Fintype.card_prod, Fintype.card_fin]
    rw [← hunsat]
    exact optUnsat_le G.toConstraintGraph σ
  have hμ_nonneg : 0 ≤ μ := by dsimp only [μ]; positivity
  by_cases hμ0 : μ = 0
  · have hopt0 : optUnsat G.toConstraintGraph = 0 :=
      le_antisymm (hμ0 ▸ hμ_ge_opt) (optUnsat_nonneg G.toConstraintGraph)
    rw [hopt0, mul_zero, min_eq_left (by norm_num : (0 : ℝ) ≤ 1), mul_zero]
    exact unsat_nonneg (dinurPower G t) Φ
  have hμ_pos : 0 < μ := lt_of_le_of_ne hμ_nonneg (Ne.symm hμ0)
  -- Step 3: Define detected-fault count `N` and total-fault count `Z` on `Ω`.
  let Ω := Fin (2 * t) × V × (Fin (2 * t) → Fin d)
  let hitStep : (L : Fin (2 * t)) → V → (Fin (L.1 + 1) → Fin d) → Fin (L.1 + 1) → ℝ :=
    fun L u w k =>
      if (walkVertex G.graph u w k.1 (Nat.le_of_lt k.2), w k) ∈ F ∧
         Φ u ⟨⟨k.1, by omega⟩, walkPrefix w k.1 (Nat.le_of_lt k.2)⟩ =
           σ (walkVertex G.graph u w k.1 (Nat.le_of_lt k.2)) ∧
         Φ (walkEnd G.graph u w)
           ⟨⟨L.1 + 1 - 1 - k.1, by omega⟩,
             walkPrefix (revWalk G.graph u w) (L.1 + 1 - 1 - k.1) (by omega)⟩ =
           σ (G.graph.nbr (walkVertex G.graph u w k.1 (Nat.le_of_lt k.2)) (w k))
      then (1 : ℝ) else 0
  let N : Ω → ℝ := fun ⟨L, u, w⟩ => ∑ k : Fin (L.1 + 1), hitStep L u (truncWalk L w) k
  let Z : Ω → ℝ := fun ⟨L, u, w⟩ =>
    ∑ k : Fin (L.1 + 1),
      if (walkVertex G.graph u (truncWalk L w) k.1 (Nat.le_of_lt k.2), truncWalk L w k) ∈ F
      then (1 : ℝ) else 0
  have hN_nonneg : ∀ ω : Ω, 0 ≤ N ω := fun ⟨L, u, w⟩ =>
    Finset.sum_nonneg (fun _ _ => by dsimp only [hitStep]; split_ifs <;> norm_num)
  have hN_le_Z : ∀ ω : Ω, N ω ≤ Z ω := fun ⟨L, u, w⟩ =>
    Finset.sum_le_sum (fun _ _ => by dsimp only [hitStep]; split_ifs <;> simp_all)
  let Rej : Finset Ω := Finset.univ.filter (fun e : Ω =>
    dinurEdgePred G e.1 e.2.1 e.2.2 (Φ e.2.1)
      (Φ (walkEnd G.graph e.2.1 (truncWalk e.1 e.2.2))) = false)
  have hpos_sub_Rej : Finset.univ.filter (fun ω : Ω => 0 < N ω) ⊆ Rej := by
    intro ⟨L, u, w⟩ hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    simp only [Rej, Finset.mem_filter, Finset.mem_univ, true_and]
    have hex : ∃ k : Fin (L.1 + 1),
        (walkVertex G.graph u (truncWalk L w) k.1 (Nat.le_of_lt k.2), truncWalk L w k) ∈ F ∧
        Φ u ⟨⟨k.1, by omega⟩, walkPrefix (truncWalk L w) k.1 (Nat.le_of_lt k.2)⟩ =
          σ (walkVertex G.graph u (truncWalk L w) k.1 (Nat.le_of_lt k.2)) ∧
        Φ (walkEnd G.graph u (truncWalk L w))
          ⟨⟨L.1 + 1 - 1 - k.1, by omega⟩,
            walkPrefix (revWalk G.graph u (truncWalk L w)) (L.1 + 1 - 1 - k.1) (by omega)⟩ =
          σ (G.graph.nbr (walkVertex G.graph u (truncWalk L w) k.1 (Nat.le_of_lt k.2))
            (truncWalk L w k)) := by
      by_contra hall
      push Not at hall
      have hN0 : N (L, u, w) = 0 := by
        dsimp only [N, hitStep]
        refine Finset.sum_eq_zero (fun k _ => ?_)
        split_ifs with hc
        · exact absurd hc.2.2 (hall k hc.1 hc.2.1)
        · rfl
      linarith
    rcases hex with ⟨k, hkF, hka, hkb⟩
    have hFpred : G.pred (walkVertex G.graph u (truncWalk L w) k.1 (Nat.le_of_lt k.2))
        (truncWalk L w k)
        (σ (walkVertex G.graph u (truncWalk L w) k.1 (Nat.le_of_lt k.2)))
        (σ (G.graph.nbr (walkVertex G.graph u (truncWalk L w) k.1 (Nat.le_of_lt k.2))
          (truncWalk L w k))) = false := (Finset.mem_filter.mp hkF).2
    unfold dinurEdgePred
    rw [decide_eq_false_iff_not]
    intro hall
    have hk_true := hall k
    rw [hka, hkb, hFpred] at hk_true
    exact Bool.false_ne_true hk_true
  have hcard_Ω : Fintype.card Ω = 2 * t * Fintype.card V * d ^ (2 * t) := by
    simp only [Ω, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
      Finset.card_univ]
    ring
  have hcard_Ω_pos : 0 < Fintype.card Ω := by
    rw [hcard_Ω]
    have := Fintype.card_pos (α := V)
    positivity
  have hΩ_real : (Fintype.card Ω : ℝ) =
      (2 * t : ℝ) * (Fintype.card V : ℝ) * (d : ℝ) ^ (2 * t) := by
    exact_mod_cast hcard_Ω
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by positivity
  -- Step 4: Lower bound on `∑ ω, N ω`!
  let term : (Σ L : Fin (2 * t), Fin (L.1 + 1)) → ℝ := fun ⟨L, k⟩ =>
    (d : ℝ) ^ (2 * t - (L.1 + 1)) *
      ∑ u : V, ∑ w : Fin (L.1 + 1) → Fin d, hitStep L u w k
  have hsum_N_eq_sigma : ∑ ω : Ω, N ω = ∑ p : Σ L : Fin (2 * t), Fin (L.1 + 1), term p := by
    rw [Fintype.sum_prod_type]
    have hL : ∀ L : Fin (2 * t),
        ∑ p : V × (Fin (2 * t) → Fin d), N (L, p) =
          ∑ k : Fin (L.1 + 1), term ⟨L, k⟩ := by
      intro L
      rw [Fintype.sum_prod_type]
      have hpad := dinur_pad_sum L (fun u w_t => ∑ k : Fin (L.1 + 1), hitStep L u w_t k)
      change ∑ u : V, ∑ w : Fin (2 * t) → Fin d, ∑ k : Fin (L.1 + 1), hitStep L u (truncWalk L w) k = _
      rw [hpad]
      have hswap :
          ∑ u : V, ∑ w : Fin (L.1 + 1) → Fin d, ∑ k : Fin (L.1 + 1), hitStep L u w k =
          ∑ k : Fin (L.1 + 1), ∑ u : V, ∑ w : Fin (L.1 + 1) → Fin d, hitStep L u w k := by
        trans ∑ u : V, ∑ k : Fin (L.1 + 1), ∑ w : Fin (L.1 + 1) → Fin d, hitStep L u w k
        · exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        · exact Finset.sum_comm
      rw [hswap, Finset.mul_sum]
    simp_rw [hL]
    exact (Fintype.sum_sigma term).symm
  have hsum_N_ge :
      ((t : ℝ) / (2 * (Fintype.card Alph : ℝ) ^ 2)) * μ * (Fintype.card Ω : ℝ) ≤
        ∑ ω : Ω, N ω := by
    rw [hsum_N_eq_sigma]
    have hterm_nonneg : ∀ p : Σ L : Fin (2 * t), Fin (L.1 + 1), 0 ≤ term p :=
      fun ⟨L, k⟩ => mul_nonneg (by positivity)
        (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by
          dsimp only [hitStep]; split_ifs <;> norm_num)))
    let emb : (Fin t × Fin t) → (Σ L : Fin (2 * t), Fin (L.1 + 1)) :=
      fun ⟨r1, r2⟩ => ⟨⟨r1.1 + r2.1, by omega⟩, ⟨r1.1, Nat.lt_succ_of_le (Nat.le_add_right r1.1 r2.1)⟩⟩
    have hemb_inj : Function.Injective emb := by
      intro ⟨a1, a2⟩ ⟨b1, b2⟩ heq
      have hL : a1.1 + a2.1 = b1.1 + b2.1 :=
        congrArg (fun p : Σ L : Fin (2 * t), Fin (L.1 + 1) => p.1.1) heq
      have hk : a1.1 = b1.1 :=
        congrArg (fun p : Σ L : Fin (2 * t), Fin (L.1 + 1) => p.2.1) heq
      have ha2 : a2.1 = b2.1 := by omega
      exact Prod.ext (Fin.ext hk) (Fin.ext ha2)
    have hsub_sum :
        ∑ p : Fin t × Fin t, term (emb p) ≤
          ∑ p : Σ L : Fin (2 * t), Fin (L.1 + 1), term p := by
      have himg :
          ∑ p : Fin t × Fin t, term (emb p) =
            ∑ q ∈ Finset.univ.image emb, term q :=
        (Finset.sum_image (f := term) (g := emb) (fun a _ b _ hab => hemb_inj hab)).symm
      rw [himg]
      exact Finset.sum_le_univ_sum_of_nonneg hterm_nonneg
    refine le_trans ?_ hsub_sum
    rw [Fintype.sum_prod_type]
    have heval : ∀ (r1 r2 : Fin t),
        term (emb (r1, r2)) =
          (d : ℝ) ^ (2 * t - 1) *
            ∑ e ∈ F, opinProb e.1 r1 (σ e.1) *
              opinProb (G.graph.nbr e.1 e.2) r2 (σ (G.graph.nbr e.1 e.2)) := by
      intro r1 r2
      dsimp only [term, emb, hitStep]
      rw [dinur_term_split hd G.graph Φ σ F r1 r2]
      rw [← mul_assoc, ← pow_add]
      congr 2
      omega
    simp_rw [heval, ← Finset.mul_sum]
    have hswapF :
        ∑ r1 : Fin t, ∑ r2 : Fin t, ∑ e ∈ F,
          opinProb e.1 r1 (σ e.1) *
            opinProb (G.graph.nbr e.1 e.2) r2 (σ (G.graph.nbr e.1 e.2)) =
        ∑ e ∈ F,
          (∑ r1 : Fin t, opinProb e.1 r1 (σ e.1)) *
          (∑ r2 : Fin t, opinProb (G.graph.nbr e.1 e.2) r2 (σ (G.graph.nbr e.1 e.2))) := by
      have h1 : ∀ r1 : Fin t,
          ∑ r2 : Fin t, ∑ e ∈ F,
            opinProb e.1 r1 (σ e.1) *
              opinProb (G.graph.nbr e.1 e.2) r2 (σ (G.graph.nbr e.1 e.2)) =
          ∑ e ∈ F, ∑ r2 : Fin t,
            opinProb e.1 r1 (σ e.1) *
              opinProb (G.graph.nbr e.1 e.2) r2 (σ (G.graph.nbr e.1 e.2)) :=
        fun _ => Finset.sum_comm
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hswapF]
    have hF_ge :
        (F.card : ℝ) * ((t : ℝ) / (Fintype.card Alph : ℝ)) ^ 2 ≤
          ∑ e ∈ F,
            (∑ r1 : Fin t, opinProb e.1 r1 (σ e.1)) *
            (∑ r2 : Fin t, opinProb (G.graph.nbr e.1 e.2) r2 (σ (G.graph.nbr e.1 e.2))) := by
      calc
        (F.card : ℝ) * ((t : ℝ) / (Fintype.card Alph : ℝ)) ^ 2
            = ∑ _e ∈ F, ((t : ℝ) / (Fintype.card Alph : ℝ)) * ((t : ℝ) / (Fintype.card Alph : ℝ)) := by
              simp [sq]
        _ ≤ ∑ e ∈ F,
              (∑ r1 : Fin t, opinProb e.1 r1 (σ e.1)) *
              (∑ r2 : Fin t, opinProb (G.graph.nbr e.1 e.2) r2 (σ (G.graph.nbr e.1 e.2))) := by
              refine Finset.sum_le_sum (fun e _ => ?_)
              exact mul_le_mul (hsum_opin_ge e.1) (hsum_opin_ge (G.graph.nbr e.1 e.2))
                (by positivity) (Finset.sum_nonneg (fun r _ => by dsimp only [opinProb]; positivity))
    have hmul_ge := mul_le_mul_of_nonneg_left hF_ge (pow_nonneg (le_of_lt hd_pos) (2 * t - 1))
    refine le_trans ?_ hmul_ge
    rw [hΩ_real]
    have hF_eq : (F.card : ℝ) = (Fintype.card V : ℝ) * (d : ℝ) * μ :=
      (mul_div_cancel₀ (F.card : ℝ) (mul_ne_zero (ne_of_gt hn_pos) (ne_of_gt hd_pos))).symm
    rw [hF_eq]
    have hpow : (d : ℝ) ^ (2 * t - 1) * (d : ℝ) = (d : ℝ) ^ (2 * t) := by
      rw [← pow_succ]
      congr 1
      omega
    have hAlph_ne : (Fintype.card Alph : ℝ) ≠ 0 := ne_of_gt hAlph_pos
    exact le_of_eq (by
      calc
        ((t : ℝ) / (2 * (Fintype.card Alph : ℝ) ^ 2)) * μ *
            ((2 * (t : ℝ)) * (Fintype.card V : ℝ) * (d : ℝ) ^ (2 * t))
            = (d : ℝ) ^ (2 * t) * ((Fintype.card V : ℝ) * μ * ((t : ℝ) / (Fintype.card Alph : ℝ)) ^ 2) := by
              field_simp [hAlph_ne]
        _ = ((d : ℝ) ^ (2 * t - 1) * (d : ℝ)) *
              ((Fintype.card V : ℝ) * μ * ((t : ℝ) / (Fintype.card Alph : ℝ)) ^ 2) := by
              rw [hpow]
        _ = (d : ℝ) ^ (2 * t - 1) *
              ((Fintype.card V : ℝ) * (d : ℝ) * μ * ((t : ℝ) / (Fintype.card Alph : ℝ)) ^ 2) := by
              ring)
  -- Step 5: Upper bound on `∑ ω, (Z ω)^2` via `sum_walk_hit_sq_le`!
  have hsum_Zsq_le :
      ∑ ω : Ω, (Z ω) ^ 2 ≤
        (4 * (t : ℝ) ^ 2 * μ ^ 2 + (6 / (1 - lam / (d : ℝ))) * (t : ℝ) * μ) *
          (Fintype.card Ω : ℝ) := by
    rw [Fintype.sum_prod_type]
    have hL_le : ∀ L : Fin (2 * t),
        ∑ p : V × (Fin (2 * t) → Fin d), (Z (L, p)) ^ 2 ≤
          (Fintype.card V : ℝ) * (d : ℝ) ^ (2 * t) *
            (4 * (t : ℝ) ^ 2 * μ ^ 2 + (6 / (1 - lam / (d : ℝ))) * (t : ℝ) * μ) := by
      intro L
      rw [Fintype.sum_prod_type]
      rw [dinur_pad_sum L (fun u w =>
        (∑ k : Fin (L.1 + 1),
          if (walkVertex G.graph u w k.1 (Nat.le_of_lt k.2), w k) ∈ F then (1 : ℝ) else 0) ^ 2)]
      have hhit := sum_walk_hit_sq_le hd G.graph lam hexp hlam_lt F (L := L.1 + 1)
      have hmul := mul_le_mul_of_nonneg_left hhit (pow_nonneg (le_of_lt hd_pos) (2 * t - (L.1 + 1)))
      refine le_trans hmul ?_
      have hpow : (d : ℝ) ^ (2 * t - (L.1 + 1)) * (d : ℝ) ^ (L.1 + 1) = (d : ℝ) ^ (2 * t) := by
        rw [← pow_add]
        congr 1
        omega
      have hlen_le : ((L.1 + 1 : ℕ) : ℝ) ≤ 2 * (t : ℝ) := by
        have : L.1 + 1 ≤ 2 * t := L.2
        exact_mod_cast this
      have hsq_le : ((L.1 + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (t : ℝ) ^ 2 := by nlinarith
      have hinner_le :
          ((L.1 + 1 : ℕ) : ℝ) ^ 2 * μ ^ 2 +
            (3 / (1 - lam / (d : ℝ))) * ((L.1 + 1 : ℕ) : ℝ) * μ ≤
          4 * (t : ℝ) ^ 2 * μ ^ 2 + (6 / (1 - lam / (d : ℝ))) * (t : ℝ) * μ := by
        have h1 : ((L.1 + 1 : ℕ) : ℝ) ^ 2 * μ ^ 2 ≤ 4 * (t : ℝ) ^ 2 * μ ^ 2 :=
          mul_le_mul_of_nonneg_right hsq_le (sq_nonneg μ)
        have h2 : (3 / (1 - lam / (d : ℝ))) * ((L.1 + 1 : ℕ) : ℝ) * μ ≤
            (3 / (1 - lam / (d : ℝ))) * (2 * (t : ℝ)) * μ := by
          have : 0 ≤ (3 / (1 - lam / (d : ℝ))) * μ := by positivity
          nlinarith
        have h2' : (3 / (1 - lam / (d : ℝ))) * (2 * (t : ℝ)) * μ =
            (6 / (1 - lam / (d : ℝ))) * (t : ℝ) * μ := by ring
        linarith
      calc
        (d : ℝ) ^ (2 * t - (L.1 + 1)) *
          ((Fintype.card V : ℝ) * (d : ℝ) ^ (L.1 + 1) *
            (((L.1 + 1 : ℕ) : ℝ) ^ 2 * μ ^ 2 +
              (3 / (1 - lam / (d : ℝ))) * ((L.1 + 1 : ℕ) : ℝ) * μ))
            = (Fintype.card V : ℝ) * ((d : ℝ) ^ (2 * t - (L.1 + 1)) * (d : ℝ) ^ (L.1 + 1)) *
                (((L.1 + 1 : ℕ) : ℝ) ^ 2 * μ ^ 2 +
                  (3 / (1 - lam / (d : ℝ))) * ((L.1 + 1 : ℕ) : ℝ) * μ) := by ring
        _ = (Fintype.card V : ℝ) * (d : ℝ) ^ (2 * t) *
              (((L.1 + 1 : ℕ) : ℝ) ^ 2 * μ ^ 2 +
                (3 / (1 - lam / (d : ℝ))) * ((L.1 + 1 : ℕ) : ℝ) * μ) := by rw [hpow]
        _ ≤ (Fintype.card V : ℝ) * (d : ℝ) ^ (2 * t) *
              (4 * (t : ℝ) ^ 2 * μ ^ 2 + (6 / (1 - lam / (d : ℝ))) * (t : ℝ) * μ) :=
            mul_le_mul_of_nonneg_left hinner_le (by positivity)
    calc
      ∑ L : Fin (2 * t), ∑ p : V × (Fin (2 * t) → Fin d), (Z (L, p)) ^ 2
          ≤ ∑ _L : Fin (2 * t),
              (Fintype.card V : ℝ) * (d : ℝ) ^ (2 * t) *
                (4 * (t : ℝ) ^ 2 * μ ^ 2 + (6 / (1 - lam / (d : ℝ))) * (t : ℝ) * μ) :=
            Finset.sum_le_sum (fun L _ => hL_le L)
      _ = (4 * (t : ℝ) ^ 2 * μ ^ 2 + (6 / (1 - lam / (d : ℝ))) * (t : ℝ) * μ) *
            (Fintype.card Ω : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hΩ_real]
          push_cast
          ring
  -- Step 6: Paley–Zygmund (Cauchy–Schwarz) on `N` via `dinur_pz_algebra`!
  let S_pos := Finset.univ.filter (fun ω : Ω => 0 < N ω)
  have hsum_N_eq : ∑ ω : Ω, N ω = ∑ ω ∈ S_pos, (1 : ℝ) * N ω := by
    simp only [one_mul, S_pos, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    split_ifs with hpos
    · rfl
    · have h0 := hN_nonneg ω
      linarith
  have hcs : (∑ ω : Ω, N ω) ^ 2 ≤ (Rej.card : ℝ) * ∑ ω : Ω, (Z ω) ^ 2 := by
    rw [hsum_N_eq]
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq S_pos (fun _ => (1 : ℝ)) N
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    have hS_le_Rej : (S_pos.card : ℝ) ≤ (Rej.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hpos_sub_Rej
    refine le_trans h1 ?_
    refine mul_le_mul hS_le_Rej ?_ (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)
    calc
      ∑ ω ∈ S_pos, (N ω) ^ 2
          ≤ ∑ ω ∈ S_pos, (Z ω) ^ 2 :=
            Finset.sum_le_sum (fun ω _ => sq_le_sq' (by linarith [hN_nonneg ω, hN_le_Z ω]) (hN_le_Z ω))
      _ ≤ ∑ ω : Ω, (Z ω) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
  have hunsat_eq : unsat (dinurPower G t) Φ = (Rej.card : ℝ) / (Fintype.card Ω : ℝ) := by
    rw [dinurPower, unsat_ofFintype _ _ _ Φ hcard_Ω_pos]
  rw [hunsat_eq]
  exact dinur_pz_algebra ht_pos hμ_pos hAlph_pos h1mγ_pos hΩ_pos hμ_ge_opt
    (Nat.cast_nonneg _) hsum_N_ge hsum_Zsq_le hcs

end DinurGapAmplification

/-! ### Gap-2CSP ↔ 2-Query PCP Equivalence -/

section GapCSPEquivalence

/-- A non-adaptive 2-query PCP verifier over alphabet `Alph` with proof length `proofLen` and
`numCoins > 0` uniformly random coin outcomes. -/
structure TwoQueryVerifier (Alph : Type*) where
  proofLen : ℕ
  numCoins : ℕ
  numCoins_pos : 0 < numCoins
  q1 : Fin numCoins → Fin proofLen
  q2 : Fin numCoins → Fin proofLen
  accept : Fin numCoins → Alph → Alph → Bool

/-- Acceptance probability of a 2-query PCP verifier on a proof `π : Fin proofLen → Alph`. -/
noncomputable def TwoQueryVerifier.acceptProb {Alph : Type*} (V : TwoQueryVerifier Alph)
    (π : Fin V.proofLen → Alph) : ℝ :=
  ((Finset.univ.filter (fun r : Fin V.numCoins =>
      V.accept r (π (V.q1 r)) (π (V.q2 r)) = true)).card : ℝ) / (V.numCoins : ℝ)

/-- Convert a 2-query PCP verifier into an equivalent 2-CSP constraint graph. -/
def TwoQueryVerifier.toConstraintGraph {Alph : Type*} (V : TwoQueryVerifier Alph) :
    ConstraintGraph (Fin V.proofLen) Alph where
  numEdges := V.numCoins
  src := V.q1
  dst := V.q2
  pred := V.accept

/-- Exact complementarity between constraint-graph unsatisfiability and 2-query PCP acceptance:
`unsat V.toConstraintGraph π = 1 - V.acceptProb π`. -/
theorem unsat_toConstraintGraph_eq_one_sub_acceptProb {Alph : Type*} (V : TwoQueryVerifier Alph)
    (π : Fin V.proofLen → Alph) :
    unsat V.toConstraintGraph π = 1 - V.acceptProb π := by
  unfold unsat unsatCount TwoQueryVerifier.toConstraintGraph TwoQueryVerifier.acceptProb
  dsimp only
  have hne_nat : V.numCoins ≠ 0 := Nat.ne_of_gt V.numCoins_pos
  have hne : (V.numCoins : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne_nat
  simp only [hne_nat, ↓reduceIte]
  have hpart := card_filter_add_card_filter_not (Finset.univ : Finset (Fin V.numCoins))
    (fun r => V.accept r (π (V.q1 r)) (π (V.q2 r)) = true)
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  have hfalse :
      Finset.univ.filter (fun r : Fin V.numCoins => ¬ V.accept r (π (V.q1 r)) (π (V.q2 r)) = true) =
      Finset.univ.filter (fun r : Fin V.numCoins => V.accept r (π (V.q1 r)) (π (V.q2 r)) = false) := by
    ext r
    simp [Bool.not_eq_true]
  rw [hfalse] at hpart
  have hreal :
      ((Finset.univ.filter (fun r : Fin V.numCoins =>
          V.accept r (π (V.q1 r)) (π (V.q2 r)) = true)).card : ℝ) +
      ((Finset.univ.filter (fun r : Fin V.numCoins =>
          V.accept r (π (V.q1 r)) (π (V.q2 r)) = false)).card : ℝ) = (V.numCoins : ℝ) := by
    exact_mod_cast hpart
  field_simp [hne]
  linarith

/-- Convert a nonempty 2-CSP constraint graph on `Fin n` into a 2-query PCP verifier. -/
def ConstraintGraph.toTwoQueryVerifier {n : ℕ} {Alph : Type*}
    (G : ConstraintGraph (Fin n) Alph) (hpos : 0 < G.numEdges) : TwoQueryVerifier Alph where
  proofLen := n
  numCoins := G.numEdges
  numCoins_pos := hpos
  q1 := G.src
  q2 := G.dst
  accept := G.pred

theorem acceptProb_toTwoQueryVerifier_eq_one_sub_unsat {n : ℕ} {Alph : Type*}
    (G : ConstraintGraph (Fin n) Alph) (hpos : 0 < G.numEdges) (π : Fin n → Alph) :
    (G.toTwoQueryVerifier hpos).acceptProb π = 1 - unsat G π := by
  have h := unsat_toConstraintGraph_eq_one_sub_acceptProb (G.toTwoQueryVerifier hpos) π
  change unsat G π = 1 - (G.toTwoQueryVerifier hpos).acceptProb π at h
  linarith

/-- Language `L` has a polynomial-size 2-query PCP over alphabet `Alph` with completeness `1` and
soundness `1 - ε`. -/
def InTwoQueryPCP {Input : Type*} (L : Input → Prop) (size : Input → ℕ)
    (Alph : Type*) (ε : ℝ) : Prop :=
  ∃ (V : Input → TwoQueryVerifier Alph) (k : ℕ),
    (∀ x, (V x).proofLen ≤ (size x + 2) ^ k ∧ (V x).numCoins ≤ (size x + 2) ^ k) ∧
    (∀ x, L x → ∃ π, (V x).acceptProb π = 1) ∧
    (∀ x, ¬ L x → ∀ π, (V x).acceptProb π ≤ 1 - ε)

/-- Language `L` has a polynomial-size reduction to `Gap-2CSP(1, 1 - ε)` over alphabet `Alph`
(i.e. `optUnsat = 0` on YES instances and `optUnsat ≥ ε` on NO instances). -/
def ReducesToGap2CSP {Input : Type*} (L : Input → Prop) (size : Input → ℕ)
    (Alph : Type*) [Fintype Alph] [Nonempty Alph] (ε : ℝ) : Prop :=
  ∃ (n : Input → ℕ) (G : (x : Input) → ConstraintGraph (Fin (n x)) Alph) (k : ℕ),
    (∀ x, 0 < (G x).numEdges) ∧
    (∀ x, n x ≤ (size x + 2) ^ k ∧ (G x).numEdges ≤ (size x + 2) ^ k) ∧
    (∀ x, L x → optUnsat (G x) = 0) ∧
    (∀ x, ¬ L x → ε ≤ optUnsat (G x))

/-- **Gap-2CSP ↔ PCP Equivalence**:
A polynomial-size 2-query PCP with completeness `1` and soundness `1 - ε` is equivalent to a
polynomial-size reduction to `Gap-2CSP(1, 1 - ε)`. -/
theorem pcp_iff_gap_csp {Input : Type*} (L : Input → Prop) (size : Input → ℕ)
    (Alph : Type*) [Fintype Alph] [Nonempty Alph] (ε : ℝ) :
    InTwoQueryPCP L size Alph ε ↔ ReducesToGap2CSP L size Alph ε := by
  constructor
  · rintro ⟨V, k, hpoly, hcomp, hsound⟩
    refine ⟨fun x => (V x).proofLen, fun x => (V x).toConstraintGraph, k,
      fun x => (V x).numCoins_pos, hpoly, ?_, ?_⟩
    · intro x hx
      rw [optUnsat_eq_zero_iff]
      obtain ⟨π, hπ⟩ := hcomp x hx
      refine ⟨π, ?_⟩
      rw [unsat_toConstraintGraph_eq_one_sub_acceptProb, hπ, sub_self]
    · intro x hx
      rw [le_optUnsat_iff]
      intro π
      rw [unsat_toConstraintGraph_eq_one_sub_acceptProb]
      linarith [hsound x hx π]
  · rintro ⟨n, G, k, hpos, hpoly, hcomp, hsound⟩
    refine ⟨fun x => (G x).toTwoQueryVerifier (hpos x), k, hpoly, ?_, ?_⟩
    · intro x hx
      have h0 := hcomp x hx
      rw [optUnsat_eq_zero_iff] at h0
      obtain ⟨π, hπ⟩ := h0
      refine ⟨π, ?_⟩
      dsimp only
      rw [acceptProb_toTwoQueryVerifier_eq_one_sub_unsat, hπ, sub_zero]
    · intro x hx π
      dsimp only [ConstraintGraph.toTwoQueryVerifier] at π
      dsimp only
      rw [acceptProb_toTwoQueryVerifier_eq_one_sub_unsat]
      have hge := le_trans (hsound x hx) (optUnsat_le (G x) π)
      linarith

end GapCSPEquivalence

end ComplexityTheory.PCPTheorem
