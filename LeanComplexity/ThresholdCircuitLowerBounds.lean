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

public import LeanComplexity.GoldreichLevin
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Depth-2 Threshold Circuit Lower Bounds via Inner-Product Discrepancy (HMPST 1993)

This module formalizes the classical **Hajnal–Maass–Pudlák–Szegedy–Turán (1993)** exponential
top-weight lower bound for depth-2 threshold circuits (`THR_int ∘ THR_real`, including unweighted
`MAJ ∘ THR`) computing the two-party inner product modulo 2 function `IP₂`, via **Lindsey's Lemma**
and a dyadic halfspace-to-rectangle decomposition.

## Epistemic Status

- **`[PROVED]`**: Every result in this file is a classical, published lower bound formalized
  completely in Lean 4 without custom axioms:
  1. Row/column orthogonality of the `IP₂` sign matrix (`ipSign_row_orthog`, `ipSign_col_orthog`).
  2. Lindsey's Lemma in bilinear and combinatorial-rectangle discrepancy forms
     (`lindsey_bilinear`, `ip2_rectangle_discrepancy_sq`, `ip2_rectangle_discrepancy`).
  3. Dyadic halfspace-to-rectangle decomposition and correlation bound for arbitrary real-weighted
     linear threshold gates (`thrGate_ip_correlation`, `thrGate_ip_correlation_sq`).
  4. Exponential top-weight lower bound for `THR_int ∘ THR_real` computing `IP₂`
     (`ip2_maj_thr_lower_bound`, `ip2_maj_thr_topWeight_sqrt_lower_bound`) and exponential gate
     lower bound for unweighted `MAJ ∘ THR` (`ip2_unweighted_maj_thr_gate_lower_bound`).
  5. Concrete non-trivial `n = 1` expressivity witness (`ip2WitnessCircuit1_computes`).
- **`[BARRIER]`**: This lower bound applies only to the restricted depth-2 threshold class
  `THR_int ∘ THR_real` (integer-weighted top gate over arbitrary real-weighted bottom gates). It
  does **not** separate `THR_real ∘ THR_real` (depth-2 threshold circuits with unrestricted real
  top weights), general constant-depth threshold circuits (`TC⁰`), or `P` from `NP`.

## Proof Architecture

1. **Inner Product mod 2 & Sign Matrix**: Reuses `ComplexityTheory.innerProdBool`,
   `ComplexityTheory.walshChar`, and `ComplexityTheory.sum_walshChar_mul` from
   `LeanComplexity.GoldreichLevin` to define `ip2` and `ipSign : (Fin n → Bool) → (Fin n → Bool) → ℝ`
   and deduce Hadamard orthogonality `∑ y, ipSign x₁ y * ipSign x₂ y = if x₁ = x₂ then 2^n else 0`.
2. **Lindsey's Lemma**: Cauchy–Schwarz on `x` combined with column orthogonality gives
   `(∑ x, ∑ y, a x * b y * ipSign x y)^2 ≤ 2^n * (∑ x, (a x)^2) * (∑ y, (b y)^2)`, specializing to
   `|∑ x ∈ A, ∑ y ∈ B, ipSign x y| ≤ √(2^n · |A| · |B|)` on every combinatorial rectangle `A × B`.
3. **Halfspace-to-Dyadic-Rectangle Decomposition**: Sorting `x ∈ {0, 1}ⁿ` by its linear score
   `∑ i, u i * x_i` via `Tuple.sort` turns every fixed-`y` fiber of a bottom real linear threshold
   gate into an upper interval `[τ(y), 2^n)`. Every non-full upper interval `[t, 2^n)` (`1 ≤ t ≤ 2^n`)
   partitions into at most `n` level-wise disjoint dyadic blocks determined by the zero bits of
   `t - 1`. Applying Lindsey's Lemma plus level-wise Cauchy–Schwarz yields
   `|∑ x, ∑ y, g(x, y) · ipSign x y| ≤ (n + 1) · √(2^(3n))`.
4. **HMPST (1993) Lower Bound**: Any `Depth2ThresholdCircuit n b` computing `ip2` (`n ≥ 1`) with
   integer top weights `c : Fin b → ℤ` and threshold `top : ℤ` satisfies
   `(-ipSign x y) · (topSum x y - (top - 1/2)) ≥ 1/2` pointwise and `|top - 1/2| ≤ ∑ j, |c j|`.
   Summing over all `2^(2n)` input pairs and applying the bottom-gate correlation bound gives
   `2^n ≤ (2 * (∑ j, |c j|) * (n + 2))^2`.

*References:*
- A. Hajnal, W. Maass, P. Pudlák, M. Szegedy, and G. Turán, *Threshold circuits of bounded depth*,
  J. Comput. System Sci. 46(2):129–154, 1993 (FOCS 1987).
- J. H. Lindsey II (cited in P. Erdős and J. Spencer, *Probabilistic Methods in Combinatorics*,
  Academic Press, 1974).
- S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Springer, 2012, Chapter 11.
-/

@[expose] public section

namespace ComplexityTheory.ThresholdCircuitLowerBounds

open ComplexityTheory

/-! ## Section 1: Inner Product mod 2 & Sign Matrix -/

section InnerProductSignMatrix

/-- Inner product modulo 2 on `Fin n → Bool`, reusing `ComplexityTheory.innerProdBool` from
`LeanComplexity.GoldreichLevin`: `ip2 x y = true` iff the number of coordinates `i` with
`x i = true` and `y i = true` is odd. -/
def ip2 {n : ℕ} (x y : Fin n → Bool) : Bool :=
  innerProdBool x y

/-- Real `±1` sign matrix of `ip2`: `ipSign x y = -1` when `ip2 x y = true`, and `1` when
`ip2 x y = false`. -/
def ipSign {n : ℕ} (x y : Fin n → Bool) : ℝ :=
  if ip2 x y then -1 else 1

/-- Explicit parity characterization of `ip2`: `ip2 x y` equals `true` iff the integer count
`∑ i, (if x i && y i then 1 else 0)` is odd. -/
theorem ip2_eq_parity {n : ℕ} (x y : Fin n → Bool) :
    ip2 x y = decide ((∑ i : Fin n, if x i && y i then (1 : ℕ) else 0) % 2 = 1) := by
  have hcast : ∀ s : Finset (Fin n),
      (∑ i ∈ s, boolToZMod2 (x i && y i)) =
        ((∑ i ∈ s, if x i && y i then (1 : ℕ) else 0 : ℕ) : ZMod 2) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.cast_add, ih]
        congr 1
        cases (x a && y a) <;> simp [boolToZMod2]
  have hzmod : ∀ k : ℕ, zmod2ToBool (k : ZMod 2) = decide (k % 2 = 1) := by
    intro k
    have hk : (k : ZMod 2) = ((k % 2 : ℕ) : ZMod 2) := by
      rw [← Nat.div_add_mod k 2]
      push_cast
      have h2 : (2 : ZMod 2) = 0 := by decide
      simp [h2]
    rw [hk]
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> rw [h] <;> decide
  unfold ip2 innerProdBool
  rw [hcast Finset.univ, hzmod]

/-- `ipSign x y` is the real cast of the integer Walsh–Hadamard character `walshChar x y`. -/
lemma ipSign_eq_walshChar {n : ℕ} (x y : Fin n → Bool) :
    ipSign x y = (walshChar x y : ℝ) := by
  unfold ipSign ip2 walshChar boolSign
  cases innerProdBool x y <;> simp

/-- Symmetry of the inner product sign matrix: `ipSign x y = ipSign y x`. -/
lemma ipSign_comm {n : ℕ} (x y : Fin n → Bool) : ipSign x y = ipSign y x := by
  unfold ipSign ip2
  rw [innerProdBool_comm]

/-- `ipSign x y` takes values in `{-1, 1}`, hence squares to `1`. -/
lemma ipSign_sq {n : ℕ} (x y : Fin n → Bool) : ipSign x y * ipSign x y = 1 := by
  unfold ipSign
  cases ip2 x y <;> norm_num

/-- Evaluating `ip2` against the all-false vector always yields `false`. -/
lemma ip2_false_left {n : ℕ} (y : Fin n → Bool) : ip2 (fun _ => false) y = false := by
  rw [ip2_eq_parity]
  simp

/-- Evaluating `ipSign` against the all-false vector always yields `1`. -/
lemma ipSign_false_left {n : ℕ} (y : Fin n → Bool) : ipSign (fun _ => false) y = 1 := by
  simp [ipSign, ip2_false_left]

/-- **Row Orthogonality of the Inner-Product Sign Matrix (`[PROVED]`)**:
`∑ y, ipSign x₁ y * ipSign x₂ y = if x₁ = x₂ then 2 ^ n else 0`. -/
theorem ipSign_row_orthog {n : ℕ} (x₁ x₂ : Fin n → Bool) :
    ∑ y : Fin n → Bool, ipSign x₁ y * ipSign x₂ y =
      if x₁ = x₂ then (2 : ℝ) ^ n else 0 := by
  have hcast :
      ∑ y : Fin n → Bool, ipSign x₁ y * ipSign x₂ y =
        ((∑ y : Fin n → Bool, walshChar x₁ y * walshChar x₂ y : ℤ) : ℝ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro y _
    rw [ipSign_eq_walshChar, ipSign_eq_walshChar]
  rw [hcast, sum_walshChar_mul]
  split_ifs <;> norm_num

/-- **Column Orthogonality of the Inner-Product Sign Matrix (`[PROVED]`)**:
`∑ x, ipSign x y₁ * ipSign x y₂ = if y₁ = y₂ then 2 ^ n else 0`. -/
theorem ipSign_col_orthog {n : ℕ} (y₁ y₂ : Fin n → Bool) :
    ∑ x : Fin n → Bool, ipSign x y₁ * ipSign x y₂ =
      if y₁ = y₂ then (2 : ℝ) ^ n else 0 := by
  have hrew :
      ∑ x : Fin n → Bool, ipSign x y₁ * ipSign x y₂ =
        ∑ x : Fin n → Bool, ipSign y₁ x * ipSign y₂ x := by
    apply Finset.sum_congr rfl
    intro x _
    rw [ipSign_comm x y₁, ipSign_comm x y₂]
  rw [hrew, ipSign_row_orthog]

/-- Row sum of `ipSign`: `∑ y, ipSign x y = 2 ^ n` if `x = 0` and `0` otherwise. -/
theorem sum_ipSign_right {n : ℕ} (x : Fin n → Bool) :
    ∑ y : Fin n → Bool, ipSign x y =
      if x = (fun _ => false) then (2 : ℝ) ^ n else 0 := by
  have hrew :
      ∑ y : Fin n → Bool, ipSign x y =
        ∑ y : Fin n → Bool, ipSign x y * ipSign (fun _ => false) y := by
    apply Finset.sum_congr rfl
    intro y _
    rw [ipSign_false_left, mul_one]
  rw [hrew, ipSign_row_orthog]

/-- Total sum of the `IP₂` sign matrix over all `2^(2n)` input pairs equals `2 ^ n`. -/
theorem sum_ipSign_all {n : ℕ} :
    ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ipSign x y = (2 : ℝ) ^ n := by
  simp_rw [sum_ipSign_right]
  rw [Finset.sum_ite_eq' Finset.univ (fun _ : Fin n => false)]
  simp

end InnerProductSignMatrix

/-! ## Section 2: Lindsey's Lemma (Combinatorial Rectangle Discrepancy) -/

section LindseysLemma

/-- **Lindsey's Lemma (Bilinear Form, `[PROVED]`)**: For any real weight vectors
`a b : (Fin n → Bool) → ℝ`,
`(∑ x, ∑ y, a x * b y * ipSign x y) ^ 2 ≤ 2 ^ n * (∑ x, (a x) ^ 2) * (∑ y, (b y) ^ 2)`. -/
theorem lindsey_bilinear {n : ℕ} (a b : (Fin n → Bool) → ℝ) :
    (∑ x : Fin n → Bool, ∑ y : Fin n → Bool, a x * b y * ipSign x y) ^ 2 ≤
      (2 : ℝ) ^ n * (∑ x : Fin n → Bool, (a x) ^ 2) * (∑ y : Fin n → Bool, (b y) ^ 2) := by
  have hfactor :
      ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, a x * b y * ipSign x y =
        ∑ x : Fin n → Bool, a x * (∑ y : Fin n → Bool, b y * ipSign x y) := by
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    ring
  rw [hfactor]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → Bool))
    a (fun x => ∑ y : Fin n → Bool, b y * ipSign x y)
  have hnorm :
      ∑ x : Fin n → Bool, (∑ y : Fin n → Bool, b y * ipSign x y) ^ 2 =
        (2 : ℝ) ^ n * ∑ y : Fin n → Bool, (b y) ^ 2 := by
    have hexp : ∀ x : Fin n → Bool,
        (∑ y : Fin n → Bool, b y * ipSign x y) ^ 2 =
          ∑ y₁ : Fin n → Bool, ∑ y₂ : Fin n → Bool,
            b y₁ * b y₂ * (ipSign x y₁ * ipSign x y₂) := by
      intro x
      rw [sq, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro y₁ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y₂ _
      ring
    calc ∑ x : Fin n → Bool, (∑ y : Fin n → Bool, b y * ipSign x y) ^ 2
        = ∑ x : Fin n → Bool, ∑ y₁ : Fin n → Bool, ∑ y₂ : Fin n → Bool,
            b y₁ * b y₂ * (ipSign x y₁ * ipSign x y₂) :=
          Finset.sum_congr rfl fun x _ => hexp x
      _ = ∑ y₁ : Fin n → Bool, ∑ x : Fin n → Bool, ∑ y₂ : Fin n → Bool,
            b y₁ * b y₂ * (ipSign x y₁ * ipSign x y₂) :=
          Finset.sum_comm
      _ = ∑ y₁ : Fin n → Bool, ∑ y₂ : Fin n → Bool, ∑ x : Fin n → Bool,
            b y₁ * b y₂ * (ipSign x y₁ * ipSign x y₂) := by
          apply Finset.sum_congr rfl
          intro y₁ _
          exact Finset.sum_comm
      _ = ∑ y₁ : Fin n → Bool, ∑ y₂ : Fin n → Bool,
            b y₁ * b y₂ * (∑ x : Fin n → Bool, ipSign x y₁ * ipSign x y₂) := by
          apply Finset.sum_congr rfl
          intro y₁ _
          apply Finset.sum_congr rfl
          intro y₂ _
          rw [← Finset.mul_sum]
      _ = ∑ y₁ : Fin n → Bool, ∑ y₂ : Fin n → Bool,
            b y₁ * b y₂ * (if y₁ = y₂ then (2 : ℝ) ^ n else 0) := by
          simp_rw [ipSign_col_orthog]
      _ = ∑ y₁ : Fin n → Bool, b y₁ * b y₁ * (2 : ℝ) ^ n := by
          apply Finset.sum_congr rfl
          intro y₁ _
          rw [Finset.sum_eq_single y₁]
          · simp
          · intro y₂ _ hne
            have hne' : y₁ ≠ y₂ := Ne.symm hne
            simp [hne']
          · intro hmem
            exact absurd (Finset.mem_univ y₁) hmem
      _ = (2 : ℝ) ^ n * ∑ y : Fin n → Bool, (b y) ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y _
          ring
  rw [hnorm] at hcs
  linarith

/-- **Lindsey's Lemma (Squared Rectangle Discrepancy, `[PROVED]`)**:
For any combinatorial rectangle `A × B`,
`(∑ x ∈ A, ∑ y ∈ B, ipSign x y) ^ 2 ≤ 2 ^ n * |A| * |B|`. -/
theorem ip2_rectangle_discrepancy_sq {n : ℕ} (A B : Finset (Fin n → Bool)) :
    (∑ x ∈ A, ∑ y ∈ B, ipSign x y) ^ 2 ≤
      (2 : ℝ) ^ n * (A.card : ℝ) * (B.card : ℝ) := by
  let a : (Fin n → Bool) → ℝ := fun x => if x ∈ A then 1 else 0
  let b : (Fin n → Bool) → ℝ := fun y => if y ∈ B then 1 else 0
  have hsum :
      ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, a x * b y * ipSign x y =
        ∑ x ∈ A, ∑ y ∈ B, ipSign x y := by
    have hinner : ∀ x : Fin n → Bool,
        ∑ y : Fin n → Bool, a x * b y * ipSign x y =
          if x ∈ A then ∑ y ∈ B, ipSign x y else 0 := by
      intro x
      by_cases hx : x ∈ A
      · simp only [a, hx, ↓reduceIte, one_mul]
        have hstep :
            ∑ y : Fin n → Bool, b y * ipSign x y =
              ∑ y : Fin n → Bool, if y ∈ B then ipSign x y else 0 := by
          apply Finset.sum_congr rfl
          intro y _
          by_cases hy : y ∈ B <;> simp [b, hy]
        rw [hstep, Finset.sum_ite_mem, Finset.univ_inter]
      · simp [a, hx]
    simp_rw [hinner]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have ha : ∑ x : Fin n → Bool, (a x) ^ 2 = (A.card : ℝ) := by
    have hsq : ∀ x : Fin n → Bool, (a x) ^ 2 = if x ∈ A then (1 : ℝ) else 0 := by
      intro x; by_cases hx : x ∈ A <;> simp [a, hx]
    simp_rw [hsq]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    simp
  have hb : ∑ y : Fin n → Bool, (b y) ^ 2 = (B.card : ℝ) := by
    have hsq : ∀ y : Fin n → Bool, (b y) ^ 2 = if y ∈ B then (1 : ℝ) else 0 := by
      intro y; by_cases hy : y ∈ B <;> simp [b, hy]
    simp_rw [hsq]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    simp
  have hlin := lindsey_bilinear a b
  rw [hsum, ha, hb] at hlin
  exact hlin

/-- **Lindsey's Lemma (Square-Root Rectangle Discrepancy, `[PROVED]`)**:
For any combinatorial rectangle `A × B`,
`|∑ x ∈ A, ∑ y ∈ B, ipSign x y| ≤ √(2 ^ n * |A| * |B|)`. -/
theorem ip2_rectangle_discrepancy {n : ℕ} (A B : Finset (Fin n → Bool)) :
    |∑ x ∈ A, ∑ y ∈ B, ipSign x y| ≤
      Real.sqrt ((2 : ℝ) ^ n * (A.card : ℝ) * (B.card : ℝ)) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (ip2_rectangle_discrepancy_sq A B)

/-- Global squared rectangle discrepancy bound: `(∑ x ∈ A, ∑ y ∈ B, ipSign x y) ^ 2 ≤ 2 ^ (3 * n)`. -/
theorem ip2_rectangle_discrepancy_sq_le_two_pow {n : ℕ} (A B : Finset (Fin n → Bool)) :
    (∑ x ∈ A, ∑ y ∈ B, ipSign x y) ^ 2 ≤ (2 : ℝ) ^ (3 * n) := by
  have hA : (A.card : ℝ) ≤ (2 : ℝ) ^ n := by
    have hle : A.card ≤ Fintype.card (Fin n → Bool) := Finset.card_le_univ A
    simpa using (Nat.cast_le (α := ℝ)).2 hle
  have hB : (B.card : ℝ) ≤ (2 : ℝ) ^ n := by
    have hle : B.card ≤ Fintype.card (Fin n → Bool) := Finset.card_le_univ B
    simpa using (Nat.cast_le (α := ℝ)).2 hle
  have hsq := ip2_rectangle_discrepancy_sq A B
  have hprod : (2 : ℝ) ^ n * (A.card : ℝ) * (B.card : ℝ) ≤
      (2 : ℝ) ^ n * (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    have hA0 : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
    have hB0 : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
    have h1 : (2 : ℝ) ^ n * (A.card : ℝ) ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_left hA h2
    exact mul_le_mul h1 hB hB0 (mul_nonneg h2 h2)
  have hpow : (2 : ℝ) ^ n * (2 : ℝ) ^ n * (2 : ℝ) ^ n = (2 : ℝ) ^ (3 * n) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  linarith

end LindseysLemma

/-! ## Section 3: Real Linear Threshold Gate Discrepancy (HMPST Dyadic Decomposition) -/

section ThresholdGateDiscrepancy

/-- Real linear score `∑ i, w i * (if x i then 1 else 0)` of a Boolean vector `x`. -/
def linScore {n : ℕ} (w : Fin n → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, w i * (if x i then 1 else 0)

/-- Evaluation of a real-weighted linear threshold gate on a two-party input `(x, y)`:
outputs `true` iff `θ ≤ linScore u x + linScore v y`. -/
noncomputable def thrEval {n : ℕ} (u v : Fin n → ℝ) (θ : ℝ) (x y : Fin n → Bool) : Bool :=
  @decide (θ ≤ linScore u x + linScore v y) (Classical.propDecidable _)

@[simp]
lemma thrEval_eq_true {n : ℕ} (u v : Fin n → ℝ) (θ : ℝ) (x y : Fin n → Bool) :
    thrEval u v θ x y = true ↔ θ ≤ linScore u x + linScore v y := by
  unfold thrEval
  exact decide_eq_true_iff

/-- A downward-closed subset `S ⊆ Fin N` consists precisely of the indices strictly below `S.card`. -/
private lemma downward_closed_mem_iff {N : ℕ} (S : Finset (Fin N))
    (hdown : ∀ i j : Fin N, j ≤ i → i ∈ S → j ∈ S) (i : Fin N) :
    i ∈ S ↔ i.val < S.card := by
  constructor
  · intro hi
    have hsub : (Finset.univ.filter fun j : Fin N => j.val ≤ i.val) ⊆ S := by
      intro j hj
      rw [Finset.mem_filter] at hj
      exact hdown i j (Fin.le_def.2 hj.2) hi
    have hcard : (Finset.univ.filter fun j : Fin N => j.val ≤ i.val).card = i.val + 1 := by
      have himg :
          (Finset.univ.filter fun j : Fin N => j.val ≤ i.val).image Fin.val =
            Finset.range (i.val + 1) := by
        ext m
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        constructor
        · rintro ⟨j, hj, rfl⟩; omega
        · intro hm
          exact ⟨⟨m, by omega⟩, by dsimp; omega, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
    have hle := Finset.card_le_card hsub
    omega
  · intro hlt
    by_contra hi
    have hsub : S ⊆ (Finset.univ.filter fun j : Fin N => j.val < i.val) := by
      intro j hj
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ j, ?_⟩
      by_contra hge
      exact hi (hdown j i (Fin.le_def.2 (by omega)) hj)
    have hcard : (Finset.univ.filter fun j : Fin N => j.val < i.val).card = i.val := by
      have himg :
          (Finset.univ.filter fun j : Fin N => j.val < i.val).image Fin.val =
            Finset.range i.val := by
        ext m
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hm
          exact ⟨⟨m, by omega⟩, hm, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
    have hle := Finset.card_le_card hsub
    omega

/-- Dyadic-block predicate at bit level `k : Fin n`: `a` lies in the left half of a level-`k`
dyadic pair (`(a / 2^k) % 2 = 0`) and `i` lies in the matching right half (`i / 2^k = a / 2^k + 1`).
Equivalently, `k` is the most significant bit position where `a < i` differ. -/
def dyadicHit {n : ℕ} (k : Fin n) (a i : ℕ) : Prop :=
  (a / 2 ^ k.val) % 2 = 0 ∧ i / 2 ^ k.val = a / 2 ^ k.val + 1

/-- Soundness of the dyadic partition: if `dyadicHit k a i` holds at any level `k`, then `a < i`. -/
lemma dyadicHit_lt {n : ℕ} {k : Fin n} {a i : ℕ} (h : dyadicHit k a i) : a < i := by
  have hpow : 0 < 2 ^ k.val := Nat.two_pow_pos k.val
  have h1 : a < (a / 2 ^ k.val + 1) * 2 ^ k.val := by
    have hdm := Nat.div_add_mod a (2 ^ k.val)
    have hmod := Nat.mod_lt a hpow
    nlinarith
  have h2 : (i / 2 ^ k.val) * 2 ^ k.val ≤ i := by
    have hdm := Nat.div_add_mod i (2 ^ k.val)
    have hcomm : (i / 2 ^ k.val) * 2 ^ k.val = 2 ^ k.val * (i / 2 ^ k.val) := mul_comm _ _
    omega
  rw [h.2] at h2
  omega

/-- Uniqueness of the dyadic level: at most one level `k : Fin n` satisfies `dyadicHit k a i`. -/
lemma dyadicHit_unique {n : ℕ} {k₁ k₂ : Fin n} {a i : ℕ}
    (h₁ : dyadicHit k₁ a i) (h₂ : dyadicHit k₂ a i) : k₁ = k₂ := by
  have hstep : ∀ {p q : Fin n}, p.val < q.val → dyadicHit p a i → dyadicHit q a i → False := by
    intro p q hpq hp hq
    have hdiv_succ : a / 2 ^ (p.val + 1) = i / 2 ^ (p.val + 1) := by
      have ha : a / 2 ^ (p.val + 1) = (a / 2 ^ p.val) / 2 := by
        rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
      have hi : i / 2 ^ (p.val + 1) = (i / 2 ^ p.val) / 2 := by
        rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
      have hmod := hp.1
      rw [ha, hi, hp.2]
      omega
    have hdiff : q.val = (p.val + 1) + (q.val - (p.val + 1)) := by omega
    have hdiv_q : a / 2 ^ q.val = i / 2 ^ q.val := by
      rw [hdiff, Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv_succ]
    have hcontra := hq.2
    omega
  rcases lt_trichotomy k₁.val k₂.val with hlt | heq | hgt
  · exact absurd hlt (fun h => hstep h h₁ h₂)
  · exact Fin.ext heq
  · exact absurd hgt (fun h => hstep h h₂ h₁)

/-- Completeness of the dyadic partition: whenever `a < i < 2 ^ n`, there exists a level
`k : Fin n` with `dyadicHit k a i`. -/
lemma dyadicHit_exists : ∀ {n a i : ℕ}, a < i → i < 2 ^ n → ∃ k : Fin n, dyadicHit k a i
  | 0, _, _, _, hi => by simp at hi; omega
  | n + 1, a, i, hai, hi => by
      by_cases hdiv : a / 2 = i / 2
      · refine ⟨⟨0, Nat.zero_lt_succ n⟩, ?_⟩
        simp only [dyadicHit, pow_zero, Nat.div_one]
        omega
      · have hdiv_lt : a / 2 < i / 2 := by omega
        have hi_half : i / 2 < 2 ^ n := by
          rw [Nat.pow_succ] at hi
          omega
        obtain ⟨k', hk'⟩ := dyadicHit_exists hdiv_lt hi_half
        refine ⟨⟨k'.val + 1, Nat.succ_lt_succ k'.isLt⟩, ?_⟩
        simp only [dyadicHit] at hk' ⊢
        have ha_eq : a / 2 ^ (k'.val + 1) = (a / 2) / 2 ^ k'.val := by
          rw [Nat.pow_succ', Nat.div_div_eq_div_mul]
        have hi_eq : i / 2 ^ (k'.val + 1) = (i / 2) / 2 ^ k'.val := by
          rw [Nat.pow_succ', Nat.div_div_eq_div_mul]
        rw [ha_eq, hi_eq]
        exact hk'

/-- Existence of a bijection `e : Fin (2 ^ n) ≃ (Fin n → Bool)` ordering `{0, 1}ⁿ` in
non-decreasing order of the linear score `linScore u`. -/
private lemma exists_sorted_equiv {n : ℕ} (u : Fin n → ℝ) :
    ∃ e : Fin (2 ^ n) ≃ (Fin n → Bool), Monotone (fun i => linScore u (e i)) := by
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  let e₀ : Fin (2 ^ n) ≃ (Fin n → Bool) := (Fintype.equivFinOfCardEq hcard).symm
  let σ : Equiv.Perm (Fin (2 ^ n)) := Tuple.sort (fun i => linScore u (e₀ i))
  refine ⟨σ.trans e₀, ?_⟩
  exact Tuple.monotone_sort (fun i => linScore u (e₀ i))

/-- Sum of cardinalities of a family of pairwise-disjoint subsets of `Fin n → Bool` is at most
`2 ^ n`. -/
private lemma sum_card_le_two_pow_of_pairwise_disjoint {n m : ℕ}
    (F : Fin m → Finset (Fin n → Bool))
    (hdisj : ∀ q₁ q₂ : Fin m, ∀ x, x ∈ F q₁ → x ∈ F q₂ → q₁ = q₂) :
    ∑ q : Fin m, ((F q).card : ℝ) ≤ (2 : ℝ) ^ n := by
  have hpair : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)) F := by
    intro q₁ _ q₂ _ hne
    change Disjoint (F q₁) (F q₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact hne (hdisj q₁ q₂ x hx₁ hx₂)
  have hnat : ∑ q : Fin m, (F q).card ≤ 2 ^ n := by
    rw [← Finset.card_biUnion hpair]
    have hle : (Finset.univ.biUnion F).card ≤ Fintype.card (Fin n → Bool) :=
      Finset.card_le_univ _
    simpa using hle
  exact_mod_cast hnat

/-- Level-wise rectangle discrepancy bound: for any families `I B : Fin m → Finset (Fin n → Bool)`
that are each pairwise disjoint across `q : Fin m`, the sum of their `IP₂` discrepancies is at
most `√(2 ^ (3 * n))`. -/
private lemma level_discrepancy_le {n m : ℕ}
    (I B : Fin m → Finset (Fin n → Bool))
    (hI : ∀ q₁ q₂ : Fin m, ∀ x, x ∈ I q₁ → x ∈ I q₂ → q₁ = q₂)
    (hB : ∀ q₁ q₂ : Fin m, ∀ y, y ∈ B q₁ → y ∈ B q₂ → q₁ = q₂) :
    |∑ q : Fin m, ∑ x ∈ I q, ∑ y ∈ B q, ipSign x y| ≤ Real.sqrt ((2 : ℝ) ^ (3 * n)) := by
  have htri :
      |∑ q : Fin m, ∑ x ∈ I q, ∑ y ∈ B q, ipSign x y| ≤
        ∑ q : Fin m, |∑ x ∈ I q, ∑ y ∈ B q, ipSign x y| :=
    Finset.abs_sum_le_sum_abs _ _
  have hlind :
      ∑ q : Fin m, |∑ x ∈ I q, ∑ y ∈ B q, ipSign x y| ≤
        Real.sqrt ((2 : ℝ) ^ n) *
          ∑ q : Fin m, Real.sqrt ((I q).card : ℝ) * Real.sqrt ((B q).card : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q _
    have hrec := ip2_rectangle_discrepancy (I q) (B q)
    have hmul :
        Real.sqrt ((2 : ℝ) ^ n * ((I q).card : ℝ) * ((B q).card : ℝ)) =
          Real.sqrt ((2 : ℝ) ^ n) * (Real.sqrt ((I q).card : ℝ) * Real.sqrt ((B q).card : ℝ)) := by
      have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
      have hI0 : (0 : ℝ) ≤ ((I q).card : ℝ) := Nat.cast_nonneg _
      rw [Real.sqrt_mul (mul_nonneg h2 hI0), Real.sqrt_mul h2, mul_assoc]
    rwa [hmul] at hrec
  have hcs_sq :
      (∑ q : Fin m, Real.sqrt ((I q).card : ℝ) * Real.sqrt ((B q).card : ℝ)) ^ 2 ≤
        ((2 : ℝ) ^ n) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun q => Real.sqrt ((I q).card : ℝ)) (fun q => Real.sqrt ((B q).card : ℝ))
    have hsqI : ∑ q : Fin m, (Real.sqrt ((I q).card : ℝ)) ^ 2 =
        ∑ q : Fin m, ((I q).card : ℝ) := by
      apply Finset.sum_congr rfl
      intro q _
      exact Real.sq_sqrt (Nat.cast_nonneg _)
    have hsqB : ∑ q : Fin m, (Real.sqrt ((B q).card : ℝ)) ^ 2 =
        ∑ q : Fin m, ((B q).card : ℝ) := by
      apply Finset.sum_congr rfl
      intro q _
      exact Real.sq_sqrt (Nat.cast_nonneg _)
    rw [hsqI, hsqB] at hcs
    have hIsum := sum_card_le_two_pow_of_pairwise_disjoint I hI
    have hBsum := sum_card_le_two_pow_of_pairwise_disjoint B hB
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    have hB0 : (0 : ℝ) ≤ ∑ q : Fin m, ((B q).card : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hprod : (∑ q : Fin m, ((I q).card : ℝ)) * (∑ q : Fin m, ((B q).card : ℝ)) ≤
        (2 : ℝ) ^ n * (2 : ℝ) ^ n :=
      mul_le_mul hIsum hBsum hB0 h2
    calc (∑ q : Fin m, Real.sqrt ((I q).card : ℝ) * Real.sqrt ((B q).card : ℝ)) ^ 2
        ≤ (∑ q : Fin m, ((I q).card : ℝ)) * (∑ q : Fin m, ((B q).card : ℝ)) := hcs
      _ ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ n := hprod
      _ = ((2 : ℝ) ^ n) ^ 2 := (sq _).symm
  have hcs :
      ∑ q : Fin m, Real.sqrt ((I q).card : ℝ) * Real.sqrt ((B q).card : ℝ) ≤ (2 : ℝ) ^ n := by
    have hnonneg : 0 ≤ ∑ q : Fin m, Real.sqrt ((I q).card : ℝ) * Real.sqrt ((B q).card : ℝ) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hsqrt := Real.sqrt_le_sqrt hcs_sq
    rw [Real.sqrt_sq hnonneg, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)] at hsqrt
    exact hsqrt
  have hsqrt_eq : Real.sqrt ((2 : ℝ) ^ n) * (2 : ℝ) ^ n = Real.sqrt ((2 : ℝ) ^ (3 * n)) := by
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    calc Real.sqrt ((2 : ℝ) ^ n) * (2 : ℝ) ^ n
        = Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt (((2 : ℝ) ^ n) ^ 2) := by rw [Real.sqrt_sq h2]
      _ = Real.sqrt ((2 : ℝ) ^ n * ((2 : ℝ) ^ n) ^ 2) := (Real.sqrt_mul h2 _).symm
      _ = Real.sqrt ((2 : ℝ) ^ (3 * n)) := by
          congr 1
          rw [sq, ← pow_add, ← pow_add]
          congr 1
          omega
  calc |∑ q : Fin m, ∑ x ∈ I q, ∑ y ∈ B q, ipSign x y|
      ≤ ∑ q : Fin m, |∑ x ∈ I q, ∑ y ∈ B q, ipSign x y| := htri
    _ ≤ Real.sqrt ((2 : ℝ) ^ n) *
          ∑ q : Fin m, Real.sqrt ((I q).card : ℝ) * Real.sqrt ((B q).card : ℝ) := hlind
    _ ≤ Real.sqrt ((2 : ℝ) ^ n) * (2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg _)
    _ = Real.sqrt ((2 : ℝ) ^ (3 * n)) := hsqrt_eq

/-- **Real Linear Threshold Gate `IP₂` Correlation Bound (HMPST 1993, `[PROVED]`)**:
Every real-weighted linear threshold gate on `(x, y)` has `IP₂`-correlation at most
`(n + 1) * √(2 ^ (3 * n))`. -/
theorem thrGate_ip_correlation {n : ℕ} (u v : Fin n → ℝ) (θ : ℝ) :
    |∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
        (if thrEval u v θ x y then (1 : ℝ) else 0) * ipSign x y| ≤
      ((n : ℝ) + 1) * Real.sqrt ((2 : ℝ) ^ (3 * n)) := by
  classical
  obtain ⟨e, hmono⟩ := exists_sorted_equiv u
  let τ : (Fin n → Bool) → ℕ :=
    fun y => (Finset.univ.filter fun i : Fin (2 ^ n) => ¬ (θ ≤ linScore u (e i) + linScore v y)).card
  have hτ_le : ∀ y, τ y ≤ 2 ^ n := by
    intro y
    exact le_trans (Finset.card_le_univ _) (by simp)
  have hτ_iff : ∀ x y : Fin n → Bool,
      thrEval u v θ x y = true ↔ τ y ≤ (e.symm x).val := by
    intro x y
    let S : Finset (Fin (2 ^ n)) :=
      Finset.univ.filter fun i : Fin (2 ^ n) => ¬ (θ ≤ linScore u (e i) + linScore v y)
    have hdown : ∀ i j : Fin (2 ^ n), j ≤ i → i ∈ S → j ∈ S := by
      intro i j hji hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ j, ?_⟩
      intro hj
      have hle : linScore u (e j) ≤ linScore u (e i) := hmono hji
      exact hi.2 (by linarith)
    have hmem := downward_closed_mem_iff S hdown (e.symm x)
    rw [thrEval_eq_true]
    have hnot : (e.symm x) ∈ S ↔ ¬ (θ ≤ linScore u x + linScore v y) := by
      simp [S]
    rw [hnot] at hmem
    change θ ≤ linScore u x + linScore v y ↔ S.card ≤ (e.symm x).val
    rw [← not_iff_not, Nat.not_le]
    exact hmem
  let B₀ : Finset (Fin n → Bool) := Finset.univ.filter fun y => τ y = 0
  let I : Fin n → Fin (2 ^ n) → Finset (Fin n → Bool) :=
    fun k q => Finset.univ.filter fun x => (e.symm x).val / 2 ^ k.val = 2 * q.val + 1
  let B : Fin n → Fin (2 ^ n) → Finset (Fin n → Bool) :=
    fun k q => Finset.univ.filter fun y => 1 ≤ τ y ∧ (τ y - 1) / 2 ^ k.val = 2 * q.val
  have hind : ∀ x y : Fin n → Bool,
      (if thrEval u v θ x y then (1 : ℝ) else 0) =
        (if y ∈ B₀ then (1 : ℝ) else 0) +
          ∑ k : Fin n, ∑ q : Fin (2 ^ n),
            (if x ∈ I k q then (1 : ℝ) else 0) * (if y ∈ B k q then (1 : ℝ) else 0) := by
    intro x y
    by_cases h0 : τ y = 0
    · have htrue : thrEval u v θ x y = true := (hτ_iff x y).2 (by omega)
      have hmem₀ : y ∈ B₀ := by simp [B₀, h0]
      have hzero : ∀ k : Fin n, ∀ q : Fin (2 ^ n), y ∉ B k q := by
        intro k q hy
        simp [B, h0] at hy
      simp [htrue, hmem₀, hzero]
    · have hpos : 1 ≤ τ y := by omega
      have hnot₀ : y ∉ B₀ := by simp [B₀, h0]
      set a : ℕ := τ y - 1
      set idx : ℕ := (e.symm x).val
      have ha_lt : a < 2 ^ n := by
        have := hτ_le y; omega
      have hidx_lt : idx < 2 ^ n := (e.symm x).isLt
      have hterm : ∀ k : Fin n, ∀ q : Fin (2 ^ n),
          (if x ∈ I k q then (1 : ℝ) else 0) * (if y ∈ B k q then (1 : ℝ) else 0) =
            if idx / 2 ^ k.val = 2 * q.val + 1 ∧ a / 2 ^ k.val = 2 * q.val then 1 else 0 := by
        intro k q
        by_cases hx : x ∈ I k q <;> by_cases hy : y ∈ B k q
        · rw [if_pos hx, if_pos hy, one_mul, if_pos]
          simp only [I, B, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
          exact ⟨hx, hy.2⟩
        · rw [if_pos hx, if_neg hy, mul_zero, if_neg]
          rintro ⟨_, haq⟩
          exact hy (by simp [B, hpos, haq, a])
        · rw [if_neg hx, zero_mul, if_neg]
          rintro ⟨hiq, _⟩
          exact hx (by simp [I, hiq, idx])
        · rw [if_neg hx, zero_mul, if_neg]
          rintro ⟨hiq, _⟩
          exact hx (by simp [I, hiq, idx])
      rw [if_neg hnot₀, zero_add]
      simp_rw [hterm]
      by_cases hlt : a < idx
      · have htrue : thrEval u v θ x y = true := (hτ_iff x y).2 (by omega)
        rw [if_pos htrue]
        obtain ⟨k₀, hk₀⟩ := dyadicHit_exists hlt hidx_lt
        have hq₀_lt : (a / 2 ^ k₀.val) / 2 < 2 ^ n := by
          have h1 : (a / 2 ^ k₀.val) / 2 ≤ a :=
            le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _)
          omega
        let q₀ : Fin (2 ^ n) := ⟨(a / 2 ^ k₀.val) / 2, hq₀_lt⟩
        symm
        rw [Finset.sum_eq_single k₀]
        · rw [Finset.sum_eq_single q₀]
          · have haq : a / 2 ^ k₀.val = 2 * q₀.val := by
              change a / 2 ^ k₀.val = 2 * ((a / 2 ^ k₀.val) / 2)
              have hmod := hk₀.1
              omega
            have hiq : idx / 2 ^ k₀.val = 2 * q₀.val + 1 := by
              rw [hk₀.2, haq]
            simp [haq, hiq]
          · intro q _ hqne
            rw [if_neg]
            rintro ⟨_, haq⟩
            apply hqne
            ext
            change q.val = (a / 2 ^ k₀.val) / 2
            omega
          · intro hmem; exact absurd (Finset.mem_univ q₀) hmem
        · intro k _ hkne
          apply Finset.sum_eq_zero
          intro q _
          rw [if_neg]
          rintro ⟨hiq, haq⟩
          have hk : dyadicHit k a idx := ⟨by omega, by omega⟩
          exact hkne (dyadicHit_unique hk hk₀)
        · intro hmem; exact absurd (Finset.mem_univ k₀) hmem
      · have hfalse : thrEval u v θ x y ≠ true := by
          intro h
          have := (hτ_iff x y).1 h
          omega
        rw [if_neg hfalse]
        symm
        apply Finset.sum_eq_zero
        intro k _
        apply Finset.sum_eq_zero
        intro q _
        rw [if_neg]
        rintro ⟨hiq, haq⟩
        have hk : dyadicHit k a idx := ⟨by omega, by omega⟩
        exact hlt (dyadicHit_lt hk)
  have hdecomp :
      ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          (if thrEval u v θ x y then (1 : ℝ) else 0) * ipSign x y =
        (∑ x ∈ (Finset.univ : Finset (Fin n → Bool)), ∑ y ∈ B₀, ipSign x y) +
          ∑ k : Fin n, ∑ q : Fin (2 ^ n), ∑ x ∈ I k q, ∑ y ∈ B k q, ipSign x y := by
    have h1 :
        ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
            (if thrEval u v θ x y then (1 : ℝ) else 0) * ipSign x y =
          (∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
            (if y ∈ B₀ then (1 : ℝ) else 0) * ipSign x y) +
          ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
            ∑ k : Fin n, ∑ q : Fin (2 ^ n),
              ((if x ∈ I k q then (1 : ℝ) else 0) * (if y ∈ B k q then (1 : ℝ) else 0)) *
                ipSign x y := by
      simp_rw [hind, add_mul, Finset.sum_mul, Finset.sum_add_distrib]
    rw [h1]
    congr 1
    · apply Finset.sum_congr rfl
      intro x _
      have hstep :
          ∑ y : Fin n → Bool, (if y ∈ B₀ then (1 : ℝ) else 0) * ipSign x y =
            ∑ y : Fin n → Bool, if y ∈ B₀ then ipSign x y else 0 := by
        apply Finset.sum_congr rfl
        intro y _
        by_cases hy : y ∈ B₀ <;> simp [hy]
      rw [hstep, Finset.sum_ite_mem, Finset.univ_inter]
    · have hswap :
          ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
              ∑ k : Fin n, ∑ q : Fin (2 ^ n),
                ((if x ∈ I k q then (1 : ℝ) else 0) * (if y ∈ B k q then (1 : ℝ) else 0)) *
                  ipSign x y =
            ∑ k : Fin n, ∑ q : Fin (2 ^ n),
              ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
                ((if x ∈ I k q then (1 : ℝ) else 0) * (if y ∈ B k q then (1 : ℝ) else 0)) *
                  ipSign x y := by
        calc ∑ x, ∑ y, ∑ k, ∑ q,
                ((if x ∈ I k q then (1 : ℝ) else 0) * (if y ∈ B k q then (1 : ℝ) else 0)) *
                  ipSign x y
            = ∑ x, ∑ k, ∑ y, ∑ q,
                ((if x ∈ I k q then (1 : ℝ) else 0) * (if y ∈ B k q then (1 : ℝ) else 0)) *
                  ipSign x y :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ k, ∑ x, ∑ y, ∑ q,
                ((if x ∈ I k q then (1 : ℝ) else 0) * (if y ∈ B k q then (1 : ℝ) else 0)) *
                  ipSign x y :=
              Finset.sum_comm
          _ = ∑ k, ∑ x, ∑ q, ∑ y,
                ((if x ∈ I k q then (1 : ℝ) else 0) * (if y ∈ B k q then (1 : ℝ) else 0)) *
                  ipSign x y :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ k, ∑ q, ∑ x, ∑ y,
                ((if x ∈ I k q then (1 : ℝ) else 0) * (if y ∈ B k q then (1 : ℝ) else 0)) *
                  ipSign x y :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hswap]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro q _
      have hinner : ∀ x : Fin n → Bool,
          ∑ y : Fin n → Bool,
              ((if x ∈ I k q then (1 : ℝ) else 0) * (if y ∈ B k q then (1 : ℝ) else 0)) *
                ipSign x y =
            if x ∈ I k q then ∑ y ∈ B k q, ipSign x y else 0 := by
        intro x
        by_cases hx : x ∈ I k q
        · simp only [hx, ↓reduceIte, one_mul]
          have hstep :
              ∑ y : Fin n → Bool, (if y ∈ B k q then (1 : ℝ) else 0) * ipSign x y =
                ∑ y : Fin n → Bool, if y ∈ B k q then ipSign x y else 0 := by
            apply Finset.sum_congr rfl
            intro y _
            by_cases hy : y ∈ B k q <;> simp [hy]
          rw [hstep, Finset.sum_ite_mem, Finset.univ_inter]
        · simp [hx]
      simp_rw [hinner]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hdecomp]
  have hbase :
      |∑ x ∈ (Finset.univ : Finset (Fin n → Bool)), ∑ y ∈ B₀, ipSign x y| ≤
        Real.sqrt ((2 : ℝ) ^ (3 * n)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (ip2_rectangle_discrepancy_sq_le_two_pow Finset.univ B₀)
  have hlevels :
      |∑ k : Fin n, ∑ q : Fin (2 ^ n), ∑ x ∈ I k q, ∑ y ∈ B k q, ipSign x y| ≤
        (n : ℝ) * Real.sqrt ((2 : ℝ) ^ (3 * n)) := by
    have htri := Finset.abs_sum_le_sum_abs
      (fun k : Fin n => ∑ q : Fin (2 ^ n), ∑ x ∈ I k q, ∑ y ∈ B k q, ipSign x y) Finset.univ
    have hbound :
        ∑ k : Fin n, |∑ q : Fin (2 ^ n), ∑ x ∈ I k q, ∑ y ∈ B k q, ipSign x y| ≤
          ∑ _k : Fin n, Real.sqrt ((2 : ℝ) ^ (3 * n)) := by
      apply Finset.sum_le_sum
      intro k _
      apply level_discrepancy_le (I k) (B k)
      · intro q₁ q₂ x hx₁ hx₂
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        ext
        omega
      · intro q₁ q₂ y hy₁ hy₂
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
        ext
        omega
    have hconst : ∑ _k : Fin n, Real.sqrt ((2 : ℝ) ^ (3 * n)) =
        (n : ℝ) * Real.sqrt ((2 : ℝ) ^ (3 * n)) := by
      simp
    linarith
  have hadd := abs_add_le
    (∑ x ∈ (Finset.univ : Finset (Fin n → Bool)), ∑ y ∈ B₀, ipSign x y)
    (∑ k : Fin n, ∑ q : Fin (2 ^ n), ∑ x ∈ I k q, ∑ y ∈ B k q, ipSign x y)
  linarith

/-- **Squared Real Linear Threshold Gate `IP₂` Correlation Bound (`[PROVED]`)**:
Sqrt-free squared form of `thrGate_ip_correlation`. -/
theorem thrGate_ip_correlation_sq {n : ℕ} (u v : Fin n → ℝ) (θ : ℝ) :
    (∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
        (if thrEval u v θ x y then (1 : ℝ) else 0) * ipSign x y) ^ 2 ≤
      (((n : ℝ) + 1) ^ 2) * (2 : ℝ) ^ (3 * n) := by
  have h := thrGate_ip_correlation u v θ
  have hsq :
      (|∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          (if thrEval u v θ x y then (1 : ℝ) else 0) * ipSign x y|) ^ 2 ≤
        (((n : ℝ) + 1) * Real.sqrt ((2 : ℝ) ^ (3 * n))) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (3 * n))] at hsq
  exact hsq

end ThresholdGateDiscrepancy

/-! ## Section 4: HMPST (1993) Depth-2 Threshold Circuit Lower Bound (`THR_int ∘ THR_real`) -/

section Depth2ThresholdCircuitLowerBound

/-- A depth-2 threshold circuit (`THR_int ∘ THR_real`) on two `n`-bit inputs `(x, y)` with `b`
arbitrary real-weighted linear threshold gates on the bottom layer and an integer-weighted linear
threshold gate on the top layer. -/
structure Depth2ThresholdCircuit (n b : ℕ) where
  /-- Bottom-layer real weights on `x`. -/
  u : Fin b → Fin n → ℝ
  /-- Bottom-layer real weights on `y`. -/
  v : Fin b → Fin n → ℝ
  /-- Bottom-layer real thresholds. -/
  θ : Fin b → ℝ
  /-- Top-layer integer weights. -/
  c : Fin b → ℤ
  /-- Top-layer integer threshold. -/
  top : ℤ

namespace Depth2ThresholdCircuit

/-- Integer linear combination computed by the top gate before thresholding. -/
noncomputable def topSum {n b : ℕ} (C : Depth2ThresholdCircuit n b)
    (x y : Fin n → Bool) : ℤ :=
  ∑ j : Fin b, C.c j * (if thrEval (C.u j) (C.v j) (C.θ j) x y then 1 else 0)

/-- Boolean evaluation of a depth-2 threshold circuit: `true` iff `C.top ≤ C.topSum x y`. -/
noncomputable def eval {n b : ℕ} (C : Depth2ThresholdCircuit n b)
    (x y : Fin n → Bool) : Bool :=
  decide (C.top ≤ C.topSum x y)

/-- Total `ℓ₁` weight `∑ j, |C.c j|` of the integer-weighted top gate. -/
def topWeight {n b : ℕ} (C : Depth2ThresholdCircuit n b) : ℤ :=
  ∑ j : Fin b, |C.c j|

/-- Predicate asserting that `C` computes `f` on every input pair `(x, y)`. -/
def Computes {n b : ℕ} (C : Depth2ThresholdCircuit n b)
    (f : (Fin n → Bool) → (Fin n → Bool) → Bool) : Prop :=
  ∀ x y, C.eval x y = f x y

@[simp]
lemma eval_eq_true {n b : ℕ} (C : Depth2ThresholdCircuit n b) (x y : Fin n → Bool) :
    C.eval x y = true ↔ C.top ≤ C.topSum x y := by
  unfold eval
  exact decide_eq_true_iff

lemma topWeight_nonneg {n b : ℕ} (C : Depth2ThresholdCircuit n b) : 0 ≤ C.topWeight :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma topSum_le_topWeight {n b : ℕ} (C : Depth2ThresholdCircuit n b) (x y : Fin n → Bool) :
    C.topSum x y ≤ C.topWeight := by
  unfold topSum topWeight
  apply Finset.sum_le_sum
  intro j _
  cases thrEval (C.u j) (C.v j) (C.θ j) x y
  · simp [abs_nonneg]
  · simp [le_abs_self]

lemma neg_topWeight_le_topSum {n b : ℕ} (C : Depth2ThresholdCircuit n b) (x y : Fin n → Bool) :
    -C.topWeight ≤ C.topSum x y := by
  unfold topSum topWeight
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro j _
  cases thrEval (C.u j) (C.v j) (C.θ j) x y
  · simp [abs_nonneg]
  · simp [neg_abs_le]

end Depth2ThresholdCircuit

/-- For `n ≥ 1`, `ip2` is non-constant: it evaluates to `false` on `(0, 0)` and `true` on
`(e₀, e₀)`. -/
theorem ip2_nonconstant {n : ℕ} (hn : 1 ≤ n) :
    ip2 (fun _ : Fin n => false) (fun _ : Fin n => false) = false ∧
    ip2 (fun i : Fin n => decide (i = ⟨0, hn⟩)) (fun i : Fin n => decide (i = ⟨0, hn⟩)) = true := by
  refine ⟨ip2_false_left _, ?_⟩
  rw [ip2_eq_parity]
  have hsum :
      (∑ i : Fin n,
        if (decide (i = ⟨0, hn⟩) && decide (i = ⟨0, hn⟩)) then (1 : ℕ) else 0) = 1 := by
    rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
    · simp
    · intro i _ hne
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hsum]
  decide

/-- Any depth-2 threshold circuit computing a non-constant function (in particular `ip2` for
`n ≥ 1`) has `|(C.top : ℝ) - 1 / 2| ≤ (C.topWeight : ℝ)`. -/
lemma abs_top_sub_half_le_topWeight {n b : ℕ} (hn : 1 ≤ n)
    (C : Depth2ThresholdCircuit n b) (hC : C.Computes ip2) :
    |(C.top : ℝ) - 1 / 2| ≤ (C.topWeight : ℝ) := by
  obtain ⟨hf, ht⟩ := ip2_nonconstant hn
  have hle_top : C.top ≤ C.topWeight := by
    have h1 : C.eval (fun i : Fin n => decide (i = ⟨0, hn⟩))
        (fun i : Fin n => decide (i = ⟨0, hn⟩)) = true := by
      rw [hC, ht]
    rw [Depth2ThresholdCircuit.eval_eq_true] at h1
    exact le_trans h1 (C.topSum_le_topWeight _ _)
  have htop_ge : -C.topWeight + 1 ≤ C.top := by
    have h0 : C.eval (fun _ => false) (fun _ => false) = false := by
      rw [hC, hf]
    have hnot : ¬ (C.top ≤ C.topSum (fun _ => false) (fun _ => false)) := by
      intro hle
      have : C.eval (fun _ => false) (fun _ => false) = true :=
        (C.eval_eq_true _ _).2 hle
      rw [h0] at this
      exact Bool.false_ne_true this
    have hlb := C.neg_topWeight_le_topSum (fun _ => false) (fun _ => false)
    omega
  have hle_r : (C.top : ℝ) ≤ (C.topWeight : ℝ) := by exact_mod_cast hle_top
  have hge_r : -(C.topWeight : ℝ) + 1 ≤ (C.top : ℝ) := by exact_mod_cast htop_ge
  rw [abs_le]
  constructor <;> linarith

/-- **Hajnal–Maass–Pudlák–Szegedy–Turán (1993) Exponential Top-Weight Lower Bound (`[PROVED]`)**:
Every depth-2 threshold circuit `THR_int ∘ THR_real` computing `ip2` on `n ≥ 1` bits satisfies
`(2 : ℤ) ^ n ≤ (2 * C.topWeight * (n + 2)) ^ 2`.

This implies `C.topWeight ≥ 2^(n/2) / (2 * (n + 2))`, separating `IP₂` from polynomial-weight
`THR_int ∘ THR_real` (and unweighted `MAJ ∘ THR`).

*Epistemic note (`[BARRIER]`)*: This lower bound relies essentially on the integer-weight
restriction of the top threshold gate; it does not extend to `THR_real ∘ THR_real`, `TC⁰`, or
general circuits (`P/poly`), and does not establish `P ≠ NP`. -/
theorem ip2_maj_thr_lower_bound {n b : ℕ} (hn : 1 ≤ n)
    (C : Depth2ThresholdCircuit n b) (hC : C.Computes ip2) :
    (2 : ℤ) ^ n ≤ (2 * C.topWeight * ((n : ℤ) + 2)) ^ 2 := by
  -- Step 1: Pointwise margin `1/2 ≤ (-ipSign x y) * (topSum x y - (top - 1/2))`.
  have hmargin : ∀ x y : Fin n → Bool,
      (1 / 2 : ℝ) ≤ (-ipSign x y) * ((C.topSum x y : ℝ) - ((C.top : ℝ) - 1 / 2)) := by
    intro x y
    cases hip : ip2 x y
    · have hfalse : C.eval x y = false := by rw [hC, hip]
      have hlt : C.topSum x y < C.top := by
        by_contra hge
        have hle : C.top ≤ C.topSum x y := by omega
        have htrue : C.eval x y = true := (C.eval_eq_true x y).2 hle
        rw [hfalse] at htrue
        exact Bool.false_ne_true htrue
      have hle_z : C.topSum x y + 1 ≤ C.top := by omega
      have hle_r : (C.topSum x y : ℝ) + 1 ≤ (C.top : ℝ) := by exact_mod_cast hle_z
      have hsign : ipSign x y = 1 := by simp [ipSign, hip]
      rw [hsign]
      linarith
    · have htrue : C.eval x y = true := by rw [hC, hip]
      have hle_z : C.top ≤ C.topSum x y := (C.eval_eq_true x y).1 htrue
      have hle_r : (C.top : ℝ) ≤ (C.topSum x y : ℝ) := by exact_mod_cast hle_z
      have hsign : ipSign x y = -1 := by simp [ipSign, hip]
      rw [hsign]
      linarith
  -- Step 2: Sum the pointwise margin over all `2^(2n)` input pairs.
  have hsum_lb :
      (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * n) ≤
        ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          (-ipSign x y) * ((C.topSum x y : ℝ) - ((C.top : ℝ) - 1 / 2)) := by
    have hconst :
        ∑ _x : Fin n → Bool, ∑ _y : Fin n → Bool, (1 / 2 : ℝ) =
          (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * n) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hpow : (2 : ℝ) ^ n * (2 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by
        rw [← pow_add]
        congr 1
        omega
      linarith
    rw [← hconst]
    apply Finset.sum_le_sum
    intro x _
    apply Finset.sum_le_sum
    intro y _
    exact hmargin x y
  -- Step 3: Expand the total correlation into bottom-gate correlations + constant bias.
  have hexpand :
      ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          (-ipSign x y) * ((C.topSum x y : ℝ) - ((C.top : ℝ) - 1 / 2)) =
        -(∑ j : Fin b, (C.c j : ℝ) *
            ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
              (if thrEval (C.u j) (C.v j) (C.θ j) x y then (1 : ℝ) else 0) * ipSign x y) +
          ((C.top : ℝ) - 1 / 2) * (2 : ℝ) ^ n := by
    have hsplit :
        ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
            (-ipSign x y) * ((C.topSum x y : ℝ) - ((C.top : ℝ) - 1 / 2)) =
          -(∑ x : Fin n → Bool, ∑ y : Fin n → Bool, (C.topSum x y : ℝ) * ipSign x y) +
            ((C.top : ℝ) - 1 / 2) *
              (∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ipSign x y) := by
      have hpt : ∀ x y : Fin n → Bool,
          (-ipSign x y) * ((C.topSum x y : ℝ) - ((C.top : ℝ) - 1 / 2)) =
            -((C.topSum x y : ℝ) * ipSign x y) + ((C.top : ℝ) - 1 / 2) * ipSign x y := by
        intro x y; ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
    rw [hsplit, sum_ipSign_all]
    congr 2
    have htop : ∀ x y : Fin n → Bool,
        (C.topSum x y : ℝ) * ipSign x y =
          ∑ j : Fin b, (C.c j : ℝ) *
            ((if thrEval (C.u j) (C.v j) (C.θ j) x y then (1 : ℝ) else 0) * ipSign x y) := by
      intro x y
      unfold Depth2ThresholdCircuit.topSum
      push_cast
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      cases thrEval (C.u j) (C.v j) (C.θ j) x y <;> simp
    simp_rw [htop]
    calc ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ∑ j : Fin b,
            (C.c j : ℝ) *
              ((if thrEval (C.u j) (C.v j) (C.θ j) x y then (1 : ℝ) else 0) * ipSign x y)
        = ∑ x : Fin n → Bool, ∑ j : Fin b, ∑ y : Fin n → Bool,
            (C.c j : ℝ) *
              ((if thrEval (C.u j) (C.v j) (C.θ j) x y then (1 : ℝ) else 0) * ipSign x y) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j : Fin b, ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
            (C.c j : ℝ) *
              ((if thrEval (C.u j) (C.v j) (C.θ j) x y then (1 : ℝ) else 0) * ipSign x y) :=
          Finset.sum_comm
      _ = ∑ j : Fin b, (C.c j : ℝ) *
            ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
              (if thrEval (C.u j) (C.v j) (C.θ j) x y then (1 : ℝ) else 0) * ipSign x y := by
          apply Finset.sum_congr rfl
          intro j _
          simp_rw [← Finset.mul_sum]
  -- Step 4: Bound each bottom threshold gate by `thrGate_ip_correlation` and the bias term by `topWeight`.
  have hgates_ub :
      -(∑ j : Fin b, (C.c j : ℝ) *
          ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
            (if thrEval (C.u j) (C.v j) (C.θ j) x y then (1 : ℝ) else 0) * ipSign x y) ≤
        (C.topWeight : ℝ) * (((n : ℝ) + 1) * Real.sqrt ((2 : ℝ) ^ (3 * n))) := by
    have h1 :
        -(∑ j : Fin b, (C.c j : ℝ) *
            ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
              (if thrEval (C.u j) (C.v j) (C.θ j) x y then (1 : ℝ) else 0) * ipSign x y) ≤
          ∑ j : Fin b, |(C.c j : ℝ)| *
            |∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
              (if thrEval (C.u j) (C.v j) (C.θ j) x y then (1 : ℝ) else 0) * ipSign x y| := by
      have hneg := neg_le_abs
        (∑ j : Fin b, (C.c j : ℝ) *
          ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
            (if thrEval (C.u j) (C.v j) (C.θ j) x y then (1 : ℝ) else 0) * ipSign x y)
      have htri := Finset.abs_sum_le_sum_abs
        (fun j : Fin b => (C.c j : ℝ) *
          ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
            (if thrEval (C.u j) (C.v j) (C.θ j) x y then (1 : ℝ) else 0) * ipSign x y)
        Finset.univ
      simp_rw [abs_mul] at htri
      linarith
    have h2 :
        ∑ j : Fin b, |(C.c j : ℝ)| *
            |∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
              (if thrEval (C.u j) (C.v j) (C.θ j) x y then (1 : ℝ) else 0) * ipSign x y| ≤
          ∑ j : Fin b, |(C.c j : ℝ)| * (((n : ℝ) + 1) * Real.sqrt ((2 : ℝ) ^ (3 * n))) := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (thrGate_ip_correlation (C.u j) (C.v j) (C.θ j)) (abs_nonneg _)
    have hW : ∑ j : Fin b, |(C.c j : ℝ)| = (C.topWeight : ℝ) := by
      unfold Depth2ThresholdCircuit.topWeight
      push_cast
      rfl
    rw [← Finset.sum_mul, hW] at h2
    exact le_trans h1 h2
  have hbias_ub :
      ((C.top : ℝ) - 1 / 2) * (2 : ℝ) ^ n ≤
        (C.topWeight : ℝ) * Real.sqrt ((2 : ℝ) ^ (3 * n)) := by
    have htop := abs_top_sub_half_le_topWeight hn C hC
    have h1 : ((C.top : ℝ) - 1 / 2) * (2 : ℝ) ^ n ≤
        (C.topWeight : ℝ) * (2 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right (le_trans (le_abs_self _) htop) (by positivity)
    have h2n_le : (2 : ℝ) ^ n ≤ Real.sqrt ((2 : ℝ) ^ (3 * n)) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)]
      apply Real.sqrt_le_sqrt
      rw [← pow_mul]
      have hpow : (2 : ℝ) ^ (n * 2) ≤ (2 : ℝ) ^ (3 * n) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      exact hpow
    have hW0 : (0 : ℝ) ≤ (C.topWeight : ℝ) := by exact_mod_cast C.topWeight_nonneg
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2n_le hW0)
  -- Step 5: Combine bounds, clear the factor of `1/2`, square, and cancel `2^(3n)`.
  have hcomb :
      (2 : ℝ) ^ (2 * n) ≤
        (2 * (C.topWeight : ℝ) * ((n : ℝ) + 2)) * Real.sqrt ((2 : ℝ) ^ (3 * n)) := by
    rw [hexpand] at hsum_lb
    linarith
  have hsq :
      ((2 : ℝ) ^ (2 * n)) ^ 2 ≤
        ((2 * (C.topWeight : ℝ) * ((n : ℝ) + 2)) * Real.sqrt ((2 : ℝ) ^ (3 * n))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hcomb 2
  rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (3 * n))] at hsq
  have hlhs : ((2 : ℝ) ^ (2 * n)) ^ 2 = (2 : ℝ) ^ n * (2 : ℝ) ^ (3 * n) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  rw [hlhs] at hsq
  have hreal : (2 : ℝ) ^ n ≤ (2 * (C.topWeight : ℝ) * ((n : ℝ) + 2)) ^ 2 :=
    le_of_mul_le_mul_right hsq (by positivity : (0 : ℝ) < (2 : ℝ) ^ (3 * n))
  exact_mod_cast hreal

/-- Slack-adjusted integer form matching `(2 : ℤ) ^ n ≤ (2 * (C.topWeight + 1) * (n + 2)) ^ 2`. -/
theorem ip2_maj_thr_lower_bound_succ {n b : ℕ} (hn : 1 ≤ n)
    (C : Depth2ThresholdCircuit n b) (hC : C.Computes ip2) :
    (2 : ℤ) ^ n ≤ (2 * (C.topWeight + 1) * ((n : ℤ) + 2)) ^ 2 := by
  have h := ip2_maj_thr_lower_bound hn C hC
  have hW0 : 0 ≤ C.topWeight := C.topWeight_nonneg
  have hle : 2 * C.topWeight * ((n : ℤ) + 2) ≤ 2 * (C.topWeight + 1) * ((n : ℤ) + 2) := by
    nlinarith
  have hnonneg : 0 ≤ 2 * C.topWeight * ((n : ℤ) + 2) := by nlinarith
  exact le_trans h (pow_le_pow_left₀ hnonneg hle 2)

/-- Square-root form of the HMPST (1993) top-weight lower bound:
`√(2 ^ n) / (2 * (n + 2)) ≤ C.topWeight`. -/
theorem ip2_maj_thr_topWeight_sqrt_lower_bound {n b : ℕ} (hn : 1 ≤ n)
    (C : Depth2ThresholdCircuit n b) (hC : C.Computes ip2) :
    Real.sqrt ((2 : ℝ) ^ n) / (2 * ((n : ℝ) + 2)) ≤ (C.topWeight : ℝ) := by
  have h := ip2_maj_thr_lower_bound hn C hC
  have hr : (2 : ℝ) ^ n ≤ (2 * (C.topWeight : ℝ) * ((n : ℝ) + 2)) ^ 2 := by exact_mod_cast h
  have hW0 : (0 : ℝ) ≤ (C.topWeight : ℝ) := by exact_mod_cast C.topWeight_nonneg
  have hden : (0 : ℝ) < 2 * ((n : ℝ) + 2) := by positivity
  have hprod0 : (0 : ℝ) ≤ 2 * (C.topWeight : ℝ) * ((n : ℝ) + 2) := by positivity
  have hsqrt := Real.sqrt_le_sqrt hr
  rw [Real.sqrt_sq hprod0] at hsqrt
  rw [div_le_iff₀ hden]
  linarith

/-- **Unweighted `MAJ ∘ THR` Exponential Gate-Count Lower Bound (`[PROVED]`)**:
If every top weight satisfies `|C.c j| ≤ 1` (e.g., unweighted majority or `±1`-weighted majority
over arbitrary real linear threshold gates), then `(2 : ℤ) ^ n ≤ (2 * b * (n + 2)) ^ 2`. -/
theorem ip2_unweighted_maj_thr_gate_lower_bound {n b : ℕ} (hn : 1 ≤ n)
    (C : Depth2ThresholdCircuit n b) (hC : C.Computes ip2)
    (hw : ∀ j : Fin b, |C.c j| ≤ 1) :
    (2 : ℤ) ^ n ≤ (2 * (b : ℤ) * ((n : ℤ) + 2)) ^ 2 := by
  have h := ip2_maj_thr_lower_bound hn C hC
  have hWb : C.topWeight ≤ (b : ℤ) := by
    calc C.topWeight = ∑ j : Fin b, |C.c j| := rfl
      _ ≤ ∑ _j : Fin b, (1 : ℤ) := Finset.sum_le_sum fun j _ => hw j
      _ = (b : ℤ) := by simp
  have hW0 : 0 ≤ C.topWeight := C.topWeight_nonneg
  have hle : 2 * C.topWeight * ((n : ℤ) + 2) ≤ 2 * (b : ℤ) * ((n : ℤ) + 2) := by nlinarith
  have hnonneg : 0 ≤ 2 * C.topWeight * ((n : ℤ) + 2) := by nlinarith
  exact le_trans h (pow_le_pow_left₀ hnonneg hle 2)

/-- Square-root gate-count form for unweighted `MAJ ∘ THR`:
`√(2 ^ n) / (2 * (n + 2)) ≤ b`. -/
theorem ip2_unweighted_maj_thr_gate_sqrt_lower_bound {n b : ℕ} (hn : 1 ≤ n)
    (C : Depth2ThresholdCircuit n b) (hC : C.Computes ip2)
    (hw : ∀ j : Fin b, |C.c j| ≤ 1) :
    Real.sqrt ((2 : ℝ) ^ n) / (2 * ((n : ℝ) + 2)) ≤ (b : ℝ) := by
  have h := ip2_unweighted_maj_thr_gate_lower_bound hn C hC hw
  have hr : (2 : ℝ) ^ n ≤ (2 * (b : ℝ) * ((n : ℝ) + 2)) ^ 2 := by exact_mod_cast h
  have hden : (0 : ℝ) < 2 * ((n : ℝ) + 2) := by positivity
  have hprod0 : (0 : ℝ) ≤ 2 * (b : ℝ) * ((n : ℝ) + 2) := by positivity
  have hsqrt := Real.sqrt_le_sqrt hr
  rw [Real.sqrt_sq hprod0] at hsqrt
  rw [div_le_iff₀ hden]
  linarith

end Depth2ThresholdCircuitLowerBound

/-! ## Section 5: Concrete Non-Trivial Expressivity Witness (`n = 1`) -/

section ExpressivityWitness

/-- Concrete 1-gate `Depth2ThresholdCircuit 1 1` computing `ip2` on `n = 1` (`x 0 && y 0`):
single bottom threshold gate `x₀ + y₀ ≥ 2` with top weight `c 0 = 1` and top threshold `1`. -/
def ip2WitnessCircuit1 : Depth2ThresholdCircuit 1 1 where
  u := fun _ _ => 1
  v := fun _ _ => 1
  θ := fun _ => 2
  c := fun _ => 1
  top := 1

/-- The concrete witness `ip2WitnessCircuit1` computes `ip2` on all `2² = 4` input pairs. -/
theorem ip2WitnessCircuit1_computes : ip2WitnessCircuit1.Computes ip2 := by
  intro x y
  have hip : ip2 x y = (x 0 && y 0) := by
    rw [ip2_eq_parity]
    simp only [Fin.sum_univ_one]
    cases x 0 <;> cases y 0 <;> decide
  have hgate : thrEval (ip2WitnessCircuit1.u 0) (ip2WitnessCircuit1.v 0)
      (ip2WitnessCircuit1.θ 0) x y = (x 0 && y 0) := by
    cases hx : x 0 <;> cases hy : y 0
    · simp only [Bool.false_and, Bool.eq_false_iff, ne_eq, thrEval_eq_true,
        ip2WitnessCircuit1, linScore, Fin.sum_univ_one, hx, hy]
      norm_num
    · simp only [Bool.false_and, Bool.eq_false_iff, ne_eq, thrEval_eq_true,
        ip2WitnessCircuit1, linScore, Fin.sum_univ_one, hx, hy]
      norm_num
    · simp only [Bool.and_false, Bool.eq_false_iff, ne_eq, thrEval_eq_true,
        ip2WitnessCircuit1, linScore, Fin.sum_univ_one, hx, hy]
      norm_num
    · simp only [Bool.and_true, thrEval_eq_true,
        ip2WitnessCircuit1, linScore, Fin.sum_univ_one, hx, hy]
      norm_num
  rw [hip]
  unfold Depth2ThresholdCircuit.eval Depth2ThresholdCircuit.topSum
  rw [Fin.sum_univ_one, hgate]
  simp only [ip2WitnessCircuit1, one_mul]
  cases x 0 <;> cases y 0 <;> decide

/-- The `n = 1` witness has total top weight `1`. -/
theorem ip2WitnessCircuit1_topWeight : ip2WitnessCircuit1.topWeight = 1 := by
  simp [Depth2ThresholdCircuit.topWeight, ip2WitnessCircuit1]

/-- Explicit numerical sanity check of `ip2_maj_thr_lower_bound` on `ip2WitnessCircuit1`:
`2 ^ 1 = 2 ≤ 36 = (2 * 1 * 3) ^ 2`. -/
theorem ip2WitnessCircuit1_satisfies_bound :
    (2 : ℤ) ^ 1 ≤ (2 * ip2WitnessCircuit1.topWeight * ((1 : ℤ) + 2)) ^ 2 :=
  ip2_maj_thr_lower_bound (le_refl 1) ip2WitnessCircuit1 ip2WitnessCircuit1_computes

end ExpressivityWitness

end ComplexityTheory.ThresholdCircuitLowerBounds
