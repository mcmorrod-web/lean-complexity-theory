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

public import LeanComplexity.Complexity
public import LeanComplexity.ImpagliazzoHardcore
public import LeanComplexity.TM2Subroutine
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Average-Case Complexity, Levin Completeness, and Impagliazzo's Five Worlds (`[PROVED]`)

This module develops the mathematical foundations of average-case complexity theory on top of
`LeanComplexity.Complexity`, `LeanComplexity.TM2Subroutine`, and
`LeanComplexity.ImpagliazzoHardcore`.

## Structure & Epistemic Status

1. **Section 1 — Distributional Problems, Levin's `AvgP`, `DistNP`, `HeurP`, and Distributional
   Reductions (`[PROVED]`):**
   - `BitDist`, `DistProblem`, `uniformDist`, `uniformDistProblem`, `tailProb`, `errProb`, and
     lexicographic cumulative distribution functions (`lexLe`, `cdf`).
   - Exact discrete `1/k`-th moment formulation of Levin's (1986) polynomial-on-average running
     time (`InAvgPTimeOn`), proved strictly equivalent (`inAvgPTimeOn_iff_inLevinTailOn`) to the
     polynomial-tail formulation (`InLevinTailOn`) via Markov's inequality and layer-cake
     summation, together with the `1/t` tail bound (`inAvgPTimeOn_pow_tail_bound`).
   - Closure of `InAvgPTimeOn` under worst-case polynomial bounds, pointwise addition, polynomial
     composition (`avgP_closed_under_poly_overhead`, capturing machine-model independence), and
     polynomial-stretch Levin domination (`inAvgPTimeOn_of_levin_dom`, via iterated discrete
     Cauchy–Schwarz in `ℚ`).
   - Positive and negative separation witnesses on `uniformDist`: `avgPTime_poly_on_uniform`,
     `avgPTime_rare_exp_on_uniform` (an exponential worst-case spike `2 ^ n` on `0 ^ n` lying in
     `AvgP`), and `not_avgPTime_always_exp_on_uniform`.
   - `IsPolyComputableDist` (exact rational denominator bound `≤ 2 ^ p(n)` supporting both
     `uniformDist` and Levin's universal distribution `levinInstWeight`), `InDistNP`, `TimedAlg`,
     `InAvgP`, `InHeurP`, and `DistReduces`.
   - *Model fidelity note:* `TimedAlg` packages a deterministic decision function, its per-input
     runtime, and a clocked execution interface whose polynomial-clock truncations and poly-time
     compositions land in `ComplexityTheory.P` (`FinTM2` polynomial time). `IsPolyComputableDist`
     records the exact polynomial-bit denominator bound (capturing `uniformDist` and
     `levinInstWeight` without building a full `FinTM2` binary-division library).
   - Main theorems: `avgP_of_worstCaseP`, `inAvgP_implies_inHeurP` (exact Markov `1 / q(n)` error
     bound), `distReduces_refl`, `distReduces_trans`, and `avgP_closed_under_distReduces`.

2. **Section 2 — Levin (1986) Bounded Halting is `DistNP`-Complete (Relative to Interface) (`[PROVED]`):**
   - Completeness is proved relative to the explicit `UnivClockModel` + `PolyPrefixCode`
     interfaces and the denominator-bound relaxation `IsPolyComputableDist`.
   - `BHInstance`, self-delimiting unary-clock encoding `encodeBH` (proved injective via
     `BitstringEncoding.undelimit_delimit`), telescoping time weight
     `timeWeight t = 1 / ((t + 1) * (t + 2))` (exact closed form `1 - 1 / (T + 1)`), and universal
     Levin weight `levinInstWeight (m, x, t) = timeWeight |m| * 2 ^ (-|m|) * timeWeight |x| * 2 ^ (-|x|) * timeWeight t`,
     assembled into the normalized distribution `bhDist` (proved `IsPolyComputableDist`).
   - **Shannon / Levin prefix-coding domination (`shannon_coding_domination`)**: for any positive
     probability sub-distribution `μ` on a finite domain, code lengths
     `ℓ(x) = Nat.log 2 ⌊1 / μ x⌋₊ + 1` satisfy Kraft's inequality `∑ 2 ^ (-ℓ x) ≤ 1` and
     factor-of-2 domination `μ x ≤ 2 * 2 ^ (-ℓ x)`.
   - `UnivClockModel` (explicit universal clocked verifier interface abstracting the `FinTM2`
     universal simulation) and `PolyPrefixCode` (poly-time prefix-coding domination
     `D.dist n x ≤ domPoly(n) * 2 ^ (-|code x|)`).
   - **Levin's Completeness Theorem (`levin_distNP_complete`)**: every `D` with a `PolyPrefixCode`
     representation reduces via `DistReduces` to `U.bhDistProblem`, and hence
     `InAvgP U.bhDistProblem → InAvgP D` (`bh_avgP_implies_D_avgP`).
   - Concrete non-vacuity witnesses: `finiteBH_nonvacuous_witness` and
     `uniform_polyPrefixCode_witness` (instantiating `PolyPrefixCode` on a `uniformDistProblem`
     with an explicit `FinTM2` encoder).

3. **Section 3 — Impagliazzo's Five Worlds (1995) Formal Hierarchy (`[PROVED]`):**
   - `ComplexityUniverse` encapsulating `P = NP`, `DistNP ⊆ AvgP`, `HasOWF`, `HasPKE`, and the
     three classical structural implications, paired with concrete bridge lemmas directly tying
     to `ComplexityTheory.P`, `NP`, `InDistNP`, and `InAvgP`
     (`concrete_P_eq_NP_implies_DistNP_subset_AvgP`, `concrete_hard_distNP_implies_P_ne_NP`).
   - `ImpagliazzoWorld`, `InAlgorithmica`, `InHeuristica`, `InPessiland`, `InMinicrypt`,
     `InCryptomania`, and `InWorld`.
   - Exact partition theorems: `impagliazzo_five_worlds_exhaustive`,
     `impagliazzo_five_worlds_pairwise_disjoint`, `impagliazzo_five_worlds_unique`,
     `pke_implies_owf_and_distNP_hard`, `owf_implies_P_ne_NP`, `not_avgP_implies_P_ne_NP`,
     `every_world_satisfiable`, and exact Boolean classification (`five_worlds_valid_iff`).
   - Five explicit constructive model witnesses (`witness_algorithmica`, `witness_heuristica`,
     `witness_pessiland`, `witness_minicrypt`, `witness_cryptomania`).

4. **Section 4 — Hardcore-to-Heuristic Bridge (`[PROVED]`):**
   - Bridges directly to `ComplexityTheory.agreeSign`, `majOfPreds`, and
     `impagliazzo_hardcore_measure` in `LeanComplexity.ImpagliazzoHardcore`.
   - `hardcore_measure_uniform_err_lower_bound` (division-free integer inequality),
     `hardcore_measure_uniform_err_rat` (exact `ℚ` lower bound `δ * (1/2 - ε) ≤ errProb`),
     `heurP_refutes_hardcore_measure`, `hardcore_from_maj_hardness_lower_bound`, and
     `not_inHeurP_of_hardcore_family`.
   - Concrete tight finite witnesses (`hardcore_refutes_heur_witness` on `xor2` and
     `hardcore_partial_density_witness` achieving exact tightness `err = 1/4 = δ * (1/2 - ε)`).

*References:*
- L. A. Levin, *Average case complete problems*, SIAM J. Comput. 15(1), 1986, pp. 285–286.
- R. Impagliazzo, *A personal view of average-case complexity*, Proc. Structure in Complexity
  Theory (CCC), 1995, pp. 134–147.
- R. Impagliazzo, *Hard-core distributions for somewhat hard problems*, FOCS 1995, pp. 538–545.
- A. Bogdanov and L. Trevisan, *Average-case complexity*, Foundations and Trends in Theoretical
  Computer Science 2(1), 2006, pp. 1–106.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Ch. 18, 2009.
-/

@[expose] public section

namespace ComplexityTheory.AverageCaseComplexity

open ComplexityTheory BitstringEncoding

/-! ## Shared Elementary Lemmas -/

section Helpers

/-- For every `p : Polynomial ℕ` and `n ≥ 1`, `p.eval n` is bounded by the coefficient sum times
`n ^ p.natDegree`. -/
lemma poly_eval_le_coeffSum_mul_pow (p : Polynomial ℕ) {n : ℕ} (hn : 1 ≤ n) :
    p.eval n ≤ (p.sum fun _ c => c) * n ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum, Polynomial.sum]
  calc ∑ e ∈ p.support, p.coeff e * n ^ e
      ≤ ∑ e ∈ p.support, p.coeff e * n ^ p.natDegree := by
        apply Finset.sum_le_sum
        intro e he
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (Polynomial.le_natDegree_of_mem_supp e he))
    _ = (∑ e ∈ p.support, p.coeff e) * n ^ p.natDegree := by
        rw [Finset.sum_mul]

/-- Every `p : Polynomial ℕ` is dominated on `n ≥ 1` by `C * n ^ k` with positive `C, k`. -/
lemma poly_eval_le_pos_mul_pow (p : Polynomial ℕ) :
    ∃ C k : ℕ, 0 < C ∧ 0 < k ∧ ∀ n, 1 ≤ n → p.eval n ≤ C * n ^ k := by
  refine ⟨(p.sum fun _ c => c) + 1, p.natDegree + 1, Nat.succ_pos _, Nat.succ_pos _, ?_⟩
  intro n hn
  calc p.eval n
      ≤ (p.sum fun _ c => c) * n ^ p.natDegree := poly_eval_le_coeffSum_mul_pow p hn
    _ ≤ ((p.sum fun _ c => c) + 1) * n ^ (p.natDegree + 1) :=
        Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_right hn (Nat.le_succ _))

/-- Evaluation of a polynomial over `ℕ` is monotone. -/
lemma poly_eval_le_of_le (p : Polynomial ℕ) {m M : ℕ} (h : m ≤ M) :
    p.eval m ≤ p.eval M := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  apply Finset.sum_le_sum
  intro e _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h e)

/-- Every `p : Polynomial ℕ` satisfies `p.eval m ≤ B * (m + 1) ^ a` for all `m : ℕ`. -/
lemma poly_eval_le_shift_pow (p : Polynomial ℕ) :
    ∃ B a : ℕ, 0 < B ∧ 0 < a ∧ ∀ m : ℕ, p.eval m ≤ B * (m + 1) ^ a := by
  refine ⟨(p.sum fun _ c => c) + 1, p.natDegree + 1, Nat.succ_pos _, Nat.succ_pos _, ?_⟩
  intro m
  rw [Polynomial.eval_eq_sum, Polynomial.sum]
  calc ∑ e ∈ p.support, p.coeff e * m ^ e
      ≤ ∑ e ∈ p.support, p.coeff e * (m + 1) ^ (p.natDegree + 1) := by
        apply Finset.sum_le_sum
        intro e he
        have hle : e ≤ p.natDegree + 1 :=
          le_trans (Polynomial.le_natDegree_of_mem_supp e he) (Nat.le_succ _)
        exact Nat.mul_le_mul_left _
          (le_trans (Nat.pow_le_pow_left (Nat.le_succ m) e)
            (Nat.pow_le_pow_right (Nat.succ_pos m) hle))
    _ = (∑ e ∈ p.support, p.coeff e) * (m + 1) ^ (p.natDegree + 1) := by
        rw [Finset.sum_mul]
    _ ≤ ((p.sum fun _ c => c) + 1) * (m + 1) ^ (p.natDegree + 1) :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)

/-- Exact encoded length of a `List Bool` under the canonical `BitstringEncoding`. -/
lemma bitEncode_listBool_length_eq (x : List Bool) :
    (bitEncode x).length = 3 * x.length := by
  induction x with
  | nil => rfl
  | cons b t ih =>
    have hcons : bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl
    rw [hcons]
    simp only [List.length_cons, ih]
    omega

/-- Every `IsPolyTime` bitstring function is polynomially length-bounded. -/
theorem isPolyTime_fun_len_poly_bound {f : List Bool → List Bool} (hf : IsPolyTime f) :
    ∃ q : Polynomial ℕ, ∀ x : List Bool, (f x).length ≤ q.eval x.length := by
  obtain ⟨h⟩ := hf
  refine ⟨h.outputPoly.comp (Polynomial.C 3 * Polynomial.X), fun x => ?_⟩
  have hOut := h.output_length_le_outputPoly x
  change (bitEncode (f x)).length ≤ h.outputPoly.eval (bitEncode x).length at hOut
  rw [bitEncode_listBool_length_eq, bitEncode_listBool_length_eq] at hOut
  simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

/-- Power superadditivity for two natural numbers (`1 ≤ k`). -/
lemma nat_pow_add_pow_le_add_pow (a b : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    a ^ k + b ^ k ≤ (a + b) ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h0 : k = 0
    · subst h0; simp
    · calc a ^ (k + 1) + b ^ (k + 1)
          = a ^ k * a + b ^ k * b := by ring
        _ ≤ a ^ k * (a + b) + b ^ k * (a + b) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
              (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
        _ = (a ^ k + b ^ k) * (a + b) := by ring
        _ ≤ (a + b) ^ k * (a + b) := Nat.mul_le_mul_right _ (ih (by omega))
        _ = (a + b) ^ (k + 1) := by ring

/-- Power superadditivity for three natural numbers (`1 ≤ k`). -/
lemma nat_pow_add_three_le (a b c : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    a ^ k + b ^ k + c ^ k ≤ (a + b + c) ^ k := by
  calc a ^ k + b ^ k + c ^ k
      ≤ (a + b) ^ k + c ^ k := Nat.add_le_add_right (nat_pow_add_pow_le_add_pow a b hk) _
    _ ≤ (a + b + c) ^ k := nat_pow_add_pow_le_add_pow (a + b) c hk

/-- Every natural number `a` lies between consecutive `s`-th powers (`1 ≤ s`). -/
lemma exists_floor_root (a : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    ∃ u : ℕ, u ^ s ≤ a ∧ a < (u + 1) ^ s := by
  have hmem : 0 ^ s ≤ a := by rw [zero_pow (by omega)]; exact Nat.zero_le a
  let S := (Finset.range (a + 1)).filter (fun u => u ^ s ≤ a)
  have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos a), hmem⟩⟩
  let u := S.max' hne
  refine ⟨u, (Finset.mem_filter.mp (Finset.max'_mem S hne)).2, ?_⟩
  by_contra h
  push Not at h
  have hu1_le : u + 1 ≤ a := le_trans (Nat.le_self_pow (by omega) (u + 1)) h
  have hu1_mem : u + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩
  have hle : u + 1 ≤ u := Finset.le_max' S (u + 1) hu1_mem
  omega

/-- Every natural number `a` admits a minimal ceiling `s`-th root `r` (`1 ≤ s`). -/
lemma exists_ceil_root (a : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    ∃ r : ℕ, a ≤ r ^ s ∧ ∀ m : ℕ, m + 1 ≤ r → m ^ s < a := by
  have hex : ∃ r : ℕ, a ≤ r ^ s := ⟨a, Nat.le_self_pow (by omega) a⟩
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  intro m hm
  have hnot := Nat.find_min hex (show m < Nat.find hex by omega)
  omega

/-- Elementary telescoping sum `∑_{m=0}^{M-1} 1 / ((m + 1) * (m + 2)) = 1 - 1 / (M + 1)`. -/
lemma sum_telescoping_inv_mul (M : ℕ) :
    ∑ m ∈ Finset.range M, (1 : ℚ) / (((m + 1 : ℕ) * (m + 2 : ℕ)) : ℚ) =
      1 - 1 / ((M + 1 : ℕ) : ℚ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : (0 : ℚ) < (M : ℚ) + 1 := by positivity
    have h2 : (0 : ℚ) < (M : ℚ) + 2 := by positivity
    push_cast
    field_simp
    ring

/-- Elementary bound `∑_{m=1}^{M} 1 / m ^ 2 ≤ 2` proved purely in `ℚ`. -/
lemma sum_inv_sq_le_two (M : ℕ) :
    ∑ m ∈ Finset.range M, (1 : ℚ) / (((m + 1 : ℕ) : ℚ) ^ 2) ≤ 2 := by
  cases M with
  | zero => norm_num
  | succ M =>
    rw [Finset.sum_range_succ']
    have hterm : ∑ k ∈ Finset.range M, (1 : ℚ) / (((k + 1 + 1 : ℕ) : ℚ) ^ 2) ≤
        ∑ k ∈ Finset.range M, (1 : ℚ) / (((k + 1 : ℕ) * (k + 2 : ℕ)) : ℚ) := by
      apply Finset.sum_le_sum
      intro k _
      have hpos : (0 : ℚ) < (((k + 1 : ℕ) * (k + 2 : ℕ)) : ℚ) := by positivity
      have hle : (((k + 1 : ℕ) * (k + 2 : ℕ)) : ℚ) ≤ ((k + 1 + 1 : ℕ) : ℚ) ^ 2 := by
        push_cast; nlinarith
      exact one_div_le_one_div_of_le hpos hle
    have htel := sum_telescoping_inv_mul M
    have hnonneg : (0 : ℚ) ≤ 1 / ((M + 1 : ℕ) : ℚ) := by positivity
    have hfirst : (1 : ℚ) / (((0 + 1 : ℕ) : ℚ) ^ 2) = 1 := by norm_num
    rw [hfirst]
    linarith

/-- Discrete weighted Cauchy–Schwarz inequality in `ℚ` (zero `Real.sqrt`). -/
lemma weighted_sq_le_weighted_sum_sq {ι : Type*} [Fintype ι]
    (μ : ι → ℚ) (hnn : ∀ i, 0 ≤ μ i) (hsum : ∑ i : ι, μ i = 1) (b : ι → ℚ) :
    (∑ i : ι, μ i * b i) ^ 2 ≤ ∑ i : ι, μ i * (b i) ^ 2 := by
  have hdiff : 0 ≤ ∑ i : ι, ∑ j : ι, μ i * μ j * (b i - b j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hnn i) (hnn j)) (sq_nonneg _)
  have hident :
      ∑ i : ι, ∑ j : ι, μ i * μ j * (b i - b j) ^ 2 =
        2 * ((∑ i : ι, μ i) * (∑ j : ι, μ j * (b j) ^ 2) - (∑ i : ι, μ i * b i) ^ 2) := by
    have hexpand : ∀ i j : ι,
        μ i * μ j * (b i - b j) ^ 2 =
          (μ i * (b i) ^ 2) * μ j + μ i * (μ j * (b j) ^ 2) - 2 * ((μ i * b i) * (μ j * b j)) := by
      intro i j; ring
    simp_rw [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  rw [hident, hsum] at hdiff
  linarith

/-- Iterated discrete Cauchy–Schwarz (power-mean inequality for exponent `2 ^ j`) in `ℚ`. -/
lemma weighted_pow_two_mean_le {ι : Type*} [Fintype ι]
    (μ : ι → ℚ) (hnn : ∀ i, 0 ≤ μ i) (hsum : ∑ i : ι, μ i = 1)
    (b : ι → ℚ) (hb : ∀ i, 0 ≤ b i) (B : ℚ) (hB : 0 ≤ B) :
    ∀ j : ℕ, ∑ i : ι, μ i * (b i) ^ (2 ^ j) ≤ B ^ (2 ^ j) → ∑ i : ι, μ i * b i ≤ B := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro h
    have hpow : ∀ i, (b i) ^ (2 ^ (j + 1)) = ((b i) ^ (2 ^ j)) ^ 2 := fun i => by
      rw [← pow_mul, pow_succ]
    have hBpow : B ^ (2 ^ (j + 1)) = (B ^ (2 ^ j)) ^ 2 := by
      rw [← pow_mul, pow_succ]
    have hcs := weighted_sq_le_weighted_sum_sq μ hnn hsum (fun i => (b i) ^ (2 ^ j))
    have hsq : (∑ i : ι, μ i * (b i) ^ (2 ^ j)) ^ 2 ≤ (B ^ (2 ^ j)) ^ 2 := by
      calc (∑ i : ι, μ i * (b i) ^ (2 ^ j)) ^ 2
          ≤ ∑ i : ι, μ i * ((b i) ^ (2 ^ j)) ^ 2 := hcs
        _ = ∑ i : ι, μ i * (b i) ^ (2 ^ (j + 1)) := by simp_rw [← hpow]
        _ ≤ (B ^ (2 ^ j)) ^ 2 := by rwa [← hBpow]
    have hnonneg : 0 ≤ ∑ i : ι, μ i * (b i) ^ (2 ^ j) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hnn i) (pow_nonneg (hb i) _)
    have hBnn : 0 ≤ B ^ (2 ^ j) := pow_nonneg hB _
    exact ih (by nlinarith)

/-- Every natural number `s` is dominated by `2 ^ s`. -/
lemma nat_le_two_pow (s : ℕ) : s ≤ 2 ^ s :=
  Nat.le_of_lt Nat.lt_two_pow_self

/-- Quadratic vs. exponential: `m ^ 2 < 2 ^ m` for all `m ≥ 5`. -/
lemma sq_lt_two_pow {m : ℕ} (hm : 5 ≤ m) : m ^ 2 < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h1 : 2 * m + 1 ≤ m ^ 2 := by nlinarith
    calc (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) := by ring
      _ ≤ m ^ 2 + m ^ 2 := Nat.add_le_add_left h1 _
      _ = 2 * m ^ 2 := by ring
      _ < 2 * 2 ^ m := Nat.mul_lt_mul_of_pos_left ih (by omega)
      _ = 2 ^ (m + 1) := by ring

/-- Polynomial growth is eventually strictly beaten by `2 ^ n`. -/
lemma exists_pow_two_gt_mul_pow (C k : ℕ) : ∃ n : ℕ, 1 ≤ n ∧ (C * n) ^ k < 2 ^ n := by
  let a : ℕ := C + 2 * k + 5
  have ha_ge : 5 ≤ a := by omega
  have hstrict : 2 * a * k < 2 ^ a := by
    have hsq : a ^ 2 < 2 ^ a := sq_lt_two_pow ha_ge
    have h1 : 2 * k ≤ a := by omega
    have h2 : 2 * a * k ≤ a ^ 2 := by nlinarith
    omega
  refine ⟨2 ^ a, Nat.one_le_two_pow, ?_⟩
  rw [Nat.mul_pow]
  have hC_lt : C < 2 ^ a := lt_of_lt_of_le (by omega : C < a) (nat_le_two_pow a)
  calc C ^ k * (2 ^ a) ^ k
      ≤ (2 ^ a) ^ k * (2 ^ a) ^ k :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (le_of_lt hC_lt) k)
    _ = 2 ^ (2 * a * k) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    _ < 2 ^ (2 ^ a) := Nat.pow_lt_pow_right (by omega) hstrict

/-- Sum over a `Finset.biUnion` is bounded by the iterated sum for nonnegative functions. -/
lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℚ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := by
      have := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hint : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
      linarith
    linarith

/-- If a rational equals `k / m` with `m > 0`, then its reduced denominator satisfies `q.den ≤ m`. -/
lemma rat_den_le_of_eq_div {q : ℚ} {k : ℤ} {m : ℕ} (hm : 0 < m)
    (hq : q = (k : ℚ) / (m : ℚ)) : q.den ≤ m := by
  have hm_ne : (m : ℚ) ≠ 0 := by positivity
  have hden_ne : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.pos.ne'
  have heq_q : (q.num : ℚ) * (m : ℚ) = (k : ℚ) * (q.den : ℚ) := by
    have hnd : (q.num : ℚ) / (q.den : ℚ) = (k : ℚ) / (m : ℚ) := (Rat.num_div_den q).trans hq
    exact (div_eq_div_iff hden_ne hm_ne).mp hnd
  have heq_z : q.num * (m : ℤ) = k * (q.den : ℤ) := by exact_mod_cast heq_q
  have hdvd_z : (q.den : ℤ) ∣ q.num * (m : ℤ) := ⟨k, by linarith⟩
  have hdvd_n : q.den ∣ q.num.natAbs * m := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd_z
    simpa [Int.natAbs_mul] using this
  have hcop : Nat.Coprime q.den q.num.natAbs := q.reduced.symm
  have hdvd_m : q.den ∣ m := hcop.dvd_of_dvd_mul_left hdvd_n
  exact Nat.le_of_dvd hm hdvd_m

/-- Evaluation of a length-indexed function on a `List Bool`. -/
def evalAtList {α : Type*} (T : (n : ℕ) → (Fin n → Bool) → α) (x : List Bool) : α :=
  T x.length (fun i => x.get i)

lemma evalAtList_congr {α : Type*} (T : (n : ℕ) → (Fin n → Bool) → α)
    {n : ℕ} {x : Fin n → Bool} {l : List Bool} (hl : l = List.ofFn x) :
    evalAtList T l = T n x := by
  subst hl
  unfold evalAtList
  have hgen : ∀ (m : ℕ) (hm : m = n) (g : Fin m → Bool),
      (∀ i : Fin m, g i = x (i.cast hm)) → T m g = T n x := by
    intro m hm g hg; subst hm
    congr 1; funext i; exact hg i
  exact hgen (List.ofFn x).length List.length_ofFn (fun i => (List.ofFn x).get i) (fun i => by simp [List.get_eq_getElem, List.getElem_ofFn]; rfl)

@[simp]
lemma evalAtList_ofFn {α : Type*} (T : (n : ℕ) → (Fin n → Bool) → α) {n : ℕ} (x : Fin n → Bool) :
    evalAtList T (List.ofFn x) = T n x :=
  evalAtList_congr T rfl

end Helpers

/-! ## Section 1 — Distributional Problems, Levin's `AvgP`, `DistNP`, `HeurP`, and Reductions (`[PROVED]`) -/

section DistributionalComplexity

/-- A family of rational probability distributions on `{0, 1}^n` indexed by input length `n`. -/
abbrev BitDist := (n : ℕ) → (Fin n → Bool) → ℚ

/-- A distributional decision problem `(L, μ)` pairing a Boolean language with a length-indexed
probability distribution on `{0, 1}^n`. -/
structure DistProblem where
  lang : DecisionProblem
  dist : BitDist
  dist_nonneg : ∀ n x, 0 ≤ dist n x
  dist_sum_one : ∀ n, ∑ x : Fin n → Bool, dist n x = 1

/-- Every individual probability mass in a `DistProblem` is at most `1`. -/
lemma DistProblem.dist_le_one (D : DistProblem) (n : ℕ) (x : Fin n → Bool) :
    D.dist n x ≤ 1 := by
  calc D.dist n x
      ≤ ∑ y : Fin n → Bool, D.dist n y :=
        Finset.single_le_sum (fun y _ => D.dist_nonneg n y) (Finset.mem_univ x)
    _ = 1 := D.dist_sum_one n

/-- The uniform distribution on `{0, 1}^n`. -/
def uniformDist : BitDist := fun n _ => 1 / (2 ^ n : ℚ)

lemma uniformDist_pos (n : ℕ) (x : Fin n → Bool) : 0 < uniformDist n x := by
  unfold uniformDist; positivity

lemma uniformDist_nonneg (n : ℕ) (x : Fin n → Bool) : 0 ≤ uniformDist n x :=
  le_of_lt (uniformDist_pos n x)

lemma uniformDist_sum_one (n : ℕ) : ∑ x : Fin n → Bool, uniformDist n x = 1 := by
  simp only [uniformDist, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpos : (2 : ℚ) ^ n ≠ 0 := by positivity
  field_simp

/-- Package a decision problem `L` with the uniform distribution on `{0, 1}^n`. -/
def uniformDistProblem (L : DecisionProblem) : DistProblem where
  lang := L
  dist := uniformDist
  dist_nonneg := uniformDist_nonneg
  dist_sum_one := uniformDist_sum_one

/-- Lexicographic order on bitstrings `Fin n → Bool`, lifted from `List.ofFn`. -/
def lexLe {n : ℕ} (y x : Fin n → Bool) : Prop :=
  List.ofFn y ≤ List.ofFn x

instance {n : ℕ} : DecidableRel (@lexLe n) := fun y x => by
  unfold lexLe; infer_instance

/-- Exact cumulative distribution function `cdf μ n x = ∑_{y ≤_lex x} μ n y`. -/
def cdf (μ : BitDist) (n : ℕ) (x : Fin n → Bool) : ℚ :=
  ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => lexLe y x), μ n y

lemma cdf_nonneg (D : DistProblem) (n : ℕ) (x : Fin n → Bool) : 0 ≤ cdf D.dist n x :=
  Finset.sum_nonneg fun y _ => D.dist_nonneg n y

lemma cdf_le_one (D : DistProblem) (n : ℕ) (x : Fin n → Bool) : cdf D.dist n x ≤ 1 := by
  calc cdf D.dist n x
      ≤ ∑ y : Fin n → Bool, D.dist n y :=
        Finset.sum_le_univ_sum_of_nonneg fun y => D.dist_nonneg n y
    _ = 1 := D.dist_sum_one n

lemma cdf_mono (D : DistProblem) (n : ℕ) {x₁ x₂ : Fin n → Bool} (h : lexLe x₁ x₂) :
    cdf D.dist n x₁ ≤ cdf D.dist n x₂ := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact le_trans hy h
  · intro y _ _; exact D.dist_nonneg n y

/-- Tail probability `Pr_{x ∼ μ_n}[T(n, x) ≥ t]`. -/
def tailProb (μ : BitDist) (T : (n : ℕ) → (Fin n → Bool) → ℕ) (n t : ℕ) : ℚ :=
  ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => t ≤ T n x), μ n x

/-- Distributional error probability `Pr_{x ∼ μ_n}[A(x) ≠ L(x)]`. -/
def errProb (μ : BitDist) (A L : DecisionProblem) (n : ℕ) : ℚ :=
  ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => A (List.ofFn x) ≠ L (List.ofFn x)), μ n x

lemma tailProb_nonneg {μ : BitDist} (hnn : ∀ n x, 0 ≤ μ n x)
    (T : (n : ℕ) → (Fin n → Bool) → ℕ) (n t : ℕ) :
    0 ≤ tailProb μ T n t :=
  Finset.sum_nonneg fun x _ => hnn n x

lemma tailProb_le_one {μ : BitDist} (hnn : ∀ n x, 0 ≤ μ n x)
    (hsum : ∀ n, ∑ x : Fin n → Bool, μ n x = 1)
    (T : (n : ℕ) → (Fin n → Bool) → ℕ) (n t : ℕ) :
    tailProb μ T n t ≤ 1 := by
  calc tailProb μ T n t
      ≤ ∑ x : Fin n → Bool, μ n x :=
        Finset.sum_le_univ_sum_of_nonneg fun x => hnn n x
    _ = 1 := hsum n

lemma tailProb_anti {μ : BitDist} (hnn : ∀ n x, 0 ≤ μ n x)
    (T : (n : ℕ) → (Fin n → Bool) → ℕ) (n : ℕ) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    tailProb μ T n t₂ ≤ tailProb μ T n t₁ := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact le_trans h hx
  · intro x _ _; exact hnn n x

lemma errProb_nonneg {μ : BitDist} (hnn : ∀ n x, 0 ≤ μ n x)
    (A L : DecisionProblem) (n : ℕ) :
    0 ≤ errProb μ A L n :=
  Finset.sum_nonneg fun x _ => hnn n x

lemma errProb_le_one {μ : BitDist} (hnn : ∀ n x, 0 ≤ μ n x)
    (hsum : ∀ n, ∑ x : Fin n → Bool, μ n x = 1)
    (A L : DecisionProblem) (n : ℕ) :
    errProb μ A L n ≤ 1 := by
  calc errProb μ A L n
      ≤ ∑ x : Fin n → Bool, μ n x :=
        Finset.sum_le_univ_sum_of_nonneg fun x => hnn n x
    _ = 1 := hsum n

lemma errProb_eq_zero_of_eq (μ : BitDist) {A L : DecisionProblem} (h : ∀ x, A x = L x) (n : ℕ) :
    errProb μ A L n = 0 := by
  unfold errProb
  have : (Finset.univ.filter fun x : Fin n → Bool => A (List.ofFn x) ≠ L (List.ofFn x)) = ∅ := by
    ext x; simp [h]
  simp [this]

lemma errProb_le_tailProb {μ : BitDist} (hnn : ∀ n x, 0 ≤ μ n x)
    (A L : DecisionProblem) (T : (n : ℕ) → (Fin n → Bool) → ℕ) (n t : ℕ)
    (hsub : ∀ x : Fin n → Bool, A (List.ofFn x) ≠ L (List.ofFn x) → t ≤ T n x) :
    errProb μ A L n ≤ tailProb μ T n t := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hsub x hx
  · intro x _ _; exact hnn n x

/-- **Levin's (1986) Polynomial-on-Average Time (`InAvgPTimeOn`)**:
Pure rational/natural exact formulation of `∃ k C ≥ 1, ∀ n ≥ 1, E_{x∼μ_n}[T(n,x)^{1/k}] ≤ C * n`.
Using an integer upper-root witness `r` (`T n x ≤ r n x ^ k`), this is equivalent to the real
`rpow` formulation up to `C ↦ C + 1`. -/
def InAvgPTimeOn (μ : BitDist) (T : (n : ℕ) → (Fin n → Bool) → ℕ) : Prop :=
  ∃ (k C : ℕ), 0 < k ∧ 0 < C ∧
    ∃ r : (n : ℕ) → (Fin n → Bool) → ℕ,
      (∀ n x, T n x ≤ r n x ^ k) ∧
      ∀ n, 1 ≤ n → ∑ x : Fin n → Bool, μ n x * (r n x : ℚ) ≤ (C * n : ℚ)

/-- **Levin's Polynomial Tail Condition (`InLevinTailOn`)**:
`∃ k C ≥ 1, ∀ n ≥ 1, ∀ m ≥ 1, Pr_{x ∼ μ_n}[T(n, x) ≥ m ^ k] ≤ (C * n) / m`. -/
def InLevinTailOn (μ : BitDist) (T : (n : ℕ) → (Fin n → Bool) → ℕ) : Prop :=
  ∃ (k C : ℕ), 0 < k ∧ 0 < C ∧
    ∀ n, 1 ≤ n → ∀ m, 1 ≤ m →
      tailProb μ T n (m ^ k) ≤ (C * n : ℚ) / (m : ℚ)

/-- **Markov's inequality** for the `k`-th root moment witness. -/
theorem markov_bound_moment {μ : BitDist} (hnn : ∀ n x, 0 ≤ μ n x)
    {T : (n : ℕ) → (Fin n → Bool) → ℕ}
    {k C : ℕ} (hk : 0 < k)
    {r : (n : ℕ) → (Fin n → Bool) → ℕ}
    (hTr : ∀ n x, T n x ≤ r n x ^ k)
    (hmean : ∀ n, 1 ≤ n → ∑ x : Fin n → Bool, μ n x * (r n x : ℚ) ≤ (C * n : ℚ))
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    tailProb μ T n (m ^ k) ≤ (C * n : ℚ) / (m : ℚ) := by
  have hm_pos : (0 : ℚ) < (m : ℚ) := by positivity
  rw [le_div_iff₀ hm_pos]
  let S := Finset.univ.filter (fun x : Fin n → Bool => m ^ k ≤ T n x)
  calc tailProb μ T n (m ^ k) * (m : ℚ)
      = ∑ x ∈ S, μ n x * (m : ℚ) := by unfold tailProb; rw [Finset.sum_mul]
    _ ≤ ∑ x ∈ S, μ n x * (r n x : ℚ) := by
        apply Finset.sum_le_sum
        intro x hx
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hpow : m ^ k ≤ r n x ^ k := le_trans hx (hTr n x)
        have hmr : m ≤ r n x := by
          by_contra hlt
          push Not at hlt
          have := Nat.pow_lt_pow_left hlt (by omega : k ≠ 0)
          omega
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmr) (hnn n x)
    _ ≤ ∑ x : Fin n → Bool, μ n x * (r n x : ℚ) :=
        Finset.sum_le_univ_sum_of_nonneg fun x => mul_nonneg (hnn n x) (Nat.cast_nonneg _)
    _ ≤ (C * n : ℚ) := hmean n hn

/-- Levin's moment condition implies the polynomial tail condition. -/
theorem inAvgPTimeOn_imp_inLevinTailOn {μ : BitDist} (hnn : ∀ n x, 0 ≤ μ n x)
    {T : (n : ℕ) → (Fin n → Bool) → ℕ} (h : InAvgPTimeOn μ T) :
    InLevinTailOn μ T := by
  obtain ⟨k, C, hk, hC, r, hTr, hmean⟩ := h
  exact ⟨k, C, hk, hC, fun n hn m hm => markov_bound_moment hnn hk hTr hmean hn hm⟩

/-- The polynomial tail condition implies Levin's moment condition (with exponent `2 * k`),
proved via layer-cake summation and the telescoping bound `∑ 1 / m ^ 2 ≤ 2`. -/
theorem inLevinTailOn_imp_inAvgPTimeOn {μ : BitDist} (hnn : ∀ n x, 0 ≤ μ n x)
    (hsum : ∀ n, ∑ x : Fin n → Bool, μ n x = 1)
    {T : (n : ℕ) → (Fin n → Bool) → ℕ} (h : InLevinTailOn μ T) :
    InAvgPTimeOn μ T := by
  obtain ⟨k, C, hk, hC, htail⟩ := h
  let k' := 2 * k
  have hk' : 0 < k' := by omega
  let r : (n : ℕ) → (Fin n → Bool) → ℕ := fun n x =>
    Classical.choose (exists_ceil_root (T n x) hk')
  have hspec : ∀ n x, T n x ≤ r n x ^ k' ∧ ∀ m : ℕ, m + 1 ≤ r n x → m ^ k' < T n x :=
    fun n x => Classical.choose_spec (exists_ceil_root (T n x) hk')
  refine ⟨k', 2 * C + 1, hk', by omega, r, fun n x => (hspec n x).1, ?_⟩
  intro n hn
  let M : ℕ := ∑ x : Fin n → Bool, r n x
  have hr_le_M : ∀ x : Fin n → Bool, r n x ≤ M := fun x =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
  have hlc_pt : ∀ x : Fin n → Bool,
      (r n x : ℚ) = ∑ m ∈ Finset.range M, if m + 1 ≤ r n x then (1 : ℚ) else 0 := by
    intro x
    have hcard : ((Finset.range M).filter (fun m => m + 1 ≤ r n x)).card = r n x := by
      have heq : (Finset.range M).filter (fun m => m + 1 ≤ r n x) = Finset.range (r n x) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · intro ⟨_, hle⟩; omega
        · intro hlt; exact ⟨lt_of_lt_of_le hlt (hr_le_M x), by omega⟩
      rw [heq, Finset.card_range]
    calc (r n x : ℚ)
        = (((Finset.range M).filter (fun m => m + 1 ≤ r n x)).card : ℚ) := by
            exact_mod_cast hcard.symm
      _ = ∑ _m ∈ (Finset.range M).filter (fun m => m + 1 ≤ r n x), (1 : ℚ) := by simp
      _ = ∑ m ∈ Finset.range M, if m + 1 ≤ r n x then (1 : ℚ) else 0 := by rw [Finset.sum_filter]
  have hswap :
      ∑ x : Fin n → Bool, μ n x * (r n x : ℚ) =
        ∑ m ∈ Finset.range M, tailProb μ r n (m + 1) := by
    calc ∑ x : Fin n → Bool, μ n x * (r n x : ℚ)
        = ∑ x : Fin n → Bool, ∑ m ∈ Finset.range M, if m + 1 ≤ r n x then μ n x else 0 := by
            apply Finset.sum_congr rfl; intro x _
            rw [hlc_pt x, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro m _; split_ifs <;> ring
      _ = ∑ m ∈ Finset.range M, ∑ x : Fin n → Bool, if m + 1 ≤ r n x then μ n x else 0 :=
            Finset.sum_comm
      _ = ∑ m ∈ Finset.range M, tailProb μ r n (m + 1) := by
            apply Finset.sum_congr rfl; intro m _; simp [tailProb, Finset.sum_filter]
  rw [hswap]
  cases M with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  | succ M' =>
    rw [Finset.sum_range_succ']
    have hfirst : tailProb μ r n (0 + 1) ≤ 1 := tailProb_le_one hnn hsum r n 1
    have hrest :
        ∑ m ∈ Finset.range M', tailProb μ r n (m + 1 + 1) ≤
          (C * n : ℚ) * ∑ m ∈ Finset.range M', (1 : ℚ) / (((m + 1 : ℕ) : ℚ) ^ 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro m _
      have hsub : tailProb μ r n (m + 1 + 1) ≤ tailProb μ T n (((m + 1) ^ 2) ^ k) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          have hlt := (hspec n x).2 (m + 1) hx
          have heq : ((m + 1) ^ 2) ^ k = (m + 1) ^ k' := by rw [← pow_mul]
          rw [heq]; omega
        · intro x _ _; exact hnn n x
      have htb := htail n hn ((m + 1) ^ 2) (Nat.succ_le_succ (Nat.zero_le _))
      calc tailProb μ r n (m + 1 + 1)
          ≤ tailProb μ T n (((m + 1) ^ 2) ^ k) := hsub
        _ ≤ (C * n : ℚ) / (((m + 1) ^ 2 : ℕ) : ℚ) := htb
        _ = (C * n : ℚ) * ((1 : ℚ) / (((m + 1 : ℕ) : ℚ) ^ 2)) := by push_cast; ring
    have hsq := sum_inv_sq_le_two M'
    have hCn_nn : (0 : ℚ) ≤ (C * n : ℚ) := by positivity
    have h1_le_n : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    have hbound1 : (C * n : ℚ) * ∑ m ∈ Finset.range M', (1 : ℚ) / (((m + 1 : ℕ) : ℚ) ^ 2) ≤
        (C * n : ℚ) * 2 := mul_le_mul_of_nonneg_left hsq hCn_nn
    have hrhs : (((2 * C + 1 : ℕ) : ℚ) * (n : ℚ)) = 2 * (C * n : ℚ) + (n : ℚ) := by
      push_cast; ring
    rw [hrhs]
    linarith

/-- **Exact Equivalence** between Levin's `1/k`-th moment formulation and the polynomial tail
formulation of `AvgP` running time (purely in `ℚ`). -/
theorem inAvgPTimeOn_iff_inLevinTailOn {μ : BitDist} (hnn : ∀ n x, 0 ≤ μ n x)
    (hsum : ∀ n, ∑ x : Fin n → Bool, μ n x = 1)
    (T : (n : ℕ) → (Fin n → Bool) → ℕ) :
    InAvgPTimeOn μ T ↔ InLevinTailOn μ T :=
  ⟨inAvgPTimeOn_imp_inLevinTailOn hnn, inLevinTailOn_imp_inAvgPTimeOn hnn hsum⟩

/-- Exact `1 / t` tail corollary of Levin's condition:
`∃ k C ≥ 1, ∀ n ≥ 1, ∀ t ≥ 1, (Pr[T(n, x) ≥ t]) ^ k ≤ (C * n) ^ k / t`. -/
theorem inAvgPTimeOn_pow_tail_bound {μ : BitDist} (hnn : ∀ n x, 0 ≤ μ n x)
    {T : (n : ℕ) → (Fin n → Bool) → ℕ} (h : InAvgPTimeOn μ T) :
    ∃ (k C : ℕ), 0 < k ∧ 0 < C ∧
      ∀ n, 1 ≤ n → ∀ t, 1 ≤ t →
        (tailProb μ T n t) ^ k ≤ ((C * n : ℚ) ^ k) / (t : ℚ) := by
  obtain ⟨k, C, hk, hC, r, hTr, hmean⟩ := h
  refine ⟨k, 2 * C, hk, by omega, ?_⟩
  intro n hn t ht
  obtain ⟨m, hm_le, hm_gt⟩ := exists_floor_root t hk
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have : m = 0 := by omega
    subst this
    rw [zero_add, one_pow] at hm_gt
    omega
  have htp_le : tailProb μ T n t ≤ (C * n : ℚ) / (m : ℚ) :=
    le_trans (tailProb_anti hnn T n hm_le) (markov_bound_moment hnn hk hTr hmean hn hm_pos)
  have htp_le2 : tailProb μ T n t ≤ ((2 * C : ℕ) * n : ℚ) / ((m + 1 : ℕ) : ℚ) := by
    calc tailProb μ T n t
        ≤ (C * n : ℚ) / (m : ℚ) := htp_le
      _ = ((2 * C : ℕ) * n : ℚ) / ((2 * m : ℕ) : ℚ) := by
          have hm_q : (0 : ℚ) < (m : ℚ) := by positivity
          push_cast; field_simp
      _ ≤ ((2 * C : ℕ) * n : ℚ) / ((m + 1 : ℕ) : ℚ) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          exact_mod_cast (show m + 1 ≤ 2 * m by omega)
  calc (tailProb μ T n t) ^ k
      ≤ (((2 * C : ℕ) * n : ℚ) / ((m + 1 : ℕ) : ℚ)) ^ k :=
          pow_le_pow_left₀ (tailProb_nonneg hnn T n t) htp_le2 k
    _ = (((2 * C : ℕ) * n : ℚ) ^ k) / (((m + 1) ^ k : ℕ) : ℚ) := by rw [div_pow, Nat.cast_pow]
    _ ≤ (((2 * C : ℕ) * n : ℚ) ^ k) / (t : ℚ) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact_mod_cast le_of_lt hm_gt

/-- Monotonicity of `InAvgPTimeOn` under pointwise domination. -/
lemma inAvgPTimeOn_mono {μ : BitDist} {T₁ T₂ : (n : ℕ) → (Fin n → Bool) → ℕ}
    (hle : ∀ n x, T₁ n x ≤ T₂ n x) (h : InAvgPTimeOn μ T₂) :
    InAvgPTimeOn μ T₁ := by
  obtain ⟨k, C, hk, hC, r, hTr, hmean⟩ := h
  exact ⟨k, C, hk, hC, r, fun n x => le_trans (hle n x) (hTr n x), hmean⟩

/-- Every worst-case polynomial-time bound belongs to `InAvgPTimeOn μ` for any distribution `μ`. -/
theorem inAvgPTimeOn_of_poly {μ : BitDist} (hsum : ∀ n, ∑ x : Fin n → Bool, μ n x = 1)
    {T : (n : ℕ) → (Fin n → Bool) → ℕ} (p : Polynomial ℕ)
    (hp : ∀ n, 1 ≤ n → ∀ x : Fin n → Bool, T n x ≤ p.eval n) :
    InAvgPTimeOn μ T := by
  obtain ⟨C, k, hC, hk, hbound⟩ := poly_eval_le_pos_mul_pow p
  refine ⟨k, C, hk, hC, fun n x => if n = 0 then T n x else C * n, ?_, ?_⟩
  · intro n x
    by_cases hn : n = 0
    · simp only [if_pos hn]
      exact Nat.le_self_pow (by omega) _
    · simp only [if_neg hn]
      have h1 : 1 ≤ n := by omega
      calc T n x
          ≤ p.eval n := hp n h1 x
        _ ≤ C * n ^ k := hbound n h1
        _ ≤ C ^ k * n ^ k := Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) C)
        _ = (C * n) ^ k := (Nat.mul_pow C n k).symm
  · intro n hn
    have hne : n ≠ 0 := by omega
    simp only [if_neg hne, ← Finset.sum_mul, hsum n, one_mul, Nat.cast_mul]
    exact le_rfl

/-- `InAvgPTimeOn` is closed under pointwise addition. -/
theorem inAvgPTimeOn_add {μ : BitDist} (hsum : ∀ n, ∑ x : Fin n → Bool, μ n x = 1)
    {T₁ T₂ : (n : ℕ) → (Fin n → Bool) → ℕ}
    (h₁ : InAvgPTimeOn μ T₁) (h₂ : InAvgPTimeOn μ T₂) :
    InAvgPTimeOn μ (fun n x => T₁ n x + T₂ n x) := by
  obtain ⟨k₁, C₁, hk₁, hC₁, r₁, hTr₁, hmean₁⟩ := h₁
  obtain ⟨k₂, C₂, hk₂, hC₂, r₂, hTr₂, hmean₂⟩ := h₂
  let k := max k₁ k₂
  have hk : 0 < k := lt_of_lt_of_le hk₁ (le_max_left _ _)
  refine ⟨k, C₁ + C₂ + 2, hk, by omega, fun n x => (r₁ n x + 1) + (r₂ n x + 1), ?_, ?_⟩
  · intro n x
    have h1 : T₁ n x ≤ (r₁ n x + 1) ^ k :=
      le_trans (hTr₁ n x)
        (le_trans (Nat.pow_le_pow_left (Nat.le_succ _) k₁)
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
    have h2 : T₂ n x ≤ (r₂ n x + 1) ^ k :=
      le_trans (hTr₂ n x)
        (le_trans (Nat.pow_le_pow_left (Nat.le_succ _) k₂)
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))
    exact le_trans (Nat.add_le_add h1 h2) (nat_pow_add_pow_le_add_pow _ _ (by omega))
  · intro n hn
    have hsum1 := hmean₁ n hn
    have hsum2 := hmean₂ n hn
    have h1n : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    have heq :
        ∑ x : Fin n → Bool, μ n x * (((r₁ n x + 1) + (r₂ n x + 1) : ℕ) : ℚ) =
          (∑ x : Fin n → Bool, μ n x * (r₁ n x : ℚ)) +
          (∑ x : Fin n → Bool, μ n x * (r₂ n x : ℚ)) + 2 := by
      calc ∑ x : Fin n → Bool, μ n x * (((r₁ n x + 1) + (r₂ n x + 1) : ℕ) : ℚ)
          = ∑ x : Fin n → Bool, (μ n x * (r₁ n x : ℚ) + μ n x * (r₂ n x : ℚ) + 2 * μ n x) := by
              apply Finset.sum_congr rfl; intro x _; push_cast; ring
        _ = (∑ x : Fin n → Bool, μ n x * (r₁ n x : ℚ)) +
            (∑ x : Fin n → Bool, μ n x * (r₂ n x : ℚ)) +
            2 * (∑ x : Fin n → Bool, μ n x) := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = (∑ x : Fin n → Bool, μ n x * (r₁ n x : ℚ)) +
            (∑ x : Fin n → Bool, μ n x * (r₂ n x : ℚ)) + 2 := by
              rw [hsum n]; ring
    rw [heq]
    push_cast
    nlinarith

/-- **Polynomial Overhead Closure of Levin's `AvgP`** (machine-model independence):
If `T` is polynomial-on-average with respect to `μ` and `T'(n, x) ≤ p(T(n, x) + n)` for some
polynomial `p : Polynomial ℕ`, then `T'` is also polynomial-on-average with respect to `μ`. -/
theorem avgP_closed_under_poly_overhead {μ : BitDist}
    (hsum : ∀ n, ∑ x : Fin n → Bool, μ n x = 1)
    {T T' : (n : ℕ) → (Fin n → Bool) → ℕ}
    (hT : InAvgPTimeOn μ T) (p : Polynomial ℕ)
    (hle : ∀ n, 1 ≤ n → ∀ x : Fin n → Bool, T' n x ≤ p.eval (T n x + n)) :
    InAvgPTimeOn μ T' := by
  obtain ⟨k, C, hk, hC, r, hTr, hmean⟩ := hT
  obtain ⟨B, a, hB, ha, hpb⟩ := poly_eval_le_shift_pow p
  let k' := k * a
  have hk' : 0 < k' := Nat.mul_pos hk ha
  let r' : (n : ℕ) → (Fin n → Bool) → ℕ := fun n x =>
    if n = 0 then T' n x else B * (r n x + n + 1)
  refine ⟨k', B * (C + 2), hk', Nat.mul_pos hB (by omega), r', ?_, ?_⟩
  · intro n x
    by_cases hn : n = 0
    · simp only [r', if_pos hn]
      exact Nat.le_self_pow (by omega) _
    · simp only [r', if_neg hn]
      have h1 : 1 ≤ n := by omega
      have hsum_pow : T n x + n + 1 ≤ (r n x + n + 1) ^ k := by
        calc T n x + n + 1
            ≤ r n x ^ k + n ^ k + 1 ^ k := by
                have hnk : n ≤ n ^ k := Nat.le_self_pow (by omega) n
                have h1k : 1 = 1 ^ k := (one_pow k).symm
                have hTx := hTr n x
                omega
          _ ≤ (r n x + n + 1) ^ k := nat_pow_add_three_le _ _ _ (by omega)
      calc T' n x
          ≤ p.eval (T n x + n) := hle n h1 x
        _ ≤ B * (T n x + n + 1) ^ a := hpb (T n x + n)
        _ ≤ B * ((r n x + n + 1) ^ k) ^ a := Nat.mul_le_mul_left B (Nat.pow_le_pow_left hsum_pow a)
        _ = B * (r n x + n + 1) ^ k' := by rw [← pow_mul]
        _ ≤ B ^ k' * (r n x + n + 1) ^ k' :=
            Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) B)
        _ = (B * (r n x + n + 1)) ^ k' := (Nat.mul_pow _ _ _).symm
  · intro n hn
    have hne : n ≠ 0 := by omega
    have h1n : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    have heq :
        ∑ x : Fin n → Bool, μ n x * (r' n x : ℚ) =
          (B : ℚ) * ((∑ x : Fin n → Bool, μ n x * (r n x : ℚ)) + (n : ℚ) + 1) := by
      simp only [r', if_neg hne]
      calc ∑ x : Fin n → Bool, μ n x * ((B * (r n x + n + 1) : ℕ) : ℚ)
          = (B : ℚ) * ∑ x : Fin n → Bool,
              (μ n x * (r n x : ℚ) + μ n x * ((n : ℚ) + 1)) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; push_cast; ring
        _ = (B : ℚ) * ((∑ x : Fin n → Bool, μ n x * (r n x : ℚ)) +
              (∑ x : Fin n → Bool, μ n x) * ((n : ℚ) + 1)) := by
              simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
        _ = (B : ℚ) * ((∑ x : Fin n → Bool, μ n x * (r n x : ℚ)) + (n : ℚ) + 1) := by
              rw [hsum n]; ring
    rw [heq]
    have hm := hmean n hn
    have hBnn : (0 : ℚ) ≤ (B : ℚ) := by positivity
    push_cast
    nlinarith

/-- Explicit power corollary of `avgP_closed_under_poly_overhead`:
`T'(n, x) ≤ (T(n, x) + n) ^ a + b` preserves `InAvgPTimeOn`. -/
theorem avgP_closed_under_pow_overhead {μ : BitDist}
    (hsum : ∀ n, ∑ x : Fin n → Bool, μ n x = 1)
    {T T' : (n : ℕ) → (Fin n → Bool) → ℕ}
    (hT : InAvgPTimeOn μ T) (a b : ℕ)
    (hle : ∀ n, 1 ≤ n → ∀ x : Fin n → Bool, T' n x ≤ (T n x + n) ^ a + b) :
    InAvgPTimeOn μ T' :=
  avgP_closed_under_poly_overhead hsum hT (Polynomial.X ^ a + Polynomial.C b) (by
    intro n hn x
    simpa [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      using hle n hn x)

/-- Pullback of a runtime function along a bitstring map `f : List Bool → List Bool`. -/
def pullbackTime (f : List Bool → List Bool) (T : (m : ℕ) → (Fin m → Bool) → ℕ) :
    (n : ℕ) → (Fin n → Bool) → ℕ :=
  fun _ x => evalAtList T (f (List.ofFn x))

/-- **Levin Domination Pullback Theorem**:
If `f : List Bool → List Bool` has polynomial output length bound `q` and satisfies Levin
domination `∑_{f x = y} μ₁ n x ≤ p(n) * μ₂ |y| y`, then pulling back any `InAvgPTimeOn μ₂ T₂`
along `f` yields an `InAvgPTimeOn μ₁` runtime (via iterated discrete Cauchy–Schwarz in `ℚ`). -/
theorem inAvgPTimeOn_of_levin_dom {μ₁ μ₂ : BitDist}
    (hnn₁ : ∀ n x, 0 ≤ μ₁ n x) (hsum₁ : ∀ n, ∑ x : Fin n → Bool, μ₁ n x = 1)
    (hnn₂ : ∀ n x, 0 ≤ μ₂ n x) (hsum₂ : ∀ n, ∑ x : Fin n → Bool, μ₂ n x = 1)
    {f : List Bool → List Bool} {p q : Polynomial ℕ}
    (hlen : ∀ x : List Bool, (f x).length ≤ q.eval x.length)
    (hdom : ∀ (n m : ℕ) (y : Fin m → Bool),
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => f (List.ofFn x) = List.ofFn y),
        μ₁ n x ≤ ((p.eval n : ℕ) : ℚ) * μ₂ m y)
    {T₂ : (m : ℕ) → (Fin m → Bool) → ℕ} (hT₂ : InAvgPTimeOn μ₂ T₂) :
    InAvgPTimeOn μ₁ (pullbackTime f T₂) := by
  obtain ⟨k, C, hk, hC, r₂, hTr₂, hmean₂⟩ := hT₂
  obtain ⟨P, d, hP, hd, hPbound⟩ := poly_eval_le_pos_mul_pow p
  obtain ⟨Q, e, hQ, he, hQbound⟩ := poly_eval_le_pos_mul_pow q
  let c₀ : ℕ := r₂ 0 Fin.elim0
  let s : ℕ := d + 2 * e
  let powS : ℕ := 2 ^ s
  have hs_le_powS : s ≤ powS := nat_le_two_pow s
  have hpowS_pos : 0 < powS := by positivity
  let B : ℕ := P * (c₀ + C * (Q + 1) ^ 2 + 1)
  have hB_pos : 0 < B := Nat.mul_pos hP (by omega)
  let r₁ : (n : ℕ) → (Fin n → Bool) → ℕ := fun n x =>
    Classical.choose (exists_floor_root (pullbackTime f r₂ n x) hpowS_pos) + 1
  have hroot_spec : ∀ n x,
      (r₁ n x - 1) ^ powS ≤ pullbackTime f r₂ n x ∧
      pullbackTime f r₂ n x < r₁ n x ^ powS := fun n x => by
    have hs := Classical.choose_spec (exists_floor_root (pullbackTime f r₂ n x) hpowS_pos)
    exact ⟨by simpa [r₁] using hs.1, by simpa [r₁] using hs.2⟩
  refine ⟨k * powS, B + 1, Nat.mul_pos hk hpowS_pos, by omega, r₁, ?_, ?_⟩
  · intro n x
    have h1 : pullbackTime f T₂ n x ≤ (pullbackTime f r₂ n x) ^ k := hTr₂ _ _
    have h2 : pullbackTime f r₂ n x ≤ r₁ n x ^ powS := le_of_lt (hroot_spec n x).2
    calc pullbackTime f T₂ n x
        ≤ (pullbackTime f r₂ n x) ^ k := h1
      _ ≤ (r₁ n x ^ powS) ^ k := Nat.pow_le_pow_left h2 k
      _ = r₁ n x ^ (k * powS) := by rw [← pow_mul, mul_comm]
  · intro n hn
    have hpart : ∀ x : Fin n → Bool, (f (List.ofFn x)).length ∈ Finset.range (q.eval n + 1) := by
      intro x; rw [Finset.mem_range]
      have := hlen (List.ofFn x); simp only [List.length_ofFn] at this; omega
    have hlen_sum :
        ∑ x : Fin n → Bool, μ₁ n x * (pullbackTime f r₂ n x : ℚ) =
          ∑ m ∈ Finset.range (q.eval n + 1),
            ∑ y : Fin m → Bool,
              (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool =>
                f (List.ofFn x) = List.ofFn y), μ₁ n x) * (r₂ m y : ℚ) := by
      calc ∑ x : Fin n → Bool, μ₁ n x * (pullbackTime f r₂ n x : ℚ)
          = ∑ m ∈ Finset.range (q.eval n + 1),
              ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool =>
                (f (List.ofFn x)).length = m), μ₁ n x * (pullbackTime f r₂ n x : ℚ) := by
              rw [← Finset.sum_fiberwise_of_maps_to (fun x _ => hpart x)]
        _ = ∑ m ∈ Finset.range (q.eval n + 1),
              ∑ y : Fin m → Bool,
                ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool =>
                  f (List.ofFn x) = List.ofFn y), μ₁ n x * (r₂ m y : ℚ) := by
              apply Finset.sum_congr rfl; intro m _
              rw [← Finset.sum_fiberwise_of_maps_to
                (s := Finset.univ.filter (fun x : Fin n → Bool => (f (List.ofFn x)).length = m))
                (t := Finset.univ)
                (g := fun x : Fin n → Bool => fun i : Fin m => (f (List.ofFn x)).getD i.val false)
                (fun _ _ => Finset.mem_univ _)]
              apply Finset.sum_congr rfl; intro y _
              have hset :
                  (Finset.univ.filter (fun x : Fin n → Bool =>
                    (f (List.ofFn x)).length = m)).filter
                    (fun x : Fin n → Bool =>
                      (fun i : Fin m => (f (List.ofFn x)).getD i.val false) = y) =
                  Finset.univ.filter (fun x : Fin n → Bool => f (List.ofFn x) = List.ofFn y) := by
                ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · intro ⟨hlenx, heqy⟩
                  apply List.ext_getElem
                  · simp [hlenx]
                  · intro i hi1 hi2
                    have := congrFun heqy ⟨i, by omega⟩
                    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1] using this
                · intro hfx
                  refine ⟨by rw [hfx, List.length_ofFn], ?_⟩
                  funext i; simp [hfx]
              rw [hset]
              apply Finset.sum_congr rfl; intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
              exact congrArg (fun k : ℕ => μ₁ n x * (k : ℚ)) (evalAtList_congr r₂ hx)
        _ = ∑ m ∈ Finset.range (q.eval n + 1),
              ∑ y : Fin m → Bool,
                (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool =>
                  f (List.ofFn x) = List.ofFn y), μ₁ n x) * (r₂ m y : ℚ) := by
              apply Finset.sum_congr rfl; intro m _
              apply Finset.sum_congr rfl; intro y _
              rw [Finset.sum_mul]
    have hdom_sum :
        ∑ x : Fin n → Bool, μ₁ n x * (pullbackTime f r₂ n x : ℚ) ≤
          ((p.eval n : ℕ) : ℚ) * ((c₀ : ℚ) + (C : ℚ) * ((q.eval n + 1 : ℕ) : ℚ) ^ 2) := by
      rw [hlen_sum]
      calc ∑ m ∈ Finset.range (q.eval n + 1),
            ∑ y : Fin m → Bool,
              (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool =>
                f (List.ofFn x) = List.ofFn y), μ₁ n x) * (r₂ m y : ℚ)
          ≤ ∑ m ∈ Finset.range (q.eval n + 1),
              ((p.eval n : ℕ) : ℚ) * (∑ y : Fin m → Bool, μ₂ m y * (r₂ m y : ℚ)) := by
              apply Finset.sum_le_sum; intro m _
              rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro y _
              calc (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool =>
                      f (List.ofFn x) = List.ofFn y), μ₁ n x) * (r₂ m y : ℚ)
                  ≤ (((p.eval n : ℕ) : ℚ) * μ₂ m y) * (r₂ m y : ℚ) :=
                      mul_le_mul_of_nonneg_right (hdom n m y) (Nat.cast_nonneg _)
                _ = ((p.eval n : ℕ) : ℚ) * (μ₂ m y * (r₂ m y : ℚ)) := by ring
        _ = ((p.eval n : ℕ) : ℚ) *
              ∑ m ∈ Finset.range (q.eval n + 1), ∑ y : Fin m → Bool, μ₂ m y * (r₂ m y : ℚ) := by
              rw [← Finset.mul_sum]
        _ ≤ ((p.eval n : ℕ) : ℚ) * ((c₀ : ℚ) + (C : ℚ) * ((q.eval n + 1 : ℕ) : ℚ) ^ 2) := by
              apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
              rw [Finset.sum_range_succ']
              have hm0 : ∑ y : Fin 0 → Bool, μ₂ 0 y * (r₂ 0 y : ℚ) ≤ (c₀ : ℚ) := by
                have huniq : ∀ y : Fin 0 → Bool, y = Fin.elim0 := fun _ => Subsingleton.elim _ _
                have heq0 : ∑ y : Fin 0 → Bool, μ₂ 0 y * (r₂ 0 y : ℚ) =
                    μ₂ 0 Fin.elim0 * (c₀ : ℚ) := by
                  rw [Finset.sum_eq_single Fin.elim0]
                  · intro y _ hy; exact absurd (huniq y) hy
                  · intro h; exact absurd (Finset.mem_univ _) h
                have hle1 : μ₂ 0 Fin.elim0 ≤ 1 := by
                  calc μ₂ 0 Fin.elim0
                      ≤ ∑ y : Fin 0 → Bool, μ₂ 0 y :=
                          Finset.single_le_sum (fun y _ => hnn₂ 0 y) (Finset.mem_univ _)
                    _ = 1 := hsum₂ 0
                rw [heq0]
                exact mul_le_of_le_one_left (Nat.cast_nonneg _) hle1
              have hrest :
                  ∑ m ∈ Finset.range (q.eval n),
                    ∑ y : Fin (m + 1) → Bool, μ₂ (m + 1) y * (r₂ (m + 1) y : ℚ) ≤
                    (C : ℚ) * ((q.eval n + 1 : ℕ) : ℚ) ^ 2 := by
                calc ∑ m ∈ Finset.range (q.eval n),
                      ∑ y : Fin (m + 1) → Bool, μ₂ (m + 1) y * (r₂ (m + 1) y : ℚ)
                    ≤ ∑ m ∈ Finset.range (q.eval n), (C * (m + 1) : ℚ) := by
                        apply Finset.sum_le_sum; intro m _
                        exact_mod_cast hmean₂ (m + 1) (Nat.succ_pos m)
                  _ ≤ ∑ _m ∈ Finset.range (q.eval n), ((C : ℚ) * ((q.eval n + 1 : ℕ) : ℚ)) := by
                        apply Finset.sum_le_sum; intro m hm
                        rw [Finset.mem_range] at hm
                        have hle : ((m : ℚ) + 1) ≤ ((q.eval n + 1 : ℕ) : ℚ) := by
                          exact_mod_cast (show m + 1 ≤ q.eval n + 1 by omega)
                        exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
                  _ = ((q.eval n : ℕ) : ℚ) * ((C : ℚ) * ((q.eval n + 1 : ℕ) : ℚ)) := by
                        simp [Finset.sum_const, nsmul_eq_mul]
                  _ ≤ (C : ℚ) * ((q.eval n + 1 : ℕ) : ℚ) ^ 2 := by
                        have hle : ((q.eval n : ℕ) : ℚ) ≤ ((q.eval n + 1 : ℕ) : ℚ) := by
                          exact_mod_cast Nat.le_succ _
                        have hprod : ((q.eval n : ℕ) : ℚ) * ((q.eval n + 1 : ℕ) : ℚ) ≤
                            ((q.eval n + 1 : ℕ) : ℚ) ^ 2 := by
                          rw [sq]
                          exact mul_le_mul_of_nonneg_right hle (by positivity)
                        calc ((q.eval n : ℕ) : ℚ) * ((C : ℚ) * ((q.eval n + 1 : ℕ) : ℚ))
                            = (C : ℚ) * (((q.eval n : ℕ) : ℚ) * ((q.eval n + 1 : ℕ) : ℚ)) := by ring
                          _ ≤ (C : ℚ) * ((q.eval n + 1 : ℕ) : ℚ) ^ 2 :=
                              mul_le_mul_of_nonneg_left hprod (by positivity)
              linarith
    have hpoly_nat : p.eval n * (c₀ + C * (q.eval n + 1) ^ 2) ≤ (B * n) ^ powS := by
      have hp_le := hPbound n hn
      have hq_le := hQbound n hn
      have hq1 : q.eval n + 1 ≤ (Q + 1) * n ^ e := by
        have : 1 ≤ n ^ e := Nat.one_le_pow e n hn
        nlinarith
      have hq2 : (q.eval n + 1) ^ 2 ≤ (Q + 1) ^ 2 * n ^ (2 * e) := by
        calc (q.eval n + 1) ^ 2
            ≤ ((Q + 1) * n ^ e) ^ 2 := Nat.pow_le_pow_left hq1 2
          _ = (Q + 1) ^ 2 * n ^ (2 * e) := by rw [Nat.mul_pow, ← pow_mul, mul_comm e 2]
      have hinner : c₀ + C * (q.eval n + 1) ^ 2 ≤ (c₀ + C * (Q + 1) ^ 2 + 1) * n ^ (2 * e) := by
        have : 1 ≤ n ^ (2 * e) := Nat.one_le_pow (2 * e) n hn
        nlinarith
      have hprod : p.eval n * (c₀ + C * (q.eval n + 1) ^ 2) ≤ B * n ^ s := by
        calc p.eval n * (c₀ + C * (q.eval n + 1) ^ 2)
            ≤ (P * n ^ d) * ((c₀ + C * (Q + 1) ^ 2 + 1) * n ^ (2 * e)) :=
                Nat.mul_le_mul hp_le hinner
          _ = B * n ^ s := by dsimp [B, s]; rw [pow_add]; ring
      calc p.eval n * (c₀ + C * (q.eval n + 1) ^ 2)
          ≤ B * n ^ s := hprod
        _ ≤ B ^ powS * n ^ powS :=
            Nat.mul_le_mul (Nat.le_self_pow (by omega) B) (Nat.pow_le_pow_right hn hs_le_powS)
        _ = (B * n) ^ powS := (Nat.mul_pow B n powS).symm
    have hpow_mean :
        ∑ x : Fin n → Bool, μ₁ n x * ((r₁ n x - 1 : ℕ) : ℚ) ^ powS ≤ ((B * n : ℕ) : ℚ) ^ powS := by
      calc ∑ x : Fin n → Bool, μ₁ n x * ((r₁ n x - 1 : ℕ) : ℚ) ^ powS
          ≤ ∑ x : Fin n → Bool, μ₁ n x * (pullbackTime f r₂ n x : ℚ) := by
              apply Finset.sum_le_sum; intro x _
              exact mul_le_mul_of_nonneg_left (by exact_mod_cast (hroot_spec n x).1) (hnn₁ n x)
        _ ≤ ((p.eval n : ℕ) : ℚ) * ((c₀ : ℚ) + (C : ℚ) * ((q.eval n + 1 : ℕ) : ℚ) ^ 2) := hdom_sum
        _ ≤ ((B * n : ℕ) : ℚ) ^ powS := by exact_mod_cast hpoly_nat
    have hmean_sub :
        ∑ x : Fin n → Bool, μ₁ n x * ((r₁ n x - 1 : ℕ) : ℚ) ≤ (B * n : ℚ) := by
      have := weighted_pow_two_mean_le (μ₁ n) (hnn₁ n) (hsum₁ n)
        (fun x => ((r₁ n x - 1 : ℕ) : ℚ)) (fun _ => Nat.cast_nonneg _)
        ((B * n : ℕ) : ℚ) (Nat.cast_nonneg _) s hpow_mean
      simpa [Nat.cast_mul] using this
    have hadd1 :
        ∑ x : Fin n → Bool, μ₁ n x * (r₁ n x : ℚ) =
          (∑ x : Fin n → Bool, μ₁ n x * ((r₁ n x - 1 : ℕ) : ℚ)) + 1 := by
      calc ∑ x : Fin n → Bool, μ₁ n x * (r₁ n x : ℚ)
          = ∑ x : Fin n → Bool, (μ₁ n x * ((r₁ n x - 1 : ℕ) : ℚ) + μ₁ n x) := by
              apply Finset.sum_congr rfl; intro x _
              have hcast : (r₁ n x : ℚ) = ((r₁ n x - 1 : ℕ) : ℚ) + 1 := by
                exact_mod_cast (Nat.sub_add_cancel (Nat.succ_pos _)).symm
              rw [hcast]; ring
        _ = (∑ x : Fin n → Bool, μ₁ n x * ((r₁ n x - 1 : ℕ) : ℚ)) + ∑ x : Fin n → Bool, μ₁ n x :=
              Finset.sum_add_distrib
        _ = (∑ x : Fin n → Bool, μ₁ n x * ((r₁ n x - 1 : ℕ) : ℚ)) + 1 := by rw [hsum₁ n]
    rw [hadd1]
    have h1n : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    push_cast
    nlinarith

/-- Classic Levin example: a runtime with an exponential worst-case spike `2 ^ n` on the single
string `0 ^ n` and linear time `n` everywhere else IS polynomial-on-average under `uniformDist`. -/
theorem avgPTime_rare_exp_on_uniform :
    InAvgPTimeOn uniformDist
      (fun n x => if (∀ i : Fin n, x i = false) then 2 ^ n else n) := by
  let T : (n : ℕ) → (Fin n → Bool) → ℕ :=
    fun n x => if (∀ i : Fin n, x i = false) then 2 ^ n else n
  refine ⟨1, 2, by omega, by omega, T, fun n x => by simp [T], ?_⟩
  intro n hn
  let z : Fin n → Bool := fun _ => false
  have hterm : ∀ x : Fin n → Bool,
      uniformDist n x * (T n x : ℚ) =
        (if x = z then (1 : ℚ) else 0) +
        (if x = z then (0 : ℚ) else uniformDist n x * (n : ℚ)) := by
    intro x
    by_cases hx : x = z
    · subst hx
      simp only [T, z, implies_true, ↓reduceIte, uniformDist, add_zero]
      have hpos : (2 : ℚ) ^ n ≠ 0 := by positivity
      push_cast; field_simp
    · have hnot : ¬ ∀ i : Fin n, x i = false := fun h => hx (funext h)
      simp only [T, hx, hnot, ↓reduceIte, zero_add]
  calc ∑ x : Fin n → Bool, uniformDist n x * (T n x : ℚ)
      = (∑ x : Fin n → Bool, if x = z then (1 : ℚ) else 0) +
        (∑ x : Fin n → Bool, if x = z then (0 : ℚ) else uniformDist n x * (n : ℚ)) := by
          simp_rw [hterm, Finset.sum_add_distrib]
    _ ≤ 1 + ∑ x : Fin n → Bool, uniformDist n x * (n : ℚ) := by
          apply add_le_add (by simp)
          apply Finset.sum_le_sum; intro x _
          split_ifs
          · exact mul_nonneg (uniformDist_nonneg n x) (Nat.cast_nonneg _)
          · exact le_rfl
    _ = 1 + (n : ℚ) := by rw [← Finset.sum_mul, uniformDist_sum_one n, one_mul]
    _ ≤ (2 * n : ℚ) := by
          have : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
          linarith

/-- Positive sanity check: `T(n, x) = n ^ 3 + 7` is in `InAvgPTimeOn uniformDist`. -/
theorem avgPTime_poly_on_uniform :
    InAvgPTimeOn uniformDist (fun n _ => n ^ 3 + 7) :=
  inAvgPTimeOn_of_poly uniformDist_sum_one (Polynomial.X ^ 3 + Polynomial.C 7) (by
    intro n _ _; simp)

/-- Negative separation witness: always-exponential runtime `T(n, x) = 2 ^ n` is NOT in
`InAvgPTimeOn uniformDist`. -/
theorem not_avgPTime_always_exp_on_uniform :
    ¬ InAvgPTimeOn uniformDist (fun n _ => 2 ^ n) := by
  intro ⟨k, C, hk, hC, r, hTr, hmean⟩
  obtain ⟨n, hn, hlt⟩ := exists_pow_two_gt_mul_pow (2 * C) k
  let m : ℕ := 2 * C * n
  have hm_pos : 1 ≤ m := Nat.mul_pos (Nat.mul_pos (by omega) hC) hn
  have hmk_le : m ^ k ≤ 2 ^ n := le_of_lt hlt
  have htail_one : tailProb uniformDist (fun n _ => 2 ^ n) n (m ^ k) = 1 := by
    unfold tailProb
    have : (Finset.univ.filter fun _ : Fin n → Bool => m ^ k ≤ 2 ^ n) = Finset.univ := by
      ext x; simp [hmk_le]
    rw [this, uniformDist_sum_one n]
  have hmarkov := markov_bound_moment uniformDist_nonneg hk hTr hmean hn hm_pos
  rw [htail_one] at hmarkov
  have hCn_pos : (0 : ℚ) < (C * n : ℚ) := by positivity
  have hhalf : (C * n : ℚ) / (m : ℚ) = 1 / 2 := by
    dsimp [m]; push_cast; field_simp
  rw [hhalf] at hmarkov
  norm_num at hmarkov

/-- **Polynomially Computable Distributions (`IsPolyComputableDist`)**:
Every probability mass `μ n x` is an exact rational whose reduced denominator is bounded by
`2 ^ p.eval n` for a fixed polynomial `p : Polynomial ℕ`. This covers both `uniformDist`
(`den = 2 ^ n`) and Levin's universal bounded-halting distribution `bhDist`, and guarantees that
every positive mass satisfies `μ n x ≥ 2 ^ (-p.eval n)`.
*Model fidelity note:* full Turing-machine `P-comp` (Levin 1986; Arora–Barak Def. 18.2)
additionally requires the exact cumulative distribution `cdf μ n x` to be computed by a `FinTM2`
in polynomial time. -/
def IsPolyComputableDist (μ : BitDist) : Prop :=
  ∃ p : Polynomial ℕ, ∀ n x, (μ n x).den ≤ 2 ^ p.eval n

/-- The uniform distribution satisfies `IsPolyComputableDist` (with `p = X`). -/
theorem uniformDist_isPolyComputable : IsPolyComputableDist uniformDist := by
  refine ⟨Polynomial.X, fun n _ => ?_⟩
  refine rat_den_le_of_eq_div (by simp only [Polynomial.eval_X]; positivity) (k := 1) ?_
  simp [uniformDist]

/-- Every positive probability mass in an `IsPolyComputableDist` is at least `2 ^ (-p(n))`. -/
lemma isPolyComputable_pos_lower_bound {μ : BitDist} {p : Polynomial ℕ}
    (hp : ∀ n x, (μ n x).den ≤ 2 ^ p.eval n)
    {n : ℕ} {x : Fin n → Bool} (hpos : 0 < μ n x) :
    1 / (2 ^ p.eval n : ℚ) ≤ μ n x := by
  have hnum_ge : (1 : ℚ) ≤ ((μ n x).num : ℚ) := by exact_mod_cast Rat.num_pos.mpr hpos
  have hden_pos : (0 : ℚ) < ((μ n x).den : ℚ) := by exact_mod_cast (μ n x).pos
  have hden_le : ((μ n x).den : ℚ) ≤ (2 ^ p.eval n : ℚ) := by exact_mod_cast hp n x
  calc 1 / (2 ^ p.eval n : ℚ)
      ≤ 1 / ((μ n x).den : ℚ) := one_div_le_one_div_of_le hden_pos hden_le
    _ ≤ ((μ n x).num : ℚ) / ((μ n x).den : ℚ) :=
        div_le_div_of_nonneg_right hnum_ge (le_of_lt hden_pos)
    _ = μ n x := Rat.num_div_den (μ n x)

/-- Levin's distributional NP class `DistNP = { (L, μ) | L ∈ NP ∧ IsPolyComputableDist μ }`. -/
def InDistNP (D : DistProblem) : Prop :=
  D.lang ∈ NP ∧ IsPolyComputableDist D.dist

/-- A deterministic decision algorithm with an explicit per-input runtime and a uniform clocked
execution interface whose polynomial-clock truncations and poly-time compositions lie in
`ComplexityTheory.P`.
*Model fidelity:* this abstracts a clocked deterministic `FinTM2` without formalizing a step-counted
`FinTM2` clock wrapper library. -/
structure TimedAlg where
  decide : DecisionProblem
  time : (n : ℕ) → (Fin n → Bool) → ℕ
  eval : List Bool → ℕ → Option Bool
  eval_eq_some : ∀ (x : List Bool) (t : ℕ), evalAtList time x ≤ t → eval x t = some (decide x)
  eval_eq_none : ∀ (x : List Bool) (t : ℕ), t < evalAtList time x → eval x t = none
  trunc_in_P : ∀ (q : Polynomial ℕ),
    (fun x : List Bool => (eval x (q.eval x.length)).getD false) ∈ P
  comp_trunc_in_P : ∀ (f : List Bool → List Bool), IsPolyTime f → ∀ (q : Polynomial ℕ),
    (fun x : List Bool => (eval (f x) (q.eval x.length)).getD false) ∈ P

/-- Bridge from worst-case polynomial-time `P` to `TimedAlg`. -/
def TimedAlg.ofPolyTime {L : DecisionProblem} (hL : L ∈ P) : TimedAlg where
  decide := L
  time := fun _ _ => 0
  eval := fun x _ => some (L x)
  eval_eq_some := fun _ _ _ => rfl
  eval_eq_none := fun _ _ ht => absurd ht (Nat.not_lt_zero _)
  trunc_in_P := fun _ => hL
  comp_trunc_in_P := fun _ hf _ => isPolyTime_comp hf hL

/-- If a `TimedAlg` runs in worst-case polynomial time, its decided language lies in `P`. -/
theorem TimedAlg.toPolyTime (A : TimedAlg) (p : Polynomial ℕ)
    (hp : ∀ n x, A.time n x ≤ p.eval n) :
    A.decide ∈ P := by
  have htrunc := A.trunc_in_P p
  have heq : (fun x : List Bool => (A.eval x (p.eval x.length)).getD false) = A.decide := by
    funext x
    rw [A.eval_eq_some x (p.eval x.length) (hp x.length (fun i => x.get i))]
    rfl
  rwa [heq] at htrunc

/-- Compose a `TimedAlg` with a polynomial-time preprocessing reduction `f`. -/
def TimedAlg.compPoly (A : TimedAlg) (f : List Bool → List Bool) (hf : IsPolyTime f) :
    TimedAlg where
  decide := A.decide ∘ f
  time := pullbackTime f A.time
  eval := fun x t => A.eval (f x) t
  eval_eq_some := fun x t ht => by
    apply A.eval_eq_some (f x) t
    have hEq : evalAtList (pullbackTime f A.time) x = evalAtList A.time (f x) := by
      unfold evalAtList pullbackTime
      have hofFn : List.ofFn (fun i : Fin x.length => x.get i) = x := by
        exact List.ofFn_get x
      rw [hofFn]; rfl
    rwa [← hEq]
  eval_eq_none := fun x t ht => by
    apply A.eval_eq_none (f x) t
    have hEq : evalAtList (pullbackTime f A.time) x = evalAtList A.time (f x) := by
      unfold evalAtList pullbackTime
      have hofFn : List.ofFn (fun i : Fin x.length => x.get i) = x := by
        exact List.ofFn_get x
      rw [hofFn]; rfl
    rwa [← hEq]
  trunc_in_P := fun q => A.comp_trunc_in_P f hf q
  comp_trunc_in_P := fun g hg q => A.comp_trunc_in_P (f ∘ g) (isPolyTime_comp hg hf) q

/-- **Levin's Average-Case Polynomial Time (`AvgP`)**. -/
def InAvgP (D : DistProblem) : Prop :=
  ∃ A : TimedAlg, A.decide = D.lang ∧ InAvgPTimeOn D.dist A.time

/-- **Heuristic Polynomial Time (`HeurP`, scheme formulation)**:
For every polynomial `q : Polynomial ℕ`, there is a worst-case polynomial-time algorithm `A ∈ P`
(which may depend on `q`) erring on at most `1 / q(n)` probability mass under `D.dist n`
(for all `n ≥ 1` with `q(n) ≥ 1`). -/
def InHeurP (D : DistProblem) : Prop :=
  ∀ q : Polynomial ℕ, ∃ A : DecisionProblem, A ∈ P ∧
    ∀ n, 1 ≤ n → 1 ≤ q.eval n → errProb D.dist A D.lang n ≤ 1 / ((q.eval n : ℕ) : ℚ)

/-- **Distributional Reduction (`DistReduces`, Levin 1986)**:
`D₁ ≤_p D₂` iff there exist a poly-time map `f : List Bool → List Bool` preserving language
membership and a polynomial `p : Polynomial ℕ` witnessing **Levin domination** on every fiber. -/
def DistReduces (D₁ D₂ : DistProblem) : Prop :=
  ∃ (f : List Bool → List Bool) (p : Polynomial ℕ),
    IsPolyTime f ∧
    (∀ x : List Bool, D₁.lang x = D₂.lang (f x)) ∧
    (∀ (n m : ℕ) (y : Fin m → Bool),
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => f (List.ofFn x) = List.ofFn y),
        D₁.dist n x ≤ ((p.eval n : ℕ) : ℚ) * D₂.dist m y)

/-- Worst-case `P` is contained in `AvgP` for every distribution. -/
theorem avgP_of_worstCaseP (D : DistProblem) (hP : D.lang ∈ P) : InAvgP D :=
  ⟨TimedAlg.ofPolyTime hP, rfl,
    inAvgPTimeOn_of_poly D.dist_sum_one 0 (fun _ _ _ => Nat.zero_le _)⟩

/-- **`AvgP ⊆ HeurP`** via exact Markov truncation at clock `t(n) = (C * n * (q(n) + 1)) ^ k`. -/
theorem inAvgP_implies_inHeurP (D : DistProblem) (h : InAvgP D) : InHeurP D := by
  obtain ⟨A, hdec, k, C, hk, hC, r, hTr, hmean⟩ := h
  intro q
  let tPoly : Polynomial ℕ := (Polynomial.C C * Polynomial.X * (q + 1)) ^ k
  let Lq : DecisionProblem := fun x => (A.eval x (tPoly.eval x.length)).getD false
  refine ⟨Lq, A.trunc_in_P tPoly, ?_⟩
  intro n hn hq1
  let m : ℕ := C * n * (q.eval n + 1)
  have hm_pos : 1 ≤ m := Nat.mul_pos (Nat.mul_pos hC hn) (Nat.succ_pos _)
  have ht_eq : tPoly.eval n = m ^ k := by
    simp [tPoly, m]
  have hsub : errProb D.dist Lq D.lang n ≤ tailProb D.dist A.time n (m ^ k) := by
    apply errProb_le_tailProb D.dist_nonneg
    intro x hx
    by_contra hlt
    push Not at hlt
    have hle : evalAtList A.time (List.ofFn x) ≤ tPoly.eval (List.ofFn x).length := by
      rw [evalAtList_ofFn, List.length_ofFn, ht_eq]; omega
    have hLq : Lq (List.ofFn x) = D.lang (List.ofFn x) := by
      change (A.eval (List.ofFn x) (tPoly.eval (List.ofFn x).length)).getD false = _
      rw [A.eval_eq_some _ _ hle, Option.getD_some, hdec]
    exact hx hLq
  have hmarkov := markov_bound_moment D.dist_nonneg hk hTr hmean hn hm_pos
  have hCn_pos : (0 : ℚ) < (C * n : ℚ) := by positivity
  have hq_pos : (0 : ℚ) < ((q.eval n : ℕ) : ℚ) := by exact_mod_cast hq1
  have hbound : (C * n : ℚ) / (m : ℚ) ≤ 1 / ((q.eval n : ℕ) : ℚ) := by
    have heq : (C * n : ℚ) / (m : ℚ) = 1 / ((q.eval n + 1 : ℕ) : ℚ) := by
      dsimp [m]; push_cast; field_simp
    rw [heq]
    exact one_div_le_one_div_of_le hq_pos (by exact_mod_cast Nat.le_succ _)
  exact le_trans hsub (le_trans hmarkov hbound)

/-- Reflexivity of `DistReduces`. -/
theorem distReduces_refl (D : DistProblem) : DistReduces D D := by
  refine ⟨id, 1, isPolyTime_id, fun _ => rfl, ?_⟩
  intro n m y
  simp only [id, Polynomial.eval_one, Nat.cast_one, one_mul]
  by_cases hnm : n = m
  · subst hnm
    have hset : (Finset.univ.filter fun x : Fin n → Bool => List.ofFn x = List.ofFn y) = {y} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact List.ofFn_injective.eq_iff
    rw [hset, Finset.sum_singleton]
  · have hset : (Finset.univ.filter fun x : Fin n → Bool => List.ofFn x = List.ofFn y) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      intro heq
      have := congrArg List.length heq
      simp only [List.length_ofFn] at this
      exact hnm this
    rw [hset, Finset.sum_empty]
    exact D.dist_nonneg m y

/-- Transitivity of `DistReduces` (full variable-length polynomial-stretch reductions). -/
theorem distReduces_trans {D₁ D₂ D₃ : DistProblem}
    (h12 : DistReduces D₁ D₂) (h23 : DistReduces D₂ D₃) :
    DistReduces D₁ D₃ := by
  obtain ⟨f, p, hf, hlang12, hdom12⟩ := h12
  obtain ⟨g, q, hg, hlang23, hdom23⟩ := h23
  obtain ⟨lenF, hlenF⟩ := isPolyTime_fun_len_poly_bound hf
  let bound : Polynomial ℕ := (lenF + 1) * p * q.comp lenF
  refine ⟨g ∘ f, bound, isPolyTime_comp hf hg, fun x => by simp [hlang12, hlang23], ?_⟩
  intro n k z
  have hpart : ∀ x : Fin n → Bool, (f (List.ofFn x)).length ∈ Finset.range (lenF.eval n + 1) := by
    intro x; rw [Finset.mem_range]
    have := hlenF (List.ofFn x); simp only [List.length_ofFn] at this; omega
  have hsplit :
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => g (f (List.ofFn x)) = List.ofFn z),
        D₁.dist n x =
      ∑ m ∈ Finset.range (lenF.eval n + 1),
        ∑ y ∈ Finset.univ.filter (fun y : Fin m → Bool => g (List.ofFn y) = List.ofFn z),
          ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => f (List.ofFn x) = List.ofFn y),
            D₁.dist n x := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun x _ => hpart x)]
    apply Finset.sum_congr rfl; intro m _
    let S := (Finset.univ.filter (fun x : Fin n → Bool => g (f (List.ofFn x)) = List.ofFn z)).filter
      (fun x : Fin n → Bool => (f (List.ofFn x)).length = m)
    let key : (Fin n → Bool) → (Fin m → Bool) :=
      fun x i => (f (List.ofFn x)).getD i.val false
    have hfib := Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.univ) (g := key)
      (f := D₁.dist n) (fun _ _ => Finset.mem_univ _)
    rw [← hfib]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun y : Fin m → Bool => g (List.ofFn y) = List.ofFn z)]
    have hvan :
        ∑ y ∈ Finset.univ.filter (fun y : Fin m → Bool => ¬ g (List.ofFn y) = List.ofFn z),
          ∑ x ∈ S.filter (fun x => key x = y), D₁.dist n x = 0 := by
      apply Finset.sum_eq_zero; intro y hy
      have hne : g (List.ofFn y) ≠ List.ofFn z := (Finset.mem_filter.mp hy).2
      have hempty : S.filter (fun x => key x = y) = ∅ := by
        ext x; simp only [Finset.mem_filter, S, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro ⟨⟨hgfx, hlenx⟩, hkey⟩
        have hfy : f (List.ofFn x) = List.ofFn y := by
          apply List.ext_getElem
          · simp [hlenx]
          · intro i hi1 hi2
            have := congrFun hkey ⟨i, by omega⟩
            simpa [key, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1] using this
        exact hne (by rwa [← hfy])
      simp [hempty]
    rw [hvan, add_zero]
    apply Finset.sum_congr rfl; intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    congr 1; ext x; simp only [Finset.mem_filter, S, Finset.mem_univ, true_and]
    constructor
    · intro hfx
      exact ⟨⟨by rwa [hfx], by rw [hfx, List.length_ofFn]⟩, funext fun i => by simp [key, hfx]⟩
    · intro h
      have hlenx : (f (List.ofFn x)).length = m := h.1.2
      have hkey : key x = y := h.2
      apply List.ext_getElem
      · simp [hlenx]
      · intro i hi1 hi2
        have := congrFun hkey ⟨i, by omega⟩
        simpa [key, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1] using this
  change ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => g (f (List.ofFn x)) = List.ofFn z),
    D₁.dist n x ≤ _
  rw [hsplit]
  calc ∑ m ∈ Finset.range (lenF.eval n + 1),
        ∑ y ∈ Finset.univ.filter (fun y : Fin m → Bool => g (List.ofFn y) = List.ofFn z),
          ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => f (List.ofFn x) = List.ofFn y),
            D₁.dist n x
      ≤ ∑ m ∈ Finset.range (lenF.eval n + 1),
          ((p.eval n : ℕ) : ℚ) * (((q.eval m : ℕ) : ℚ) * D₃.dist k z) := by
          apply Finset.sum_le_sum; intro m _
          calc ∑ y ∈ Finset.univ.filter (fun y : Fin m → Bool => g (List.ofFn y) = List.ofFn z),
                ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => f (List.ofFn x) = List.ofFn y),
                  D₁.dist n x
              ≤ ∑ y ∈ Finset.univ.filter (fun y : Fin m → Bool => g (List.ofFn y) = List.ofFn z),
                  ((p.eval n : ℕ) : ℚ) * D₂.dist m y :=
                  Finset.sum_le_sum fun y _ => hdom12 n m y
            _ = ((p.eval n : ℕ) : ℚ) *
                  ∑ y ∈ Finset.univ.filter (fun y : Fin m → Bool => g (List.ofFn y) = List.ofFn z),
                    D₂.dist m y := by rw [← Finset.mul_sum]
            _ ≤ ((p.eval n : ℕ) : ℚ) * (((q.eval m : ℕ) : ℚ) * D₃.dist k z) :=
                  mul_le_mul_of_nonneg_left (hdom23 m k z) (Nat.cast_nonneg _)
    _ ≤ ∑ _m ∈ Finset.range (lenF.eval n + 1),
          ((p.eval n : ℕ) : ℚ) * (((q.eval (lenF.eval n) : ℕ) : ℚ) * D₃.dist k z) := by
          apply Finset.sum_le_sum; intro m hm
          rw [Finset.mem_range] at hm
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          apply mul_le_mul_of_nonneg_right _ (D₃.dist_nonneg k z)
          exact_mod_cast poly_eval_le_of_le q (by omega)
    _ = ((bound.eval n : ℕ) : ℚ) * D₃.dist k z := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, bound,
            Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_comp]
          push_cast; ring

/-- **`AvgP` is closed downward under distributional reductions (`DistReduces`).** -/
theorem avgP_closed_under_distReduces {D₁ D₂ : DistProblem}
    (hred : DistReduces D₁ D₂) (havg : InAvgP D₂) : InAvgP D₁ := by
  obtain ⟨f, p, hf, hlang, hdom⟩ := hred
  obtain ⟨A₂, hdec₂, htime₂⟩ := havg
  obtain ⟨lenF, hlenF⟩ := isPolyTime_fun_len_poly_bound hf
  refine ⟨A₂.compPoly f hf, ?_, ?_⟩
  · funext x
    change A₂.decide (f x) = D₁.lang x
    rw [hdec₂, hlang]
  · exact inAvgPTimeOn_of_levin_dom D₁.dist_nonneg D₁.dist_sum_one
      D₂.dist_nonneg D₂.dist_sum_one (p := p) (q := lenF) hlenF hdom htime₂

end DistributionalComplexity

/-! ## Section 2 — Levin (1986) Bounded Halting is `DistNP`-Complete (Relative to `UnivClockModel` + `PolyPrefixCode` & `IsPolyComputableDist`) (`[PROVED]`) -/

section LevinCompleteness

/-- A Bounded Halting instance `(m, x, t)` consisting of a machine description `m`, an input
bitstring `x`, and a unary step budget `t`. -/
structure BHInstance where
  machine : List Bool
  input : List Bool
  time : ℕ
  deriving DecidableEq

/-- Self-delimiting unary-clock bitstring encoding of a `BHInstance`. -/
def encodeBH (inst : BHInstance) : List Bool :=
  delimit inst.machine ++ delimit inst.input ++ List.replicate inst.time true

lemma encodeBH_length (inst : BHInstance) :
    (encodeBH inst).length = 2 * inst.machine.length + 2 * inst.input.length + inst.time + 2 := by
  simp only [encodeBH, List.length_append, List.length_replicate, BitstringEncoding.length_delimit]
  omega

/-- Exact inverse parser for `encodeBH`. -/
def decodeBH (l : List Bool) : Option BHInstance :=
  match undelimit l with
  | none => none
  | some (m, rest1) =>
    match undelimit rest1 with
    | none => none
    | some (x, rest2) =>
      if rest2.all (· = true) then some ⟨m, x, rest2.length⟩ else none

lemma undelimit_eq_delimit_append : ∀ (a b c : List Bool),
    undelimit a = some (b, c) → a = delimit b ++ c
  | [], _, _, h => by simp [undelimit] at h
  | false :: rest, b, c, h => by
    simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  | [true], _, _, h => by simp [undelimit] at h
  | true :: bit :: rest, b, c, h => by
    simp only [undelimit] at h
    cases hrest : undelimit rest with
    | none => simp [hrest] at h
    | some p =>
      rcases p with ⟨b', c'⟩
      simp only [hrest] at h
      rcases h with ⟨rfl, rfl⟩
      simp [delimit, undelimit_eq_delimit_append rest b' c' hrest]

lemma encodeBH_of_decodeBH {l : List Bool} {inst : BHInstance} (h : decodeBH l = some inst) :
    l = encodeBH inst := by
  unfold decodeBH at h
  cases hu1 : undelimit l with
  | none => simp [hu1] at h
  | some p1 =>
    rcases p1 with ⟨m, r1⟩; simp only [hu1] at h
    cases hu2 : undelimit r1 with
    | none => simp [hu2] at h
    | some p2 =>
      rcases p2 with ⟨x, r2⟩; simp only [hu2] at h
      split_ifs at h with hall
      · cases h
        have hr2 : r2 = List.replicate r2.length true := by
          rw [List.all_eq_true] at hall
          apply List.ext_getElem
          · simp
          · intro j hj1 _; simpa using hall r2[j] (List.getElem_mem hj1)
        dsimp only [encodeBH]
        rw [undelimit_eq_delimit_append l m r1 hu1,
            undelimit_eq_delimit_append r1 x r2 hu2,
            ← hr2, List.append_assoc]

@[simp]
lemma decodeBH_encodeBH (inst : BHInstance) : decodeBH (encodeBH inst) = some inst := by
  unfold decodeBH encodeBH
  rw [List.append_assoc, undelimit_delimit]
  dsimp only
  rw [undelimit_delimit]
  have hall : ((List.replicate inst.time true).all (fun x => decide (x = true))) = true := by
    rw [List.all_eq_true]
    intro b hb
    simp only [List.mem_replicate] at hb
    simp [hb.2]
  simp only [hall, ↓reduceIte, List.length_replicate]

/-- `encodeBH` is injective. -/
theorem encodeBH_injective : Function.Injective encodeBH := fun a b h => by
  have := congrArg decodeBH h
  simpa using this

/-- Levin's telescoping step-budget weight `1 / ((t + 1) * (t + 2))`. -/
def timeWeight (t : ℕ) : ℚ := 1 / (((t + 1 : ℕ) * (t + 2 : ℕ)) : ℚ)

lemma timeWeight_pos (t : ℕ) : 0 < timeWeight t := by
  unfold timeWeight; positivity

lemma sum_timeWeight_range (T : ℕ) :
    ∑ t ∈ Finset.range T, timeWeight t = 1 - 1 / ((T + 1 : ℕ) : ℚ) :=
  sum_telescoping_inv_mul T

lemma sum_timeWeight_le_one (T : ℕ) :
    ∑ t ∈ Finset.range T, timeWeight t ≤ 1 := by
  rw [sum_timeWeight_range]
  have : (0 : ℚ) ≤ 1 / ((T + 1 : ℕ) : ℚ) := by positivity
  linarith

/-- Levin's universal weight assigned to a `BHInstance`:
`w(m, x, t) = timeWeight |m| * 2 ^ (-|m|) * timeWeight |x| * 2 ^ (-|x|) * timeWeight t`.
For each length `l`, `∑_{x ∈ {0,1}^l} 2 ^ (-l) = 1`, and `∑_l timeWeight l ≤ 1`, matching
Shannon's optimal code-length domination `2 ^ (-|x|)` up to a polynomial factor in `|x|`. -/
def levinInstWeight (inst : BHInstance) : ℚ :=
  (timeWeight inst.machine.length * (1 / (2 ^ inst.machine.length : ℚ))) *
  (timeWeight inst.input.length * (1 / (2 ^ inst.input.length : ℚ))) *
  timeWeight inst.time

lemma levinInstWeight_pos (inst : BHInstance) : 0 < levinInstWeight inst := by
  unfold levinInstWeight
  exact mul_pos
    (mul_pos (mul_pos (timeWeight_pos _) (by positivity))
      (mul_pos (timeWeight_pos _) (by positivity)))
    (timeWeight_pos _)

/-- For any finite length `n`, the sum of `levinInstWeight` over all valid encodings
`true :: encodeBH inst` of length `n` is at most `1`. -/
lemma sum_levinInstWeight_slice_le_one (n : ℕ) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool =>
      (List.ofFn y).head? = some true ∧ (decodeBH (List.ofFn y).tail).isSome),
      (match decodeBH (List.ofFn y).tail with
      | some inst => levinInstWeight inst
      | none => (0 : ℚ)) ≤ 1 := by
  let S := Finset.univ.filter (fun y : Fin n → Bool =>
    (List.ofFn y).head? = some true ∧ (decodeBH (List.ofFn y).tail).isSome)
  let box : Finset BHInstance :=
    (Finset.range n).biUnion fun ml =>
      (Finset.range n).biUnion fun xl =>
        (Finset.range n).biUnion fun t =>
          Finset.univ.image fun p : (Fin ml → Bool) × (Fin xl → Bool) =>
            BHInstance.mk (List.ofFn p.1) (List.ofFn p.2) t
  let g : (Fin n → Bool) → BHInstance := fun y =>
    (decodeBH (List.ofFn y).tail).getD ⟨[], [], 0⟩
  have hmaps : ∀ y ∈ S, g y ∈ box := by
    intro y hy
    have hsome := (Finset.mem_filter.mp hy).2.2
    cases hd : decodeBH (List.ofFn y).tail with
    | none => simp [hd] at hsome
    | some inst =>
      have hlen : (List.ofFn y).tail.length = n - 1 := by simp [List.length_tail]
      have helen := encodeBH_length inst
      rw [← encodeBH_of_decodeBH hd, hlen] at helen
      simp only [g, hd, Option.getD_some, box, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨inst.machine.length, by omega, inst.input.length, by omega, inst.time, by omega,
        ⟨fun i => inst.machine.get i, fun i => inst.input.get i⟩, ?_⟩
      cases inst; simp
  have hgj : Set.InjOn g S := by
    intro y₁ hy₁ y₂ hy₂ hEq
    have h1 := (Finset.mem_filter.mp hy₁).2
    have h2 := (Finset.mem_filter.mp hy₂).2
    cases hd1 : decodeBH (List.ofFn y₁).tail with
    | none => simp [hd1] at h1
    | some i1 =>
      cases hd2 : decodeBH (List.ofFn y₂).tail with
      | none => simp [hd2] at h2
      | some i2 =>
        simp only [g, hd1, hd2, Option.getD_some] at hEq
        subst hEq
        have htail : (List.ofFn y₁).tail = (List.ofFn y₂).tail := by
          rw [encodeBH_of_decodeBH hd1, encodeBH_of_decodeBH hd2]
        apply List.ofFn_injective
        cases hl1 : List.ofFn y₁ with
        | nil => simp [hl1] at h1
        | cons b1 t1 =>
          cases hl2 : List.ofFn y₂ with
          | nil => simp [hl2] at h2
          | cons b2 t2 =>
            simp only [hl1, List.head?_cons, Option.some.injEq] at h1
            simp only [hl2, List.head?_cons, Option.some.injEq] at h2
            rw [hl1, hl2] at htail
            simp only [List.tail_cons] at htail
            rw [h1.1, h2.1, htail]
  have hsum_le_box :
      ∑ y ∈ S, (match decodeBH (List.ofFn y).tail with | some inst => levinInstWeight inst | none => 0) ≤
        ∑ inst ∈ box, levinInstWeight inst := by
    calc ∑ y ∈ S, (match decodeBH (List.ofFn y).tail with | some inst => levinInstWeight inst | none => 0)
        = ∑ y ∈ S, levinInstWeight (g y) := by
            apply Finset.sum_congr rfl; intro y hy
            have hs := (Finset.mem_filter.mp hy).2.2
            cases hd : decodeBH (List.ofFn y).tail with
            | none => simp [hd] at hs
            | some inst => simp [g, hd]
      _ = ∑ inst ∈ S.image g, levinInstWeight inst :=
            (Finset.sum_image (fun y₁ hy₁ y₂ hy₂ h => hgj hy₁ hy₂ h)).symm
      _ ≤ ∑ inst ∈ box, levinInstWeight inst := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro inst hinst
              obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hinst
              exact hmaps y hy
            · intro inst _ _; exact le_of_lt (levinInstWeight_pos inst)
  have hbox_le_one : ∑ inst ∈ box, levinInstWeight inst ≤ 1 := by
    have hnn : ∀ i : BHInstance, 0 ≤ levinInstWeight i := fun i => le_of_lt (levinInstWeight_pos i)
    calc ∑ inst ∈ box, levinInstWeight inst
        ≤ ∑ ml ∈ Finset.range n, ∑ xl ∈ Finset.range n, ∑ t ∈ Finset.range n,
            ∑ p : (Fin ml → Bool) × (Fin xl → Bool),
              levinInstWeight ⟨List.ofFn p.1, List.ofFn p.2, t⟩ := by
            dsimp [box]
            refine le_trans (sum_biUnion_le_of_nonneg _ _ _ hnn) ?_
            apply Finset.sum_le_sum; intro ml _
            refine le_trans (sum_biUnion_le_of_nonneg _ _ _ hnn) ?_
            apply Finset.sum_le_sum; intro xl _
            refine le_trans (sum_biUnion_le_of_nonneg _ _ _ hnn) ?_
            apply Finset.sum_le_sum; intro t _
            exact Finset.sum_image_le_of_nonneg (fun _ _ => hnn _)
      _ = (∑ ml ∈ Finset.range n, timeWeight ml) *
          (∑ xl ∈ Finset.range n, timeWeight xl) *
          (∑ t ∈ Finset.range n, timeWeight t) := by
            have hinner : ∀ ml xl t : ℕ,
                ∑ p : (Fin ml → Bool) × (Fin xl → Bool),
                  levinInstWeight ⟨List.ofFn p.1, List.ofFn p.2, t⟩ =
                timeWeight ml * timeWeight xl * timeWeight t := by
              intro ml xl t
              simp only [levinInstWeight, List.length_ofFn, Finset.sum_const, Finset.card_univ,
                Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
                nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
              have h1 : (2 : ℚ) ^ ml ≠ 0 := by positivity
              have h2 : (2 : ℚ) ^ xl ≠ 0 := by positivity
              field_simp
            simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul]
            congr 1
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro ml _
            rw [Finset.mul_sum]
      _ ≤ 1 * 1 * 1 := by
            have ht := sum_timeWeight_le_one n
            have htn : 0 ≤ ∑ t ∈ Finset.range n, timeWeight t :=
              Finset.sum_nonneg fun t _ => le_of_lt (timeWeight_pos t)
            nlinarith
      _ = 1 := by norm_num
  exact le_trans hsum_le_box hbox_le_one

/-- Unnormalized Levin weight on raw bitstrings (nonzero only on `true :: encodeBH inst`). -/
def bhRawWeight : List Bool → ℚ
  | true :: rest =>
    match decodeBH rest with
    | some inst => levinInstWeight inst
    | none => 0
  | _ => 0

lemma bhRawWeight_nonneg (l : List Bool) : 0 ≤ bhRawWeight l := by
  cases l with
  | nil => exact le_rfl
  | cons b rest =>
    cases b with
    | false => exact le_rfl
    | true =>
      change 0 ≤ (match decodeBH rest with | some inst => levinInstWeight inst | none => 0)
      cases decodeBH rest with
      | none => exact le_rfl
      | some inst => exact le_of_lt (levinInstWeight_pos inst)

/-- Exact normalized Levin universal distribution on `{0, 1}^n` for Bounded Halting. -/
def bhDist : BitDist := fun n y =>
  if y = fun _ => false then
    1 - ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => z ≠ fun _ => false),
      bhRawWeight (List.ofFn z)
  else
    bhRawWeight (List.ofFn y)

lemma bhDist_valid_eq (inst : BHInstance) :
    let s := true :: encodeBH inst
    bhDist s.length (fun i => s.get i) = levinInstWeight inst := by
  intro s
  have hne : (fun i : Fin s.length => s.get i) ≠ fun _ => false := by
    intro h
    have := congrFun h ⟨0, by simp [s]⟩
    simp [s] at this
  have hofFn : List.ofFn (fun i : Fin s.length => s.get i) = s := List.ofFn_get s
  simp only [bhDist, if_neg hne, hofFn, s, bhRawWeight, decodeBH_encodeBH]

lemma bhDist_nonneg (n : ℕ) (y : Fin n → Bool) : 0 ≤ bhDist n y := by
  unfold bhDist
  split_ifs with hy
  · have hsum_le :
        ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => z ≠ fun _ => false),
          bhRawWeight (List.ofFn z) ≤ 1 := by
      let S := Finset.univ.filter (fun z : Fin n → Bool =>
        (List.ofFn z).head? = some true ∧ (decodeBH (List.ofFn z).tail).isSome)
      have h1 : ∀ z : Fin n → Bool, bhRawWeight (List.ofFn z) =
          if (List.ofFn z).head? = some true ∧ (decodeBH (List.ofFn z).tail).isSome then
            (match decodeBH (List.ofFn z).tail with | some inst => levinInstWeight inst | none => 0)
          else 0 := by
        intro z
        cases hl : List.ofFn z with
        | nil => simp [bhRawWeight]
        | cons b rest =>
          cases b with
          | false => simp [bhRawWeight]
          | true =>
            cases hd : decodeBH rest with
            | none => simp [bhRawWeight, hd]
            | some inst => simp [bhRawWeight, hd]
      have heq :
          ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => z ≠ fun _ => false),
            bhRawWeight (List.ofFn z) =
          ∑ z ∈ S, (match decodeBH (List.ofFn z).tail with
            | some inst => levinInstWeight inst
            | none => 0) := by
        calc ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => z ≠ fun _ => false),
              bhRawWeight (List.ofFn z)
            = ∑ z : Fin n → Bool, bhRawWeight (List.ofFn z) := by
                apply Finset.sum_subset (Finset.filter_subset _ _)
                intro z _ hz
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hz
                subst hz
                cases hl : List.ofFn (fun _ : Fin n => false) with
                | nil => rfl
                | cons b rest =>
                  have hpos : 0 < n := by
                    have := congrArg List.length hl; simp at this; omega
                  have hb : b = false := by
                    have h0 : (List.ofFn (fun _ : Fin n => false))[0]? = some false := by
                      simp [hpos]
                    rw [hl] at h0; simpa using h0
                  simp [bhRawWeight, hb]
          _ = ∑ z ∈ S, (match decodeBH (List.ofFn z).tail with
                | some inst => levinInstWeight inst
                | none => 0) := by
                simp_rw [h1, ← Finset.sum_filter]; rfl
      rw [heq]
      exact sum_levinInstWeight_slice_le_one n
    linarith
  · exact bhRawWeight_nonneg _

lemma bhDist_sum_one (n : ℕ) : ∑ y : Fin n → Bool, bhDist n y = 1 := by
  let z0 : Fin n → Bool := fun _ => false
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Fin n → Bool => y = z0)]
  have h1 : ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => y = z0), bhDist n y =
      1 - ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => z ≠ z0),
        bhRawWeight (List.ofFn z) := by
    have : Finset.univ.filter (fun y : Fin n → Bool => y = z0) = {z0} := by ext y; simp
    rw [this, Finset.sum_singleton]; simp [bhDist, z0]
  have h2 : ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => ¬ y = z0), bhDist n y =
      ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => z ≠ z0),
        bhRawWeight (List.ofFn z) := by
    apply Finset.sum_congr rfl; intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    simp [bhDist, z0, hy]
  rw [h1, h2]; ring

/-- `bhDist` satisfies `IsPolyComputableDist` (denominator bounded by `2 ^ (6n^2 + 14n + 6)`). -/
theorem bhDist_isPolyComputable : IsPolyComputableDist bhDist := by
  let D : ℕ → ℕ := fun n => 2 ^ (2 * n) * (n + 1).factorial ^ 6
  have hD_pos : ∀ n, 0 < D n := fun n => by positivity
  have hD_div_raw : ∀ n (z : Fin n → Bool),
      ∃ k : ℕ, bhRawWeight (List.ofFn z) = (k : ℚ) / (D n : ℚ) := by
    intro n z
    cases hl : List.ofFn z with
    | nil => exact ⟨0, by simp [bhRawWeight]⟩
    | cons b rest =>
      cases b with
      | false => exact ⟨0, by simp [bhRawWeight]⟩
      | true =>
        cases hd : decodeBH rest with
        | none => exact ⟨0, by simp [bhRawWeight, hd]⟩
        | some inst =>
          have hlen : rest.length = n - 1 := by
            have := congrArg List.length hl
            simp only [List.length_ofFn, List.length_cons] at this; omega
          have helen := encodeBH_length inst
          rw [← encodeBH_of_decodeBH hd, hlen] at helen
          obtain ⟨qm1, hqm1⟩ := Nat.dvd_factorial (Nat.succ_pos inst.machine.length)
            (show inst.machine.length + 1 ≤ n + 1 by omega)
          obtain ⟨qm2, hqm2⟩ := Nat.dvd_factorial (Nat.succ_pos (inst.machine.length + 1))
            (show inst.machine.length + 2 ≤ n + 1 by omega)
          obtain ⟨qx1, hqx1⟩ := Nat.dvd_factorial (Nat.succ_pos inst.input.length)
            (show inst.input.length + 1 ≤ n + 1 by omega)
          obtain ⟨qx2, hqx2⟩ := Nat.dvd_factorial (Nat.succ_pos (inst.input.length + 1))
            (show inst.input.length + 2 ≤ n + 1 by omega)
          obtain ⟨qt1, hqt1⟩ := Nat.dvd_factorial (Nat.succ_pos inst.time)
            (show inst.time + 1 ≤ n + 1 by omega)
          obtain ⟨qt2, hqt2⟩ := Nat.dvd_factorial (Nat.succ_pos (inst.time + 1))
            (show inst.time + 2 ≤ n + 1 by omega)
          let rem := 2 * n - (inst.machine.length + inst.input.length)
          refine ⟨2 ^ rem * (qm1 * qm2 * qx1 * qx2 * qt1 * qt2), ?_⟩
          simp only [bhRawWeight, hd, levinInstWeight, timeWeight]
          have hpos_of_fac : ∀ {a q : ℕ}, (n + 1).factorial = a * q → (0 : ℚ) < (q : ℚ) := by
            intro a q hq
            exact_mod_cast (show 0 < q by
              by_contra h
              simp [show q = 0 by omega] at hq
              exact absurd hq (Nat.factorial_ne_zero _))
          have hqm1_p := hpos_of_fac hqm1
          have hqm2_p := hpos_of_fac hqm2
          have hqx1_p := hpos_of_fac hqx1
          have hqx2_p := hpos_of_fac hqx2
          have hqt1_p := hpos_of_fac hqt1
          have hqt2_p := hpos_of_fac hqt2
          have hD_eq : D n =
              (2 ^ rem * 2 ^ inst.machine.length * 2 ^ inst.input.length) *
              (((inst.machine.length + 1) * qm1) * ((inst.machine.length + 2) * qm2) *
               ((inst.input.length + 1) * qx1) * ((inst.input.length + 2) * qx2) *
               ((inst.time + 1) * qt1) * ((inst.time + 2) * qt2)) := by
            have hpa : 2 ^ rem * 2 ^ inst.machine.length * 2 ^ inst.input.length = 2 ^ (2 * n) := by
              rw [← pow_add, ← pow_add]; congr 1; omega
            rw [hpa, ← hqm1, ← hqm2, ← hqx1, ← hqx2, ← hqt1, ← hqt2]
            dsimp [D]; ring
          rw [hD_eq]; push_cast; field_simp
  have hfac_le : ∀ m : ℕ, m.factorial ≤ 2 ^ (m * m) := fun m =>
    le_trans (Nat.factorial_le_pow m) (by simpa [← pow_mul] using Nat.pow_le_pow_left (nat_le_two_pow m) m)
  let p : Polynomial ℕ := Polynomial.C 6 * Polynomial.X ^ 2 + Polynomial.C 14 * Polynomial.X + Polynomial.C 6
  refine ⟨p, fun n y => ?_⟩
  have hD_le : D n ≤ 2 ^ p.eval n := by
    calc D n
        = 2 ^ (2 * n) * ((n + 1).factorial) ^ 6 := rfl
      _ ≤ 2 ^ (2 * n) * (2 ^ ((n + 1) * (n + 1))) ^ 6 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hfac_le (n + 1)) 6)
      _ = 2 ^ (2 * n + 6 * ((n + 1) * (n + 1))) := by
          rw [← pow_mul, ← pow_add]; ring_nf
      _ = 2 ^ p.eval n := by
          congr 1; simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_C, Polynomial.eval_X]; ring
  unfold bhDist
  split_ifs with hy
  · let S := Finset.univ.filter (fun z : Fin n → Bool => z ≠ fun _ => false)
    choose fk hfk using hD_div_raw n
    have hsum_eq : ∑ z ∈ S, bhRawWeight (List.ofFn z) = ((∑ z ∈ S, fk z : ℕ) : ℚ) / (D n : ℚ) := by
      calc ∑ z ∈ S, bhRawWeight (List.ofFn z)
          = ∑ z ∈ S, (fk z : ℚ) * (D n : ℚ)⁻¹ :=
              Finset.sum_congr rfl fun z _ => by rw [hfk z, div_eq_mul_inv]
        _ = (∑ z ∈ S, (fk z : ℚ)) * (D n : ℚ)⁻¹ := by rw [← Finset.sum_mul]
        _ = ((∑ z ∈ S, fk z : ℕ) : ℚ) / (D n : ℚ) := by
              rw [div_eq_mul_inv]; push_cast; rfl
    let K : ℕ := ∑ z ∈ S, fk z
    have hsum_K : ∑ z ∈ S, bhRawWeight (List.ofFn z) = (K : ℚ) / (D n : ℚ) := hsum_eq
    have heq : 1 - ∑ z ∈ S, bhRawWeight (List.ofFn z) =
        (((D n : ℤ) - (K : ℤ) : ℤ) : ℚ) / (D n : ℚ) := by
      rw [hsum_K]
      have : (0 : ℚ) < (D n : ℚ) := by exact_mod_cast hD_pos n
      push_cast; field_simp
    exact le_trans (rat_den_le_of_eq_div (hD_pos n) (k := (D n : ℤ) - (K : ℤ)) heq) hD_le
  · obtain ⟨k, hk⟩ := hD_div_raw n y
    exact le_trans (rat_den_le_of_eq_div (hD_pos n) (k := (k : ℤ)) (by simpa using hk)) hD_le

/-- Shannon code length `ℓ(x) = Nat.log 2 ⌊1 / μ x⌋₊ + 1`. -/
def shannonLen {α : Type*} (μ : α → ℚ) (x : α) : ℕ :=
  Nat.log 2 (Nat.floor (1 / μ x)) + 1

/-- **Shannon / Levin Prefix-Coding Domination (`shannon_coding_domination`)**:
For any positive sub-distribution `μ : α → ℚ` on a finite domain (`∀ x, 0 < μ x`, `∑ μ x ≤ 1`),
`shannonLen μ` satisfies both Kraft's inequality `∑ 2 ^ (-ℓ x) ≤ 1` and factor-of-2 domination
`∀ x, μ x ≤ 2 * 2 ^ (-ℓ x)`. -/
theorem shannon_coding_domination {α : Type*} [Fintype α]
    (μ : α → ℚ) (hpos : ∀ x, 0 < μ x) (hsum : ∑ x : α, μ x ≤ 1) :
    (∑ x : α, (1 : ℚ) / (2 ^ shannonLen μ x : ℚ) ≤ 1) ∧
    (∀ x : α, μ x ≤ 2 * ((1 : ℚ) / (2 ^ shannonLen μ x : ℚ))) := by
  have hle1 : ∀ x : α, μ x ≤ 1 := fun x =>
    le_trans (Finset.single_le_sum (fun y _ => le_of_lt (hpos y)) (Finset.mem_univ x)) hsum
  have hlower : ∀ x : α, (1 : ℚ) / (2 ^ shannonLen μ x : ℚ) ≤ μ x := by
    intro x
    have hinv_lt : 1 / μ x < (2 ^ shannonLen μ x : ℚ) :=
      lt_of_lt_of_le (Nat.lt_floor_add_one _)
        (by exact_mod_cast Nat.lt_pow_succ_log_self (by omega : 1 < 2) (Nat.floor (1 / μ x)))
    have hx_pos := hpos x
    have hp_pos : (0 : ℚ) < (2 ^ shannonLen μ x : ℚ) := by positivity
    rw [div_le_iff₀ hp_pos]
    rw [div_lt_iff₀ hx_pos] at hinv_lt
    linarith
  refine ⟨le_trans (Finset.sum_le_sum fun x _ => hlower x) hsum, ?_⟩
  intro x
  have hinv_ge : (1 : ℚ) ≤ 1 / μ x := (one_le_div (hpos x)).mpr (hle1 x)
  have hfl_pos : Nat.floor (1 / μ x) ≠ 0 := by
    have : 1 ≤ Nat.floor (1 / μ x) := Nat.le_floor (by simpa using hinv_ge)
    omega
  have hpow_le_inv : (2 ^ Nat.log 2 (Nat.floor (1 / μ x)) : ℚ) ≤ 1 / μ x :=
    le_trans (by exact_mod_cast Nat.pow_log_le_self 2 hfl_pos) (Nat.floor_le (by linarith))
  have hx_pos := hpos x
  have h2_eq : (2 ^ shannonLen μ x : ℚ) = 2 * (2 ^ Nat.log 2 (Nat.floor (1 / μ x)) : ℚ) := by
    simp [shannonLen, pow_succ, mul_comm]
  rw [h2_eq]
  rw [le_div_iff₀ hx_pos] at hpow_le_inv
  field_simp
  linarith

/-- Explicit universal clocked nondeterministic verifier interface for Bounded Halting (`BH`). -/
structure UnivClockModel where
  accepts : BHInstance → Bool
  bhLang : DecisionProblem
  bhLang_valid : ∀ inst : BHInstance, bhLang (true :: encodeBH inst) = accepts inst
  bhLang_in_NP : bhLang ∈ NP

/-- The canonical Bounded Halting distributional problem induced by a `UnivClockModel`. -/
def UnivClockModel.bhDistProblem (U : UnivClockModel) : DistProblem where
  lang := U.bhLang
  dist := bhDist
  dist_nonneg := bhDist_nonneg
  dist_sum_one := bhDist_sum_one

/-- Bounded Halting belongs to `DistNP` unconditionally for any `UnivClockModel`. -/
theorem UnivClockModel.bh_in_distNP (U : UnivClockModel) : InDistNP U.bhDistProblem :=
  ⟨U.bhLang_in_NP, bhDist_isPolyComputable⟩

/-- Poly-time injective prefix-code representation of `D` for a universal clocked model `U`. -/
structure PolyPrefixCode (U : UnivClockModel) (D : DistProblem) where
  code : List Bool → List Bool
  code_poly : IsPolyTime code
  code_inj : Function.Injective code
  machine : List Bool
  tPoly : Polynomial ℕ
  simulates : ∀ x : List Bool, D.lang x = U.accepts ⟨machine, code x, tPoly.eval x.length⟩
  domPoly : Polynomial ℕ
  code_dom : ∀ (n : ℕ) (x : Fin n → Bool),
    D.dist n x ≤ ((domPoly.eval n : ℕ) : ℚ) * (1 / (2 ^ (code (List.ofFn x)).length : ℚ))
  encode_poly : IsPolyTime (fun x : List Bool =>
    true :: encodeBH ⟨machine, code x, tPoly.eval x.length⟩)

/-- **Levin's (1986) Completeness Theorem (`levin_distNP_complete`)**:
Every distributional problem `D` admitting a `PolyPrefixCode` representation for `U` reduces in
polynomial time with Levin domination (`DistReduces`) to Bounded Halting `U.bhDistProblem`. -/
theorem levin_distNP_complete (U : UnivClockModel) (D : DistProblem)
    (hrep : PolyPrefixCode U D) :
    DistReduces D U.bhDistProblem := by
  let f : List Bool → List Bool := fun x =>
    true :: encodeBH ⟨hrep.machine, hrep.code x, hrep.tPoly.eval x.length⟩
  obtain ⟨lenCode, hlenCode⟩ := isPolyTime_fun_len_poly_bound hrep.code_poly
  let p : Polynomial ℕ :=
    hrep.domPoly *
      Polynomial.C ((hrep.machine.length + 1) * (hrep.machine.length + 2) *
        2 ^ hrep.machine.length) *
      ((lenCode + 1) * (lenCode + 2)) *
      ((hrep.tPoly + 1) * (hrep.tPoly + 2))
  refine ⟨f, p, hrep.encode_poly, ?_, ?_⟩
  · intro x
    change D.lang x = U.bhLang (true :: encodeBH ⟨hrep.machine, hrep.code x, hrep.tPoly.eval x.length⟩)
    rw [U.bhLang_valid]
    exact hrep.simulates x
  · intro n m y
    have hf_inj : Function.Injective f := by
      intro x₁ x₂ h
      simp only [f, List.cons.injEq, true_and] at h
      exact hrep.code_inj (congrArg BHInstance.input (encodeBH_injective h))
    let S := Finset.univ.filter (fun x : Fin n → Bool => f (List.ofFn x) = List.ofFn y)
    by_cases hne : S.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      have hS_eq : S = {x₀} := by
        ext x; simp only [Finset.mem_singleton]
        constructor
        · intro hx
          exact List.ofFn_injective
            (hf_inj ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hx₀).2.symm))
        · rintro rfl; exact hx₀
      change ∑ x ∈ S, D.dist n x ≤ _
      rw [hS_eq, Finset.sum_singleton]
      have hfx₀ : f (List.ofFn x₀) = List.ofFn y := (Finset.mem_filter.mp hx₀).2
      have hdist_y : U.bhDistProblem.dist m y =
          levinInstWeight ⟨hrep.machine, hrep.code (List.ofFn x₀), hrep.tPoly.eval n⟩ := by
        change bhDist m y = _
        have h1 : bhDist m y = evalAtList bhDist (List.ofFn y) := (evalAtList_ofFn bhDist y).symm
        rw [h1, ← hfx₀]
        have hval := bhDist_valid_eq ⟨hrep.machine, hrep.code (List.ofFn x₀), hrep.tPoly.eval n⟩
        have hfx_eq : f (List.ofFn x₀) =
            true :: encodeBH ⟨hrep.machine, hrep.code (List.ofFn x₀), hrep.tPoly.eval n⟩ := by
          simp [f, List.length_ofFn]
        rw [hfx_eq]
        exact hval
      rw [hdist_y]
      have hdom := hrep.code_dom n x₀
      have hclen : (hrep.code (List.ofFn x₀)).length ≤ lenCode.eval n := by
        simpa [List.length_ofFn] using hlenCode (List.ofFn x₀)
      have htw_bound :
          (1 : ℚ) ≤
            (((lenCode.eval n + 1 : ℕ) : ℚ) * ((lenCode.eval n + 2 : ℕ) : ℚ)) *
              timeWeight (hrep.code (List.ofFn x₀)).length := by
        unfold timeWeight
        have hden_pos : (0 : ℚ) < ((((hrep.code (List.ofFn x₀)).length + 1 : ℕ) *
            ((hrep.code (List.ofFn x₀)).length + 2 : ℕ)) : ℚ) := by positivity
        rw [mul_one_div, one_le_div hden_pos]
        exact_mod_cast Nat.mul_le_mul (Nat.add_le_add_right hclen 1) (Nat.add_le_add_right hclen 2)
      have hcancel :
          ((((hrep.machine.length + 1 : ℕ) : ℚ) * ((hrep.machine.length + 2 : ℕ) : ℚ) *
              (2 : ℚ) ^ hrep.machine.length) *
            (((hrep.tPoly.eval n + 1 : ℕ) : ℚ) * ((hrep.tPoly.eval n + 2 : ℕ) : ℚ))) *
            ((timeWeight hrep.machine.length * (1 / (2 ^ hrep.machine.length : ℚ))) *
              timeWeight (hrep.tPoly.eval n)) = 1 := by
        unfold timeWeight
        push_cast; field_simp
      have hp_eval : ((p.eval n : ℕ) : ℚ) =
          ((hrep.domPoly.eval n : ℕ) : ℚ) *
          (((hrep.machine.length + 1 : ℕ) : ℚ) * ((hrep.machine.length + 2 : ℕ) : ℚ) *
            (2 : ℚ) ^ hrep.machine.length) *
          (((lenCode.eval n + 1 : ℕ) : ℚ) * ((lenCode.eval n + 2 : ℕ) : ℚ)) *
          (((hrep.tPoly.eval n + 1 : ℕ) : ℚ) * ((hrep.tPoly.eval n + 2 : ℕ) : ℚ)) := by
        simp only [p, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
          Polynomial.eval_one, Polynomial.eval_ofNat]
        push_cast; rfl
      rw [hp_eval]
      have hlhs : ((p.eval n : ℕ) : ℚ) *
          levinInstWeight ⟨hrep.machine, hrep.code (List.ofFn x₀), hrep.tPoly.eval n⟩ =
          ((hrep.domPoly.eval n : ℕ) : ℚ) *
            (1 / (2 ^ (hrep.code (List.ofFn x₀)).length : ℚ)) *
            ((((lenCode.eval n + 1 : ℕ) : ℚ) * ((lenCode.eval n + 2 : ℕ) : ℚ)) *
              timeWeight (hrep.code (List.ofFn x₀)).length) := by
        rw [hp_eval]
        unfold levinInstWeight
        have hrearr :
            ((hrep.domPoly.eval n : ℕ) : ℚ) *
              (((hrep.machine.length + 1 : ℕ) : ℚ) * ((hrep.machine.length + 2 : ℕ) : ℚ) *
                (2 : ℚ) ^ hrep.machine.length) *
              (((lenCode.eval n + 1 : ℕ) : ℚ) * ((lenCode.eval n + 2 : ℕ) : ℚ)) *
              (((hrep.tPoly.eval n + 1 : ℕ) : ℚ) * ((hrep.tPoly.eval n + 2 : ℕ) : ℚ)) *
              (timeWeight hrep.machine.length * (1 / (2 ^ hrep.machine.length : ℚ)) *
                (timeWeight (hrep.code (List.ofFn x₀)).length *
                  (1 / (2 ^ (hrep.code (List.ofFn x₀)).length : ℚ))) *
                timeWeight (hrep.tPoly.eval n)) =
            ((hrep.domPoly.eval n : ℕ) : ℚ) *
              (1 / (2 ^ (hrep.code (List.ofFn x₀)).length : ℚ)) *
              ((((lenCode.eval n + 1 : ℕ) : ℚ) * ((lenCode.eval n + 2 : ℕ) : ℚ)) *
                timeWeight (hrep.code (List.ofFn x₀)).length) *
              (((((hrep.machine.length + 1 : ℕ) : ℚ) * ((hrep.machine.length + 2 : ℕ) : ℚ) *
                  (2 : ℚ) ^ hrep.machine.length) *
                (((hrep.tPoly.eval n + 1 : ℕ) : ℚ) * ((hrep.tPoly.eval n + 2 : ℕ) : ℚ))) *
                ((timeWeight hrep.machine.length * (1 / (2 ^ hrep.machine.length : ℚ))) *
                  timeWeight (hrep.tPoly.eval n))) := by ring
        rw [hrearr, hcancel, mul_one]
      have hfactor_eq :
          ((hrep.domPoly.eval n : ℕ) : ℚ) *
            (((hrep.machine.length + 1 : ℕ) : ℚ) * ((hrep.machine.length + 2 : ℕ) : ℚ) *
              (2 : ℚ) ^ hrep.machine.length) *
            (((lenCode.eval n + 1 : ℕ) : ℚ) * ((lenCode.eval n + 2 : ℕ) : ℚ)) *
            (((hrep.tPoly.eval n + 1 : ℕ) : ℚ) * ((hrep.tPoly.eval n + 2 : ℕ) : ℚ)) *
            levinInstWeight ⟨hrep.machine, hrep.code (List.ofFn x₀), hrep.tPoly.eval n⟩ =
          ((hrep.domPoly.eval n : ℕ) : ℚ) *
            (1 / (2 ^ (hrep.code (List.ofFn x₀)).length : ℚ)) *
            ((((lenCode.eval n + 1 : ℕ) : ℚ) * ((lenCode.eval n + 2 : ℕ) : ℚ)) *
              timeWeight (hrep.code (List.ofFn x₀)).length) := by
        rw [← hp_eval, hlhs]
      rw [hfactor_eq]
      calc D.dist n x₀
          ≤ ((hrep.domPoly.eval n : ℕ) : ℚ) *
              (1 / (2 ^ (hrep.code (List.ofFn x₀)).length : ℚ)) := hdom
        _ = ((hrep.domPoly.eval n : ℕ) : ℚ) *
              (1 / (2 ^ (hrep.code (List.ofFn x₀)).length : ℚ)) * 1 := (mul_one _).symm
        _ ≤ ((hrep.domPoly.eval n : ℕ) : ℚ) *
              (1 / (2 ^ (hrep.code (List.ofFn x₀)).length : ℚ)) *
              ((((lenCode.eval n + 1 : ℕ) : ℚ) * ((lenCode.eval n + 2 : ℕ) : ℚ)) *
                timeWeight (hrep.code (List.ofFn x₀)).length) :=
              mul_le_mul_of_nonneg_left htw_bound (by positivity)
    · change ∑ x ∈ S, D.dist n x ≤ _
      rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact mul_nonneg (Nat.cast_nonneg _) (U.bhDistProblem.dist_nonneg m y)

/-- Corollary of Levin's Completeness Theorem: if `BH ∈ AvgP`, then every `D` with a
`PolyPrefixCode` representation also lies in `AvgP`. -/
theorem bh_avgP_implies_D_avgP (U : UnivClockModel) (D : DistProblem)
    (hrep : PolyPrefixCode U D) (hBH : InAvgP U.bhDistProblem) :
    InAvgP D :=
  avgP_closed_under_distReduces (levin_distNP_complete U D hrep) hBH

/-- Concrete non-vacuity witness for `BHInstance`, `encodeBH`, `bhDist`, and
`bhDist_isPolyComputable`. -/
theorem finiteBH_nonvacuous_witness :
    let inst1 : BHInstance := ⟨[true], [false, true], 3⟩
    let inst2 : BHInstance := ⟨[false], [], 0⟩
    encodeBH inst1 ≠ encodeBH inst2 ∧
    0 < bhDist (true :: encodeBH inst1).length (fun i => (true :: encodeBH inst1).get i) ∧
    0 < bhDist (true :: encodeBH inst2).length (fun i => (true :: encodeBH inst2).get i) ∧
    IsPolyComputableDist bhDist ∧
    (∑ t ∈ Finset.range 4, timeWeight t = 4 / 5) := by
  intro inst1 inst2
  refine ⟨?_, ?_, ?_, bhDist_isPolyComputable, ?_⟩
  · intro h
    have := encodeBH_injective h
    simp [inst1, inst2] at this
  · rw [bhDist_valid_eq inst1]; exact levinInstWeight_pos inst1
  · rw [bhDist_valid_eq inst2]; exact levinInstWeight_pos inst2
  · rw [sum_timeWeight_range 4]; norm_num

/-- Constant-`false` decision problem is computable in linear (hence polynomial) time. -/
private lemma isPolyTime_const_false : IsPolyTime (fun _ : List Bool => false) := by
  let tm : Turing.FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Unit
      main := ()
      σ := Option Bool
      initialState := none
      m := fun _ =>
        .pop () (fun _ o => o)
          (.branch (fun v => v.isSome)
            (.load (fun _ => none) (.goto fun _ => ()))
            (.push () (fun _ => false)
              (.load (fun _ => none) .halt))) }
  have hdrain : ∀ (l : List Bool),
      (flip bind tm.step)^[l.length + 1]
        (some ({ l := some (), var := none, stk := fun _ => l } : tm.Cfg)) =
      some ({ l := none, var := none, stk := fun _ => [false] } : tm.Cfg) := by
    intro l
    induction l with
    | nil => rfl
    | cons b t ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      exact ih
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun x =>
      { toEvalsTo :=
          { steps := (bitEncode x).length + 1
            evals_in_steps := by
              have hmap_in : List.map (Equiv.refl Bool).invFun (instList.encode x) = bitEncode x := by
                change List.map id (bitEncode x) = bitEncode x; simp
              have hmap_out : List.map (Equiv.refl Bool).invFun (instBool.encode false) = [false] := rfl
              rw [hmap_in, hmap_out]
              have hinit : Turing.initList tm (bitEncode x) =
                  ({ l := some (), var := none, stk := fun _ => bitEncode x } : tm.Cfg) := by
                unfold Turing.initList; congr 1
              have hhalt : Turing.haltList tm [false] =
                  ({ l := none, var := none, stk := fun _ => [false] } : tm.Cfg) := by
                unfold Turing.haltList; congr 1
              change (flip bind tm.step)^[(bitEncode x).length + 1]
                (some (Turing.initList tm (bitEncode x))) = some (Turing.haltList tm [false])
              rw [hinit, hhalt]
              exact hdrain (bitEncode x) }
        steps_le_m := by
          simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
          exact le_rfl } }⟩

/-- Explicit `FinTM2` polynomial-time encoder for `x ↦ true :: encodeBH ⟨[], x, 0⟩`. -/
private lemma isPolyTime_encodeEmptyBH :
    IsPolyTime (fun x : List Bool => true :: encodeBH ⟨[], x, 0⟩) := by
  let mkStk : List Bool → List Bool → List Bool → ∀ _ : Fin 3, List Bool :=
    fun s0 s1 s2 k => match k with
      | 0 => s0
      | 1 => s1
      | 2 => s2
  let tm : Turing.FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 2
      Γ := fun _ => Bool
      Λ := Fin 3
      main := 0
      σ := Option Bool
      initialState := none
      m := fun
        | 0 =>
            .push 1 (fun _ => true)
              (.push 1 (fun _ => true)
                (.push 1 (fun _ => false)
                  (.push 1 (fun _ => true)
                    (.push 1 (fun _ => false)
                      (.push 1 (fun _ => false)
                        (.goto fun _ => 1))))))
        | 1 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.pop 0 (fun _ o => o)
                  (.pop 0 (fun o _ => o)
                    (.push 1 (fun _ => true)
                      (.push 1 (fun _ => true)
                        (.push 1 (fun _ => false)
                          (.push 1 (fun _ => true)
                            (.push 1 (fun v => v.getD false)
                              (.push 1 (fun _ => false)
                                (.load (fun _ => none) (.goto fun _ => 1))))))))))
                (.push 1 (fun _ => true)
                  (.push 1 (fun _ => false)
                    (.push 1 (fun _ => false)
                      (.load (fun _ => none) (.goto fun _ => 2))))))
        | 2 =>
            .pop 1 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 2 (fun v => v.getD false)
                  (.load (fun _ => none) (.goto fun _ => 2)))
                (.load (fun _ => none) .halt)) }
  have hupd0 : ∀ s0 s1 s2 s0',
      Function.update (mkStk s0 s1 s2) 0 s0' = mkStk s0' s1 s2 := by
    intro s0 s1 s2 s0'; funext ⟨v, hv⟩; match v, hv with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
  have hupd1 : ∀ s0 s1 s2 s1',
      Function.update (mkStk s0 s1 s2) 1 s1' = mkStk s0 s1' s2 := by
    intro s0 s1 s2 s1'; funext ⟨v, hv⟩; match v, hv with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
  have hupd2 : ∀ s0 s1 s2 s2',
      Function.update (mkStk s0 s1 s2) 2 s2' = mkStk s0 s1 s2' := by
    intro s0 s1 s2 s2'; funext ⟨v, hv⟩; match v, hv with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
  have hstep0 : ∀ (s0 : List Bool),
      tm.step ({ l := some 0, var := none, stk := mkStk s0 [] [] } : tm.Cfg) =
      some ({ l := some 1, var := none, stk := mkStk s0 [false, false, true, false, true, true] [] } : tm.Cfg) := by
    intro s0
    dsimp only [Turing.FinTM2.step, tm, Turing.TM2.step, Turing.TM2.stepAux]
    simp only [hupd1]; rfl
  have hstep1_nil : ∀ (acc : List Bool),
      tm.step ({ l := some 1, var := none, stk := mkStk [] acc [] } : tm.Cfg) =
      some ({ l := some 2, var := none, stk := mkStk [] (false :: false :: true :: acc) [] } : tm.Cfg) := by
    intro acc
    dsimp only [Turing.FinTM2.step, tm, Turing.TM2.step, Turing.TM2.stepAux]
    simp only [mkStk, List.head?_nil, List.tail_nil, Option.isSome_none, hupd0, hupd1]; rfl
  have hstep1_cons : ∀ (b : Bool) (t acc : List Bool),
      tm.step ({ l := some 1, var := none, stk := mkStk (true :: b :: false :: t) acc [] } : tm.Cfg) =
      some ({ l := some 1, var := none,
              stk := mkStk t (false :: b :: true :: false :: true :: true :: acc) [] } : tm.Cfg) := by
    intro b t acc
    dsimp only [Turing.FinTM2.step, tm, Turing.TM2.step, Turing.TM2.stepAux]
    simp only [mkStk, List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some,
      hupd0, hupd1]; rfl
  have hstep2_nil : ∀ (dst : List Bool),
      tm.step ({ l := some 2, var := none, stk := mkStk [] [] dst } : tm.Cfg) =
      some ({ l := none, var := none, stk := mkStk [] [] dst } : tm.Cfg) := by
    intro dst
    dsimp only [Turing.FinTM2.step, tm, Turing.TM2.step, Turing.TM2.stepAux]
    simp only [mkStk, List.head?_nil, List.tail_nil, Option.isSome_none, hupd1]; rfl
  have hstep2_cons : ∀ (b : Bool) (t dst : List Bool),
      tm.step ({ l := some 2, var := none, stk := mkStk [] (b :: t) dst } : tm.Cfg) =
      some ({ l := some 2, var := none, stk := mkStk [] t (b :: dst) } : tm.Cfg) := by
    intro b t dst
    dsimp only [Turing.FinTM2.step, tm, Turing.TM2.step, Turing.TM2.stepAux]
    simp only [mkStk, List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some,
      hupd1, hupd2]; rfl
  have hdrain2 : ∀ (src dst : List Bool),
      (flip Option.bind tm.step)^[src.length + 1]
        (some ({ l := some 2, var := none, stk := mkStk [] src dst } : tm.Cfg)) =
      some ({ l := none, var := none, stk := mkStk [] [] (src.reverse ++ dst) } : tm.Cfg) := by
    intro src
    induction src with
    | nil =>
      intro dst
      simp only [List.length_nil, zero_add, Function.iterate_one, flip,
        List.reverse_nil, List.nil_append]
      exact hstep2_nil dst
    | cons b t ih =>
      intro dst
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have h1 : flip Option.bind tm.step
          (some ({ l := some 2, var := none, stk := mkStk [] (b :: t) dst } : tm.Cfg)) =
        some ({ l := some 2, var := none, stk := mkStk [] t (b :: dst) } : tm.Cfg) :=
        hstep2_cons b t dst
      have h2 := ih (b :: dst)
      rw [show (b :: t).reverse ++ dst = t.reverse ++ b :: dst by simp [List.reverse_cons]]
      exact (congrArg (flip Option.bind tm.step)^[t.length + 1] h1).trans h2

  have hloop : ∀ (x acc : List Bool),
      (flip Option.bind tm.step)^[x.length + 1]
        (some ({ l := some 1, var := none, stk := mkStk (bitEncode x) acc [] } : tm.Cfg)) =
      some ({ l := some 2, var := none,
              stk := mkStk [] ((bitEncode (delimit x)).reverse ++ acc) [] } : tm.Cfg) := by
    intro x
    induction x with
    | nil =>
      intro acc
      simp only [List.length_nil, zero_add, Function.iterate_one, flip]
      have h1 : bitEncode ([] : List Bool) = [] := rfl
      have h2 : (bitEncode (delimit [])).reverse ++ acc = false :: false :: true :: acc := rfl
      rw [h1, h2]
      exact hstep1_nil acc
    | cons b t ih =>
      intro acc
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hcons : bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl
      have h1 : flip Option.bind tm.step
          (some ({ l := some 1, var := none, stk := mkStk (bitEncode (b :: t)) acc [] } : tm.Cfg)) =
        some ({ l := some 1, var := none,
                stk := mkStk (bitEncode t) (false :: b :: true :: false :: true :: true :: acc) [] } : tm.Cfg) := by
        rw [hcons]; exact hstep1_cons b (bitEncode t) acc
      have hdel_eq : bitEncode (delimit (b :: t)) =
          true :: true :: false :: true :: b :: false :: bitEncode (delimit t) := rfl
      have h2 := ih (false :: b :: true :: false :: true :: true :: acc)
      rw [show (bitEncode (delimit (b :: t))).reverse ++ acc =
          (bitEncode (delimit t)).reverse ++ (false :: b :: true :: false :: true :: true :: acc) by
        simp [hdel_eq, List.reverse_cons, List.append_assoc]]
      exact (congrArg (flip Option.bind tm.step)^[t.length + 1] h1).trans h2
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 3 * Polynomial.X + Polynomial.C 12
    outputsFun := fun x => by
      let mid : List Bool := (bitEncode (delimit x)).reverse ++ [false, false, true, false, true, true]
      have hrev_eq : mid.reverse ++ [] = bitEncode (true :: encodeBH ⟨[], x, 0⟩) := by
        have hbh : true :: encodeBH ⟨[], x, 0⟩ = true :: false :: delimit x := by simp [encodeBH, delimit]
        have happ : bitEncode (true :: false :: delimit x) =
            true :: true :: false :: true :: false :: false :: bitEncode (delimit x) := rfl
        rw [hbh, happ]
        simp [mid, List.reverse_append]
      have hinit_eq : Turing.initList tm (bitEncode x) =
          ({ l := some 0, var := none, stk := mkStk (bitEncode x) [] [] } : tm.Cfg) := by
        unfold Turing.initList
        congr 1; funext ⟨v, hv⟩; match v, hv with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
      have hhalt_eq : Turing.haltList tm (bitEncode (true :: encodeBH ⟨[], x, 0⟩)) =
          ({ l := none, var := none, stk := mkStk [] [] (bitEncode (true :: encodeBH ⟨[], x, 0⟩)) } : tm.Cfg) := by
        unfold Turing.haltList
        congr 1; funext ⟨v, hv⟩; match v, hv with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
      have hmap_in : List.map (Equiv.refl Bool).invFun (instList.encode x) = bitEncode x := by
        change List.map id (bitEncode x) = bitEncode x; simp
      have hmap_out : List.map (Equiv.refl Bool).invFun (instList.encode (true :: encodeBH ⟨[], x, 0⟩)) =
          bitEncode (true :: encodeBH ⟨[], x, 0⟩) := by
        change List.map id (bitEncode (true :: encodeBH ⟨[], x, 0⟩)) =
          bitEncode (true :: encodeBH ⟨[], x, 0⟩); simp
      have htot : (flip Option.bind tm.step)^[mid.length + 1 + (x.length + 1) + 1]
          (some (Turing.initList tm (bitEncode x))) =
        some (Turing.haltList tm (bitEncode (true :: encodeBH ⟨[], x, 0⟩))) := by
        rw [hinit_eq, hhalt_eq, Function.iterate_add_apply, Function.iterate_add_apply,
          Function.iterate_one]
        have hs0 : flip Option.bind tm.step
            (some ({ l := some 0, var := none, stk := mkStk (bitEncode x) [] [] } : tm.Cfg)) =
          some ({ l := some 1, var := none,
                  stk := mkStk (bitEncode x) [false, false, true, false, true, true] [] } : tm.Cfg) :=
          hstep0 (bitEncode x)
        have hs1 := hloop x [false, false, true, false, true, true]
        have hs2 : (flip Option.bind tm.step)^[mid.length + 1]
            (some ({ l := some 2, var := none, stk := mkStk [] mid [] } : tm.Cfg)) =
          some ({ l := none, var := none,
                  stk := mkStk [] [] (bitEncode (true :: encodeBH ⟨[], x, 0⟩)) } : tm.Cfg) := by
          rw [← hrev_eq]; exact hdrain2 mid []
        exact (congrArg ((flip Option.bind tm.step)^[mid.length + 1] ∘
          (flip Option.bind tm.step)^[x.length + 1]) hs0).trans
          ((congrArg (flip Option.bind tm.step)^[mid.length + 1] hs1).trans hs2)
      have hmid_len : mid.length = 6 * x.length + 9 := by
        have hdlen : (delimit x).length = 2 * x.length + 1 := BitstringEncoding.length_delimit x
        simp [mid, bitEncode_listBool_length_eq, hdlen]; omega
      exact
        { toEvalsTo :=
            { steps := mid.length + 1 + (x.length + 1) + 1
              evals_in_steps := by
                rw [hmap_in, hmap_out]
                exact htot }
          steps_le_m := by
            have hlen_in : (instList.encode x).length = 3 * x.length :=
              bitEncode_listBool_length_eq x
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_X, hlen_in]
            omega } }⟩

/-- **Concrete Non-Vacuity Witness for `PolyPrefixCode` on `uniformDistProblem`**:
Instantiates `PolyPrefixCode` unconditionally on the uniform distribution using `code := id`,
`domPoly := 1`, and an explicit `FinTM2` encoder (`isPolyTime_encodeEmptyBH`), confirming that
`PolyPrefixCode` is genuinely inhabited under the corrected `2 ^ (-|code x|)` domination bound
and yields a `DistReduces` reduction via `levin_distNP_complete`. -/
theorem uniform_polyPrefixCode_witness :
    ∃ (U : UnivClockModel) (D : DistProblem),
      D = uniformDistProblem (fun _ => false) ∧
      Nonempty (PolyPrefixCode U D) ∧
      DistReduces D U.bhDistProblem := by
  let U : UnivClockModel :=
    { accepts := fun _ => false
      bhLang := fun _ => false
      bhLang_valid := fun _ => rfl
      bhLang_in_NP := P_subset_NP_of_tm2 isPolyTime_const_false }
  let D : DistProblem := uniformDistProblem (fun _ => false)
  let rep : PolyPrefixCode U D :=
    { code := id
      code_poly := isPolyTime_id
      code_inj := Function.injective_id
      machine := []
      tPoly := 0
      simulates := fun _ => rfl
      domPoly := 1
      code_dom := fun n x => by
        simp [D, uniformDistProblem, uniformDist, List.length_ofFn]
      encode_poly := by
        simpa [id] using isPolyTime_encodeEmptyBH }
  exact ⟨U, D, rfl, ⟨rep⟩, levin_distNP_complete U D rep⟩

end LevinCompleteness

/-! ## Section 3 — Impagliazzo's Five Worlds (1995) Formal Hierarchy (`[PROVED]`) -/

section ImpagliazzoFiveWorlds

/-- Concrete bridge from Section 1: if `P = NP`, then every `D ∈ DistNP` lies in `AvgP`. -/
theorem concrete_P_eq_NP_implies_DistNP_subset_AvgP (h : P = NP) :
    ∀ D : DistProblem, InDistNP D → InAvgP D := by
  intro D hD
  exact avgP_of_worstCaseP D (by rw [h]; exact hD.1)

/-- Concrete bridge from Section 1: any `D ∈ DistNP \ AvgP` implies `P ≠ NP`. -/
theorem concrete_hard_distNP_implies_P_ne_NP (D : DistProblem)
    (hNP : InDistNP D) (hNotAvg : ¬ InAvgP D) : P ≠ NP := by
  intro hEq
  exact hNotAvg (concrete_P_eq_NP_implies_DistNP_subset_AvgP hEq D hNP)

/-- An abstract complexity-theoretic universe encoding the four central propositions of
Impagliazzo's (1995) taxonomy together with the three classical structural implications. -/
structure ComplexityUniverse where
  P_eq_NP : Prop
  DistNP_subset_AvgP : Prop
  HasOWF : Prop
  HasPKE : Prop
  pke_implies_owf : HasPKE → HasOWF
  owf_implies_not_avgP : HasOWF → ¬ DistNP_subset_AvgP
  P_eq_NP_implies_avgP : P_eq_NP → DistNP_subset_AvgP

/-- Constructor for a `ComplexityUniverse` anchored to the repository's concrete `P`, `NP`,
`InDistNP`, and `InAvgP`. -/
def mkConcreteUniverse (HasOWF HasPKE : Prop)
    (h1 : HasPKE → HasOWF)
    (h2 : HasOWF → ¬ ∀ D : DistProblem, InDistNP D → InAvgP D) :
    ComplexityUniverse where
  P_eq_NP := P = NP
  DistNP_subset_AvgP := ∀ D : DistProblem, InDistNP D → InAvgP D
  HasOWF := HasOWF
  HasPKE := HasPKE
  pke_implies_owf := h1
  owf_implies_not_avgP := h2
  P_eq_NP_implies_avgP := concrete_P_eq_NP_implies_DistNP_subset_AvgP

/-- The five worlds of Impagliazzo (1995). -/
inductive ImpagliazzoWorld
  | algorithmica
  | heuristica
  | pessiland
  | minicrypt
  | cryptomania
  deriving DecidableEq, Repr

/-- **Algorithmica**: `P = NP`. -/
def InAlgorithmica (U : ComplexityUniverse) : Prop := U.P_eq_NP

/-- **Heuristica**: `P ≠ NP` yet `DistNP ⊆ AvgP`. -/
def InHeuristica (U : ComplexityUniverse) : Prop := ¬ U.P_eq_NP ∧ U.DistNP_subset_AvgP

/-- **Pessiland**: `DistNP ⊈ AvgP` yet no one-way functions exist. -/
def InPessiland (U : ComplexityUniverse) : Prop := ¬ U.DistNP_subset_AvgP ∧ ¬ U.HasOWF

/-- **Minicrypt**: one-way functions exist, but no public-key encryption. -/
def InMinicrypt (U : ComplexityUniverse) : Prop := U.HasOWF ∧ ¬ U.HasPKE

/-- **Cryptomania**: public-key encryption exists. -/
def InCryptomania (U : ComplexityUniverse) : Prop := U.HasPKE

/-- Membership of a `ComplexityUniverse` in a given `ImpagliazzoWorld`. -/
def InWorld (U : ComplexityUniverse) : ImpagliazzoWorld → Prop
  | .algorithmica => InAlgorithmica U
  | .heuristica => InHeuristica U
  | .pessiland => InPessiland U
  | .minicrypt => InMinicrypt U
  | .cryptomania => InCryptomania U

theorem not_avgP_implies_P_ne_NP (U : ComplexityUniverse)
    (h : ¬ U.DistNP_subset_AvgP) : ¬ U.P_eq_NP :=
  fun hp => h (U.P_eq_NP_implies_avgP hp)

theorem owf_implies_P_ne_NP (U : ComplexityUniverse) (h : U.HasOWF) : ¬ U.P_eq_NP :=
  not_avgP_implies_P_ne_NP U (U.owf_implies_not_avgP h)

theorem pke_implies_owf_and_distNP_hard (U : ComplexityUniverse) (h : U.HasPKE) :
    U.HasOWF ∧ ¬ U.DistNP_subset_AvgP ∧ ¬ U.P_eq_NP :=
  let howf := U.pke_implies_owf h
  let hna := U.owf_implies_not_avgP howf
  ⟨howf, hna, not_avgP_implies_P_ne_NP U hna⟩

theorem algorithmica_implies_no_crypto (U : ComplexityUniverse) (h : InAlgorithmica U) :
    ¬ U.HasOWF ∧ ¬ U.HasPKE :=
  let havg := U.P_eq_NP_implies_avgP h
  ⟨fun howf => U.owf_implies_not_avgP howf havg,
   fun hpke => U.owf_implies_not_avgP (U.pke_implies_owf hpke) havg⟩

theorem heuristica_implies_no_crypto (U : ComplexityUniverse) (h : InHeuristica U) :
    ¬ U.HasOWF ∧ ¬ U.HasPKE :=
  ⟨fun howf => U.owf_implies_not_avgP howf h.2,
   fun hpke => U.owf_implies_not_avgP (U.pke_implies_owf hpke) h.2⟩

/-- **Exhaustiveness**: every `ComplexityUniverse` inhabits at least one of the five worlds. -/
theorem impagliazzo_five_worlds_exhaustive (U : ComplexityUniverse) :
    InAlgorithmica U ∨ InHeuristica U ∨ InPessiland U ∨ InMinicrypt U ∨ InCryptomania U := by
  by_cases hP : U.P_eq_NP
  · exact Or.inl hP
  · by_cases hA : U.DistNP_subset_AvgP
    · exact Or.inr (Or.inl ⟨hP, hA⟩)
    · by_cases hO : U.HasOWF
      · by_cases hK : U.HasPKE
        · exact Or.inr (Or.inr (Or.inr (Or.inr hK)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hO, hK⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨hA, hO⟩))

/-- **Pairwise disjointness**: no `ComplexityUniverse` belongs to two distinct worlds. -/
theorem impagliazzo_five_worlds_pairwise_disjoint (U : ComplexityUniverse)
    (w₁ w₂ : ImpagliazzoWorld) (h₁ : InWorld U w₁) (h₂ : InWorld U w₂) :
    w₁ = w₂ := by
  cases w₁ <;> cases w₂
  · rfl
  · exact absurd h₁ h₂.1
  · exact absurd (U.P_eq_NP_implies_avgP h₁) h₂.1
  · exact absurd h₂.1 (algorithmica_implies_no_crypto U h₁).1
  · exact absurd h₂ (algorithmica_implies_no_crypto U h₁).2
  · exact absurd h₂ h₁.1
  · rfl
  · exact absurd h₁.2 h₂.1
  · exact absurd h₂.1 (heuristica_implies_no_crypto U h₁).1
  · exact absurd h₂ (heuristica_implies_no_crypto U h₁).2
  · exact absurd (U.P_eq_NP_implies_avgP h₂) h₁.1
  · exact absurd h₂.2 h₁.1
  · rfl
  · exact absurd h₂.1 h₁.2
  · exact absurd (U.pke_implies_owf h₂) h₁.2
  · exact absurd h₁.1 (algorithmica_implies_no_crypto U h₂).1
  · exact absurd h₁.1 (heuristica_implies_no_crypto U h₂).1
  · exact absurd h₁.1 h₂.2
  · rfl
  · exact absurd h₂ h₁.2
  · exact absurd h₁ (algorithmica_implies_no_crypto U h₂).2
  · exact absurd h₁ (heuristica_implies_no_crypto U h₂).2
  · exact absurd (U.pke_implies_owf h₁) h₂.2
  · exact absurd h₁ h₂.2
  · rfl

/-- **Unique Partition Theorem**: every `ComplexityUniverse` inhabits a unique world `∃! w`. -/
theorem impagliazzo_five_worlds_unique (U : ComplexityUniverse) :
    ∃! w : ImpagliazzoWorld, InWorld U w := by
  have hex : ∃ w : ImpagliazzoWorld, InWorld U w := by
    rcases impagliazzo_five_worlds_exhaustive U with h | h | h | h | h
    · exact ⟨.algorithmica, h⟩
    · exact ⟨.heuristica, h⟩
    · exact ⟨.pessiland, h⟩
    · exact ⟨.minicrypt, h⟩
    · exact ⟨.cryptomania, h⟩
  obtain ⟨w, hw⟩ := hex
  exact ⟨w, hw, fun w' hw' => impagliazzo_five_worlds_pairwise_disjoint U w' w hw' hw⟩

theorem hasPKE_iff_cryptomania (U : ComplexityUniverse) : U.HasPKE ↔ InCryptomania U := Iff.rfl

theorem hasOWF_iff_minicrypt_or_cryptomania (U : ComplexityUniverse) :
    U.HasOWF ↔ InMinicrypt U ∨ InCryptomania U := by
  constructor
  · intro h
    by_cases hpke : U.HasPKE
    · exact Or.inr hpke
    · exact Or.inl ⟨h, hpke⟩
  · rintro (⟨h, _⟩ | hpke)
    · exact h
    · exact U.pke_implies_owf hpke

theorem distNP_hard_iff_upper_three (U : ComplexityUniverse) :
    ¬ U.DistNP_subset_AvgP ↔ InPessiland U ∨ InMinicrypt U ∨ InCryptomania U := by
  constructor
  · intro h
    by_cases howf : U.HasOWF
    · by_cases hpke : U.HasPKE
      · exact Or.inr (Or.inr hpke)
      · exact Or.inr (Or.inl ⟨howf, hpke⟩)
    · exact Or.inl ⟨h, howf⟩
  · rintro (⟨h, _⟩ | ⟨howf, _⟩ | hpke)
    · exact h
    · exact U.owf_implies_not_avgP howf
    · exact U.owf_implies_not_avgP (U.pke_implies_owf hpke)

/-! ### Explicit Constructive Witnesses for All Five Worlds -/

def witness_algorithmica : ComplexityUniverse :=
  ⟨True, True, False, False, False.elim, False.elim, fun _ => trivial⟩

theorem witness_algorithmica_mem : InAlgorithmica witness_algorithmica := trivial

def witness_heuristica : ComplexityUniverse :=
  ⟨False, True, False, False, False.elim, False.elim, False.elim⟩

theorem witness_heuristica_mem : InHeuristica witness_heuristica := ⟨id, trivial⟩

def witness_pessiland : ComplexityUniverse :=
  ⟨False, False, False, False, False.elim, False.elim, False.elim⟩

theorem witness_pessiland_mem : InPessiland witness_pessiland := ⟨id, id⟩

def witness_minicrypt : ComplexityUniverse :=
  ⟨False, False, True, False, False.elim, fun _ => id, False.elim⟩

theorem witness_minicrypt_mem : InMinicrypt witness_minicrypt := ⟨trivial, id⟩

def witness_cryptomania : ComplexityUniverse :=
  ⟨False, False, True, True, fun _ => trivial, fun _ => id, False.elim⟩

theorem witness_cryptomania_mem : InCryptomania witness_cryptomania := trivial

/-- Every one of Impagliazzo's five worlds is logically consistent (non-vacuous). -/
theorem every_world_satisfiable (w : ImpagliazzoWorld) :
    ∃ U : ComplexityUniverse, InWorld U w := by
  cases w with
  | algorithmica => exact ⟨witness_algorithmica, witness_algorithmica_mem⟩
  | heuristica => exact ⟨witness_heuristica, witness_heuristica_mem⟩
  | pessiland => exact ⟨witness_pessiland, witness_pessiland_mem⟩
  | minicrypt => exact ⟨witness_minicrypt, witness_minicrypt_mem⟩
  | cryptomania => exact ⟨witness_cryptomania, witness_cryptomania_mem⟩

/-- Exact Boolean classification: out of all `16` truth assignments `(p, a, o, k)`, exactly the
5 assignments corresponding to Impagliazzo's five worlds satisfy the axioms. -/
theorem five_worlds_valid_iff (p a o k : Bool) :
    ((k = true → o = true) ∧ (o = true → a = false) ∧ (p = true → a = true)) ↔
      (p, a, o, k) ∈
        ([(true, true, false, false),
          (false, true, false, false),
          (false, false, false, false),
          (false, false, true, false),
          (false, false, true, true)] : List (Bool × Bool × Bool × Bool)) := by
  cases p <;> cases a <;> cases o <;> cases k <;> decide

end ImpagliazzoFiveWorlds

/-! ## Section 4 — Hardcore-to-Heuristic Bridge (`[PROVED]`) -/

section HardcoreToHeuristic

/-- Helper relating signed agreement sum to the weight on the error set `{ x | h x ≠ f x }`. -/
lemma sum_weight_agreeSign_eq {α : Type*} [Fintype α] [DecidableEq α]
    (w : α → ℤ) (h f : α → Bool) :
    ∑ x : α, w x * agreeSign (h x) (f x) =
      (∑ x : α, w x) - 2 * ∑ x ∈ Finset.univ.filter (fun x : α => h x ≠ f x), w x := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun x : α => h x ≠ f x) (fun x : α => w x)).symm
  have hsign := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun x : α => h x ≠ f x) (fun x : α => w x * agreeSign (h x) (f x))).symm
  have herr : ∑ x ∈ Finset.univ.filter (fun x : α => h x ≠ f x),
      w x * agreeSign (h x) (f x) =
      -∑ x ∈ Finset.univ.filter (fun x : α => h x ≠ f x), w x := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp [agreeSign, hx]
  have hcor : ∑ x ∈ Finset.univ.filter (fun x : α => ¬ h x ≠ f x),
      w x * agreeSign (h x) (f x) =
      ∑ x ∈ Finset.univ.filter (fun x : α => ¬ h x ≠ f x), w x := by
    apply Finset.sum_congr rfl; intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx
    simp [agreeSign, hx]
  rw [hsign, herr, hcor, hsplit]
  ring

/-- **Division-Free Integer Hardcore-to-Error Lower Bound**:
If `w : (Fin n → Bool) → ℤ` is a `δ = d₁ / d₂`-dense `ε = e₁ / e₂`-hardcore measure of scale
`k ≥ 1` (`0 ≤ w x ≤ k`, `2 * e₁ ≤ e₂`) for `f` against `𝒞`, then EVERY predictor `h ∈ 𝒞` errs
on at least a `δ * (1/2 - ε)` fraction of `{0, 1}^n`. -/
theorem hardcore_measure_uniform_err_lower_bound {n : ℕ}
    (f : (Fin n → Bool) → Bool) (𝒞 : Set ((Fin n → Bool) → Bool))
    (w : (Fin n → Bool) → ℤ)
    (d₁ d₂ e₁ e₂ k : ℕ) (hk : 0 < k) (heps : 2 * e₁ ≤ e₂)
    (hw_bounds : ∀ x, 0 ≤ w x ∧ w x ≤ (k : ℤ))
    (hw_dense : (d₁ : ℤ) * (k : ℤ) * (2 ^ n : ℤ) ≤ (d₂ : ℤ) * ∑ x, w x)
    (hw_hard : ∀ h ∈ 𝒞, (e₂ : ℤ) * ∑ x, w x * agreeSign (h x) (f x) ≤
      2 * (e₁ : ℤ) * ∑ x, w x)
    {h : (Fin n → Bool) → Bool} (hh : h ∈ 𝒞) :
    ((e₂ : ℤ) - 2 * (e₁ : ℤ)) * (d₁ : ℤ) * (2 ^ n : ℤ) ≤
      2 * (d₂ : ℤ) * (e₂ : ℤ) *
        ((Finset.univ.filter fun x : Fin n → Bool => h x ≠ f x).card : ℤ) := by
  let Err := Finset.univ.filter (fun x : Fin n → Bool => h x ≠ f x)
  have h1 := hw_hard h hh
  rw [sum_weight_agreeSign_eq] at h1
  have herr_le : ∑ x ∈ Err, w x ≤ (k : ℤ) * (Err.card : ℤ) := by
    calc ∑ x ∈ Err, w x
        ≤ ∑ _x ∈ Err, (k : ℤ) := Finset.sum_le_sum fun x _ => (hw_bounds x).2
      _ = (k : ℤ) * (Err.card : ℤ) := by simp [mul_comm]
  have he2_nn : (0 : ℤ) ≤ (e₂ : ℤ) := by positivity
  have hd2_nn : (0 : ℤ) ≤ (d₂ : ℤ) := by positivity
  have hgap_nn : (0 : ℤ) ≤ (e₂ : ℤ) - 2 * (e₁ : ℤ) := by omega
  have h2 : ((e₂ : ℤ) - 2 * (e₁ : ℤ)) * ∑ x, w x ≤ 2 * (e₂ : ℤ) * (k : ℤ) * (Err.card : ℤ) := by
    nlinarith
  have h3 : (k : ℤ) * (((e₂ : ℤ) - 2 * (e₁ : ℤ)) * (d₁ : ℤ) * (2 ^ n : ℤ)) ≤
      (k : ℤ) * (2 * (d₂ : ℤ) * (e₂ : ℤ) * (Err.card : ℤ)) := by
    nlinarith
  exact le_of_mul_le_mul_left h3 (by exact_mod_cast hk)

/-- **Hardcore Refutes Heuristic Approximation (`heurP_refutes_hardcore_measure`)**:
For any error budget `η = η₁ / η₂` strictly below `δ * (1/2 - ε)` (stated division-free as
`2 * d₂ * e₂ * η₁ < d₁ * η₂ * (e₂ - 2 * e₁)`), NO predictor `h ∈ 𝒞` achieves uniform error
`≤ η₁ / η₂`. -/
theorem heurP_refutes_hardcore_measure {n : ℕ}
    (f : (Fin n → Bool) → Bool) (𝒞 : Set ((Fin n → Bool) → Bool))
    (w : (Fin n → Bool) → ℤ)
    (d₁ d₂ e₁ e₂ k η₁ η₂ : ℕ)
    (hd₂ : 0 < d₂) (he₂ : 0 < e₂) (hk : 0 < k) (hη₂ : 0 < η₂)
    (heps : 2 * e₁ ≤ e₂)
    (hbudget : 2 * d₂ * e₂ * η₁ < d₁ * η₂ * (e₂ - 2 * e₁))
    (hw_bounds : ∀ x, 0 ≤ w x ∧ w x ≤ (k : ℤ))
    (hw_dense : (d₁ : ℤ) * (k : ℤ) * (2 ^ n : ℤ) ≤ (d₂ : ℤ) * ∑ x, w x)
    (hw_hard : ∀ h ∈ 𝒞, (e₂ : ℤ) * ∑ x, w x * agreeSign (h x) (f x) ≤
      2 * (e₁ : ℤ) * ∑ x, w x) :
    ∀ h ∈ 𝒞, ¬ (η₂ * (Finset.univ.filter fun x : Fin n → Bool => h x ≠ f x).card ≤
      η₁ * 2 ^ n) := by
  intro h hh hle
  have hlb := hardcore_measure_uniform_err_lower_bound f 𝒞 w d₁ d₂ e₁ e₂ k hk heps
    hw_bounds hw_dense hw_hard hh
  have hle_int : (η₂ : ℤ) * ((Finset.univ.filter fun x : Fin n → Bool => h x ≠ f x).card : ℤ) ≤
      (η₁ : ℤ) * (2 ^ n : ℤ) := by exact_mod_cast hle
  have hbudget_int : 2 * (d₂ : ℤ) * (e₂ : ℤ) * (η₁ : ℤ) <
      (d₁ : ℤ) * (η₂ : ℤ) * ((e₂ : ℤ) - 2 * (e₁ : ℤ)) := by
    have hnat : ((2 * d₂ * e₂ * η₁ : ℕ) : ℤ) < ((d₁ * η₂ * (e₂ - 2 * e₁) : ℕ) : ℤ) := by
      exact_mod_cast hbudget
    have hsub : ((e₂ - 2 * e₁ : ℕ) : ℤ) = (e₂ : ℤ) - 2 * (e₁ : ℤ) := Nat.cast_sub heps
    push_cast at hnat
    rwa [hsub] at hnat
  have h2n_pos : (0 : ℤ) < (2 ^ n : ℤ) := by positivity
  have hde_pos : (0 : ℤ) < 2 * (d₂ : ℤ) * (e₂ : ℤ) := by positivity
  have hη2_pos : (0 : ℤ) < (η₂ : ℤ) := by positivity
  nlinarith

/-- Rational `errProb` corollary of `hardcore_measure_uniform_err_lower_bound`:
`(d₁ / d₂) * (1 / 2 - e₁ / e₂) ≤ errProb uniformDist hL fL n`. -/
theorem hardcore_measure_uniform_err_rat {n : ℕ}
    (hL fL : DecisionProblem) (𝒞 : Set ((Fin n → Bool) → Bool))
    (w : (Fin n → Bool) → ℤ)
    (d₁ d₂ e₁ e₂ k : ℕ) (hd₂ : 0 < d₂) (he₂ : 0 < e₂) (hk : 0 < k) (heps : 2 * e₁ ≤ e₂)
    (hw_bounds : ∀ x, 0 ≤ w x ∧ w x ≤ (k : ℤ))
    (hw_dense : (d₁ : ℤ) * (k : ℤ) * (2 ^ n : ℤ) ≤ (d₂ : ℤ) * ∑ x, w x)
    (hw_hard : ∀ h ∈ 𝒞, (e₂ : ℤ) * ∑ x, w x * agreeSign (h x) (fL (List.ofFn x)) ≤
      2 * (e₁ : ℤ) * ∑ x, w x)
    (hh : (fun x : Fin n → Bool => hL (List.ofFn x)) ∈ 𝒞) :
    ((d₁ : ℚ) / (d₂ : ℚ)) * ((1 : ℚ) / 2 - (e₁ : ℚ) / (e₂ : ℚ)) ≤
      errProb uniformDist hL fL n := by
  have hlb := hardcore_measure_uniform_err_lower_bound
    (fun x => fL (List.ofFn x)) 𝒞 w d₁ d₂ e₁ e₂ k hk heps hw_bounds hw_dense hw_hard hh
  have hcard :
      errProb uniformDist hL fL n =
        ((Finset.univ.filter fun x : Fin n → Bool => hL (List.ofFn x) ≠ fL (List.ofFn x)).card : ℚ) /
          (2 ^ n : ℚ) := by
    unfold errProb uniformDist
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hcard]
  have hd2_pos : (0 : ℚ) < (d₂ : ℚ) := by positivity
  have he2_pos : (0 : ℚ) < (e₂ : ℚ) := by positivity
  have h2n_pos : (0 : ℚ) < (2 ^ n : ℚ) := by positivity
  have hlb_q :
      ((e₂ : ℚ) - 2 * (e₁ : ℚ)) * (d₁ : ℚ) * (2 ^ n : ℚ) ≤
        2 * (d₂ : ℚ) * (e₂ : ℚ) *
          ((Finset.univ.filter fun x : Fin n → Bool => hL (List.ofFn x) ≠ fL (List.ofFn x)).card : ℚ) := by
    exact_mod_cast hlb
  field_simp
  linarith

/-- **Direct Composition with `ComplexityTheory.impagliazzo_hardcore_measure`**:
If no majority of at most `k ^ 2` predictors from `𝒞` errs on fewer than a `δ = d₁ / d₂` fraction
of `{0, 1}^n`, then NO single predictor `h ∈ 𝒞` achieves uniform error strictly below
`δ * (1/2 - ε)`. -/
theorem hardcore_from_maj_hardness_lower_bound {n : ℕ}
    (f : (Fin n → Bool) → Bool) (𝒞 : Set ((Fin n → Bool) → Bool))
    (d₁ d₂ e₁ e₂ k η₁ η₂ : ℕ)
    (hd₂ : 0 < d₂) (he₂ : 0 < e₂) (hk : 0 < k) (hη₂ : 0 < η₂)
    (heps : 2 * e₁ ≤ e₂)
    (hstep : d₂ * e₂ ≤ 2 * d₁ * e₁ * k)
    (hbudget : 2 * d₂ * e₂ * η₁ < d₁ * η₂ * (e₂ - 2 * e₁))
    (hhard : ∀ (t : ℕ) (cs : Fin t → (Fin n → Bool) → Bool), t ≤ k ^ 2 → (∀ j, cs j ∈ 𝒞) →
      d₁ * 2 ^ n ≤ d₂ * (Finset.univ.filter fun x => majOfPreds cs x ≠ f x).card) :
    ∀ h ∈ 𝒞, ¬ (η₂ * (Finset.univ.filter fun x : Fin n → Bool => h x ≠ f x).card ≤
      η₁ * 2 ^ n) := by
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by
    simp [Fintype.card_bool, Fintype.card_fin]
  obtain ⟨w, hw_bounds, hw_dense, hw_hard⟩ :=
    impagliazzo_hardcore_measure f 𝒞 d₁ d₂ e₁ e₂ k hd₂ he₂ hk hstep (by simpa [hcard] using hhard)
  rw [hcard] at hw_dense
  exact heurP_refutes_hardcore_measure f 𝒞 w d₁ d₂ e₁ e₂ k η₁ η₂ hd₂ he₂ hk hη₂ heps hbudget
    hw_bounds hw_dense hw_hard

/-- **Hardcore Family Refutes `InHeurP`**. -/
theorem not_inHeurP_of_hardcore_family (L : DecisionProblem) (q : Polynomial ℕ)
    (hhc : ∀ A : DecisionProblem, A ∈ P →
      ∃ (n d₁ d₂ e₁ e₂ k : ℕ) (w : (Fin n → Bool) → ℤ),
        1 ≤ n ∧ 1 ≤ q.eval n ∧
        0 < d₂ ∧ 0 < e₂ ∧ 0 < k ∧ 2 * e₁ ≤ e₂ ∧
        2 * d₂ * e₂ < d₁ * q.eval n * (e₂ - 2 * e₁) ∧
        (∀ x, 0 ≤ w x ∧ w x ≤ (k : ℤ)) ∧
        ((d₁ : ℤ) * (k : ℤ) * (2 ^ n : ℤ) ≤ (d₂ : ℤ) * ∑ x, w x) ∧
        ((e₂ : ℤ) * ∑ x, w x * agreeSign (A (List.ofFn x)) (L (List.ofFn x)) ≤
          2 * (e₁ : ℤ) * ∑ x, w x)) :
    ¬ InHeurP (uniformDistProblem L) := by
  intro hHeur
  obtain ⟨A, hAP, hAerr⟩ := hHeur q
  obtain ⟨n, d₁, d₂, e₁, e₂, k, w, hn, hq1, hd₂, he₂, hk, heps, hbudget, hw_b, hw_d, hw_h⟩ :=
    hhc A hAP
  have hno := heurP_refutes_hardcore_measure
    (fun x : Fin n → Bool => L (List.ofFn x))
    { fun x : Fin n → Bool => A (List.ofFn x) }
    w d₁ d₂ e₁ e₂ k 1 (q.eval n) hd₂ he₂ hk (by omega) heps
    (by simpa using hbudget) hw_b hw_d (by intro h hh; rwa [Set.mem_singleton_iff.mp hh])
    (fun x : Fin n → Bool => A (List.ofFn x)) (Set.mem_singleton _)
  have herr_le : errProb uniformDist A L n ≤ 1 / ((q.eval n : ℕ) : ℚ) := hAerr n hn hq1
  have hcard :
      errProb uniformDist A L n =
        ((Finset.univ.filter fun x : Fin n → Bool => A (List.ofFn x) ≠ L (List.ofFn x)).card : ℚ) /
          (2 ^ n : ℚ) := by
    unfold errProb uniformDist
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hcard] at herr_le
  have h2n_pos : (0 : ℚ) < (2 ^ n : ℚ) := by positivity
  have hq_pos : (0 : ℚ) < ((q.eval n : ℕ) : ℚ) := by exact_mod_cast hq1
  have hmul_q :
      ((q.eval n : ℕ) : ℚ) *
        ((Finset.univ.filter fun x : Fin n → Bool => A (List.ofFn x) ≠ L (List.ofFn x)).card : ℚ) ≤
        1 * (2 ^ n : ℚ) := by
    rw [div_le_div_iff₀ h2n_pos hq_pos] at herr_le
    linarith
  exact hno (by exact_mod_cast hmul_q)

/-- **Concrete Finite Non-Vacuity Witness 1 (`xor2` vs. all 6 constant/dictatorial predictors)**:
Under the uniform measure on `{0, 1}^2` (`δ = 1, ε = 0`), every predictor in
`𝒞 = { false, true, x₀, ¬x₀, x₁, ¬x₁ }` has signed advantage `0`, refuting error budget
`η = 1 / 3 < 1 / 2`. -/
theorem hardcore_refutes_heur_witness :
    let f : (Fin 2 → Bool) → Bool := fun x => xor (x 0) (x 1)
    let 𝒞 : Set ((Fin 2 → Bool) → Bool) :=
      { fun _ => false, fun _ => true, fun x => x 0, fun x => !(x 0),
        fun x => x 1, fun x => !(x 1) }
    ∀ h ∈ 𝒞, ¬ (3 * (Finset.univ.filter fun x : Fin 2 → Bool => h x ≠ f x).card ≤ 1 * 2 ^ 2) := by
  intro f 𝒞
  exact heurP_refutes_hardcore_measure f 𝒞 (fun _ => 1) 1 1 0 1 1 1 3
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun _ => by omega)
    (by decide)
    (by
      intro h hh
      rcases hh with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

/-- **Concrete Tight Partial-Density Witness (`δ = 1/2, ε = 0, err = 1/4 = δ * (1/2 - ε)`)**:
On `{0, 1}^2`, `f(x) = (!x₀) && x₁` with weight `2` on `{00, 01}` and `0` on `{10, 11}` gives a
`δ = 1/2`-dense `ε = 0`-hardcore measure against `{ false, true, x₀, ¬x₀ }`, refuting `η = 1/5`
while constant `false` achieves error **exactly** `1 / 4`. -/
theorem hardcore_partial_density_witness :
    let f : (Fin 2 → Bool) → Bool := fun x => (!x 0) && x 1
    let 𝒞 : Set ((Fin 2 → Bool) → Bool) :=
      { fun _ => false, fun _ => true, fun x => x 0, fun x => !(x 0) }
    (∀ h ∈ 𝒞, ¬ (5 * (Finset.univ.filter fun x : Fin 2 → Bool => h x ≠ f x).card ≤ 1 * 2 ^ 2)) ∧
    ((Finset.univ.filter fun x : Fin 2 → Bool => false ≠ f x).card = 1) := by
  intro f 𝒞
  let w : (Fin 2 → Bool) → ℤ := fun x => if x 0 = false then 2 else 0
  refine ⟨?_, by decide⟩
  exact heurP_refutes_hardcore_measure f 𝒞 w 1 2 0 1 2 1 5
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun x => by dsimp [w]; split_ifs <;> omega)
    (by decide)
    (by
      intro h hh
      rcases hh with rfl | rfl | rfl | rfl <;> decide)

end HardcoreToHeuristic

end ComplexityTheory.AverageCaseComplexity
