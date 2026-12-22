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

public import LeanComplexity.FineGrainedComplexity
public import LeanComplexity.ParameterizedComplexity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weak ETH, Unbounded-Width CNF-SETH, OVH, and Surviving Fine-Grained & Parameterized Lower Bounds

`[PROVED]` & `[CONDITIONAL]` Formalization of the post-ETH fine-grained and parameterized
complexity landscape atop `LeanComplexity.FineGrainedComplexity` and
`LeanComplexity.ParameterizedComplexity`:

1. **Slightly-Subexponential, Subexponential-Power, Polynomial, and Unbounded-Width CNF Classes
   (`Section 1` & `Section 2`)**:
   - `slightlySubexpExp n := n / √(log (n + 2))` and `HasSlightlySubexpKCNF 𝓜 k` formalizing
     `k`-CNF solvers running in time `2^{O(n / √(log (n + 2)))} · poly(m)` (differing from
     `√(log₂ (n + 2))` only by the constant factor `√(log 2)`).
   - `WeakETH 𝓜`: no `η > 0` and valid `3`-CNF solver runs in time `O(2^{B · (n + 1)^{1 - η}} · poly(m))`.
   - `CNF n`, `CNFSolver`, `UnboundedCNFFineGrainedModel`, and `UnboundedCNFSETH 𝓜`: unbounded-width
     CNF-SAT and its Strong Exponential Time Hypothesis, together with the Williams (2005)
     Split-and-List reduction for unbounded-width CNF (`unboundedCnfToOV_iff`) establishing the chain
     `SETH → UnboundedCNFSETH → OVH → Diameter2vs3LB`.
2. **Exact Separation of `ETH` vs. `WeakETH` and `OVH` (`Section 3`)**:
   - `eth_implies_weakETH`: classical `ETH` implies `WeakETH`.
   - `slightlySubexp_refutes_eth` and `allFixedWidth_slightlySubexp_refutes_seth`: any
     `2^{O(n / √(log (n + 2)))}` `3`-SAT solver refutes `ETH` (and a fixed-width family refutes
     bounded-width `SETH`).
   - `weakETH_implies_no_poly_3sat`: `WeakETH` still rules out polynomial-time `3`-SAT solvers.
   - Explicit separating model `postETHModel` (and its unbounded-width lift `postETHUnboundedModel`)
     witnessing `not_eth_and_weakETH_and_ovh_satisfiable`: `HasSlightlySubexpKCNF postETHModel 3`
     (hence `¬ ETH` and `¬ SETH`), while `WeakETH`, `UnboundedCNFSETH`, `OVH`, and `Diameter2vs3LB`
     **all continue to hold**.
3. **Surviving Conditional Lower Bounds under `WeakETH` & `OVH` (`Section 4`)**:
   - `ovh_surviving_diameter_lb` and `postETHModel_surviving_diameter_lb`: sparse Graph Diameter
     2 vs. 3 quadratic hardness survives `¬ ETH`.
   - Over `DomSetFineGrainedModel` closed under dynamic parameter schedules
     (`ClosedUnderDynamicDomSet`), `WeakETH` still rules out:
     - every polynomial-exponential FPT Dominating Set solver `2^{O(k^d)} · N^{O(1)}`
       (`weakETH_implies_no_polyexp_fpt_domSet`), including every `2^{O(k^{1 - η})} · N^{O(1)}`
       solver (`weakETH_implies_no_fpt_domSet_subexp_poly`), and
     - every subexponential-exponent Dominating Set solver `2^{O(k)} · (N + 1)^{O(k^{1 - γ})}`
       for any `γ > 0` (`weakETH_implies_domSet_lb`), using exact `3`-CNF clause deduplication
       (`dedupKCNF_length_le_cube`).
   - Concrete `DomSetFineGrainedModel` witness `postETHDomSetModel` satisfying `¬ ETH ∧ WeakETH ∧ OVH`
     and `ClosedUnderDynamicDomSet` with an explicit valid `DomSetSolver`.
4. **Refutation-vs-Unsupported Triage Theorem (`Section 5`)**:
   - `linear_blowup_inherits_slightlySubexp` and `linear_blowup_refutes_exp_lb`: a problem with a
     linear variable-blowup reduction `O(n)` to fixed-width `k`-CNF inherits a
     `2^{O(n / √(log (n + 2)))}` (hence `2^{o(n)}`) algorithm from `HasSlightlySubexpKCNF`,
     refuting any `2^{Ω(n)}` lower bound.
   - `quadratic_blowup_fails_subexp_transfer` and `triage_linear_vs_quadratic_witness`: a quadratic
     variable-blowup reduction `n ↦ n^2` composed with `slightlySubexpKCNFSolver` grows as
     `2^{Ω(n^{3/2})}` and fails `2^{α n}` for every `α : ℝ`, proving why `2^{o(n)}` does not
     transfer across general polynomial reductions.

## Epistemic Hygiene and Scope

- **`[PROVED]`**: All analytic growth inequalities, implications (`eth_implies_weakETH`,
  `slightlySubexp_refutes_eth`, `seth_implies_unboundedCNFSETH`), separating model witnesses
  (`postETHModel`, `postETHUnboundedModel`, `postETHDomSetModel`), combinatorial equivalences
  (`unboundedCnfToOV_iff`, `dedupKCNF_isSat_iff`), and triage theorems.
- **`[CONDITIONAL]`**: All lower bounds (`weakETH_implies_no_poly_3sat`,
  `unboundedCNFSETH_implies_ovh`, `ovh_surviving_diameter_lb`,
  `weakETH_implies_no_fpt_domSet_subexp_poly`, `weakETH_implies_domSet_lb`) are conditional on the
  stated model-relative hypothesis (`WeakETH`, `UnboundedCNFSETH`, or `OVH`).
- **Model relativity**: Every hypothesis (`ETH`, `WeakETH`, `SETH`, `UnboundedCNFSETH`, `OVH`) is
  formulated relative to an abstract `FineGrainedModel`, `UnboundedCNFFineGrainedModel`, or
  `DomSetFineGrainedModel`. No claim is made regarding whether `ETH`, `WeakETH`, `SETH`,
  `UnboundedCNFSETH`, `OVH`, or `P ≠ NP` is true or false in the Turing-machine world.
-/

@[expose] public section

namespace ComplexityTheory.WeakETHAndSurvivingHardness

open ComplexityTheory.FineGrainedComplexity
open ComplexityTheory.ParameterizedComplexity

/-! ## Section 1: Slightly-Subexponential Growth & Analytic Domination (`[PROVED]`) -/

section AnalyticLemmas

/-- The slightly-subexponential exponent `n / √(log (n + 2))` (natural logarithm; differs from
`n / √(log₂ (n + 2))` only by the positive constant factor `√(log 2)`). -/
noncomputable def slightlySubexpExp (n : ℕ) : ℝ :=
  (n : ℝ) / Real.sqrt (Real.log ((n : ℝ) + 2))

/-- Canonical integer runtime `⌈2 ^ (n / √(log (n + 2)))⌉` realizing the slightly-subexponential
frontier between classical `ETH` (`2^{Ω(n)}`) and `WeakETH` (`2^{n^{1 - η}}`). -/
noncomputable def slightlySubexpTime (n : ℕ) : ℕ :=
  Nat.ceil ((2 : ℝ) ^ slightlySubexpExp n)

/-- `[PROVED]` Elementary logarithmic-vs-power bound: for every `x > 0` and `ε > 0`,
`log x ≤ x ^ ε / ε`. -/
theorem log_le_rpow_div {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    Real.log x ≤ x ^ ε / ε := by
  have hxε : 0 < x ^ ε := Real.rpow_pos_of_pos hx ε
  have h1 : Real.log (x ^ ε) ≤ x ^ ε - 1 := Real.log_le_sub_one_of_pos hxε
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hε]
  linarith

/-- `[PROVED]` For every `n : ℕ`, `0 < Real.log ((n : ℝ) + 2)`. -/
theorem log_nat_add_two_pos (n : ℕ) : 0 < Real.log ((n : ℝ) + 2) := by
  apply Real.log_pos
  have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

/-- `[PROVED]` For every `n : ℕ`, `0 < √(log (n + 2))`. -/
theorem sqrt_log_nat_add_two_pos (n : ℕ) : 0 < Real.sqrt (Real.log ((n : ℝ) + 2)) :=
  Real.sqrt_pos.mpr (log_nat_add_two_pos n)

/-- `[PROVED]` For every `n : ℕ`, `0 ≤ slightlySubexpExp n`. -/
theorem slightlySubexpExp_nonneg (n : ℕ) : 0 ≤ slightlySubexpExp n :=
  div_nonneg (Nat.cast_nonneg n) (le_of_lt (sqrt_log_nat_add_two_pos n))

/-- `[PROVED]` For every `n : ℕ`, `slightlySubexpExp n ≤ n`. -/
theorem slightlySubexpExp_le_nat (n : ℕ) : slightlySubexpExp n ≤ (n : ℝ) := by
  cases n with
  | zero =>
    simp [slightlySubexpExp]
  | succ m =>
    unfold slightlySubexpExp
    have hge3 : (3 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 2 := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hexp : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (((m + 1 : ℕ) : ℝ) + 2) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (((m + 1 : ℕ) : ℝ) + 2) :=
            Real.log_le_log (Real.exp_pos 1) (le_trans (le_of_lt hexp) hge3)
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (Real.log (((m + 1 : ℕ) : ℝ) + 2)) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hlog_ge1
    exact div_le_self (Nat.cast_nonneg _) hsqrt_ge1

/-- `[PROVED]` Monotonicity of `slightlySubexpExp`: for all `u ≤ v`,
`slightlySubexpExp u ≤ slightlySubexpExp v`. -/
theorem slightlySubexpExp_mono {u v : ℕ} (huv : u ≤ v) :
    slightlySubexpExp u ≤ slightlySubexpExp v := by
  by_cases hu0 : u = 0
  · subst hu0
    simpa [slightlySubexpExp] using slightlySubexpExp_nonneg v
  · have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hu0
    have huvR : (u : ℝ) ≤ (v : ℝ) := by exact_mod_cast huv
    have hu_ge1 : (1 : ℝ) ≤ (u : ℝ) := by
      have : 1 ≤ u := Nat.pos_of_ne_zero hu0
      exact_mod_cast this
    have hvu_ge1 : (1 : ℝ) ≤ (v : ℝ) / (u : ℝ) := (one_le_div hu_pos).mpr huvR
    have hprod_ge : (v : ℝ) + 2 ≤ ((v : ℝ) / (u : ℝ)) * ((u : ℝ) + 2) := by
      have hmul : ((v : ℝ) / (u : ℝ)) * ((u : ℝ) + 2) = (v : ℝ) + 2 * ((v : ℝ) / (u : ℝ)) := by
        field_simp
      rw [hmul]; linarith
    have hlog_step : Real.log ((v : ℝ) + 2) ≤
        Real.log ((v : ℝ) / (u : ℝ)) + Real.log ((u : ℝ) + 2) := by
      calc Real.log ((v : ℝ) + 2)
          ≤ Real.log (((v : ℝ) / (u : ℝ)) * ((u : ℝ) + 2)) :=
            Real.log_le_log (by positivity) hprod_ge
        _ = Real.log ((v : ℝ) / (u : ℝ)) + Real.log ((u : ℝ) + 2) :=
            Real.log_mul (by positivity) (by positivity)
    have hlog_vu : Real.log ((v : ℝ) / (u : ℝ)) ≤ ((v : ℝ) / (u : ℝ)) ^ 2 - 1 := by
      have h1 : Real.log ((v : ℝ) / (u : ℝ)) ≤ (v : ℝ) / (u : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      nlinarith
    have hlog_u_ge1 : (1 : ℝ) ≤ Real.log ((u : ℝ) + 2) := by
      have hexp : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log ((u : ℝ) + 2) := Real.log_le_log (Real.exp_pos 1) (by linarith)
    have hvu_sq_ge : (0 : ℝ) ≤ ((v : ℝ) / (u : ℝ)) ^ 2 - 1 := by nlinarith
    have hlog_sq : Real.log ((v : ℝ) + 2) ≤ ((v : ℝ) / (u : ℝ)) ^ 2 * Real.log ((u : ℝ) + 2) := by
      nlinarith
    have hsqrt_sq : Real.sqrt (Real.log ((v : ℝ) + 2)) ≤
        ((v : ℝ) / (u : ℝ)) * Real.sqrt (Real.log ((u : ℝ) + 2)) := by
      calc Real.sqrt (Real.log ((v : ℝ) + 2))
          ≤ Real.sqrt (((v : ℝ) / (u : ℝ)) ^ 2 * Real.log ((u : ℝ) + 2)) :=
            Real.sqrt_le_sqrt hlog_sq
        _ = ((v : ℝ) / (u : ℝ)) * Real.sqrt (Real.log ((u : ℝ) + 2)) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    unfold slightlySubexpExp
    rw [div_le_div_iff₀ (sqrt_log_nat_add_two_pos u) (sqrt_log_nat_add_two_pos v)]
    have hmul := mul_le_mul_of_nonneg_left hsqrt_sq (le_of_lt hu_pos)
    have hsimp : (u : ℝ) * (((v : ℝ) / (u : ℝ)) * Real.sqrt (Real.log ((u : ℝ) + 2))) =
        (v : ℝ) * Real.sqrt (Real.log ((u : ℝ) + 2)) := by field_simp
    linarith

/-- `[PROVED]` For every `n : ℕ`, `slightlySubexpTime n ≤ 2 ^ n`. -/
theorem slightlySubexpTime_le_two_pow (n : ℕ) : slightlySubexpTime n ≤ 2 ^ n := by
  unfold slightlySubexpTime
  rw [Nat.ceil_le]
  calc (2 : ℝ) ^ slightlySubexpExp n
      ≤ (2 : ℝ) ^ (n : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (slightlySubexpExp_le_nat n)
    _ = ((2 ^ n : ℕ) : ℝ) := by simp [Real.rpow_natCast]

/-- `[PROVED]` Lower bound `2 ^ (slightlySubexpExp n) ≤ slightlySubexpTime n`. -/
theorem two_rpow_slightlySubexpExp_le (n : ℕ) :
    (2 : ℝ) ^ slightlySubexpExp n ≤ (slightlySubexpTime n : ℝ) :=
  Nat.le_ceil _

/-- `[PROVED]` Upper bound `slightlySubexpTime n ≤ 2 · 2 ^ (slightlySubexpExp n)`. -/
theorem slightlySubexpTime_le_two_mul (n : ℕ) :
    (slightlySubexpTime n : ℝ) ≤ 2 * (2 : ℝ) ^ slightlySubexpExp n := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ slightlySubexpExp n :=
    Real.one_le_rpow (by norm_num) (slightlySubexpExp_nonneg n)
  have hceil : (slightlySubexpTime n : ℝ) < (2 : ℝ) ^ slightlySubexpExp n + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  linarith

/-- `[PROVED]` Any sublinear power `B · (n + 1)^{1 - η}` (`η > 0`) is uniformly dominated by
`δ · n + M` for every `δ > 0`. -/
theorem exists_linear_dominates_rpow_lt_one (B δ η : ℝ)
    (hB : 0 ≤ B) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, B * ((n : ℝ) + 1) ^ (1 - η) ≤ δ * (n : ℝ) + M := by
  by_cases hη1 : 1 ≤ η
  · refine ⟨B, hB, fun n => ?_⟩
    have hx1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hrpow : ((n : ℝ) + 1) ^ (1 - η) ≤ 1 := by
      simpa [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : 1 - η ≤ 0)
    have hmul : B * ((n : ℝ) + 1) ^ (1 - η) ≤ B := by
      simpa using mul_le_mul_of_nonneg_left hrpow hB
    have hδn : 0 ≤ δ * (n : ℝ) := mul_nonneg (le_of_lt hδ) (Nat.cast_nonneg n)
    linarith
  · push Not at hη1
    let A : ℝ := max 1 (B / δ)
    have hA_ge1 : 1 ≤ A := le_max_left _ _
    have hA_pos : 0 < A := by linarith
    let X₀ : ℝ := A ^ (1 / η)
    have hX₀_ge1 : 1 ≤ X₀ := Real.one_le_rpow hA_ge1 (by positivity)
    have hM_nn : 0 ≤ δ + B * X₀ ^ (1 - η) := by positivity
    refine ⟨δ + B * X₀ ^ (1 - η), hM_nn, fun n => ?_⟩
    set x : ℝ := (n : ℝ) + 1
    have hx_ge1 : 1 ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hx_pos : 0 < x := by linarith
    by_cases hle : x ≤ X₀
    · have hr : x ^ (1 - η) ≤ X₀ ^ (1 - η) :=
        Real.rpow_le_rpow (le_of_lt hx_pos) hle (by linarith)
      have hmul : B * x ^ (1 - η) ≤ B * X₀ ^ (1 - η) := mul_le_mul_of_nonneg_left hr hB
      have hδn : 0 ≤ δ * (n : ℝ) := mul_nonneg (le_of_lt hδ) (Nat.cast_nonneg n)
      linarith
    · push Not at hle
      have hXη : X₀ ^ η = A := by
        dsimp [X₀]
        rw [← Real.rpow_mul (le_of_lt hA_pos)]
        have h1 : 1 / η * η = 1 := by field_simp
        rw [h1, Real.rpow_one]
      have hxη : A ≤ x ^ η := by
        rw [← hXη]
        exact Real.rpow_le_rpow (by linarith) (le_of_lt hle) (le_of_lt hη)
      have hB_le : B ≤ δ * x ^ η := by
        have h1 : B / δ ≤ x ^ η := le_trans (le_max_right 1 (B / δ)) hxη
        have h2 := (div_le_iff₀ hδ).mp h1
        linarith
      have hsplit : x ^ η * x ^ (1 - η) = x := by
        rw [← Real.rpow_add hx_pos]
        have : η + (1 - η) = 1 := by ring
        rw [this, Real.rpow_one]
      have hmul : B * x ^ (1 - η) ≤ δ * x := by
        calc B * x ^ (1 - η)
            ≤ (δ * x ^ η) * x ^ (1 - η) :=
              mul_le_mul_of_nonneg_right hB_le (Real.rpow_nonneg (le_of_lt hx_pos) _)
          _ = δ * (x ^ η * x ^ (1 - η)) := by ring
          _ = δ * x := by rw [hsplit]
      have hBX_nn : 0 ≤ B * X₀ ^ (1 - η) := by positivity
      have hδx : δ * x = δ * (n : ℝ) + δ := by dsimp [x]; ring
      linarith

/-- `[PROVED]` Any constant multiple `B · slightlySubexpExp n` is uniformly dominated by
`δ · n + M` for every `δ > 0`. -/
theorem exists_linear_dominates_slightlySubexpExp (B δ : ℝ) (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, B * slightlySubexpExp n ≤ δ * (n : ℝ) + M := by
  let N₀ : ℝ := Real.exp ((B / δ) ^ 2)
  have hN₀_pos : 0 < N₀ := Real.exp_pos _
  refine ⟨B * N₀, by positivity, fun n => ?_⟩
  by_cases hbig : N₀ ≤ (n : ℝ) + 2
  · have hlog : (B / δ) ^ 2 ≤ Real.log ((n : ℝ) + 2) := by
      calc (B / δ) ^ 2 = Real.log (Real.exp ((B / δ) ^ 2)) := (Real.log_exp _).symm
        _ ≤ Real.log ((n : ℝ) + 2) := Real.log_le_log hN₀_pos hbig
    have hsqrt : B / δ ≤ Real.sqrt (Real.log ((n : ℝ) + 2)) := by
      rw [← Real.sqrt_sq (div_nonneg hB (le_of_lt hδ))]
      exact Real.sqrt_le_sqrt hlog
    have hpos := sqrt_log_nat_add_two_pos n
    have hB_le : B ≤ δ * Real.sqrt (Real.log ((n : ℝ) + 2)) := by
      have := (div_le_iff₀ hδ).mp hsqrt
      linarith
    have hdiv : B / Real.sqrt (Real.log ((n : ℝ) + 2)) ≤ δ := (div_le_iff₀ hpos).mpr hB_le
    have h1 : B * slightlySubexpExp n ≤ δ * (n : ℝ) := by
      unfold slightlySubexpExp
      calc B * ((n : ℝ) / Real.sqrt (Real.log ((n : ℝ) + 2)))
          = (B / Real.sqrt (Real.log ((n : ℝ) + 2))) * (n : ℝ) := by ring
        _ ≤ δ * (n : ℝ) := mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg n)
    have hBN : 0 ≤ B * N₀ := by positivity
    linarith
  · push Not at hbig
    have hn_le : (n : ℝ) ≤ N₀ := by linarith
    have h1 : B * slightlySubexpExp n ≤ B * N₀ := by
      calc B * slightlySubexpExp n
          ≤ B * (n : ℝ) := mul_le_mul_of_nonneg_left (slightlySubexpExp_le_nat n) hB
        _ ≤ B * N₀ := mul_le_mul_of_nonneg_left hn_le hB
    have hδn : 0 ≤ δ * (n : ℝ) := mul_nonneg (le_of_lt hδ) (Nat.cast_nonneg n)
    linarith

/-- `[PROVED]` Polynomial-vs-subexponential-power absorption: for every degree `c : ℕ` and
exponent `α > 0`, there exists `C ≥ 0` such that `(n + 1)^c ≤ C · 2 ^ ((n + 1)^α)` for all `n`. -/
theorem poly_le_const_mul_two_rpow_alpha (c : ℕ) (α : ℝ) (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ((n : ℝ) + 1) ^ c ≤ C * (2 : ℝ) ^ (((n : ℝ) + 1) ^ α) := by
  let k : ℕ := Nat.ceil ((c : ℝ) / α)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := (k.factorial : ℝ) / (Real.log 2) ^ k
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨C, hC_nn, fun n => ?_⟩
  set x : ℝ := (n : ℝ) + 1
  have hx_ge1 : 1 ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hx_pos : 0 < x := by linarith
  set u : ℝ := x ^ α
  have hu_ge1 : 1 ≤ u := Real.one_le_rpow hx_ge1 (le_of_lt hα)
  have hu_nn : 0 ≤ u := by linarith
  have hk_ge : (c : ℝ) / α ≤ (k : ℝ) := Nat.le_ceil _
  have hx_eq : x ^ c = u ^ ((c : ℝ) / α) := by
    dsimp [u]
    rw [← Real.rpow_mul (le_of_lt hx_pos), ← Real.rpow_natCast x c]
    congr 1
    field_simp
  have hpow_le : x ^ c ≤ u ^ k := by
    rw [hx_eq, ← Real.rpow_natCast u k]
    exact Real.rpow_le_rpow_of_exponent_le hu_ge1 hk_ge
  have hexp := Real.pow_div_factorial_le_exp (Real.log 2 * u) (mul_nonneg (le_of_lt hlog2) hu_nn) k
  have h2u : Real.exp (Real.log 2 * u) = (2 : ℝ) ^ u := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [h2u, mul_pow] at hexp
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hlogk_pos : (0 : ℝ) < (Real.log 2) ^ k := pow_pos hlog2 k
  have hu_bound : u ^ k ≤ C * (2 : ℝ) ^ u := by
    dsimp [C]
    have h1 : (Real.log 2) ^ k * u ^ k ≤ (2 : ℝ) ^ u * (k.factorial : ℝ) :=
      (div_le_iff₀ hfac_pos).mp hexp
    rw [div_mul_eq_mul_div, le_div_iff₀ hlogk_pos]
    linarith
  exact le_trans hpow_le hu_bound

/-- `[PROVED]` Polynomial-vs-exponential absorption: for every degree `c : ℕ` and rate `β > 0`,
there exists `C ≥ 0` such that `(n + 1)^c ≤ C · 2 ^ (β · n)` for all `n`. -/
theorem poly_le_const_mul_two_rpow_linear (c : ℕ) (β : ℝ) (hβ : 0 < β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ((n : ℝ) + 1) ^ c ≤ C * (2 : ℝ) ^ (β * (n : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := ((c.factorial : ℝ) / (Real.log 2 * β) ^ c) * (2 : ℝ) ^ β
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨C, hC_nn, fun n => ?_⟩
  set x : ℝ := (n : ℝ) + 1
  have hx_nn : 0 ≤ x := by positivity
  have hrate_pos : 0 < Real.log 2 * β := mul_pos hlog2 hβ
  have hexp := Real.pow_div_factorial_le_exp ((Real.log 2 * β) * x) (by positivity) c
  have h2x : Real.exp ((Real.log 2 * β) * x) = (2 : ℝ) ^ (β * x) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  rw [h2x, mul_pow] at hexp
  have hfac_pos : (0 : ℝ) < (c.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos c
  have hpow_pos : (0 : ℝ) < (Real.log 2 * β) ^ c := pow_pos hrate_pos c
  have h1 : (Real.log 2 * β) ^ c * x ^ c ≤ (2 : ℝ) ^ (β * x) * (c.factorial : ℝ) :=
    (div_le_iff₀ hfac_pos).mp hexp
  have h2 : x ^ c ≤ ((c.factorial : ℝ) / (Real.log 2 * β) ^ c) * (2 : ℝ) ^ (β * x) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hpow_pos]
    linarith
  have hsplit : (2 : ℝ) ^ (β * x) = (2 : ℝ) ^ β * (2 : ℝ) ^ (β * (n : ℝ)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    dsimp [x]
    ring
  rw [hsplit] at h2
  dsimp [C]
  linarith

/-- `[PROVED]` Key separation inequality: `n / √(log (n + 2))` asymptotically dominates every
`B · (n + 1)^{1 - η} + L` (`η > 0`). -/
theorem slightlySubexpExp_dominates_rpow (η B L : ℝ) (hη : 0 < η) (hB : 0 ≤ B) :
    ∃ n : ℕ, B * ((n : ℝ) + 1) ^ (1 - η) + L < slightlySubexpExp n := by
  let η' : ℝ := min η (1 / 2)
  have hη'_pos : 0 < η' := lt_min hη (by norm_num)
  have hη'_le_η : η' ≤ η := min_le_left _ _
  have hη'_le_half : η' ≤ 1 / 2 := min_le_right _ _
  let c₀ : ℝ := Real.sqrt η' / (2 : ℝ) ^ (η' / 2)
  have hc₀_pos : 0 < c₀ := div_pos (Real.sqrt_pos.mpr hη'_pos) (Real.rpow_pos_of_pos (by norm_num) _)
  let K : ℝ := B * (2 : ℝ) ^ (1 - η') + max L 0
  have hK_nn : 0 ≤ K := by positivity
  let thresh : ℝ := (K / c₀ + 1) ^ (2 / η')
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (max 2 thresh)
  have hn_ge2 : (2 : ℝ) ≤ (n₀ : ℝ) := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hn₀)
  have hn_gt_thresh : thresh < (n₀ : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn₀
  have hn_pos : (0 : ℝ) < (n₀ : ℝ) := by linarith
  have hn_ge1 : (1 : ℝ) ≤ (n₀ : ℝ) := by linarith
  refine ⟨n₀, ?_⟩
  -- Upper bound √(log (n₀ + 2)) ≤ (2 * n₀) ^ (η' / 2) / √η'.
  have hn2_pos : (0 : ℝ) < (n₀ : ℝ) + 2 := by linarith
  have hlog_le : Real.log ((n₀ : ℝ) + 2) ≤ ((n₀ : ℝ) + 2) ^ η' / η' :=
    log_le_rpow_div hn2_pos hη'_pos
  have hsqrt_le :
      Real.sqrt (Real.log ((n₀ : ℝ) + 2)) ≤ ((n₀ : ℝ) + 2) ^ (η' / 2) / Real.sqrt η' := by
    calc Real.sqrt (Real.log ((n₀ : ℝ) + 2))
        ≤ Real.sqrt (((n₀ : ℝ) + 2) ^ η' / η') := Real.sqrt_le_sqrt hlog_le
      _ = Real.sqrt (((n₀ : ℝ) + 2) ^ η') / Real.sqrt η' :=
          Real.sqrt_div (Real.rpow_nonneg (le_of_lt hn2_pos) _) _
      _ = ((n₀ : ℝ) + 2) ^ (η' / 2) / Real.sqrt η' := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hn2_pos)]
          congr 2; ring
  have h2n_le : ((n₀ : ℝ) + 2) ^ (η' / 2) ≤ (2 * (n₀ : ℝ)) ^ (η' / 2) :=
    Real.rpow_le_rpow (le_of_lt hn2_pos) (by linarith) (by positivity)
  have hsqrt_le2 :
      Real.sqrt (Real.log ((n₀ : ℝ) + 2)) ≤ (2 * (n₀ : ℝ)) ^ (η' / 2) / Real.sqrt η' := by
    calc Real.sqrt (Real.log ((n₀ : ℝ) + 2))
        ≤ ((n₀ : ℝ) + 2) ^ (η' / 2) / Real.sqrt η' := hsqrt_le
      _ ≤ (2 * (n₀ : ℝ)) ^ (η' / 2) / Real.sqrt η' :=
          div_le_div_of_nonneg_right h2n_le (Real.sqrt_nonneg _)
  -- Lower bound slightlySubexpExp n₀ ≥ c₀ * n₀ ^ (1 - η' / 2).
  have hden_pos : 0 < (2 * (n₀ : ℝ)) ^ (η' / 2) / Real.sqrt η' :=
    div_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.sqrt_pos.mpr hη'_pos)
  have hlow : c₀ * (n₀ : ℝ) ^ (1 - η' / 2) ≤ slightlySubexpExp n₀ := by
    unfold slightlySubexpExp
    have h1 : (n₀ : ℝ) / ((2 * (n₀ : ℝ)) ^ (η' / 2) / Real.sqrt η') ≤
        (n₀ : ℝ) / Real.sqrt (Real.log ((n₀ : ℝ) + 2)) :=
      div_le_div_of_nonneg_left (le_of_lt hn_pos) (sqrt_log_nat_add_two_pos n₀) hsqrt_le2
    have h2 : (n₀ : ℝ) / ((2 * (n₀ : ℝ)) ^ (η' / 2) / Real.sqrt η') =
        c₀ * (n₀ : ℝ) ^ (1 - η' / 2) := by
      dsimp [c₀]
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hn_pos)]
      have hn_split : (n₀ : ℝ) = (n₀ : ℝ) ^ (1 - η' / 2) * (n₀ : ℝ) ^ (η' / 2) := by
        rw [← Real.rpow_add hn_pos]
        have : 1 - η' / 2 + η' / 2 = 1 := by ring
        rw [this, Real.rpow_one]
      have h2pos : (2 : ℝ) ^ (η' / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)
      have hnpos : (n₀ : ℝ) ^ (η' / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hn_pos _)
      have hsqpos : Real.sqrt η' ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hη'_pos)
      calc (n₀ : ℝ) / ((2 : ℝ) ^ (η' / 2) * (n₀ : ℝ) ^ (η' / 2) / Real.sqrt η')
          = (n₀ : ℝ) ^ (1 - η' / 2) * (n₀ : ℝ) ^ (η' / 2) /
              ((2 : ℝ) ^ (η' / 2) * (n₀ : ℝ) ^ (η' / 2) / Real.sqrt η') := by rw [← hn_split]
        _ = Real.sqrt η' / (2 : ℝ) ^ (η' / 2) * (n₀ : ℝ) ^ (1 - η' / 2) := by field_simp
    linarith
  -- Compare K * n₀ ^ (1 - η') < c₀ * n₀ ^ (1 - η' / 2).
  have hpow_gt : K / c₀ + 1 < (n₀ : ℝ) ^ (η' / 2) := by
    have hthresh_nn : 0 ≤ K / c₀ + 1 := by positivity
    have hpow_eq : thresh ^ (η' / 2) = K / c₀ + 1 := by
      dsimp [thresh]
      rw [← Real.rpow_mul hthresh_nn]
      have : 2 / η' * (η' / 2) = 1 := by field_simp
      rw [this, Real.rpow_one]
    rw [← hpow_eq]
    exact Real.rpow_lt_rpow (by positivity) hn_gt_thresh (by positivity)
  have hKc : K < c₀ * (n₀ : ℝ) ^ (η' / 2) := by
    have h1 : K / c₀ < (n₀ : ℝ) ^ (η' / 2) := by linarith
    have h2 : K < (n₀ : ℝ) ^ (η' / 2) * c₀ := (div_lt_iff₀ hc₀_pos).mp h1
    linarith
  have hpow_ge1 : (1 : ℝ) ≤ (n₀ : ℝ) ^ (1 - η') :=
    Real.one_le_rpow hn_ge1 (by linarith)
  have hpow_pos : (0 : ℝ) < (n₀ : ℝ) ^ (1 - η') := by linarith
  have hprod_lt : K * (n₀ : ℝ) ^ (1 - η') < c₀ * (n₀ : ℝ) ^ (1 - η' / 2) := by
    have hsplit : (n₀ : ℝ) ^ (η' / 2) * (n₀ : ℝ) ^ (1 - η') = (n₀ : ℝ) ^ (1 - η' / 2) := by
      rw [← Real.rpow_add hn_pos]
      congr 1; ring
    calc K * (n₀ : ℝ) ^ (1 - η')
        < (c₀ * (n₀ : ℝ) ^ (η' / 2)) * (n₀ : ℝ) ^ (1 - η') :=
          mul_lt_mul_of_pos_right hKc hpow_pos
      _ = c₀ * ((n₀ : ℝ) ^ (η' / 2) * (n₀ : ℝ) ^ (1 - η')) := by ring
      _ = c₀ * (n₀ : ℝ) ^ (1 - η' / 2) := by rw [hsplit]
  -- Bound the LHS by K * n₀ ^ (1 - η').
  have hlhs_le : B * ((n₀ : ℝ) + 1) ^ (1 - η) + L ≤ K * (n₀ : ℝ) ^ (1 - η') := by
    have h1 : ((n₀ : ℝ) + 1) ^ (1 - η) ≤ ((n₀ : ℝ) + 1) ^ (1 - η') :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : ((n₀ : ℝ) + 1) ^ (1 - η') ≤ (2 * (n₀ : ℝ)) ^ (1 - η') :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    have h3 : (2 * (n₀ : ℝ)) ^ (1 - η') = (2 : ℝ) ^ (1 - η') * (n₀ : ℝ) ^ (1 - η') :=
      Real.mul_rpow (by norm_num) (le_of_lt hn_pos)
    have hB_bound : B * ((n₀ : ℝ) + 1) ^ (1 - η) ≤
        (B * (2 : ℝ) ^ (1 - η')) * (n₀ : ℝ) ^ (1 - η') := by
      calc B * ((n₀ : ℝ) + 1) ^ (1 - η)
          ≤ B * ((2 : ℝ) ^ (1 - η') * (n₀ : ℝ) ^ (1 - η')) := by
            rw [← h3]; exact mul_le_mul_of_nonneg_left (le_trans h1 h2) hB
        _ = (B * (2 : ℝ) ^ (1 - η')) * (n₀ : ℝ) ^ (1 - η') := by ring
    have hL_bound : L ≤ max L 0 * (n₀ : ℝ) ^ (1 - η') := by
      calc L ≤ max L 0 := le_max_left _ _
        _ = max L 0 * 1 := by ring
        _ ≤ max L 0 * (n₀ : ℝ) ^ (1 - η') :=
            mul_le_mul_of_nonneg_left hpow_ge1 (le_max_right _ _)
    dsimp [K]
    linarith
  linarith

/-- `[PROVED]` Uniform domination of sublinear powers by `slightlySubexpExp n + M`:
for every `η > 0` and `B ≥ 0`, there exists `M ≥ 0` such that for all `n : ℕ`,
`B · (n + 1)^{1 - η} ≤ slightlySubexpExp n + M`. -/
theorem exists_const_add_slightlySubexpExp_ge_rpow (η B : ℝ) (hη : 0 < η) (hB : 0 ≤ B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, B * ((n : ℝ) + 1) ^ (1 - η) ≤ slightlySubexpExp n + M := by
  let η' : ℝ := min η (1 / 2)
  have hη'_pos : 0 < η' := lt_min hη (by norm_num)
  have hη'_le_η : η' ≤ η := min_le_left _ _
  have hη'_le_half : η' ≤ 1 / 2 := min_le_right _ _
  let c₀ : ℝ := Real.sqrt η' / (2 : ℝ) ^ (η' / 2)
  have hc₀_pos : 0 < c₀ := div_pos (Real.sqrt_pos.mpr hη'_pos) (Real.rpow_pos_of_pos (by norm_num) _)
  let K : ℝ := B * (2 : ℝ) ^ (1 - η')
  have hK_nn : 0 ≤ K := by positivity
  let X₀ : ℝ := max 2 ((K / c₀ + 1) ^ (2 / η'))
  have hX₀_ge2 : 2 ≤ X₀ := le_max_left _ _
  let M : ℝ := B * (X₀ + 1) ^ (1 - η')
  have hM_nn : 0 ≤ M := by positivity
  refine ⟨M, hM_nn, fun n => ?_⟩
  by_cases hle : (n : ℝ) ≤ X₀
  · have h1 : ((n : ℝ) + 1) ^ (1 - η) ≤ ((n : ℝ) + 1) ^ (1 - η') :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
    have h2 : ((n : ℝ) + 1) ^ (1 - η') ≤ (X₀ + 1) ^ (1 - η') :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    have h3 : B * ((n : ℝ) + 1) ^ (1 - η) ≤ M :=
      mul_le_mul_of_nonneg_left (le_trans h1 h2) hB
    linarith [slightlySubexpExp_nonneg n]
  · push Not at hle
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := le_trans hX₀_ge2 (le_of_lt hle)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hn_gt : (K / c₀ + 1) ^ (2 / η') < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hle
    have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
    have hsqrt_le :
        Real.sqrt (Real.log ((n : ℝ) + 2)) ≤ (2 * (n : ℝ)) ^ (η' / 2) / Real.sqrt η' := by
      have hlog_le : Real.log ((n : ℝ) + 2) ≤ ((n : ℝ) + 2) ^ η' / η' :=
        log_le_rpow_div hn2_pos hη'_pos
      calc Real.sqrt (Real.log ((n : ℝ) + 2))
          ≤ Real.sqrt (((n : ℝ) + 2) ^ η' / η') := Real.sqrt_le_sqrt hlog_le
        _ = Real.sqrt (((n : ℝ) + 2) ^ η') / Real.sqrt η' :=
            Real.sqrt_div (Real.rpow_nonneg (le_of_lt hn2_pos) _) _
        _ = ((n : ℝ) + 2) ^ (η' / 2) / Real.sqrt η' := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hn2_pos)]
            congr 2; ring
        _ ≤ (2 * (n : ℝ)) ^ (η' / 2) / Real.sqrt η' :=
            div_le_div_of_nonneg_right
              (Real.rpow_le_rpow (le_of_lt hn2_pos) (by linarith) (by positivity))
              (Real.sqrt_nonneg _)
    have hlow : c₀ * (n : ℝ) ^ (1 - η' / 2) ≤ slightlySubexpExp n := by
      unfold slightlySubexpExp
      have h1 : (n : ℝ) / ((2 * (n : ℝ)) ^ (η' / 2) / Real.sqrt η') ≤
          (n : ℝ) / Real.sqrt (Real.log ((n : ℝ) + 2)) :=
        div_le_div_of_nonneg_left (le_of_lt hn_pos) (sqrt_log_nat_add_two_pos n) hsqrt_le
      have h2 : (n : ℝ) / ((2 * (n : ℝ)) ^ (η' / 2) / Real.sqrt η') =
          c₀ * (n : ℝ) ^ (1 - η' / 2) := by
        dsimp [c₀]
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hn_pos)]
        have hn_split : (n : ℝ) = (n : ℝ) ^ (1 - η' / 2) * (n : ℝ) ^ (η' / 2) := by
          rw [← Real.rpow_add hn_pos]
          have : 1 - η' / 2 + η' / 2 = 1 := by ring
          rw [this, Real.rpow_one]
        have h2pos : (2 : ℝ) ^ (η' / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)
        have hnpos : (n : ℝ) ^ (η' / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hn_pos _)
        have hsqpos : Real.sqrt η' ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hη'_pos)
        calc (n : ℝ) / ((2 : ℝ) ^ (η' / 2) * (n : ℝ) ^ (η' / 2) / Real.sqrt η')
            = (n : ℝ) ^ (1 - η' / 2) * (n : ℝ) ^ (η' / 2) /
                ((2 : ℝ) ^ (η' / 2) * (n : ℝ) ^ (η' / 2) / Real.sqrt η') := by rw [← hn_split]
          _ = Real.sqrt η' / (2 : ℝ) ^ (η' / 2) * (n : ℝ) ^ (1 - η' / 2) := by field_simp
      linarith
    have hpow_gt : K / c₀ + 1 < (n : ℝ) ^ (η' / 2) := by
      have hpow_eq : ((K / c₀ + 1) ^ (2 / η')) ^ (η' / 2) = K / c₀ + 1 := by
        rw [← Real.rpow_mul (by positivity)]
        have : 2 / η' * (η' / 2) = 1 := by field_simp
        rw [this, Real.rpow_one]
      rw [← hpow_eq]
      exact Real.rpow_lt_rpow (by positivity) hn_gt (by positivity)
    have hKc : K ≤ c₀ * (n : ℝ) ^ (η' / 2) := by
      have h1 : K / c₀ ≤ (n : ℝ) ^ (η' / 2) := by linarith
      have h2 : K ≤ (n : ℝ) ^ (η' / 2) * c₀ := (div_le_iff₀ hc₀_pos).mp h1
      linarith
    have hsplit : (n : ℝ) ^ (η' / 2) * (n : ℝ) ^ (1 - η') = (n : ℝ) ^ (1 - η' / 2) := by
      rw [← Real.rpow_add hn_pos]
      congr 1; ring
    have hB_le : B * ((n : ℝ) + 1) ^ (1 - η) ≤ K * (n : ℝ) ^ (1 - η') := by
      have h1 : ((n : ℝ) + 1) ^ (1 - η) ≤ ((n : ℝ) + 1) ^ (1 - η') :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h2 : ((n : ℝ) + 1) ^ (1 - η') ≤ (2 * (n : ℝ)) ^ (1 - η') :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
      have h3 : (2 * (n : ℝ)) ^ (1 - η') = (2 : ℝ) ^ (1 - η') * (n : ℝ) ^ (1 - η') :=
        Real.mul_rpow (by norm_num) (le_of_lt hn_pos)
      dsimp [K]
      calc B * ((n : ℝ) + 1) ^ (1 - η)
          ≤ B * ((2 : ℝ) ^ (1 - η') * (n : ℝ) ^ (1 - η')) := by
            rw [← h3]; exact mul_le_mul_of_nonneg_left (le_trans h1 h2) hB
        _ = B * (2 : ℝ) ^ (1 - η') * (n : ℝ) ^ (1 - η') := by ring
    have hprod : K * (n : ℝ) ^ (1 - η') ≤ c₀ * (n : ℝ) ^ (1 - η' / 2) := by
      calc K * (n : ℝ) ^ (1 - η')
          ≤ (c₀ * (n : ℝ) ^ (η' / 2)) * (n : ℝ) ^ (1 - η') :=
            mul_le_mul_of_nonneg_right hKc (Real.rpow_nonneg (le_of_lt hn_pos) _)
        _ = c₀ * ((n : ℝ) ^ (η' / 2) * (n : ℝ) ^ (1 - η')) := by ring
        _ = c₀ * (n : ℝ) ^ (1 - η' / 2) := by rw [hsplit]
    linarith

/-- `[PROVED]` Linear scaling preserves the slightly-subexponential exponent up to a constant
factor `2 a` and additive constant `M`. -/
theorem slightlySubexpExp_linear_scale (a : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, slightlySubexpExp (a * n + a) ≤ (2 * (a : ℝ)) * slightlySubexpExp n + M := by
  refine ⟨slightlySubexpExp a, slightlySubexpExp_nonneg a, fun n => ?_⟩
  cases n with
  | zero =>
    simp [slightlySubexpExp]
  | succ m =>
    cases a with
    | zero =>
      simp [slightlySubexpExp]
    | succ a' =>
      unfold slightlySubexpExp
      have hlog_ge : Real.log (((m + 1 : ℕ) : ℝ) + 2) ≤
          Real.log ((((a' + 1) * (m + 1) + (a' + 1) : ℕ) : ℝ) + 2) := by
        apply Real.log_le_log (by positivity)
        have hnat : m + 1 ≤ (a' + 1) * (m + 1) + (a' + 1) := by nlinarith
        have hR : ((m + 1 : ℕ) : ℝ) ≤ (((a' + 1) * (m + 1) + (a' + 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        linarith
      have hsqrt_ge : Real.sqrt (Real.log (((m + 1 : ℕ) : ℝ) + 2)) ≤
          Real.sqrt (Real.log ((((a' + 1) * (m + 1) + (a' + 1) : ℕ) : ℝ) + 2)) :=
        Real.sqrt_le_sqrt hlog_ge
      have hnum_le : ((((a' + 1) * (m + 1) + (a' + 1) : ℕ) : ℝ)) ≤
          (2 * ((a' + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) := by
        have hnat : (a' + 1) * (m + 1) + (a' + 1) ≤ 2 * (a' + 1) * (m + 1) := by nlinarith
        have hR : (((a' + 1) * (m + 1) + (a' + 1) : ℕ) : ℝ) ≤
            ((2 * (a' + 1) * (m + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
        simpa [Nat.cast_mul] using hR
      have hpos := sqrt_log_nat_add_two_pos (m + 1)
      have hdiv : ((((a' + 1) * (m + 1) + (a' + 1) : ℕ) : ℝ)) /
            Real.sqrt (Real.log ((((a' + 1) * (m + 1) + (a' + 1) : ℕ) : ℝ) + 2)) ≤
          (2 * ((a' + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) /
            Real.sqrt (Real.log (((m + 1 : ℕ) : ℝ) + 2))) := by
        calc ((((a' + 1) * (m + 1) + (a' + 1) : ℕ) : ℝ)) /
              Real.sqrt (Real.log ((((a' + 1) * (m + 1) + (a' + 1) : ℕ) : ℝ) + 2))
            ≤ ((((a' + 1) * (m + 1) + (a' + 1) : ℕ) : ℝ)) /
              Real.sqrt (Real.log (((m + 1 : ℕ) : ℝ) + 2)) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos hsqrt_ge
          _ ≤ ((2 * ((a' + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ)) /
              Real.sqrt (Real.log (((m + 1 : ℕ) : ℝ) + 2)) :=
              div_le_div_of_nonneg_right hnum_le (le_of_lt hpos)
          _ = (2 * ((a' + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) /
              Real.sqrt (Real.log (((m + 1 : ℕ) : ℝ) + 2))) := by ring
      have hnn := slightlySubexpExp_nonneg (a' + 1)
      unfold slightlySubexpExp at hnn
      linarith

/-- `[PROVED]` Quadratic variable blowup destroys subexponential savings: `slightlySubexpExp (n^2)`
grows as `Ω(n^{3/2})` and strictly exceeds `α · n + L` for every `α, L : ℝ`. -/
theorem slightlySubexpExp_quadratic_dominates_linear (α L : ℝ) :
    ∃ n : ℕ, α * (n : ℝ) + L < slightlySubexpExp (n ^ 2) := by
  let K : ℝ := max α 0 + max L 0
  have hK_nn : 0 ≤ K := by positivity
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (max 2 ((2 * K + 1) ^ 2))
  have hn_ge2 : (2 : ℝ) ≤ (n₀ : ℝ) := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hn₀)
  have hn_gt : (2 * K + 1) ^ 2 < (n₀ : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn₀
  have hn_pos : (0 : ℝ) < (n₀ : ℝ) := by linarith
  have hn_ge1 : (1 : ℝ) ≤ (n₀ : ℝ) := by linarith
  refine ⟨n₀, ?_⟩
  -- Bound log (n₀^2 + 2) ≤ 4 * n₀ via log x ≤ 2 * x^(1/2).
  have hx_pos : (0 : ℝ) < ((n₀ ^ 2 : ℕ) : ℝ) + 2 := by positivity
  have hlog_le : Real.log (((n₀ ^ 2 : ℕ) : ℝ) + 2) ≤ 4 * (n₀ : ℝ) := by
    have h1 : Real.log (((n₀ ^ 2 : ℕ) : ℝ) + 2) ≤ (((n₀ ^ 2 : ℕ) : ℝ) + 2) ^ (1 / 2 : ℝ) / (1 / 2) :=
      log_le_rpow_div hx_pos (by norm_num)
    have h2 : ((n₀ ^ 2 : ℕ) : ℝ) + 2 ≤ 4 * (n₀ : ℝ) ^ 2 := by
      push_cast
      nlinarith
    have h3 : (((n₀ ^ 2 : ℕ) : ℝ) + 2) ^ (1 / 2 : ℝ) ≤ 2 * (n₀ : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      calc Real.sqrt (((n₀ ^ 2 : ℕ) : ℝ) + 2)
          ≤ Real.sqrt ((2 * (n₀ : ℝ)) ^ 2) := by
            apply Real.sqrt_le_sqrt
            nlinarith
        _ = 2 * (n₀ : ℝ) := Real.sqrt_sq (by linarith)
    linarith
  have hsqrt_le : Real.sqrt (Real.log (((n₀ ^ 2 : ℕ) : ℝ) + 2)) ≤ 2 * Real.sqrt (n₀ : ℝ) := by
    calc Real.sqrt (Real.log (((n₀ ^ 2 : ℕ) : ℝ) + 2))
        ≤ Real.sqrt (4 * (n₀ : ℝ)) := Real.sqrt_le_sqrt hlog_le
      _ = Real.sqrt (2 ^ 2 * (n₀ : ℝ)) := by norm_num
      _ = 2 * Real.sqrt (n₀ : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hlow : (n₀ : ℝ) * Real.sqrt (n₀ : ℝ) / 2 ≤ slightlySubexpExp (n₀ ^ 2) := by
    unfold slightlySubexpExp
    have h1 : ((n₀ ^ 2 : ℕ) : ℝ) / (2 * Real.sqrt (n₀ : ℝ)) ≤
        ((n₀ ^ 2 : ℕ) : ℝ) / Real.sqrt (Real.log (((n₀ ^ 2 : ℕ) : ℝ) + 2)) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (sqrt_log_nat_add_two_pos (n₀ ^ 2)) hsqrt_le
    have hsq_pos : Real.sqrt (n₀ : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_pos)
    have h2 : ((n₀ ^ 2 : ℕ) : ℝ) / (2 * Real.sqrt (n₀ : ℝ)) = (n₀ : ℝ) * Real.sqrt (n₀ : ℝ) / 2 := by
      push_cast
      have hsq : Real.sqrt (n₀ : ℝ) * Real.sqrt (n₀ : ℝ) = (n₀ : ℝ) :=
        Real.mul_self_sqrt (le_of_lt hn_pos)
      field_simp
      nlinarith [hsq]
    linarith
  have hsqrt_gt : 2 * K + 1 < Real.sqrt (n₀ : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * K + 1)]
    exact Real.sqrt_lt_sqrt (by positivity) hn_gt
  have hK_lt : K < Real.sqrt (n₀ : ℝ) / 2 := by linarith
  have hlhs_le : α * (n₀ : ℝ) + L ≤ K * (n₀ : ℝ) := by
    have hα : α * (n₀ : ℝ) ≤ max α 0 * (n₀ : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hn_pos)
    have hL : L ≤ max L 0 * (n₀ : ℝ) := by
      calc L ≤ max L 0 := le_max_left _ _
        _ = max L 0 * 1 := by ring
        _ ≤ max L 0 * (n₀ : ℝ) := mul_le_mul_of_nonneg_left hn_ge1 (le_max_right _ _)
    dsimp [K]
    linarith
  have hstrict : K * (n₀ : ℝ) < (n₀ : ℝ) * Real.sqrt (n₀ : ℝ) / 2 := by
    have := mul_lt_mul_of_pos_right hK_lt hn_pos
    linarith
  linarith

/-- `[PROVED]` For every `C : ℝ`, there exists `L ≥ 0` with `C < 2 ^ L`. -/
theorem exists_two_rpow_gt_const (C : ℝ) : ∃ L : ℝ, 0 ≤ L ∧ C < (2 : ℝ) ^ L := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let L : ℝ := max 0 (C / Real.log 2) + 1
  refine ⟨L, by positivity, ?_⟩
  have hexp : 1 + L * Real.log 2 ≤ Real.exp (L * Real.log 2) := by
    linarith [Real.add_one_le_exp (L * Real.log 2)]
  have h2L : (2 : ℝ) ^ L = Real.exp (L * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  have hC_lt : C < 1 + L * Real.log 2 := by
    have h1 : C / Real.log 2 ≤ max 0 (C / Real.log 2) := le_max_right _ _
    have h2 : C ≤ max 0 (C / Real.log 2) * Real.log 2 := (div_le_iff₀ hlog2).mp h1
    dsimp [L]
    nlinarith
  linarith

end AnalyticLemmas

/-! ## Section 2: Slightly-Subexponential Classes, `WeakETH`, and `UnboundedCNFSETH` -/

section HypothesesAndUnboundedCNF

/-- A `k`-CNF solver runs in slightly-subexponential time
`O(2^{B · n / √(log (n + 2))} · (m + 1)^c)`. -/
def KCNFSolver.RunsInSlightlySubexp {k : ℕ} (S : KCNFSolver k) : Prop :=
  ∃ (C B : ℝ) (c : ℕ), 0 ≤ C ∧ 0 ≤ B ∧ ∀ n m : ℕ,
    (S.time n m : ℝ) ≤ C * (2 : ℝ) ^ (B * slightlySubexpExp n) * ((m : ℝ) + 1) ^ c

/-- Model `𝓜` admits a valid `k`-CNF solver running in slightly-subexponential time
`2^{O(n / √(log (n + 2)))} · poly(m)`. -/
def HasSlightlySubexpKCNF (𝓜 : FineGrainedModel) (k : ℕ) : Prop :=
  ∃ S : KCNFSolver k, 𝓜.validKCNF k S ∧ KCNFSolver.RunsInSlightlySubexp S

/-- A `k`-CNF solver runs in subexponential-power time
`O(2^{B · (n + 1)^{1 - η}} · (m + 1)^c)` for `η > 0`.
(For `0 < η < 1`, `(n + 1)^{1 - η}` and `n^{1 - η}` agree up to the constant factor `2^{1 - η}`
absorbed into `B`.) -/
def KCNFSolver.RunsInSubexpPow {k : ℕ} (S : KCNFSolver k) (η : ℝ) : Prop :=
  0 < η ∧ ∃ (C B : ℝ) (c : ℕ), 0 ≤ C ∧ 0 ≤ B ∧ ∀ n m : ℕ,
    (S.time n m : ℝ) ≤ C * (2 : ℝ) ^ (B * ((n : ℝ) + 1) ^ (1 - η)) * ((m : ℝ) + 1) ^ c

/-- **Weak Exponential Time Hypothesis (`WeakETH`)** in model `𝓜`:
there is no `η > 0` and valid `3`-CNF solver in `𝓜` running in time
`O(2^{B · (n + 1)^{1 - η}} · poly(m))`. -/
def WeakETH (𝓜 : FineGrainedModel) : Prop :=
  ∀ η : ℝ, ∀ S : KCNFSolver 3, 𝓜.validKCNF 3 S → ¬ KCNFSolver.RunsInSubexpPow S η

/-- A `k`-CNF solver runs in polynomial time `O((n + 1)^{c₁} · (m + 1)^{c₂})`. -/
def KCNFSolver.RunsInPoly {k : ℕ} (S : KCNFSolver k) : Prop :=
  ∃ (C : ℝ) (c₁ c₂ : ℕ), 0 ≤ C ∧ ∀ n m : ℕ,
    (S.time n m : ℝ) ≤ C * ((n : ℝ) + 1) ^ c₁ * ((m : ℝ) + 1) ^ c₂

/-! ### Unbounded-Width CNF Formulas, Solvers, and `UnboundedCNFSETH` -/

/-- Explicit bijection `Lit n ≃ Fin n × Bool`. -/
def litEquivProd (n : ℕ) : Lit n ≃ Fin n × Bool where
  toFun ℓ := (ℓ.var, ℓ.pos)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeLit (n : ℕ) : Fintype (Lit n) :=
  Fintype.ofEquiv (Fin n × Bool) (litEquivProd n).symm

/-- `[PROVED]` There are exactly `2 * n` literals over `n` Boolean variables. -/
theorem card_lit (n : ℕ) : Fintype.card (Lit n) = 2 * n := by
  rw [Fintype.card_congr (litEquivProd n), Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- An unbounded-width CNF formula on `n` Boolean variables: a list of clauses of arbitrary width. -/
structure CNF (n : ℕ) where
  clauses : List (Clause n)

/-- Satisfaction of an unbounded-width CNF formula under `α : Fin n → Bool`. -/
def CNF.Sat {n : ℕ} (φ : CNF n) (α : Fin n → Bool) : Prop :=
  ∀ C ∈ φ.clauses, Clause.Sat α C

instance {n : ℕ} (φ : CNF n) (α : Fin n → Bool) : Decidable (φ.Sat α) :=
  inferInstanceAs (Decidable (∀ C ∈ φ.clauses, Clause.Sat α C))

/-- Satisfiability of an unbounded-width CNF formula. -/
def CNF.IsSat {n : ℕ} (φ : CNF n) : Prop :=
  ∃ α : Fin n → Bool, φ.Sat α

instance {n : ℕ} (φ : CNF n) : Decidable φ.IsSat :=
  inferInstanceAs (Decidable (∃ α : Fin n → Bool, φ.Sat α))

/-- Forget the clause-width bound of a `KCNF k n` formula to obtain an unbounded-width `CNF n`. -/
def KCNF.toCNF {k n : ℕ} (φ : KCNF k n) : CNF n :=
  ⟨φ.clauses⟩

/-- `[PROVED]` Embedding `KCNF k n` into `CNF n` preserves satisfiability identically. -/
theorem KCNF.toCNF_isSat_iff {k n : ℕ} (φ : KCNF k n) :
    (KCNF.toCNF φ).IsSat ↔ φ.IsSat :=
  Iff.rfl

/-- Every unbounded-width `CNF n` formula trivially has clause width at most `2 * n`. -/
def CNF.toKCNF {n : ℕ} (φ : CNF n) : KCNF (2 * n) n where
  clauses := φ.clauses
  width_le C _ := by
    calc C.card ≤ Fintype.card (Lit n) := Finset.card_le_univ C
      _ = 2 * n := card_lit n

/-- `[PROVED]` Viewing `CNF n` as `KCNF (2 * n) n` preserves satisfiability identically. -/
theorem CNF.toKCNF_isSat_iff {n : ℕ} (φ : CNF n) :
    φ.toKCNF.IsSat ↔ φ.IsSat :=
  Iff.rfl

/-- A fine-grained solver for unbounded-width CNF-SAT with worst-case time bound `time n m`
on formulas with `n` variables and `m` clauses. -/
structure CNFSolver where
  decide : ∀ {n : ℕ}, CNF n → Bool
  correct : ∀ {n : ℕ} (φ : CNF n), decide φ = true ↔ φ.IsSat
  time : ℕ → ℕ → ℕ

/-- An unbounded-width CNF solver runs in time `O(2^{α n} · (m + 1)^c)`. -/
def CNFSolver.RunsInTime (S : CNFSolver) (α : ℝ) : Prop :=
  ∃ (C : ℝ) (c : ℕ), 0 ≤ C ∧ ∀ n m : ℕ,
    (S.time n m : ℝ) ≤ C * (2 : ℝ) ^ (α * (n : ℝ)) * ((m : ℝ) + 1) ^ c

/-- Restrict an unbounded-width `CNFSolver` to a `k`-CNF solver with identical runtime. -/
def kcnfSolverFromCNF (k : ℕ) (S : CNFSolver) : KCNFSolver k where
  decide φ := S.decide (KCNF.toCNF φ)
  correct φ := S.correct (KCNF.toCNF φ)
  time := S.time

/-- Williams (2005) Split-and-List reduction applied to an unbounded-width CNF formula `φ : CNF n`. -/
def unboundedCnfToOV {n : ℕ} (φ : CNF n) : OVInstance (2 ^ (n - n / 2)) φ.clauses.length :=
  cnfToOV φ.toKCNF

/-- `[PROVED]` **Williams (2005) Unbounded-Width Split-and-List Equivalence**:
an unbounded-width CNF formula `φ` is satisfiable iff `unboundedCnfToOV φ` has an orthogonal pair. -/
theorem unboundedCnfToOV_iff {n : ℕ} (φ : CNF n) :
    φ.IsSat ↔ HasOrthogonalPair (unboundedCnfToOV φ) :=
  cnfToOV_iff φ.toKCNF

/-- Work overhead of `unboundedCnfToOV` on an `n`-variable, `m`-clause CNF formula. -/
def unboundedCnfToOVOverhead (n m : ℕ) : ℕ :=
  cnfToOVOverhead (2 * n) n m

/-- Unbounded-width `CNFSolver` induced from an `OVSolver` via `unboundedCnfToOV`. -/
def cnfSolverFromOV (S : OVSolver) : CNFSolver where
  decide φ := S.decide (unboundedCnfToOV φ)
  correct φ := by
    rw [S.correct (unboundedCnfToOV φ), ← unboundedCnfToOV_iff φ]
  time n m := unboundedCnfToOVOverhead n m + S.time (2 ^ (n - n / 2)) m

/-- Extension of `FineGrainedModel` tracking valid unbounded-width CNF solvers closed under
restriction to `k`-CNF and the Williams (2005) Split-and-List reduction from `OV`. -/
structure UnboundedCNFFineGrainedModel extends FineGrainedModel where
  validCNF : CNFSolver → Prop
  closed_cnfToKCNF : ∀ (k : ℕ) (S : CNFSolver), validCNF S → validKCNF k (kcnfSolverFromCNF k S)
  closed_unboundedCnfToOV : ∀ (S : OVSolver), validOV S → validCNF (cnfSolverFromOV S)

/-- **Unbounded-Width CNF Strong Exponential Time Hypothesis (`UnboundedCNFSETH`)** in `𝓜`:
there is no `δ > 0` and valid unbounded-width CNF solver running in time
`O(2^{(1 - δ) n} · poly(m))`. -/
def UnboundedCNFSETH (𝓜 : UnboundedCNFFineGrainedModel) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ S : CNFSolver, 𝓜.validCNF S → ¬ S.RunsInTime (1 - δ)

/-- `[PROVED]` Bounded-width `SETH` implies `UnboundedCNFSETH`. -/
theorem seth_implies_unboundedCNFSETH (𝓜 : UnboundedCNFFineGrainedModel)
    (hseth : SETH 𝓜.toFineGrainedModel) :
    UnboundedCNFSETH 𝓜 := by
  intro δ hδ S hvalid hruns
  obtain ⟨k, _, hno⟩ := hseth δ hδ
  exact hno (kcnfSolverFromCNF k S) (𝓜.closed_cnfToKCNF k S hvalid) hruns

/-- `[PROVED]` **Williams (2005) Unbounded-Width Exponent Transfer**:
an OV solver running in `O(N^{2 - δ} · poly(d))` time for `0 < δ ≤ 1` yields an unbounded-width
CNF solver running in `O(2^{(1 - δ / 4) n} · poly(m))` time. -/
theorem cnfSolverFromOV_runsInTime {S : OVSolver} {δ : ℝ}
    (hδ_le : δ ≤ 1) (hS : S.RunsInSubquad δ) :
    (cnfSolverFromOV S).RunsInTime (1 - δ / 4) := by
  obtain ⟨hδ_pos, C, c, hC_nn, htime⟩ := hS
  obtain ⟨C₁, hC₁_nn, hpoly⟩ := poly_le_const_mul_two_rpow_linear 1 (δ / 4) (by linarith)
  refine ⟨8 * C₁ + 2 * C, max c 1, by positivity, ?_⟩
  intro n m
  set n₂ : ℕ := n - n / 2
  set N : ℕ := 2 ^ n₂
  have hN_ge1 : 1 ≤ N := Nat.one_le_two_pow
  have hN_ge1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
  have hm1_ge1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith
  have h2d_nn : (0 : ℝ) ≤ 2 - δ := by linarith
  have hhalf_le : 2 ^ (n / 2) ≤ N := Nat.pow_le_pow_right (by omega) (by omega : n / 2 ≤ n₂)
  have hsum_le : ((2 ^ (n / 2) + N : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    have : 2 ^ (n / 2) + N ≤ 2 * N := by omega
    exact_mod_cast this
  have hn2_le : (n₂ : ℝ) ≤ ((n : ℝ) + 1) / 2 := by
    have : 2 * n₂ ≤ n + 1 := by omega
    have hR : (2 : ℝ) * (n₂ : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hN_le_two : (N : ℝ) ≤ 2 * (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ)) := by
    have hN_cast : (N : ℝ) = (2 : ℝ) ^ (n₂ : ℝ) := by simp [N, Real.rpow_natCast]
    rw [hN_cast]
    calc (2 : ℝ) ^ (n₂ : ℝ)
        ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ) + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ)) * (2 : ℝ) ^ (1 : ℝ) := Real.rpow_add (by norm_num) _ _
      _ = 2 * (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ)) := by rw [Real.rpow_one, mul_comm]
  have h2n1_le : (2 * (n : ℝ) + 1) ≤ 2 * C₁ * (2 : ℝ) ^ ((δ / 4) * (n : ℝ)) := by
    have h1 := hpoly n
    simp only [pow_one] at h1
    calc 2 * (n : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by linarith
      _ ≤ 2 * (C₁ * (2 : ℝ) ^ ((δ / 4) * (n : ℝ))) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 2 * C₁ * (2 : ℝ) ^ ((δ / 4) * (n : ℝ)) := by ring
  have hm_le_pow : ((m : ℝ) + 1) ≤ ((m : ℝ) + 1) ^ (max c 1) := by
    simpa [pow_one] using pow_le_pow_right₀ hm1_ge1 (le_max_right c 1)
  have hmc_le_pow : ((m : ℝ) + 1) ^ c ≤ ((m : ℝ) + 1) ^ (max c 1) :=
    pow_le_pow_right₀ hm1_ge1 (le_max_left c 1)
  have hov_le :
      (unboundedCnfToOVOverhead n m : ℝ) ≤
        8 * C₁ * (2 : ℝ) ^ ((1 - δ / 4) * (n : ℝ)) * ((m : ℝ) + 1) ^ (max c 1) := by
    simp only [unboundedCnfToOVOverhead, cnfToOVOverhead, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat]
    have hcast : ((2 ^ (n / 2) : ℕ) : ℝ) + (N : ℝ) ≤ 4 * (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ)) := by
      have h0 : ((2 ^ (n / 2) : ℕ) : ℝ) + (N : ℝ) ≤ 2 * (N : ℝ) := by
        simpa [Nat.cast_add] using hsum_le
      linarith
    have hexp_le : (1 / 2 : ℝ) * (n : ℝ) + (δ / 4) * (n : ℝ) ≤ (1 - δ / 4) * (n : ℝ) := by
      have hn_nn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    have hpow_comb :
        (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ)) * (2 : ℝ) ^ ((δ / 4) * (n : ℝ)) ≤
          (2 : ℝ) ^ ((1 - δ / 4) * (n : ℝ)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
    calc (((2 ^ (n / 2) : ℕ) : ℝ) + (N : ℝ)) * ((m : ℝ) + 1) * (2 * (n : ℝ) + 1)
        ≤ (4 * (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ))) * ((m : ℝ) + 1) ^ (max c 1) *
            (2 * C₁ * (2 : ℝ) ^ ((δ / 4) * (n : ℝ))) := by gcongr
      _ = 8 * C₁ * ((2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ)) * (2 : ℝ) ^ ((δ / 4) * (n : ℝ))) *
            ((m : ℝ) + 1) ^ (max c 1) := by ring
      _ ≤ 8 * C₁ * (2 : ℝ) ^ ((1 - δ / 4) * (n : ℝ)) * ((m : ℝ) + 1) ^ (max c 1) := by gcongr
  have hNrpow_le : (N : ℝ) ^ (2 - δ) ≤ 2 * (2 : ℝ) ^ ((1 - δ / 4) * (n : ℝ)) := by
    have hN_cast : (N : ℝ) = (2 : ℝ) ^ (n₂ : ℝ) := by simp [N, Real.rpow_natCast]
    have hexp_le : (n₂ : ℝ) * (2 - δ) ≤ (1 - δ / 4) * (n : ℝ) + 1 := by
      have h1 : (n₂ : ℝ) * (2 - δ) ≤ (((n : ℝ) + 1) / 2) * (2 - δ) :=
        mul_le_mul_of_nonneg_right hn2_le h2d_nn
      have hn_nn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    rw [hN_cast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    calc (2 : ℝ) ^ ((n₂ : ℝ) * (2 - δ))
        ≤ (2 : ℝ) ^ ((1 - δ / 4) * (n : ℝ) + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = (2 : ℝ) ^ ((1 - δ / 4) * (n : ℝ)) * (2 : ℝ) ^ (1 : ℝ) := Real.rpow_add (by norm_num) _ _
      _ = 2 * (2 : ℝ) ^ ((1 - δ / 4) * (n : ℝ)) := by rw [Real.rpow_one, mul_comm]
  have hS_le :
      (S.time N m : ℝ) ≤
        2 * C * (2 : ℝ) ^ ((1 - δ / 4) * (n : ℝ)) * ((m : ℝ) + 1) ^ (max c 1) := by
    calc (S.time N m : ℝ)
        ≤ C * (N : ℝ) ^ (2 - δ) * ((m : ℝ) + 1) ^ c := htime N m hN_ge1
      _ ≤ C * (2 * (2 : ℝ) ^ ((1 - δ / 4) * (n : ℝ))) * ((m : ℝ) + 1) ^ (max c 1) := by gcongr
      _ = 2 * C * (2 : ℝ) ^ ((1 - δ / 4) * (n : ℝ)) * ((m : ℝ) + 1) ^ (max c 1) := by ring
  change ((unboundedCnfToOVOverhead n m + S.time N m : ℕ) : ℝ) ≤ _
  rw [Nat.cast_add]
  linarith

/-- `[PROVED]` `[CONDITIONAL]` **Williams (2005) `UnboundedCNFSETH → OVH` Quadratic Lower Bound**:
unbounded-width CNF-SETH suffices to imply `OVH` even when bounded-width `SETH` fails. -/
theorem unboundedCNFSETH_implies_ovh (𝓜 : UnboundedCNFFineGrainedModel)
    (hcnf : UnboundedCNFSETH 𝓜) :
    OVH 𝓜.toFineGrainedModel := by
  intro δ S hvalid hsub
  set δ' : ℝ := min δ 1
  have hδ'_pos : 0 < δ' := lt_min hsub.1 zero_lt_one
  have hδ'_le1 : δ' ≤ 1 := min_le_right δ 1
  have hδ'_le : δ' ≤ δ := min_le_left δ 1
  have hsub' : S.RunsInSubquad δ' := by
    obtain ⟨_, C, c, hC_nn, htime⟩ := hsub
    refine ⟨hδ'_pos, C, c, hC_nn, fun N d hN => ?_⟩
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    calc (S.time N d : ℝ)
        ≤ C * (N : ℝ) ^ (2 - δ) * ((d : ℝ) + 1) ^ c := htime N d hN
      _ ≤ C * (N : ℝ) ^ (2 - δ') * ((d : ℝ) + 1) ^ c := by gcongr
  exact hcnf (δ' / 4) (by linarith) (cnfSolverFromOV S)
    (𝓜.closed_unboundedCnfToOV S hvalid)
    (cnfSolverFromOV_runsInTime hδ'_le1 hsub')

/-- `[PROVED]` `[CONDITIONAL]` `UnboundedCNFSETH` implies sparse Diameter 2 vs. 3 quadratic
hardness even without bounded-width `SETH`. -/
theorem unboundedCNFSETH_implies_diameter_lb (𝓜 : UnboundedCNFFineGrainedModel)
    (hcnf : UnboundedCNFSETH 𝓜) :
    Diameter2vs3LB 𝓜.toFineGrainedModel :=
  ovh_implies_diameter_lb 𝓜.toFineGrainedModel (unboundedCNFSETH_implies_ovh 𝓜 hcnf)

end HypothesesAndUnboundedCNF

/-! ## Section 3: Exact Separation of `ETH` vs. `WeakETH` and `OVH` (`[PROVED]`) -/

section Separation

/-- `[PROVED]` Any `k`-CNF solver running in `O(2^{B · (n + 1)^{1 - η}} · poly(m))` (`η > 0`)
runs in `O(2^{δ n} · poly(m))` for every `δ > 0`. -/
theorem KCNFSolver.RunsInSubexpPow.runsInTime {k : ℕ} {S : KCNFSolver k} {η : ℝ}
    (hS : KCNFSolver.RunsInSubexpPow S η) (δ : ℝ) (hδ : 0 < δ) :
    S.RunsInTime δ := by
  obtain ⟨hη, C, B, c, hC_nn, hB_nn, htime⟩ := hS
  obtain ⟨M, _, hdom⟩ := exists_linear_dominates_rpow_lt_one B δ η hB_nn hδ hη
  refine ⟨C * (2 : ℝ) ^ M, c, by positivity, fun n m => ?_⟩
  have h1 : (2 : ℝ) ^ (B * ((n : ℝ) + 1) ^ (1 - η)) ≤
      (2 : ℝ) ^ M * (2 : ℝ) ^ (δ * (n : ℝ)) := by
    rw [mul_comm ((2 : ℝ) ^ M), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (hdom n)
  calc (S.time n m : ℝ)
      ≤ C * (2 : ℝ) ^ (B * ((n : ℝ) + 1) ^ (1 - η)) * ((m : ℝ) + 1) ^ c := htime n m
    _ ≤ C * ((2 : ℝ) ^ M * (2 : ℝ) ^ (δ * (n : ℝ))) * ((m : ℝ) + 1) ^ c := by gcongr
    _ = C * (2 : ℝ) ^ M * (2 : ℝ) ^ (δ * (n : ℝ)) * ((m : ℝ) + 1) ^ c := by ring

/-- `[PROVED]` Classical `ETH` implies `WeakETH`. -/
theorem eth_implies_weakETH (𝓜 : FineGrainedModel) (h : ETH 𝓜) : WeakETH 𝓜 := by
  obtain ⟨δ, hδ, hno⟩ := h
  intro η S hvalid hsub
  exact hno S hvalid (KCNFSolver.RunsInSubexpPow.runsInTime hsub δ hδ)

/-- `[PROVED]` Any `k`-CNF solver running in slightly-subexponential time
`2^{O(n / √(log (n + 2)))} · poly(m)` runs in `O(2^{δ n} · poly(m))` for every `δ > 0`. -/
theorem KCNFSolver.RunsInSlightlySubexp.runsInTime {k : ℕ} {S : KCNFSolver k}
    (hS : KCNFSolver.RunsInSlightlySubexp S) (δ : ℝ) (hδ : 0 < δ) :
    S.RunsInTime δ := by
  obtain ⟨C, B, c, hC_nn, hB_nn, htime⟩ := hS
  obtain ⟨M, _, hdom⟩ := exists_linear_dominates_slightlySubexpExp B δ hB_nn hδ
  refine ⟨C * (2 : ℝ) ^ M, c, by positivity, fun n m => ?_⟩
  have h1 : (2 : ℝ) ^ (B * slightlySubexpExp n) ≤
      (2 : ℝ) ^ M * (2 : ℝ) ^ (δ * (n : ℝ)) := by
    rw [mul_comm ((2 : ℝ) ^ M), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (hdom n)
  calc (S.time n m : ℝ)
      ≤ C * (2 : ℝ) ^ (B * slightlySubexpExp n) * ((m : ℝ) + 1) ^ c := htime n m
    _ ≤ C * ((2 : ℝ) ^ M * (2 : ℝ) ^ (δ * (n : ℝ))) * ((m : ℝ) + 1) ^ c := by gcongr
    _ = C * (2 : ℝ) ^ M * (2 : ℝ) ^ (δ * (n : ℝ)) * ((m : ℝ) + 1) ^ c := by ring

/-- `[PROVED]` Any `2^{O(n / √(log (n + 2)))} · poly(m)` `3`-CNF solver refutes classical `ETH`. -/
theorem slightlySubexp_refutes_eth (𝓜 : FineGrainedModel) (h : HasSlightlySubexpKCNF 𝓜 3) :
    ¬ ETH 𝓜 := by
  rintro ⟨δ, hδ, hno⟩
  obtain ⟨S, hvalid, hsub⟩ := h
  exact hno S hvalid (KCNFSolver.RunsInSlightlySubexp.runsInTime hsub δ hδ)

/-- `[PROVED]` A family of `2^{O(n / √(log (n + 2)))} · poly(m)` solvers for every fixed clause
width `k ≥ 1` refutes bounded-width `SETH`. -/
theorem allFixedWidth_slightlySubexp_refutes_seth (𝓜 : FineGrainedModel)
    (h : ∀ k : ℕ, 1 ≤ k → HasSlightlySubexpKCNF 𝓜 k) :
    ¬ SETH 𝓜 := by
  intro hseth
  obtain ⟨k, hk, hno⟩ := hseth (1 / 2) (by norm_num)
  obtain ⟨S, hvalid, hsub⟩ := h k hk
  have hhalf : S.RunsInTime (1 - 1 / 2) := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    exact KCNFSolver.RunsInSlightlySubexp.runsInTime hsub (1 / 2) (by norm_num)
  exact hno S hvalid hhalf

/-- `[PROVED]` Every polynomial-time `k`-CNF solver runs in subexponential-power time with
`η = 1 / 2`. -/
theorem KCNFSolver.RunsInPoly.runsInSubexpPow {k : ℕ} {S : KCNFSolver k}
    (hS : KCNFSolver.RunsInPoly S) :
    KCNFSolver.RunsInSubexpPow S (1 / 2) := by
  obtain ⟨C, c₁, c₂, hC_nn, htime⟩ := hS
  obtain ⟨C₁, hC₁_nn, hpoly⟩ := poly_le_const_mul_two_rpow_alpha c₁ (1 / 2) (by norm_num)
  refine ⟨by norm_num, C * C₁, 1, c₂, by positivity, by norm_num, fun n m => ?_⟩
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1, one_mul]
  calc (S.time n m : ℝ)
      ≤ C * ((n : ℝ) + 1) ^ c₁ * ((m : ℝ) + 1) ^ c₂ := htime n m
    _ ≤ C * (C₁ * (2 : ℝ) ^ (((n : ℝ) + 1) ^ (1 / 2 : ℝ))) * ((m : ℝ) + 1) ^ c₂ := by gcongr; exact hpoly n
    _ = C * C₁ * (2 : ℝ) ^ (((n : ℝ) + 1) ^ (1 / 2 : ℝ)) * ((m : ℝ) + 1) ^ c₂ := by ring

/-- `[PROVED]` `[CONDITIONAL]` **`weakETH_implies_no_poly_3sat`**:
`WeakETH 𝓜` rules out polynomial-time `3`-CNF solvers (`P ≠ NP` in the model survives `¬ ETH`). -/
theorem weakETH_implies_no_poly_3sat (𝓜 : FineGrainedModel) (hw : WeakETH 𝓜) :
    ∀ S : KCNFSolver 3, 𝓜.validKCNF 3 S → ¬ KCNFSolver.RunsInPoly S := by
  intro S hvalid hpoly
  exact hw (1 / 2) S hvalid (KCNFSolver.RunsInPoly.runsInSubexpPow hpoly)

/-! ### Concrete Separating Models: `postETHModel` & `postETHUnboundedModel` -/

instance instDecidableKCNFIsSat {k n : ℕ} (φ : KCNF k n) : Decidable φ.IsSat :=
  inferInstanceAs (Decidable (∃ α : Fin n → Bool, φ.Sat α))

/-- Exact `k`-CNF solver with worst-case runtime `slightlySubexpTime n = ⌈2^{n / √(log (n + 2))}⌉`. -/
noncomputable def slightlySubexpKCNFSolver (k : ℕ) : KCNFSolver k where
  decide φ := decide φ.IsSat
  correct _ := decide_eq_true_iff
  time n _ := slightlySubexpTime n

/-- `[PROVED]` `slightlySubexpKCNFSolver k` runs in slightly-subexponential time. -/
theorem slightlySubexpKCNFSolver_runsInSlightlySubexp (k : ℕ) :
    KCNFSolver.RunsInSlightlySubexp (slightlySubexpKCNFSolver k) := by
  refine ⟨2, 1, 0, by norm_num, by norm_num, fun n m => ?_⟩
  simp only [slightlySubexpKCNFSolver, one_mul, pow_zero, mul_one]
  exact slightlySubexpTime_le_two_mul n

/-- Concrete post-ETH `FineGrainedModel` in which every fixed-width `k`-CNF solver is allowed down
to `slightlySubexpTime n = ⌈2^{n / √(log (n + 2))}⌉`, while OV requires `≥ N^2` and sparse
Diameter 2 vs. 3 requires `≥ M^2`. -/
def postETHModel : FineGrainedModel where
  validKCNF _ S := ∀ n m : ℕ, slightlySubexpTime n ≤ S.time n m
  validOV S := ∀ N d : ℕ, 1 ≤ N → N ^ 2 ≤ S.time N d
  validDiam S := ∀ v M : ℕ, 1 ≤ M → M ^ 2 ≤ S.time v M
  closed_cnfToOV k S hS n m := by
    have hN : 1 ≤ 2 ^ (n - n / 2) := Nat.one_le_two_pow
    have h1 : (2 ^ (n - n / 2)) ^ 2 ≤ S.time (2 ^ (n - n / 2)) m := hS (2 ^ (n - n / 2)) m hN
    have h2 : 2 ^ n ≤ (2 ^ (n - n / 2)) ^ 2 := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega : n ≤ (n - n / 2) * 2)
    have h3 : slightlySubexpTime n ≤ 2 ^ n := slightlySubexpTime_le_two_pow n
    change slightlySubexpTime n ≤ cnfToOVOverhead k n m + S.time (2 ^ (n - n / 2)) m
    omega
  closed_ovToDiam S hS N d _ := by
    have hM_ge1 : 1 ≤ ovDiamEdgeBound N d := by simp [ovDiamEdgeBound]
    have hN_le_M : N ≤ ovDiamEdgeBound N d := by simp [ovDiamEdgeBound]; omega
    have hsq : N ^ 2 ≤ (ovDiamEdgeBound N d) ^ 2 := Nat.pow_le_pow_left hN_le_M 2
    have h1 := hS (2 * N + d + 2) (ovDiamEdgeBound N d) hM_ge1
    change N ^ 2 ≤ ovDiamEdgeBound N d + S.time (2 * N + d + 2) (ovDiamEdgeBound N d)
    omega

/-- Lift of `postETHModel` to `UnboundedCNFFineGrainedModel` where unbounded-width CNF solvers
still require time `≥ 2^n`, cleanly separating bounded-width `SETH` from `UnboundedCNFSETH`. -/
def postETHUnboundedModel : UnboundedCNFFineGrainedModel where
  toFineGrainedModel := postETHModel
  validCNF S := ∀ n m : ℕ, 2 ^ n ≤ S.time n m
  closed_cnfToKCNF _ S hS n m :=
    le_trans (slightlySubexpTime_le_two_pow n) (hS n m)
  closed_unboundedCnfToOV S hS n m := by
    have hN : 1 ≤ 2 ^ (n - n / 2) := Nat.one_le_two_pow
    have h1 : (2 ^ (n - n / 2)) ^ 2 ≤ S.time (2 ^ (n - n / 2)) m := hS (2 ^ (n - n / 2)) m hN
    have h2 : 2 ^ n ≤ (2 ^ (n - n / 2)) ^ 2 := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega : n ≤ (n - n / 2) * 2)
    change 2 ^ n ≤ unboundedCnfToOVOverhead n m + S.time (2 ^ (n - n / 2)) m
    omega

/-- `[PROVED]` Witness 1: `postETHModel` admits a slightly-subexponential `k`-CNF solver for every
fixed width `k`. -/
theorem postETHModel_hasSlightlySubexp (k : ℕ) : HasSlightlySubexpKCNF postETHModel k :=
  ⟨slightlySubexpKCNFSolver k, fun _ _ => le_rfl, slightlySubexpKCNFSolver_runsInSlightlySubexp k⟩

/-- `[PROVED]` Witness 2: classical `ETH` fails in `postETHModel`. -/
theorem postETHModel_refutes_eth : ¬ ETH postETHModel :=
  slightlySubexp_refutes_eth postETHModel (postETHModel_hasSlightlySubexp 3)

/-- `[PROVED]` Bounded-width `SETH` also fails in `postETHModel`. -/
theorem postETHModel_refutes_seth : ¬ SETH postETHModel :=
  allFixedWidth_slightlySubexp_refutes_seth postETHModel
    (fun k _ => postETHModel_hasSlightlySubexp k)

/-- `[PROVED]` Witness 3: `WeakETH` **still holds** in `postETHModel`, proving that `WeakETH` is
strictly weaker than `ETH` and survives `2^{O(n / √(log (n + 2)))}` `3`-SAT algorithms. -/
theorem postETHModel_satisfies_weakETH : WeakETH postETHModel := by
  intro η S hvalid hsub
  obtain ⟨hη, C, B, c, _, hB_nn, htime⟩ := hsub
  obtain ⟨L, _, hC_lt⟩ := exists_two_rpow_gt_const C
  obtain ⟨n, hn⟩ := slightlySubexpExp_dominates_rpow η B L hη hB_nn
  have hlow : (2 : ℝ) ^ slightlySubexpExp n ≤ (S.time n 0 : ℝ) :=
    le_trans (two_rpow_slightlySubexpExp_le n) (by exact_mod_cast hvalid n 0)
  have hup := htime n 0
  simp only [Nat.cast_zero, zero_add, one_pow, mul_one] at hup
  have hstrict : C * (2 : ℝ) ^ (B * ((n : ℝ) + 1) ^ (1 - η)) < (2 : ℝ) ^ slightlySubexpExp n := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (B * ((n : ℝ) + 1) ^ (1 - η)) :=
      Real.rpow_pos_of_pos (by norm_num) _
    calc C * (2 : ℝ) ^ (B * ((n : ℝ) + 1) ^ (1 - η))
        < (2 : ℝ) ^ L * (2 : ℝ) ^ (B * ((n : ℝ) + 1) ^ (1 - η)) :=
          mul_lt_mul_of_pos_right hC_lt hpos
      _ = (2 : ℝ) ^ (B * ((n : ℝ) + 1) ^ (1 - η) + L) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_comm]
      _ < (2 : ℝ) ^ slightlySubexpExp n :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hn
  linarith

/-- `[PROVED]` `UnboundedCNFSETH` **still holds** in `postETHUnboundedModel`, separating
bounded-width `SETH` from `UnboundedCNFSETH`. -/
theorem postETHUnboundedModel_satisfies_unboundedCNFSETH :
    UnboundedCNFSETH postETHUnboundedModel := by
  intro δ hδ S hvalid hruns
  obtain ⟨C, c, _, hbound⟩ := hruns
  obtain ⟨L, _, hC_lt⟩ := exists_two_rpow_gt_const C
  obtain ⟨n, hn⟩ := exists_nat_gt (L / δ)
  have hδn : L < δ * (n : ℝ) := by
    have := (div_lt_iff₀ hδ).mp hn
    linarith
  have h1 : ((2 ^ n : ℕ) : ℝ) ≤ (S.time n 0 : ℝ) := by exact_mod_cast hvalid n 0
  have h2 := hbound n 0
  simp only [Nat.cast_zero, zero_add, one_pow, mul_one] at h2
  have h3 : (2 : ℝ) ^ (n : ℝ) ≤ C * (2 : ℝ) ^ ((1 - δ) * (n : ℝ)) := by
    have hcast : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ (n : ℝ) := by simp [Real.rpow_natCast]
    linarith
  have hstrict : C * (2 : ℝ) ^ ((1 - δ) * (n : ℝ)) < (2 : ℝ) ^ (n : ℝ) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ ((1 - δ) * (n : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    calc C * (2 : ℝ) ^ ((1 - δ) * (n : ℝ))
        < (2 : ℝ) ^ L * (2 : ℝ) ^ ((1 - δ) * (n : ℝ)) := mul_lt_mul_of_pos_right hC_lt hpos
      _ = (2 : ℝ) ^ (L + (1 - δ) * (n : ℝ)) := by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      _ < (2 : ℝ) ^ (n : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  linarith

/-- `[PROVED]` Witness 4: `OVH` **still holds** in `postETHModel` (inherited directly from
`UnboundedCNFSETH` via Williams's unbounded-width reduction), proving that `¬ ETH` and `¬ SETH`
do **not** refute `OVH`. -/
theorem postETHModel_satisfies_ovh : OVH postETHModel :=
  unboundedCNFSETH_implies_ovh postETHUnboundedModel postETHUnboundedModel_satisfies_unboundedCNFSETH

/-- `[PROVED]` **Headline Separation Witness (`not_eth_and_weakETH_and_ovh_satisfiable`)**:
there exists a reduction-closed `FineGrainedModel` in which a slightly-subexponential `3`-CNF
solver refutes `ETH` and `SETH`, while `WeakETH`, `OVH`, and `Diameter2vs3LB` all remain true. -/
theorem not_eth_and_weakETH_and_ovh_satisfiable :
    ∃ 𝓜 : FineGrainedModel,
      HasSlightlySubexpKCNF 𝓜 3 ∧
      ¬ ETH 𝓜 ∧
      ¬ SETH 𝓜 ∧
      WeakETH 𝓜 ∧
      OVH 𝓜 ∧
      Diameter2vs3LB 𝓜 :=
  ⟨postETHModel,
    postETHModel_hasSlightlySubexp 3,
    postETHModel_refutes_eth,
    postETHModel_refutes_seth,
    postETHModel_satisfies_weakETH,
    postETHModel_satisfies_ovh,
    ovh_implies_diameter_lb postETHModel postETHModel_satisfies_ovh⟩

/-- `[PROVED]` **Unbounded-Width Separation Witness**:
`¬ ETH`, `¬ SETH`, `WeakETH`, `UnboundedCNFSETH`, and `OVH` are simultaneously satisfiable. -/
theorem not_seth_and_unboundedCNFSETH_satisfiable :
    ∃ 𝓜 : UnboundedCNFFineGrainedModel,
      ¬ ETH 𝓜.toFineGrainedModel ∧
      ¬ SETH 𝓜.toFineGrainedModel ∧
      WeakETH 𝓜.toFineGrainedModel ∧
      UnboundedCNFSETH 𝓜 ∧
      OVH 𝓜.toFineGrainedModel :=
  ⟨postETHUnboundedModel,
    postETHModel_refutes_eth,
    postETHModel_refutes_seth,
    postETHModel_satisfies_weakETH,
    postETHUnboundedModel_satisfies_unboundedCNFSETH,
    postETHModel_satisfies_ovh⟩

end Separation

/-! ## Section 4: Surviving Conditional Lower Bounds under `WeakETH` & `OVH` -/

section SurvivingLowerBounds

/-- `[PROVED]` `[CONDITIONAL]` **`ovh_surviving_diameter_lb`**:
bridge to `FineGrainedComplexity.ovh_implies_diameter_lb` showing sparse Graph Diameter 2 vs. 3
quadratic hardness depends only on `OVH` (not on `ETH` or bounded-width `SETH`). -/
theorem ovh_surviving_diameter_lb (𝓜 : FineGrainedModel) (hovh : OVH 𝓜) :
    Diameter2vs3LB 𝓜 :=
  ovh_implies_diameter_lb 𝓜 hovh

/-- `[PROVED]` Graph Diameter 2 vs. 3 quadratic hardness survives in `postETHModel` alongside
`¬ ETH`. -/
theorem postETHModel_surviving_diameter_lb :
    ¬ ETH postETHModel ∧ Diameter2vs3LB postETHModel :=
  ⟨postETHModel_refutes_eth, ovh_surviving_diameter_lb postETHModel postETHModel_satisfies_ovh⟩

/-! ### Surviving Parameterized Lower Bounds for `k`-Dominating Set under `WeakETH` -/

/-- Deduplicate the clause list of a `k`-CNF formula while preserving clause width and
satisfiability. -/
def dedupKCNF {k n : ℕ} (φ : KCNF k n) : KCNF k n where
  clauses := φ.clauses.dedup
  width_le C hC := φ.width_le C (List.mem_dedup.mp hC)

/-- `[PROVED]` Clause deduplication preserves satisfiability identically. -/
theorem dedupKCNF_isSat_iff {k n : ℕ} (φ : KCNF k n) :
    (dedupKCNF φ).IsSat ↔ φ.IsSat := by
  constructor
  · rintro ⟨α, hα⟩
    exact ⟨α, fun C hC => hα C (List.mem_dedup.mpr hC)⟩
  · rintro ⟨α, hα⟩
    exact ⟨α, fun C hC => hα C (List.mem_dedup.mp hC)⟩

/-- `[PROVED]` A deduplicated `3`-CNF formula on `n` variables has at most `(2 * n + 1) ^ 3`
clauses. -/
theorem dedupKCNF_length_le_cube {n : ℕ} (φ : KCNF 3 n) :
    (dedupKCNF φ).clauses.length ≤ (2 * n + 1) ^ 3 := by
  let U : Finset (Clause n) :=
    (Finset.powersetCard 0 (Finset.univ : Finset (Lit n))) ∪
    (Finset.powersetCard 1 (Finset.univ : Finset (Lit n))) ∪
    (Finset.powersetCard 2 (Finset.univ : Finset (Lit n))) ∪
    (Finset.powersetCard 3 (Finset.univ : Finset (Lit n)))
  have hsub : (dedupKCNF φ).clauses.toFinset ⊆ U := by
    intro C hC
    rw [List.mem_toFinset] at hC
    have hcard : C.card ≤ 3 := (dedupKCNF φ).width_le C hC
    have hmem : ∀ j, C.card = j → C ∈ Finset.powersetCard j (Finset.univ : Finset (Lit n)) :=
      fun j hj => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ C, hj⟩
    simp only [U, Finset.mem_union]
    have hcases : C.card = 0 ∨ C.card = 1 ∨ C.card = 2 ∨ C.card = 3 := by omega
    rcases hcases with h0 | h1 | h2 | h3
    · exact Or.inl (Or.inl (Or.inl (hmem 0 h0)))
    · exact Or.inl (Or.inl (Or.inr (hmem 1 h1)))
    · exact Or.inl (Or.inr (hmem 2 h2))
    · exact Or.inr (hmem 3 h3)
  have hnodup : (dedupKCNF φ).clauses.Nodup := List.nodup_dedup φ.clauses
  have hlen : (dedupKCNF φ).clauses.length = (dedupKCNF φ).clauses.toFinset.card :=
    (List.toFinset_card_of_nodup hnodup).symm
  have hcard_U : U.card ≤
      Nat.choose (2 * n) 0 + Nat.choose (2 * n) 1 +
      Nat.choose (2 * n) 2 + Nat.choose (2 * n) 3 := by
    have hu1 := Finset.card_union_le
      ((Finset.powersetCard 0 (Finset.univ : Finset (Lit n))) ∪
       (Finset.powersetCard 1 (Finset.univ : Finset (Lit n))) ∪
       (Finset.powersetCard 2 (Finset.univ : Finset (Lit n))))
      (Finset.powersetCard 3 (Finset.univ : Finset (Lit n)))
    have hu2 := Finset.card_union_le
      ((Finset.powersetCard 0 (Finset.univ : Finset (Lit n))) ∪
       (Finset.powersetCard 1 (Finset.univ : Finset (Lit n))))
      (Finset.powersetCard 2 (Finset.univ : Finset (Lit n)))
    have hu3 := Finset.card_union_le
      (Finset.powersetCard 0 (Finset.univ : Finset (Lit n)))
      (Finset.powersetCard 1 (Finset.univ : Finset (Lit n)))
    have hpc : ∀ j, (Finset.powersetCard j (Finset.univ : Finset (Lit n))).card =
        Nat.choose (2 * n) j := by
      intro j
      rw [Finset.card_powersetCard, Finset.card_univ, card_lit]
    rw [hpc 3] at hu1
    rw [hpc 2] at hu2
    rw [hpc 0, hpc 1] at hu3
    dsimp [U]
    omega
  have hchoose_le_pow : ∀ r, Nat.choose (2 * n) r ≤ (2 * n) ^ r := by
    intro r
    have h1 : r.factorial * Nat.choose (2 * n) r = (2 * n).descFactorial r :=
      (Nat.descFactorial_eq_factorial_mul_choose (2 * n) r).symm
    have h2 : (2 * n).descFactorial r ≤ (2 * n) ^ r := Nat.descFactorial_le_pow (2 * n) r
    have hfac : 1 ≤ r.factorial := Nat.factorial_pos r
    nlinarith
  have hc0 : Nat.choose (2 * n) 0 = 1 := Nat.choose_zero_right _
  have hc1 : Nat.choose (2 * n) 1 = 2 * n := Nat.choose_one_right _
  have hc2 : Nat.choose (2 * n) 2 ≤ (2 * n) ^ 2 := hchoose_le_pow 2
  have hc3 : Nat.choose (2 * n) 3 ≤ (2 * n) ^ 3 := hchoose_le_pow 3
  have hsum_le : 1 + 2 * n + (2 * n) ^ 2 + (2 * n) ^ 3 ≤ (2 * n + 1) ^ 3 := by
    nlinarith
  have h1 : (dedupKCNF φ).clauses.toFinset.card ≤ U.card := Finset.card_le_card hsub
  omega

/-- `3`-CNF solver induced from a `DomSetSolver` via `satToDomGraph` using a dynamic parameter
schedule `sched : ℕ → ℕ` (`∀ n, 1 ≤ sched n`). -/
def kcnf3SolverFromDomSetDynamic (sched : ℕ → ℕ) (hsched : ∀ n, 1 ≤ sched n)
    (D : DomSetSolver) : KCNFSolver 3 where
  decide {n} φ := D.decide (satToDomGraph φ (sched n)) (sched n)
  correct {n} φ := (D.correct (satToDomGraph φ (sched n)) (sched n)).trans
    (satToDomSet_iff φ (sched n) (hsched n)).symm
  time n m := satToDomOverhead (sched n) n m + D.time (satToDomSize (sched n) n m) (sched n)

/-- `3`-CNF solver induced from a `DomSetSolver` by first deduplicating clauses (bounding `m' ≤ (2n + 1)^3`)
and then invoking `satToDomGraph` with dynamic parameter schedule `sched n`. The declared worst-case
time takes the exact maximum over all possible deduplicated clause counts `m' ≤ (2n + 1)^3`,
avoiding any unstated monotonicity assumption on `D.time`. -/
def kcnf3SolverFromDomSetDedupDynamic (sched : ℕ → ℕ) (hsched : ∀ n, 1 ≤ sched n)
    (D : DomSetSolver) : KCNFSolver 3 where
  decide {n} φ := D.decide (satToDomGraph (dedupKCNF φ) (sched n)) (sched n)
  correct {n} φ :=
    (D.correct (satToDomGraph (dedupKCNF φ) (sched n)) (sched n)).trans
      ((satToDomSet_iff (dedupKCNF φ) (sched n) (hsched n)).symm.trans (dedupKCNF_isSat_iff φ))
  time n m :=
    (m + 1) ^ 2 +
    satToDomOverhead (sched n) n ((2 * n + 1) ^ 3) +
    (Finset.range ((2 * n + 1) ^ 3 + 1)).sup
      (fun m' => D.time (satToDomSize (sched n) n m') (sched n))

/-- Closure of a `DomSetFineGrainedModel` under dynamic-schedule `3`-SAT → `k`-Dominating Set
reductions (both raw and clause-deduplicated). -/
def ClosedUnderDynamicDomSet (𝓜 : DomSetFineGrainedModel) : Prop :=
  (∀ (sched : ℕ → ℕ) (hsched : ∀ n, 1 ≤ sched n) (D : DomSetSolver),
    𝓜.validDomSet D → 𝓜.validKCNF 3 (kcnf3SolverFromDomSetDynamic sched hsched D)) ∧
  (∀ (sched : ℕ → ℕ) (hsched : ∀ n, 1 ≤ sched n) (D : DomSetSolver),
    𝓜.validDomSet D → 𝓜.validKCNF 3 (kcnf3SolverFromDomSetDedupDynamic sched hsched D))

/-- A `DomSetSolver` runs in polynomial-exponential FPT time
`O(2^{B · (k + 1)^d} · (N + 1)^c)` for some constant degree `d : ℕ`. -/
def DomSetSolver.RunsInPolyExpFPT (S : DomSetSolver) : Prop :=
  ∃ (C B : ℝ) (d c : ℕ), 0 ≤ C ∧ 0 ≤ B ∧ ∀ N k : ℕ,
    (S.time N k : ℝ) ≤ C * (2 : ℝ) ^ (B * ((k : ℝ) + 1) ^ d) * ((N : ℝ) + 1) ^ c

/-- A `DomSetSolver` runs in subexponential-in-`k` FPT time
`O(2^{B · (k + 1)^{1 - η}} · (N + 1)^c)` for `η > 0`. -/
def DomSetSolver.RunsInSubexpFPT (S : DomSetSolver) (η : ℝ) : Prop :=
  0 < η ∧ ∃ (C B : ℝ) (c : ℕ), 0 ≤ C ∧ 0 ≤ B ∧ ∀ N k : ℕ,
    (S.time N k : ℝ) ≤ C * (2 : ℝ) ^ (B * ((k : ℝ) + 1) ^ (1 - η)) * ((N : ℝ) + 1) ^ c

/-- A `DomSetSolver` beats the `N^{Ω(k)}` brute-force barrier by a polynomial factor in `k`,
running in time `O(2^{B₁ · (k + 1)} · (N + 1)^{B₂ · (k + 1)^{1 - γ}})` for `γ > 0`. -/
def DomSetSolver.RunsInSubexpPowK (S : DomSetSolver) (γ : ℝ) : Prop :=
  0 < γ ∧ ∃ (C B₁ B₂ : ℝ), 0 ≤ C ∧ 0 ≤ B₁ ∧ 0 ≤ B₂ ∧ ∀ N k : ℕ, 1 ≤ k →
    (S.time N k : ℝ) ≤
      C * (2 : ℝ) ^ (B₁ * ((k : ℝ) + 1)) * ((N : ℝ) + 1) ^ (B₂ * ((k : ℝ) + 1) ^ (1 - γ))

private lemma satToDomSize_add_one_le_poly (k n m : ℕ) (hk : 1 ≤ k) :
    ((satToDomSize k n m : ℝ) + 1) ≤
      (2 * (k : ℝ) + (k : ℝ) * ((k : ℝ) + 1) + 1) *
        (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) * ((m : ℝ) + 1) := by
  have hb : (blockWidth n k : ℝ) ≤ (n : ℝ) / (k : ℝ) + 1 := blockWidth_le_div_add_one n k hk
  have h2b : ((2 ^ blockWidth n k : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) := by
    calc ((2 ^ blockWidth n k : ℕ) : ℝ)
        = (2 : ℝ) ^ (blockWidth n k : ℝ) := by simp [Real.rpow_natCast]
      _ ≤ (2 : ℝ) ^ ((n : ℝ) / (k : ℝ) + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hb
      _ = (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) * (2 : ℝ) ^ (1 : ℝ) := Real.rpow_add (by norm_num) _ _
      _ = 2 * (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) := by rw [Real.rpow_one]; ring
  have h2pos : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) :=
    Real.one_le_rpow (by norm_num) (div_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg k))
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith
  simp only [satToDomSize, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  have ht1 : (k : ℝ) * ((2 ^ blockWidth n k : ℕ) : ℝ) ≤
      2 * (k : ℝ) * (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) * ((m : ℝ) + 1) := by
    calc (k : ℝ) * ((2 ^ blockWidth n k : ℕ) : ℝ)
        ≤ (k : ℝ) * (2 * (2 : ℝ) ^ ((n : ℝ) / (k : ℝ))) :=
          mul_le_mul_of_nonneg_left h2b (Nat.cast_nonneg k)
      _ = 2 * (k : ℝ) * (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) * 1 := by ring
      _ ≤ 2 * (k : ℝ) * (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) * ((m : ℝ) + 1) := by gcongr
  have ht2 : (k : ℝ) * ((k : ℝ) + 1) ≤
      (k : ℝ) * ((k : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) * ((m : ℝ) + 1) := by
    calc (k : ℝ) * ((k : ℝ) + 1)
        = (k : ℝ) * ((k : ℝ) + 1) * 1 * 1 := by ring
      _ ≤ (k : ℝ) * ((k : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) * ((m : ℝ) + 1) := by gcongr
  have ht3 : (m : ℝ) + 1 ≤ 1 * (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) * ((m : ℝ) + 1) := by
    calc (m : ℝ) + 1 = 1 * 1 * ((m : ℝ) + 1) := by ring
      _ ≤ 1 * (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) * ((m : ℝ) + 1) := by gcongr
  linarith

/-- `[PROVED]` `[CONDITIONAL]` **`weakETH_implies_no_polyexp_fpt_domSet`**:
Even when classical `ETH` fails, `WeakETH` over any dynamically-closed `DomSetFineGrainedModel`
rules out every Dominating Set solver running in time `2^{O(k^d)} · (N + 1)^c` (for any fixed
degree `d : ℕ`). -/
theorem weakETH_implies_no_polyexp_fpt_domSet (𝓜 : DomSetFineGrainedModel)
    (hdyn : ClosedUnderDynamicDomSet 𝓜)
    (hw : WeakETH 𝓜.toFineGrainedModel) :
    ∀ D : DomSetSolver, 𝓜.validDomSet D → ¬ DomSetSolver.RunsInPolyExpFPT D := by
  intro D hvalid hpfpt
  obtain ⟨C, B, d, c, hC_nn, hB_nn, hbound⟩ := hpfpt
  let d' : ℕ := max d 1
  let α : ℝ := 1 / ((d' : ℝ) + 1)
  have hd'_ge1 : 1 ≤ d' := le_max_right d 1
  have hα_pos : 0 < α := by positivity
  have hα_lt1 : α < 1 := by
    dsimp [α]
    rw [div_lt_one (by positivity : (0 : ℝ) < (d' : ℝ) + 1)]
    have : (1 : ℝ) ≤ (d' : ℝ) := by exact_mod_cast hd'_ge1
    linarith
  let sched : ℕ → ℕ := fun n => max 1 (Nat.ceil (((n : ℝ) + 1) ^ α))
  have hsched : ∀ n, 1 ≤ sched n := fun n => le_max_left _ _
  let p : ℕ := max c 2
  obtain ⟨Cpoly, hCpoly_nn, hpoly⟩ := poly_le_const_mul_two_rpow_alpha (2 * p) (1 - α) (by linarith)
  have hruns : KCNFSolver.RunsInSubexpPow (kcnf3SolverFromDomSetDynamic sched hsched D) α := by
    let Ctot : ℝ := (1 + C) * (16 : ℝ) ^ p * Cpoly
    let Btot : ℝ := B * (3 : ℝ) ^ d' + (p : ℝ) + 1
    refine ⟨hα_pos, Ctot, Btot, p, by positivity, by positivity, fun n m => ?_⟩
    set k : ℕ := sched n
    have hk : 1 ≤ k := hsched n
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
    set x : ℝ := (n : ℝ) + 1
    have hx_ge1 : 1 ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hx_pos : 0 < x := by linarith
    have hxα_ge1 : 1 ≤ x ^ α := Real.one_le_rpow hx_ge1 (le_of_lt hα_pos)
    have hk_ge_xα : x ^ α ≤ (k : ℝ) := by
      calc x ^ α ≤ (Nat.ceil (x ^ α) : ℝ) := Nat.le_ceil _
        _ ≤ (k : ℝ) := by exact_mod_cast le_max_right 1 _
    have hk_le : (k : ℝ) ≤ 2 * x ^ α := by
      have hceil : (Nat.ceil (x ^ α) : ℝ) < x ^ α + 1 := Nat.ceil_lt_add_one (by positivity)
      have hmax : (k : ℝ) = max 1 (Nat.ceil (x ^ α) : ℝ) := by
        dsimp [k, sched]
        rw [Nat.cast_max, Nat.cast_one]
      rw [hmax]
      exact max_le (by linarith) (by linarith)
    have hk1_le : (k : ℝ) + 1 ≤ 3 * x ^ α := by linarith
    have hk_le_2x : (k : ℝ) ≤ 2 * x := by
      have : x ^ α ≤ x := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx_ge1 (le_of_lt hα_lt1)
      linarith
    have hnk_le : (n : ℝ) / (k : ℝ) ≤ x ^ (1 - α) := by
      rw [div_le_iff₀ hk_pos]
      calc (n : ℝ) ≤ x := by linarith
        _ = x ^ (1 - α) * x ^ α := by
            rw [← Real.rpow_add hx_pos]
            have : 1 - α + α = 1 := by ring
            rw [this, Real.rpow_one]
        _ ≤ x ^ (1 - α) * (k : ℝ) :=
            mul_le_mul_of_nonneg_left hk_ge_xα (Real.rpow_nonneg (le_of_lt hx_pos) _)
    -- Bound (k + 1)^d ≤ 3^{d'} * x^{1 - α}.
    have hkd_le : ((k : ℝ) + 1) ^ d ≤ (3 : ℝ) ^ d' * x ^ (1 - α) := by
      have h1 : ((k : ℝ) + 1) ^ d ≤ ((k : ℝ) + 1) ^ d' :=
        pow_le_pow_right₀ (by linarith) (le_max_left d 1)
      have h2 : ((k : ℝ) + 1) ^ d' ≤ (3 * x ^ α) ^ d' :=
        pow_le_pow_left₀ (by positivity) hk1_le d'
      have h3 : (3 * x ^ α) ^ d' = (3 : ℝ) ^ d' * x ^ (1 - α) := by
        rw [mul_pow, ← Real.rpow_natCast (x ^ α) d', ← Real.rpow_mul (le_of_lt hx_pos)]
        congr 2
        dsimp [α]
        field_simp
        ring
      linarith
    -- Bound N + 1 ≤ 16 * x^2 * 2^(x^(1-α)) * (m + 1).
    have hA_le : 2 * (k : ℝ) + (k : ℝ) * ((k : ℝ) + 1) + 1 ≤ 16 * x ^ 2 := by
      have hx1 : (1 : ℝ) ≤ x ^ 2 := by nlinarith
      nlinarith
    have hN_le : ((satToDomSize k n m : ℝ) + 1) ≤
        16 * x ^ 2 * (2 : ℝ) ^ (x ^ (1 - α)) * ((m : ℝ) + 1) := by
      have h0 := satToDomSize_add_one_le_poly k n m hk
      have h2le : (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) ≤ (2 : ℝ) ^ (x ^ (1 - α)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hnk_le
      calc ((satToDomSize k n m : ℝ) + 1)
          ≤ (2 * (k : ℝ) + (k : ℝ) * ((k : ℝ) + 1) + 1) *
              (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) * ((m : ℝ) + 1) := h0
        _ ≤ (16 * x ^ 2) * (2 : ℝ) ^ (x ^ (1 - α)) * ((m : ℝ) + 1) := by gcongr
    have hN_ge1 : (1 : ℝ) ≤ (satToDomSize k n m : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) (satToDomSize k n m)]
    have hNp_le : ((satToDomSize k n m : ℝ) + 1) ^ p ≤
        (16 : ℝ) ^ p * Cpoly * (2 : ℝ) ^ (((p : ℝ) + 1) * x ^ (1 - α)) * ((m : ℝ) + 1) ^ p := by
      have h1 := pow_le_pow_left₀ (by linarith) hN_le p
      rw [mul_pow, mul_pow, mul_pow, ← pow_mul] at h1
      have h2 : ((2 : ℝ) ^ (x ^ (1 - α))) ^ p = (2 : ℝ) ^ ((p : ℝ) * x ^ (1 - α)) := by
        rw [← Real.rpow_natCast _ p, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; ring
      have h3 : x ^ (2 * p) ≤ Cpoly * (2 : ℝ) ^ (x ^ (1 - α)) := hpoly n
      have hcomb : (2 : ℝ) ^ (x ^ (1 - α)) * (2 : ℝ) ^ ((p : ℝ) * x ^ (1 - α)) =
          (2 : ℝ) ^ (((p : ℝ) + 1) * x ^ (1 - α)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      rw [h2] at h1
      calc ((satToDomSize k n m : ℝ) + 1) ^ p
          ≤ (16 : ℝ) ^ p * x ^ (2 * p) * (2 : ℝ) ^ ((p : ℝ) * x ^ (1 - α)) * ((m : ℝ) + 1) ^ p := h1
        _ ≤ (16 : ℝ) ^ p * (Cpoly * (2 : ℝ) ^ (x ^ (1 - α))) *
              (2 : ℝ) ^ ((p : ℝ) * x ^ (1 - α)) * ((m : ℝ) + 1) ^ p := by gcongr
        _ = (16 : ℝ) ^ p * Cpoly *
              ((2 : ℝ) ^ (x ^ (1 - α)) * (2 : ℝ) ^ ((p : ℝ) * x ^ (1 - α))) *
              ((m : ℝ) + 1) ^ p := by ring
        _ = (16 : ℝ) ^ p * Cpoly * (2 : ℝ) ^ (((p : ℝ) + 1) * x ^ (1 - α)) *
              ((m : ℝ) + 1) ^ p := by rw [hcomb]
    have hov_le : (satToDomOverhead k n m : ℝ) ≤ ((satToDomSize k n m : ℝ) + 1) ^ p := by
      have : (satToDomOverhead k n m : ℝ) = ((satToDomSize k n m : ℝ) + 1) ^ 2 := by
        simp [satToDomOverhead]
      rw [this]
      exact pow_le_pow_right₀ hN_ge1 (le_max_right c 2)
    have hD_le : (D.time (satToDomSize k n m) k : ℝ) ≤
        C * (2 : ℝ) ^ (B * (3 : ℝ) ^ d' * x ^ (1 - α)) * ((satToDomSize k n m : ℝ) + 1) ^ p := by
      have h1 := hbound (satToDomSize k n m) k
      have h2 : (2 : ℝ) ^ (B * ((k : ℝ) + 1) ^ d) ≤ (2 : ℝ) ^ (B * (3 : ℝ) ^ d' * x ^ (1 - α)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [hkd_le])
      have h3 : ((satToDomSize k n m : ℝ) + 1) ^ c ≤ ((satToDomSize k n m : ℝ) + 1) ^ p :=
        pow_le_pow_right₀ hN_ge1 (le_max_left c 2)
      calc (D.time (satToDomSize k n m) k : ℝ)
          ≤ C * (2 : ℝ) ^ (B * ((k : ℝ) + 1) ^ d) * ((satToDomSize k n m : ℝ) + 1) ^ c := h1
        _ ≤ C * (2 : ℝ) ^ (B * (3 : ℝ) ^ d' * x ^ (1 - α)) * ((satToDomSize k n m : ℝ) + 1) ^ p := by
            gcongr
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (B * (3 : ℝ) ^ d' * x ^ (1 - α)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have hsum_exp :
        (2 : ℝ) ^ (B * (3 : ℝ) ^ d' * x ^ (1 - α)) * (2 : ℝ) ^ (((p : ℝ) + 1) * x ^ (1 - α)) =
          (2 : ℝ) ^ (Btot * x ^ (1 - α)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; dsimp [Btot]; ring
    change ((satToDomOverhead k n m + D.time (satToDomSize k n m) k : ℕ) : ℝ) ≤ _
    rw [Nat.cast_add]
    calc (satToDomOverhead k n m : ℝ) + (D.time (satToDomSize k n m) k : ℝ)
        ≤ ((satToDomSize k n m : ℝ) + 1) ^ p +
            C * (2 : ℝ) ^ (B * (3 : ℝ) ^ d' * x ^ (1 - α)) *
              ((satToDomSize k n m : ℝ) + 1) ^ p := add_le_add hov_le hD_le
      _ ≤ (1 : ℝ) * (2 : ℝ) ^ (B * (3 : ℝ) ^ d' * x ^ (1 - α)) * ((satToDomSize k n m : ℝ) + 1) ^ p +
            C * (2 : ℝ) ^ (B * (3 : ℝ) ^ d' * x ^ (1 - α)) *
              ((satToDomSize k n m : ℝ) + 1) ^ p := by
            have hstep : ((satToDomSize k n m : ℝ) + 1) ^ p ≤
                1 * (2 : ℝ) ^ (B * (3 : ℝ) ^ d' * x ^ (1 - α)) * ((satToDomSize k n m : ℝ) + 1) ^ p := by
              calc ((satToDomSize k n m : ℝ) + 1) ^ p
                  = 1 * 1 * ((satToDomSize k n m : ℝ) + 1) ^ p := by ring
                _ ≤ 1 * (2 : ℝ) ^ (B * (3 : ℝ) ^ d' * x ^ (1 - α)) *
                      ((satToDomSize k n m : ℝ) + 1) ^ p := by gcongr
            linarith
      _ = (1 + C) * (2 : ℝ) ^ (B * (3 : ℝ) ^ d' * x ^ (1 - α)) *
            ((satToDomSize k n m : ℝ) + 1) ^ p := by ring
      _ ≤ (1 + C) * (2 : ℝ) ^ (B * (3 : ℝ) ^ d' * x ^ (1 - α)) *
            ((16 : ℝ) ^ p * Cpoly * (2 : ℝ) ^ (((p : ℝ) + 1) * x ^ (1 - α)) *
              ((m : ℝ) + 1) ^ p) := by gcongr
      _ = Ctot * ((2 : ℝ) ^ (B * (3 : ℝ) ^ d' * x ^ (1 - α)) *
            (2 : ℝ) ^ (((p : ℝ) + 1) * x ^ (1 - α))) * ((m : ℝ) + 1) ^ p := by
            dsimp [Ctot]; ring
      _ = Ctot * (2 : ℝ) ^ (Btot * x ^ (1 - α)) * ((m : ℝ) + 1) ^ p := by rw [hsum_exp]
  exact hw α (kcnf3SolverFromDomSetDynamic sched hsched D) (hdyn.1 sched hsched D hvalid) hruns

/-- `[PROVED]` `[CONDITIONAL]` **`weakETH_implies_no_fpt_domSet_subexp_poly`**:
Even when classical `ETH` fails, `WeakETH` rules out any `k`-Dominating Set solver running in time
`O(2^{B · (k + 1)^{1 - η}} · (N + 1)^c)` for any `η > 0`. -/
theorem weakETH_implies_no_fpt_domSet_subexp_poly (𝓜 : DomSetFineGrainedModel)
    (hdyn : ClosedUnderDynamicDomSet 𝓜)
    (hw : WeakETH 𝓜.toFineGrainedModel) :
    ∀ η : ℝ, ∀ D : DomSetSolver, 𝓜.validDomSet D → ¬ DomSetSolver.RunsInSubexpFPT D η := by
  intro η D hvalid hsub
  obtain ⟨hη, C, B, c, hC_nn, hB_nn, hbound⟩ := hsub
  apply weakETH_implies_no_polyexp_fpt_domSet 𝓜 hdyn hw D hvalid
  refine ⟨C, B, 1, c, hC_nn, hB_nn, fun N k => ?_⟩
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hexp : ((k : ℝ) + 1) ^ (1 - η) ≤ ((k : ℝ) + 1) ^ (1 : ℕ) := by
    rw [pow_one]
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hk1 (by linarith : 1 - η ≤ 1)
  have h2 : (2 : ℝ) ^ (B * ((k : ℝ) + 1) ^ (1 - η)) ≤ (2 : ℝ) ^ (B * ((k : ℝ) + 1) ^ (1 : ℕ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hexp hB_nn)
  calc (D.time N k : ℝ)
      ≤ C * (2 : ℝ) ^ (B * ((k : ℝ) + 1) ^ (1 - η)) * ((N : ℝ) + 1) ^ c := hbound N k
    _ ≤ C * (2 : ℝ) ^ (B * ((k : ℝ) + 1) ^ (1 : ℕ)) * ((N : ℝ) + 1) ^ c := by gcongr

private noncomputable def sqrtSched (n : ℕ) : ℕ :=
  max 1 (Nat.ceil (((n : ℝ) + 1) ^ (1 / 2 : ℝ)))

private lemma sqrtSched_ge_one (n : ℕ) : 1 ≤ sqrtSched n :=
  le_max_left _ _

private lemma sqrtSched_bounds (n : ℕ) :
    (sqrtSched n : ℝ) ≤ 2 * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) ∧
    (sqrtSched n : ℝ) + 1 ≤ 3 * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) ∧
    (n : ℝ) / (sqrtSched n : ℝ) ≤ ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by
  set x : ℝ := (n : ℝ) + 1
  have hx_ge1 : 1 ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hx_pos : 0 < x := by linarith
  have hx_half_ge1 : 1 ≤ x ^ (1 / 2 : ℝ) := Real.one_le_rpow hx_ge1 (by norm_num)
  have hk_pos : (0 : ℝ) < (sqrtSched n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (sqrtSched_ge_one n))
  have hk_ge : x ^ (1 / 2 : ℝ) ≤ (sqrtSched n : ℝ) := by
    calc x ^ (1 / 2 : ℝ) ≤ (Nat.ceil (x ^ (1 / 2 : ℝ)) : ℝ) := Nat.le_ceil _
      _ ≤ (sqrtSched n : ℝ) := by exact_mod_cast le_max_right 1 _
  have hk_le : (sqrtSched n : ℝ) ≤ 2 * x ^ (1 / 2 : ℝ) := by
    have hceil : (Nat.ceil (x ^ (1 / 2 : ℝ)) : ℝ) < x ^ (1 / 2 : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hmax : (sqrtSched n : ℝ) = max 1 (Nat.ceil (x ^ (1 / 2 : ℝ)) : ℝ) := by
      unfold sqrtSched
      rw [Nat.cast_max, Nat.cast_one]
    rw [hmax]
    exact max_le (by linarith) (by linarith)
  have hnk_le : (n : ℝ) / (sqrtSched n : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
    rw [div_le_iff₀ hk_pos]
    calc (n : ℝ) ≤ x := by linarith
      _ = x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hx_pos]; norm_num
      _ ≤ x ^ (1 / 2 : ℝ) * (sqrtSched n : ℝ) :=
          mul_le_mul_of_nonneg_left hk_ge (by positivity)
  exact ⟨hk_le, by linarith, hnk_le⟩

private lemma domSetDedup_size_bounds (n : ℕ) :
    let k := sqrtSched n
    let Mmax := (2 * n + 1) ^ 3
    let x : ℝ := (n : ℝ) + 1
    let Bpoly : ℝ := 5 / (Real.log 2 * (1 / 4 : ℝ))
    ((satToDomSize k n Mmax : ℝ) + 1) ≤ 144 * x ^ 5 * (2 : ℝ) ^ (x ^ (1 / 2 : ℝ)) ∧
    ((satToDomSize k n Mmax : ℝ) + 1) ≤
      (2 : ℝ) ^ (9 + Bpoly * x ^ (1 / 4 : ℝ) + x ^ (1 / 2 : ℝ)) := by
  intro k Mmax x Bpoly
  have hk : 1 ≤ k := sqrtSched_ge_one n
  obtain ⟨hk_le, _, hnk_le⟩ := sqrtSched_bounds n
  have hx_ge1 : 1 ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hx_pos : 0 < x := by linarith
  have hk_le_2x : (k : ℝ) ≤ 2 * x := by
    have h1 : x ^ (1 / 2 : ℝ) ≤ x := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
    linarith
  have hMmax_le : ((Mmax : ℝ) + 1) ≤ 9 * x ^ 3 := by
    have h1 : (2 * (n : ℝ) + 1) ≤ 2 * x := by dsimp [x]; linarith
    have h2 : (2 * (n : ℝ) + 1) ^ 3 ≤ (2 * x) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
    have hx3 : (1 : ℝ) ≤ x ^ 3 := by nlinarith
    have hcast : (Mmax : ℝ) = (2 * (n : ℝ) + 1) ^ 3 := by simp [Mmax]
    rw [hcast]
    nlinarith
  have hA_le : 2 * (k : ℝ) + (k : ℝ) * ((k : ℝ) + 1) + 1 ≤ 16 * x ^ 2 := by
    have hx2 : (1 : ℝ) ≤ x ^ 2 := by nlinarith
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have hNmax_le : ((satToDomSize k n Mmax : ℝ) + 1) ≤
      144 * x ^ 5 * (2 : ℝ) ^ (x ^ (1 / 2 : ℝ)) := by
    have h0 := satToDomSize_add_one_le_poly k n Mmax hk
    have h2le : (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) ≤ (2 : ℝ) ^ (x ^ (1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hnk_le
    calc ((satToDomSize k n Mmax : ℝ) + 1)
        ≤ (2 * (k : ℝ) + (k : ℝ) * ((k : ℝ) + 1) + 1) *
            (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) * ((Mmax : ℝ) + 1) := h0
      _ ≤ (16 * x ^ 2) * (2 : ℝ) ^ (x ^ (1 / 2 : ℝ)) * (9 * x ^ 3) := by gcongr
      _ = 144 * x ^ 5 * (2 : ℝ) ^ (x ^ (1 / 2 : ℝ)) := by ring
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx5_le : x ^ 5 ≤ (2 : ℝ) ^ (Bpoly * x ^ (1 / 4 : ℝ)) := by
    have hlog : Real.log x ≤ x ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) :=
      log_le_rpow_div hx_pos (by norm_num)
    have hmul : 5 * Real.log x ≤ Bpoly * x ^ (1 / 4 : ℝ) * Real.log 2 := by
      dsimp [Bpoly]
      have hne : Real.log 2 ≠ 0 := ne_of_gt hlog2
      have h1 : 5 / (Real.log 2 * (1 / 4 : ℝ)) * x ^ (1 / 4 : ℝ) * Real.log 2 =
          5 * (x ^ (1 / 4 : ℝ) / (1 / 4 : ℝ)) := by field_simp
      rw [h1]
      linarith
    calc x ^ 5 = Real.exp (5 * Real.log x) := by
          rw [← Real.rpow_natCast x 5, Real.rpow_def_of_pos hx_pos, mul_comm]; norm_num
      _ ≤ Real.exp (Bpoly * x ^ (1 / 4 : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hmul
      _ = (2 : ℝ) ^ (Bpoly * x ^ (1 / 4 : ℝ)) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  have h144 : (144 : ℝ) ≤ (2 : ℝ) ^ (9 : ℝ) := by norm_num
  have hNmax_2 : ((satToDomSize k n Mmax : ℝ) + 1) ≤
      (2 : ℝ) ^ (9 + Bpoly * x ^ (1 / 4 : ℝ) + x ^ (1 / 2 : ℝ)) := by
    calc ((satToDomSize k n Mmax : ℝ) + 1)
        ≤ 144 * x ^ 5 * (2 : ℝ) ^ (x ^ (1 / 2 : ℝ)) := hNmax_le
      _ ≤ (2 : ℝ) ^ (9 : ℝ) * (2 : ℝ) ^ (Bpoly * x ^ (1 / 4 : ℝ)) *
            (2 : ℝ) ^ (x ^ (1 / 2 : ℝ)) := by gcongr
      _ = (2 : ℝ) ^ (9 + Bpoly * x ^ (1 / 4 : ℝ) + x ^ (1 / 2 : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact ⟨hNmax_le, hNmax_2⟩

private lemma domSetDedup_sup_bound (D : DomSetSolver) {γ γ' C B₁ B₂ : ℝ}
    (hγ'_pos : 0 < γ') (hγ'_le_γ : γ' ≤ γ) (hγ'_le_half : γ' ≤ 1 / 2)
    (hC_nn : 0 ≤ C) (hB₁_nn : 0 ≤ B₁) (hB₂_nn : 0 ≤ B₂)
    (hbound : ∀ N k : ℕ, 1 ≤ k →
      (D.time N k : ℝ) ≤
        C * (2 : ℝ) ^ (B₁ * ((k : ℝ) + 1)) * ((N : ℝ) + 1) ^ (B₂ * ((k : ℝ) + 1) ^ (1 - γ)))
    (n : ℕ) :
    let Bpoly : ℝ := 5 / (Real.log 2 * (1 / 4 : ℝ))
    let K3 : ℝ := B₂ * (3 : ℝ) ^ (1 - γ')
    let Bmain : ℝ := 3 * B₁ + K3 * (9 + Bpoly + 1) + 3
    (((Finset.range ((2 * n + 1) ^ 3 + 1)).sup
        (fun m' => D.time (satToDomSize (sqrtSched n) n m') (sqrtSched n)) : ℕ) : ℝ) ≤
      C * (2 : ℝ) ^ (Bmain * ((n : ℝ) + 1) ^ (1 - γ' / 2)) := by
  intro Bpoly K3 Bmain
  set k : ℕ := sqrtSched n
  set Mmax : ℕ := (2 * n + 1) ^ 3
  set x : ℝ := (n : ℝ) + 1
  have hk : 1 ≤ k := sqrtSched_ge_one n
  have hx_ge1 : 1 ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hx_pos : 0 < x := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hBpoly_nn : 0 ≤ Bpoly := by positivity
  have hK3_nn : 0 ≤ K3 := by positivity
  obtain ⟨_, hk1_le, _⟩ := sqrtSched_bounds n
  obtain ⟨_, hNmax_2⟩ := domSetDedup_size_bounds n
  have hpow_half : x ^ (1 / 2 : ℝ) ≤ x ^ (1 - γ' / 2) :=
    Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)
  have hpow_1mg : ((k : ℝ) + 1) ^ (1 - γ) ≤ (3 : ℝ) ^ (1 - γ') * x ^ ((1 - γ') / 2) := by
    have h1 : ((k : ℝ) + 1) ^ (1 - γ) ≤ ((k : ℝ) + 1) ^ (1 - γ') :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)
    have h2 : ((k : ℝ) + 1) ^ (1 - γ') ≤ (3 * x ^ (1 / 2 : ℝ)) ^ (1 - γ') :=
      Real.rpow_le_rpow (by positivity) hk1_le (by linarith)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (le_of_lt hx_pos)] at h2
    have h3 : (1 / 2 : ℝ) * (1 - γ') = (1 - γ') / 2 := by ring
    rw [h3] at h2
    exact le_trans h1 h2
  have hprod_exp :
      (9 + Bpoly * x ^ (1 / 4 : ℝ) + x ^ (1 / 2 : ℝ)) * (B₂ * ((k : ℝ) + 1) ^ (1 - γ)) ≤
        K3 * (9 + Bpoly + 1) * x ^ (1 - γ' / 2) := by
    have h1 : B₂ * ((k : ℝ) + 1) ^ (1 - γ) ≤ K3 * x ^ ((1 - γ') / 2) := by
      dsimp [K3]
      calc B₂ * ((k : ℝ) + 1) ^ (1 - γ)
          ≤ B₂ * ((3 : ℝ) ^ (1 - γ') * x ^ ((1 - γ') / 2)) :=
            mul_le_mul_of_nonneg_left hpow_1mg hB₂_nn
        _ = B₂ * (3 : ℝ) ^ (1 - γ') * x ^ ((1 - γ') / 2) := by ring
    have he1 : x ^ ((1 - γ') / 2) ≤ x ^ (1 - γ' / 2) :=
      Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)
    have he2 : x ^ (1 / 4 : ℝ) * x ^ ((1 - γ') / 2) ≤ x ^ (1 - γ' / 2) := by
      rw [← Real.rpow_add hx_pos]
      exact Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)
    have he3 : x ^ (1 / 2 : ℝ) * x ^ ((1 - γ') / 2) = x ^ (1 - γ' / 2) := by
      rw [← Real.rpow_add hx_pos]
      congr 1; ring
    calc (9 + Bpoly * x ^ (1 / 4 : ℝ) + x ^ (1 / 2 : ℝ)) * (B₂ * ((k : ℝ) + 1) ^ (1 - γ))
        ≤ (9 + Bpoly * x ^ (1 / 4 : ℝ) + x ^ (1 / 2 : ℝ)) * (K3 * x ^ ((1 - γ') / 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = K3 * (9 * x ^ ((1 - γ') / 2) + Bpoly * (x ^ (1 / 4 : ℝ) * x ^ ((1 - γ') / 2)) +
            x ^ (1 / 2 : ℝ) * x ^ ((1 - γ') / 2)) := by ring
      _ = K3 * (9 * x ^ ((1 - γ') / 2) + Bpoly * (x ^ (1 / 4 : ℝ) * x ^ ((1 - γ') / 2)) +
            x ^ (1 - γ' / 2)) := by rw [he3]
      _ ≤ K3 * (9 * x ^ (1 - γ' / 2) + Bpoly * x ^ (1 - γ' / 2) + x ^ (1 - γ' / 2)) := by gcongr
      _ = K3 * (9 + Bpoly + 1) * x ^ (1 - γ' / 2) := by ring
  have hne : (Finset.range (Mmax + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  obtain ⟨m₀, hm₀_mem, hm₀_eq⟩ := Finset.exists_mem_eq_sup (Finset.range (Mmax + 1)) hne
    (fun m' => D.time (satToDomSize k n m') k)
  rw [hm₀_eq]
  have hm₀_le : m₀ ≤ Mmax := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₀_mem)
  have hNm₀_le : satToDomSize k n m₀ ≤ satToDomSize k n Mmax := by
    simp only [satToDomSize]; omega
  have hNm₀_R : ((satToDomSize k n m₀ : ℝ) + 1) ≤ ((satToDomSize k n Mmax : ℝ) + 1) := by
    have : (satToDomSize k n m₀ : ℝ) ≤ (satToDomSize k n Mmax : ℝ) := by exact_mod_cast hNm₀_le
    linarith
  have hD2 : ((satToDomSize k n m₀ : ℝ) + 1) ^ (B₂ * ((k : ℝ) + 1) ^ (1 - γ)) ≤
      (2 : ℝ) ^ (K3 * (9 + Bpoly + 1) * x ^ (1 - γ' / 2)) := by
    calc ((satToDomSize k n m₀ : ℝ) + 1) ^ (B₂ * ((k : ℝ) + 1) ^ (1 - γ))
        ≤ ((satToDomSize k n Mmax : ℝ) + 1) ^ (B₂ * ((k : ℝ) + 1) ^ (1 - γ)) :=
          Real.rpow_le_rpow (by positivity) hNm₀_R (by positivity)
      _ ≤ ((2 : ℝ) ^ (9 + Bpoly * x ^ (1 / 4 : ℝ) + x ^ (1 / 2 : ℝ))) ^
            (B₂ * ((k : ℝ) + 1) ^ (1 - γ)) :=
          Real.rpow_le_rpow (by positivity) hNmax_2 (by positivity)
      _ = (2 : ℝ) ^ ((9 + Bpoly * x ^ (1 / 4 : ℝ) + x ^ (1 / 2 : ℝ)) *
            (B₂ * ((k : ℝ) + 1) ^ (1 - γ))) := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ (2 : ℝ) ^ (K3 * (9 + Bpoly + 1) * x ^ (1 - γ' / 2)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hprod_exp
  have hB1_le : B₁ * ((k : ℝ) + 1) ≤ 3 * B₁ * x ^ (1 - γ' / 2) := by
    calc B₁ * ((k : ℝ) + 1) ≤ B₁ * (3 * x ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hk1_le hB₁_nn
      _ = 3 * B₁ * x ^ (1 / 2 : ℝ) := by ring
      _ ≤ 3 * B₁ * x ^ (1 - γ' / 2) := mul_le_mul_of_nonneg_left hpow_half (by positivity)
  have h2B1 : (2 : ℝ) ^ (B₁ * ((k : ℝ) + 1)) ≤ (2 : ℝ) ^ (3 * B₁ * x ^ (1 - γ' / 2)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hB1_le
  have htot_exp :
      3 * B₁ * x ^ (1 - γ' / 2) + K3 * (9 + Bpoly + 1) * x ^ (1 - γ' / 2) ≤
        Bmain * x ^ (1 - γ' / 2) := by
    dsimp [Bmain]
    have : 0 ≤ 3 * x ^ (1 - γ' / 2) := by positivity
    linarith
  have h2tot :
      (2 : ℝ) ^ (3 * B₁ * x ^ (1 - γ' / 2) + K3 * (9 + Bpoly + 1) * x ^ (1 - γ' / 2)) ≤
        (2 : ℝ) ^ (Bmain * x ^ (1 - γ' / 2)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) htot_exp
  calc (D.time (satToDomSize k n m₀) k : ℝ)
      ≤ C * (2 : ℝ) ^ (B₁ * ((k : ℝ) + 1)) *
          ((satToDomSize k n m₀ : ℝ) + 1) ^ (B₂ * ((k : ℝ) + 1) ^ (1 - γ)) :=
        hbound (satToDomSize k n m₀) k hk
    _ ≤ C * (2 : ℝ) ^ (3 * B₁ * x ^ (1 - γ' / 2)) *
          (2 : ℝ) ^ (K3 * (9 + Bpoly + 1) * x ^ (1 - γ' / 2)) := by gcongr
    _ = C * (2 : ℝ) ^ (3 * B₁ * x ^ (1 - γ' / 2) +
          K3 * (9 + Bpoly + 1) * x ^ (1 - γ' / 2)) := by
        rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    _ ≤ C * (2 : ℝ) ^ (Bmain * x ^ (1 - γ' / 2)) := mul_le_mul_of_nonneg_left h2tot hC_nn

/-- `[PROVED]` `[CONDITIONAL]` **`weakETH_implies_domSet_lb`**:
Even when classical `ETH` fails, `WeakETH` over any dynamically-closed `DomSetFineGrainedModel`
still rules out every `k`-Dominating Set algorithm running in time
`O(2^{B₁ · (k + 1)} · (N + 1)^{B₂ · (k + 1)^{1 - γ}})` for any `γ > 0` (showing the `N^{k^{1 - o(1)}}`
lower bound for Dominating Set survives `¬ ETH`). -/
theorem weakETH_implies_domSet_lb (𝓜 : DomSetFineGrainedModel)
    (hdyn : ClosedUnderDynamicDomSet 𝓜)
    (hw : WeakETH 𝓜.toFineGrainedModel) :
    ∀ γ : ℝ, ∀ D : DomSetSolver, 𝓜.validDomSet D → ¬ DomSetSolver.RunsInSubexpPowK D γ := by
  intro γ D hvalid hsub
  obtain ⟨hγ, C, B₁, B₂, hC_nn, hB₁_nn, hB₂_nn, hbound⟩ := hsub
  let γ' : ℝ := min γ (1 / 2)
  have hγ'_pos : 0 < γ' := lt_min hγ (by norm_num)
  have hγ'_le_γ : γ' ≤ γ := min_le_left _ _
  have hγ'_le_half : γ' ≤ 1 / 2 := min_le_right _ _
  obtain ⟨C10, hC10_nn, hpoly10⟩ := poly_le_const_mul_two_rpow_alpha 10 (1 / 2) (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let Bpoly : ℝ := 5 / (Real.log 2 * (1 / 4 : ℝ))
  have hBpoly_nn : 0 ≤ Bpoly := by positivity
  let K3 : ℝ := B₂ * (3 : ℝ) ^ (1 - γ')
  have hK3_nn : 0 ≤ K3 := by positivity
  let Bmain : ℝ := 3 * B₁ + K3 * (9 + Bpoly + 1) + 3
  have hBmain_nn : 0 ≤ Bmain := by positivity
  have hruns : KCNFSolver.RunsInSubexpPow
      (kcnf3SolverFromDomSetDedupDynamic sqrtSched sqrtSched_ge_one D) (γ' / 2) := by
    refine ⟨by positivity, 1 + 20736 * C10 + C, Bmain, 2, by positivity, hBmain_nn, fun n m => ?_⟩
    set x : ℝ := (n : ℝ) + 1
    have hx_ge1 : 1 ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpow_half : x ^ (1 / 2 : ℝ) ≤ x ^ (1 - γ' / 2) :=
      Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)
    have hsup_le := domSetDedup_sup_bound D hγ'_pos hγ'_le_γ hγ'_le_half hC_nn hB₁_nn hB₂_nn hbound n
    have hov_le : (satToDomOverhead (sqrtSched n) n ((2 * n + 1) ^ 3) : ℝ) ≤
        20736 * C10 * (2 : ℝ) ^ (Bmain * x ^ (1 - γ' / 2)) := by
      obtain ⟨hNmax_le, _⟩ := domSetDedup_size_bounds n
      have h1 : (satToDomOverhead (sqrtSched n) n ((2 * n + 1) ^ 3) : ℝ) =
          ((satToDomSize (sqrtSched n) n ((2 * n + 1) ^ 3) : ℝ) + 1) ^ 2 := by
        simp [satToDomOverhead]
      rw [h1]
      have h2 := pow_le_pow_left₀ (by positivity) hNmax_le 2
      rw [mul_pow, mul_pow, ← pow_mul] at h2
      have h2sq : ((2 : ℝ) ^ (x ^ (1 / 2 : ℝ))) ^ 2 = (2 : ℝ) ^ (2 * x ^ (1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; ring
      rw [h2sq] at h2
      have hx10 : x ^ (5 * 2) ≤ C10 * (2 : ℝ) ^ (x ^ (1 / 2 : ℝ)) := hpoly10 n
      have hcomb : (2 : ℝ) ^ (x ^ (1 / 2 : ℝ)) * (2 : ℝ) ^ (2 * x ^ (1 / 2 : ℝ)) =
          (2 : ℝ) ^ (3 * x ^ (1 / 2 : ℝ)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      have h3le : 3 * x ^ (1 / 2 : ℝ) ≤ Bmain * x ^ (1 - γ' / 2) := by
        have h3B : (3 : ℝ) ≤ Bmain := by
          dsimp [Bmain]
          linarith [show 0 ≤ 3 * B₁ + K3 * (9 + Bpoly + 1) by positivity]
        calc 3 * x ^ (1 / 2 : ℝ) ≤ 3 * x ^ (1 - γ' / 2) := mul_le_mul_of_nonneg_left hpow_half (by norm_num)
          _ ≤ Bmain * x ^ (1 - γ' / 2) := mul_le_mul_of_nonneg_right h3B (by positivity)
      have h23 : (2 : ℝ) ^ (3 * x ^ (1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (Bmain * x ^ (1 - γ' / 2)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h3le
      calc ((satToDomSize (sqrtSched n) n ((2 * n + 1) ^ 3) : ℝ) + 1) ^ 2
          ≤ (144 : ℝ) ^ 2 * x ^ (5 * 2) * (2 : ℝ) ^ (2 * x ^ (1 / 2 : ℝ)) := h2
        _ ≤ (144 : ℝ) ^ 2 * (C10 * (2 : ℝ) ^ (x ^ (1 / 2 : ℝ))) *
              (2 : ℝ) ^ (2 * x ^ (1 / 2 : ℝ)) := by gcongr
        _ = 20736 * C10 * ((2 : ℝ) ^ (x ^ (1 / 2 : ℝ)) * (2 : ℝ) ^ (2 * x ^ (1 / 2 : ℝ))) := by ring
        _ = 20736 * C10 * (2 : ℝ) ^ (3 * x ^ (1 / 2 : ℝ)) := by rw [hcomb]
        _ ≤ 20736 * C10 * (2 : ℝ) ^ (Bmain * x ^ (1 - γ' / 2)) :=
            mul_le_mul_of_nonneg_left h23 (by positivity)
    have hM2_ge1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hE_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (Bmain * x ^ (1 - γ' / 2)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have ht1 : (((m + 1) ^ 2 : ℕ) : ℝ) ≤
        1 * (2 : ℝ) ^ (Bmain * x ^ (1 - γ' / 2)) * ((m : ℝ) + 1) ^ 2 := by
      have hcast : (((m + 1) ^ 2 : ℕ) : ℝ) = ((m : ℝ) + 1) ^ 2 := by
        rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      rw [hcast, one_mul]
      have h1 := mul_le_mul_of_nonneg_right hE_ge1 (by linarith : (0 : ℝ) ≤ ((m : ℝ) + 1) ^ 2)
      linarith
    have ht2 : (satToDomOverhead (sqrtSched n) n ((2 * n + 1) ^ 3) : ℝ) ≤
        20736 * C10 * (2 : ℝ) ^ (Bmain * x ^ (1 - γ' / 2)) * ((m : ℝ) + 1) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hM2_ge1
        (show (0 : ℝ) ≤ 20736 * C10 * (2 : ℝ) ^ (Bmain * x ^ (1 - γ' / 2)) by positivity)
      linarith
    have ht3 :
        (((Finset.range ((2 * n + 1) ^ 3 + 1)).sup
            (fun m' => D.time (satToDomSize (sqrtSched n) n m') (sqrtSched n)) : ℕ) : ℝ) ≤
          C * (2 : ℝ) ^ (Bmain * x ^ (1 - γ' / 2)) * ((m : ℝ) + 1) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hM2_ge1
        (show (0 : ℝ) ≤ C * (2 : ℝ) ^ (Bmain * x ^ (1 - γ' / 2)) by positivity)
      linarith [hsup_le]
    change (((m + 1) ^ 2 + satToDomOverhead (sqrtSched n) n ((2 * n + 1) ^ 3) +
      (Finset.range ((2 * n + 1) ^ 3 + 1)).sup
        (fun m' => D.time (satToDomSize (sqrtSched n) n m') (sqrtSched n)) : ℕ) : ℝ) ≤ _
    rw [Nat.cast_add, Nat.cast_add]
    linarith
  exact hw (γ' / 2) (kcnf3SolverFromDomSetDedupDynamic sqrtSched sqrtSched_ge_one D)
    (hdyn.2 sqrtSched sqrtSched_ge_one D hvalid) hruns

/-! ### Concrete `DomSetFineGrainedModel` Witness (`¬ ETH ∧ WeakETH ∧ OVH`) -/

/-- Concrete `DomSetFineGrainedModel` extending `postETHModel` where valid Dominating Set solvers
require time `≥ (N / k) ^ k`. Witnesses that `¬ ETH`, `WeakETH`, `OVH`, and
`ClosedUnderDynamicDomSet` are simultaneously satisfiable. -/
def postETHDomSetModel : DomSetFineGrainedModel where
  toFineGrainedModel := postETHModel
  validDomSet D := ∀ N k : ℕ, 1 ≤ k → (N / k) ^ k ≤ D.time N k
  closed_satToDomSet k hk D hD n m := by
    change slightlySubexpTime n ≤ satToDomOverhead k n m + D.time (satToDomSize k n m) k
    have hdiv : 2 ^ blockWidth n k ≤ satToDomSize k n m / k := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < k)]
      simp only [satToDomSize]
      rw [mul_comm]
      exact Nat.le_add_right _ _
    have h1 : (2 ^ blockWidth n k) ^ k ≤ (satToDomSize k n m / k) ^ k :=
      Nat.pow_le_pow_left hdiv k
    have h2 : 2 ^ n ≤ (2 ^ blockWidth n k) ^ k := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by rw [mul_comm]; exact blockWidth_mul_ge hk)
    have h3 := hD (satToDomSize k n m) k hk
    have h4 := slightlySubexpTime_le_two_pow n
    omega

/-- `[PROVED]` `postETHDomSetModel` is closed under dynamic-schedule `3`-SAT → `k`-Dominating Set
reductions (both raw and clause-deduplicated). -/
theorem postETHDomSetModel_closedDynamic : ClosedUnderDynamicDomSet postETHDomSetModel := by
  constructor
  · intro sched hsched D hD n m
    exact postETHDomSetModel.closed_satToDomSet (sched n) (hsched n) D hD n m
  · intro sched hsched D hD n m
    change slightlySubexpTime n ≤
      (m + 1) ^ 2 +
      satToDomOverhead (sched n) n ((2 * n + 1) ^ 3) +
      (Finset.range ((2 * n + 1) ^ 3 + 1)).sup
        (fun m' => D.time (satToDomSize (sched n) n m') (sched n))
    have hk : 1 ≤ sched n := hsched n
    have h0_mem : 0 ∈ Finset.range ((2 * n + 1) ^ 3 + 1) :=
      Finset.mem_range.mpr (Nat.succ_pos _)
    have hsup_ge : D.time (satToDomSize (sched n) n 0) (sched n) ≤
        (Finset.range ((2 * n + 1) ^ 3 + 1)).sup
          (fun m' => D.time (satToDomSize (sched n) n m') (sched n)) :=
      Finset.le_sup (f := fun m' => D.time (satToDomSize (sched n) n m') (sched n)) h0_mem
    have hdiv : 2 ^ blockWidth n (sched n) ≤ satToDomSize (sched n) n 0 / sched n := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < sched n)]
      simp only [satToDomSize]
      rw [mul_comm]
      exact Nat.le_add_right _ _
    have h1 : (2 ^ blockWidth n (sched n)) ^ sched n ≤
        (satToDomSize (sched n) n 0 / sched n) ^ sched n :=
      Nat.pow_le_pow_left hdiv (sched n)
    have h2 : 2 ^ n ≤ (2 ^ blockWidth n (sched n)) ^ sched n := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by rw [mul_comm]; exact blockWidth_mul_ge hk)
    have h3 := hD (satToDomSize (sched n) n 0) (sched n) hk
    have h4 := slightlySubexpTime_le_two_pow n
    omega

/-- Semantic `DomSetSolver` with declared time `(N / k) ^ k` witnessing non-vacuity of `postETHDomSetModel.validDomSet`. -/
noncomputable def canonicalDomSetSolver : DomSetSolver where
  decide {_N} G _ k := @decide (HasDominatingSet G k) (Classical.dec _)
  correct {_N} _ _ _ := @decide_eq_true_iff _ (Classical.dec _)
  time N k := (N / k) ^ k

/-- `[PROVED]` Witness 5: `postETHDomSetModel` simultaneously refutes `ETH`, satisfies `WeakETH`
and `OVH`, is closed under dynamic Dominating Set schedules, and contains an explicit valid
`DomSetSolver`. -/
theorem postETHDomSetModel_not_eth_and_weakETH :
    ¬ ETH postETHDomSetModel.toFineGrainedModel ∧
    WeakETH postETHDomSetModel.toFineGrainedModel ∧
    OVH postETHDomSetModel.toFineGrainedModel ∧
    ClosedUnderDynamicDomSet postETHDomSetModel ∧
    postETHDomSetModel.validDomSet canonicalDomSetSolver :=
  ⟨postETHModel_refutes_eth,
    postETHModel_satisfies_weakETH,
    postETHModel_satisfies_ovh,
    postETHDomSetModel_closedDynamic,
    fun _ _ _ => le_rfl⟩

/-- `[PROVED]` Concrete instantiation of surviving Dominating Set lower bounds in
`postETHDomSetModel` alongside `¬ ETH`. -/
theorem postETHDomSetModel_surviving_domSet_lb :
    ¬ ETH postETHDomSetModel.toFineGrainedModel ∧
    (∀ η : ℝ, ∀ D : DomSetSolver, postETHDomSetModel.validDomSet D →
      ¬ DomSetSolver.RunsInSubexpFPT D η) ∧
    (∀ γ : ℝ, ∀ D : DomSetSolver, postETHDomSetModel.validDomSet D →
      ¬ DomSetSolver.RunsInSubexpPowK D γ) :=
  ⟨postETHModel_refutes_eth,
    weakETH_implies_no_fpt_domSet_subexp_poly postETHDomSetModel
      postETHDomSetModel_closedDynamic postETHModel_satisfies_weakETH,
    weakETH_implies_domSet_lb postETHDomSetModel
      postETHDomSetModel_closedDynamic postETHModel_satisfies_weakETH⟩

end SurvivingLowerBounds

/-! ## Section 5: Refutation-vs-Unsupported Triage Theorem (`[PROVED]`) -/

section TriageTheorem

/-- An abstract size-parameterized decision problem with instances of size `n : ℕ`. -/
structure SizedProblem where
  Inst : ℕ → Type
  Accept : ∀ {n : ℕ}, Inst n → Prop

/-- A solver for a `SizedProblem` with worst-case time bound `time n` on size-`n` instances. -/
structure ProblemSolver (P : SizedProblem) where
  decide : ∀ {n : ℕ}, P.Inst n → Bool
  correct : ∀ {n : ℕ} (x : P.Inst n), decide x = true ↔ P.Accept x
  time : ℕ → ℕ

/-- `S` runs in exponential time `O(2^{α n})`. -/
def ProblemSolver.RunsInExp {P : SizedProblem} (S : ProblemSolver P) (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, (S.time n : ℝ) ≤ C * (2 : ℝ) ^ (α * (n : ℝ))

/-- `S` runs in slightly-subexponential time `O(2^{B · n / √(log (n + 2))})`. -/
def ProblemSolver.RunsInSlightlySubexp {P : SizedProblem} (S : ProblemSolver P) : Prop :=
  ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ n : ℕ,
    (S.time n : ℝ) ≤ C * (2 : ℝ) ^ (B * slightlySubexpExp n)

/-- `S` runs in subexponential time `2^{o(n)}` (i.e., `O(2^{α n})` for every `α > 0`). -/
def ProblemSolver.RunsInSubexp {P : SizedProblem} (S : ProblemSolver P) : Prop :=
  ∀ α : ℝ, 0 < α → S.RunsInExp α

/-- `[PROVED]` Any slightly-subexponential `ProblemSolver` runs in `2^{o(n)}`, refuting every
`2^{Ω(n)}` lower bound. -/
theorem ProblemSolver.RunsInSlightlySubexp.runsInSubexp {P : SizedProblem} {S : ProblemSolver P}
    (hS : S.RunsInSlightlySubexp) :
    S.RunsInSubexp := by
  intro α hα
  obtain ⟨C, B, hC_nn, hB_nn, htime⟩ := hS
  obtain ⟨M, _, hdom⟩ := exists_linear_dominates_slightlySubexpExp B α hB_nn hα
  refine ⟨C * (2 : ℝ) ^ M, by positivity, fun n => ?_⟩
  have h1 : (2 : ℝ) ^ (B * slightlySubexpExp n) ≤ (2 : ℝ) ^ M * (2 : ℝ) ^ (α * (n : ℝ)) := by
    rw [mul_comm ((2 : ℝ) ^ M), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (hdom n)
  calc (S.time n : ℝ)
      ≤ C * (2 : ℝ) ^ (B * slightlySubexpExp n) := htime n
    _ ≤ C * ((2 : ℝ) ^ M * (2 : ℝ) ^ (α * (n : ℝ))) := mul_le_mul_of_nonneg_left h1 hC_nn
    _ = C * (2 : ℝ) ^ M * (2 : ℝ) ^ (α * (n : ℝ)) := by ring

/-- A size-tracked reduction from `P : SizedProblem` to `k`-CNF SAT mapping size-`n` instances to
formulas on `varBound n` variables with at most `clauseBound n` clauses in time `overhead n`. -/
structure ReductionToKCNF (P : SizedProblem) (k : ℕ) where
  varBound : ℕ → ℕ
  clauseBound : ℕ → ℕ
  reduce : ∀ {n : ℕ}, P.Inst n → KCNF k (varBound n)
  sound : ∀ {n : ℕ} (x : P.Inst n), P.Accept x ↔ (reduce x).IsSat
  clauses_le : ∀ {n : ℕ} (x : P.Inst n), (reduce x).clauses.length ≤ clauseBound n
  overhead : ℕ → ℕ

/-- Induced `ProblemSolver P` built by composing `R : ReductionToKCNF P k` with `S : KCNFSolver k`.
The worst-case time takes the exact maximum over all clause counts `m ≤ R.clauseBound n`. -/
def ProblemSolver.fromReductionToKCNF {P : SizedProblem} {k : ℕ}
    (R : ReductionToKCNF P k) (S : KCNFSolver k) : ProblemSolver P where
  decide x := S.decide (R.reduce x)
  correct x := (S.correct (R.reduce x)).trans (R.sound x).symm
  time n := R.overhead n +
    (Finset.range (R.clauseBound n + 1)).sup (fun m => S.time (R.varBound n) m)

/-- `[PROVED]` **Triage Part A — Linear Variable Blowup Transfers Slightly-Subexponential Algorithms**:
if `P` reduces to fixed-width `k`-CNF with linear variable blowup `varBound n ≤ a * n + a`,
polynomial clause count, and polynomial overhead, then any slightly-subexponential `k`-CNF solver
transfers to a `2^{O(n / √(log (n + 2)))}` (and hence `2^{o(n)}`) solver for `P`, refuting any
`2^{Ω(n)}` lower bound. -/
theorem linear_blowup_inherits_slightlySubexp {P : SizedProblem} {k : ℕ}
    (R : ReductionToKCNF P k) (S : KCNFSolver k)
    (hS : KCNFSolver.RunsInSlightlySubexp S)
    (hlin : ∃ a : ℕ, ∀ n : ℕ, R.varBound n ≤ a * n + a)
    (hclauses : ∃ (D : ℝ) (d : ℕ), 0 ≤ D ∧ ∀ n : ℕ, (R.clauseBound n : ℝ) ≤ D * ((n : ℝ) + 1) ^ d)
    (hov : ∃ (D' : ℝ) (d' : ℕ), 0 ≤ D' ∧ ∀ n : ℕ, (R.overhead n : ℝ) ≤ D' * ((n : ℝ) + 1) ^ d') :
    (ProblemSolver.fromReductionToKCNF R S).RunsInSlightlySubexp ∧
    (ProblemSolver.fromReductionToKCNF R S).RunsInSubexp := by
  obtain ⟨C, B, c, hC_nn, hB_nn, hStime⟩ := hS
  obtain ⟨a, ha⟩ := hlin
  obtain ⟨D, d, hD_nn, hD⟩ := hclauses
  obtain ⟨D', d', hD'_nn, hD'⟩ := hov
  obtain ⟨Ma, hMa_nn, hscale⟩ := slightlySubexpExp_linear_scale a
  obtain ⟨Mhalf, hMhalf_nn, hhalf⟩ := exists_const_add_slightlySubexpExp_ge_rpow (1 / 2) 1 (by norm_num) (by norm_num)
  let p : ℕ := max (d * c) d'
  obtain ⟨Cpoly, hCpoly_nn, hpoly⟩ := poly_le_const_mul_two_rpow_alpha p (1 / 2) (by norm_num)
  have hsub : (ProblemSolver.fromReductionToKCNF R S).RunsInSlightlySubexp := by
    let Btot : ℝ := B * (2 * (a : ℝ)) + 1
    let Ctot : ℝ := (D' + C * (D + 1) ^ c * (2 : ℝ) ^ (B * Ma)) * Cpoly * (2 : ℝ) ^ Mhalf
    refine ⟨Ctot, Btot, by positivity, by positivity, fun n => ?_⟩
    set x : ℝ := (n : ℝ) + 1
    have hx_ge1 : 1 ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hvar_exp : slightlySubexpExp (R.varBound n) ≤ (2 * (a : ℝ)) * slightlySubexpExp n + Ma :=
      le_trans (slightlySubexpExp_mono (ha n)) (hscale n)
    -- Bound x^p ≤ Cpoly * 2^Mhalf * 2^(slightlySubexpExp n).
    have hxp_le : x ^ p ≤ Cpoly * (2 : ℝ) ^ Mhalf * (2 : ℝ) ^ slightlySubexpExp n := by
      have h1 : x ^ p ≤ Cpoly * (2 : ℝ) ^ (x ^ (1 / 2 : ℝ)) := hpoly n
      have h2 : x ^ (1 / 2 : ℝ) ≤ slightlySubexpExp n + Mhalf := by
        have := hhalf n
        rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_mul] at this
        exact this
      have h3 : (2 : ℝ) ^ (x ^ (1 / 2 : ℝ)) ≤ (2 : ℝ) ^ Mhalf * (2 : ℝ) ^ slightlySubexpExp n := by
        rw [mul_comm ((2 : ℝ) ^ Mhalf), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
      calc x ^ p ≤ Cpoly * (2 : ℝ) ^ (x ^ (1 / 2 : ℝ)) := h1
        _ ≤ Cpoly * ((2 : ℝ) ^ Mhalf * (2 : ℝ) ^ slightlySubexpExp n) :=
            mul_le_mul_of_nonneg_left h3 hCpoly_nn
        _ = Cpoly * (2 : ℝ) ^ Mhalf * (2 : ℝ) ^ slightlySubexpExp n := by ring
    -- Bound the Finset.sup of S.time over m ≤ R.clauseBound n.
    have hsup_le :
        (((Finset.range (R.clauseBound n + 1)).sup
            (fun m => S.time (R.varBound n) m) : ℕ) : ℝ) ≤
          C * (D + 1) ^ c * (2 : ℝ) ^ (B * Ma) * Cpoly * (2 : ℝ) ^ Mhalf *
            (2 : ℝ) ^ (Btot * slightlySubexpExp n) := by
      have hne : (Finset.range (R.clauseBound n + 1)).Nonempty :=
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      obtain ⟨m₀, hm₀_mem, hm₀_eq⟩ := Finset.exists_mem_eq_sup
        (Finset.range (R.clauseBound n + 1)) hne (fun m => S.time (R.varBound n) m)
      rw [hm₀_eq]
      have hm₀_le : (m₀ : ℝ) ≤ D * x ^ d := by
        have hnat : m₀ ≤ R.clauseBound n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₀_mem)
        have hR : (m₀ : ℝ) ≤ (R.clauseBound n : ℝ) := by exact_mod_cast hnat
        exact le_trans hR (hD n)
      have hm1_le : (m₀ : ℝ) + 1 ≤ (D + 1) * x ^ d := by
        have hxd : (1 : ℝ) ≤ x ^ d := one_le_pow₀ hx_ge1
        nlinarith
      have hmc_le : ((m₀ : ℝ) + 1) ^ c ≤ (D + 1) ^ c * x ^ p := by
        have h1 := pow_le_pow_left₀ (by positivity) hm1_le c
        rw [mul_pow, ← pow_mul] at h1
        have h2 : x ^ (d * c) ≤ x ^ p := pow_le_pow_right₀ hx_ge1 (le_max_left (d * c) d')
        exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
      have h2B : (2 : ℝ) ^ (B * slightlySubexpExp (R.varBound n)) ≤
          (2 : ℝ) ^ (B * Ma) * (2 : ℝ) ^ (B * (2 * (a : ℝ)) * slightlySubexpExp n) := by
        rw [mul_comm ((2 : ℝ) ^ (B * Ma)), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [hvar_exp])
      have hcomb :
          (2 : ℝ) ^ (B * (2 * (a : ℝ)) * slightlySubexpExp n) * (2 : ℝ) ^ slightlySubexpExp n =
            (2 : ℝ) ^ (Btot * slightlySubexpExp n) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; dsimp [Btot]; ring
      calc (S.time (R.varBound n) m₀ : ℝ)
          ≤ C * (2 : ℝ) ^ (B * slightlySubexpExp (R.varBound n)) * ((m₀ : ℝ) + 1) ^ c :=
            hStime (R.varBound n) m₀
        _ ≤ C * ((2 : ℝ) ^ (B * Ma) * (2 : ℝ) ^ (B * (2 * (a : ℝ)) * slightlySubexpExp n)) *
              ((D + 1) ^ c * (Cpoly * (2 : ℝ) ^ Mhalf * (2 : ℝ) ^ slightlySubexpExp n)) := by
            have hmc' : ((m₀ : ℝ) + 1) ^ c ≤
                (D + 1) ^ c * (Cpoly * (2 : ℝ) ^ Mhalf * (2 : ℝ) ^ slightlySubexpExp n) :=
              le_trans hmc_le (mul_le_mul_of_nonneg_left hxp_le (by positivity))
            gcongr
        _ = C * (D + 1) ^ c * (2 : ℝ) ^ (B * Ma) * Cpoly * (2 : ℝ) ^ Mhalf *
              ((2 : ℝ) ^ (B * (2 * (a : ℝ)) * slightlySubexpExp n) *
                (2 : ℝ) ^ slightlySubexpExp n) := by ring
        _ = C * (D + 1) ^ c * (2 : ℝ) ^ (B * Ma) * Cpoly * (2 : ℝ) ^ Mhalf *
              (2 : ℝ) ^ (Btot * slightlySubexpExp n) := by rw [hcomb]
    -- Bound R.overhead n.
    have hov_le : (R.overhead n : ℝ) ≤
        D' * Cpoly * (2 : ℝ) ^ Mhalf * (2 : ℝ) ^ (Btot * slightlySubexpExp n) := by
      have h1 : (R.overhead n : ℝ) ≤ D' * x ^ p :=
        le_trans (hD' n) (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx_ge1 (le_max_right (d * c) d')) hD'_nn)
      have h2 : (2 : ℝ) ^ slightlySubexpExp n ≤ (2 : ℝ) ^ (Btot * slightlySubexpExp n) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hBtot_ge1 : (1 : ℝ) ≤ Btot := by dsimp [Btot]; linarith [show 0 ≤ B * (2 * (a : ℝ)) by positivity]
        calc slightlySubexpExp n = 1 * slightlySubexpExp n := by ring
          _ ≤ Btot * slightlySubexpExp n :=
              mul_le_mul_of_nonneg_right hBtot_ge1 (slightlySubexpExp_nonneg n)
      calc (R.overhead n : ℝ) ≤ D' * x ^ p := h1
        _ ≤ D' * (Cpoly * (2 : ℝ) ^ Mhalf * (2 : ℝ) ^ slightlySubexpExp n) :=
            mul_le_mul_of_nonneg_left hxp_le hD'_nn
        _ ≤ D' * (Cpoly * (2 : ℝ) ^ Mhalf * (2 : ℝ) ^ (Btot * slightlySubexpExp n)) := by gcongr
        _ = D' * Cpoly * (2 : ℝ) ^ Mhalf * (2 : ℝ) ^ (Btot * slightlySubexpExp n) := by ring
    change ((R.overhead n +
      (Finset.range (R.clauseBound n + 1)).sup (fun m => S.time (R.varBound n) m) : ℕ) : ℝ) ≤ _
    rw [Nat.cast_add]
    dsimp [Ctot]
    linarith
  exact ⟨hsub, hsub.runsInSubexp⟩

/-- `[PROVED]` Model-level triage wrapper: if `HasSlightlySubexpKCNF 𝓜 k` holds and `P` reduces to
`k`-CNF with linear variable blowup, polynomial clause count, and polynomial overhead, then `P`
admits a `2^{o(n)}` solver (refuting any `2^{Ω(n)}` lower bound). -/
theorem linear_blowup_refutes_exp_lb (𝓜 : FineGrainedModel) {P : SizedProblem} {k : ℕ}
    (hsub : HasSlightlySubexpKCNF 𝓜 k)
    (R : ReductionToKCNF P k)
    (hlin : ∃ a : ℕ, ∀ n : ℕ, R.varBound n ≤ a * n + a)
    (hclauses : ∃ (D : ℝ) (d : ℕ), 0 ≤ D ∧ ∀ n : ℕ, (R.clauseBound n : ℝ) ≤ D * ((n : ℝ) + 1) ^ d)
    (hov : ∃ (D' : ℝ) (d' : ℕ), 0 ≤ D' ∧ ∀ n : ℕ, (R.overhead n : ℝ) ≤ D' * ((n : ℝ) + 1) ^ d') :
    ∃ S : ProblemSolver P, S.RunsInSlightlySubexp ∧ S.RunsInSubexp := by
  obtain ⟨K, _, hK⟩ := hsub
  exact ⟨ProblemSolver.fromReductionToKCNF R K,
    linear_blowup_inherits_slightlySubexp R K hK hlin hclauses hov⟩

/-- `[PROVED]` **Triage Part B — Quadratic Variable Blowup Does NOT Transfer `2^{o(n)}`**:
composing any reduction with quadratic variable blowup `n ^ 2 ≤ R.varBound n` with the canonical
slightly-subexponential solver `slightlySubexpKCNFSolver k` fails to achieve `O(2^{α n})` for
**every** `α : ℝ` (hence does not yield a `2^{o(n)}` solver). -/
theorem quadratic_blowup_fails_subexp_transfer {P : SizedProblem} {k : ℕ}
    (R : ReductionToKCNF P k) (hquad : ∀ n : ℕ, n ^ 2 ≤ R.varBound n) :
    (∀ α : ℝ, ¬ (ProblemSolver.fromReductionToKCNF R (slightlySubexpKCNFSolver k)).RunsInExp α) ∧
    ¬ (ProblemSolver.fromReductionToKCNF R (slightlySubexpKCNFSolver k)).RunsInSubexp := by
  have hnoExp : ∀ α : ℝ,
      ¬ (ProblemSolver.fromReductionToKCNF R (slightlySubexpKCNFSolver k)).RunsInExp α := by
    intro α ⟨C, _, hbound⟩
    obtain ⟨L, _, hC_lt⟩ := exists_two_rpow_gt_const C
    obtain ⟨n, hn⟩ := slightlySubexpExp_quadratic_dominates_linear α L
    have h0_mem : 0 ∈ Finset.range (R.clauseBound n + 1) :=
      Finset.mem_range.mpr (Nat.succ_pos _)
    have hsup_ge : slightlySubexpTime (R.varBound n) ≤
        (Finset.range (R.clauseBound n + 1)).sup
          (fun m => (slightlySubexpKCNFSolver k).time (R.varBound n) m) :=
      Finset.le_sup (f := fun m => (slightlySubexpKCNFSolver k).time (R.varBound n) m) h0_mem
    have htime_ge : (2 : ℝ) ^ slightlySubexpExp (n ^ 2) ≤
        ((ProblemSolver.fromReductionToKCNF R (slightlySubexpKCNFSolver k)).time n : ℝ) := by
      have h1 : (2 : ℝ) ^ slightlySubexpExp (n ^ 2) ≤ (2 : ℝ) ^ slightlySubexpExp (R.varBound n) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (slightlySubexpExp_mono (hquad n))
      have h2 : (2 : ℝ) ^ slightlySubexpExp (R.varBound n) ≤
          (slightlySubexpTime (R.varBound n) : ℝ) :=
        two_rpow_slightlySubexpExp_le (R.varBound n)
      have h3 : slightlySubexpTime (R.varBound n) ≤
          (ProblemSolver.fromReductionToKCNF R (slightlySubexpKCNFSolver k)).time n := by
        change slightlySubexpTime (R.varBound n) ≤ R.overhead n +
          (Finset.range (R.clauseBound n + 1)).sup
            (fun m => (slightlySubexpKCNFSolver k).time (R.varBound n) m)
        omega
      exact le_trans (le_trans h1 h2) (by exact_mod_cast h3)
    have hup := hbound n
    have hstrict : C * (2 : ℝ) ^ (α * (n : ℝ)) < (2 : ℝ) ^ slightlySubexpExp (n ^ 2) := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (α * (n : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
      calc C * (2 : ℝ) ^ (α * (n : ℝ))
          < (2 : ℝ) ^ L * (2 : ℝ) ^ (α * (n : ℝ)) := mul_lt_mul_of_pos_right hC_lt hpos
        _ = (2 : ℝ) ^ (α * (n : ℝ) + L) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_comm]
        _ < (2 : ℝ) ^ slightlySubexpExp (n ^ 2) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hn
    linarith
  exact ⟨hnoExp, fun hsub => hnoExp 1 (hsub 1 zero_lt_one)⟩

/-! ### Concrete Triage Witness: Linear vs. Quadratic Reduction of Bounded `3`-SAT -/

/-- Lift a literal on `n` variables into `m` variables when `n ≤ m`. -/
def liftLit {n m : ℕ} (h : n ≤ m) (ℓ : Lit n) : Lit m :=
  ⟨⟨ℓ.var.val, lt_of_lt_of_le ℓ.var.isLt h⟩, ℓ.pos⟩

/-- Lift a `3`-CNF formula on `n` variables into `m` variables (`n ≤ m`) by padding with unused
dummy variables. -/
def padKCNF {n m : ℕ} (h : n ≤ m) (φ : KCNF 3 n) : KCNF 3 m where
  clauses := φ.clauses.map (fun C => C.image (liftLit h))
  width_le C hC := by
    obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
    exact le_trans Finset.card_image_le (φ.width_le C₀ hC₀)

/-- `[PROVED]` Padding a `3`-CNF formula with unused variables preserves satisfiability. -/
theorem padKCNF_isSat_iff {n m : ℕ} (h : n ≤ m) (φ : KCNF 3 n) :
    (padKCNF h φ).IsSat ↔ φ.IsSat := by
  constructor
  · rintro ⟨α, hα⟩
    refine ⟨fun v => α ⟨v.val, lt_of_lt_of_le v.isLt h⟩, fun C hC => ?_⟩
    obtain ⟨ℓ', hℓ', hsat⟩ := hα (C.image (liftLit h)) (List.mem_map_of_mem hC)
    obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hℓ'
    exact ⟨ℓ, hℓ, hsat⟩
  · rintro ⟨α, hα⟩
    refine ⟨fun v => if hv : v.val < n then α ⟨v.val, hv⟩ else false, fun C' hC' => ?_⟩
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'
    obtain ⟨ℓ, hℓ, hsat⟩ := hα C hC
    refine ⟨liftLit h ℓ, Finset.mem_image_of_mem _ hℓ, ?_⟩
    change (if hv : ℓ.var.val < n then α ⟨ℓ.var.val, hv⟩ else false) = ℓ.pos
    rw [dif_pos ℓ.var.isLt]
    exact hsat

/-- Concrete `SizedProblem`: `3`-CNF formulas on `n` variables with at most `n` clauses. -/
def bounded3SATProblem : SizedProblem where
  Inst n := { φ : KCNF 3 n // φ.clauses.length ≤ n }
  Accept x := x.1.IsSat

/-- Identity (linear-blowup, `varBound n = n`) reduction from `bounded3SATProblem` to `3`-CNF. -/
def linearReduction3SAT : ReductionToKCNF bounded3SATProblem 3 where
  varBound n := n
  clauseBound n := n
  reduce x := x.1
  sound _ := Iff.rfl
  clauses_le x := x.2
  overhead n := n + 1

/-- Quadratic-padded (`varBound n = n ^ 2`) reduction from `bounded3SATProblem` to `3`-CNF. -/
def quadPaddedReduction3SAT : ReductionToKCNF bounded3SATProblem 3 where
  varBound n := n ^ 2
  clauseBound n := n
  reduce x := padKCNF (Nat.le_self_pow (by omega : 2 ≠ 0) _) x.1
  sound x := (padKCNF_isSat_iff _ x.1).symm
  clauses_le x := by
    simp only [padKCNF, List.length_map]
    exact x.2
  overhead n := n ^ 2 + 1

/-- `[PROVED]` Witness 6 (**Concrete Triage Dichotomy**): on the exact same problem
`bounded3SATProblem`, composing `slightlySubexpKCNFSolver 3` with the linear-blowup reduction
`linearReduction3SAT` yields a `2^{O(n / √(log (n + 2)))}` and `2^{o(n)}` solver, whereas
composing it with the quadratic-blowup reduction `quadPaddedReduction3SAT` fails to run in
`O(2^{α n})` for every `α : ℝ`. -/
theorem triage_linear_vs_quadratic_witness :
    (ProblemSolver.fromReductionToKCNF linearReduction3SAT
      (slightlySubexpKCNFSolver 3)).RunsInSlightlySubexp ∧
    (ProblemSolver.fromReductionToKCNF linearReduction3SAT
      (slightlySubexpKCNFSolver 3)).RunsInSubexp ∧
    (∀ α : ℝ, ¬ (ProblemSolver.fromReductionToKCNF quadPaddedReduction3SAT
      (slightlySubexpKCNFSolver 3)).RunsInExp α) ∧
    ¬ (ProblemSolver.fromReductionToKCNF quadPaddedReduction3SAT
      (slightlySubexpKCNFSolver 3)).RunsInSubexp := by
  have hlin := linear_blowup_inherits_slightlySubexp linearReduction3SAT
    (slightlySubexpKCNFSolver 3)
    (slightlySubexpKCNFSolver_runsInSlightlySubexp 3)
    ⟨1, fun n => by simp [linearReduction3SAT]⟩
    ⟨1, 1, by norm_num, fun n => by simp [linearReduction3SAT]⟩
    ⟨1, 1, by norm_num, fun n => by simp [linearReduction3SAT]⟩
  have hquad := quadratic_blowup_fails_subexp_transfer quadPaddedReduction3SAT
    (fun n => by simp [quadPaddedReduction3SAT])
  exact ⟨hlin.1, hlin.2, hquad.1, hquad.2⟩

end TriageTheorem

end ComplexityTheory.WeakETHAndSurvivingHardness
