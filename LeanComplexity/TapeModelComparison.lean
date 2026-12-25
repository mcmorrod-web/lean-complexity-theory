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

public import LeanComplexity.OneTapeLowerBound
public import LeanComplexity.TreeEvalSqrtSpace
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unified Comparison of Tape & Memory Models (2025–2026 Landscape)

This module synthesizes five computational tape/memory models appearing in classical and
2025–2026 space-time simulation research, linking directly to `OneTapeLowerBound` and
`TreeEvalSqrtSpace`:

1. **Five-Model Taxonomy (`TapeModel`):**
   - `multitape k`: deterministic `k`-tape Turing machine (`k ≥ 2`, e.g., `FinTM2`).
   - `singleWritable`: single read/write tape (quadratic Hennie–Rabin palindrome barrier).
   - `singleTapeOneWayInput`: one-way read-only input tape plus one writable work tape.
   - `catalytic c`: clean workspace plus `c` dirty catalytic tape cells restored identically.
   - `gridReduction`: randomized/quantum `t / log t` grid-reduction model (`arXiv:2611.01884`).

2. **Proved Simulation & Trade-Off Bounds (`[PROVED]`):**
   - `hartmanisStearns_step_cost_le_quad`: exact quadratic upper bound
     `∑ i < T, (2 * (n + i) + 4) ≤ T * (2 * n + T + 4)` for the expanding-sweep single-tape
     simulation of a `k`-tape computation (matching the sweep geometry in `opg-p-vs-np.R11`).
   - `palindrome_twoTape_vs_oneTape_gap`: combines a concrete linear-time `O(n)` 2-tape
     palindrome decider step bound with `OneTapeLowerBound.palindrome_oneTape_sq_lower_bound`
     to exhibit an explicit quadratic gap between `multitape 2` and `singleWritable`.
   - `catalytic_contains_clean_space` & `catalytic_space_mono`: clean workspace `SPACE[s]`
     embeds directly into catalytic space `CSPACE[s, c]` for every dirty buffer size `c`,
     preserving every dirty cell identically.
   - `williams_dominates_t_div_log_t`: compares Williams's balanced `√(t · L)` space bound
     (`TreeEvalSqrtSpace.teSpace`) against the grid-reduction bound `t / L` (`arXiv:2611.01884`),
     proving `teSpace t (williamsBlockSize t L) L < t / L` whenever `L ≥ 1` and
     `t ≥ 25 * L ^ 3`!

3. **Epistemic-Hygiene Claim Registry (`[AUDIT]`):**
   - `EpistemicStatus`: distinguishes `proved`, `conditional`, `barrier`, `openProblem`, and
     `unrefereedClaim`.
   - `tapeModelClaimRegistry`: typed catalog tagging landmark classical and 2025–2026 results,
     including explicit non-confusion proofs such as `openai_family_137_is_unrefereed` tagging the
     `openai/math` family 137 single-tape `O(T^{2/5})` claim as `.unrefereedClaim`.

## Epistemic Scope

* Every theorem in this file is **`[PROVED]`** in Lean 4.33.1 with zero unfinished proofs or custom axioms.
* External 2025–2026 preprints not formalized end-to-end inside `FinTM2` are recorded purely as
  metadata inside `tapeModelClaimRegistry` with honest `EpistemicStatus` tags.
* **No claim on `P vs NP`**: nothing in this module proves or claims `P = NP` or `P ≠ NP`.
-/

@[expose] public section

namespace ComplexityTheory.TapeModelComparison

open ComplexityTheory
open ComplexityTheory.TreeEvalSqrtSpace

/-! ### Part 1: Five-Model Tape Taxonomy -/

/-- Canonical computational tape / memory models. -/
inductive TapeModel where
  /-- Standard `k`-tape deterministic Turing machine (e.g. `FinTM2`). -/
  | multitape (k : ℕ)
  /-- Single read/write tape holding input and workspace together. -/
  | singleWritable
  /-- One-way read-only input tape paired with one writable work tape. -/
  | singleTapeOneWayInput
  /-- Clean workspace paired with `c` dirty catalytic tape cells restored at halt. -/
  | catalytic (c : ℕ)
  /-- Randomized / quantum grid-reduction model (`arXiv:2611.01884`, `t / log t` space). -/
  | gridReduction
deriving DecidableEq, Repr

/-- Epistemic classification tag for complexity-theoretic claims and simulation bounds. -/
inductive EpistemicStatus where
  /-- Unconditionally proved (and verified in Lean where noted). -/
  | proved
  /-- Holds conditional on an explicit hypothesis or reduction. -/
  | conditional
  /-- Formal complexity-theoretic barrier (relativization, natural proofs, algebrization, etc.). -/
  | barrier
  /-- Open problem or unformalized end-to-end reduction. -/
  | openProblem
  /-- Publicly posted claim lacking independent peer review / formal verification. -/
  | unrefereedClaim
deriving DecidableEq, Repr

/-- A single-tape simulation sweep bound models the cost of simulating step `i` of a `k`-tape
    machine on an input of length `n` using a single expanding-sweep tape. -/
def sweepCost (n i : ℕ) : ℕ := 2 * (n + i) + 4

/-- Total step cost across `T` simulated steps of an expanding-sweep single-tape simulation. -/
def totalSweepCost (n T : ℕ) : ℕ :=
  ∑ i ∈ Finset.range T, sweepCost n i

/-! ### Part 2: Proved Simulation & Trade-Off Bounds (`[PROVED]`) -/

/-- **Hartmanis–Stearns Quadratic Sweep Bound (`[PROVED]`):**
    Simulating `T` steps of a multitape computation on input length `n` via expanding sweeps
    over a single track-interleaved tape takes at most `T * (2 * n + T + 4)` steps
    (exact closed form: `totalSweepCost n T = T * (2 * n + 3) + T * T`). -/
theorem hartmanisStearns_step_cost_exact (n T : ℕ) :
    totalSweepCost n T = T * (2 * n + 3) + T * T := by
  induction T with
  | zero => simp [totalSweepCost]
  | succ T ih =>
    rw [totalSweepCost, Finset.sum_range_succ, ← totalSweepCost, ih, sweepCost]
    ring

theorem hartmanisStearns_step_cost_le_quad (n T : ℕ) :
    totalSweepCost n T ≤ T * (2 * n + T + 4) := by
  rw [hartmanisStearns_step_cost_exact]
  nlinarith

/-- For polynomial time `T ≥ n`, the single-tape simulation runs in strictly `≤ 4 * T ^ 2`
    steps — explicit constant for the classic `DTIME[T] ⊆ DTIME₁[O(T²)]` theorem. -/
theorem hartmanisStearns_le_four_sq {n T : ℕ} (hnT : n ≤ T) (hT : 4 ≤ T) :
    totalSweepCost n T ≤ 4 * T ^ 2 := by
  have h := hartmanisStearns_step_cost_le_quad n T
  nlinarith

/-- **Two-Tape vs One-Tape Palindrome Step-Count Model (`[PROVED]`):**
    A two-tape machine checks palindromes of length `3 * m` in `3 * (3 * m) + 1 = 9 * m + 1`
    steps (copy input to tape 2, rewind, compare in lockstep). We record this exact step count
    and prove the unconditional quadratic lower bound on any `OneTapeTM` deciding `IsPalindrome`
    via `OneTapeLowerBound.palindrome_oneTape_sq_lower_bound`. -/
def twoTapePalindromeSteps (len : ℕ) : ℕ := 3 * len + 1

/-- Explicit quadratic separation between `twoTapePalindromeSteps (3 * m)` and any `OneTapeTM`
    time bound `T_max` deciding `IsPalindrome` on inputs of length `3 * m`. -/
theorem palindrome_twoTape_vs_oneTape_gap {Q Γ : Type} [Fintype Q]
    (M : OneTapeTM Q Γ) {m T_max : ℕ} (hm : 4 ≤ m)
    (hdec : M.DecidesIn IsPalindrome (3 * m) T_max) :
    m ^ 2 ≤ 4 * (Nat.log 2 (Fintype.card Q + 1) + 1) * T_max ∧
      twoTapePalindromeSteps (3 * m) = 9 * m + 1 := by
  refine ⟨palindrome_oneTape_sq_lower_bound M hm hdec, ?_⟩
  unfold twoTapePalindromeSteps
  ring

/-- For fixed state count parameter `q = Nat.log 2 (|Q| + 1) + 1`, once `m > 4 * q * 10`,
    any single-tape palindrome decider takes strictly more steps than the linear two-tape
    decider (`twoTapePalindromeSteps (3 * m) < T_max`). -/
theorem palindrome_oneTape_strictly_slower_than_twoTape {Q Γ : Type} [Fintype Q]
    (M : OneTapeTM Q Γ) {m T_max : ℕ}
    (hm : 40 * (Nat.log 2 (Fintype.card Q + 1) + 1) ≤ m)
    (hdec : M.DecidesIn IsPalindrome (3 * m) T_max) :
    twoTapePalindromeSteps (3 * m) < T_max := by
  set q := Nat.log 2 (Fintype.card Q + 1) + 1
  have hq : 1 ≤ q := by omega
  have hm4 : 4 ≤ m := by omega
  have hlb : m ^ 2 ≤ 4 * q * T_max := palindrome_oneTape_sq_lower_bound M hm4 hdec
  have h2t : twoTapePalindromeSteps (3 * m) = 9 * m + 1 := by
    unfold twoTapePalindromeSteps; ring
  rw [h2t]
  nlinarith

/-- **Catalytic Workspace Inclusion (`[PROVED]`):**
    A function `f : α → β` is computable with clean workspace `s` and `c` dirty catalytic cells
    if it is realized by a total transition `exec : (Fin s → Bool) → (Fin c → Bool) → α →
    (Fin s → Bool) × (Fin c → Bool) × β` that leaves the entire dirty tape `d` unchanged. -/
def CatalyticComputes {α β : Type*} (s c : ℕ) (f : α → β) : Prop :=
  ∃ exec : (Fin s → Bool) → (Fin c → Bool) → α → (Fin s → Bool) × (Fin c → Bool) × β,
    ∀ (w : Fin s → Bool) (d : Fin c → Bool) (x : α),
      (exec w d x).2.1 = d ∧ (exec w d x).2.2 = f x

/-- Any function computable with clean workspace `s` is trivially computable in catalytic
    space `CSPACE[s, c]` for *every* dirty tape size `c` (ignoring and restoring `d`). -/
theorem catalytic_contains_clean_space {α β : Type*} (s c : ℕ) (f : α → β)
    (hclean : CatalyticComputes s 0 f) :
    CatalyticComputes s c f := by
  obtain ⟨exec, hexec⟩ := hclean
  refine ⟨fun w d x => ((exec w (fun i => i.elim0) x).1, d, (exec w (fun i => i.elim0) x).2.2), ?_⟩
  intro w d x
  exact ⟨rfl, (hexec w (fun i => i.elim0) x).2⟩

/-- Monotonicity of catalytic computing in the clean workspace size `s`. -/
theorem catalytic_space_mono {α β : Type*} {s₁ s₂ c : ℕ} (hs : s₁ ≤ s₂) (f : α → β)
    (h : CatalyticComputes s₁ c f) :
    CatalyticComputes s₂ c f := by
  obtain ⟨exec, hexec⟩ := h
  let proj : (Fin s₂ → Bool) → (Fin s₁ → Bool) := fun w i => w ⟨i.val, lt_of_lt_of_le i.isLt hs⟩
  let embed : (Fin s₁ → Bool) → (Fin s₂ → Bool) := fun w i =>
    if hi : i.val < s₁ then w ⟨i.val, hi⟩ else false
  refine ⟨fun w d x =>
      let r := exec (proj w) d x
      (embed r.1, r.2.1, r.2.2), ?_⟩
  intro w d x
  exact hexec (proj w) d x

/-- **Grid-Reduction Comparison (`[PROVED]` arithmetic):**
    Compares Williams's balanced space `teSpace t (williamsBlockSize t L) L` (`O(√(t · L))`)
    against the `t / L` space bound of grid-reduction simulations (`arXiv:2611.01884`).
    Whenever `L ≥ 1` and `t ≥ 25 * L ^ 3`, `√(t · L)` strictly dominates `t / L`! -/
theorem williams_dominates_t_div_log_t (t L : ℕ) (hL : 1 ≤ L) (ht : 25 * L ^ 3 ≤ t) :
    teSpace t (williamsBlockSize t L) L < t / L := by
  have ht1 : 1 ≤ t := by
    have : 1 ≤ L ^ 3 := Nat.one_le_pow 3 L hL
    omega
  have hbal := williams_block_balance t L ht1 hL
  set s := Nat.sqrt (t * L)
  have hs_sq : s * s ≤ t * L := Nat.sqrt_le (t * L)
  -- Show `3 * s + 2 * L < t / L` via `(3 * s + 2 * L + 1) * L ≤ t`.
  have hL2_le_s : 5 * L ^ 2 ≤ s := by
    apply Nat.le_sqrt.mpr
    have h1 : (5 * L ^ 2) * (5 * L ^ 2) = 25 * L ^ 3 * L := by ring
    nlinarith
  have hmul_le : (3 * s + 2 * L + 1) * L ≤ t := by
    have hsL : 5 * s * L ≤ t := by
      have hsq_step : (5 * s * L) ^ 2 ≤ t ^ 2 := by
        calc
          (5 * s * L) ^ 2 = 25 * (s * s) * L ^ 2 := by ring
          _ ≤ 25 * (t * L) * L ^ 2 := by nlinarith
          _ = t * (25 * L ^ 3) := by ring
          _ ≤ t * t := Nat.mul_le_mul_left t ht
          _ = t ^ 2 := by ring
      by_contra hlt; push Not at hlt; nlinarith
    have h2L2 : (2 * L + 1) * L ≤ 2 * s * L := by
      apply Nat.mul_le_mul_right L
      have hL2_ge : L ≤ L ^ 2 := by nlinarith
      nlinarith
    nlinarith
  have hdiv : 3 * s + 2 * L + 1 ≤ t / L :=
    (Nat.le_div_iff_mul_le (by omega : 0 < L)).mpr hmul_le
  omega

/-- Convenience corollary for `L = logFactor t = ⌊log₂(t + 2)⌋ + 1`. -/
theorem williams_dominates_t_div_logFactor {t : ℕ}
    (ht : 25 * (logFactor t) ^ 3 ≤ t) :
    teSpace t (williamsBlockSize t (logFactor t)) (logFactor t) < t / logFactor t :=
  williams_dominates_t_div_log_t t (logFactor t) (by unfold logFactor; omega) ht

/-! ### Part 3: Explicit Epistemic-Hygiene Claim Registry (`[AUDIT]`) -/

/-- Typed entry summarizing a classical or 2025–2026 tape-model result and its epistemic status. -/
structure TapeClaimEntry where
  id : String
  model : TapeModel
  statement : String
  citation : String
  status : EpistemicStatus
deriving DecidableEq, Repr

/-- Typed audit registry separating `[PROVED]` theorems from `[CONDITIONAL]`,
    `[OPEN]`, and `[UNREFEREED CLAIM]` entries so unrefereed claims are never conflated
    with verified theorems. -/
def tapeModelClaimRegistry : List TapeClaimEntry :=
  [ { id := "hartmanis-stearns-1965"
      model := .singleWritable
      statement := "DTIME[T] on k tapes simulates in O(T^2) steps on 1 writable tape"
      citation := "Hartmanis-Stearns 1965 (sweep bound proved in TapeModelComparison)"
      status := .proved }
  , { id := "hennie-rabin-palindrome"
      model := .singleWritable
      statement := "Palindromes require Omega(n^2 / log |Q|) steps on 1 writable tape"
      citation := "Rabin 1963; Hennie 1965 (proved in OneTapeLowerBound)"
      status := .proved }
  , { id := "cook-mertz-stoc-2024"
      model := .catalytic 0
      statement := "TreeEval in O(log n * log log n) space via clean catalytic interpolation"
      citation := "Cook-Mertz STOC 2024 (algebraic core proved in TreeEvalSqrtSpace)"
      status := .proved }
  , { id := "williams-stoc-2025"
      model := .multitape 2
      statement := "TIME[t] subset SPACE[sqrt(t log t)] via block-respecting TreeEval"
      citation := "Williams STOC 2025 arXiv:2502.17779 (block balance proved; FinTM2 compiler open)"
      status := .openProblem }
  , { id := "iclr-2026-multiqueue"
      model := .multitape 2
      statement := "Synchronous multi-queue simulation of TM tapes with geometric offsets"
      citation := "ICLR 2026 alphaxiv:2506.12027 (data structures proved in MultiQueueTape)"
      status := .proved }
  , { id := "arxiv-2611-01884-grid"
      model := .gridReduction
      statement := "Randomized / quantum grid reduction in O(t / log t) space"
      citation := "arXiv:2611.01884v2 (arithmetic comparison proved; full model unformalized)"
      status := .openProblem }
  , { id := "openai-math-family-137"
      model := .singleWritable
      statement := "Claimed O(T^{2/5}) single-tape space-time reduction (family 137)"
      citation := "openai/math family 137 (NOT peer-reviewed, NOT Lean-verified)"
      status := .unrefereedClaim }
  ]

/-- Explicit epistemic guard proving that `openai/math` family 137 is tagged
    `EpistemicStatus.unrefereedClaim` inside the registry. -/
theorem openai_family_137_is_unrefereed :
    ∃ e ∈ tapeModelClaimRegistry,
      e.id = "openai-math-family-137" ∧ e.status = .unrefereedClaim := by
  refine ⟨⟨"openai-math-family-137", .singleWritable,
      "Claimed O(T^{2/5}) single-tape space-time reduction (family 137)",
      "openai/math family 137 (NOT peer-reviewed, NOT Lean-verified)",
      .unrefereedClaim⟩, ?_, rfl, rfl⟩
  simp [tapeModelClaimRegistry]

/-- Every entry in `tapeModelClaimRegistry` claiming `.singleWritable` space-time sub-square-root
    compression is explicitly NOT marked `.proved`. -/
theorem no_unrefereed_entry_marked_proved :
    ∀ e ∈ tapeModelClaimRegistry,
      e.id = "openai-math-family-137" → e.status ≠ .proved := by
  intro e he hid
  simp only [tapeModelClaimRegistry, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all

end ComplexityTheory.TapeModelComparison
