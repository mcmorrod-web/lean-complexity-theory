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

public import LeanComplexity.MonotoneCircuitClique
public import LeanComplexity.FineGrainedComplexity
public import LeanComplexity.ApproximationHardness
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parameterized Complexity: FPT, Kernelization, Color-Coding, `W[1]`-Hardness, and ETH

This module formalizes foundational results of parameterized complexity theory on top of
`LeanComplexity.MonotoneCircuitClique`, `LeanComplexity.FineGrainedComplexity`, and
`LeanComplexity.ApproximationHardness`.

## Structure & Epistemic Status

1. **Section 1 — Core Parameterized Framework (`[PROVED]`):**
   - `ParamProblem`, `ParamAlg`, `HasFPTTime`, `HasXPTime`, `FPTReduction`, `ParamKernel`,
     `HasKernel`, `HasPolyKernel`, and `IsBoundedDecidable`.
   - `fpt_subset_xp`, `FPTReduction.refl`, `FPTReduction.comp`, `fpt_closed_under_reduction`.
   - Constructive kernel-to-FPT (`fptOfKernel`) and FPT-to-kernel (`kernelOfFPT`) constructions
     and the classical characterization **`fpt_iff_kernelizable`**.
2. **Section 2 — Buss Kernelization & Bounded Search-Tree for `k`-Vertex Cover (`[PROVED]`):**
   - Directly atop `ApproximationHardness.IsVertexCover`: `mem_vc_of_deg_gt`, `bussHighDeg`,
     `bussKernel`, `buss_kernel_correct`, and `buss_kernel_size_le` (`≤ k ^ 2 + k` non-isolated
     vertices and `≤ k ^ 2` edges), plus a polynomial kernel wrapper `vertexCover_hasPolyKernel`.
   - Exact bounded search-tree FPT solver `vcBranchSolve` on computable edge lists `graphEdgeList`,
     with `vcBranchSolve_correct` and `vcBranchSolve_calls_le` (`≤ 2 ^ (k + 1) - 1` recursive calls
     and `≤ (2 ^ (k + 1) - 1) * (|E| + 1)` total work).
3. **Section 3 — Sunflower Kernelization for `d`-Hitting Set (`[PROVED]`):**
   - Directly reuses `MonotoneCircuitClique.erdos_rado_sunflower`,
     `MonotoneCircuitClique.IsSunflower`, and `MonotoneCircuitClique.sunflowerBound`.
   - `sunflower_hittingSet_equiv` and `dHittingSet_sunflower_kernel_exists` (at most
     `d! * k ^ d` sets for every `k ≥ 1`).
4. **Section 4 — Alon–Yuster–Zwick (1995) Color-Coding for `k`-Path (`[PROVED]`):**
   - Simple `k`-paths (`IsSimplePath`), colorful paths (`IsColorful`, `HasColorfulPath`), and
     bitmask dynamic programming solver `colorfulPathDP` with `colorfulPathDP_correct` and
     memoized table-fill cost bound `colorfulPathDP_cost_le` (`O(2 ^ k * |V| * |E|)`).
   - Probabilistic-method existence of a `k`-perfect coloring family
     (`exists_k_perfect_coloring_family`) of cardinality at most
     `⌈e ^ k * (k * ln (n + 1) + 1)⌉`, yielding `hasSimplePath_iff_color_coding`.
5. **Section 5 — `W[1]`/`W[2]`-Hardness FPT Reductions & ETH Lower-Bound Bridge
   (`[PROVED]` / `[CONDITIONAL]`):**
   - `k-Clique ↔ k-IndependentSet` via graph complementation.
   - `k-Clique ≤_fpt k-MulticoloredClique` via `multicoloredBlowup`.
   - `k-MulticoloredClique ≤_fpt k-DominatingSet` via the exact parameter-preserving
     (`k' = k`) clique-and-guard gadget `mcToDomGraph`.
   - Exact `3`-SAT → `k`-DominatingSet splitting reduction `satToDomSet` (`satToDomSet_iff`)
     bridging directly to `FineGrainedComplexity.ETH` (`[CONDITIONAL]`
     `eth_implies_no_fpt_domSet` and `eth_implies_domSet_not_subexp_k`), with non-vacuity
     witness `canonicalHardDomSetModel`.
6. **Section 6 — Concrete Non-Vacuity Witnesses (`[PROVED]`):**
   - `buss_kernel_star_witness`, `vcBranchSolve_C5_witness`, `sunflower_kernel_witness`,
     `colorfulPathDP_P4_witness`, and `multicolored_clique_K3_witness`.

## Epistemic Hygiene

- **`[PROVED]`**: All combinatorial equivalences, complexity-class inclusions, kernel bounds,
  exact branching/DP correctness and cost bounds, probabilistic existence bounds, reductions,
  and concrete finite witnesses.
- **`[CONDITIONAL]`**: `eth_implies_no_fpt_domSet` and `eth_implies_domSet_not_subexp_k` are
  explicitly conditional on `FineGrainedComplexity.ETH` in a reduction-closed model. No claim
  is made regarding `P ≠ NP` or the truth of `ETH`.

## References

- J. F. Buss and J. Goldsmith, *Nondeterminism within P*, SIAM J. Comput. 22(3):560–572, 1993.
- N. Alon, R. Yuster, and U. Zwick, *Color-coding*, J. ACM 42(4):844–856, 1995.
- R. G. Downey and M. R. Fellows, *Fundamentals of Parameterized Complexity*, Springer, 2013.
- M. Cygan et al., *Parameterized Algorithms*, Springer, 2015.
- J. Chen, X. Huang, I. A. Kanj, and G. Xia, *Strong computational lower bounds via
  parameterized complexity*, J. Comput. Syst. Sci. 72(8):1346–1367, 2006.
-/

@[expose] public section

open scoped BigOperators

namespace ComplexityTheory.ParameterizedComplexity

open ComplexityTheory
open ComplexityTheory.ApproximationHardness
open ComplexityTheory.MonotoneCircuitClique
open ComplexityTheory.FineGrainedComplexity

/-! ## Section 1: Core Parameterized Complexity Framework (`[PROVED]`) -/

section CoreFramework

/-- A parameterized decision problem over instance type `Inst`, equipped with an input size
measure `size`, a parameter measure `param`, and a decision predicate `mem`. -/
structure ParamProblem (Inst : Type*) where
  size : Inst → ℕ
  param : Inst → ℕ
  mem : Inst → Prop

/-- A decision algorithm for a parameterized problem `P` with declared per-instance runtime
`time : Inst → ℕ` (abstract cost units). -/
structure ParamAlg {Inst : Type*} (P : ParamProblem Inst) where
  decide : Inst → Bool
  correct : ∀ x : Inst, decide x = true ↔ P.mem x
  time : Inst → ℕ

/-- `A` runs in FPT time bounded by `f (P.param x) * (P.size x + 1) ^ c`. -/
def IsFPTBound {Inst : Type*} (P : ParamProblem Inst) (A : ParamAlg P)
    (f : ℕ → ℕ) (c : ℕ) : Prop :=
  ∀ x : Inst, A.time x ≤ f (P.param x) * (P.size x + 1) ^ c

/-- `P` belongs to `FPT` if it has an algorithm running in `f(k) · (n + 1)^c` time for
some parameter function `f : ℕ → ℕ` and fixed degree `c : ℕ`. -/
def HasFPTTime {Inst : Type*} (P : ParamProblem Inst) : Prop :=
  ∃ (A : ParamAlg P) (f : ℕ → ℕ) (c : ℕ), IsFPTBound P A f c

/-- `P` belongs to `XP` (slice-wise polynomial time) if it has an algorithm running in
`f(k) · (n + 1)^(g(k))` time for some functions `f g : ℕ → ℕ`. -/
def HasXPTime {Inst : Type*} (P : ParamProblem Inst) : Prop :=
  ∃ (A : ParamAlg P) (f g : ℕ → ℕ),
    ∀ x : Inst, A.time x ≤ f (P.param x) * (P.size x + 1) ^ g (P.param x)

/-- `[PROVED]` **`fpt_subset_xp`**: Every parameterized problem in `FPT` lies in `XP`. -/
theorem fpt_subset_xp {Inst : Type*} {P : ParamProblem Inst} (h : HasFPTTime P) :
    HasXPTime P := by
  obtain ⟨A, f, c, hbound⟩ := h
  exact ⟨A, f, fun _ => c, hbound⟩

/-- A parameterized many-one (`FPT`) reduction from `P` to `Q`: runs in time
`timeFactor(k) · (n + 1)^timeDeg`, outputs instances of size bounded by the same expression,
bounds the target parameter by `paramBound(k)`, and preserves membership. -/
structure FPTReduction {Inst₁ Inst₂ : Type*}
    (P : ParamProblem Inst₁) (Q : ParamProblem Inst₂) where
  map : Inst₁ → Inst₂
  equiv : ∀ x : Inst₁, Q.mem (map x) ↔ P.mem x
  paramBound : ℕ → ℕ
  param_le : ∀ x : Inst₁, Q.param (map x) ≤ paramBound (P.param x)
  time : Inst₁ → ℕ
  timeFactor : ℕ → ℕ
  timeDeg : ℕ
  time_le : ∀ x : Inst₁, time x ≤ timeFactor (P.param x) * (P.size x + 1) ^ timeDeg
  size_le : ∀ x : Inst₁, Q.size (map x) ≤ timeFactor (P.param x) * (P.size x + 1) ^ timeDeg

/-- Helper taking the prefix maximum of a function `f : ℕ → ℕ` on `{0, ..., m}`. -/
def prefixMax (f : ℕ → ℕ) (m : ℕ) : ℕ :=
  (Finset.range (m + 1)).sup f

lemma le_prefixMax (f : ℕ → ℕ) {i m : ℕ} (hi : i ≤ m) : f i ≤ prefixMax f m :=
  Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

/-- Identity FPT reduction. -/
def FPTReduction.refl {Inst : Type*} (P : ParamProblem Inst) : FPTReduction P P where
  map := id
  equiv _ := Iff.rfl
  paramBound := id
  param_le _ := le_rfl
  time _ := 0
  timeFactor _ := 1
  timeDeg := 1
  time_le _ := Nat.zero_le _
  size_le x := by simp

/-- Composition of two FPT reductions. -/
def FPTReduction.comp {Inst₁ Inst₂ Inst₃ : Type*}
    {P : ParamProblem Inst₁} {Q : ParamProblem Inst₂} {R : ParamProblem Inst₃}
    (r₁ : FPTReduction P Q) (r₂ : FPTReduction Q R) : FPTReduction P R where
  map x := r₂.map (r₁.map x)
  equiv x := (r₂.equiv (r₁.map x)).trans (r₁.equiv x)
  paramBound k := prefixMax r₂.paramBound (r₁.paramBound k)
  param_le x := (r₂.param_le (r₁.map x)).trans
    (le_prefixMax r₂.paramBound (r₁.param_le x))
  time x := r₁.time x + r₂.time (r₁.map x)
  timeFactor k :=
    r₁.timeFactor k +
      prefixMax r₂.timeFactor (r₁.paramBound k) * (r₁.timeFactor k + 1) ^ r₂.timeDeg
  timeDeg := max r₁.timeDeg (r₁.timeDeg * r₂.timeDeg)
  time_le x := by
    have hpos : 1 ≤ (P.size x + 1) ^ r₁.timeDeg := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hsz : Q.size (r₁.map x) + 1 ≤
        (r₁.timeFactor (P.param x) + 1) * (P.size x + 1) ^ r₁.timeDeg := by
      have h1 := r₁.size_le x
      calc Q.size (r₁.map x) + 1
          ≤ r₁.timeFactor (P.param x) * (P.size x + 1) ^ r₁.timeDeg + 1 := Nat.add_le_add_right h1 1
        _ ≤ r₁.timeFactor (P.param x) * (P.size x + 1) ^ r₁.timeDeg +
              (P.size x + 1) ^ r₁.timeDeg := Nat.add_le_add_left hpos _
        _ = (r₁.timeFactor (P.param x) + 1) * (P.size x + 1) ^ r₁.timeDeg := by ring
    have hpow : (Q.size (r₁.map x) + 1) ^ r₂.timeDeg ≤
        (r₁.timeFactor (P.param x) + 1) ^ r₂.timeDeg *
          (P.size x + 1) ^ (r₁.timeDeg * r₂.timeDeg) := by
      calc (Q.size (r₁.map x) + 1) ^ r₂.timeDeg
          ≤ ((r₁.timeFactor (P.param x) + 1) * (P.size x + 1) ^ r₁.timeDeg) ^ r₂.timeDeg :=
            Nat.pow_le_pow_left hsz _
        _ = (r₁.timeFactor (P.param x) + 1) ^ r₂.timeDeg *
              (P.size x + 1) ^ (r₁.timeDeg * r₂.timeDeg) := by
            rw [mul_pow, ← pow_mul]
    have ht1 : r₁.time x ≤
        r₁.timeFactor (P.param x) *
          (P.size x + 1) ^ max r₁.timeDeg (r₁.timeDeg * r₂.timeDeg) :=
      (r₁.time_le x).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
    have ht2 : r₂.time (r₁.map x) ≤
        prefixMax r₂.timeFactor (r₁.paramBound (P.param x)) *
          (r₁.timeFactor (P.param x) + 1) ^ r₂.timeDeg *
          (P.size x + 1) ^ max r₁.timeDeg (r₁.timeDeg * r₂.timeDeg) := by
      calc r₂.time (r₁.map x)
          ≤ r₂.timeFactor (Q.param (r₁.map x)) * (Q.size (r₁.map x) + 1) ^ r₂.timeDeg :=
            r₂.time_le (r₁.map x)
        _ ≤ prefixMax r₂.timeFactor (r₁.paramBound (P.param x)) *
              ((r₁.timeFactor (P.param x) + 1) ^ r₂.timeDeg *
                (P.size x + 1) ^ (r₁.timeDeg * r₂.timeDeg)) :=
            Nat.mul_le_mul (le_prefixMax r₂.timeFactor (r₁.param_le x)) hpow
        _ = prefixMax r₂.timeFactor (r₁.paramBound (P.param x)) *
              (r₁.timeFactor (P.param x) + 1) ^ r₂.timeDeg *
              (P.size x + 1) ^ (r₁.timeDeg * r₂.timeDeg) := by ring
        _ ≤ prefixMax r₂.timeFactor (r₁.paramBound (P.param x)) *
              (r₁.timeFactor (P.param x) + 1) ^ r₂.timeDeg *
              (P.size x + 1) ^ max r₁.timeDeg (r₁.timeDeg * r₂.timeDeg) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))
    rw [Nat.add_mul]
    exact Nat.add_le_add ht1 ht2
  size_le x := by
    have hpos : 1 ≤ (P.size x + 1) ^ r₁.timeDeg := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hsz : Q.size (r₁.map x) + 1 ≤
        (r₁.timeFactor (P.param x) + 1) * (P.size x + 1) ^ r₁.timeDeg := by
      calc Q.size (r₁.map x) + 1
          ≤ r₁.timeFactor (P.param x) * (P.size x + 1) ^ r₁.timeDeg + 1 :=
            Nat.add_le_add_right (r₁.size_le x) 1
        _ ≤ r₁.timeFactor (P.param x) * (P.size x + 1) ^ r₁.timeDeg +
              (P.size x + 1) ^ r₁.timeDeg := Nat.add_le_add_left hpos _
        _ = (r₁.timeFactor (P.param x) + 1) * (P.size x + 1) ^ r₁.timeDeg := by ring
    have hpow : (Q.size (r₁.map x) + 1) ^ r₂.timeDeg ≤
        (r₁.timeFactor (P.param x) + 1) ^ r₂.timeDeg *
          (P.size x + 1) ^ (r₁.timeDeg * r₂.timeDeg) := by
      calc (Q.size (r₁.map x) + 1) ^ r₂.timeDeg
          ≤ ((r₁.timeFactor (P.param x) + 1) * (P.size x + 1) ^ r₁.timeDeg) ^ r₂.timeDeg :=
            Nat.pow_le_pow_left hsz _
        _ = (r₁.timeFactor (P.param x) + 1) ^ r₂.timeDeg *
              (P.size x + 1) ^ (r₁.timeDeg * r₂.timeDeg) := by
            rw [mul_pow, ← pow_mul]
    have h2 : R.size (r₂.map (r₁.map x)) ≤
        prefixMax r₂.timeFactor (r₁.paramBound (P.param x)) *
          (r₁.timeFactor (P.param x) + 1) ^ r₂.timeDeg *
          (P.size x + 1) ^ max r₁.timeDeg (r₁.timeDeg * r₂.timeDeg) := by
      calc R.size (r₂.map (r₁.map x))
          ≤ r₂.timeFactor (Q.param (r₁.map x)) * (Q.size (r₁.map x) + 1) ^ r₂.timeDeg :=
            r₂.size_le (r₁.map x)
        _ ≤ prefixMax r₂.timeFactor (r₁.paramBound (P.param x)) *
              ((r₁.timeFactor (P.param x) + 1) ^ r₂.timeDeg *
                (P.size x + 1) ^ (r₁.timeDeg * r₂.timeDeg)) :=
            Nat.mul_le_mul (le_prefixMax r₂.timeFactor (r₁.param_le x)) hpow
        _ = prefixMax r₂.timeFactor (r₁.paramBound (P.param x)) *
              (r₁.timeFactor (P.param x) + 1) ^ r₂.timeDeg *
              (P.size x + 1) ^ (r₁.timeDeg * r₂.timeDeg) := by ring
        _ ≤ prefixMax r₂.timeFactor (r₁.paramBound (P.param x)) *
              (r₁.timeFactor (P.param x) + 1) ^ r₂.timeDeg *
              (P.size x + 1) ^ max r₁.timeDeg (r₁.timeDeg * r₂.timeDeg) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))
    rw [Nat.add_mul]
    exact le_trans h2 (Nat.le_add_left _ _)

/-- Pull back a decision algorithm for `Q` along an FPT reduction `r : FPTReduction P Q`. -/
def pullbackAlg {Inst₁ Inst₂ : Type*}
    {P : ParamProblem Inst₁} {Q : ParamProblem Inst₂}
    (r : FPTReduction P Q) (A : ParamAlg Q) : ParamAlg P where
  decide x := A.decide (r.map x)
  correct x := (A.correct (r.map x)).trans (r.equiv x)
  time x := r.time x + A.time (r.map x)

/-- `[PROVED]` **`fpt_closed_under_reduction`**: `FPT` is closed downward under FPT reductions. -/
theorem fpt_closed_under_reduction {Inst₁ Inst₂ : Type*}
    {P : ParamProblem Inst₁} {Q : ParamProblem Inst₂}
    (r : FPTReduction P Q) (hQ : HasFPTTime Q) : HasFPTTime P := by
  obtain ⟨A, f, c, hA⟩ := hQ
  let f' : ℕ → ℕ := fun k =>
    r.timeFactor k + prefixMax f (r.paramBound k) * (r.timeFactor k + 1) ^ c
  let c' : ℕ := max r.timeDeg (r.timeDeg * c)
  refine ⟨pullbackAlg r A, f', c', fun x => ?_⟩
  change r.time x + A.time (r.map x) ≤ f' (P.param x) * (P.size x + 1) ^ c'
  have hpos : 1 ≤ (P.size x + 1) ^ r.timeDeg := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hsz : Q.size (r.map x) + 1 ≤
      (r.timeFactor (P.param x) + 1) * (P.size x + 1) ^ r.timeDeg := by
    calc Q.size (r.map x) + 1
        ≤ r.timeFactor (P.param x) * (P.size x + 1) ^ r.timeDeg + 1 :=
          Nat.add_le_add_right (r.size_le x) 1
      _ ≤ r.timeFactor (P.param x) * (P.size x + 1) ^ r.timeDeg +
            (P.size x + 1) ^ r.timeDeg := Nat.add_le_add_left hpos _
      _ = (r.timeFactor (P.param x) + 1) * (P.size x + 1) ^ r.timeDeg := by ring
  have hpow : (Q.size (r.map x) + 1) ^ c ≤
      (r.timeFactor (P.param x) + 1) ^ c * (P.size x + 1) ^ (r.timeDeg * c) := by
    calc (Q.size (r.map x) + 1) ^ c
        ≤ ((r.timeFactor (P.param x) + 1) * (P.size x + 1) ^ r.timeDeg) ^ c :=
          Nat.pow_le_pow_left hsz c
      _ = (r.timeFactor (P.param x) + 1) ^ c * (P.size x + 1) ^ (r.timeDeg * c) := by
          rw [mul_pow, ← pow_mul]
  have ht1 : r.time x ≤ r.timeFactor (P.param x) * (P.size x + 1) ^ c' :=
    (r.time_le x).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
  have ht2 : A.time (r.map x) ≤
      prefixMax f (r.paramBound (P.param x)) * (r.timeFactor (P.param x) + 1) ^ c *
        (P.size x + 1) ^ c' := by
    calc A.time (r.map x)
        ≤ f (Q.param (r.map x)) * (Q.size (r.map x) + 1) ^ c := hA (r.map x)
      _ ≤ prefixMax f (r.paramBound (P.param x)) *
            ((r.timeFactor (P.param x) + 1) ^ c * (P.size x + 1) ^ (r.timeDeg * c)) :=
          Nat.mul_le_mul (le_prefixMax f (r.param_le x)) hpow
      _ = prefixMax f (r.paramBound (P.param x)) * (r.timeFactor (P.param x) + 1) ^ c *
            (P.size x + 1) ^ (r.timeDeg * c) := by ring
      _ ≤ prefixMax f (r.paramBound (P.param x)) * (r.timeFactor (P.param x) + 1) ^ c *
            (P.size x + 1) ^ c' :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))
  show r.time x + A.time (r.map x) ≤
    (r.timeFactor (P.param x) +
      prefixMax f (r.paramBound (P.param x)) * (r.timeFactor (P.param x) + 1) ^ c) *
      (P.size x + 1) ^ c'
  rw [Nat.add_mul]
  exact Nat.add_le_add ht1 ht2

/-- A kernelization algorithm for a parameterized problem `P`: runs in polynomial time in input
size `P.size x`, preserves membership, and compresses both size and parameter to `bound (P.param x)`. -/
structure ParamKernel {Inst : Type*} (P : ParamProblem Inst) where
  kernel : Inst → Inst
  equiv : ∀ x : Inst, P.mem (kernel x) ↔ P.mem x
  bound : ℕ → ℕ
  size_le : ∀ x : Inst, P.size (kernel x) + P.param (kernel x) ≤ bound (P.param x)
  time : Inst → ℕ
  polyConst : ℕ
  polyDeg : ℕ
  time_le : ∀ x : Inst, time x ≤ polyConst * (P.size x + 1) ^ polyDeg

/-- `P` has a kernelization algorithm. -/
def HasKernel {Inst : Type*} (P : ParamProblem Inst) : Prop :=
  Nonempty (ParamKernel P)

/-- `P` has a polynomial kernel (`bound k ≤ C * (k + 1) ^ d`). -/
def HasPolyKernel {Inst : Type*} (P : ParamProblem Inst) : Prop :=
  ∃ (K : ParamKernel P) (C d : ℕ),
    ∀ x : Inst, P.size (K.kernel x) + P.param (K.kernel x) ≤ C * (P.param x + 1) ^ d

lemma HasPolyKernel.toHasKernel {Inst : Type*} {P : ParamProblem Inst} (h : HasPolyKernel P) :
    HasKernel P := by
  obtain ⟨K, _⟩ := h
  exact ⟨K⟩

/-- A parameterized problem is bounded-decidable if it has a decision algorithm whose runtime
depends only on `(P.size x, P.param x)`. -/
def IsBoundedDecidable {Inst : Type*} (P : ParamProblem Inst) : Prop :=
  ∃ (B : ParamAlg P) (T : ℕ → ℕ → ℕ), ∀ x : Inst, B.time x ≤ T (P.size x) (P.param x)

/-- Upper bound `max_{s ≤ m, p ≤ m} T s p`. -/
def gridMax (T : ℕ → ℕ → ℕ) (m : ℕ) : ℕ :=
  (Finset.range (m + 1)).sup (fun s => (Finset.range (m + 1)).sup (fun p => T s p))

lemma le_gridMax (T : ℕ → ℕ → ℕ) {s p m : ℕ} (hs : s ≤ m) (hp : p ≤ m) :
    T s p ≤ gridMax T m := by
  calc T s p
      ≤ (Finset.range (m + 1)).sup (fun p' => T s p') :=
        Finset.le_sup (f := fun p' => T s p') (Finset.mem_range.mpr (Nat.lt_succ_of_le hp))
    _ ≤ gridMax T m :=
        Finset.le_sup (f := fun s' => (Finset.range (m + 1)).sup (fun p' => T s' p'))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hs))

/-- Constructive FPT algorithm obtained by running kernel `K` followed by base decider `B`. -/
def fptOfKernel {Inst : Type*} {P : ParamProblem Inst}
    (K : ParamKernel P) (B : ParamAlg P) : ParamAlg P where
  decide x := B.decide (K.kernel x)
  correct x := (B.correct (K.kernel x)).trans (K.equiv x)
  time x := K.time x + B.time (K.kernel x)

/-- `[PROVED]` `fptOfKernel` satisfies an explicit FPT runtime bound. -/
theorem fptOfKernel_isFPT {Inst : Type*} {P : ParamProblem Inst}
    (K : ParamKernel P) (B : ParamAlg P) (T : ℕ → ℕ → ℕ)
    (hB : ∀ x : Inst, B.time x ≤ T (P.size x) (P.param x)) :
    IsFPTBound P (fptOfKernel K B)
      (fun k => K.polyConst + gridMax T (K.bound k)) K.polyDeg := by
  intro x
  have hsp : P.size (K.kernel x) + P.param (K.kernel x) ≤ K.bound (P.param x) := K.size_le x
  have hB_le : B.time (K.kernel x) ≤ gridMax T (K.bound (P.param x)) :=
    (hB (K.kernel x)).trans (le_gridMax T (by omega) (by omega))
  have hpow_pos : 1 ≤ (P.size x + 1) ^ K.polyDeg := Nat.one_le_pow _ _ (Nat.succ_pos _)
  change K.time x + B.time (K.kernel x) ≤
    (K.polyConst + gridMax T (K.bound (P.param x))) * (P.size x + 1) ^ K.polyDeg
  rw [Nat.add_mul]
  calc K.time x + B.time (K.kernel x)
      ≤ K.polyConst * (P.size x + 1) ^ K.polyDeg + gridMax T (K.bound (P.param x)) * 1 := by
        simpa using Nat.add_le_add (K.time_le x) hB_le
    _ ≤ K.polyConst * (P.size x + 1) ^ K.polyDeg +
          gridMax T (K.bound (P.param x)) * (P.size x + 1) ^ K.polyDeg :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hpow_pos) _

/-- Constructive kernel obtained from an FPT algorithm `A` via step-bounded simulation for
`(P.size x + 1) ^ (c + 1)` steps: if `A` finishes in time, output constant witness `xYes`/`xNo`;
otherwise `P.size x < f (P.param x)` and we output `x` unchanged. -/
def kernelOfFPT {Inst : Type*} {P : ParamProblem Inst}
    (A : ParamAlg P) (f : ℕ → ℕ) (c : ℕ) (hA : IsFPTBound P A f c)
    (xYes xNo : Inst) (hY : P.mem xYes) (hN : ¬ P.mem xNo) : ParamKernel P where
  kernel x :=
    if A.time x ≤ (P.size x + 1) ^ (c + 1) then
      if A.decide x then xYes else xNo
    else
      x
  equiv x := by
    split_ifs with ht hd
    · exact ⟨fun _ => (A.correct x).mp hd, fun _ => hY⟩
    · have hnot : ¬ P.mem x := fun hm => hd ((A.correct x).mpr hm)
      exact ⟨fun h => absurd h hN, fun hm => absurd hm hnot⟩
    · exact Iff.rfl
  bound k := f k + k + (P.size xYes + P.param xYes) + (P.size xNo + P.param xNo)
  size_le x := by
    split_ifs with ht hd
    · omega
    · omega
    · have hlt : (P.size x + 1) ^ (c + 1) < f (P.param x) * (P.size x + 1) ^ c :=
        lt_of_lt_of_le (Nat.lt_of_not_ge ht) (hA x)
      rw [pow_succ'] at hlt
      have hpos : 0 < (P.size x + 1) ^ c := Nat.pow_pos (Nat.succ_pos _)
      have hsz : P.size x + 1 < f (P.param x) := by
        exact Nat.lt_of_mul_lt_mul_right hlt
      omega
  time x := min (A.time x) ((P.size x + 1) ^ (c + 1)) + 1
  polyConst := 2
  polyDeg := c + 1
  time_le x := by
    have h1 : min (A.time x) ((P.size x + 1) ^ (c + 1)) ≤ (P.size x + 1) ^ (c + 1) :=
      Nat.min_le_right _ _
    have h2 : 1 ≤ (P.size x + 1) ^ (c + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    omega

/-- `[PROVED]` **`fpt_iff_kernelizable`**: A nontrivial, bounded-decidable parameterized problem
is in `FPT` if and only if it has a kernelization algorithm. Both directions are given
explicitly by `kernelOfFPT` and `fptOfKernel`. -/
theorem fpt_iff_kernelizable {Inst : Type*} (P : ParamProblem Inst)
    (hdec : IsBoundedDecidable P)
    (hY : ∃ x : Inst, P.mem x) (hN : ∃ x : Inst, ¬ P.mem x) :
    HasFPTTime P ↔ HasKernel P := by
  constructor
  · rintro ⟨A, f, c, hA⟩
    obtain ⟨xYes, hxYes⟩ := hY
    obtain ⟨xNo, hxNo⟩ := hN
    exact ⟨kernelOfFPT A f c hA xYes xNo hxYes hxNo⟩
  · rintro ⟨K⟩
    obtain ⟨B, T, hB⟩ := hdec
    exact ⟨fptOfKernel K B, fun k => K.polyConst + gridMax T (K.bound k), K.polyDeg,
      fptOfKernel_isFPT K B T hB⟩

end CoreFramework

/-! ## Section 2: Buss Kernelization & Bounded Search-Tree for `k`-Vertex Cover (`[PROVED]`) -/

section VertexCoverFPT

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `[PROVED]` **Buss High-Degree Rule (`mem_vc_of_deg_gt`)**: Every vertex of degree strictly
greater than `k` must belong to every vertex cover of size at most `k`. -/
theorem mem_vc_of_deg_gt (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {k : ℕ} {v : V}
    (hcov : IsVertexCover G S) (hcard : S.card ≤ k) (hdeg : k < G.degree v) :
    v ∈ S := by
  by_contra hv
  have hsub : G.neighborFinset v ⊆ S := by
    intro w hw
    have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
    exact (hcov v w hadj).resolve_left hv
  have hle : G.degree v ≤ S.card := by
    rw [← G.card_neighborFinset_eq_degree v]
    exact Finset.card_le_card hsub
  omega

/-- Vertices of `G` with degree strictly exceeding `k`. -/
def bussHighDeg (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Finset V :=
  Finset.univ.filter (fun v => k < G.degree v)

/-- Buss-reduced graph obtained by deleting all edges incident to vertices in `bussHighDeg G k`. -/
def bussKernel (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∉ bussHighDeg G k ∧ v ∉ bussHighDeg G k
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩

instance instDecidableRelBussKernel (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    DecidableRel (bussKernel G k).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj u v ∧ u ∉ bussHighDeg G k ∧ v ∉ bussHighDeg G k))

/-- Non-isolated vertices of `G` (vertices of positive degree). -/
def nonIsolated (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter (fun v => 0 < G.degree v)

lemma bussKernel_degree_le (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (v : V) :
    (bussKernel G k).degree v ≤ k := by
  by_cases hv : v ∈ bussHighDeg G k
  · have hemp : (bussKernel G k).neighborFinset v = ∅ := by
      ext w
      simp only [Finset.notMem_empty, iff_false]
      intro hw
      have hadj : (bussKernel G k).Adj v w := ((bussKernel G k).mem_neighborFinset v w).mp hw
      exact hadj.2.1 hv
    rw [← (bussKernel G k).card_neighborFinset_eq_degree v, hemp]
    simp
  · have hsub : (bussKernel G k).neighborFinset v ⊆ G.neighborFinset v := by
      intro w hw
      have hadj := ((bussKernel G k).mem_neighborFinset v w).mp hw
      exact (G.mem_neighborFinset v w).mpr hadj.1
    have hdeg_le : G.degree v ≤ k := by
      simp only [bussHighDeg, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hv
      exact hv
    calc (bussKernel G k).degree v
        = ((bussKernel G k).neighborFinset v).card :=
          ((bussKernel G k).card_neighborFinset_eq_degree v).symm
      _ ≤ (G.neighborFinset v).card := Finset.card_le_card hsub
      _ = G.degree v := G.card_neighborFinset_eq_degree v
      _ ≤ k := hdeg_le

/-- `[PROVED]` **Buss Kernelization Correctness (`buss_kernel_correct`)**:
`G` has a vertex cover of size `≤ k` iff `|bussHighDeg G k| ≤ k` and `bussKernel G k` has a
vertex cover of size `≤ k - |bussHighDeg G k|`. -/
theorem buss_kernel_correct (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (∃ S : Finset V, IsVertexCover G S ∧ S.card ≤ k) ↔
    (bussHighDeg G k).card ≤ k ∧
      ∃ S' : Finset V, IsVertexCover (bussKernel G k) S' ∧
        S'.card ≤ k - (bussHighDeg G k).card := by
  set H := bussHighDeg G k
  constructor
  · rintro ⟨S, hcov, hcard⟩
    have hsub : H ⊆ S := by
      intro v hv
      have hdeg : k < G.degree v := (Finset.mem_filter.mp hv).2
      exact mem_vc_of_deg_gt G hcov hcard hdeg
    have hHle : H.card ≤ k := (Finset.card_le_card hsub).trans hcard
    refine ⟨hHle, S \ H, ?_, ?_⟩
    · intro u v hadj
      rcases hcov u v hadj.1 with hu | hv
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨hu, hadj.2.1⟩)
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨hv, hadj.2.2⟩)
    · rw [Finset.card_sdiff_of_subset hsub]
      exact Nat.sub_le_sub_right hcard H.card
  · rintro ⟨hHle, S', hcov', hcard'⟩
    refine ⟨H ∪ S', ?_, ?_⟩
    · intro u v hadj
      by_cases hu : u ∈ H
      · exact Or.inl (Finset.mem_union_left _ hu)
      · by_cases hv : v ∈ H
        · exact Or.inr (Finset.mem_union_left _ hv)
        · rcases hcov' u v ⟨hadj, hu, hv⟩ with hu' | hv'
          · exact Or.inl (Finset.mem_union_right _ hu')
          · exact Or.inr (Finset.mem_union_right _ hv')
    · calc (H ∪ S').card ≤ H.card + S'.card := Finset.card_union_le H S'
        _ ≤ H.card + (k - H.card) := Nat.add_le_add_left hcard' _
        _ = k := Nat.add_sub_cancel' hHle

/-- `[PROVED]` **Buss Kernel Size Bound (`buss_kernel_size_le`)**:
Whenever `bussKernel G k` has a vertex cover `S'` of size `≤ k - |bussHighDeg G k|`,
it has at most `k ^ 2` edges and at most `k ^ 2 + k` non-isolated vertices. -/
theorem buss_kernel_size_le (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (S' : Finset V) (hcov : IsVertexCover (bussKernel G k) S')
    (hcard : S'.card ≤ k - (bussHighDeg G k).card) :
    (bussKernel G k).edgeFinset.card ≤ k ^ 2 ∧
    (nonIsolated (bussKernel G k)).card ≤ k ^ 2 + k := by
  set G' := bussKernel G k
  have hSk : S'.card ≤ k := hcard.trans (Nat.sub_le k _)
  have hsum_deg : ∑ v ∈ S', G'.degree v ≤ k ^ 2 := by
    calc ∑ v ∈ S', G'.degree v
        ≤ ∑ _v ∈ S', k := Finset.sum_le_sum (fun v _ => bussKernel_degree_le G k v)
      _ = S'.card * k := by simp
      _ ≤ k * k := Nat.mul_le_mul_right k hSk
      _ = k ^ 2 := by ring
  have hedges : G'.edgeFinset.card ≤ k ^ 2 := by
    have hsub : G'.edgeFinset ⊆ S'.biUnion (fun v => G'.incidenceFinset v) := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : G'.Adj u v := G'.mem_edgeFinset.mp he
        rcases hcov u v hadj with hu | hv
        · refine Finset.mem_biUnion.mpr ⟨u, hu, ?_⟩
          rw [SimpleGraph.mem_incidenceFinset]
          exact ⟨G'.mem_edgeSet.mpr hadj, Sym2.mem_mk_left u v⟩
        · refine Finset.mem_biUnion.mpr ⟨v, hv, ?_⟩
          rw [SimpleGraph.mem_incidenceFinset]
          exact ⟨G'.mem_edgeSet.mpr hadj, Sym2.mem_mk_right u v⟩
    calc G'.edgeFinset.card
        ≤ (S'.biUnion (fun v => G'.incidenceFinset v)).card := Finset.card_le_card hsub
      _ ≤ ∑ v ∈ S', (G'.incidenceFinset v).card := Finset.card_biUnion_le
      _ = ∑ v ∈ S', G'.degree v := by
          refine Finset.sum_congr rfl fun v _ => G'.card_incidenceFinset_eq_degree v
      _ ≤ k ^ 2 := hsum_deg
  have hverts : (nonIsolated G').card ≤ k ^ 2 + k := by
    have hsub : nonIsolated G' ⊆ S' ∪ S'.biUnion (fun v => G'.neighborFinset v) := by
      intro u hu
      by_cases huS : u ∈ S'
      · exact Finset.mem_union_left _ huS
      · have hpos : 0 < (G'.neighborFinset u).card := by
          rw [G'.card_neighborFinset_eq_degree u]
          exact (Finset.mem_filter.mp hu).2
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
        have hadj : G'.Adj u v := (G'.mem_neighborFinset u v).mp hv
        have hvS : v ∈ S' := (hcov u v hadj).resolve_left huS
        exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨v, hvS, (G'.mem_neighborFinset v u).mpr hadj.symm⟩)
    calc (nonIsolated G').card
        ≤ (S' ∪ S'.biUnion (fun v => G'.neighborFinset v)).card := Finset.card_le_card hsub
      _ ≤ S'.card + (S'.biUnion (fun v => G'.neighborFinset v)).card := Finset.card_union_le _ _
      _ ≤ S'.card + ∑ v ∈ S', (G'.neighborFinset v).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
      _ = S'.card + ∑ v ∈ S', G'.degree v := by
          congr 1
      _ ≤ k + k ^ 2 := Nat.add_le_add hSk hsum_deg
      _ = k ^ 2 + k := Nat.add_comm _ _
  exact ⟨hedges, hverts⟩

/-- Parameterized Vertex Cover instance on a finite graph `Fin n`. -/
structure VertexCoverInst where
  n : ℕ
  G : SimpleGraph (Fin n)
  decAdj : DecidableRel G.Adj
  k : ℕ

attribute [instance] VertexCoverInst.decAdj

/-- Predicate asserting that `G` has a vertex cover of cardinality at most `k`. -/
def HasVertexCover (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ S : Finset V, IsVertexCover G S ∧ S.card ≤ k

/-- Parameterized `k`-Vertex Cover problem measured by vertex count `n`. -/
def vertexCoverParamProblem : ParamProblem VertexCoverInst where
  size I := I.n
  param I := I.k
  mem I := HasVertexCover I.G I.k

/-- Canonical NO instance for `k`-Vertex Cover (`K_2` with budget `k = 0`). -/
def vcNoInst : VertexCoverInst :=
  ⟨2, ⊤, inferInstance, 0⟩

lemma vcNoInst_not_mem : ¬ vertexCoverParamProblem.mem vcNoInst := by
  rintro ⟨S, hcov, hcard⟩
  have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
  have hadj : (⊤ : SimpleGraph (Fin 2)).Adj (0 : Fin 2) (1 : Fin 2) := by decide
  have h := hcov (0 : Fin 2) (1 : Fin 2) hadj
  rw [hS] at h
  rcases h with h | h <;> exact Finset.notMem_empty _ h

/-- Concrete Buss kernelization operator on `VertexCoverInst`: removes high-degree vertices and
all resulting isolated vertices, returning `vcNoInst` whenever the budget or edge bound fails.
*(Uses `noncomputable` `Fintype.equivFin` and `Classical.decRel _` to re-index the induced subgraph
onto `Fin U.card`.)* -/
noncomputable def bussKernelInst (I : VertexCoverInst) : VertexCoverInst :=
  let H := bussHighDeg I.G I.k
  if H.card ≤ I.k then
    let G' := bussKernel I.G I.k
    let k' := I.k - H.card
    if G'.edgeFinset.card ≤ k' * I.k then
      let U := nonIsolated G'
      let e : U ≃ Fin U.card := (Fintype.equivFin U).trans (finCongr (Fintype.card_coe U))
      ⟨U.card, SimpleGraph.comap (fun i => e.symm i) (G'.induce (U : Set (Fin I.n))),
        Classical.decRel _, k'⟩
    else
      vcNoInst
  else
    vcNoInst

/-- `[PROVED]` **`vertexCover_hasPolyKernel`**: `k`-Vertex Cover has a quadratic polynomial
kernel (via `bussKernelInst`, with `bound k = 2 * k ^ 2 + k + 2` via handshaking on
`|E'| ≤ k' * k`, hence `size + param ≤ 4 * (k + 1) ^ 2`; compare the sharper `buss_kernel_size_le`
bound of `≤ k ^ 2` edges and `≤ k ^ 2 + k` non-isolated vertices on YES instances).
*(Declared `time := (I.n + 1) ^ 2` is an abstract cost bound; see module header.)* -/
theorem vertexCover_hasPolyKernel : HasPolyKernel vertexCoverParamProblem := by
  classical
  let K : ParamKernel vertexCoverParamProblem :=
    { kernel := bussKernelInst
      equiv := fun I => by
        by_cases hH : (bussHighDeg I.G I.k).card ≤ I.k
        · by_cases hedge :
              (bussKernel I.G I.k).edgeFinset.card ≤ (I.k - (bussHighDeg I.G I.k).card) * I.k
          · have hkeq : bussKernelInst I =
                let U := nonIsolated (bussKernel I.G I.k)
                let e : U ≃ Fin U.card := (Fintype.equivFin U).trans (finCongr (Fintype.card_coe U))
                ⟨U.card, SimpleGraph.comap (fun i => e.symm i)
                  ((bussKernel I.G I.k).induce (U : Set (Fin I.n))),
                  Classical.decRel _, I.k - (bussHighDeg I.G I.k).card⟩ := by
              unfold bussKernelInst
              simp only [if_pos hH, if_pos hedge]
            rw [hkeq]
            change HasVertexCover _ (I.k - (bussHighDeg I.G I.k).card) ↔ HasVertexCover I.G I.k
            simp only [HasVertexCover]
            rw [buss_kernel_correct I.G I.k]
            simp only [hH, true_and]
            set G' := bussKernel I.G I.k
            set U := nonIsolated G'
            set e : U ≃ Fin U.card := (Fintype.equivFin U).trans (finCongr (Fintype.card_coe U))
            constructor
            · rintro ⟨T, hTcov, hTcard⟩
              let S' : Finset (Fin I.n) := T.image (fun x => (e.symm x).val)
              refine ⟨S', ?_, ?_⟩
              · intro u v hadj
                have hu : u ∈ U := by
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
                  rw [← G'.card_neighborFinset_eq_degree u]
                  exact Finset.card_pos.mpr ⟨v, (G'.mem_neighborFinset u v).mpr hadj⟩
                have hv : v ∈ U := by
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
                  rw [← G'.card_neighborFinset_eq_degree v]
                  exact Finset.card_pos.mpr ⟨u, (G'.mem_neighborFinset v u).mpr hadj.symm⟩
                have hadj' : (SimpleGraph.comap (fun i => e.symm i) (G'.induce (U : Set (Fin I.n)))).Adj
                    (e ⟨u, hu⟩) (e ⟨v, hv⟩) := by
                  simpa using hadj
                rcases hTcov (e ⟨u, hu⟩) (e ⟨v, hv⟩) hadj' with hu' | hv'
                · exact Or.inl (Finset.mem_image.mpr ⟨e ⟨u, hu⟩, hu', by simp⟩)
                · exact Or.inr (Finset.mem_image.mpr ⟨e ⟨v, hv⟩, hv', by simp⟩)
              · exact (Finset.card_image_le).trans hTcard
            · rintro ⟨S', hS'cov, hS'card⟩
              refine ⟨Finset.univ.filter (fun i : Fin U.card => (e.symm i).val ∈ S'), ?_, ?_⟩
              · intro i j hadj
                have hadj' : G'.Adj (e.symm i).val (e.symm j).val := hadj
                rcases hS'cov _ _ hadj' with hi | hj
                · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
                · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
              · have hinj : Set.InjOn (fun i : Fin U.card => (e.symm i).val)
                    (Finset.univ.filter (fun i : Fin U.card => (e.symm i).val ∈ S') : Set _) := by
                  intro a _ b _ hab
                  apply e.symm.injective
                  exact Subtype.ext hab
                have hsub : (Finset.univ.filter (fun i : Fin U.card => (e.symm i).val ∈ S')).image
                    (fun i : Fin U.card => (e.symm i).val) ⊆ S' := by
                  intro v hv
                  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
                  exact (Finset.mem_filter.mp hi).2
                calc (Finset.univ.filter (fun i : Fin U.card => (e.symm i).val ∈ S')).card
                    = ((Finset.univ.filter (fun i : Fin U.card => (e.symm i).val ∈ S')).image
                        (fun i : Fin U.card => (e.symm i).val)).card :=
                      (Finset.card_image_of_injOn hinj).symm
                  _ ≤ S'.card := Finset.card_le_card hsub
                  _ ≤ I.k - (bussHighDeg I.G I.k).card := hS'card
          · have hkeq : bussKernelInst I = vcNoInst := by
              unfold bussKernelInst; simp only [if_pos hH, if_neg hedge]
            rw [hkeq]
            constructor
            · intro hno; exact absurd hno vcNoInst_not_mem
            · intro h
              obtain ⟨_, S', hS'cov, hS'card⟩ := (buss_kernel_correct I.G I.k).mp h
              set G' := bussKernel I.G I.k
              have hsub : G'.edgeFinset ⊆ S'.biUnion (fun v => G'.incidenceFinset v) := by
                intro e he
                induction e using Sym2.ind with
                | _ u v =>
                  have hadj : G'.Adj u v := G'.mem_edgeFinset.mp he
                  rcases hS'cov u v hadj with hu | hv
                  · refine Finset.mem_biUnion.mpr ⟨u, hu, ?_⟩
                    rw [SimpleGraph.mem_incidenceFinset]
                    exact ⟨G'.mem_edgeSet.mpr hadj, Sym2.mem_mk_left u v⟩
                  · refine Finset.mem_biUnion.mpr ⟨v, hv, ?_⟩
                    rw [SimpleGraph.mem_incidenceFinset]
                    exact ⟨G'.mem_edgeSet.mpr hadj, Sym2.mem_mk_right u v⟩
              have hle : G'.edgeFinset.card ≤ (I.k - (bussHighDeg I.G I.k).card) * I.k := by
                calc G'.edgeFinset.card
                    ≤ (S'.biUnion (fun v => G'.incidenceFinset v)).card := Finset.card_le_card hsub
                  _ ≤ ∑ v ∈ S', (G'.incidenceFinset v).card := Finset.card_biUnion_le
                  _ = ∑ v ∈ S', G'.degree v :=
                      Finset.sum_congr rfl fun v _ => G'.card_incidenceFinset_eq_degree v
                  _ ≤ ∑ _v ∈ S', I.k :=
                      Finset.sum_le_sum fun v _ => bussKernel_degree_le I.G I.k v
                  _ = S'.card * I.k := by simp
                  _ ≤ (I.k - (bussHighDeg I.G I.k).card) * I.k := Nat.mul_le_mul_right I.k hS'card
              exact absurd hle hedge
        · have hkeq : bussKernelInst I = vcNoInst := by
            unfold bussKernelInst; simp only [if_neg hH]
          rw [hkeq]
          constructor
          · intro hno; exact absurd hno vcNoInst_not_mem
          · intro h
            exact absurd ((buss_kernel_correct I.G I.k).mp h).1 hH
      bound := fun k => 2 * k ^ 2 + k + 2
      size_le := fun I => by
        by_cases hH : (bussHighDeg I.G I.k).card ≤ I.k
        · by_cases hedge :
              (bussKernel I.G I.k).edgeFinset.card ≤ (I.k - (bussHighDeg I.G I.k).card) * I.k
          · have hkeq : bussKernelInst I =
                let U := nonIsolated (bussKernel I.G I.k)
                let e : U ≃ Fin U.card := (Fintype.equivFin U).trans (finCongr (Fintype.card_coe U))
                ⟨U.card, SimpleGraph.comap (fun i => e.symm i)
                  ((bussKernel I.G I.k).induce (U : Set (Fin I.n))),
                  Classical.decRel _, I.k - (bussHighDeg I.G I.k).card⟩ := by
              unfold bussKernelInst
              simp only [if_pos hH, if_pos hedge]
            rw [hkeq]
            change (nonIsolated (bussKernel I.G I.k)).card +
              (I.k - (bussHighDeg I.G I.k).card) ≤ 2 * I.k ^ 2 + I.k + 2
            set G' := bussKernel I.G I.k
            set U := nonIsolated G'
            have hsum_deg : ∑ v : Fin I.n, G'.degree v = 2 * G'.edgeFinset.card :=
              G'.sum_degrees_eq_twice_card_edges
            have hU_le : U.card ≤ ∑ v : Fin I.n, G'.degree v := by
              calc U.card
                  = ∑ _v ∈ U, 1 := by simp
                _ ≤ ∑ v ∈ U, G'.degree v :=
                    Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
                _ ≤ ∑ v : Fin I.n, G'.degree v :=
                    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
            have hk' : I.k - (bussHighDeg I.G I.k).card ≤ I.k := Nat.sub_le _ _
            have hU_sq : U.card ≤ 2 * I.k ^ 2 := by
              calc U.card ≤ 2 * G'.edgeFinset.card := hU_le.trans (le_of_eq hsum_deg)
                _ ≤ 2 * ((I.k - (bussHighDeg I.G I.k).card) * I.k) := Nat.mul_le_mul_left 2 hedge
                _ ≤ 2 * (I.k * I.k) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right I.k hk')
                _ = 2 * I.k ^ 2 := by ring
            nlinarith
          · have hkeq : bussKernelInst I = vcNoInst := by
              unfold bussKernelInst; simp only [if_pos hH, if_neg hedge]
            rw [hkeq]; simp [vertexCoverParamProblem, vcNoInst]
        · have hkeq : bussKernelInst I = vcNoInst := by
            unfold bussKernelInst; simp only [if_neg hH]
          rw [hkeq]; simp [vertexCoverParamProblem, vcNoInst]
      time := fun I => (I.n + 1) ^ 2
      polyConst := 1
      polyDeg := 2
      time_le := fun I => by simp [vertexCoverParamProblem] }
  refine ⟨K, 4, 2, fun I => ?_⟩
  have hle : vertexCoverParamProblem.size (K.kernel I) +
      vertexCoverParamProblem.param (K.kernel I) ≤ 2 * I.k ^ 2 + I.k + 2 := K.size_le I
  change _ ≤ 4 * (I.k + 1) ^ 2
  nlinarith

/-- Edge-list coverage predicate: every directed pair `e ∈ edges` has an endpoint in `S`. -/
def CoversEdges {α : Type*} (edges : List (α × α)) (S : Finset α) : Prop :=
  ∀ e ∈ edges, e.1 ∈ S ∨ e.2 ∈ S

/-- Classic `O(2^k |E|)` bounded search-tree algorithm for `k`-Vertex Cover on an edge list:
for the first uncovered edge `(u, v)`, branch on placing either `u` or `v` into the cover and
deleting all edges incident to the chosen vertex. -/
def vcBranchSolve {α : Type*} [DecidableEq α] : ℕ → List (α × α) → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | k + 1, (u, v) :: rest =>
      vcBranchSolve k (rest.filter (fun e => e.1 != u && e.2 != u)) ||
      vcBranchSolve k (rest.filter (fun e => e.1 != v && e.2 != v))

/-- Exact recursive-call count of `vcBranchSolve`. -/
def vcBranchCalls {α : Type*} [DecidableEq α] : ℕ → List (α × α) → ℕ
  | _, [] => 1
  | 0, _ :: _ => 1
  | k + 1, (u, v) :: rest =>
      1 + vcBranchCalls k (rest.filter (fun e => e.1 != u && e.2 != u)) +
          vcBranchCalls k (rest.filter (fun e => e.1 != v && e.2 != v))

/-- Exact edge-scan work count of `vcBranchSolve`. -/
def vcBranchWork {α : Type*} [DecidableEq α] : ℕ → List (α × α) → ℕ
  | _, [] => 1
  | 0, _ :: _ => 1
  | k + 1, (u, v) :: rest =>
      (rest.length + 1) +
        vcBranchWork k (rest.filter (fun e => e.1 != u && e.2 != u)) +
        vcBranchWork k (rest.filter (fun e => e.1 != v && e.2 != v))

/-- `[PROVED]` **`vcBranchSolve_correct_edges`**: `vcBranchSolve k edges = true` iff `edges`
can be covered by at most `k` vertices. -/
theorem vcBranchSolve_correct_edges {α : Type*} [DecidableEq α] :
    ∀ (k : ℕ) (edges : List (α × α)),
      vcBranchSolve k edges = true ↔ ∃ S : Finset α, S.card ≤ k ∧ CoversEdges edges S
  | k, [] => by
      simp only [vcBranchSolve, true_iff, CoversEdges, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true, and_true]
      exact ⟨∅, by simp⟩
  | 0, e :: rest => by
      simp only [vcBranchSolve, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro S hcard hcov
      have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      have h := hcov e List.mem_cons_self
      simp [hS] at h
  | k + 1, (u, v) :: rest => by
      simp only [vcBranchSolve, Bool.or_eq_true]
      rw [vcBranchSolve_correct_edges k, vcBranchSolve_correct_edges k]
      have hbranch : ∀ (w : α),
          (∃ S' : Finset α, S'.card ≤ k ∧
              CoversEdges (rest.filter (fun e => e.1 != w && e.2 != w)) S') ↔
          ∃ S : Finset α, S.card ≤ k + 1 ∧ w ∈ S ∧ CoversEdges rest S := by
        intro w
        constructor
        · rintro ⟨S', hcard', hcov'⟩
          refine ⟨insert w S', ?_, Finset.mem_insert_self w S', ?_⟩
          · exact (Finset.card_insert_le w S').trans (Nat.add_le_add_right hcard' 1)
          · intro e he
            by_cases h1 : e.1 = w
            · exact Or.inl (by simp [h1])
            · by_cases h2 : e.2 = w
              · exact Or.inr (by simp [h2])
              · have hmem : e ∈ rest.filter (fun e' => e'.1 != w && e'.2 != w) := by
                  simp [List.mem_filter, he, h1, h2]
                rcases hcov' e hmem with h1' | h2'
                · exact Or.inl (Finset.mem_insert_of_mem h1')
                · exact Or.inr (Finset.mem_insert_of_mem h2')
        · rintro ⟨S, hcard, hw, hcov⟩
          refine ⟨S.erase w, ?_, ?_⟩
          · rw [Finset.card_erase_of_mem hw]; omega
          · intro e he
            have ⟨hrest, hcond⟩ := List.mem_filter.mp he
            simp only [Bool.and_eq_true, bne_iff_ne] at hcond
            rcases hcov e hrest with h1 | h2
            · exact Or.inl (Finset.mem_erase.mpr ⟨hcond.1, h1⟩)
            · exact Or.inr (Finset.mem_erase.mpr ⟨hcond.2, h2⟩)
      rw [hbranch u, hbranch v]
      constructor
      · rintro (⟨S, hcard, hu, hcov⟩ | ⟨S, hcard, hv, hcov⟩)
        · exact ⟨S, hcard, fun e he => by
            rcases List.mem_cons.mp he with rfl | hrest
            · exact Or.inl hu
            · exact hcov e hrest⟩
        · exact ⟨S, hcard, fun e he => by
            rcases List.mem_cons.mp he with rfl | hrest
            · exact Or.inr hv
            · exact hcov e hrest⟩
      · rintro ⟨S, hcard, hcov⟩
        have huv := hcov (u, v) List.mem_cons_self
        have hrest : CoversEdges rest S := fun e he => hcov e (List.mem_cons_of_mem _ he)
        rcases huv with hu | hv
        · exact Or.inl ⟨S, hcard, hu, hrest⟩
        · exact Or.inr ⟨S, hcard, hv, hrest⟩

/-- `[PROVED]` **`vcBranchSolve_calls_le`**: `vcBranchSolve` performs at most `2 ^ (k + 1) - 1`
recursive calls and at most `(2 ^ (k + 1) - 1) * (|E| + 1)` total edge-scan work. -/
theorem vcBranchSolve_calls_le {α : Type*} [DecidableEq α] :
    ∀ (k : ℕ) (edges : List (α × α)),
      vcBranchCalls k edges ≤ 2 ^ (k + 1) - 1 ∧
      vcBranchWork k edges ≤ (2 ^ (k + 1) - 1) * (edges.length + 1)
  | k, [] => by
      simp only [vcBranchCalls, vcBranchWork, List.length_nil, zero_add, mul_one]
      have h2 : 2 ≤ 2 ^ (k + 1) := by
        calc 2 = 2 ^ 1 := by simp
          _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  | 0, _ :: _ => by
      simp [vcBranchCalls, vcBranchWork]
  | k + 1, (u, v) :: rest => by
      have ih1 := vcBranchSolve_calls_le k (rest.filter (fun e => e.1 != u && e.2 != u))
      have ih2 := vcBranchSolve_calls_le k (rest.filter (fun e => e.1 != v && e.2 != v))
      have hlen1 : (rest.filter (fun e => e.1 != u && e.2 != u)).length ≤ rest.length :=
        List.length_filter_le _ _
      have hlen2 : (rest.filter (fun e => e.1 != v && e.2 != v)).length ≤ rest.length :=
        List.length_filter_le _ _
      have hp : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      have hpow : 2 ^ (k + 2) - 1 = 1 + (2 ^ (k + 1) - 1) + (2 ^ (k + 1) - 1) := by
        rw [show 2 ^ (k + 2) = 2 * 2 ^ (k + 1) by ring]
        omega
      constructor
      · simp only [vcBranchCalls]
        omega
      · simp only [vcBranchWork, List.length_cons]
        have hw1 : vcBranchWork k (rest.filter (fun e => e.1 != u && e.2 != u)) ≤
            (2 ^ (k + 1) - 1) * (rest.length + 1 + 1) :=
          ih1.2.trans (Nat.mul_le_mul_left _ (by omega))
        have hw2 : vcBranchWork k (rest.filter (fun e => e.1 != v && e.2 != v)) ≤
            (2 ^ (k + 1) - 1) * (rest.length + 1 + 1) :=
          ih2.2.trans (Nat.mul_le_mul_left _ (by omega))
        rw [hpow, Nat.add_mul, Nat.add_mul, one_mul]
        omega

/-- Computable unordered-edge list of a finite simple graph on `Fin n` (each edge listed once
with `u < v`). -/
def graphEdgeList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun u =>
    (List.finRange n).filterMap fun v =>
      if u < v ∧ G.Adj u v then some (u, v) else none

lemma mem_graphEdgeList_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) :
    (u, v) ∈ graphEdgeList G ↔ u < v ∧ G.Adj u v := by
  simp only [graphEdgeList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
  constructor
  · rintro ⟨u', v', hv'⟩
    split_ifs at hv' with h
    · simp only [Option.some.injEq, Prod.mk.injEq] at hv'
      rcases hv' with ⟨rfl, rfl⟩
      exact h
  · intro h
    exact ⟨u, v, by simp [h]⟩

lemma coversEdges_graphEdgeList_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) :
    CoversEdges (graphEdgeList G) S ↔ IsVertexCover G S := by
  constructor
  · intro h u v hadj
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · exact h (u, v) ((mem_graphEdgeList_iff G u v).mpr ⟨hlt, hadj⟩)
    · exact absurd hadj (G.loopless.irrefl u)
    · exact (h (v, u) ((mem_graphEdgeList_iff G v u).mpr ⟨hgt, hadj.symm⟩)).symm
  · intro h e he
    have hadj := ((mem_graphEdgeList_iff G e.1 e.2).mp he).2
    exact h e.1 e.2 hadj

lemma graphEdgeList_nodup {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (graphEdgeList G).Nodup := by
  unfold graphEdgeList
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => ?_, ?_⟩
  · apply List.Nodup.filterMap _ (List.nodup_finRange n)
    intro a b c ha hb
    split_ifs at ha hb with h1 h2
    · simp only [Option.mem_def, Option.some.injEq] at ha hb
      exact congrArg Prod.snd (ha.trans hb.symm)
    · simp at hb
    · simp at ha
    · simp at ha
  · refine (List.nodup_finRange n).pairwise_of_forall_ne ?_
    intro u₁ _ u₂ _ hne p hp₁ hp₂
    simp only [List.mem_filterMap, List.mem_finRange, true_and] at hp₁ hp₂
    obtain ⟨v₁, hv₁⟩ := hp₁
    obtain ⟨v₂, hv₂⟩ := hp₂
    split_ifs at hv₁ with h1
    · split_ifs at hv₂ with h2
      · simp only [Option.some.injEq] at hv₁ hv₂
        have : u₁ = u₂ := congrArg Prod.fst (hv₁.trans hv₂.symm)
        exact hne this

lemma graphEdgeList_length_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (graphEdgeList G).length = G.edgeFinset.card := by
  have hnd := graphEdgeList_nodup G
  have hcard : (graphEdgeList G).toFinset.card = (graphEdgeList G).length :=
    List.toFinset_card_of_nodup hnd
  rw [← hcard]
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    have hmem := (mem_graphEdgeList_iff G p.1 p.2).mp (List.mem_toFinset.mp hp)
    exact G.mem_edgeFinset.mpr hmem.2
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 := ((mem_graphEdgeList_iff G p₁.1 p₁.2).mp (List.mem_toFinset.mp hp₁)).1
    have h2 := ((mem_graphEdgeList_iff G p₂.1 p₂.2).mp (List.mem_toFinset.mp hp₂)).1
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Prod.ext ha hb
    · exfalso
      rw [ha, hb] at h1
      exact lt_asymm h1 h2
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := G.mem_edgeFinset.mp he
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · exact ⟨(u, v), List.mem_toFinset.mpr ((mem_graphEdgeList_iff G u v).mpr ⟨hlt, hadj⟩), rfl⟩
      · exact absurd hadj (G.loopless.irrefl u)
      · refine ⟨(v, u), List.mem_toFinset.mpr
          ((mem_graphEdgeList_iff G v u).mpr ⟨hgt, hadj.symm⟩), ?_⟩
        exact Sym2.eq_swap

/-- `[PROVED]` **`vcBranchSolve_correct`**: On any finite simple graph `G` on `Fin n`,
`vcBranchSolve k (graphEdgeList G) = true` iff `G` has a vertex cover of size `≤ k`. -/
theorem vcBranchSolve_correct {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    vcBranchSolve k (graphEdgeList G) = true ↔ HasVertexCover G k := by
  rw [vcBranchSolve_correct_edges]
  constructor
  · rintro ⟨S, hcard, hcov⟩
    exact ⟨S, (coversEdges_graphEdgeList_iff G S).mp hcov, hcard⟩
  · rintro ⟨S, hcov, hcard⟩
    exact ⟨S, hcard, (coversEdges_graphEdgeList_iff G S).mpr hcov⟩

/-- `[PROVED]` Exact `O(2^k |E|)` work bound for `vcBranchSolve` on a finite simple graph. -/
theorem vcBranchSolve_graph_work_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    vcBranchCalls k (graphEdgeList G) ≤ 2 ^ (k + 1) - 1 ∧
    vcBranchWork k (graphEdgeList G) ≤ (2 ^ (k + 1) - 1) * (G.edgeFinset.card + 1) := by
  have h := vcBranchSolve_calls_le k (graphEdgeList G)
  rw [graphEdgeList_length_eq] at h
  exact h

end VertexCoverFPT

/-! ## Section 3: Sunflower Kernelization for `d`-Hitting Set (`[PROVED]`) -/

section SunflowerHittingSet

/-- A finite set `H` hits a family `F` of sets if it intersects every set in `F`. -/
def IsHittingSet {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (H : Finset α) : Prop :=
  ∀ A ∈ F, (H ∩ A).Nonempty

/-- `F` has a hitting set of cardinality at most `k`. -/
def HasHittingSet {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (k : ℕ) : Prop :=
  ∃ H : Finset α, H.card ≤ k ∧ IsHittingSet F H

/-- `[PROVED]` **`sunflower_hittingSet_equiv`**: If `S ⊆ F` is a `(k + 1)`-sunflower with core
`core` (for `k ≥ 1`), then replacing `S` by `{core}` preserves the existence of a hitting set of
size at most `k`. -/
theorem sunflower_hittingSet_equiv {α : Type*} [DecidableEq α]
    (F S : Finset (Finset α)) (core : Finset α) (k : ℕ)
    (hk : 1 ≤ k) (hSF : S ⊆ F) (hScard : S.card = k + 1) (hsf : IsSunflower S core) :
    HasHittingSet F k ↔ HasHittingSet (insert core (F \ S)) k := by
  constructor
  · rintro ⟨H, hHcard, hhit⟩
    refine ⟨H, hHcard, ?_⟩
    intro B hB
    rcases Finset.mem_insert.mp hB with hBcore | hBdiff
    · rw [hBcore]
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hdisj_core : Disjoint H core := Finset.disjoint_iff_inter_eq_empty.mpr hempty
      have hpetal_hit : ∀ A ∈ S, 1 ≤ (H ∩ (A \ core)).card := by
        intro A hA
        obtain ⟨x, hx⟩ := hhit A (hSF hA)
        have ⟨hxH, hxA⟩ := Finset.mem_inter.mp hx
        have hxC : x ∉ core := Finset.disjoint_left.mp hdisj_core hxH
        exact Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxH, Finset.mem_sdiff.mpr ⟨hxA, hxC⟩⟩⟩
      have hpw : (S : Set (Finset α)).PairwiseDisjoint (fun A => H ∩ (A \ core)) := by
        intro A hA B hB hAB
        exact (hsf.disjoint_sdiff hA hB hAB).mono Finset.inter_subset_right Finset.inter_subset_right
      have hsub : S.biUnion (fun A => H ∩ (A \ core)) ⊆ H := by
        intro x hx
        obtain ⟨A, _, hxA⟩ := Finset.mem_biUnion.mp hx
        exact (Finset.mem_inter.mp hxA).1
      have hge : k + 1 ≤ H.card := by
        calc k + 1 = S.card := hScard.symm
          _ = ∑ _A ∈ S, 1 := by simp
          _ ≤ ∑ A ∈ S, (H ∩ (A \ core)).card := Finset.sum_le_sum hpetal_hit
          _ = (S.biUnion (fun A => H ∩ (A \ core))).card := (Finset.card_biUnion hpw).symm
          _ ≤ H.card := Finset.card_le_card hsub
      omega
    · exact hhit B (Finset.mem_sdiff.mp hBdiff).1
  · rintro ⟨H, hHcard, hhit⟩
    refine ⟨H, hHcard, ?_⟩
    intro A hA
    by_cases hAS : A ∈ S
    · obtain ⟨x, hx⟩ := hhit core (Finset.mem_insert_self core _)
      have ⟨hxH, hxC⟩ := Finset.mem_inter.mp hx
      have hsub : core ⊆ A := hsf.subset_of_mem (by omega) hAS
      exact ⟨x, Finset.mem_inter.mpr ⟨hxH, hsub hxC⟩⟩
    · exact hhit A (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hA, hAS⟩))

/-- `[PROVED]` **`dHittingSet_sunflower_kernel_exists`**: Using
`MonotoneCircuitClique.erdos_rado_sunflower`, every `d`-Hitting Set instance `(F, k)` with `k ≥ 1`
has an equivalent instance `F'` with all sets of cardinality `≤ d`, every set of `F'` a subset
of some set of `F`, and `F'.card ≤ d! * k ^ d`. -/
theorem dHittingSet_sunflower_kernel_exists {α : Type*} [DecidableEq α] :
    ∀ (m : ℕ) (d k : ℕ), 1 ≤ k →
      ∀ (F : Finset (Finset α)),
        F.card ≤ m →
        (∀ A ∈ F, A.card ≤ d) →
        ∃ F' : Finset (Finset α),
          (∀ B ∈ F', B.card ≤ d) ∧
          (∀ B ∈ F', ∃ A ∈ F, B ⊆ A) ∧
          (HasHittingSet F k ↔ HasHittingSet F' k) ∧
          F'.card ≤ d.factorial * k ^ d
  | m, d, k, hk, F, hm, hle => by
      by_cases hsmall : F.card ≤ sunflowerBound d (k + 1)
      · refine ⟨F, hle, fun B hB => ⟨B, hB, Finset.Subset.rfl⟩, Iff.rfl, ?_⟩
        simpa [sunflowerBound] using hsmall
      · have hgt : sunflowerBound d (k + 1) < F.card := Nat.lt_of_not_ge hsmall
        obtain ⟨S, hSF, hScard, core, hsf⟩ :=
          erdos_rado_sunflower d (by omega : 2 ≤ k + 1) F hle hgt
        let F₁ : Finset (Finset α) := insert core (F \ S)
        have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨A₀, hA₀S⟩ := hS_ne
        have hcore_sub : core ⊆ A₀ := hsf.subset_of_mem (by omega) hA₀S
        have hF₁_le : ∀ B ∈ F₁, B.card ≤ d := by
          intro B hB
          rcases Finset.mem_insert.mp hB with rfl | hBdiff
          · exact (Finset.card_le_card hcore_sub).trans (hle A₀ (hSF hA₀S))
          · exact hle B (Finset.mem_sdiff.mp hBdiff).1
        have hF₁_card_lt : F₁.card < F.card := by
          have h1 : F₁.card ≤ (F \ S).card + 1 := Finset.card_insert_le core (F \ S)
          have h2 : (F \ S).card = F.card - S.card := Finset.card_sdiff_of_subset hSF
          have h3 : S.card ≤ F.card := Finset.card_le_card hSF
          omega
        match m with
        | 0 => omega
        | m' + 1 =>
          have hF₁_m : F₁.card ≤ m' := by omega
          obtain ⟨F', hF'le, hF'sub, hF'eq, hF'card⟩ :=
            dHittingSet_sunflower_kernel_exists m' d k hk F₁ hF₁_m hF₁_le
          refine ⟨F', hF'le, ?_, (sunflower_hittingSet_equiv F S core k hk hSF hScard hsf).trans hF'eq,
            hF'card⟩
          intro B hB
          obtain ⟨C, hCF₁, hBC⟩ := hF'sub B hB
          rcases Finset.mem_insert.mp hCF₁ with rfl | hCdiff
          · exact ⟨A₀, hSF hA₀S, hBC.trans hcore_sub⟩
          · exact ⟨C, (Finset.mem_sdiff.mp hCdiff).1, hBC⟩

end SunflowerHittingSet

/-! ## Section 4: Alon–Yuster–Zwick (1995) Color-Coding for `k`-Path (`[PROVED]`) -/

section ColorCoding

/-- A simple `k`-path (on `k` distinct vertices) in a simple graph `G`. -/
def IsSimplePath {V : Type*} (G : SimpleGraph V) {k : ℕ} (p : Fin k → V) : Prop :=
  Function.Injective p ∧ ∀ i : Fin k, (h : i.val + 1 < k) → G.Adj (p i) (p ⟨i.val + 1, h⟩)

/-- `G` contains a simple path on `k` vertices. -/
def HasSimplePath {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ p : Fin k → V, IsSimplePath G p

/-- A path `p : Fin k → V` is colorful under `col : V → Fin k` if all its vertices receive
pairwise distinct colors. -/
def IsColorful {V : Type*} {k : ℕ} (col : V → Fin k) (p : Fin k → V) : Prop :=
  Function.Injective (col ∘ p)

/-- `G` contains a colorful simple `k`-path under coloring `col`. -/
def HasColorfulPath {V : Type*} (G : SimpleGraph V) {k : ℕ} (col : V → Fin k) : Prop :=
  ∃ p : Fin k → V, IsSimplePath G p ∧ IsColorful col p

/-- Computable adjacency list of vertex `v` in a simple graph `G` on `Fin n`. -/
def adjList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun u => decide (G.Adj u v))

lemma mem_adjList_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n) :
    u ∈ adjList G v ↔ G.Adj u v := by
  simp [adjList]

lemma adjList_length_eq_degree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) : (adjList G v).length = G.degree v := by
  have hnd : (adjList G v).Nodup := (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd, ← G.card_neighborFinset_eq_degree v]
  congr 1
  ext u
  rw [List.mem_toFinset, mem_adjList_iff, G.mem_neighborFinset]
  exact G.adj_comm u v

/-- Bitmask DP table for Alon–Yuster–Zwick (1995) color-coding:
`colorfulPathTable G col t mask v = true` iff `G` has a colorful simple path on `t + 1` vertices
ending at `v` whose exact set of colors is encoded by the bitmask `mask`. -/
def colorfulPathTable {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (col : Fin n → Fin k) : ℕ → ℕ → Fin n → Bool
  | 0, mask, v => decide (mask = 1 <<< (col v).val)
  | t + 1, mask, v =>
      mask.testBit (col v).val &&
        (adjList G v).any (fun u => colorfulPathTable G col t (mask ^^^ (1 <<< (col v).val)) u)

/-- Bitmask DP solver deciding whether `G` contains a colorful simple `k`-path under `col`. -/
def colorfulPathDP {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (col : Fin n → Fin k) : Bool :=
  match k with
  | 0 => true
  | k' + 1 =>
      (List.finRange n).any fun v =>
        colorfulPathTable G col k' ((1 <<< (k' + 1)) - 1) v

private lemma testBit_one_shiftLeft (c j : ℕ) :
    (1 <<< c).testBit j = decide (c = j) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

private lemma testBit_xor_singleton {mask c j : ℕ} (hc : mask.testBit c = true) :
    (mask ^^^ (1 <<< c)).testBit j = true ↔ j ≠ c ∧ mask.testBit j = true := by
  rw [Nat.testBit_xor, testBit_one_shiftLeft]
  by_cases hj : c = j
  · subst hj; simp [hc]
  · simp [hj, Ne.symm hj]

/-- Exact correctness invariant of `colorfulPathTable`. -/
theorem colorfulPathTable_iff {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (col : Fin n → Fin k) :
    ∀ (t : ℕ) (mask : ℕ) (v : Fin n),
      colorfulPathTable G col t mask v = true ↔
        ∃ p : Fin (t + 1) → Fin n,
          IsSimplePath G p ∧
          p ⟨t, Nat.lt_succ_self t⟩ = v ∧
          Function.Injective (col ∘ p) ∧
          (∀ c : ℕ, mask.testBit c = true ↔ ∃ i : Fin (t + 1), (col (p i)).val = c)
  | 0, mask, v => by
      simp only [colorfulPathTable, decide_eq_true_eq]
      constructor
      · intro hmask
        subst hmask
        refine ⟨fun _ => v, ⟨?_, fun i hi => by omega⟩, rfl, ?_, ?_⟩
        · intro a b _; exact Fin.ext (by omega)
        · intro a b _; exact Fin.ext (by omega)
        · intro c
          rw [testBit_one_shiftLeft]
          simp [eq_comm]
      · rintro ⟨p, _, hp0, _, hbits⟩
        apply Nat.eq_of_testBit_eq
        intro c
        rw [testBit_one_shiftLeft]
        have h := hbits c
        have h0 : p 0 = v := hp0
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        rw [h]
        constructor
        · rintro ⟨i, hi⟩
          have : i = 0 := Fin.ext (by omega)
          subst this
          simpa [h0] using hi
        · intro hc
          exact ⟨0, by simpa [h0] using hc⟩
  | t + 1, mask, v => by
      simp only [colorfulPathTable, Bool.and_eq_true, List.any_eq_true, mem_adjList_iff]
      constructor
      · rintro ⟨hbit, u, hadj, hrec⟩
        obtain ⟨p, ⟨hpinj, hpstep⟩, hpend, hpcol, hpbits⟩ :=
          (colorfulPathTable_iff G col t (mask ^^^ (1 <<< (col v).val)) u).mp hrec
        have hv_fresh : ∀ i : Fin (t + 1), col (p i) ≠ col v := by
          intro i heq
          have hm : (mask ^^^ (1 <<< (col v).val)).testBit (col v).val = true :=
            (hpbits (col v).val).mpr ⟨i, by rw [heq]⟩
          exact ((testBit_xor_singleton hbit).mp hm).1 rfl
        let q : Fin (t + 2) → Fin n := fun i =>
          if h : i.val < t + 1 then p ⟨i.val, h⟩ else v
        have hq_cast : ∀ i : Fin (t + 1), q i.castSucc = p i := fun i => by
          change (if h : i.val < t + 1 then p ⟨i.val, h⟩ else v) = p i
          rw [dif_pos i.isLt]
        have hq_last : q (Fin.last (t + 1)) = v := by
          simp [q]
        have hq_col : Function.Injective (col ∘ q) := by
          intro i j hij
          refine Fin.lastCases (motive := fun a => (col ∘ q) a = (col ∘ q) j → a = j) ?_
            (fun i' => ?_) i hij
          · intro h1
            refine Fin.lastCases (motive := fun b => (col ∘ q) (Fin.last (t + 1)) = (col ∘ q) b →
              Fin.last (t + 1) = b) (fun _ => rfl) (fun j' h2 => ?_) j h1
            simp only [Function.comp_apply, hq_last, hq_cast] at h2
            exact absurd h2.symm (hv_fresh j')
          · intro h1
            refine Fin.lastCases (motive := fun b => (col ∘ q) i'.castSucc = (col ∘ q) b →
              i'.castSucc = b) (fun h2 => ?_) (fun j' h2 => ?_) j h1
            · simp only [Function.comp_apply, hq_last, hq_cast] at h2
              exact absurd h2 (hv_fresh i')
            · simp only [Function.comp_apply, hq_cast] at h2
              exact congrArg Fin.castSucc (hpcol h2)
        have hq_inj : Function.Injective q := fun i j hij => hq_col (congrArg col hij)
        have hq_step : ∀ i : Fin (t + 2), (h : i.val + 1 < t + 2) →
            G.Adj (q i) (q ⟨i.val + 1, h⟩) := by
          intro i hi
          by_cases hlt : i.val + 1 < t + 1
          · have hi_lt : i.val < t + 1 := by omega
            simp only [q, dif_pos hi_lt, dif_pos hlt]
            exact hpstep ⟨i.val, hi_lt⟩ hlt
          · have hival : i.val = t := by omega
            have hi_lt : i.val < t + 1 := by omega
            have hnot : ¬ (i.val + 1 < t + 1) := hlt
            simp only [q, dif_pos hi_lt, dif_neg hnot]
            have hidx : (⟨i.val, hi_lt⟩ : Fin (t + 1)) = ⟨t, Nat.lt_succ_self t⟩ :=
              Fin.ext hival
            rw [hidx, hpend]
            exact hadj
        have hq_end : q ⟨t + 1, Nat.lt_succ_self (t + 1)⟩ = v := hq_last
        have hq_bits : ∀ c : ℕ, mask.testBit c = true ↔ ∃ i : Fin (t + 2), (col (q i)).val = c := by
          intro c
          by_cases hc : c = (col v).val
          · subst hc
            exact ⟨fun _ => ⟨Fin.last (t + 1), by simp [q]⟩, fun _ => hbit⟩
          · constructor
            · intro hmc
              have hm' : (mask ^^^ (1 <<< (col v).val)).testBit c = true :=
                (testBit_xor_singleton hbit).mpr ⟨hc, hmc⟩
              obtain ⟨i, hi⟩ := (hpbits c).mp hm'
              exact ⟨i.castSucc, by rw [hq_cast]; exact hi⟩
            · rintro ⟨i, hi⟩
              refine Fin.lastCases (motive := fun a => (col (q a)).val = c → mask.testBit c = true)
                (fun h1 => by rw [hq_last] at h1; exact absurd h1.symm hc)
                (fun i' h1 => by
                  rw [hq_cast] at h1
                  have hm' : (mask ^^^ (1 <<< (col v).val)).testBit c = true :=
                    (hpbits c).mpr ⟨i', h1⟩
                  exact ((testBit_xor_singleton hbit).mp hm').2)
                i hi
        exact ⟨q, ⟨hq_inj, hq_step⟩, hq_end, hq_col, hq_bits⟩
      · rintro ⟨q, ⟨_, hqstep⟩, hqend, hqcol, hqbits⟩
        have hbit : mask.testBit (col v).val = true :=
          (hqbits (col v).val).mpr ⟨⟨t + 1, Nat.lt_succ_self _⟩, by rw [hqend]⟩
        let p : Fin (t + 1) → Fin n := Fin.init q
        let u : Fin n := p ⟨t, Nat.lt_succ_self t⟩
        have hadj : G.Adj u v := by
          have hs := hqstep ⟨t, by omega⟩ (show t + 1 < t + 2 by omega)
          have h1 : q ⟨t, by omega⟩ = u := rfl
          have h2 : q ⟨t + 1, by omega⟩ = v := hqend
          simpa [h1, h2] using hs
        refine ⟨hbit, u, hadj, ?_⟩
        rw [colorfulPathTable_iff]
        have hpcol : Function.Injective (col ∘ p) := by
          intro i j hij
          exact Fin.castSucc_inj.mp (hqcol hij)
        have hpinj : Function.Injective p := fun i j hij => hpcol (congrArg col hij)
        have hpstep : ∀ i : Fin (t + 1), (h : i.val + 1 < t + 1) →
            G.Adj (p i) (p ⟨i.val + 1, h⟩) := by
          intro i hi
          exact hqstep i.castSucc (show i.val + 1 < t + 2 by omega)
        have hpbits : ∀ c : ℕ,
            (mask ^^^ (1 <<< (col v).val)).testBit c = true ↔
              ∃ i : Fin (t + 1), (col (p i)).val = c := by
          intro c
          rw [testBit_xor_singleton hbit]
          constructor
          · rintro ⟨hne, hmc⟩
            obtain ⟨i, hi⟩ := (hqbits c).mp hmc
            refine Fin.lastCases (motive := fun x => (col (q x)).val = c → _) ?_ (fun i' => ?_) i hi
            · intro hi_last
              have hql : q (Fin.last (t + 1)) = v := hqend
              rw [hql] at hi_last
              exact absurd hi_last.symm hne
            · intro hi_cast
              exact ⟨i', hi_cast⟩
          · rintro ⟨i', hi'⟩
            have hne : c ≠ (col v).val := by
              intro hc
              have heq : (col ∘ q) i'.castSucc = (col ∘ q) (Fin.last (t + 1)) := by
                apply Fin.ext
                change (col (p i')).val = (col (q ⟨t + 1, Nat.lt_succ_self _⟩)).val
                rw [hi', hc, hqend]
              exact (Fin.castSucc_lt_last i').ne (hqcol heq)
            exact ⟨hne, (hqbits c).mpr ⟨i'.castSucc, hi'⟩⟩
        exact ⟨p, ⟨hpinj, hpstep⟩, rfl, hpcol, hpbits⟩

/-- `[PROVED]` **`colorfulPathDP_correct`**: `colorfulPathDP G col = true` iff `G` has a colorful
simple `k`-path under `col`. -/
theorem colorfulPathDP_correct {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (col : Fin n → Fin k) :
    colorfulPathDP G col = true ↔ HasColorfulPath G col := by
  cases k with
  | zero =>
      simp only [colorfulPathDP, HasColorfulPath, true_iff]
      refine ⟨Fin.elim0, ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i⟩
  | succ k' =>
      simp only [colorfulPathDP, List.any_eq_true, List.mem_finRange, true_and]
      have hmask_full : ∀ c : ℕ, ((1 <<< (k' + 1)) - 1).testBit c = true ↔ c < k' + 1 := by
        intro c
        rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
        simp
      constructor
      · rintro ⟨v, hv⟩
        obtain ⟨p, hpath, _, hcol, _⟩ :=
          (colorfulPathTable_iff G col k' ((1 <<< (k' + 1)) - 1) v).mp hv
        exact ⟨p, hpath, hcol⟩
      · rintro ⟨p, hpath, hcol⟩
        refine ⟨p ⟨k', Nat.lt_succ_self k'⟩, ?_⟩
        rw [colorfulPathTable_iff]
        refine ⟨p, hpath, rfl, hcol, ?_⟩
        intro c
        rw [hmask_full]
        constructor
        · intro hc
          have hsurj : Function.Surjective (col ∘ p) :=
            (Fintype.bijective_iff_injective_and_card (col ∘ p)).mpr ⟨hcol, rfl⟩ |>.2
          obtain ⟨i, hi⟩ := hsurj ⟨c, hc⟩
          exact ⟨i, congrArg Fin.val hi⟩
        · rintro ⟨i, hi⟩
          rw [← hi]
          exact (col (p i)).isLt

/-- Memoized table-fill cost of `colorfulPathDP`: for each of the `2 ^ k` color masks and each
vertex `v`, each table cell `(mask, v)` is evaluated once by scanning `adjList G v`. -/
def colorfulPathDPCost {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  ∑ _mask ∈ Finset.range (2 ^ k), ∑ v : Fin n, (1 + (adjList G v).length)

/-- `[PROVED]` **`colorfulPathDP_cost_le`**: By the handshaking lemma, the memoized table-fill
cost of `colorfulPathDP` equals `2 ^ k * (n + 2 * |E|)` and is bounded by
`2 * 2 ^ k * (n + |E|)` (hence `O(2 ^ k * |V| * |E|)`). -/
theorem colorfulPathDP_cost_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    colorfulPathDPCost G k = 2 ^ k * (n + 2 * G.edgeFinset.card) ∧
    colorfulPathDPCost G k ≤ 2 * 2 ^ k * (n + G.edgeFinset.card) := by
  have hinner : ∑ v : Fin n, (1 + (adjList G v).length) = n + 2 * G.edgeFinset.card := by
    rw [Finset.sum_add_distrib]
    have h1 : ∑ _v : Fin n, (1 : ℕ) = n := by simp
    have h2 : ∑ v : Fin n, (adjList G v).length = 2 * G.edgeFinset.card := by
      calc ∑ v : Fin n, (adjList G v).length
          = ∑ v : Fin n, G.degree v :=
            Finset.sum_congr rfl fun v _ => adjList_length_eq_degree G v
        _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
    rw [h1, h2]
  have heq : colorfulPathDPCost G k = 2 ^ k * (n + 2 * G.edgeFinset.card) := by
    unfold colorfulPathDPCost
    rw [Finset.sum_congr rfl (fun _ _ => hinner)]
    simp
  refine ⟨heq, ?_⟩
  rw [heq]
  have : 2 * 2 ^ k * (n + G.edgeFinset.card) = 2 ^ k * (2 * n + 2 * G.edgeFinset.card) := by ring
  rw [this]
  exact Nat.mul_le_mul_left _ (by omega)

/-- A family `ℋ` of `k`-colorings of `Fin n` is `k`-perfect if every `k`-element vertex subset
is made rainbow (injectively colored) by some coloring in `ℋ`. -/
def IsKPerfectFamily {n k : ℕ} (ℋ : Finset (Fin n → Fin k)) : Prop :=
  ∀ S : Finset (Fin n), S.card = k → ∃ col ∈ ℋ, Set.InjOn col (S : Set (Fin n))

/-- `[PROVED]` Any `k`-perfect coloring family reduces simple `k`-path detection to running
`colorfulPathDP` on each coloring in `ℋ`. -/
theorem hasSimplePath_iff_exists_colorful_of_kPerfect {n k : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ℋ : Finset (Fin n → Fin k)) (hperf : IsKPerfectFamily ℋ) :
    HasSimplePath G k ↔ ∃ col ∈ ℋ, colorfulPathDP G col = true := by
  constructor
  · rintro ⟨p, hpath⟩
    let S : Finset (Fin n) := Finset.univ.image p
    have hScard : S.card = k := by
      rw [Finset.card_image_of_injective _ hpath.1, Finset.card_univ, Fintype.card_fin]
    obtain ⟨col, hcolℋ, hinj⟩ := hperf S hScard
    refine ⟨col, hcolℋ, (colorfulPathDP_correct G col).mpr ⟨p, hpath, ?_⟩⟩
    intro i j hij
    have hi : p i ∈ (S : Set (Fin n)) := Finset.mem_image_of_mem p (Finset.mem_univ i)
    have hj : p j ∈ (S : Set (Fin n)) := Finset.mem_image_of_mem p (Finset.mem_univ j)
    exact hpath.1 (hinj hi hj hij)
  · rintro ⟨col, _, hdp⟩
    obtain ⟨p, hpath, _⟩ := (colorfulPathDP_correct G col).mp hdp
    exact ⟨p, hpath⟩

private lemma card_injOn_colorings {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k) :
    (Finset.univ.filter (fun col : Fin n → Fin k => Set.InjOn col (S : Set (Fin n)))).card =
      k.factorial * k ^ (n - k) := by
  let e : {col : Fin n → Fin k // Set.InjOn col (S : Set (Fin n))} ≃
      ((S : Type) ↪ Fin k) × ((Sᶜ : Finset (Fin n)) → Fin k) :=
    { toFun := fun ⟨col, hinj⟩ =>
        (⟨fun x => col x.1, fun a b hab => Subtype.ext (hinj a.2 b.2 hab)⟩,
         fun y => col y.1)
      invFun := fun ⟨f, g⟩ =>
        ⟨fun v => if hv : v ∈ S then f ⟨v, hv⟩ else g ⟨v, Finset.mem_compl.mpr hv⟩, by
          intro a ha b hb hab
          simp only [Finset.mem_coe] at ha hb
          simp only [dif_pos ha, dif_pos hb] at hab
          exact congrArg Subtype.val (f.injective hab)⟩
      left_inv := fun ⟨col, _⟩ => by
        apply Subtype.ext
        funext v
        by_cases hv : v ∈ S
        · simp only [dif_pos hv]; rfl
        · simp only [dif_neg hv]
      right_inv := fun ⟨f, g⟩ => by
        apply Prod.ext
        · ext x; simp
        · funext y
          have hy : y.1 ∉ S := Finset.mem_compl.mp y.2
          simp [hy] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod,
    Fintype.card_embedding_eq, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    Fintype.card_coe, hS, Nat.descFactorial_self]
  have hcomp : Sᶜ.card = n - k := by
    have hsum := Finset.card_add_card_compl S
    rw [Fintype.card_fin, hS] at hsum
    omega
  rw [hcomp]

/-- `[PROVED]` **`exists_k_perfect_coloring_family`**: By the probabilistic method (union bound
over `n.choose k` subsets of size `k` using `k^k / k! ≤ e^k`), for every `n : ℕ` and `k ≥ 1`
there exists a `k`-perfect family of `k`-colorings of `Fin n` of size at most
`⌈e ^ k * (k * ln (n + 1) + 1)⌉`. -/
theorem exists_k_perfect_coloring_family (n k : ℕ) (hk : 1 ≤ k) :
    ∃ ℋ : Finset (Fin n → Fin k),
      IsKPerfectFamily ℋ ∧
      ℋ.card ≤ Nat.ceil (Real.exp (k : ℝ) * ((k : ℝ) * Real.log ((n : ℝ) + 1) + 1)) := by
  set t : ℕ := Nat.ceil (Real.exp (k : ℝ) * ((k : ℝ) * Real.log ((n : ℝ) + 1) + 1))
  by_cases hkn : k ≤ n
  · -- Counting proof over ordered `t`-tuples `Fin t → (Fin n → Fin k)`.
    let sets : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
    let badCol (S : Finset (Fin n)) : Finset (Fin n → Fin k) :=
      Finset.univ.filter (fun col => ¬ Set.InjOn col (S : Set (Fin n)))
    let badTuple (S : Finset (Fin n)) : Finset (Fin t → (Fin n → Fin k)) :=
      Finset.univ.filter (fun T => ∀ j : Fin t, T j ∈ badCol S)
    have hbadCol_card : ∀ S ∈ sets, (badCol S).card = (k ^ k - k.factorial) * k ^ (n - k) := by
      intro S hS
      have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
      have hgood := card_injOn_colorings S hScard
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n → Fin k)))
        (p := fun col : Fin n → Fin k => Set.InjOn col (S : Set (Fin n)))
      rw [hgood, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at htot
      have hpow_split : k ^ n = k ^ k * k ^ (n - k) := by
        rw [← pow_add, Nat.add_sub_cancel' hkn]
      have hfac_le : k.factorial ≤ k ^ k := by
        have hle := card_injOn_colorings (n := k) (k := k) Finset.univ (by simp)
        have hle2 : (Finset.univ.filter
            (fun col : Fin k → Fin k => Set.InjOn col ((Finset.univ : Finset (Fin k)) : Set (Fin k)))).card ≤
            (Finset.univ : Finset (Fin k → Fin k)).card := Finset.card_filter_le _ _
        rw [hle, Nat.sub_self, pow_zero, mul_one, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin] at hle2
        exact hle2
      change (badCol S).card = _
      have hsum_eq : (badCol S).card = k ^ n - k.factorial * k ^ (n - k) := by
        have : (Finset.univ.filter (fun col : Fin n → Fin k =>
            ¬ Set.InjOn col (S : Set (Fin n)))) = badCol S := rfl
        rw [this] at htot
        omega
      rw [hsum_eq, hpow_split, ← Nat.sub_mul]
    have hbadTuple_card : ∀ S ∈ sets, (badTuple S).card = (badCol S).card ^ t := by
      intro S _
      let e : {T : Fin t → (Fin n → Fin k) // ∀ j : Fin t, T j ∈ badCol S} ≃
          (Fin t → {col : Fin n → Fin k // col ∈ badCol S}) :=
        { toFun := fun ⟨T, hT⟩ j => ⟨T j, hT j⟩
          invFun := fun g => ⟨fun j => (g j).1, fun j => (g j).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_coe]
    -- Real analytic union bound: `n.choose k * (k^k - k!)^t < (k^k)^t`.
    have hineq_real : (n.choose k : ℝ) * (((k ^ k - k.factorial : ℕ) : ℝ) / (k ^ k : ℝ)) ^ t < 1 := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
      have hkk_pos : (0 : ℝ) < (k ^ k : ℝ) := pow_pos hk_pos k
      have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
      have hfac_le : k.factorial ≤ k ^ k := by
        have hle := card_injOn_colorings (n := k) (k := k) Finset.univ (by simp)
        have hle2 : (Finset.univ.filter
            (fun col : Fin k → Fin k => Set.InjOn col ((Finset.univ : Finset (Fin k)) : Set (Fin k)))).card ≤
            (Finset.univ : Finset (Fin k → Fin k)).card := Finset.card_filter_le _ _
        rw [hle, Nat.sub_self, pow_zero, mul_one, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin] at hle2
        exact hle2
      have hterm_le : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
        Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
      have hexp_inv : Real.exp (-(k : ℝ)) ≤ (k.factorial : ℝ) / (k ^ k : ℝ) := by
        rw [Real.exp_neg]
        have h := inv_anti₀ (div_pos hkk_pos hfac_pos) hterm_le
        rw [inv_div] at h
        exact h
      have hbase_nn : 0 ≤ ((k ^ k - k.factorial : ℕ) : ℝ) / (k ^ k : ℝ) := by positivity
      have hbase_le : ((k ^ k - k.factorial : ℕ) : ℝ) / (k ^ k : ℝ) ≤
          Real.exp (-Real.exp (-(k : ℝ))) := by
        have hsub : ((k ^ k - k.factorial : ℕ) : ℝ) = (k ^ k : ℝ) - (k.factorial : ℝ) := by
          rw [Nat.cast_sub hfac_le]
          simp
        rw [hsub, sub_div, div_self (ne_of_gt hkk_pos)]
        have h1 : 1 - (k.factorial : ℝ) / (k ^ k : ℝ) ≤ 1 - Real.exp (-(k : ℝ)) := by linarith
        have h2 : -Real.exp (-(k : ℝ)) + 1 ≤ Real.exp (-Real.exp (-(k : ℝ))) :=
          Real.add_one_le_exp (-Real.exp (-(k : ℝ)))
        linarith
      have hpow_le : (((k ^ k - k.factorial : ℕ) : ℝ) / (k ^ k : ℝ)) ^ t ≤
          Real.exp (-(t : ℝ) * Real.exp (-(k : ℝ))) := by
        calc (((k ^ k - k.factorial : ℕ) : ℝ) / (k ^ k : ℝ)) ^ t
            ≤ (Real.exp (-Real.exp (-(k : ℝ)))) ^ t := pow_le_pow_left₀ hbase_nn hbase_le t
          _ = Real.exp ((t : ℝ) * (-Real.exp (-(k : ℝ)))) := (Real.exp_nat_mul _ t).symm
          _ = Real.exp (-(t : ℝ) * Real.exp (-(k : ℝ))) := by ring_nf
      have ht_ge : Real.exp (k : ℝ) * ((k : ℝ) * Real.log ((n : ℝ) + 1) + 1) ≤ (t : ℝ) :=
        Nat.le_ceil _
      have hexp_t : (k : ℝ) * Real.log ((n : ℝ) + 1) + 1 ≤ (t : ℝ) * Real.exp (-(k : ℝ)) := by
        have h := mul_le_mul_of_nonneg_right ht_ge (le_of_lt (Real.exp_pos (-(k : ℝ))))
        have hcancel : Real.exp (k : ℝ) * Real.exp (-(k : ℝ)) = 1 := by
          rw [← Real.exp_add]; simp
        have hlhs : Real.exp (k : ℝ) * ((k : ℝ) * Real.log ((n : ℝ) + 1) + 1) *
            Real.exp (-(k : ℝ)) = (k : ℝ) * Real.log ((n : ℝ) + 1) + 1 := by
          calc Real.exp (k : ℝ) * ((k : ℝ) * Real.log ((n : ℝ) + 1) + 1) * Real.exp (-(k : ℝ))
              = (Real.exp (k : ℝ) * Real.exp (-(k : ℝ))) *
                  ((k : ℝ) * Real.log ((n : ℝ) + 1) + 1) := by ring
            _ = (k : ℝ) * Real.log ((n : ℝ) + 1) + 1 := by rw [hcancel, one_mul]
        linarith
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hchoose_le : (n.choose k : ℝ) ≤ ((n : ℝ) + 1) ^ k := by
        have hnat : n.choose k ≤ n ^ k := Nat.choose_le_pow n k
        calc (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast hnat
          _ ≤ ((n : ℝ) + 1) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) k
      have hlog_eq : ((n : ℝ) + 1) ^ k = Real.exp ((k : ℝ) * Real.log ((n : ℝ) + 1)) := by
        rw [Real.exp_nat_mul, Real.exp_log hn_pos]
      have hlt_exp : Real.exp (-1 : ℝ) < 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_lt_exp.mpr (by norm_num)
      calc (n.choose k : ℝ) * (((k ^ k - k.factorial : ℕ) : ℝ) / (k ^ k : ℝ)) ^ t
          ≤ ((n : ℝ) + 1) ^ k * Real.exp (-(t : ℝ) * Real.exp (-(k : ℝ))) :=
            mul_le_mul hchoose_le hpow_le (pow_nonneg hbase_nn t) (by positivity)
        _ = Real.exp ((k : ℝ) * Real.log ((n : ℝ) + 1)) *
              Real.exp (-(t : ℝ) * Real.exp (-(k : ℝ))) := by rw [hlog_eq]
        _ = Real.exp ((k : ℝ) * Real.log ((n : ℝ) + 1) - (t : ℝ) * Real.exp (-(k : ℝ))) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-1 : ℝ) := Real.exp_le_exp.mpr (by linarith)
        _ < 1 := hlt_exp
    have hkk_t_pos : (0 : ℝ) < ((k ^ k : ℝ) ^ t) :=
      pow_pos (pow_pos (by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)) k) t
    have hineq_nat1 : n.choose k * (k ^ k - k.factorial) ^ t < (k ^ k) ^ t := by
      have hmul : (n.choose k : ℝ) * (((k ^ k - k.factorial : ℕ) : ℝ) ^ t) < (k ^ k : ℝ) ^ t := by
        rw [div_pow] at hineq_real
        have h := mul_lt_mul_of_pos_right hineq_real hkk_t_pos
        rw [one_mul, mul_assoc, div_mul_cancel₀ _ (ne_of_gt hkk_t_pos)] at h
        exact h
      exact_mod_cast hmul
    have hkn_pos : 0 < (k ^ (n - k)) ^ t := Nat.pow_pos (Nat.pow_pos (by omega))
    have hstrict : (sets.biUnion badTuple).card <
        (Finset.univ : Finset (Fin t → (Fin n → Fin k))).card := by
      have hsets_card : sets.card = n.choose k := by
        simp [sets, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      calc (sets.biUnion badTuple).card
          ≤ ∑ S ∈ sets, (badTuple S).card := Finset.card_biUnion_le
        _ = ∑ _S ∈ sets, ((k ^ k - k.factorial) * k ^ (n - k)) ^ t := by
            refine Finset.sum_congr rfl fun S hS => ?_
            rw [hbadTuple_card S hS, hbadCol_card S hS]
        _ = n.choose k * ((k ^ k - k.factorial) ^ t * (k ^ (n - k)) ^ t) := by
            rw [Finset.sum_const, hsets_card, smul_eq_mul, mul_pow]
        _ = (n.choose k * (k ^ k - k.factorial) ^ t) * (k ^ (n - k)) ^ t := by ring
        _ < (k ^ k) ^ t * (k ^ (n - k)) ^ t := Nat.mul_lt_mul_of_pos_right hineq_nat1 hkn_pos
        _ = (k ^ k * k ^ (n - k)) ^ t := (mul_pow _ _ _).symm
        _ = (k ^ n) ^ t := by rw [← pow_add, Nat.add_sub_cancel' hkn]
        _ = (Finset.univ : Finset (Fin t → (Fin n → Fin k))).card := by
            simp [Finset.card_univ, Fintype.card_fin]
    have hne : (Finset.univ \ sets.biUnion badTuple).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      omega
    obtain ⟨T, hT⟩ := hne
    have hT_good : T ∉ sets.biUnion badTuple := (Finset.mem_sdiff.mp hT).2
    refine ⟨Finset.univ.image T, ?_, ?_⟩
    · intro S hScard
      have hS_mem : S ∈ sets := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩
      have hnot : T ∉ badTuple S := fun h => hT_good (Finset.mem_biUnion.mpr ⟨S, hS_mem, h⟩)
      simp only [badTuple, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnot
      obtain ⟨j, hj⟩ := hnot
      simp only [badCol, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
      exact ⟨T j, Finset.mem_image_of_mem T (Finset.mem_univ j), hj⟩
    · calc (Finset.univ.image T).card
          ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_image_le
        _ = t := by simp
  · -- When `n < k`, no `k`-subset exists so any singleton coloring family is `k`-perfect.
    refine ⟨{fun _ => ⟨0, hk⟩}, ?_, ?_⟩
    · intro S hScard
      have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
      omega
    · simp only [Finset.card_singleton]
      have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
      have h1 : (1 : ℝ) ≤ Real.exp (k : ℝ) * ((k : ℝ) * Real.log ((n : ℝ) + 1) + 1) := by
        have he : (1 : ℝ) ≤ Real.exp (k : ℝ) := Real.one_le_exp (Nat.cast_nonneg k)
        have h2 : (1 : ℝ) ≤ (k : ℝ) * Real.log ((n : ℝ) + 1) + 1 := by
          have : 0 ≤ (k : ℝ) * Real.log ((n : ℝ) + 1) := mul_nonneg (Nat.cast_nonneg k) hlog_nn
          linarith
        nlinarith
      exact Nat.one_le_iff_ne_zero.mpr (by
        intro h0
        have := Nat.ceil_eq_zero.mp h0
        linarith)

/-- `[PROVED]` **`hasSimplePath_iff_color_coding`**: Combining `exists_k_perfect_coloring_family`
and `colorfulPathDP_correct`, every graph on `n` vertices has a `k`-perfect family `ℋ` of size
`≤ ⌈e ^ k * (k * ln (n + 1) + 1)⌉` detecting simple `k`-paths via `colorfulPathDP`. -/
theorem hasSimplePath_iff_color_coding {n k : ℕ} (hk : 1 ≤ k) :
    ∃ ℋ : Finset (Fin n → Fin k),
      ℋ.card ≤ Nat.ceil (Real.exp (k : ℝ) * ((k : ℝ) * Real.log ((n : ℝ) + 1) + 1)) ∧
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        HasSimplePath G k ↔ ∃ col ∈ ℋ, colorfulPathDP G col = true := by
  obtain ⟨ℋ, hperf, hcard⟩ := exists_k_perfect_coloring_family n k hk
  exact ⟨ℋ, hcard, fun G _ => hasSimplePath_iff_exists_colorful_of_kPerfect G ℋ hperf⟩

end ColorCoding

/-! ## Section 5: FPT Reductions Underlying `W[1]`-Hardness & ETH Bridge
(`[PROVED]` / `[CONDITIONAL]`) -/

section ParameterizedHardness

/-- `G` contains a clique of cardinality `k`. -/
def HasClique {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ S : Finset V, G.IsClique (S : Set V) ∧ S.card = k

/-- `G` contains an independent set of cardinality `k`. -/
def HasIndepSet {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧ S.card = k

/-- A finite set `D` dominates `G` if every vertex lies in `D` or has a neighbor in `D`. -/
def IsDominatingSet {V : Type*} (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ v : V, v ∈ D ∨ ∃ u ∈ D, G.Adj u v

/-- `G` has a dominating set of cardinality at most `k`. -/
def HasDominatingSet {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ D : Finset V, D.card ≤ k ∧ IsDominatingSet G D

/-- Graph instance with parameter `k`. -/
structure GraphParamInst where
  n : ℕ
  G : SimpleGraph (Fin n)
  decAdj : DecidableRel G.Adj
  k : ℕ

attribute [instance] GraphParamInst.decAdj

/-- Parameterized `k`-Clique problem. -/
def cliqueParamProblem : ParamProblem GraphParamInst where
  size I := I.n
  param I := I.k
  mem I := HasClique I.G I.k

/-- Parameterized `k`-Independent Set problem. -/
def indepSetParamProblem : ParamProblem GraphParamInst where
  size I := I.n
  param I := I.k
  mem I := HasIndepSet I.G I.k

/-- Parameterized `k`-Dominating Set problem. -/
def domSetParamProblem : ParamProblem GraphParamInst where
  size I := I.n
  param I := I.k
  mem I := HasDominatingSet I.G I.k

/-- `[PROVED]` **`hasClique_compl_iff_hasIndepSet`**: `Gᶜ` has a `k`-independent set iff `G` has
a `k`-clique. -/
theorem hasClique_iff_hasIndepSet_compl {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    HasClique G k ↔ HasIndepSet Gᶜ k := by
  constructor
  · rintro ⟨S, hcl, hcard⟩
    refine ⟨S, ?_, hcard⟩
    intro u hu v hv hne hadj
    exact hadj.2 (hcl hu hv hne)
  · rintro ⟨S, hind, hcard⟩
    refine ⟨S, ?_, hcard⟩
    intro u hu v hv hne
    by_contra hnadj
    exact hind hu hv hne ⟨hne, hnadj⟩

/-- `[PROVED]` **`clique_to_indepSet_fptReduction`**: `k-Clique ≤_fpt k-IndependentSet`. -/
def clique_to_indepSet_fptReduction :
    FPTReduction cliqueParamProblem indepSetParamProblem where
  map I := ⟨I.n, I.Gᶜ, inferInstance, I.k⟩
  equiv I := (hasClique_iff_hasIndepSet_compl I.G I.k).symm
  paramBound := id
  param_le _ := le_rfl
  time I := (I.n + 1) ^ 2
  timeFactor _ := 1
  timeDeg := 2
  time_le I := by simp [cliqueParamProblem]
  size_le I := by
    change I.n ≤ 1 * (I.n + 1) ^ 2
    nlinarith

/-- `[PROVED]` **`indepSet_to_clique_fptReduction`**: `k-IndependentSet ≤_fpt k-Clique`. -/
def indepSet_to_clique_fptReduction :
    FPTReduction indepSetParamProblem cliqueParamProblem where
  map I := ⟨I.n, I.Gᶜ, inferInstance, I.k⟩
  equiv I := by
    change HasClique I.Gᶜ I.k ↔ HasIndepSet I.G I.k
    rw [hasClique_iff_hasIndepSet_compl, compl_compl]
  paramBound := id
  param_le _ := le_rfl
  time I := (I.n + 1) ^ 2
  timeFactor _ := 1
  timeDeg := 2
  time_le I := by simp [indepSetParamProblem]
  size_le I := by
    change I.n ≤ 1 * (I.n + 1) ^ 2
    nlinarith

/-- Instance of `k`-Multicolored Clique: a `k`-colored finite simple graph on `Fin n`. -/
structure MulticoloredCliqueInst where
  n : ℕ
  k : ℕ
  G : SimpleGraph (Fin n)
  decAdj : DecidableRel G.Adj
  color : Fin n → Fin k

attribute [instance] MulticoloredCliqueInst.decAdj

/-- A `k`-multicolored clique picks one vertex from each color class so that all chosen vertices
are pairwise adjacent. -/
def HasMulticoloredClique (I : MulticoloredCliqueInst) : Prop :=
  ∃ f : Fin I.k → Fin I.n,
    (∀ i : Fin I.k, I.color (f i) = i) ∧
    (∀ i j : Fin I.k, i ≠ j → I.G.Adj (f i) (f j))

lemma hasMulticoloredClique_iff_finset (I : MulticoloredCliqueInst) :
    HasMulticoloredClique I ↔
      ∃ S : Finset (Fin I.n),
        I.G.IsClique (S : Set (Fin I.n)) ∧
        S.card = I.k ∧
        Set.InjOn I.color (S : Set (Fin I.n)) := by
  constructor
  · rintro ⟨f, hcol, hadj⟩
    have hinj : Function.Injective f := by
      intro i j hij
      have := congrArg I.color hij
      rwa [hcol i, hcol j] at this
    refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
    · intro u hu v hv hne
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      have hij : i ≠ j := fun h => hne (congrArg f h)
      exact hadj i j hij
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    · intro u hu v hv hceq
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      rw [hcol i, hcol j] at hceq
      exact congrArg f hceq
  · rintro ⟨S, hcl, hcard, hinj⟩
    have hcard_img : (S.image I.color).card = I.k := by
      rw [Finset.card_image_of_injOn hinj, hcard]
    have hsurj : S.image I.color = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hcard_img)
    have hex : ∀ i : Fin I.k, ∃ v ∈ S, I.color v = i := by
      intro i
      have : i ∈ S.image I.color := by rw [hsurj]; exact Finset.mem_univ i
      exact Finset.mem_image.mp this
    choose f hfS hfcol using hex
    refine ⟨f, hfcol, ?_⟩
    intro i j hij
    have hne : f i ≠ f j := by
      intro heq
      have := congrArg I.color heq
      rw [hfcol i, hfcol j] at this
      exact hij this
    exact hcl (hfS i) (hfS j) hne

/-- Parameterized `k`-Multicolored Clique problem. -/
def multicoloredCliqueParamProblem : ParamProblem MulticoloredCliqueInst where
  size I := I.n
  param I := I.k
  mem I := HasMulticoloredClique I

/-- The standard `k`-partite blowup of `G`: vertices are `Fin k × Fin n` indexed by `Fin (k * n)`
via `finProdFinEquiv`, with color `p.1` and edges between distinct color classes projecting to
edges of `G`. -/
def multicoloredBlowup {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : SimpleGraph (Fin (k * n)) where
  Adj a b :=
    let pa := finProdFinEquiv.symm a
    let pb := finProdFinEquiv.symm b
    pa.1 ≠ pb.1 ∧ G.Adj pa.2 pb.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelMulticoloredBlowup {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (k : ℕ) : DecidableRel (multicoloredBlowup G k).Adj :=
  fun a b =>
    inferInstanceAs (Decidable
      ((finProdFinEquiv.symm a).1 ≠ (finProdFinEquiv.symm b).1 ∧
       G.Adj (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2))

/-- Packaged `MulticoloredCliqueInst` produced by `multicoloredBlowup`. -/
def multicoloredBlowupInst {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    MulticoloredCliqueInst where
  n := k * n
  k := k
  G := multicoloredBlowup G k
  decAdj := inferInstance
  color a := (finProdFinEquiv.symm a).1

/-- `[PROVED]` **`multicoloredBlowup_iff`**: `G` has a `k`-clique iff `multicoloredBlowupInst G k`
has a multicolored `k`-clique. -/
theorem multicoloredBlowup_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    HasClique G k ↔ HasMulticoloredClique (multicoloredBlowupInst G k) := by
  constructor
  · rintro ⟨S, hcl, hcard⟩
    let e := Fintype.equivFin S
    have eCard : Fintype.card S = k := by rw [Fintype.card_coe, hcard]
    let f : Fin k → Fin (k * n) := fun i =>
      finProdFinEquiv (i, (e.symm ⟨i.val, by omega⟩).val)
    refine ⟨f, ?_, ?_⟩
    · intro i
      simp only [multicoloredBlowupInst, f, Equiv.symm_apply_apply]
      rfl
    · intro i j hij
      change (finProdFinEquiv.symm (f i)).1 ≠ (finProdFinEquiv.symm (f j)).1 ∧
        G.Adj (finProdFinEquiv.symm (f i)).2 (finProdFinEquiv.symm (f j)).2
      have hi : i.val < Fintype.card S := by rw [eCard]; exact i.isLt
      have hj : j.val < Fintype.card S := by rw [eCard]; exact j.isLt
      simp only [f, Equiv.symm_apply_apply]
      refine ⟨hij, ?_⟩
      have hne : (e.symm ⟨i.val, hi⟩).val ≠ (e.symm ⟨j.val, hj⟩).val := by
        intro heq
        have hsub : e.symm ⟨i.val, hi⟩ = e.symm ⟨j.val, hj⟩ := Subtype.ext heq
        have hfin := e.symm.injective hsub
        exact hij (Fin.ext (by simpa using congrArg Fin.val hfin))
      exact hcl (e.symm ⟨i.val, hi⟩).2 (e.symm ⟨j.val, hj⟩).2 hne
  · rintro ⟨f, hcol, hadj⟩
    let g : Fin k → Fin n := fun i => (finProdFinEquiv.symm (f i)).2
    have hginj : Function.Injective g := by
      intro i j hij
      by_contra hne
      have h := (hadj i j hne).2
      change G.Adj (g i) (g j) at h
      rw [hij] at h
      exact G.loopless.irrefl (g j) h
    refine ⟨Finset.univ.image g, ?_, ?_⟩
    · intro u hu v hv hne
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      have hij : i ≠ j := fun h => hne (congrArg g h)
      exact (hadj i j hij).2
    · rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]

/-- `[PROVED]` **`clique_to_multicoloredClique_fptReduction`**:
`k-Clique ≤_fpt k-MulticoloredClique` via `multicoloredBlowup`. -/
def clique_to_multicoloredClique_fptReduction :
    FPTReduction cliqueParamProblem multicoloredCliqueParamProblem where
  map I := multicoloredBlowupInst I.G I.k
  equiv I := (multicoloredBlowup_iff I.G I.k).symm
  paramBound := id
  param_le _ := le_rfl
  time I := (I.k * I.n + 1) ^ 2
  timeFactor k := (k + 1) ^ 2
  timeDeg := 2
  time_le I := by
    change (I.k * I.n + 1) ^ 2 ≤ (I.k + 1) ^ 2 * (I.n + 1) ^ 2
    have h1 : I.k * I.n + 1 ≤ (I.k + 1) * (I.n + 1) := by nlinarith
    have h2 : (I.k * I.n + 1) ^ 2 ≤ ((I.k + 1) * (I.n + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
    simpa [mul_pow] using h2
  size_le I := by
    change I.k * I.n ≤ (I.k + 1) ^ 2 * (I.n + 1) ^ 2
    have h1 : I.k ≤ (I.k + 1) ^ 2 := by nlinarith
    have h2 : I.n ≤ (I.n + 1) ^ 2 := by nlinarith
    exact Nat.mul_le_mul h1 h2

/-- Raw vertex type of the parameter-preserving `k-MulticoloredClique → k-DominatingSet`
reduction: original vertices `V`, `k + 1` private forcing vertices per color class, and guard
vertices `g(j, u)` enforcing adjacency from `u` into color class `j`. -/
abbrev MCDomVert (n k : ℕ) :=
  Fin n ⊕ ((Fin k × Fin (k + 1)) ⊕ (Fin k × Fin n))

/-- Graph on `MCDomVert n k` for `k-MulticoloredClique → k-DominatingSet` (for `k ≥ 1`).
- Each color class `V_i` induces a clique (picking one vertex dominates the whole class).
- Each private vertex `(i, b)` is adjacent solely to `V_i` (`k + 1` copies force `D ∩ V_i ≠ ∅`).
- Each guard `(j, u)` is adjacent to `V_{color u} \ {u}` and to `{w ∈ V_j | G.Adj u w}` (when
  `j ≠ color u`), or to `V_j` (when `j = color u`). -/
def mcToDomRaw (I : MulticoloredCliqueInst) : SimpleGraph (MCDomVert I.n I.k) where
  Adj
    | .inl u, .inl w => u ≠ w ∧ I.color u = I.color w
    | .inl u, .inr (.inl (i, _)) => I.color u = i
    | .inr (.inl (i, _)), .inl u => I.color u = i
    | .inl w, .inr (.inr (j, u)) =>
        (I.color w = I.color u ∧ w ≠ u) ∨ (I.color w = j ∧ (j = I.color u ∨ I.G.Adj u w))
    | .inr (.inr (j, u)), .inl w =>
        (I.color w = I.color u ∧ w ≠ u) ∨ (I.color w = j ∧ (j = I.color u ∨ I.G.Adj u w))
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (u | (⟨i, b⟩ | ⟨j, u⟩)) (w | (⟨i', b'⟩ | ⟨j', u'⟩)) h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (u | (⟨i, b⟩ | ⟨j, u⟩)) h
    · exact h.1 rfl
    · exact h
    · exact h⟩

instance instDecidableRelMcToDomRaw (I : MulticoloredCliqueInst) :
    DecidableRel (mcToDomRaw I).Adj := by
  rintro (u | (⟨i, b⟩ | ⟨j, u⟩)) (w | (⟨i', b'⟩ | ⟨j', u'⟩)) <;>
    dsimp [mcToDomRaw] <;> infer_instance

/-- Explicit bijection `MCDomVert n k ≃ Fin (n + (k * (k + 1) + k * n))`. -/
def mcDomVertEquivFin (n k : ℕ) : MCDomVert n k ≃ Fin (n + (k * (k + 1) + k * n)) :=
  (Equiv.sumCongr (Equiv.refl (Fin n))
    (Equiv.sumCongr (finProdFinEquiv (m := k) (n := k + 1))
      (finProdFinEquiv (m := k) (n := n)))).trans
    ((Equiv.sumCongr (Equiv.refl (Fin n)) finSumFinEquiv).trans finSumFinEquiv)

/-- Packaged graph size `n + (k * (k + 1) + k * n)` (returns `0` when `k = 0`). -/
def mcToDomSize (I : MulticoloredCliqueInst) : ℕ :=
  if I.k = 0 then 0 else I.n + (I.k * (I.k + 1) + I.k * I.n)

/-- Target `SimpleGraph` for `k-MulticoloredClique ≤_fpt k-DominatingSet`. -/
def mcToDomGraph (I : MulticoloredCliqueInst) : SimpleGraph (Fin (mcToDomSize I)) :=
  if hk : I.k = 0 then
    ⊥
  else
    let e := (mcDomVertEquivFin I.n I.k).trans
      (finCongr (show I.n + (I.k * (I.k + 1) + I.k * I.n) = mcToDomSize I by
        unfold mcToDomSize; exact (if_neg hk).symm))
    SimpleGraph.comap e.symm (mcToDomRaw I)

instance instDecidableRelMcToDomGraph (I : MulticoloredCliqueInst) :
    DecidableRel (mcToDomGraph I).Adj := by
  unfold mcToDomGraph
  split_ifs with hk
  · infer_instance
  · dsimp; infer_instance

/-- `[PROVED]` **`mcToDomRaw_iff`**: For all `I : MulticoloredCliqueInst` (including `I.k = 0`),
`mcToDomRaw I` has a dominating set of size `≤ I.k` iff `I` has a multicolored `I.k`-clique. -/
theorem mcToDomRaw_iff (I : MulticoloredCliqueInst) :
    HasDominatingSet (mcToDomRaw I) I.k ↔ HasMulticoloredClique I := by
  constructor
  · rintro ⟨D, hDcard, hdom⟩
    -- Step 1: Every color class `V_i` must intersect `D`, else all `k + 1` private vertices
    -- in `A_i` must lie in `D`, contradicting `|D| ≤ k`.
    have hhit_color : ∀ i : Fin I.k, ∃ v : Fin I.n, I.color v = i ∧ Sum.inl v ∈ D := by
      intro i
      by_contra hnone
      push Not at hnone
      let Ai : Finset (MCDomVert I.n I.k) :=
        Finset.univ.image (fun b : Fin (I.k + 1) => Sum.inr (Sum.inl (i, b)))
      have hAi_sub : Ai ⊆ D := by
        intro x hx
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx
        rcases hdom (.inr (.inl (i, b))) with hmem | ⟨y, hyD, hadj⟩
        · exact hmem
        · cases y with
          | inl v => exact absurd hyD (hnone v hadj)
          | inr r => cases r <;> exact False.elim hadj
      have hAi_card : Ai.card = I.k + 1 := by
        rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h),
          Finset.card_univ, Fintype.card_fin]
      have hle : I.k + 1 ≤ D.card := hAi_card ▸ Finset.card_le_card hAi_sub
      omega
    choose f hfcol hfmem using hhit_color
    -- Step 2: Since `f i` have distinct colors, `S = {inl (f i)}` has size `k`, so `D = S`.
    have hfinj : Function.Injective (fun i : Fin I.k => (Sum.inl (f i) : MCDomVert I.n I.k)) := by
      intro i j hij
      have hval : f i = f j := Sum.inl.inj hij
      have := congrArg I.color hval
      rwa [hfcol i, hfcol j] at this
    let S : Finset (MCDomVert I.n I.k) := Finset.univ.image (fun i => Sum.inl (f i))
    have hS_sub : S ⊆ D := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hfmem i
    have hS_card : S.card = I.k := by
      rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
    have hD_eq : D = S := (Finset.eq_of_subset_of_card_le hS_sub (by omega)).symm
    -- Step 3: For every `i ≠ j`, guard `(j, f i)` forces `I.G.Adj (f i) (f j)`.
    refine ⟨f, hfcol, ?_⟩
    intro i j hij
    have hg_not : Sum.inr (Sum.inr (j, f i)) ∉ D := by
      rw [hD_eq]
      intro hm
      obtain ⟨l, _, hl⟩ := Finset.mem_image.mp hm
      cases hl
    rcases (hdom (.inr (.inr (j, f i)))).resolve_left hg_not with ⟨y, hyD, hadj⟩
    rw [hD_eq] at hyD
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hyD
    rcases hadj with ⟨hce, hne⟩ | ⟨hlj, hcond⟩
    · rw [hfcol l, hfcol i] at hce
      subst hce
      exact absurd rfl hne
    · rw [hfcol l] at hlj
      subst hlj
      rcases hcond with hji | hGadj
      · rw [hfcol i] at hji
        exact absurd hji.symm hij
      · exact hGadj
  · rintro ⟨f, hfcol, hcl⟩
    let D : Finset (MCDomVert I.n I.k) := Finset.univ.image (fun i => Sum.inl (f i))
    refine ⟨D, ?_, ?_⟩
    · calc D.card ≤ (Finset.univ : Finset (Fin I.k)).card := Finset.card_image_le
        _ = I.k := by simp
    · intro x
      match x with
      | .inl w =>
        by_cases hw : w = f (I.color w)
        · left
          rw [hw]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ (I.color w))
        · right
          refine ⟨.inl (f (I.color w)), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
          exact ⟨Ne.symm hw, hfcol (I.color w)⟩
      | .inr (.inl (i, _)) =>
        right
        exact ⟨.inl (f i), Finset.mem_image_of_mem _ (Finset.mem_univ i), hfcol i⟩
      | .inr (.inr (j, u)) =>
        right
        by_cases hu : u = f (I.color u)
        · refine ⟨.inl (f j), Finset.mem_image_of_mem _ (Finset.mem_univ j), Or.inr ⟨hfcol j, ?_⟩⟩
          by_cases hji : j = I.color u
          · exact Or.inl hji
          · right
            rw [hu]
            exact hcl (I.color u) j (Ne.symm hji)
        · refine ⟨.inl (f (I.color u)), Finset.mem_image_of_mem _ (Finset.mem_univ _),
            Or.inl ⟨hfcol (I.color u), Ne.symm hu⟩⟩

/-- `[PROVED]` **`mcToDomGraph_iff`**: For all `I : MulticoloredCliqueInst` (including `I.k = 0`),
`mcToDomGraph I` has a dominating set of size `≤ I.k` iff `I` has a multicolored `I.k`-clique. -/
theorem mcToDomGraph_iff (I : MulticoloredCliqueInst) :
    HasDominatingSet (mcToDomGraph I) I.k ↔ HasMulticoloredClique I := by
  by_cases hk : I.k = 0
  · constructor
    · intro _
      exact ⟨fun i => absurd i.isLt (by omega), fun i => absurd i.isLt (by omega),
        fun i => absurd i.isLt (by omega)⟩
    · intro _
      refine ⟨∅, by simp, fun v => ?_⟩
      exact absurd v.isLt (by simp only [mcToDomSize, if_pos hk]; omega)
  · rw [← mcToDomRaw_iff]
    unfold mcToDomGraph
    rw [dif_neg hk]
    let e := (mcDomVertEquivFin I.n I.k).trans
      (finCongr (show I.n + (I.k * (I.k + 1) + I.k * I.n) = mcToDomSize I by
        unfold mcToDomSize; exact (if_neg hk).symm))
    constructor
    · rintro ⟨D, hcard, hdom⟩
      refine ⟨D.image e.symm, Finset.card_image_le.trans hcard, fun v => ?_⟩
      rcases hdom (e v) with hm | ⟨u, hu, hadj⟩
      · exact Or.inl (Finset.mem_image.mpr ⟨e v, hm, e.symm_apply_apply v⟩)
      · refine Or.inr ⟨e.symm u, Finset.mem_image_of_mem e.symm hu, ?_⟩
        have hadj' : (mcToDomRaw I).Adj (e.symm u) (e.symm (e v)) := hadj
        rwa [Equiv.symm_apply_apply] at hadj'
    · rintro ⟨D, hcard, hdom⟩
      refine ⟨D.image e, Finset.card_image_le.trans hcard, fun v => ?_⟩
      rcases hdom (e.symm v) with hm | ⟨u, hu, hadj⟩
      · exact Or.inl (Finset.mem_image.mpr ⟨e.symm v, hm, e.apply_symm_apply v⟩)
      · refine Or.inr ⟨e u, Finset.mem_image_of_mem e hu, ?_⟩
        change (mcToDomRaw I).Adj (e.symm (e u)) (e.symm v)
        rwa [Equiv.symm_apply_apply]

/-- `[PROVED]` **`multicoloredClique_to_domSet_fptReduction`**:
Parameter-preserving (`k' = k`) FPT reduction `k-MulticoloredClique ≤_fpt k-DominatingSet`. -/
def multicoloredClique_to_domSet_fptReduction :
    FPTReduction multicoloredCliqueParamProblem domSetParamProblem where
  map I := ⟨mcToDomSize I, mcToDomGraph I, inferInstance, I.k⟩
  equiv I := mcToDomGraph_iff I
  paramBound := id
  param_le _ := le_rfl
  time I := (mcToDomSize I + 1) ^ 2
  timeFactor k := (k ^ 2 + 2 * k + 2) ^ 2
  timeDeg := 2
  time_le I := by
    change (mcToDomSize I + 1) ^ 2 ≤ (I.k ^ 2 + 2 * I.k + 2) ^ 2 * (I.n + 1) ^ 2
    have hsz : mcToDomSize I + 1 ≤ (I.k ^ 2 + 2 * I.k + 2) * (I.n + 1) := by
      unfold mcToDomSize
      split_ifs
      · nlinarith
      · nlinarith
    have h := Nat.pow_le_pow_left hsz 2
    simpa [mul_pow] using h
  size_le I := by
    have hsz : mcToDomSize I ≤ (I.k ^ 2 + 2 * I.k + 2) * (I.n + 1) := by
      unfold mcToDomSize
      split_ifs
      · omega
      · nlinarith
    have h1 : I.k ^ 2 + 2 * I.k + 2 ≤ (I.k ^ 2 + 2 * I.k + 2) ^ 2 := by nlinarith
    have h2 : I.n + 1 ≤ (I.n + 1) ^ 2 := by nlinarith
    exact hsz.trans (Nat.mul_le_mul h1 h2)

/-! ### ETH Lower-Bound Bridge (`3-SAT → k-DominatingSet` atop `FineGrainedComplexity.ETH`) -/

/-- Block width `⌈n / k⌉` when partitioning `n` variables into `k` groups. -/
def blockWidth (n k : ℕ) : ℕ :=
  (n + k - 1) / k

/-- Combine `k` partial Boolean assignments on `b` variables each into an assignment on `Fin n`. -/
def combineBlocks {n k b : ℕ} (αs : Fin k → (Fin b → Bool)) : Fin n → Bool :=
  fun v =>
    if h : 0 < b ∧ v.val / b < k then
      αs ⟨v.val / b, h.2⟩ ⟨v.val % b, Nat.mod_lt _ h.1⟩
    else
      false

/-- Extract the `g`-th block partial assignment from a full assignment `α : Fin n → Bool`. -/
def splitBlock {n k : ℕ} (b : ℕ) (α : Fin n → Bool) (g : Fin k) : Fin b → Bool :=
  fun j => if h : g.val * b + j.val < n then α ⟨g.val * b + j.val, h⟩ else false

lemma blockWidth_mul_ge {n k : ℕ} (hk : 1 ≤ k) : n ≤ k * blockWidth n k := by
  unfold blockWidth
  have hdiv := Nat.div_add_mod (n + k - 1) k
  have hmod : (n + k - 1) % k < k := Nat.mod_lt _ (by omega)
  omega

lemma blockWidth_le_div_add_one (n k : ℕ) (hk : 1 ≤ k) :
    (blockWidth n k : ℝ) ≤ (n : ℝ) / (k : ℝ) + 1 := by
  unfold blockWidth
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hmul : k * ((n + k - 1) / k) ≤ n + k - 1 := Nat.mul_div_le (n + k - 1) k
  have hreal : (k : ℝ) * (((n + k - 1) / k : ℕ) : ℝ) ≤ (n : ℝ) + (k : ℝ) := by
    have : k * ((n + k - 1) / k) ≤ n + k := by omega
    exact_mod_cast this
  rw [le_iff_lt_or_eq] at hreal
  have hdiv : (((n + k - 1) / k : ℕ) : ℝ) ≤ ((n : ℝ) + (k : ℝ)) / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]
    rcases hreal with h | h <;> linarith
  have heq : ((n : ℝ) + (k : ℝ)) / (k : ℝ) = (n : ℝ) / (k : ℝ) + 1 := by
    field_simp
  linarith

lemma combineBlocks_splitBlock {n k : ℕ} (hk : 1 ≤ k) (α : Fin n → Bool) :
    combineBlocks (n := n) (k := k) (b := blockWidth n k) (splitBlock (blockWidth n k) α) = α := by
  funext v
  set b := blockWidth n k
  have hkb : n ≤ k * b := blockWidth_mul_ge hk
  have hb_pos : 0 < b := by
    by_contra hb0
    have : b = 0 := by omega
    rw [this, mul_zero] at hkb
    exact absurd v.isLt (by omega)
  have hdiv_lt : v.val / b < k := by
    rw [Nat.div_lt_iff_lt_mul hb_pos]
    exact lt_of_lt_of_le v.isLt (by linarith [Nat.mul_comm k b])
  have hcond : 0 < b ∧ v.val / b < k := ⟨hb_pos, hdiv_lt⟩
  change (if h : 0 < b ∧ v.val / b < k then
    splitBlock b α ⟨v.val / b, h.2⟩ ⟨v.val % b, Nat.mod_lt _ h.1⟩ else false) = α v
  rw [dif_pos hcond]
  unfold splitBlock
  have heq : v.val / b * b + v.val % b = v.val := by
    have h := Nat.div_add_mod v.val b
    linarith [Nat.mul_comm b (v.val / b)]
  have hlt : v.val / b * b + v.val % b < n := by rw [heq]; exact v.isLt
  dsimp only
  rw [dif_pos hlt]
  congr 1
  exact Fin.ext heq

/-- Partial assignment `β : Fin b → Bool` on block `g` satisfies some literal of clause `C`. -/
def blockSatClause {n k : ℕ} (b : ℕ) (g : Fin k) (β : Fin b → Bool) (C : Clause n) : Prop :=
  ∃ ℓ ∈ C, ∃ (hb : 0 < b), ℓ.var.val / b = g.val ∧ β ⟨ℓ.var.val % b, Nat.mod_lt _ hb⟩ = ℓ.pos

instance {n k : ℕ} (b : ℕ) (g : Fin k) (β : Fin b → Bool) (C : Clause n) :
    Decidable (blockSatClause b g β C) :=
  inferInstanceAs (Decidable
    (∃ ℓ ∈ C, ∃ (hb : 0 < b), ℓ.var.val / b = g.val ∧ β ⟨ℓ.var.val % b, Nat.mod_lt _ hb⟩ = ℓ.pos))

lemma clauseSat_combineBlocks_iff {n k : ℕ} (hk : 1 ≤ k)
    (αs : Fin k → (Fin (blockWidth n k) → Bool)) (C : Clause n) :
    Clause.Sat (combineBlocks αs) C ↔ ∃ g : Fin k, blockSatClause (blockWidth n k) g (αs g) C := by
  set b := blockWidth n k
  have hkb : n ≤ k * b := blockWidth_mul_ge hk
  constructor
  · rintro ⟨ℓ, hℓ, hsat⟩
    have hb_pos : 0 < b := by
      by_contra hb0
      have : b = 0 := by omega
      rw [this, mul_zero] at hkb
      exact absurd ℓ.var.isLt (by omega)
    have hdiv_lt : ℓ.var.val / b < k := by
      rw [Nat.div_lt_iff_lt_mul hb_pos]
      exact lt_of_lt_of_le ℓ.var.isLt (by linarith [Nat.mul_comm k b])
    have hcond : 0 < b ∧ ℓ.var.val / b < k := ⟨hb_pos, hdiv_lt⟩
    unfold Lit.Sat combineBlocks at hsat
    rw [dif_pos hcond] at hsat
    exact ⟨⟨ℓ.var.val / b, hdiv_lt⟩, ℓ, hℓ, hb_pos, rfl, hsat⟩
  · rintro ⟨g, ℓ, hℓ, hb_pos, hdiv_eq, hsat⟩
    have hdiv_lt : ℓ.var.val / b < k := by rw [hdiv_eq]; exact g.isLt
    have hcond : 0 < b ∧ ℓ.var.val / b < k := ⟨hb_pos, hdiv_lt⟩
    refine ⟨ℓ, hℓ, ?_⟩
    unfold Lit.Sat combineBlocks
    rw [dif_pos hcond]
    have hg : (⟨ℓ.var.val / b, hdiv_lt⟩ : Fin k) = g := Fin.ext hdiv_eq
    rwa [hg]

/-- Raw vertex type for the `3`-SAT → `k`-Dominating Set splitting reduction:
`k` cliques of size `2 ^ b`, `k * (k + 1)` private forcing vertices, and `m` clause vertices. -/
abbrev SatDomVert (k b m : ℕ) :=
  (Fin k × Fin (2 ^ b)) ⊕ ((Fin k × Fin (k + 1)) ⊕ Fin m)

/-- Raw graph of the `3`-SAT → `k`-Dominating Set splitting reduction. -/
def satToDomRaw {n : ℕ} (φ : KCNF 3 n) (k : ℕ) :
    SimpleGraph (SatDomVert k (blockWidth n k) φ.clauses.length) where
  Adj
    | .inl (g₁, x₁), .inl (g₂, x₂) => g₁ = g₂ ∧ x₁ ≠ x₂
    | .inl (g₁, _), .inr (.inl (g₂, _)) => g₁ = g₂
    | .inr (.inl (g₂, _)), .inl (g₁, _) => g₁ = g₂
    | .inl (g, x), .inr (.inr c) =>
        blockSatClause (blockWidth n k) g (decodeAssign (blockWidth n k) x.val) (φ.clauses[c])
    | .inr (.inr c), .inl (g, x) =>
        blockSatClause (blockWidth n k) g (decodeAssign (blockWidth n k) x.val) (φ.clauses[c])
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (⟨g₁, x₁⟩ | (⟨g₁, b₁⟩ | c₁)) (⟨g₂, x₂⟩ | (⟨g₂, b₂⟩ | c₂)) h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (⟨g, x⟩ | (⟨g, b⟩ | c)) h
    · exact h.2 rfl
    · exact h
    · exact h⟩

instance instDecidableRelSatToDomRaw {n : ℕ} (φ : KCNF 3 n) (k : ℕ) :
    DecidableRel (satToDomRaw φ k).Adj := by
  rintro (⟨g₁, x₁⟩ | (⟨g₁, b₁⟩ | c₁)) (⟨g₂, x₂⟩ | (⟨g₂, b₂⟩ | c₂)) <;>
    dsimp [satToDomRaw] <;> infer_instance

/-- Total vertex count of `satToDomGraph φ k`. -/
def satToDomSize (k n m : ℕ) : ℕ :=
  k * 2 ^ blockWidth n k + (k * (k + 1) + m)

/-- Bijection `SatDomVert k b m ≃ Fin (k * 2 ^ b + (k * (k + 1) + m))`. -/
def satDomVertEquivFin (k b m : ℕ) :
    SatDomVert k b m ≃ Fin (k * 2 ^ b + (k * (k + 1) + m)) :=
  (Equiv.sumCongr (finProdFinEquiv (m := k) (n := 2 ^ b))
    (Equiv.sumCongr (finProdFinEquiv (m := k) (n := k + 1)) (Equiv.refl (Fin m)))).trans
    ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)

/-- Packaged `SimpleGraph` on `Fin (satToDomSize k n φ.clauses.length)`. -/
def satToDomGraph {n : ℕ} (φ : KCNF 3 n) (k : ℕ) :
    SimpleGraph (Fin (satToDomSize k n φ.clauses.length)) :=
  SimpleGraph.comap (satDomVertEquivFin k (blockWidth n k) φ.clauses.length).symm
    (satToDomRaw φ k)

instance instDecidableRelSatToDomGraph {n : ℕ} (φ : KCNF 3 n) (k : ℕ) :
    DecidableRel (satToDomGraph φ k).Adj :=
  fun u v => instDecidableRelSatToDomRaw φ k
    ((satDomVertEquivFin k (blockWidth n k) φ.clauses.length).symm u)
    ((satDomVertEquivFin k (blockWidth n k) φ.clauses.length).symm v)

/-- `[PROVED]` **`satToDomSet_iff`**: For every `k ≥ 1`, a `3`-CNF formula `φ` on `n` variables
is satisfiable iff `satToDomGraph φ k` has a dominating set of size at most `k`. -/
theorem satToDomSet_iff {n : ℕ} (φ : KCNF 3 n) (k : ℕ) (hk : 1 ≤ k) :
    φ.IsSat ↔ HasDominatingSet (satToDomGraph φ k) k := by
  have hraw : φ.IsSat ↔ HasDominatingSet (satToDomRaw φ k) k := by
    constructor
    · rintro ⟨α, hα⟩
      let x (g : Fin k) : Fin (2 ^ blockWidth n k) :=
        ⟨encodeAssign (splitBlock (blockWidth n k) α g),
          encodeAssign_lt (splitBlock (blockWidth n k) α g)⟩
      let D : Finset (SatDomVert k (blockWidth n k) φ.clauses.length) :=
        Finset.univ.image (fun g => Sum.inl (g, x g))
      refine ⟨D, ?_, ?_⟩
      · calc D.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
          _ = k := by simp
      · rintro (⟨g, y⟩ | (⟨g, _⟩ | c))
        · by_cases hy : y = x g
          · subst hy
            exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ g))
          · exact Or.inr ⟨.inl (g, x g), Finset.mem_image_of_mem _ (Finset.mem_univ g),
              ⟨rfl, Ne.symm hy⟩⟩
        · exact Or.inr ⟨.inl (g, x g), Finset.mem_image_of_mem _ (Finset.mem_univ g), rfl⟩
        · have hsat : Clause.Sat (combineBlocks (n := n) (k := k) (b := blockWidth n k)
              (splitBlock (blockWidth n k) α)) (φ.clauses[c]) := by
            rw [combineBlocks_splitBlock hk]
            exact hα (φ.clauses[c]) (List.getElem_mem c.isLt)
          obtain ⟨g, hg⟩ := (clauseSat_combineBlocks_iff hk _ _).mp hsat
          refine Or.inr ⟨.inl (g, x g), Finset.mem_image_of_mem _ (Finset.mem_univ g), ?_⟩
          change blockSatClause (blockWidth n k) g
            (decodeAssign (blockWidth n k) (encodeAssign (splitBlock (blockWidth n k) α g)))
            (φ.clauses[c])
          rwa [decodeAssign_encodeAssign]
    · rintro ⟨D, hDcard, hdom⟩
      have hhit : ∀ g : Fin k, ∃ x : Fin (2 ^ blockWidth n k), Sum.inl (g, x) ∈ D := by
        intro g
        by_contra hnone
        push Not at hnone
        let Ag : Finset (SatDomVert k (blockWidth n k) φ.clauses.length) :=
          Finset.univ.image (fun b : Fin (k + 1) => Sum.inr (Sum.inl (g, b)))
        have hAg_sub : Ag ⊆ D := by
          intro v hv
          obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hv
          rcases hdom (.inr (.inl (g, b))) with hm | ⟨y, hyD, hadj⟩
          · exact hm
          · cases y with
            | inl p =>
              rcases p with ⟨g', x'⟩
              change g' = g at hadj
              subst hadj
              exact absurd hyD (hnone x')
            | inr r => cases r <;> exact False.elim hadj
        have hAg_card : Ag.card = k + 1 := by
          rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h),
            Finset.card_univ, Fintype.card_fin]
        have hle : k + 1 ≤ D.card := hAg_card ▸ Finset.card_le_card hAg_sub
        omega
      choose x hxD using hhit
      let S : Finset (SatDomVert k (blockWidth n k) φ.clauses.length) :=
        Finset.univ.image (fun g => Sum.inl (g, x g))
      have hS_sub : S ⊆ D := by
        intro v hv
        obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hv
        exact hxD g
      have hS_card : S.card = k := by
        rw [Finset.card_image_of_injective _ (fun g₁ g₂ h => (by simpa using h : g₁ = g₂ ∧ _).1),
          Finset.card_univ, Fintype.card_fin]
      have hD_eq : D = S := (Finset.eq_of_subset_of_card_le hS_sub (by omega)).symm
      let αs : Fin k → (Fin (blockWidth n k) → Bool) :=
        fun g => decodeAssign (blockWidth n k) (x g).val
      refine ⟨combineBlocks αs, ?_⟩
      intro C hC
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hC
      let c : Fin φ.clauses.length := ⟨idx, hidx⟩
      have hc_not : Sum.inr (Sum.inr c) ∉ D := by
        rw [hD_eq]
        intro hm
        obtain ⟨g, _, hg⟩ := Finset.mem_image.mp hm
        cases hg
      rcases (hdom (.inr (.inr c))).resolve_left hc_not with ⟨y, hyD, hadj⟩
      rw [hD_eq] at hyD
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hyD
      exact (clauseSat_combineBlocks_iff hk αs (φ.clauses[c])).mpr ⟨g, hadj⟩
  rw [hraw]
  unfold satToDomGraph
  let e := satDomVertEquivFin k (blockWidth n k) φ.clauses.length
  constructor
  · rintro ⟨D, hcard, hdom⟩
    refine ⟨D.image e, Finset.card_image_le.trans hcard, fun v => ?_⟩
    rcases hdom (e.symm v) with hm | ⟨u, hu, hadj⟩
    · exact Or.inl (Finset.mem_image.mpr ⟨e.symm v, hm, e.apply_symm_apply v⟩)
    · refine Or.inr ⟨e u, Finset.mem_image_of_mem e hu, ?_⟩
      change (satToDomRaw φ k).Adj (e.symm (e u)) (e.symm v)
      rwa [Equiv.symm_apply_apply]
  · rintro ⟨D, hcard, hdom⟩
    refine ⟨D.image e.symm, Finset.card_image_le.trans hcard, fun v => ?_⟩
    rcases hdom (e v) with hm | ⟨u, hu, hadj⟩
    · exact Or.inl (Finset.mem_image.mpr ⟨e v, hm, e.symm_apply_apply v⟩)
    · refine Or.inr ⟨e.symm u, Finset.mem_image_of_mem e.symm hu, ?_⟩
      have hadj' : (satToDomRaw φ k).Adj (e.symm u) (e.symm (e v)) := hadj
      rwa [Equiv.symm_apply_apply] at hadj'

/-- A fine-grained `k`-Dominating Set solver with worst-case cost bound `time N k`. -/
structure DomSetSolver where
  decide : ∀ {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj], ℕ → Bool
  correct : ∀ {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (k : ℕ),
    decide G k = true ↔ HasDominatingSet G k
  time : ℕ → ℕ → ℕ

/-- `S` runs in FPT time `O(f(k) · (N + 1)^c)`. -/
def DomSetSolver.RunsInFPT (S : DomSetSolver) : Prop :=
  ∃ (f : ℕ → ℕ) (c : ℕ), ∀ N k : ℕ, S.time N k ≤ f k * (N + 1) ^ c

/-- `S` runs in subexponential-in-`k` time `O((N + 1)^{ε k})` for `ε > 0`. -/
def DomSetSolver.RunsInSubexpK (S : DomSetSolver) (ε : ℝ) : Prop :=
  0 < ε ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ N k : ℕ, 1 ≤ k →
    (S.time N k : ℝ) ≤ C * ((N : ℝ) + 1) ^ (ε * (k : ℝ))

/-- Work overhead of constructing `satToDomGraph φ k`. -/
def satToDomOverhead (k n m : ℕ) : ℕ :=
  (satToDomSize k n m + 1) ^ 2

/-- `3`-CNF solver induced from a `DomSetSolver` via `satToDomGraph` for a fixed parameter `k ≥ 1`. -/
def kcnf3SolverFromDomSet (k : ℕ) (hk : 1 ≤ k) (D : DomSetSolver) : KCNFSolver 3 where
  decide φ := D.decide (satToDomGraph φ k) k
  correct φ := (D.correct (satToDomGraph φ k) k).trans (satToDomSet_iff φ k hk).symm
  time n m := satToDomOverhead k n m + D.time (satToDomSize k n m) k

/-- Extension of `FineGrainedComplexity.FineGrainedModel` tracking valid `k`-Dominating Set
solvers closed under `kcnf3SolverFromDomSet`. -/
structure DomSetFineGrainedModel extends FineGrainedModel where
  validDomSet : DomSetSolver → Prop
  closed_satToDomSet : ∀ (k : ℕ) (hk : 1 ≤ k) (D : DomSetSolver),
    validDomSet D → validKCNF 3 (kcnf3SolverFromDomSet k hk D)

private lemma satToDomSize_add_one_le (k n m : ℕ) (hk : 1 ≤ k) :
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

/-- `[PROVED]` **`kcnf3SolverFromDomSet_runsInTime_of_fpt`**: If `D` runs in FPT time
`f(k) · (N + 1)^c`, then for every `δ > 0`, picking `k = max 1 ⌈(max c 2) / δ⌉` yields a
`3`-CNF solver running in time `O(2 ^ (δ n) · (m + 1) ^ (max c 2))`. -/
theorem kcnf3SolverFromDomSet_runsInTime_of_fpt (D : DomSetSolver)
    (hfpt : D.RunsInFPT) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (k : ℕ) (hk : 1 ≤ k), (kcnf3SolverFromDomSet k hk D).RunsInTime δ := by
  obtain ⟨f, c, hbound⟩ := hfpt
  let d : ℕ := max c 2
  let k : ℕ := max 1 (Nat.ceil ((d : ℝ) / δ))
  have hk : 1 ≤ k := le_max_left _ _
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hd_le : (d : ℝ) / (k : ℝ) ≤ δ := by
    have h1 : (d : ℝ) / δ ≤ (k : ℝ) := by
      calc (d : ℝ) / δ ≤ (Nat.ceil ((d : ℝ) / δ) : ℝ) := Nat.le_ceil _
        _ ≤ (k : ℝ) := by exact_mod_cast le_max_right 1 _
    rw [div_le_iff₀ hk_pos]
    have h2 : (d : ℝ) ≤ (k : ℝ) * δ := (div_le_iff₀ hδ).mp h1
    linarith
  let A : ℝ := 2 * (k : ℝ) + (k : ℝ) * ((k : ℝ) + 1) + 1
  have hA_nn : 0 ≤ A := by positivity
  refine ⟨k, hk, (1 + (f k : ℝ)) * A ^ d, d, by positivity, ?_⟩
  intro n m
  have hN : ((satToDomSize k n m : ℝ) + 1) ≤ A * (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) * ((m : ℝ) + 1) :=
    satToDomSize_add_one_le k n m hk
  have hN_ge1 : (1 : ℝ) ≤ (satToDomSize k n m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (satToDomSize k n m)]
  have hpow_d : ((satToDomSize k n m : ℝ) + 1) ^ d ≤
      A ^ d * (2 : ℝ) ^ (δ * (n : ℝ)) * ((m : ℝ) + 1) ^ d := by
    have h1 := pow_le_pow_left₀ (by linarith) hN d
    have h2 : ((2 : ℝ) ^ ((n : ℝ) / (k : ℝ))) ^ d = (2 : ℝ) ^ (((d : ℝ) / (k : ℝ)) * (n : ℝ)) := by
      rw [← Real.rpow_natCast _ d, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    have h3 : (2 : ℝ) ^ (((d : ℝ) / (k : ℝ)) * (n : ℝ)) ≤ (2 : ℝ) ^ (δ * (n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right hd_le (Nat.cast_nonneg n))
    rw [mul_pow, mul_pow, h2] at h1
    exact h1.trans (by gcongr)
  have h1_le : ((satToDomSize k n m : ℝ) + 1) ^ 2 ≤ ((satToDomSize k n m : ℝ) + 1) ^ d :=
    pow_le_pow_right₀ hN_ge1 (le_max_right c 2)
  have h2_le : ((satToDomSize k n m : ℝ) + 1) ^ c ≤ ((satToDomSize k n m : ℝ) + 1) ^ d :=
    pow_le_pow_right₀ hN_ge1 (le_max_left c 2)
  have hD : (D.time (satToDomSize k n m) k : ℝ) ≤ (f k : ℝ) * ((satToDomSize k n m : ℝ) + 1) ^ d := by
    calc (D.time (satToDomSize k n m) k : ℝ)
        ≤ (f k : ℝ) * ((satToDomSize k n m : ℝ) + 1) ^ c := by
          exact_mod_cast hbound (satToDomSize k n m) k
      _ ≤ (f k : ℝ) * ((satToDomSize k n m : ℝ) + 1) ^ d := by gcongr
  change ((satToDomOverhead k n m + D.time (satToDomSize k n m) k : ℕ) : ℝ) ≤ _
  rw [Nat.cast_add]
  have hov : (satToDomOverhead k n m : ℝ) = ((satToDomSize k n m : ℝ) + 1) ^ 2 := by
    simp [satToDomOverhead]
  rw [hov]
  calc ((satToDomSize k n m : ℝ) + 1) ^ 2 + (D.time (satToDomSize k n m) k : ℝ)
      ≤ ((satToDomSize k n m : ℝ) + 1) ^ d + (f k : ℝ) * ((satToDomSize k n m : ℝ) + 1) ^ d :=
        add_le_add h1_le hD
    _ = (1 + (f k : ℝ)) * ((satToDomSize k n m : ℝ) + 1) ^ d := by ring
    _ ≤ (1 + (f k : ℝ)) * (A ^ d * (2 : ℝ) ^ (δ * (n : ℝ)) * ((m : ℝ) + 1) ^ d) := by gcongr
    _ = (1 + (f k : ℝ)) * A ^ d * (2 : ℝ) ^ (δ * (n : ℝ)) * ((m : ℝ) + 1) ^ d := by ring

/-- `[CONDITIONAL]` **`eth_implies_no_fpt_domSet`**: Conditioned on `FineGrainedComplexity.ETH`
in `𝓜.toFineGrainedModel`, no valid `k`-Dominating Set solver runs in FPT time
`f(k) · (N + 1) ^ c`. -/
theorem eth_implies_no_fpt_domSet (𝓜 : DomSetFineGrainedModel)
    (heth : ETH 𝓜.toFineGrainedModel) :
    ∀ D : DomSetSolver, 𝓜.validDomSet D → ¬ D.RunsInFPT := by
  intro D hvalid hfpt
  obtain ⟨δ, hδ, hno⟩ := heth
  obtain ⟨k, hk, hruns⟩ := kcnf3SolverFromDomSet_runsInTime_of_fpt D hfpt δ hδ
  exact hno (kcnf3SolverFromDomSet k hk D) (𝓜.closed_satToDomSet k hk D hvalid) hruns

/-- `[CONDITIONAL]` **`eth_implies_domSet_not_subexp_k`**: Conditioned on
`FineGrainedComplexity.ETH`, there exists `ε > 0` such that no valid `k`-Dominating Set solver
runs in time `O((N + 1) ^ (ε * k))`. -/
theorem eth_implies_domSet_not_subexp_k (𝓜 : DomSetFineGrainedModel)
    (heth : ETH 𝓜.toFineGrainedModel) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ D : DomSetSolver, 𝓜.validDomSet D → ¬ D.RunsInSubexpK ε := by
  obtain ⟨δ, hδ, hno⟩ := heth
  refine ⟨δ, hδ, fun D hvalid hsub => ?_⟩
  obtain ⟨_, C, hC_nn, hbound⟩ := hsub
  let k : ℕ := max 1 (Nat.ceil (2 / δ))
  have hk : 1 ≤ k := le_max_left _ _
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have h2_le : (2 : ℝ) / (k : ℝ) ≤ δ := by
    have h1 : 2 / δ ≤ (k : ℝ) := by
      calc 2 / δ ≤ (Nat.ceil (2 / δ) : ℝ) := Nat.le_ceil _
        _ ≤ (k : ℝ) := by exact_mod_cast le_max_right 1 _
    rw [div_le_iff₀ hk_pos]
    have h2 : (2 : ℝ) ≤ (k : ℝ) * δ := (div_le_iff₀ hδ).mp h1
    linarith
  let A : ℝ := 2 * (k : ℝ) + (k : ℝ) * ((k : ℝ) + 1) + 1
  have hA_nn : 0 ≤ A := by positivity
  let c : ℕ := max 2 (Nat.ceil (δ * (k : ℝ)))
  have hδk_le : δ * (k : ℝ) ≤ (c : ℝ) := by
    calc δ * (k : ℝ) ≤ (Nat.ceil (δ * (k : ℝ)) : ℝ) := Nat.le_ceil _
      _ ≤ (c : ℝ) := by exact_mod_cast le_max_right 2 _
  have hruns : (kcnf3SolverFromDomSet k hk D).RunsInTime δ := by
    refine ⟨A ^ 2 + C * A ^ (δ * (k : ℝ)), c, by positivity, ?_⟩
    intro n m
    have hN : ((satToDomSize k n m : ℝ) + 1) ≤ A * (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) * ((m : ℝ) + 1) :=
      satToDomSize_add_one_le k n m hk
    have hN_nn : 0 ≤ (satToDomSize k n m : ℝ) + 1 := by positivity
    have hm1_ge1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith
    have hov : (satToDomOverhead k n m : ℝ) ≤ A ^ 2 * (2 : ℝ) ^ (δ * (n : ℝ)) * ((m : ℝ) + 1) ^ c := by
      have h1 := pow_le_pow_left₀ hN_nn hN 2
      have h2 : ((2 : ℝ) ^ ((n : ℝ) / (k : ℝ))) ^ 2 = (2 : ℝ) ^ (((2 : ℝ) / (k : ℝ)) * (n : ℝ)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      have h3 : (2 : ℝ) ^ (((2 : ℝ) / (k : ℝ)) * (n : ℝ)) ≤ (2 : ℝ) ^ (δ * (n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_right h2_le (Nat.cast_nonneg n))
      have h4 : ((m : ℝ) + 1) ^ 2 ≤ ((m : ℝ) + 1) ^ c :=
        pow_le_pow_right₀ hm1_ge1 (le_max_left 2 _)
      rw [mul_pow, mul_pow, h2] at h1
      have : (satToDomOverhead k n m : ℝ) = ((satToDomSize k n m : ℝ) + 1) ^ 2 := by
        simp [satToDomOverhead]
      rw [this]
      exact h1.trans (by gcongr)
    have hD : (D.time (satToDomSize k n m) k : ℝ) ≤
        C * A ^ (δ * (k : ℝ)) * (2 : ℝ) ^ (δ * (n : ℝ)) * ((m : ℝ) + 1) ^ c := by
      have h1 := hbound (satToDomSize k n m) k hk
      have hδk_nn : 0 ≤ δ * (k : ℝ) := by positivity
      have h2 : ((satToDomSize k n m : ℝ) + 1) ^ (δ * (k : ℝ)) ≤
          (A * (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) * ((m : ℝ) + 1)) ^ (δ * (k : ℝ)) :=
        Real.rpow_le_rpow hN_nn hN hδk_nn
      rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow hA_nn (by positivity),
          ← Real.rpow_mul (by norm_num)] at h2
      have hcancel : (n : ℝ) / (k : ℝ) * (δ * (k : ℝ)) = δ * (n : ℝ) := by
        field_simp
      rw [hcancel] at h2
      have hmc : ((m : ℝ) + 1) ^ (δ * (k : ℝ)) ≤ ((m : ℝ) + 1) ^ (c : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hm1_ge1 hδk_le
      rw [Real.rpow_natCast] at hmc
      calc (D.time (satToDomSize k n m) k : ℝ)
          ≤ C * ((satToDomSize k n m : ℝ) + 1) ^ (δ * (k : ℝ)) := h1
        _ ≤ C * (A ^ (δ * (k : ℝ)) * (2 : ℝ) ^ (δ * (n : ℝ)) * ((m : ℝ) + 1) ^ (δ * (k : ℝ))) :=
            mul_le_mul_of_nonneg_left h2 hC_nn
        _ ≤ C * (A ^ (δ * (k : ℝ)) * (2 : ℝ) ^ (δ * (n : ℝ)) * ((m : ℝ) + 1) ^ c) := by gcongr
        _ = C * A ^ (δ * (k : ℝ)) * (2 : ℝ) ^ (δ * (n : ℝ)) * ((m : ℝ) + 1) ^ c := by ring
    change ((satToDomOverhead k n m + D.time (satToDomSize k n m) k : ℕ) : ℝ) ≤ _
    rw [Nat.cast_add]
    calc (satToDomOverhead k n m : ℝ) + (D.time (satToDomSize k n m) k : ℝ)
        ≤ A ^ 2 * (2 : ℝ) ^ (δ * (n : ℝ)) * ((m : ℝ) + 1) ^ c +
            C * A ^ (δ * (k : ℝ)) * (2 : ℝ) ^ (δ * (n : ℝ)) * ((m : ℝ) + 1) ^ c :=
          add_le_add hov hD
      _ = (A ^ 2 + C * A ^ (δ * (k : ℝ))) * (2 : ℝ) ^ (δ * (n : ℝ)) * ((m : ℝ) + 1) ^ c := by ring
  exact hno (kcnf3SolverFromDomSet k hk D) (𝓜.closed_satToDomSet k hk D hvalid) hruns

/-- Concrete model extending `FineGrainedComplexity.canonicalHardModel` witnessing that the
hypotheses of `eth_implies_no_fpt_domSet` and `eth_implies_domSet_not_subexp_k` are satisfiable
(non-vacuous). -/
def canonicalHardDomSetModel : DomSetFineGrainedModel where
  toFineGrainedModel := canonicalHardModel
  validDomSet D := ∀ N k : ℕ, 1 ≤ k → (N / k) ^ k ≤ D.time N k
  closed_satToDomSet k hk D hD n m := by
    change 2 ^ n ≤ satToDomOverhead k n m + D.time (satToDomSize k n m) k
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
    omega

/-- `[PROVED]` Non-vacuity witness: `ETH` holds in `canonicalHardDomSetModel`. -/
theorem eth_canonicalHardDomSetModel : ETH canonicalHardDomSetModel.toFineGrainedModel :=
  eth_canonicalHardModel

end ParameterizedHardness

/-! ## Section 6: Concrete Non-Vacuity Witnesses (`[PROVED]`) -/

section ConcreteWitnesses

local instance instDecidableRelWitnessStar4 : DecidableRel witnessStar4.Adj := fun u v =>
  inferInstanceAs (Decidable ((u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)))

/-- `[PROVED]` **`buss_kernel_star_witness`**: On the star `K_{1,3}`
(`ApproximationHardness.witnessStar4`) with budget `k = 1`, Buss's rule identifies the unique
high-degree center `{0}`, leaving a kernel with `0` edges (`≤ 1 ^ 2`) and `0` non-isolated vertices
(`≤ 1 ^ 2 + 1`), and confirms a vertex cover of size `1`. -/
theorem buss_kernel_star_witness :
    bussHighDeg witnessStar4 1 = {0} ∧
    (bussKernel witnessStar4 1).edgeFinset.card = 0 ∧
    (nonIsolated (bussKernel witnessStar4 1)).card = 0 ∧
    (bussKernel witnessStar4 1).edgeFinset.card ≤ 1 ^ 2 ∧
    (nonIsolated (bussKernel witnessStar4 1)).card ≤ 1 ^ 2 + 1 ∧
    HasVertexCover witnessStar4 1 := by
  have hdeg : ∀ v : Fin 4, witnessStar4.degree v = if v = 0 then 3 else 1 := by
    intro v
    rw [← witnessStar4.card_neighborFinset_eq_degree v]
    fin_cases v
    · have h : witnessStar4.neighborFinset 0 = {1, 2, 3} := by
        ext w; rw [SimpleGraph.mem_neighborFinset]; fin_cases w <;> simp [witnessStar4]
      simp [h]
    · have h : witnessStar4.neighborFinset 1 = {0} := by
        ext w; rw [SimpleGraph.mem_neighborFinset]; fin_cases w <;> simp [witnessStar4]
      simp [h]
    · have h : witnessStar4.neighborFinset 2 = {0} := by
        ext w; rw [SimpleGraph.mem_neighborFinset]; fin_cases w <;> simp [witnessStar4]
      simp [h]
    · have h : witnessStar4.neighborFinset 3 = {0} := by
        ext w; rw [SimpleGraph.mem_neighborFinset]; fin_cases w <;> simp [witnessStar4]
      simp [h]
  have hdec : bussHighDeg witnessStar4 1 = {0} := by
    ext v
    simp only [bussHighDeg, Finset.mem_filter, Finset.mem_univ, true_and, hdeg v,
      Finset.mem_singleton]
    fin_cases v <;> simp
  have hker_no_edge : ∀ u v : Fin 4, ¬ (bussKernel witnessStar4 1).Adj u v := by
    intro u v h
    have h1 : u ≠ 0 := by simpa [hdec] using h.2.1
    have h2 : v ≠ 0 := by simpa [hdec] using h.2.2
    rcases h.1 with ⟨hu, _⟩ | ⟨hv, _⟩
    · exact h1 hu
    · exact h2 hv
  have hedges : (bussKernel witnessStar4 1).edgeFinset.card = 0 := by
    have hemp : (bussKernel witnessStar4 1).edgeFinset = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ u v => simp [hker_no_edge u v]
    simp [hemp]
  have hverts : (nonIsolated (bussKernel witnessStar4 1)).card = 0 := by
    have hemp : nonIsolated (bussKernel witnessStar4 1) = ∅ := by
      ext v
      simp only [nonIsolated, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_lt, Nat.le_zero]
      rw [← (bussKernel witnessStar4 1).card_neighborFinset_eq_degree v]
      have : (bussKernel witnessStar4 1).neighborFinset v = ∅ := by
        ext w; simp [hker_no_edge v w]
      simp [this]
    simp [hemp]
  have hcov : HasVertexCover witnessStar4 1 := by
    refine ⟨{0}, ?_, by simp⟩
    intro u v hadj
    rcases hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  exact ⟨hdec, hedges, hverts, by omega, by omega, hcov⟩

/-- The `5`-cycle graph `C_5` on `Fin 5`. -/
def cycle5 : SimpleGraph (Fin 5) where
  Adj u v :=
    (u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by fin_cases u <;> omega⟩

instance : DecidableRel cycle5.Adj := fun u v =>
  inferInstanceAs (Decidable ((u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val))

/-- `[PROVED]` **`vcBranchSolve_C5_witness`**: On `C_5`, the bounded search-tree solver rejects
`k = 2`, accepts `k = 3`, stays within the `2 ^ (k + 1) - 1` call bound, and certifies
`vertexCoverNum cycle5 = 3`. -/
theorem vcBranchSolve_C5_witness :
    vcBranchSolve 2 (graphEdgeList cycle5) = false ∧
    vcBranchSolve 3 (graphEdgeList cycle5) = true ∧
    vcBranchCalls 2 (graphEdgeList cycle5) ≤ 2 ^ 3 - 1 ∧
    vertexCoverNum cycle5 = 3 := by
  have h2 : vcBranchSolve 2 (graphEdgeList cycle5) = false := by decide
  have h3 : vcBranchSolve 3 (graphEdgeList cycle5) = true := by decide
  have hcalls : vcBranchCalls 2 (graphEdgeList cycle5) ≤ 2 ^ 3 - 1 :=
    (vcBranchSolve_calls_le 2 (graphEdgeList cycle5)).1
  have hnum : vertexCoverNum cycle5 = 3 := by
    apply le_antisymm
    · obtain ⟨S, hcov, hcard⟩ := (vcBranchSolve_correct cycle5 3).mp h3
      exact (vertexCoverNum_le_of_isVertexCover cycle5 hcov).trans hcard
    · by_contra hlt
      obtain ⟨S, hcov, hcard⟩ := exists_vertexCover_card_eq_vertexCoverNum cycle5
      have hhas : HasVertexCover cycle5 2 := ⟨S, hcov, by omega⟩
      have ht : vcBranchSolve 2 (graphEdgeList cycle5) = true :=
        (vcBranchSolve_correct cycle5 2).mpr hhas
      rw [h2] at ht
      cases ht
  exact ⟨h2, h3, hcalls, hnum⟩

/-- `[PROVED]` **`sunflower_kernel_witness`**: A concrete `2`-Hitting Set instance of `9` pairs
(exceeding `sunflowerBound 2 3 = 2! * 2 ^ 2 = 8`) contains a `3`-sunflower with core `{0}` and
has an equivalent kernel of cardinality at most `8`. -/
theorem sunflower_kernel_witness :
    let F : Finset (Finset (Fin 10)) :=
      {{0, 1}, {0, 2}, {0, 3}, {4, 5}, {5, 6}, {6, 7}, {7, 8}, {8, 9}, {4, 9}}
    sunflowerBound 2 3 < F.card ∧
    ∃ F' : Finset (Finset (Fin 10)),
      (∀ B ∈ F', B.card ≤ 2) ∧
      (HasHittingSet F 2 ↔ HasHittingSet F' 2) ∧
      F'.card ≤ (2 : ℕ).factorial * 2 ^ 2 := by
  intro F
  have hgt : sunflowerBound 2 3 < F.card := by decide
  have hle : ∀ A ∈ F, A.card ≤ 2 := by
    intro A hA
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨F', hF'le, _, hF'eq, hF'card⟩ :=
    dHittingSet_sunflower_kernel_exists F.card 2 2 (by omega) F le_rfl hle
  exact ⟨hgt, F', hF'le, hF'eq, hF'card⟩

/-- The `4`-vertex path graph `P_4` (`0 — 1 — 2 — 3`). -/
def path4 : SimpleGraph (Fin 4) where
  Adj u v := u.val + 1 = v.val ∨ v.val + 1 = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by omega⟩

instance : DecidableRel path4.Adj := fun u v =>
  inferInstanceAs (Decidable (u.val + 1 = v.val ∨ v.val + 1 = u.val))

/-- `[PROVED]` **`colorfulPathDP_P4_witness`**: On `P_4`, `colorfulPathDP` accepts the rainbow
coloring `id` (certifying `HasSimplePath path4 4`), rejects a `2`-coloring, and has memoized cost
exactly `2 ^ 4 * (4 + 2 * 3) = 160`. -/
theorem colorfulPathDP_P4_witness :
    let colGood : Fin 4 → Fin 4 := id
    let colBad : Fin 4 → Fin 4 := fun i => ⟨i.val % 2, by omega⟩
    colorfulPathDP path4 colGood = true ∧
    colorfulPathDP path4 colBad = false ∧
    HasSimplePath path4 4 ∧
    colorfulPathDPCost path4 4 = 160 := by
  intro colGood colBad
  have hgood : colorfulPathDP path4 colGood = true := by decide
  have hbad : colorfulPathDP path4 colBad = false := by decide
  have hpath : HasSimplePath path4 4 := by
    obtain ⟨p, hp, _⟩ := (colorfulPathDP_correct path4 colGood).mp hgood
    exact ⟨p, hp⟩
  have hedges : path4.edgeFinset.card = 3 := by
    rw [← graphEdgeList_length_eq path4]
    decide
  have hcost : colorfulPathDPCost path4 4 = 160 := by
    rw [(colorfulPathDP_cost_le path4 4).1, hedges]
    norm_num
  exact ⟨hgood, hbad, hpath, hcost⟩

/-- `[PROVED]` **`multicolored_clique_K3_witness`**: On the triangle `K_3`, `multicoloredBlowup`
produces a `3`-multicolored clique whose `mcToDomGraph` image has exact minimum dominating set
size `3` (YES for `k = 3`, NO for `k = 2`). -/
theorem multicolored_clique_K3_witness :
    let K3 : SimpleGraph (Fin 3) := ⊤
    let mcI := multicoloredBlowupInst K3 3
    HasClique K3 3 ∧
    HasMulticoloredClique mcI ∧
    HasDominatingSet (mcToDomGraph mcI) 3 ∧
    ¬ HasDominatingSet (mcToDomGraph mcI) 2 := by
  intro K3 mcI
  have hcl : HasClique K3 3 := by
    refine ⟨Finset.univ, ?_, by simp⟩
    intro u _ v _ hne
    exact hne
  have hmc : HasMulticoloredClique mcI := (multicoloredBlowup_iff K3 3).mp hcl
  have hdom3 : HasDominatingSet (mcToDomGraph mcI) 3 := (mcToDomGraph_iff mcI).mpr hmc
  have hndom2 : ¬ HasDominatingSet (mcToDomGraph mcI) 2 := by
    intro hdom
    have hraw : HasDominatingSet (mcToDomRaw mcI) 2 := by
      obtain ⟨D, hcard, hd⟩ := hdom
      let e := (mcDomVertEquivFin mcI.n mcI.k).trans
        (finCongr (show mcI.n + (mcI.k * (mcI.k + 1) + mcI.k * mcI.n) = mcToDomSize mcI by
          unfold mcToDomSize; simp [mcI, multicoloredBlowupInst]))
      refine ⟨D.image e.symm, Finset.card_image_le.trans hcard, fun v => ?_⟩
      unfold mcToDomGraph at hd
      have hk : mcI.k ≠ 0 := by decide
      rw [dif_neg hk] at hd
      rcases hd (e v) with hm | ⟨u, hu, hadj⟩
      · exact Or.inl (Finset.mem_image.mpr ⟨e v, hm, e.symm_apply_apply v⟩)
      · refine Or.inr ⟨e.symm u, Finset.mem_image_of_mem e.symm hu, ?_⟩
        have hadj' : (mcToDomRaw mcI).Adj (e.symm u) (e.symm (e v)) := hadj
        rwa [Equiv.symm_apply_apply] at hadj'
    obtain ⟨D, hDcard, hd⟩ := hraw
    have hhit : ∀ i : Fin 3, ∃ v : Fin 9, mcI.color v = i ∧ Sum.inl v ∈ D := by
      intro i
      by_contra hnone
      push Not at hnone
      let Ai : Finset (MCDomVert mcI.n mcI.k) :=
        Finset.univ.image (fun b : Fin 4 => Sum.inr (Sum.inl (i, b)))
      have hAi_sub : Ai ⊆ D := by
        intro x hx
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx
        rcases hd (.inr (.inl (i, b))) with hm | ⟨y, hyD, hadj⟩
        · exact hm
        · cases y with
          | inl v => exact absurd hyD (hnone v hadj)
          | inr r => cases r <;> exact False.elim hadj
      have hAi_card : Ai.card = 4 := by
        rw [Finset.card_image_of_injective _ (fun a b h => by
            exact congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj h))),
          Finset.card_univ, Fintype.card_fin]
      have hle : 4 ≤ D.card := hAi_card ▸ Finset.card_le_card hAi_sub
      omega
    choose f hfcol hfmem using hhit
    have hfinj : Function.Injective (fun i : Fin 3 => (Sum.inl (f i) : MCDomVert mcI.n mcI.k)) := by
      intro i j hij
      have := congrArg mcI.color (Sum.inl.inj hij)
      rwa [hfcol i, hfcol j] at this
    let S : Finset (MCDomVert mcI.n mcI.k) := Finset.univ.image (fun i => Sum.inl (f i))
    have hS_sub : S ⊆ D := fun x hx => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hfmem i
    have hS_card : S.card = 3 := by
      rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
    have hle : 3 ≤ D.card := hS_card ▸ Finset.card_le_card hS_sub
    omega
  exact ⟨hcl, hmc, hdom3, hndom2⟩

end ConcreteWitnesses

end ComplexityTheory.ParameterizedComplexity
