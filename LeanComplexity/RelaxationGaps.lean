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

public import LeanComplexity.ProofComplexity
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# LP and SDP Relaxation Integrality Gaps (`[PROVED]`, `[BARRIER]`)

This file formalizes three classical integrality-gap results showing that standard
polynomial-size linear programming (LP) and semidefinite programming (SDP) relaxations
of `NP`-complete optimization and satisfiability problems are strictly non-exact:

1. **SAT-LP Fractional Relaxation Gap** (`Section 1`):
   - Every Boolean satisfying assignment lifts to a `{0, 1}`-valued feasible point of the
     standard clause-sum LP relaxation (`satLP_sound_of_integral`).
   - Every CNF formula whose clauses all have width at least `2` — including unsatisfiable
     2-CNFs — admits the constant `1/2` fractional LP solution (`satLP_allHalf_feasible`).
   - Concrete unsatisfiable 2-CNF witness `unsat2CNF` on 2 variables proving strict
     non-exactness (`unsat2CNF_unsat`, `unsat2CNF_lp_feasible`, `satLP_not_exact`).

2. **Vertex Cover LP Integrality Gap** (`Section 2`):
   - Every finite simple graph on `n` vertices admits the constant `1/2` fractional vertex
     cover of cost `n / 2` (`half_isFracVertexCover`, `fracCost_half`).
   - On the complete graph `K_n`, every integral vertex cover has cardinality at least `n - 1`
     (`complete_vertexCover_ge`), and `n - 1` is attained for `n ≥ 1`
     (`complete_vertexCover_opt_exists`).
   - Consequently, for every `n ≥ 3`, the LP optimum is strictly smaller than the integral
     optimum, with exact integrality-gap ratio `2(n - 1)/n` approaching `2`
     (`vertexCover_lp_gap`, `vertexCover_lp_gap_approaches_two`).

3. **Goemans–Williamson (1995) Max-Cut SDP Integrality Gap on `C₅`** (`Section 3`):
   - On the 5-cycle `C₅`, every integral 2-coloring cuts at most `4` edges
     (`maxCut_C5_le_four`), and `4` is attained (`maxCut_C5_eq_four_witness`).
   - Every Boolean cut lifts soundly to a 1D unit-vector SDP embedding of identical objective
     value (`boolEmbedding_unit`, `sdpCutValue_of_bool`).
   - The explicit 2D Goemans–Williamson pentagram unit-vector embedding
     `v_k = (cos(4πk/5), sin(4πk/5))` (written in exact radical coordinates `gwC5Vec`) is a
     valid unit embedding (`gwC5_unit`) achieving exact SDP objective value
     `5 * (5 + √5) / 8 ≈ 4.5225 > 4` (`gwC5_sdpValue`, `gwC5_strict_gap`,
     `gwC5_sdpValue_gt_452`, `gwC5_gap_ratio_gt`).

## Epistemic Status and Scope

- **`[PROVED]` / `[BARRIER]`**: Every theorem in this file is a classical combinatorial or
  geometric integrality-gap result.
- **What this rules out**: Exactness of the naive clause-sum SAT LP, the standard edge-covering
  Vertex Cover LP, and the basic Goemans–Williamson Max-Cut SDP relaxation (a recurring motif
  in claimed polynomial-time LP/SDP algorithms for `SAT`, `Vertex Cover`, and `Max-Cut` on
  Woeginger's `P`-versus-`NP` list).
- **What this does NOT prove**: These barriers rule out only these specific relaxations (and
  do not rule out stronger hierarchies or imply anything about `P` vs `NP`).

## References

- Michel X. Goemans and David P. Williamson. *Improved Approximation Algorithms for Maximum
  Cut and Satisfiability Problems Using Semidefinite Programming*. Journal of the ACM,
  42(6):1115–1145, 1995.
- Vijay V. Vazirani. *Approximation Algorithms*. Springer, 2001 (Chapter 14: Vertex Cover LP).
- Gerhard J. Woeginger. *The P-versus-NP page*.
-/

@[expose] public section

namespace ComplexityTheory.RelaxationGaps

open ComplexityTheory.ProofComplexity

/-! ## Section 1: SAT-LP Fractional Relaxation Gap -/

/-- Standard linear programming relaxation of CNF satisfiability: each variable lies in `[0, 1]`
and the literal sum of every clause is at least `1`. -/
def SatLPFeasible {n : ℕ} (F : CNF n) (y : Fin n → ℚ) : Prop :=
  (∀ i : Fin n, 0 ≤ y i ∧ y i ≤ 1) ∧
  ∀ C ∈ F, (1 : ℚ) ≤ ∑ ℓ ∈ C, (if ℓ.2 then y ℓ.1 else 1 - y ℓ.1)

/-- Lifting of a Boolean truth assignment `α : Fin n → Bool` to `{0, 1}^n ⊆ ℚ^n`. -/
def boolToRat {n : ℕ} (α : Fin n → Bool) : Fin n → ℚ :=
  fun i => if α i then 1 else 0

theorem satLitVal_nonneg {n : ℕ} {y : Fin n → ℚ}
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) (ℓ : ResLiteral n) :
    0 ≤ (if ℓ.2 then y ℓ.1 else 1 - y ℓ.1) := by
  have ⟨h0, h1⟩ := hy ℓ.1
  cases ℓ.2 <;> simp <;> linarith

/-- **Soundness of the SAT-LP relaxation** (`[PROVED]`): every Boolean satisfying assignment
lifts to a `{0, 1}`-valued LP-feasible point. -/
theorem satLP_sound_of_integral {n : ℕ} {F : CNF n} {α : Fin n → Bool}
    (hα : F.eval α) :
    SatLPFeasible F (boolToRat α) := by
  have hbounds : ∀ i : Fin n, 0 ≤ boolToRat α i ∧ boolToRat α i ≤ 1 := by
    intro i
    unfold boolToRat
    cases α i <;> norm_num
  refine ⟨hbounds, ?_⟩
  intro C hC
  rcases hα C hC with ⟨ℓ, hℓ, hval⟩
  have hterm : (if ℓ.2 then boolToRat α ℓ.1 else 1 - boolToRat α ℓ.1) = 1 := by
    unfold boolToRat
    cases hp : ℓ.2 <;> simp [hp] at hval ⊢ <;> simp [hval]
  calc
    (1 : ℚ) = (if ℓ.2 then boolToRat α ℓ.1 else 1 - boolToRat α ℓ.1) := hterm.symm
    _ ≤ ∑ ℓ' ∈ C, (if ℓ'.2 then boolToRat α ℓ'.1 else 1 - boolToRat α ℓ'.1) :=
      Finset.single_le_sum (fun ℓ' _ => satLitVal_nonneg hbounds ℓ') hℓ

/-- **All-`1/2` SAT-LP feasibility** (`[PROVED]`, `[BARRIER]`): every CNF formula whose clauses
all have width at least `2` — regardless of satisfiability — admits the constant `1/2`
fractional LP solution. -/
theorem satLP_allHalf_feasible {n : ℕ} {F : CNF n}
    (hwidth : ∀ C ∈ F, 2 ≤ C.card) :
    SatLPFeasible F (fun _ => (1 / 2 : ℚ)) := by
  refine ⟨fun _ => by norm_num, ?_⟩
  intro C hC
  have hcard : (2 : ℚ) ≤ (C.card : ℚ) := by exact_mod_cast hwidth C hC
  have hsum :
      (∑ ℓ ∈ C, (if ℓ.2 then (1 / 2 : ℚ) else 1 - (1 / 2 : ℚ))) =
        (C.card : ℚ) * (1 / 2 : ℚ) := by
    have hconst :
        ∀ ℓ ∈ C, (if ℓ.2 then (1 / 2 : ℚ) else 1 - (1 / 2 : ℚ)) = (1 / 2 : ℚ) := by
      intro ℓ _
      cases ℓ.2 <;> norm_num
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  linarith

/-- Concrete unsatisfiable 2-CNF formula on 2 Boolean variables:
`(x₀ ∨ x₁) ∧ (x₀ ∨ ¬x₁) ∧ (¬x₀ ∨ x₁) ∧ (¬x₀ ∨ ¬x₁)`. -/
def unsat2CNF : CNF 2 :=
  { {((0 : Fin 2), true), ((1 : Fin 2), true)},
    {((0 : Fin 2), true), ((1 : Fin 2), false)},
    {((0 : Fin 2), false), ((1 : Fin 2), true)},
    {((0 : Fin 2), false), ((1 : Fin 2), false)} }

/-- Every clause of `unsat2CNF` has width `2`. -/
theorem unsat2CNF_width_ge_two : ∀ C ∈ unsat2CNF, 2 ≤ C.card := by
  decide

/-- `unsat2CNF` has no Boolean satisfying assignment. -/
theorem unsat2CNF_unsat : unsat2CNF.IsUnsat := by
  intro α hα
  cases h0 : α 0 <;> cases h1 : α 1
  · have hc : ({((0 : Fin 2), true), ((1 : Fin 2), true)} : Clause 2) ∈ unsat2CNF := by decide
    rcases hα _ hc with ⟨ℓ, hℓ, hval⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
    rcases hℓ with rfl | rfl <;> simp [h0, h1] at hval
  · have hc : ({((0 : Fin 2), true), ((1 : Fin 2), false)} : Clause 2) ∈ unsat2CNF := by decide
    rcases hα _ hc with ⟨ℓ, hℓ, hval⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
    rcases hℓ with rfl | rfl <;> simp [h0, h1] at hval
  · have hc : ({((0 : Fin 2), false), ((1 : Fin 2), true)} : Clause 2) ∈ unsat2CNF := by decide
    rcases hα _ hc with ⟨ℓ, hℓ, hval⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
    rcases hℓ with rfl | rfl <;> simp [h0, h1] at hval
  · have hc : ({((0 : Fin 2), false), ((1 : Fin 2), false)} : Clause 2) ∈ unsat2CNF := by decide
    rcases hα _ hc with ⟨ℓ, hℓ, hval⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
    rcases hℓ with rfl | rfl <;> simp [h0, h1] at hval

/-- `unsat2CNF` is feasible for the SAT-LP relaxation at the all-`1/2` point. -/
theorem unsat2CNF_lp_feasible : SatLPFeasible unsat2CNF (fun _ => (1 / 2 : ℚ)) :=
  satLP_allHalf_feasible unsat2CNF_width_ge_two

/-- **Non-exactness of the SAT-LP relaxation** (`[PROVED]`, `[BARRIER]`): there exists an
unsatisfiable 2-CNF formula that is nonetheless feasible for the standard SAT LP. -/
theorem satLP_not_exact :
    ∃ (F : CNF 2) (y : Fin 2 → ℚ), F.IsUnsat ∧ SatLPFeasible F y :=
  ⟨unsat2CNF, fun _ => (1 / 2 : ℚ), unsat2CNF_unsat, unsat2CNF_lp_feasible⟩

/-- Concrete satisfiable 2-CNF witness `(x₀ ∨ x₁) ∧ (¬x₀ ∨ x₁)` confirming non-vacuity of
`satLP_sound_of_integral`. -/
def sat2CNF : CNF 2 :=
  { {((0 : Fin 2), true), ((1 : Fin 2), true)},
    {((0 : Fin 2), false), ((1 : Fin 2), true)} }

theorem sat2CNF_sat : sat2CNF.eval (fun _ => true) := by
  intro C hC
  simp only [sat2CNF, Finset.mem_insert, Finset.mem_singleton] at hC
  rcases hC with rfl | rfl
  · exact ⟨((1 : Fin 2), true), by simp, rfl⟩
  · exact ⟨((1 : Fin 2), true), by simp, rfl⟩

theorem sat2CNF_integral_lp_feasible :
    SatLPFeasible sat2CNF (boolToRat (fun _ : Fin 2 => true)) :=
  satLP_sound_of_integral sat2CNF_sat

/-! ## Section 2: Vertex Cover LP Integrality Gap -/

/-- A subset `S` of vertices is an integral vertex cover of `G` if every edge has at least
one endpoint in `S`. -/
def IsVertexCover {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ u v : Fin n, G.Adj u v → u ∈ S ∨ v ∈ S

/-- A fractional vertex cover of `G` assigns each vertex a weight in `[0, 1]` such that every
edge has endpoint sum at least `1`. -/
def IsFracVertexCover {n : ℕ} (G : SimpleGraph (Fin n)) (y : Fin n → ℚ) : Prop :=
  (∀ v : Fin n, 0 ≤ y v ∧ y v ≤ 1) ∧
  ∀ u v : Fin n, G.Adj u v → (1 : ℚ) ≤ y u + y v

/-- Total fractional cost `∑_v y_v` of a vertex weighting `y : Fin n → ℚ`. -/
def fracCost {n : ℕ} (y : Fin n → ℚ) : ℚ :=
  ∑ v : Fin n, y v

/-- Indicator weighting of a vertex set `S ⊆ Fin n`. -/
def indicatorWeight {n : ℕ} (S : Finset (Fin n)) : Fin n → ℚ :=
  fun v => if v ∈ S then 1 else 0

/-- **Soundness of the Vertex Cover LP relaxation**: every integral vertex cover lifts to a
`{0, 1}`-valued fractional vertex cover of the same cost. -/
theorem fracVertexCover_of_integral {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hS : IsVertexCover G S) :
    IsFracVertexCover G (indicatorWeight S) ∧ fracCost (indicatorWeight S) = (S.card : ℚ) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro v
    unfold indicatorWeight
    split_ifs <;> norm_num
  · intro u v huv
    unfold indicatorWeight
    rcases hS u v huv with hu | hv
    · simp only [hu, ↓reduceIte]
      split_ifs <;> norm_num
    · simp only [hv, ↓reduceIte]
      split_ifs <;> norm_num
  · unfold fracCost indicatorWeight
    simp

/-- The constant `1/2` assignment is a fractional vertex cover for every finite simple graph. -/
theorem half_isFracVertexCover {n : ℕ} (G : SimpleGraph (Fin n)) :
    IsFracVertexCover G (fun _ => (1 / 2 : ℚ)) := by
  refine ⟨fun _ => by norm_num, fun _ _ _ => by norm_num⟩

/-- The total fractional cost of the constant `1/2` vertex cover on `n` vertices is `n / 2`. -/
theorem fracCost_half (n : ℕ) :
    fracCost (fun _ : Fin n => (1 / 2 : ℚ)) = (n : ℚ) / 2 := by
  unfold fracCost
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- For every `n ≥ 2`, every fractional vertex cover of `K_n` has total cost at least `n / 2`,
so the constant `1/2` assignment achieves the exact Vertex Cover LP optimum `n / 2`. -/
theorem complete_fracVertexCover_ge {n : ℕ} (hn : 2 ≤ n) {y : Fin n → ℚ}
    (hy : IsFracVertexCover (⊤ : SimpleGraph (Fin n)) y) :
    (n : ℚ) / 2 ≤ fracCost y := by
  have hsum :
      ∑ u : Fin n, ∑ _v ∈ (Finset.univ.erase u), (1 : ℚ) ≤
        ∑ u : Fin n, ∑ v ∈ (Finset.univ.erase u), (y u + y v) := by
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v hv => ?_
    exact hy.2 u v (Finset.ne_of_mem_erase hv).symm
  have hlhs :
      ∑ u : Fin n, ∑ _v ∈ (Finset.univ.erase u), (1 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) := by
    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    have h1 : 1 ≤ n := by omega
    rw [Nat.cast_sub h1, Nat.cast_one]
  have hrhs :
      ∑ u : Fin n, ∑ v ∈ (Finset.univ.erase u), (y u + y v) =
        2 * ((n : ℚ) - 1) * fracCost y := by
    have h1 : ∀ u : Fin n,
        ∑ v ∈ (Finset.univ.erase u), (y u + y v) =
          ((n : ℚ) - 1) * y u + (fracCost y - y u) := by
      intro u
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hn1 : 1 ≤ n := by omega
      rw [Nat.cast_sub hn1, Nat.cast_one]
      have herase : ∑ v ∈ (Finset.univ.erase u), y v + y u = fracCost y := by
        unfold fracCost
        exact Finset.sum_erase_add Finset.univ y (Finset.mem_univ u)
      linarith
    simp_rw [h1]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change ((n : ℚ) - 1) * fracCost y + ((n : ℚ) * fracCost y - fracCost y) = _
    ring
  rw [hlhs, hrhs] at hsum
  have hpos : (0 : ℚ) < (n : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  nlinarith

/-- Every integral vertex cover of the complete graph `K_n` has cardinality at least `n - 1`. -/
theorem complete_vertexCover_ge {n : ℕ} {S : Finset (Fin n)}
    (hS : IsVertexCover (⊤ : SimpleGraph (Fin n)) S) :
    n - 1 ≤ S.card := by
  have hcompl : (Sᶜ : Finset (Fin n)).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro u hu v hv
    by_contra huv
    have hadj : (⊤ : SimpleGraph (Fin n)).Adj u v := huv
    rcases hS u v hadj with hmem | hmem
    · exact (Finset.mem_compl.mp hu) hmem
    · exact (Finset.mem_compl.mp hv) hmem
  have htot : S.card + (Sᶜ : Finset (Fin n)).card = n := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  omega

/-- For every `n ≥ 1`, the complete graph `K_n` admits an integral vertex cover of exact
cardinality `n - 1`. -/
theorem complete_vertexCover_opt_exists {n : ℕ} (hn : 1 ≤ n) :
    ∃ S : Finset (Fin n), IsVertexCover (⊤ : SimpleGraph (Fin n)) S ∧ S.card = n - 1 := by
  let v₀ : Fin n := ⟨0, by omega⟩
  refine ⟨Finset.univ.erase v₀, ?_, ?_⟩
  · intro u v huv
    have hne : u ≠ v := huv
    by_cases hu : u = v₀
    · right
      exact Finset.mem_erase.mpr ⟨fun hv => hne (hu.trans hv.symm), Finset.mem_univ v⟩
    · left
      exact Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩
  · rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin]

/-- **Vertex Cover LP Integrality Gap on `K_n`** (`[PROVED]`, `[BARRIER]`): for every `n ≥ 3`,
the fractional `1/2`-cover has cost strictly below the integral optimum `n - 1`, with exact
integrality-gap ratio `2(n - 1)/n`. -/
theorem vertexCover_lp_gap {n : ℕ} (hn : 3 ≤ n) :
    fracCost (fun _ : Fin n => (1 / 2 : ℚ)) < (n - 1 : ℚ) ∧
    ((n - 1 : ℚ) / fracCost (fun _ : Fin n => (1 / 2 : ℚ))) = 2 * (n - 1 : ℚ) / n := by
  rw [fracCost_half]
  have hn_rat : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hn_ne : (n : ℚ) ≠ 0 := by linarith
  refine ⟨by linarith, ?_⟩
  field_simp [hn_ne]

/-- For every `n ≥ 3` and every integral vertex cover `S` of `K_n`, the ratio of `|S|` to the
LP relaxation cost `n / 2` is at least `2(n - 1)/n > 1`. -/
theorem vertexCover_lp_gap_of_cover {n : ℕ} (hn : 3 ≤ n) {S : Finset (Fin n)}
    (hS : IsVertexCover (⊤ : SimpleGraph (Fin n)) S) :
    fracCost (fun _ : Fin n => (1 / 2 : ℚ)) < (S.card : ℚ) ∧
    2 * (n - 1 : ℚ) / n ≤ (S.card : ℚ) / fracCost (fun _ : Fin n => (1 / 2 : ℚ)) := by
  have hcard_nat : n - 1 ≤ S.card := complete_vertexCover_ge hS
  have hcard : (n - 1 : ℚ) ≤ (S.card : ℚ) := by
    have h1 : 1 ≤ n := by omega
    have hcast : ((n - 1 : ℕ) : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hcard_nat
    rwa [Nat.cast_sub h1, Nat.cast_one] at hcast
  have ⟨hlt, hratio⟩ := vertexCover_lp_gap hn
  have hpos : (0 : ℚ) < fracCost (fun _ : Fin n => (1 / 2 : ℚ)) := by
    rw [fracCost_half]
    have hn_rat : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  refine ⟨lt_of_lt_of_le hlt hcard, ?_⟩
  rw [← hratio]
  exact div_le_div_of_nonneg_right hcard (le_of_lt hpos)

/-- Concrete triangle `K₃` witness: fractional cost is `3/2`, integral optimum is `2`,
giving exact ratio `4/3`. -/
theorem vertexCover_lp_gap_K3 :
    fracCost (fun _ : Fin 3 => (1 / 2 : ℚ)) = 3 / 2 ∧
    ((3 - 1 : ℚ) / fracCost (fun _ : Fin 3 => (1 / 2 : ℚ))) = 4 / 3 := by
  rw [fracCost_half]
  norm_num

/-- Concrete `K₄` witness: fractional cost is `2`, integral optimum is `3`,
giving exact ratio `3/2`. -/
theorem vertexCover_lp_gap_K4 :
    fracCost (fun _ : Fin 4 => (1 / 2 : ℚ)) = 2 ∧
    ((4 - 1 : ℚ) / fracCost (fun _ : Fin 4 => (1 / 2 : ℚ))) = 3 / 2 := by
  rw [fracCost_half]
  norm_num

/-- The Vertex Cover LP integrality gap `2(n - 1)/n` gets arbitrarily close to `2`: for every
`ε > 0`, there exists `n ≥ 3` with `2 - ε < 2(n - 1)/n`. -/
theorem vertexCover_lp_gap_approaches_two {ε : ℚ} (hε : 0 < ε) :
    ∃ n : ℕ, 3 ≤ n ∧
      2 - ε < ((n - 1 : ℚ) / fracCost (fun _ : Fin n => (1 / 2 : ℚ))) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
  let n : ℕ := max 3 m
  have hn3 : 3 ≤ n := le_max_left 3 m
  have hnm : (m : ℚ) ≤ (n : ℚ) := by exact_mod_cast le_max_right 3 m
  have hgt : 2 / ε < (n : ℚ) := lt_of_lt_of_le hm hnm
  have hn_pos : (0 : ℚ) < (n : ℚ) := by
    have : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn3
    linarith
  refine ⟨n, hn3, ?_⟩
  rw [(vertexCover_lp_gap hn3).2]
  have h2lt : (2 : ℚ) < (n : ℚ) * ε := (div_lt_iff₀ hε).mp hgt
  rw [lt_div_iff₀ hn_pos]
  linarith

/-! ## Section 3: Goemans–Williamson (1995) Max-Cut SDP Integrality Gap on `C₅` -/

/-- Adjacency relation of the 5-cycle `C₅` on `Fin 5`: edges `{0,1}, {1,2}, {2,3}, {3,4}, {4,0}`. -/
def C5Adj (u v : Fin 5) : Prop :=
  (u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val

instance : DecidableRel C5Adj := fun u v => by
  unfold C5Adj
  infer_instance

/-- The 5-cycle graph `C₅` as a `SimpleGraph (Fin 5)`. -/
def C5 : SimpleGraph (Fin 5) where
  Adj := C5Adj
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by fin_cases u <;> simp [C5Adj] at h⟩

instance : DecidableRel C5.Adj := fun u v => inferInstanceAs (Decidable (C5Adj u v))

/-- Canonical set of ordered undirected edges `(u, v)` with `u < v` in a finite simple graph. -/
def edgePairs {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2

/-- Exact enumeration of the 5 edges of `C₅`. -/
theorem edgePairs_C5 :
    edgePairs C5 =
      {((0 : Fin 5), (1 : Fin 5)), ((1 : Fin 5), (2 : Fin 5)),
       ((2 : Fin 5), (3 : Fin 5)), ((3 : Fin 5), (4 : Fin 5)),
       ((0 : Fin 5), (4 : Fin 5))} := by
  decide

/-- Number of edges of `G` cut by a 2-coloring `c : Fin n → Bool`. -/
def cutValue {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin n → Bool) : ℕ :=
  ((edgePairs G).filter fun p => c p.1 ≠ c p.2).card

/-- **Odd-cycle upper bound on `C₅`** (`[PROVED]`): no 2-coloring of `C₅` can cut all 5 edges,
so `cutValue C5 c ≤ 4` for every `c : Fin 5 → Bool`. -/
theorem maxCut_C5_le_four (c : Fin 5 → Bool) : cutValue C5 c ≤ 4 := by
  unfold cutValue
  have hssub :
      ((edgePairs C5).filter fun p => c p.1 ≠ c p.2) ⊂ edgePairs C5 := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro heq
    have hmem : ∀ p ∈ edgePairs C5, c p.1 ≠ c p.2 := by
      intro p hp
      rw [← heq] at hp
      exact (Finset.mem_filter.mp hp).2
    have h01 : c 0 ≠ c 1 := hmem (0, 1) (by decide)
    have h12 : c 1 ≠ c 2 := hmem (1, 2) (by decide)
    have h23 : c 2 ≠ c 3 := hmem (2, 3) (by decide)
    have h34 : c 3 ≠ c 4 := hmem (3, 4) (by decide)
    have h04 : c 0 ≠ c 4 := hmem (0, 4) (by decide)
    cases hc0 : c 0 <;> cases hc1 : c 1 <;> cases hc2 : c 2 <;>
      cases hc3 : c 3 <;> cases hc4 : c 4 <;>
      simp [hc0, hc1, hc2, hc3, hc4] at h01 h12 h23 h34 h04
  have hlt : ((edgePairs C5).filter fun p => c p.1 ≠ c p.2).card < (edgePairs C5).card :=
    Finset.card_lt_card hssub
  have hcard : (edgePairs C5).card = 5 := by decide
  omega

/-- Concrete 2-coloring of `C₅` cutting `4` edges. -/
def c5OptCut : Fin 5 → Bool :=
  ![true, false, true, false, true]

/-- The integral Max-Cut optimum `4` on `C₅` is attained by `c5OptCut`. -/
theorem maxCut_C5_eq_four_witness : cutValue C5 c5OptCut = 4 := by
  decide

/-- A vector assignment `v : Fin n → Fin d → ℝ` is a unit-sphere embedding if every vertex
vector has Euclidean norm squared equal to `1`. -/
def IsUnitEmbedding {n d : ℕ} (v : Fin n → Fin d → ℝ) : Prop :=
  ∀ i : Fin n, ∑ r : Fin d, (v i r) ^ 2 = 1

/-- Goemans–Williamson (1995) Max-Cut SDP objective value
`∑_{uv ∈ E} (1 - ⟨v_u, v_v⟩) / 2` for a vector assignment `v : Fin n → Fin d → ℝ`. -/
noncomputable def sdpCutValue {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n → Fin d → ℝ) : ℝ :=
  ∑ p ∈ edgePairs G, (1 - ∑ r : Fin d, v p.1 r * v p.2 r) / 2

/-- Embedding of a Boolean cut `c : Fin n → Bool` as 1D unit vectors `{+1, -1} ⊆ ℝ¹`. -/
noncomputable def boolEmbedding {n : ℕ} (c : Fin n → Bool) : Fin n → Fin 1 → ℝ :=
  fun i _ => if c i then 1 else -1

/-- Every Boolean cut embeds as a valid 1D unit-vector assignment. -/
theorem boolEmbedding_unit {n : ℕ} (c : Fin n → Bool) :
    IsUnitEmbedding (boolEmbedding c) := by
  intro i
  unfold boolEmbedding
  simp only [Fin.sum_univ_one]
  cases c i <;> norm_num

/-- **Soundness of the Max-Cut SDP relaxation** (`[PROVED]`): every Boolean cut lifts to a 1D
unit-vector embedding whose SDP objective equals the exact integral cut size. -/
theorem sdpCutValue_of_bool {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin n → Bool) :
    sdpCutValue G (boolEmbedding c) = (cutValue G c : ℝ) := by
  unfold sdpCutValue boolEmbedding cutValue
  have hterm :
      ∀ p ∈ edgePairs G,
        (1 - ∑ _r : Fin 1, (if c p.1 then (1 : ℝ) else -1) * (if c p.2 then 1 else -1)) / 2 =
          (if c p.1 ≠ c p.2 then (1 : ℝ) else 0) := by
    intro p _
    simp only [Fin.sum_univ_one]
    cases c p.1 <;> cases c p.2 <;> norm_num
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole]

/-- For every unit-vector embedding, each edge contributes at most `1` to `sdpCutValue`, so the
SDP relaxation never exceeds the total number of edges `|E(G)|`. -/
theorem sdpCutValue_le_edgeCount {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {v : Fin n → Fin d → ℝ} (hv : IsUnitEmbedding v) :
    sdpCutValue G v ≤ ((edgePairs G).card : ℝ) := by
  unfold sdpCutValue
  have hle :
      ∀ p ∈ edgePairs G, (1 - ∑ r : Fin d, v p.1 r * v p.2 r) / 2 ≤ (1 : ℝ) := by
    intro p _
    have hsq : (0 : ℝ) ≤ ∑ r : Fin d, (v p.1 r + v p.2 r) ^ 2 :=
      Finset.sum_nonneg fun r _ => sq_nonneg _
    have hexp :
        ∑ r : Fin d, (v p.1 r + v p.2 r) ^ 2 =
          (∑ r : Fin d, (v p.1 r) ^ 2) +
            2 * (∑ r : Fin d, v p.1 r * v p.2 r) +
            (∑ r : Fin d, (v p.2 r) ^ 2) := by
      have hpoint :
          ∀ r : Fin d,
            (v p.1 r + v p.2 r) ^ 2 =
              (v p.1 r) ^ 2 + 2 * (v p.1 r * v p.2 r) + (v p.2 r) ^ 2 := by
        intro r; ring
      simp_rw [hpoint, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp, hv p.1, hv p.2] at hsq
    linarith
  calc
    ∑ p ∈ edgePairs G, (1 - ∑ r : Fin d, v p.1 r * v p.2 r) / 2
        ≤ ∑ _p ∈ edgePairs G, (1 : ℝ) := Finset.sum_le_sum hle
    _ = ((edgePairs G).card : ℝ) := by simp

/-! ### Explicit Goemans–Williamson 2D Pentagram Embedding on `C₅` -/

/-- Exact radical coordinates of `cos(2π/5) = (√5 - 1)/4`, `cos(4π/5) = -(√5 + 1)/4`,
`sin(2π/5) = √((5 + √5)/8)`, and `sin(4π/5) = √((5 - √5)/8)`. -/
noncomputable def gwCos1 : ℝ := (Real.sqrt 5 - 1) / 4
noncomputable def gwCos2 : ℝ := -(Real.sqrt 5 + 1) / 4
noncomputable def gwSin1 : ℝ := Real.sqrt ((5 + Real.sqrt 5) / 8)
noncomputable def gwSin2 : ℝ := Real.sqrt ((5 - Real.sqrt 5) / 8)

private theorem sqrt5_sq : (Real.sqrt 5) ^ 2 = 5 :=
  Real.sq_sqrt (by norm_num)

private theorem sqrt5_lt_five : Real.sqrt 5 < 5 := by
  have h1 : (Real.sqrt 5) ^ 2 < 5 ^ 2 := by
    rw [sqrt5_sq]
    norm_num
  nlinarith [Real.sqrt_nonneg 5]

private theorem gwSin1_sq : gwSin1 ^ 2 = (5 + Real.sqrt 5) / 8 := by
  unfold gwSin1
  exact Real.sq_sqrt (by linarith [Real.sqrt_nonneg 5])

private theorem gwSin2_sq : gwSin2 ^ 2 = (5 - Real.sqrt 5) / 8 := by
  unfold gwSin2
  exact Real.sq_sqrt (by linarith [sqrt5_lt_five])

private theorem gwSin1_mul_gwSin2 : gwSin1 * gwSin2 = Real.sqrt 5 / 4 := by
  unfold gwSin1 gwSin2
  have hnonneg : 0 ≤ (5 + Real.sqrt 5) / 8 := by linarith [Real.sqrt_nonneg 5]
  rw [← Real.sqrt_mul hnonneg]
  have hprod : ((5 + Real.sqrt 5) / 8) * ((5 - Real.sqrt 5) / 8) = 5 / 16 := by
    nlinarith [sqrt5_sq]
  rw [hprod, Real.sqrt_div (by norm_num)]
  have h16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h16]

private theorem gwCos1_sq_add_gwSin1_sq : gwCos1 ^ 2 + gwSin1 ^ 2 = 1 := by
  rw [gwSin1_sq]
  unfold gwCos1
  nlinarith [sqrt5_sq]

private theorem gwCos2_sq_add_gwSin2_sq : gwCos2 ^ 2 + gwSin2 ^ 2 = 1 := by
  rw [gwSin2_sq]
  unfold gwCos2
  nlinarith [sqrt5_sq]

private theorem gwCos1_mul_gwCos2_sub_sin :
    gwCos1 * gwCos2 - gwSin1 * gwSin2 = -(Real.sqrt 5 + 1) / 4 := by
  rw [gwSin1_mul_gwSin2]
  unfold gwCos1 gwCos2
  nlinarith [sqrt5_sq]

private theorem gwCos1_sq_sub_gwSin1_sq :
    gwCos1 ^ 2 - gwSin1 ^ 2 = -(Real.sqrt 5 + 1) / 4 := by
  rw [gwSin1_sq]
  unfold gwCos1
  nlinarith [sqrt5_sq]

/-- **Goemans–Williamson (1995) 2D pentagram embedding for `C₅`**:
`v_k = (cos(4πk/5), sin(4πk/5))` for `k ∈ Fin 5`, written in exact radical coordinates.
Every adjacent pair along `C₅` subtends angle `4π/5 = 144°` with inner product
`-(1 + √5) / 4`. -/
noncomputable def gwC5Vec : Fin 5 → Fin 2 → ℝ
  | 0 => ![1, 0]
  | 1 => ![gwCos2, gwSin2]
  | 2 => ![gwCos1, -gwSin1]
  | 3 => ![gwCos1, gwSin1]
  | 4 => ![gwCos2, -gwSin2]

/-- Every vector in `gwC5Vec` lies on the unit circle `S¹ ⊆ ℝ²`. -/
theorem gwC5_unit : IsUnitEmbedding gwC5Vec := by
  intro i
  fin_cases i
  · simp [gwC5Vec, Fin.sum_univ_two]
  · simp only [gwC5Vec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    exact gwCos2_sq_add_gwSin2_sq
  · simp only [gwC5Vec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, neg_sq]
    exact gwCos1_sq_add_gwSin1_sq
  · simp only [gwC5Vec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    exact gwCos1_sq_add_gwSin1_sq
  · simp only [gwC5Vec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, neg_sq]
    exact gwCos2_sq_add_gwSin2_sq

/-- Every edge of `C₅` has exact inner product `-(√5 + 1) / 4` under `gwC5Vec`. -/
theorem gwC5_edge_inner {p : Fin 5 × Fin 5} (hp : p ∈ edgePairs C5) :
    ∑ r : Fin 2, gwC5Vec p.1 r * gwC5Vec p.2 r = -(Real.sqrt 5 + 1) / 4 := by
  rw [edgePairs_C5] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · simp only [gwC5Vec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, gwCos2]
    ring
  · simp only [gwC5Vec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linarith [gwCos1_mul_gwCos2_sub_sin]
  · simp only [gwC5Vec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linarith [gwCos1_sq_sub_gwSin1_sq]
  · simp only [gwC5Vec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linarith [gwCos1_mul_gwCos2_sub_sin]
  · simp only [gwC5Vec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, gwCos2]
    ring

/-- **Exact Goemans–Williamson SDP value on `C₅`** (`[PROVED]`, `[BARRIER]`):
the 2D pentagram embedding `gwC5Vec` achieves `sdpCutValue C5 gwC5Vec = 5 * (5 + √5) / 8`. -/
theorem gwC5_sdpValue :
    sdpCutValue C5 gwC5Vec = 5 * (5 + Real.sqrt 5) / 8 := by
  unfold sdpCutValue
  have hterm :
      ∀ p ∈ edgePairs C5,
        (1 - ∑ r : Fin 2, gwC5Vec p.1 r * gwC5Vec p.2 r) / 2 =
          (5 + Real.sqrt 5) / 8 := by
    intro p hp
    rw [gwC5_edge_inner hp]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_const]
  have hcard : (edgePairs C5).card = 5 := by decide
  rw [hcard, nsmul_eq_mul]
  ring

/-- Tight lower bound `4.52 < 5 * (5 + √5) / 8` on the `C₅` Max-Cut SDP value. -/
theorem gwC5_sdpValue_gt_452 :
    (452 / 100 : ℝ) < sdpCutValue C5 gwC5Vec := by
  rw [gwC5_sdpValue]
  have hsqrt : (2236 / 1000 : ℝ) < Real.sqrt 5 := by
    have hsq : ((2236 / 1000 : ℝ)) ^ 2 < (Real.sqrt 5) ^ 2 := by
      rw [sqrt5_sq]
      norm_num
    nlinarith [Real.sqrt_nonneg 5]
  linarith

/-- **Strict Max-Cut SDP Integrality Gap on `C₅`** (`[PROVED]`, `[BARRIER]`):
the 2D SDP relaxation achieves strictly more than the integral Max-Cut optimum `4`. -/
theorem gwC5_strict_gap : (4 : ℝ) < sdpCutValue C5 gwC5Vec := by
  linarith [gwC5_sdpValue_gt_452]

/-- Quantitative gap ratio on `C₅`: the SDP-to-integral ratio exceeds `1.13`. -/
theorem gwC5_gap_ratio_gt : (113 / 100 : ℝ) < sdpCutValue C5 gwC5Vec / 4 := by
  linarith [gwC5_sdpValue_gt_452]

/-- Combined barrier theorem for Max-Cut on `C₅` (`[PROVED]`, `[BARRIER]`):
the concrete 2D unit-vector embedding `gwC5Vec` strictly beats every Boolean cut of `C₅`. -/
theorem maxCut_C5_sdp_strict_gap :
    IsUnitEmbedding gwC5Vec ∧
    ∀ c : Fin 5 → Bool, (cutValue C5 c : ℝ) < sdpCutValue C5 gwC5Vec := by
  refine ⟨gwC5_unit, fun c => ?_⟩
  have hle : (cutValue C5 c : ℝ) ≤ 4 := by exact_mod_cast maxCut_C5_le_four c
  exact lt_of_le_of_lt hle gwC5_strict_gap

end ComplexityTheory.RelaxationGaps
