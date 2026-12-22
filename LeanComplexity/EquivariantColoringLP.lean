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

public import LeanComplexity.PolynomialCalculusColoring
public import LeanComplexity.PolynomialCalculusLowerBounds
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# $S_3$-Equivariant Pair-Indicator LP & SDP Relaxations for Graph 3-Coloring (`[PROVED]`, `[BARRIER]`)

This module formalizes the **$S_3$-equivariant pair-indicator hierarchy** ($A_0 \supseteq A_1
\supseteq A_2$) of linear programming relaxations for Graph 3-Coloring, **exact rational Farkas
dual UNSAT certificates**, the **uniform $q = 2/5$ fractional ghost barrier** on all triangle-free
graphs, and the **exact Karger–Motwani–Sudan (KMS) sum-of-squares PSD identity**
$3Q - J \succeq 0$.

## Structure & Epistemic Status

1. **Part 1 — Pair-Equality Indicator Ring & $S_3$ Equivariance (`[PROVED]`):**
   - `pairIndicator c u v` ($q_{uv} = \mathbf{1}[c(u) = c(v)] \in \mathbb{Q}$), full $S_3$
     color-permutation invariance (`pairIndicator_S3_invariant`), and the exact algebraic bridge
     to $\mathbb{F}_3$ Polynomial Calculus (`pairIndicator_eq_f3_formula`:
     $1 - (c(u) - c(v))^2 = \mathbf{1}[c(u) = c(v)]$ in $\mathbb{Z}/3\mathbb{Z}$).
   - Valid linear inequalities for every proper 3-coloring: box bounds, diagonal `1`, symmetry,
     edge-zero, edge-transitivity ($q_{uv} + q_{vw} \le 1$ for $u \sim w$), exact 5-cycle
     conservation (`c5_conservation`: $\sum_{i \in \mathbb{Z}/5} q_{v_i, v_{i+2}} = 2$), the
     4-vertex pigeonhole syzygy (`four_vertex_pigeonhole`), 4-cycle diagonal cuts
     (`c4_diagonal_ge_one`), $K_4 - e$ diamond forcing (`diamond_tips_eq_one`), triangle-frame
     barycentric law (`triangle_barycentric`), and the 2-color neighborhood Turán bound
     (`neighborhood_turan_bound`).

2. **Part 2 — Nested Equivariant Relaxations $A_0 \supseteq A_1 \supseteq A_2$ (`[PROVED]`):**
   - `IsEquivLP_A0`, `IsEquivLP_A1`, `IsEquivLP_A2`, nesting lemmas, and soundness
     (`proper3Coloring_satisfies_A2`, `proper3Coloring_satisfies_A1`,
     `proper3Coloring_satisfies_A0`).

3. **Part 3 — Uniform $q = 2/5$ Fractional Ghost Barrier (`[PROVED]`, `[BARRIER]`):**
   - `ghostTwoFifths G u v` ($1$ on diagonal, $0$ on edges, $2/5$ on non-edges).
   - `triangleFree_A0_feasible_ghost`: **every** triangle-free graph satisfies `IsEquivLP_A0` at
     `ghostTwoFifths G`.
   - Concrete corollaries `grotzsch_A0_feasible`, `a395Graph_A0_feasible`, and the infinite
     generalized Mycielskian family `generalizedMyc_A0_feasible`, paralleling the degree-3
     Polynomial Calculus barrier `triangleFree_no_pc1_deg3`.

4. **Part 4 — Rational Farkas Dual Framework & Kernel-Checked UNSAT Certificates (`[PROVED]`):**
   - Finite box-constrained rational LP structure `RatLP m n` and dual soundness theorems
     `farkas_dual_unsat` and `farkas_box_dual_unsat`.
   - Kernel-checked $A_1$ / $A_2$ refutations reusing `PolynomialCalculusColoring` graphs:
     - $K_4$: `K4_not_A1_feasible` and `K4_not_A2_feasible`.
     - 7-vertex Moser spindle: `moserSpindle_not_A1_feasible` (routed through `farkas_dual_unsat`
       on two $K_4 - e$ diamonds and the bridge edge) yielding an LP proof of
       `¬ ThreeColorable moserSpindle`.
     - 11-vertex triangle-free Grötzsch graph $M_2(C_5)$: `grotzsch_not_A1_feasible` (routed
       through `farkas_dual_unsat` with explicit positive integer dual multipliers
       $y = (2, 1, 1, 1, 1, 1)$ over the $D_5$-averaged constraints), establishing the strict
       hierarchy separation `grotzsch_A0_vs_A1_separation` ($A_0$ feasible, $A_1$ infeasible).

5. **Part 5 — Exact Sum-of-Squares KMS PSD Identity $3Q - J \succeq 0$ (`[PROVED]`):**
   - `three_Q_sub_J_psd_of_coloring`: exact sum-of-squares identity
     $\sum_{u,v} w_u w_v (3 q_{uv} - 1) = (s_0 - s_1)^2 + (s_1 - s_2)^2 + (s_2 - s_0)^2 \ge 0$.
   - `ghost_C5_psd_check`: the $q = 2/5$ ghost on $C_5$ is KMS-PSD (proved via exact convex
     averaging over the 5 cyclic rotations of a proper 3-coloring of $C_5$).
   - `ghost_grotzsch_not_psd` & `psd_separates_fractional_ghost`: the $q = 2/5$ ghost on the
     Grötzsch graph gives quadratic value $-4 < 0$ at the all-ones vector, strictly separating
     the KMS PSD constraint from $A_0$.

## Epistemic Scope & Hygiene

- **`[PROVED]` / `[BARRIER]`**: Every theorem in this file is a classical structural soundness,
  separation, or relaxation-barrier theorem machine-checked by the Lean 4 kernel with standard
  axioms only.
- **No claim on `P` vs `NP`**: These results establish exact properties and limitations of
  specific low-level $S_3$-equivariant LP and basic SDP relaxations for 3-coloring; they make no
  claim on the `P` vs `NP` problem or on general polynomial-time algorithms.

## References

- D. Karger, R. Motwani, and M. Sudan, *Approximate Graph Coloring by Semidefinite Programming*,
  Journal of the ACM, 45(2):246–265, 1998.
- J. Farkas, *Theorie der einfachen Ungleichungen*, J. Reine Angew. Math., 124:1–27, 1902.
- M. Stiebitz, *Beiträge zur Theorie der färbungskritischen Graphen*, Habilitationsschrift,
  TH Ilmenau, 1985.
-/

@[expose] public section

namespace ComplexityTheory.EquivariantColoringLP

open ComplexityTheory.PolynomialCalculusColoring
open ComplexityTheory.PolynomialCalculusLowerBounds

/-! ## Private Arithmetic & Combinatorial Helpers -/

private lemma two_mul_choose_two (k : ℕ) : 2 * Nat.choose k 2 = k * (k - 1) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add]
    have hsub : n + 1 - 1 = n := by omega
    rw [hsub]
    cases n with
    | zero => simp
    | succ m =>
      have hsub2 : m + 1 - 1 = m := by omega
      rw [hsub2] at ih
      linarith

private lemma mul_pred_add_self (k : ℕ) : k * (k - 1) + k = k * k := by
  cases k with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel]
    ring

private lemma sq_sum_ge_balanced (a b : ℕ) :
    ((a + b) / 2) * ((a + b) / 2) + ((a + b + 1) / 2) * ((a + b + 1) / 2) ≤
      a * a + b * b := by
  set p := (a + b) / 2
  set r := (a + b + 1) / 2
  have hmod : (a + b) % 2 = 0 ∨ (a + b) % 2 = 1 := Nat.mod_two_eq_zero_or_one (a + b)
  rcases hmod with heven | hodd
  · have hp : 2 * p = a + b := by omega
    have hr : r = p := by omega
    rw [hr]
    zify
    have hpz : (2 : ℤ) * (p : ℤ) = (a : ℤ) + (b : ℤ) := by exact_mod_cast hp
    nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
  · have hp : 2 * p + 1 = a + b := by omega
    have hr : r = p + 1 := by omega
    rw [hr]
    have hne : a ≠ b := by omega
    zify
    have hpz : (2 : ℤ) * (p : ℤ) + 1 = (a : ℤ) + (b : ℤ) := by exact_mod_cast hp
    have hdiff : ((a : ℤ) - (b : ℤ)) ^ 2 ≥ 1 := by
      have hnez : (a : ℤ) - (b : ℤ) ≠ 0 := by omega
      rcases lt_or_gt_of_ne hnez with hlt | hgt
      · nlinarith
      · nlinarith
    nlinarith

private lemma turan_two_part_bound (a b : ℕ) :
    2 * (Nat.choose ((a + b) / 2) 2 + Nat.choose ((a + b + 1) / 2) 2) ≤
      a * (a - 1) + b * (b - 1) := by
  set p := (a + b) / 2
  set r := (a + b + 1) / 2
  have hpr : p + r = a + b := by omega
  rw [mul_add, two_mul_choose_two, two_mul_choose_two]
  have h1 : p * (p - 1) + r * (r - 1) + (p + r) = p * p + r * r := by
    have hp := mul_pred_add_self p
    have hr := mul_pred_add_self r
    omega
  have h2 : a * (a - 1) + b * (b - 1) + (a + b) = a * a + b * b := by
    have ha := mul_pred_add_self a
    have hb := mul_pred_add_self b
    omega
  have hsq : p * p + r * r ≤ a * a + b * b := sq_sum_ge_balanced a b
  omega

private lemma fin3_other_two (c0 x : Fin 3) (hne : x ≠ c0) :
    x = c0 + 1 ∨ x = c0 + 2 := by
  fin_cases c0 <;> fin_cases x <;> simp_all

private lemma fin3_add_one_ne_add_two (c0 : Fin 3) : c0 + 1 ≠ c0 + 2 := by
  fin_cases c0 <;> decide

private lemma fin3_distinct_cover (c0 c1 c2 x : Fin 3)
    (h01 : c0 ≠ c1) (h12 : c1 ≠ c2) (h02 : c0 ≠ c2) :
    x = c0 ∨ x = c1 ∨ x = c2 := by
  fin_cases c0 <;> fin_cases c1 <;> fin_cases c2 <;> fin_cases x <;> simp_all

private lemma fin5_c5_diag_count (c : Fin 5 → Fin 3)
    (h : ∀ i : Fin 5, c i ≠ c (i + 1)) :
    (∑ i : Fin 5, (if c i = c (i + 2) then (1 : ℚ) else 0)) = 2 := by
  have h01 := h 0
  have h12 := h 1
  have h23 := h 2
  have h34 := h 3
  have h40 := h 4
  simp only [Fin.sum_univ_five]
  change (if c 0 = c 2 then (1 : ℚ) else 0) +
      (if c 1 = c 3 then 1 else 0) +
      (if c 2 = c 4 then 1 else 0) +
      (if c 3 = c 0 then 1 else 0) +
      (if c 4 = c 1 then 1 else 0) = 2
  have h01' : c 0 ≠ c 1 := h01
  have h12' : c 1 ≠ c 2 := h12
  have h23' : c 2 ≠ c 3 := h23
  have h34' : c 3 ≠ c 4 := h34
  have h40' : c 4 ≠ c 0 := h40
  generalize c 0 = x0, c 1 = x1, c 2 = x2, c 3 = x3, c 4 = x4 at h01' h12' h23' h34' h40' ⊢
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> fin_cases x3 <;> fin_cases x4 <;>
    simp_all <;> norm_num

/-! ## Part 1: Pair-Equality Indicator Ring & $S_3$ Equivariance (`[PROVED]`) -/

section Part1

/-- Pair-equality indicator $q_{uv} = \mathbf{1}[c(u) = c(v)] \in \{0, 1\} \subset \mathbb{Q}$
associated to a 3-coloring `c : V → Fin 3`. -/
def pairIndicator {V : Type*} (c : V → Fin 3) (u v : V) : ℚ :=
  if c u = c v then 1 else 0

/-- `[PROVED]` Full $S_3$ equivariance (color-relabelling invariance) of `pairIndicator`:
for every color permutation $\sigma \in S_3$, `pairIndicator (σ ∘ c) = pairIndicator c`. -/
theorem pairIndicator_S3_invariant {V : Type*} (σ : Equiv.Perm (Fin 3))
    (c : V → Fin 3) (u v : V) :
    pairIndicator (σ ∘ c) u v = pairIndicator c u v := by
  unfold pairIndicator
  simp only [Function.comp_apply, σ.injective.eq_iff]

/-- `[PROVED]` Exact algebraic bridge to the $\mathbb{F}_3$ Polynomial Calculus encoding
(`PolynomialCalculusColoring`): in $\mathbb{Z}/3\mathbb{Z}$,
$1 - (c(u) - c(v))^2 = \mathbf{1}[c(u) = c(v)]$. -/
theorem pairIndicator_eq_f3_formula {V : Type*} (c : V → Fin 3) (u v : V) :
    (1 : ZMod 3) - (((c u).val : ZMod 3) - ((c v).val : ZMod 3)) ^ 2 =
      if c u = c v then (1 : ZMod 3) else 0 := by
  generalize c u = a, c v = b
  fin_cases a <;> fin_cases b <;> decide

/-- `[PROVED]` Direct `ZMod 3`-valued algebraic bridge matching `PolynomialCalculusColoring`:
$1 - (c(u) - c(v))^2 = \mathbf{1}[c(u) = c(v)]$ for `c : V → ZMod 3`. -/
theorem pairIndicator_eq_f3_formula_zmod {V : Type*} (c : V → ZMod 3) (u v : V) :
    (1 : ZMod 3) - (c u - c v) ^ 2 = if c u = c v then (1 : ZMod 3) else 0 := by
  generalize c u = a, c v = b
  fin_cases a <;> fin_cases b <;> decide

/-- `[PROVED]` Non-negativity of `pairIndicator`. -/
theorem pairIndicator_nonneg {V : Type*} (c : V → Fin 3) (u v : V) :
    0 ≤ pairIndicator c u v := by
  unfold pairIndicator
  split_ifs <;> norm_num

/-- `[PROVED]` Upper bound `pairIndicator c u v ≤ 1`. -/
theorem pairIndicator_le_one {V : Type*} (c : V → Fin 3) (u v : V) :
    pairIndicator c u v ≤ 1 := by
  unfold pairIndicator
  split_ifs <;> norm_num

/-- `[PROVED]` Diagonal identity `pairIndicator c u u = 1`. -/
theorem pairIndicator_diag {V : Type*} (c : V → Fin 3) (u : V) :
    pairIndicator c u u = 1 := by
  unfold pairIndicator
  simp

/-- `[PROVED]` Symmetry `pairIndicator c u v = pairIndicator c v u`. -/
theorem pairIndicator_symm {V : Type*} (c : V → Fin 3) (u v : V) :
    pairIndicator c u v = pairIndicator c v u := by
  unfold pairIndicator
  by_cases h : c u = c v
  · simp [h]
  · have h' : c v ≠ c u := Ne.symm h
    simp [h, h']

/-- `[PROVED]` Edge-zero identity: on any edge of a properly 3-colored graph,
`pairIndicator c u v = 0`. -/
theorem pairIndicator_edge {V : Type*} {G : SimpleGraph V} {c : V → Fin 3}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) {u v : V} (hadj : G.Adj u v) :
    pairIndicator c u v = 0 := by
  unfold pairIndicator
  simp [hc u v hadj]

/-- `[PROVED]` Edge-transitivity inequality: if $u \sim w$ in `G`, then for any vertex $v$,
$q_{uv} + q_{vw} \le 1$. -/
theorem pairIndicator_edge_transitivity {V : Type*} {G : SimpleGraph V} {c : V → Fin 3}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) {u v w : V} (hadj : G.Adj u w) :
    pairIndicator c u v + pairIndicator c v w ≤ 1 := by
  unfold pairIndicator
  have hne : c u ≠ c w := hc u w hadj
  split_ifs with h1 h2
  · exact absurd (h1.trans h2) hne
  · norm_num
  · norm_num
  · norm_num

/-- `[PROVED]` Exact $C_5$ conservation law: for any 5-cycle $v_0, v_1, v_2, v_3, v_4$ in a
properly 3-colored graph, $\sum_{i \in \mathrm{Fin}\,5} q_{v_i, v_{i+2}} = 2$. -/
theorem c5_conservation {V : Type*} {G : SimpleGraph V} {c : V → Fin 3}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (v : Fin 5 → V)
    (hcyc : ∀ i : Fin 5, G.Adj (v i) (v (i + 1))) :
    (∑ i : Fin 5, pairIndicator c (v i) (v (i + 2))) = 2 := by
  unfold pairIndicator
  exact fin5_c5_diag_count (c ∘ v) (fun i => hc (v i) (v (i + 1)) (hcyc i))

/-- `[PROVED]` 4-vertex Pigeonhole Syzygy: for any 4 vertices $a, b, c_0, d$ and any 3-coloring,
the sum of the 6 pair indicators is at least $1$. -/
theorem four_vertex_pigeonhole {V : Type*} (col : V → Fin 3) (a b c0 d : V) :
    (1 : ℚ) ≤ pairIndicator col a b + pairIndicator col a c0 + pairIndicator col a d +
      pairIndicator col b c0 + pairIndicator col b d + pairIndicator col c0 d := by
  unfold pairIndicator
  generalize col a = x0, col b = x1, col c0 = x2, col d = x3
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> fin_cases x3 <;> norm_num

/-- `[PROVED]` 4-vertex Pigeonhole Syzygy in indexed sum form over `i < j : Fin 4`. -/
theorem four_vertex_pigeonhole_sum {V : Type*} (col : V → Fin 3) (v : Fin 4 → V) :
    (1 : ℚ) ≤ ∑ i : Fin 4, ∑ j : Fin 4, if i < j then pairIndicator col (v i) (v j) else 0 := by
  have h := four_vertex_pigeonhole col (v 0) (v 1) (v 2) (v 3)
  simp only [Fin.sum_univ_four]
  have hlt :
      (if (0 : Fin 4) < 0 then pairIndicator col (v 0) (v 0) else 0) +
      (if (0 : Fin 4) < 1 then pairIndicator col (v 0) (v 1) else 0) +
      (if (0 : Fin 4) < 2 then pairIndicator col (v 0) (v 2) else 0) +
      (if (0 : Fin 4) < 3 then pairIndicator col (v 0) (v 3) else 0) +
      ((if (1 : Fin 4) < 0 then pairIndicator col (v 1) (v 0) else 0) +
      (if (1 : Fin 4) < 1 then pairIndicator col (v 1) (v 1) else 0) +
      (if (1 : Fin 4) < 2 then pairIndicator col (v 1) (v 2) else 0) +
      (if (1 : Fin 4) < 3 then pairIndicator col (v 1) (v 3) else 0)) +
      ((if (2 : Fin 4) < 0 then pairIndicator col (v 2) (v 0) else 0) +
      (if (2 : Fin 4) < 1 then pairIndicator col (v 2) (v 1) else 0) +
      (if (2 : Fin 4) < 2 then pairIndicator col (v 2) (v 2) else 0) +
      (if (2 : Fin 4) < 3 then pairIndicator col (v 2) (v 3) else 0)) +
      ((if (3 : Fin 4) < 0 then pairIndicator col (v 3) (v 0) else 0) +
      (if (3 : Fin 4) < 1 then pairIndicator col (v 3) (v 1) else 0) +
      (if (3 : Fin 4) < 2 then pairIndicator col (v 3) (v 2) else 0) +
      (if (3 : Fin 4) < 3 then pairIndicator col (v 3) (v 3) else 0)) =
      pairIndicator col (v 0) (v 1) + pairIndicator col (v 0) (v 2) +
      pairIndicator col (v 0) (v 3) + pairIndicator col (v 1) (v 2) +
      pairIndicator col (v 1) (v 3) + pairIndicator col (v 2) (v 3) := by
    simp only [Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
    ring
  linarith

/-- `[PROVED]` $C_4$ diagonal cut: on any 4-cycle $(a, b, c_0, d)$ in a properly 3-colored graph,
$q_{a c_0} + q_{b d} \ge 1$. -/
theorem c4_diagonal_ge_one {V : Type*} {G : SimpleGraph V} {col : V → Fin 3}
    (hc : ∀ u v, G.Adj u v → col u ≠ col v) {a b c0 d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c0) (hcd : G.Adj c0 d) (hda : G.Adj d a) :
    (1 : ℚ) ≤ pairIndicator col a c0 + pairIndicator col b d := by
  have hpig := four_vertex_pigeonhole col a b c0 d
  have h1 : pairIndicator col a b = 0 := pairIndicator_edge hc hab
  have h2 : pairIndicator col b c0 = 0 := pairIndicator_edge hc hbc
  have h3 : pairIndicator col c0 d = 0 := pairIndicator_edge hc hcd
  have h4 : pairIndicator col a d = 0 := pairIndicator_edge hc hda.symm
  linarith

/-- `[PROVED]` $K_4 - e$ diamond forcing: if $(a, b, c_0)$ and $(d, b, c_0)$ share the triangle
edge $b \sim c_0$, then any proper 3-coloring forces $q_{ad} = 1$. -/
theorem diamond_tips_eq_one {V : Type*} {G : SimpleGraph V} {col : V → Fin 3}
    (hc : ∀ u v, G.Adj u v → col u ≠ col v) {a b c0 d : V}
    (hab : G.Adj a b) (hac : G.Adj a c0) (hdb : G.Adj d b) (hdc : G.Adj d c0)
    (hbc : G.Adj b c0) :
    pairIndicator col a d = 1 := by
  have hc4 := c4_diagonal_ge_one hc hab hdb.symm hdc hac.symm
  have hedge : pairIndicator col b c0 = 0 := pairIndicator_edge hc hbc
  have hle : pairIndicator col a d ≤ 1 := pairIndicator_le_one col a d
  linarith

/-- `[PROVED]` Triangle-frame barycentric law: if $(a, b, c_0)$ is a triangle in `G`, then for
every vertex $d$, $q_{da} + q_{db} + q_{dc_0} = 1$. -/
theorem triangle_barycentric {V : Type*} {G : SimpleGraph V} {col : V → Fin 3}
    (hc : ∀ u v, G.Adj u v → col u ≠ col v) {a b c0 : V}
    (hab : G.Adj a b) (hbc : G.Adj b c0) (hac : G.Adj a c0) (d : V) :
    pairIndicator col d a + pairIndicator col d b + pairIndicator col d c0 = 1 := by
  have h1 : col a ≠ col b := hc a b hab
  have h2 : col b ≠ col c0 := hc b c0 hbc
  have h3 : col a ≠ col c0 := hc a c0 hac
  unfold pairIndicator
  rcases fin3_distinct_cover (col a) (col b) (col c0) (col d) h1 h2 h3 with hd | hd | hd
  · simp [hd, h1, h3]
  · simp [hd, h1.symm, h2]
  · simp [hd, h3.symm, h2.symm]

/-- `[PROVED]` 2-color neighborhood Turán bound: if `S` is a finite subset of the neighborhood
$N(v)$ of vertex $v$ in a properly 3-colored graph, then at most 2 colors appear on `S`, so the
number of monochromatic unordered pairs in `S` is at least
$\binom{\lfloor |S|/2 \rfloor}{2} + \binom{\lceil |S|/2 \rceil}{2}$. -/
theorem neighborhood_turan_bound {V : Type*} [DecidableEq V] {G : SimpleGraph V} {col : V → Fin 3}
    (hc : ∀ u w, G.Adj u w → col u ≠ col w) (v : V) (S : Finset V)
    (hS : ∀ u ∈ S, G.Adj v u) :
    ((Nat.choose (S.card / 2) 2 + Nat.choose ((S.card + 1) / 2) 2 : ℕ) : ℚ) ≤
      (1 / 2 : ℚ) * ∑ p ∈ S.offDiag, pairIndicator col p.1 p.2 := by
  set k1 : Fin 3 := col v + 1
  set k2 : Fin 3 := col v + 2
  have hk12 : k1 ≠ k2 := fin3_add_one_ne_add_two (col v)
  set S1 := S.filter (fun u => col u = k1)
  set S2 := S.filter (fun u => col u = k2)
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_filter]
    intro u _ hu1 hu2
    exact hk12 (hu1.symm.trans hu2)
  have hunion : S1 ∪ S2 = S := by
    ext u
    simp only [S1, S2, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
    · intro hu
      have hne : col u ≠ col v := (hc v u (hS u hu)).symm
      rcases fin3_other_two (col v) (col u) hne with h1 | h2
      · exact Or.inl ⟨hu, h1⟩
      · exact Or.inr ⟨hu, h2⟩
  have hcard : S1.card + S2.card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  -- Evaluate the full double sum over S × S as S1.card^2 + S2.card^2
  have hfull : (∑ u ∈ S, ∑ w ∈ S, pairIndicator col u w) =
      (S1.card : ℚ) * (S1.card : ℚ) + (S2.card : ℚ) * (S2.card : ℚ) := by
    have hsplit : ∀ f : V → ℚ, (∑ u ∈ S, f u) = (∑ u ∈ S1, f u) + (∑ u ∈ S2, f u) := by
      intro f
      rw [← hunion, Finset.sum_union hdisj]
    rw [hsplit]
    have hsum1 : ∑ u ∈ S1, ∑ w ∈ S, pairIndicator col u w = (S1.card : ℚ) * (S1.card : ℚ) := by
      have hinner : ∀ u ∈ S1, ∑ w ∈ S, pairIndicator col u w = (S1.card : ℚ) := by
        intro u hu
        have hcu : col u = k1 := (Finset.mem_filter.mp hu).2
        rw [hsplit]
        have ha : ∑ w ∈ S1, pairIndicator col u w = (S1.card : ℚ) := by
          have : ∀ w ∈ S1, pairIndicator col u w = 1 := by
            intro w hw
            unfold pairIndicator
            simp [hcu, (Finset.mem_filter.mp hw).2]
          rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hb : ∑ w ∈ S2, pairIndicator col u w = 0 := by
          have : ∀ w ∈ S2, pairIndicator col u w = 0 := by
            intro w hw
            unfold pairIndicator
            simp [hcu, (Finset.mem_filter.mp hw).2, hk12]
          rw [Finset.sum_congr rfl this, Finset.sum_const_zero]
        rw [ha, hb, add_zero]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    have hsum2 : ∑ u ∈ S2, ∑ w ∈ S, pairIndicator col u w = (S2.card : ℚ) * (S2.card : ℚ) := by
      have hinner : ∀ u ∈ S2, ∑ w ∈ S, pairIndicator col u w = (S2.card : ℚ) := by
        intro u hu
        have hcu : col u = k2 := (Finset.mem_filter.mp hu).2
        rw [hsplit]
        have ha : ∑ w ∈ S1, pairIndicator col u w = 0 := by
          have : ∀ w ∈ S1, pairIndicator col u w = 0 := by
            intro w hw
            unfold pairIndicator
            simp [hcu, (Finset.mem_filter.mp hw).2, hk12.symm]
          rw [Finset.sum_congr rfl this, Finset.sum_const_zero]
        have hb : ∑ w ∈ S2, pairIndicator col u w = (S2.card : ℚ) := by
          have : ∀ w ∈ S2, pairIndicator col u w = 1 := by
            intro w hw
            unfold pairIndicator
            simp [hcu, (Finset.mem_filter.mp hw).2]
          rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [ha, hb, zero_add]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    rw [hsum1, hsum2]
  -- Split S × S into diagonal and offDiag
  have hoff : (∑ u ∈ S, ∑ w ∈ S, pairIndicator col u w) =
      (S.card : ℚ) + ∑ p ∈ S.offDiag, pairIndicator col p.1 p.2 := by
    have hprod : (∑ u ∈ S, ∑ w ∈ S, pairIndicator col u w) =
        ∑ p ∈ S ×ˢ S, pairIndicator col p.1 p.2 := by
      rw [Finset.sum_product]
    rw [hprod, ← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag S)]
    congr 1
    rw [Finset.sum_diag]
    have hdiag : ∀ u ∈ S, pairIndicator col u u = 1 := fun u _ => pairIndicator_diag col u
    rw [Finset.sum_congr rfl hdiag, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- Apply the Turán two-part arithmetic bound
  have hnat : 2 * (Nat.choose (S.card / 2) 2 + Nat.choose ((S.card + 1) / 2) 2) ≤
      S1.card * (S1.card - 1) + S2.card * (S2.card - 1) := by
    rw [← hcard]
    exact turan_two_part_bound S1.card S2.card
  have hnat2 : 2 * (Nat.choose (S.card / 2) 2 + Nat.choose ((S.card + 1) / 2) 2) + S.card ≤
      S1.card * S1.card + S2.card * S2.card := by
    have h1 := mul_pred_add_self S1.card
    have h2 := mul_pred_add_self S2.card
    omega
  have hq : (2 : ℚ) * ((Nat.choose (S.card / 2) 2 + Nat.choose ((S.card + 1) / 2) 2 : ℕ) : ℚ) +
      (S.card : ℚ) ≤ (S1.card : ℚ) * (S1.card : ℚ) + (S2.card : ℚ) * (S2.card : ℚ) := by
    exact_mod_cast hnat2
  linarith

end Part1

/-! ## Part 2: Nested Equivariant Relaxations $A_0 \supseteq A_1 \supseteq A_2$ (`[PROVED]`) -/

section Part2

/-- Base $S_3$-equivariant pair-indicator LP relaxation $A_0(G)$: box bounds, diagonal `1`,
symmetry, edge-zero, edge-transitivity, and exact $C_5$ conservation. -/
structure IsEquivLP_A0 {V : Type*} (G : SimpleGraph V) (q : V → V → ℚ) : Prop where
  nonneg : ∀ u v, 0 ≤ q u v
  le_one : ∀ u v, q u v ≤ 1
  diag : ∀ u, q u u = 1
  symm : ∀ u v, q u v = q v u
  edge : ∀ u v, G.Adj u v → q u v = 0
  edge_trans : ∀ u v w, G.Adj u w → q u v + q v w ≤ 1
  c5_cons : ∀ v : Fin 5 → V, (∀ i : Fin 5, G.Adj (v i) (v (i + 1))) →
    (∑ i : Fin 5, q (v i) (v (i + 2))) = 2

/-- Level-1 $S_3$-equivariant LP relaxation $A_1(G)$: extends $A_0(G)$ with $C_4$ diagonal cuts
and $K_4 - e$ diamond forcing. -/
structure IsEquivLP_A1 {V : Type*} (G : SimpleGraph V) (q : V → V → ℚ) : Prop
    extends IsEquivLP_A0 G q where
  c4_diag : ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a →
    (1 : ℚ) ≤ q a c + q b d
  diamond : ∀ a b c d, G.Adj a b → G.Adj a c → G.Adj d b → G.Adj d c → G.Adj b c →
    q a d = 1

/-- Level-2 $S_3$-equivariant LP relaxation $A_2(G)$: extends $A_1(G)$ with the triangle-frame
barycentric law and the 2-color neighborhood Turán bound. -/
structure IsEquivLP_A2 {V : Type*} [DecidableEq V] (G : SimpleGraph V) (q : V → V → ℚ) : Prop
    extends IsEquivLP_A1 G q where
  tri_bary : ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj a c →
    q d a + q d b + q d c = 1
  nbhd_turan : ∀ (v : V) (S : Finset V), (∀ u ∈ S, G.Adj v u) →
    ((Nat.choose (S.card / 2) 2 + Nat.choose ((S.card + 1) / 2) 2 : ℕ) : ℚ) ≤
      (1 / 2 : ℚ) * ∑ p ∈ S.offDiag, q p.1 p.2

/-- `[PROVED]` Nesting $A_2(G) \subseteq A_1(G)$. -/
theorem isEquivLP_A2_implies_A1 {V : Type*} [DecidableEq V] {G : SimpleGraph V} {q : V → V → ℚ}
    (hq : IsEquivLP_A2 G q) : IsEquivLP_A1 G q :=
  hq.toIsEquivLP_A1

/-- `[PROVED]` Nesting $A_1(G) \subseteq A_0(G)$. -/
theorem isEquivLP_A1_implies_A0 {V : Type*} {G : SimpleGraph V} {q : V → V → ℚ}
    (hq : IsEquivLP_A1 G q) : IsEquivLP_A0 G q :=
  hq.toIsEquivLP_A0

/-- `[PROVED]` Soundness of $A_2$ for general proper 3-colorings on arbitrary vertex types. -/
theorem proper3Coloring_satisfies_A2_gen {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {c : V → Fin 3} (hc : ∀ u v, G.Adj u v → c u ≠ c v) :
    IsEquivLP_A2 G (pairIndicator c) where
  nonneg := pairIndicator_nonneg c
  le_one := pairIndicator_le_one c
  diag := pairIndicator_diag c
  symm := pairIndicator_symm c
  edge := fun _ _ h => pairIndicator_edge hc h
  edge_trans := fun _ _ _ h => pairIndicator_edge_transitivity hc h
  c5_cons := fun v hv => c5_conservation hc v hv
  c4_diag := fun _ _ _ _ h1 h2 h3 h4 => c4_diagonal_ge_one hc h1 h2 h3 h4
  diamond := fun _ _ _ _ h1 h2 h3 h4 h5 => diamond_tips_eq_one hc h1 h2 h3 h4 h5
  tri_bary := fun _ _ _ d h1 h2 h3 => triangle_barycentric hc h1 h2 h3 d
  nbhd_turan := fun v S hS => neighborhood_turan_bound hc v S hS

/-- `[PROVED]` Soundness of $A_2$ with respect to `PolynomialCalculusColoring.Proper3Coloring`:
every proper 3-coloring `c : Fin n → ZMod 3` yields a feasible point of `IsEquivLP_A2 G`. -/
theorem proper3Coloring_satisfies_A2 {n : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n → ZMod 3}
    (hc : Proper3Coloring G c) :
    IsEquivLP_A2 G (pairIndicator c) :=
  proper3Coloring_satisfies_A2_gen hc

/-- `[PROVED]` Soundness of $A_1$ for `Proper3Coloring`. -/
theorem proper3Coloring_satisfies_A1 {n : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n → ZMod 3}
    (hc : Proper3Coloring G c) :
    IsEquivLP_A1 G (pairIndicator c) :=
  (proper3Coloring_satisfies_A2 hc).toIsEquivLP_A1

/-- `[PROVED]` Soundness of $A_0$ for `Proper3Coloring`. -/
theorem proper3Coloring_satisfies_A0 {n : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n → ZMod 3}
    (hc : Proper3Coloring G c) :
    IsEquivLP_A0 G (pairIndicator c) :=
  (proper3Coloring_satisfies_A1 hc).toIsEquivLP_A0

/-- `[PROVED]` Refutation soundness for $A_0$: infeasibility of $A_0(G)$ implies
`¬ ThreeColorable G`. -/
theorem not_threeColorable_of_not_A0 {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : ∀ q, ¬ IsEquivLP_A0 G q) : ¬ ThreeColorable G :=
  fun ⟨c, hc⟩ => h (pairIndicator c) (proper3Coloring_satisfies_A0 hc)

/-- `[PROVED]` Refutation soundness for $A_1$: infeasibility of $A_1(G)$ implies
`¬ ThreeColorable G`. -/
theorem not_threeColorable_of_not_A1 {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : ∀ q, ¬ IsEquivLP_A1 G q) : ¬ ThreeColorable G :=
  fun ⟨c, hc⟩ => h (pairIndicator c) (proper3Coloring_satisfies_A1 hc)

/-- `[PROVED]` Refutation soundness for $A_2$: infeasibility of $A_2(G)$ implies
`¬ ThreeColorable G`. -/
theorem not_threeColorable_of_not_A2 {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : ∀ q, ¬ IsEquivLP_A2 G q) : ¬ ThreeColorable G :=
  fun ⟨c, hc⟩ => h (pairIndicator c) (proper3Coloring_satisfies_A2 hc)

end Part2

/-! ## Part 3: Uniform $q = 2/5$ Fractional Ghost Barrier (`[PROVED]`, `[BARRIER]`) -/

section Part3

open scoped Classical in
/-- The uniform $q = 2/5$ fractional pair-indicator matrix for a simple graph `G`:
$1$ on the diagonal, $0$ on edges, and $2/5$ on all non-edges. -/
noncomputable def ghostTwoFifths {V : Type*} (G : SimpleGraph V) (u v : V) : ℚ :=
  if u = v then 1 else if G.Adj u v then 0 else 2 / 5

/-- `[PROVED]` `[BARRIER]` **Uniform $q = 2/5$ Ghost Barrier**: for **every** triangle-free graph
`G` (on any vertex type `V`), the uniform fractional matrix `ghostTwoFifths G` is feasible for
$A_0(G)$. Consequently, $A_0$ alone can never refute any triangle-free graph. -/
theorem triangleFree_A0_feasible_ghost_gen {V : Type*} {G : SimpleGraph V}
    (htf : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj a c) :
    IsEquivLP_A0 G (ghostTwoFifths G) := by
  classical
  refine
    { nonneg := fun u v => by
        unfold ghostTwoFifths
        split_ifs <;> norm_num
      le_one := fun u v => by
        unfold ghostTwoFifths
        split_ifs <;> norm_num
      diag := fun u => by
        unfold ghostTwoFifths
        simp
      symm := fun u v => by
        unfold ghostTwoFifths
        by_cases huv : u = v
        · simp [huv]
        · have hvu : v ≠ u := Ne.symm huv
          by_cases hadj : G.Adj u v
          · simp [huv, hvu, hadj, hadj.symm]
          · have hadj' : ¬ G.Adj v u := fun h => hadj h.symm
            simp [huv, hvu, hadj, hadj']
      edge := fun u v hadj => by
        unfold ghostTwoFifths
        have hne : u ≠ v := G.ne_of_adj hadj
        simp [hne, hadj]
      edge_trans := fun u v w huw => by
        unfold ghostTwoFifths
        by_cases huv : u = v
        · subst huv
          have hne : u ≠ w := G.ne_of_adj huw
          simp [hne, huw]
        · by_cases hvw : v = w
          · subst hvw
            have hne : u ≠ v := huv
            simp [hne, huw]
          · simp only [huv, hvw, ↓reduceIte]
            split_ifs <;> norm_num
      c5_cons := fun v hcyc => ?_ }
  have hdiag : ∀ i : Fin 5, ghostTwoFifths G (v i) (v (i + 2)) = 2 / 5 := by
    intro i
    unfold ghostTwoFifths
    have hne : v i ≠ v (i + 2) := by
      intro heq
      -- v(i+2) - v(i+3) - v(i+4) - v(i+5) = v(i) = v(i+2) forms a triangle
      have h1 : G.Adj (v (i + 2)) (v (i + 3)) := by
        simpa [add_assoc] using hcyc (i + 2)
      have h2 : G.Adj (v (i + 3)) (v (i + 4)) := by
        simpa [add_assoc] using hcyc (i + 3)
      have h3 : G.Adj (v (i + 4)) (v i) := by
        have hstep : (i + 4) + 1 = i := by
          fin_cases i <;> decide
        simpa [hstep] using hcyc (i + 4)
      rw [heq] at h3
      exact htf (v (i + 2)) (v (i + 3)) (v (i + 4)) h1 h2 h3.symm
    have hnadj : ¬ G.Adj (v i) (v (i + 2)) := by
      have h1 : G.Adj (v i) (v (i + 1)) := hcyc i
      have h2 : G.Adj (v (i + 1)) (v (i + 2)) := by
        simpa [add_assoc] using hcyc (i + 1)
      exact htf (v i) (v (i + 1)) (v (i + 2)) h1 h2
    simp [hne, hnadj]
  rw [Finset.sum_congr rfl (fun i _ => hdiag i)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- `[PROVED]` `[BARRIER]` Specialization of the $q = 2/5$ ghost barrier to
`PolynomialCalculusLowerBounds.TriangleFree`. -/
theorem triangleFree_A0_feasible_ghost {n : ℕ} {G : SimpleGraph (Fin n)}
    (htf : TriangleFree G) :
    IsEquivLP_A0 G (ghostTwoFifths G) :=
  triangleFree_A0_feasible_ghost_gen htf

/-- `[PROVED]` `[BARRIER]` Every generalized Mycielskian $M_r(C_m)$ with $m \ge 4$ and $r \ge 2$
admits the $q = 2/5$ ghost solution in $A_0$ (mirroring `generalizedMyc_no_pc1_deg3`). -/
theorem generalizedMyc_A0_feasible {m r : ℕ} (hm : 4 ≤ m) (hr : 2 ≤ r) :
    IsEquivLP_A0 (generalizedMyc m r) (ghostTwoFifths (generalizedMyc m r)) :=
  triangleFree_A0_feasible_ghost (generalizedMyc_triangleFree hm hr)

/-- `[PROVED]` `[BARRIER]` The 11-vertex non-3-colorable Grötzsch graph $M_2(C_5)$ is feasible
for $A_0$ at `ghostTwoFifths`, so $A_0$ cannot refute Grötzsch. -/
theorem grotzsch_A0_feasible :
    IsEquivLP_A0 (generalizedMyc 5 2) (ghostTwoFifths (generalizedMyc 5 2)) :=
  generalizedMyc_A0_feasible (m := 5) (r := 2) (by omega) (by omega)

/-- `[PROVED]` `[BARRIER]` The 22-vertex non-3-colorable `A-395` graph $M_3(C_7)$ is feasible
for $A_0$ at `ghostTwoFifths`, so $A_0$ cannot refute `a395Graph`. -/
theorem a395Graph_A0_feasible :
    IsEquivLP_A0 a395Graph (ghostTwoFifths a395Graph) :=
  generalizedMyc_A0_feasible (m := 7) (r := 3) (by omega) (by omega)

end Part3

/-! ## Part 4: Rational Farkas Dual Framework & Kernel-Checked UNSAT Certificates (`[PROVED]`) -/

section Part4

/-- A finite rational linear program in box-constrained inequality form:
$A x \le b$ with $0 \le x_j \le 1$ for all $j \in \mathrm{Fin}\,n$. -/
structure RatLP (m n : ℕ) where
  A : Fin m → Fin n → ℚ
  b : Fin m → ℚ

/-- Feasibility predicate for `P : RatLP m n`: $0 \le x \le 1$ and $A x \le b$. -/
def RatLP.Feasible {m n : ℕ} (P : RatLP m n) (x : Fin n → ℚ) : Prop :=
  (∀ j : Fin n, 0 ≤ x j ∧ x j ≤ 1) ∧
  ∀ i : Fin m, (∑ j : Fin n, P.A i j * x j) ≤ P.b i

/-- `[PROVED]` Box-constrained Rational Farkas Dual Soundness: if $y \ge 0$ satisfies
$\sum_i y_i b_i < \sum_j \min(0, (A^{\mathsf T} y)_j)$, then `P` has no feasible solution in
$[0, 1]^n$. -/
theorem farkas_box_dual_unsat {m n : ℕ} (P : RatLP m n) (y : Fin m → ℚ)
    (hy : ∀ i : Fin m, 0 ≤ y i)
    (hcert : (∑ i : Fin m, y i * P.b i) <
      ∑ j : Fin n, min (0 : ℚ) (∑ i : Fin m, y i * P.A i j)) :
    ∀ x : Fin n → ℚ, ¬ P.Feasible x := by
  intro x ⟨hbox, hineq⟩
  have h1 : (∑ i : Fin m, y i * (∑ j : Fin n, P.A i j * x j)) ≤ ∑ i : Fin m, y i * P.b i := by
    refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_left (hineq i) (hy i)
  have hswap : (∑ i : Fin m, y i * (∑ j : Fin n, P.A i j * x j)) =
      ∑ j : Fin n, (∑ i : Fin m, y i * P.A i j) * x j := by
    calc (∑ i : Fin m, y i * (∑ j : Fin n, P.A i j * x j))
        = ∑ i : Fin m, ∑ j : Fin n, y i * (P.A i j * x j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ = ∑ j : Fin n, ∑ i : Fin m, y i * (P.A i j * x j) := Finset.sum_comm
      _ = ∑ j : Fin n, ∑ i : Fin m, (y i * P.A i j) * x j := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
            ring
      _ = ∑ j : Fin n, (∑ i : Fin m, y i * P.A i j) * x j := by
            refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
  have h2 : (∑ j : Fin n, min (0 : ℚ) (∑ i : Fin m, y i * P.A i j)) ≤
      ∑ j : Fin n, (∑ i : Fin m, y i * P.A i j) * x j := by
    refine Finset.sum_le_sum fun j _ => ?_
    have ⟨hx0, hx1⟩ := hbox j
    set c := ∑ i : Fin m, y i * P.A i j
    by_cases hc : 0 ≤ c
    · rw [min_eq_left hc]
      exact mul_nonneg hc hx0
    · have hc' : c < 0 := lt_of_not_ge hc
      rw [min_eq_right (le_of_lt hc')]
      nlinarith
  linarith

/-- `[PROVED]` Standard Rational Farkas Dual Soundness: if $y \ge 0$, $A^{\mathsf T} y \ge 0$,
and $y^{\mathsf T} b < 0$, then `P` has no feasible solution in $[0, 1]^n$. -/
theorem farkas_dual_unsat {m n : ℕ} (P : RatLP m n) (y : Fin m → ℚ)
    (hy : ∀ i : Fin m, 0 ≤ y i)
    (hcol : ∀ j : Fin n, 0 ≤ ∑ i : Fin m, y i * P.A i j)
    (hrhs : (∑ i : Fin m, y i * P.b i) < 0) :
    ∀ x : Fin n → ℚ, ¬ P.Feasible x := by
  refine farkas_box_dual_unsat P y hy ?_
  have hzero : (∑ j : Fin n, min (0 : ℚ) (∑ i : Fin m, y i * P.A i j)) = 0 := by
    have : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        min (0 : ℚ) (∑ i : Fin m, y i * P.A i j) = 0 := fun j _ => min_eq_left (hcol j)
    rw [Finset.sum_congr rfl this, Finset.sum_const_zero]
  rw [hzero]
  exact hrhs

/-! ### Concrete Kernel-Checked Refutations: $K_4$, Moser Spindle, and Grötzsch $M_2(C_5)$ -/

/-- `[PROVED]` $K_4$ is infeasible for $A_1$ (via diamond forcing on $(0, 1, 2, 3)$ against edge
$(0, 3)$). -/
theorem K4_not_A1_feasible : ∀ q, ¬ IsEquivLP_A1 (⊤ : SimpleGraph (Fin 4)) q := by
  intro q hq
  have hdiam : q 0 3 = 1 :=
    hq.diamond 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hedge : q 0 3 = 0 := hq.edge 0 3 (by decide)
  linarith

/-- `[PROVED]` $K_4$ is infeasible for $A_2$. -/
theorem K4_not_A2_feasible : ∀ q, ¬ IsEquivLP_A2 (⊤ : SimpleGraph (Fin 4)) q :=
  fun q hq => K4_not_A1_feasible q hq.toIsEquivLP_A1

/-- Direct $A_2$ triangle-barycentric refutation of $K_4$ (`[PROVED]`): summing the 3 edges
incident to vertex `3` against the base triangle $(0, 1, 2)$ yields $0 = 1$. -/
theorem K4_not_A2_via_barycentric : ∀ q, ¬ IsEquivLP_A2 (⊤ : SimpleGraph (Fin 4)) q := by
  intro q hq
  have hbary : q 3 0 + q 3 1 + q 3 2 = 1 :=
    hq.tri_bary 0 1 2 3 (by decide) (by decide) (by decide)
  have h0 : q 3 0 = 0 := hq.edge 3 0 (by decide)
  have h1 : q 3 1 = 0 := hq.edge 3 1 (by decide)
  have h2 : q 3 2 = 0 := hq.edge 3 2 (by decide)
  linarith

-- Explicit adjacency lemmas for `moserSpindle` on `Fin 7`
private lemma moserSpindle_adj_left (x y : Fin 4) (hne : x ≠ y)
    (hnot : ¬((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0))) :
    moserSpindle.Adj (Fin.castAdd 3 x) (Fin.castAdd 3 y) :=
  Or.inl ⟨x, y, hne, hnot, rfl, rfl⟩

private lemma moserSpindle_adj_right (x y : Fin 4) (hne : x ≠ y)
    (hnot : ¬((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0))) :
    moserSpindle.Adj (hajosMap2 (0 : Fin 4) (0 : Fin 4) x)
      (hajosMap2 (0 : Fin 4) (0 : Fin 4) y) :=
  Or.inr (Or.inl ⟨x, y, hne, hnot, rfl, rfl⟩)

private lemma moserSpindle_adj_bridge : moserSpindle.Adj (1 : Fin 7) (4 : Fin 7) := by
  refine Or.inr (Or.inr ⟨by decide, Or.inl ⟨rfl, ?_⟩⟩)
  decide

private lemma moser_02 : moserSpindle.Adj (0 : Fin 7) 2 :=
  moserSpindle_adj_left 0 2 (by decide) (by decide)
private lemma moser_03 : moserSpindle.Adj (0 : Fin 7) 3 :=
  moserSpindle_adj_left 0 3 (by decide) (by decide)
private lemma moser_12 : moserSpindle.Adj (1 : Fin 7) 2 :=
  moserSpindle_adj_left 1 2 (by decide) (by decide)
private lemma moser_13 : moserSpindle.Adj (1 : Fin 7) 3 :=
  moserSpindle_adj_left 1 3 (by decide) (by decide)
private lemma moser_23 : moserSpindle.Adj (2 : Fin 7) 3 :=
  moserSpindle_adj_left 2 3 (by decide) (by decide)
private lemma moser_05 : moserSpindle.Adj (0 : Fin 7) 5 := by
  simpa [show hajosMap2 (0 : Fin 4) (0 : Fin 4) 0 = (0 : Fin 7) by decide,
         show hajosMap2 (0 : Fin 4) (0 : Fin 4) 2 = (5 : Fin 7) by decide] using
    moserSpindle_adj_right 0 2 (by decide) (by decide)
private lemma moser_06 : moserSpindle.Adj (0 : Fin 7) 6 := by
  simpa [show hajosMap2 (0 : Fin 4) (0 : Fin 4) 0 = (0 : Fin 7) by decide,
         show hajosMap2 (0 : Fin 4) (0 : Fin 4) 3 = (6 : Fin 7) by decide] using
    moserSpindle_adj_right 0 3 (by decide) (by decide)
private lemma moser_45 : moserSpindle.Adj (4 : Fin 7) 5 := by
  simpa [show hajosMap2 (0 : Fin 4) (0 : Fin 4) 1 = (4 : Fin 7) by decide,
         show hajosMap2 (0 : Fin 4) (0 : Fin 4) 2 = (5 : Fin 7) by decide] using
    moserSpindle_adj_right 1 2 (by decide) (by decide)
private lemma moser_46 : moserSpindle.Adj (4 : Fin 7) 6 := by
  simpa [show hajosMap2 (0 : Fin 4) (0 : Fin 4) 1 = (4 : Fin 7) by decide,
         show hajosMap2 (0 : Fin 4) (0 : Fin 4) 3 = (6 : Fin 7) by decide] using
    moserSpindle_adj_right 1 3 (by decide) (by decide)
private lemma moser_56 : moserSpindle.Adj (5 : Fin 7) 6 := by
  simpa [show hajosMap2 (0 : Fin 4) (0 : Fin 4) 2 = (5 : Fin 7) by decide,
         show hajosMap2 (0 : Fin 4) (0 : Fin 4) 3 = (6 : Fin 7) by decide] using
    moserSpindle_adj_right 2 3 (by decide) (by decide)

/-- The 3-inequality, 2-variable rational LP extracted from the two $K_4 - e$ diamonds and bridge
edge-transitivity of `moserSpindle` (variables $x_0 = q_{01}$, $x_1 = q_{04}$):
$-x_0 \le -1$, $-x_1 \le -1$, $x_0 + x_1 \le 1$. -/
def moserSpindleLP : RatLP 3 2 where
  A := ![ ![-1, 0], ![0, -1], ![1, 1] ]
  b := ![-1, -1, 1]

/-- `[PROVED]` Exact rational Farkas certificate `y = ![1, 1, 1]` proving `moserSpindleLP`
infeasible via `farkas_dual_unsat`. -/
theorem moserSpindleLP_farkas_unsat : ∀ x : Fin 2 → ℚ, ¬ moserSpindleLP.Feasible x := by
  refine farkas_dual_unsat moserSpindleLP ![1, 1, 1] ?_ ?_ ?_
  · intro i; fin_cases i <;> norm_num
  · intro j; fin_cases j <;> simp [moserSpindleLP, Fin.sum_univ_three]
  · simp [moserSpindleLP, Fin.sum_univ_three]

/-- `[PROVED]` The 7-vertex Moser spindle is infeasible for $A_1$, certified via two $K_4 - e$
diamonds, edge-transitivity on the bridge edge $(1, 4)$, and `moserSpindleLP_farkas_unsat`. -/
theorem moserSpindle_not_A1_feasible : ∀ q, ¬ IsEquivLP_A1 moserSpindle q := by
  intro q hq
  have hd1 : q 0 1 = 1 := hq.diamond 0 2 3 1 moser_02 moser_03 moser_12 moser_13 moser_23
  have hd2 : q 0 4 = 1 := hq.diamond 0 5 6 4 moser_05 moser_06 moser_45 moser_46 moser_56
  have het : q 1 0 + q 0 4 ≤ 1 := hq.edge_trans 1 0 4 moserSpindle_adj_bridge
  have hsym : q 1 0 = q 0 1 := hq.symm 1 0
  apply moserSpindleLP_farkas_unsat ![q 0 1, q 0 4]
  refine ⟨?_, ?_⟩
  · intro j
    fin_cases j
    · exact ⟨hq.nonneg 0 1, hq.le_one 0 1⟩
    · exact ⟨hq.nonneg 0 4, hq.le_one 0 4⟩
  · intro i
    fin_cases i
    · simp only [moserSpindleLP, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      linarith
    · simp only [moserSpindleLP, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      linarith
    · simp only [moserSpindleLP, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      linarith

/-- `[PROVED]` Independent LP-based proof of non-3-colorability of the 7-vertex Moser spindle
via $A_1$ soundness. -/
theorem moserSpindle_not_threeColorable_via_A1 : ¬ ThreeColorable moserSpindle :=
  not_threeColorable_of_not_A1 moserSpindle_not_A1_feasible

/-! ### Exact $D_5$-Orbit Farkas Refutation of the 11-Vertex Grötzsch Graph $M_2(C_5)$ -/

/-- Layer-0 (base $C_5$) vertex `i` of the Grötzsch graph `generalizedMyc 5 2`. -/
def grotzschU (i : Fin 5) : Fin 11 := ⟨i.val, by omega⟩

/-- Layer-1 (shadow) vertex `5 + i` of the Grötzsch graph `generalizedMyc 5 2`. -/
def grotzschV (i : Fin 5) : Fin 11 := ⟨5 + i.val, by omega⟩

/-- Apex vertex `10` of the Grötzsch graph `generalizedMyc 5 2`. -/
def grotzschW : Fin 11 := ⟨10, by omega⟩

private lemma grotzsch_adj_uu (i : Fin 5) :
    (generalizedMyc 5 2).Adj (grotzschU i) (grotzschU (i + 1)) := by
  fin_cases i <;> decide

private lemma grotzsch_adj_vu_next (i : Fin 5) :
    (generalizedMyc 5 2).Adj (grotzschV i) (grotzschU (i + 1)) := by
  fin_cases i <;> decide

private lemma grotzsch_adj_vu_prev (i : Fin 5) :
    (generalizedMyc 5 2).Adj (grotzschV i) (grotzschU (i + 4)) := by
  fin_cases i <;> decide

private lemma grotzsch_adj_wv (i : Fin 5) :
    (generalizedMyc 5 2).Adj grotzschW (grotzschV i) := by
  fin_cases i <;> decide

/-- The 6-inequality, 5-variable $D_5$-averaged rational LP for the Grötzsch graph $M_2(C_5)$,
with variables $x = (a, b, c, d, f) \in [0, 1]^5$:
- $a = \frac{1}{5} \sum_i q(u_i, u_{i+2})$ (base $C_5$ diagonals),
- $b = \frac{1}{5} \sum_i q(u_i, v_i)$ (vertex-shadow pairs),
- $c = \frac{1}{10} \sum_i (q(v_i, u_{i+2}) + q(v_i, u_{i+3}))$ (distance-2 shadow-base pairs),
- $d = \frac{1}{5} \sum_i q(w, u_i)$ (apex-base pairs),
- $f = \frac{1}{5} \sum_i q(v_i, v_{i+2})$ (distance-2 shadow pairs).

The 6 inequalities are:
0. $a \le 2/5$ (base $C_5$ conservation),
1. $-3a - 2c \le -2$ (5 shadow-1 $C_5$ conservations),
2. $2a + 2c + f \le 2$ (5 shadow-2 $C_5$ conservations),
3. $-a - b \le -1$ (5 base-shadow $C_4$ diagonal cuts),
4. $-d - f \le -1$ (5 apex-base $C_4$ diagonal cuts),
5. $b + d \le 1$ (5 apex-shadow edge-transitivity inequalities). -/
def grotzschOrbitLP : RatLP 6 5 where
  A := ![
    ![ 1,  0,  0,  0,  0],
    ![-3,  0, -2,  0,  0],
    ![ 2,  0,  2,  0,  1],
    ![-1, -1,  0,  0,  0],
    ![ 0,  0,  0, -1, -1],
    ![ 0,  1,  0,  1,  0]
  ]
  b := ![2 / 5, -2, 2, -1, -1, 1]

/-- `[PROVED]` Exact positive integer Farkas certificate `y = ![2, 1, 1, 1, 1, 1]` proving
`grotzschOrbitLP` infeasible via `farkas_dual_unsat` ($A^{\mathsf T} y = 0$,
$y^{\mathsf T} b = -1/5 < 0$). -/
theorem grotzschOrbitLP_farkas_unsat : ∀ x : Fin 5 → ℚ, ¬ grotzschOrbitLP.Feasible x := by
  refine farkas_dual_unsat grotzschOrbitLP ![2, 1, 1, 1, 1, 1] ?_ ?_ ?_
  · intro i; fin_cases i <;> norm_num
  · intro j; fin_cases j <;> (simp [grotzschOrbitLP, Fin.sum_univ_six]; try norm_num)
  · simp [grotzschOrbitLP, Fin.sum_univ_six]; norm_num

private lemma fin5_sum_shift (f : Fin 5 → ℚ) (k : Fin 5) :
    (∑ i : Fin 5, f (i + k)) = ∑ i : Fin 5, f i :=
  Equiv.sum_comp (Equiv.addRight k) f

private lemma fin5_avg_bounds (f : Fin 5 → ℚ) (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) :
    0 ≤ (1 / 5 : ℚ) * (∑ i : Fin 5, f i) ∧ (1 / 5 : ℚ) * (∑ i : Fin 5, f i) ≤ 1 := by
  have hs0 : 0 ≤ ∑ i : Fin 5, f i := Finset.sum_nonneg fun i _ => h0 i
  have hs1 : (∑ i : Fin 5, f i) ≤ 5 := by
    calc ∑ i : Fin 5, f i ≤ ∑ _i : Fin 5, (1 : ℚ) := Finset.sum_le_sum fun i _ => h1 i
      _ = 5 := by simp
  constructor <;> linarith

/-- `[PROVED]` **Grötzsch $A_1$ Refutation**: the 11-vertex triangle-free Grötzsch graph
$M_2(C_5) = \mathrm{generalizedMyc}\;5\;2$ has no feasible point in $A_1$.
The proof averages 11 five-cycle conservation laws, 10 four-cycle diagonal cuts, and 5
edge-transitivity inequalities, then applies the exact Farkas certificate
`grotzschOrbitLP_farkas_unsat` ($y = (2, 1, 1, 1, 1, 1)$). -/
theorem grotzsch_not_A1_feasible : ∀ q, ¬ IsEquivLP_A1 (generalizedMyc 5 2) q := by
  intro q hq
  -- Orbit sums
  set A := ∑ i : Fin 5, q (grotzschU i) (grotzschU (i + 2))
  set B := ∑ i : Fin 5, q (grotzschU i) (grotzschV i)
  set C1 := ∑ i : Fin 5, q (grotzschV i) (grotzschU (i + 2))
  set C2 := ∑ i : Fin 5, q (grotzschV i) (grotzschU (i + 3))
  set D := ∑ i : Fin 5, q grotzschW (grotzschU i)
  set F := ∑ i : Fin 5, q (grotzschV i) (grotzschV (i + 2))
  -- 1. Base C₅ conservation: A = 2
  have hBaseC5 : A = 2 := hq.c5_cons grotzschU grotzsch_adj_uu
  -- 2. Shadow-1 C₅ conservation: (v_i, u_{i+1}, u_{i+2}, u_{i+3}, u_{i+4})
  have hSh1_each : ∀ i : Fin 5,
      q (grotzschV i) (grotzschU (i + 2)) +
      q (grotzschU (i + 1)) (grotzschU (i + 3)) +
      q (grotzschU (i + 2)) (grotzschU (i + 4)) +
      q (grotzschV i) (grotzschU (i + 3)) +
      q (grotzschU (i + 4)) (grotzschU (i + 1)) = 2 := by
    intro i
    let cyc : Fin 5 → Fin 11 := fun k => match k with
      | ⟨0, _⟩ => grotzschV i
      | ⟨1, _⟩ => grotzschU (i + 1)
      | ⟨2, _⟩ => grotzschU (i + 2)
      | ⟨3, _⟩ => grotzschU (i + 3)
      | ⟨4, _⟩ => grotzschU (i + 4)
    have hcyc : ∀ k : Fin 5, (generalizedMyc 5 2).Adj (cyc k) (cyc (k + 1)) := by
      intro k
      fin_cases k
      · exact grotzsch_adj_vu_next i
      · simpa [cyc, add_assoc] using grotzsch_adj_uu (i + 1)
      · simpa [cyc, add_assoc] using grotzsch_adj_uu (i + 2)
      · simpa [cyc, add_assoc] using grotzsch_adj_uu (i + 3)
      · exact (grotzsch_adj_vu_prev i).symm
    have hcons := hq.c5_cons cyc hcyc
    simp only [Fin.sum_univ_five] at hcons
    change q (grotzschV i) (grotzschU (i + 2)) +
      q (grotzschU (i + 1)) (grotzschU (i + 3)) +
      q (grotzschU (i + 2)) (grotzschU (i + 4)) +
      q (grotzschU (i + 3)) (grotzschV i) +
      q (grotzschU (i + 4)) (grotzschU (i + 1)) = 2 at hcons
    have hsym3 : q (grotzschU (i + 3)) (grotzschV i) = q (grotzschV i) (grotzschU (i + 3)) :=
      hq.symm _ _
    linarith
  have hSh1 : C1 + C2 + 3 * A = 10 := by
    have hsum : (∑ i : Fin 5, (q (grotzschV i) (grotzschU (i + 2)) +
        q (grotzschU (i + 1)) (grotzschU (i + 3)) +
        q (grotzschU (i + 2)) (grotzschU (i + 4)) +
        q (grotzschV i) (grotzschU (i + 3)) +
        q (grotzschU (i + 4)) (grotzschU (i + 1)))) = 10 := by
      rw [Finset.sum_congr rfl (fun i _ => hSh1_each i)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    have hs1 : (∑ i : Fin 5, q (grotzschU (i + 1)) (grotzschU (i + 3))) = A := by
      simpa [A, add_assoc] using
        fin5_sum_shift (fun j => q (grotzschU j) (grotzschU (j + 2))) 1
    have hs2 : (∑ i : Fin 5, q (grotzschU (i + 2)) (grotzschU (i + 4))) = A := by
      simpa [A, add_assoc] using
        fin5_sum_shift (fun j => q (grotzschU j) (grotzschU (j + 2))) 2
    have hs4 : (∑ i : Fin 5, q (grotzschU (i + 4)) (grotzschU (i + 1))) = A := by
      have heq : ∀ i : Fin 5, (i + 4) + 2 = i + 1 := fun i => by fin_cases i <;> decide
      have : (∑ i : Fin 5, q (grotzschU (i + 4)) (grotzschU (i + 1))) =
          ∑ i : Fin 5, q (grotzschU (i + 4)) (grotzschU ((i + 4) + 2)) :=
        Finset.sum_congr rfl fun i _ => by rw [heq i]
      rw [this]
      exact fin5_sum_shift (fun j => q (grotzschU j) (grotzschU (j + 2))) 4
    simp only [Finset.sum_add_distrib] at hsum
    linarith
  -- 3. Shadow-2 C₅ conservation: (v_i, u_{i+1}, v_{i+2}, u_{i+3}, u_{i+4})
  have hSh2_each : ∀ i : Fin 5,
      q (grotzschV i) (grotzschV (i + 2)) +
      q (grotzschU (i + 1)) (grotzschU (i + 3)) +
      q (grotzschV (i + 2)) (grotzschU (i + 4)) +
      q (grotzschV i) (grotzschU (i + 3)) +
      q (grotzschU (i + 4)) (grotzschU (i + 1)) = 2 := by
    intro i
    let cyc : Fin 5 → Fin 11 := fun k => match k with
      | ⟨0, _⟩ => grotzschV i
      | ⟨1, _⟩ => grotzschU (i + 1)
      | ⟨2, _⟩ => grotzschV (i + 2)
      | ⟨3, _⟩ => grotzschU (i + 3)
      | ⟨4, _⟩ => grotzschU (i + 4)
    have hcyc : ∀ k : Fin 5, (generalizedMyc 5 2).Adj (cyc k) (cyc (k + 1)) := by
      intro k
      fin_cases k
      · exact grotzsch_adj_vu_next i
      · have hidx : (i + 2) + 4 = i + 1 := by fin_cases i <;> decide
        have := (grotzsch_adj_vu_prev (i + 2)).symm
        simpa [cyc, hidx] using this
      · simpa [cyc, add_assoc] using grotzsch_adj_vu_next (i + 2)
      · simpa [cyc, add_assoc] using grotzsch_adj_uu (i + 3)
      · exact (grotzsch_adj_vu_prev i).symm
    have hcons := hq.c5_cons cyc hcyc
    simp only [Fin.sum_univ_five] at hcons
    change q (grotzschV i) (grotzschV (i + 2)) +
      q (grotzschU (i + 1)) (grotzschU (i + 3)) +
      q (grotzschV (i + 2)) (grotzschU (i + 4)) +
      q (grotzschU (i + 3)) (grotzschV i) +
      q (grotzschU (i + 4)) (grotzschU (i + 1)) = 2 at hcons
    have hsym3 : q (grotzschU (i + 3)) (grotzschV i) = q (grotzschV i) (grotzschU (i + 3)) :=
      hq.symm _ _
    linarith
  have hSh2 : F + C1 + C2 + 2 * A = 10 := by
    have hsum : (∑ i : Fin 5, (q (grotzschV i) (grotzschV (i + 2)) +
        q (grotzschU (i + 1)) (grotzschU (i + 3)) +
        q (grotzschV (i + 2)) (grotzschU (i + 4)) +
        q (grotzschV i) (grotzschU (i + 3)) +
        q (grotzschU (i + 4)) (grotzschU (i + 1)))) = 10 := by
      rw [Finset.sum_congr rfl (fun i _ => hSh2_each i)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    have hs1 : (∑ i : Fin 5, q (grotzschU (i + 1)) (grotzschU (i + 3))) = A := by
      simpa [A, add_assoc] using
        fin5_sum_shift (fun j => q (grotzschU j) (grotzschU (j + 2))) 1
    have hsc1 : (∑ i : Fin 5, q (grotzschV (i + 2)) (grotzschU (i + 4))) = C1 := by
      simpa [C1, add_assoc] using
        fin5_sum_shift (fun j => q (grotzschV j) (grotzschU (j + 2))) 2
    have hs4 : (∑ i : Fin 5, q (grotzschU (i + 4)) (grotzschU (i + 1))) = A := by
      have heq : ∀ i : Fin 5, (i + 4) + 2 = i + 1 := fun i => by fin_cases i <;> decide
      have : (∑ i : Fin 5, q (grotzschU (i + 4)) (grotzschU (i + 1))) =
          ∑ i : Fin 5, q (grotzschU (i + 4)) (grotzschU ((i + 4) + 2)) :=
        Finset.sum_congr rfl fun i _ => by rw [heq i]
      rw [this]
      exact fin5_sum_shift (fun j => q (grotzschU j) (grotzschU (j + 2))) 4
    simp only [Finset.sum_add_distrib] at hsum
    linarith
  -- 4. Base-shadow C₄ diagonal cuts: (u_{i+4}, u_i, u_{i+1}, v_i)
  have hC4_base : 5 ≤ A + B := by
    have heach : ∀ i : Fin 5,
        (1 : ℚ) ≤ q (grotzschU (i + 4)) (grotzschU (i + 1)) + q (grotzschU i) (grotzschV i) := by
      intro i
      have h1 : (generalizedMyc 5 2).Adj (grotzschU (i + 4)) (grotzschU i) := by
        have hstep : (i + 4) + 1 = i := by fin_cases i <;> decide
        simpa [hstep] using grotzsch_adj_uu (i + 4)
      have h2 : (generalizedMyc 5 2).Adj (grotzschU i) (grotzschU (i + 1)) := grotzsch_adj_uu i
      have h3 : (generalizedMyc 5 2).Adj (grotzschU (i + 1)) (grotzschV i) :=
        (grotzsch_adj_vu_next i).symm
      have h4 : (generalizedMyc 5 2).Adj (grotzschV i) (grotzschU (i + 4)) := grotzsch_adj_vu_prev i
      exact hq.c4_diag _ _ _ _ h1 h2 h3 h4
    have hsum : (5 : ℚ) ≤ ∑ i : Fin 5,
        (q (grotzschU (i + 4)) (grotzschU (i + 1)) + q (grotzschU i) (grotzschV i)) := by
      calc (5 : ℚ) = ∑ _i : Fin 5, (1 : ℚ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ => heach i
    have hs4 : (∑ i : Fin 5, q (grotzschU (i + 4)) (grotzschU (i + 1))) = A := by
      have heq : ∀ i : Fin 5, (i + 4) + 2 = i + 1 := fun i => by fin_cases i <;> decide
      have : (∑ i : Fin 5, q (grotzschU (i + 4)) (grotzschU (i + 1))) =
          ∑ i : Fin 5, q (grotzschU (i + 4)) (grotzschU ((i + 4) + 2)) :=
        Finset.sum_congr rfl fun i _ => by rw [heq i]
      rw [this]
      exact fin5_sum_shift (fun j => q (grotzschU j) (grotzschU (j + 2))) 4
    rw [Finset.sum_add_distrib, hs4] at hsum
    exact hsum
  -- 5. Apex-base C₄ diagonal cuts: (w, v_{i+4}, u_i, v_{i+1})
  have hC4_apex : 5 ≤ D + F := by
    have heach : ∀ i : Fin 5,
        (1 : ℚ) ≤ q grotzschW (grotzschU i) + q (grotzschV (i + 4)) (grotzschV (i + 1)) := by
      intro i
      have h1 : (generalizedMyc 5 2).Adj grotzschW (grotzschV (i + 4)) := grotzsch_adj_wv (i + 4)
      have h2 : (generalizedMyc 5 2).Adj (grotzschV (i + 4)) (grotzschU i) := by
        have hstep : (i + 4) + 1 = i := by fin_cases i <;> decide
        simpa [hstep] using grotzsch_adj_vu_next (i + 4)
      have h3 : (generalizedMyc 5 2).Adj (grotzschU i) (grotzschV (i + 1)) := by
        have hstep : (i + 1) + 4 = i := by fin_cases i <;> decide
        simpa [hstep] using (grotzsch_adj_vu_prev (i + 1)).symm
      have h4 : (generalizedMyc 5 2).Adj (grotzschV (i + 1)) grotzschW :=
        (grotzsch_adj_wv (i + 1)).symm
      exact hq.c4_diag _ _ _ _ h1 h2 h3 h4
    have hsum : (5 : ℚ) ≤ ∑ i : Fin 5,
        (q grotzschW (grotzschU i) + q (grotzschV (i + 4)) (grotzschV (i + 1))) := by
      calc (5 : ℚ) = ∑ _i : Fin 5, (1 : ℚ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ => heach i
    have hsf : (∑ i : Fin 5, q (grotzschV (i + 4)) (grotzschV (i + 1))) = F := by
      have heq : ∀ i : Fin 5, (i + 4) + 2 = i + 1 := fun i => by fin_cases i <;> decide
      have : (∑ i : Fin 5, q (grotzschV (i + 4)) (grotzschV (i + 1))) =
          ∑ i : Fin 5, q (grotzschV (i + 4)) (grotzschV ((i + 4) + 2)) :=
        Finset.sum_congr rfl fun i _ => by rw [heq i]
      rw [this]
      exact fin5_sum_shift (fun j => q (grotzschV j) (grotzschV (j + 2))) 4
    rw [Finset.sum_add_distrib, hsf] at hsum
    exact hsum
  -- 6. Edge-transitivity on (w, v_i) via u_i
  have hET : D + B ≤ 5 := by
    have heach : ∀ i : Fin 5,
        q grotzschW (grotzschU i) + q (grotzschU i) (grotzschV i) ≤ 1 :=
      fun i => hq.edge_trans grotzschW (grotzschU i) (grotzschV i) (grotzsch_adj_wv i)
    calc D + B = ∑ i : Fin 5, (q grotzschW (grotzschU i) + q (grotzschU i) (grotzschV i)) :=
          (Finset.sum_add_distrib).symm
      _ ≤ ∑ _i : Fin 5, (1 : ℚ) := Finset.sum_le_sum fun i _ => heach i
      _ = 5 := by simp
  -- Assemble the averaged orbit vector in [0, 1]^5 and invoke `grotzschOrbitLP_farkas_unsat`
  let x : Fin 5 → ℚ :=
    ![(1 / 5 : ℚ) * A, (1 / 5 : ℚ) * B, (1 / 10 : ℚ) * (C1 + C2),
      (1 / 5 : ℚ) * D, (1 / 5 : ℚ) * F]
  apply grotzschOrbitLP_farkas_unsat x
  refine ⟨?_, ?_⟩
  · intro j
    fin_cases j
    · exact fin5_avg_bounds _ (fun i => hq.nonneg _ _) (fun i => hq.le_one _ _)
    · exact fin5_avg_bounds _ (fun i => hq.nonneg _ _) (fun i => hq.le_one _ _)
    · have h1 := fin5_avg_bounds (fun i => q (grotzschV i) (grotzschU (i + 2)))
        (fun i => hq.nonneg _ _) (fun i => hq.le_one _ _)
      have h2 := fin5_avg_bounds (fun i => q (grotzschV i) (grotzschU (i + 3)))
        (fun i => hq.nonneg _ _) (fun i => hq.le_one _ _)
      change 0 ≤ (1 / 10 : ℚ) * (C1 + C2) ∧ (1 / 10 : ℚ) * (C1 + C2) ≤ 1
      constructor <;> linarith
    · exact fin5_avg_bounds _ (fun i => hq.nonneg _ _) (fun i => hq.le_one _ _)
    · exact fin5_avg_bounds _ (fun i => hq.nonneg _ _) (fun i => hq.le_one _ _)
  · intro i
    fin_cases i <;>
      (simp [grotzschOrbitLP, x, Fin.sum_univ_five]; linarith)

/-- `[PROVED]` Independent LP-based proof of non-3-colorability of the 11-vertex Grötzsch graph
$M_2(C_5)$ via $A_1$ soundness. -/
theorem grotzsch_not_threeColorable_via_A1 : ¬ ThreeColorable (generalizedMyc 5 2) :=
  not_threeColorable_of_not_A1 grotzsch_not_A1_feasible

/-- `[PROVED]` `[BARRIER]` Strict hierarchy separation $A_1 \subsetneq A_0$ on the 11-vertex
triangle-free Grötzsch graph $M_2(C_5)$: $A_0$ is feasible (via `ghostTwoFifths`), while $A_1$ is
infeasible (via `grotzschOrbitLP_farkas_unsat`). -/
theorem grotzsch_A0_vs_A1_separation :
    (∃ q, IsEquivLP_A0 (generalizedMyc 5 2) q) ∧
    (∀ q, ¬ IsEquivLP_A1 (generalizedMyc 5 2) q) :=
  ⟨⟨ghostTwoFifths (generalizedMyc 5 2), grotzsch_A0_feasible⟩, grotzsch_not_A1_feasible⟩

end Part4

/-! ## Part 5: Exact Sum-of-Squares KMS PSD Identity $3Q - J \succeq 0$ (`[PROVED]`) -/

section Part5

/-- Quadratic form $w^{\mathsf T}(3Q - J)w = \sum_{u, v} w_u w_v (3 q_{uv} - 1)$ underlying the
Karger–Motwani–Sudan (1998) semidefinite relaxation of Graph 3-Coloring. -/
def kmsQuadForm {V : Type*} [Fintype V] (q : V → V → ℚ) (w : V → ℚ) : ℚ :=
  ∑ u : V, ∑ v : V, w u * w v * (3 * q u v - 1)

/-- The KMS positive semidefiniteness condition $3Q - J \succeq 0$ over $\mathbb{Q}$. -/
def IsKmsPSD {V : Type*} [Fintype V] (q : V → V → ℚ) : Prop :=
  ∀ w : V → ℚ, 0 ≤ kmsQuadForm q w

/-- Total weight $s_k = \sum_{c(u) = k} w_u$ of color class $k \in \mathrm{Fin}\,3$. -/
def colorWeight {V : Type*} [Fintype V] (c : V → Fin 3) (w : V → ℚ) (k : Fin 3) : ℚ :=
  ∑ u : V, if c u = k then w u else 0

/-- `[PROVED]` **Exact KMS Sum-of-Squares Identity**: for every 3-coloring `c : V → Fin 3` and
every weight vector `w : V → ℚ`,
$$\sum_{u, v} w_u w_v (3 \cdot \mathbf{1}[c(u) = c(v)] - 1) =
  (s_0 - s_1)^2 + (s_1 - s_2)^2 + (s_2 - s_0)^2$$
where $s_k = \sum_{c(u) = k} w_u$. -/
theorem three_Q_sub_J_psd_of_coloring {V : Type*} [Fintype V] (c : V → Fin 3) (w : V → ℚ) :
    kmsQuadForm (pairIndicator c) w =
      (colorWeight c w 0 - colorWeight c w 1) ^ 2 +
      (colorWeight c w 1 - colorWeight c w 2) ^ 2 +
      (colorWeight c w 2 - colorWeight c w 0) ^ 2 := by
  have hsum_w : (∑ u : V, w u) =
      colorWeight c w 0 + colorWeight c w 1 + colorWeight c w 2 := by
    unfold colorWeight
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    generalize c u = x
    fin_cases x <;> simp
  have hJ : (∑ u : V, ∑ v : V, w u * w v) =
      (colorWeight c w 0 + colorWeight c w 1 + colorWeight c w 2) ^ 2 := by
    rw [← hsum_w, sq]
    calc (∑ u : V, ∑ v : V, w u * w v)
        = ∑ u : V, w u * (∑ v : V, w v) := by
            refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
      _ = (∑ u : V, w u) * (∑ v : V, w v) := (Finset.sum_mul _ _ _).symm
  have hQ : (∑ u : V, ∑ v : V, w u * w v * pairIndicator c u v) =
      (colorWeight c w 0) ^ 2 + (colorWeight c w 1) ^ 2 + (colorWeight c w 2) ^ 2 := by
    have hinner : ∀ u : V, (∑ v : V, w u * w v * pairIndicator c u v) =
        w u * colorWeight c w (c u) := by
      intro u
      unfold colorWeight pairIndicator
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases h : c u = c v
      · rw [if_pos h, if_pos h.symm, mul_one]
      · rw [if_neg h, if_neg (Ne.symm h), mul_zero, mul_zero]
    rw [Finset.sum_congr rfl (fun u _ => hinner u)]
    have hsplit : (∑ u : V, w u * colorWeight c w (c u)) =
        (∑ u : V, if c u = 0 then w u * colorWeight c w 0 else 0) +
        (∑ u : V, if c u = 1 then w u * colorWeight c w 1 else 0) +
        (∑ u : V, if c u = 2 then w u * colorWeight c w 2 else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      generalize c u = x
      fin_cases x <;> simp
    rw [hsplit]
    have hclass : ∀ k : Fin 3,
        (∑ u : V, if c u = k then w u * colorWeight c w k else 0) =
          (colorWeight c w k) ^ 2 := by
      intro k
      unfold colorWeight
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs <;> ring
    rw [hclass 0, hclass 1, hclass 2]
  have hdecomp : kmsQuadForm (pairIndicator c) w =
      3 * (∑ u : V, ∑ v : V, w u * w v * pairIndicator c u v) -
      (∑ u : V, ∑ v : V, w u * w v) := by
    unfold kmsQuadForm
    have hterm : ∀ u v : V,
        w u * w v * (3 * pairIndicator c u v - 1) =
          3 * (w u * w v * pairIndicator c u v) - w u * w v := fun u v => by ring
    calc (∑ u : V, ∑ v : V, w u * w v * (3 * pairIndicator c u v - 1))
        = ∑ u : V, ∑ v : V, (3 * (w u * w v * pairIndicator c u v) - w u * w v) := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hterm u v
      _ = (∑ u : V, ∑ v : V, 3 * (w u * w v * pairIndicator c u v)) -
          (∑ u : V, ∑ v : V, w u * w v) := by
            simp_rw [Finset.sum_sub_distrib]
      _ = 3 * (∑ u : V, ∑ v : V, w u * w v * pairIndicator c u v) -
          (∑ u : V, ∑ v : V, w u * w v) := by
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
  rw [hdecomp, hQ, hJ]
  ring

/-- `[PROVED]` Every 3-coloring pair-indicator matrix satisfies the KMS PSD condition
$3Q - J \succeq 0$. -/
theorem pairIndicator_isKmsPSD {V : Type*} [Fintype V] (c : V → Fin 3) :
    IsKmsPSD (pairIndicator c) := by
  intro w
  rw [three_Q_sub_J_psd_of_coloring]
  positivity

/-- Cyclic rotations of the proper 3-coloring `(0, 1, 0, 1, 2)` of $C_5$. -/
private def rotC5 (k : Fin 5) (i : Fin 5) : Fin 3 :=
  match (i + k).val with
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 1
  | _ => 2

private lemma ghost_C5_eq_avg (u v : Fin 5) :
    ghostTwoFifths (cycleGraph 5) u v =
      (1 / 5 : ℚ) * ∑ k : Fin 5, pairIndicator (rotC5 k) u v := by
  classical
  rw [Fin.sum_univ_five]
  fin_cases u <;> fin_cases v <;>
    (simp [ghostTwoFifths, cycleGraph, pairIndicator, rotC5]; try norm_num)

/-- `[PROVED]` Concrete PSD witness on $C_5$: `ghostTwoFifths (cycleGraph 5)` satisfies
$3Q - J \succeq 0$ (because it is the exact uniform average of the 5 cyclic rotations of a proper
3-coloring of $C_5$). -/
theorem ghost_C5_psd_check : IsKmsPSD (ghostTwoFifths (cycleGraph 5)) := by
  intro w
  have hlin : kmsQuadForm (ghostTwoFifths (cycleGraph 5)) w =
      (1 / 5 : ℚ) * ∑ k : Fin 5, kmsQuadForm (pairIndicator (rotC5 k)) w := by
    unfold kmsQuadForm
    have hinner : ∀ u v : Fin 5,
        w u * w v * (3 * ghostTwoFifths (cycleGraph 5) u v - 1) =
          (1 / 5 : ℚ) * ∑ k : Fin 5, w u * w v * (3 * pairIndicator (rotC5 k) u v - 1) := by
      intro u v
      rw [ghost_C5_eq_avg]
      have hconst : (∑ _k : Fin 5, (w u * w v : ℚ)) = 5 * (w u * w v) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
      have hsum3 : (∑ k : Fin 5, w u * w v * (3 * pairIndicator (rotC5 k) u v)) =
          w u * w v * 3 * (∑ k : Fin 5, pairIndicator (rotC5 k) u v) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hsplit : (∑ k : Fin 5, w u * w v * (3 * pairIndicator (rotC5 k) u v - 1)) =
          (∑ k : Fin 5, w u * w v * (3 * pairIndicator (rotC5 k) u v)) -
          (∑ _k : Fin 5, w u * w v) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsplit, hsum3, hconst]
      ring
    calc (∑ u : Fin 5, ∑ v : Fin 5, w u * w v * (3 * ghostTwoFifths (cycleGraph 5) u v - 1))
        = ∑ u : Fin 5, ∑ v : Fin 5,
            (1 / 5 : ℚ) * ∑ k : Fin 5, w u * w v * (3 * pairIndicator (rotC5 k) u v - 1) := by
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hinner u v
      _ = (1 / 5 : ℚ) * ∑ u : Fin 5, ∑ v : Fin 5, ∑ k : Fin 5,
            w u * w v * (3 * pairIndicator (rotC5 k) u v - 1) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.mul_sum]
      _ = (1 / 5 : ℚ) * ∑ u : Fin 5, ∑ k : Fin 5, ∑ v : Fin 5,
            w u * w v * (3 * pairIndicator (rotC5 k) u v - 1) := by
              congr 1
              refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = (1 / 5 : ℚ) * ∑ k : Fin 5, ∑ u : Fin 5, ∑ v : Fin 5,
            w u * w v * (3 * pairIndicator (rotC5 k) u v - 1) := by
              congr 1
              exact Finset.sum_comm
  rw [hlin]
  have hnonneg : 0 ≤ ∑ k : Fin 5, kmsQuadForm (pairIndicator (rotC5 k)) w :=
    Finset.sum_nonneg fun k _ => pairIndicator_isKmsPSD (rotC5 k) w
  linarith

private lemma ghost_grotzsch_row_sum (u : Fin 11) :
    (∑ v : Fin 11, (3 * ghostTwoFifths (generalizedMyc 5 2) u v - 1)) =
      if u.val < 5 then -(4 / 5 : ℚ)
      else if u.val < 10 then (2 / 5 : ℚ)
      else -(2 : ℚ) := by
  classical
  have hval : ∀ u v : Fin 11,
      (3 * ghostTwoFifths (generalizedMyc 5 2) u v - 1) =
        if u = v then (2 : ℚ)
        else if (generalizedMyc 5 2).Adj u v then (-1 : ℚ)
        else (1 / 5 : ℚ) := by
    intro a b
    unfold ghostTwoFifths
    split_ifs <;> norm_num
  simp_rw [hval]
  fin_cases u <;> simp [Fin.sum_univ_succ, generalizedMyc, generalizedMycAdj] <;> norm_num

/-- `[PROVED]` Exact evaluation of the KMS quadratic form at the all-ones vector for the $q = 2/5$
ghost on the 11-vertex Grötzsch graph: $\mathbf{1}^{\mathsf T}(3Q - J)\mathbf{1} = -4 < 0$. -/
theorem ghost_grotzsch_allOnes_quadForm :
    kmsQuadForm (ghostTwoFifths (generalizedMyc 5 2)) (fun _ => 1) = -4 := by
  unfold kmsQuadForm
  have h1 : ∀ u : Fin 11,
      (∑ v : Fin 11, (1 : ℚ) * 1 * (3 * ghostTwoFifths (generalizedMyc 5 2) u v - 1)) =
        ∑ v : Fin 11, (3 * ghostTwoFifths (generalizedMyc 5 2) u v - 1) := by
    intro u
    refine Finset.sum_congr rfl fun v _ => by ring
  simp_rw [h1, ghost_grotzsch_row_sum]
  simp [Fin.sum_univ_succ]
  norm_num

/-- `[PROVED]` The $q = 2/5$ fractional ghost on the Grötzsch graph fails the KMS PSD condition
$3Q - J \succeq 0$. -/
theorem ghost_grotzsch_not_psd : ¬ IsKmsPSD (ghostTwoFifths (generalizedMyc 5 2)) := by
  intro hpsd
  have h := hpsd (fun _ => 1)
  rw [ghost_grotzsch_allOnes_quadForm] at h
  norm_num at h

/-- `[PROVED]` `[BARRIER]` The KMS PSD constraint $3Q - J \succeq 0$ strictly strengthens $A_0$:
the uniform $q = 2/5$ ghost on the Grötzsch graph is feasible for $A_0$ yet violates
$3Q - J \succeq 0$ (while on $C_5$, the $q = 2/5$ ghost satisfies both $A_0$ and $3Q - J \succeq 0$). -/
theorem psd_separates_fractional_ghost :
    (∃ q : Fin 11 → Fin 11 → ℚ, IsEquivLP_A0 (generalizedMyc 5 2) q ∧ ¬ IsKmsPSD q) ∧
    (IsEquivLP_A0 (cycleGraph 5) (ghostTwoFifths (cycleGraph 5)) ∧
      IsKmsPSD (ghostTwoFifths (cycleGraph 5))) := by
  refine ⟨⟨ghostTwoFifths (generalizedMyc 5 2), grotzsch_A0_feasible, ghost_grotzsch_not_psd⟩,
    ?_, ghost_C5_psd_check⟩
  refine triangleFree_A0_feasible_ghost ?_
  intro a b c hab hbc hac
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [cycleGraph] at hab hbc hac

end Part5

end ComplexityTheory.EquivariantColoringLP
