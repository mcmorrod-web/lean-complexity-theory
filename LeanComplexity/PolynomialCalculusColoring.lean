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

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic Proof Complexity for Graph 3-Colorability (`[PROVED]`, `[CONDITIONAL]`, `[BARRIER]`)

This module formalizes **Polynomial Calculus over $\mathbb{F}_3$** for graph 3-colorability,
connecting the 1-variable $\mathbb{F}_3$ encoding, Hajós calculus degree accounting, the
degree-preserving linear substitution transfer to the 0/1 Lauria–Nordström (2023) encoding
(closing the characteristic-3 gap flagged as open in OpenGoat `A-395` / `READING.md §5(d)`),
and the generalized Mycielskian non-3-colorable graph family $M_r(C_{2k+1})$.

## Structure & Epistemic Status

1. **Part 1 — 1-Variable $\mathbb{F}_3$ Polynomial Calculus & Soundness (`[PROVED]`):**
   - `Proper3Coloring`, `ThreeColorable`, `fieldAxiom1` ($x_v^3 - x_v$), `edgeAxiom1`
     ($(x_u - x_v)^2 - 1$), and degree-bounded `PC1Derives G D p`.
   - `pc1Derives_totalDegree_le`, `pc1Derives_mono_deg`, `pc1Derives_eval_zero`, `pc1_sound`,
     and consistency witness `pc1_K3_consistent`.

2. **Part 2 — $K_4$ Degree-3 Refutation & Hajós Calculus Degree Accounting (`[PROVED]`):**
   - `pc1_triangle_sum` (from any triangle $\{a, b, c\}$, derive $x_a + x_b + x_c$ at degree 3)
     and exact degree-3 refutation `pc1_K4_deg3 : PC1Derives (⊤ : SimpleGraph (Fin 4)) 3 1`.
   - Graph homomorphism invariance `pc1_map_hom` and `pc1_refutation_of_hom` (covering subgraph
     monotonicity and arbitrary non-adjacent vertex identification at $+0$ degree).
   - Hajós join `hajosJoin` and degree accounting `pc1_hajosJoin_degree_asym`
     ($\max(D_1 + 2, D_2)$) and `pc1_hajosJoin_degree` ($D + 2$), instantiated on the 7-vertex
     Moser spindle `moserSpindle_pc1_deg5`.

3. **Part 3 — OpenGoat `A-395 §5(d)` Linear Substitution Transfer (`[PROVED]`, `[CONDITIONAL]`,
   `[BARRIER]`):**
   - 0/1 Lauria–Nordström (2023) Polynomial Calculus over $\mathbb{F}_3$: `boolAxiom01`,
     `colorSumAxiom01`, `colorExclAxiom01`, `edgeAxiom01`, `PC01Derives`,
     `pc01Derives_totalDegree_le`, and `pc01_sound`.
   - Degree-1 $\mathbb{F}_3$-algebra homomorphism `subst1To01` ($x_v \mapsto y_{v,1} - y_{v,2}$),
     degree non-expansion `subst1To01_totalDegree_le`, axiom simulations
     `subst1To01_fieldAxiom1` (deg $\le 3$) and `subst1To01_edgeAxiom1` (deg $\le 2$), and the
     exact degree-preserving transfer `pc1_to_pc01_transfer` / `pc1_refutation_to_pc01`
     ($D \ge 3$).
   - `[CONDITIONAL]` barrier `no_fixed_degree_pc1_of_pc01_lb`: combining `pc1_refutation_to_pc01`
     with the literature theorem of Lauria–Nordström (2023, Theorem 3.7, linear $\Omega(n)$ degree
     lower bound for 0/1 PC over every field) rules out any fixed-degree $\mathbb{F}_3$ 1-variable
     PC refutation system for 3-colorability.

4. **Part 4 — Generalized Mycielskian Non-3-Colorability & 22-Vertex `A-395` Witness (`[PROVED]`):**
   - `generalizedMyc m r : SimpleGraph (Fin (r * m + 1))` and an elementary $\mathbb{Z}$-valued
     4-cycle winding-number proof of `generalizedMyc_not_threeColorable` for all odd cycles
     $m = 2k + 1$ ($k \ge 1$) and layer counts $r \ge 1$.
   - Exact 22-vertex, 42-edge `A-395` witness `a395Graph := generalizedMyc 7 3`
     (`a395Graph_not_threeColorable`, `a395Graph_edge_count`), which empirically defeats degree-4
     $\mathbb{F}_3$ Polynomial Calculus (rank-9,338 degree-4 certificate cited from OpenGoat
     `A-395`), together with the positive witness `cycle5_threeColorable`.

## Literature & Scope Notes

- All theorems in this file are completely machine-checked by the Lean 4 kernel with standard
  axioms only.
- Lauria–Nordström (2023) Theorem 3.7 (unconditional $\Omega(n)$ 0/1 PC degree lower bound) and
  the empirical rank-9,338 degree-4 non-refutability certificate for `generalizedMyc 7 3` are
  cited external results; the formal conditional barrier `no_fixed_degree_pc1_of_pc01_lb` takes
  the 0/1 PC lower bound as an explicit hypothesis.

## References

- M. Clegg, J. Edmonds, and R. Impagliazzo, *Using the Groebner basis algorithm to find proofs
  of unsatisfiability*, STOC 1996, pp. 174–183.
- G. Hajós, *Über eine Konstruktion nicht $n$-färbbarer Graphen*, Wiss. Z. Martin-Luther-Univ.
  Halle-Wittenberg Math.-Natur. Reihe 10 (1961), 116–117.
- M. Stiebitz, *Beiträge zur Theorie der färbungskritischen Graphen*, Habilitationsschrift,
  TH Ilmenau, 1985 (generalized Mycielskian chromatic number).
- M. Lauria and J. Nordström, *Graph colouring is hard on average for polynomial calculus and
  Nullstellensatz*, `arXiv:2306.00125v1`, 2023.
-/

@[expose] public section

namespace ComplexityTheory.PolynomialCalculusColoring

open MvPolynomial

/-! ## Private Algebraic Helpers -/

private lemma three_eq_zero {σ : Type*} : (3 : MvPolynomial σ (ZMod 3)) = 0 := by
  rw [← map_ofNat (MvPolynomial.C (R := ZMod 3) (σ := σ))]
  have h3 : (3 : ZMod 3) = 0 := by decide
  rw [h3, map_zero]

private lemma totalDegree_C_mul_le {σ : Type*} (c : ZMod 3) (p : MvPolynomial σ (ZMod 3)) :
    (C c * p).totalDegree ≤ p.totalDegree := by
  calc (C c * p).totalDegree
      ≤ (C c).totalDegree + p.totalDegree := totalDegree_mul _ _
    _ = p.totalDegree := by rw [totalDegree_C, zero_add]

private lemma totalDegree_neg_le {σ : Type*} (p : MvPolynomial σ (ZMod 3)) :
    (-p).totalDegree ≤ p.totalDegree := by
  have h : -p = C (-1 : ZMod 3) * p := by simp
  rw [h]
  exact totalDegree_C_mul_le (-1) p

private lemma totalDegree_sub_le {σ : Type*} (p q : MvPolynomial σ (ZMod 3)) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  calc (p + -q).totalDegree
      ≤ max p.totalDegree (-q).totalDegree := totalDegree_add _ _
    _ ≤ max p.totalDegree q.totalDegree := max_le_max_left _ (totalDegree_neg_le q)

private lemma totalDegree_X_le_one {σ : Type*} (v : σ) :
    (X v : MvPolynomial σ (ZMod 3)).totalDegree ≤ 1 := by
  rw [totalDegree_X]

private lemma totalDegree_X_mul_ge {σ : Type*} (v : σ) {p : MvPolynomial σ (ZMod 3)} (hp : p ≠ 0) :
    p.totalDegree + 1 ≤ (X v * p).totalDegree := by
  have hne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image p.support (fun s => s.sum fun _ e => e) hne
  have hdeg : p.totalDegree ≤ m.sum (fun _ e => e) := by
    unfold MvPolynomial.totalDegree
    exact Finset.sup_le fun s hs => hmax s hs
  have hcoeff : coeff (Finsupp.single v 1 + m) (X v * p) ≠ 0 := by
    rw [coeff_X_mul]
    exact MvPolynomial.mem_support_iff.mp hm
  have hmem : Finsupp.single v 1 + m ∈ (X v * p).support :=
    MvPolynomial.mem_support_iff.mpr hcoeff
  have hle := MvPolynomial.le_totalDegree hmem
  have hsum : (Finsupp.single v 1 + m).sum (fun _ e => e) = m.sum (fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl]
    omega
  omega

private lemma totalDegree_aeval_le_of_le_one {σ τ : Type*}
    (f : σ → MvPolynomial τ (ZMod 3)) (hf : ∀ i, (f i).totalDegree ≤ 1)
    (p : MvPolynomial σ (ZMod 3)) :
    (aeval f p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun d hd => ?_
  rw [aeval_monomial]
  have halg : algebraMap (ZMod 3) (MvPolynomial τ (ZMod 3)) (coeff d p) = C (coeff d p) := rfl
  rw [halg]
  refine (totalDegree_C_mul_le _ _).trans ?_
  unfold Finsupp.prod
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ d.support, (f i ^ d i).totalDegree
      ≤ ∑ i ∈ d.support, d i * (f i).totalDegree :=
        Finset.sum_le_sum fun i _ => totalDegree_pow (f i) (d i)
    _ ≤ ∑ i ∈ d.support, d i :=
        Finset.sum_le_sum fun i _ =>
          (Nat.mul_le_mul_left (d i) (hf i)).trans (by omega)
    _ = d.sum (fun _ e => e) := rfl
    _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hd

private lemma ring_char3_triangle {R : Type*} [CommRing R] (h3 : (3 : R) = 0) (a b c : R) :
    (b - c) * (((a - b) ^ 2 - 1) - ((a - c) ^ 2 - 1)) -
      (a + b + c) * ((b - c) ^ 2 - 1) = a + b + c := by
  calc (b - c) * (((a - b) ^ 2 - 1) - ((a - c) ^ 2 - 1)) -
        (a + b + c) * ((b - c) ^ 2 - 1)
      = (a + b + c) - 3 * (a * (b - c) ^ 2) := by ring
    _ = a + b + c := by rw [h3]; ring

private lemma ring_char3_hajos_prod {R : Type*} [CommRing R] (h3 : (3 : R) = 0) (a b c : R) :
    ((a - b) ^ 2 - 1) * ((b - c) ^ 2 - 1) +
      (a + b + c) * ((a ^ 3 - a) - (b ^ 3 - b)) =
    ((a - b) ^ 2 - 1) * ((a - c) ^ 2 - 1) := by
  calc ((a - b) ^ 2 - 1) * ((b - c) ^ 2 - 1) +
        (a + b + c) * ((a ^ 3 - a) - (b ^ 3 - b))
      = ((a - b) ^ 2 - 1) * ((a - c) ^ 2 - 1) +
        3 * (a * b * (a - b) * (a + b + c) + c * ((a - b) ^ 3 - (a - b))) := by ring
    _ = ((a - b) ^ 2 - 1) * ((a - c) ^ 2 - 1) := by rw [h3]; ring

private lemma ring_char3_field_subst {R : Type*} [CommRing R] (h3 : (3 : R) = 0) (a b : R) :
    (a + 1) * (a ^ 2 - a) - (b + 1) * (b ^ 2 - b) = (a - b) ^ 3 - (a - b) := by
  calc (a + 1) * (a ^ 2 - a) - (b + 1) * (b ^ 2 - b)
      = (a - b) ^ 3 - (a - b) + 3 * (a * b * (a - b)) := by ring
    _ = (a - b) ^ 3 - (a - b) := by rw [h3]; ring

private lemma ring_char3_edge_subst {R : Type*} [CommRing R] (h3 : (3 : R) = 0)
    (u0 u1 u2 v0 v1 v2 : R) :
    (u1 ^ 2 - u1) + (u2 ^ 2 - u2) + (v1 ^ 2 - v1) + (v2 ^ 2 - v2) +
      u1 * u2 + v1 * v2 - u0 * v0 - u1 * v1 - u2 * v2 +
      u0 * (v0 + v1 + v2 - 1) + v0 * (u0 + u1 + u2 - 1) -
      (u0 + u1 + u2 - 1) * (v0 + v1 + v2 - 1) =
    ((u1 - u2) - (v1 - v2)) ^ 2 - 1 := by
  calc (u1 ^ 2 - u1) + (u2 ^ 2 - u2) + (v1 ^ 2 - v1) + (v2 ^ 2 - v2) +
        u1 * u2 + v1 * v2 - u0 * v0 - u1 * v1 - u2 * v2 +
        u0 * (v0 + v1 + v2 - 1) + v0 * (u0 + u1 + u2 - 1) -
        (u0 + u1 + u2 - 1) * (v0 + v1 + v2 - 1)
      = ((u1 - u2) - (v1 - v2)) ^ 2 - 1 -
        3 * (u1 * v2 + u2 * v1 - u1 * u2 - v1 * v2) := by ring
    _ = ((u1 - u2) - (v1 - v2)) ^ 2 - 1 := by rw [h3]; ring

/-! ## Part 1: 1-Variable $\mathbb{F}_3$ Polynomial Calculus & Soundness (`[PROVED]`) -/

section Part1

/-- A proper 3-coloring of a finite simple graph `G` assigns elements of `ZMod 3` to vertices so
that adjacent vertices receive distinct colors. -/
def Proper3Coloring {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → ZMod 3) : Prop :=
  ∀ u v, G.Adj u v → c u ≠ c v

/-- `G` is 3-colorable if it has a proper 3-coloring. -/
def ThreeColorable {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ c, Proper3Coloring G c

/-- The 1-variable $\mathbb{F}_3$ field axiom $x_v^3 - x_v$ enforcing $x_v \in \mathbb{F}_3$. -/
noncomputable def fieldAxiom1 {n : ℕ} (v : Fin n) : MvPolynomial (Fin n) (ZMod 3) :=
  X v ^ 3 - X v

/-- The 1-variable $\mathbb{F}_3$ edge axiom $(x_u - x_v)^2 - 1$ enforcing $x_u \neq x_v$ over
$\mathbb{F}_3$ (since nonzero elements of $\mathbb{F}_3$ square to $1$). -/
noncomputable def edgeAxiom1 {n : ℕ} (u v : Fin n) : MvPolynomial (Fin n) (ZMod 3) :=
  (X u - X v) ^ 2 - 1

theorem edgeAxiom1_symm {n : ℕ} (u v : Fin n) : edgeAxiom1 u v = edgeAxiom1 v u := by
  unfold edgeAxiom1
  ring

theorem fieldAxiom1_totalDegree_le {n : ℕ} (v : Fin n) : (fieldAxiom1 v).totalDegree ≤ 3 := by
  unfold fieldAxiom1
  refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
  · calc (X v ^ 3 : MvPolynomial (Fin n) (ZMod 3)).totalDegree
        ≤ 3 * (X v : MvPolynomial (Fin n) (ZMod 3)).totalDegree := totalDegree_pow _ 3
      _ ≤ 3 := by rw [totalDegree_X]
  · exact (totalDegree_X_le_one v).trans (by omega)

theorem edgeAxiom1_totalDegree_le {n : ℕ} (u v : Fin n) : (edgeAxiom1 u v).totalDegree ≤ 2 := by
  unfold edgeAxiom1
  refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
  · calc ((X u - X v) ^ 2 : MvPolynomial (Fin n) (ZMod 3)).totalDegree
        ≤ 2 * (X u - X v : MvPolynomial (Fin n) (ZMod 3)).totalDegree := totalDegree_pow _ 2
      _ ≤ 2 * 1 := Nat.mul_le_mul_left 2
          ((totalDegree_sub_le _ _).trans (max_le (totalDegree_X_le_one u) (totalDegree_X_le_one v)))
      _ = 2 := by omega
  · rw [totalDegree_one]; omega

/-- Degree-$D$ 1-variable $\mathbb{F}_3$ Polynomial Calculus derivability for `G`. -/
inductive PC1Derives {n : ℕ} (G : SimpleGraph (Fin n)) (D : ℕ) :
    MvPolynomial (Fin n) (ZMod 3) → Prop where
  | edge {u v : Fin n} : G.Adj u v → 2 ≤ D → PC1Derives G D (edgeAxiom1 u v)
  | field (v : Fin n) : 3 ≤ D → PC1Derives G D (fieldAxiom1 v)
  | add {p q : MvPolynomial (Fin n) (ZMod 3)} :
      PC1Derives G D p → PC1Derives G D q → PC1Derives G D (p + q)
  | smul (c : ZMod 3) {p : MvPolynomial (Fin n) (ZMod 3)} :
      PC1Derives G D p → PC1Derives G D (C c * p)
  | mulX (v : Fin n) {p : MvPolynomial (Fin n) (ZMod 3)} :
      PC1Derives G D p → (X v * p).totalDegree ≤ D → PC1Derives G D (X v * p)

/-- `[PROVED]` Every polynomial derived in degree-$D$ 1-variable PC has total degree at most `D`. -/
theorem pc1Derives_totalDegree_le {n : ℕ} {G : SimpleGraph (Fin n)} {D : ℕ}
    {p : MvPolynomial (Fin n) (ZMod 3)} (h : PC1Derives G D p) :
    p.totalDegree ≤ D := by
  induction h with
  | edge _ hD => exact (edgeAxiom1_totalDegree_le _ _).trans hD
  | field v hD => exact (fieldAxiom1_totalDegree_le v).trans hD
  | add _ _ ihp ihq => exact (totalDegree_add _ _).trans (max_le ihp ihq)
  | smul c _ ih => exact (totalDegree_C_mul_le c _).trans ih
  | mulX _ _ hdeg _ => exact hdeg

/-- `[PROVED]` Degree monotonicity of 1-variable PC derivability. -/
theorem pc1Derives_mono_deg {n : ℕ} {G : SimpleGraph (Fin n)} {D₁ D₂ : ℕ}
    {p : MvPolynomial (Fin n) (ZMod 3)} (hle : D₁ ≤ D₂) (h : PC1Derives G D₁ p) :
    PC1Derives G D₂ p := by
  induction h with
  | edge hadj hD => exact .edge hadj (hD.trans hle)
  | field v hD => exact .field v (hD.trans hle)
  | add _ _ ihp ihq => exact .add ihp ihq
  | smul c _ ih => exact .smul c ih
  | mulX v _ hdeg ih => exact .mulX v ih (hdeg.trans hle)

/-- Every 1-variable PC derivation requires degree bound at least `2`. -/
theorem pc1Derives_two_le {n : ℕ} {G : SimpleGraph (Fin n)} {D : ℕ}
    {p : MvPolynomial (Fin n) (ZMod 3)} (h : PC1Derives G D p) : 2 ≤ D := by
  induction h with
  | edge _ hD => exact hD
  | field _ hD => omega
  | add _ _ ih _ => exact ih
  | smul _ _ ih => exact ih
  | mulX _ _ _ ih => exact ih

/-- Negation closure in 1-variable PC. -/
theorem pc1Derives_neg {n : ℕ} {G : SimpleGraph (Fin n)} {D : ℕ}
    {p : MvPolynomial (Fin n) (ZMod 3)} (hp : PC1Derives G D p) :
    PC1Derives G D (-p) := by
  have h : -p = C (-1 : ZMod 3) * p := by simp
  rw [h]
  exact .smul (-1) hp

/-- Subtraction closure in 1-variable PC. -/
theorem pc1Derives_sub {n : ℕ} {G : SimpleGraph (Fin n)} {D : ℕ}
    {p q : MvPolynomial (Fin n) (ZMod 3)}
    (hp : PC1Derives G D p) (hq : PC1Derives G D q) :
    PC1Derives G D (p - q) := by
  rw [sub_eq_add_neg]
  exact .add hp (pc1Derives_neg hq)

private lemma pc1Derives_monomial_mul {n : ℕ} {G : SimpleGraph (Fin n)} {D : ℕ}
    (d : Fin n →₀ ℕ) {p : MvPolynomial (Fin n) (ZMod 3)}
    (hp : PC1Derives G D p)
    (hdeg : d.sum (fun _ e => e) + p.totalDegree ≤ D) :
    PC1Derives G D (monomial d 1 * p) := by
  induction d using Finsupp.induction with
  | zero =>
    simpa [MvPolynomial.monomial_zero'] using hp
  | single_add v k d hv hk ih =>
    have hsum : (Finsupp.single v k + d).sum (fun _ e => e) =
        k + d.sum (fun _ e => e) := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl]
    rw [hsum] at hdeg
    have ih' : PC1Derives G D (monomial d 1 * p) := ih (by omega)
    have hpow : ∀ j : ℕ, j ≤ k → PC1Derives G D (X v ^ j * (monomial d 1 * p)) := by
      intro j hj
      induction j with
      | zero => simpa using ih'
      | succ j ihj =>
        have hstep : X v ^ (j + 1) * (monomial d 1 * p) =
            X v * (X v ^ j * (monomial d 1 * p)) := by ring
        rw [hstep]
        refine .mulX v (ihj (by omega)) ?_
        calc (X v * (X v ^ j * (monomial d 1 * p))).totalDegree
            ≤ (X v : MvPolynomial (Fin n) (ZMod 3)).totalDegree +
                (X v ^ j * (monomial d 1 * p)).totalDegree :=
              totalDegree_mul _ _
          _ ≤ 1 + ((X v ^ j : MvPolynomial (Fin n) (ZMod 3)).totalDegree +
                (monomial d (1 : ZMod 3) * p).totalDegree) :=
              Nat.add_le_add (totalDegree_X_le_one v) (totalDegree_mul _ _)
          _ ≤ 1 + (j * (X v : MvPolynomial (Fin n) (ZMod 3)).totalDegree +
                ((monomial d (1 : ZMod 3)).totalDegree + p.totalDegree)) :=
              Nat.add_le_add_left
                (Nat.add_le_add (totalDegree_pow (X v : MvPolynomial (Fin n) (ZMod 3)) j)
                  (totalDegree_mul (monomial d (1 : ZMod 3)) p)) 1
          _ ≤ 1 + (j * 1 + (d.sum (fun _ e => e) + p.totalDegree)) := by
              refine Nat.add_le_add_left (Nat.add_le_add ?_ (Nat.add_le_add_right ?_ _)) 1
              · rw [totalDegree_X]
              · exact totalDegree_monomial_le d (1 : ZMod 3)
          _ ≤ D := by omega
    have hmon : monomial (Finsupp.single v k + d) (1 : ZMod 3) * p =
        X v ^ k * (monomial d 1 * p) := by
      rw [← mul_assoc]
      congr 1
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one]
    rw [hmon]
    exact hpow k le_rfl

/-- Left multiplication by any polynomial `q` whose degree sum with `p` stays within `D`. -/
theorem pc1Derives_mul_left {n : ℕ} {G : SimpleGraph (Fin n)} {D : ℕ}
    (q : MvPolynomial (Fin n) (ZMod 3)) {p : MvPolynomial (Fin n) (ZMod 3)}
    (hp : PC1Derives G D p)
    (hdeg : q.totalDegree + p.totalDegree ≤ D) :
    PC1Derives G D (q * p) := by
  by_cases hq : q = 0
  · subst hq
    have h0 : (0 : MvPolynomial (Fin n) (ZMod 3)) * p = C (0 : ZMod 3) * p := by simp
    rw [h0]
    exact .smul 0 hp
  · have hne : q.support.Nonempty := MvPolynomial.support_nonempty.mpr hq
    have hdecomp : q * p = ∑ d ∈ q.support, C (coeff d q) * (monomial d 1 * p) := by
      conv_lhs => rw [q.as_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← mul_assoc, MvPolynomial.C_mul_monomial, mul_one]
    rw [hdecomp]
    have hterm : ∀ d ∈ q.support, PC1Derives G D (C (coeff d q) * (monomial d 1 * p)) := by
      intro d hd
      have hdle : d.sum (fun _ e => e) ≤ q.totalDegree := MvPolynomial.le_totalDegree hd
      exact .smul (coeff d q) (pc1Derives_monomial_mul d hp (by omega))
    clear hdecomp hq hdeg
    generalize q.support = s at hne hterm ⊢
    induction hne using Finset.Nonempty.cons_induction with
    | singleton d =>
      rw [Finset.sum_singleton]
      exact hterm d (Finset.mem_singleton_self d)
    | cons d s hds hs ih =>
      rw [Finset.sum_cons]
      exact .add (hterm d (Finset.mem_cons_self d s))
        (ih (fun x hx => hterm x (Finset.mem_cons_of_mem hx)))

private lemma zmod3_pow3_sub (a : ZMod 3) : a ^ 3 - a = 0 := by
  revert a; decide

private lemma zmod3_sub_sq_sub_one {a b : ZMod 3} (h : a ≠ b) : (a - b) ^ 2 - 1 = 0 := by
  revert a b h; decide

/-- `[PROVED]` Every 1-variable PC-derivable polynomial vanishes on every proper 3-coloring. -/
theorem pc1Derives_eval_zero {n : ℕ} {G : SimpleGraph (Fin n)} {D : ℕ}
    {c : Fin n → ZMod 3} {p : MvPolynomial (Fin n) (ZMod 3)}
    (hc : Proper3Coloring G c) (hp : PC1Derives G D p) :
    eval c p = 0 := by
  induction hp with
  | edge hadj _ =>
    unfold edgeAxiom1
    simp only [map_sub, map_pow, eval_X, map_one]
    exact zmod3_sub_sq_sub_one (hc _ _ hadj)
  | field v _ =>
    unfold fieldAxiom1
    simp only [map_sub, map_pow, eval_X]
    exact zmod3_pow3_sub (c v)
  | add _ _ ihp ihq =>
    rw [map_add, ihp, ihq, add_zero]
  | smul a _ ih =>
    rw [map_mul, eval_C, ih, mul_zero]
  | mulX v _ _ ih =>
    rw [map_mul, eval_X, ih, mul_zero]

/-- `[PROVED]` Soundness of 1-variable $\mathbb{F}_3$ Polynomial Calculus: deriving `1` certifies
that `G` is not 3-colorable. -/
theorem pc1_sound {n : ℕ} {G : SimpleGraph (Fin n)} {D : ℕ}
    (h : PC1Derives G D 1) : ¬ ThreeColorable G := by
  rintro ⟨c, hc⟩
  have h0 := pc1Derives_eval_zero hc h
  rw [map_one] at h0
  exact one_ne_zero h0

/-- `[PROVED]` Expressivity witness: $K_3$ is 3-colorable. -/
theorem K3_threeColorable : ThreeColorable (⊤ : SimpleGraph (Fin 3)) := by
  refine ⟨fun i => (i.val : ZMod 3), fun u v huv => ?_⟩
  have hne : u ≠ v := huv
  revert u v hne; decide

/-- `[PROVED]` Consistency witness: 1-variable $\mathbb{F}_3$ Polynomial Calculus cannot refute
$K_3$ at any degree `D`. -/
theorem pc1_K3_consistent (D : ℕ) : ¬ PC1Derives (⊤ : SimpleGraph (Fin 3)) D 1 :=
  fun h => pc1_sound h K3_threeColorable

end Part1

/-! ## Part 2: $K_4$ Degree-3 Refutation & Hajós Calculus Degree Accounting (`[PROVED]`) -/

section Part2

/-- `[PROVED]` Triangle sum rule over $\mathbb{F}_3$: from any triangle $\{a, b, c\}$ in `G`,
degree-3 1-variable PC derives the linear constraint $x_a + x_b + x_c$. -/
theorem pc1_triangle_sum {n : ℕ} {G : SimpleGraph (Fin n)} {D : ℕ} {a b c : Fin n}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) (hD : 3 ≤ D) :
    PC1Derives G D (X a + X b + X c) := by
  have hEab : PC1Derives G D (edgeAxiom1 a b) := .edge hab (by omega)
  have hEac : PC1Derives G D (edgeAxiom1 a c) := .edge hac (by omega)
  have hEbc : PC1Derives G D (edgeAxiom1 b c) := .edge hbc (by omega)
  have hdiff : PC1Derives G D (edgeAxiom1 a b - edgeAxiom1 a c) := pc1Derives_sub hEab hEac
  have hdeg_diff : (edgeAxiom1 a b - edgeAxiom1 a c).totalDegree ≤ 2 :=
    (totalDegree_sub_le _ _).trans
      (max_le (edgeAxiom1_totalDegree_le a b) (edgeAxiom1_totalDegree_le a c))
  have hdeg_bc_lin : (X b - X c : MvPolynomial (Fin n) (ZMod 3)).totalDegree ≤ 1 :=
    (totalDegree_sub_le _ _).trans (max_le (totalDegree_X_le_one b) (totalDegree_X_le_one c))
  have hdeg_sum_lin : (X a + X b + X c : MvPolynomial (Fin n) (ZMod 3)).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (max_le
      ((totalDegree_add _ _).trans (max_le (totalDegree_X_le_one a) (totalDegree_X_le_one b)))
      (totalDegree_X_le_one c))
  have hterm1 : PC1Derives G D ((X b - X c) * (edgeAxiom1 a b - edgeAxiom1 a c)) :=
    pc1Derives_mul_left (X b - X c) hdiff (by omega)
  have hterm2 : PC1Derives G D ((X a + X b + X c) * edgeAxiom1 b c) :=
    pc1Derives_mul_left (X a + X b + X c) hEbc
      (by have := edgeAxiom1_totalDegree_le b c; omega)
  have hcomb := pc1Derives_sub hterm1 hterm2
  have hid : (X b - X c) * (edgeAxiom1 a b - edgeAxiom1 a c) -
      (X a + X b + X c) * edgeAxiom1 b c = X a + X b + X c := by
    unfold edgeAxiom1
    exact ring_char3_triangle three_eq_zero (X a) (X b) (X c)
  rwa [hid] at hcomb

/-- `[PROVED]` Exact degree-3 1-variable $\mathbb{F}_3$ Polynomial Calculus refutation of $K_4$. -/
theorem pc1_K4_deg3 : PC1Derives (⊤ : SimpleGraph (Fin 4)) 3 1 := by
  have h012 : PC1Derives (⊤ : SimpleGraph (Fin 4)) 3 (X 0 + X 1 + X 2) :=
    pc1_triangle_sum (by decide) (by decide) (by decide) le_rfl
  have h013 : PC1Derives (⊤ : SimpleGraph (Fin 4)) 3 (X 0 + X 1 + X 3) :=
    pc1_triangle_sum (by decide) (by decide) (by decide) le_rfl
  have hlin : PC1Derives (⊤ : SimpleGraph (Fin 4)) 3 (X 2 - X 3) := by
    have h := pc1Derives_sub h012 h013
    have heq : (X 0 + X 1 + X 2 : MvPolynomial (Fin 4) (ZMod 3)) - (X 0 + X 1 + X 3) =
        X 2 - X 3 := by ring
    rwa [heq] at h
  have hdeg_lin : (X 2 - X 3 : MvPolynomial (Fin 4) (ZMod 3)).totalDegree ≤ 1 :=
    (totalDegree_sub_le _ _).trans (max_le (totalDegree_X_le_one 2) (totalDegree_X_le_one 3))
  have hsq : PC1Derives (⊤ : SimpleGraph (Fin 4)) 3 ((X 2 - X 3) * (X 2 - X 3)) :=
    pc1Derives_mul_left (X 2 - X 3) hlin (by omega)
  have hE23 : PC1Derives (⊤ : SimpleGraph (Fin 4)) 3 (edgeAxiom1 2 3) :=
    .edge (by decide) (by omega)
  have h1 := pc1Derives_sub hsq hE23
  have hid : (X 2 - X 3 : MvPolynomial (Fin 4) (ZMod 3)) * (X 2 - X 3) - edgeAxiom1 2 3 = 1 := by
    unfold edgeAxiom1
    ring
  rwa [hid] at h1

/-- `[PROVED]` Graph homomorphism invariance of 1-variable $\mathbb{F}_3$ Polynomial Calculus:
any homomorphism `f : G →g H` transports degree-$D$ derivations at $+0$ degree overhead. This
simultaneously captures subgraph monotonicity and non-adjacent vertex identification. -/
theorem pc1_map_hom {m n : ℕ} {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)} {D : ℕ}
    (f : G →g H) {p : MvPolynomial (Fin m) (ZMod 3)} (hp : PC1Derives G D p) :
    PC1Derives H D (rename f p) := by
  induction hp with
  | @edge u v hadj hD =>
    have hren : rename f (edgeAxiom1 u v) = edgeAxiom1 (f u) (f v) := by
      unfold edgeAxiom1
      simp only [map_sub, map_pow, rename_X, map_one]
    rw [hren]
    exact .edge (f.map_rel hadj) hD
  | field v hD =>
    have hren : rename f (fieldAxiom1 v) = fieldAxiom1 (f v) := by
      unfold fieldAxiom1
      simp only [map_sub, map_pow, rename_X]
    rw [hren]
    exact .field (f v) hD
  | add _ _ ihp ihq =>
    rw [map_add]
    exact .add ihp ihq
  | smul c _ ih =>
    rw [map_mul, rename_C]
    exact .smul c ih
  | @mulX v q _ hdeg ih =>
    rw [map_mul, rename_X]
    refine .mulX (f v) ih ?_
    have hle := totalDegree_rename_le f (X v * q)
    rw [map_mul, rename_X] at hle
    exact hle.trans hdeg

/-- `[PROVED]` Refutation transport along any graph homomorphism at $+0$ degree. -/
theorem pc1_refutation_of_hom {m n : ℕ} {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)} {D : ℕ}
    (f : G →g H) (h : PC1Derives G D 1) : PC1Derives H D 1 := by
  have h1 := pc1_map_hom f h
  rwa [map_one] at h1

/-- Vertex embedding of the second factor `G₂` into the Hajós join on `Fin (n₁ + n₂)`, sending
the distinguished vertex `u₂` to `Fin.castAdd n₂ u₁` (identifying `u₁` with `u₂`) and all other
vertices of `G₂` injectively into the upper block `Fin.natAdd n₁`. -/
def hajosMap2 {n₁ n₂ : ℕ} (u₁ : Fin n₁) (u₂ : Fin (n₂ + 1)) (w : Fin (n₂ + 1)) :
    Fin (n₁ + n₂) :=
  if h : w.val < u₂.val then
    Fin.natAdd n₁ ⟨w.val, by omega⟩
  else if h' : w = u₂ then
    Fin.castAdd n₂ u₁
  else
    Fin.natAdd n₁ ⟨w.val - 1, by
      have hw : w.val < n₂ + 1 := w.isLt
      have hne : w.val ≠ u₂.val := fun heq => h' (Fin.ext heq)
      omega⟩

theorem hajosMap2_self {n₁ n₂ : ℕ} (u₁ : Fin n₁) (u₂ : Fin (n₂ + 1)) :
    hajosMap2 u₁ u₂ u₂ = Fin.castAdd n₂ u₁ := by
  unfold hajosMap2
  simp

theorem hajosMap2_ne_castAdd {n₁ n₂ : ℕ} (u₁ : Fin n₁) (u₂ w : Fin (n₂ + 1))
    (hw : w ≠ u₂) (x : Fin n₁) :
    hajosMap2 u₁ u₂ w ≠ Fin.castAdd n₂ x := by
  unfold hajosMap2
  split_ifs with h1
  · intro heq
    have := congrArg Fin.val heq
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    omega
  · intro heq
    have := congrArg Fin.val heq
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    omega

theorem hajosMap2_injective {n₁ n₂ : ℕ} (u₁ : Fin n₁) (u₂ : Fin (n₂ + 1)) :
    Function.Injective (hajosMap2 u₁ u₂) := by
  intro w₁ w₂ heq
  by_cases h1 : w₁ = u₂
  · rw [h1] at heq ⊢
    by_cases h2 : w₂ = u₂
    · exact h2.symm
    · rw [hajosMap2_self] at heq
      exact absurd heq.symm (hajosMap2_ne_castAdd u₁ u₂ w₂ h2 u₁)
  · by_cases h2 : w₂ = u₂
    · rw [h2] at heq
      rw [hajosMap2_self] at heq
      exact absurd heq (hajosMap2_ne_castAdd u₁ u₂ w₁ h1 u₁)
    · unfold hajosMap2 at heq
      split_ifs at heq with ha hb hc
      · have hv := congrArg Fin.val heq
        simp only [Fin.val_natAdd] at hv
        exact Fin.ext (by omega)
      · have hv := congrArg Fin.val heq
        simp only [Fin.val_natAdd] at hv
        have : w₂.val ≠ u₂.val := fun h => h2 (Fin.ext h)
        omega
      · have hv := congrArg Fin.val heq
        simp only [Fin.val_natAdd] at hv
        have : w₁.val ≠ u₂.val := fun h => h1 (Fin.ext h)
        omega
      · have hv := congrArg Fin.val heq
        simp only [Fin.val_natAdd] at hv
        have : w₁.val ≠ u₂.val := fun h => h1 (Fin.ext h)
        have : w₂.val ≠ u₂.val := fun h => h2 (Fin.ext h)
        exact Fin.ext (by omega)

/-- The **Hajós join** of `G₁` on `Fin n₁` (distinguished edge `(u₁, v₁)`) and `G₂` on
`Fin (n₂ + 1)` (distinguished edge `(u₂, v₂)`): identifies `u₁` with `u₂`, deletes `(u₁, v₁)`
and `(u₂, v₂)`, and adds the bridge edge `(v₁, v₂)`. -/
def hajosJoin {n₁ n₂ : ℕ} (G₁ : SimpleGraph (Fin n₁)) (G₂ : SimpleGraph (Fin (n₂ + 1)))
    (u₁ v₁ : Fin n₁) (u₂ v₂ : Fin (n₂ + 1)) : SimpleGraph (Fin (n₁ + n₂)) where
  Adj a b :=
    (∃ x y : Fin n₁, G₁.Adj x y ∧ ¬((x = u₁ ∧ y = v₁) ∨ (x = v₁ ∧ y = u₁)) ∧
      a = Fin.castAdd n₂ x ∧ b = Fin.castAdd n₂ y) ∨
    (∃ x y : Fin (n₂ + 1), G₂.Adj x y ∧ ¬((x = u₂ ∧ y = v₂) ∨ (x = v₂ ∧ y = u₂)) ∧
      a = hajosMap2 u₁ u₂ x ∧ b = hajosMap2 u₁ u₂ y) ∨
    (v₂ ≠ u₂ ∧
      ((a = Fin.castAdd n₂ v₁ ∧ b = hajosMap2 u₁ u₂ v₂) ∨
       (a = hajosMap2 u₁ u₂ v₂ ∧ b = Fin.castAdd n₂ v₁)))
  symm := ⟨by
    rintro a b (⟨x, y, hxy, hne, rfl, rfl⟩ | ⟨x, y, hxy, hne, rfl, rfl⟩ | ⟨hne, h⟩)
    · exact Or.inl ⟨y, x, hxy.symm,
        fun h => hne (h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)),
        rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨y, x, hxy.symm,
        fun h => hne (h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)),
        rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨hne,
        h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩)⟩
  loopless := ⟨by
    rintro a (⟨x, y, hxy, _, ha, hb⟩ | ⟨x, y, hxy, _, ha, hb⟩ | ⟨hne, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩)
    · have : x = y := Fin.castAdd_injective n₁ n₂ (ha.symm.trans hb)
      exact G₁.ne_of_adj hxy this
    · have : x = y := hajosMap2_injective u₁ u₂ (ha.symm.trans hb)
      exact G₂.ne_of_adj hxy this
    · exact hajosMap2_ne_castAdd u₁ u₂ v₂ hne v₁ (hb.symm.trans ha)
    · exact hajosMap2_ne_castAdd u₁ u₂ v₂ hne v₁ (ha.symm.trans hb)⟩

/-- Key characteristic-3 identity underlying Hajós join degree accounting:
$E_{ab} E_{ac} = E_{ab} E_{bc} + (a + b + c)(F_a - F_b)$ in $\mathbb{F}_3[a, b, c]$. -/
private lemma pc1_hajos_edge_product {n : ℕ} {G : SimpleGraph (Fin n)} {D : ℕ}
    {a b c : Fin n} (hbc : G.Adj b c) (hD : 4 ≤ D) :
    PC1Derives G D (edgeAxiom1 a b * edgeAxiom1 a c) := by
  have hEbc : PC1Derives G D (edgeAxiom1 b c) := .edge hbc (by omega)
  have hFa : PC1Derives G D (fieldAxiom1 a) := .field a (by omega)
  have hFb : PC1Derives G D (fieldAxiom1 b) := .field b (by omega)
  have hFdiff : PC1Derives G D (fieldAxiom1 a - fieldAxiom1 b) := pc1Derives_sub hFa hFb
  have hdeg_Fdiff : (fieldAxiom1 a - fieldAxiom1 b).totalDegree ≤ 3 :=
    (totalDegree_sub_le _ _).trans (max_le (fieldAxiom1_totalDegree_le a) (fieldAxiom1_totalDegree_le b))
  have hdeg_sum : (X a + X b + X c : MvPolynomial (Fin n) (ZMod 3)).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (max_le
      ((totalDegree_add _ _).trans (max_le (totalDegree_X_le_one a) (totalDegree_X_le_one b)))
      (totalDegree_X_le_one c))
  have hterm1 : PC1Derives G D (edgeAxiom1 a b * edgeAxiom1 b c) :=
    pc1Derives_mul_left (edgeAxiom1 a b) hEbc
      (by have := edgeAxiom1_totalDegree_le a b; have := edgeAxiom1_totalDegree_le b c; omega)
  have hterm2 : PC1Derives G D ((X a + X b + X c) * (fieldAxiom1 a - fieldAxiom1 b)) :=
    pc1Derives_mul_left (X a + X b + X c) hFdiff (by omega)
  have hcomb := PC1Derives.add hterm1 hterm2
  have hid : edgeAxiom1 a b * edgeAxiom1 b c +
      (X a + X b + X c) * (fieldAxiom1 a - fieldAxiom1 b) =
      edgeAxiom1 a b * edgeAxiom1 a c := by
    unfold edgeAxiom1 fieldAxiom1
    exact ring_char3_hajos_prod three_eq_zero (X a) (X b) (X c)
  rwa [hid] at hcomb

private lemma pc1_hajos_lift1 {n₁ n₂ : ℕ}
    {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin (n₂ + 1))}
    {u₁ v₁ : Fin n₁} {u₂ v₂ : Fin (n₂ + 1)} (h₂ : G₂.Adj u₂ v₂) {D₁ : ℕ}
    {p : MvPolynomial (Fin n₁) (ZMod 3)} (hp : PC1Derives G₁ D₁ p) :
    PC1Derives (hajosJoin G₁ G₂ u₁ v₁ u₂ v₂) (D₁ + 2)
      (edgeAxiom1 (Fin.castAdd n₂ u₁) (hajosMap2 u₁ u₂ v₂) * rename (Fin.castAdd n₂) p) := by
  set H := hajosJoin G₁ G₂ u₁ v₁ u₂ v₂
  set u := Fin.castAdd n₂ u₁
  set v₁' := Fin.castAdd n₂ v₁
  set v₂' := hajosMap2 u₁ u₂ v₂
  have hv₂_ne : v₂ ≠ u₂ := (G₂.ne_of_adj h₂).symm
  have hbridge : H.Adj v₁' v₂' := Or.inr (Or.inr ⟨hv₂_ne, Or.inl ⟨rfl, rfl⟩⟩)
  induction hp with
  | @edge x y hxy hD =>
    have hren : rename (Fin.castAdd n₂) (edgeAxiom1 x y) =
        edgeAxiom1 (Fin.castAdd n₂ x) (Fin.castAdd n₂ y) := by
      unfold edgeAxiom1; simp only [map_sub, map_pow, rename_X, map_one]
    rw [hren]
    by_cases hdel : (x = u₁ ∧ y = v₁) ∨ (x = v₁ ∧ y = u₁)
    · have heq : edgeAxiom1 (Fin.castAdd n₂ x) (Fin.castAdd n₂ y) = edgeAxiom1 u v₁' := by
        rcases hdel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact edgeAxiom1_symm v₁' u
      rw [heq, mul_comm]
      exact pc1_hajos_edge_product hbridge (by omega)
    · have hadj : H.Adj (Fin.castAdd n₂ x) (Fin.castAdd n₂ y) :=
        Or.inl ⟨x, y, hxy, hdel, rfl, rfl⟩
      exact pc1Derives_mul_left (edgeAxiom1 u v₂') (.edge hadj (by omega))
        (by have := edgeAxiom1_totalDegree_le u v₂'
            have := edgeAxiom1_totalDegree_le (Fin.castAdd n₂ x) (Fin.castAdd n₂ y); omega)
  | field v hD =>
    have hren : rename (Fin.castAdd n₂) (fieldAxiom1 v) = fieldAxiom1 (Fin.castAdd n₂ v) := by
      unfold fieldAxiom1; simp only [map_sub, map_pow, rename_X]
    rw [hren]
    exact pc1Derives_mul_left (edgeAxiom1 u v₂') (.field (Fin.castAdd n₂ v) (by omega))
      (by have := edgeAxiom1_totalDegree_le u v₂'
          have := fieldAxiom1_totalDegree_le (Fin.castAdd n₂ v); omega)
  | add _ _ ihp ihq =>
    rw [map_add, mul_add]
    exact .add ihp ihq
  | smul c _ ih =>
    rw [map_mul, rename_C, mul_left_comm]
    exact .smul c ih
  | @mulX v q _ hdeg ih =>
    rw [map_mul, rename_X, mul_left_comm]
    refine .mulX (Fin.castAdd n₂ v) ih ?_
    have hren_le : (X (Fin.castAdd n₂ v) * rename (Fin.castAdd n₂) q).totalDegree ≤ D₁ := by
      have hle := totalDegree_rename_le (Fin.castAdd n₂) (X v * q)
      rw [map_mul, rename_X] at hle
      exact hle.trans hdeg
    calc (X (Fin.castAdd n₂ v) * (edgeAxiom1 u v₂' * rename (Fin.castAdd n₂) q)).totalDegree
        = (edgeAxiom1 u v₂' * (X (Fin.castAdd n₂ v) * rename (Fin.castAdd n₂) q)).totalDegree := by
            rw [mul_left_comm]
      _ ≤ (edgeAxiom1 u v₂').totalDegree +
            (X (Fin.castAdd n₂ v) * rename (Fin.castAdd n₂) q).totalDegree :=
            totalDegree_mul _ _
      _ ≤ D₁ + 2 := by
            have := edgeAxiom1_totalDegree_le u v₂'
            omega

private lemma pc1_hajos_lift2 {n₁ n₂ : ℕ}
    {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin (n₂ + 1))}
    {u₁ v₁ : Fin n₁} {u₂ v₂ : Fin (n₂ + 1)} {D D₂ : ℕ}
    (hD₂ : D₂ ≤ D)
    (hEdge : PC1Derives (hajosJoin G₁ G₂ u₁ v₁ u₂ v₂) D
      (edgeAxiom1 (Fin.castAdd n₂ u₁) (hajosMap2 u₁ u₂ v₂)))
    {p : MvPolynomial (Fin (n₂ + 1)) (ZMod 3)} (hp : PC1Derives G₂ D₂ p) :
    PC1Derives (hajosJoin G₁ G₂ u₁ v₁ u₂ v₂) D (rename (hajosMap2 u₁ u₂) p) := by
  set H := hajosJoin G₁ G₂ u₁ v₁ u₂ v₂
  induction hp with
  | @edge x y hxy hD =>
    have hren : rename (hajosMap2 u₁ u₂) (edgeAxiom1 x y) =
        edgeAxiom1 (hajosMap2 u₁ u₂ x) (hajosMap2 u₁ u₂ y) := by
      unfold edgeAxiom1; simp only [map_sub, map_pow, rename_X, map_one]
    rw [hren]
    by_cases hdel : (x = u₂ ∧ y = v₂) ∨ (x = v₂ ∧ y = u₂)
    · rcases hdel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rwa [hajosMap2_self]
      · rw [edgeAxiom1_symm, hajosMap2_self]
        exact hEdge
    · have hadj : H.Adj (hajosMap2 u₁ u₂ x) (hajosMap2 u₁ u₂ y) :=
        Or.inr (Or.inl ⟨x, y, hxy, hdel, rfl, rfl⟩)
      exact .edge hadj (hD.trans hD₂)
  | field v hD =>
    have hren : rename (hajosMap2 u₁ u₂) (fieldAxiom1 v) = fieldAxiom1 (hajosMap2 u₁ u₂ v) := by
      unfold fieldAxiom1; simp only [map_sub, map_pow, rename_X]
    rw [hren]
    exact .field (hajosMap2 u₁ u₂ v) (hD.trans hD₂)
  | add _ _ ihp ihq =>
    rw [map_add]
    exact .add ihp ihq
  | smul c _ ih =>
    rw [map_mul, rename_C]
    exact .smul c ih
  | @mulX v q _ hdeg ih =>
    rw [map_mul, rename_X]
    refine .mulX (hajosMap2 u₁ u₂ v) ih ?_
    have hle := totalDegree_rename_le (hajosMap2 u₁ u₂) (X v * q)
    rw [map_mul, rename_X] at hle
    exact (hle.trans hdeg).trans hD₂

/-- `[PROVED]` Asymmetric Hajós join degree accounting in 1-variable $\mathbb{F}_3$ PC:
joining a degree-$D_1$ refutation of `G₁` with a degree-$D_2$ refutation of `G₂` yields a
degree-$\max(D_1 + 2, D_2)$ refutation of `hajosJoin G₁ G₂ u₁ v₁ u₂ v₂`. -/
theorem pc1_hajosJoin_degree_asym {n₁ n₂ : ℕ}
    {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin (n₂ + 1))}
    {u₁ v₁ : Fin n₁} {u₂ v₂ : Fin (n₂ + 1)} {D₁ D₂ : ℕ}
    (h₂ : G₂.Adj u₂ v₂)
    (h1 : PC1Derives G₁ D₁ 1) (h2 : PC1Derives G₂ D₂ 1) :
    PC1Derives (hajosJoin G₁ G₂ u₁ v₁ u₂ v₂) (max (D₁ + 2) D₂) 1 := by
  have hEdge : PC1Derives (hajosJoin G₁ G₂ u₁ v₁ u₂ v₂) (D₁ + 2)
      (edgeAxiom1 (Fin.castAdd n₂ u₁) (hajosMap2 u₁ u₂ v₂)) := by
    have h := pc1_hajos_lift1 (u₁ := u₁) (v₁ := v₁) h₂ h1
    rwa [map_one, mul_one] at h
  have hEdge' := pc1Derives_mono_deg (le_max_left (D₁ + 2) D₂) hEdge
  have hfinal := pc1_hajos_lift2 (le_max_right (D₁ + 2) D₂) hEdge' h2
  rwa [map_one] at hfinal

/-- `[PROVED]` Symmetric Hajós join degree accounting: joining two degree-$D$ refutations yields
a degree-$(D + 2)$ refutation of their Hajós join. -/
theorem pc1_hajosJoin_degree {n₁ n₂ : ℕ}
    {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin (n₂ + 1))}
    {u₁ v₁ : Fin n₁} {u₂ v₂ : Fin (n₂ + 1)} {D : ℕ}
    (h₂ : G₂.Adj u₂ v₂)
    (h1 : PC1Derives G₁ D 1) (h2 : PC1Derives G₂ D 1) :
    PC1Derives (hajosJoin G₁ G₂ u₁ v₁ u₂ v₂) (D + 2) 1 := by
  have h := pc1_hajosJoin_degree_asym (u₁ := u₁) (v₁ := v₁) h₂ h1 h2
  rwa [Nat.max_eq_left (by omega)] at h

/-- The 7-vertex Moser spindle, obtained as the Hajós join of two copies of $K_4$. -/
def moserSpindle : SimpleGraph (Fin 7) :=
  hajosJoin (⊤ : SimpleGraph (Fin 4)) (⊤ : SimpleGraph (Fin 4)) 0 1 0 1

/-- `[PROVED]` Degree-5 1-variable $\mathbb{F}_3$ PC refutation of the Moser spindle via
`pc1_hajosJoin_degree` and `pc1_K4_deg3`. -/
theorem moserSpindle_pc1_deg5 : PC1Derives moserSpindle 5 1 :=
  pc1_hajosJoin_degree (by decide) pc1_K4_deg3 pc1_K4_deg3

/-- `[PROVED]` Non-3-colorability of the 7-vertex Moser spindle via PC soundness. -/
theorem moserSpindle_not_threeColorable : ¬ ThreeColorable moserSpindle :=
  pc1_sound moserSpindle_pc1_deg5

end Part2

/-! ## Part 3: OpenGoat `A-395 §5(d)` Linear Substitution Transfer (`[PROVED]`, `[CONDITIONAL]`, `[BARRIER]`) -/

section Part3

/-- Shorthand for the 0/1 indicator variable $y_{v, c}$ in `MvPolynomial (Fin n × Fin 3) (ZMod 3)`. -/
noncomputable abbrev Y {n : ℕ} (v : Fin n) (c : Fin 3) : MvPolynomial (Fin n × Fin 3) (ZMod 3) :=
  X (v, c)

/-- Booleanity axiom $y_{v, c}^2 - y_{v, c}$ (degree 2). -/
noncomputable def boolAxiom01 {n : ℕ} (v : Fin n) (c : Fin 3) : MvPolynomial (Fin n × Fin 3) (ZMod 3) :=
  Y v c ^ 2 - Y v c

/-- At-least-one color axiom $y_{v, 0} + y_{v, 1} + y_{v, 2} - 1$ (degree 1). -/
noncomputable def colorSumAxiom01 {n : ℕ} (v : Fin n) : MvPolynomial (Fin n × Fin 3) (ZMod 3) :=
  Y v 0 + Y v 1 + Y v 2 - 1

/-- Mutual color-exclusion axiom $y_{v, c_1} y_{v, c_2}$ for $c_1 \neq c_2$ (degree 2). -/
noncomputable def colorExclAxiom01 {n : ℕ} (v : Fin n) (c₁ c₂ : Fin 3) : MvPolynomial (Fin n × Fin 3) (ZMod 3) :=
  Y v c₁ * Y v c₂

/-- Edge conflict axiom $y_{u, c} y_{v, c}$ for adjacent $u \sim v$ (degree 2). -/
noncomputable def edgeAxiom01 {n : ℕ} (u v : Fin n) (c : Fin 3) : MvPolynomial (Fin n × Fin 3) (ZMod 3) :=
  Y u c * Y v c

theorem boolAxiom01_totalDegree_le {n : ℕ} (v : Fin n) (c : Fin 3) :
    (boolAxiom01 v c).totalDegree ≤ 2 := by
  unfold boolAxiom01
  refine (totalDegree_sub_le _ _).trans (max_le ?_ ((totalDegree_X_le_one _).trans (by omega)))
  calc (Y v c ^ 2).totalDegree ≤ 2 * (Y v c).totalDegree := totalDegree_pow _ 2
    _ ≤ 2 := by rw [totalDegree_X]

theorem colorSumAxiom01_totalDegree_le {n : ℕ} (v : Fin n) :
    (colorSumAxiom01 v).totalDegree ≤ 1 := by
  unfold colorSumAxiom01
  refine (totalDegree_sub_le _ _).trans (max_le ?_ (by rw [totalDegree_one]; omega))
  exact (totalDegree_add _ _).trans (max_le
    ((totalDegree_add _ _).trans (max_le (totalDegree_X_le_one _) (totalDegree_X_le_one _)))
    (totalDegree_X_le_one _))

theorem colorExclAxiom01_totalDegree_le {n : ℕ} (v : Fin n) (c₁ c₂ : Fin 3) :
    (colorExclAxiom01 v c₁ c₂).totalDegree ≤ 2 := by
  unfold colorExclAxiom01
  calc (Y v c₁ * Y v c₂).totalDegree
      ≤ (Y v c₁).totalDegree + (Y v c₂).totalDegree := totalDegree_mul _ _
    _ ≤ 2 := by rw [totalDegree_X, totalDegree_X]

theorem edgeAxiom01_totalDegree_le {n : ℕ} (u v : Fin n) (c : Fin 3) :
    (edgeAxiom01 u v c).totalDegree ≤ 2 := by
  unfold edgeAxiom01
  calc (Y u c * Y v c).totalDegree
      ≤ (Y u c).totalDegree + (Y v c).totalDegree := totalDegree_mul _ _
    _ ≤ 2 := by rw [totalDegree_X, totalDegree_X]

/-- Degree-$D$ 0/1 Lauria–Nordström (2023) Polynomial Calculus over $\mathbb{F}_3$ for `G`. -/
inductive PC01Derives {n : ℕ} (G : SimpleGraph (Fin n)) (D : ℕ) :
    MvPolynomial (Fin n × Fin 3) (ZMod 3) → Prop where
  | bool (v : Fin n) (c : Fin 3) : 2 ≤ D → PC01Derives G D (boolAxiom01 v c)
  | colorSum (v : Fin n) : 1 ≤ D → PC01Derives G D (colorSumAxiom01 v)
  | colorExcl (v : Fin n) {c₁ c₂ : Fin 3} :
      c₁ ≠ c₂ → 2 ≤ D → PC01Derives G D (colorExclAxiom01 v c₁ c₂)
  | edge {u v : Fin n} (c : Fin 3) : G.Adj u v → 2 ≤ D → PC01Derives G D (edgeAxiom01 u v c)
  | add {p q : MvPolynomial (Fin n × Fin 3) (ZMod 3)} :
      PC01Derives G D p → PC01Derives G D q → PC01Derives G D (p + q)
  | smul (a : ZMod 3) {p : MvPolynomial (Fin n × Fin 3) (ZMod 3)} :
      PC01Derives G D p → PC01Derives G D (C a * p)
  | mulX (vc : Fin n × Fin 3) {p : MvPolynomial (Fin n × Fin 3) (ZMod 3)} :
      PC01Derives G D p → (X vc * p).totalDegree ≤ D → PC01Derives G D (X vc * p)

/-- `[PROVED]` Every polynomial derived in degree-$D$ 0/1 PC has total degree at most `D`. -/
theorem pc01Derives_totalDegree_le {n : ℕ} {G : SimpleGraph (Fin n)} {D : ℕ}
    {p : MvPolynomial (Fin n × Fin 3) (ZMod 3)} (h : PC01Derives G D p) :
    p.totalDegree ≤ D := by
  induction h with
  | bool v c hD => exact (boolAxiom01_totalDegree_le v c).trans hD
  | colorSum v hD => exact (colorSumAxiom01_totalDegree_le v).trans hD
  | colorExcl v _ hD => exact (colorExclAxiom01_totalDegree_le v _ _).trans hD
  | edge c _ hD => exact (edgeAxiom01_totalDegree_le _ _ c).trans hD
  | add _ _ ihp ihq => exact (totalDegree_add _ _).trans (max_le ihp ihq)
  | smul a _ ih => exact (totalDegree_C_mul_le a _).trans ih
  | mulX _ _ hdeg _ => exact hdeg

/-- Negation closure in 0/1 PC. -/
theorem pc01Derives_neg {n : ℕ} {G : SimpleGraph (Fin n)} {D : ℕ}
    {p : MvPolynomial (Fin n × Fin 3) (ZMod 3)} (hp : PC01Derives G D p) :
    PC01Derives G D (-p) := by
  have h : -p = C (-1 : ZMod 3) * p := by simp
  rw [h]
  exact .smul (-1) hp

/-- Subtraction closure in 0/1 PC. -/
theorem pc01Derives_sub {n : ℕ} {G : SimpleGraph (Fin n)} {D : ℕ}
    {p q : MvPolynomial (Fin n × Fin 3) (ZMod 3)}
    (hp : PC01Derives G D p) (hq : PC01Derives G D q) :
    PC01Derives G D (p - q) := by
  rw [sub_eq_add_neg]
  exact .add hp (pc01Derives_neg hq)

private lemma pc01Derives_monomial_mul {n : ℕ} {G : SimpleGraph (Fin n)} {D : ℕ}
    (d : (Fin n × Fin 3) →₀ ℕ) {p : MvPolynomial (Fin n × Fin 3) (ZMod 3)}
    (hp : PC01Derives G D p)
    (hdeg : d.sum (fun _ e => e) + p.totalDegree ≤ D) :
    PC01Derives G D (monomial d 1 * p) := by
  induction d using Finsupp.induction with
  | zero =>
    simpa [MvPolynomial.monomial_zero'] using hp
  | single_add vc k d hvc hk ih =>
    have hsum : (Finsupp.single vc k + d).sum (fun _ e => e) =
        k + d.sum (fun _ e => e) := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl]
    rw [hsum] at hdeg
    have ih' : PC01Derives G D (monomial d 1 * p) := ih (by omega)
    have hpow : ∀ j : ℕ, j ≤ k → PC01Derives G D (X vc ^ j * (monomial d 1 * p)) := by
      intro j hj
      induction j with
      | zero => simpa using ih'
      | succ j ihj =>
        have hstep : X vc ^ (j + 1) * (monomial d 1 * p) =
            X vc * (X vc ^ j * (monomial d 1 * p)) := by ring
        rw [hstep]
        refine .mulX vc (ihj (by omega)) ?_
        calc (X vc * (X vc ^ j * (monomial d 1 * p))).totalDegree
            ≤ (X vc : MvPolynomial (Fin n × Fin 3) (ZMod 3)).totalDegree +
                (X vc ^ j * (monomial d 1 * p)).totalDegree :=
              totalDegree_mul _ _
          _ ≤ 1 + ((X vc ^ j : MvPolynomial (Fin n × Fin 3) (ZMod 3)).totalDegree +
                (monomial d (1 : ZMod 3) * p).totalDegree) :=
              Nat.add_le_add (totalDegree_X_le_one vc) (totalDegree_mul _ _)
          _ ≤ 1 + (j * (X vc : MvPolynomial (Fin n × Fin 3) (ZMod 3)).totalDegree +
                ((monomial d (1 : ZMod 3)).totalDegree + p.totalDegree)) :=
              Nat.add_le_add_left
                (Nat.add_le_add (totalDegree_pow (X vc : MvPolynomial (Fin n × Fin 3) (ZMod 3)) j)
                  (totalDegree_mul (monomial d (1 : ZMod 3)) p)) 1
          _ ≤ 1 + (j * 1 + (d.sum (fun _ e => e) + p.totalDegree)) := by
              refine Nat.add_le_add_left (Nat.add_le_add ?_ (Nat.add_le_add_right ?_ _)) 1
              · rw [totalDegree_X]
              · exact totalDegree_monomial_le d (1 : ZMod 3)
          _ ≤ D := by omega
    have hmon : monomial (Finsupp.single vc k + d) (1 : ZMod 3) * p =
        X vc ^ k * (monomial d 1 * p) := by
      rw [← mul_assoc]
      congr 1
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one]
    rw [hmon]
    exact hpow k le_rfl

/-- Left multiplication in 0/1 PC within degree bound `D`. -/
theorem pc01Derives_mul_left {n : ℕ} {G : SimpleGraph (Fin n)} {D : ℕ}
    (q : MvPolynomial (Fin n × Fin 3) (ZMod 3)) {p : MvPolynomial (Fin n × Fin 3) (ZMod 3)}
    (hp : PC01Derives G D p)
    (hdeg : q.totalDegree + p.totalDegree ≤ D) :
    PC01Derives G D (q * p) := by
  by_cases hq : q = 0
  · subst hq
    have h0 : (0 : MvPolynomial (Fin n × Fin 3) (ZMod 3)) * p = C (0 : ZMod 3) * p := by simp
    rw [h0]
    exact .smul 0 hp
  · have hne : q.support.Nonempty := MvPolynomial.support_nonempty.mpr hq
    have hdecomp : q * p = ∑ d ∈ q.support, C (coeff d q) * (monomial d 1 * p) := by
      conv_lhs => rw [q.as_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← mul_assoc, MvPolynomial.C_mul_monomial, mul_one]
    rw [hdecomp]
    have hterm : ∀ d ∈ q.support, PC01Derives G D (C (coeff d q) * (monomial d 1 * p)) := by
      intro d hd
      have hdle : d.sum (fun _ e => e) ≤ q.totalDegree := MvPolynomial.le_totalDegree hd
      exact .smul (coeff d q) (pc01Derives_monomial_mul d hp (by omega))
    clear hdecomp hq hdeg
    generalize q.support = s at hne hterm ⊢
    induction hne using Finset.Nonempty.cons_induction with
    | singleton d =>
      rw [Finset.sum_singleton]
      exact hterm d (Finset.mem_singleton_self d)
    | cons d s hds hs ih =>
      rw [Finset.sum_cons]
      exact .add (hterm d (Finset.mem_cons_self d s))
        (ih (fun x hx => hterm x (Finset.mem_cons_of_mem hx)))

/-- Canonical 0/1 indicator assignment corresponding to a 3-coloring `c : Fin n → ZMod 3`. -/
def indicator01 {n : ℕ} (c : Fin n → ZMod 3) (vc : Fin n × Fin 3) : ZMod 3 :=
  if c vc.1 = (vc.2.val : ZMod 3) then 1 else 0

private lemma indicator01_bool (a b : ZMod 3) :
    (if a = b then (1 : ZMod 3) else 0) ^ 2 - (if a = b then 1 else 0) = 0 := by
  split_ifs <;> decide

private lemma indicator01_sum (a : ZMod 3) :
    (if a = (0 : ZMod 3) then (1 : ZMod 3) else 0) +
    (if a = (1 : ZMod 3) then 1 else 0) +
    (if a = (2 : ZMod 3) then 1 else 0) - 1 = 0 := by
  revert a; decide

/-- `[PROVED]` Every 0/1 PC-derivable polynomial vanishes on the indicator assignment of every
proper 3-coloring. -/
theorem pc01Derives_eval_zero {n : ℕ} {G : SimpleGraph (Fin n)} {D : ℕ}
    {c : Fin n → ZMod 3} {p : MvPolynomial (Fin n × Fin 3) (ZMod 3)}
    (hc : Proper3Coloring G c) (hp : PC01Derives G D p) :
    eval (indicator01 c) p = 0 := by
  induction hp with
  | bool v k _ =>
    unfold boolAxiom01 indicator01
    simp only [map_sub, map_pow, eval_X]
    exact indicator01_bool (c v) (k.val : ZMod 3)
  | colorSum v _ =>
    unfold colorSumAxiom01 indicator01
    simp only [map_sub, map_add, eval_X, map_one]
    exact indicator01_sum (c v)
  | @colorExcl v c₁ c₂ hne _ =>
    unfold colorExclAxiom01 indicator01
    simp only [map_mul, eval_X]
    have hcast : (c₁.val : ZMod 3) ≠ (c₂.val : ZMod 3) := by
      revert c₁ c₂ hne; decide
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hcast
    · ring
    · ring
    · ring
  | @edge u v k hadj _ =>
    unfold edgeAxiom01 indicator01
    simp only [map_mul, eval_X]
    have hne : c u ≠ c v := hc u v hadj
    split_ifs with h1 h2
    · exact absurd (h1.trans h2.symm) hne
    · ring
    · ring
    · ring
  | add _ _ ihp ihq =>
    rw [map_add, ihp, ihq, add_zero]
  | smul a _ ih =>
    rw [map_mul, eval_C, ih, mul_zero]
  | mulX vc _ _ ih =>
    rw [map_mul, eval_X, ih, mul_zero]

/-- `[PROVED]` Soundness of 0/1 Lauria–Nordström Polynomial Calculus over $\mathbb{F}_3$. -/
theorem pc01_sound {n : ℕ} {G : SimpleGraph (Fin n)} {D : ℕ}
    (h : PC01Derives G D 1) : ¬ ThreeColorable G := by
  rintro ⟨c, hc⟩
  have h0 := pc01Derives_eval_zero hc h
  rw [map_one] at h0
  exact one_ne_zero h0

/-- The OpenGoat `A-395 §5(d)` degree-1 $\mathbb{F}_3$-algebra homomorphism
$x_v \mapsto y_{v, 1} - y_{v, 2}$ translating 1-variable $\mathbb{F}_3$ polynomials into 0/1
indicator polynomials over $\mathbb{F}_3$. -/
noncomputable def subst1To01 {n : ℕ} :
    MvPolynomial (Fin n) (ZMod 3) →ₐ[ZMod 3] MvPolynomial (Fin n × Fin 3) (ZMod 3) :=
  aeval (fun v : Fin n => Y v 1 - Y v 2)

/-- `[PROVED]` `subst1To01` does not increase total degree. -/
theorem subst1To01_totalDegree_le {n : ℕ} (p : MvPolynomial (Fin n) (ZMod 3)) :
    (subst1To01 p).totalDegree ≤ p.totalDegree := by
  unfold subst1To01
  refine totalDegree_aeval_le_of_le_one _ (fun v => ?_) p
  exact (totalDegree_sub_le _ _).trans (max_le (totalDegree_X_le_one _) (totalDegree_X_le_one _))

/-- `[PROVED]` Simulation of the 1-variable field axiom $x_v^3 - x_v$ under `subst1To01` at
degree $\le 3$: over $\mathbb{F}_3$,
$(y_{v,1} - y_{v,2})^3 - (y_{v,1} - y_{v,2}) = (y_{v,1} + 1)(y_{v,1}^2 - y_{v,1}) - (y_{v,2} + 1)(y_{v,2}^2 - y_{v,2})$. -/
theorem subst1To01_fieldAxiom1 {n : ℕ} {G : SimpleGraph (Fin n)} {D : ℕ} (v : Fin n)
    (hD : 3 ≤ D) :
    PC01Derives G D (subst1To01 (fieldAxiom1 v)) := by
  have hB1 : PC01Derives G D (boolAxiom01 v 1) := .bool v 1 (by omega)
  have hB2 : PC01Derives G D (boolAxiom01 v 2) := .bool v 2 (by omega)
  have hdeg1 : (Y v 1 + 1 : MvPolynomial (Fin n × Fin 3) (ZMod 3)).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (max_le (totalDegree_X_le_one _) (by rw [totalDegree_one]; omega))
  have hdeg2 : (Y v 2 + 1 : MvPolynomial (Fin n × Fin 3) (ZMod 3)).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (max_le (totalDegree_X_le_one _) (by rw [totalDegree_one]; omega))
  have hterm1 : PC01Derives G D ((Y v 1 + 1) * boolAxiom01 v 1) :=
    pc01Derives_mul_left (Y v 1 + 1) hB1 (by have := boolAxiom01_totalDegree_le v 1; omega)
  have hterm2 : PC01Derives G D ((Y v 2 + 1) * boolAxiom01 v 2) :=
    pc01Derives_mul_left (Y v 2 + 1) hB2 (by have := boolAxiom01_totalDegree_le v 2; omega)
  have hcomb := pc01Derives_sub hterm1 hterm2
  have hid : (Y v 1 + 1) * boolAxiom01 v 1 - (Y v 2 + 1) * boolAxiom01 v 2 =
      subst1To01 (fieldAxiom1 v) := by
    unfold subst1To01 fieldAxiom1 boolAxiom01
    simp only [map_sub, map_pow, aeval_X]
    exact ring_char3_field_subst three_eq_zero (Y v 1) (Y v 2)
  rwa [hid] at hcomb

/-- `[PROVED]` Simulation of the 1-variable edge axiom $(x_u - x_v)^2 - 1$ under `subst1To01` at
degree $\le 2$ over $\mathbb{F}_3$. -/
theorem subst1To01_edgeAxiom1 {n : ℕ} {G : SimpleGraph (Fin n)} {D : ℕ} {u v : Fin n}
    (huv : G.Adj u v) (hD : 2 ≤ D) :
    PC01Derives G D (subst1To01 (edgeAxiom1 u v)) := by
  have hBu1 : PC01Derives G D (boolAxiom01 u 1) := .bool u 1 hD
  have hBu2 : PC01Derives G D (boolAxiom01 u 2) := .bool u 2 hD
  have hBv1 : PC01Derives G D (boolAxiom01 v 1) := .bool v 1 hD
  have hBv2 : PC01Derives G D (boolAxiom01 v 2) := .bool v 2 hD
  have hExu : PC01Derives G D (colorExclAxiom01 u 1 2) := .colorExcl u (by decide) hD
  have hExv : PC01Derives G D (colorExclAxiom01 v 1 2) := .colorExcl v (by decide) hD
  have hE0 : PC01Derives G D (edgeAxiom01 u v 0) := .edge 0 huv hD
  have hE1 : PC01Derives G D (edgeAxiom01 u v 1) := .edge 1 huv hD
  have hE2 : PC01Derives G D (edgeAxiom01 u v 2) := .edge 2 huv hD
  have hSu : PC01Derives G D (colorSumAxiom01 u) := .colorSum u (by omega)
  have hSv : PC01Derives G D (colorSumAxiom01 v) := .colorSum v (by omega)
  have hu0Sv : PC01Derives G D (Y u 0 * colorSumAxiom01 v) :=
    pc01Derives_mul_left (Y u 0) hSv
      (by have : (Y u 0).totalDegree ≤ 1 := totalDegree_X_le_one (u, (0 : Fin 3))
          have := colorSumAxiom01_totalDegree_le v; omega)
  have hv0Su : PC01Derives G D (Y v 0 * colorSumAxiom01 u) :=
    pc01Derives_mul_left (Y v 0) hSu
      (by have : (Y v 0).totalDegree ≤ 1 := totalDegree_X_le_one (v, (0 : Fin 3))
          have := colorSumAxiom01_totalDegree_le u; omega)
  have hSuSv : PC01Derives G D (colorSumAxiom01 u * colorSumAxiom01 v) :=
    pc01Derives_mul_left (colorSumAxiom01 u) hSv
      (by have := colorSumAxiom01_totalDegree_le u
          have := colorSumAxiom01_totalDegree_le v; omega)
  have hcomb : PC01Derives G D (
      boolAxiom01 u 1 + boolAxiom01 u 2 + boolAxiom01 v 1 + boolAxiom01 v 2 +
      colorExclAxiom01 u 1 2 + colorExclAxiom01 v 1 2 -
      edgeAxiom01 u v 0 - edgeAxiom01 u v 1 - edgeAxiom01 u v 2 +
      Y u 0 * colorSumAxiom01 v + Y v 0 * colorSumAxiom01 u -
      colorSumAxiom01 u * colorSumAxiom01 v) := by
    refine pc01Derives_sub (.add (.add ?_ hu0Sv) hv0Su) hSuSv
    refine pc01Derives_sub (pc01Derives_sub (pc01Derives_sub ?_ hE0) hE1) hE2
    exact .add (.add (.add (.add (.add hBu1 hBu2) hBv1) hBv2) hExu) hExv
  have hid :
      boolAxiom01 u 1 + boolAxiom01 u 2 + boolAxiom01 v 1 + boolAxiom01 v 2 +
      colorExclAxiom01 u 1 2 + colorExclAxiom01 v 1 2 -
      edgeAxiom01 u v 0 - edgeAxiom01 u v 1 - edgeAxiom01 u v 2 +
      Y u 0 * colorSumAxiom01 v + Y v 0 * colorSumAxiom01 u -
      colorSumAxiom01 u * colorSumAxiom01 v =
      subst1To01 (edgeAxiom1 u v) := by
    unfold subst1To01 edgeAxiom1 boolAxiom01 colorExclAxiom01 edgeAxiom01 colorSumAxiom01
    simp only [map_sub, map_pow, aeval_X, map_one]
    exact ring_char3_edge_subst three_eq_zero (Y u 0) (Y u 1) (Y u 2) (Y v 0) (Y v 1) (Y v 2)
  rwa [hid] at hcomb

/-- `[PROVED]` **Kernel-checked OpenGoat `A-395 §5(d)` transfer theorem**: for every degree bound
$D \ge 3$, the degree-1 substitution $x_v \mapsto y_{v,1} - y_{v,2}$ transports any 1-variable
$\mathbb{F}_3$ Polynomial Calculus derivation into a 0/1 Lauria–Nordström (2023) Polynomial
Calculus derivation over $\mathbb{F}_3$ of the exact same degree $D$ (closing the
characteristic-3 gap in Lauria–Nordström Proposition 2.2). -/
theorem pc1_to_pc01_transfer {n : ℕ} {G : SimpleGraph (Fin n)} {D : ℕ}
    {p : MvPolynomial (Fin n) (ZMod 3)} (hD : 3 ≤ D) (hp : PC1Derives G D p) :
    PC01Derives G D (subst1To01 p) := by
  induction hp with
  | edge hadj _ => exact subst1To01_edgeAxiom1 hadj (by omega)
  | field v _ => exact subst1To01_fieldAxiom1 v hD
  | add _ _ ihp ihq =>
    rw [map_add]
    exact .add ihp ihq
  | smul c _ ih =>
    rw [map_mul, subst1To01, aeval_C]
    exact .smul c ih
  | @mulX v q _ hdeg ih =>
    have hmul : subst1To01 (X v * q) = Y v 1 * subst1To01 q - Y v 2 * subst1To01 q := by
      rw [map_mul]
      have hX : subst1To01 (X v) = Y v 1 - Y v 2 := by
        unfold subst1To01
        exact aeval_X _ v
      rw [hX]
      ring
    rw [hmul]
    have hdeg_le : ∀ k : Fin 3, (Y v k * subst1To01 q).totalDegree ≤ D := by
      intro k
      by_cases hq : q = 0
      · subst hq
        simp only [map_zero, mul_zero, totalDegree_zero]
        omega
      · have hq1 := totalDegree_X_mul_ge v hq
        calc (Y v k * subst1To01 q).totalDegree
            ≤ (Y v k).totalDegree + (subst1To01 q).totalDegree := totalDegree_mul _ _
          _ ≤ 1 + q.totalDegree := Nat.add_le_add (totalDegree_X_le_one _) (subst1To01_totalDegree_le q)
          _ ≤ (X v * q).totalDegree := by omega
          _ ≤ D := hdeg
    exact pc01Derives_sub (.mulX (v, 1) ih (hdeg_le 1)) (.mulX (v, 2) ih (hdeg_le 2))

/-- `[PROVED]` Exact degree-preserving refutation transfer from 1-variable $\mathbb{F}_3$ PC to
0/1 Lauria–Nordström PC over $\mathbb{F}_3$ for every $D \ge 3$. -/
theorem pc1_refutation_to_pc01 {n : ℕ} {G : SimpleGraph (Fin n)} {D : ℕ}
    (hD : 3 ≤ D) (h : PC1Derives G D 1) : PC01Derives G D 1 := by
  have h1 := pc1_to_pc01_transfer hD h
  rwa [map_one] at h1

/-- `[PROVED]` Witness combining Parts 2 and 3: the 7-vertex Moser spindle has a degree-5
0/1 Lauria–Nordström PC refutation over $\mathbb{F}_3$. -/
theorem moserSpindle_pc01_deg5 : PC01Derives moserSpindle 5 1 :=
  pc1_refutation_to_pc01 (by omega) moserSpindle_pc1_deg5

/-- `[CONDITIONAL]`, `[BARRIER]` Conditional on unbounded 0/1 PC degree lower bounds over
$\mathbb{F}_3$ (established unconditionally as $\Omega(n)$ by Lauria–Nordström 2023,
Theorem 3.7), no fixed degree $D$ suffices for 1-variable $\mathbb{F}_3$ Polynomial Calculus to
refute all non-3-colorable graphs. -/
theorem no_fixed_degree_pc1_of_pc01_lb
    (hLN : ∀ D : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      ¬ ThreeColorable G ∧ ¬ PC01Derives G D 1) :
    ∀ D : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      ¬ ThreeColorable G ∧ ¬ PC1Derives G D 1 := by
  intro D
  obtain ⟨n, G, hnc, hno01⟩ := hLN (max D 3)
  refine ⟨n, G, hnc, fun h1 => hno01 ?_⟩
  exact pc1_refutation_to_pc01 (le_max_right D 3) (pc1Derives_mono_deg (le_max_left D 3) h1)

end Part3

/-! ## Part 4: Generalized Mycielskian Non-3-Colorability & 22-Vertex `A-395` Witness (`[PROVED]`) -/

section Part4

/-- Standard undirected $m$-cycle $C_m$ on `Fin m` (for $m \ge 3$; empty for $m < 3$). -/
def cycleGraph (m : ℕ) : SimpleGraph (Fin m) where
  Adj x y := 3 ≤ m ∧ ((x.val + 1) % m = y.val ∨ (y.val + 1) % m = x.val)
  symm := ⟨by
    rintro x y ⟨hm, h⟩
    exact ⟨hm, h.symm⟩⟩
  loopless := ⟨by
    rintro x ⟨hm, h | h⟩ <;>
    · have hx := x.isLt
      have hmod : (x.val + 1) % m = if x.val + 1 < m then x.val + 1 else 0 := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have : x.val + 1 = m := by omega
          rw [this, Nat.mod_self]
      rw [hmod] at h
      split_ifs at h <;> omega⟩

instance instDecidableCycleGraph (m : ℕ) : DecidableRel (cycleGraph m).Adj := by
  intro x y
  unfold cycleGraph
  infer_instance

/-- `[PROVED]` Positive expressivity witness: the 5-cycle $C_5$ is 3-colorable. -/
theorem cycle5_threeColorable : ThreeColorable (cycleGraph 5) := by
  refine ⟨fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | _ => 2, ?_⟩
  have h : ∀ u v : Fin 5, (cycleGraph 5).Adj u v →
      (match u.val with | 0 => (0 : ZMod 3) | 1 => 1 | 2 => 0 | 3 => 1 | _ => 2) ≠
      (match v.val with | 0 => (0 : ZMod 3) | 1 => 1 | 2 => 0 | 3 => 1 | _ => 2) := by
    decide
  exact h

/-- `[PROVED]` Consistency witness: neither 1-variable nor 0/1 PC can refute $C_5$. -/
theorem pc1_cycle5_consistent (D : ℕ) : ¬ PC1Derives (cycleGraph 5) D 1 :=
  fun h => pc1_sound h cycle5_threeColorable

/-- `[PROVED]` Consistency witness for 0/1 PC on $C_5$. -/
theorem pc01_cycle5_consistent (D : ℕ) : ¬ PC01Derives (cycleGraph 5) D 1 :=
  fun h => pc01_sound h cycle5_threeColorable

/-- Adjacency predicate for the generalized Mycielskian $M_r(C_m)$ on `Fin (r * m + 1)`:
- layer `0` (`0 ≤ x < m`) forms the cycle $C_m$;
- between consecutive layers `t` and `t + 1` (`t + 1 < r`), vertex `(t + 1, i)` is adjacent to
  `(t, (i - 1) mod m)` and `(t, (i + 1) mod m)`;
- apex vertex `r * m` is adjacent to every vertex of the top layer `r - 1`. -/
def generalizedMycAdj (m r : ℕ) (x y : Fin (r * m + 1)) : Prop :=
  3 ≤ m ∧ 1 ≤ r ∧ (
    (x.val < m ∧ y.val < m ∧ ((x.val + 1) % m = y.val ∨ (y.val + 1) % m = x.val)) ∨
    (x.val < r * m ∧ y.val < r * m ∧
      (y.val / m = x.val / m + 1 ∨ x.val / m = y.val / m + 1) ∧
      ((x.val % m + 1) % m = y.val % m ∨ (y.val % m + 1) % m = x.val % m)) ∨
    (x.val = r * m ∧ (r - 1) * m ≤ y.val ∧ y.val < r * m) ∨
    (y.val = r * m ∧ (r - 1) * m ≤ x.val ∧ x.val < r * m))

instance instDecidableGeneralizedMycAdj (m r : ℕ) : DecidableRel (generalizedMycAdj m r) := by
  intro x y
  unfold generalizedMycAdj
  infer_instance

/-- The generalized Mycielskian graph $M_r(C_m)$ on $r m + 1$ vertices (for $m \ge 3, r \ge 1$). -/
def generalizedMyc (m r : ℕ) : SimpleGraph (Fin (r * m + 1)) where
  Adj := generalizedMycAdj m r
  symm := ⟨by
    intro x y ⟨hm, hr, h⟩
    refine ⟨hm, hr, ?_⟩
    rcases h with ⟨hx, hy, hcyc⟩ | ⟨hx, hy, hlay, hmod⟩ | hax | hay
    · exact Or.inl ⟨hy, hx, hcyc.symm⟩
    · exact Or.inr (Or.inl ⟨hy, hx, hlay.symm, hmod.symm⟩)
    · exact Or.inr (Or.inr (Or.inr hax))
    · exact Or.inr (Or.inr (Or.inl hay))⟩
  loopless := ⟨by
    intro x ⟨hm, _, h⟩
    rcases h with ⟨hx, _, hcyc | hcyc⟩ | ⟨_, _, hlay | hlay, _⟩ | ⟨hx1, _, hx2⟩ | ⟨hx1, _, hx2⟩
    · have hmod : (x.val + 1) % m = if x.val + 1 < m then x.val + 1 else 0 := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have : x.val + 1 = m := by omega
          rw [this, Nat.mod_self]
      rw [hmod] at hcyc
      split_ifs at hcyc <;> omega
    · have hmod : (x.val + 1) % m = if x.val + 1 < m then x.val + 1 else 0 := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have : x.val + 1 = m := by omega
          rw [this, Nat.mod_self]
      rw [hmod] at hcyc
      split_ifs at hcyc <;> omega
    · omega
    · omega
    · omega
    · omega⟩

instance instDecidableGeneralizedMyc (m r : ℕ) : DecidableRel (generalizedMyc m r).Adj :=
  instDecidableGeneralizedMycAdj m r

/-- Vertex `(t, i)` in layer `t < r`, cycle position `i < m` of `generalizedMyc m r`. -/
def layerV (m r : ℕ) (t : Fin r) (i : Fin m) : Fin (r * m + 1) :=
  ⟨t.val * m + i.val, by
    have ht : t.val + 1 ≤ r := t.isLt
    have hmul : (t.val + 1) * m ≤ r * m := Nat.mul_le_mul_right m ht
    have hi := i.isLt
    have hlin : t.val * m + m = (t.val + 1) * m := by ring
    omega⟩

/-- The apex vertex of `generalizedMyc m r`. -/
def apexV (m r : ℕ) : Fin (r * m + 1) := ⟨r * m, Nat.lt_succ_self _⟩

/-- Cyclic shift bijection `i ↦ (i + 1) mod m` on `Fin m` for `m > 0`. -/
private def cycRot {m : ℕ} (hm : 0 < m) : Fin m ≃ Fin m where
  toFun i := ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩
  invFun i := ⟨(i.val + m - 1) % m, Nat.mod_lt _ hm⟩
  left_inv i := by
    apply Fin.ext
    dsimp only
    have hi := i.isLt
    by_cases h : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt h]
      have h1 : i.val + 1 + m - 1 = i.val + m := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have heq : i.val + 1 = m := by omega
      rw [heq, Nat.mod_self]
      have h1 : 0 + m - 1 = m - 1 := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega)]
      omega
  right_inv i := by
    apply Fin.ext
    dsimp only
    have hi := i.isLt
    by_cases h : i.val = 0
    · rw [h]
      have h1 : 0 + m - 1 = m - 1 := by omega
      have hlt1 : m - 1 < m := by omega
      rw [h1, Nat.mod_eq_of_lt hlt1]
      have h2 : m - 1 + 1 = m := by omega
      rw [h2, Nat.mod_self]
    · have h1 : i.val + m - 1 = (i.val - 1) + m := by omega
      have hlt1 : i.val - 1 < m := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1]
      have h2 : i.val - 1 + 1 = i.val := by omega
      rw [h2, Nat.mod_eq_of_lt hi]

private lemma layerV_div_mod {m r : ℕ} (hm : 0 < m) (t : Fin r) (i : Fin m) :
    (layerV m r t i).val / m = t.val ∧ (layerV m r t i).val % m = i.val := by
  unfold layerV
  simp only
  have hi := i.isLt
  constructor
  · rw [Nat.mul_comm t.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt hi, add_zero]
  · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi]

private lemma layerV_lt_rm {m r : ℕ} (t : Fin r) (i : Fin m) :
    (layerV m r t i).val < r * m := by
  unfold layerV
  simp only
  have ht : t.val + 1 ≤ r := t.isLt
  have hmul : (t.val + 1) * m ≤ r * m := Nat.mul_le_mul_right m ht
  have hi := i.isLt
  have hlin : t.val * m + m = (t.val + 1) * m := by ring
  omega

private lemma generalizedMyc_adj_layer0 {m r : ℕ} (hm : 3 ≤ m) (hr : 1 ≤ r) (i : Fin m) :
    (generalizedMyc m r).Adj (layerV m r ⟨0, hr⟩ i) (layerV m r ⟨0, hr⟩ (cycRot (by omega) i)) := by
  have hm0 : 0 < m := by omega
  refine ⟨hm, hr, Or.inl ⟨?_, ?_, Or.inl ?_⟩⟩
  · simp [layerV, i.isLt]
  · simp [layerV, cycRot, Nat.mod_lt _ hm0]
  · simp [layerV, cycRot]

private lemma generalizedMyc_adj_inter_right {m r : ℕ} (hm : 3 ≤ m) (hr : 1 ≤ r)
    {t : ℕ} (ht : t + 1 < r) (i : Fin m) :
    (generalizedMyc m r).Adj
      (layerV m r ⟨t, by omega⟩ i)
      (layerV m r ⟨t + 1, ht⟩ (cycRot (by omega) i)) := by
  have hm0 : 0 < m := by omega
  have ht0 : t < r := by omega
  obtain ⟨hd1, hm1⟩ := layerV_div_mod hm0 ⟨t, ht0⟩ i
  obtain ⟨hd2, hm2⟩ := layerV_div_mod hm0 ⟨t + 1, ht⟩ (cycRot hm0 i)
  refine ⟨hm, hr, Or.inr (Or.inl
    ⟨layerV_lt_rm ⟨t, ht0⟩ i, layerV_lt_rm ⟨t + 1, ht⟩ (cycRot hm0 i), Or.inl ?_, Or.inl ?_⟩)⟩
  · rw [hd1, hd2]
  · rw [hm1, hm2]; rfl

private lemma generalizedMyc_adj_inter_left {m r : ℕ} (hm : 3 ≤ m) (hr : 1 ≤ r)
    {t : ℕ} (ht : t + 1 < r) (i : Fin m) :
    (generalizedMyc m r).Adj
      (layerV m r ⟨t + 1, ht⟩ i)
      (layerV m r ⟨t, by omega⟩ (cycRot (by omega) i)) := by
  have hm0 : 0 < m := by omega
  have ht0 : t < r := by omega
  obtain ⟨hd1, hm1⟩ := layerV_div_mod hm0 ⟨t + 1, ht⟩ i
  obtain ⟨hd2, hm2⟩ := layerV_div_mod hm0 ⟨t, ht0⟩ (cycRot hm0 i)
  refine ⟨hm, hr, Or.inr (Or.inl
    ⟨layerV_lt_rm ⟨t + 1, ht⟩ i, layerV_lt_rm ⟨t, ht0⟩ (cycRot hm0 i), Or.inr ?_, Or.inl ?_⟩)⟩
  · rw [hd1, hd2]
  · rw [hm1, hm2]; rfl

private lemma generalizedMyc_adj_apex {m r : ℕ} (hm : 3 ≤ m) (hr : 1 ≤ r) (i : Fin m) :
    (generalizedMyc m r).Adj (layerV m r ⟨r - 1, by omega⟩ i) (apexV m r) := by
  refine ⟨hm, hr, Or.inr (Or.inr (Or.inr ⟨rfl, ?_, layerV_lt_rm ⟨r - 1, by omega⟩ i⟩))⟩
  simp only [layerV]
  omega

/-- Signed cyclic step $+1$ or $-1$ in $\mathbb{Z}$ between two elements of $\mathbb{Z}/3\mathbb{Z}$. -/
private def stepSign (a b : ZMod 3) : ℤ :=
  if b = a + 1 then 1 else if b = a + 2 then -1 else 0

private lemma stepSign_anticomm (a b : ZMod 3) : stepSign b a = -stepSign a b := by
  revert a b; decide

private lemma stepSign_four_cycle (a b c d : ZMod 3)
    (h1 : a ≠ b) (h2 : b ≠ c) (h3 : c ≠ d) (h4 : d ≠ a) :
    stepSign a b + stepSign b c = stepSign a d + stepSign d c := by
  revert a b c d h1 h2 h3 h4; decide

private lemma stepSign_eq_one_or_neg_one (a b : ZMod 3) (h : a ≠ b) :
    stepSign a b = 1 ∨ stepSign a b = -1 := by
  revert a b h; decide

private lemma stepSign_odd (a b : ZMod 3) (h : a ≠ b) : Odd (stepSign a b) := by
  rcases stepSign_eq_one_or_neg_one a b h with h1 | h2
  · rw [h1]; exact ⟨0, by omega⟩
  · rw [h2]; exact ⟨-1, by omega⟩

private lemma zmod3_eq_of_ne_three (a b d ap : ZMod 3)
    (h1 : a ≠ ap) (h2 : b ≠ ap) (h3 : d ≠ ap) (h4 : a ≠ b) (h5 : b ≠ d) : d = a := by
  apply ZMod.val_injective 3
  have ha : a.val < 3 := ZMod.val_lt a
  have hb : b.val < 3 := ZMod.val_lt b
  have hd : d.val < 3 := ZMod.val_lt d
  have hap : ap.val < 3 := ZMod.val_lt ap
  have hv1 : a.val ≠ ap.val := fun h => h1 (ZMod.val_injective 3 h)
  have hv2 : b.val ≠ ap.val := fun h => h2 (ZMod.val_injective 3 h)
  have hv3 : d.val ≠ ap.val := fun h => h3 (ZMod.val_injective 3 h)
  have hv4 : a.val ≠ b.val := fun h => h4 (ZMod.val_injective 3 h)
  have hv5 : b.val ≠ d.val := fun h => h5 (ZMod.val_injective 3 h)
  omega

private lemma odd_sum_of_odd_card {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ i ∈ s, Odd (f i)) :
    (∑ i ∈ s, f i) % 2 = (s.card : ℤ) % 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have hfa : f a % 2 = 1 := by
      rcases hf a (Finset.mem_insert_self a s) with ⟨k, hk⟩
      omega
    have hs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    push_cast
    omega

/-- `[PROVED]` Non-3-colorability of the entire generalized Mycielskian odd-cycle family
$M_r(C_{2k+1})$ for all $k \ge 1$ and $r \ge 1$, proved via $\mathbb{Z}$-valued 4-cycle
winding-number conservation across layers. -/
theorem generalizedMyc_not_threeColorable {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    ¬ ThreeColorable (generalizedMyc (2 * k + 1) r) := by
  set m := 2 * k + 1
  have hm : 3 ≤ m := by omega
  have hm0 : 0 < m := by omega
  rintro ⟨c, hc⟩
  set rot : Fin m ≃ Fin m := cycRot hm0
  let col : Fin r → Fin m → ZMod 3 := fun t i => c (layerV m r t i)
  by_cases hr1 : r = 1
  · -- When r = 1, the apex forbids one color on all of layer 0, forcing an odd-cycle 2-coloring.
    subst hr1
    have hne_apex : ∀ i : Fin m, col ⟨0, by omega⟩ i ≠ c (apexV m 1) := fun i =>
      hc _ _ (generalizedMyc_adj_apex hm le_rfl i)
    have hne_step : ∀ i : Fin m, col ⟨0, by omega⟩ i ≠ col ⟨0, by omega⟩ (rot i) := fun i =>
      hc _ _ (generalizedMyc_adj_layer0 hm le_rfl i)
    have hstep2 : ∀ i : Fin m, col ⟨0, by omega⟩ (rot (rot i)) = col ⟨0, by omega⟩ i := fun i =>
      zmod3_eq_of_ne_three _ _ _ _
        (hne_apex i) (hne_apex (rot i)) (hne_apex (rot (rot i)))
        (hne_step i) (hne_step (rot i))
    have halt : ∀ j : ℕ,
        col ⟨0, by omega⟩ ⟨(2 * j) % m, Nat.mod_lt _ hm0⟩ = col ⟨0, by omega⟩ ⟨0, hm0⟩ := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have hrot : rot (rot ⟨(2 * j) % m, Nat.mod_lt _ hm0⟩) =
            ⟨(2 * (j + 1)) % m, Nat.mod_lt _ hm0⟩ := by
          apply Fin.ext
          simp only [rot, cycRot, Equiv.coe_fn_mk]
          have hadd : (2 * j % m + 1) % m + 1 ≡ 2 * (j + 1) [MOD m] := by
            change ((2 * j % m + 1) % m + 1) % m = (2 * (j + 1)) % m
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              Nat.add_assoc, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            congr 1
          exact hadd
        rw [← hrot, hstep2, ih]
    have h2k := halt k
    have h2k_eq : (2 * k) % m = 2 * k := Nat.mod_eq_of_lt (by omega)
    have hrot2k : rot ⟨(2 * k) % m, Nat.mod_lt _ hm0⟩ = ⟨0, hm0⟩ := by
      apply Fin.ext
      simp only [rot, cycRot, Equiv.coe_fn_mk, h2k_eq]
      have : 2 * k + 1 = m := rfl
      rw [this, Nat.mod_self]
    have hcontra := hne_step ⟨(2 * k) % m, Nat.mod_lt _ hm0⟩
    rw [hrot2k, h2k] at hcontra
    exact hcontra rfl
  · -- When r ≥ 2, use Z-valued 4-cycle winding-number conservation from layer 0 to the apex.
    have hr2 : 2 ≤ r := by omega
    let W0 : ℤ := ∑ i : Fin m, stepSign (col ⟨0, hr⟩ i) (col ⟨0, hr⟩ (rot i))
    let Z : (t : ℕ) → t + 1 < r → ℤ := fun t ht =>
      ∑ i : Fin m,
        (stepSign (col ⟨t, by omega⟩ i) (col ⟨t + 1, ht⟩ (rot i)) +
         stepSign (col ⟨t + 1, ht⟩ (rot i)) (col ⟨t, by omega⟩ (rot (rot i))))
    -- Reindexing helper: reversed zigzag sum equals Z t.
    have hZ_rev : ∀ (t : ℕ) (ht : t + 1 < r),
        (∑ i : Fin m,
          (stepSign (col ⟨t + 1, ht⟩ i) (col ⟨t, by omega⟩ (rot i)) +
           stepSign (col ⟨t, by omega⟩ (rot i)) (col ⟨t + 1, ht⟩ (rot (rot i))))) = Z t ht := by
      intro t ht
      rw [Finset.sum_add_distrib]
      have h1 : (∑ i : Fin m, stepSign (col ⟨t + 1, ht⟩ i) (col ⟨t, by omega⟩ (rot i))) =
          ∑ i : Fin m, stepSign (col ⟨t + 1, ht⟩ (rot i)) (col ⟨t, by omega⟩ (rot (rot i))) :=
        (Equiv.sum_comp rot (fun i =>
          stepSign (col ⟨t + 1, ht⟩ i) (col ⟨t, by omega⟩ (rot i)))).symm
      have h2 : (∑ i : Fin m, stepSign (col ⟨t, by omega⟩ (rot i)) (col ⟨t + 1, ht⟩ (rot (rot i)))) =
          ∑ i : Fin m, stepSign (col ⟨t, by omega⟩ i) (col ⟨t + 1, ht⟩ (rot i)) :=
        Equiv.sum_comp rot (fun i =>
          stepSign (col ⟨t, by omega⟩ i) (col ⟨t + 1, ht⟩ (rot i)))
      rw [h1, h2, add_comm, ← Finset.sum_add_distrib]
    -- Equation A: 2 * W0 = Z 0.
    have hEqA : 2 * W0 = Z 0 (by omega) := by
      have hpt : ∀ i : Fin m,
          stepSign (col ⟨0, hr⟩ i) (col ⟨0, hr⟩ (rot i)) +
          stepSign (col ⟨0, hr⟩ (rot i)) (col ⟨0, hr⟩ (rot (rot i))) =
          stepSign (col ⟨0, hr⟩ i) (col ⟨1, by omega⟩ (rot i)) +
          stepSign (col ⟨1, by omega⟩ (rot i)) (col ⟨0, hr⟩ (rot (rot i))) := by
        intro i
        refine stepSign_four_cycle _ _ _ _ ?_ ?_ ?_ ?_
        · exact hc _ _ (generalizedMyc_adj_layer0 hm hr i)
        · exact hc _ _ (generalizedMyc_adj_layer0 hm hr (rot i))
        · exact hc _ _ (generalizedMyc_adj_inter_left hm hr (t := 0) (by omega) (rot i)).symm
        · exact hc _ _ (generalizedMyc_adj_inter_right hm hr (t := 0) (by omega) i).symm
      have hsum : (∑ i : Fin m,
          (stepSign (col ⟨0, hr⟩ i) (col ⟨0, hr⟩ (rot i)) +
           stepSign (col ⟨0, hr⟩ (rot i)) (col ⟨0, hr⟩ (rot (rot i))))) = Z 0 (by omega) :=
        Finset.sum_congr rfl fun i _ => hpt i
      rw [Finset.sum_add_distrib] at hsum
      have hshift : (∑ i : Fin m, stepSign (col ⟨0, hr⟩ (rot i)) (col ⟨0, hr⟩ (rot (rot i)))) = W0 :=
        Equiv.sum_comp rot (fun i => stepSign (col ⟨0, hr⟩ i) (col ⟨0, hr⟩ (rot i)))
      rw [hshift] at hsum
      linarith
    -- Equation B: Z t = Z (t + 1) for all t + 2 < r.
    have hEqB : ∀ (t : ℕ) (ht : t + 2 < r), Z t (by omega) = Z (t + 1) ht := by
      intro t ht
      rw [← hZ_rev t (by omega)]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine stepSign_four_cycle _ _ _ _ ?_ ?_ ?_ ?_
      · exact hc _ _ (generalizedMyc_adj_inter_left hm hr (t := t) (by omega) i)
      · exact hc _ _ (generalizedMyc_adj_inter_right hm hr (t := t) (by omega) (rot i))
      · exact hc _ _ (generalizedMyc_adj_inter_left hm hr (t := t + 1) ht (rot i)).symm
      · exact hc _ _ (generalizedMyc_adj_inter_right hm hr (t := t + 1) ht i).symm
    -- Equation C: Z (r - 2) = 0 via 4-cycles through the apex.
    have hEqC : Z (r - 2) (by omega) = 0 := by
      have htop_eq : (⟨r - 2 + 1, by omega⟩ : Fin r) = ⟨r - 1, by omega⟩ :=
        Fin.ext (by simp only; omega)
      rw [← hZ_rev (r - 2) (by omega)]
      have hpt : ∀ i : Fin m,
          stepSign (col ⟨r - 2 + 1, by omega⟩ i) (col ⟨r - 2, by omega⟩ (rot i)) +
          stepSign (col ⟨r - 2, by omega⟩ (rot i)) (col ⟨r - 2 + 1, by omega⟩ (rot (rot i))) =
          stepSign (col ⟨r - 1, by omega⟩ i) (c (apexV m r)) -
          stepSign (col ⟨r - 1, by omega⟩ (rot (rot i))) (c (apexV m r)) := by
        intro i
        have h4 := stepSign_four_cycle
          (col ⟨r - 2 + 1, by omega⟩ i)
          (col ⟨r - 2, by omega⟩ (rot i))
          (col ⟨r - 2 + 1, by omega⟩ (rot (rot i)))
          (c (apexV m r))
          (hc _ _ (generalizedMyc_adj_inter_left hm hr (t := r - 2) (by omega) i))
          (hc _ _ (generalizedMyc_adj_inter_right hm hr (t := r - 2) (by omega) (rot i)))
          (by rw [htop_eq]; exact hc _ _ (generalizedMyc_adj_apex hm hr (rot (rot i))))
          (by rw [htop_eq]; exact hc _ _ (generalizedMyc_adj_apex hm hr i).symm)
        rw [h4, htop_eq, stepSign_anticomm (col ⟨r - 1, by omega⟩ (rot (rot i))) (c (apexV m r)),
          sub_eq_add_neg]
      rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_sub_distrib]
      have hshift2 :
          (∑ i : Fin m, stepSign (col ⟨r - 1, by omega⟩ (rot (rot i))) (c (apexV m r))) =
          ∑ i : Fin m, stepSign (col ⟨r - 1, by omega⟩ i) (c (apexV m r)) := by
        have h := Equiv.sum_comp (rot.trans rot)
          (fun i => stepSign (col ⟨r - 1, by omega⟩ i) (c (apexV m r)))
        exact h
      rw [hshift2, sub_self]
    -- Propagate Z 0 = Z t for every t ≤ r - 2.
    have hprop : ∀ t : ℕ, (ht : t + 1 < r) → Z 0 (by omega) = Z t ht := by
      intro t
      induction t with
      | zero => intro _; rfl
      | succ t ih =>
        intro ht
        exact (ih (by omega)).trans (hEqB t ht)
    have hW0_zero : W0 = 0 := by
      have hZ0 : Z 0 (by omega) = 0 := (hprop (r - 2) (by omega)).trans hEqC
      linarith
    -- Yet W0 is a sum of m = 2*k + 1 odd integers, so W0 % 2 = 1.
    have hW0_odd : W0 % 2 = (Finset.univ.card : ℤ) % 2 :=
      odd_sum_of_odd_card Finset.univ
        (fun i : Fin m => stepSign (col ⟨0, hr⟩ i) (col ⟨0, hr⟩ (rot i)))
        (fun i _ => stepSign_odd _ _ (hc _ _ (generalizedMyc_adj_layer0 hm hr i)))
    rw [Finset.card_univ, Fintype.card_fin] at hW0_odd
    rw [hW0_zero] at hW0_odd
    have : ((2 * k + 1 : ℕ) : ℤ) % 2 = 1 := by omega
    omega

private lemma cycRot_ne_symm {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    cycRot (by omega : 0 < m) i ≠ (cycRot (by omega : 0 < m)).symm i := by
  intro heq
  have hv := congrArg Fin.val heq
  dsimp only [cycRot, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk] at hv
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · rw [h0] at hv
    have h1 : 0 + 1 < m := by omega
    have h2 : 0 + m - 1 = m - 1 := by omega
    have h3 : m - 1 < m := by omega
    rw [Nat.mod_eq_of_lt h1, h2, Nat.mod_eq_of_lt h3] at hv
    omega
  · by_cases hlt : i.val + 1 < m
    · have h2 : i.val + m - 1 = (i.val - 1) + m := by omega
      have h3 : i.val - 1 < m := by omega
      rw [Nat.mod_eq_of_lt hlt, h2, Nat.add_mod_right, Nat.mod_eq_of_lt h3] at hv
      omega
    · have heqm : i.val + 1 = m := by omega
      have h2 : i.val + m - 1 = (i.val - 1) + m := by omega
      have h3 : i.val - 1 < m := by omega
      rw [heqm, Nat.mod_self, h2, Nat.add_mod_right, Nat.mod_eq_of_lt h3] at hv
      omega

private lemma mod_adj_iff_cycRot {m : ℕ} (hm : 0 < m) (i j : Fin m) :
    ((i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) ↔
    j = cycRot hm i ∨ j = (cycRot hm).symm i := by
  constructor
  · rintro (h | h)
    · exact Or.inl (Fin.ext h.symm)
    · refine Or.inr ?_
      have h' : cycRot hm j = i := Fin.ext h
      exact (Equiv.eq_symm_apply (cycRot hm)).mpr h'
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · refine Or.inr ?_
      have h' : cycRot hm ((cycRot hm).symm i) = i := (cycRot hm).apply_symm_apply i
      exact congrArg Fin.val h'

private lemma layerV_inj {m r : ℕ} (hm : 0 < m) {t₁ t₂ : Fin r} {i₁ i₂ : Fin m}
    (h : layerV m r t₁ i₁ = layerV m r t₂ i₂) : t₁ = t₂ ∧ i₁ = i₂ := by
  obtain ⟨hd1, hm1⟩ := layerV_div_mod hm t₁ i₁
  obtain ⟨hd2, hm2⟩ := layerV_div_mod hm t₂ i₂
  rw [h] at hd1 hm1
  exact ⟨Fin.ext (hd1.symm.trans hd2), Fin.ext (hm1.symm.trans hm2)⟩

private lemma layerV_ne_apexV {m r : ℕ} (t : Fin r) (i : Fin m) :
    layerV m r t i ≠ apexV m r := by
  intro h
  have hv := congrArg Fin.val h
  have hlt := layerV_lt_rm t i
  simp only [apexV] at hv
  omega

private lemma generalizedMyc_degree_apex {m r : ℕ} (hm : 3 ≤ m) (hr : 1 ≤ r) :
    (generalizedMyc m r).degree (apexV m r) = m := by
  have hm0 : 0 < m := by omega
  have hset : (generalizedMyc m r).neighborFinset (apexV m r) =
      Finset.univ.image (fun i : Fin m => layerV m r ⟨r - 1, by omega⟩ i) := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro ⟨_, _, h⟩
      have hrm : m ≤ r * m := Nat.le_mul_of_pos_left m hr
      rcases h with ⟨hx, _, _⟩ | ⟨hx, _, _, _⟩ | ⟨_, hlo, hhi⟩ | ⟨_, _, hx⟩
      · simp only [apexV] at hx; omega
      · simp only [apexV] at hx; omega
      · have hmul : (r - 1) * m + m = r * m := by
          have : r - 1 + 1 = r := by omega
          calc (r - 1) * m + m = (r - 1 + 1) * m := by ring
            _ = r * m := by rw [this]
        refine ⟨⟨w.val - (r - 1) * m, by omega⟩, ?_⟩
        apply Fin.ext
        simp only [layerV]
        omega
      · simp only [apexV] at hx; omega
    · rintro ⟨i, rfl⟩
      exact (generalizedMyc_adj_apex hm hr i).symm
  rw [SimpleGraph.degree, hset,
    Finset.card_image_of_injective _ (fun i j hij => (layerV_inj hm0 hij).2),
    Finset.card_univ, Fintype.card_fin]

private lemma card_pair_layerV {m r : ℕ} (hm : 3 ≤ m) (t : Fin r) (i : Fin m) :
    ({layerV m r t (cycRot (by omega) i), layerV m r t ((cycRot (by omega)).symm i)} :
      Finset (Fin (r * m + 1))).card = 2 := by
  have hne : layerV m r t (cycRot (by omega) i) ≠ layerV m r t ((cycRot (by omega)).symm i) :=
    fun h => cycRot_ne_symm hm i (layerV_inj (by omega) h).2
  rw [Finset.card_pair hne]

private lemma generalizedMyc_degree_layer {m r : ℕ} (hm : 3 ≤ m) (hr : 1 ≤ r)
    (t : Fin r) (i : Fin m) :
    (generalizedMyc m r).degree (layerV m r t i) = if t.val + 1 = r then 3 else 4 := by
  have hm0 : 0 < m := by omega
  set rot := cycRot hm0
  obtain ⟨hd, hmod⟩ := layerV_div_mod hm0 t i
  have hxlt : (layerV m r t i).val < r * m := layerV_lt_rm t i
  -- Helper: any vertex w < r*m equals layerV of its (div, mod)
  have hdecomp : ∀ (w : Fin (r * m + 1)) (hw : w.val < r * m),
      w = layerV m r ⟨w.val / m, (Nat.div_lt_iff_lt_mul hm0).mpr hw⟩
        ⟨w.val % m, Nat.mod_lt _ hm0⟩ := by
    intro w hw
    apply Fin.ext
    simp only [layerV]
    exact (Nat.div_add_mod' w.val m).symm
  -- Helper: adjacent layer-0 vertices at same layer 0
  have hlay0_adj : ∀ (ht0 : t.val = 0) (j : Fin m),
      ((i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) →
      (generalizedMyc m r).Adj (layerV m r t i) (layerV m r t j) := by
    intro ht0 j hj
    refine ⟨hm, hr, Or.inl ⟨?_, ?_, ?_⟩⟩
    · simp only [layerV, ht0, zero_mul, zero_add, i.isLt]
    · simp only [layerV, ht0, zero_mul, zero_add, j.isLt]
    · simp only [layerV, ht0, zero_mul, zero_add]; exact hj
  -- Helper: inter-layer adjacency when |t₁ - t₂| = 1
  have hinter_adj : ∀ (t' : Fin r) (j : Fin m),
      (t'.val = t.val + 1 ∨ t.val = t'.val + 1) →
      ((i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) →
      (generalizedMyc m r).Adj (layerV m r t i) (layerV m r t' j) := by
    intro t' j ht' hj
    obtain ⟨hd', hm'⟩ := layerV_div_mod hm0 t' j
    refine ⟨hm, hr, Or.inr (Or.inl ⟨hxlt, layerV_lt_rm t' j, ?_, ?_⟩)⟩
    · rw [hd, hd']; exact ht'
    · rw [hmod, hm']; exact hj
  split_ifs with htop
  · -- Top layer: t.val + 1 = r (degree 3)
    by_cases hr1 : r = 1
    · -- r = 1: neighbors are layer 0 (rot i), layer 0 (rot.symm i), and apexV
      have ht0 : t.val = 0 := by omega
      have hset : (generalizedMyc m r).neighborFinset (layerV m r t i) =
          {apexV m r, layerV m r t (rot i), layerV m r t (rot.symm i)} := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro ⟨_, _, h⟩
          rcases h with ⟨_, hy, hcyc⟩ | ⟨_, hylt, hlay, _⟩ | ⟨hx, _, _⟩ | ⟨hy, _, _⟩
          · have hw : w = layerV m r t ⟨w.val, hy⟩ := by
              apply Fin.ext; simp only [layerV, ht0, zero_mul, zero_add]
            have hxval : (layerV m r t i).val = i.val := by
              simp only [layerV, ht0, zero_mul, zero_add]
            rw [hxval] at hcyc
            have hrot := (mod_adj_iff_cycRot hm0 i ⟨w.val, hy⟩).mp hcyc
            rcases hrot with h1 | h2
            · exact Or.inr (Or.inl (by rw [hw, h1]))
            · exact Or.inr (Or.inr (by rw [hw, h2]))
          · have hwd : w.val / m < r := (Nat.div_lt_iff_lt_mul hm0).mpr hylt
            rw [hd, ht0] at hlay
            rcases hlay with h1 | h2
            · rw [h1] at hwd; omega
            · exact absurd h2.symm (Nat.succ_ne_zero _)
          · omega
          · exact Or.inl (Fin.ext hy)
        · rintro (rfl | rfl | rfl)
          · have ht_eq : t = ⟨r - 1, by omega⟩ := Fin.ext (by simp only; omega)
            rw [ht_eq]; exact generalizedMyc_adj_apex hm hr i
          · exact hlay0_adj ht0 (rot i) ((mod_adj_iff_cycRot hm0 i (rot i)).mpr (Or.inl rfl))
          · exact hlay0_adj ht0 (rot.symm i)
              ((mod_adj_iff_cycRot hm0 i (rot.symm i)).mpr (Or.inr rfl))
      rw [SimpleGraph.degree, hset, Finset.card_insert_of_notMem, card_pair_layerV hm t i]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(layerV_ne_apexV t (rot i)).symm, (layerV_ne_apexV t (rot.symm i)).symm⟩
    · -- r ≥ 2 and t.val = r - 1: neighbors are layer (r - 2) (rot i, rot.symm i) and apexV
      have htprev : r - 2 < r := by omega
      set tprev : Fin r := ⟨r - 2, htprev⟩
      have hset : (generalizedMyc m r).neighborFinset (layerV m r t i) =
          {apexV m r, layerV m r tprev (rot i), layerV m r tprev (rot.symm i)} := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro ⟨_, _, h⟩
          rcases h with ⟨hx, _, _⟩ | ⟨_, hylt, hlay, hcyc⟩ | ⟨hx, _, _⟩ | ⟨hy, _, _⟩
          · have : (layerV m r t i).val / m = 0 := Nat.div_eq_of_lt hx
            rw [hd] at this; omega
          · have hw := hdecomp w hylt
            have hwdiv : w.val / m = r - 2 := by
              have : w.val / m < r := (Nat.div_lt_iff_lt_mul hm0).mpr hylt
              rw [hd] at hlay; omega
            have ht' : (⟨w.val / m, (Nat.div_lt_iff_lt_mul hm0).mpr hylt⟩ : Fin r) = tprev :=
              Fin.ext hwdiv
            rw [hmod] at hcyc
            have hrot := (mod_adj_iff_cycRot hm0 i ⟨w.val % m, Nat.mod_lt _ hm0⟩).mp hcyc
            rcases hrot with h1 | h2
            · exact Or.inr (Or.inl (by rw [hw, ht', h1]))
            · exact Or.inr (Or.inr (by rw [hw, ht', h2]))
          · omega
          · exact Or.inl (Fin.ext hy)
        · rintro (rfl | rfl | rfl)
          · have ht_eq : t = ⟨r - 1, by omega⟩ := Fin.ext (by simp only; omega)
            rw [ht_eq]; exact generalizedMyc_adj_apex hm hr i
          · exact hinter_adj tprev (rot i) (Or.inr (by simp only [tprev]; omega))
              ((mod_adj_iff_cycRot hm0 i (rot i)).mpr (Or.inl rfl))
          · exact hinter_adj tprev (rot.symm i) (Or.inr (by simp only [tprev]; omega))
              ((mod_adj_iff_cycRot hm0 i (rot.symm i)).mpr (Or.inr rfl))
      rw [SimpleGraph.degree, hset, Finset.card_insert_of_notMem, card_pair_layerV hm tprev i]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(layerV_ne_apexV tprev (rot i)).symm, (layerV_ne_apexV tprev (rot.symm i)).symm⟩
  · -- Non-top layer: t.val + 1 < r (degree 4)
    have htnext : t.val + 1 < r := by omega
    set tnext : Fin r := ⟨t.val + 1, htnext⟩
    by_cases ht0 : t.val = 0
    · -- Layer 0 with r ≥ 2: neighbors are layer 0 (rot, rot.symm) and layer 1 (rot, rot.symm)
      have hset : (generalizedMyc m r).neighborFinset (layerV m r t i) =
          {layerV m r tnext (rot i), layerV m r tnext (rot.symm i),
           layerV m r t (rot i), layerV m r t (rot.symm i)} := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro ⟨_, _, h⟩
          rcases h with ⟨_, hy, hcyc⟩ | ⟨_, hylt, hlay, hcyc⟩ | ⟨hx, _, _⟩ | ⟨_, hxlo, _⟩
          · have hw : w = layerV m r t ⟨w.val, hy⟩ := by
              apply Fin.ext; simp only [layerV, ht0, zero_mul, zero_add]
            have hxval : (layerV m r t i).val = i.val := by
              simp only [layerV, ht0, zero_mul, zero_add]
            rw [hxval] at hcyc
            rcases (mod_adj_iff_cycRot hm0 i ⟨w.val, hy⟩).mp hcyc with h1 | h2
            · exact Or.inr (Or.inr (Or.inl (by rw [hw, h1])))
            · exact Or.inr (Or.inr (Or.inr (by rw [hw, h2])))
          · have hw := hdecomp w hylt
            have hwdiv : w.val / m = t.val + 1 := by
              rw [hd, ht0] at hlay
              rcases hlay with h1 | h2
              · rw [ht0]; exact h1
              · exact absurd h2.symm (Nat.succ_ne_zero _)
            have ht' : (⟨w.val / m, (Nat.div_lt_iff_lt_mul hm0).mpr hylt⟩ : Fin r) = tnext :=
              Fin.ext hwdiv
            rw [hmod] at hcyc
            rcases (mod_adj_iff_cycRot hm0 i ⟨w.val % m, Nat.mod_lt _ hm0⟩).mp hcyc with h1 | h2
            · exact Or.inl (by rw [hw, ht', h1])
            · exact Or.inr (Or.inl (by rw [hw, ht', h2]))
          · omega
          · have : (r - 1) * m ≤ (layerV m r t i).val := hxlo
            have hlt_m : (layerV m r t i).val < m := by
              simp only [layerV, ht0, zero_mul, zero_add, i.isLt]
            have hm_le : m ≤ (r - 1) * m := Nat.le_mul_of_pos_left m (by omega)
            omega
        · rintro (rfl | rfl | rfl | rfl)
          · exact hinter_adj tnext (rot i) (Or.inl rfl)
              ((mod_adj_iff_cycRot hm0 i (rot i)).mpr (Or.inl rfl))
          · exact hinter_adj tnext (rot.symm i) (Or.inl rfl)
              ((mod_adj_iff_cycRot hm0 i (rot.symm i)).mpr (Or.inr rfl))
          · exact hlay0_adj ht0 (rot i) ((mod_adj_iff_cycRot hm0 i (rot i)).mpr (Or.inl rfl))
          · exact hlay0_adj ht0 (rot.symm i)
              ((mod_adj_iff_cycRot hm0 i (rot.symm i)).mpr (Or.inr rfl))
      have ht_ne : tnext ≠ t := fun h => by have := congrArg Fin.val h; simp [tnext] at this
      rw [SimpleGraph.degree, hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        card_pair_layerV hm t i]
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => ht_ne (layerV_inj hm0 h).1, fun h => ht_ne (layerV_inj hm0 h).1⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => cycRot_ne_symm hm i (layerV_inj hm0 h).2,
          fun h => ht_ne (layerV_inj hm0 h).1, fun h => ht_ne (layerV_inj hm0 h).1⟩
    · -- Middle layer: 0 < t.val and t.val + 1 < r
      set tprev : Fin r := ⟨t.val - 1, by omega⟩
      have hset : (generalizedMyc m r).neighborFinset (layerV m r t i) =
          {layerV m r tnext (rot i), layerV m r tnext (rot.symm i),
           layerV m r tprev (rot i), layerV m r tprev (rot.symm i)} := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro ⟨_, _, h⟩
          rcases h with ⟨hx, _, _⟩ | ⟨_, hylt, hlay, hcyc⟩ | ⟨hx, _, _⟩ | ⟨_, hxlo, _⟩
          · have : (layerV m r t i).val / m = 0 := Nat.div_eq_of_lt hx
            rw [hd] at this; omega
          · have hw := hdecomp w hylt
            rw [hd] at hlay
            rw [hmod] at hcyc
            have hrot := (mod_adj_iff_cycRot hm0 i ⟨w.val % m, Nat.mod_lt _ hm0⟩).mp hcyc
            rcases hlay with hup | hdn
            · have ht' : (⟨w.val / m, (Nat.div_lt_iff_lt_mul hm0).mpr hylt⟩ : Fin r) = tnext :=
                Fin.ext hup
              rcases hrot with h1 | h2
              · exact Or.inl (by rw [hw, ht', h1])
              · exact Or.inr (Or.inl (by rw [hw, ht', h2]))
            · have ht' : (⟨w.val / m, (Nat.div_lt_iff_lt_mul hm0).mpr hylt⟩ : Fin r) = tprev :=
                Fin.ext (by simp [tprev]; omega)
              rcases hrot with h1 | h2
              · exact Or.inr (Or.inr (Or.inl (by rw [hw, ht', h1])))
              · exact Or.inr (Or.inr (Or.inr (by rw [hw, ht', h2])))
          · omega
          · have hdiv : r - 1 ≤ (layerV m r t i).val / m :=
              (Nat.le_div_iff_mul_le hm0).mpr hxlo
            rw [hd] at hdiv; omega
        · rintro (rfl | rfl | rfl | rfl)
          · exact hinter_adj tnext (rot i) (Or.inl rfl)
              ((mod_adj_iff_cycRot hm0 i (rot i)).mpr (Or.inl rfl))
          · exact hinter_adj tnext (rot.symm i) (Or.inl rfl)
              ((mod_adj_iff_cycRot hm0 i (rot.symm i)).mpr (Or.inr rfl))
          · exact hinter_adj tprev (rot i) (Or.inr (by simp [tprev]; omega))
              ((mod_adj_iff_cycRot hm0 i (rot i)).mpr (Or.inl rfl))
          · exact hinter_adj tprev (rot.symm i) (Or.inr (by simp [tprev]; omega))
              ((mod_adj_iff_cycRot hm0 i (rot.symm i)).mpr (Or.inr rfl))
      have ht_ne : tnext ≠ tprev := fun h => by
        have := congrArg Fin.val h; simp [tnext, tprev] at this; omega
      rw [SimpleGraph.degree, hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        card_pair_layerV hm tprev i]
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => ht_ne (layerV_inj hm0 h).1, fun h => ht_ne (layerV_inj hm0 h).1⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => cycRot_ne_symm hm i (layerV_inj hm0 h).2,
          fun h => ht_ne (layerV_inj hm0 h).1, fun h => ht_ne (layerV_inj hm0 h).1⟩

private def layerProdEquiv (m r : ℕ) (hm : 0 < m) : Fin r × Fin m ≃ Fin (r * m) where
  toFun p := ⟨p.1.val * m + p.2.val, by
    have ht : p.1.val + 1 ≤ r := p.1.isLt
    have hmul : (p.1.val + 1) * m ≤ r * m := Nat.mul_le_mul_right m ht
    have hi := p.2.isLt
    have hlin : p.1.val * m + m = (p.1.val + 1) * m := by ring
    omega⟩
  invFun w := ⟨⟨w.val / m, (Nat.div_lt_iff_lt_mul hm).mpr w.isLt⟩, ⟨w.val % m, Nat.mod_lt _ hm⟩⟩
  left_inv p := by
    apply Prod.ext <;> apply Fin.ext <;> dsimp only
    · rw [Nat.mul_comm p.1.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt p.2.isLt, add_zero]
    · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.2.isLt]
  right_inv w := by
    apply Fin.ext
    dsimp only
    rw [Nat.mul_comm, Nat.div_add_mod]

/-- `[PROVED]` Exact edge count of the generalized Mycielskian $M_r(C_m)$: for all $m \ge 3$ and
$r \ge 1$, $|E(M_r(C_m))| = 2 r m$. -/
theorem generalizedMyc_edge_count {m r : ℕ} (hm : 3 ≤ m) (hr : 1 ≤ r) :
    (generalizedMyc m r).edgeFinset.card = 2 * r * m := by
  have hm0 : 0 < m := by omega
  have h2 : 2 * (generalizedMyc m r).edgeFinset.card =
      ∑ v : Fin (r * m + 1), (generalizedMyc m r).degree v :=
    (SimpleGraph.sum_degrees_eq_twice_card_edges (generalizedMyc m r)).symm
  rw [Fin.sum_univ_castSucc] at h2
  have hapex : (Fin.last (r * m) : Fin (r * m + 1)) = apexV m r := rfl
  rw [hapex, generalizedMyc_degree_apex hm hr] at h2
  have hcast : (∑ v : Fin (r * m), (generalizedMyc m r).degree v.castSucc) =
      ∑ p : Fin r × Fin m, (generalizedMyc m r).degree (layerV m r p.1 p.2) := by
    refine (Equiv.sum_comp (layerProdEquiv m r hm0)
      (fun v : Fin (r * m) => (generalizedMyc m r).degree v.castSucc)).symm.trans ?_
    refine Finset.sum_congr rfl fun p _ => ?_
    rfl
  rw [hcast, Fintype.sum_prod_type] at h2
  have hlayers : (∑ t : Fin r, ∑ i : Fin m, (generalizedMyc m r).degree (layerV m r t i)) =
      m * (4 * (r - 1) + 3) := by
    have hinner : ∀ t : Fin r,
        (∑ i : Fin m, (generalizedMyc m r).degree (layerV m r t i)) =
        m * (if t.val + 1 = r then 3 else 4) := by
      intro t
      rw [Finset.sum_congr rfl fun i _ => generalizedMyc_degree_layer hm hr t i,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Finset.sum_congr rfl fun t _ => hinner t, ← Finset.mul_sum]
    congr 1
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    rw [Fin.sum_univ_castSucc]
    have hlast : ((Fin.last r' : Fin (r' + 1)).val + 1 = r' + 1) := rfl
    rw [if_pos hlast]
    have hinit : (∑ t : Fin r', if (t.castSucc : Fin (r' + 1)).val + 1 = r' + 1 then 3 else 4) =
        ∑ _t : Fin r', (4 : ℕ) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [if_neg]
      simp only [Fin.val_castSucc]
      omega
    rw [hinit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  rw [hlayers] at h2
  have h4rm : m * (4 * (r - 1) + 3) + m = 2 * (2 * r * m) := by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    rw [Nat.succ_eq_add_one]
    have hsub : r' + 1 - 1 = r' := by omega
    rw [hsub]
    ring
  omega

/-- The exact 22-vertex, 42-edge OpenGoat `A-395` witness graph $M_3(C_7)$, which empirically
defeats degree-4 $\mathbb{F}_3$ Polynomial Calculus (rank-9,338 degree-4 certificate cited from
OpenGoat `A-395`). -/
def a395Graph : SimpleGraph (Fin 22) := generalizedMyc 7 3

instance instDecidableA395Graph : DecidableRel a395Graph.Adj :=
  instDecidableGeneralizedMyc 7 3

/-- `[PROVED]` The 22-vertex OpenGoat `A-395` graph $M_3(C_7)$ is not 3-colorable. -/
theorem a395Graph_not_threeColorable : ¬ ThreeColorable a395Graph :=
  generalizedMyc_not_threeColorable (k := 3) (r := 3) (by omega) (by omega)

/-- `[PROVED]` The 22-vertex OpenGoat `A-395` graph $M_3(C_7)$ has exactly 42 edges
(7 cycle edges + 14 edges between layers 0–1 + 14 edges between layers 1–2 + 7 apex edges). -/
theorem a395Graph_edge_count : a395Graph.edgeFinset.card = 42 :=
  generalizedMyc_edge_count (m := 7) (r := 3) (by omega) (by omega)

end Part4

end ComplexityTheory.PolynomialCalculusColoring
