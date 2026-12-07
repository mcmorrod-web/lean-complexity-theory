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
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import LeanComplexity.PolynomialCalculusColoring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial Calculus Degree Lower Bounds & Reduction Operators (`[PROVED]`, `[BARRIER]`)

This module develops general **Polynomial Calculus (PC)** over arbitrary fields together with
unconditional degree lower bounds via linear reduction operators (Razborov 1998;
Mikša–Nordström 2015), closing open remarks from OpenGoat `A-395` / `READING.md` and proving
unconditional Tseitin PC degree lower bounds (Grigoriev 1998; Buss–Grigoriev–Impagliazzo–Pitassi
2001) on general expanders and explicit 2D and 3D tori.

## Structure & Epistemic Status

1. **Part 1 — General Polynomial Calculus & Linear Reduction Operator Criterion (`[PROVED]`):**
   - `PCDerives` over an arbitrary field `F` and variable type `σ`, with degree bounds,
     monotonicity, closure under ring operations, and soundness (`pc_sound`).
   - Exact bridge `pc1Derives_iff_pcDerives` to `PC1Derives` from
     `LeanComplexity.PolynomialCalculusColoring`.
   - Subspace ideal-closure criterion (`pc_no_refutation_of_subspace`), linear reduction operator
     criterion (`pc_no_refutation_of_reduction_op`), and textbook Mikša–Nordström (2015, Lemma 3.15)
     criterion (`pc_no_refutation_of_miksa_nordstrom`).

2. **Part 2 — Closing OpenGoat `A-395` Remarks: Completeness & Triangle-Free Degree-3 Barrier
   (`[PROVED]`, `[BARRIER]`):**
   - Explicit degree-$2n$ (and $2n + 1$) completeness of 1-variable $\mathbb{F}_3$ PC for every
     non-3-colorable $n$-vertex graph (`pc1_complete_deg_two_mul`,
     `pc1_complete_deg_two_mul_add_one`) via Lagrange indicators.
   - Closed-form degree-3 lower bound for all triangle-free graphs (`triangleFree_no_pc1_deg3`),
     instantiated on the generalized Mycielskian family $M_r(C_{2k+1})$ ($k \ge 2, r \ge 2$), the
     11-vertex Grötzsch graph $M_2(C_5)$, and the 22-vertex `A-395` graph $M_3(C_7)$.

3. **Part 3 — Unconditional Tseitin PC Degree Lower Bounds (`[PROVED]`):**
   - $\pm 1$ Tseitin encoding on finite simple graphs over any field `F` (`tseitinBoolAxiom`,
     `tseitinVertexAxiom`, `tseitinAxioms`), unsatisfiability for odd total charge when
     `(2 : F) ≠ 0` (`tseitin_unsat`), and the general Grigoriev/BGIP cut-gap lower bound
     (`tseitin_pc_degree_lb`) proved via `pc_no_refutation_of_miksa_nordstrom`.
   - Explicit linear $\Omega(n)$ expander corollary (`tseitin_expander_linear_degree_lb`).

4. **Part 4 — Explicit 2D and 3D Torus Tseitin Lower Bounds (`[PROVED]`):**
   - 2D torus $C_m \square C_m$: linear isoperimetric inequality and unconditional
     $\Omega(\sqrt{N})$ degree lower bound `torus2D_tseitin_pc_degree_lb` ($D = m / 2$).
   - 3D torus $C_m \square C_m \square C_m$: slice cut-gap theorem `torus3D_cut_gap` and
     unconditional $\Omega(N^{2/3})$ degree lower bound `torus3D_tseitin_pc_degree_lb`
     ($D = m^2 / 10$) with explicit unsatisfiable witness `torus3D_tseitin_unsat_and_hard`.

## References

- A. A. Razborov, *Lower bounds for the polynomial calculus*, Computational Complexity 7 (1998),
  291–324.
- D. Grigoriev, *Tseitin's tautologies and lower bounds for Nullstellensatz proofs*, FOCS 1998,
  648–652.
- S. Buss, D. Grigoriev, R. Impagliazzo, and T. Pitassi, *Linear gaps between degrees for the
  polynomial calculus modulo distinct primes*, JCSS 62 (2001), 267–289.
- M. Mikša and J. Nordström, *A generalized method for proving polynomial calculus degree lower
  bounds*, CCC 2015, 467–487.
-/

@[expose] public section

namespace ComplexityTheory.PolynomialCalculusLowerBounds

open MvPolynomial
open ComplexityTheory.PolynomialCalculusColoring

/-! ## Private Algebraic Helpers -/

private lemma totalDegree_C_mul_le_field {σ F : Type*} [Field F] (c : F)
    (p : MvPolynomial σ F) : (C c * p).totalDegree ≤ p.totalDegree := by
  calc (C c * p).totalDegree
      ≤ (C c).totalDegree + p.totalDegree := totalDegree_mul _ _
    _ = p.totalDegree := by rw [totalDegree_C, zero_add]

private lemma totalDegree_neg_le_field {σ F : Type*} [Field F]
    (p : MvPolynomial σ F) : (-p).totalDegree ≤ p.totalDegree := by
  have h : -p = C (-1 : F) * p := by simp
  rw [h]
  exact totalDegree_C_mul_le_field (-1) p

private lemma totalDegree_sub_le_field {σ F : Type*} [Field F]
    (p q : MvPolynomial σ F) : (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  calc (p + -q).totalDegree
      ≤ max p.totalDegree (-q).totalDegree := totalDegree_add _ _
    _ ≤ max p.totalDegree q.totalDegree := max_le_max_left _ (totalDegree_neg_le_field q)

private lemma totalDegree_X_le_one_field {σ F : Type*} [Field F] (v : σ) :
    (X v : MvPolynomial σ F).totalDegree ≤ 1 := by
  rw [totalDegree_X]

private lemma totalDegree_X_mul_ge_field {σ F : Type*} [Field F] (v : σ)
    {p : MvPolynomial σ F} (hp : p ≠ 0) :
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

private lemma three_eq_zero_mv {σ : Type*} : (3 : MvPolynomial σ (ZMod 3)) = 0 := by
  rw [← map_ofNat (MvPolynomial.C (R := ZMod 3) (σ := σ))]
  have h3 : (3 : ZMod 3) = 0 := by decide
  rw [h3, map_zero]

private lemma one_eq_monomial_zero {σ R : Type*} [CommSemiring R] :
    (1 : MvPolynomial σ R) = monomial 0 1 := by
  rw [MvPolynomial.monomial_zero', map_one]

/-- Construct an `F`-linear map out of `MvPolynomial σ F` by specifying its values on monomials. -/
private noncomputable def mvLinearMap {σ F M : Type*} [CommRing F] [AddCommGroup M] [Module F M]
    (f : (σ →₀ ℕ) → M) : MvPolynomial σ F →ₗ[F] M where
  toFun p := ∑ m ∈ p.support, coeff m p • f m
  map_add' p q := by
    classical
    have hp : ∑ m ∈ p.support, coeff m p • f m = ∑ m ∈ p.support ∪ q.support, coeff m p • f m := by
      refine Finset.sum_subset Finset.subset_union_left fun m _ hm => ?_
      rw [MvPolynomial.notMem_support_iff.mp hm, zero_smul]
    have hq : ∑ m ∈ q.support, coeff m q • f m = ∑ m ∈ p.support ∪ q.support, coeff m q • f m := by
      refine Finset.sum_subset Finset.subset_union_right fun m _ hm => ?_
      rw [MvPolynomial.notMem_support_iff.mp hm, zero_smul]
    have hpq : ∑ m ∈ (p + q).support, coeff m (p + q) • f m =
        ∑ m ∈ p.support ∪ q.support, coeff m (p + q) • f m := by
      refine Finset.sum_subset MvPolynomial.support_add fun m _ hm => ?_
      rw [MvPolynomial.notMem_support_iff.mp hm, zero_smul]
    rw [hp, hq, hpq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [coeff_add, add_smul]
  map_smul' c p := by
    simp only [RingHom.id_apply]
    have hcp : (c • p).support ⊆ p.support := fun m hm => by
      have hne := MvPolynomial.mem_support_iff.mp hm
      rw [MvPolynomial.coeff_smul, smul_eq_mul] at hne
      exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)
    have h1 : ∑ m ∈ (c • p).support, coeff m (c • p) • f m =
        ∑ m ∈ p.support, coeff m (c • p) • f m := by
      refine Finset.sum_subset hcp fun m _ hm => ?_
      rw [MvPolynomial.notMem_support_iff.mp hm, zero_smul]
    rw [h1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul]

private lemma mvLinearMap_monomial {σ F M : Type*} [CommRing F] [AddCommGroup M] [Module F M]
    (f : (σ →₀ ℕ) → M) (m : σ →₀ ℕ) (c : F) :
    mvLinearMap f (monomial m c) = c • f m := by
  classical
  change ∑ d ∈ (monomial m c).support, coeff d (monomial m c) • f d = c • f m
  by_cases hc : c = 0
  · subst hc; simp
  · rw [MvPolynomial.support_monomial, if_neg hc, Finset.sum_singleton, coeff_monomial, if_pos rfl]

/-! ## Part 1: General Polynomial Calculus & Linear Reduction Operators (`[PROVED]`) -/

section Part1

/-- Degree-$D$ Polynomial Calculus derivability over an arbitrary field `F` from an axiom set
`Axioms : Set (MvPolynomial σ F)`. -/
inductive PCDerives {σ F : Type*} [Field F] (Axioms : Set (MvPolynomial σ F)) (D : ℕ) :
    MvPolynomial σ F → Prop where
  | axiom_mem {p : MvPolynomial σ F} :
      p ∈ Axioms → p.totalDegree ≤ D → PCDerives Axioms D p
  | add {p q : MvPolynomial σ F} :
      PCDerives Axioms D p → PCDerives Axioms D q → PCDerives Axioms D (p + q)
  | smul (c : F) {p : MvPolynomial σ F} :
      PCDerives Axioms D p → PCDerives Axioms D (C c * p)
  | mulX (v : σ) {p : MvPolynomial σ F} :
      PCDerives Axioms D p → (X v * p).totalDegree ≤ D → PCDerives Axioms D (X v * p)

/-- `[PROVED]` Every polynomial derived in degree-$D$ PC has total degree at most `D`. -/
theorem pcDerives_totalDegree_le {σ F : Type*} [Field F]
    {Axioms : Set (MvPolynomial σ F)} {D : ℕ} {p : MvPolynomial σ F}
    (h : PCDerives Axioms D p) : p.totalDegree ≤ D := by
  induction h with
  | axiom_mem _ hdeg => exact hdeg
  | add _ _ ihp ihq => exact (totalDegree_add _ _).trans (max_le ihp ihq)
  | smul c _ ih => exact (totalDegree_C_mul_le_field c _).trans ih
  | mulX _ _ hdeg _ => exact hdeg

/-- `[PROVED]` Degree monotonicity of general PC derivability. -/
theorem pcDerives_mono_deg {σ F : Type*} [Field F]
    {Axioms : Set (MvPolynomial σ F)} {D₁ D₂ : ℕ} {p : MvPolynomial σ F}
    (hle : D₁ ≤ D₂) (h : PCDerives Axioms D₁ p) : PCDerives Axioms D₂ p := by
  induction h with
  | axiom_mem ha hdeg => exact .axiom_mem ha (hdeg.trans hle)
  | add _ _ ihp ihq => exact .add ihp ihq
  | smul c _ ih => exact .smul c ih
  | mulX v _ hdeg ih => exact .mulX v ih (hdeg.trans hle)

/-- `[PROVED]` Axiom monotonicity of general PC derivability. -/
theorem pcDerives_mono_axioms {σ F : Type*} [Field F]
    {Axioms₁ Axioms₂ : Set (MvPolynomial σ F)} {D : ℕ} {p : MvPolynomial σ F}
    (hsub : Axioms₁ ⊆ Axioms₂) (h : PCDerives Axioms₁ D p) : PCDerives Axioms₂ D p := by
  induction h with
  | axiom_mem ha hdeg => exact .axiom_mem (hsub ha) hdeg
  | add _ _ ihp ihq => exact .add ihp ihq
  | smul c _ ih => exact .smul c ih
  | mulX v _ hdeg ih => exact .mulX v ih hdeg

/-- `[PROVED]` Zero is derivable whenever any derivation exists. -/
theorem pcDerives_zero {σ F : Type*} [Field F]
    {Axioms : Set (MvPolynomial σ F)} {D : ℕ} {p : MvPolynomial σ F}
    (hp : PCDerives Axioms D p) : PCDerives Axioms D 0 := by
  have h0 : (0 : MvPolynomial σ F) = C (0 : F) * p := by simp
  rw [h0]
  exact .smul 0 hp

/-- `[PROVED]` Negation closure of general PC derivability. -/
theorem pcDerives_neg {σ F : Type*} [Field F]
    {Axioms : Set (MvPolynomial σ F)} {D : ℕ} {p : MvPolynomial σ F}
    (hp : PCDerives Axioms D p) : PCDerives Axioms D (-p) := by
  have h : -p = C (-1 : F) * p := by simp
  rw [h]
  exact .smul (-1) hp

/-- `[PROVED]` Subtraction closure of general PC derivability. -/
theorem pcDerives_sub {σ F : Type*} [Field F]
    {Axioms : Set (MvPolynomial σ F)} {D : ℕ} {p q : MvPolynomial σ F}
    (hp : PCDerives Axioms D p) (hq : PCDerives Axioms D q) :
    PCDerives Axioms D (p - q) := by
  rw [sub_eq_add_neg]
  exact .add hp (pcDerives_neg hq)

private lemma pcDerives_monomial_mul {σ F : Type*} [Field F]
    {Axioms : Set (MvPolynomial σ F)} {D : ℕ}
    (d : σ →₀ ℕ) {p : MvPolynomial σ F}
    (hp : PCDerives Axioms D p)
    (hdeg : d.sum (fun _ e => e) + p.totalDegree ≤ D) :
    PCDerives Axioms D (monomial d 1 * p) := by
  induction d using Finsupp.induction with
  | zero =>
    simpa [MvPolynomial.monomial_zero'] using hp
  | single_add v k d _ _ ih =>
    have hsum : (Finsupp.single v k + d).sum (fun _ e => e) =
        k + d.sum (fun _ e => e) := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl]
    rw [hsum] at hdeg
    have ih' : PCDerives Axioms D (monomial d 1 * p) := ih (by omega)
    have hpow : ∀ j : ℕ, j ≤ k → PCDerives Axioms D (X v ^ j * (monomial d 1 * p)) := by
      intro j hj
      induction j with
      | zero => simpa using ih'
      | succ j ihj =>
        have hstep : X v ^ (j + 1) * (monomial d 1 * p) =
            X v * (X v ^ j * (monomial d 1 * p)) := by ring
        rw [hstep]
        refine .mulX v (ihj (by omega)) ?_
        calc (X v * (X v ^ j * (monomial d 1 * p))).totalDegree
            ≤ (X v : MvPolynomial σ F).totalDegree +
                (X v ^ j * (monomial d 1 * p)).totalDegree :=
              totalDegree_mul _ _
          _ ≤ 1 + ((X v ^ j : MvPolynomial σ F).totalDegree +
                (monomial d (1 : F) * p).totalDegree) :=
              Nat.add_le_add (totalDegree_X_le_one_field v) (totalDegree_mul _ _)
          _ ≤ 1 + (j * (X v : MvPolynomial σ F).totalDegree +
                ((monomial d (1 : F)).totalDegree + p.totalDegree)) :=
              Nat.add_le_add_left
                (Nat.add_le_add (totalDegree_pow (X v : MvPolynomial σ F) j)
                  (totalDegree_mul (monomial d (1 : F)) p)) 1
          _ ≤ 1 + (j * 1 + (d.sum (fun _ e => e) + p.totalDegree)) := by
              refine Nat.add_le_add_left (Nat.add_le_add ?_ (Nat.add_le_add_right ?_ _)) 1
              · rw [totalDegree_X]
              · exact totalDegree_monomial_le d (1 : F)
          _ ≤ D := by omega
    have hmon : monomial (Finsupp.single v k + d) (1 : F) * p =
        X v ^ k * (monomial d 1 * p) := by
      rw [← mul_assoc]
      congr 1
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one]
    rw [hmon]
    exact hpow k le_rfl

/-- `[PROVED]` Left multiplication by any polynomial `q` whose degree sum with `p` stays within `D`. -/
theorem pcDerives_mul_left {σ F : Type*} [Field F]
    {Axioms : Set (MvPolynomial σ F)} {D : ℕ}
    (q : MvPolynomial σ F) {p : MvPolynomial σ F}
    (hp : PCDerives Axioms D p)
    (hdeg : q.totalDegree + p.totalDegree ≤ D) :
    PCDerives Axioms D (q * p) := by
  by_cases hq : q = 0
  · subst hq
    simpa using pcDerives_zero hp
  · have hne : q.support.Nonempty := MvPolynomial.support_nonempty.mpr hq
    have hdecomp : q * p = ∑ d ∈ q.support, C (coeff d q) * (monomial d 1 * p) := by
      conv_lhs => rw [q.as_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← mul_assoc, MvPolynomial.C_mul_monomial, mul_one]
    rw [hdecomp]
    have hterm : ∀ d ∈ q.support, PCDerives Axioms D (C (coeff d q) * (monomial d 1 * p)) := by
      intro d hd
      have hdle : d.sum (fun _ e => e) ≤ q.totalDegree := MvPolynomial.le_totalDegree hd
      exact .smul (coeff d q) (pcDerives_monomial_mul d hp (by omega))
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

/-- `[PROVED]` Every PC-derivable polynomial vanishes on every common root of `Axioms`. -/
theorem pcDerives_eval_zero {σ F : Type*} [Field F]
    {Axioms : Set (MvPolynomial σ F)} {D : ℕ}
    {α : σ → F} {p : MvPolynomial σ F}
    (hα : ∀ a ∈ Axioms, eval α a = 0) (hp : PCDerives Axioms D p) :
    eval α p = 0 := by
  induction hp with
  | axiom_mem ha _ => exact hα _ ha
  | add _ _ ihp ihq => rw [map_add, ihp, ihq, add_zero]
  | smul c _ ih => rw [map_mul, eval_C, ih, mul_zero]
  | mulX v _ _ ih => rw [map_mul, eval_X, ih, mul_zero]

/-- `[PROVED]` Soundness of general Polynomial Calculus: deriving `1` certifies unsatisfiability
of the axiom system over `F`. -/
theorem pc_sound {σ F : Type*} [Field F]
    {Axioms : Set (MvPolynomial σ F)} {D : ℕ}
    (h : PCDerives Axioms D 1) : ¬ ∃ α : σ → F, ∀ a ∈ Axioms, eval α a = 0 := by
  rintro ⟨α, hα⟩
  have h0 := pcDerives_eval_zero hα h
  rw [map_one] at h0
  exact one_ne_zero h0

/-- The 1-variable $\mathbb{F}_3$ 3-coloring PC axiom set for a finite simple graph `G`. -/
def pc1Axioms {n : ℕ} (G : SimpleGraph (Fin n)) : Set (MvPolynomial (Fin n) (ZMod 3)) :=
  {p | ∃ u v, G.Adj u v ∧ p = edgeAxiom1 u v} ∪ {p | ∃ v, p = fieldAxiom1 v}

private lemma ring_char3_edge_expand {R : Type*} [CommRing R] (h3 : (3 : R) = 0) (a b : R) :
    (a - b) ^ 2 - 1 = a ^ 2 + a * b + b ^ 2 - 1 := by
  calc (a - b) ^ 2 - 1 = (a ^ 2 + a * b + b ^ 2 - 1) - 3 * (a * b) := by ring
    _ = a ^ 2 + a * b + b ^ 2 - 1 := by rw [h3]; ring

private lemma edgeAxiom1_expand {n : ℕ} (u v : Fin n) :
    edgeAxiom1 u v = X u ^ 2 + X u * X v + X v ^ 2 - 1 :=
  ring_char3_edge_expand three_eq_zero_mv (X u) (X v)

private lemma edgeAxiom1_totalDegree_eq {n : ℕ} {u v : Fin n} (hne : u ≠ v) :
    (edgeAxiom1 u v).totalDegree = 2 := by
  refine le_antisymm (edgeAxiom1_totalDegree_le u v) ?_
  have hcoeff : coeff (Finsupp.single u 2) (edgeAxiom1 u v) = 1 := by
    rw [edgeAxiom1_expand]
    have h1 : (X u ^ 2 : MvPolynomial (Fin n) (ZMod 3)) = monomial (Finsupp.single u 2) 1 := by
      rw [MvPolynomial.X_pow_eq_monomial]
    have h2 : (X u * X v : MvPolynomial (Fin n) (ZMod 3)) =
        monomial (Finsupp.single u 1 + Finsupp.single v 1) 1 := by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
    have h3 : (X v ^ 2 : MvPolynomial (Fin n) (ZMod 3)) = monomial (Finsupp.single v 2) 1 := by
      rw [MvPolynomial.X_pow_eq_monomial]
    rw [h1, h2, h3, one_eq_monomial_zero]
    simp only [sub_eq_add_neg, coeff_add, coeff_neg, coeff_monomial]
    have hne1 : Finsupp.single u 1 + Finsupp.single v 1 ≠ Finsupp.single u 2 := by
      intro heq
      have := Finsupp.ext_iff.mp heq u
      simp [hne] at this
    have hne2 : Finsupp.single v 2 ≠ Finsupp.single u 2 := by
      intro heq
      have := Finsupp.ext_iff.mp heq u
      simp [hne] at this
    have hne3 : (0 : Fin n →₀ ℕ) ≠ Finsupp.single u 2 := by
      intro heq
      have := Finsupp.ext_iff.mp heq u
      simp at this
    simp [hne1, hne2, hne3]
  have hmem : Finsupp.single u 2 ∈ (edgeAxiom1 u v).support :=
    MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; decide)
  have hle := MvPolynomial.le_totalDegree hmem
  rw [Finsupp.sum_single_index rfl] at hle
  exact hle

private lemma fieldAxiom1_totalDegree_eq {n : ℕ} (v : Fin n) :
    (fieldAxiom1 v).totalDegree = 3 := by
  refine le_antisymm (fieldAxiom1_totalDegree_le v) ?_
  have hcoeff : coeff (Finsupp.single v 3) (fieldAxiom1 v) = 1 := by
    unfold fieldAxiom1
    have h1 : (X v ^ 3 : MvPolynomial (Fin n) (ZMod 3)) = monomial (Finsupp.single v 3) 1 := by
      rw [MvPolynomial.X_pow_eq_monomial]
    have h2 : (X v : MvPolynomial (Fin n) (ZMod 3)) = monomial (Finsupp.single v 1) 1 := rfl
    rw [h1, h2, sub_eq_add_neg, coeff_add, coeff_neg, coeff_monomial, coeff_monomial]
    have hne : Finsupp.single v 1 ≠ Finsupp.single v 3 := by
      intro heq
      have := Finsupp.ext_iff.mp heq v
      simp at this
    simp [hne]
  have hmem : Finsupp.single v 3 ∈ (fieldAxiom1 v).support :=
    MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; decide)
  have hle := MvPolynomial.le_totalDegree hmem
  rw [Finsupp.sum_single_index rfl] at hle
  exact hle

/-- `[PROVED]` Exact equivalence between `PC1Derives G D p` and general `PCDerives (pc1Axioms G) D p`. -/
theorem pc1Derives_iff_pcDerives {n : ℕ} (G : SimpleGraph (Fin n)) (D : ℕ)
    (p : MvPolynomial (Fin n) (ZMod 3)) :
    PC1Derives G D p ↔ PCDerives (pc1Axioms G) D p := by
  constructor
  · intro h
    induction h with
    | @edge u v hadj hD =>
      exact .axiom_mem (Or.inl ⟨u, v, hadj, rfl⟩) ((edgeAxiom1_totalDegree_le u v).trans hD)
    | field v hD =>
      exact .axiom_mem (Or.inr ⟨v, rfl⟩) ((fieldAxiom1_totalDegree_le v).trans hD)
    | add _ _ ihp ihq => exact .add ihp ihq
    | smul c _ ih => exact .smul c ih
    | mulX v _ hdeg ih => exact .mulX v ih hdeg
  · intro h
    induction h with
    | axiom_mem ha hdeg =>
      rcases ha with ⟨u, v, hadj, rfl⟩ | ⟨v, rfl⟩
      · rw [edgeAxiom1_totalDegree_eq (G.ne_of_adj hadj)] at hdeg
        exact .edge hadj hdeg
      · rw [fieldAxiom1_totalDegree_eq v] at hdeg
        exact .field v hdeg
    | add _ _ ihp ihq => exact .add ihp ihq
    | smul c _ ih => exact .smul c ih
    | mulX v _ hdeg ih => exact .mulX v ih hdeg

/-- `[PROVED]` Subspace ideal-closure criterion for Polynomial Calculus degree lower bounds:
any `F`-subspace `W` avoiding `1`, containing all degree-`≤ D` axioms, and closed under
degree-`≤ D` variable multiplication rules out a degree-`D` PC refutation. -/
theorem pc_no_refutation_of_subspace {σ F : Type*} [Field F]
    {Axioms : Set (MvPolynomial σ F)} {D : ℕ}
    (W : Submodule F (MvPolynomial σ F))
    (h1 : (1 : MvPolynomial σ F) ∉ W)
    (hAx : ∀ a ∈ Axioms, a.totalDegree ≤ D → a ∈ W)
    (hmulX : ∀ (v : σ) (p : MvPolynomial σ F),
      p ∈ W → (X v * p).totalDegree ≤ D → X v * p ∈ W) :
    ¬ PCDerives Axioms D 1 := by
  intro href
  have hmem : ∀ {p : MvPolynomial σ F}, PCDerives Axioms D p → p ∈ W := by
    intro p hp
    induction hp with
    | axiom_mem ha hdeg => exact hAx _ ha hdeg
    | add _ _ ihp ihq => exact W.add_mem ihp ihq
    | smul c _ ih =>
      rw [← MvPolynomial.smul_eq_C_mul]
      exact W.smul_mem c ih
    | mulX v _ hdeg ih => exact hmulX v _ ih hdeg
  exact h1 (hmem href)

/-- `[PROVED]` Razborov (1998) linear reduction operator criterion: any `F`-linear map `R` with
`R 1 ≠ 0`, vanishing on degree-`≤ D` axioms, and preserving `ker R` under degree-`≤ D` variable
multiplication certifies `¬ PCDerives Axioms D 1`. -/
theorem pc_no_refutation_of_reduction_op {σ F : Type*} [Field F]
    {Axioms : Set (MvPolynomial σ F)} {D : ℕ}
    (R : MvPolynomial σ F →ₗ[F] MvPolynomial σ F)
    (h1 : R 1 ≠ 0)
    (hAx : ∀ a ∈ Axioms, a.totalDegree ≤ D → R a = 0)
    (hmulX : ∀ (v : σ) (p : MvPolynomial σ F),
      R p = 0 → (X v * p).totalDegree ≤ D → R (X v * p) = 0) :
    ¬ PCDerives Axioms D 1 :=
  pc_no_refutation_of_subspace (LinearMap.ker R) h1 hAx hmulX

/-- `[PROVED]` Mikša–Nordström (2015, Lemma 3.15) textbook reduction operator criterion:
if `R` is an `F`-linear map with `R 1 ≠ 0`, `R a = 0` on every degree-`≤ D` axiom `a`, and
`R (X v * p) = R (X v * R p)` whenever `(X v * p).totalDegree ≤ D`, then
`¬ PCDerives Axioms D 1`. -/
theorem pc_no_refutation_of_miksa_nordstrom {σ F : Type*} [Field F]
    {Axioms : Set (MvPolynomial σ F)} {D : ℕ}
    (R : MvPolynomial σ F →ₗ[F] MvPolynomial σ F)
    (h1 : R 1 ≠ 0)
    (hAx : ∀ a ∈ Axioms, a.totalDegree ≤ D → R a = 0)
    (hred : ∀ (v : σ) (p : MvPolynomial σ F),
      (X v * p).totalDegree ≤ D → R (X v * p) = R (X v * R p)) :
    ¬ PCDerives Axioms D 1 :=
  pc_no_refutation_of_reduction_op R h1 hAx fun v p hp hdeg => by
    rw [hred v p hdeg, hp, mul_zero, map_zero]

end Part1

/-! ## Part 2: OpenGoat `A-395` Completeness & Triangle-Free Degree-3 Barrier (`[PROVED]`, `[BARRIER]`) -/

section Part2

/-- The Lagrange indicator polynomial $\prod_{i=0}^{n-1} (1 - (x_i - a_i)^2)$ over $\mathbb{F}_3$
for a coloring assignment `a : Fin n → ZMod 3`. -/
noncomputable def lagrangeIndicator {n : ℕ} (a : Fin n → ZMod 3) :
    MvPolynomial (Fin n) (ZMod 3) :=
  ∏ i : Fin n, (1 - (X i - C (a i)) ^ 2)

private lemma ring_char3_indicator_sum {R : Type*} [CommRing R] (h3 : (3 : R) = 0) (x : R) :
    (1 - (x - 0) ^ 2) + (1 - (x - 1) ^ 2) + (1 - (x - 2) ^ 2) = 1 := by
  calc (1 - (x - 0) ^ 2) + (1 - (x - 1) ^ 2) + (1 - (x - 2) ^ 2)
      = 1 - 3 * (x ^ 2 - 2 * x + 1) := by ring
    _ = 1 := by rw [h3]; ring

private lemma sum_zmod3_indicator_single {n : ℕ} (i : Fin n) :
    (∑ c : ZMod 3, (1 - (X i - C c) ^ 2 : MvPolynomial (Fin n) (ZMod 3))) = 1 := by
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have hc0 : C (0 : ZMod 3) = (0 : MvPolynomial (Fin n) (ZMod 3)) := map_zero _
  have hc1 : C (1 : ZMod 3) = (1 : MvPolynomial (Fin n) (ZMod 3)) := map_one _
  have hc2 : C (2 : ZMod 3) = (2 : MvPolynomial (Fin n) (ZMod 3)) := map_ofNat _ 2
  rw [hc0, hc1, hc2, ← add_assoc]
  exact ring_char3_indicator_sum three_eq_zero_mv (X i)

/-- `[PROVED]` Exact polynomial partition of unity in $\mathbb{F}_3[x_0, \dots, x_{n-1}]$:
the Lagrange indicators over all $3^n$ assignments sum identically to `1`. -/
theorem sum_lagrangeIndicator {n : ℕ} :
    (∑ a : Fin n → ZMod 3, lagrangeIndicator a) = 1 := by
  unfold lagrangeIndicator
  rw [← Fintype.prod_sum (fun (i : Fin n) (c : ZMod 3) => (1 - (X i - C c) ^ 2 : MvPolynomial (Fin n) (ZMod 3)))]
  exact Finset.prod_eq_one fun i _ => sum_zmod3_indicator_single i

private lemma zmod3_pow3_sub_self (c : ZMod 3) : c ^ 3 - c = 0 := by
  revert c; decide

private lemma ring_char3_cube_shift {R : Type*} [CommRing R] (h3 : (3 : R) = 0)
    (x y : R) (hy : y ^ 3 - y = 0) :
    (x - y) ^ 3 - (x - y) = x ^ 3 - x := by
  calc (x - y) ^ 3 - (x - y)
      = (x ^ 3 - x) - (y ^ 3 - y) - 3 * (x * y * (x - y)) := by ring
    _ = x ^ 3 - x := by rw [hy, h3]; ring

private lemma fieldAxiom1_shifted {n : ℕ} (u : Fin n) (c : ZMod 3) :
    (X u - C c : MvPolynomial (Fin n) (ZMod 3)) ^ 3 - (X u - C c) = fieldAxiom1 u := by
  unfold fieldAxiom1
  have hc : (C c : MvPolynomial (Fin n) (ZMod 3)) ^ 3 - C c = 0 := by
    rw [← map_pow, ← map_sub, zmod3_pow3_sub_self, map_zero]
  exact ring_char3_cube_shift three_eq_zero_mv (X u) (C c) hc

private lemma ring_char3_lagrange_edge {R : Type*} [CommRing R] (h3 : (3 : R) = 0) (s t : R) :
    (1 - s ^ 2) * ((s - t) ^ 2 - 1) + (s + t) * (s ^ 3 - s) = -((1 - s ^ 2) * (1 - t ^ 2)) := by
  calc (1 - s ^ 2) * ((s - t) ^ 2 - 1) + (s + t) * (s ^ 3 - s)
      = -((1 - s ^ 2) * (1 - t ^ 2)) + 3 * (s ^ 3 * t - s * t) := by ring
    _ = -((1 - s ^ 2) * (1 - t ^ 2)) := by rw [h3]; ring

private lemma totalDegree_indicator_factor_le {n : ℕ} (i : Fin n) (c : ZMod 3) :
    (1 - (X i - C c : MvPolynomial (Fin n) (ZMod 3)) ^ 2).totalDegree ≤ 2 := by
  refine (totalDegree_sub_le_field _ _).trans (max_le ?_ ?_)
  · rw [totalDegree_one]; omega
  · calc ((X i - C c : MvPolynomial (Fin n) (ZMod 3)) ^ 2).totalDegree
        ≤ 2 * (X i - C c : MvPolynomial (Fin n) (ZMod 3)).totalDegree := totalDegree_pow _ 2
      _ ≤ 2 * 1 := Nat.mul_le_mul_left 2 ((totalDegree_sub_le_field _ _).trans
          (max_le (totalDegree_X_le_one_field i) (by rw [totalDegree_C]; omega)))
      _ = 2 := by omega

private lemma pc1Derives_pair_indicator {n : ℕ} {G : SimpleGraph (Fin n)} {D : ℕ}
    {u v : Fin n} (hadj : G.Adj u v) (c : ZMod 3) (hD : 4 ≤ D) :
    PC1Derives G D (-((1 - (X u - C c) ^ 2) * (1 - (X v - C c) ^ 2))) := by
  set s : MvPolynomial (Fin n) (ZMod 3) := X u - C c
  set t : MvPolynomial (Fin n) (ZMod 3) := X v - C c
  have hs_deg : s.totalDegree ≤ 1 :=
    (totalDegree_sub_le_field _ _).trans
      (max_le (totalDegree_X_le_one_field u) (by rw [totalDegree_C]; omega))
  have ht_deg : t.totalDegree ≤ 1 :=
    (totalDegree_sub_le_field _ _).trans
      (max_le (totalDegree_X_le_one_field v) (by rw [totalDegree_C]; omega))
  have hs2_deg : (1 - s ^ 2).totalDegree ≤ 2 := totalDegree_indicator_factor_le u c
  have h1 : PC1Derives G D ((1 - s ^ 2) * edgeAxiom1 u v) :=
    pc1Derives_mul_left (1 - s ^ 2) (.edge hadj (by omega))
      (by have := edgeAxiom1_totalDegree_le u v
          omega)
  have h2 : PC1Derives G D ((s + t) * fieldAxiom1 u) :=
    pc1Derives_mul_left (s + t) (.field u (by omega))
      (by have hst : (s + t).totalDegree ≤ 1 := (totalDegree_add _ _).trans (max_le hs_deg ht_deg)
          have := fieldAxiom1_totalDegree_le u
          omega)
  have hcomb := PC1Derives.add h1 h2
  have hid : (1 - s ^ 2) * edgeAxiom1 u v + (s + t) * fieldAxiom1 u =
      -((1 - s ^ 2) * (1 - t ^ 2)) := by
    rw [← fieldAxiom1_shifted u c]
    have hsub : (X u - X v : MvPolynomial (Fin n) (ZMod 3)) = s - t := by
      dsimp only [s, t]
      rw [sub_sub_sub_cancel_right]
    have hedge : edgeAxiom1 u v = (s - t) ^ 2 - 1 := by
      unfold edgeAxiom1; rw [hsub]
    rw [hedge]
    exact ring_char3_lagrange_edge three_eq_zero_mv s t
  rwa [hid] at hcomb

private lemma pc1Derives_lagrangeIndicator_of_bad_edge {n : ℕ} {G : SimpleGraph (Fin n)}
    (a : Fin n → ZMod 3) {u v : Fin n} (hadj : G.Adj u v) (heq : a u = a v) :
    PC1Derives G (2 * n) (lagrangeIndicator a) := by
  have hne : u ≠ v := G.ne_of_adj hadj
  have h2n : 2 ≤ n := by
    have hcard : ({u, v} : Finset (Fin n)).card ≤ Finset.univ.card :=
      Finset.card_le_univ _
    rw [Finset.card_pair hne, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  set p0 : MvPolynomial (Fin n) (ZMod 3) :=
    -((1 - (X u - C (a u)) ^ 2) * (1 - (X v - C (a v)) ^ 2))
  have hp0_der : PC1Derives G (2 * n) p0 := by
    dsimp only [p0]
    rw [← heq]
    exact pc1Derives_pair_indicator hadj (a u) (by omega)
  have hp0_deg : p0.totalDegree ≤ 4 := by
    dsimp only [p0]
    refine (totalDegree_neg_le_field _).trans ((totalDegree_mul _ _).trans ?_)
    have := totalDegree_indicator_factor_le u (a u)
    have := totalDegree_indicator_factor_le v (a v)
    omega
  have hind : ∀ (T : Finset (Fin n)), 4 + 2 * T.card ≤ 2 * n →
      PC1Derives G (2 * n) ((∏ i ∈ T, (1 - (X i - C (a i)) ^ 2)) * p0) ∧
      ((∏ i ∈ T, (1 - (X i - C (a i)) ^ 2)) * p0).totalDegree ≤ 4 + 2 * T.card := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simpa using ⟨hp0_der, hp0_deg⟩
    | insert i T hi ih =>
      intro hcard
      rw [Finset.card_insert_of_notMem hi] at hcard ⊢
      obtain ⟨hder, hdeg⟩ := ih (by omega)
      rw [Finset.prod_insert hi, mul_assoc]
      have hfac := totalDegree_indicator_factor_le i (a i)
      refine ⟨pc1Derives_mul_left _ hder (by omega), ?_⟩
      exact (totalDegree_mul _ _).trans (by omega)
  set S : Finset (Fin n) := (Finset.univ.erase u).erase v
  have hScard : S.card = n - 2 := by
    have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩
    rw [Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hprod_eq : (∏ i ∈ S, (1 - (X i - C (a i)) ^ 2)) * p0 = -lagrangeIndicator a := by
    unfold lagrangeIndicator
    have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩
    have h1 := Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
      (fun i => (1 - (X i - C (a i)) ^ 2 : MvPolynomial (Fin n) (ZMod 3))) (Finset.mem_univ u)
    have h2 := Finset.mul_prod_erase (Finset.univ.erase u)
      (fun i => (1 - (X i - C (a i)) ^ 2 : MvPolynomial (Fin n) (ZMod 3))) hv_mem
    dsimp only [p0, S]
    rw [mul_neg, ← h1, ← h2]
    congr 1
    rw [mul_comm, mul_assoc]
  have hneg : PC1Derives G (2 * n) (-lagrangeIndicator a) := by
    rw [← hprod_eq]
    exact (hind S (by omega)).1
  have hpos := pc1Derives_neg hneg
  rwa [neg_neg] at hpos

/-- `[PROVED]` Explicit degree-$2n$ completeness of 1-variable $\mathbb{F}_3$ Polynomial Calculus
(closing OpenGoat `A-395` / `READING.md §7.9`): every non-3-colorable $n$-vertex graph admits a
degree-$2n$ PC refutation. -/
theorem pc1_complete_deg_two_mul {n : ℕ} {G : SimpleGraph (Fin n)} (h : ¬ ThreeColorable G) :
    PC1Derives G (2 * n) 1 := by
  have hall : ∀ a : Fin n → ZMod 3, PC1Derives G (2 * n) (lagrangeIndicator a) := by
    intro a
    have hnot : ¬ Proper3Coloring G a := fun hc => h ⟨a, hc⟩
    unfold Proper3Coloring at hnot
    push Not at hnot
    obtain ⟨u, v, hadj, heq⟩ := hnot
    exact pc1Derives_lagrangeIndicator_of_bad_edge a hadj heq
  rw [← sum_lagrangeIndicator (n := n)]
  have hne : (Finset.univ : Finset (Fin n → ZMod 3)).Nonempty :=
    ⟨fun _ => 0, Finset.mem_univ _⟩
  have hsum : ∀ s : Finset (Fin n → ZMod 3), s.Nonempty →
      PC1Derives G (2 * n) (∑ a ∈ s, lagrangeIndicator a) := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a => rw [Finset.sum_singleton]; exact hall a
    | cons a s has _ ih => rw [Finset.sum_cons]; exact .add (hall a) ih
  exact hsum Finset.univ hne

/-- `[PROVED]` Explicit degree-$(2n + 1)$ completeness of 1-variable $\mathbb{F}_3$ Polynomial
Calculus for every non-3-colorable $n$-vertex graph. -/
theorem pc1_complete_deg_two_mul_add_one {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : ¬ ThreeColorable G) :
    PC1Derives G (2 * n + 1) 1 :=
  pc1Derives_mono_deg (by omega) (pc1_complete_deg_two_mul h)

/-- A finite simple graph `G` is triangle-free if it contains no $K_3$ subgraph. -/
def TriangleFree {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ a b c : Fin n, G.Adj a b → G.Adj b c → ¬ G.Adj a c

section TriangleFreeHelpers

open scoped Classical in
private noncomputable def triWeight {n : ℕ} (G : SimpleGraph (Fin n)) (w : Fin n)
    (m : Fin n →₀ ℕ) : ZMod 3 :=
  if m = Finsupp.single w 3 then 1
  else if ∃ b : Fin n, b ≠ w ∧ G.Adj w b ∧ m = Finsupp.single w 2 + Finsupp.single b 1 then -1
  else if ∃ a : Fin n, a ≠ w ∧ G.Adj w a ∧ m = Finsupp.single w 1 + Finsupp.single a 2 then 1
  else if ∃ x y : Fin n, x ≠ w ∧ y ≠ w ∧ x ≠ y ∧
      ((G.Adj w x ∧ G.Adj w y) ∨ (G.Adj x y ∧ ¬ G.Adj w x ∧ ¬ G.Adj w y)) ∧
      m = Finsupp.single w 1 + Finsupp.single x 1 + Finsupp.single y 1 then 1
  else 0

open scoped Classical in
private lemma triWeight_single_three {n : ℕ} (G : SimpleGraph (Fin n)) (w v : Fin n) :
    triWeight G w (Finsupp.single v 3) = if v = w then 1 else 0 := by
  unfold triWeight
  by_cases hvw : v = w
  · subst hvw; simp
  · have h1 : Finsupp.single v 3 ≠ Finsupp.single w 3 := by
      intro h; have := Finsupp.ext_iff.mp h v; simp [hvw] at this
    have h2 : ¬ ∃ b : Fin n, b ≠ w ∧ G.Adj w b ∧
        Finsupp.single v 3 = Finsupp.single w 2 + Finsupp.single b 1 := by
      rintro ⟨b, hbw, _, heq⟩
      have := Finsupp.ext_iff.mp heq w
      simp [hvw, hbw] at this
    have h3 : ¬ ∃ a : Fin n, a ≠ w ∧ G.Adj w a ∧
        Finsupp.single v 3 = Finsupp.single w 1 + Finsupp.single a 2 := by
      rintro ⟨a, haw, _, heq⟩
      have := Finsupp.ext_iff.mp heq w
      simp [hvw, haw] at this
    have h4 : ¬ ∃ x y : Fin n, x ≠ w ∧ y ≠ w ∧ x ≠ y ∧
        ((G.Adj w x ∧ G.Adj w y) ∨ (G.Adj x y ∧ ¬ G.Adj w x ∧ ¬ G.Adj w y)) ∧
        Finsupp.single v 3 = Finsupp.single w 1 + Finsupp.single x 1 + Finsupp.single y 1 := by
      rintro ⟨x, y, hxw, hyw, _, _, heq⟩
      have := Finsupp.ext_iff.mp heq w
      simp [hvw, hxw, hyw] at this
    rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg hvw]

open scoped Classical in
private lemma triWeight_single_one_add_two {n : ℕ} (G : SimpleGraph (Fin n)) (w z u : Fin n)
    (hzu : z ≠ u) :
    triWeight G w (Finsupp.single z 1 + Finsupp.single u 2) =
      if w = u ∧ G.Adj u z then -1
      else if w = z ∧ G.Adj z u then 1
      else 0 := by
  unfold triWeight
  have hne3 : Finsupp.single z 1 + Finsupp.single u 2 ≠ Finsupp.single w 3 := by
    intro heq
    have hz := Finsupp.ext_iff.mp heq z
    have hu := Finsupp.ext_iff.mp heq u
    simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg hzu.symm, if_neg hzu] at hz hu
    by_cases h1 : w = z <;> by_cases h2 : w = u <;> simp_all
  have hcase2 : (∃ b : Fin n, b ≠ w ∧ G.Adj w b ∧
      Finsupp.single z 1 + Finsupp.single u 2 = Finsupp.single w 2 + Finsupp.single b 1) ↔
      (w = u ∧ G.Adj u z) := by
    constructor
    · rintro ⟨b, _, hadj, heq⟩
      have hu := Finsupp.ext_iff.mp heq u
      simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg hzu] at hu
      have hwu : w = u := by
        by_contra hne
        have : (if b = u then 1 else 0) = 2 := by simpa [hne] using hu.symm
        split_ifs at this; omega
      subst hwu
      have hz := Finsupp.ext_iff.mp heq z
      simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg hzu.symm] at hz
      have hbz : b = z := by
        by_contra hne
        simp [hne] at hz
      subst hbz
      exact ⟨rfl, hadj⟩
    · rintro ⟨rfl, hadj⟩
      exact ⟨z, hzu, hadj, add_comm _ _⟩
  have hcase3 : (∃ a : Fin n, a ≠ w ∧ G.Adj w a ∧
      Finsupp.single z 1 + Finsupp.single u 2 = Finsupp.single w 1 + Finsupp.single a 2) ↔
      (w = z ∧ G.Adj z u) := by
    constructor
    · rintro ⟨a, _, hadj, heq⟩
      have hu := Finsupp.ext_iff.mp heq u
      simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg hzu] at hu
      have hau : a = u := by
        by_contra hne
        have : (if w = u then 1 else 0) = 2 := by simpa [hne] using hu.symm
        split_ifs at this; omega
      subst hau
      have hz := Finsupp.ext_iff.mp heq z
      simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg hzu.symm] at hz
      have hwz : w = z := by
        by_contra hne
        simp [hne] at hz
      subst hwz
      exact ⟨rfl, hadj⟩
    · rintro ⟨rfl, hadj⟩
      exact ⟨u, hzu.symm, hadj, rfl⟩
  have hcase4 : ¬ ∃ x y : Fin n, x ≠ w ∧ y ≠ w ∧ x ≠ y ∧
      ((G.Adj w x ∧ G.Adj w y) ∨ (G.Adj x y ∧ ¬ G.Adj w x ∧ ¬ G.Adj w y)) ∧
      Finsupp.single z 1 + Finsupp.single u 2 =
        Finsupp.single w 1 + Finsupp.single x 1 + Finsupp.single y 1 := by
    rintro ⟨x, y, hxw, hyw, hxy, _, heq⟩
    have hu := Finsupp.ext_iff.mp heq u
    simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg hzu] at hu
    by_cases h1 : w = u <;> by_cases h2 : x = u <;> by_cases h3 : y = u <;> simp_all
  rw [if_neg hne3, if_congr hcase2 rfl (if_congr hcase3 rfl (if_neg hcase4))]

open scoped Classical in
private lemma triWeight_three_distinct {n : ℕ} (G : SimpleGraph (Fin n)) (w a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    triWeight G w (Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1) =
      if w = a then
        if (G.Adj a b ∧ G.Adj a c) ∨ (G.Adj b c ∧ ¬ G.Adj a b ∧ ¬ G.Adj a c) then 1 else 0
      else if w = b then
        if (G.Adj b a ∧ G.Adj b c) ∨ (G.Adj a c ∧ ¬ G.Adj b a ∧ ¬ G.Adj b c) then 1 else 0
      else if w = c then
        if (G.Adj c a ∧ G.Adj c b) ∨ (G.Adj a b ∧ ¬ G.Adj c a ∧ ¬ G.Adj c b) then 1 else 0
      else 0 := by
  set m : Fin n →₀ ℕ := Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1
  have hm_le : ∀ t : Fin n, m t ≤ 1 := by
    intro t
    dsimp only [m]
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    by_cases h1 : a = t <;> by_cases h2 : b = t <;> by_cases h3 : c = t <;> simp_all
  have h1 : m ≠ Finsupp.single w 3 := by
    intro heq
    have := hm_le w
    rw [heq, Finsupp.single_eq_same] at this
    omega
  have h2 : ¬ ∃ d : Fin n, d ≠ w ∧ G.Adj w d ∧ m = Finsupp.single w 2 + Finsupp.single d 1 := by
    rintro ⟨d, hdw, _, heq⟩
    have := hm_le w
    rw [heq] at this
    simp [hdw] at this
  have h3 : ¬ ∃ d : Fin n, d ≠ w ∧ G.Adj w d ∧ m = Finsupp.single w 1 + Finsupp.single d 2 := by
    rintro ⟨d, hdw, _, heq⟩
    have := hm_le d
    rw [heq] at this
    simp [hdw.symm] at this
  have hchar : ∀ (p q r : Fin n), p ≠ q → p ≠ r → q ≠ r →
      m = Finsupp.single p 1 + Finsupp.single q 1 + Finsupp.single r 1 →
      ((∃ x y : Fin n, x ≠ p ∧ y ≠ p ∧ x ≠ y ∧
        ((G.Adj p x ∧ G.Adj p y) ∨ (G.Adj x y ∧ ¬ G.Adj p x ∧ ¬ G.Adj p y)) ∧
        m = Finsupp.single p 1 + Finsupp.single x 1 + Finsupp.single y 1) ↔
       ((G.Adj p q ∧ G.Adj p r) ∨ (G.Adj q r ∧ ¬ G.Adj p q ∧ ¬ G.Adj p r))) := by
    intro p q r hpq hpr hqr hmeq
    constructor
    · rintro ⟨x, y, hxp, hyp, hxy, hcond, heq⟩
      rw [hmeq] at heq
      have hxq : x = q ∨ x = r := by
        have hx := Finsupp.ext_iff.mp heq x
        by_contra hneither
        push Not at hneither
        simp [hxp.symm, hxy.symm, hneither.1.symm, hneither.2.symm] at hx
      have hyq : y = q ∨ y = r := by
        have hy := Finsupp.ext_iff.mp heq y
        by_contra hneither
        push Not at hneither
        simp [hyp.symm, hxy, hneither.1.symm, hneither.2.symm] at hy
      rcases hxq with rfl | rfl <;> rcases hyq with rfl | rfl
      · exact absurd rfl hxy
      · exact hcond
      · rcases hcond with ⟨h1', h2'⟩ | ⟨h1', h2', h3'⟩
        · exact Or.inl ⟨h2', h1'⟩
        · exact Or.inr ⟨h1'.symm, h3', h2'⟩
      · exact absurd rfl hxy
    · intro hcond
      exact ⟨q, r, hpq.symm, hpr.symm, hqr, hcond, hmeq⟩
  unfold triWeight
  rw [if_neg h1, if_neg h2, if_neg h3]
  by_cases hwa : w = a
  · subst hwa
    rw [if_pos rfl, if_congr (hchar w b c hab hac hbc rfl) rfl rfl]
  · rw [if_neg hwa]
    by_cases hwb : w = b
    · subst hwb
      have hmeq : m = Finsupp.single w 1 + Finsupp.single a 1 + Finsupp.single c 1 := by
        dsimp only [m]; abel
      rw [if_pos rfl, if_congr (hchar w a c hab.symm hbc hac hmeq) rfl rfl]
    · rw [if_neg hwb]
      by_cases hwc : w = c
      · subst hwc
        have hmeq : m = Finsupp.single w 1 + Finsupp.single a 1 + Finsupp.single b 1 := by
          dsimp only [m]; abel
        rw [if_pos rfl, if_congr (hchar w a b hac.symm hbc.symm hab hmeq) rfl rfl]
      · rw [if_neg hwc]
        have h4 : ¬ ∃ x y : Fin n, x ≠ w ∧ y ≠ w ∧ x ≠ y ∧
            ((G.Adj w x ∧ G.Adj w y) ∨ (G.Adj x y ∧ ¬ G.Adj w x ∧ ¬ G.Adj w y)) ∧
            m = Finsupp.single w 1 + Finsupp.single x 1 + Finsupp.single y 1 := by
          rintro ⟨x, y, hxw, hyw, _, _, heq⟩
          have hw := Finsupp.ext_iff.mp heq w
          dsimp only [m] at hw
          simp [Ne.symm hwa, Ne.symm hwb, Ne.symm hwc, hxw, hyw] at hw
        rw [if_neg h4]

open scoped Classical in
private lemma triWeight_of_deg_lt_three {n : ℕ} (G : SimpleGraph (Fin n)) (w : Fin n)
    {m : Fin n →₀ ℕ} (hm : m.sum (fun _ e => e) < 3) : triWeight G w m = 0 := by
  unfold triWeight
  have h1 : m ≠ Finsupp.single w 3 := by
    intro heq; subst heq; rw [Finsupp.sum_single_index rfl] at hm; omega
  have h2 : ¬ ∃ b : Fin n, b ≠ w ∧ G.Adj w b ∧ m = Finsupp.single w 2 + Finsupp.single b 1 := by
    rintro ⟨b, _, _, rfl⟩
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl] at hm
    omega
  have h3 : ¬ ∃ a : Fin n, a ≠ w ∧ G.Adj w a ∧ m = Finsupp.single w 1 + Finsupp.single a 2 := by
    rintro ⟨a, _, _, rfl⟩
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl] at hm
    omega
  have h4 : ¬ ∃ x y : Fin n, x ≠ w ∧ y ≠ w ∧ x ≠ y ∧
      ((G.Adj w x ∧ G.Adj w y) ∨ (G.Adj x y ∧ ¬ G.Adj w x ∧ ¬ G.Adj w y)) ∧
      m = Finsupp.single w 1 + Finsupp.single x 1 + Finsupp.single y 1 := by
    rintro ⟨x, y, _, _, _, _, rfl⟩
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl,
      Finsupp.sum_single_index rfl] at hm
    omega
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]

private noncomputable def lambdaW {n : ℕ} (G : SimpleGraph (Fin n)) (w : Fin n) :
    MvPolynomial (Fin n) (ZMod 3) →ₗ[ZMod 3] ZMod 3 :=
  mvLinearMap (fun m : Fin n →₀ ℕ => triWeight G w m + if m = Finsupp.single w 1 then 1 else 0)

private lemma lambdaW_monomial {n : ℕ} (G : SimpleGraph (Fin n)) (w : Fin n)
    (m : Fin n →₀ ℕ) (c : ZMod 3) :
    lambdaW G w (monomial m c) = c * (triWeight G w m + if m = Finsupp.single w 1 then 1 else 0) := by
  unfold lambdaW
  rw [mvLinearMap_monomial, smul_eq_mul]

private lemma lambdaW_fieldAxiom1 {n : ℕ} (G : SimpleGraph (Fin n)) (w v : Fin n) :
    lambdaW G w (fieldAxiom1 v) = 0 := by
  unfold fieldAxiom1
  have h3 : (X v ^ 3 : MvPolynomial (Fin n) (ZMod 3)) = monomial (Finsupp.single v 3) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial]
  have h1 : (X v : MvPolynomial (Fin n) (ZMod 3)) = monomial (Finsupp.single v 1) 1 := rfl
  rw [h3, h1, map_sub, lambdaW_monomial, lambdaW_monomial, one_mul, one_mul,
    triWeight_single_three]
  have hlt : (Finsupp.single v 1).sum (fun _ e => e) < 3 := by
    rw [Finsupp.sum_single_index rfl]; omega
  rw [triWeight_of_deg_lt_three G w hlt]
  have hne31 : Finsupp.single v 3 ≠ Finsupp.single w 1 := by
    intro heq
    have := Finsupp.ext_iff.mp heq v
    simp only [Finsupp.single_apply] at this
    split_ifs at this <;> omega
  have heq1 : (Finsupp.single v 1 = Finsupp.single w 1) ↔ v = w := by
    constructor
    · intro h
      by_contra hne
      have := Finsupp.ext_iff.mp h v
      simp [hne] at this
    · rintro rfl; rfl
  rw [if_neg hne31, if_congr heq1 rfl rfl]
  simp

open scoped Classical in
private lemma lambdaW_X_mul_edgeAxiom1 {n : ℕ} {G : SimpleGraph (Fin n)}
    (htf : TriangleFree G) (w z u v : Fin n) (hadj : G.Adj u v) :
    lambdaW G w (X z * edgeAxiom1 u v) = 0 := by
  have huv : u ≠ v := G.ne_of_adj hadj
  rw [edgeAxiom1_expand]
  have hexp : (X z * (X u ^ 2 + X u * X v + X v ^ 2 - 1) : MvPolynomial (Fin n) (ZMod 3)) =
      monomial (Finsupp.single z 1 + Finsupp.single u 2) 1 +
      monomial (Finsupp.single z 1 + Finsupp.single u 1 + Finsupp.single v 1) 1 +
      monomial (Finsupp.single z 1 + Finsupp.single v 2) 1 -
      monomial (Finsupp.single z 1) 1 := by
    have h1 : (X z * X u ^ 2 : MvPolynomial (Fin n) (ZMod 3)) =
        monomial (Finsupp.single z 1 + Finsupp.single u 2) 1 := by
      rw [MvPolynomial.X, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one]
    have h2 : (X z * (X u * X v) : MvPolynomial (Fin n) (ZMod 3)) =
        monomial (Finsupp.single z 1 + Finsupp.single u 1 + Finsupp.single v 1) 1 := by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul,
        MvPolynomial.monomial_mul, mul_one, mul_one, add_assoc]
    have h3 : (X z * X v ^ 2 : MvPolynomial (Fin n) (ZMod 3)) =
        monomial (Finsupp.single z 1 + Finsupp.single v 2) 1 := by
      rw [MvPolynomial.X, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one]
    have h4 : (X z * 1 : MvPolynomial (Fin n) (ZMod 3)) = monomial (Finsupp.single z 1) 1 := by
      rw [mul_one]; rfl
    rw [mul_sub, mul_add, mul_add, h1, h2, h3, h4]
  rw [hexp, map_sub, map_add, map_add,
    lambdaW_monomial, lambdaW_monomial, lambdaW_monomial, lambdaW_monomial]
  simp only [one_mul]
  have hdeg3_ne : ∀ m : Fin n →₀ ℕ, m.sum (fun _ e => e) = 3 → m ≠ Finsupp.single w 1 := by
    intro m hm heq
    subst heq
    rw [Finsupp.sum_single_index rfl] at hm
    omega
  have hsum1 : (Finsupp.single z 1 + Finsupp.single u 2).sum (fun _ e => e) = 3 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
  have hsum2 : (Finsupp.single z 1 + Finsupp.single u 1 + Finsupp.single v 1).sum (fun _ e => e) = 3 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
  have hsum3 : (Finsupp.single z 1 + Finsupp.single v 2).sum (fun _ e => e) = 3 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
  have hltz : (Finsupp.single z 1).sum (fun _ e => e) < 3 := by
    rw [Finsupp.sum_single_index rfl]; omega
  rw [if_neg (hdeg3_ne _ hsum1), if_neg (hdeg3_ne _ hsum2), if_neg (hdeg3_ne _ hsum3),
    triWeight_of_deg_lt_three G w hltz, add_zero, add_zero, add_zero, zero_add]
  have hzw_iff : (Finsupp.single z 1 = Finsupp.single w 1) ↔ z = w := by
    constructor
    · intro h; by_contra hne
      have := Finsupp.ext_iff.mp h z; simp [hne] at this
    · rintro rfl; rfl
  rw [if_congr hzw_iff rfl rfl]
  by_cases hzu : z = u
  · subst hzu
    have hm1 : Finsupp.single z 1 + Finsupp.single z 2 = Finsupp.single z 3 := by
      rw [← Finsupp.single_add]
    have hm2 : Finsupp.single z 1 + Finsupp.single z 1 + Finsupp.single v 1 =
        Finsupp.single v 1 + Finsupp.single z 2 := by
      rw [← Finsupp.single_add, add_comm]
    rw [hm1, hm2, triWeight_single_three,
      triWeight_single_one_add_two G w v z huv.symm,
      triWeight_single_one_add_two G w z v huv]
    by_cases hwz : w = z
    · subst hwz; simp [hadj, huv]
    · by_cases hwv : w = v
      · subst hwv; simp [hadj.symm, hwz, Ne.symm hwz]
      · simp [hwz, hwv, Ne.symm hwz]
  · by_cases hzv : z = v
    · subst hzv
      have hm3 : Finsupp.single z 1 + Finsupp.single z 2 = Finsupp.single z 3 := by
        rw [← Finsupp.single_add]
      have hm2 : Finsupp.single z 1 + Finsupp.single u 1 + Finsupp.single z 1 =
          Finsupp.single u 1 + Finsupp.single z 2 := by
        calc Finsupp.single z 1 + Finsupp.single u 1 + Finsupp.single z 1
            = Finsupp.single u 1 + (Finsupp.single z 1 + Finsupp.single z 1) := by abel
          _ = Finsupp.single u 1 + Finsupp.single z 2 := by rw [← Finsupp.single_add]
      rw [hm3, hm2, triWeight_single_three,
        triWeight_single_one_add_two G w z u hzu,
        triWeight_single_one_add_two G w u z huv]
      by_cases hwz : w = z
      · subst hwz; simp [hadj.symm, hzu]
      · by_cases hwu : w = u
        · subst hwu; simp [hadj, hwz, Ne.symm hwz]
        · simp [hwz, hwu, Ne.symm hwz]
    · rw [triWeight_single_one_add_two G w z u hzu,
        triWeight_three_distinct G w z u v hzu hzv huv,
        triWeight_single_one_add_two G w z v hzv]
      by_cases hwz : w = z
      · subst hwz
        have hnot_both : ¬ (G.Adj w u ∧ G.Adj w v) :=
          fun ⟨h1, h2⟩ => htf w u v h1 hadj h2
        by_cases hwu : G.Adj w u
        · have hwv : ¬ G.Adj w v := fun h2 => hnot_both ⟨hwu, h2⟩
          simp [hzu, hzv, hwu, hwv]
        · by_cases hwv : G.Adj w v
          · simp [hzu, hzv, hwu, hwv]
          · simp [hzu, hzv, hwu, hwv, hadj]
      · by_cases hwu : w = u
        · subst hwu
          have hadj_sym : G.Adj w v := hadj
          by_cases h1 : G.Adj w z
          · simp [hwz, huv, h1, hadj_sym, Ne.symm hwz]
          · simp [hwz, huv, h1, hadj_sym, Ne.symm hwz]
        · by_cases hwv : w = v
          · subst hwv
            have hadj_sym : G.Adj w u := hadj.symm
            by_cases h1 : G.Adj w z
            · simp [hwz, hwu, h1, hadj_sym, Ne.symm hwz]
            · simp [hwz, hwu, h1, hadj_sym, Ne.symm hwz]
          · simp [hwz, hwu, hwv, Ne.symm hwz]

open scoped Classical in
private noncomputable def psi0 {n : ℕ} (G : SimpleGraph (Fin n)) :
    MvPolynomial (Fin n) (ZMod 3) →ₗ[ZMod 3] ZMod 3 :=
  mvLinearMap fun m : Fin n →₀ ℕ =>
    if m = 0 then (1 : ZMod 3)
    else if ∃ u v : Fin n, G.Adj u v ∧ m = Finsupp.single u 1 + Finsupp.single v 1 then 1
    else 0

open scoped Classical in
private lemma psi0_monomial {n : ℕ} (G : SimpleGraph (Fin n)) (m : Fin n →₀ ℕ) (c : ZMod 3) :
    psi0 G (monomial m c) =
      c * (if m = 0 then 1
        else if ∃ u v : Fin n, G.Adj u v ∧ m = Finsupp.single u 1 + Finsupp.single v 1 then 1
        else 0) := by
  unfold psi0
  rw [mvLinearMap_monomial, smul_eq_mul]

open scoped Classical in
private lemma psi0_edgeAxiom1 {n : ℕ} (G : SimpleGraph (Fin n)) {u v : Fin n}
    (hadj : G.Adj u v) : psi0 G (edgeAxiom1 u v) = 0 := by
  rw [edgeAxiom1_expand]
  have h1 : (X u ^ 2 : MvPolynomial (Fin n) (ZMod 3)) = monomial (Finsupp.single u 2) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial]
  have h2 : (X u * X v : MvPolynomial (Fin n) (ZMod 3)) =
      monomial (Finsupp.single u 1 + Finsupp.single v 1) 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
  have h3 : (X v ^ 2 : MvPolynomial (Fin n) (ZMod 3)) = monomial (Finsupp.single v 2) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial]
  rw [h1, h2, h3, one_eq_monomial_zero, map_sub, map_add, map_add,
    psi0_monomial, psi0_monomial, psi0_monomial, psi0_monomial]
  have hsq_zero : ∀ x : Fin n, Finsupp.single x 2 ≠ 0 := by
    intro x h; have := Finsupp.ext_iff.mp h x; simp at this
  have hsq_ne_pair : ∀ x : Fin n,
      ¬ ∃ a b : Fin n, G.Adj a b ∧ Finsupp.single x 2 = Finsupp.single a 1 + Finsupp.single b 1 := by
    rintro x ⟨a, b, hab, heq⟩
    have hne : a ≠ b := G.ne_of_adj hab
    have hx := Finsupp.ext_iff.mp heq x
    simp only [Finsupp.add_apply, Finsupp.single_apply] at hx
    by_cases h1 : a = x <;> by_cases h2 : b = x <;> simp_all
  have hpair_ne_zero : Finsupp.single u 1 + Finsupp.single v 1 ≠ 0 := by
    intro h; have := Finsupp.ext_iff.mp h u; simp at this
  have hpair_yes : ∃ a b : Fin n, G.Adj a b ∧
      Finsupp.single u 1 + Finsupp.single v 1 = Finsupp.single a 1 + Finsupp.single b 1 :=
    ⟨u, v, hadj, rfl⟩
  rw [if_neg (hsq_zero u), if_neg (hsq_ne_pair u),
    if_neg hpair_ne_zero, if_pos hpair_yes,
    if_neg (hsq_zero v), if_neg (hsq_ne_pair v),
    if_pos rfl]
  simp

open scoped Classical in
private lemma psi0_of_odd_deg {n : ℕ} (G : SimpleGraph (Fin n))
    {m : Fin n →₀ ℕ} (hodd : Odd (m.sum (fun _ e => e))) (c : ZMod 3) :
    psi0 G (monomial m c) = 0 := by
  rw [psi0_monomial]
  have h0 : m ≠ 0 := by
    intro h; subst h; simp at hodd
  have h2 : ¬ ∃ u v : Fin n, G.Adj u v ∧ m = Finsupp.single u 1 + Finsupp.single v 1 := by
    rintro ⟨u, v, _, rfl⟩
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl] at hodd
    rcases hodd with ⟨k, hk⟩
    omega
  rw [if_neg h0, if_neg h2, mul_zero]

private def paritySubmodule {n : ℕ} (P : ℕ → Prop) :
    Submodule (ZMod 3) (MvPolynomial (Fin n) (ZMod 3)) where
  carrier := {p | ∀ m ∈ p.support, P (m.sum fun _ e => e)}
  add_mem' := fun {p q} hp hq m hm => by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hmp | hmq
    · exact hp m hmp
    · exact hq m hmq
  zero_mem' := fun m hm => by simp at hm
  smul_mem' := fun c p hp m hm => by
    have hcoeff : coeff m (c • p) ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    rw [MvPolynomial.coeff_smul, smul_eq_mul] at hcoeff
    exact hp m (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hcoeff))

private lemma support_monomial_sum_even {n : ℕ} (u v : Fin n) :
    edgeAxiom1 u v ∈ paritySubmodule (n := n) Even := by
  rw [edgeAxiom1_expand]
  have hmem : ∀ (m : Fin n →₀ ℕ) (c : ZMod 3), Even (m.sum fun _ e => e) →
      monomial m c ∈ paritySubmodule (n := n) Even := by
    intro m c hm d hd
    have hdm : d = m := by
      have hne := MvPolynomial.mem_support_iff.mp hd
      rw [coeff_monomial] at hne
      by_contra h
      exact hne (if_neg (Ne.symm h))
    rwa [hdm]
  have h1 : (X u ^ 2 : MvPolynomial (Fin n) (ZMod 3)) = monomial (Finsupp.single u 2) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial]
  have h2 : (X u * X v : MvPolynomial (Fin n) (ZMod 3)) =
      monomial (Finsupp.single u 1 + Finsupp.single v 1) 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
  have h3 : (X v ^ 2 : MvPolynomial (Fin n) (ZMod 3)) = monomial (Finsupp.single v 2) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial]
  rw [h1, h2, h3, one_eq_monomial_zero]
  refine Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
  · exact hmem _ _ (by rw [Finsupp.sum_single_index rfl]; exact ⟨1, rfl⟩)
  · exact hmem _ _ (by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
      exact ⟨1, rfl⟩)
  · exact hmem _ _ (by rw [Finsupp.sum_single_index rfl]; exact ⟨1, rfl⟩)
  · exact hmem _ _ (by simp)

private lemma fieldAxiom1_mem_odd {n : ℕ} (v : Fin n) :
    fieldAxiom1 v ∈ paritySubmodule (n := n) Odd := by
  unfold fieldAxiom1
  have hmem : ∀ (m : Fin n →₀ ℕ) (c : ZMod 3), Odd (m.sum fun _ e => e) →
      monomial m c ∈ paritySubmodule (n := n) Odd := by
    intro m c hm d hd
    have hdm : d = m := by
      have hne := MvPolynomial.mem_support_iff.mp hd
      rw [coeff_monomial] at hne
      by_contra h; exact hne (if_neg (Ne.symm h))
    rwa [hdm]
  have h1 : (X v ^ 3 : MvPolynomial (Fin n) (ZMod 3)) = monomial (Finsupp.single v 3) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial]
  have h2 : (X v : MvPolynomial (Fin n) (ZMod 3)) = monomial (Finsupp.single v 1) 1 := rfl
  rw [h1, h2]
  exact Submodule.sub_mem _
    (hmem _ _ (by rw [Finsupp.sum_single_index rfl]; exact ⟨1, rfl⟩))
    (hmem _ _ (by rw [Finsupp.sum_single_index rfl]; exact ⟨0, rfl⟩))

private lemma X_mul_even_mem_odd {n : ℕ} (z : Fin n) {p : MvPolynomial (Fin n) (ZMod 3)}
    (hp : p ∈ paritySubmodule (n := n) Even) :
    X z * p ∈ paritySubmodule (n := n) Odd := by
  intro m hm
  have hne : coeff m (X z * p) ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have hm_ge : 1 ≤ m z := by
    by_contra hlt
    have hz0 : m z = 0 := by omega
    have hzero : coeff m (X z * p) = 0 := by
      conv_lhs => rw [p.as_sum]
      rw [Finset.mul_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun d _ => ?_
      rw [MvPolynomial.X, MvPolynomial.monomial_mul, coeff_monomial]
      rw [if_neg]
      intro heq
      have := Finsupp.ext_iff.mp heq z
      simp [hz0] at this
    exact hne hzero
  set m' : Fin n →₀ ℕ := m - Finsupp.single z 1
  have hm_eq : Finsupp.single z 1 + m' = m := by
    ext i
    simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hi : z = i
    · subst hi; simp; omega
    · simp [hi]
  rw [← hm_eq] at hne ⊢
  rw [coeff_X_mul] at hne
  have hm'_even : Even (m'.sum fun _ e => e) := hp m' (MvPolynomial.mem_support_iff.mpr hne)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  rcases hm'_even with ⟨k, hk⟩
  exact ⟨k, by omega⟩

private lemma finsupp_eq_single_of_sum_eq_one {n : ℕ} {m : Fin n →₀ ℕ}
    (hsum : m.sum (fun _ e => e) = 1) : ∃ w : Fin n, m = Finsupp.single w 1 := by
  have hne : m.support.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have : m.sum (fun _ e => e) = 0 := by
      unfold Finsupp.sum; rw [hempty, Finset.sum_empty]
    omega
  obtain ⟨w, hw⟩ := hne
  have hmw : 1 ≤ m w := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hw)
  have hsplit : m.sum (fun _ e => e) = m w + ∑ i ∈ m.support.erase w, m i := by
    unfold Finsupp.sum
    rw [Finset.add_sum_erase _ _ hw]
  have hmw1 : m w = 1 := by omega
  have hrest0 : ∑ i ∈ m.support.erase w, m i = 0 := by omega
  refine ⟨w, ?_⟩
  ext i
  by_cases hi : i = w
  · subst hi; simp [hmw1]
  · simp only [Finsupp.single_apply, if_neg (Ne.symm hi)]
    by_contra hni
    have him : i ∈ m.support.erase w :=
      Finset.mem_erase.mpr ⟨hi, Finsupp.mem_support_iff.mpr hni⟩
    have hle : m i ≤ ∑ j ∈ m.support.erase w, m j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) him
    omega

end TriangleFreeHelpers

/-- `[BARRIER]` Closed-form degree-3 Polynomial Calculus lower bound for EVERY triangle-free
finite simple graph: no triangle-free graph has a degree-3 refutation in 1-variable $\mathbb{F}_3$
Polynomial Calculus. -/
theorem triangleFree_no_pc1_deg3 {n : ℕ} {G : SimpleGraph (Fin n)} (htf : TriangleFree G) :
    ¬ PC1Derives G 3 1 := by
  rw [pc1Derives_iff_pcDerives]
  set S_even : Set (MvPolynomial (Fin n) (ZMod 3)) := {p | ∃ u v, G.Adj u v ∧ p = edgeAxiom1 u v}
  set S_odd : Set (MvPolynomial (Fin n) (ZMod 3)) :=
    {p | ∃ v, p = fieldAxiom1 v} ∪ {p | ∃ z u v, G.Adj u v ∧ p = X z * edgeAxiom1 u v}
  set W_even : Submodule (ZMod 3) (MvPolynomial (Fin n) (ZMod 3)) := Submodule.span (ZMod 3) S_even
  set W_odd : Submodule (ZMod 3) (MvPolynomial (Fin n) (ZMod 3)) := Submodule.span (ZMod 3) S_odd
  set W3 : Submodule (ZMod 3) (MvPolynomial (Fin n) (ZMod 3)) := W_even ⊔ W_odd
  have hWe_even : W_even ≤ paritySubmodule (n := n) Even := by
    refine Submodule.span_le.mpr ?_
    rintro p ⟨u, v, _, rfl⟩
    exact support_monomial_sum_even u v
  have hWo_odd : W_odd ≤ paritySubmodule (n := n) Odd := by
    refine Submodule.span_le.mpr ?_
    rintro p (⟨v, rfl⟩ | ⟨z, u, v, _, rfl⟩)
    · exact fieldAxiom1_mem_odd v
    · exact X_mul_even_mem_odd z (support_monomial_sum_even u v)
  have hWo_lam : ∀ w : Fin n, W_odd ≤ LinearMap.ker (lambdaW G w) := by
    intro w
    refine Submodule.span_le.mpr ?_
    rintro p (⟨v, rfl⟩ | ⟨z, u, v, hadj, rfl⟩)
    · exact lambdaW_fieldAxiom1 G w v
    · exact lambdaW_X_mul_edgeAxiom1 htf w z u v hadj
  have hW3_psi : W3 ≤ LinearMap.ker (psi0 G) := by
    refine sup_le ?_ ?_
    · refine Submodule.span_le.mpr ?_
      rintro p ⟨u, v, hadj, rfl⟩
      exact psi0_edgeAxiom1 G hadj
    · intro p hp
      change psi0 G p = 0
      rw [p.as_sum, map_sum]
      refine Finset.sum_eq_zero fun m hm => ?_
      exact psi0_of_odd_deg G (hWo_odd hp m hm) _
  have h1_not_mem : (1 : MvPolynomial (Fin n) (ZMod 3)) ∉ W3 := by
    intro h1
    have h0 : psi0 G 1 = 0 := hW3_psi h1
    rw [one_eq_monomial_zero, psi0_monomial] at h0
    simp at h0
  have hX_We : ∀ (z : Fin n) (p : MvPolynomial (Fin n) (ZMod 3)),
      p ∈ W_even → X z * p ∈ W_odd := by
    intro z p hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro q ⟨u, v, hadj, rfl⟩
      exact Submodule.subset_span (Or.inr ⟨z, u, v, hadj, rfl⟩)
    · rw [mul_zero]; exact W_odd.zero_mem
    · intro x y _ _ ihx ihy; rw [mul_add]; exact W_odd.add_mem ihx ihy
    · intro c x _ ihx
      rw [MvPolynomial.smul_eq_C_mul, mul_left_comm, ← MvPolynomial.smul_eq_C_mul]
      exact W_odd.smul_mem c ihx
  refine pc_no_refutation_of_subspace W3 h1_not_mem ?_ ?_
  · intro a ha _
    rcases ha with ⟨u, v, hadj, rfl⟩ | ⟨v, rfl⟩
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨u, v, hadj, rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span (Or.inl ⟨v, rfl⟩))
  · intro z p hp hdeg
    by_cases hp0 : p = 0
    · rw [hp0, mul_zero]; exact W3.zero_mem
    · have hp_deg : p.totalDegree ≤ 2 := by
        have := totalDegree_X_mul_ge_field z hp0
        omega
      obtain ⟨pe, hpe, po, hpo, rfl⟩ := Submodule.mem_sup.mp hp
      have hpo_zero : po = 0 := by
        by_contra hpo_ne
        obtain ⟨m0, hm0⟩ := MvPolynomial.support_nonempty.mpr hpo_ne
        have hodd_m0 : Odd (m0.sum fun _ e => e) := hWo_odd hpo m0 hm0
        have hm0_in_sum : m0 ∈ (pe + po).support := by
          rw [MvPolynomial.mem_support_iff, coeff_add]
          have hpe0 : coeff m0 pe = 0 := by
            by_contra hne
            have heven := hWe_even hpe m0 (MvPolynomial.mem_support_iff.mpr hne)
            exact (Nat.not_even_iff_odd.mpr hodd_m0) heven
          rw [hpe0, zero_add]
          exact MvPolynomial.mem_support_iff.mp hm0
        have hm0_le : m0.sum (fun _ e => e) ≤ 2 :=
          (MvPolynomial.le_totalDegree hm0_in_sum).trans hp_deg
        have hm0_eq1 : m0.sum (fun _ e => e) = 1 := by
          rcases hodd_m0 with ⟨k, hk⟩; omega
        obtain ⟨w, rfl⟩ := finsupp_eq_single_of_sum_eq_one hm0_eq1
        have hlam0 : lambdaW G w po = 0 := hWo_lam w hpo
        rw [po.as_sum, map_sum] at hlam0
        have hlam_eval : (∑ m ∈ po.support, lambdaW G w (monomial m (coeff m po))) =
            coeff (Finsupp.single w 1) po := by
          have hterm : ∀ m ∈ po.support,
              lambdaW G w (monomial m (coeff m po)) =
                if m = Finsupp.single w 1 then coeff m po else 0 := by
            intro m hm
            rw [lambdaW_monomial]
            have hodd_m : Odd (m.sum fun _ e => e) := hWo_odd hpo m hm
            have hm_in_sum : m ∈ (pe + po).support := by
              rw [MvPolynomial.mem_support_iff, coeff_add]
              have hpe0 : coeff m pe = 0 := by
                by_contra hne
                exact (Nat.not_even_iff_odd.mpr hodd_m)
                  (hWe_even hpe m (MvPolynomial.mem_support_iff.mpr hne))
              rw [hpe0, zero_add]
              exact MvPolynomial.mem_support_iff.mp hm
            have hm_lt3 : m.sum (fun _ e => e) < 3 :=
              Nat.lt_of_le_of_lt ((MvPolynomial.le_totalDegree hm_in_sum).trans hp_deg) (by omega)
            rw [triWeight_of_deg_lt_three G w hm_lt3, zero_add]
            split_ifs <;> simp
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos hm0]
        rw [hlam_eval] at hlam0
        exact MvPolynomial.mem_support_iff.mp hm0 hlam0
      rw [hpo_zero, add_zero]
      exact Submodule.mem_sup_right (hX_We z pe hpe)

private lemma mod_step_no_triangle {m : ℕ} (hm : 4 ≤ m) {a b c : ℕ}
    (ha : a < m) (hb : b < m) (hc : c < m)
    (hab : (a + 1) % m = b ∨ (b + 1) % m = a)
    (hbc : (b + 1) % m = c ∨ (c + 1) % m = b)
    (hac : (a + 1) % m = c ∨ (c + 1) % m = a) : False := by
  have hmod : ∀ x : ℕ, x < m → (x + 1) % m = if x + 1 < m then x + 1 else 0 := by
    intro x hx
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have : x + 1 = m := by omega
      rw [this, Nat.mod_self]
  rw [hmod a ha, hmod b hb] at hab
  rw [hmod b hb, hmod c hc] at hbc
  rw [hmod a ha, hmod c hc] at hac
  split_ifs at hab hbc hac <;> omega

/-- `[PROVED]` Every generalized Mycielskian $M_r(C_m)$ with cycle length $m \ge 4$ and
layer count $r \ge 2$ is triangle-free. (Note that $r = 1$ yields the wheel $W_m$, which
contains triangles through the apex.) -/
theorem generalizedMyc_triangleFree {m r : ℕ} (hm : 4 ≤ m) (hr : 2 ≤ r) :
    TriangleFree (generalizedMyc m r) := by
  intro a b c hab hbc hac
  have hno_apex_adj : ∀ x y : Fin (r * m + 1),
      (generalizedMyc m r).Adj x y →
      (r - 1) * m ≤ x.val → x.val < r * m →
      (r - 1) * m ≤ y.val → y.val < r * m → False := by
    intro x y ⟨_, _, h⟩ hxlo hxhi hylo hyhi
    have hm_le : m ≤ (r - 1) * m := Nat.le_mul_of_pos_left m (by omega)
    have hdiv_x : x.val / m = r - 1 := by
      have h1 : r - 1 ≤ x.val / m := (Nat.le_div_iff_mul_le (by omega)).mpr hxlo
      have h2 : x.val / m < r := (Nat.div_lt_iff_lt_mul (by omega)).mpr hxhi
      omega
    have hdiv_y : y.val / m = r - 1 := by
      have h1 : r - 1 ≤ y.val / m := (Nat.le_div_iff_mul_le (by omega)).mpr hylo
      have h2 : y.val / m < r := (Nat.div_lt_iff_lt_mul (by omega)).mpr hyhi
      omega
    rcases h with ⟨hxm, _, _⟩ | ⟨_, _, hlay | hlay, _⟩ | ⟨hx, _, _⟩ | ⟨hy, _, _⟩
    · omega
    · rw [hdiv_x, hdiv_y] at hlay; omega
    · rw [hdiv_x, hdiv_y] at hlay; omega
    · omega
    · omega
  have hapex_nb : ∀ x y : Fin (r * m + 1),
      (generalizedMyc m r).Adj x y → x.val = r * m →
      (r - 1) * m ≤ y.val ∧ y.val < r * m := by
    intro x y ⟨_, _, h⟩ hx
    have hmul : m ≤ r * m := Nat.le_mul_of_pos_left m (by omega)
    rcases h with ⟨hxm, _, _⟩ | ⟨hxr, _, _, _⟩ | ⟨_, hlo, hhi⟩ | ⟨_, _, hxr⟩
    · omega
    · omega
    · exact ⟨hlo, hhi⟩
    · omega
  by_cases ha_ap : a.val = r * m
  · obtain ⟨hblo, hbhi⟩ := hapex_nb a b hab ha_ap
    obtain ⟨hclo, hchi⟩ := hapex_nb a c hac ha_ap
    exact hno_apex_adj b c hbc hblo hbhi hclo hchi
  · by_cases hb_ap : b.val = r * m
    · obtain ⟨halo, hahi⟩ := hapex_nb b a hab.symm hb_ap
      obtain ⟨hclo, hchi⟩ := hapex_nb b c hbc hb_ap
      exact hno_apex_adj a c hac halo hahi hclo hchi
    · by_cases hc_ap : c.val = r * m
      · obtain ⟨halo, hahi⟩ := hapex_nb c a hac.symm hc_ap
        obtain ⟨hblo, hbhi⟩ := hapex_nb c b hbc.symm hc_ap
        exact hno_apex_adj a b hab halo hahi hblo hbhi
      · have hstep : ∀ x y : Fin (r * m + 1),
            (generalizedMyc m r).Adj x y → x.val ≠ r * m → y.val ≠ r * m →
            (x.val % m + 1) % m = y.val % m ∨ (y.val % m + 1) % m = x.val % m := by
          intro x y ⟨_, _, h⟩ hx hy
          rcases h with ⟨hxm, hym, hcyc⟩ | ⟨_, _, _, hmod⟩ | ⟨hxeq, _, _⟩ | ⟨hyeq, _, _⟩
          · rwa [Nat.mod_eq_of_lt hxm, Nat.mod_eq_of_lt hym]
          · exact hmod
          · exact absurd hxeq hx
          · exact absurd hyeq hy
        exact mod_step_no_triangle hm
          (Nat.mod_lt a.val (by omega)) (Nat.mod_lt b.val (by omega)) (Nat.mod_lt c.val (by omega))
          (hstep a b hab ha_ap hb_ap) (hstep b c hbc hb_ap hc_ap) (hstep a c hac ha_ap hc_ap)

/-- `[PROVED]` The 11-vertex Grötzsch graph $M_2(C_5)$ is not 3-colorable. -/
theorem grotzsch_not_threeColorable : ¬ ThreeColorable (generalizedMyc 5 2) :=
  generalizedMyc_not_threeColorable (k := 2) (r := 2) (by omega) (by omega)

/-- `[BARRIER]` The 11-vertex Grötzsch graph $M_2(C_5)$ has no degree-3 refutation in 1-variable
$\mathbb{F}_3$ Polynomial Calculus. -/
theorem grotzsch_no_pc1_deg3 : ¬ PC1Derives (generalizedMyc 5 2) 3 1 :=
  triangleFree_no_pc1_deg3 (generalizedMyc_triangleFree (m := 5) (r := 2) (by omega) (by omega))

/-- `[BARRIER]` The 22-vertex OpenGoat `A-395` witness graph $M_3(C_7)$ has no degree-3 refutation
in 1-variable $\mathbb{F}_3$ Polynomial Calculus. -/
theorem a395Graph_no_pc1_deg3 : ¬ PC1Derives a395Graph 3 1 :=
  triangleFree_no_pc1_deg3 (generalizedMyc_triangleFree (m := 7) (r := 3) (by omega) (by omega))

/-- `[BARRIER]` Infinite non-3-colorable triangle-free barrier family: for all $k \ge 2$ and
$r \ge 2$, the generalized Mycielskian $M_r(C_{2k+1})$ is non-3-colorable yet admits no degree-3
1-variable $\mathbb{F}_3$ Polynomial Calculus refutation. -/
theorem generalizedMyc_no_pc1_deg3 {k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) :
    ¬ ThreeColorable (generalizedMyc (2 * k + 1) r) ∧
    ¬ PC1Derives (generalizedMyc (2 * k + 1) r) 3 1 :=
  ⟨generalizedMyc_not_threeColorable (by omega) (by omega),
   triangleFree_no_pc1_deg3 (generalizedMyc_triangleFree (by omega) hr)⟩

end Part2

/-! ## Part 3: Unconditional Tseitin PC Degree Lower Bounds (`[PROVED]`) -/

section Part3

/-- The finite set of edges of `G` incident to vertex `v`, typed as elements of `G.edgeSet`. -/
def incidentEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset G.edgeSet :=
  Finset.univ.filter (fun e : G.edgeSet => v ∈ (e : Sym2 V))

private lemma mem_incidentEdges {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} {e : G.edgeSet} :
    e ∈ incidentEdges G v ↔ v ∈ (e : Sym2 V) := by
  simp [incidentEdges]

private lemma card_incidentEdges_eq_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (incidentEdges G v).card = G.degree v := by
  rw [← G.card_incidenceFinset_eq_degree v]
  refine Finset.card_bij (fun (e : G.edgeSet) _ => (e : Sym2 V)) ?_ ?_ ?_
  · intro e he
    rw [SimpleGraph.mem_incidenceFinset]
    exact ⟨e.2, mem_incidentEdges.mp he⟩
  · intro e₁ _ e₂ _ h
    exact Subtype.ext h
  · intro s hs
    rw [SimpleGraph.mem_incidenceFinset] at hs
    exact ⟨⟨s, hs.1⟩, mem_incidentEdges.mpr hs.2, rfl⟩

/-- Boolean indicator testing whether an unordered pair `e : Sym2 V` crosses the vertex cut `U`. -/
def crossesCut {V : Type*} [DecidableEq V] (U : Finset V) : Sym2 V → Bool :=
  Sym2.lift ⟨fun a b => xor (decide (a ∈ U)) (decide (b ∈ U)),
    fun _ _ => Bool.xor_comm _ _⟩

private lemma crossesCut_mk {V : Type*} [DecidableEq V] (U : Finset V) (a b : V) :
    crossesCut U s(a, b) = xor (decide (a ∈ U)) (decide (b ∈ U)) := rfl

private lemma crossesCut_symmDiff {V : Type*} [DecidableEq V] (U₁ U₂ : Finset V) (e : Sym2 V) :
    crossesCut (symmDiff U₁ U₂) e = xor (crossesCut U₁ e) (crossesCut U₂ e) := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [crossesCut_mk]
    have hmem : ∀ x : V, decide (x ∈ symmDiff U₁ U₂) = xor (decide (x ∈ U₁)) (decide (x ∈ U₂)) := by
      intro x
      by_cases h1 : x ∈ U₁ <;> by_cases h2 : x ∈ U₂ <;> simp [Finset.mem_symmDiff, h1, h2]
    rw [hmem a, hmem b]
    cases decide (a ∈ U₁) <;> cases decide (a ∈ U₂) <;>
      cases decide (b ∈ U₁) <;> cases decide (b ∈ U₂) <;> rfl

private lemma crossesCut_compl {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset V) (e : Sym2 V) : crossesCut Uᶜ e = crossesCut U e := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [crossesCut_mk]
    by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;> simp [ha, hb]

/-- The edge boundary $\delta_G(U)$: all edges of `G` with exactly one endpoint in `U`. -/
def edgeBoundary {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : Finset G.edgeSet :=
  Finset.univ.filter (fun e : G.edgeSet => crossesCut U e.1 = true)

private lemma mem_edgeBoundary {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {e : G.edgeSet} :
    e ∈ edgeBoundary G U ↔ crossesCut U e.1 = true := by
  simp [edgeBoundary]

/-- `[PROVED]` The edge boundary operator is $\mathbb{F}_2$-linear with respect to symmetric
difference: $\delta_G(U_1 \triangle U_2) = \delta_G(U_1) \triangle \delta_G(U_2)$. -/
theorem edgeBoundary_symmDiff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U₁ U₂ : Finset V) :
    edgeBoundary G (symmDiff U₁ U₂) = symmDiff (edgeBoundary G U₁) (edgeBoundary G U₂) := by
  ext e
  simp only [mem_edgeBoundary, Finset.mem_symmDiff, crossesCut_symmDiff]
  cases crossesCut U₁ e.1 <;> cases crossesCut U₂ e.1 <;> decide

/-- `[PROVED]` Complement invariance of the edge boundary: $\delta_G(U^c) = \delta_G(U)$. -/
theorem edgeBoundary_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    edgeBoundary G Uᶜ = edgeBoundary G U := by
  ext e
  simp [mem_edgeBoundary, crossesCut_compl]

private lemma edgeBoundary_empty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgeBoundary G ∅ = ∅ := by
  ext e
  simp only [mem_edgeBoundary, Finset.notMem_empty, iff_false]
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ a b => simp [crossesCut_mk]

private lemma edgeBoundary_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    edgeBoundary G {v} = incidentEdges G v := by
  ext ⟨s, hs⟩
  simp only [mem_edgeBoundary, mem_incidentEdges]
  induction s using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := G.ne_of_adj hs
    simp only [crossesCut_mk, Finset.mem_singleton, Sym2.mem_iff]
    by_cases ha : a = v
    · subst ha; simp [Ne.symm hab]
    · by_cases hb : b = v
      · subst hb; simp [ha]
      · simp [ha, hb, Ne.symm ha, Ne.symm hb]

/-- `[PROVED]` Connectedness criterion for empty edge boundaries: in a connected graph `G`,
the only subsets with empty edge boundary are `∅` and `Finset.univ`. -/
theorem edgeBoundary_eq_empty_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {U : Finset V}
    (hbd : edgeBoundary G U = ∅) : U = ∅ ∨ U = Finset.univ := by
  by_cases hempty : U = ∅
  · exact Or.inl hempty
  · right
    obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    ext w
    simp only [Finset.mem_univ, iff_true]
    by_contra hw
    obtain ⟨p⟩ := hconn u w
    have hwalk : ∀ {x y : V} (q : G.Walk x y), x ∈ U → y ∉ U →
        ∃ e : G.edgeSet, e ∈ edgeBoundary G U := by
      intro x y q
      induction q with
      | nil => intro hx hnx; exact absurd hx hnx
      | @cons x y z hxy q ih =>
        intro hx hnz
        by_cases hy : y ∈ U
        · exact ih hy hnz
        · refine ⟨⟨s(x, y), hxy⟩, ?_⟩
          rw [mem_edgeBoundary, crossesCut_mk]
          simp [hx, hy]
    obtain ⟨e, he⟩ := hwalk p hu hw
    rw [hbd] at he
    exact Finset.notMem_empty e he

/-- A charge function `χ : V → F` takes values in `{-1, +1}`. -/
def IsPmOneCharge {V F : Type*} [Ring F] (χ : V → F) : Prop :=
  ∀ v : V, χ v = 1 ∨ χ v = -1

/-- Explicit odd-charge assignment setting a distinguished vertex `v₀` to `-1` and all other
vertices to `+1`. -/
def oddCharge {V F : Type*} [DecidableEq V] [Ring F] (v₀ : V) : V → F :=
  fun v => if v = v₀ then -1 else 1

/-- `[PROVED]` `oddCharge v₀` is a `±1`-valued charge function. -/
theorem oddCharge_isPmOne {V F : Type*} [DecidableEq V] [Ring F] (v₀ : V) :
    IsPmOneCharge (oddCharge (F := F) v₀) := by
  intro v
  unfold oddCharge
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- `[PROVED]` The total product charge of `oddCharge v₀` over any finite vertex set is `-1`. -/
theorem prod_oddCharge {V F : Type*} [Fintype V] [DecidableEq V] [CommRing F] (v₀ : V) :
    (∏ v : V, oddCharge (F := F) v₀ v) = -1 := by
  unfold oddCharge
  rw [Finset.prod_ite_eq']
  simp

/-- Boolean $\pm 1$ edge axiom $x_e^2 - 1$ for an edge `e : G.edgeSet`. -/
noncomputable def tseitinBoolAxiom {V F : Type*} [CommRing F]
    (G : SimpleGraph V) (e : G.edgeSet) : MvPolynomial G.edgeSet F :=
  X e ^ 2 - 1

/-- Tseitin parity vertex axiom $\prod_{e \ni v} x_e - \chi(v)$ in the $\pm 1$ encoding. -/
noncomputable def tseitinVertexAxiom {V F : Type*} [Fintype V] [DecidableEq V] [CommRing F]
    (G : SimpleGraph V) [DecidableRel G.Adj] (χ : V → F) (v : V) : MvPolynomial G.edgeSet F :=
  (∏ e ∈ incidentEdges G v, X e) - C (χ v)

/-- The $\pm 1$ Tseitin polynomial axiom system on `G` with charge `χ : V → F`. -/
def tseitinAxioms {V F : Type*} [Fintype V] [DecidableEq V] [CommRing F]
    (G : SimpleGraph V) [DecidableRel G.Adj] (χ : V → F) : Set (MvPolynomial G.edgeSet F) :=
  {p | ∃ e : G.edgeSet, p = tseitinBoolAxiom G e} ∪
  {p | ∃ v : V, p = tseitinVertexAxiom G χ v}

/-- `[PROVED]` Unsatisfiability of odd-charge Tseitin contradictions over any field `F` with
`(2 : F) ≠ 0`: if $\prod_{v \in V} \chi(v) = -1$, no assignment satisfies `tseitinAxioms G χ`. -/
theorem tseitin_unsat {V F : Type*} [Fintype V] [DecidableEq V] [Field F]
    (G : SimpleGraph V) [DecidableRel G.Adj] (χ : V → F)
    (h2 : (2 : F) ≠ 0) (hodd : (∏ v : V, χ v) = -1) :
    ¬ ∃ α : G.edgeSet → F, ∀ a ∈ tseitinAxioms G χ, eval α a = 0 := by
  rintro ⟨α, hα⟩
  have hsq : ∀ e : G.edgeSet, α e ^ 2 = 1 := by
    intro e
    have h0 := hα (tseitinBoolAxiom G e) (Or.inl ⟨e, rfl⟩)
    unfold tseitinBoolAxiom at h0
    simp only [map_sub, map_pow, eval_X, map_one] at h0
    exact sub_eq_zero.mp h0
  have hvtx : ∀ v : V, (∏ e ∈ incidentEdges G v, α e) = χ v := by
    intro v
    have h0 := hα (tseitinVertexAxiom G χ v) (Or.inr ⟨v, rfl⟩)
    unfold tseitinVertexAxiom at h0
    simp only [map_sub, map_prod, eval_X, eval_C] at h0
    exact sub_eq_zero.mp h0
  have hprod : (∏ v : V, χ v) = 1 := by
    calc (∏ v : V, χ v)
        = ∏ v : V, ∏ e ∈ incidentEdges G v, α e :=
          Finset.prod_congr rfl fun v _ => (hvtx v).symm
      _ = ∏ v : V, ∏ e : G.edgeSet, (if v ∈ (e : Sym2 V) then α e else 1) :=
          Finset.prod_congr rfl fun v _ => by
            unfold incidentEdges
            rw [Finset.prod_filter]
      _ = ∏ e : G.edgeSet, ∏ v : V, (if v ∈ (e : Sym2 V) then α e else 1) :=
          Finset.prod_comm
      _ = ∏ e : G.edgeSet, α e ^ 2 := by
          refine Finset.prod_congr rfl fun ⟨s, hs⟩ _ => ?_
          induction s using Sym2.ind with
          | _ a b =>
            have hab : a ≠ b := G.ne_of_adj hs
            have hfilt : (Finset.univ.filter fun v : V => v ∈ s(a, b)) = {a, b} := by
              ext v
              simp [Sym2.mem_iff]
            rw [← Finset.prod_filter, hfilt, Finset.prod_pair hab, sq]
      _ = ∏ _e : G.edgeSet, (1 : F) :=
          Finset.prod_congr rfl fun e _ => hsq e
      _ = 1 := Finset.prod_const_one
  rw [hodd] at hprod
  have h2zero : (2 : F) = 0 := by
    calc (2 : F) = 1 - (-1) := by ring
      _ = 1 - 1 := by rw [hprod]
      _ = 0 := by ring
  exact h2 h2zero

section TseitinLowerBoundHelpers

private def supp2 {σ : Type*} [DecidableEq σ] (m : σ →₀ ℕ) : Finset σ :=
  m.support.filter (fun e => Odd (m e))

private lemma mem_supp2 {σ : Type*} [DecidableEq σ] {m : σ →₀ ℕ} {e : σ} :
    e ∈ supp2 m ↔ Odd (m e) := by
  unfold supp2
  rw [Finset.mem_filter, Finsupp.mem_support_iff]
  constructor
  · exact fun h => h.2
  · intro hodd
    refine ⟨?_, hodd⟩
    intro h0
    rw [h0] at hodd
    exact Nat.not_odd_zero hodd

private lemma supp2_zero {σ : Type*} [DecidableEq σ] : supp2 (0 : σ →₀ ℕ) = ∅ := by
  ext e
  simp [mem_supp2]

private lemma supp2_single_two {σ : Type*} [DecidableEq σ] (e : σ) :
    supp2 (Finsupp.single e 2) = ∅ := by
  ext e'
  simp only [mem_supp2, Finset.notMem_empty, iff_false, Finsupp.single_apply]
  split_ifs
  · intro ⟨k, hk⟩; omega
  · exact Nat.not_odd_zero

private lemma supp2_single_one_add {σ : Type*} [DecidableEq σ] (e : σ) (m : σ →₀ ℕ) :
    supp2 (Finsupp.single e 1 + m) = symmDiff (supp2 m) {e} := by
  ext e'
  simp only [mem_supp2, Finset.mem_symmDiff, Finset.mem_singleton, Finsupp.add_apply,
    Finsupp.single_apply]
  by_cases h : e = e'
  · subst h
    simp only [↓reduceIte, not_true_eq_false, and_false, false_or, true_and]
    rw [add_comm]
    constructor
    · rintro ⟨k, hk⟩ ⟨j, hj⟩; omega
    · intro hnot
      rcases Nat.even_or_odd (m e) with ⟨k, hk⟩ | hodd
      · exact ⟨k, by omega⟩
      · exact absurd hodd hnot
  · simp [h, Ne.symm h]

private lemma supp2_card_le {σ : Type*} [DecidableEq σ] (m : σ →₀ ℕ) :
    (supp2 m).card ≤ m.sum (fun _ k => k) := by
  calc (supp2 m).card
      = ∑ _e ∈ supp2 m, 1 := by simp
    _ ≤ ∑ e ∈ supp2 m, m e := by
        refine Finset.sum_le_sum fun e he => ?_
        rcases mem_supp2.mp he with ⟨k, hk⟩
        omega
    _ ≤ ∑ e ∈ m.support, m e :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

private lemma prod_X_eq_monomial {σ F : Type*} [DecidableEq σ] [CommSemiring F] (S : Finset σ) :
    (∏ e ∈ S, (X e : MvPolynomial σ F)) = monomial (∑ e ∈ S, Finsupp.single e 1) 1 := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, one_eq_monomial_zero]
  | insert e S he ih =>
    rw [Finset.prod_insert he, Finset.sum_insert he, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul, mul_one]

private lemma supp2_sum_single {σ : Type*} [DecidableEq σ] (S : Finset σ) :
    supp2 (∑ e ∈ S, Finsupp.single e 1) = S := by
  induction S using Finset.induction_on with
  | empty => simp [supp2_zero]
  | insert e S he ih =>
    rw [Finset.sum_insert he, supp2_single_one_add, ih]
    ext e'
    simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
    by_cases h : e' = e
    · subst h; simp [he]
    · simp [h]

private lemma prod_charge_symmDiff {V F : Type*} [DecidableEq V] [CommRing F]
    {χ : V → F} (hχ : IsPmOneCharge χ) (U₁ U₂ : Finset V) :
    (∏ v ∈ symmDiff U₁ U₂, χ v) = (∏ v ∈ U₁, χ v) * (∏ v ∈ U₂, χ v) := by
  have hsq : ∀ v : V, χ v * χ v = 1 := by
    intro v
    rcases hχ v with h | h <;> rw [h] <;> ring
  have h1 : (∏ v ∈ U₁, χ v) = (∏ v ∈ U₁ \ U₂, χ v) * (∏ v ∈ U₁ ∩ U₂, χ v) := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter U₁ U₂), Finset.sdiff_union_inter]
  have h2 : (∏ v ∈ U₂, χ v) = (∏ v ∈ U₂ \ U₁, χ v) * (∏ v ∈ U₁ ∩ U₂, χ v) := by
    rw [Finset.inter_comm U₁ U₂, ← Finset.prod_union (Finset.disjoint_sdiff_inter U₂ U₁),
      Finset.sdiff_union_inter]
  have hsd : (∏ v ∈ symmDiff U₁ U₂, χ v) = (∏ v ∈ U₁ \ U₂, χ v) * (∏ v ∈ U₂ \ U₁, χ v) := by
    rw [Finset.symmDiff_def, Finset.prod_union]
    exact Finset.disjoint_left.mpr fun x hx1 hx2 =>
      (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
  rw [h1, h2, hsd]
  calc (∏ v ∈ U₁ \ U₂, χ v) * (∏ v ∈ U₂ \ U₁, χ v)
      = (∏ v ∈ U₁ \ U₂, χ v) * (∏ v ∈ U₂ \ U₁, χ v) * (∏ v ∈ U₁ ∩ U₂, (χ v * χ v)) := by
          simp [hsq]
    _ = (∏ v ∈ U₁ \ U₂, χ v) * (∏ v ∈ U₂ \ U₁, χ v) *
          ((∏ v ∈ U₁ ∩ U₂, χ v) * (∏ v ∈ U₁ ∩ U₂, χ v)) := by
          rw [Finset.prod_mul_distrib]
    _ = ((∏ v ∈ U₁ \ U₂, χ v) * (∏ v ∈ U₁ ∩ U₂, χ v)) *
          ((∏ v ∈ U₂ \ U₁, χ v) * (∏ v ∈ U₁ ∩ U₂, χ v)) := by ring

private lemma card_symmDiff_le {α : Type*} [DecidableEq α] (A B : Finset α) :
    (symmDiff A B).card ≤ A.card + B.card := by
  rw [Finset.symmDiff_def]
  calc (A \ B ∪ B \ A).card
      ≤ (A \ B).card + (B \ A).card := Finset.card_union_le _ _
    _ ≤ A.card + B.card := Nat.add_le_add (Finset.card_le_card Finset.sdiff_subset)
        (Finset.card_le_card Finset.sdiff_subset)

private lemma finset_symmDiff_trans {α : Type*} [DecidableEq α] (A B C : Finset α) :
    symmDiff (symmDiff A B) (symmDiff B C) = symmDiff A C := by
  ext x
  simp only [Finset.mem_symmDiff]
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> by_cases hC : x ∈ C <;> simp [hA, hB, hC]

private lemma finset_symmDiff_cancel_right {α : Type*} [DecidableEq α] (A B C : Finset α) :
    symmDiff (symmDiff A C) (symmDiff B C) = symmDiff A B := by
  ext x
  simp only [Finset.mem_symmDiff]
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> by_cases hC : x ∈ C <;> simp [hA, hB, hC]

end TseitinLowerBoundHelpers

/-- `[PROVED]` General Grigoriev (1998) / BGIP (2001) cut-gap Polynomial Calculus degree lower
bound for Tseitin contradictions over ANY field `F` and ANY $\pm 1$ charge function `χ`:
if a connected graph `G` has a cut-expansion gap `2 * D < |δ_G(U)|` for all vertex sets `U` with
`r < |U| < |V| - r` (where `1 ≤ r`, `3 * r < |V|`, and `maxDeg(G) ≤ D`), then `tseitinAxioms G χ`
admits no degree-`D` PC refutation. Proved via `pc_no_refutation_of_miksa_nordstrom`. -/
theorem tseitin_pc_degree_lb {V F : Type*} [Fintype V] [DecidableEq V] [Field F]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (χ : V → F) (hχ : IsPmOneCharge χ) (r D : ℕ)
    (hr1 : 1 ≤ r) (hr3 : 3 * r < Fintype.card V)
    (hdeg : ∀ v : V, G.degree v ≤ D)
    (hgap : ∀ U : Finset V, r < U.card → U.card < Fintype.card V - r →
      2 * D < (edgeBoundary G U).card) :
    ¬ PCDerives (tseitinAxioms G χ) D 1 := by
  classical
  have hempty_le : (∅ : Finset G.edgeSet).card ≤ D := by simp
  -- Small-cut equivalence relation on edge sets of size ≤ D
  let SmallCutEquiv (S T : Finset G.edgeSet) : Prop :=
    ∃ U : Finset V, U.card ≤ r ∧ symmDiff S T = edgeBoundary G U
  have hsc_refl : ∀ S, SmallCutEquiv S S := fun S =>
    ⟨∅, by simp, by rw [symmDiff_self, Finset.bot_eq_empty, edgeBoundary_empty]⟩
  have hsc_symm : ∀ {S T}, SmallCutEquiv S T → SmallCutEquiv T S := fun ⟨U, hU, hbd⟩ =>
    ⟨U, hU, by rwa [symmDiff_comm]⟩
  have hsc_trans : ∀ {S T W}, S.card ≤ D → W.card ≤ D →
      SmallCutEquiv S T → SmallCutEquiv T W → SmallCutEquiv S W := by
    rintro S T W hS hW ⟨U₁, hU₁, hbd₁⟩ ⟨U₂, hU₂, hbd₂⟩
    have hbd : symmDiff S W = edgeBoundary G (symmDiff U₁ U₂) := by
      rw [edgeBoundary_symmDiff, ← hbd₁, ← hbd₂, finset_symmDiff_trans]
    have hUcard_le2r : (symmDiff U₁ U₂).card ≤ 2 * r :=
      (card_symmDiff_le U₁ U₂).trans (by omega)
    have hbd_le : (edgeBoundary G (symmDiff U₁ U₂)).card ≤ 2 * D := by
      rw [← hbd]
      exact (card_symmDiff_le S W).trans (by omega)
    have hUcard : (symmDiff U₁ U₂).card ≤ r := by
      by_contra hgt
      have h1 : r < (symmDiff U₁ U₂).card := by omega
      have h2 : (symmDiff U₁ U₂).card < Fintype.card V - r := by omega
      have hlt := hgap (symmDiff U₁ U₂) h1 h2
      omega
    exact ⟨symmDiff U₁ U₂, hUcard, hbd⟩
  have hwit_uniq : ∀ {U₁ U₂ : Finset V}, U₁.card ≤ r → U₂.card ≤ r →
      edgeBoundary G U₁ = edgeBoundary G U₂ → U₁ = U₂ := by
    intro U₁ U₂ hU₁ hU₂ heq
    have hbd0 : edgeBoundary G (symmDiff U₁ U₂) = ∅ := by
      rw [edgeBoundary_symmDiff, heq, symmDiff_self, Finset.bot_eq_empty]
    rcases edgeBoundary_eq_empty_of_connected hconn hbd0 with h0 | huniv
    · exact symmDiff_eq_bot.mp h0
    · have hcard : (symmDiff U₁ U₂).card ≤ 2 * r :=
        (card_symmDiff_le U₁ U₂).trans (by omega)
      rw [huniv, Finset.card_univ] at hcard
      omega
  -- Equivalence class as a Finset (depends only on the class!)
  let eqClass (S : Finset G.edgeSet) : Finset (Finset G.edgeSet) :=
    Finset.univ.filter (fun T => T.card ≤ D ∧ SmallCutEquiv S T)
  have hmem_self : ∀ {S}, S.card ≤ D → S ∈ eqClass S := fun {S} hS =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS, hsc_refl S⟩
  have heqClass_eq : ∀ {S T}, S.card ≤ D → T.card ≤ D → SmallCutEquiv S T →
      eqClass S = eqClass T := by
    intro S T hS hT hST
    ext W
    simp only [eqClass, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hW, hSW⟩ => ⟨hW, hsc_trans hT hW (hsc_symm hST) hSW⟩,
           fun ⟨hW, hTW⟩ => ⟨hW, hsc_trans hS hW hST hTW⟩⟩
  -- Canonical minimum-cardinality representative chosen purely from the class
  let repOfClass (C : Finset (Finset G.edgeSet)) : Finset G.edgeSet :=
    if h : C.Nonempty then
      Classical.choose (Finset.exists_min_image C Finset.card h)
    else ∅
  let rep (S : Finset G.edgeSet) : Finset G.edgeSet := repOfClass (eqClass S)
  have hrep_spec : ∀ {S}, S.card ≤ D →
      (rep S).card ≤ D ∧ SmallCutEquiv S (rep S) ∧ (rep S).card ≤ S.card := by
    intro S hS
    have hne : (eqClass S).Nonempty := ⟨S, hmem_self hS⟩
    have hspec := Classical.choose_spec (Finset.exists_min_image (eqClass S) Finset.card hne)
    have hrep_eq : rep S = Classical.choose (Finset.exists_min_image (eqClass S) Finset.card hne) := by
      dsimp only [rep, repOfClass]
      rw [dif_pos hne]
    rw [hrep_eq]
    have hmem := Finset.mem_filter.mp hspec.1
    exact ⟨hmem.2.1, hmem.2.2, hspec.2 S (hmem_self hS)⟩
  have hrep_eq_of_equiv : ∀ {S T}, S.card ≤ D → T.card ≤ D → SmallCutEquiv S T →
      rep S = rep T := by
    intro S T hS hT hST
    dsimp only [rep]
    rw [heqClass_eq hS hT hST]
  have hrep_empty : rep ∅ = ∅ := by
    have hle : (rep ∅).card ≤ (∅ : Finset G.edgeSet).card := (hrep_spec hempty_le).2.2
    exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
  -- Unique witness U with |U| ≤ r and symmDiff S (rep S) = edgeBoundary G U
  let witU (S : Finset G.edgeSet) : Finset V :=
    if h : SmallCutEquiv S (rep S) then Classical.choose h else ∅
  have hwitU_spec : ∀ {S}, S.card ≤ D →
      (witU S).card ≤ r ∧ symmDiff S (rep S) = edgeBoundary G (witU S) := by
    intro S hS
    have h := (hrep_spec hS).2.1
    dsimp only [witU]
    rw [dif_pos h]
    exact Classical.choose_spec h
  have hwitU_eq : ∀ {S} {U : Finset V}, S.card ≤ D → U.card ≤ r →
      symmDiff S (rep S) = edgeBoundary G U → witU S = U := by
    intro S U hS hU hbd
    obtain ⟨hw1, hw2⟩ := hwitU_spec hS
    exact hwit_uniq hw1 hU (hw2.symm.trans hbd)
  have hw0 : witU ∅ = ∅ := hwitU_eq hempty_le (by simp)
    (by rw [hrep_empty, symmDiff_self, Finset.bot_eq_empty, edgeBoundary_empty])
  -- Define the Mikša–Nordström reduction operator R on monomials
  let R : MvPolynomial G.edgeSet F →ₗ[F] MvPolynomial G.edgeSet F :=
    mvLinearMap fun m =>
      let S := supp2 m
      if S.card ≤ D then
        C (∏ v ∈ witU S, χ v) * ∏ e ∈ rep S, X e
      else 0
  have hR_mon : ∀ (m : G.edgeSet →₀ ℕ) (c : F),
      R (monomial m c) =
        if (supp2 m).card ≤ D then
          C (c * ∏ v ∈ witU (supp2 m), χ v) * ∏ e ∈ rep (supp2 m), X e
        else 0 := by
    intro m c
    dsimp only [R]
    rw [mvLinearMap_monomial]
    split_ifs
    · rw [MvPolynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul]
    · simp
  -- Check R 1 = 1 ≠ 0
  have hR1 : R 1 = 1 := by
    rw [one_eq_monomial_zero, hR_mon, supp2_zero, Finset.card_empty, if_pos (Nat.zero_le D)]
    rw [hw0, hrep_empty]
    simp
  have hR1_ne : R 1 ≠ 0 := by rw [hR1]; exact one_ne_zero
  -- Check R vanishes on all axioms of degree ≤ D
  have hRAx : ∀ a ∈ tseitinAxioms G χ, a.totalDegree ≤ D → R a = 0 := by
    rintro a (⟨e, rfl⟩ | ⟨v, rfl⟩) _
    · unfold tseitinBoolAxiom
      have hsq : (X e ^ 2 : MvPolynomial G.edgeSet F) = monomial (Finsupp.single e 2) 1 := by
        rw [MvPolynomial.X_pow_eq_monomial]
      rw [map_sub, hsq, hR_mon, supp2_single_two, Finset.card_empty, if_pos (Nat.zero_le D)]
      rw [hw0, hrep_empty, hR1]
      simp
    · unfold tseitinVertexAxiom
      rw [map_sub, prod_X_eq_monomial, hR_mon, supp2_sum_single]
      have hcard_inc : (incidentEdges G v).card ≤ D := by
        rw [card_incidentEdges_eq_degree]; exact hdeg v
      rw [if_pos hcard_inc]
      have hsc_v : SmallCutEquiv (incidentEdges G v) ∅ :=
        ⟨{v}, by simp [hr1], by
          rw [Finset.symmDiff_def, Finset.sdiff_empty, Finset.empty_sdiff, Finset.union_empty,
            edgeBoundary_singleton]⟩
      have hrep_v : rep (incidentEdges G v) = ∅ :=
        (hrep_eq_of_equiv hcard_inc hempty_le hsc_v).trans hrep_empty
      have hw_v : witU (incidentEdges G v) = {v} :=
        hwitU_eq hcard_inc (by simp [hr1]) (by
          rw [hrep_v, Finset.symmDiff_def, Finset.sdiff_empty, Finset.empty_sdiff,
            Finset.union_empty, edgeBoundary_singleton])
      rw [hw_v, hrep_v, Finset.prod_singleton, Finset.prod_empty, mul_one, one_mul]
      have hRC : R (C (χ v)) = C (χ v) := by
        rw [← MvPolynomial.monomial_zero', hR_mon, supp2_zero, Finset.card_empty,
          if_pos (Nat.zero_le D), hw0, hrep_empty]
        simp
      rw [hRC, sub_self]
  -- Check Mikša–Nordström condition: R (X e * p) = R (X e * R p) when (X e * p).totalDegree ≤ D
  have hRred : ∀ (e : G.edgeSet) (p : MvPolynomial G.edgeSet F),
      (X e * p).totalDegree ≤ D → R (X e * p) = R (X e * R p) := by
    intro e p hdeg_Xp
    conv_lhs => rw [p.as_sum]
    conv_rhs => rw [p.as_sum]
    rw [Finset.mul_sum, map_sum, map_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    -- Degree of m is at most D - 1
    have hm_deg : m.sum (fun _ k => k) + 1 ≤ D := by
      have hcoeff : coeff (Finsupp.single e 1 + m) (X e * p) ≠ 0 := by
        rw [coeff_X_mul]; exact MvPolynomial.mem_support_iff.mp hm
      have hmem : Finsupp.single e 1 + m ∈ (X e * p).support :=
        MvPolynomial.mem_support_iff.mpr hcoeff
      have hle := (MvPolynomial.le_totalDegree hmem).trans hdeg_Xp
      have hsum : (Finsupp.single e 1 + m).sum (fun _ k => k) = m.sum (fun _ k => k) + 1 := by
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl]
        omega
      omega
    set c : F := coeff m p
    set S : Finset G.edgeSet := supp2 m
    have hS_le_deg : S.card ≤ m.sum (fun _ k => k) := supp2_card_le m
    have hS_lt : S.card + 1 ≤ D := by omega
    have hS_le : S.card ≤ D := by omega
    have hrepS_lt : (rep S).card + 1 ≤ D := by
      have := (hrep_spec hS_le).2.2; omega
    set S' : Finset G.edgeSet := symmDiff S {e}
    set T' : Finset G.edgeSet := symmDiff (rep S) {e}
    have hS'_le : S'.card ≤ D :=
      (card_symmDiff_le S {e}).trans (by simp; omega)
    have hT'_le : T'.card ≤ D :=
      (card_symmDiff_le (rep S) {e}).trans (by simp; omega)
    -- SmallCutEquiv S' T' with witness witU S
    obtain ⟨hwS_card, hwS_bd⟩ := hwitU_spec hS_le
    have hST'_bd : symmDiff S' T' = edgeBoundary G (witU S) := by
      rw [← hwS_bd]
      exact finset_symmDiff_cancel_right S (rep S) {e}
    have hST'_eq : SmallCutEquiv S' T' := ⟨witU S, hwS_card, hST'_bd⟩
    have hrep_eq : rep S' = rep T' := hrep_eq_of_equiv hS'_le hT'_le hST'_eq
    -- witU S' = symmDiff (witU S) (witU T')
    obtain ⟨hwT'_card, hwT'_bd⟩ := hwitU_spec hT'_le
    have hbd_comb : symmDiff S' (rep S') = edgeBoundary G (symmDiff (witU S) (witU T')) := by
      rw [edgeBoundary_symmDiff, ← hST'_bd, ← hwT'_bd, hrep_eq, finset_symmDiff_trans]
    have hUcomb_card : (symmDiff (witU S) (witU T')).card ≤ r := by
      by_contra hgt
      have h1 : r < (symmDiff (witU S) (witU T')).card := by omega
      have h2 : (symmDiff (witU S) (witU T')).card < Fintype.card V - r := by
        have := card_symmDiff_le (witU S) (witU T'); omega
      have hlt := hgap _ h1 h2
      have hle : (edgeBoundary G (symmDiff (witU S) (witU T'))).card ≤ 2 * D := by
        rw [← hbd_comb]
        exact (card_symmDiff_le S' (rep S')).trans (by
          have := (hrep_spec hS'_le).1; omega)
      omega
    have hwS'_eq : witU S' = symmDiff (witU S) (witU T') :=
      hwitU_eq hS'_le hUcomb_card hbd_comb
    -- Evaluate LHS = R (X e * monomial m c)
    have hLHS : R (X e * monomial m c) =
        C (c * ∏ v ∈ witU S', χ v) * ∏ e' ∈ rep S', X e' := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, hR_mon,
        supp2_single_one_add, if_pos hS'_le]
    -- Evaluate RHS = R (X e * R (monomial m c))
    have hRHS : R (X e * R (monomial m c)) =
        C (c * ((∏ v ∈ witU S, χ v) * (∏ v ∈ witU T', χ v))) * ∏ e' ∈ rep T', X e' := by
      rw [hR_mon, if_pos hS_le, prod_X_eq_monomial, mul_left_comm, MvPolynomial.X,
        MvPolynomial.monomial_mul, one_mul, MvPolynomial.C_mul_monomial, mul_one,
        hR_mon, supp2_single_one_add, supp2_sum_single, if_pos hT'_le, mul_assoc]
    rw [hLHS, hRHS, hrep_eq, hwS'_eq, prod_charge_symmDiff hχ]
  exact pc_no_refutation_of_miksa_nordstrom R hR1_ne hRAx hRred

/-- `[PROVED]` Linear $\Omega(n)$ Tseitin Polynomial Calculus degree lower bound for any connected
edge-expander graph over any field `F`: if every subset `U` with `|U| ≤ n / 2` satisfies
`α * |U| ≤ β * |δ_G(U)|` (`4 ≤ n`), then for any `D` with `maxDeg(G) ≤ D` and
`2 * β * D < α * (n / 4 + 1)`, `tseitinAxioms G χ` has no degree-`D` PC refutation. -/
theorem tseitin_expander_linear_degree_lb {V F : Type*} [Fintype V] [DecidableEq V] [Field F]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (χ : V → F) (hχ : IsPmOneCharge χ)
    (α β D : ℕ) (hn : 4 ≤ Fintype.card V)
    (hdeg : ∀ v : V, G.degree v ≤ D)
    (hD : 2 * β * D < α * (Fintype.card V / 4 + 1))
    (hexp : ∀ U : Finset V, U.card ≤ Fintype.card V / 2 →
      α * U.card ≤ β * (edgeBoundary G U).card) :
    ¬ PCDerives (tseitinAxioms G χ) D 1 := by
  refine tseitin_pc_degree_lb G hconn χ hχ (Fintype.card V / 4) D (by omega) (by omega) hdeg ?_
  intro U hlo hhi
  set U' : Finset V := if U.card ≤ Fintype.card V / 2 then U else Uᶜ
  have hU'_le : U'.card ≤ Fintype.card V / 2 := by
    dsimp only [U']
    split_ifs with hle
    · exact hle
    · rw [Finset.card_compl]; omega
  have hU'_gt : Fintype.card V / 4 < U'.card := by
    dsimp only [U']
    split_ifs with hle
    · exact hlo
    · rw [Finset.card_compl]; omega
  have hbd_eq : edgeBoundary G U' = edgeBoundary G U := by
    dsimp only [U']
    split_ifs
    · rfl
    · exact edgeBoundary_compl G U
  have hexp' := hexp U' hU'_le
  rw [hbd_eq] at hexp'
  have h1 : α * (Fintype.card V / 4 + 1) ≤ α * U'.card :=
    Nat.mul_le_mul_left α (by omega)
  have h2 : β * (2 * D) < β * (edgeBoundary G U).card := by
    calc β * (2 * D) = 2 * β * D := by ring
      _ < α * (Fintype.card V / 4 + 1) := hD
      _ ≤ α * U'.card := h1
      _ ≤ β * (edgeBoundary G U).card := hexp'
  exact Nat.lt_of_mul_lt_mul_left h2

end Part3

/-! ## Part 4: Explicit 2D and 3D Torus Tseitin PC Degree Lower Bounds (`[PROVED]`) -/

section Part4

/-- Adjacency predicate on the cycle $C_m$ (active for $m \ge 3$). -/
def cycleStep (m : ℕ) (a b : Fin m) : Prop :=
  3 ≤ m ∧ ((a.val + 1) % m = b.val ∨ (b.val + 1) % m = a.val)

instance instDecidableCycleStep (m : ℕ) : DecidableRel (cycleStep m) := by
  intro a b; unfold cycleStep; infer_instance

private lemma cycleStep_symm {m : ℕ} {a b : Fin m} (h : cycleStep m a b) : cycleStep m b a :=
  ⟨h.1, h.2.symm⟩

private lemma cycleStep_irrefl {m : ℕ} (a : Fin m) : ¬ cycleStep m a a := by
  rintro ⟨hm, h | h⟩ <;>
  · have hmod : (a.val + 1) % m = if a.val + 1 < m then a.val + 1 else 0 := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have : a.val + 1 = m := by omega
        rw [this, Nat.mod_self]
    rw [hmod] at h
    split_ifs at h <;> omega

private def cycSucc {m : ℕ} (hm : 0 < m) (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩

private def cycPred {m : ℕ} (hm : 0 < m) (i : Fin m) : Fin m :=
  ⟨(i.val + m - 1) % m, Nat.mod_lt _ hm⟩

private lemma cycSucc_pred {m : ℕ} (hm : 0 < m) (i : Fin m) :
    cycSucc hm (cycPred hm i) = i := by
  apply Fin.ext
  dsimp only [cycSucc, cycPred]
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · rw [h0]
    have h1 : 0 + m - 1 = m - 1 := by omega
    rw [h1, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
    have h2 : m - 1 + 1 = m := by omega
    rw [h2, Nat.mod_self]
  · have h1 : i.val + m - 1 = (i.val - 1) + m := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < m)]
    have h2 : i.val - 1 + 1 = i.val := by omega
    rw [h2, Nat.mod_eq_of_lt hi]

private lemma cycPred_succ {m : ℕ} (hm : 0 < m) (i : Fin m) :
    cycPred hm (cycSucc hm i) = i := by
  apply Fin.ext
  dsimp only [cycSucc, cycPred]
  have hi := i.isLt
  by_cases hlt : i.val + 1 < m
  · rw [Nat.mod_eq_of_lt hlt]
    have h1 : i.val + 1 + m - 1 = i.val + m := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have heq : i.val + 1 = m := by omega
    rw [heq, Nat.mod_self]
    have h1 : 0 + m - 1 = m - 1 := by omega
    rw [h1, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
    omega

private lemma cycleStep_cycSucc {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    cycleStep m i (cycSucc (by omega) i) :=
  ⟨hm, Or.inl rfl⟩

private lemma cycleStep_cycPred {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    cycleStep m i (cycPred (by omega) i) :=
  ⟨hm, Or.inr (congrArg Fin.val (cycSucc_pred (by omega) i))⟩

private lemma cycleStep_iff {m : ℕ} (hm : 3 ≤ m) (a b : Fin m) :
    cycleStep m a b ↔ b = cycSucc (by omega) a ∨ b = cycPred (by omega) a := by
  constructor
  · rintro ⟨_, h | h⟩
    · exact Or.inl (Fin.ext h.symm)
    · right
      have hsucc : cycSucc (by omega) b = a := Fin.ext h
      rw [← hsucc, cycPred_succ]
  · rintro (rfl | rfl)
    · exact cycleStep_cycSucc hm a
    · exact cycleStep_cycPred hm a

private lemma cycSucc_ne_cycPred {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    cycSucc (by omega) i ≠ cycPred (by omega) i := by
  intro heq
  have hv := congrArg Fin.val heq
  dsimp only [cycSucc, cycPred] at hv
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · rw [h0] at hv
    have h1 : 0 + m - 1 = m - 1 := by omega
    rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < m), h1, Nat.mod_eq_of_lt (by omega : m - 1 < m)] at hv
    omega
  · by_cases hlt : i.val + 1 < m
    · have h1 : i.val + m - 1 = (i.val - 1) + m := by omega
      rw [Nat.mod_eq_of_lt hlt, h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < m)] at hv
      omega
    · have heqm : i.val + 1 = m := by omega
      have h1 : i.val + m - 1 = (i.val - 1) + m := by omega
      rw [heqm, Nat.mod_self, h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < m)] at hv
      omega

private lemma cycSucc_ne_self {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    cycSucc (by omega) i ≠ i := by
  intro heq
  exact cycleStep_irrefl i (by simpa [heq] using cycleStep_cycSucc hm i)

private lemma sym2_cycSucc_inj {m : ℕ} (hm : 3 ≤ m) :
    Function.Injective (fun i : Fin m => s(i, cycSucc (by omega) i)) := by
  intro i j heq
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, _⟩ | ⟨h1, h2⟩
  · rfl
  · exfalso
    have h3 : cycSucc (by omega) i = cycPred (by omega) i := by
      calc cycSucc (by omega) i = j := h2
        _ = cycPred (by omega) (cycSucc (by omega) j) := (cycPred_succ (by omega) j).symm
        _ = cycPred (by omega) i := by rw [← h1]
    exact cycSucc_ne_cycPred hm i h3

private lemma cycle_exists_exit {m : ℕ} (hm : 3 ≤ m) {S : Finset (Fin m)}
    (hne : 0 < S.card) (hlt : S.card < m) :
    ∃ i : Fin m, i ∈ S ∧ cycSucc (by omega) i ∉ S := by
  by_contra hnone
  push Not at hnone
  obtain ⟨i0, hi0⟩ := Finset.card_pos.mp hne
  have hm0 : 0 < m := by omega
  have hreach : ∀ k : ℕ, (⟨(i0.val + k) % m, Nat.mod_lt _ hm0⟩ : Fin m) ∈ S := by
    intro k
    induction k with
    | zero =>
      have : (⟨(i0.val + 0) % m, Nat.mod_lt _ hm0⟩ : Fin m) = i0 :=
        Fin.ext (by simp [Nat.mod_eq_of_lt i0.isLt])
      rwa [this]
    | succ k ih =>
      have hstep : cycSucc hm0 ⟨(i0.val + k) % m, Nat.mod_lt _ hm0⟩ =
          ⟨(i0.val + (k + 1)) % m, Nat.mod_lt _ hm0⟩ := by
        apply Fin.ext
        dsimp only [cycSucc]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      rw [← hstep]
      exact hnone _ ih
  have hall : S = Finset.univ := by
    ext j
    simp only [Finset.mem_univ, iff_true]
    have hmod : (i0.val + (j.val + m - i0.val)) % m = j.val := by
      have hi0lt := i0.isLt
      have hsum : i0.val + (j.val + m - i0.val) = j.val + m := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    have hj : (⟨(i0.val + (j.val + m - i0.val)) % m, Nat.mod_lt _ hm0⟩ : Fin m) = j :=
      Fin.ext hmod
    rw [← hj]
    exact hreach (j.val + m - i0.val)
  rw [hall, Finset.card_univ, Fintype.card_fin] at hlt
  omega

private lemma cycle_boundary_ge_two {m : ℕ} (hm : 3 ≤ m) {S : Finset (Fin m)}
    (hne : 0 < S.card) (hlt : S.card < m) :
    2 ≤ (Finset.univ.filter (fun i : Fin m =>
      xor (decide (i ∈ S)) (decide (cycSucc (by omega) i ∈ S)) = true)).card := by
  obtain ⟨i, hiS, hisucc⟩ := cycle_exists_exit hm hne hlt
  have hcne : 0 < Sᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]; omega
  have hclt : Sᶜ.card < m := by rw [Finset.card_compl, Fintype.card_fin]; omega
  obtain ⟨j, hjc, hjsuccc⟩ := cycle_exists_exit hm hcne hclt
  have hjS : j ∉ S := Finset.mem_compl.mp hjc
  have hjsucc : cycSucc (by omega) j ∈ S := by
    by_contra hnot
    exact hjsuccc (Finset.mem_compl.mpr hnot)
  have hij : i ≠ j := fun h => hjS (h ▸ hiS)
  have hsub : ({i, j} : Finset (Fin m)) ⊆ Finset.univ.filter (fun x : Fin m =>
      xor (decide (x ∈ S)) (decide (cycSucc (by omega) x ∈ S)) = true) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl
    · simp [hiS, hisucc]
    · simp [hjS, hjsucc]
  calc 2 = ({i, j} : Finset (Fin m)).card := (Finset.card_pair hij).symm
    _ ≤ _ := Finset.card_le_card hsub

/-- The 2D torus graph $C_m \square C_m$ on `Fin m × Fin m` (4-regular and connected for $m \ge 3$). -/
def torus2D (m : ℕ) : SimpleGraph (Fin m × Fin m) where
  Adj u v := (cycleStep m u.1 v.1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ cycleStep m u.2 v.2)
  symm := ⟨by
    rintro u v (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨cycleStep_symm h1, h2.symm⟩
    · exact Or.inr ⟨h1.symm, cycleStep_symm h2⟩⟩
  loopless := ⟨by
    rintro u (⟨h1, _⟩ | ⟨_, h2⟩)
    · exact cycleStep_irrefl u.1 h1
    · exact cycleStep_irrefl u.2 h2⟩

instance instDecidableTorus2D (m : ℕ) : DecidableRel (torus2D m).Adj := by
  intro u v; unfold torus2D; dsimp only; infer_instance

/-- `[PROVED]` The 2D torus $C_m \square C_m$ is connected for all $m \ge 3$. -/
theorem torus2D_connected {m : ℕ} (hm : 3 ≤ m) : (torus2D m).Connected := by
  have hm0 : 0 < m := by omega
  have : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  have hreach1 : ∀ (x y : Fin m) (k : ℕ),
      (torus2D m).Reachable (x, y) (⟨(x.val + k) % m, Nat.mod_lt _ hm0⟩, y) := by
    intro x y k
    induction k with
    | zero =>
      have : (⟨(x.val + 0) % m, Nat.mod_lt _ hm0⟩ : Fin m) = x :=
        Fin.ext (by simp [Nat.mod_eq_of_lt x.isLt])
      rw [this]
    | succ k ih =>
      have hstep : cycSucc hm0 ⟨(x.val + k) % m, Nat.mod_lt _ hm0⟩ =
          ⟨(x.val + (k + 1)) % m, Nat.mod_lt _ hm0⟩ := by
        apply Fin.ext; dsimp only [cycSucc]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have hadj : (torus2D m).Adj (⟨(x.val + k) % m, Nat.mod_lt _ hm0⟩, y)
          (⟨(x.val + (k + 1)) % m, Nat.mod_lt _ hm0⟩, y) := by
        rw [← hstep]; exact Or.inl ⟨cycleStep_cycSucc hm _, rfl⟩
      exact ih.trans hadj.reachable
  have hreach2 : ∀ (x y : Fin m) (k : ℕ),
      (torus2D m).Reachable (x, y) (x, ⟨(y.val + k) % m, Nat.mod_lt _ hm0⟩) := by
    intro x y k
    induction k with
    | zero =>
      have : (⟨(y.val + 0) % m, Nat.mod_lt _ hm0⟩ : Fin m) = y :=
        Fin.ext (by simp [Nat.mod_eq_of_lt y.isLt])
      rw [this]
    | succ k ih =>
      have hstep : cycSucc hm0 ⟨(y.val + k) % m, Nat.mod_lt _ hm0⟩ =
          ⟨(y.val + (k + 1)) % m, Nat.mod_lt _ hm0⟩ := by
        apply Fin.ext; dsimp only [cycSucc]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have hadj : (torus2D m).Adj (x, ⟨(y.val + k) % m, Nat.mod_lt _ hm0⟩)
          (x, ⟨(y.val + (k + 1)) % m, Nat.mod_lt _ hm0⟩) := by
        rw [← hstep]; exact Or.inr ⟨rfl, cycleStep_cycSucc hm _⟩
      exact ih.trans hadj.reachable
  refine ⟨?_⟩
  intro u v
  have h1 : (torus2D m).Reachable u (v.1, u.2) := by
    have hmod : (u.1.val + (v.1.val + m - u.1.val)) % m = v.1.val := by
      have hu := u.1.isLt
      have hsum : u.1.val + (v.1.val + m - u.1.val) = v.1.val + m := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt v.1.isLt]
    have h := hreach1 u.1 u.2 (v.1.val + m - u.1.val)
    have heq : (⟨(u.1.val + (v.1.val + m - u.1.val)) % m, Nat.mod_lt _ hm0⟩ : Fin m) = v.1 :=
      Fin.ext hmod
    rwa [heq] at h
  have h2 : (torus2D m).Reachable (v.1, u.2) v := by
    have hmod : (u.2.val + (v.2.val + m - u.2.val)) % m = v.2.val := by
      have hu := u.2.isLt
      have hsum : u.2.val + (v.2.val + m - u.2.val) = v.2.val + m := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt v.2.isLt]
    have h := hreach2 v.1 u.2 (v.2.val + m - u.2.val)
    have heq : (⟨(u.2.val + (v.2.val + m - u.2.val)) % m, Nat.mod_lt _ hm0⟩ : Fin m) = v.2 :=
      Fin.ext hmod
    rwa [heq] at h
  exact h1.trans h2

/-- `[PROVED]` Every vertex of the 2D torus $C_m \square C_m$ ($m \ge 3$) has degree `4`. -/
theorem torus2D_degree {m : ℕ} (hm : 3 ≤ m) (v : Fin m × Fin m) :
    (torus2D m).degree v = 4 := by
  have hm0 : 0 < m := by omega
  have hnb : (torus2D m).neighborFinset v =
      {(cycSucc hm0 v.1, v.2), (cycPred hm0 v.1, v.2),
       (v.1, cycSucc hm0 v.2), (v.1, cycPred hm0 v.2)} := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    change ((cycleStep m v.1 w.1 ∧ v.2 = w.2) ∨ (v.1 = w.1 ∧ cycleStep m v.2 w.2)) ↔ _
    rw [cycleStep_iff hm v.1 w.1, cycleStep_iff hm v.2 w.2]
    rcases w with ⟨wx, wy⟩
    simp only [Prod.mk.injEq]
    constructor
    · rintro (⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl ⟨Or.inl rfl, rfl⟩
      · exact Or.inl ⟨Or.inr rfl, rfl⟩
      · exact Or.inr ⟨rfl, Or.inl rfl⟩
      · exact Or.inr ⟨rfl, Or.inr rfl⟩
  rw [SimpleGraph.degree, hnb]
  have hs1 := cycSucc_ne_self hm v.1
  have hs2 := cycSucc_ne_self hm v.2
  have hp1 : cycPred hm0 v.1 ≠ v.1 := fun h => by
    have h1 := cycSucc_pred hm0 v.1; rw [h] at h1; exact hs1 h1
  have hp2 : cycPred hm0 v.2 ≠ v.2 := fun h => by
    have h1 := cycSucc_pred hm0 v.2; rw [h] at h1; exact hs2 h1
  have hsp1 := cycSucc_ne_cycPred hm v.1
  have hsp2 := cycSucc_ne_cycPred hm v.2
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
  · intro h; exact hsp2 (congrArg Prod.snd h)
  · simp [hp1, hs2.symm, hp2.symm]
  · simp [hsp1, hs1, hs2.symm, hp2.symm]

/-- `[PROVED]` Exact edge count of the 2D torus $C_m \square C_m$ ($m \ge 3$): `2 * m ^ 2`. -/
theorem torus2D_edge_count {m : ℕ} (hm : 3 ≤ m) :
    (torus2D m).edgeFinset.card = 2 * m ^ 2 := by
  have h2 := SimpleGraph.sum_degrees_eq_twice_card_edges (torus2D m)
  have hsum : (∑ v : Fin m × Fin m, (torus2D m).degree v) = 4 * m ^ 2 := by
    rw [Finset.sum_congr rfl fun v _ => torus2D_degree hm v, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
    ring
  omega

section Torus2DIsoperimetricHelpers

private lemma torus2D_bd_ge_horiz_add_vert {m : ℕ} (hm : 3 ≤ m) (U : Finset (Fin m × Fin m)) :
    (∑ y : Fin m, (Finset.univ.filter (fun x : Fin m =>
      xor (decide ((x, y) ∈ U)) (decide ((cycSucc (by omega) x, y) ∈ U)) = true)).card) +
    (∑ x : Fin m, (Finset.univ.filter (fun y : Fin m =>
      xor (decide ((x, y) ∈ U)) (decide ((x, cycSucc (by omega) y) ∈ U)) = true)).card) ≤
    (edgeBoundary (torus2D m) U).card := by
  have hm0 : 0 < m := by omega
  let hMap : Fin m × Fin m → (torus2D m).edgeSet := fun p =>
    ⟨s((p.1, p.2), (cycSucc hm0 p.1, p.2)), Or.inl ⟨cycleStep_cycSucc hm p.1, rfl⟩⟩
  let vMap : Fin m × Fin m → (torus2D m).edgeSet := fun p =>
    ⟨s((p.1, p.2), (p.1, cycSucc hm0 p.2)), Or.inr ⟨rfl, cycleStep_cycSucc hm p.2⟩⟩
  have hMap_inj : Function.Injective hMap := by
    rintro ⟨x1, y1⟩ ⟨x2, y2⟩ heq
    have hs : s((x1, y1), (cycSucc hm0 x1, y1)) = s((x2, y2), (cycSucc hm0 x2, y2)) :=
      congrArg Subtype.val heq
    rw [Sym2.eq_iff] at hs
    have hy : y1 = y2 := by
      rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact congrArg Prod.snd h1
      · exact congrArg Prod.snd h1
    have hx : x1 = x2 := by
      apply sym2_cycSucc_inj hm
      rw [Sym2.eq_iff]
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨congrArg Prod.fst h1, congrArg Prod.fst h2⟩
      · exact Or.inr ⟨congrArg Prod.fst h1, congrArg Prod.fst h2⟩
    exact Prod.ext hx hy
  have vMap_inj : Function.Injective vMap := by
    rintro ⟨x1, y1⟩ ⟨x2, y2⟩ heq
    have hs : s((x1, y1), (x1, cycSucc hm0 y1)) = s((x2, y2), (x2, cycSucc hm0 y2)) :=
      congrArg Subtype.val heq
    rw [Sym2.eq_iff] at hs
    have hx : x1 = x2 := by
      rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact congrArg Prod.fst h1
      · exact congrArg Prod.fst h1
    have hy : y1 = y2 := by
      apply sym2_cycSucc_inj hm
      rw [Sym2.eq_iff]
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨congrArg Prod.snd h1, congrArg Prod.snd h2⟩
      · exact Or.inr ⟨congrArg Prod.snd h1, congrArg Prod.snd h2⟩
    exact Prod.ext hx hy
  have hdisj_pt : ∀ p q : Fin m × Fin m, hMap p ≠ vMap q := by
    rintro ⟨x1, y1⟩ ⟨x2, y2⟩ heq
    have hs := congrArg Subtype.val heq
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ha := congrArg Prod.fst h1
      have hb := congrArg Prod.fst h2
      exact cycSucc_ne_self hm x1 (hb.trans ha.symm)
    · have ha := congrArg Prod.fst h1
      have hb := congrArg Prod.fst h2
      exact cycSucc_ne_self hm x1 (hb.trans ha.symm)
  set Hset : Finset (Fin m × Fin m) := Finset.univ.filter fun p =>
    xor (decide ((p.1, p.2) ∈ U)) (decide ((cycSucc hm0 p.1, p.2) ∈ U)) = true
  set Vset : Finset (Fin m × Fin m) := Finset.univ.filter fun p =>
    xor (decide ((p.1, p.2) ∈ U)) (decide ((p.1, cycSucc hm0 p.2) ∈ U)) = true
  have hH_card : Hset.card = ∑ y : Fin m, (Finset.univ.filter (fun x : Fin m =>
      xor (decide ((x, y) ∈ U)) (decide ((cycSucc hm0 x, y) ∈ U)) = true)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.card_filter]
  have hV_card : Vset.card = ∑ x : Fin m, (Finset.univ.filter (fun y : Fin m =>
      xor (decide ((x, y) ∈ U)) (decide ((x, cycSucc hm0 y) ∈ U)) = true)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_filter]
  have hdisj : Disjoint (Hset.image hMap) (Vset.image vMap) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨p, _, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨q, _, hq⟩
    exact hdisj_pt p q hq.symm
  have hsub : Hset.image hMap ∪ Vset.image vMap ⊆ edgeBoundary (torus2D m) U := by
    intro e he
    rcases Finset.mem_union.mp he with he1 | he2
    · rcases Finset.mem_image.mp he1 with ⟨p, hp, rfl⟩
      rw [mem_edgeBoundary]
      exact (Finset.mem_filter.mp hp).2
    · rcases Finset.mem_image.mp he2 with ⟨p, hp, rfl⟩
      rw [mem_edgeBoundary]
      exact (Finset.mem_filter.mp hp).2
  calc _ = Hset.card + Vset.card := by rw [hH_card, hV_card]
    _ = (Hset.image hMap).card + (Vset.image vMap).card := by
        rw [Finset.card_image_of_injective _ hMap_inj, Finset.card_image_of_injective _ vMap_inj]
    _ = (Hset.image hMap ∪ Vset.image vMap).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (edgeBoundary (torus2D m) U).card := Finset.card_le_card hsub

private lemma torus2D_case3_sq {m : ℕ} (hm : 3 ≤ m) (W : Finset (Fin m × Fin m))
    (hno_full : ∀ y : Fin m, (Finset.univ.filter (fun x : Fin m => (x, y) ∈ W)).card < m)
    (hex_empty : ∃ y0 : Fin m, (Finset.univ.filter (fun x : Fin m => (x, y0) ∈ W)).card = 0) :
    16 * W.card ≤ (edgeBoundary (torus2D m) W).card ^ 2 := by
  have hm0 : 0 < m := by omega
  obtain ⟨y0, hy0⟩ := hex_empty
  let row : Fin m → Finset (Fin m) := fun y => Finset.univ.filter (fun x => (x, y) ∈ W)
  let col : Fin m → Finset (Fin m) := fun x => Finset.univ.filter (fun y => (x, y) ∈ W)
  let Rne : Finset (Fin m) := Finset.univ.filter (fun y => 0 < (row y).card)
  let Cne : Finset (Fin m) := Finset.univ.filter (fun x => 0 < (col x).card)
  have hW_sub : W ⊆ Cne ×ˢ Rne := by
    rintro ⟨x, y⟩ hxy
    rw [Finset.mem_product]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mpr ⟨y, ?_⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mpr ⟨x, ?_⟩⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
  have hW_le : W.card ≤ Cne.card * Rne.card := by
    calc W.card ≤ (Cne ×ˢ Rne).card := Finset.card_le_card hW_sub
      _ = Cne.card * Rne.card := Finset.card_product _ _
  have hH_ge : 2 * Rne.card ≤ ∑ y : Fin m, (Finset.univ.filter (fun x : Fin m =>
      xor (decide ((x, y) ∈ W)) (decide ((cycSucc hm0 x, y) ∈ W)) = true)).card := by
    calc 2 * Rne.card = ∑ _y ∈ Rne, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ y ∈ Rne, (Finset.univ.filter (fun x : Fin m =>
            xor (decide ((x, y) ∈ W)) (decide ((cycSucc hm0 x, y) ∈ W)) = true)).card := by
          refine Finset.sum_le_sum fun y hy => ?_
          have hpos : 0 < (row y).card := (Finset.mem_filter.mp hy).2
          have hlt : (row y).card < m := hno_full y
          have h2 := cycle_boundary_ge_two hm hpos hlt
          have hfilt : (Finset.univ.filter (fun x : Fin m =>
              xor (decide (x ∈ row y)) (decide (cycSucc hm0 x ∈ row y)) = true)) =
            (Finset.univ.filter (fun x : Fin m =>
              xor (decide ((x, y) ∈ W)) (decide ((cycSucc hm0 x, y) ∈ W)) = true)) := by
            ext x; simp [row]
          rwa [hfilt] at h2
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hcol_lt : ∀ x : Fin m, (col x).card < m := by
    intro x
    have hy0_not : y0 ∉ col x := by
      intro hmem
      have hxy : (x, y0) ∈ W := (Finset.mem_filter.mp hmem).2
      have hxrow : x ∈ row y0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
      have hpos0 : 0 < (row y0).card := Finset.card_pos.mpr ⟨x, hxrow⟩
      change (row y0).card = 0 at hy0
      omega
    have hss : col x ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun heq => by
      have : y0 ∈ col x := by rw [heq]; exact Finset.mem_univ y0
      exact hy0_not this
    have hlt := Finset.card_lt_card hss
    rwa [Finset.card_univ, Fintype.card_fin] at hlt
  have hV_ge : 2 * Cne.card ≤ ∑ x : Fin m, (Finset.univ.filter (fun y : Fin m =>
      xor (decide ((x, y) ∈ W)) (decide ((x, cycSucc hm0 y) ∈ W)) = true)).card := by
    calc 2 * Cne.card = ∑ _x ∈ Cne, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ Cne, (Finset.univ.filter (fun y : Fin m =>
            xor (decide ((x, y) ∈ W)) (decide ((x, cycSucc hm0 y) ∈ W)) = true)).card := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hpos : 0 < (col x).card := (Finset.mem_filter.mp hx).2
          have hlt : (col x).card < m := hcol_lt x
          have h2 := cycle_boundary_ge_two hm hpos hlt
          have hfilt : (Finset.univ.filter (fun y : Fin m =>
              xor (decide (y ∈ col x)) (decide (cycSucc hm0 y ∈ col x)) = true)) =
            (Finset.univ.filter (fun y : Fin m =>
              xor (decide ((x, y) ∈ W)) (decide ((x, cycSucc hm0 y) ∈ W)) = true)) := by
            ext y; simp [col]
          rwa [hfilt] at h2
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hB_ge : 2 * (Rne.card + Cne.card) ≤ (edgeBoundary (torus2D m) W).card := by
    have := torus2D_bd_ge_horiz_add_vert hm W
    omega
  have hamgm : 4 * (Cne.card * Rne.card) ≤ (Rne.card + Cne.card) ^ 2 := by
    rcases le_total Cne.card Rne.card with hle | hle
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      rw [hd]; nlinarith
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      rw [hd]; nlinarith
  nlinarith

private lemma torus2D_isoperimetric_half {m : ℕ} (hm : 3 ≤ m)
    (U : Finset (Fin m × Fin m)) (hhalf : 2 * U.card ≤ m ^ 2) :
    4 * U.card ≤ m * (edgeBoundary (torus2D m) U).card := by
  have hm0 : 0 < m := by omega
  let row : Fin m → Finset (Fin m) := fun y => Finset.univ.filter (fun x => (x, y) ∈ U)
  let col : Fin m → Finset (Fin m) := fun x => Finset.univ.filter (fun y => (x, y) ∈ U)
  have hU_le : U.card ≤ m ^ 2 := by nlinarith
  by_cases hfull : ∃ y1 : Fin m, (row y1).card = m
  · by_cases hempty : ∃ y2 : Fin m, (row y2).card = 0
    · -- Case 1: both a full row and an empty row exist -> every column is partial -> B ≥ 2m
      obtain ⟨y1, hy1⟩ := hfull
      obtain ⟨y2, hy2⟩ := hempty
      have hV_ge : 2 * m ≤ ∑ x : Fin m, (Finset.univ.filter (fun y : Fin m =>
          xor (decide ((x, y) ∈ U)) (decide ((x, cycSucc hm0 y) ∈ U)) = true)).card := by
        calc 2 * m = ∑ _x : Fin m, 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
          _ ≤ _ := by
              refine Finset.sum_le_sum fun x _ => ?_
              have hy1_mem : y1 ∈ col x := by
                have hrow1 : row y1 = Finset.univ :=
                  Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hy1)
                have hx1 : x ∈ row y1 := hrow1 ▸ Finset.mem_univ x
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx1).2⟩
              have hy2_nmem : y2 ∉ col x := by
                intro hmem
                have hx2 : x ∈ row y2 :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hmem).2⟩
                have : 0 < (row y2).card := Finset.card_pos.mpr ⟨x, hx2⟩
                omega
              have hpos : 0 < (col x).card := Finset.card_pos.mpr ⟨y1, hy1_mem⟩
              have hlt : (col x).card < m := by
                have hss : col x ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun heq => by
                  have : y2 ∈ col x := by rw [heq]; exact Finset.mem_univ y2
                  exact hy2_nmem this
                have h := Finset.card_lt_card hss
                rwa [Finset.card_univ, Fintype.card_fin] at h
              have h2 := cycle_boundary_ge_two hm hpos hlt
              have hfilt : (Finset.univ.filter (fun y : Fin m =>
                  xor (decide (y ∈ col x)) (decide (cycSucc hm0 y ∈ col x)) = true)) =
                (Finset.univ.filter (fun y : Fin m =>
                  xor (decide ((x, y) ∈ U)) (decide ((x, cycSucc hm0 y) ∈ U)) = true)) := by
                ext y; simp [col]
              rwa [hfilt] at h2
      have hB_ge : 2 * m ≤ (edgeBoundary (torus2D m) U).card := by
        have := torus2D_bd_ge_horiz_add_vert hm U; omega
      nlinarith
    · -- Case 4: full row exists, no empty row -> apply Case 3 to Uᶜ!
      obtain ⟨y1, hy1⟩ := hfull
      have hrow_compl : ∀ y : Fin m,
          (Finset.univ.filter (fun x : Fin m => (x, y) ∈ Uᶜ)).card = m - (row y).card := by
        intro y
        have hfeq : (Finset.univ.filter (fun x : Fin m => (x, y) ∈ Uᶜ)) = (row y)ᶜ := by
          ext x; simp [row]
        rw [hfeq, Finset.card_compl, Fintype.card_fin]
      have hno_full_c : ∀ y : Fin m,
          (Finset.univ.filter (fun x : Fin m => (x, y) ∈ Uᶜ)).card < m := by
        intro y
        rw [hrow_compl y]
        have hpos : 0 < (row y).card := by
          by_contra h0
          exact hempty ⟨y, by omega⟩
        omega
      have hex_empty_c : ∃ y0 : Fin m,
          (Finset.univ.filter (fun x : Fin m => (x, y0) ∈ Uᶜ)).card = 0 :=
        ⟨y1, by rw [hrow_compl y1, hy1]; omega⟩
      have hsq := torus2D_case3_sq hm Uᶜ hno_full_c hex_empty_c
      rw [edgeBoundary_compl, Finset.card_compl, Fintype.card_prod, Fintype.card_fin, ← sq] at hsq
      have hU_le_c : U.card ≤ m ^ 2 - U.card := by omega
      nlinarith
  · by_cases hempty : ∃ y2 : Fin m, (row y2).card = 0
    · -- Case 3: no full row, an empty row exists
      have hno_full : ∀ y : Fin m, (row y).card < m := by
        intro y
        have hle : (row y).card ≤ m := by
          have := Finset.card_le_univ (row y)
          rwa [Fintype.card_fin] at this
        have hne : (row y).card ≠ m := fun h => hfull ⟨y, h⟩
        omega
      have hsq := torus2D_case3_sq hm U hno_full hempty
      nlinarith
    · -- Case 2: no full row and no empty row -> every row is partial -> B ≥ 2m
      have hH_ge : 2 * m ≤ ∑ y : Fin m, (Finset.univ.filter (fun x : Fin m =>
          xor (decide ((x, y) ∈ U)) (decide ((cycSucc hm0 x, y) ∈ U)) = true)).card := by
        calc 2 * m = ∑ _y : Fin m, 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
          _ ≤ _ := by
              refine Finset.sum_le_sum fun y _ => ?_
              have hle : (row y).card ≤ m := by
                have := Finset.card_le_univ (row y)
                rwa [Fintype.card_fin] at this
              have hne_m : (row y).card ≠ m := fun h => hfull ⟨y, h⟩
              have hne_0 : (row y).card ≠ 0 := fun h => hempty ⟨y, h⟩
              have hpos : 0 < (row y).card := by omega
              have hlt : (row y).card < m := by omega
              have h2 := cycle_boundary_ge_two hm hpos hlt
              have hfilt : (Finset.univ.filter (fun x : Fin m =>
                  xor (decide (x ∈ row y)) (decide (cycSucc hm0 x ∈ row y)) = true)) =
                (Finset.univ.filter (fun x : Fin m =>
                  xor (decide ((x, y) ∈ U)) (decide ((cycSucc hm0 x, y) ∈ U)) = true)) := by
                ext x; simp [row]
              rwa [hfilt] at h2
      have hB_ge : 2 * m ≤ (edgeBoundary (torus2D m) U).card := by
        have := torus2D_bd_ge_horiz_add_vert hm U; omega
      nlinarith

end Torus2DIsoperimetricHelpers

/-- `[PROVED]` Linear edge-isoperimetric inequality for the 2D torus $C_m \square C_m$ ($m \ge 3$):
for every vertex subset $U$, $4 \min(|U|, m^2 - |U|) \le m \cdot |\delta(U)|$. -/
theorem torus2D_isoperimetric {m : ℕ} (hm : 3 ≤ m) (U : Finset (Fin m × Fin m)) :
    4 * min U.card (m ^ 2 - U.card) ≤ m * (edgeBoundary (torus2D m) U).card := by
  by_cases hhalf : 2 * U.card ≤ m ^ 2
  · have hmin : min U.card (m ^ 2 - U.card) = U.card := min_eq_left (by omega)
    rw [hmin]
    exact torus2D_isoperimetric_half hm U hhalf
  · have hUc_card : Uᶜ.card = m ^ 2 - U.card := by
      rw [Finset.card_compl, Fintype.card_prod, Fintype.card_fin, sq]
    have hhalf_c : 2 * Uᶜ.card ≤ m ^ 2 := by omega
    have hmin : min U.card (m ^ 2 - U.card) = Uᶜ.card := by
      rw [hUc_card]; exact min_eq_right (by omega)
    rw [hmin, ← edgeBoundary_compl (torus2D m) U]
    exact torus2D_isoperimetric_half hm Uᶜ hhalf_c

/-- `[PROVED]` Unconditional $\Omega(\sqrt{N})$ Polynomial Calculus degree lower bound for Tseitin
contradictions on the 2D torus $C_m \square C_m$ ($N = m^2$ vertices, $2m^2$ edges) over ANY
field `F`: for all $m \ge 8$ and any $\pm 1$ charge `χ`, `tseitinAxioms (torus2D m) χ` has no
PC refutation of degree $\le m / 2$. -/
theorem torus2D_tseitin_pc_degree_lb {F : Type*} [Field F] {m : ℕ} (hm : 8 ≤ m)
    (χ : Fin m × Fin m → F) (hχ : IsPmOneCharge χ) :
    ¬ PCDerives (tseitinAxioms (torus2D m) χ) (m / 2) 1 := by
  have hcardV : Fintype.card (Fin m × Fin m) = m ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, sq]
  refine tseitin_pc_degree_lb (torus2D m) (torus2D_connected (by omega)) χ hχ (m ^ 2 / 4) (m / 2)
    ?_ ?_ ?_ ?_
  · have : 64 ≤ m ^ 2 := by nlinarith
    omega
  · rw [hcardV]
    have : 64 ≤ m ^ 2 := by nlinarith
    omega
  · intro v
    rw [torus2D_degree (by omega) v]
    omega
  · intro U hlo hhi
    rw [hcardV] at hhi
    have hiso := torus2D_isoperimetric (by omega : 3 ≤ m) U
    have hmin_ge : m ^ 2 / 4 + 1 ≤ min U.card (m ^ 2 - U.card) :=
      le_min (by omega) (by omega)
    have h4 : m ^ 2 < 4 * min U.card (m ^ 2 - U.card) := by omega
    have hm_mul : m * (2 * (m / 2)) < m * (edgeBoundary (torus2D m) U).card := by
      have h2m : 2 * (m / 2) ≤ m := by omega
      have hsq : m * (2 * (m / 2)) ≤ m ^ 2 := by nlinarith
      omega
    exact Nat.lt_of_mul_lt_mul_left hm_mul

/-- `[PROVED]` Explicit unsatisfiable 2D torus Tseitin witness over any field `F` with `(2 : F) ≠ 0`:
for all $m \ge 8$, the odd-charge Tseitin system on $C_m \square C_m$ is unsatisfiable yet admits
no PC refutation of degree $\le m / 2$. -/
theorem torus2D_tseitin_unsat_and_hard {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {m : ℕ} (hm : 8 ≤ m) :
    let v0 : Fin m × Fin m := (⟨0, by omega⟩, ⟨0, by omega⟩)
    (¬ ∃ α : (torus2D m).edgeSet → F,
      ∀ a ∈ tseitinAxioms (torus2D m) (oddCharge (F := F) v0), eval α a = 0) ∧
    ¬ PCDerives (tseitinAxioms (torus2D m) (oddCharge (F := F) v0)) (m / 2) 1 := by
  intro v0
  exact ⟨tseitin_unsat (torus2D m) (oddCharge (F := F) v0) h2 (prod_oddCharge v0),
    torus2D_tseitin_pc_degree_lb hm (oddCharge (F := F) v0) (oddCharge_isPmOne v0)⟩

/-- The 3D torus graph $C_m \square C_m \square C_m$ on `Fin m × Fin m × Fin m` (6-regular and
connected for $m \ge 3$). -/
def torus3D (m : ℕ) : SimpleGraph (Fin m × Fin m × Fin m) where
  Adj u v :=
    (cycleStep m u.1 v.1 ∧ u.2.1 = v.2.1 ∧ u.2.2 = v.2.2) ∨
    (u.1 = v.1 ∧ cycleStep m u.2.1 v.2.1 ∧ u.2.2 = v.2.2) ∨
    (u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ cycleStep m u.2.2 v.2.2)
  symm := ⟨by
    rintro u v (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inl ⟨cycleStep_symm h1, h2.symm, h3.symm⟩
    · exact Or.inr (Or.inl ⟨h1.symm, cycleStep_symm h2, h3.symm⟩)
    · exact Or.inr (Or.inr ⟨h1.symm, h2.symm, cycleStep_symm h3⟩)⟩
  loopless := ⟨by
    rintro u (⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩)
    · exact cycleStep_irrefl u.1 h1
    · exact cycleStep_irrefl u.2.1 h2
    · exact cycleStep_irrefl u.2.2 h3⟩

instance instDecidableTorus3D (m : ℕ) : DecidableRel (torus3D m).Adj := by
  intro u v; unfold torus3D; dsimp only; infer_instance

/-- `[PROVED]` The 3D torus $C_m \square C_m \square C_m$ is connected for all $m \ge 3$. -/
theorem torus3D_connected {m : ℕ} (hm : 3 ≤ m) : (torus3D m).Connected := by
  have hm0 : 0 < m := by omega
  have : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  have hreach1 : ∀ (x y z : Fin m) (k : ℕ),
      (torus3D m).Reachable (x, y, z) (⟨(x.val + k) % m, Nat.mod_lt _ hm0⟩, y, z) := by
    intro x y z k
    induction k with
    | zero =>
      have : (⟨(x.val + 0) % m, Nat.mod_lt _ hm0⟩ : Fin m) = x :=
        Fin.ext (by simp [Nat.mod_eq_of_lt x.isLt])
      rw [this]
    | succ k ih =>
      have hstep : cycSucc hm0 ⟨(x.val + k) % m, Nat.mod_lt _ hm0⟩ =
          ⟨(x.val + (k + 1)) % m, Nat.mod_lt _ hm0⟩ := by
        apply Fin.ext; dsimp only [cycSucc]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have hadj : (torus3D m).Adj (⟨(x.val + k) % m, Nat.mod_lt _ hm0⟩, y, z)
          (⟨(x.val + (k + 1)) % m, Nat.mod_lt _ hm0⟩, y, z) := by
        rw [← hstep]; exact Or.inl ⟨cycleStep_cycSucc hm _, rfl, rfl⟩
      exact ih.trans hadj.reachable
  have hreach2 : ∀ (x y z : Fin m) (k : ℕ),
      (torus3D m).Reachable (x, y, z) (x, ⟨(y.val + k) % m, Nat.mod_lt _ hm0⟩, z) := by
    intro x y z k
    induction k with
    | zero =>
      have : (⟨(y.val + 0) % m, Nat.mod_lt _ hm0⟩ : Fin m) = y :=
        Fin.ext (by simp [Nat.mod_eq_of_lt y.isLt])
      rw [this]
    | succ k ih =>
      have hstep : cycSucc hm0 ⟨(y.val + k) % m, Nat.mod_lt _ hm0⟩ =
          ⟨(y.val + (k + 1)) % m, Nat.mod_lt _ hm0⟩ := by
        apply Fin.ext; dsimp only [cycSucc]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have hadj : (torus3D m).Adj (x, ⟨(y.val + k) % m, Nat.mod_lt _ hm0⟩, z)
          (x, ⟨(y.val + (k + 1)) % m, Nat.mod_lt _ hm0⟩, z) := by
        rw [← hstep]; exact Or.inr (Or.inl ⟨rfl, cycleStep_cycSucc hm _, rfl⟩)
      exact ih.trans hadj.reachable
  have hreach3 : ∀ (x y z : Fin m) (k : ℕ),
      (torus3D m).Reachable (x, y, z) (x, y, ⟨(z.val + k) % m, Nat.mod_lt _ hm0⟩) := by
    intro x y z k
    induction k with
    | zero =>
      have : (⟨(z.val + 0) % m, Nat.mod_lt _ hm0⟩ : Fin m) = z :=
        Fin.ext (by simp [Nat.mod_eq_of_lt z.isLt])
      rw [this]
    | succ k ih =>
      have hstep : cycSucc hm0 ⟨(z.val + k) % m, Nat.mod_lt _ hm0⟩ =
          ⟨(z.val + (k + 1)) % m, Nat.mod_lt _ hm0⟩ := by
        apply Fin.ext; dsimp only [cycSucc]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have hadj : (torus3D m).Adj (x, y, ⟨(z.val + k) % m, Nat.mod_lt _ hm0⟩)
          (x, y, ⟨(z.val + (k + 1)) % m, Nat.mod_lt _ hm0⟩) := by
        rw [← hstep]; exact Or.inr (Or.inr ⟨rfl, rfl, cycleStep_cycSucc hm _⟩)
      exact ih.trans hadj.reachable
  refine ⟨?_⟩
  rintro ⟨ux, uy, uz⟩ ⟨vx, vy, vz⟩
  have hmod : ∀ a b : Fin m, (⟨(a.val + (b.val + m - a.val)) % m, Nat.mod_lt _ hm0⟩ : Fin m) = b := by
    intro a b
    apply Fin.ext
    dsimp only
    have ha := a.isLt
    have hsum : a.val + (b.val + m - a.val) = b.val + m := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
  have h1 : (torus3D m).Reachable (ux, uy, uz) (vx, uy, uz) := by
    have h := hreach1 ux uy uz (vx.val + m - ux.val); rwa [hmod ux vx] at h
  have h2 : (torus3D m).Reachable (vx, uy, uz) (vx, vy, uz) := by
    have h := hreach2 vx uy uz (vy.val + m - uy.val); rwa [hmod uy vy] at h
  have h3 : (torus3D m).Reachable (vx, vy, uz) (vx, vy, vz) := by
    have h := hreach3 vx vy uz (vz.val + m - uz.val); rwa [hmod uz vz] at h
  exact (h1.trans h2).trans h3

/-- `[PROVED]` Every vertex of the 3D torus $C_m \square C_m \square C_m$ ($m \ge 3$) has degree `6`. -/
theorem torus3D_degree {m : ℕ} (hm : 3 ≤ m) (v : Fin m × Fin m × Fin m) :
    (torus3D m).degree v = 6 := by
  have hm0 : 0 < m := by omega
  rcases v with ⟨vx, vy, vz⟩
  have hnb : (torus3D m).neighborFinset (vx, vy, vz) =
      {(cycSucc hm0 vx, vy, vz), (cycPred hm0 vx, vy, vz),
       (vx, cycSucc hm0 vy, vz), (vx, cycPred hm0 vy, vz),
       (vx, vy, cycSucc hm0 vz), (vx, vy, cycPred hm0 vz)} := by
    ext ⟨wx, wy, wz⟩
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    change ((cycleStep m vx wx ∧ vy = wy ∧ vz = wz) ∨
      (vx = wx ∧ cycleStep m vy wy ∧ vz = wz) ∨
      (vx = wx ∧ vy = wy ∧ cycleStep m vz wz)) ↔ _
    rw [cycleStep_iff hm vx wx, cycleStep_iff hm vy wy, cycleStep_iff hm vz wz]
    simp only [Prod.mk.injEq]
    constructor
    · rintro (⟨rfl | rfl, rfl, rfl⟩ | ⟨rfl, rfl | rfl, rfl⟩ | ⟨rfl, rfl, rfl | rfl⟩)
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
              ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · exact Or.inl ⟨Or.inl rfl, rfl, rfl⟩
      · exact Or.inl ⟨Or.inr rfl, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, Or.inr rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl, Or.inl rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl, Or.inr rfl⟩)
  rw [SimpleGraph.degree, hnb]
  have hsx := cycSucc_ne_self hm vx
  have hsy := cycSucc_ne_self hm vy
  have hsz := cycSucc_ne_self hm vz
  have hpx : cycPred hm0 vx ≠ vx := fun h => by
    have h1 := cycSucc_pred hm0 vx; rw [h] at h1; exact hsx h1
  have hpy : cycPred hm0 vy ≠ vy := fun h => by
    have h1 := cycSucc_pred hm0 vy; rw [h] at h1; exact hsy h1
  have hpz : cycPred hm0 vz ≠ vz := fun h => by
    have h1 := cycSucc_pred hm0 vz; rw [h] at h1; exact hsz h1
  have hspx := cycSucc_ne_cycPred hm vx
  have hspy := cycSucc_ne_cycPred hm vy
  have hspz := cycSucc_ne_cycPred hm vz
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
  · intro h; exact hspz (congrArg (fun p => p.2.2) h)
  · simp [hpy, hsz.symm, hpz.symm]
  · simp [hspy, hsy, hsz.symm, hpz.symm]
  · simp [hpx, hsy.symm, hpy.symm, hsz.symm, hpz.symm]
  · simp [hspx, hsx, hsy.symm, hpy.symm, hsz.symm, hpz.symm]

/-- `[PROVED]` Exact edge count of the 3D torus $C_m \square C_m \square C_m$ ($m \ge 3$): `3 * m ^ 3`. -/
theorem torus3D_edge_count {m : ℕ} (hm : 3 ≤ m) :
    (torus3D m).edgeFinset.card = 3 * m ^ 3 := by
  have h2 := SimpleGraph.sum_degrees_eq_twice_card_edges (torus3D m)
  have hsum : (∑ v : Fin m × Fin m × Fin m, (torus3D m).degree v) = 6 * m ^ 3 := by
    rw [Finset.sum_congr rfl fun v _ => torus3D_degree hm v, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
    ring
  omega

section Torus3DCutGapHelpers

private lemma torus3D_bd_ge_vertical {m : ℕ} (hm : 3 ≤ m) (U : Finset (Fin m × Fin m × Fin m)) :
    (∑ xy : Fin m × Fin m, (Finset.univ.filter (fun z : Fin m =>
      xor (decide ((xy.1, xy.2, z) ∈ U)) (decide ((xy.1, xy.2, cycSucc (by omega) z) ∈ U)) = true)).card) ≤
    (edgeBoundary (torus3D m) U).card := by
  have hm0 : 0 < m := by omega
  let zMap : (Fin m × Fin m) × Fin m → (torus3D m).edgeSet := fun p =>
    ⟨s((p.1.1, p.1.2, p.2), (p.1.1, p.1.2, cycSucc hm0 p.2)),
      Or.inr (Or.inr ⟨rfl, rfl, cycleStep_cycSucc hm p.2⟩)⟩
  have hzMap_inj : Function.Injective zMap := by
    rintro ⟨⟨x1, y1⟩, z1⟩ ⟨⟨x2, y2⟩, z2⟩ heq
    have hs := congrArg Subtype.val heq
    rw [Sym2.eq_iff] at hs
    have hx : x1 = x2 := by rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact congrArg Prod.fst h1
    have hy : y1 = y2 := by rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact congrArg (fun p => p.2.1) h1
    have hz : z1 = z2 := by
      apply sym2_cycSucc_inj hm
      rw [Sym2.eq_iff]
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨congrArg (fun p => p.2.2) h1, congrArg (fun p => p.2.2) h2⟩
      · exact Or.inr ⟨congrArg (fun p => p.2.2) h1, congrArg (fun p => p.2.2) h2⟩
    exact Prod.ext (Prod.ext hx hy) hz
  set Zset : Finset ((Fin m × Fin m) × Fin m) := Finset.univ.filter fun p =>
    xor (decide ((p.1.1, p.1.2, p.2) ∈ U)) (decide ((p.1.1, p.1.2, cycSucc hm0 p.2) ∈ U)) = true
  have hZ_card : Zset.card = ∑ xy : Fin m × Fin m, (Finset.univ.filter (fun z : Fin m =>
      xor (decide ((xy.1, xy.2, z) ∈ U)) (decide ((xy.1, xy.2, cycSucc hm0 z) ∈ U)) = true)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun xy _ => ?_
    rw [Finset.card_filter]
  have hsub : Zset.image zMap ⊆ edgeBoundary (torus3D m) U := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
    rw [mem_edgeBoundary]
    exact (Finset.mem_filter.mp hp).2
  calc _ = Zset.card := hZ_card.symm
    _ = (Zset.image zMap).card := (Finset.card_image_of_injective _ hzMap_inj).symm
    _ ≤ (edgeBoundary (torus3D m) U).card := Finset.card_le_card hsub

private lemma torus3D_bd_ge_slices {m : ℕ} (U : Finset (Fin m × Fin m × Fin m)) :
    (∑ z : Fin m, (edgeBoundary (torus2D m)
      (Finset.univ.filter (fun xy : Fin m × Fin m => (xy.1, xy.2, z) ∈ U))).card) ≤
    (edgeBoundary (torus3D m) U).card := by
  let liftEdge : Fin m × (torus2D m).edgeSet → (torus3D m).edgeSet := fun p =>
    ⟨Sym2.map (fun xy : Fin m × Fin m => (xy.1, xy.2, p.1)) p.2.1, by
      rcases p with ⟨z, ⟨s, hs⟩⟩
      induction s using Sym2.ind with
      | _ a b =>
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, h2, rfl⟩
        · exact Or.inr (Or.inl ⟨h1, h2, rfl⟩)⟩
  have hlift_inj : Function.Injective liftEdge := by
    rintro ⟨z1, ⟨s1, hs1⟩⟩ ⟨z2, ⟨s2, hs2⟩⟩ heq
    have hval := congrArg Subtype.val heq
    induction s1 using Sym2.ind with
    | _ a1 b1 =>
      induction s2 using Sym2.ind with
      | _ a2 b2 =>
        simp only [liftEdge, Sym2.map_mk, Sym2.eq_iff, Prod.mk.injEq] at hval
        rcases hval with ⟨⟨ha1, ha2, hz⟩, ⟨hb1, hb2, _⟩⟩ | ⟨⟨ha1, ha2, hz⟩, ⟨hb1, hb2, _⟩⟩
        · subst hz
          have ha : a1 = a2 := Prod.ext ha1 ha2
          have hb : b1 = b2 := Prod.ext hb1 hb2
          subst ha hb; rfl
        · subst hz
          have ha : a1 = b2 := Prod.ext ha1 ha2
          have hb : b1 = a2 := Prod.ext hb1 hb2
          subst ha hb
          exact Prod.ext rfl (Subtype.ext Sym2.eq_swap)
  set Sset : Finset (Fin m × (torus2D m).edgeSet) := Finset.univ.filter fun p =>
    p.2 ∈ edgeBoundary (torus2D m)
      (Finset.univ.filter (fun xy : Fin m × Fin m => (xy.1, xy.2, p.1) ∈ U))
  have hS_card : Sset.card = ∑ z : Fin m, (edgeBoundary (torus2D m)
      (Finset.univ.filter (fun xy : Fin m × Fin m => (xy.1, xy.2, z) ∈ U))).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.card_filter]
    congr 1
    ext e
    simp
  have hsub : Sset.image liftEdge ⊆ edgeBoundary (torus3D m) U := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨⟨z, ⟨s, hs⟩⟩, hp, rfl⟩
    have hmem := (Finset.mem_filter.mp hp).2
    rw [mem_edgeBoundary] at hmem ⊢
    induction s using Sym2.ind with
    | _ a b =>
      simp only [liftEdge, Sym2.map_mk, crossesCut_mk] at hmem ⊢
      simpa using hmem
  calc _ = Sset.card := hS_card.symm
    _ = (Sset.image liftEdge).card := (Finset.card_image_of_injective _ hlift_inj).symm
    _ ≤ (edgeBoundary (torus3D m) U).card := Finset.card_le_card hsub

private lemma torus3D_cut_gap_half {m : ℕ} (hm : 8 ≤ m)
    (U : Finset (Fin m × Fin m × Fin m))
    (hlo : m ^ 3 / 6 < U.card) (hhalf : 2 * U.card ≤ m ^ 3) :
    2 * m ^ 2 < 9 * (edgeBoundary (torus3D m) U).card := by
  have hm3 : 3 ≤ m := by omega
  have hm0 : 0 < m := by omega
  let slice : Fin m → Finset (Fin m × Fin m) :=
    fun z => Finset.univ.filter (fun xy => (xy.1, xy.2, z) ∈ U)
  have hsum_slice : (∑ z : Fin m, (slice z).card) = U.card := by
    have hcard : U.card = ∑ p : Fin m × Fin m × Fin m, if p ∈ U then 1 else 0 := by
      rw [← Finset.card_filter]; congr 1; ext p; simp
    rw [hcard]
    have hbij : (∑ z : Fin m, (slice z).card) =
        ∑ z : Fin m, ∑ x : Fin m, ∑ y : Fin m, if (x, y, z) ∈ U then 1 else 0 := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.card_filter, Fintype.sum_prod_type]
    rw [hbij, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
  by_cases hA : ∃ z1 : Fin m, 3 * m ^ 2 < 4 * (slice z1).card
  · -- Case A: some slice has density > 3/4, while average slice density is ≤ 1/2
    obtain ⟨z1, hz1⟩ := hA
    have hz2_ex : ∃ z2 : Fin m, 2 * (slice z2).card ≤ m ^ 2 := by
      by_contra hnone
      push Not at hnone
      have hgt : m * m ^ 2 < ∑ z : Fin m, 2 * (slice z).card := by
        calc m * m ^ 2 = ∑ _z : Fin m, m ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          _ < ∑ z : Fin m, 2 * (slice z).card :=
              Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm0⟩, Finset.mem_univ _⟩ fun z _ => hnone z
      rw [← Finset.mul_sum, hsum_slice] at hgt
      have : m * m ^ 2 = m ^ 3 := by ring
      omega
    obtain ⟨z2, hz2⟩ := hz2_ex
    set D : Finset (Fin m × Fin m) := slice z1 \ slice z2
    have hD_card : m ^ 2 < 4 * D.card := by
      have hsub : slice z1 ⊆ D ∪ slice z2 := by
        intro xy hxy
        by_cases h2 : xy ∈ slice z2
        · exact Finset.mem_union_right _ h2
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxy, h2⟩)
      have hle : (slice z1).card ≤ D.card + (slice z2).card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
    have hvert_ge : 2 * D.card ≤ (edgeBoundary (torus3D m) U).card := by
      refine le_trans ?_ (torus3D_bd_ge_vertical hm3 U)
      calc 2 * D.card = ∑ _xy ∈ D, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ xy ∈ D, (Finset.univ.filter (fun z : Fin m =>
              xor (decide ((xy.1, xy.2, z) ∈ U)) (decide ((xy.1, xy.2, cycSucc hm0 z) ∈ U)) = true)).card := by
            refine Finset.sum_le_sum fun xy hxy => ?_
            let pil : Finset (Fin m) := Finset.univ.filter (fun z => (xy.1, xy.2, z) ∈ U)
            have h1 : z1 ∈ pil := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp (Finset.mem_sdiff.mp hxy).1).2⟩
            have h2 : z2 ∉ pil := fun hm' =>
              (Finset.mem_sdiff.mp hxy).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp hm').2⟩)
            have hpos : 0 < pil.card := Finset.card_pos.mpr ⟨z1, h1⟩
            have hlt : pil.card < m := by
              have hss : pil ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun heq => by
                have : z2 ∈ pil := by rw [heq]; exact Finset.mem_univ z2
                exact h2 this
              have h := Finset.card_lt_card hss
              rwa [Finset.card_univ, Fintype.card_fin] at h
            have hge2 := cycle_boundary_ge_two hm3 hpos hlt
            have hfilt : (Finset.univ.filter (fun z : Fin m =>
                xor (decide (z ∈ pil)) (decide (cycSucc hm0 z ∈ pil)) = true)) =
              (Finset.univ.filter (fun z : Fin m =>
                xor (decide ((xy.1, xy.2, z) ∈ U)) (decide ((xy.1, xy.2, cycSucc hm0 z) ∈ U)) = true)) := by
              ext z; simp [pil]
            rwa [hfilt] at hge2
        _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega
  · -- Case B: every slice has density ≤ 3/4 -> apply 2D torus isoperimetric bound per slice
    push Not at hA
    have hslice_bound : ∀ z : Fin m,
        4 * (slice z).card ≤ 3 * m * (edgeBoundary (torus2D m) (slice z)).card := by
      intro z
      have hz_le : (slice z).card ≤ m ^ 2 := by
        have h := Finset.card_le_univ (slice z)
        rwa [Fintype.card_prod, Fintype.card_fin, ← sq] at h
      have hz_34 := hA z
      have hmin_bound : (slice z).card ≤ 3 * min (slice z).card (m ^ 2 - (slice z).card) := by
        rcases le_total (slice z).card (m ^ 2 - (slice z).card) with hle | hle
        · rw [min_eq_left hle]; omega
        · rw [min_eq_right hle]; omega
      have hiso := torus2D_isoperimetric hm3 (slice z)
      calc 4 * (slice z).card
          ≤ 4 * (3 * min (slice z).card (m ^ 2 - (slice z).card)) :=
            Nat.mul_le_mul_left 4 hmin_bound
        _ = 3 * (4 * min (slice z).card (m ^ 2 - (slice z).card)) := by ring
        _ ≤ 3 * (m * (edgeBoundary (torus2D m) (slice z)).card) := Nat.mul_le_mul_left 3 hiso
        _ = 3 * m * (edgeBoundary (torus2D m) (slice z)).card := by ring
    have hsum_bd : 4 * U.card ≤ 3 * m * (edgeBoundary (torus3D m) U).card := by
      calc 4 * U.card = ∑ z : Fin m, 4 * (slice z).card := by rw [← Finset.mul_sum, hsum_slice]
        _ ≤ ∑ z : Fin m, 3 * m * (edgeBoundary (torus2D m) (slice z)).card :=
            Finset.sum_le_sum fun z _ => hslice_bound z
        _ = 3 * m * ∑ z : Fin m, (edgeBoundary (torus2D m) (slice z)).card := by
            rw [← Finset.mul_sum]
        _ ≤ 3 * m * (edgeBoundary (torus3D m) U).card :=
            Nat.mul_le_mul_left (3 * m) (torus3D_bd_ge_slices U)
    have h6 : m ^ 3 < 6 * U.card := by omega
    have hmul : m * (2 * m ^ 2) < m * (9 * (edgeBoundary (torus3D m) U).card) := by
      have hpow : m * (2 * m ^ 2) = 2 * m ^ 3 := by ring
      have hrhs : m * (9 * (edgeBoundary (torus3D m) U).card) =
          3 * (3 * m * (edgeBoundary (torus3D m) U).card) := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_left hmul

end Torus3DCutGapHelpers

/-- `[PROVED]` Slice cut-gap theorem for the 3D torus $C_m \square C_m \square C_m$:
for all $m \ge 8$ and every vertex subset $U$ with $m^3 / 6 < |U| < m^3 - m^3 / 6$,
$2 m^2 < 9 \cdot |\delta(U)|$. -/
theorem torus3D_cut_gap {m : ℕ} (hm : 8 ≤ m) (U : Finset (Fin m × Fin m × Fin m))
    (hlo : m ^ 3 / 6 < U.card) (hhi : U.card < m ^ 3 - m ^ 3 / 6) :
    2 * m ^ 2 < 9 * (edgeBoundary (torus3D m) U).card := by
  by_cases hhalf : 2 * U.card ≤ m ^ 3
  · exact torus3D_cut_gap_half hm U hlo hhalf
  · have hUc_card : Uᶜ.card = m ^ 3 - U.card := by
      rw [Finset.card_compl, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
      have : m * (m * m) = m ^ 3 := by ring
      rw [this]
    have hU_le : U.card ≤ m ^ 3 := by
      have h := Finset.card_le_univ U
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin] at h
      have : m * (m * m) = m ^ 3 := by ring
      omega
    rw [← edgeBoundary_compl (torus3D m) U]
    exact torus3D_cut_gap_half hm Uᶜ (by omega) (by omega)

/-- `[PROVED]` Unconditional $\Omega(N^{2/3})$ Polynomial Calculus degree lower bound for Tseitin
contradictions on the 3D torus $C_m \square C_m \square C_m$ ($N = m^3$ vertices, $3 m^3$ edges)
over ANY field `F`: for all $m \ge 8$ and any $\pm 1$ charge `χ`, `tseitinAxioms (torus3D m) χ`
has no PC refutation of degree $\le m^2 / 10$. -/
theorem torus3D_tseitin_pc_degree_lb {F : Type*} [Field F] {m : ℕ} (hm : 8 ≤ m)
    (χ : Fin m × Fin m × Fin m → F) (hχ : IsPmOneCharge χ) :
    ¬ PCDerives (tseitinAxioms (torus3D m) χ) (m ^ 2 / 10) 1 := by
  have hcardV : Fintype.card (Fin m × Fin m × Fin m) = m ^ 3 := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]; ring
  have hm2 : 64 ≤ m ^ 2 := by nlinarith
  have hm3 : 512 ≤ m ^ 3 := by nlinarith
  refine tseitin_pc_degree_lb (torus3D m) (torus3D_connected (by omega)) χ hχ
    (m ^ 3 / 6) (m ^ 2 / 10) (by omega) (by rw [hcardV]; omega) ?_ ?_
  · intro v
    rw [torus3D_degree (by omega) v]
    omega
  · intro U hlo hhi
    rw [hcardV] at hhi
    have hgap := torus3D_cut_gap hm U hlo hhi
    have h18 : 9 * (2 * (m ^ 2 / 10)) ≤ 2 * m ^ 2 := by omega
    omega

/-- `[PROVED]` Explicit unsatisfiable 3D torus Tseitin witness over any field `F` with `(2 : F) ≠ 0`:
for all $m \ge 8$, the odd-charge Tseitin system on $C_m \square C_m \square C_m$ is unsatisfiable
yet admits no PC refutation of degree $\le m^2 / 10$. -/
theorem torus3D_tseitin_unsat_and_hard {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {m : ℕ} (hm : 8 ≤ m) :
    let v0 : Fin m × Fin m × Fin m := (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)
    (¬ ∃ α : (torus3D m).edgeSet → F,
      ∀ a ∈ tseitinAxioms (torus3D m) (oddCharge (F := F) v0), eval α a = 0) ∧
    ¬ PCDerives (tseitinAxioms (torus3D m) (oddCharge (F := F) v0)) (m ^ 2 / 10) 1 := by
  intro v0
  exact ⟨tseitin_unsat (torus3D m) (oddCharge (F := F) v0) h2 (prod_oddCharge v0),
    torus3D_tseitin_pc_degree_lb hm (oddCharge (F := F) v0) (oddCharge_isPmOne v0)⟩

end Part4

end ComplexityTheory.PolynomialCalculusLowerBounds
