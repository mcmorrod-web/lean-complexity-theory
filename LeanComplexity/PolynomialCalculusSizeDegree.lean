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

public import LeanComplexity.PolynomialCalculusLowerBounds
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial Calculus with Resolution: Size–Degree Trade-off & Exponential Size Lower Bounds (`[PROVED]`)

This module formalizes the **Impagliazzo–Pudlák–Sgall (1999) / Alekhnovich–Ben-Sasson–Razborov–Wigderson (2002)
size–degree trade-off** for **Polynomial Calculus with Resolution (PCR)** over an arbitrary field $F$,
together with the **degree-1 linear transfer** from $0/1$-PCR to $\pm 1$-Polynomial Calculus over any
field of characteristic $\neq 2$, and **unconditional exponential PCR monomial-size lower bounds** for
Tseitin contradictions on explicit 3D tori ($2^{\Omega(N^{1/3})}$) and bounded-degree expanders
($2^{\Omega(N)}$).

## Structure & Epistemic Status

1. **Part 1 — Polynomial Calculus with Resolution (`PCR`) over Any Field $F$ (`[PROVED]`):**
   - Twin-literal variables `Fin n × Bool` (`(i, false)` = $x_i$, `(i, true)` = $\bar{x}_i$) with
     standard Boolean, complementarity, and mutual-exclusion base axioms `pcrBoolAxiom`,
     `pcrCompAxiom`, `pcrExclAxiom`, `pcrBaseAxioms` (all of total degree $\le 2$).
   - Degree-bounded derivability `PCRDerives Axioms D p`, closure lemmas
     (`pcrDerives_totalDegree_le`, `pcrDerives_mono_deg`, `pcrDerives_mono_axioms`,
     `pcrDerives_zero`, `pcrDerives_neg`, `pcrDerives_sub`, `pcrDerives_mul_poly`), and
     soundness `pcr_sound` against $0/1$ Boolean assignments.
   - Monomial-size-tracked proofs `PCRStep`, `PCRValidLines`, `PCRProof`, `allMonomials`,
     `highDegMonomials`, `monomialSize`, the cardinality bound
     `PCRProof.highDegMonomials_card_le_monomialSize`, and
     `PCRProof.toPCRDerives_of_highDeg_empty`.

2. **Part 2 — Impagliazzo–Pudlák–Sgall (1999) / ABRW (2002) Size–Degree Trade-off (`[PROVED]`):**
   - Exact multilinearization `multilin` on `MvPolynomial`, converting any (possibly
     non-multilinear) `PCRProof` of $1$ from multilinear axioms into an internal multilinear
     proof with non-increasing monomial size.
   - Variable restriction `restrictVar` and lifting `liftVar` via `Fin.succAbove`, with
     degree-$+1$ lifting `pcrDerives_lift_mulX` and exact degree-$+0$ replay
     `pcrDerives_lift_of_X`.
   - Double-counting heavy-literal selection `exists_heavy_literal`, the IPS/ABRW size–degree
     trade-off `pcr_size_degree_tradeoff`, its contrapositive
     `pcr_monomialSize_lb_of_degree_lb`, the pure-$\mathbb{N}$ Bernoulli exponential bound
     `exp_size_of_ratio_lb`, and the unconditional exponential monomial-size lower bound
     `pcr_exp_monomialSize_lb_of_degree_lb`.

3. **Part 3 — Degree-1 Linear Transfer from $0/1$-PCR to $\pm 1$-PC (`[PROVED]`):**
   - Over any field $F$ with $(2 : F) \neq 0$, the degree-1 $F$-algebra homomorphism
     `pcrToPmOne` sending $x_i \mapsto \frac{1 - y_i}{2}$ and $\bar{x}_i \mapsto \frac{1 + y_i}{2}$
     does not increase total degree (`pcrToPmOne_totalDegree_le`) and maps every PCR base axiom
     to a scalar multiple of $y_i^2 - 1$ (or $0$).
   - Generic closure-predicate transfer `pcrDerives_transfer_pmOne`, concrete $\pm 1$-PC
     specialization `pcrDerives_to_pm1PC`, and the combined exponential size lower bound
     `pcr_exp_monomialSize_lb_of_pmOne_degree_lb`.

4. **Part 4 — Unconditional Exponential PCR Size Lower Bounds for Tseitin Contradictions (`[PROVED]`):**
   - Algebraic vertex-parity $0/1$-PCR encoding of Tseitin contradictions `tseitinPCRVertexAxiom`,
     `tseitinPCRAxioms`, multilinearity, degree bound, and unsatisfiability `tseitinPCR_unsat`.
   - General bridge `tseitin_pcr_exp_size_lb` combining Part 3 with any $\pm 1$-PC degree lower
     bound on `PolynomialCalculusLowerBounds.tseitinAxioms`.
   - Explicit 3D torus $C_m \square C_m \square C_m$ ($N = 3m^3$ variables, vertex degree $6$):
     `torus3D_tseitin_pcr_exp_size_lb` ($2^{\lfloor m/4100 \rfloor} = 2^{\Omega(N^{1/3})}$) and
     `torus3D_tseitin_pcr_unsat_and_exp_hard` over every field of characteristic $\neq 2$.
   - General bounded-degree edge-expander family: `expander_tseitin_pcr_exp_size_lb`
     ($2^{\Omega(N)}$ exponential PCR monomial size).


## References

- M. Clegg, J. Edmonds, and R. Impagliazzo, *Using the Groebner basis algorithm to find proofs
  of unsatisfiability*, STOC 1996, pp. 174–183.
- R. Impagliazzo, P. Pudlák, and J. Sgall, *Lower bounds for the polynomial calculus and the
  Gröbner basis algorithm*, Computational Complexity 8(2) (1999), 127–144.
- M. Alekhnovich, E. Ben-Sasson, A. A. Razborov, and A. Wigderson, *Space complexity in
  propositional calculus*, SIAM J. Comput. 31(4) (2002), 1184–1211.
-/

@[expose] public section

namespace ComplexityTheory.PolynomialCalculusSizeDegree

open MvPolynomial

/-! ## Private Algebraic & Degree Helpers -/

section Helpers

private lemma totalDegree_C_mul_le {σ : Type*} {F : Type*} [Field F]
    (c : F) (p : MvPolynomial σ F) :
    (C c * p).totalDegree ≤ p.totalDegree := by
  calc (C c * p).totalDegree
      ≤ (C c).totalDegree + p.totalDegree := totalDegree_mul _ _
    _ = p.totalDegree := by rw [totalDegree_C, zero_add]

private lemma totalDegree_neg_le {σ : Type*} {F : Type*} [Field F]
    (p : MvPolynomial σ F) :
    (-p).totalDegree ≤ p.totalDegree := by
  have h : -p = C (-1 : F) * p := by simp
  rw [h]
  exact totalDegree_C_mul_le (-1) p

private lemma totalDegree_sub_le {σ : Type*} {F : Type*} [Field F]
    (p q : MvPolynomial σ F) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  calc (p + -q).totalDegree
      ≤ max p.totalDegree (-q).totalDegree := totalDegree_add _ _
    _ ≤ max p.totalDegree q.totalDegree := max_le_max_left _ (totalDegree_neg_le q)

private lemma totalDegree_X_le_one {σ : Type*} {F : Type*} [Field F] (v : σ) :
    (X v : MvPolynomial σ F).totalDegree ≤ 1 := by
  rw [totalDegree_X]

private lemma totalDegree_X_mul_ge {σ : Type*} {F : Type*} [Field F]
    (v : σ) {p : MvPolynomial σ F} (hp : p ≠ 0) :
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

private lemma totalDegree_aeval_le_of_le_one {σ τ : Type*} {F : Type*} [Field F]
    (f : σ → MvPolynomial τ F) (hf : ∀ i, (f i).totalDegree ≤ 1)
    (p : MvPolynomial σ F) :
    (aeval f p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun d hd => ?_
  rw [aeval_monomial]
  have halg : algebraMap F (MvPolynomial τ F) (coeff d p) = C (coeff d p) := rfl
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

private lemma totalDegree_monomial_le {σ : Type*} {F : Type*} [Field F]
    (m : σ →₀ ℕ) (c : F) :
    (MvPolynomial.monomial m c).totalDegree ≤ m.sum (fun _ e => e) := by
  unfold MvPolynomial.totalDegree
  refine Finset.sup_le fun s hs => ?_
  have hs' : s ∈ ({m} : Finset (σ →₀ ℕ)) := MvPolynomial.support_monomial_subset hs
  rw [Finset.mem_singleton.mp hs']

private lemma monomial_eq_C_mul_monomial_one {σ : Type*} {F : Type*} [Field F]
    (m : σ →₀ ℕ) (c : F) :
    MvPolynomial.monomial m c = C c * MvPolynomial.monomial m (1 : F) := by
  rw [MvPolynomial.C_mul_monomial, mul_one]

private lemma X_mul_monomial_one {σ : Type*} {F : Type*} [Field F]
    (v : σ) (m : σ →₀ ℕ) :
    (X v : MvPolynomial σ F) * MvPolynomial.monomial m 1 =
      MvPolynomial.monomial (Finsupp.single v 1 + m) 1 := by
  rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]

private lemma monomial_add_one {σ : Type*} {F : Type*} [Field F]
    (m₁ m₂ : σ →₀ ℕ) :
    (MvPolynomial.monomial (m₁ + m₂) (1 : F) : MvPolynomial σ F) =
      MvPolynomial.monomial m₁ 1 * MvPolynomial.monomial m₂ 1 := by
  rw [MvPolynomial.monomial_mul, one_mul]

private lemma X_pow_eq_monomial {σ : Type*} {F : Type*} [Field F]
    (v : σ) (k : ℕ) :
    (X v : MvPolynomial σ F) ^ k = MvPolynomial.monomial (Finsupp.single v k) 1 := by
  induction k with
  | zero =>
    simp [MvPolynomial.monomial_zero']
  | succ k ih =>
    rw [pow_succ', ih, X_mul_monomial_one, ← Finsupp.single_add, add_comm 1 k]

private lemma geom_sum_sub_one {R : Type*} [CommRing R] (x : R) :
    ∀ k : ℕ, (x - 1) * (∑ j ∈ Finset.range k, x ^ j) = x ^ k - 1
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, mul_add, geom_sum_sub_one x k]
    ring

private lemma geom_sum_totalDegree_le {σ : Type*} {F : Type*} [Field F]
    (v : σ) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), (X v : MvPolynomial σ F) ^ j).totalDegree ≤ k := by
  refine (totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun j hj => ?_
  have hjk : j ≤ k := by
    have := Finset.mem_range.mp hj
    omega
  calc ((X v : MvPolynomial σ F) ^ j).totalDegree
      ≤ j * (X v : MvPolynomial σ F).totalDegree := totalDegree_pow _ _
    _ ≤ j * 1 := Nat.mul_le_mul_left j (totalDegree_X_le_one v)
    _ ≤ k := by omega

end Helpers

/-! ## Part 1: Polynomial Calculus with Resolution (`PCR`) over Any Field `F` (`[PROVED]`) -/

section Part1

/-- Standard PCR Boolean axiom $x_\ell^2 - x_\ell$ for a literal $\ell \in \mathrm{Fin}\,n \times \mathrm{Bool}$. -/
noncomputable def pcrBoolAxiom {n : ℕ} {F : Type*} [Field F] (ℓ : Fin n × Bool) :
    MvPolynomial (Fin n × Bool) F :=
  X ℓ ^ 2 - X ℓ

/-- Standard PCR complementarity axiom $x_i + \bar{x}_i - 1$ for variable $i \in \mathrm{Fin}\,n$. -/
noncomputable def pcrCompAxiom {n : ℕ} {F : Type*} [Field F] (i : Fin n) :
    MvPolynomial (Fin n × Bool) F :=
  X (i, false) + X (i, true) - 1

/-- Standard PCR mutual-exclusion axiom $x_i \cdot \bar{x}_i$ for variable $i \in \mathrm{Fin}\,n$. -/
noncomputable def pcrExclAxiom {n : ℕ} {F : Type*} [Field F] (i : Fin n) :
    MvPolynomial (Fin n × Bool) F :=
  X (i, false) * X (i, true)

/-- The set of all standard PCR base axioms (Boolean, complementarity, and exclusion) on `Fin n`. -/
def pcrBaseAxioms (n : ℕ) (F : Type*) [Field F] : Set (MvPolynomial (Fin n × Bool) F) :=
  {p | (∃ ℓ, p = pcrBoolAxiom ℓ) ∨ (∃ i, p = pcrCompAxiom i) ∨ (∃ i, p = pcrExclAxiom i)}

/-- `[PROVED]` Every PCR Boolean axiom has total degree at most 2. -/
theorem pcrBoolAxiom_totalDegree_le {n : ℕ} {F : Type*} [Field F] (ℓ : Fin n × Bool) :
    (pcrBoolAxiom (F := F) ℓ).totalDegree ≤ 2 := by
  unfold pcrBoolAxiom
  refine (totalDegree_sub_le _ _).trans (max_le ?_ ((totalDegree_X_le_one ℓ).trans (by omega)))
  calc ((X ℓ : MvPolynomial (Fin n × Bool) F) ^ 2).totalDegree
      ≤ 2 * (X ℓ : MvPolynomial (Fin n × Bool) F).totalDegree := totalDegree_pow _ _
    _ ≤ 2 * 1 := Nat.mul_le_mul_left 2 (totalDegree_X_le_one ℓ)
    _ = 2 := by omega

/-- `[PROVED]` Every PCR complementarity axiom has total degree at most 1. -/
theorem pcrCompAxiom_totalDegree_le {n : ℕ} {F : Type*} [Field F] (i : Fin n) :
    (pcrCompAxiom (F := F) i).totalDegree ≤ 1 := by
  unfold pcrCompAxiom
  refine (totalDegree_sub_le _ _).trans (max_le ?_ (by rw [totalDegree_one]; omega))
  exact (totalDegree_add _ _).trans (max_le (totalDegree_X_le_one _) (totalDegree_X_le_one _))

/-- `[PROVED]` Every PCR exclusion axiom has total degree at most 2. -/
theorem pcrExclAxiom_totalDegree_le {n : ℕ} {F : Type*} [Field F] (i : Fin n) :
    (pcrExclAxiom (F := F) i).totalDegree ≤ 2 := by
  unfold pcrExclAxiom
  calc ((X (i, false) : MvPolynomial (Fin n × Bool) F) * X (i, true)).totalDegree
      ≤ (X (i, false) : MvPolynomial (Fin n × Bool) F).totalDegree +
        (X (i, true) : MvPolynomial (Fin n × Bool) F).totalDegree := totalDegree_mul _ _
    _ ≤ 1 + 1 := Nat.add_le_add (totalDegree_X_le_one _) (totalDegree_X_le_one _)
    _ = 2 := rfl

/-- `[PROVED]` Every PCR base axiom has total degree at most 2. -/
theorem pcrBaseAxioms_totalDegree_le {n : ℕ} {F : Type*} [Field F]
    {p : MvPolynomial (Fin n × Bool) F} (hp : p ∈ pcrBaseAxioms n F) :
    p.totalDegree ≤ 2 := by
  rcases hp with ⟨ℓ, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact pcrBoolAxiom_totalDegree_le ℓ
  · exact (pcrCompAxiom_totalDegree_le i).trans (by omega)
  · exact pcrExclAxiom_totalDegree_le i

/-- Degree-bounded Polynomial Calculus with Resolution (`PCR`) derivability over any field `F`. -/
inductive PCRDerives {n : ℕ} {F : Type*} [Field F]
    (Axioms : Set (MvPolynomial (Fin n × Bool) F)) (D : ℕ) :
    MvPolynomial (Fin n × Bool) F → Prop where
  | zero : PCRDerives Axioms D 0
  | axiom_mem {p} : p ∈ Axioms ∪ pcrBaseAxioms n F → p.totalDegree ≤ D → PCRDerives Axioms D p
  | add {p q} : PCRDerives Axioms D p → PCRDerives Axioms D q → PCRDerives Axioms D (p + q)
  | smul (c : F) {p} : PCRDerives Axioms D p → PCRDerives Axioms D (C c * p)
  | mulX (ℓ : Fin n × Bool) {p} :
      PCRDerives Axioms D p → (X ℓ * p).totalDegree ≤ D → PCRDerives Axioms D (X ℓ * p)

/-- `[PROVED]` Every polynomial derived in `PCRDerives Axioms D` has total degree at most `D`. -/
theorem pcrDerives_totalDegree_le {n : ℕ} {F : Type*} [Field F]
    {Axioms : Set (MvPolynomial (Fin n × Bool) F)} {D : ℕ}
    {p : MvPolynomial (Fin n × Bool) F} (hp : PCRDerives Axioms D p) :
    p.totalDegree ≤ D := by
  induction hp with
  | zero => rw [totalDegree_zero]; exact Nat.zero_le D
  | axiom_mem _ hdeg => exact hdeg
  | add _ _ ihp ihq => exact (totalDegree_add _ _).trans (max_le ihp ihq)
  | smul c _ ih => exact (totalDegree_C_mul_le c _).trans ih
  | mulX _ _ hdeg _ => exact hdeg

/-- `[PROVED]` `PCRDerives` is monotone in the degree bound `D`. -/
theorem pcrDerives_mono_deg {n : ℕ} {F : Type*} [Field F]
    {Axioms : Set (MvPolynomial (Fin n × Bool) F)} {D₁ D₂ : ℕ}
    {p : MvPolynomial (Fin n × Bool) F} (hD : D₁ ≤ D₂) (hp : PCRDerives Axioms D₁ p) :
    PCRDerives Axioms D₂ p := by
  induction hp with
  | zero => exact .zero
  | axiom_mem hmem hdeg => exact .axiom_mem hmem (hdeg.trans hD)
  | add _ _ ihp ihq => exact .add ihp ihq
  | smul c _ ih => exact .smul c ih
  | mulX ℓ _ hdeg ih => exact .mulX ℓ ih (hdeg.trans hD)

/-- `[PROVED]` `PCRDerives` is monotone in the axiom set. -/
theorem pcrDerives_mono_axioms {n : ℕ} {F : Type*} [Field F]
    {A₁ A₂ : Set (MvPolynomial (Fin n × Bool) F)} {D : ℕ}
    {p : MvPolynomial (Fin n × Bool) F} (hA : A₁ ⊆ A₂) (hp : PCRDerives A₁ D p) :
    PCRDerives A₂ D p := by
  induction hp with
  | zero => exact .zero
  | axiom_mem hmem hdeg =>
    refine .axiom_mem ?_ hdeg
    rcases hmem with h | h
    · exact Or.inl (hA h)
    · exact Or.inr h
  | add _ _ ihp ihq => exact .add ihp ihq
  | smul c _ ih => exact .smul c ih
  | mulX ℓ _ hdeg ih => exact .mulX ℓ ih hdeg

/-- `[PROVED]` The zero polynomial is always derivable in `PCRDerives`. -/
theorem pcrDerives_zero {n : ℕ} {F : Type*} [Field F]
    {Axioms : Set (MvPolynomial (Fin n × Bool) F)} {D : ℕ} :
    PCRDerives Axioms D 0 :=
  .zero

/-- `[PROVED]` `PCRDerives` is closed under negation. -/
theorem pcrDerives_neg {n : ℕ} {F : Type*} [Field F]
    {Axioms : Set (MvPolynomial (Fin n × Bool) F)} {D : ℕ}
    {p : MvPolynomial (Fin n × Bool) F} (hp : PCRDerives Axioms D p) :
    PCRDerives Axioms D (-p) := by
  have h : -p = C (-1 : F) * p := by simp
  rw [h]
  exact .smul (-1) hp

/-- `[PROVED]` `PCRDerives` is closed under subtraction. -/
theorem pcrDerives_sub {n : ℕ} {F : Type*} [Field F]
    {Axioms : Set (MvPolynomial (Fin n × Bool) F)} {D : ℕ}
    {p q : MvPolynomial (Fin n × Bool) F}
    (hp : PCRDerives Axioms D p) (hq : PCRDerives Axioms D q) :
    PCRDerives Axioms D (p - q) := by
  rw [sub_eq_add_neg]
  exact .add hp (pcrDerives_neg hq)

/-- `[PROVED]` `PCRDerives` is closed under finite sums. -/
theorem pcrDerives_finset_sum {n : ℕ} {F : Type*} [Field F] {ι : Type*}
    {Axioms : Set (MvPolynomial (Fin n × Bool) F)} {D : ℕ}
    (s : Finset ι) (f : ι → MvPolynomial (Fin n × Bool) F)
    (hf : ∀ x ∈ s, PCRDerives Axioms D (f x)) :
    PCRDerives Axioms D (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pcrDerives_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact .add (hf a (Finset.mem_insert_self a s))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

private lemma pcrDerives_mul_monomial_one {n : ℕ} {F : Type*} [Field F]
    {Axioms : Set (MvPolynomial (Fin n × Bool) F)} {D : ℕ}
    {p : MvPolynomial (Fin n × Bool) F} (hp : PCRDerives Axioms D p)
    (m : (Fin n × Bool) →₀ ℕ) (hdeg : m.sum (fun _ e => e) + p.totalDegree ≤ D) :
    PCRDerives Axioms D (MvPolynomial.monomial m 1 * p) := by
  classical
  induction m using Finsupp.induction with
  | zero =>
    rw [MvPolynomial.monomial_zero', map_one, one_mul]
    exact hp
  | @single_add a e f ha he ih =>
    have hsum : (Finsupp.single a e + f).sum (fun _ k => k) = e + f.sum (fun _ k => k) := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl]
    have hfp : PCRDerives Axioms D (MvPolynomial.monomial f 1 * p) :=
      ih (by omega)
    have hpow : ∀ k : ℕ, k + f.sum (fun _ r => r) + p.totalDegree ≤ D →
        PCRDerives Axioms D ((X a : MvPolynomial (Fin n × Bool) F) ^ k *
          (MvPolynomial.monomial f 1 * p)) := by
      intro k
      induction k with
      | zero =>
        intro _
        simpa using hfp
      | succ k ihk =>
        intro hk
        have hprev := ihk (by omega)
        rw [pow_succ', mul_assoc]
        refine .mulX a hprev ?_
        have h1 := totalDegree_mul (X a : MvPolynomial (Fin n × Bool) F)
          ((X a : MvPolynomial (Fin n × Bool) F) ^ k * (MvPolynomial.monomial f 1 * p))
        have h2 := totalDegree_X_le_one (F := F) a
        have h3 := totalDegree_mul ((X a : MvPolynomial (Fin n × Bool) F) ^ k)
          (MvPolynomial.monomial f 1 * p)
        have h4 : ((X a : MvPolynomial (Fin n × Bool) F) ^ k).totalDegree ≤ k :=
          (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left k h2).trans (by omega))
        have h5 := totalDegree_mul (MvPolynomial.monomial f (1 : F)) p
        have h6 := totalDegree_monomial_le (F := F) f 1
        omega
    have hEq : MvPolynomial.monomial (Finsupp.single a e + f) (1 : F) * p =
        (X a : MvPolynomial (Fin n × Bool) F) ^ e * (MvPolynomial.monomial f 1 * p) := by
      rw [monomial_add_one, ← X_pow_eq_monomial, mul_assoc]
    rw [hEq]
    exact hpow e (by omega)

/-- `[PROVED]` Multiplying a derivable polynomial `p` by any polynomial `q` whose degree satisfies
`q.totalDegree + p.totalDegree ≤ D` remains derivable at degree `D`. -/
theorem pcrDerives_mul_poly {n : ℕ} {F : Type*} [Field F]
    {Axioms : Set (MvPolynomial (Fin n × Bool) F)} {D : ℕ}
    {p : MvPolynomial (Fin n × Bool) F} (q : MvPolynomial (Fin n × Bool) F)
    (hp : PCRDerives Axioms D p) (hdeg : q.totalDegree + p.totalDegree ≤ D) :
    PCRDerives Axioms D (q * p) := by
  rw [q.as_sum, Finset.sum_mul]
  refine pcrDerives_finset_sum q.support _ fun m hm => ?_
  rw [monomial_eq_C_mul_monomial_one, mul_assoc]
  refine .smul (coeff m q) (pcrDerives_mul_monomial_one hp m ?_)
  have hmdeg : m.sum (fun _ e => e) ≤ q.totalDegree := MvPolynomial.le_totalDegree hm
  omega

/-- Standard $0/1$ literal evaluation of a Boolean assignment $\alpha : \mathrm{Fin}\,n \to \mathrm{Bool}$:
positive literal `(i, false)` evaluates to $1$ iff $\alpha(i) = \mathrm{true}$, and negated literal
`(i, true)` evaluates to $1$ iff $\alpha(i) = \mathrm{false}$. -/
def litEval {n : ℕ} {F : Type*} [Field F] (α : Fin n → Bool) : Fin n × Bool → F
  | (i, false) => if α i then 1 else 0
  | (i, true)  => if α i then 0 else 1

private lemma eval_litEval_pcrBaseAxioms {n : ℕ} {F : Type*} [Field F]
    (α : Fin n → Bool) {p : MvPolynomial (Fin n × Bool) F} (hp : p ∈ pcrBaseAxioms n F) :
    eval (litEval (F := F) α) p = 0 := by
  rcases hp with ⟨⟨i, b⟩, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · unfold pcrBoolAxiom
    cases b <;> cases h : α i <;> simp [litEval, h]
  · unfold pcrCompAxiom
    cases h : α i <;> simp [litEval, h]
  · unfold pcrExclAxiom
    cases h : α i <;> simp [litEval, h]

/-- `[PROVED]` Every polynomial derived in `PCRDerives` vanishes on every satisfying Boolean
assignment. -/
theorem pcrDerives_eval_zero {n : ℕ} {F : Type*} [Field F]
    {Axioms : Set (MvPolynomial (Fin n × Bool) F)} {D : ℕ}
    (α : Fin n → Bool) (hα : ∀ a ∈ Axioms, eval (litEval (F := F) α) a = 0)
    {p : MvPolynomial (Fin n × Bool) F} (hp : PCRDerives Axioms D p) :
    eval (litEval (F := F) α) p = 0 := by
  induction hp with
  | zero => simp
  | axiom_mem hmem _ =>
    rcases hmem with h | h
    · exact hα _ h
    · exact eval_litEval_pcrBaseAxioms α h
  | add _ _ ihp ihq => simp [ihp, ihq]
  | smul c _ ih => simp [ih]
  | mulX ℓ _ _ ih => simp [ih]

/-- `[PROVED]` Soundness of PCR: if `Axioms` has a satisfying $0/1$ Boolean assignment, then $1$ is
not derivable at any degree `D`. -/
theorem pcr_sound {n : ℕ} {F : Type*} [Field F]
    {Axioms : Set (MvPolynomial (Fin n × Bool) F)} {D : ℕ}
    (hsat : ∃ α : Fin n → Bool, ∀ a ∈ Axioms, eval (litEval (F := F) α) a = 0) :
    ¬ PCRDerives Axioms D 1 := by
  rintro h1
  obtain ⟨α, hα⟩ := hsat
  have h0 := pcrDerives_eval_zero α hα h1
  simp at h0

/-- A single inference step in a size-tracked PCR proof (Clegg–Edmonds–Impagliazzo / IPS / ABRW). -/
inductive PCRStep {n : ℕ} {F : Type*} [Field F]
    (Axioms : Set (MvPolynomial (Fin n × Bool) F))
    (prev : List (MvPolynomial (Fin n × Bool) F)) :
    MvPolynomial (Fin n × Bool) F → Prop where
  | zero : PCRStep Axioms prev 0
  | axiom_mem {p} : p ∈ Axioms ∪ pcrBaseAxioms n F → PCRStep Axioms prev p
  | linComb {p q} (a b : F) : p ∈ prev → q ∈ prev → PCRStep Axioms prev (C a * p + C b * q)
  | mulX (ℓ : Fin n × Bool) {p} : p ∈ prev → PCRStep Axioms prev (X ℓ * p)

/-- Validity of a sequence of PCR proof lines (stored newest-first so each head is derived from its
tail). -/
def PCRValidLines {n : ℕ} {F : Type*} [Field F]
    (Axioms : Set (MvPolynomial (Fin n × Bool) F)) :
    List (MvPolynomial (Fin n × Bool) F) → Prop
  | [] => True
  | p :: rest => PCRValidLines Axioms rest ∧ PCRStep Axioms rest p

/-- A size-tracked PCR proof of `target` from `Axioms`. -/
structure PCRProof {n : ℕ} {F : Type*} [Field F]
    (Axioms : Set (MvPolynomial (Fin n × Bool) F))
    (target : MvPolynomial (Fin n × Bool) F) where
  lines : List (MvPolynomial (Fin n × Bool) F)
  valid : PCRValidLines Axioms lines
  target_mem : target ∈ lines

/-- The union of supports of all polynomials in a list. -/
noncomputable def listAllMonomials {σ : Type*} {F : Type*} [Field F] [DecidableEq σ] :
    List (MvPolynomial σ F) → Finset (σ →₀ ℕ)
  | [] => ∅
  | p :: rest => p.support ∪ listAllMonomials rest

private lemma mem_listAllMonomials {σ : Type*} {F : Type*} [Field F] [DecidableEq σ]
    {L : List (MvPolynomial σ F)} {m : σ →₀ ℕ} :
    m ∈ listAllMonomials L ↔ ∃ p ∈ L, m ∈ p.support := by
  induction L with
  | nil => simp [listAllMonomials]
  | cons p rest ih =>
    simp only [listAllMonomials, Finset.mem_union, ih, List.mem_cons]
    constructor
    · rintro (hm | ⟨q, hq, hmq⟩)
      · exact ⟨p, Or.inl rfl, hm⟩
      · exact ⟨q, Or.inr hq, hmq⟩
    · rintro ⟨q, rfl | hq, hmq⟩
      · exact Or.inl hmq
      · exact Or.inr ⟨q, hq, hmq⟩

private lemma listAllMonomials_card_le {σ : Type*} {F : Type*} [Field F] [DecidableEq σ]
    (L : List (MvPolynomial σ F)) :
    (listAllMonomials L).card ≤ (L.map (fun p => p.support.card)).sum := by
  induction L with
  | nil => simp [listAllMonomials]
  | cons p rest ih =>
    simp only [listAllMonomials, List.map_cons, List.sum_cons]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left ih _)

/-- The finite set of all monomials appearing with nonzero coefficient in any line of `π`. -/
noncomputable def PCRProof.allMonomials {n : ℕ} {F : Type*} [Field F]
    {Axioms : Set (MvPolynomial (Fin n × Bool) F)} {target : MvPolynomial (Fin n × Bool) F}
    (π : PCRProof Axioms target) : Finset ((Fin n × Bool) →₀ ℕ) :=
  listAllMonomials π.lines

/-- The finite set of all monomials of total degree strictly greater than `d` appearing in `π`. -/
noncomputable def PCRProof.highDegMonomials {n : ℕ} {F : Type*} [Field F]
    {Axioms : Set (MvPolynomial (Fin n × Bool) F)} {target : MvPolynomial (Fin n × Bool) F}
    (π : PCRProof Axioms target) (d : ℕ) : Finset ((Fin n × Bool) →₀ ℕ) :=
  π.allMonomials.filter (fun m => d < m.sum (fun _ e => e))

/-- Standard PCR monomial size: total number of monomial occurrences summed across all proof lines. -/
noncomputable def PCRProof.monomialSize {n : ℕ} {F : Type*} [Field F]
    {Axioms : Set (MvPolynomial (Fin n × Bool) F)} {target : MvPolynomial (Fin n × Bool) F}
    (π : PCRProof Axioms target) : ℕ :=
  (π.lines.map (fun p => p.support.card)).sum

/-- `[PROVED]` The number of distinct high-degree monomials in `π` is at most its monomial size. -/
theorem PCRProof.highDegMonomials_card_le_monomialSize {n : ℕ} {F : Type*} [Field F]
    {Axioms : Set (MvPolynomial (Fin n × Bool) F)} {target : MvPolynomial (Fin n × Bool) F}
    (π : PCRProof Axioms target) (d : ℕ) :
    (π.highDegMonomials d).card ≤ π.monomialSize := by
  unfold PCRProof.highDegMonomials PCRProof.allMonomials PCRProof.monomialSize
  exact (Finset.card_filter_le _ _).trans (listAllMonomials_card_le π.lines)

private lemma pcrValidLines_toPCRDerives {n : ℕ} {F : Type*} [Field F]
    {Axioms : Set (MvPolynomial (Fin n × Bool) F)} {d : ℕ}
    {L : List (MvPolynomial (Fin n × Bool) F)}
    (hvalid : PCRValidLines Axioms L)
    (hdeg : ∀ p ∈ L, p.totalDegree ≤ d) :
    ∀ p ∈ L, PCRDerives Axioms d p := by
  induction L with
  | nil => intro p hp; cases hp
  | cons p rest ih =>
    obtain ⟨hrest, hstep⟩ := hvalid
    have hdeg_rest : ∀ q ∈ rest, q.totalDegree ≤ d := fun q hq =>
      hdeg q (List.mem_cons_of_mem p hq)
    have ih_rest := ih hrest hdeg_rest
    have hp_deg : p.totalDegree ≤ d := hdeg p List.mem_cons_self
    have hp_der : PCRDerives Axioms d p := by
      cases hstep with
      | zero => exact .zero
      | axiom_mem hmem => exact .axiom_mem hmem hp_deg
      | linComb a b hq₁ hq₂ =>
        exact .add (.smul a (ih_rest _ hq₁)) (.smul b (ih_rest _ hq₂))
      | mulX ℓ hq =>
        exact .mulX ℓ (ih_rest _ hq) hp_deg
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact hp_der
    · exact ih_rest q hq'

/-- `[PROVED]` If a PCR proof `π` has no monomials of degree strictly greater than `d`, then its
target is derivable in `PCRDerives Axioms d`. -/
theorem PCRProof.toPCRDerives_of_highDeg_empty {n : ℕ} {F : Type*} [Field F]
    {Axioms : Set (MvPolynomial (Fin n × Bool) F)} {target : MvPolynomial (Fin n × Bool) F}
    {d : ℕ} (π : PCRProof Axioms target) (hempty : π.highDegMonomials d = ∅) :
    PCRDerives Axioms d target := by
  have hdeg : ∀ p ∈ π.lines, p.totalDegree ≤ d := by
    intro p hp
    unfold MvPolynomial.totalDegree
    refine Finset.sup_le fun m hm => ?_
    by_contra hlt
    push Not at hlt
    have hm_all : m ∈ π.allMonomials := mem_listAllMonomials.mpr ⟨p, hp, hm⟩
    have hm_hi : m ∈ π.highDegMonomials d := Finset.mem_filter.mpr ⟨hm_all, hlt⟩
    rw [hempty] at hm_hi
    exact Finset.notMem_empty m hm_hi
  exact pcrValidLines_toPCRDerives π.valid hdeg target π.target_mem

end Part1

/-! ## Part 2: Impagliazzo–Pudlák–Sgall (1999) / ABRW (2002) Size–Degree Trade-off (`[PROVED]`) -/

section Part2

/-- A polynomial is multilinear if every variable has exponent at most `1` in every monomial in its
support. -/
def IsMultilinear {σ : Type*} {F : Type*} [Field F] (p : MvPolynomial σ F) : Prop :=
  ∀ m ∈ p.support, ∀ x, m x ≤ 1

/-- Square-free projection of a monomial exponent vector: replaces every nonzero exponent by `1`. -/
noncomputable def mlMonom {σ : Type*} (m : σ →₀ ℕ) : σ →₀ ℕ :=
  m.mapRange (fun e => if e = 0 then 0 else 1) (by simp)

/-- Linear multilinearization operator sending every monomial `m` to its square-free projection
`mlMonom m`. -/
noncomputable def multilin {σ : Type*} {F : Type*} [Field F] [DecidableEq σ]
    (p : MvPolynomial σ F) : MvPolynomial σ F :=
  ∑ m ∈ p.support, MvPolynomial.monomial (mlMonom m) (coeff m p)

private lemma mlMonom_apply {σ : Type*} (m : σ →₀ ℕ) (x : σ) :
    mlMonom m x = if m x = 0 then 0 else 1 := by
  simp [mlMonom]

private lemma mlMonom_le_one {σ : Type*} (m : σ →₀ ℕ) (x : σ) : mlMonom m x ≤ 1 := by
  rw [mlMonom_apply]; split_ifs <;> omega

private lemma mlMonom_zero {σ : Type*} : mlMonom (0 : σ →₀ ℕ) = 0 := by
  ext x; simp [mlMonom_apply]

private lemma mlMonom_eq_self {σ : Type*} {m : σ →₀ ℕ} (hm : ∀ x, m x ≤ 1) :
    mlMonom m = m := by
  ext x
  rw [mlMonom_apply]
  have hx := hm x
  split_ifs <;> omega

private lemma mlMonom_add_right {σ : Type*} (m₁ m₂ : σ →₀ ℕ) :
    mlMonom (m₁ + m₂) = mlMonom (m₁ + mlMonom m₂) := by
  ext x
  simp only [mlMonom_apply, Finsupp.add_apply]
  by_cases h1 : m₁ x = 0 <;> by_cases h2 : m₂ x = 0 <;> simp [h1, h2]

private lemma mlMonom_single {σ : Type*} (v : σ) {k : ℕ} (hk : k ≠ 0) :
    mlMonom (Finsupp.single v k) = Finsupp.single v 1 := by
  classical
  ext x
  rw [mlMonom_apply, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> simp_all

private lemma multilin_zero {σ : Type*} {F : Type*} [Field F] [DecidableEq σ] :
    multilin (0 : MvPolynomial σ F) = 0 := by
  simp [multilin]

private lemma multilin_eq_sum_of_subset {σ : Type*} {F : Type*} [Field F] [DecidableEq σ]
    {p : MvPolynomial σ F} {S : Finset (σ →₀ ℕ)} (hS : p.support ⊆ S) :
    multilin p = ∑ m ∈ S, MvPolynomial.monomial (mlMonom m) (coeff m p) := by
  unfold multilin
  refine Finset.sum_subset hS fun m _ hm => ?_
  have hc : coeff m p = 0 := by
    by_contra hne
    exact hm (MvPolynomial.mem_support_iff.mpr hne)
  rw [hc, map_zero]

private lemma multilin_add {σ : Type*} {F : Type*} [Field F] [DecidableEq σ]
    (p q : MvPolynomial σ F) :
    multilin (p + q) = multilin p + multilin q := by
  let S : Finset (σ →₀ ℕ) := p.support ∪ q.support
  have h1 : (p + q).support ⊆ S := MvPolynomial.support_add
  have h2 : p.support ⊆ S := Finset.subset_union_left
  have h3 : q.support ⊆ S := Finset.subset_union_right
  rw [multilin_eq_sum_of_subset h1, multilin_eq_sum_of_subset h2, multilin_eq_sum_of_subset h3,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_add, map_add]

private lemma multilin_sub {σ : Type*} {F : Type*} [Field F] [DecidableEq σ]
    (p q : MvPolynomial σ F) :
    multilin (p - q) = multilin p - multilin q := by
  have h : multilin (p - q) + multilin q = multilin p := by
    rw [← multilin_add, sub_add_cancel]
  exact eq_sub_of_add_eq h

private lemma multilin_monomial {σ : Type*} {F : Type*} [Field F] [DecidableEq σ]
    (m : σ →₀ ℕ) (c : F) :
    multilin (MvPolynomial.monomial m c) = MvPolynomial.monomial (mlMonom m) c := by
  classical
  unfold multilin
  by_cases hc : c = 0
  · subst hc; simp
  · rw [MvPolynomial.support_monomial, if_neg hc, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, if_pos rfl]

private lemma multilin_one {σ : Type*} {F : Type*} [Field F] [DecidableEq σ] :
    multilin (1 : MvPolynomial σ F) = 1 := by
  rw [show (1 : MvPolynomial σ F) = MvPolynomial.monomial 0 1 by
        rw [MvPolynomial.monomial_zero', map_one],
      multilin_monomial, mlMonom_zero]

private lemma multilin_C_mul {σ : Type*} {F : Type*} [Field F] [DecidableEq σ]
    (c : F) (p : MvPolynomial σ F) :
    multilin (C c * p) = C c * multilin p := by
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [MvPolynomial.C_mul_monomial, multilin_monomial, multilin_monomial,
      MvPolynomial.C_mul_monomial]
  | add p q ihp ihq =>
    rw [mul_add, multilin_add, multilin_add, mul_add, ihp, ihq]

private lemma multilin_X_mul_multilin {σ : Type*} {F : Type*} [Field F] [DecidableEq σ]
    (v : σ) (p : MvPolynomial σ F) :
    multilin (X v * multilin p) = multilin (X v * p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [multilin_monomial]
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul,
      multilin_monomial, multilin_monomial, ← mlMonom_add_right]
  | add p q ihp ihq =>
    rw [multilin_add, mul_add, mul_add, multilin_add, multilin_add, ihp, ihq]

private lemma multilin_support_subset {σ : Type*} {F : Type*} [Field F] [DecidableEq σ]
    (p : MvPolynomial σ F) :
    (multilin p).support ⊆ p.support.image mlMonom := by
  unfold multilin
  intro m hm
  have hm' := MvPolynomial.support_sum hm
  rw [Finset.mem_biUnion] at hm'
  obtain ⟨u, hu, hmu⟩ := hm'
  have heq : m = mlMonom u := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmu)
  exact Finset.mem_image.mpr ⟨u, hu, heq.symm⟩

private lemma multilin_isMultilinear {σ : Type*} {F : Type*} [Field F] [DecidableEq σ]
    (p : MvPolynomial σ F) : IsMultilinear (multilin p) := by
  intro m hm x
  have hm' := Finset.mem_image.mp (multilin_support_subset p hm)
  obtain ⟨u, _, rfl⟩ := hm'
  exact mlMonom_le_one u x

private lemma multilin_support_card_le {σ : Type*} {F : Type*} [Field F] [DecidableEq σ]
    (p : MvPolynomial σ F) :
    (multilin p).support.card ≤ p.support.card :=
  (Finset.card_le_card (multilin_support_subset p)).trans Finset.card_image_le

private lemma multilin_eq_self_of_isMultilinear {σ : Type*} {F : Type*} [Field F] [DecidableEq σ]
    {p : MvPolynomial σ F} (hp : IsMultilinear p) :
    multilin p = p := by
  conv_rhs => rw [p.as_sum]
  unfold multilin
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [mlMonom_eq_self (hp m hm)]

private lemma multilin_pcrBoolAxiom {n : ℕ} {F : Type*} [Field F] (ℓ : Fin n × Bool) :
    multilin (pcrBoolAxiom (F := F) ℓ) = 0 := by
  unfold pcrBoolAxiom
  rw [multilin_sub, X_pow_eq_monomial, MvPolynomial.X, multilin_monomial, multilin_monomial,
    mlMonom_single ℓ (by decide), mlMonom_single ℓ (by decide), sub_self]

private lemma isMultilinear_pcrCompAxiom {n : ℕ} {F : Type*} [Field F] (i : Fin n) :
    IsMultilinear (pcrCompAxiom (F := F) i) := by
  intro m hm x
  have hne : coeff m (pcrCompAxiom (F := F) i) ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  unfold pcrCompAxiom at hne
  rw [sub_eq_add_neg, show (-1 : MvPolynomial (Fin n × Bool) F) = C (-1 : F) by simp] at hne
  simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_X, MvPolynomial.coeff_C] at hne
  by_cases h1 : Finsupp.single (i, false) 1 = m
  · subst h1; simp only [Finsupp.single_apply]; split_ifs <;> omega
  · by_cases h2 : Finsupp.single (i, true) 1 = m
    · subst h2; simp only [Finsupp.single_apply]; split_ifs <;> omega
    · by_cases h3 : (0 : (Fin n × Bool) →₀ ℕ) = m
      · subst h3; simp
      · simp [h1, h2, h3] at hne

private lemma isMultilinear_pcrExclAxiom {n : ℕ} {F : Type*} [Field F] (i : Fin n) :
    IsMultilinear (pcrExclAxiom (F := F) i) := by
  intro m hm x
  have heq : pcrExclAxiom (F := F) i =
      MvPolynomial.monomial (Finsupp.single (i, false) 1 + Finsupp.single (i, true) 1) 1 := by
    unfold pcrExclAxiom
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
  rw [heq] at hm
  have hm' := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
  subst hm'
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  split_ifs with h1 h2
  · exfalso; have := h1.trans h2.symm; simp at this
  · omega
  · omega
  · omega

private lemma isMultilinear_degree_eq_card {σ : Type*}
    {m : σ →₀ ℕ} (hm : ∀ x, m x ≤ 1) :
    m.sum (fun _ e => e) = m.support.card := by
  unfold Finsupp.sum
  rw [Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun x hx => ?_
  dsimp only
  have hne : m x ≠ 0 := Finsupp.mem_support_iff.mp hx
  have hle : m x ≤ 1 := hm x
  omega

/-- Variable restriction homomorphism `restrictVar i b`: sets literal `(i, b) ↦ 0`, its complement
`(i, !b) ↦ 1`, and shifts all remaining variables `i.succAbove j ↦ j`. -/
noncomputable def restrictVar {n : ℕ} {F : Type*} [Field F]
    (i : Fin (n + 1)) (b : Bool) :
    MvPolynomial (Fin (n + 1) × Bool) F →ₐ[F] MvPolynomial (Fin n × Bool) F :=
  aeval fun ℓ =>
    i.succAboveCases (α := fun _ => MvPolynomial (Fin n × Bool) F)
      (if ℓ.2 = b then 0 else 1)
      (fun j => X (j, ℓ.2))
      ℓ.1

/-- Variable lifting homomorphism `liftVar i`: embeds `Fin n × Bool` into `Fin (n + 1) × Bool`
via `i.succAbove`. -/
noncomputable def liftVar {n : ℕ} {F : Type*} [Field F]
    (i : Fin (n + 1)) :
    MvPolynomial (Fin n × Bool) F →ₐ[F] MvPolynomial (Fin (n + 1) × Bool) F :=
  aeval fun ℓ => X (i.succAbove ℓ.1, ℓ.2)

private lemma restrictVar_C {n : ℕ} {F : Type*} [Field F]
    (i : Fin (n + 1)) (b : Bool) (c : F) :
    restrictVar (F := F) i b (C c) = C c := by
  unfold restrictVar; exact aeval_C _ c

private lemma liftVar_C {n : ℕ} {F : Type*} [Field F]
    (i : Fin (n + 1)) (c : F) :
    liftVar (F := F) i (C c) = C c := by
  unfold liftVar; exact aeval_C _ c

private lemma restrictVar_X_self_eq_zero {n : ℕ} {F : Type*} [Field F]
    (i : Fin (n + 1)) (b : Bool) :
    restrictVar (F := F) i b (X (i, b)) = 0 := by
  simp [restrictVar]

private lemma restrictVar_X_compl_eq_one {n : ℕ} {F : Type*} [Field F]
    (i : Fin (n + 1)) (b : Bool) :
    restrictVar (F := F) i b (X (i, !b)) = 1 := by
  cases b <;> simp [restrictVar]

private lemma restrictVar_X_succAbove {n : ℕ} {F : Type*} [Field F]
    (i : Fin (n + 1)) (b : Bool) (j : Fin n) (c : Bool) :
    restrictVar (F := F) i b (X (i.succAbove j, c)) = X (j, c) := by
  simp [restrictVar]

private lemma liftVar_X {n : ℕ} {F : Type*} [Field F]
    (i : Fin (n + 1)) (j : Fin n) (c : Bool) :
    liftVar (F := F) i (X (j, c)) = X (i.succAbove j, c) := by
  simp [liftVar]

/-- `[PROVED]` `restrictVar i b` does not increase total degree. -/
theorem restrictVar_totalDegree_le {n : ℕ} {F : Type*} [Field F]
    (i : Fin (n + 1)) (b : Bool) (p : MvPolynomial (Fin (n + 1) × Bool) F) :
    (restrictVar i b p).totalDegree ≤ p.totalDegree := by
  unfold restrictVar
  refine totalDegree_aeval_le_of_le_one _ (fun ⟨v, c⟩ => ?_) p
  refine i.succAboveCases ?_ ?_ v
  · have h : i.succAboveCases (α := fun _ => MvPolynomial (Fin n × Bool) F)
        (if c = b then 0 else 1) (fun j => X (j, c)) i = if c = b then 0 else 1 := by simp
    rw [h]
    split_ifs <;> simp
  · intro j
    have h : i.succAboveCases (α := fun _ => MvPolynomial (Fin n × Bool) F)
        (if c = b then 0 else 1) (fun j => X (j, c)) (i.succAbove j) = X (j, c) := by simp
    rw [h]
    exact totalDegree_X_le_one (j, c)

/-- `[PROVED]` `liftVar i` does not increase total degree. -/
theorem liftVar_totalDegree_le {n : ℕ} {F : Type*} [Field F]
    (i : Fin (n + 1)) (p : MvPolynomial (Fin n × Bool) F) :
    (liftVar i p).totalDegree ≤ p.totalDegree := by
  unfold liftVar
  exact totalDegree_aeval_le_of_le_one _ (fun ℓ => totalDegree_X_le_one _) p

/-- `[PROVED]` Restricting any PCR base axiom produces either `0` or a PCR base axiom on `Fin n`. -/
theorem restrictVar_pcrBaseAxioms {n : ℕ} {F : Type*} [Field F]
    (i : Fin (n + 1)) (b : Bool) {p : MvPolynomial (Fin (n + 1) × Bool) F}
    (hp : p ∈ pcrBaseAxioms (n + 1) F) :
    restrictVar i b p = 0 ∨ restrictVar i b p ∈ pcrBaseAxioms n F := by
  rcases hp with ⟨⟨v, c⟩, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩
  · refine i.succAboveCases ?_ ?_ v
    · left
      unfold pcrBoolAxiom
      cases b <;> cases c <;> simp [restrictVar]
    · intro j
      right
      left
      refine ⟨(j, c), ?_⟩
      unfold pcrBoolAxiom
      simp [restrictVar]
  · refine i.succAboveCases ?_ ?_ v
    · left
      unfold pcrCompAxiom
      cases b <;> simp [restrictVar]
    · intro j
      right
      right
      left
      refine ⟨j, ?_⟩
      unfold pcrCompAxiom
      simp [restrictVar]
  · refine i.succAboveCases ?_ ?_ v
    · left
      unfold pcrExclAxiom
      cases b <;> simp [restrictVar]
    · intro j
      right
      right
      right
      refine ⟨j, ?_⟩
      unfold pcrExclAxiom
      simp [restrictVar]

/-- `[PROVED]` Lifting any PCR base axiom on `Fin n` yields a PCR base axiom on `Fin (n + 1)`. -/
theorem liftVar_pcrBaseAxioms {n : ℕ} {F : Type*} [Field F]
    (i : Fin (n + 1)) {p : MvPolynomial (Fin n × Bool) F}
    (hp : p ∈ pcrBaseAxioms n F) :
    liftVar i p ∈ pcrBaseAxioms (n + 1) F := by
  rcases hp with ⟨⟨j, c⟩, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · left
    refine ⟨(i.succAbove j, c), ?_⟩
    unfold pcrBoolAxiom
    simp [liftVar]
  · right; left
    refine ⟨i.succAbove j, ?_⟩
    unfold pcrCompAxiom
    simp [liftVar]
  · right; right
    refine ⟨i.succAbove j, ?_⟩
    unfold pcrExclAxiom
    simp [liftVar]

private def liftLit {n : ℕ} (i : Fin (n + 1)) : Fin n × Bool → Fin (n + 1) × Bool :=
  fun ℓ => (i.succAbove ℓ.1, ℓ.2)

private lemma liftLit_injective {n : ℕ} (i : Fin (n + 1)) :
    Function.Injective (liftLit i) := by
  intro ⟨j₁, c₁⟩ ⟨j₂, c₂⟩ h
  simp only [liftLit, Prod.mk.injEq] at h
  exact Prod.ext (i.succAbove_right_injective h.1) h.2

private noncomputable def dropVar {n : ℕ} (i : Fin (n + 1))
    (m : (Fin (n + 1) × Bool) →₀ ℕ) : (Fin n × Bool) →₀ ℕ :=
  Finsupp.comapDomain (liftLit i) m (liftLit_injective i).injOn

private lemma dropVar_apply {n : ℕ} (i : Fin (n + 1))
    (m : (Fin (n + 1) × Bool) →₀ ℕ) (j : Fin n) (c : Bool) :
    dropVar i m (j, c) = m (i.succAbove j, c) := by
  simp [dropVar, liftLit]

private lemma dropVar_zero {n : ℕ} (i : Fin (n + 1)) :
    dropVar i 0 = 0 := by
  ext ⟨j, c⟩; simp [dropVar_apply]

private lemma dropVar_add {n : ℕ} (i : Fin (n + 1))
    (m₁ m₂ : (Fin (n + 1) × Bool) →₀ ℕ) :
    dropVar i (m₁ + m₂) = dropVar i m₁ + dropVar i m₂ := by
  ext ⟨j, c⟩; simp [dropVar_apply]

private lemma dropVar_mlMonom {n : ℕ} (i : Fin (n + 1))
    (m : (Fin (n + 1) × Bool) →₀ ℕ) :
    dropVar i (mlMonom m) = mlMonom (dropVar i m) := by
  ext ⟨j, c⟩; simp [dropVar_apply, mlMonom_apply]

private lemma dropVar_sum_le {n : ℕ} (i : Fin (n + 1))
    (m : (Fin (n + 1) × Bool) →₀ ℕ) :
    (dropVar i m).sum (fun _ e => e) ≤ m.sum (fun _ e => e) := by
  classical
  have hsub : (dropVar i m).support.image (liftLit i) ⊆ m.support := by
    intro u hu
    obtain ⟨⟨j, c⟩, hj, rfl⟩ := Finset.mem_image.mp hu
    have hne : dropVar i m (j, c) ≠ 0 := Finsupp.mem_support_iff.mp hj
    rw [dropVar_apply] at hne
    exact Finsupp.mem_support_iff.mpr hne
  calc (dropVar i m).sum (fun _ e => e)
      = ∑ x ∈ (dropVar i m).support, m (liftLit i x) := by
        unfold Finsupp.sum
        refine Finset.sum_congr rfl fun ⟨j, c⟩ _ => dropVar_apply i m j c
    _ = ∑ u ∈ (dropVar i m).support.image (liftLit i), m u := by
        rw [Finset.sum_image (fun x _ y _ h => liftLit_injective i h)]
    _ ≤ ∑ u ∈ m.support, m u :=
        Finset.sum_le_sum_of_subset hsub
    _ = m.sum (fun _ e => e) := rfl

private lemma monomial_decompose_var {n : ℕ}
    (i : Fin (n + 1)) (b : Bool) (m : (Fin (n + 1) × Bool) →₀ ℕ) :
    m = Finsupp.single (i, b) (m (i, b)) + Finsupp.single (i, !b) (m (i, !b)) +
      Finsupp.mapDomain (liftLit i) (dropVar i m) := by
  ext ⟨v, c⟩
  refine i.succAboveCases ?_ ?_ v
  · have hnot : Finsupp.mapDomain (liftLit i) (dropVar i m) (i, c) = 0 := by
      classical
      rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨⟨j, c'⟩, h⟩
      simp only [liftLit, Prod.mk.injEq] at h
      exact Fin.succAbove_ne i j h.1
    simp only [Finsupp.add_apply, hnot, add_zero, Finsupp.single_apply]
    cases b <;> cases c <;> simp
  · intro j
    have hne1 : (i, b) ≠ (i.succAbove j, c) := fun h =>
      Fin.succAbove_ne i j (congrArg Prod.fst h).symm
    have hne2 : (i, !b) ≠ (i.succAbove j, c) := fun h =>
      Fin.succAbove_ne i j (congrArg Prod.fst h).symm
    have hmap : Finsupp.mapDomain (liftLit i) (dropVar i m) (i.succAbove j, c) =
        dropVar i m (j, c) :=
      Finsupp.mapDomain_apply (liftLit_injective i) (dropVar i m) (j, c)
    simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg hne1, if_neg hne2,
      zero_add, hmap, dropVar_apply]

private lemma sum_decompose_var {n : ℕ} (i : Fin (n + 1)) (b : Bool)
    (m : (Fin (n + 1) × Bool) →₀ ℕ) :
    m.sum (fun _ e => e) = m (i, b) + m (i, !b) + (dropVar i m).sum (fun _ e => e) := by
  conv_lhs => rw [monomial_decompose_var i b m]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl,
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]

private lemma liftVar_monomial_one {n : ℕ} {F : Type*} [Field F]
    (i : Fin (n + 1)) (u : (Fin n × Bool) →₀ ℕ) :
    liftVar (F := F) i (MvPolynomial.monomial u 1) =
      MvPolynomial.monomial (Finsupp.mapDomain (liftLit i) u) 1 := by
  induction u using Finsupp.induction with
  | zero =>
    simp [MvPolynomial.monomial_zero']
  | @single_add a e f _ _ ih =>
    rw [monomial_add_one, map_mul, ih, ← X_pow_eq_monomial, map_pow, liftVar_X,
      X_pow_eq_monomial, ← monomial_add_one, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
    rfl

private lemma restrictVar_monomial_lift {n : ℕ} {F : Type*} [Field F]
    (i : Fin (n + 1)) (b : Bool) (u : (Fin n × Bool) →₀ ℕ) :
    restrictVar (F := F) i b (MvPolynomial.monomial (Finsupp.mapDomain (liftLit i) u) 1) =
      MvPolynomial.monomial u 1 := by
  induction u using Finsupp.induction with
  | zero =>
    simp [MvPolynomial.monomial_zero']
  | @single_add a e f _ _ ih =>
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, monomial_add_one, map_mul, ih,
      ← X_pow_eq_monomial, map_pow]
    have hX : restrictVar (F := F) i b (X (liftLit i a)) = X a := by
      rcases a with ⟨j, c⟩
      exact restrictVar_X_succAbove i b j c
    rw [hX, X_pow_eq_monomial, ← monomial_add_one]

private lemma restrictVar_monomial {n : ℕ} {F : Type*} [Field F]
    (i : Fin (n + 1)) (b : Bool) (m : (Fin (n + 1) × Bool) →₀ ℕ) (c : F) :
    restrictVar (F := F) i b (MvPolynomial.monomial m c) =
      if m (i, b) = 0 then MvPolynomial.monomial (dropVar i m) c else 0 := by
  rw [monomial_eq_C_mul_monomial_one, map_mul, restrictVar_C]
  conv_lhs => rw [monomial_decompose_var i b m]
  rw [monomial_add_one, monomial_add_one, map_mul, map_mul,
    ← X_pow_eq_monomial, ← X_pow_eq_monomial, map_pow, map_pow,
    restrictVar_X_self_eq_zero, restrictVar_X_compl_eq_one, one_pow, mul_one,
    restrictVar_monomial_lift]
  split_ifs with h
  · rw [h, pow_zero, one_mul, ← monomial_eq_C_mul_monomial_one]
  · rw [zero_pow h, zero_mul, mul_zero]

private lemma restrictVar_multilin {n : ℕ} {F : Type*} [Field F]
    (i : Fin (n + 1)) (b : Bool) (p : MvPolynomial (Fin (n + 1) × Bool) F) :
    restrictVar i b (multilin p) = multilin (restrictVar i b p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [multilin_monomial, restrictVar_monomial, restrictVar_monomial]
    have hiff : mlMonom m (i, b) = 0 ↔ m (i, b) = 0 := by
      rw [mlMonom_apply]; split_ifs with h <;> simp [h]
    by_cases h : m (i, b) = 0
    · have h' : mlMonom m (i, b) = 0 := hiff.mpr h
      rw [if_pos h', if_pos h, multilin_monomial, dropVar_mlMonom]
    · have h' : mlMonom m (i, b) ≠ 0 := mt hiff.mp h
      rw [if_neg h', if_neg h, multilin_zero]
  | add p q ihp ihq =>
    rw [multilin_add, map_add, map_add, multilin_add, ihp, ihq]

private lemma restrictVar_support_subset {n : ℕ} {F : Type*} [Field F]
    (i : Fin (n + 1)) (b : Bool) (p : MvPolynomial (Fin (n + 1) × Bool) F) :
    (restrictVar i b p).support ⊆
      (p.support.filter (fun m => m (i, b) = 0)).image (dropVar i) := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  intro u hu
  have hu' := MvPolynomial.support_sum hu
  rw [Finset.mem_biUnion] at hu'
  obtain ⟨m, hm, hum⟩ := hu'
  rw [restrictVar_monomial] at hum
  split_ifs at hum with hmb
  · have heq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hum)
    exact Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨hm, hmb⟩, heq.symm⟩
  · simp at hum

/-- `[PROVED]` Restricting a multilinear polynomial preserves multilinearity. -/
theorem restrictVar_isMultilinear {n : ℕ} {F : Type*} [Field F]
    (i : Fin (n + 1)) (b : Bool) {p : MvPolynomial (Fin (n + 1) × Bool) F}
    (hp : IsMultilinear p) :
    IsMultilinear (restrictVar i b p) := by
  intro u hu ⟨j, c⟩
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp (restrictVar_support_subset i b p hu)
  rw [dropVar_apply]
  exact hp m (Finset.mem_filter.mp hm).1 (i.succAbove j, c)

/-- `[PROVED]` Restricting every line of a `PCRProof` along `restrictVar i b` yields a valid
`PCRProof` on `Fin n` over the restricted axiom set. -/
noncomputable def PCRProof.restrict {n : ℕ} {F : Type*} [Field F]
    {Axioms : Set (MvPolynomial (Fin (n + 1) × Bool) F)}
    {target : MvPolynomial (Fin (n + 1) × Bool) F}
    (π : PCRProof Axioms target) (i : Fin (n + 1)) (b : Bool) :
    PCRProof (restrictVar i b '' Axioms) (restrictVar i b target) where
  lines := π.lines.map (restrictVar i b)
  valid := by
    have hmap : ∀ L, PCRValidLines Axioms L →
        PCRValidLines (restrictVar i b '' Axioms) (L.map (restrictVar i b)) := by
      intro L hL
      induction L with
      | nil => trivial
      | cons p rest ih =>
        obtain ⟨hrest, hstep⟩ := hL
        refine ⟨ih hrest, ?_⟩
        cases hstep with
        | zero =>
          rw [map_zero]
          exact .zero
        | axiom_mem hmem =>
          rcases hmem with ha | hbase
          · exact .axiom_mem (Or.inl ⟨_, ha, rfl⟩)
          · rcases restrictVar_pcrBaseAxioms i b hbase with h0 | hbase'
            · rw [h0]; exact .zero
            · exact .axiom_mem (Or.inr hbase')
        | @linComb p₁ q₁ a c hp hq =>
          rw [map_add, map_mul, map_mul, restrictVar_C, restrictVar_C]
          exact .linComb a c (List.mem_map_of_mem hp) (List.mem_map_of_mem hq)
        | @mulX ℓ q hq =>
          rcases ℓ with ⟨v, c⟩
          rw [map_mul]
          refine i.succAboveCases ?_ ?_ v
          · by_cases hcb : c = b
            · subst hcb
              rw [restrictVar_X_self_eq_zero, zero_mul]
              exact .zero
            · have hcnb : c = !b := by cases b <;> cases c <;> simp_all
              subst hcnb
              rw [restrictVar_X_compl_eq_one, one_mul]
              have hq' := List.mem_map_of_mem (f := restrictVar i b) hq
              have hid : C (1 : F) * restrictVar i b q + C (0 : F) * restrictVar i b q =
                  restrictVar i b q := by simp
              rw [← hid]
              exact .linComb 1 0 hq' hq'
          · intro j
            rw [restrictVar_X_succAbove]
            exact .mulX (j, c) (List.mem_map_of_mem hq)
    exact hmap π.lines π.valid
  target_mem := List.mem_map_of_mem π.target_mem

/-- `[PROVED]` Every high-degree monomial in `π.restrict i b` is the projection of a high-degree
monomial in `π` that does not contain `(i, b)`. -/
theorem PCRProof.restrict_highDegMonomials_subset {n : ℕ} {F : Type*} [Field F]
    {Axioms : Set (MvPolynomial (Fin (n + 1) × Bool) F)}
    {target : MvPolynomial (Fin (n + 1) × Bool) F}
    (π : PCRProof Axioms target) (i : Fin (n + 1)) (b : Bool) (d : ℕ) :
    ((π.restrict i b).highDegMonomials d).card ≤
      ((π.highDegMonomials d).filter (fun m => m (i, b) = 0)).card := by
  classical
  have hsub : (π.restrict i b).highDegMonomials d ⊆
      ((π.highDegMonomials d).filter (fun m => m (i, b) = 0)).image (dropVar i) := by
    intro u hu
    obtain ⟨hu_all, hu_deg⟩ := Finset.mem_filter.mp hu
    obtain ⟨q, hq_mem, huq⟩ := mem_listAllMonomials.mp hu_all
    obtain ⟨p, hp_mem, rfl⟩ := List.mem_map.mp hq_mem
    obtain ⟨m, hm_filt, rfl⟩ := Finset.mem_image.mp (restrictVar_support_subset i b p huq)
    obtain ⟨hm_supp, hmb⟩ := Finset.mem_filter.mp hm_filt
    have hm_deg : d < m.sum (fun _ e => e) := lt_of_lt_of_le hu_deg (dropVar_sum_le i m)
    have hm_all : m ∈ π.allMonomials := mem_listAllMonomials.mpr ⟨p, hp_mem, hm_supp⟩
    exact Finset.mem_image.mpr
      ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm_all, hm_deg⟩, hmb⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-! ### Internal Multilinearized PCR Proofs (`MLPCRProof`) -/

private inductive MLPCRStep {n : ℕ} {F : Type*} [Field F]
    (Axioms : Set (MvPolynomial (Fin n × Bool) F))
    (prev : List (MvPolynomial (Fin n × Bool) F)) :
    MvPolynomial (Fin n × Bool) F → Prop where
  | zero : MLPCRStep Axioms prev 0
  | axiom_mem {p} : p ∈ Axioms ∪ pcrBaseAxioms n F → IsMultilinear p → MLPCRStep Axioms prev p
  | linComb {p q} (a b : F) : p ∈ prev → q ∈ prev → MLPCRStep Axioms prev (C a * p + C b * q)
  | mulX_ml (ℓ : Fin n × Bool) {p} : p ∈ prev → MLPCRStep Axioms prev (multilin (X ℓ * p))

private def MLPCRValidLines {n : ℕ} {F : Type*} [Field F]
    (Axioms : Set (MvPolynomial (Fin n × Bool) F)) :
    List (MvPolynomial (Fin n × Bool) F) → Prop
  | [] => True
  | p :: rest => MLPCRValidLines Axioms rest ∧ MLPCRStep Axioms rest p

private structure MLPCRProof {n : ℕ} {F : Type*} [Field F]
    (Axioms : Set (MvPolynomial (Fin n × Bool) F))
    (target : MvPolynomial (Fin n × Bool) F) where
  lines : List (MvPolynomial (Fin n × Bool) F)
  valid : MLPCRValidLines Axioms lines
  all_ml : ∀ p ∈ lines, IsMultilinear p
  target_mem : target ∈ lines

private noncomputable def MLPCRProof.highDegMonomials {n : ℕ} {F : Type*} [Field F]
    {Axioms : Set (MvPolynomial (Fin n × Bool) F)} {target : MvPolynomial (Fin n × Bool) F}
    (π : MLPCRProof Axioms target) (d : ℕ) : Finset ((Fin n × Bool) →₀ ℕ) :=
  (listAllMonomials π.lines).filter (fun m => d < m.sum (fun _ e => e))

private noncomputable def MLPCRProof.monomialSize {n : ℕ} {F : Type*} [Field F]
    {Axioms : Set (MvPolynomial (Fin n × Bool) F)} {target : MvPolynomial (Fin n × Bool) F}
    (π : MLPCRProof Axioms target) : ℕ :=
  (π.lines.map (fun p => p.support.card)).sum

private lemma MLPCRProof.highDegMonomials_card_le_monomialSize {n : ℕ} {F : Type*} [Field F]
    {Axioms : Set (MvPolynomial (Fin n × Bool) F)} {target : MvPolynomial (Fin n × Bool) F}
    (π : MLPCRProof Axioms target) (d : ℕ) :
    (π.highDegMonomials d).card ≤ π.monomialSize :=
  (Finset.card_filter_le _ _).trans (listAllMonomials_card_le π.lines)

private noncomputable def PCRProof.toMLPCRProof {n : ℕ} {F : Type*} [Field F]
    {Axioms : Set (MvPolynomial (Fin n × Bool) F)}
    (hAx_ml : ∀ a ∈ Axioms, IsMultilinear a)
    (π : PCRProof Axioms 1) :
    MLPCRProof Axioms 1 where
  lines := π.lines.map multilin
  valid := by
    have hmap : ∀ L, PCRValidLines Axioms L → MLPCRValidLines Axioms (L.map multilin) := by
      intro L hL
      induction L with
      | nil => trivial
      | cons p rest ih =>
        obtain ⟨hrest, hstep⟩ := hL
        refine ⟨ih hrest, ?_⟩
        cases hstep with
        | zero =>
          rw [multilin_zero]; exact .zero
        | axiom_mem hmem =>
          rcases hmem with ha | hbase
          · rw [multilin_eq_self_of_isMultilinear (hAx_ml _ ha)]
            exact .axiom_mem (Or.inl ha) (hAx_ml _ ha)
          · rcases hbase with ⟨ℓ, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
            · rw [multilin_pcrBoolAxiom]; exact .zero
            · rw [multilin_eq_self_of_isMultilinear (isMultilinear_pcrCompAxiom i)]
              exact .axiom_mem (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))
                (isMultilinear_pcrCompAxiom i)
            · rw [multilin_eq_self_of_isMultilinear (isMultilinear_pcrExclAxiom i)]
              exact .axiom_mem (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩)))
                (isMultilinear_pcrExclAxiom i)
        | linComb a c hp hq =>
          rw [multilin_add, multilin_C_mul, multilin_C_mul]
          exact .linComb a c (List.mem_map_of_mem hp) (List.mem_map_of_mem hq)
        | mulX ℓ hq =>
          rw [← multilin_X_mul_multilin]
          exact .mulX_ml ℓ (List.mem_map_of_mem hq)
    exact hmap π.lines π.valid
  all_ml := by
    intro q hq
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
    exact multilin_isMultilinear p
  target_mem := by
    have h := List.mem_map_of_mem (f := multilin) π.target_mem
    rwa [multilin_one] at h

private lemma PCRProof.toMLPCRProof_monomialSize_le {n : ℕ} {F : Type*} [Field F]
    {Axioms : Set (MvPolynomial (Fin n × Bool) F)}
    (hAx_ml : ∀ a ∈ Axioms, IsMultilinear a)
    (π : PCRProof Axioms 1) :
    (π.toMLPCRProof hAx_ml).monomialSize ≤ π.monomialSize := by
  unfold MLPCRProof.monomialSize PCRProof.monomialSize PCRProof.toMLPCRProof
  simp only [List.map_map]
  have hsum : ∀ L : List (MvPolynomial (Fin n × Bool) F),
      (L.map ((fun p => p.support.card) ∘ multilin)).sum ≤
        (L.map (fun p => p.support.card)).sum := by
    intro L
    induction L with
    | nil => simp
    | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply]
      exact Nat.add_le_add (multilin_support_card_le p) ih
  exact hsum π.lines

private noncomputable def MLPCRProof.restrict {n : ℕ} {F : Type*} [Field F]
    {Axioms : Set (MvPolynomial (Fin (n + 1) × Bool) F)}
    (π : MLPCRProof Axioms 1) (i : Fin (n + 1)) (b : Bool) :
    MLPCRProof (restrictVar i b '' Axioms) 1 where
  lines := π.lines.map (restrictVar i b)
  valid := by
    have hmap : ∀ L, MLPCRValidLines Axioms L → (∀ p ∈ L, IsMultilinear p) →
        MLPCRValidLines (restrictVar i b '' Axioms) (L.map (restrictVar i b)) := by
      intro L hL hml
      induction L with
      | nil => trivial
      | cons p rest ih =>
        obtain ⟨hrest, hstep⟩ := hL
        have hml_rest : ∀ q ∈ rest, IsMultilinear q := fun q hq =>
          hml q (List.mem_cons_of_mem p hq)
        refine ⟨ih hrest hml_rest, ?_⟩
        cases hstep with
        | zero =>
          rw [map_zero]; exact .zero
        | axiom_mem hmem hpml =>
          rcases hmem with ha | hbase
          · exact .axiom_mem (Or.inl ⟨_, ha, rfl⟩) (restrictVar_isMultilinear i b hpml)
          · rcases restrictVar_pcrBaseAxioms i b hbase with h0 | hbase'
            · rw [h0]; exact .zero
            · exact .axiom_mem (Or.inr hbase') (restrictVar_isMultilinear i b hpml)
        | @linComb p₁ q₁ a c hp hq =>
          rw [map_add, map_mul, map_mul, restrictVar_C, restrictVar_C]
          exact .linComb a c (List.mem_map_of_mem hp) (List.mem_map_of_mem hq)
        | @mulX_ml ℓ q hq =>
          rw [restrictVar_multilin, map_mul]
          rcases ℓ with ⟨v, c⟩
          refine i.succAboveCases ?_ ?_ v
          · by_cases hcb : c = b
            · subst hcb
              rw [restrictVar_X_self_eq_zero, zero_mul, multilin_zero]
              exact .zero
            · have hcnb : c = !b := by cases b <;> cases c <;> simp_all
              subst hcnb
              rw [restrictVar_X_compl_eq_one, one_mul,
                multilin_eq_self_of_isMultilinear (restrictVar_isMultilinear i b (hml_rest q hq))]
              have hq' := List.mem_map_of_mem (f := restrictVar i b) hq
              have hid : C (1 : F) * restrictVar i b q + C (0 : F) * restrictVar i b q =
                  restrictVar i b q := by simp
              rw [← hid]
              exact .linComb 1 0 hq' hq'
          · intro j
            rw [restrictVar_X_succAbove]
            exact .mulX_ml (j, c) (List.mem_map_of_mem hq)
    exact hmap π.lines π.valid π.all_ml
  all_ml := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact restrictVar_isMultilinear i b (π.all_ml p hp)
  target_mem := by
    have h := List.mem_map_of_mem (f := restrictVar i b) π.target_mem
    rwa [map_one] at h

private lemma MLPCRProof.restrict_highDegMonomials_card_le_filter {n : ℕ} {F : Type*} [Field F]
    {Axioms : Set (MvPolynomial (Fin (n + 1) × Bool) F)}
    (π : MLPCRProof Axioms 1) (i : Fin (n + 1)) (b : Bool) (d : ℕ) :
    ((π.restrict i b).highDegMonomials d).card ≤
      ((π.highDegMonomials d).filter (fun m => m (i, b) = 0)).card := by
  classical
  have hsub : (π.restrict i b).highDegMonomials d ⊆
      ((π.highDegMonomials d).filter (fun m => m (i, b) = 0)).image (dropVar i) := by
    intro u hu
    obtain ⟨hu_all, hu_deg⟩ := Finset.mem_filter.mp hu
    obtain ⟨q, hq_mem, huq⟩ := mem_listAllMonomials.mp hu_all
    obtain ⟨p, hp_mem, rfl⟩ := List.mem_map.mp hq_mem
    obtain ⟨m, hm_filt, rfl⟩ := Finset.mem_image.mp (restrictVar_support_subset i b p huq)
    obtain ⟨hm_supp, hmb⟩ := Finset.mem_filter.mp hm_filt
    have hm_deg : d < m.sum (fun _ e => e) := lt_of_lt_of_le hu_deg (dropVar_sum_le i m)
    have hm_all : m ∈ listAllMonomials π.lines := mem_listAllMonomials.mpr ⟨p, hp_mem, hm_supp⟩
    exact Finset.mem_image.mpr
      ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm_all, hm_deg⟩, hmb⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

private lemma MLPCRProof.restrict_highDegMonomials_card_le {n : ℕ} {F : Type*} [Field F]
    {Axioms : Set (MvPolynomial (Fin (n + 1) × Bool) F)}
    (π : MLPCRProof Axioms 1) (i : Fin (n + 1)) (b : Bool) (d : ℕ) :
    ((π.restrict i b).highDegMonomials d).card ≤ (π.highDegMonomials d).card :=
  (π.restrict_highDegMonomials_card_le_filter i b d).trans (Finset.card_filter_le _ _)

private lemma pcrDerives_X_mul_sub_multilin {n : ℕ} {F : Type*} [Field F]
    {Axioms : Set (MvPolynomial (Fin n × Bool) F)} {d : ℕ}
    (hd : 2 ≤ d) (ℓ : Fin n × Bool) {p : MvPolynomial (Fin n × Bool) F}
    (hp_ml : IsMultilinear p) (hp_deg : p.totalDegree ≤ d) :
    PCRDerives Axioms (d + 1) (X ℓ * p - multilin (X ℓ * p)) := by
  have hdecomp : X ℓ * p - multilin (X ℓ * p) =
      ∑ m ∈ p.support, C (coeff m p) *
        (X ℓ * MvPolynomial.monomial m 1 - multilin (X ℓ * MvPolynomial.monomial m 1)) := by
    conv_lhs => rw [p.as_sum]
    rw [Finset.mul_sum]
    have hmsum : multilin (∑ m ∈ p.support, X ℓ * MvPolynomial.monomial m (coeff m p)) =
        ∑ m ∈ p.support, multilin (X ℓ * MvPolynomial.monomial m (coeff m p)) := by
      classical
      induction p.support using Finset.induction_on with
      | empty => simp [multilin_zero]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, multilin_add, ih]
    rw [hmsum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [monomial_eq_C_mul_monomial_one, mul_left_comm, multilin_C_mul, ← mul_sub]
  rw [hdecomp]
  refine pcrDerives_finset_sum p.support _ fun m hm => .smul (coeff m p) ?_
  have hm_ml : ∀ x, m x ≤ 1 := hp_ml m hm
  have hm_deg : m.sum (fun _ e => e) ≤ d := (MvPolynomial.le_totalDegree hm).trans hp_deg
  by_cases hml : m ℓ = 0
  · have hml_add : ∀ x, (Finsupp.single ℓ 1 + m : (Fin n × Bool) →₀ ℕ) x ≤ 1 := by
      intro x
      simp only [Finsupp.add_apply, Finsupp.single_apply]
      split_ifs with hx
      · subst hx; omega
      · have := hm_ml x; omega
    rw [X_mul_monomial_one, multilin_monomial, mlMonom_eq_self hml_add, sub_self]
    exact .zero
  · have hm_one : m ℓ = 1 := by have := hm_ml ℓ; omega
    let m' : (Fin n × Bool) →₀ ℕ := m.erase ℓ
    have hm_eq : m = Finsupp.single ℓ 1 + m' := by
      ext x
      simp only [Finsupp.add_apply, Finsupp.single_apply]
      split_ifs with hx
      · subst hx; simp [m', hm_one]
      · simp [m', Finsupp.erase_ne (Ne.symm hx)]
    have hml_step : mlMonom (Finsupp.single ℓ 1 + m) = m := by
      ext x
      simp only [mlMonom_apply, Finsupp.add_apply, Finsupp.single_apply]
      split_ifs with h1 h2
      · subst h1; omega
      · subst h1; omega
      · omega
      · have := hm_ml x; omega
    have hdiff : (X ℓ : MvPolynomial (Fin n × Bool) F) * MvPolynomial.monomial m 1 -
        multilin (X ℓ * MvPolynomial.monomial m 1) =
        MvPolynomial.monomial m' 1 * pcrBoolAxiom ℓ := by
      rw [X_mul_monomial_one, multilin_monomial, hml_step]
      conv_lhs => rw [hm_eq]
      rw [← add_assoc, monomial_add_one, monomial_add_one, monomial_add_one,
        ← X_pow_eq_monomial, pow_one]
      unfold pcrBoolAxiom
      ring
    rw [hdiff]
    have hsum_m' : m'.sum (fun _ e => e) + 1 = m.sum (fun _ e => e) := by
      conv_rhs => rw [hm_eq]
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl]
      omega
    have hbool : PCRDerives Axioms (d + 1) (pcrBoolAxiom ℓ) :=
      .axiom_mem (Or.inr (Or.inl ⟨ℓ, rfl⟩)) ((pcrBoolAxiom_totalDegree_le ℓ).trans (by omega))
    refine pcrDerives_mul_poly (MvPolynomial.monomial m' 1) hbool ?_
    have h1 := totalDegree_monomial_le (F := F) m' 1
    have h2 := pcrBoolAxiom_totalDegree_le (F := F) ℓ
    omega

private lemma MLPCRProof.toPCRDerives_of_highDeg_empty {n : ℕ} {F : Type*} [Field F]
    {Axioms : Set (MvPolynomial (Fin n × Bool) F)} {d : ℕ}
    (hd : 2 ≤ d) (π : MLPCRProof Axioms 1) (hempty : π.highDegMonomials d = ∅) :
    PCRDerives Axioms (d + 1) 1 := by
  have hdeg_all : ∀ p ∈ π.lines, p.totalDegree ≤ d := by
    intro p hp
    unfold MvPolynomial.totalDegree
    refine Finset.sup_le fun m hm => ?_
    by_contra hlt
    push Not at hlt
    have hm_all : m ∈ listAllMonomials π.lines := mem_listAllMonomials.mpr ⟨p, hp, hm⟩
    have hm_hi : m ∈ π.highDegMonomials d := Finset.mem_filter.mpr ⟨hm_all, hlt⟩
    rw [hempty] at hm_hi
    exact Finset.notMem_empty m hm_hi
  have hmain : ∀ L, MLPCRValidLines Axioms L → (∀ p ∈ L, IsMultilinear p) →
      (∀ p ∈ L, p.totalDegree ≤ d) → ∀ p ∈ L, PCRDerives Axioms (d + 1) p := by
    intro L hL hml hdeg
    induction L with
    | nil => intro p hp; cases hp
    | cons p rest ih =>
      obtain ⟨hrest, hstep⟩ := hL
      have hml_rest : ∀ q ∈ rest, IsMultilinear q := fun q hq =>
        hml q (List.mem_cons_of_mem p hq)
      have hdeg_rest : ∀ q ∈ rest, q.totalDegree ≤ d := fun q hq =>
        hdeg q (List.mem_cons_of_mem p hq)
      have ih_rest := ih hrest hml_rest hdeg_rest
      have hp_deg : p.totalDegree ≤ d := hdeg p List.mem_cons_self
      have hp_der : PCRDerives Axioms (d + 1) p := by
        cases hstep with
        | zero => exact .zero
        | axiom_mem hmem _ => exact .axiom_mem hmem (by omega)
        | linComb a c hq₁ hq₂ =>
          exact .add (.smul a (ih_rest _ hq₁)) (.smul c (ih_rest _ hq₂))
        | @mulX_ml ℓ q hq =>
          have hq_der := ih_rest q hq
          have hq_deg := hdeg_rest q hq
          have hXq_deg : (X ℓ * q).totalDegree ≤ d + 1 := by
            calc (X ℓ * q).totalDegree
                ≤ (X ℓ).totalDegree + q.totalDegree := totalDegree_mul _ _
              _ ≤ 1 + d := Nat.add_le_add (totalDegree_X_le_one ℓ) hq_deg
              _ = d + 1 := by omega
          have hXq := PCRDerives.mulX ℓ hq_der hXq_deg
          have hdiff := pcrDerives_X_mul_sub_multilin (Axioms := Axioms) hd ℓ (hml_rest q hq) hq_deg
          have heq : multilin (X ℓ * q) = X ℓ * q - (X ℓ * q - multilin (X ℓ * q)) := by ring
          rw [heq]
          exact pcrDerives_sub hXq hdiff
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hp_der
      · exact ih_rest q hq'
  exact hmain π.lines π.valid π.all_ml hdeg_all 1 π.target_mem

/-! ### Lifting Lemma 1 (Degree $+1$, Multiply by $X_{(i, !b)}$) and Lifting Lemma 2 (Exact Degree $+0$ Replay) -/

private lemma pcrDerives_X_mul_sub_liftRestrict {n : ℕ} {F : Type*} [Field F]
    {Axioms : Set (MvPolynomial (Fin (n + 1) × Bool) F)} {D : ℕ}
    (i : Fin (n + 1)) (b : Bool) (hD : 2 ≤ D)
    (p : MvPolynomial (Fin (n + 1) × Bool) F) (hp : p.totalDegree + 1 ≤ D) :
    PCRDerives Axioms D (X (i, !b) * (p - liftVar i (restrictVar i b p))) := by
  have hdecomp : X (i, !b) * (p - liftVar i (restrictVar i b p)) =
      ∑ m ∈ p.support, C (coeff m p) *
        (X (i, !b) * (MvPolynomial.monomial m 1 -
          liftVar i (restrictVar i b (MvPolynomial.monomial m 1)))) := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum, map_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [monomial_eq_C_mul_monomial_one, map_mul, map_mul, restrictVar_C, liftVar_C]
    ring
  rw [hdecomp]
  refine pcrDerives_finset_sum p.support _ fun m hm => .smul (coeff m p) ?_
  have hm_deg : m.sum (fun _ e => e) + 1 ≤ D := by
    have := MvPolynomial.le_totalDegree hm; omega
  have hsum := sum_decompose_var i b m
  let mrest : (Fin (n + 1) × Bool) →₀ ℕ := Finsupp.mapDomain (liftLit i) (dropVar i m)
  have hmrest_deg : mrest.sum (fun _ e => e) = (dropVar i m).sum (fun _ e => e) :=
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)
  have hm_fac : (MvPolynomial.monomial m (1 : F) : MvPolynomial (Fin (n + 1) × Bool) F) =
      X (i, b) ^ (m (i, b)) * X (i, !b) ^ (m (i, !b)) * MvPolynomial.monomial mrest 1 := by
    conv_lhs => rw [monomial_decompose_var i b m]
    rw [monomial_add_one, monomial_add_one, ← X_pow_eq_monomial, ← X_pow_eq_monomial]
  rw [restrictVar_monomial]
  split_ifs with hmb
  · -- Case m (i, b) = 0
    rw [liftVar_monomial_one]
    cases he2 : m (i, !b) with
    | zero =>
      rw [hm_fac, hmb, he2, pow_zero, pow_zero, one_mul, one_mul, sub_self, mul_zero]
      exact .zero
    | succ k =>
      have hid : (X (i, !b) : MvPolynomial (Fin (n + 1) × Bool) F) *
            (MvPolynomial.monomial m (1 : F) - MvPolynomial.monomial mrest 1) =
          ((∑ j ∈ Finset.range (k + 1), (X (i, !b) : MvPolynomial (Fin (n + 1) × Bool) F) ^ j) *
            MvPolynomial.monomial mrest 1) * pcrBoolAxiom (i, !b) := by
        rw [hm_fac, hmb, he2, pow_zero, one_mul]
        have hgeom := geom_sum_sub_one (X (i, !b) : MvPolynomial (Fin (n + 1) × Bool) F) (k + 1)
        unfold pcrBoolAxiom
        have hstep : (X (i, !b) : MvPolynomial (Fin (n + 1) × Bool) F) ^ 2 - X (i, !b) =
            X (i, !b) * (X (i, !b) - 1) := by ring
        rw [hstep]
        calc (X (i, !b) : MvPolynomial (Fin (n + 1) × Bool) F) *
              (X (i, !b) ^ (k + 1) * MvPolynomial.monomial mrest 1 -
                MvPolynomial.monomial mrest 1)
            = X (i, !b) * ((X (i, !b) ^ (k + 1) - 1) * MvPolynomial.monomial mrest 1) := by ring
          _ = X (i, !b) * (((X (i, !b) - 1) *
                (∑ j ∈ Finset.range (k + 1), X (i, !b) ^ j)) * MvPolynomial.monomial mrest 1) := by
              rw [hgeom]
          _ = ((∑ j ∈ Finset.range (k + 1), X (i, !b) ^ j) * MvPolynomial.monomial mrest 1) *
                (X (i, !b) * (X (i, !b) - 1)) := by ring
      rw [hid]
      have hbool : PCRDerives Axioms D (pcrBoolAxiom (i, !b)) :=
        .axiom_mem (Or.inr (Or.inl ⟨(i, !b), rfl⟩))
          ((pcrBoolAxiom_totalDegree_le (i, !b)).trans hD)
      refine pcrDerives_mul_poly _ hbool ?_
      have hdeg1 := geom_sum_totalDegree_le (F := F) (i, !b) k
      have hdeg2 := totalDegree_monomial_le (F := F) mrest 1
      have hdeg3 := pcrBoolAxiom_totalDegree_le (F := F) (i, !b)
      have hmul := totalDegree_mul
        (∑ j ∈ Finset.range (k + 1), (X (i, !b) : MvPolynomial (Fin (n + 1) × Bool) F) ^ j)
        (MvPolynomial.monomial mrest 1)
      omega
  · -- Case m (i, b) > 0
    rw [map_zero, sub_zero]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hmb
    have hexcl_eq : (X (i, !b) : MvPolynomial (Fin (n + 1) × Bool) F) * X (i, b) =
        pcrExclAxiom i := by
      unfold pcrExclAxiom
      cases b
      · simp [mul_comm]
      · simp
    have hid : (X (i, !b) : MvPolynomial (Fin (n + 1) × Bool) F) * MvPolynomial.monomial m 1 =
        (X (i, b) ^ k * X (i, !b) ^ (m (i, !b)) * MvPolynomial.monomial mrest 1) *
          pcrExclAxiom i := by
      rw [hm_fac, hk, pow_succ', ← hexcl_eq]
      ring
    rw [hid]
    have hexcl : PCRDerives Axioms D (pcrExclAxiom i) :=
      .axiom_mem (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩)))
        ((pcrExclAxiom_totalDegree_le i).trans hD)
    refine pcrDerives_mul_poly _ hexcl ?_
    have hdeg_k : ((X (i, b) : MvPolynomial (Fin (n + 1) × Bool) F) ^ k).totalDegree ≤ k :=
      (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left k (totalDegree_X_le_one _)).trans (by omega))
    have hdeg_e2 :
        ((X (i, !b) : MvPolynomial (Fin (n + 1) × Bool) F) ^ (m (i, !b))).totalDegree ≤
          m (i, !b) :=
      (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (totalDegree_X_le_one _)).trans (by omega))
    have hdeg_r := totalDegree_monomial_le (F := F) mrest 1
    have hdeg_ex := pcrExclAxiom_totalDegree_le (F := F) i
    have hmul1 := totalDegree_mul
      ((X (i, b) : MvPolynomial (Fin (n + 1) × Bool) F) ^ k * X (i, !b) ^ (m (i, !b)))
      (MvPolynomial.monomial mrest 1)
    have hmul2 := totalDegree_mul
      ((X (i, b) : MvPolynomial (Fin (n + 1) × Bool) F) ^ k)
      ((X (i, !b) : MvPolynomial (Fin (n + 1) × Bool) F) ^ (m (i, !b)))
    omega

/-- `[PROVED]` **Lifting Lemma 1 (degree `+1`)**: any degree-`D` PCR derivation from
`restrictVar i b '' Axioms` lifts (by multiplying by $X_{(i, !b)}$) to a degree-`(D + 1)` PCR
derivation from `Axioms`. -/
theorem pcrDerives_lift_mulX {n : ℕ} {F : Type*} [Field F]
    {Axioms : Set (MvPolynomial (Fin (n + 1) × Bool) F)} {D : ℕ}
    (i : Fin (n + 1)) (b : Bool) (hD : 2 ≤ D)
    (hAx_deg : ∀ a ∈ Axioms, a.totalDegree ≤ D)
    {q : MvPolynomial (Fin n × Bool) F}
    (hq : PCRDerives (restrictVar i b '' Axioms) D q) :
    PCRDerives Axioms (D + 1) (X (i, !b) * liftVar i q) := by
  induction hq with
  | zero =>
    rw [map_zero, mul_zero]; exact .zero
  | @axiom_mem q hmem hqdeg =>
    rcases hmem with ⟨a, ha, rfl⟩ | hbase
    · have ha_deg : a.totalDegree ≤ D := hAx_deg a ha
      have ha_der : PCRDerives Axioms (D + 1) a := .axiom_mem (Or.inl ha) (by omega)
      have hXa : PCRDerives Axioms (D + 1) (X (i, !b) * a) := by
        refine .mulX (i, !b) ha_der ?_
        calc (X (i, !b) * a).totalDegree
            ≤ (X (i, !b)).totalDegree + a.totalDegree := totalDegree_mul _ _
          _ ≤ 1 + D := Nat.add_le_add (totalDegree_X_le_one _) ha_deg
          _ = D + 1 := by omega
      have hdiff := pcrDerives_X_mul_sub_liftRestrict (Axioms := Axioms) (D := D + 1) i b
        (by omega) a (by omega)
      have heq : X (i, !b) * liftVar i (restrictVar i b a) =
          X (i, !b) * a - X (i, !b) * (a - liftVar i (restrictVar i b a)) := by ring
      rw [heq]
      exact pcrDerives_sub hXa hdiff
    · have hbase' : liftVar i q ∈ pcrBaseAxioms (n + 1) F := liftVar_pcrBaseAxioms i hbase
      have hq_deg' : (liftVar i q).totalDegree ≤ 2 := pcrBaseAxioms_totalDegree_le hbase'
      have hder : PCRDerives Axioms (D + 1) (liftVar i q) :=
        .axiom_mem (Or.inr hbase') (by omega)
      refine .mulX (i, !b) hder ?_
      calc (X (i, !b) * liftVar i q).totalDegree
          ≤ (X (i, !b)).totalDegree + (liftVar i q).totalDegree := totalDegree_mul _ _
        _ ≤ 1 + 2 := Nat.add_le_add (totalDegree_X_le_one _) hq_deg'
        _ ≤ D + 1 := by omega
  | add _ _ ih1 ih2 =>
    rw [map_add, mul_add]; exact .add ih1 ih2
  | smul c _ ih =>
    rw [map_mul, liftVar_C, mul_left_comm]
    exact .smul c ih
  | @mulX ℓ q _ hdeg ih =>
    rcases ℓ with ⟨j, c⟩
    rw [map_mul, liftVar_X, mul_left_comm]
    refine .mulX (i.succAbove j, c) ih ?_
    by_cases hq0 : q = 0
    · subst hq0; simp
    · have hq1 := totalDegree_X_mul_ge (j, c) hq0
      calc (X (i.succAbove j, c) * (X (i, !b) * liftVar i q)).totalDegree
          ≤ (X (i.succAbove j, c)).totalDegree + (X (i, !b) * liftVar i q).totalDegree :=
            totalDegree_mul _ _
        _ ≤ 1 + ((X (i, !b)).totalDegree + (liftVar i q).totalDegree) :=
            Nat.add_le_add (totalDegree_X_le_one _) (totalDegree_mul _ _)
        _ ≤ 1 + (1 + q.totalDegree) :=
            Nat.add_le_add_left (Nat.add_le_add (totalDegree_X_le_one _) (liftVar_totalDegree_le i q)) 1
        _ ≤ D + 1 := by omega

private lemma pcrDerives_sub_liftRestrict_of_X {n : ℕ} {F : Type*} [Field F]
    {Axioms : Set (MvPolynomial (Fin (n + 1) × Bool) F)} {D : ℕ}
    (i : Fin (n + 1)) (c : Bool) (hD : 1 ≤ D)
    (hX : PCRDerives Axioms D (X (i, c)))
    (p : MvPolynomial (Fin (n + 1) × Bool) F) (hp : p.totalDegree ≤ D) :
    PCRDerives Axioms D (p - liftVar i (restrictVar i c p)) := by
  have hXcompl : PCRDerives Axioms D (X (i, !c) - 1) := by
    have hcomp : PCRDerives Axioms D (pcrCompAxiom i) :=
      .axiom_mem (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))
        ((pcrCompAxiom_totalDegree_le i).trans hD)
    have heq : (X (i, !c) : MvPolynomial (Fin (n + 1) × Bool) F) - 1 =
        pcrCompAxiom i - X (i, c) := by
      unfold pcrCompAxiom; cases c <;> simp <;> ring
    rw [heq]
    exact pcrDerives_sub hcomp hX
  have hdecomp : p - liftVar i (restrictVar i c p) =
      ∑ m ∈ p.support, C (coeff m p) *
        (MvPolynomial.monomial m 1 -
          liftVar i (restrictVar i c (MvPolynomial.monomial m 1))) := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [monomial_eq_C_mul_monomial_one, map_mul, map_mul, restrictVar_C, liftVar_C, ← mul_sub]
  rw [hdecomp]
  refine pcrDerives_finset_sum p.support _ fun m hm => .smul (coeff m p) ?_
  have hm_deg : m.sum (fun _ e => e) ≤ D := (MvPolynomial.le_totalDegree hm).trans hp
  have hsum := sum_decompose_var i c m
  let mrest : (Fin (n + 1) × Bool) →₀ ℕ := Finsupp.mapDomain (liftLit i) (dropVar i m)
  have hmrest_deg : mrest.sum (fun _ e => e) = (dropVar i m).sum (fun _ e => e) :=
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)
  have hm_fac : (MvPolynomial.monomial m (1 : F) : MvPolynomial (Fin (n + 1) × Bool) F) =
      X (i, c) ^ (m (i, c)) * X (i, !c) ^ (m (i, !c)) * MvPolynomial.monomial mrest 1 := by
    conv_lhs => rw [monomial_decompose_var i c m]
    rw [monomial_add_one, monomial_add_one, ← X_pow_eq_monomial, ← X_pow_eq_monomial]
  rw [restrictVar_monomial]
  split_ifs with hmc
  · -- Case m (i, c) = 0
    rw [liftVar_monomial_one]
    cases he2 : m (i, !c) with
    | zero =>
      rw [hm_fac, hmc, he2, pow_zero, pow_zero, one_mul, one_mul, sub_self]
      exact .zero
    | succ k =>
      have hid : MvPolynomial.monomial m (1 : F) - MvPolynomial.monomial mrest 1 =
          ((∑ j ∈ Finset.range (k + 1), (X (i, !c) : MvPolynomial (Fin (n + 1) × Bool) F) ^ j) *
            MvPolynomial.monomial mrest 1) * (X (i, !c) - 1) := by
        rw [hm_fac, hmc, he2, pow_zero, one_mul]
        have hgeom := geom_sum_sub_one (X (i, !c) : MvPolynomial (Fin (n + 1) × Bool) F) (k + 1)
        calc (X (i, !c) : MvPolynomial (Fin (n + 1) × Bool) F) ^ (k + 1) *
              MvPolynomial.monomial mrest 1 - MvPolynomial.monomial mrest 1
            = (X (i, !c) ^ (k + 1) - 1) * MvPolynomial.monomial mrest 1 := by ring
          _ = ((X (i, !c) - 1) * (∑ j ∈ Finset.range (k + 1), X (i, !c) ^ j)) *
                MvPolynomial.monomial mrest 1 := by rw [hgeom]
          _ = ((∑ j ∈ Finset.range (k + 1), X (i, !c) ^ j) * MvPolynomial.monomial mrest 1) *
                (X (i, !c) - 1) := by ring
      rw [hid]
      refine pcrDerives_mul_poly _ hXcompl ?_
      have hdeg1 := geom_sum_totalDegree_le (F := F) (i, !c) k
      have hdeg2 := totalDegree_monomial_le (F := F) mrest 1
      have hdeg3 : ((X (i, !c) : MvPolynomial (Fin (n + 1) × Bool) F) - 1).totalDegree ≤ 1 :=
        (totalDegree_sub_le _ _).trans (max_le (totalDegree_X_le_one _) (by rw [totalDegree_one]; omega))
      have hmul := totalDegree_mul
        (∑ j ∈ Finset.range (k + 1), (X (i, !c) : MvPolynomial (Fin (n + 1) × Bool) F) ^ j)
        (MvPolynomial.monomial mrest 1)
      omega
  · -- Case m (i, c) > 0
    rw [map_zero, sub_zero]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hmc
    have hid : (MvPolynomial.monomial m (1 : F) : MvPolynomial (Fin (n + 1) × Bool) F) =
        (X (i, c) ^ k * X (i, !c) ^ (m (i, !c)) * MvPolynomial.monomial mrest 1) * X (i, c) := by
      rw [hm_fac, hk, pow_succ']; ring
    rw [hid]
    refine pcrDerives_mul_poly _ hX ?_
    have hdeg_k : ((X (i, c) : MvPolynomial (Fin (n + 1) × Bool) F) ^ k).totalDegree ≤ k :=
      (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left k (totalDegree_X_le_one _)).trans (by omega))
    have hdeg_e2 :
        ((X (i, !c) : MvPolynomial (Fin (n + 1) × Bool) F) ^ (m (i, !c))).totalDegree ≤
          m (i, !c) :=
      (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (totalDegree_X_le_one _)).trans (by omega))
    have hdeg_r := totalDegree_monomial_le (F := F) mrest 1
    have hdeg_X := totalDegree_X_le_one (F := F) (i, c)
    have hmul1 := totalDegree_mul
      ((X (i, c) : MvPolynomial (Fin (n + 1) × Bool) F) ^ k * X (i, !c) ^ (m (i, !c)))
      (MvPolynomial.monomial mrest 1)
    have hmul2 := totalDegree_mul
      ((X (i, c) : MvPolynomial (Fin (n + 1) × Bool) F) ^ k)
      ((X (i, !c) : MvPolynomial (Fin (n + 1) × Bool) F) ^ (m (i, !c)))
    omega

/-- `[PROVED]` **Lifting Lemma 2 (exact degree `+0` replay)**: once `X (i, c)` is derivable at
degree `D`, any degree-`D` PCR derivation from `restrictVar i c '' Axioms` replays at the exact
same peak degree `D` from `Axioms`. -/
theorem pcrDerives_lift_of_X {n : ℕ} {F : Type*} [Field F]
    {Axioms : Set (MvPolynomial (Fin (n + 1) × Bool) F)} {D : ℕ}
    (i : Fin (n + 1)) (c : Bool) (hD : 1 ≤ D)
    (hAx_deg : ∀ a ∈ Axioms, a.totalDegree ≤ D)
    (hX : PCRDerives Axioms D (X (i, c)))
    {q : MvPolynomial (Fin n × Bool) F}
    (hq : PCRDerives (restrictVar i c '' Axioms) D q) :
    PCRDerives Axioms D (liftVar i q) := by
  induction hq with
  | zero => rw [map_zero]; exact .zero
  | @axiom_mem q hmem hqdeg =>
    rcases hmem with ⟨a, ha, rfl⟩ | hbase
    · have ha_deg : a.totalDegree ≤ D := hAx_deg a ha
      have ha_der : PCRDerives Axioms D a := .axiom_mem (Or.inl ha) ha_deg
      have hdiff := pcrDerives_sub_liftRestrict_of_X i c hD hX a ha_deg
      have heq : liftVar i (restrictVar i c a) = a - (a - liftVar i (restrictVar i c a)) := by ring
      rw [heq]
      exact pcrDerives_sub ha_der hdiff
    · exact .axiom_mem (Or.inr (liftVar_pcrBaseAxioms i hbase))
        ((liftVar_totalDegree_le i q).trans hqdeg)
  | add _ _ ih1 ih2 => rw [map_add]; exact .add ih1 ih2
  | smul a _ ih =>
    rw [map_mul, liftVar_C]
    exact .smul a ih
  | @mulX ℓ q _ hdeg ih =>
    rcases ℓ with ⟨j, c'⟩
    rw [map_mul, liftVar_X]
    refine .mulX (i.succAbove j, c') ih ?_
    have heq : X (i.succAbove j, c') * liftVar i q = liftVar i (X (j, c') * q) := by
      rw [map_mul, liftVar_X]
    rw [heq]
    exact (liftVar_totalDegree_le i _).trans hdeg

/-! ### Double-Counting Heavy Literal & Main Size–Degree Trade-off -/

/-- `[PROVED]` **Double-counting heavy literal lemma**: if `M` is a nonempty finite set of
multilinear monomials on `Fin n × Bool`, each of degree strictly greater than `d`, then some
literal `ℓ` misses at most a `(2 * n - d) / (2 * n)` fraction of `M`. -/
theorem exists_heavy_literal {n d : ℕ}
    (M : Finset ((Fin n × Bool) →₀ ℕ)) (hM : M.Nonempty)
    (hml : ∀ m ∈ M, ∀ ℓ, m ℓ ≤ 1)
    (hdeg : ∀ m ∈ M, d < m.sum (fun _ e => e)) :
    ∃ ℓ : Fin n × Bool,
      2 * n * (M.filter (fun m => m ℓ = 0)).card ≤ (2 * n - d) * M.card := by
  classical
  have hsum_eq : ∑ ℓ : Fin n × Bool, (M.filter (fun m => m ℓ ≠ 0)).card =
      ∑ m ∈ M, m.support.card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hfilt : (Finset.univ.filter (fun ℓ : Fin n × Bool => m ℓ ≠ 0)) = m.support := by
      ext ℓ; simp [Finsupp.mem_support_iff]
    rw [← Finset.card_filter, hfilt]
  have hsum_lb : M.card * d ≤ ∑ ℓ : Fin n × Bool, (M.filter (fun m => m ℓ ≠ 0)).card := by
    rw [hsum_eq]
    calc M.card * d = ∑ _m ∈ M, d := by simp
      _ ≤ ∑ m ∈ M, m.support.card := by
        refine Finset.sum_le_sum fun m hm => ?_
        have h1 := hdeg m hm
        have h2 := isMultilinear_degree_eq_card (hml m hm)
        omega
  have hcard_univ : (Finset.univ : Finset (Fin n × Bool)).card = 2 * n := by
    simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  have hdn : d < 2 * n := by
    obtain ⟨m, hm⟩ := hM
    have h1 := hdeg m hm
    have h2 := isMultilinear_degree_eq_card (hml m hm)
    have h3 : m.support.card ≤ (Finset.univ : Finset (Fin n × Bool)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    omega
  have hne_univ : (Finset.univ : Finset (Fin n × Bool)).Nonempty := by
    rw [← Finset.card_pos, hcard_univ]; omega
  have hmax_ex := Finset.exists_max_image (Finset.univ : Finset (Fin n × Bool))
    (fun ℓ => (M.filter (fun m => m ℓ ≠ 0)).card) hne_univ
  rcases hmax_ex with ⟨ℓ, _, hmax⟩
  have hsum_ub : ∑ ℓ' : Fin n × Bool, (M.filter (fun m => m ℓ' ≠ 0)).card ≤
      2 * n * (M.filter (fun m => m ℓ ≠ 0)).card := by
    calc ∑ ℓ' : Fin n × Bool, (M.filter (fun m => m ℓ' ≠ 0)).card
        ≤ ∑ _ℓ' ∈ (Finset.univ : Finset (Fin n × Bool)),
            (M.filter (fun m => m ℓ ≠ 0)).card :=
          Finset.sum_le_sum fun ℓ' _ => hmax ℓ' (Finset.mem_univ ℓ')
      _ = 2 * n * (M.filter (fun m => m ℓ ≠ 0)).card := by
          simp [hcard_univ]
  have hpart : (M.filter (fun m => m ℓ = 0)).card + (M.filter (fun m => m ℓ ≠ 0)).card = M.card := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun m _ => by
      split_ifs <;> omega
  refine ⟨ℓ, ?_⟩
  have hmul_part : 2 * n * (M.filter (fun m => m ℓ = 0)).card +
      2 * n * (M.filter (fun m => m ℓ ≠ 0)).card = 2 * n * M.card := by
    rw [← Nat.mul_add, hpart]
  have hdm : M.card * d ≤ 2 * n * (M.filter (fun m => m ℓ ≠ 0)).card := hsum_lb.trans hsum_ub
  have hsub_mul : (2 * n - d) * M.card + d * M.card = 2 * n * M.card := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have hdm' : d * M.card ≤ 2 * n * (M.filter (fun m => m ℓ ≠ 0)).card := by
    simpa [Nat.mul_comm] using hdm
  omega

private lemma ratio_step_mono (n d : ℕ) :
    (2 * n - d) * (2 * (n + 1)) ≤ (2 * n) * (2 * (n + 1) - d) := by
  by_cases h : d ≤ 2 * n
  · zify [h, show d ≤ 2 * (n + 1) by omega]
    nlinarith
  · have h0 : 2 * n - d = 0 := Nat.sub_eq_zero_of_le (by omega)
    rw [h0, zero_mul]
    exact Nat.zero_le _

private lemma ratio_pow_step_pos {n d M k : ℕ} (hn : 0 < n)
    (hbound : M * (2 * (n + 1) - d) ^ k < (2 * (n + 1)) ^ k) :
    M * (2 * n - d) ^ k < (2 * n) ^ k := by
  have hpow : (2 * n - d) ^ k * (2 * (n + 1)) ^ k ≤ (2 * n) ^ k * (2 * (n + 1) - d) ^ k := by
    rw [← Nat.mul_pow, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left (ratio_step_mono n d) k
  have h1 : M * (2 * n - d) ^ k * (2 * (n + 1)) ^ k < (2 * n) ^ k * (2 * (n + 1)) ^ k := by
    calc M * (2 * n - d) ^ k * (2 * (n + 1)) ^ k
        = M * ((2 * n - d) ^ k * (2 * (n + 1)) ^ k) := by ring
      _ ≤ M * ((2 * n) ^ k * (2 * (n + 1) - d) ^ k) := Nat.mul_le_mul_left M hpow
      _ = (2 * n) ^ k * (M * (2 * (n + 1) - d) ^ k) := by ring
      _ < (2 * n) ^ k * (2 * (n + 1)) ^ k :=
          Nat.mul_lt_mul_of_pos_left hbound (Nat.pow_pos (by omega))
  exact Nat.lt_of_mul_lt_mul_right h1

private lemma mlpcr_size_degree_tradeoff_ind {F : Type*} [Field F] :
    ∀ (n : ℕ) {Axioms : Set (MvPolynomial (Fin n × Bool) F)} {d b : ℕ},
      2 ≤ d →
      (∀ a ∈ Axioms, a.totalDegree ≤ d) →
      ∀ (π : MLPCRProof Axioms 1),
        (π.highDegMonomials d = ∅ ∨
          (π.highDegMonomials d).card * (2 * n - d) ^ b < (2 * n) ^ b) →
        PCRDerives Axioms (d + 1 + b) 1
  | 0, Axioms, d, b, hd, _, π, _ => by
    have hempty : π.highDegMonomials d = ∅ := by
      ext m
      simp only [MLPCRProof.highDegMonomials, Finset.mem_filter, Finset.notMem_empty, iff_false,
        not_and, not_lt]
      intro _
      have hm0 : m = 0 := by ext ⟨i, _⟩; exact Fin.elim0 i
      rw [hm0, Finsupp.sum_zero_index]
      exact Nat.zero_le d
    exact pcrDerives_mono_deg (by omega) (π.toPCRDerives_of_highDeg_empty hd hempty)
  | n + 1, Axioms, d, b, hd, hAx_deg, π, hcond => by
    by_cases hempty : π.highDegMonomials d = ∅
    · exact pcrDerives_mono_deg (by omega) (π.toPCRDerives_of_highDeg_empty hd hempty)
    · have hbound : (π.highDegMonomials d).card * (2 * (n + 1) - d) ^ b < (2 * (n + 1)) ^ b :=
        hcond.resolve_left hempty
      have hne : (π.highDegMonomials d).Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
      have hMpos : 0 < (π.highDegMonomials d).card := Finset.card_pos.mpr hne
      cases b with
      | zero =>
        simp only [pow_zero, mul_one] at hbound
        omega
      | succ b' =>
        have hml_M : ∀ m ∈ π.highDegMonomials d, ∀ ℓ, m ℓ ≤ 1 := by
          intro m hm ℓ
          have hm_all := (Finset.mem_filter.mp hm).1
          obtain ⟨p, hp, hmp⟩ := mem_listAllMonomials.mp hm_all
          exact π.all_ml p hp m hmp ℓ
        have hdeg_M : ∀ m ∈ π.highDegMonomials d, d < m.sum (fun _ e => e) :=
          fun m hm => (Finset.mem_filter.mp hm).2
        obtain ⟨⟨i, b₀⟩, hheavy⟩ := exists_heavy_literal (π.highDegMonomials d) hne hml_M hdeg_M
        -- Call 1: restrict (i, b₀) ↦ 0, (i, !b₀) ↦ 1 with budget b'
        let π₁ := π.restrict i b₀
        have hAx1_deg : ∀ a ∈ restrictVar i b₀ '' Axioms, a.totalDegree ≤ d := by
          rintro _ ⟨a, ha, rfl⟩
          exact (restrictVar_totalDegree_le i b₀ a).trans (hAx_deg a ha)
        have hM1_le : (π₁.highDegMonomials d).card ≤
            ((π.highDegMonomials d).filter (fun m => m (i, b₀) = 0)).card :=
          π.restrict_highDegMonomials_card_le_filter i b₀ d
        have hM1_bound : (π₁.highDegMonomials d).card * (2 * (n + 1) - d) ^ b' <
            (2 * (n + 1)) ^ b' := by
          have hstep1 : 2 * (n + 1) * (π₁.highDegMonomials d).card ≤
              (2 * (n + 1) - d) * (π.highDegMonomials d).card :=
            (Nat.mul_le_mul_left (2 * (n + 1)) hM1_le).trans hheavy
          have hstep2 : 2 * (n + 1) * ((π₁.highDegMonomials d).card * (2 * (n + 1) - d) ^ b') <
              2 * (n + 1) * (2 * (n + 1)) ^ b' := by
            calc 2 * (n + 1) * ((π₁.highDegMonomials d).card * (2 * (n + 1) - d) ^ b')
                = (2 * (n + 1) * (π₁.highDegMonomials d).card) * (2 * (n + 1) - d) ^ b' := by ring
              _ ≤ ((2 * (n + 1) - d) * (π.highDegMonomials d).card) * (2 * (n + 1) - d) ^ b' :=
                  Nat.mul_le_mul_right _ hstep1
              _ = (π.highDegMonomials d).card * (2 * (n + 1) - d) ^ (b' + 1) := by
                  rw [pow_succ']; ring
              _ < (2 * (n + 1)) ^ (b' + 1) := hbound
              _ = 2 * (n + 1) * (2 * (n + 1)) ^ b' := by rw [pow_succ']
          exact Nat.lt_of_mul_lt_mul_left hstep2
        have hcond1 : π₁.highDegMonomials d = ∅ ∨
            (π₁.highDegMonomials d).card * (2 * n - d) ^ b' < (2 * n) ^ b' := by
          by_cases h1e : π₁.highDegMonomials d = ∅
          · exact Or.inl h1e
          · right
            have hn_pos : 0 < n := by
              by_contra hn0
              have hn0' : n = 0 := by omega
              subst hn0'
              obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr h1e
              have hm0 : m = 0 := by ext ⟨j, _⟩; exact Fin.elim0 j
              have hlt := (Finset.mem_filter.mp hm).2
              rw [hm0, Finsupp.sum_zero_index] at hlt
              omega
            exact ratio_pow_step_pos hn_pos hM1_bound
        have hder1 : PCRDerives (restrictVar i b₀ '' Axioms) (d + 1 + b') 1 :=
          mlpcr_size_degree_tradeoff_ind n hd hAx1_deg π₁ hcond1
        have hX : PCRDerives Axioms (d + 1 + (b' + 1)) (X (i, !b₀)) := by
          have hlift := pcrDerives_lift_mulX i b₀ (by omega)
            (fun a ha => (hAx_deg a ha).trans (by omega)) hder1
          rw [map_one, mul_one] at hlift
          exact pcrDerives_mono_deg (by omega) hlift
        -- Call 2: restrict (i, !b₀) ↦ 0, (i, b₀) ↦ 1 with same budget b' + 1
        let π₂ := π.restrict i (!b₀)
        have hAx2_deg : ∀ a ∈ restrictVar i (!b₀) '' Axioms, a.totalDegree ≤ d := by
          rintro _ ⟨a, ha, rfl⟩
          exact (restrictVar_totalDegree_le i (!b₀) a).trans (hAx_deg a ha)
        have hM2_le : (π₂.highDegMonomials d).card ≤ (π.highDegMonomials d).card :=
          π.restrict_highDegMonomials_card_le i (!b₀) d
        have hM2_bound : (π₂.highDegMonomials d).card * (2 * (n + 1) - d) ^ (b' + 1) <
            (2 * (n + 1)) ^ (b' + 1) :=
          lt_of_le_of_lt (Nat.mul_le_mul_right _ hM2_le) hbound
        have hcond2 : π₂.highDegMonomials d = ∅ ∨
            (π₂.highDegMonomials d).card * (2 * n - d) ^ (b' + 1) < (2 * n) ^ (b' + 1) := by
          by_cases h2e : π₂.highDegMonomials d = ∅
          · exact Or.inl h2e
          · right
            have hn_pos : 0 < n := by
              by_contra hn0
              have hn0' : n = 0 := by omega
              subst hn0'
              obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr h2e
              have hm0 : m = 0 := by ext ⟨j, _⟩; exact Fin.elim0 j
              have hlt := (Finset.mem_filter.mp hm).2
              rw [hm0, Finsupp.sum_zero_index] at hlt
              omega
            exact ratio_pow_step_pos hn_pos hM2_bound
        have hder2 : PCRDerives (restrictVar i (!b₀) '' Axioms) (d + 1 + (b' + 1)) 1 :=
          mlpcr_size_degree_tradeoff_ind n hd hAx2_deg π₂ hcond2
        have hfinal := pcrDerives_lift_of_X i (!b₀) (by omega)
          (fun a ha => (hAx_deg a ha).trans (by omega)) hX hder2
        simpa [map_one] using hfinal

/-- `[PROVED]` **Impagliazzo–Pudlák–Sgall (1999) / ABRW (2002) PCR Size–Degree Trade-off**:
if `Axioms` consists of multilinear polynomials of total degree at most `d₀ ≤ d` (with `2 ≤ d`),
and `π` is ANY (possibly non-multilinear) `PCRProof Axioms 1` whose monomial size satisfies
`π.monomialSize * (2 * n - d) ^ b < (2 * n) ^ b`, then `Axioms` has a PCR refutation of degree at
most `d + 1 + b`. -/
theorem pcr_size_degree_tradeoff {n d₀ d b : ℕ} {F : Type*} [Field F]
    {Axioms : Set (MvPolynomial (Fin n × Bool) F)}
    (hAx_ml : ∀ a ∈ Axioms, IsMultilinear a)
    (hAx_deg : ∀ a ∈ Axioms, a.totalDegree ≤ d₀)
    (hd : 2 ≤ d) (hd₀ : d₀ ≤ d)
    (π : PCRProof Axioms 1)
    (hsize : π.monomialSize * (2 * n - d) ^ b < (2 * n) ^ b) :
    PCRDerives Axioms (d + 1 + b) 1 := by
  let πml := π.toMLPCRProof hAx_ml
  have hcard : (πml.highDegMonomials d).card ≤ π.monomialSize :=
    (πml.highDegMonomials_card_le_monomialSize d).trans (π.toMLPCRProof_monomialSize_le hAx_ml)
  have hbound : (πml.highDegMonomials d).card * (2 * n - d) ^ b < (2 * n) ^ b :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hcard) hsize
  exact mlpcr_size_degree_tradeoff_ind n hd (fun a ha => (hAx_deg a ha).trans hd₀) πml
    (Or.inr hbound)

/-- `[PROVED]` Contrapositive form of `pcr_size_degree_tradeoff`: a PCR degree lower bound
`¬ PCRDerives Axioms (d + 1 + b) 1` forces `(2 * n) ^ b ≤ (2 * n - d) ^ b * π.monomialSize` for
every PCR refutation `π`. -/
theorem pcr_monomialSize_lb_of_degree_lb {n d₀ d b : ℕ} {F : Type*} [Field F]
    {Axioms : Set (MvPolynomial (Fin n × Bool) F)}
    (hAx_ml : ∀ a ∈ Axioms, IsMultilinear a)
    (hAx_deg : ∀ a ∈ Axioms, a.totalDegree ≤ d₀)
    (hd : 2 ≤ d) (hd₀ : d₀ ≤ d)
    (hno : ¬ PCRDerives Axioms (d + 1 + b) 1)
    (π : PCRProof Axioms 1) :
    (2 * n) ^ b ≤ (2 * n - d) ^ b * π.monomialSize := by
  by_contra hlt
  push Not at hlt
  have hlt' : π.monomialSize * (2 * n - d) ^ b < (2 * n) ^ b := by
    simpa [Nat.mul_comm] using hlt
  exact hno (pcr_size_degree_tradeoff hAx_ml hAx_deg hd hd₀ π hlt')

private lemma nat_bernoulli (a c : ℕ) :
    ∀ t : ℕ, 1 ≤ t → a ^ t + t * a ^ (t - 1) * c ≤ (a + c) ^ t
  | 0, ht => by omega
  | 1, _ => by simp
  | t + 2, _ => by
    have ih := nat_bernoulli a c (t + 1) (by omega)
    simp only [Nat.add_sub_cancel] at ih ⊢
    calc a ^ (t + 2) + (t + 2) * a ^ (t + 1) * c
        ≤ (a ^ (t + 1) + (t + 1) * a ^ t * c) * (a + c) := by
          have h1 : (a ^ (t + 1) + (t + 1) * a ^ t * c) * (a + c) =
              a ^ (t + 2) + (t + 2) * a ^ (t + 1) * c + (t + 1) * a ^ t * c ^ 2 := by
            rw [pow_succ, pow_succ]; ring
          rw [h1]
          exact Nat.le_add_right _ _
      _ ≤ (a + c) ^ (t + 1) * (a + c) := Nat.mul_le_mul_right (a + c) ih
      _ = (a + c) ^ (t + 2) := (pow_succ (a + c) (t + 1)).symm

/-- `[PROVED]` Pure-$\mathbb{N}$ Bernoulli conversion from the IPS/ABRW ratio inequality
`(2 * n) ^ b ≤ (2 * n - d) ^ b * S` to the explicit exponential lower bound
`2 ^ (b / ((2 * n + d - 1) / d)) ≤ S`. -/
theorem exp_size_of_ratio_lb {n d b S : ℕ} (hd : 0 < d) (hdn : d ≤ 2 * n)
    (h : (2 * n) ^ b ≤ (2 * n - d) ^ b * S) :
    2 ^ (b / ((2 * n + d - 1) / d)) ≤ S := by
  let t : ℕ := (2 * n + d - 1) / d
  let q : ℕ := b / t
  change 2 ^ q ≤ S
  by_cases hdeq : d = 2 * n
  · cases b with
    | zero =>
      simp only [q, Nat.zero_div, pow_zero]
      simpa using h
    | succ b' =>
      have h0 : 2 * n - d = 0 := by omega
      rw [h0, zero_pow (Nat.succ_ne_zero b'), zero_mul] at h
      have hpos : 0 < (2 * n) ^ (b' + 1) := Nat.pow_pos (by omega)
      omega
  · have hdlt : d < 2 * n := lt_of_le_of_ne hdn hdeq
    let a : ℕ := 2 * n - d
    have ha_pos : 0 < a := by omega
    have ha_add : a + d = 2 * n := Nat.sub_add_cancel hdn
    have ht_pos : 1 ≤ t := by
      dsimp [t]
      exact Nat.div_pos (by omega) hd
    have htd : 2 * n ≤ t * d := by
      have hmod := Nat.div_add_mod (2 * n + d - 1) d
      have hlt_mod : (2 * n + d - 1) % d < d := Nat.mod_lt _ hd
      have hmul : d * t = t * d := Nat.mul_comm d t
      dsimp [t] at hmul ⊢
      omega
    have hstep : 2 * a ^ t ≤ (2 * n) ^ t := by
      have hbern := nat_bernoulli a d t ht_pos
      rw [ha_add] at hbern
      have ha_pow : a ^ (t - 1) * a = a ^ t := by
        rw [← pow_succ, Nat.sub_add_cancel ht_pos]
      have h1 : a ^ t ≤ t * a ^ (t - 1) * d := by
        calc a ^ t = a ^ (t - 1) * a := ha_pow.symm
          _ ≤ a ^ (t - 1) * (2 * n) := Nat.mul_le_mul_left _ (by omega)
          _ ≤ a ^ (t - 1) * (t * d) := Nat.mul_le_mul_left _ htd
          _ = t * a ^ (t - 1) * d := by ring
      omega
    have hqt : q * t ≤ b := by
      have h1 := Nat.div_mul_le_self b t
      simpa [q] using h1
    have hpow_q : 2 ^ q * a ^ (q * t) ≤ (2 * n) ^ (q * t) := by
      calc 2 ^ q * a ^ (q * t)
          = 2 ^ q * (a ^ t) ^ q := by rw [← pow_mul, Nat.mul_comm q t]
        _ = (2 * a ^ t) ^ q := by rw [Nat.mul_pow]
        _ ≤ ((2 * n) ^ t) ^ q := Nat.pow_le_pow_left hstep q
        _ = (2 * n) ^ (q * t) := by rw [← pow_mul, Nat.mul_comm t q]
    have hrem : a ^ (b - q * t) ≤ (2 * n) ^ (b - q * t) :=
      Nat.pow_le_pow_left (by omega) _
    have hcomb : 2 ^ q * a ^ b ≤ a ^ b * S := by
      calc 2 ^ q * a ^ b
          = 2 ^ q * a ^ (q * t + (b - q * t)) := by rw [Nat.add_sub_of_le hqt]
        _ = (2 ^ q * a ^ (q * t)) * a ^ (b - q * t) := by rw [pow_add, mul_assoc]
        _ ≤ (2 * n) ^ (q * t) * (2 * n) ^ (b - q * t) := Nat.mul_le_mul hpow_q hrem
        _ = (2 * n) ^ (q * t + (b - q * t)) := by rw [← pow_add]
        _ = (2 * n) ^ b := by rw [Nat.add_sub_of_le hqt]
        _ ≤ a ^ b * S := h
    have hab_pos : 0 < a ^ b := Nat.pow_pos ha_pos
    rw [Nat.mul_comm (a ^ b) S] at hcomb
    exact Nat.le_of_mul_le_mul_right hcomb hab_pos

/-- `[PROVED]` **Explicit exponential PCR monomial-size lower bound from a PCR degree lower bound**:
if `Axioms` consists of multilinear polynomials of degree at most `d₀ ≤ d` (`2 ≤ d ≤ 2 * n`) and
has no PCR refutation of degree `d + 1 + b`, then every PCR refutation `π` has monomial size at
least `2 ^ (b / ((2 * n + d - 1) / d))`. -/
theorem pcr_exp_monomialSize_lb_of_degree_lb {n d₀ d b : ℕ} {F : Type*} [Field F]
    {Axioms : Set (MvPolynomial (Fin n × Bool) F)}
    (hAx_ml : ∀ a ∈ Axioms, IsMultilinear a)
    (hAx_deg : ∀ a ∈ Axioms, a.totalDegree ≤ d₀)
    (hd : 2 ≤ d) (hd₀ : d₀ ≤ d) (hdn : d ≤ 2 * n)
    (hno : ¬ PCRDerives Axioms (d + 1 + b) 1)
    (π : PCRProof Axioms 1) :
    2 ^ (b / ((2 * n + d - 1) / d)) ≤ π.monomialSize :=
  exp_size_of_ratio_lb (by omega) hdn
    (pcr_monomialSize_lb_of_degree_lb hAx_ml hAx_deg hd hd₀ hno π)

end Part2

/-! ## Part 3: Degree-1 Linear Transfer from 0/1-PCR to $\pm 1$-PC (char $\neq 2$) (`[PROVED]`) -/

section Part3

/-- Degree-1 $F$-algebra homomorphism sending $0/1$-PCR twin literals to $\pm 1$ variables:
$(i, \mathrm{false}) \mapsto \frac{1 - X_i}{2}$ and $(i, \mathrm{true}) \mapsto \frac{1 + X_i}{2}$. -/
noncomputable def pcrToPmOne {n : ℕ} {F : Type*} [Field F] :
    MvPolynomial (Fin n × Bool) F →ₐ[F] MvPolynomial (Fin n) F :=
  aeval fun ℓ =>
    match ℓ.2 with
    | false => C (2 : F)⁻¹ * (1 - X ℓ.1)
    | true  => C (2 : F)⁻¹ * (1 + X ℓ.1)

/-- `[PROVED]` `pcrToPmOne` does not increase total degree. -/
theorem pcrToPmOne_totalDegree_le {n : ℕ} {F : Type*} [Field F]
    (p : MvPolynomial (Fin n × Bool) F) :
    (pcrToPmOne p).totalDegree ≤ p.totalDegree := by
  unfold pcrToPmOne
  refine totalDegree_aeval_le_of_le_one _ (fun ⟨i, b⟩ => ?_) p
  cases b
  · refine (totalDegree_C_mul_le _ _).trans ?_
    exact (totalDegree_sub_le _ _).trans
      (max_le (by rw [totalDegree_one]; omega) (totalDegree_X_le_one i))
  · refine (totalDegree_C_mul_le _ _).trans ?_
    exact (totalDegree_add _ _).trans
      (max_le (by rw [totalDegree_one]; omega) (totalDegree_X_le_one i))

private lemma two_mul_inv_C {n : ℕ} {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    (C (2 : F)⁻¹ : MvPolynomial (Fin n) F) * 2 = 1 := by
  rw [← map_ofNat (C : F →+* MvPolynomial (Fin n) F) 2, ← map_mul, inv_mul_cancel₀ h2, map_one]

/-- `[PROVED]` Under `pcrToPmOne`, the positive literal Boolean axiom maps to
$\frac{1}{4}(X_i^2 - 1)$. -/
theorem pcrToPmOne_pcrBoolAxiom_false {n : ℕ} {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (i : Fin n) :
    pcrToPmOne (pcrBoolAxiom (F := F) (i, false)) =
      C ((2 : F)⁻¹ * (2 : F)⁻¹) * (X i ^ 2 - 1) := by
  unfold pcrToPmOne pcrBoolAxiom
  simp only [map_sub, map_pow, aeval_X, map_mul]
  have h2C := two_mul_inv_C (n := n) h2
  calc (C (2 : F)⁻¹ * (1 - X i)) ^ 2 - C (2 : F)⁻¹ * (1 - X i)
      = C (2 : F)⁻¹ * C (2 : F)⁻¹ * (X i ^ 2 - 1) +
        C (2 : F)⁻¹ * (1 - X i) * (C (2 : F)⁻¹ * 2 - 1) := by ring
    _ = C (2 : F)⁻¹ * C (2 : F)⁻¹ * (X i ^ 2 - 1) := by rw [h2C]; ring

/-- `[PROVED]` Under `pcrToPmOne`, the negated literal Boolean axiom maps to
$\frac{1}{4}(X_i^2 - 1)$. -/
theorem pcrToPmOne_pcrBoolAxiom_true {n : ℕ} {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (i : Fin n) :
    pcrToPmOne (pcrBoolAxiom (F := F) (i, true)) =
      C ((2 : F)⁻¹ * (2 : F)⁻¹) * (X i ^ 2 - 1) := by
  unfold pcrToPmOne pcrBoolAxiom
  simp only [map_sub, map_pow, aeval_X, map_mul]
  have h2C := two_mul_inv_C (n := n) h2
  calc (C (2 : F)⁻¹ * (1 + X i)) ^ 2 - C (2 : F)⁻¹ * (1 + X i)
      = C (2 : F)⁻¹ * C (2 : F)⁻¹ * (X i ^ 2 - 1) +
        C (2 : F)⁻¹ * (1 + X i) * (C (2 : F)⁻¹ * 2 - 1) := by ring
    _ = C (2 : F)⁻¹ * C (2 : F)⁻¹ * (X i ^ 2 - 1) := by rw [h2C]; ring

/-- `[PROVED]` Under `pcrToPmOne`, the complementarity axiom vanishes identically. -/
theorem pcrToPmOne_pcrCompAxiom {n : ℕ} {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (i : Fin n) :
    pcrToPmOne (pcrCompAxiom (F := F) i) = 0 := by
  unfold pcrToPmOne pcrCompAxiom
  simp only [map_sub, map_add, map_one, aeval_X]
  have h2C := two_mul_inv_C (n := n) h2
  calc C (2 : F)⁻¹ * (1 - X i) + C (2 : F)⁻¹ * (1 + X i) - 1
      = C (2 : F)⁻¹ * 2 - 1 := by ring
    _ = 0 := by rw [h2C, sub_self]

/-- `[PROVED]` Under `pcrToPmOne`, the exclusion axiom maps to $-\frac{1}{4}(X_i^2 - 1)$. -/
theorem pcrToPmOne_pcrExclAxiom {n : ℕ} {F : Type*} [Field F] (i : Fin n) :
    pcrToPmOne (pcrExclAxiom (F := F) i) =
      C (-((2 : F)⁻¹ * (2 : F)⁻¹)) * (X i ^ 2 - 1) := by
  unfold pcrToPmOne pcrExclAxiom
  simp only [map_mul, map_neg, aeval_X]
  ring

/-- `[PROVED]` Under `pcrToPmOne`, $\bar{x}_i - x_i$ maps exactly to $X_i$. -/
theorem pcrToPmOne_X_sub_X {n : ℕ} {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (i : Fin n) :
    pcrToPmOne ((X (i, true) : MvPolynomial (Fin n × Bool) F) - X (i, false)) = X i := by
  unfold pcrToPmOne
  simp only [map_sub, aeval_X]
  have h2C := two_mul_inv_C (n := n) h2
  calc C (2 : F)⁻¹ * (1 + X i) - C (2 : F)⁻¹ * (1 - X i)
      = (C (2 : F)⁻¹ * 2) * X i := by ring
    _ = X i := by rw [h2C, one_mul]

/-- `[PROVED]` **Generic degree-preserving transfer from $0/1$-PCR to any $\pm 1$-PC closure
predicate `P`**: over any field `F` with `(2 : F) ≠ 0`, if `P` contains `0`, `X i ^ 2 - 1`, and
`pcrToPmOne a` for every `a ∈ Axioms` of degree `≤ D`, and is closed under addition, scalar
multiplication, and degree-bounded variable multiplication, then `PCRDerives Axioms D p` implies
`P (pcrToPmOne p)`. -/
theorem pcrDerives_transfer_pmOne {n D : ℕ} {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0)
    {Axioms : Set (MvPolynomial (Fin n × Bool) F)}
    (P : MvPolynomial (Fin n) F → Prop)
    (hzero : P 0)
    (hax : ∀ a ∈ Axioms, a.totalDegree ≤ D → P (pcrToPmOne a))
    (hpm : ∀ i : Fin n, P (X i ^ 2 - 1))
    (hadd : ∀ {p q}, P p → P q → P (p + q))
    (hsmul : ∀ (c : F) {p}, P p → P (C c * p))
    (hmulX : ∀ (i : Fin n) {p}, P p → (X i * p).totalDegree ≤ D → P (X i * p))
    {p : MvPolynomial (Fin n × Bool) F}
    (hp : PCRDerives Axioms D p) :
    P (pcrToPmOne p) := by
  induction hp with
  | zero => rw [map_zero]; exact hzero
  | axiom_mem hmem hdeg =>
    rcases hmem with ha | hbase
    · exact hax _ ha hdeg
    · rcases hbase with ⟨⟨i, b⟩, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · cases b
        · rw [pcrToPmOne_pcrBoolAxiom_false h2 i]
          exact hsmul _ (hpm i)
        · rw [pcrToPmOne_pcrBoolAxiom_true h2 i]
          exact hsmul _ (hpm i)
      · rw [pcrToPmOne_pcrCompAxiom h2 i]
        exact hzero
      · rw [pcrToPmOne_pcrExclAxiom i]
        exact hsmul _ (hpm i)
  | add _ _ ihp ihq =>
    rw [map_add]; exact hadd ihp ihq
  | smul c _ ih =>
    rw [map_mul]
    have hC : pcrToPmOne (C c : MvPolynomial (Fin n × Bool) F) = C c := by
      unfold pcrToPmOne; exact aeval_C _ c
    rw [hC]
    exact hsmul c ih
  | @mulX ℓ q _ hdeg ih =>
    rcases ℓ with ⟨i, b⟩
    have hXdeg : (X i * pcrToPmOne q).totalDegree ≤ D := by
      by_cases hq0 : q = 0
      · subst hq0; simp
      · have hq1 := totalDegree_X_mul_ge (i, b) hq0
        calc (X i * pcrToPmOne q).totalDegree
            ≤ (X i).totalDegree + (pcrToPmOne q).totalDegree := totalDegree_mul _ _
          _ ≤ 1 + q.totalDegree :=
              Nat.add_le_add (totalDegree_X_le_one i) (pcrToPmOne_totalDegree_le q)
          _ ≤ D := by omega
    have hXi := hmulX i ih hXdeg
    cases b
    · have hid : pcrToPmOne (X (i, false) * q) =
          C (2 : F)⁻¹ * (pcrToPmOne q + C (-1 : F) * (X i * pcrToPmOne q)) := by
        rw [map_mul]
        have hX : pcrToPmOne (X (i, false)) = C (2 : F)⁻¹ * (1 - X i) := by
          simp [pcrToPmOne]
        rw [hX, map_neg, map_one]
        ring
      rw [hid]
      exact hsmul _ (hadd ih (hsmul (-1) hXi))
    · have hid : pcrToPmOne (X (i, true) * q) =
          C (2 : F)⁻¹ * (pcrToPmOne q + X i * pcrToPmOne q) := by
        rw [map_mul]
        have hX : pcrToPmOne (X (i, true)) = C (2 : F)⁻¹ * (1 + X i) := by
          simp [pcrToPmOne]
        rw [hX]
        ring
      rw [hid]
      exact hsmul _ (hadd ih hXi)

/-- `[PROVED]` Refutation specialization of `pcrDerives_transfer_pmOne`. -/
theorem pcr_refutation_transfer_pmOne {n D : ℕ} {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0)
    {Axioms : Set (MvPolynomial (Fin n × Bool) F)}
    (P : MvPolynomial (Fin n) F → Prop)
    (hzero : P 0)
    (hax : ∀ a ∈ Axioms, a.totalDegree ≤ D → P (pcrToPmOne a))
    (hpm : ∀ i : Fin n, P (X i ^ 2 - 1))
    (hadd : ∀ {p q}, P p → P q → P (p + q))
    (hsmul : ∀ (c : F) {p}, P p → P (C c * p))
    (hmulX : ∀ (i : Fin n) {p}, P p → (X i * p).totalDegree ≤ D → P (X i * p))
    (h1 : PCRDerives Axioms D 1) :
    P 1 := by
  have h := pcrDerives_transfer_pmOne h2 P hzero hax hpm hadd hsmul hmulX h1
  rwa [map_one] at h

/-- Self-contained degree-bounded $\pm 1$-Polynomial Calculus derivability over any field `F` with
base axioms $\{X_i^2 - 1 : i \in \mathrm{Fin}\,n\}$. -/
inductive PM1PCDerives {n : ℕ} {F : Type*} [Field F]
    (Axioms : Set (MvPolynomial (Fin n) F)) (D : ℕ) :
    MvPolynomial (Fin n) F → Prop where
  | zero : PM1PCDerives Axioms D 0
  | axiom_mem {p} : p ∈ Axioms → p.totalDegree ≤ D → PM1PCDerives Axioms D p
  | pmOne (i : Fin n) : (X i ^ 2 - 1 : MvPolynomial (Fin n) F).totalDegree ≤ D →
      PM1PCDerives Axioms D (X i ^ 2 - 1)
  | add {p q} : PM1PCDerives Axioms D p → PM1PCDerives Axioms D q → PM1PCDerives Axioms D (p + q)
  | smul (c : F) {p} : PM1PCDerives Axioms D p → PM1PCDerives Axioms D (C c * p)
  | mulX (i : Fin n) {p} :
      PM1PCDerives Axioms D p → (X i * p).totalDegree ≤ D → PM1PCDerives Axioms D (X i * p)

private lemma pmOne_totalDegree_le {n : ℕ} {F : Type*} [Field F] (i : Fin n) :
    (X i ^ 2 - 1 : MvPolynomial (Fin n) F).totalDegree ≤ 2 := by
  refine (totalDegree_sub_le _ _).trans (max_le ?_ (by rw [totalDegree_one]; omega))
  calc ((X i : MvPolynomial (Fin n) F) ^ 2).totalDegree
      ≤ 2 * (X i : MvPolynomial (Fin n) F).totalDegree := totalDegree_pow _ _
    _ ≤ 2 * 1 := Nat.mul_le_mul_left 2 (totalDegree_X_le_one i)
    _ = 2 := by omega

/-- `[PROVED]` Degree-preserving transfer from `PCRDerives Axioms D` to
`PM1PCDerives (pcrToPmOne '' Axioms) D` for any `D ≥ 2` over any field of characteristic $\neq 2$. -/
theorem pcrDerives_to_pm1PC {n D : ℕ} {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (hD : 2 ≤ D)
    {Axioms : Set (MvPolynomial (Fin n × Bool) F)}
    {p : MvPolynomial (Fin n × Bool) F}
    (hp : PCRDerives Axioms D p) :
    PM1PCDerives (pcrToPmOne '' Axioms) D (pcrToPmOne p) :=
  pcrDerives_transfer_pmOne h2 (PM1PCDerives (pcrToPmOne '' Axioms) D)
    .zero
    (fun a ha hdeg => .axiom_mem ⟨a, ha, rfl⟩ ((pcrToPmOne_totalDegree_le a).trans hdeg))
    (fun i => .pmOne i ((pmOne_totalDegree_le i).trans hD))
    (fun hp' hq' => .add hp' hq')
    (fun c {_} hp' => .smul c hp')
    (fun i {_} hp' hdeg => .mulX i hp' hdeg)
    hp

/-- `[PROVED]` Exact degree-preserving refutation transfer from $0/1$-PCR to $\pm 1$-PC. -/
theorem pcr_refutation_to_pm1PC {n D : ℕ} {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (hD : 2 ≤ D)
    {Axioms : Set (MvPolynomial (Fin n × Bool) F)}
    (h1 : PCRDerives Axioms D 1) :
    PM1PCDerives (pcrToPmOne '' Axioms) D 1 := by
  have h := pcrDerives_to_pm1PC h2 hD h1
  rwa [map_one] at h

/-- `[PROVED]` **One-shot unconditional exponential PCR monomial-size lower bound from any
$\pm 1$-PC degree lower bound**: combining `pcr_refutation_transfer_pmOne` with
`pcr_exp_monomialSize_lb_of_degree_lb`, any $\pm 1$-PC closure predicate `P` that cannot derive
$1$ at degree `d + 1 + b` immediately forces `2 ^ (b / ((2 * n + d - 1) / d)) ≤ π.monomialSize`
for every $0/1$-PCR refutation `π` of `Axioms`. -/
theorem pcr_exp_monomialSize_lb_of_pmOne_degree_lb {n d₀ d b : ℕ} {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0)
    {Axioms : Set (MvPolynomial (Fin n × Bool) F)}
    (hAx_ml : ∀ a ∈ Axioms, IsMultilinear a)
    (hAx_deg : ∀ a ∈ Axioms, a.totalDegree ≤ d₀)
    (hd : 2 ≤ d) (hd₀ : d₀ ≤ d) (hdn : d ≤ 2 * n)
    (P : MvPolynomial (Fin n) F → Prop)
    (hzero : P 0)
    (hax : ∀ a ∈ Axioms, a.totalDegree ≤ d + 1 + b → P (pcrToPmOne a))
    (hpm : ∀ i : Fin n, P (X i ^ 2 - 1))
    (hadd : ∀ {p q}, P p → P q → P (p + q))
    (hsmul : ∀ (c : F) {p}, P p → P (C c * p))
    (hmulX : ∀ (i : Fin n) {p}, P p → (X i * p).totalDegree ≤ d + 1 + b → P (X i * p))
    (hnoP : ¬ P 1)
    (π : PCRProof Axioms 1) :
    2 ^ (b / ((2 * n + d - 1) / d)) ≤ π.monomialSize := by
  refine pcr_exp_monomialSize_lb_of_degree_lb hAx_ml hAx_deg hd hd₀ hdn ?_ π
  intro h1
  exact hnoP (pcr_refutation_transfer_pmOne h2 P hzero hax hpm hadd hsmul hmulX h1)

end Part3

/-! ## Part 4: Unconditional Exponential PCR Size Lower Bounds for Tseitin Contradictions (`[PROVED]`) -/

section Part4

open ComplexityTheory.PolynomialCalculusLowerBounds

/-- Incident edges of a vertex `v` in `G`, indexed via an edge numbering `eEquiv : Fin N ≃ G.edgeSet`. -/
def incidentFin {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {N : ℕ}
    (eEquiv : Fin N ≃ G.edgeSet) (v : V) : Finset (Fin N) :=
  (incidentEdges G v).map eEquiv.symm.toEmbedding

private lemma card_incidentFin {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {N : ℕ}
    (eEquiv : Fin N ≃ G.edgeSet) (v : V) :
    (incidentFin G eEquiv v).card = G.degree v := by
  unfold incidentFin
  rw [Finset.card_map, ← G.card_incidenceFinset_eq_degree v]
  classical
  refine Finset.card_bij (fun (e : G.edgeSet) _ => (e : Sym2 V)) ?_ ?_ ?_
  · intro e he
    simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rw [SimpleGraph.mem_incidenceFinset]
    exact ⟨e.2, he⟩
  · intro e₁ _ e₂ _ h
    exact Subtype.ext h
  · intro s hs
    rw [SimpleGraph.mem_incidenceFinset] at hs
    refine ⟨⟨s, hs.1⟩, ?_, rfl⟩
    simp [incidentEdges, hs.2]

/-- The algebraic vertex-parity $0/1$-PCR axiom $\prod_{i \in \delta(v)} (\bar{x}_i - x_i) - \chi(v)$
for Tseitin contradictions on `G` with edge numbering `eEquiv` and charge `χ` (the exact degree-1
`pcrToPmOne`-preimage of `tseitinVertexAxiom G χ v`, rather than the $2^{\deg(v)-1}$ CNF clauses). -/
noncomputable def tseitinPCRVertexAxiom {V F : Type*} [Fintype V] [DecidableEq V] [Field F]
    (G : SimpleGraph V) [DecidableRel G.Adj] {N : ℕ}
    (eEquiv : Fin N ≃ G.edgeSet) (χ : V → F) (v : V) :
    MvPolynomial (Fin N × Bool) F :=
  (∏ i ∈ incidentFin G eEquiv v, (X (i, true) - X (i, false))) - C (χ v)

/-- The $0/1$-PCR Tseitin axiom set on `G` with edge numbering `eEquiv` and charge `χ`. -/
def tseitinPCRAxioms {V F : Type*} [Fintype V] [DecidableEq V] [Field F]
    (G : SimpleGraph V) [DecidableRel G.Adj] {N : ℕ}
    (eEquiv : Fin N ≃ G.edgeSet) (χ : V → F) :
    Set (MvPolynomial (Fin N × Bool) F) :=
  {p | ∃ v : V, p = tseitinPCRVertexAxiom G eEquiv χ v}

private lemma prod_sub_isMultilinear_and_supp {N : ℕ} {F : Type*} [Field F]
    (S : Finset (Fin N)) :
    let P : MvPolynomial (Fin N × Bool) F := ∏ i ∈ S, (X (i, true) - X (i, false))
    IsMultilinear P ∧ ∀ m ∈ P.support, ∀ ℓ ∈ m.support, ℓ.1 ∈ S := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    refine ⟨?_, ?_⟩
    · intro m hm ℓ
      have hm0 : m = 0 := by
        have h1 : (1 : MvPolynomial (Fin N × Bool) F) = monomial 0 1 := rfl
        rw [h1] at hm
        exact Finset.mem_singleton.mp (support_monomial_subset hm)
      subst hm0; simp
    · intro m hm ℓ hℓ
      have hm0 : m = 0 := by
        have h1 : (1 : MvPolynomial (Fin N × Bool) F) = monomial 0 1 := rfl
        rw [h1] at hm
        exact Finset.mem_singleton.mp (support_monomial_subset hm)
      subst hm0
      simp at hℓ
  | @insert i S hi ih =>
    simp only [Finset.prod_insert hi]
    rcases ih with ⟨ih_ml, ih_supp⟩
    set Q : MvPolynomial (Fin N × Bool) F := ∏ j ∈ S, (X (j, true) - X (j, false))
    have hmulX : ∀ (b : Bool),
        IsMultilinear (X (i, b) * Q) ∧
        ∀ m ∈ (X (i, b) * Q).support, ∀ ℓ ∈ m.support, ℓ.1 ∈ insert i S := by
      intro b
      have hsub : ∀ m ∈ (X (i, b) * Q).support,
          ∃ m' ∈ Q.support, m = Finsupp.single (i, b) 1 + m' := by
        intro m hm
        have hX : (X (i, b) : MvPolynomial (Fin N × Bool) F) = monomial (Finsupp.single (i, b) 1) 1 := rfl
        rw [hX] at hm
        have hmem := MvPolynomial.support_mul _ _ hm
        rw [Finset.mem_add] at hmem
        rcases hmem with ⟨a, ha, m', hm', hadd⟩
        have ha' : a = Finsupp.single (i, b) 1 :=
          Finset.mem_singleton.mp (support_monomial_subset ha)
        exact ⟨m', hm', by rw [← hadd, ha']⟩
      refine ⟨?_, ?_⟩
      · intro m hm ℓ
        rcases hsub m hm with ⟨m', hm', rfl⟩
        rw [Finsupp.add_apply]
        by_cases hℓi : ℓ = (i, b)
        · subst hℓi
          have hm'0 : m' (i, b) = 0 := by
            by_contra hne
            have hmem' : (i, b) ∈ m'.support := Finsupp.mem_support_iff.mpr hne
            exact hi (ih_supp m' hm' (i, b) hmem')
          simp [Finsupp.single_eq_same, hm'0]
        · rw [Finsupp.single_eq_of_ne hℓi, zero_add]
          exact ih_ml m' hm' ℓ
      · intro m hm ℓ hℓ
        rcases hsub m hm with ⟨m', hm', rfl⟩
        have hne := Finsupp.mem_support_iff.mp hℓ
        rw [Finsupp.add_apply] at hne
        by_cases hℓi : ℓ = (i, b)
        · subst hℓi; exact Finset.mem_insert_self i S
        · rw [Finsupp.single_eq_of_ne hℓi, zero_add] at hne
          exact Finset.mem_insert_of_mem (ih_supp m' hm' ℓ (Finsupp.mem_support_iff.mpr hne))
    have hsplit : (X (i, true) - X (i, false)) * Q = X (i, true) * Q + (- (X (i, false) * Q)) := by
      ring
    rw [hsplit]
    have hneg_supp : (-(X (i, false) * Q)).support = (X (i, false) * Q).support :=
      MvPolynomial.support_neg _
    refine ⟨?_, ?_⟩
    · intro m hm ℓ
      have hm' := support_add hm
      rw [Finset.mem_union, hneg_supp] at hm'
      rcases hm' with h1 | h2
      · exact (hmulX true).1 m h1 ℓ
      · exact (hmulX false).1 m h2 ℓ
    · intro m hm ℓ hℓ
      have hm' := support_add hm
      rw [Finset.mem_union, hneg_supp] at hm'
      rcases hm' with h1 | h2
      · exact (hmulX true).2 m h1 ℓ hℓ
      · exact (hmulX false).2 m h2 ℓ hℓ

/-- `[PROVED]` Every $0/1$-PCR Tseitin vertex axiom is multilinear. -/
theorem tseitinPCRVertexAxiom_isMultilinear {V F : Type*} [Fintype V] [DecidableEq V] [Field F]
    (G : SimpleGraph V) [DecidableRel G.Adj] {N : ℕ}
    (eEquiv : Fin N ≃ G.edgeSet) (χ : V → F) (v : V) :
    IsMultilinear (tseitinPCRVertexAxiom G eEquiv χ v) := by
  unfold tseitinPCRVertexAxiom
  have hml := (prod_sub_isMultilinear_and_supp (F := F) (incidentFin G eEquiv v)).1
  rw [sub_eq_add_neg]
  intro m hm ℓ
  have hm' := support_add hm
  rw [Finset.mem_union, MvPolynomial.support_neg _] at hm'
  rcases hm' with h1 | h2
  · exact hml m h1 ℓ
  · have hm0 : m = 0 := by
      have hC : C (χ v) = monomial (0 : (Fin N × Bool) →₀ ℕ) (χ v) := rfl
      rw [hC] at h2
      exact Finset.mem_singleton.mp (support_monomial_subset h2)
    subst hm0; simp

/-- `[PROVED]` Every $0/1$-PCR Tseitin vertex axiom at vertex `v` has total degree at most `G.degree v`. -/
theorem tseitinPCRVertexAxiom_totalDegree_le {V F : Type*} [Fintype V] [DecidableEq V] [Field F]
    (G : SimpleGraph V) [DecidableRel G.Adj] {N : ℕ}
    (eEquiv : Fin N ≃ G.edgeSet) (χ : V → F) (v : V) :
    (tseitinPCRVertexAxiom G eEquiv χ v).totalDegree ≤ G.degree v := by
  unfold tseitinPCRVertexAxiom
  refine (totalDegree_sub_le _ _).trans (max_le ?_ (by rw [totalDegree_C]; omega))
  calc (∏ i ∈ incidentFin G eEquiv v,
          (X (i, true) - X (i, false) : MvPolynomial (Fin N × Bool) F)).totalDegree
      ≤ ∑ i ∈ incidentFin G eEquiv v,
          (X (i, true) - X (i, false) : MvPolynomial (Fin N × Bool) F).totalDegree :=
        totalDegree_finsetProd _ _
    _ ≤ ∑ _i ∈ incidentFin G eEquiv v, (1 : ℕ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact (totalDegree_sub_le _ _).trans
          (max_le (totalDegree_X_le_one (i, true)) (totalDegree_X_le_one (i, false)))
    _ = (incidentFin G eEquiv v).card := by simp
    _ = G.degree v := card_incidentFin G eEquiv v

/-- `[PROVED]` Under `pcrToPmOne` followed by `MvPolynomial.rename eEquiv`, each $0/1$-PCR Tseitin
vertex axiom maps exactly to the $\pm 1$-PC Tseitin vertex axiom `tseitinVertexAxiom G χ v`. -/
theorem rename_pcrToPmOne_tseitinPCRVertexAxiom {V F : Type*} [Fintype V] [DecidableEq V] [Field F]
    (h2 : (2 : F) ≠ 0) (G : SimpleGraph V) [DecidableRel G.Adj] {N : ℕ}
    (eEquiv : Fin N ≃ G.edgeSet) (χ : V → F) (v : V) :
    MvPolynomial.rename eEquiv (pcrToPmOne (tseitinPCRVertexAxiom G eEquiv χ v)) =
      tseitinVertexAxiom G χ v := by
  unfold tseitinPCRVertexAxiom tseitinVertexAxiom incidentFin
  rw [map_sub, map_prod, map_sub, map_prod]
  have hC : MvPolynomial.rename eEquiv (pcrToPmOne (C (χ v))) = C (χ v) := by
    have h1 : pcrToPmOne (C (χ v) : MvPolynomial (Fin N × Bool) F) = C (χ v) := by
      unfold pcrToPmOne; exact aeval_C _ _
    rw [h1, rename_C]
  rw [hC]
  congr 1
  rw [Finset.prod_map]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [pcrToPmOne_X_sub_X h2, rename_X]
  simp

/-- `[PROVED]` Unsatisfiability of odd-charge $0/1$-PCR Tseitin contradictions over any field of
characteristic $\neq 2$: if $\prod_{v \in V} \chi(v) = -1$, no Boolean assignment satisfies
`tseitinPCRAxioms G eEquiv χ`. -/
theorem tseitinPCR_unsat {V F : Type*} [Fintype V] [DecidableEq V] [Field F]
    (G : SimpleGraph V) [DecidableRel G.Adj] {N : ℕ}
    (eEquiv : Fin N ≃ G.edgeSet) (χ : V → F)
    (h2 : (2 : F) ≠ 0) (hodd : (∏ v : V, χ v) = -1) :
    ¬ ∃ α : Fin N → Bool, ∀ a ∈ tseitinPCRAxioms G eEquiv χ, eval (litEval α) a = 0 := by
  rintro ⟨α, hα⟩
  let β : G.edgeSet → F := fun e => if α (eEquiv.symm e) then (-1 : F) else (1 : F)
  refine tseitin_unsat G χ h2 hodd ⟨β, ?_⟩
  intro a ha
  rcases ha with ⟨e, rfl⟩ | ⟨v, rfl⟩
  · unfold tseitinBoolAxiom
    simp only [map_sub, map_pow, eval_X, map_one, β]
    cases α (eEquiv.symm e) <;> simp
  · have hv := hα (tseitinPCRVertexAxiom G eEquiv χ v) ⟨v, rfl⟩
    unfold tseitinPCRVertexAxiom incidentFin at hv
    unfold tseitinVertexAxiom
    simp only [map_sub, map_prod, eval_C] at hv ⊢
    rw [Finset.prod_map] at hv
    have hprod : (∏ e ∈ incidentEdges G v, eval β (X e)) =
        ∏ e ∈ incidentEdges G v,
          (eval (litEval α) (X (eEquiv.symm.toEmbedding e, true)) -
            eval (litEval α) (X (eEquiv.symm.toEmbedding e, false))) := by
      refine Finset.prod_congr rfl fun e _ => ?_
      simp only [eval_X, litEval, Equiv.coe_toEmbedding, β]
      cases α (eEquiv.symm e) <;> simp
    rw [hprod]
    exact hv

/-- `[PROVED]` **General Tseitin Exponential PCR Size Lower Bound**: any graph `G` with edge
numbering `eEquiv : Fin N ≃ G.edgeSet`, max degree `≤ d₀`, and $\pm 1$-PC degree lower bound
`¬ PCDerives (tseitinAxioms G χ) (d + 1 + b) 1` forces every $0/1$-PCR refutation `π` of
`tseitinPCRAxioms G eEquiv χ` to have monomial size at least `2 ^ (b / ((2 * N + d - 1) / d))`. -/
theorem tseitin_pcr_exp_size_lb {V F : Type*} [Fintype V] [DecidableEq V] [Field F]
    (h2 : (2 : F) ≠ 0) (G : SimpleGraph V) [DecidableRel G.Adj] {N d₀ d b : ℕ}
    (eEquiv : Fin N ≃ G.edgeSet) (χ : V → F)
    (hdeg : ∀ v : V, G.degree v ≤ d₀)
    (hd : 2 ≤ d) (hd₀ : d₀ ≤ d) (hdN : d ≤ 2 * N)
    (hnoPC : ¬ PCDerives (tseitinAxioms G χ) (d + 1 + b) 1)
    (π : PCRProof (tseitinPCRAxioms G eEquiv χ) 1) :
    2 ^ (b / ((2 * N + d - 1) / d)) ≤ π.monomialSize := by
  let P : MvPolynomial (Fin N) F → Prop := fun p =>
    PCDerives (tseitinAxioms G χ) (d + 1 + b) (MvPolynomial.rename eEquiv p)
  refine pcr_exp_monomialSize_lb_of_pmOne_degree_lb h2 ?_ ?_ hd hd₀ hdN P ?_ ?_ ?_ ?_ ?_ ?_ ?_ π
  · rintro a ⟨v, rfl⟩
    exact tseitinPCRVertexAxiom_isMultilinear G eEquiv χ v
  · rintro a ⟨v, rfl⟩
    exact (tseitinPCRVertexAxiom_totalDegree_le G eEquiv χ v).trans (hdeg v)
  · show PCDerives (tseitinAxioms G χ) (d + 1 + b)
      (MvPolynomial.rename eEquiv (0 : MvPolynomial (Fin N) F))
    rw [map_zero]
    have hNpos : 0 < N := by omega
    have hax0 : PCDerives (tseitinAxioms G χ) (d + 1 + b)
        (tseitinBoolAxiom G (eEquiv ⟨0, hNpos⟩)) := by
      refine PCDerives.axiom_mem (Or.inl ⟨eEquiv ⟨0, hNpos⟩, rfl⟩) ?_
      unfold tseitinBoolAxiom
      refine (totalDegree_sub_le _ _).trans (max_le ?_ (by rw [totalDegree_one]; omega))
      calc ((X (eEquiv ⟨0, hNpos⟩) : MvPolynomial G.edgeSet F) ^ 2).totalDegree
          ≤ 2 * (X (eEquiv ⟨0, hNpos⟩) : MvPolynomial G.edgeSet F).totalDegree :=
            totalDegree_pow _ _
        _ ≤ 2 * 1 := Nat.mul_le_mul_left 2 (totalDegree_X_le_one _)
        _ ≤ d + 1 + b := by omega
    exact pcDerives_zero hax0
  · rintro a ⟨v, rfl⟩ _
    show PCDerives (tseitinAxioms G χ) (d + 1 + b)
      (MvPolynomial.rename eEquiv (pcrToPmOne (tseitinPCRVertexAxiom G eEquiv χ v)))
    rw [rename_pcrToPmOne_tseitinPCRVertexAxiom h2 G eEquiv χ v]
    refine PCDerives.axiom_mem (Or.inr ⟨v, rfl⟩) ?_
    unfold tseitinVertexAxiom
    refine (totalDegree_sub_le _ _).trans (max_le ?_ (by rw [totalDegree_C]; omega))
    calc (∏ e ∈ incidentEdges G v, (X e : MvPolynomial G.edgeSet F)).totalDegree
        ≤ ∑ e ∈ incidentEdges G v, (X e : MvPolynomial G.edgeSet F).totalDegree :=
          totalDegree_finsetProd _ _
      _ ≤ ∑ _e ∈ incidentEdges G v, (1 : ℕ) :=
          Finset.sum_le_sum fun e _ => totalDegree_X_le_one e
      _ = (incidentEdges G v).card := by simp
      _ = G.degree v := by
          have h := card_incidentFin G eEquiv v
          unfold incidentFin at h
          rwa [Finset.card_map] at h
      _ ≤ d + 1 + b := (hdeg v).trans (by omega)
  · intro i
    show PCDerives (tseitinAxioms G χ) (d + 1 + b) (MvPolynomial.rename eEquiv (X i ^ 2 - 1))
    have hren : MvPolynomial.rename eEquiv (X i ^ 2 - 1 : MvPolynomial (Fin N) F) =
        tseitinBoolAxiom G (eEquiv i) := by
      unfold tseitinBoolAxiom
      rw [map_sub, map_pow, rename_X, map_one]
    rw [hren]
    refine PCDerives.axiom_mem (Or.inl ⟨eEquiv i, rfl⟩) ?_
    unfold tseitinBoolAxiom
    refine (totalDegree_sub_le _ _).trans (max_le ?_ (by rw [totalDegree_one]; omega))
    calc ((X (eEquiv i) : MvPolynomial G.edgeSet F) ^ 2).totalDegree
        ≤ 2 * (X (eEquiv i) : MvPolynomial G.edgeSet F).totalDegree := totalDegree_pow _ _
      _ ≤ 2 * 1 := Nat.mul_le_mul_left 2 (totalDegree_X_le_one _)
      _ ≤ d + 1 + b := by omega
  · intro p q hp hq
    show PCDerives (tseitinAxioms G χ) (d + 1 + b) (MvPolynomial.rename eEquiv (p + q))
    rw [map_add]
    exact PCDerives.add hp hq
  · intro c p hp
    show PCDerives (tseitinAxioms G χ) (d + 1 + b) (MvPolynomial.rename eEquiv (C c * p))
    rw [map_mul, rename_C]
    exact PCDerives.smul c hp
  · intro i p hp hdegX
    show PCDerives (tseitinAxioms G χ) (d + 1 + b) (MvPolynomial.rename eEquiv (X i * p))
    rw [map_mul, rename_X]
    refine PCDerives.mulX (eEquiv i) hp ?_
    calc (X (eEquiv i) * MvPolynomial.rename eEquiv p).totalDegree
        = (MvPolynomial.rename eEquiv (X i * p)).totalDegree := by rw [map_mul, rename_X]
      _ ≤ (X i * p).totalDegree := totalDegree_rename_le _ _
      _ ≤ d + 1 + b := hdegX
  · show ¬ PCDerives (tseitinAxioms G χ) (d + 1 + b)
      (MvPolynomial.rename eEquiv (1 : MvPolynomial (Fin N) F))
    rw [map_one]
    exact hnoPC

/-- `[PROVED]` Non-vacuity witness: for every $m \ge 3$, the edge set of `torus3D m` has exact
cardinality $3m^3$, hence possesses an edge numbering `Fin (3 * m ^ 3) ≃ (torus3D m).edgeSet`. -/
theorem torus3D_edgeEquiv_nonempty {m : ℕ} (hm : 3 ≤ m) :
    Nonempty (Fin (3 * m ^ 3) ≃ (torus3D m).edgeSet) := by
  have hcard : Fintype.card (torus3D m).edgeSet = 3 * m ^ 3 := by
    rw [← Set.toFinset_card]
    exact torus3D_edge_count hm
  exact ⟨(Fintype.equivFinOfCardEq hcard).symm⟩

/-- `[PROVED]` **Unconditional Exponential PCR Monomial-Size Lower Bound on the Explicit 3D Torus**
($2^{\Omega(N^{1/3})}$ over **every** field of characteristic $\neq 2$): for every $m \ge 12$, every
edge numbering `eEquiv : Fin (3 * m ^ 3) ≃ (torus3D m).edgeSet`, every $\pm 1$ charge `χ`, and
every (possibly non-multilinear) $0/1$-PCR refutation `π` of `tseitinPCRAxioms (torus3D m) eEquiv χ`,
$$\mathrm{monomialSize}(\pi) \ge 2^{\lfloor m / 4100 \rfloor}.$$ -/
theorem torus3D_tseitin_pcr_exp_size_lb {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {m : ℕ} (hm : 12 ≤ m)
    (eEquiv : Fin (3 * m ^ 3) ≃ (torus3D m).edgeSet)
    (χ : Fin m × Fin m × Fin m → F) (hχ : IsPmOneCharge χ)
    (π : PCRProof (tseitinPCRAxioms (torus3D m) eEquiv χ) 1) :
    2 ^ (m / 4100) ≤ π.monomialSize := by
  set d : ℕ := m ^ 2 / 22
  have hm2 : 144 ≤ m ^ 2 := by nlinarith
  have hm3 : 1 ≤ m ^ 3 := by nlinarith
  have hd6 : 6 ≤ d := by omega
  have hd_le_m2 : 22 * d ≤ m ^ 2 := Nat.mul_div_le (m ^ 2) 22
  have hm2_le : m ^ 2 < 22 * d + 22 := by
    have hmod := Nat.div_add_mod (m ^ 2) 22
    have hlt := Nat.mod_lt (m ^ 2) (by omega : 0 < 22)
    omega
  have h26d : m ^ 2 ≤ 26 * d := by omega
  have hd_bound : d + 1 + d ≤ m ^ 2 / 10 := by omega
  have hdN : d ≤ 2 * (3 * m ^ 3) := by nlinarith
  have hnoPC : ¬ PCDerives (tseitinAxioms (torus3D m) χ) (d + 1 + d) 1 := fun h =>
    torus3D_tseitin_pc_degree_lb (by omega) χ hχ (pcDerives_mono_deg hd_bound h)
  have hraw := tseitin_pcr_exp_size_lb h2 (torus3D m) eEquiv χ
    (fun v => (torus3D_degree (by omega) v).le)
    (by omega : 2 ≤ d) hd6 hdN hnoPC π
  refine le_trans (Nat.pow_le_pow_right (by omega : 0 < 2) ?_) hraw
  set t : ℕ := (2 * (3 * m ^ 3) + d - 1) / d
  have ht_pos : 0 < t := Nat.div_pos (by omega) (by omega)
  have ht_le : t ≤ 157 * m := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < d)]
    have h1 : 6 * m ^ 3 ≤ 156 * m * d := by nlinarith
    have h2' : d ≤ m * d := by nlinarith
    have h3 : 156 * m * d + m * d = d * (157 * m) := by ring
    omega
  rw [Nat.le_div_iff_mul_le ht_pos]
  have hq : 4100 * (m / 4100) ≤ m := Nat.mul_div_le m 4100
  have hstep : 26 * (m / 4100 * t) ≤ 26 * d := by
    calc 26 * (m / 4100 * t)
        ≤ 26 * (m / 4100 * (157 * m)) :=
          Nat.mul_le_mul_left 26 (Nat.mul_le_mul_left _ ht_le)
      _ = (4082 * (m / 4100)) * m := by ring
      _ ≤ (4100 * (m / 4100)) * m := by
          exact Nat.mul_le_mul_right m (by omega)
      _ ≤ m * m := Nat.mul_le_mul_right m hq
      _ = m ^ 2 := by ring
      _ ≤ 26 * d := h26d
  omega

/-- `[PROVED]` Complete explicit witness combining unsatisfiability (`tseitinPCR_unsat`) and
unconditional exponential $0/1$-PCR monomial-size lower bound ($2^{\lfloor m/4100 \rfloor}$) on
the 3D torus $C_m \square C_m \square C_m$ over any field of characteristic $\neq 2$. -/
theorem torus3D_tseitin_pcr_unsat_and_exp_hard {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {m : ℕ} (hm : 12 ≤ m)
    (eEquiv : Fin (3 * m ^ 3) ≃ (torus3D m).edgeSet) :
    let v0 : Fin m × Fin m × Fin m := (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)
    (¬ ∃ α : Fin (3 * m ^ 3) → Bool,
        ∀ a ∈ tseitinPCRAxioms (torus3D m) eEquiv (oddCharge (F := F) v0), eval (litEval α) a = 0) ∧
    (∀ π : PCRProof (tseitinPCRAxioms (torus3D m) eEquiv (oddCharge (F := F) v0)) 1,
        2 ^ (m / 4100) ≤ π.monomialSize) := by
  intro v0
  exact ⟨tseitinPCR_unsat (torus3D m) eEquiv (oddCharge (F := F) v0) h2 (prod_oddCharge v0),
    fun π => torus3D_tseitin_pcr_exp_size_lb h2 hm eEquiv (oddCharge (F := F) v0)
      (oddCharge_isPmOne v0) π⟩

/-- `[PROVED]` **Unconditional Linear-Expander Exponential PCR Size Lower Bound** ($2^{\Omega(N)}$):
for any connected bounded-degree edge-expander `G` on `V` (`|V| = n ≥ 4`, edge numbering
`eEquiv : Fin N ≃ G.edgeSet`, max degree `≤ d₀`) with expansion `α * |U| ≤ β * |∂U|` for
`|U| ≤ n / 2`, every $0/1$-PCR refutation `π` of `tseitinPCRAxioms G eEquiv χ` satisfies
`2 ^ (b / ((2 * N + d - 1) / d)) ≤ π.monomialSize` whenever `2 * β * (d + 1 + b) < α * (n / 4 + 1)`.
When `N = O(n)` and `d = b = Θ(n)`, the exponent `b / ((2 * N + d - 1) / d)` is `Θ(N)`. -/
theorem expander_tseitin_pcr_exp_size_lb {V F : Type*} [Fintype V] [DecidableEq V] [Field F]
    (h2 : (2 : F) ≠ 0) (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    {N d₀ α β d b : ℕ} (eEquiv : Fin N ≃ G.edgeSet)
    (χ : V → F) (hχ : IsPmOneCharge χ)
    (hn : 4 ≤ Fintype.card V)
    (hdeg : ∀ v : V, G.degree v ≤ d₀)
    (hd : 2 ≤ d) (hd₀ : d₀ ≤ d) (hdN : d ≤ 2 * N)
    (hD : 2 * β * (d + 1 + b) < α * (Fintype.card V / 4 + 1))
    (hexp : ∀ U : Finset V, U.card ≤ Fintype.card V / 2 →
      α * U.card ≤ β * (edgeBoundary G U).card)
    (π : PCRProof (tseitinPCRAxioms G eEquiv χ) 1) :
    2 ^ (b / ((2 * N + d - 1) / d)) ≤ π.monomialSize := by
  refine tseitin_pcr_exp_size_lb h2 G eEquiv χ hdeg hd hd₀ hdN ?_ π
  exact tseitin_expander_linear_degree_lb G hconn χ hχ α β (d + 1 + b) hn
    (fun v => (hdeg v).trans (by omega)) hD hexp

end Part4

end ComplexityTheory.PolynomialCalculusSizeDegree
