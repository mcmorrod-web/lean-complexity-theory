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

public import LeanComplexity.ExtendedFormulations
public import LeanComplexity.KannanAndAsymmetricLP
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exponential Extension Complexity of the Stable-Set Polytope (FMPTW)

This file formalizes the stable-set part of Section 5 of Fiorini, Massar, Pokutta, Tiwary and
de Wolf, *Exponential lower bounds for polytopes in combinatorial optimization*
(STOC 2012; J. ACM 62(2), 2015).

For every `n` we build the explicit FMPTW graph `G_n` on `2 n²` vertices (`FVert n`):
one *literal* vertex `lit i b` for every `i : Fin n`, `b : Bool`, and four *pair* vertices
`pair i j h a b` for every `i < j`, `a b : Bool`. For every `x ∈ {0, 1}^n` the set
`faceVertex x` is stable, and for every `a ∈ {0, 1}^n` the inequality `corRow a`
(`∑_{i ∈ a} y_{lit i 1} + 2 ∑_{i < j ∈ a} ∑_{(a', b') ≠ (1, 1)} y_{pair i j a' b'} ≤ 1 + 2 C(|a|, 2)`)
is valid for the indicator vector of **every** stable set of `G_n`, with slack exactly
`(1 - ⟨a, x⟩)²` at `faceVertex x`. Hence the slack matrix of `STAB(G_n)` contains the
correlation-polytope slack matrix `corrSlackMatrix K n` as a submatrix, and the asymmetric
`COR(n)` lower bound of `LeanComplexity.KannanAndAsymmetricLP` yields
`3 ^ n ≤ 2 ^ n * xc`, i.e. every extended formulation of this pair has size at least
`(3 / 2) ^ n`.

[PROVED] Classical result (FMPTW 2012/2015; the explicit constant `3/2` comes from the
Kaibel–Weltge 2015 bound used in `LeanComplexity.KannanAndAsymmetricLP`). Informal context
(not formalized here): FMPTW apply the same COR-face technique to the TSP polytope through a
further reduction that is *not* formalized in this file; that TSP bound is what rules out the
polynomial-size LP formulations proposed in several claimed proofs of `P = NP` listed on
Woeginger's P-versus-NP page (e.g. Swart, Diaby, which target Hamiltonian-cycle/TSP polytopes,
not stable-set polytopes). This file proves only a lower bound for the stable-set polytope pair
defined below and says **nothing** about `P` vs `NP` itself: it is an unconditional lower bound
for one specific computational model (linear programs whose feasible region projects between
the polytope and the given outer description).

## Main Definitions

* `FVert n`, `lit`, `pair`: the vertex type of `G_n` (`Fintype.card (FVert n) = 2 * n ^ 2`).
* `fmptwAdj`, `fmptwGraph`: adjacency of `G_n` (symmetric, irreflexive).
* `IsStable`, `StableSet`: stable sets of `G_n`.
* `faceVertex x`: the stable set encoding `x ∈ {0, 1}^n`.
* `corCoef`, `corRhs`, `corRow`: the FMPTW valid inequalities.
* `indicator`, `stabA`, `stabB`, `stabV`: the slack-matrix data over coordinates
  `Fin (2 * n ^ 2)` (via `fvEquiv`).

## Main Results

* `card_fVert`: `Fintype.card (FVert n) = 2 * n ^ 2`.
* `faceVertex_isStable`, `faceVertex_injective`.
* `corRow_valid`: every FMPTW inequality is valid for every stable set.
* `slack_faceVertex`: the slack of `faceVertex x` in row `a` is `(1 - ⟨a, x⟩)²`.
* `stab_xc_ge`: `3 ^ n ≤ 2 ^ n * extensionComplexity (stabA K n) (stabB K n) (stabV K n)`.
* `stab_xc_ge_graph`: the same bound phrased with `N = 2 n²` graph vertices.

Formally, `extensionComplexity (stabA K n) (stabB K n) (stabV K n)` is the least number of
inequalities of a lifted system that (i) contains a lift of the indicator vector of every
stable set of `G_n` and (ii) Farkas-certifies every FMPTW inequality; i.e. it is the extension
complexity of the pair `STAB(G_n) ⊆ {y | stabA y ≤ stabB}`, and the bound applies to every
polyhedron sandwiched between them. [INFORMAL — not formalized] By the affine Farkas lemma
every extended formulation of `STAB(G_n)` itself is such a lifted system, so the same bound
holds for `xc(STAB(G_n))`; this last deduction is not proved in Lean here.

*References:*
* Samuel Fiorini, Serge Massar, Sebastian Pokutta, Hans Raj Tiwary, Ronald de Wolf.
  *Exponential lower bounds for polytopes in combinatorial optimization*.
  J. ACM 62(2):17, 2015 (STOC 2012).
* Gerhard J. Woeginger. *The P-versus-NP page*.
-/

@[expose] public section

namespace ComplexityTheory.StableSetExtendedFormulation

open ComplexityTheory.ExtendedFormulations ComplexityTheory.KannanAndAsymmetricLP
open Finset Matrix

/-! ### The FMPTW graph -/

/-- Index type of ordered pairs `i < j` in `Fin n`. -/
abbrev PairIdx (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- Vertices of the FMPTW graph `G_n`: literal vertices `(i, b)` and pair vertices
`((i, j), (a, b))` with `i < j`. -/
abbrev FVert (n : ℕ) := (Fin n × Bool) ⊕ (PairIdx n × (Bool × Bool))

/-- The literal vertex `x_i = b`. -/
abbrev lit {n : ℕ} (i : Fin n) (b : Bool) : FVert n := Sum.inl (i, b)

/-- The pair vertex `(x_i, x_j) = (a, b)` for `i < j`. -/
abbrev pair {n : ℕ} (i j : Fin n) (h : i < j) (a b : Bool) : FVert n :=
  Sum.inr (⟨(i, j), h⟩, (a, b))

/-- Adjacency of `G_n`: the two literal vertices of a coordinate are adjacent, the four pair
vertices of a pair form a clique, and `pair i j a b` is adjacent to `lit i (!a)` and
`lit j (!b)` (the conflicting literals). -/
def fmptwAdj {n : ℕ} : FVert n → FVert n → Prop
  | .inl (i, b), .inl (j, c) => i = j ∧ b ≠ c
  | .inr (p, ab), .inr (q, cd) => p = q ∧ ab ≠ cd
  | .inr (p, (a, b)), .inl (k, c) => (k = p.1.1 ∧ c = !a) ∨ (k = p.1.2 ∧ c = !b)
  | .inl (k, c), .inr (p, (a, b)) => (k = p.1.1 ∧ c = !a) ∨ (k = p.1.2 ∧ c = !b)

instance {n : ℕ} : DecidableRel (@fmptwAdj n)
  | .inl (i, b), .inl (j, c) => inferInstanceAs (Decidable (i = j ∧ b ≠ c))
  | .inr (p, ab), .inr (q, cd) => inferInstanceAs (Decidable (p = q ∧ ab ≠ cd))
  | .inr (p, (a, b)), .inl (k, c) =>
    inferInstanceAs (Decidable ((k = p.1.1 ∧ c = !a) ∨ (k = p.1.2 ∧ c = !b)))
  | .inl (k, c), .inr (p, (a, b)) =>
    inferInstanceAs (Decidable ((k = p.1.1 ∧ c = !a) ∨ (k = p.1.2 ∧ c = !b)))

theorem fmptwAdj_symm {n : ℕ} {u v : FVert n} (h : fmptwAdj u v) : fmptwAdj v u := by
  rcases u with ⟨i, b⟩ | ⟨p, a, b⟩ <;> rcases v with ⟨j, c⟩ | ⟨q, c, d⟩ <;>
    simp only [fmptwAdj] at h ⊢
  · exact ⟨h.1.symm, Ne.symm h.2⟩
  · exact h
  · exact h
  · exact ⟨h.1.symm, Ne.symm h.2⟩

theorem fmptwAdj_irrefl {n : ℕ} (u : FVert n) : ¬ fmptwAdj u u := by
  rcases u with ⟨i, b⟩ | ⟨p, a, b⟩ <;> simp [fmptwAdj]

/-- The FMPTW graph `G_n` as a Mathlib `SimpleGraph`. -/
def fmptwGraph (n : ℕ) : SimpleGraph (FVert n) where
  Adj := fmptwAdj
  symm := ⟨fun _ _ h => fmptwAdj_symm h⟩
  loopless := ⟨fmptwAdj_irrefl⟩

/-- A finite vertex set is **stable** if it contains no edge of `G_n`. -/
def IsStable {n : ℕ} (S : Finset (FVert n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ fmptwAdj u v

instance {n : ℕ} (S : Finset (FVert n)) : Decidable (IsStable S) :=
  inferInstanceAs (Decidable (∀ u ∈ S, ∀ v ∈ S, ¬ fmptwAdj u v))

/-- [PROVED] `IsStable` agrees with Mathlib's notion of an independent set of `fmptwGraph n`. -/
theorem isStable_iff_isIndepSet {n : ℕ} (S : Finset (FVert n)) :
    IsStable S ↔ (fmptwGraph n).IsIndepSet (S : Set (FVert n)) := by
  constructor
  · intro h u hu v hv _ huv
    exact h u hu v hv huv
  · intro h u hu v hv huv
    exact h hu hv (fun e => by subst e; exact fmptwAdj_irrefl _ huv) huv

/-- The type of all stable sets of `G_n` (the vertices of `STAB(G_n)`). -/
abbrev StableSet (n : ℕ) := {S : Finset (FVert n) // IsStable S}

/-! ### Cardinality: `G_n` has `2 n²` vertices -/

/-- `2 ∑_{i < j} y_i y_j = (∑ y)² - ∑ y²`. -/
private theorem two_mul_sum_pairs {R : Type*} [CommRing R] {n : ℕ} (y : Fin n → R) :
    ∑ p : PairIdx n, 2 * (y p.1.1 * y p.1.2) = (∑ i, y i) ^ 2 - ∑ i, y i ^ 2 := by
  set f : Fin n × Fin n → R := fun q => y q.1 * y q.2 with hf
  have hsub : ∑ p : PairIdx n, f p.1 = ∑ q, if q.1 < q.2 then f q else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (fun q => by simp) f).symm
  have hsplit : ∑ q, f q = (∑ q, if q.1 < q.2 then f q else 0) +
      (∑ q, if q.2 < q.1 then f q else 0) + (∑ q, if q.1 = q.2 then f q else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rcases lt_trichotomy q.1 q.2 with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.mpr h.le]
  have hswap : (∑ q : Fin n × Fin n, if q.2 < q.1 then f q else 0) =
      ∑ q : Fin n × Fin n, if q.1 < q.2 then f q else 0 := by
    refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun q => ?_
    simp [hf, mul_comm]
  have hdiag : (∑ q : Fin n × Fin n, if q.1 = q.2 then f q else 0) = ∑ i, y i ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp [hf, sq]
  have hsq : (∑ i, y i) ^ 2 = ∑ q, f q := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
    rfl
  have : ∑ p : PairIdx n, 2 * (y p.1.1 * y p.1.2) = 2 * ∑ p : PairIdx n, f p.1 := by
    rw [Finset.mul_sum]
  rw [this, hsq, hsplit, hswap, hdiag, hsub]
  ring

private theorem two_mul_card_pairIdx_add (n : ℕ) : 2 * Fintype.card (PairIdx n) + n = n ^ 2 := by
  have h := two_mul_sum_pairs (R := ℤ) (n := n) (fun _ => 1)
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_pow,
    nsmul_eq_mul] at h
  have : (2 * Fintype.card (PairIdx n) + n : ℤ) = (n : ℤ) ^ 2 := by linarith
  exact_mod_cast this

/-- [PROVED] `G_n` has exactly `2 n²` vertices (`2n` literal and `4 C(n, 2)` pair vertices). -/
theorem card_fVert (n : ℕ) : Fintype.card (FVert n) = 2 * n ^ 2 := by
  have h := two_mul_card_pairIdx_add n
  simp only [FVert, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  rw [← h]
  ring

/-! ### Face vertices -/

/-- Membership predicate of `faceVertex x`. -/
def onFace {n : ℕ} (x : Fin n → Bool) : FVert n → Prop
  | .inl (i, b) => b = x i
  | .inr (p, (a, b)) => a = x p.1.1 ∧ b = x p.1.2

instance {n : ℕ} (x : Fin n → Bool) : DecidablePred (onFace x)
  | .inl (i, b) => inferInstanceAs (Decidable (b = x i))
  | .inr (p, (a, b)) => inferInstanceAs (Decidable (a = x p.1.1 ∧ b = x p.1.2))

/-- The stable set `{lit i (x i) | i} ∪ {pair i j h (x i) (x j) | i < j}` encoding `x`. -/
def faceVertex {n : ℕ} (x : Fin n → Bool) : Finset (FVert n) :=
  Finset.univ.filter (onFace x)

@[simp]
theorem lit_mem_faceVertex {n : ℕ} (x : Fin n → Bool) (i : Fin n) (b : Bool) :
    lit i b ∈ faceVertex x ↔ b = x i := by
  simp [faceVertex, onFace]

@[simp]
theorem inr_mem_faceVertex {n : ℕ} (x : Fin n → Bool) (p : PairIdx n) (a b : Bool) :
    (Sum.inr (p, (a, b)) : FVert n) ∈ faceVertex x ↔ a = x p.1.1 ∧ b = x p.1.2 := by
  simp [faceVertex, onFace]

theorem pair_mem_faceVertex {n : ℕ} (x : Fin n → Bool) (i j : Fin n) (h : i < j) (a b : Bool) :
    pair i j h a b ∈ faceVertex x ↔ a = x i ∧ b = x j :=
  inr_mem_faceVertex x _ a b

/-- [PROVED] `faceVertex x` is a stable set of `G_n`. -/
theorem faceVertex_isStable {n : ℕ} (x : Fin n → Bool) : IsStable (faceVertex x) := by
  intro u hu v hv hadj
  rcases u with ⟨i, b⟩ | ⟨p, a, b⟩ <;> rcases v with ⟨j, c⟩ | ⟨q, c, d⟩
  · simp only [lit_mem_faceVertex] at hu hv
    simp only [fmptwAdj] at hadj
    obtain ⟨rfl, hne⟩ := hadj
    exact hne (hu.trans hv.symm)
  · simp only [lit_mem_faceVertex, inr_mem_faceVertex] at hu hv
    simp only [fmptwAdj] at hadj
    rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases c <;> cases d <;> simp_all
  · simp only [lit_mem_faceVertex, inr_mem_faceVertex] at hu hv
    simp only [fmptwAdj] at hadj
    rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases a <;> cases b <;> simp_all
  · simp only [inr_mem_faceVertex] at hu hv
    simp only [fmptwAdj] at hadj
    obtain ⟨rfl, hne⟩ := hadj
    exact hne (by rw [hu.1, hu.2, hv.1, hv.2])

/-- [PROVED] Distinct `x` give distinct face vertices. -/
theorem faceVertex_injective (n : ℕ) : Function.Injective (@faceVertex n) := by
  intro x y hxy
  funext i
  have h : lit i (x i) ∈ faceVertex y := hxy ▸ (lit_mem_faceVertex x i (x i)).mpr rfl
  exact (lit_mem_faceVertex y i (x i)).mp h

/-! ### The FMPTW inequalities -/

/-- Coefficient of vertex `v` in the FMPTW inequality indexed by `a ∈ {0, 1}^n`: `1` on
`lit i true` for `i ∈ a`, `2` on `pair i j a' b'` with `(a', b') ≠ (1, 1)` for `i, j ∈ a`. -/
def corCoef (K : Type*) [Ring K] {n : ℕ} (a : Fin n → Bool) : FVert n → K
  | .inl (i, b) => if (a i && b) = true then 1 else 0
  | .inr (p, (a', b')) => if (a p.1.1 && a p.1.2 && !(a' && b')) = true then 2 else 0

/-- `|a|`, the number of ones of `a`. -/
def suppCard {n : ℕ} (a : Fin n → Bool) : ℕ := (Finset.univ.filter fun i => a i = true).card

/-- Right-hand side `1 + 2 C(|a|, 2)` of the FMPTW inequality indexed by `a`. -/
def corRhs (K : Type*) [Ring K] {n : ℕ} (a : Fin n → Bool) : K :=
  1 + 2 * ((suppCard a).choose 2 : K)

/-- Coordinates: the vertices of `G_n` enumerated by `Fin (2 * n ^ 2)`. -/
noncomputable def fvEquiv (n : ℕ) : FVert n ≃ Fin (2 * n ^ 2) :=
  Fintype.equivFinOfCardEq (card_fVert n)

/-- Indicator vector in `K^{2 n²}` of a vertex set `S`. -/
noncomputable def indicator (K : Type*) [Ring K] {n : ℕ} (S : Finset (FVert n)) :
    Fin (2 * n ^ 2) → K :=
  fun t => if (fvEquiv n).symm t ∈ S then 1 else 0

/-- The FMPTW inequality normal indexed by `a`, in coordinates `Fin (2 * n ^ 2)`. -/
noncomputable def corRow (K : Type*) [Ring K] {n : ℕ} (a : Fin n → Bool) :
    Fin (2 * n ^ 2) → K :=
  fun t => corCoef K a ((fvEquiv n).symm t)

/-- Constraint matrix: one FMPTW row per `a ∈ {0, 1}^n`. -/
noncomputable def stabA (K : Type*) [Ring K] (n : ℕ) :
    Matrix (Fin n → Bool) (Fin (2 * n ^ 2)) K :=
  Matrix.of fun a t => corRow K a t

/-- Right-hand sides of the FMPTW rows. -/
def stabB (K : Type*) [Ring K] (n : ℕ) : (Fin n → Bool) → K :=
  fun a => corRhs K a

/-- Vertices of `STAB(G_n)`: indicator vectors of **all** stable sets. -/
noncomputable def stabV (K : Type*) [Ring K] (n : ℕ) : StableSet n → Fin (2 * n ^ 2) → K :=
  fun S => indicator K S.1

section Inequalities

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Transport the row/indicator dot product to a sum over the vertices of `G_n`. -/
theorem corRow_dot_indicator {n : ℕ} (a : Fin n → Bool) (S : Finset (FVert n)) :
    ∑ t, corRow K a t * indicator K S t =
      ∑ v : FVert n, corCoef K a v * (if v ∈ S then 1 else 0) :=
  (fvEquiv n).symm.sum_comp (fun v => corCoef K a v * (if v ∈ S then 1 else 0))

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem corRow_dot_indicator_eq_sum {n : ℕ} (a : Fin n → Bool) (S : Finset (FVert n)) :
    ∑ t, corRow K a t * indicator K S t = ∑ v ∈ S, corCoef K a v := by
  rw [corRow_dot_indicator]
  simp

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Split the vertex sum into the literal blocks and the pair blocks. -/
private theorem sum_fVert {n : ℕ} (F : FVert n → K) :
    ∑ v, F v = ∑ i, (F (lit i false) + F (lit i true)) +
      ∑ p : PairIdx n, ∑ ab : Bool × Bool, F (Sum.inr (p, ab)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp [add_comm]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem sum_indicator_bool {n : ℕ} (a : Fin n → Bool) :
    ∑ i, (if a i = true then (1 : K) else 0) = (suppCard a : K) := by
  rw [Finset.sum_boole]
  rfl

private theorem two_mul_choose {n : ℕ} (a : Fin n → Bool) :
    2 * ((suppCard a).choose 2 : K) = (suppCard a : K) ^ 2 - suppCard a := by
  rw [Nat.cast_choose_two]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `2 ∑_{i < j} z_i z_j = (∑ z)² - ∑ z` for a `{0, 1}`-valued indicator `z`. -/
private theorem two_mul_sum_pairs_bool {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    ∑ p : PairIdx n, 2 * ((if P p.1.1 then (1 : K) else 0) * (if P p.1.2 then 1 else 0)) =
      (∑ i, if P i then (1 : K) else 0) ^ 2 - ∑ i, if P i then (1 : K) else 0 := by
  rw [two_mul_sum_pairs (fun i => if P i then (1 : K) else 0)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- Pair block bound for a stable set. -/
private theorem pair_block_le {n : ℕ} {S : Finset (FVert n)} (hS : IsStable S)
    (a : Fin n → Bool) (p : PairIdx n) :
    ∑ ab : Bool × Bool, corCoef K a (Sum.inr (p, ab)) * (if Sum.inr (p, ab) ∈ S then 1 else 0) ≤
      2 * ((if a p.1.1 = true then (1 : K) else 0) * (if a p.1.2 = true then 1 else 0)) -
      2 * ((if a p.1.1 = true ∧ lit p.1.1 true ∈ S then (1 : K) else 0) *
        (if a p.1.2 = true ∧ lit p.1.2 true ∈ S then 1 else 0)) := by
  have hclq : ∀ ab cd : Bool × Bool, ab ≠ cd → (Sum.inr (p, ab) : FVert n) ∈ S →
      (Sum.inr (p, cd) : FVert n) ∈ S → False :=
    fun ab cd hne h1 h2 => hS _ h1 _ h2 ⟨rfl, hne⟩
  have hP : ∀ b : Bool, lit p.1.1 true ∈ S → (Sum.inr (p, (false, b)) : FVert n) ∈ S → False :=
    fun b h1 h2 => hS _ h2 _ h1 (Or.inl ⟨rfl, rfl⟩)
  have hQ : ∀ a' : Bool, lit p.1.2 true ∈ S → (Sum.inr (p, (a', false)) : FVert n) ∈ S →
      False :=
    fun a' h1 h2 => hS _ h2 _ h1 (Or.inr ⟨rfl, rfl⟩)
  have c1 := hclq (true, false) (false, true) (by decide)
  have c2 := hclq (true, false) (false, false) (by decide)
  have c3 := hclq (false, true) (false, false) (by decide)
  have p1 := hP true
  have p2 := hP false
  have q1 := hQ true
  have q2 := hQ false
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, corCoef]
  cases ha : a p.1.1 <;> cases hb : a p.1.2 <;>
    by_cases h1 : lit p.1.1 true ∈ S <;> by_cases h2 : lit p.1.2 true ∈ S <;>
    by_cases m1 : (Sum.inr (p, (true, false)) : FVert n) ∈ S <;>
    by_cases m2 : (Sum.inr (p, (false, true)) : FVert n) ∈ S <;>
    by_cases m3 : (Sum.inr (p, (false, false)) : FVert n) ∈ S <;>
    simp [h1, h2, m1, m2, m3] at c1 c2 c3 p1 p2 q1 q2 ⊢

/-- [PROVED] **Validity of the FMPTW inequalities on `STAB(G_n)`** (FMPTW 2012, Section 5):
for every stable set `S` and every `a ∈ {0, 1}^n`, `⟨corRow a, 𝟙_S⟩ ≤ 1 + 2 C(|a|, 2)`. -/
theorem corRow_valid {n : ℕ} {S : Finset (FVert n)} (hS : IsStable S) (a : Fin n → Bool) :
    ∑ t, corRow K a t * indicator K S t ≤ corRhs K a := by
  rw [corRow_dot_indicator, sum_fVert]
  set k : K := ∑ i, if a i = true ∧ lit i true ∈ S then (1 : K) else 0 with hk
  have hlit : ∑ i, (corCoef K a (lit i false) * (if lit i false ∈ S then 1 else 0) +
      corCoef K a (lit i true) * (if lit i true ∈ S then 1 else 0)) = k := by
    refine Finset.sum_congr rfl fun i _ => ?_
    cases ha : a i <;> by_cases h : lit i true ∈ S <;> simp [corCoef, h, ha]
  have hpair := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => pair_block_le (K := K) hS a p
  rw [Finset.sum_sub_distrib, two_mul_sum_pairs_bool (fun i => a i = true),
    two_mul_sum_pairs_bool (fun i => a i = true ∧ lit i true ∈ S),
    sum_indicator_bool, ← hk] at hpair
  rw [hlit, corRhs, two_mul_choose]
  nlinarith [sq_nonneg (k - 1)]

/-- [PROVED] **Slack of the FMPTW inequalities at the face vertices**: the slack of
`faceVertex x` in row `a` is exactly `(1 - ⟨x, a⟩)²`, the `(x, a)` entry of
`corrSlackMatrix K n`. -/
theorem slack_faceVertex {n : ℕ} (x a : Fin n → Bool) :
    corRhs K a - ∑ t, corRow K a t * indicator K (faceVertex x) t =
      (1 - ∑ i : Fin n, if x i && a i then (1 : K) else 0) ^ 2 := by
  rw [corRow_dot_indicator, sum_fVert]
  set k : K := ∑ i : Fin n, if x i && a i then (1 : K) else 0 with hk
  have hlit : ∑ i, (corCoef K a (lit i false) * (if lit i false ∈ faceVertex x then 1 else 0) +
      corCoef K a (lit i true) * (if lit i true ∈ faceVertex x then 1 else 0)) = k := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [lit_mem_faceVertex]
    cases ha : a i <;> cases hx : x i <;> simp [corCoef, ha]
  have hpair : ∀ p : PairIdx n, ∑ ab : Bool × Bool, corCoef K a (Sum.inr (p, ab)) *
      (if (Sum.inr (p, ab) : FVert n) ∈ faceVertex x then 1 else 0) =
      2 * ((if a p.1.1 = true then (1 : K) else 0) * (if a p.1.2 = true then 1 else 0)) -
      2 * ((if (x p.1.1 && a p.1.1) = true then (1 : K) else 0) *
        (if (x p.1.2 && a p.1.2) = true then 1 else 0)) := by
    intro p
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, inr_mem_faceVertex]
    cases ha : a p.1.1 <;> cases hb : a p.1.2 <;> cases hx : x p.1.1 <;> cases hy : x p.1.2 <;>
      simp [corCoef, ha, hb]
  rw [hlit, Finset.sum_congr rfl fun p _ => hpair p, Finset.sum_sub_distrib,
    two_mul_sum_pairs_bool (fun i => a i = true),
    two_mul_sum_pairs_bool (fun i => (x i && a i) = true), sum_indicator_bool, ← hk, corRhs,
    two_mul_choose]
  ring

/-- Validity in matrix form, as required by the Yannakakis machinery. -/
theorem stab_valid (n : ℕ) (S : StableSet n) (a : Fin n → Bool) :
    (stabA K n *ᵥ stabV K n S) a ≤ stabB K n a := by
  simpa [stabA, stabV, stabB, Matrix.mulVec, dotProduct] using corRow_valid (K := K) S.2 a

/-- The stable-set vertex `faceVertex x` of `STAB(G_n)`. -/
def faceStable {n : ℕ} (x : Fin n → Bool) : StableSet n :=
  ⟨faceVertex x, faceVertex_isStable x⟩

/-- [PROVED] The correlation slack matrix is a submatrix of the slack matrix of `STAB(G_n)`
(rows: face vertices `faceVertex x`; columns: FMPTW inequalities `corRow a`). -/
theorem stab_slack_submatrix (n : ℕ) :
    (slackMatrix (stabA K n) (stabB K n) (stabV K n)).submatrix faceStable id =
      corrSlackMatrix K n := by
  ext x a
  simp only [Matrix.submatrix_apply, slackMatrix_apply, id, corrSlackMatrix, Matrix.of_apply]
  simpa [stabA, stabB, stabV, faceStable] using slack_faceVertex (K := K) x a

/-- [PROVED] **Fiorini–Massar–Pokutta–Tiwary–de Wolf (2012) lower bound for the stable-set
polytope of `G_n` (pair version; constant `3/2` via Kaibel–Weltge 2015).** For the explicit
graph `G_n` on `2 n²` vertices, every `ExtendedFormulation` of the pair (convex hull of the
indicator vectors of all stable sets of `G_n`, polyhedron of the `2 ^ n` FMPTW inequalities) —
i.e. every lifted system whose projection contains `STAB(G_n)` and lies inside the FMPTW
polyhedron (with Farkas certificates) — has at least `(3 / 2) ^ n` inequalities. Informally
(affine Farkas lemma, not formalized here) this gives `xc(STAB(G_n)) ≥ (3/2)^n`. This is not a
statement about `P` vs `NP`. -/
theorem stab_xc_ge (n : ℕ) :
    3 ^ n ≤ 2 ^ n * extensionComplexity (stabA K n) (stabB K n) (stabV K n) :=
  extensionComplexity_ge_exp_of_cor_submatrix (stab_valid n) faceStable id
    (stab_slack_submatrix n)

/-- [PROVED] The FMPTW pair bound phrased in terms of the number `N = 2 n²` of graph vertices:
`G_n` has `N` vertices and the pair extension complexity
`extensionComplexity (stabA K n) (stabB K n) (stabV K n)` is at least
`(3 / 2) ^ n = (3 / 2) ^ √(N / 2)` (informally, hence also `xc(STAB(G_n))`; see the module
docstring). -/
theorem stab_xc_ge_graph (n : ℕ) :
    Fintype.card (FVert n) = 2 * n ^ 2 ∧
      3 ^ n ≤ 2 ^ n * extensionComplexity (stabA K n) (stabB K n) (stabV K n) :=
  ⟨card_fVert n, stab_xc_ge n⟩

end Inequalities

/-! ### Non-trivial witness: `n = 2` (8 vertices) -/

/-- The empty set is stable in `G_2`. -/
theorem empty_isStable_two : IsStable (∅ : Finset (FVert 2)) := by
  intro u hu
  simp at hu

/-- `{lit 0 true, lit 1 true}` is stable in `G_2`. -/
theorem lits_isStable_two : IsStable ({lit 0 true, lit 1 true} : Finset (FVert 2)) := by
  decide

/-- [PROVED] Witness that `G_2` has edges: the two literal vertices of coordinate `0` do not
form a stable set. -/
theorem not_isStable_lit_pair_two : ¬ IsStable ({lit 0 false, lit 0 true} : Finset (FVert 2)) := by
  decide

/-- The empty set is not a face vertex. -/
theorem faceVertex_ne_empty {n : ℕ} (hn : 0 < n) (x : Fin n → Bool) : faceVertex x ≠ ∅ := by
  intro h
  have : lit ⟨0, hn⟩ (x ⟨0, hn⟩) ∈ faceVertex x := (lit_mem_faceVertex _ _ _).mpr rfl
  simp [h] at this

private theorem slack_stabV_eq {n : ℕ} (S : StableSet n) (a : Fin n → Bool) :
    slackMatrix (stabA ℚ n) (stabB ℚ n) (stabV ℚ n) S a = corRhs ℚ a - ∑ v ∈ S.1, corCoef ℚ a v := by
  rw [slackMatrix_apply, ← corRow_dot_indicator_eq_sum]
  rfl

private theorem corRhs_two_all : corRhs ℚ (fun _ : Fin 2 => true) = 3 := by
  simp [corRhs, suppCard]
  norm_num

/-- [PROVED] Witness: in `G_2`, the empty stable set (not on the COR face) has **strictly
positive** slack `3` in the FMPTW row `a = (1, 1)`. -/
theorem slack_empty_two :
    slackMatrix (stabA ℚ 2) (stabB ℚ 2) (stabV ℚ 2) ⟨∅, empty_isStable_two⟩ (fun _ => true) = 3 := by
  rw [slack_stabV_eq, corRhs_two_all]
  simp

/-- [PROVED] Witness: in `G_2`, the stable set `{lit 0 true, lit 1 true}` has slack exactly
`1` in the FMPTW row `a = (1, 1)`, matching the slack `(1 - 2)² = 1` of the face vertex
`faceVertex (1, 1)`. -/
theorem slack_lits_two :
    slackMatrix (stabA ℚ 2) (stabB ℚ 2) (stabV ℚ 2) ⟨{lit 0 true, lit 1 true}, lits_isStable_two⟩
      (fun _ => true) = 1 := by
  rw [slack_stabV_eq, corRhs_two_all, Finset.sum_pair (by decide)]
  simp [corCoef]
  norm_num

/-- [PROVED] Witness: the face vertex `faceVertex (1, 1)` of `G_2` has slack `1 = (1 - 2)²`. -/
theorem slack_faceVertex_two :
    slackMatrix (stabA ℚ 2) (stabB ℚ 2) (stabV ℚ 2) (faceStable fun _ => true)
      (fun _ => true) = 1 := by
  have h := congr_fun (congr_fun (stab_slack_submatrix (K := ℚ) 2) fun _ => true) fun _ => true
  simp only [Matrix.submatrix_apply, id] at h
  rw [h, corrSlackMatrix, Matrix.of_apply]
  simp
  norm_num

end ComplexityTheory.StableSetExtendedFormulation
