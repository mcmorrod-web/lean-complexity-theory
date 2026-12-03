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
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.ModEq
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Valiant's (1979) `#P`-Completeness of the Permanent

This module formalizes Leslie Valiant's (1979) landmark theorem that computing the permanent of a
`{0, 1}` matrix is `#P`-complete, via an exact, kernel-verified reduction from `#3SAT` to
`0/1`-Permanent.

## Contents

1. **Counting Complexity (`SharpP`, `FP`, Counting/Turing Reductions, `#3SAT`, `0/1-Permanent`):**
   - Counting classes `SharpP`, `SharpPWith`, `FP`, parsimonious reductions, and single-query
     counting Turing reductions (`SharpPTuringReduces1`, `SharpPTuringReduces1With`).
   - Concrete 3-CNF formulas (`Lit`, `Clause3`, `CNF3`) and exact satisfying-assignment count
     `numSatAssignments`.
   - Exact combinatorial and bitstring-witness characterizations of the `{0, 1}` permanent
     (`permanent_eq_card_perm_of_zero_one`, `permanent_eq_card_bitWitness_of_zero_one`,
     `perm01_witness_characterization`, `perm01_in_sharpPWith`).
2. **Exact Weighted Directed-Graph Cycle-Cover Algebra:**
   - Cycle-cover expansion `permanent_eq_sum_cycleCovers`, vertex reindexing
     `permanent_submatrix_equiv`, row/column additivity, block-triangular & block-diagonal
     multiplicativity (`permanent_fromBlocks_zero_left`, `permanent_fromBlocks_zero_right`,
     `permanent_fromBlocks_zero`, `permanent_blockDiagProd`).
   - Master midpoint-path lemma `permanent_addPath2`, edge subdivision `permanent_edge_subdivide`,
     parallel-edge splitting `permanent_parallel_edges`, and the exact binary-power `{0, 1}` edge
     gadget `addBinaryEdge` (`permanent_addBinaryEdge`, `addBinaryEdge_isZeroOne`).
3. **Valiant's Concrete Gadgets & Exact Master Identity (`#3SAT → ℤ-Permanent`):**
   - Ben-Dor–Halevi / Arora–Barak `4 × 4` integer XOR gadget `valiantXorMatrix` over `ℤ` with
     entries in `{-1, 0, 1, 2, 3}`, kernel-verified on all port configurations.
   - Single-step and iterated XOR coupling identities (`permanent_xorCoupled`,
     `permanent_iterXorCoupled`), uniform variable track gadget (`permanent_varTrackChoice`),
     and `4 × 4` `{0, 1}` 3-SAT clause gadget (`permanent_clauseChoice`).
   - Full Valiant matrix `valiantMatrix φ` of size `n * (3 * m + 2) + 16 * m`, proving the exact
     master identity:
     `(valiantMatrix φ).permanent = (4 : ℤ) ^ (3 * φ.clauses.length) * (numSatAssignments φ : ℤ)`.
4. **Signed `ℤ` → Nonnegative `ℕ` → `{0, 1}` Permanent Reductions:**
   - General signed-to-nonnegative modular reduction (`permanent_abs_le`,
     `permanent_modMatrix_modEq`, `recoverSignedPerm_permanent_modMatrix`).
   - General nonnegative-to-`{0, 1}` parsimonious matrix reduction (`toZeroOneMatrix`,
     `toZeroOneMatrix_isZeroOne`, `permanent_toZeroOneMatrix`).
5. **Headline Theorems (`#3SAT → 0/1-Permanent`):**
   - `valiant_sharp3SAT_to_perm01`: explicit polynomial-size `{0, 1}` matrix `valiantZeroOneMatrix φ`
     recovering `numSatAssignments φ` by one modulus and one division.
   - `valiant_perm01_mod_eq_zero_iff_unsat`, `valiant_sharp3SAT_to_permInt`, and the bitstring-level
     counting Turing reduction `valiant_sharp3SAT_turing_reduces_to_perm01`.

## References

- Leslie G. Valiant, *The Complexity of Computing the Permanent*,
  Theoretical Computer Science 8(2):189–201, 1979.
- Amir Ben-Dor and Shai Halevi, *Zero-One Permanent is `#P`-Complete, a Simpler Proof*,
  ISTCS 1993, pp. 108–117.
- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
  Cambridge University Press, 2009 (Chapter 17, Section 17.3).
-/

@[expose] public section

namespace ComplexityTheory.ValiantSharpP

open Matrix Equiv Finset

/-!
## Section 1: Counting Complexity (`SharpP`, `FP`, Reductions, `#3SAT`, and `0/1-Permanent`)
-/

/-- The counting complexity class `#P` relative to a class `C` of polynomial-time verifier
predicates on `(input, witness)` pairs: `f x` counts accepting fixed-length witnesses
`w : Fin (p.eval x.length) → Bool`. -/
def SharpPWith (C : Set ((List Bool × List Bool) → Bool)) : Set (List Bool → ℕ) :=
  { f | ∃ (p : Polynomial ℕ), ∃ R ∈ C,
      ∀ x : List Bool,
        f x = (Finset.univ.filter fun w : Fin (p.eval x.length) → Bool =>
          R (x, List.ofFn w) = true).card }

/-- The canonical counting complexity class `#P` using `ComplexityTheory.IsPolyTime` verifiers. -/
def SharpP : Set (List Bool → ℕ) :=
  SharpPWith { R | IsPolyTime R }

/-- The class `FP` of polynomial-time computable counting functions `List Bool → ℕ`. -/
def FP : Set (List Bool → ℕ) :=
  { f | IsPolyTime f }

/-- Parsimonious polynomial-time reduction `f ≤_p g`: a polynomial-time map `q` preserving exact
counts `f x = g (q x)`. -/
def ParsimoniousReducesTo (f g : List Bool → ℕ) : Prop :=
  ∃ q : List Bool → List Bool, IsPolyTime q ∧ ∀ x : List Bool, f x = g (q x)

/-- Single-query polynomial-time counting Turing (Cook) reduction `f ≤_T^{FP[1]} g` relative to
polynomial-time query and postprocessing classes. -/
def SharpPTuringReduces1With
    (Q : Set (List Bool → List Bool)) (Post : Set (List Bool × ℕ → ℕ))
    (f g : List Bool → ℕ) : Prop :=
  ∃ q ∈ Q, ∃ post ∈ Post, ∀ x : List Bool, f x = post (x, g (q x))

/-- Canonical single-query polynomial-time counting Turing reduction `f ≤_T^{FP[1]} g`. -/
def SharpPTuringReduces1 (f g : List Bool → ℕ) : Prop :=
  SharpPTuringReduces1With { q | IsPolyTime q } { post | IsPolyTime post } f g

/-- Every parsimonious reduction induces a single-query counting Turing reduction (assuming
projection to the second coordinate is in `Post`). -/
theorem parsimonious_imp_turingReduces1With
    {Q : Set (List Bool → List Bool)} {Post : Set (List Bool × ℕ → ℕ)}
    (hsnd : (fun p : List Bool × ℕ => p.2) ∈ Post)
    {f g : List Bool → ℕ} (q : List Bool → List Bool) (hq : q ∈ Q)
    (heq : ∀ x, f x = g (q x)) :
    SharpPTuringReduces1With Q Post f g :=
  ⟨q, hq, fun p => p.2, hsnd, heq⟩

/-! ### Concrete 3-CNF Formulas and `#3SAT` -/

/-- A Boolean literal over `n` variables: `pos = true` denotes `x_var`, `pos = false` denotes
`¬x_var`. -/
structure Lit (n : ℕ) where
  var : Fin n
  pos : Bool
  deriving DecidableEq

/-- A 3-literal clause over `n` variables. -/
structure Clause3 (n : ℕ) where
  lits : Fin 3 → Lit n
  deriving DecidableEq

/-- A 3-CNF Boolean formula with `numVars` variables and a list of 3-clauses. -/
structure CNF3 where
  numVars : ℕ
  clauses : List (Clause3 numVars)
  deriving DecidableEq

/-- Evaluate a literal under truth assignment `a`. -/
def evalLit {n : ℕ} (a : Fin n → Bool) (ℓ : Lit n) : Bool :=
  if ℓ.pos then a ℓ.var else !(a ℓ.var)

/-- Evaluate a 3-clause under truth assignment `a`. -/
def evalClause3 {n : ℕ} (a : Fin n → Bool) (C : Clause3 n) : Bool :=
  evalLit a (C.lits 0) || evalLit a (C.lits 1) || evalLit a (C.lits 2)

/-- Evaluate a 3-CNF formula under truth assignment `a`. -/
def evalCNF3 (φ : CNF3) (a : Fin φ.numVars → Bool) : Bool :=
  φ.clauses.all (evalClause3 a)

/-- Exact number of satisfying truth assignments of a 3-CNF formula `φ`. -/
def numSatAssignments (φ : CNF3) : ℕ :=
  (Finset.univ.filter fun a : Fin φ.numVars → Bool => evalCNF3 φ a = true).card

theorem numSatAssignments_le_two_pow (φ : CNF3) :
    numSatAssignments φ ≤ 2 ^ φ.numVars := by
  unfold numSatAssignments
  calc
    (Finset.univ.filter fun a : Fin φ.numVars → Bool => evalCNF3 φ a = true).card
        ≤ (Finset.univ : Finset (Fin φ.numVars → Bool)).card := Finset.card_filter_le _ _
    _ = 2 ^ φ.numVars := by simp

theorem numSatAssignments_pos_iff_sat (φ : CNF3) :
    0 < numSatAssignments φ ↔ ∃ a : Fin φ.numVars → Bool, evalCNF3 φ a = true := by
  unfold numSatAssignments
  rw [Finset.card_pos]
  simp [Finset.Nonempty]

theorem numSatAssignments_eq_zero_iff_unsat (φ : CNF3) :
    numSatAssignments φ = 0 ↔ ¬ ∃ a : Fin φ.numVars → Bool, evalCNF3 φ a = true := by
  rw [← numSatAssignments_pos_iff_sat]
  omega

theorem evalCNF3_eq_true_iff (φ : CNF3) (a : Fin φ.numVars → Bool) :
    evalCNF3 φ a = true ↔ ∀ c : Fin φ.clauses.length, evalClause3 a (φ.clauses.get c) = true := by
  unfold evalCNF3
  rw [List.all_eq_true]
  constructor
  · intro h c
    exact h _ (List.get_mem _ _)
  · intro h C hC
    rcases List.mem_iff_get.mp hC with ⟨c, rfl⟩
    exact h c

/-! ### `{0, 1}` Matrices and Exact Combinatorial & Bitstring Witness Characterizations -/

/-- Predicate asserting that every entry of a natural-number matrix lies in `{0, 1}`. -/
def IsZeroOneMatrix {V : Type*} (A : Matrix V V ℕ) : Prop :=
  ∀ i j : V, A i j = 0 ∨ A i j = 1

/-- Cycle-cover expansion of `Matrix.permanent`: `M.permanent = ∑ σ, ∏ u, M u (σ u)`. -/
theorem permanent_eq_sum_cycleCovers {V : Type*} [DecidableEq V] [Fintype V]
    {R : Type*} [CommSemiring R] (M : Matrix V V R) :
    M.permanent = ∑ σ : Equiv.Perm V, ∏ u : V, M u (σ u) := by
  rw [← Matrix.permanent_transpose, Matrix.permanent]
  rfl

/-- Exact permutation-counting characterization of the permanent of a `{0, 1}` matrix:
`A.permanent = #{σ : Perm V | ∀ i, A i (σ i) = 1}`. -/
theorem permanent_eq_card_perm_of_zero_one {V : Type*} [DecidableEq V] [Fintype V]
    {A : Matrix V V ℕ} (h01 : IsZeroOneMatrix A) :
    A.permanent = (Finset.univ.filter fun σ : Equiv.Perm V => ∀ i : V, A i (σ i) = 1).card := by
  rw [permanent_eq_sum_cycleCovers, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : ∀ i : V, A i (σ i) = 1
  · rw [if_pos h]
    exact Finset.prod_eq_one (fun i _ => h i)
  · rw [if_neg h]
    push Not at h
    rcases h with ⟨i, hi⟩
    have hzero : A i (σ i) = 0 := (h01 i (σ i)).resolve_right hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) hzero

/-- Bitstring witness verifier checking whether a flat Boolean vector `w : Fin (n * n) → Bool`
encodes an `n × n` permutation matrix dominated by `A`. -/
def perm01BitWitnessCheck {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (w : Fin (n * n) → Bool) : Bool :=
  let entry (i j : Fin n) : Bool := w (finProdFinEquiv (i, j))
  decide (∀ i : Fin n, (Finset.univ.filter fun j : Fin n => entry i j = true).card = 1) &&
  decide (∀ j : Fin n, (Finset.univ.filter fun i : Fin n => entry i j = true).card = 1) &&
  decide (∀ p : Fin n × Fin n, entry p.1 p.2 = true → A p.1 p.2 = 1)

/-- Exact bitstring-witness characterization of the `{0, 1}` permanent:
`A.permanent` equals the number of `n²`-bit strings accepted by `perm01BitWitnessCheck A`. -/
theorem permanent_eq_card_bitWitness_of_zero_one {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℕ} (h01 : IsZeroOneMatrix A) :
    A.permanent =
      (Finset.univ.filter fun w : Fin (n * n) → Bool => perm01BitWitnessCheck A w = true).card := by
  rw [permanent_eq_card_perm_of_zero_one h01]
  refine Finset.card_bij
    (fun σ _ => fun k : Fin (n * n) =>
      let p := finProdFinEquiv.symm k
      decide (σ p.1 = p.2))
    ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold perm01BitWitnessCheck
    simp only [Bool.and_eq_true, decide_eq_true_eq, Equiv.symm_apply_apply]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      have hset : (Finset.univ.filter fun j : Fin n => σ i = j) = {σ i} := by
        ext j
        simp [eq_comm]
      rw [hset, Finset.card_singleton]
    · intro j
      have hset : (Finset.univ.filter fun i : Fin n => σ i = j) = {σ.symm j} := by
        ext i
        simp [← Equiv.eq_symm_apply]
      rw [hset, Finset.card_singleton]
    · intro p hp
      rw [← hp]
      exact hσ p.1
  · intro σ₁ _ σ₂ _ hfun
    ext i
    have hk := congrFun hfun (finProdFinEquiv (i, σ₁ i))
    simp only [Equiv.symm_apply_apply, decide_true] at hk
    have h2 : decide (σ₂ i = σ₁ i) = true := hk.symm
    rw [decide_eq_true_eq] at h2
    exact congrArg Fin.val h2.symm
  · intro w hw
    have hw' := (Finset.mem_filter.mp hw).2
    unfold perm01BitWitnessCheck at hw'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hw'
    rcases hw' with ⟨⟨hrow, hcol⟩, hdom⟩
    let entry (i j : Fin n) : Bool := w (finProdFinEquiv (i, j))
    have hrow_ex : ∀ i : Fin n, ∃! j : Fin n, entry i j = true := by
      intro i
      rcases Finset.card_eq_one.mp (hrow i) with ⟨j, hj⟩
      refine ⟨j, ?_, ?_⟩
      · have : j ∈ Finset.univ.filter (fun j' : Fin n => entry i j' = true) := by
          rw [hj]; exact Finset.mem_singleton_self j
        exact (Finset.mem_filter.mp this).2
      · intro j' hj'
        have : j' ∈ Finset.univ.filter (fun j'' : Fin n => entry i j'' = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩
        rw [hj, Finset.mem_singleton] at this
        exact this
    let f : Fin n → Fin n := fun i => Classical.choose (hrow_ex i)
    have hf_spec : ∀ i : Fin n, entry i (f i) = true :=
      fun i => (Classical.choose_spec (hrow_ex i)).1
    have hf_uniq : ∀ i j : Fin n, entry i j = true → j = f i :=
      fun i j hij => (Classical.choose_spec (hrow_ex i)).2 j hij
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ heq
      rcases Finset.card_eq_one.mp (hcol (f i₁)) with ⟨i₀, hi₀⟩
      have h1 : i₁ ∈ Finset.univ.filter (fun i : Fin n => entry i (f i₁) = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_spec i₁⟩
      have h2 : i₂ ∈ Finset.univ.filter (fun i : Fin n => entry i (f i₁) = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [heq]; exact hf_spec i₂⟩
      rw [hi₀, Finset.mem_singleton] at h1 h2
      exact h1.trans h2.symm
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    refine ⟨σ, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun i => hdom (i, f i) (hf_spec i)
    · ext k
      obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
      simp only [Equiv.symm_apply_apply]
      change decide (f i = j) = entry i j
      cases he : entry i j
      · simp only [decide_eq_false_iff_not]
        intro hfj
        rw [← hfj, hf_spec i] at he
        exact Bool.noConfusion he
      · simp only [decide_eq_true_eq]
        exact (hf_uniq i j he).symm

/-! ### Canonical Bitstring Encodings for `CNF3`, `{0, 1}` Matrices, and `ℤ` Matrices -/

/-- Auxiliary decoder for a single 3-literal clause encoded as a list of `(var, pos)` pairs. -/
def decodeClause3 (n : ℕ) : List (ℕ × Bool) → Option (Clause3 n)
  | [p0, p1, p2] =>
    if h0 : p0.1 < n then
      if h1 : p1.1 < n then
        if h2 : p2.1 < n then
          some ⟨fun j => match j with
            | ⟨0, _⟩ => ⟨⟨p0.1, h0⟩, p0.2⟩
            | ⟨1, _⟩ => ⟨⟨p1.1, h1⟩, p1.2⟩
            | ⟨2, _⟩ => ⟨⟨p2.1, h2⟩, p2.2⟩⟩
        else none
      else none
    else none
  | _ => none

/-- Canonical bitstring encoding of a 3-CNF formula `φ` using `BitstringEncoding`. -/
def encodeCNF3 (φ : CNF3) : List Bool :=
  BitstringEncoding.bitEncode
    (φ.numVars, φ.clauses.map fun C =>
      [((C.lits 0).var.1, (C.lits 0).pos),
       ((C.lits 1).var.1, (C.lits 1).pos),
       ((C.lits 2).var.1, (C.lits 2).pos)])

/-- Canonical decoder for `encodeCNF3`. -/
def decodeCNF3 (bs : List Bool) : Option CNF3 :=
  match (BitstringEncoding.bitDecode bs : Option (ℕ × List (List (ℕ × Bool)))) with
  | none => none
  | some (n, cls) =>
    match cls.mapM (decodeClause3 n) with
    | none => none
    | some cs => some ⟨n, cs⟩

theorem decodeCNF3_encodeCNF3 (φ : CNF3) : decodeCNF3 (encodeCNF3 φ) = some φ := by
  unfold decodeCNF3 encodeCNF3
  rw [BitstringEncoding.bitDecode_bitEncode]
  have hmap : ∀ (cs : List (Clause3 φ.numVars)),
      (cs.map fun C =>
        [((C.lits 0).var.1, (C.lits 0).pos),
         ((C.lits 1).var.1, (C.lits 1).pos),
         ((C.lits 2).var.1, (C.lits 2).pos)]).mapM (decodeClause3 φ.numVars) = some cs := by
    intro cs
    induction cs with
    | nil => rfl
    | cons C rest ih =>
      simp only [List.map_cons, List.mapM_cons]
      have hC : decodeClause3 φ.numVars
          [((C.lits 0).var.1, (C.lits 0).pos),
           ((C.lits 1).var.1, (C.lits 1).pos),
           ((C.lits 2).var.1, (C.lits 2).pos)] = some C := by
        unfold decodeClause3
        simp only [dif_pos (C.lits 0).var.2, dif_pos (C.lits 1).var.2, dif_pos (C.lits 2).var.2,
          Option.some.injEq]
        cases C with | mk lits =>
        congr 1; funext j; fin_cases j <;> rfl
      rw [hC, ih]
      rfl
  dsimp only
  rw [hmap φ.clauses]

/-- Bitstring counting problem `#3SAT`: returns `numSatAssignments φ` on valid encodings of `φ`,
and `0` on invalid encodings. -/
def Sharp3SATCount (bs : List Bool) : ℕ :=
  match decodeCNF3 bs with
  | none => 0
  | some φ => numSatAssignments φ

@[simp]
theorem sharp3SATCount_encodeCNF3 (φ : CNF3) :
    Sharp3SATCount (encodeCNF3 φ) = numSatAssignments φ := by
  unfold Sharp3SATCount
  rw [decodeCNF3_encodeCNF3]

/-- Canonical bitstring encoding of an `n × n` `{0, 1}` matrix: `(n, flat bits)` indexed via
`finProdFinEquiv`. -/
def encodeMatrix01 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : List Bool :=
  BitstringEncoding.bitEncode
    (n, List.ofFn fun k : Fin (n * n) =>
      let p := finProdFinEquiv.symm k
      decide (A p.1 p.2 = 1))

/-- Canonical decoder for `encodeMatrix01`, returning `Σ n, Matrix (Fin n) (Fin n) ℕ`. -/
def decodeMatrix01 (bs : List Bool) : Option (Σ n : ℕ, Matrix (Fin n) (Fin n) ℕ) :=
  match (BitstringEncoding.bitDecode bs : Option (ℕ × List Bool)) with
  | none => none
  | some (n, bits) =>
    if hlen : bits.length = n * n then
      some ⟨n, fun i j =>
        if bits.get ((finProdFinEquiv (i, j)).cast hlen.symm) then 1 else 0⟩
    else none

theorem decodeMatrix01_encodeMatrix01 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (h01 : IsZeroOneMatrix A) :
    decodeMatrix01 (encodeMatrix01 A) = some ⟨n, A⟩ := by
  unfold decodeMatrix01 encodeMatrix01
  rw [BitstringEncoding.bitDecode_bitEncode]
  simp only [List.length_ofFn, dite_true, Option.some.injEq]
  refine Sigma.ext rfl (heq_of_eq ?_)
  ext i j
  simp only [List.get_ofFn, Fin.cast_cast, Fin.cast_refl, id_eq, Equiv.symm_apply_apply]
  rcases h01 i j with h | h <;> simp [h]

theorem decodeMatrix01_isZeroOne {bs : List Bool} {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (h : decodeMatrix01 bs = some ⟨n, A⟩) : IsZeroOneMatrix A := by
  unfold decodeMatrix01 at h
  cases hdec : (BitstringEncoding.bitDecode bs : Option (ℕ × List Bool)) with
  | none => simp [hdec] at h
  | some p =>
    rcases p with ⟨m, bits⟩
    simp only [hdec] at h
    split_ifs at h with hlen
    · simp only [Option.some.injEq] at h
      cases h
      intro i j
      dsimp only
      split_ifs <;> simp

/-- Bitstring counting problem `0/1-Permanent`: returns `A.permanent` on valid encodings of a
`{0, 1}` matrix `A`, and `0` on invalid encodings. -/
def Perm01Count (bs : List Bool) : ℕ :=
  match decodeMatrix01 bs with
  | none => 0
  | some ⟨_, A⟩ => A.permanent

@[simp]
theorem perm01Count_encodeMatrix01 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (h01 : IsZeroOneMatrix A) :
    Perm01Count (encodeMatrix01 A) = A.permanent := by
  unfold Perm01Count
  rw [decodeMatrix01_encodeMatrix01 h01]

/-- Canonical bitstring encoding of an `n × n` integer matrix. -/
def encodeMatrixInt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : List Bool :=
  BitstringEncoding.bitEncode
    (n, List.ofFn fun k : Fin (n * n) =>
      let p := finProdFinEquiv.symm k
      A p.1 p.2)

/-- Canonical decoder for `encodeMatrixInt`. -/
def decodeMatrixInt (bs : List Bool) : Option (Σ n : ℕ, Matrix (Fin n) (Fin n) ℤ) :=
  match (BitstringEncoding.bitDecode bs : Option (ℕ × List ℤ)) with
  | none => none
  | some (n, vals) =>
    if hlen : vals.length = n * n then
      some ⟨n, fun i j => vals.get ((finProdFinEquiv (i, j)).cast hlen.symm)⟩
    else none

theorem decodeMatrixInt_encodeMatrixInt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    decodeMatrixInt (encodeMatrixInt A) = some ⟨n, A⟩ := by
  unfold decodeMatrixInt encodeMatrixInt
  rw [BitstringEncoding.bitDecode_bitEncode]
  simp only [List.length_ofFn, dite_true, Option.some.injEq]
  refine Sigma.ext rfl (heq_of_eq ?_)
  ext i j
  simp only [List.get_ofFn, Fin.cast_cast, Fin.cast_refl, id_eq, Equiv.symm_apply_apply]

/-- Bitstring function `ℤ-Permanent`: returns `A.permanent` on valid encodings of an integer matrix
`A`, and `0` on invalid encodings. -/
def PermIntCount (bs : List Bool) : ℤ :=
  match decodeMatrixInt bs with
  | none => 0
  | some ⟨_, A⟩ => A.permanent

@[simp]
theorem permIntCount_encodeMatrixInt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    PermIntCount (encodeMatrixInt A) = A.permanent := by
  unfold PermIntCount
  rw [decodeMatrixInt_encodeMatrixInt]

/-! ### Exact `#P` Witness Verifier for `Perm01Count` -/

/-- Parsing a self-delimiting block never increases the remaining input length. -/
theorem undelimit_snd_length_le :
    ∀ (input : List Bool) {block rest : List Bool},
      BitstringEncoding.undelimit input = some (block, rest) →
      rest.length ≤ input.length
  | [], _, _, h => by simp [BitstringEncoding.undelimit] at h
  | false :: tail, block, rest, h => by
    simp only [BitstringEncoding.undelimit, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    simp
  | [true], _, _, h => by simp [BitstringEncoding.undelimit] at h
  | true :: b :: tail', block, rest, h => by
    simp only [BitstringEncoding.undelimit, Option.map_eq_some_iff] at h
    rcases h with ⟨⟨b', r'⟩, hrec, hpair⟩
    simp only [Prod.mk.injEq] at hpair
    rcases hpair with ⟨_, rfl⟩
    have := undelimit_snd_length_le tail' hrec
    simp only [List.length_cons]
    omega

/-- `undelimitBlocksAux fuel input` returns at most `fuel` blocks. -/
theorem undelimitBlocksAux_length_le {fuel : ℕ} {input : List Bool} {blocks : List (List Bool)}
    (h : BitstringEncoding.undelimitBlocksAux fuel input = some blocks) :
    blocks.length ≤ fuel := by
  induction fuel generalizing input blocks with
  | zero =>
    cases input with
    | nil =>
      simp only [BitstringEncoding.undelimitBlocksAux, Option.some.injEq] at h
      subst h
      simp
    | cons _ _ => simp [BitstringEncoding.undelimitBlocksAux] at h
  | succ f ih =>
    cases input with
    | nil =>
      simp only [BitstringEncoding.undelimitBlocksAux, Option.some.injEq] at h
      subst h
      simp
    | cons a tail =>
      simp only [BitstringEncoding.undelimitBlocksAux, Option.bind_eq_some_iff,
        Option.map_eq_some_iff] at h
      rcases h with ⟨⟨blk, rest⟩, _, bs', hrec, rfl⟩
      have := ih hrec
      simp only [List.length_cons]
      omega

/-- `List.mapM` preserves list length whenever it succeeds. -/
theorem mapM_length_eq {α β : Type*} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases hfx : f x with
    | none => simp [hfx] at h
    | some y =>
      cases hrec : xs.mapM f with
      | none => simp [hfx, hrec] at h
      | some ys' =>
        simp [hfx, hrec] at h
        subst h
        simp [ih hrec]

/-- Any list decoded via `BitstringEncoding (List α)` has length at most the bitstring length. -/
theorem bitDecode_list_length_le {α : Type*} [BitstringEncoding α]
    {bs : List Bool} {l : List α} (h : BitstringEncoding.bitDecode bs = some l) :
    l.length ≤ bs.length := by
  change (BitstringEncoding.undelimitBlocks bs).bind (·.mapM BitstringEncoding.bitDecode) =
    some l at h
  rw [Option.bind_eq_some_iff] at h
  rcases h with ⟨blocks, hblk, hmap⟩
  rw [mapM_length_eq hmap]
  exact undelimitBlocksAux_length_le hblk

/-- Unfolding lemma for `BitstringEncoding.bitDecode` on product types. -/
theorem bitDecode_prod_eq {α β : Type*} [BitstringEncoding α] [BitstringEncoding β]
    (bs : List Bool) :
    (BitstringEncoding.bitDecode bs : Option (α × β)) =
      match BitstringEncoding.undelimit bs with
      | none => none
      | some (block, rest) =>
        match (BitstringEncoding.bitDecode block : Option α),
              (BitstringEncoding.bitDecode rest : Option β) with
        | some a, some b => some (a, b)
        | _, _ => none := rfl

/-- For any encoded `{0, 1}` matrix decoded from `bs`, `n * n ≤ bs.length`. -/
theorem decodeMatrix01_size_le_length {bs : List Bool} {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (h : decodeMatrix01 bs = some ⟨n, A⟩) : n * n ≤ bs.length := by
  unfold decodeMatrix01 at h
  cases hdec : (BitstringEncoding.bitDecode bs : Option (ℕ × List Bool)) with
  | none => simp [hdec] at h
  | some p =>
    rcases p with ⟨m, bits⟩
    simp only [hdec] at h
    split_ifs at h with hlen
    · simp only [Option.some.injEq] at h
      cases h
      rw [bitDecode_prod_eq] at hdec
      cases hund : BitstringEncoding.undelimit bs with
      | none => simp [hund] at hdec
      | some q =>
        rcases q with ⟨block, rest⟩
        simp only [hund] at hdec
        cases hd1 : (BitstringEncoding.bitDecode block : Option ℕ) with
        | none => simp [hd1] at hdec
        | some a =>
          cases hd2 : (BitstringEncoding.bitDecode rest : Option (List Bool)) with
          | none => simp [hd1, hd2] at hdec
          | some b =>
            simp only [hd1, hd2, Option.some.injEq, Prod.mk.injEq] at hdec
            rcases hdec with ⟨rfl, rfl⟩
            have hbl := bitDecode_list_length_le hd2
            have hrl := undelimit_snd_length_le bs hund
            omega

/-- Witness verifier for `0/1-Permanent` on `(input, witness)` bitstrings:
decodes an `n × n` `{0, 1}` matrix `A` from `x`, checks that the first `n * n` bits of `w`
encode a permutation matrix dominated by `A`, and requires all padding bits beyond `n * n` to be
`false` so each permutation has a unique witness of length `x.length`. -/
def perm01Verifier (p : List Bool × List Bool) : Bool :=
  match decodeMatrix01 p.1 with
  | none => false
  | some ⟨n, A⟩ =>
    if hlen : n * n ≤ p.2.length then
      perm01BitWitnessCheck A (fun k : Fin (n * n) => p.2.get ⟨k.1, Nat.lt_of_lt_of_le k.2 hlen⟩) &&
      decide (∀ i : Fin p.2.length, n * n ≤ i.1 → p.2.get i = false)
    else
      false

/-- Exact witness-counting identity for `Perm01Count` with linear witness-length polynomial `X`:
for every bitstring `x`, `Perm01Count x` equals the number of `|x|`-bit witnesses accepted by
`perm01Verifier`. -/
theorem perm01_witness_characterization (x : List Bool) :
    Perm01Count x =
      (Finset.univ.filter fun w : Fin ((Polynomial.X : Polynomial ℕ).eval x.length) → Bool =>
        perm01Verifier (x, List.ofFn w) = true).card := by
  generalize hL : (Polynomial.X : Polynomial ℕ).eval x.length = L
  rw [Polynomial.eval_X] at hL
  subst hL
  unfold Perm01Count perm01Verifier
  cases hdec : decodeMatrix01 x with
  | none =>
    simp [hdec]
  | some s =>
    rcases s with ⟨n, A⟩
    dsimp only
    have h01 : IsZeroOneMatrix A := decodeMatrix01_isZeroOne hdec
    have hle : n * n ≤ x.length := decodeMatrix01_size_le_length hdec
    rw [permanent_eq_card_bitWitness_of_zero_one h01]
    refine Finset.card_bij
      (fun u _ => fun i : Fin x.length =>
        if hi : i.1 < n * n then u ⟨i.1, hi⟩ else false)
      ?_ ?_ ?_
    · intro u hu
      have hu' : perm01BitWitnessCheck A u = true := (Finset.mem_filter.mp hu).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [hdec, List.length_ofFn, dif_pos hle, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · convert hu' using 2
        ext k
        simp [k.2]
      · intro i hi
        have hnot : ¬ i.1 < n * n := by omega
        simp [hnot]
    · intro u₁ _ u₂ _ hfun
      ext k
      have hk := congrFun hfun ⟨k.1, Nat.lt_of_lt_of_le k.2 hle⟩
      simpa [k.2] using hk
    · intro w hw
      have hw' := (Finset.mem_filter.mp hw).2
      simp only [hdec, List.length_ofFn, dif_pos hle, Bool.and_eq_true, decide_eq_true_eq] at hw'
      rcases hw' with ⟨hcheck, hpad⟩
      let u : Fin (n * n) → Bool := fun k => w ⟨k.1, Nat.lt_of_lt_of_le k.2 hle⟩
      refine ⟨u, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        convert hcheck using 2
        ext k
        simp [u]
      · ext i
        by_cases hi : i.1 < n * n
        · simp [u, hi]
        · have hge : n * n ≤ i.1 := by omega
          have hwi := hpad ⟨i.1, by simp [i.2]⟩ hge
          simp only [List.get_ofFn, Fin.cast_mk, Fin.eta] at hwi
          rw [dif_neg hi, hwi]

/-- `Perm01Count` belongs to `SharpPWith C` for every verifier class `C` containing
`perm01Verifier` (and in particular `Perm01Count ∈ SharpP` whenever `IsPolyTime perm01Verifier`). -/
theorem perm01_in_sharpPWith {C : Set ((List Bool × List Bool) → Bool)}
    (hmem : perm01Verifier ∈ C) : Perm01Count ∈ SharpPWith C :=
  ⟨Polynomial.X, perm01Verifier, hmem, perm01_witness_characterization⟩

/-!
## Section 2: Exact Weighted Directed-Graph Cycle-Cover Algebra
-/

/-- Reindexing rows and columns of a square matrix by an equivalence `e : V₁ ≃ V₂` preserves
`Matrix.permanent`. -/
theorem permanent_submatrix_equiv {V₁ V₂ : Type*} [DecidableEq V₁] [Fintype V₁]
    [DecidableEq V₂] [Fintype V₂] {R : Type*} [CommSemiring R]
    (e : V₁ ≃ V₂) (M : Matrix V₂ V₂ R) :
    (M.submatrix e e).permanent = M.permanent := by
  rw [permanent_eq_sum_cycleCovers, permanent_eq_sum_cycleCovers]
  refine Finset.sum_bij (fun σ _ => e.permCongr σ) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro σ₁ _ σ₂ _ h
    exact e.permCongr.injective h
  · intro τ _
    exact ⟨e.symm.permCongr τ, Finset.mem_univ _, by
      ext x; simp [Equiv.permCongr_apply]⟩
  · intro σ _
    refine Fintype.prod_equiv e _ _ fun x => ?_
    simp [Matrix.submatrix_apply, Equiv.permCongr_apply]

/-- Row additivity of `Matrix.permanent`. -/
theorem permanent_updateRow_add {V : Type*} [DecidableEq V] [Fintype V]
    {R : Type*} [CommSemiring R] (M : Matrix V V R) (u : V) (f g : V → R) :
    (M.updateRow u (f + g)).permanent =
      (M.updateRow u f).permanent + (M.updateRow u g).permanent := by
  simp only [permanent_eq_sum_cycleCovers, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ u),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ u)]
  have hrest : ∀ (h : V → R),
      ∏ x ∈ Finset.univ.erase u, M.updateRow u h x (σ x) =
      ∏ x ∈ Finset.univ.erase u, M x (σ x) := by
    intro h
    apply Finset.prod_congr rfl
    intro x hx
    exact congrFun (Matrix.updateRow_ne (Finset.ne_of_mem_erase hx)) (σ x)
  rw [hrest, hrest, hrest, Matrix.updateRow_self, Matrix.updateRow_self, Matrix.updateRow_self,
    Pi.add_apply, add_mul]

/-- Column additivity of `Matrix.permanent`. -/
theorem permanent_updateCol_add {V : Type*} [DecidableEq V] [Fintype V]
    {R : Type*} [CommSemiring R] (M : Matrix V V R) (v : V) (f g : V → R) :
    (M.updateCol v (f + g)).permanent =
      (M.updateCol v f).permanent + (M.updateCol v g).permanent := by
  rw [← Matrix.permanent_transpose, ← Matrix.updateRow_transpose,
    permanent_updateRow_add, Matrix.updateRow_transpose, Matrix.updateRow_transpose,
    Matrix.permanent_transpose, Matrix.permanent_transpose]

/-- Pigeonhole vanishing lemma for `Matrix.permanent`: if a set of rows `S` has nonzero entries
only in columns `T` with `T.card < S.card`, then `M.permanent = 0`. -/
theorem permanent_eq_zero_of_row_support_lt {V : Type*} [DecidableEq V] [Fintype V]
    {R : Type*} [CommSemiring R] (M : Matrix V V R) (S T : Finset V)
    (hcard : T.card < S.card)
    (hzero : ∀ i ∈ S, ∀ j ∉ T, M i j = 0) :
    M.permanent = 0 := by
  rw [permanent_eq_sum_cycleCovers]
  apply Finset.sum_eq_zero
  intro σ _
  have hnot : ¬ (S.image σ ⊆ T) := by
    intro hsub
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective S σ.injective] at hle
    omega
  rw [Finset.not_subset] at hnot
  rcases hnot with ⟨y, hy, hyT⟩
  rcases Finset.mem_image.mp hy with ⟨x, hxS, rfl⟩
  exact Finset.prod_eq_zero (Finset.mem_univ x) (hzero x hxS (σ x) hyT)

/-- Upper block-triangular multiplicativity of `Matrix.permanent`:
`(Matrix.fromBlocks A C 0 B).permanent = A.permanent * B.permanent`. -/
theorem permanent_fromBlocks_zero_left {m n : Type*} [DecidableEq m] [Fintype m]
    [DecidableEq n] [Fintype n] {R : Type*} [CommSemiring R]
    (A : Matrix m m R) (C : Matrix m n R) (B : Matrix n n R) :
    (Matrix.fromBlocks A C 0 B).permanent = A.permanent * B.permanent := by
  rw [permanent_eq_sum_cycleCovers, permanent_eq_sum_cycleCovers, permanent_eq_sum_cycleCovers,
    Finset.sum_mul_sum, ← Finset.sum_product']
  let valid : Finset (Equiv.Perm (m ⊕ n)) :=
    Finset.univ.filter fun σ => ∀ j : n, ∃ j' : n, σ (Sum.inr j) = Sum.inr j'
  have hrestrict :
      (∑ σ : Equiv.Perm (m ⊕ n), ∏ x : m ⊕ n, Matrix.fromBlocks A C 0 B x (σ x)) =
      ∑ σ ∈ valid, ∏ x : m ⊕ n, Matrix.fromBlocks A C 0 B x (σ x) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro σ _ hnot
    simp only [valid, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnot
    rcases hnot with ⟨j, hj⟩
    cases hσj : σ (Sum.inr j) with
    | inr j' => exact (hj ⟨j', hσj⟩).elim
    | inl i =>
      refine Finset.prod_eq_zero (Finset.mem_univ (Sum.inr j)) ?_
      rw [hσj]
      simp [Matrix.fromBlocks_apply₂₁]
  rw [hrestrict]
  symm
  refine Finset.sum_bij
    (fun p _ => Equiv.sumCongr p.1 p.2)
    ?_ ?_ ?_ ?_
  · intro p _
    simp [valid]
  · intro p₁ _ p₂ _ heq
    ext x
    · have := Equiv.congr_fun heq (Sum.inl x)
      simpa using this
    · have := Equiv.congr_fun heq (Sum.inr x)
      simpa using this
  · intro σ hσ
    have hσr : ∀ j : n, ∃ j' : n, σ (Sum.inr j) = Sum.inr j' := (Finset.mem_filter.mp hσ).2
    let f₂ : n → n := fun j => Classical.choose (hσr j)
    have hf₂ : ∀ j : n, σ (Sum.inr j) = Sum.inr (f₂ j) := fun j => Classical.choose_spec (hσr j)
    have hf₂_inj : Function.Injective f₂ := by
      intro j₁ j₂ heq
      have h1 : σ (Sum.inr j₁) = σ (Sum.inr j₂) := by rw [hf₂, hf₂, heq]
      exact Sum.inr.inj (σ.injective h1)
    have hf₂_bij : Function.Bijective f₂ := Finite.injective_iff_bijective.mp hf₂_inj
    let σ₂ : Equiv.Perm n := Equiv.ofBijective f₂ hf₂_bij
    have hσl : ∀ i : m, ∃ i' : m, σ (Sum.inl i) = Sum.inl i' := by
      intro i
      cases hσi : σ (Sum.inl i) with
      | inl i' => exact ⟨i', rfl⟩
      | inr j' =>
        rcases hf₂_bij.2 j' with ⟨j, rfl⟩
        have hcol : σ (Sum.inl i) = σ (Sum.inr j) := by rw [hσi, hf₂]
        exact absurd (σ.injective hcol) Sum.inl_ne_inr
    let f₁ : m → m := fun i => Classical.choose (hσl i)
    have hf₁ : ∀ i : m, σ (Sum.inl i) = Sum.inl (f₁ i) := fun i => Classical.choose_spec (hσl i)
    have hf₁_inj : Function.Injective f₁ := by
      intro i₁ i₂ heq
      have h1 : σ (Sum.inl i₁) = σ (Sum.inl i₂) := by rw [hf₁, hf₁, heq]
      exact Sum.inl.inj (σ.injective h1)
    let σ₁ : Equiv.Perm m := Equiv.ofBijective f₁ (Finite.injective_iff_bijective.mp hf₁_inj)
    refine ⟨(σ₁, σ₂), Finset.mem_univ _, ?_⟩
    ext x
    cases x with
    | inl i => exact (hf₁ i).symm
    | inr j => exact (hf₂ j).symm
  · intro p _
    rw [Fintype.prod_sum_type]
    simp

/-- Lower block-triangular multiplicativity of `Matrix.permanent`:
`(Matrix.fromBlocks A 0 D B).permanent = A.permanent * B.permanent`. -/
theorem permanent_fromBlocks_zero_right {m n : Type*} [DecidableEq m] [Fintype m]
    [DecidableEq n] [Fintype n] {R : Type*} [CommSemiring R]
    (A : Matrix m m R) (D : Matrix n m R) (B : Matrix n n R) :
    (Matrix.fromBlocks A 0 D B).permanent = A.permanent * B.permanent := by
  rw [← Matrix.permanent_transpose, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    permanent_fromBlocks_zero_left, Matrix.permanent_transpose, Matrix.permanent_transpose]

/-- Block-diagonal multiplicativity of `Matrix.permanent`:
`(Matrix.fromBlocks A 0 0 B).permanent = A.permanent * B.permanent`. -/
theorem permanent_fromBlocks_zero {m n : Type*} [DecidableEq m] [Fintype m]
    [DecidableEq n] [Fintype n] {R : Type*} [CommSemiring R]
    (A : Matrix m m R) (B : Matrix n n R) :
    (Matrix.fromBlocks A 0 0 B).permanent = A.permanent * B.permanent :=
  permanent_fromBlocks_zero_left A 0 B

/-- Block-diagonal matrix indexed by `ι × α`, placing block `f i : Matrix α α R` on block `i`. -/
def blockDiagProd {ι α : Type*} [DecidableEq ι] {R : Type*} [Zero R]
    (f : ι → Matrix α α R) : Matrix (ι × α) (ι × α) R :=
  fun p q => if p.1 = q.1 then f p.1 p.2 q.2 else 0

/-- Permanent of a uniform block-diagonal matrix over `Fin k × α` equals the product of the block
permanents. -/
theorem permanent_blockDiagProd {k : ℕ} {α : Type*} [DecidableEq α] [Fintype α]
    {R : Type*} [CommSemiring R] (f : Fin k → Matrix α α R) :
    (blockDiagProd f).permanent = ∏ i : Fin k, (f i).permanent := by
  induction k with
  | zero =>
    rw [Fin.prod_univ_zero]
    exact Matrix.permanent_isEmpty
  | succ k ih =>
    let e : (α ⊕ (Fin k × α)) ≃ (Fin (k + 1) × α) :=
      { toFun := fun s => match s with
          | Sum.inl a => (0, a)
          | Sum.inr (i, a) => (i.succ, a)
        invFun := fun p => Fin.cases (Sum.inl p.2) (fun i => Sum.inr (i, p.2)) p.1
        left_inv := fun s => by cases s with
          | inl a => simp
          | inr p => rcases p with ⟨i, a⟩; simp
        right_inv := fun p => by
          rcases p with ⟨i, a⟩
          refine Fin.cases ?_ ?_ i <;> simp }
    rw [← permanent_submatrix_equiv e (blockDiagProd f)]
    have hsub : (blockDiagProd f).submatrix e e =
        Matrix.fromBlocks (f 0) 0 0 (blockDiagProd (fun i : Fin k => f i.succ)) := by
      ext x y
      cases x with
      | inl a =>
        cases y with
        | inl b => simp [e, blockDiagProd]
        | inr q =>
          simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
            e, Equiv.coe_fn_mk, blockDiagProd]
          exact if_neg (Fin.succ_ne_zero q.1).symm
      | inr p =>
        cases y with
        | inl b =>
          simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
            e, Equiv.coe_fn_mk, blockDiagProd]
          exact if_neg (Fin.succ_ne_zero p.1)
        | inr q =>
          rcases p with ⟨i, a⟩
          rcases q with ⟨j, b⟩
          simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, e,
            Equiv.coe_fn_mk, blockDiagProd, Fin.succ_inj]
    rw [hsub, permanent_fromBlocks_zero, ih, Fin.prod_univ_succ]

/-! ### Edge Coefficients, Single-Entry Updates, and the Master Midpoint-Path Lemma -/

/-- Add `c` to entry `(u, v)` of matrix `A`. -/
def addEntry {V : Type*} [DecidableEq V] {R : Type*} [Add R]
    (A : Matrix V V R) (u v : V) (c : R) : Matrix V V R :=
  fun x y => if x = u ∧ y = v then A x y + c else A x y

/-- Replace entry `(u, v)` of matrix `A` with `w`. -/
def setEntry {V : Type*} [DecidableEq V] {R : Type*}
    (A : Matrix V V R) (u v : V) (w : R) : Matrix V V R :=
  fun x y => if x = u ∧ y = v then w else A x y

theorem addEntry_zero {V : Type*} [DecidableEq V] {R : Type*} [AddMonoid R]
    (A : Matrix V V R) (u v : V) : addEntry A u v 0 = A := by
  ext x y
  unfold addEntry
  split_ifs <;> simp

theorem addEntry_addEntry_same {V : Type*} [DecidableEq V] {R : Type*} [AddSemigroup R]
    (A : Matrix V V R) (u v : V) (c₁ c₂ : R) :
    addEntry (addEntry A u v c₁) u v c₂ = addEntry A u v (c₁ + c₂) := by
  ext x y
  unfold addEntry
  split_ifs <;> simp [add_assoc]

theorem setEntry_eq_addEntry_of_zero {V : Type*} [DecidableEq V] {R : Type*} [AddMonoid R]
    {A : Matrix V V R} {u v : V} (h0 : A u v = 0) (w : R) :
    setEntry A u v w = addEntry A u v w := by
  ext x y
  unfold setEntry addEntry
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    rw [h0, zero_add]
  · rfl

/-- The `(u, v)` edge cofactor (minor permanent) of `A`:
`edgeCoeff A u v = ∑_{σ : Perm V, σ u = v} ∏_{x ≠ u} A x (σ x)`. -/
def edgeCoeff {V : Type*} [DecidableEq V] [Fintype V] {R : Type*} [CommSemiring R]
    (A : Matrix V V R) (u v : V) : R :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm V => σ u = v),
    ∏ x ∈ Finset.univ.erase u, A x (σ x)

/-- `edgeCoeff A u v` equals the permanent of `A` with row `u` replaced by the standard basis
vector `Pi.single v 1`. -/
theorem permanent_updateRow_single {V : Type*} [DecidableEq V] [Fintype V]
    {R : Type*} [CommSemiring R] (A : Matrix V V R) (u v : V) :
    (A.updateRow u (Pi.single v 1)).permanent = edgeCoeff A u v := by
  rw [permanent_eq_sum_cycleCovers, edgeCoeff, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u), Matrix.updateRow_self]
  have hrest :
      ∏ x ∈ Finset.univ.erase u, A.updateRow u (Pi.single v 1) x (σ x) =
      ∏ x ∈ Finset.univ.erase u, A x (σ x) := by
    apply Finset.prod_congr rfl
    intro x hx
    exact congrFun (Matrix.updateRow_ne (Finset.ne_of_mem_erase hx)) (σ x)
  rw [hrest]
  by_cases h : σ u = v
  · rw [h, Pi.single_eq_same, one_mul, if_pos rfl]
  · rw [Pi.single_eq_of_ne h, zero_mul, if_neg h]

/-- Adding `c` to entry `(u, v)` increases `A.permanent` by `c * edgeCoeff A u v`. -/
theorem permanent_addEntry {V : Type*} [DecidableEq V] [Fintype V]
    {R : Type*} [CommSemiring R] (A : Matrix V V R) (u v : V) (c : R) :
    (addEntry A u v c).permanent = A.permanent + c * edgeCoeff A u v := by
  have hrow : addEntry A u v c = A.updateRow u (A u + Pi.single v c) := by
    ext x y
    by_cases hx : x = u
    · subst hx
      rw [Matrix.updateRow_self, Pi.add_apply]
      unfold addEntry
      by_cases hy : y = v
      · subst hy; simp
      · simp [hy]
    · rw [Matrix.updateRow_ne hx]
      simp [addEntry, hx]
  have hA : A.updateRow u (A u) = A := Matrix.updateRow_eq_self A u
  have hsmul : A.updateRow u (Pi.single v c) = A.updateRow u (c • Pi.single v (1 : R)) := by
    congr 1; ext y; by_cases hy : y = v <;> simp [hy]
  rw [hrow, permanent_updateRow_add, hA, hsmul, Matrix.permanent_updateRow_smul,
    permanent_updateRow_single]

/-- Adjoining a self-looped midpoint vertex `none` routing `(some u → none)` with weight `w₁`
and `(none → some v)` with weight `w₂` to `A : Matrix V V R`. -/
def addPath2 {V : Type*} [DecidableEq V] {R : Type*} [Zero R] [One R]
    (A : Matrix V V R) (u v : V) (w₁ w₂ : R) : Matrix (Option V) (Option V) R
  | some x, some y => A x y
  | some x, none => if x = u then w₁ else 0
  | none, some y => if y = v then w₂ else 0
  | none, none => 1

/-- **Master Midpoint-Path Addition Lemma**: adjoining a self-looped midpoint vertex with incoming
edge `(u, z)` of weight `w₁` and outgoing edge `(z, v)` of weight `w₂` adds `w₁ * w₂` to the
effective weight of edge `(u, v)`. Works uniformly for both `u ≠ v` and self-loops `u = v`. -/
theorem permanent_addPath2 {V : Type*} [DecidableEq V] [Fintype V]
    {R : Type*} [CommSemiring R] (A : Matrix V V R) (u v : V) (w₁ w₂ : R) :
    (addPath2 A u v w₁ w₂).permanent = (addEntry A u v (w₁ * w₂)).permanent := by
  rw [permanent_addEntry, permanent_eq_sum_cycleCovers]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun τ : Equiv.Perm (Option V) => τ none = none)]
  congr 1
  · -- Case 1: `τ none = none` corresponds bijectively to `σ : Equiv.Perm V`
    rw [permanent_eq_sum_cycleCovers]
    symm
    refine Finset.sum_bij
      (fun σ _ => Equiv.optionCongr σ)
      (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩) ?_ ?_ ?_
    · intro σ₁ _ σ₂ _ heq
      ext x
      have hx := Equiv.congr_fun heq (some x)
      exact Option.some.inj hx
    · intro τ hτ
      have hfix : τ none = none := (Finset.mem_filter.mp hτ).2
      let f : V → V := fun x =>
        match h : τ (some x) with
        | some y => y
        | none => False.elim (Option.some_ne_none x (τ.injective (h.trans hfix.symm)))
      have hf : ∀ x : V, τ (some x) = some (f x) := by
        intro x
        dsimp only [f]
        split
        · assumption
        · rename_i h
          exact False.elim (Option.some_ne_none x (τ.injective (h.trans hfix.symm)))
      have hf_inj : Function.Injective f := by
        intro x₁ x₂ heq
        exact Option.some.inj (τ.injective ((hf x₁).trans (by rw [heq, ← hf x₂])))
      let σ : Equiv.Perm V := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
      refine ⟨σ, Finset.mem_univ _, ?_⟩
      refine Equiv.ext fun x => ?_
      cases x with
      | none => exact hfix.symm
      | some a => exact (hf a).symm
    · intro σ _
      rw [Fintype.prod_option]
      change _ = 1 * _
      rw [one_mul]
      apply Finset.prod_congr rfl
      intro a _
      rfl
  · -- Case 2: `τ none ≠ none`; nonzero terms have `τ none = some v` and `τ (some u) = none`
    let good : Finset (Equiv.Perm (Option V)) :=
      Finset.univ.filter fun τ => τ none = some v ∧ τ (some u) = none
    have hsub :
        (∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Option V) => ¬ τ none = none),
          ∏ x : Option V, addPath2 A u v w₁ w₂ x (τ x)) =
        ∑ τ ∈ good, ∏ x : Option V, addPath2 A u v w₁ w₂ x (τ x) := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro τ hτ
        rw [Finset.mem_filter] at hτ ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [hτ.2.1]
        exact Option.some_ne_none v
      · intro τ hτ hnot
        have hne : τ none ≠ none := (Finset.mem_filter.mp hτ).2
        simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hnot
        by_cases hv : τ none = some v
        · have hu : τ (some u) ≠ none := hnot hv
          cases hpre : τ.symm none with
          | none =>
            have h1 : τ (τ.symm none) = none := Equiv.apply_symm_apply τ none
            rw [hpre] at h1
            exact (hne h1).elim
          | some x =>
            have hτx : τ (some x) = none := by
              have h1 := Equiv.apply_symm_apply τ none
              rw [hpre] at h1
              exact h1
            have hxu : x ≠ u := by
              intro rfl
              exact hu hτx
            refine Finset.prod_eq_zero (Finset.mem_univ (some x)) ?_
            rw [hτx]
            simp [addPath2, hxu]
        · cases hτn : τ none with
          | none => exact (hne hτn).elim
          | some y =>
            have hyv : y ≠ v := fun h => hv (by rw [hτn, h])
            refine Finset.prod_eq_zero (Finset.mem_univ none) ?_
            rw [hτn]
            simp [addPath2, hyv]
    rw [hsub, edgeCoeff, Finset.mul_sum]
    symm
    refine Finset.sum_bij
      (fun σ _ => (Equiv.optionCongr σ).trans (Equiv.swap none (some v)))
      ?_ ?_ ?_ ?_
    · intro σ hσ
      have hσu : σ u = v := (Finset.mem_filter.mp hσ).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · simp [Equiv.optionCongr_apply]
      · simp [Equiv.optionCongr_apply, hσu]
    · intro σ₁ _ σ₂ _ heq
      have hcancel : Equiv.optionCongr σ₁ = Equiv.optionCongr σ₂ :=
        Equiv.ext fun x => (Equiv.swap none (some v)).injective (Equiv.congr_fun heq x)
      ext a
      exact Option.some.inj (Equiv.congr_fun hcancel (some a))
    · intro τ hτ
      have hτ' := (Finset.mem_filter.mp hτ).2
      let τ' : Equiv.Perm (Option V) := τ.trans (Equiv.swap none (some v))
      have hτ'n : τ' none = none := by
        simp [τ', hτ'.1]
      have hτ'u : τ' (some u) = some v := by
        simp [τ', hτ'.2]
      let f : V → V := fun x =>
        match h : τ' (some x) with
        | some y => y
        | none => False.elim (Option.some_ne_none x (τ'.injective (h.trans hτ'n.symm)))
      have hf : ∀ x : V, τ' (some x) = some (f x) := by
        intro x
        dsimp only [f]
        split
        · assumption
        · rename_i h
          exact False.elim (Option.some_ne_none x (τ'.injective (h.trans hτ'n.symm)))
      have hf_inj : Function.Injective f := by
        intro x₁ x₂ heq
        exact Option.some.inj (τ'.injective ((hf x₁).trans (by rw [heq, ← hf x₂])))
      let σ : Equiv.Perm V := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
      have hσu : σ u = v := Option.some.inj ((hf u).symm.trans hτ'u)
      refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσu⟩, ?_⟩
      refine Equiv.ext fun x => ?_
      have hopt : Equiv.optionCongr σ x = τ' x := by
        cases x with
        | none => exact hτ'n.symm
        | some a => exact (hf a).symm
      change Equiv.swap none (some v) (Equiv.optionCongr σ x) = τ x
      rw [hopt]
      simp [τ']
    · intro σ hσ
      have hσu : σ u = v := (Finset.mem_filter.mp hσ).2
      rw [Fintype.prod_option, ← Finset.mul_prod_erase _ _ (Finset.mem_univ u)]
      have hnone : ((Equiv.optionCongr σ).trans (Equiv.swap none (some v))) none = some v := by
        simp [Equiv.optionCongr_apply]
      have hu : ((Equiv.optionCongr σ).trans (Equiv.swap none (some v))) (some u) = none := by
        simp [Equiv.optionCongr_apply, hσu]
      rw [hnone, hu]
      have h1 : addPath2 A u v w₁ w₂ none (some v) = w₂ := by simp [addPath2]
      have h2 : addPath2 A u v w₁ w₂ (some u) none = w₁ := by simp [addPath2]
      rw [h1, h2]
      have hrest :
          ∏ a ∈ Finset.univ.erase u,
            addPath2 A u v w₁ w₂ (some a)
              (((Equiv.optionCongr σ).trans (Equiv.swap none (some v))) (some a)) =
          ∏ a ∈ Finset.univ.erase u, A a (σ a) := by
        apply Finset.prod_congr rfl
        intro a ha
        have hau : a ≠ u := Finset.ne_of_mem_erase ha
        have hne : σ a ≠ v := fun h => hau (σ.injective (h.trans hσu.symm))
        have hstep :
            ((Equiv.optionCongr σ).trans (Equiv.swap none (some v))) (some a) = some (σ a) := by
          simp [Equiv.optionCongr_apply, Equiv.swap_apply_of_ne_of_ne, hne]
        rw [hstep]
        rfl
      rw [hrest]
      ring

/-- `Fin`-indexed version of `addPath2`, adjoining vertex `Fin.last n` to `A : Matrix (Fin n) (Fin n) R`. -/
def addPath2Fin {n : ℕ} {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin n) (Fin n) R) (u v : Fin n) (w₁ w₂ : R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  fun i j =>
    Fin.lastCases
      (Fin.lastCases 1 (fun y => if y = v then w₂ else 0) j)
      (fun x => Fin.lastCases (if x = u then w₁ else 0) (fun y => A x y) j)
      i

/-- `addPath2Fin` preserves the permanent in exact agreement with `addEntry A u v (w₁ * w₂)`. -/
theorem permanent_addPath2Fin {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (u v : Fin n) (w₁ w₂ : R) :
    (addPath2Fin A u v w₁ w₂).permanent = (addEntry A u v (w₁ * w₂)).permanent := by
  let e : Option (Fin n) ≃ Fin (n + 1) :=
    { toFun := fun o => o.elim (Fin.last n) Fin.castSucc
      invFun := Fin.lastCases none some
      left_inv := fun o => by cases o <;> simp
      right_inv := fun i => Fin.lastCases (by simp) (fun x => by simp) i }
  rw [← permanent_submatrix_equiv e (addPath2Fin A u v w₁ w₂)]
  have hsub : (addPath2Fin A u v w₁ w₂).submatrix e e = addPath2 A u v w₁ w₂ := by
    ext x y
    cases x with
    | none =>
      cases y with
      | none => simp [e, addPath2Fin, addPath2]
      | some b => simp [e, addPath2Fin, addPath2]
    | some a =>
      cases y with
      | none => simp [e, addPath2Fin, addPath2]
      | some b => simp [e, addPath2Fin, addPath2]
  rw [hsub, permanent_addPath2]

/-- `addPath2Fin` preserves `{0, 1}` entries when `A` is `{0, 1}` and `w₁, w₂ ∈ {0, 1}`. -/
theorem addPath2Fin_isZeroOne {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsZeroOneMatrix A) (u v : Fin n) {w₁ w₂ : ℕ}
    (hw₁ : w₁ = 0 ∨ w₁ = 1) (hw₂ : w₂ = 0 ∨ w₂ = 1) :
    IsZeroOneMatrix (addPath2Fin A u v w₁ w₂) := by
  intro i j
  refine Fin.lastCases ?_ ?_ i
  · refine Fin.lastCases ?_ ?_ j
    · simp [addPath2Fin]
    · intro y
      simp only [addPath2Fin, Fin.lastCases_last, Fin.lastCases_castSucc]
      split_ifs
      · exact hw₂
      · exact Or.inl rfl
  · intro x
    refine Fin.lastCases ?_ ?_ j
    · simp only [addPath2Fin, Fin.lastCases_castSucc, Fin.lastCases_last]
      split_ifs
      · exact hw₁
      · exact Or.inl rfl
    · intro y
      simp only [addPath2Fin, Fin.lastCases_castSucc]
      exact hA x y

/-- **Edge-Subdivision (Series Splitting) Lemma**: replacing an edge `(u, v)` of weight `w₁ * w₂`
by a 2-edge path `u → z → v` through a fresh self-looped vertex `z` of weights `(w₁, w₂)`
preserves `Matrix.permanent` exactly. -/
theorem permanent_edge_subdivide {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (u v : Fin n) (w₁ w₂ : R) (h : A u v = w₁ * w₂) :
    (addPath2Fin (setEntry A u v 0) u v w₁ w₂).permanent = A.permanent := by
  rw [permanent_addPath2Fin]
  congr 1
  ext x y
  unfold addEntry setEntry
  split_ifs with hxy
  · rcases hxy with ⟨rfl, rfl⟩
    rw [zero_add, h]
  · rfl

/-- **Parallel-Edge Splitting Lemma**: replacing an edge `(u, v)` of weight `w₁ + w₂` by two
parallel midpoint paths of weights `(w₁, 1)` and `(w₂, 1)` preserves `Matrix.permanent` exactly. -/
theorem permanent_parallel_edges {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (u v : Fin n) (w₁ w₂ : R) (h : A u v = w₁ + w₂) :
    (addPath2Fin (addPath2Fin (setEntry A u v 0) u v w₁ 1)
      u.castSucc v.castSucc w₂ 1).permanent = A.permanent := by
  rw [permanent_addPath2Fin, mul_one]
  have hcomm :
      addEntry (addPath2Fin (setEntry A u v 0) u v w₁ 1) u.castSucc v.castSucc w₂ =
      addPath2Fin (addEntry (setEntry A u v 0) u v w₂) u v w₁ 1 := by
    ext i j
    refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ j
    · simp [addEntry, addPath2Fin, (Fin.castSucc_ne_last u).symm]
    · intro y; simp [addEntry, addPath2Fin, (Fin.castSucc_ne_last u).symm]
    · intro x; simp [addEntry, addPath2Fin, (Fin.castSucc_ne_last v).symm]
    · intro x y
      simp only [addEntry, addPath2Fin, Fin.lastCases_castSucc, Fin.castSucc_inj]
  rw [hcomm, permanent_addPath2Fin, mul_one, addEntry_addEntry_same]
  congr 1
  ext x y
  unfold addEntry setEntry
  split_ifs with hxy
  · rcases hxy with ⟨rfl, rfl⟩
    rw [zero_add, add_comm, h]
  · rfl

/-! ### Binary-Power `{0, 1}` Edge Gadget (`addBinaryEdge`) -/

/-- Exact binary-decomposition `{0, 1}` edge gadget: adds any nonnegative integer weight
`w < 2 ^ (k + 1)` onto an edge `(u, v)` (where `A u v = 0`) using `2 * k` fresh vertices and
ONLY `{0, 1}` entries, preserving `Matrix.permanent` identically. -/
def addBinaryEdge : (k : ℕ) → {n : ℕ} →
    Matrix (Fin n) (Fin n) ℕ → Fin n → Fin n → ℕ →
    Matrix (Fin (n + 2 * k)) (Fin (n + 2 * k)) ℕ
  | 0, _, A, u, v, w => addEntry A u v w
  | k + 1, n, A, u, v, w =>
    let r := w % 2
    let q := w / 2
    let A₁ := addEntry A u v r
    let A₂ := addPath2Fin A₁ u v 1 0
    let A₃ := addPath2Fin A₂ u.castSucc (Fin.last n) 1 1
    let z : Fin (n + 2) := (Fin.last n).castSucc
    let v' : Fin (n + 2) := v.castSucc.castSucc
    let res := addBinaryEdge k A₃ z v' q
    res.submatrix (finCongr (by omega)) (finCongr (by omega))

/-- `addBinaryEdge k` preserves the permanent identically for EVERY `w : ℕ`. -/
theorem permanent_addBinaryEdge (k : ℕ) :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (u v : Fin n) (w : ℕ),
      (addBinaryEdge k A u v w).permanent = (addEntry A u v w).permanent := by
  induction k with
  | zero =>
    intro n A u v w
    rfl
  | succ k ih =>
    intro n A u v w
    unfold addBinaryEdge
    dsimp only
    rw [permanent_submatrix_equiv, ih]
    -- `addEntry A₃ z v' q = addPath2Fin (addEntry A₂ (Fin.last n) v.castSucc q) u.castSucc (Fin.last n) 1 1`
    have hstep1 :
        addEntry
          (addPath2Fin (addPath2Fin (addEntry A u v (w % 2)) u v 1 0) u.castSucc (Fin.last n) 1 1)
          (Fin.last n).castSucc v.castSucc.castSucc (w / 2) =
        addPath2Fin
          (addEntry (addPath2Fin (addEntry A u v (w % 2)) u v 1 0) (Fin.last n) v.castSucc (w / 2))
          u.castSucc (Fin.last n) 1 1 := by
      ext i j
      refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ j
      · simp [addEntry, addPath2Fin, (Fin.castSucc_ne_last _).symm]
      · intro y; simp [addEntry, addPath2Fin, (Fin.castSucc_ne_last _).symm]
      · intro x; simp [addEntry, addPath2Fin, (Fin.castSucc_ne_last _).symm]
      · intro x y
        simp only [addEntry, addPath2Fin, Fin.lastCases_castSucc, Fin.castSucc_inj]
    rw [hstep1, permanent_addPath2Fin, mul_one]
    -- Now eliminate the outer `Fin.last n` midpoint vertex with weights `(2, w / 2)`
    have hstep2 :
        addEntry
          (addEntry (addPath2Fin (addEntry A u v (w % 2)) u v 1 0) (Fin.last n) v.castSucc (w / 2))
          u.castSucc (Fin.last n) 1 =
        addPath2Fin (addEntry A u v (w % 2)) u v 2 (w / 2) := by
      ext i j
      refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ j
      · simp [addEntry, addPath2Fin, (Fin.castSucc_ne_last _).symm]
      · intro y
        simp only [addEntry, addPath2Fin, Fin.lastCases_last, Fin.lastCases_castSucc,
          (Fin.castSucc_ne_last _).symm, Fin.castSucc_inj, true_and, false_and, ite_false]
        split_ifs <;> omega
      · intro x
        simp only [addEntry, addPath2Fin, Fin.lastCases_castSucc, Fin.lastCases_last,
          Fin.castSucc_ne_last, Fin.castSucc_inj, and_true, false_and, ite_false]
        split_ifs <;> omega
      · intro x y
        simp only [addEntry, addPath2Fin, Fin.lastCases_castSucc, Fin.castSucc_ne_last,
          and_false, false_and, ite_false]
    rw [hstep2, permanent_addPath2Fin, addEntry_addEntry_same]
    have hw : w % 2 + 2 * (w / 2) = w := by omega
    rw [hw]

/-- `addBinaryEdge k` produces a `{0, 1}` matrix whenever `A` is `{0, 1}`, `A u v = 0`, and
`w < 2 ^ (k + 1)`. -/
theorem addBinaryEdge_isZeroOne (k : ℕ) :
    ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} {u v : Fin n} {w : ℕ},
      IsZeroOneMatrix A → A u v = 0 → w < 2 ^ (k + 1) →
      IsZeroOneMatrix (addBinaryEdge k A u v w) := by
  induction k with
  | zero =>
    intro n A u v w hA huv hw i j
    unfold addBinaryEdge addEntry
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      rw [huv, zero_add]
      omega
    · exact hA i j
  | succ k ih =>
    intro n A u v w hA huv hw
    unfold addBinaryEdge
    dsimp only
    have hr : w % 2 = 0 ∨ w % 2 = 1 := by omega
    have hA1 : IsZeroOneMatrix (addEntry A u v (w % 2)) := by
      intro i j
      unfold addEntry
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩
        rw [huv, zero_add]
        exact hr
      · exact hA i j
    have hA2 : IsZeroOneMatrix (addPath2Fin (addEntry A u v (w % 2)) u v 1 0) :=
      addPath2Fin_isZeroOne hA1 u v (Or.inr rfl) (Or.inl rfl)
    have hA3 : IsZeroOneMatrix
        (addPath2Fin (addPath2Fin (addEntry A u v (w % 2)) u v 1 0) u.castSucc (Fin.last n) 1 1) :=
      addPath2Fin_isZeroOne hA2 u.castSucc (Fin.last n) (Or.inr rfl) (Or.inr rfl)
    have hzero :
        addPath2Fin (addPath2Fin (addEntry A u v (w % 2)) u v 1 0) u.castSucc (Fin.last n) 1 1
          (Fin.last n).castSucc v.castSucc.castSucc = 0 := by
      simp [addPath2Fin]
    have hq : w / 2 < 2 ^ (k + 1) := by
      have hpow : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by rw [pow_succ, mul_comm]
      omega
    have hres := ih hA3 hzero hq
    intro i j
    exact hres _ _

/-!
## Section 3: Valiant's Concrete Gadgets & Exact Master Identity (`#3SAT → ℤ-Permanent`)
-/

/-! ### Valiant's `4 × 4` Integer XOR Gadget (Ben-Dor–Halevi 1993 / Arora–Barak §17.3) -/

/-- Valiant / Ben-Dor–Halevi `4 × 4` integer XOR gadget matrix over `ℤ` with entries in
`{-1, 0, 1, 2, 3}`:
```
    [ 0  1 -1 -1 ]
    [ 1 -1  1  1 ]
X = [ 0  1  1  2 ]
    [ 0  1  3  0 ]
```
External ports are vertices `0` and `3`. -/
def valiantXorMatrix : Matrix (Fin 4) (Fin 4) ℤ
  | 0, 0 => 0  | 0, 1 => 1  | 0, 2 => -1 | 0, 3 => -1
  | 1, 0 => 1  | 1, 1 => -1 | 1, 2 => 1  | 1, 3 => 1
  | 2, 0 => 0  | 2, 1 => 1  | 2, 2 => 1  | 2, 3 => 2
  | 3, 0 => 0  | 3, 1 => 1  | 3, 2 => 3  | 3, 3 => 0

/-- Every entry of `valiantXorMatrix` lies in `[-1, 3]`. -/
theorem valiantXorMatrix_bounds (i j : Fin 4) :
    -1 ≤ valiantXorMatrix i j ∧ valiantXorMatrix i j ≤ 3 := by
  fin_cases i <;> fin_cases j <;> decide

/-- Uncoupled XOR gadget permanent is `0` (neither edge traversing). -/
theorem valiantXorMatrix_permanent : valiantXorMatrix.permanent = 0 := by
  decide

/-- Crossed port minor `(0, 0)` of `valiantXorMatrix` has permanent `0`. -/
theorem valiantXorMatrix_minor_0_0 :
    (valiantXorMatrix.submatrix (0 : Fin 4).succAbove (0 : Fin 4).succAbove).permanent = 0 := by
  decide

/-- Valid traversal minor `(0, 3)` (edge 2 entering port `3`, leaving port `0`) has permanent `4`. -/
theorem valiantXorMatrix_minor_0_3 :
    (valiantXorMatrix.submatrix (0 : Fin 4).succAbove (3 : Fin 4).succAbove).permanent = 4 := by
  decide

/-- Valid traversal minor `(3, 0)` (edge 1 entering port `0`, leaving port `3`) has permanent `4`. -/
theorem valiantXorMatrix_minor_3_0 :
    (valiantXorMatrix.submatrix (3 : Fin 4).succAbove (0 : Fin 4).succAbove).permanent = 4 := by
  decide

/-- Crossed port minor `(3, 3)` of `valiantXorMatrix` has permanent `0`. -/
theorem valiantXorMatrix_minor_3_3 :
    (valiantXorMatrix.submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove).permanent = 0 := by
  decide

/-- Internal `2 × 2` core `{1, 2} × {1, 2}` (both edges traversing) has permanent `0`. -/
theorem valiantXorMatrix_core_permanent :
    (valiantXorMatrix.submatrix
      (fun k : Fin 2 => if k = 0 then (1 : Fin 4) else 2)
      (fun k : Fin 2 => if k = 0 then (1 : Fin 4) else 2)).permanent = 0 := by
  decide

/-- Auxiliary matrix with a single cross-edge entry `(inl u, inr j₀) = 1` and exit
`(inr i₀, inl v) = 1`, zeroing row `i₀` and column `j₀` inside the `Fin 4` block. -/
def crossRank1 {V : Type*} [DecidableEq V] {R : Type*} [Zero R] [One R]
    (A : Matrix V V R) (B : Matrix (Fin 4) (Fin 4) R) (u v : V) (i₀ j₀ : Fin 4) :
    Matrix (V ⊕ Fin 4) (V ⊕ Fin 4) R
  | Sum.inl x, Sum.inl y => A x y
  | Sum.inl x, Sum.inr j => if x = u ∧ j = j₀ then 1 else 0
  | Sum.inr i, Sum.inl y => if i = i₀ ∧ y = v then 1 else 0
  | Sum.inr i, Sum.inr j => if i = i₀ ∨ j = j₀ then 0 else B i j

/-- Auxiliary `4 × 4` block obtained from `B` after swapping column `j₀` to `i₀` and replacing
row `i₀` by `Pi.single i₀ 1` and column `i₀` by `Pi.single i₀ 1`. -/
def minorBlock4 {R : Type*} [Zero R] [One R]
    (B : Matrix (Fin 4) (Fin 4) R) (i₀ j₀ : Fin 4) : Matrix (Fin 4) (Fin 4) R :=
  fun i j =>
    if i = i₀ then (if j = i₀ then 1 else 0)
    else if j = i₀ then 0
    else B i (Equiv.swap j₀ i₀ j)

/-- **Cross-Block Rank-1 Factorization Lemma**:
`(crossRank1 A B u v i₀ j₀).permanent = (A.updateRow u (Pi.single v 1)).permanent * (minorBlock4 B i₀ j₀).permanent`. -/
theorem permanent_crossRank1 {V : Type*} [DecidableEq V] [Fintype V]
    {R : Type*} [CommSemiring R]
    (A : Matrix V V R) (B : Matrix (Fin 4) (Fin 4) R) (u v : V) (i₀ j₀ : Fin 4) :
    (crossRank1 A B u v i₀ j₀).permanent =
      (A.updateRow u (Pi.single v 1)).permanent * (minorBlock4 B i₀ j₀).permanent := by
  let rPerm : Equiv.Perm (V ⊕ Fin 4) := Equiv.swap (Sum.inl u) (Sum.inr i₀)
  let cPerm : Equiv.Perm (V ⊕ Fin 4) := Equiv.swap (Sum.inr j₀) (Sum.inr i₀)
  rw [← Matrix.permanent_permute_cols rPerm (crossRank1 A B u v i₀ j₀),
      ← Matrix.permanent_permute_rows cPerm ((crossRank1 A B u v i₀ j₀).submatrix rPerm id)]
  let D : Matrix (Fin 4) V R := fun i y => if i = i₀ then A u y else 0
  have hsub :
      ((crossRank1 A B u v i₀ j₀).submatrix rPerm id).submatrix id cPerm =
      Matrix.fromBlocks (A.updateRow u (Pi.single v 1)) 0 D (minorBlock4 B i₀ j₀) := by
    ext x y
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        simp only [Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₁₁, rPerm, cPerm]
        have hc : Equiv.swap (Sum.inr j₀) (Sum.inr i₀) (Sum.inl b) = Sum.inl b :=
          Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr
        rw [hc]
        by_cases ha : a = u
        · subst ha
          rw [Equiv.swap_apply_left, Matrix.updateRow_self]
          by_cases hb : b = v
          · subst hb; simp [crossRank1]
          · simp [crossRank1, hb]
        · rw [Equiv.swap_apply_of_ne_of_ne (fun h => ha (Sum.inl.inj h)) Sum.inl_ne_inr,
            Matrix.updateRow_ne ha]
          rfl
      | inr j =>
        simp only [Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
          rPerm, cPerm]
        have hc : Equiv.swap (Sum.inr j₀ : V ⊕ Fin 4) (Sum.inr i₀) (Sum.inr j) =
            Sum.inr (Equiv.swap j₀ i₀ j) := by
          by_cases h1 : j = j₀
          · subst h1; rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
          · by_cases h2 : j = i₀
            · subst h2; rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
            · rw [Equiv.swap_apply_of_ne_of_ne (fun h => h1 (Sum.inr.inj h)) (fun h => h2 (Sum.inr.inj h)),
                Equiv.swap_apply_of_ne_of_ne h1 h2]
        rw [hc]
        by_cases ha : a = u
        · subst ha
          rw [Equiv.swap_apply_left]
          simp [crossRank1]
        · rw [Equiv.swap_apply_of_ne_of_ne (fun h => ha (Sum.inl.inj h)) Sum.inl_ne_inr]
          simp [crossRank1, ha]
    | inr i =>
      cases y with
      | inl b =>
        simp only [Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₂₁, rPerm, cPerm]
        dsimp only [D]
        have hc : Equiv.swap (Sum.inr j₀ : V ⊕ Fin 4) (Sum.inr i₀) (Sum.inl b) = Sum.inl b :=
          Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr
        rw [hc]
        by_cases hi : i = i₀
        · subst hi
          rw [Equiv.swap_apply_right]
          simp [crossRank1]
        · rw [Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (fun h => hi (Sum.inr.inj h))]
          simp [crossRank1, hi]
      | inr j =>
        simp only [Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₂₂, rPerm, cPerm,
          minorBlock4]
        have hc : Equiv.swap (Sum.inr j₀ : V ⊕ Fin 4) (Sum.inr i₀) (Sum.inr j) =
            Sum.inr (Equiv.swap j₀ i₀ j) := by
          by_cases h1 : j = j₀
          · subst h1; rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
          · by_cases h2 : j = i₀
            · subst h2; rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
            · rw [Equiv.swap_apply_of_ne_of_ne (fun h => h1 (Sum.inr.inj h)) (fun h => h2 (Sum.inr.inj h)),
                Equiv.swap_apply_of_ne_of_ne h1 h2]
        rw [hc]
        have hsw : Equiv.swap j₀ i₀ j = j₀ ↔ j = i₀ := by
          constructor
          · intro h; have := (Equiv.swap j₀ i₀).injective (h.trans (Equiv.swap_apply_right j₀ i₀).symm); exact this
          · intro h; rw [h]; exact Equiv.swap_apply_right j₀ i₀
        by_cases hi : i = i₀
        · subst hi
          rw [Equiv.swap_apply_right]
          simp [crossRank1, hsw]
        · rw [Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (fun h => hi (Sum.inr.inj h))]
          simp [crossRank1, hi, hsw]
  rw [hsub, permanent_fromBlocks_zero_right]

/-- Kernel-verified values of `minorBlock4 valiantXorMatrix` on all four port pairs. -/
theorem minorBlock4_xor_0_0 : (minorBlock4 valiantXorMatrix 0 0).permanent = 0 := by decide
theorem minorBlock4_xor_0_3 : (minorBlock4 valiantXorMatrix 0 3).permanent = 4 := by decide
theorem minorBlock4_xor_3_0 : (minorBlock4 valiantXorMatrix 3 0).permanent = 4 := by decide
theorem minorBlock4_xor_3_3 : (minorBlock4 valiantXorMatrix 3 3).permanent = 0 := by decide

/-- Coupling two directed edges `(u₁, v₁)` and `(u₂, v₂)` of a weighted digraph `A : Matrix V V ℤ`
via Valiant's `4 × 4` XOR gadget:
- edge 1 enters port `0` (`u₁ → inr 0`, weight `1`) and exits port `3` (`inr 3 → v₁`, weight `1`),
- edge 2 enters port `3` (`u₂ → inr 3`, weight `1`) and exits port `0` (`inr 0 → v₂`, weight `1`). -/
def xorCoupled {V : Type*} [DecidableEq V]
    (A : Matrix V V ℤ) (u₁ v₁ u₂ v₂ : V) : Matrix (V ⊕ Fin 4) (V ⊕ Fin 4) ℤ
  | Sum.inl x, Sum.inl y => A x y
  | Sum.inl x, Sum.inr j =>
      (if x = u₁ ∧ j = 0 then 1 else 0) + (if x = u₂ ∧ j = 3 then 1 else 0)
  | Sum.inr i, Sum.inl y =>
      (if i = 3 ∧ y = v₁ then 1 else 0) + (if i = 0 ∧ y = v₂ then 1 else 0)
  | Sum.inr i, Sum.inr j => valiantXorMatrix i j

/-- **Exact Single-Step XOR Coupling Theorem**:
For ANY matrix `A : Matrix V V ℤ` and ANY vertices `u₁, v₁, u₂, v₂ : V`,
`(xorCoupled A u₁ v₁ u₂ v₂).permanent = 4 * ((A.updateRow u₁ (Pi.single v₁ 1)).permanent + (A.updateRow u₂ (Pi.single v₂ 1)).permanent)`. -/
theorem permanent_xorCoupled {V : Type*} [DecidableEq V] [Fintype V]
    (A : Matrix V V ℤ) (u₁ v₁ u₂ v₂ : V) :
    (xorCoupled A u₁ v₁ u₂ v₂).permanent =
      4 * ((A.updateRow u₁ (Pi.single v₁ 1)).permanent +
           (A.updateRow u₂ (Pi.single v₂ 1)).permanent) := by
  have hpig_rows : ∀ (K : Matrix (V ⊕ Fin 4) (V ⊕ Fin 4) ℤ) (S T : Finset (Fin 4)),
      T.card < S.card →
      (∀ i ∈ S, ∀ y : V, K (Sum.inr i) (Sum.inl y) = 0) →
      (∀ i ∈ S, ∀ j ∉ T, K (Sum.inr i) (Sum.inr j) = 0) →
      K.permanent = 0 := by
    intro K S T hcard hV hF
    refine permanent_eq_zero_of_row_support_lt K (S.image Sum.inr) (T.image Sum.inr)
      (by rw [Finset.card_image_of_injective _ Sum.inr_injective,
              Finset.card_image_of_injective _ Sum.inr_injective]; exact hcard) ?_
    intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨i, hiS, rfl⟩
    cases y with
    | inl b => exact hV i hiS b
    | inr j =>
      have hjT : j ∉ T := fun h => hy (Finset.mem_image_of_mem Sum.inr h)
      exact hF i hiS j hjT
  have hpig_cols : ∀ (K : Matrix (V ⊕ Fin 4) (V ⊕ Fin 4) ℤ) (S T : Finset (Fin 4)),
      T.card < S.card →
      (∀ j ∈ S, ∀ x : V, K (Sum.inl x) (Sum.inr j) = 0) →
      (∀ j ∈ S, ∀ i ∉ T, K (Sum.inr i) (Sum.inr j) = 0) →
      K.permanent = 0 := by
    intro K S T hcard hV hF
    rw [← Matrix.permanent_transpose]
    exact hpig_rows Kᵀ S T hcard hV hF
  let colEx0 : V ⊕ Fin 4 → ℤ := fun x => match x with | Sum.inl a => if a = u₁ then 1 else 0 | Sum.inr _ => 0
  let colEx3 : V ⊕ Fin 4 → ℤ := fun x => match x with | Sum.inl a => if a = u₂ then 1 else 0 | Sum.inr _ => 0
  let rowIn0 : V ⊕ Fin 4 → ℤ := fun y => match y with | Sum.inl _ => 0 | Sum.inr j => valiantXorMatrix 0 j
  let rowEx0 : V ⊕ Fin 4 → ℤ := Pi.single (Sum.inl v₂) 1
  let rowIn3 : V ⊕ Fin 4 → ℤ := fun y => match y with | Sum.inl _ => 0 | Sum.inr j => valiantXorMatrix 3 j
  let rowEx3 : V ⊕ Fin 4 → ℤ := Pi.single (Sum.inl v₁) 1
  let M : Matrix (V ⊕ Fin 4) (V ⊕ Fin 4) ℤ := xorCoupled A u₁ v₁ u₂ v₂
  change M.permanent = _
  have hM_row0 : M = M.updateRow (Sum.inr 0) (rowIn0 + rowEx0) := by
    ext x y
    by_cases hx : x = Sum.inr 0
    · subst hx
      rw [Matrix.updateRow_self, Pi.add_apply]
      cases y with
      | inl b => by_cases hb : b = v₂ <;> simp [M, xorCoupled, rowIn0, rowEx0, hb]
      | inr j => simp [M, xorCoupled, rowIn0, rowEx0]
    · rw [Matrix.updateRow_ne hx]
  have hsplit3 : ∀ (r0 : V ⊕ Fin 4 → ℤ),
      M.updateRow (Sum.inr 0) r0 =
      (M.updateRow (Sum.inr 0) r0).updateRow (Sum.inr 3) (rowIn3 + rowEx3) := by
    intro r0
    ext x y
    by_cases hx : x = Sum.inr 3
    · subst hx
      rw [Matrix.updateRow_self, Pi.add_apply, Matrix.updateRow_ne (Sum.inr_injective.ne (by decide))]
      cases y with
      | inl b => by_cases hb : b = v₁ <;> simp [M, xorCoupled, rowIn3, rowEx3, hb]
      | inr j => simp [M, xorCoupled, rowIn3, rowEx3]
    · rw [Matrix.updateRow_ne hx]
  rw [hM_row0, permanent_updateRow_add,
      hsplit3 rowIn0, permanent_updateRow_add,
      hsplit3 rowEx0, permanent_updateRow_add]
  clear hM_row0 hsplit3
  have hT1 :
      (((M.updateRow (Sum.inr 0) rowIn0).updateRow (Sum.inr 3) rowIn3).permanent) = 0 := by
    let C : Matrix V (Fin 4) ℤ :=
      fun x j => (if x = u₁ ∧ j = 0 then 1 else 0) + (if x = u₂ ∧ j = 3 then 1 else 0)
    have heq :
        (M.updateRow (Sum.inr 0) rowIn0).updateRow (Sum.inr 3) rowIn3 =
        Matrix.fromBlocks A C 0 valiantXorMatrix := by
      ext x y
      cases x with
      | inl a =>
        rw [Matrix.updateRow_ne Sum.inl_ne_inr, Matrix.updateRow_ne Sum.inl_ne_inr]
        cases y <;> rfl
      | inr i =>
        fin_cases i <;> cases y <;> simp [M, xorCoupled, rowIn0, rowIn3]
    rw [heq, permanent_fromBlocks_zero_left, valiantXorMatrix_permanent, mul_zero]
  have hcol_split : ∀ (N : Matrix (V ⊕ Fin 4) (V ⊕ Fin 4) ℤ) (c0_in c3_in : V ⊕ Fin 4 → ℤ),
      (∀ x, N x (Sum.inr 0) = c0_in x + colEx0 x) →
      (∀ x, N x (Sum.inr 3) = c3_in x + colEx3 x) →
      N.permanent =
        ((N.updateCol (Sum.inr 0) c0_in).updateCol (Sum.inr 3) c3_in).permanent +
        ((N.updateCol (Sum.inr 0) c0_in).updateCol (Sum.inr 3) colEx3).permanent +
        ((N.updateCol (Sum.inr 0) colEx0).updateCol (Sum.inr 3) c3_in).permanent +
        ((N.updateCol (Sum.inr 0) colEx0).updateCol (Sum.inr 3) colEx3).permanent := by
    intro N c0_in c3_in h0 h3
    have hN0 : N = N.updateCol (Sum.inr 0) (c0_in + colEx0) := by
      ext x y
      by_cases hy : y = Sum.inr 0
      · subst hy; rw [Matrix.updateCol_self, Pi.add_apply]; exact h0 x
      · rw [Matrix.updateCol_ne hy]
    have hN3 : ∀ (f : V ⊕ Fin 4 → ℤ),
        N.updateCol (Sum.inr 0) f =
        (N.updateCol (Sum.inr 0) f).updateCol (Sum.inr 3) (c3_in + colEx3) := by
      intro f
      ext x y
      by_cases hy : y = Sum.inr 3
      · subst hy
        rw [Matrix.updateCol_self, Pi.add_apply, Matrix.updateCol_ne (Sum.inr_injective.ne (by decide))]
        exact h3 x
      · rw [Matrix.updateCol_ne hy]
    conv_lhs => rw [hN0]
    rw [permanent_updateCol_add]
    conv_lhs =>
      arg 1
      rw [hN3 c0_in]
    rw [permanent_updateCol_add]
    conv_lhs =>
      arg 2
      rw [hN3 colEx0]
    rw [permanent_updateCol_add]
    ring
  -- Term 2: (rowIn0, rowEx3) = 4 * edgeCoeff A u₁ v₁
  have hT2 :
      (((M.updateRow (Sum.inr 0) rowIn0).updateRow (Sum.inr 3) rowEx3).permanent) =
      4 * (A.updateRow u₁ (Pi.single v₁ 1)).permanent := by
    let N := (M.updateRow (Sum.inr 0) rowIn0).updateRow (Sum.inr 3) rowEx3
    let c0 : V ⊕ Fin 4 → ℤ := fun x => match x with
      | Sum.inl _ => 0
      | Sum.inr i => if i = 3 then 0 else valiantXorMatrix i 0
    let c3 : V ⊕ Fin 4 → ℤ := fun x => match x with
      | Sum.inl _ => 0
      | Sum.inr i => if i = 3 then 0 else valiantXorMatrix i 3
    have h0 : ∀ x, N x (Sum.inr 0) = c0 x + colEx0 x := by
      intro x; cases x with
      | inl a => by_cases ha : a = u₁ <;> simp [N, M, xorCoupled, c0, colEx0, ha]
      | inr i => fin_cases i <;> simp [N, M, xorCoupled, rowIn0, rowEx3, c0, colEx0]
    have h3 : ∀ x, N x (Sum.inr 3) = c3 x + colEx3 x := by
      intro x; cases x with
      | inl a => by_cases ha : a = u₂ <;> simp [N, M, xorCoupled, c3, colEx3, ha]
      | inr i => fin_cases i <;> simp [N, M, xorCoupled, rowIn0, rowEx3, c3, colEx3]
    change N.permanent = _
    rw [hcol_split N c0 c3 h0 h3]
    have h2_00 : ((N.updateCol (Sum.inr 0) c0).updateCol (Sum.inr 3) c3).permanent = 0 := by
      refine hpig_cols _ ({0, 1, 2, 3}) ({0, 1, 2}) (by decide) ?_ ?_
      · intro j _ x
        fin_cases j <;> simp [N, M, xorCoupled, c0, c3]
      · intro j _ i hi
        have hi3 : i = 3 := by fin_cases i <;> simp at hi ⊢
        subst hi3
        fin_cases j <;> simp [N, rowEx3, c0, c3]
    have h2_11 : ((N.updateCol (Sum.inr 0) colEx0).updateCol (Sum.inr 3) colEx3).permanent = 0 := by
      refine hpig_rows _ ({0, 1, 2}) ({1, 2}) (by decide) ?_ ?_
      · intro i hi y
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> simp [N, M, xorCoupled, rowIn0]
      · intro i _ j hj
        have hj03 : j = 0 ∨ j = 3 := by fin_cases j <;> simp at hj ⊢
        rcases hj03 with rfl | rfl <;> simp [colEx0, colEx3]
    have h2_01 : ((N.updateCol (Sum.inr 0) c0).updateCol (Sum.inr 3) colEx3).permanent = 0 := by
      have heq :
          (N.updateCol (Sum.inr 0) c0).updateCol (Sum.inr 3) colEx3 =
          crossRank1 A valiantXorMatrix u₂ v₁ 3 3 := by
        ext x y
        cases x with
        | inl a =>
          cases y with
          | inl b => simp [N, M, xorCoupled, crossRank1]
          | inr j =>
            fin_cases j <;> by_cases ha : a = u₂ <;>
              simp [N, M, xorCoupled, c0, colEx3, crossRank1, ha]
        | inr i =>
          cases y with
          | inl b =>
            fin_cases i <;> by_cases hb : b = v₁ <;>
              simp [N, M, xorCoupled, rowIn0, rowEx3, crossRank1, hb]
          | inr j =>
            fin_cases i <;> fin_cases j <;>
              simp [N, M, xorCoupled, rowIn0, rowEx3, c0, colEx3, crossRank1]
      rw [heq, permanent_crossRank1, minorBlock4_xor_3_3, mul_zero]
    have h2_10 : ((N.updateCol (Sum.inr 0) colEx0).updateCol (Sum.inr 3) c3).permanent =
        4 * (A.updateRow u₁ (Pi.single v₁ 1)).permanent := by
      have heq :
          (N.updateCol (Sum.inr 0) colEx0).updateCol (Sum.inr 3) c3 =
          crossRank1 A valiantXorMatrix u₁ v₁ 3 0 := by
        ext x y
        cases x with
        | inl a =>
          cases y with
          | inl b => simp [N, M, xorCoupled, crossRank1]
          | inr j =>
            fin_cases j <;> by_cases ha : a = u₁ <;>
              simp [N, M, xorCoupled, colEx0, c3, crossRank1, ha]
        | inr i =>
          cases y with
          | inl b =>
            fin_cases i <;> by_cases hb : b = v₁ <;>
              simp [N, M, xorCoupled, rowIn0, rowEx3, crossRank1, hb]
          | inr j =>
            fin_cases i <;> fin_cases j <;>
              simp [N, M, xorCoupled, rowIn0, rowEx3, colEx0, c3, crossRank1]
      rw [heq, permanent_crossRank1, minorBlock4_xor_3_0, mul_comm]
    rw [h2_00, h2_01, h2_10, h2_11]
    ring
  -- Term 3: (rowEx0, rowIn3) = 4 * edgeCoeff A u₂ v₂
  have hT3 :
      (((M.updateRow (Sum.inr 0) rowEx0).updateRow (Sum.inr 3) rowIn3).permanent) =
      4 * (A.updateRow u₂ (Pi.single v₂ 1)).permanent := by
    let N := (M.updateRow (Sum.inr 0) rowEx0).updateRow (Sum.inr 3) rowIn3
    let c0 : V ⊕ Fin 4 → ℤ := fun x => match x with
      | Sum.inl _ => 0
      | Sum.inr i => if i = 0 then 0 else valiantXorMatrix i 0
    let c3 : V ⊕ Fin 4 → ℤ := fun x => match x with
      | Sum.inl _ => 0
      | Sum.inr i => if i = 0 then 0 else valiantXorMatrix i 3
    have h0 : ∀ x, N x (Sum.inr 0) = c0 x + colEx0 x := by
      intro x; cases x with
      | inl a => by_cases ha : a = u₁ <;> simp [N, M, xorCoupled, c0, colEx0, ha]
      | inr i => fin_cases i <;> simp [N, M, xorCoupled, rowEx0, rowIn3, c0, colEx0]
    have h3 : ∀ x, N x (Sum.inr 3) = c3 x + colEx3 x := by
      intro x; cases x with
      | inl a => by_cases ha : a = u₂ <;> simp [N, M, xorCoupled, c3, colEx3, ha]
      | inr i => fin_cases i <;> simp [N, M, xorCoupled, rowEx0, rowIn3, c3, colEx3]
    change N.permanent = _
    rw [hcol_split N c0 c3 h0 h3]
    have h3_00 : ((N.updateCol (Sum.inr 0) c0).updateCol (Sum.inr 3) c3).permanent = 0 := by
      refine hpig_cols _ ({0, 1, 2, 3}) ({1, 2, 3}) (by decide) ?_ ?_
      · intro j _ x
        fin_cases j <;> simp [N, M, xorCoupled, c0, c3]
      · intro j _ i hi
        have hi0 : i = 0 := by fin_cases i <;> simp at hi ⊢
        subst hi0
        fin_cases j <;> simp [N, rowEx0, c0, c3]
    have h3_11 : ((N.updateCol (Sum.inr 0) colEx0).updateCol (Sum.inr 3) colEx3).permanent = 0 := by
      refine hpig_rows _ ({1, 2, 3}) ({1, 2}) (by decide) ?_ ?_
      · intro i hi y
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> simp [N, M, xorCoupled, rowIn3]
      · intro i _ j hj
        have hj03 : j = 0 ∨ j = 3 := by fin_cases j <;> simp at hj ⊢
        rcases hj03 with rfl | rfl <;> simp [colEx0, colEx3]
    have h3_10 : ((N.updateCol (Sum.inr 0) colEx0).updateCol (Sum.inr 3) c3).permanent = 0 := by
      have heq :
          (N.updateCol (Sum.inr 0) colEx0).updateCol (Sum.inr 3) c3 =
          crossRank1 A valiantXorMatrix u₁ v₂ 0 0 := by
        ext x y
        cases x with
        | inl a =>
          cases y with
          | inl b => simp [N, M, xorCoupled, crossRank1]
          | inr j =>
            fin_cases j <;> by_cases ha : a = u₁ <;>
              simp [N, M, xorCoupled, colEx0, c3, crossRank1, ha]
        | inr i =>
          cases y with
          | inl b =>
            fin_cases i <;> by_cases hb : b = v₂ <;>
              simp [N, M, xorCoupled, rowEx0, rowIn3, crossRank1, hb]
          | inr j =>
            fin_cases i <;> fin_cases j <;>
              simp [N, M, xorCoupled, rowEx0, rowIn3, colEx0, c3, crossRank1]
      rw [heq, permanent_crossRank1, minorBlock4_xor_0_0, mul_zero]
    have h3_01 : ((N.updateCol (Sum.inr 0) c0).updateCol (Sum.inr 3) colEx3).permanent =
        4 * (A.updateRow u₂ (Pi.single v₂ 1)).permanent := by
      have heq :
          (N.updateCol (Sum.inr 0) c0).updateCol (Sum.inr 3) colEx3 =
          crossRank1 A valiantXorMatrix u₂ v₂ 0 3 := by
        ext x y
        cases x with
        | inl a =>
          cases y with
          | inl b => simp [N, M, xorCoupled, crossRank1]
          | inr j =>
            fin_cases j <;> by_cases ha : a = u₂ <;>
              simp [N, M, xorCoupled, c0, colEx3, crossRank1, ha]
        | inr i =>
          cases y with
          | inl b =>
            fin_cases i <;> by_cases hb : b = v₂ <;>
              simp [N, M, xorCoupled, rowEx0, rowIn3, crossRank1, hb]
          | inr j =>
            fin_cases i <;> fin_cases j <;>
              simp [N, M, xorCoupled, rowEx0, rowIn3, c0, colEx3, crossRank1]
      rw [heq, permanent_crossRank1, minorBlock4_xor_0_3, mul_comm]
    rw [h3_00, h3_01, h3_10, h3_11]
    ring
  -- Term 4: (rowEx0, rowEx3) = 0
  have hT4 :
      (((M.updateRow (Sum.inr 0) rowEx0).updateRow (Sum.inr 3) rowEx3).permanent) = 0 := by
    let N := (M.updateRow (Sum.inr 0) rowEx0).updateRow (Sum.inr 3) rowEx3
    let c0 : V ⊕ Fin 4 → ℤ := fun x => match x with
      | Sum.inl _ => 0
      | Sum.inr i => if i = 0 ∨ i = 3 then 0 else valiantXorMatrix i 0
    let c3 : V ⊕ Fin 4 → ℤ := fun x => match x with
      | Sum.inl _ => 0
      | Sum.inr i => if i = 0 ∨ i = 3 then 0 else valiantXorMatrix i 3
    have h0 : ∀ x, N x (Sum.inr 0) = c0 x + colEx0 x := by
      intro x; cases x with
      | inl a => by_cases ha : a = u₁ <;> simp [N, M, xorCoupled, c0, colEx0, ha]
      | inr i => fin_cases i <;> simp [N, M, xorCoupled, rowEx0, rowEx3, c0, colEx0]
    have h3 : ∀ x, N x (Sum.inr 3) = c3 x + colEx3 x := by
      intro x; cases x with
      | inl a => by_cases ha : a = u₂ <;> simp [N, M, xorCoupled, c3, colEx3, ha]
      | inr i => fin_cases i <;> simp [N, M, xorCoupled, rowEx0, rowEx3, c3, colEx3]
    change N.permanent = 0
    rw [hcol_split N c0 c3 h0 h3]
    have h4_00 : ((N.updateCol (Sum.inr 0) c0).updateCol (Sum.inr 3) c3).permanent = 0 := by
      refine hpig_cols _ ({0, 1, 2, 3}) ({1, 2}) (by decide) ?_ ?_
      · intro j _ x
        fin_cases j <;> simp [N, M, xorCoupled, c0, c3]
      · intro j _ i hi
        have hi03 : i = 0 ∨ i = 3 := by fin_cases i <;> simp at hi ⊢
        rcases hi03 with rfl | rfl <;> fin_cases j <;>
          simp [N, rowEx0, rowEx3, c0, c3]
    have h4_01 : ((N.updateCol (Sum.inr 0) c0).updateCol (Sum.inr 3) colEx3).permanent = 0 := by
      refine hpig_cols _ ({0, 1, 2}) ({1, 2}) (by decide) ?_ ?_
      · intro j hj x
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl <;> simp [N, M, xorCoupled, c0]
      · intro j hj i hi
        have hi03 : i = 0 ∨ i = 3 := by fin_cases i <;> simp at hi ⊢
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hi03 with rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
          simp [N, rowEx0, rowEx3, c0]
    have h4_10 : ((N.updateCol (Sum.inr 0) colEx0).updateCol (Sum.inr 3) c3).permanent = 0 := by
      refine hpig_cols _ ({1, 2, 3}) ({1, 2}) (by decide) ?_ ?_
      · intro j hj x
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl <;> simp [N, M, xorCoupled, c3]
      · intro j hj i hi
        have hi03 : i = 0 ∨ i = 3 := by fin_cases i <;> simp at hi ⊢
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hi03 with rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
          simp [N, rowEx0, rowEx3, c3]
    have h4_11 : ((N.updateCol (Sum.inr 0) colEx0).updateCol (Sum.inr 3) colEx3).permanent = 0 := by
      let K := (N.updateCol (Sum.inr 0) colEx0).updateCol (Sum.inr 3) colEx3
      let e : ((V ⊕ Fin 2) ⊕ Fin 2) ≃ (V ⊕ Fin 4) :=
        { toFun := fun s => match s with
            | Sum.inl (Sum.inl a) => Sum.inl a
            | Sum.inl (Sum.inr k) => Sum.inr (if k = 0 then 0 else 3)
            | Sum.inr k => Sum.inr (if k = 0 then 1 else 2)
          invFun := fun x => match x with
            | Sum.inl a => Sum.inl (Sum.inl a)
            | Sum.inr 0 => Sum.inl (Sum.inr 0)
            | Sum.inr 1 => Sum.inr 0
            | Sum.inr 2 => Sum.inr 1
            | Sum.inr 3 => Sum.inl (Sum.inr 1)
          left_inv := fun s => by
            rcases s with (a | k) | k
            · rfl
            · fin_cases k <;> rfl
            · fin_cases k <;> rfl
          right_inv := fun x => by
            cases x with
            | inl a => rfl
            | inr i => fin_cases i <;> rfl }
      change K.permanent = 0
      rw [← permanent_submatrix_equiv e K]
      let A' : Matrix (V ⊕ Fin 2) (V ⊕ Fin 2) ℤ := fun x y => K (e (Sum.inl x)) (e (Sum.inl y))
      have hblk : K.submatrix e e =
          Matrix.fromBlocks A' 0 0
            (valiantXorMatrix.submatrix
              (fun k : Fin 2 => if k = 0 then (1 : Fin 4) else 2)
              (fun k : Fin 2 => if k = 0 then (1 : Fin 4) else 2)) := by
        ext x y
        cases x with
        | inl a =>
          cases y with
          | inl b => rfl
          | inr k =>
            simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
            cases a with
            | inl u =>
              fin_cases k <;> simp [e, K, N, M, xorCoupled]
            | inr r =>
              fin_cases r <;> fin_cases k <;>
                simp [e, K, N, rowEx0, rowEx3]
        | inr r =>
          cases y with
          | inl b =>
            simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
            cases b with
            | inl v =>
              fin_cases r <;> simp [e, K, N, M, xorCoupled]
            | inr k =>
              fin_cases r <;> fin_cases k <;>
                simp [e, K, colEx0, colEx3]
          | inr k =>
            simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂]
            fin_cases r <;> fin_cases k <;>
              simp [e, K, N, M, xorCoupled]
      rw [hblk, permanent_fromBlocks_zero, valiantXorMatrix_core_permanent, mul_zero]
    rw [h4_00, h4_01, h4_10, h4_11]
    ring
  rw [hT1, hT2, hT3, hT4]
  ring

/-! ### Iterated `Fin`-Indexed XOR Coupling (`iterXorCoupled`) -/

/-- A pair of directed edges `((u₁, v₁), (u₂, v₂))` on `Fin n` to be coupled by an XOR gadget. -/
abbrev XorPair (n : ℕ) := (Fin n × Fin n) × (Fin n × Fin n)

/-- `Fin`-indexed XOR coupling, mapping `Matrix (Fin n) (Fin n) ℤ` to `Matrix (Fin (n + 4)) (Fin (n + 4)) ℤ`. -/
def xorCoupledFin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (p : XorPair n) :
    Matrix (Fin (n + 4)) (Fin (n + 4)) ℤ :=
  (xorCoupled A p.1.1 p.1.2 p.2.1 p.2.2).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- `Fin`-indexed single-step XOR coupling identity. -/
theorem permanent_xorCoupledFin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (p : XorPair n) :
    (xorCoupledFin A p).permanent =
      4 * ((A.updateRow p.1.1 (Pi.single p.1.2 1)).permanent +
           (A.updateRow p.2.1 (Pi.single p.2.2 1)).permanent) := by
  unfold xorCoupledFin
  rw [permanent_submatrix_equiv, permanent_xorCoupled]

/-- Updating a row `u` of `xorCoupledFin A p` that is distinct from both source rows `p.1.1`
and `p.2.1` commutes with `xorCoupledFin`. -/
theorem updateRow_xorCoupledFin_comm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (p : XorPair n) (u v : Fin n) (h1 : u ≠ p.1.1) (h2 : u ≠ p.2.1) :
    (xorCoupledFin A p).updateRow (Fin.castAdd 4 u) (Pi.single (Fin.castAdd 4 v) 1) =
    xorCoupledFin (A.updateRow u (Pi.single v 1)) p := by
  ext i j
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective j
  have hcast_u : Fin.castAdd 4 u = finSumFinEquiv (Sum.inl u) := rfl
  have hcast_v : Fin.castAdd 4 v = finSumFinEquiv (Sum.inl v) := rfl
  rw [hcast_u, hcast_v]
  cases x with
  | inl a =>
    by_cases ha : a = u
    · subst ha
      rw [Matrix.updateRow_self]
      unfold xorCoupledFin
      rw [Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      cases y with
      | inl b =>
        simp only [xorCoupled, Matrix.updateRow_self]
        by_cases hb : b = v
        · subst hb; simp
        · have hne : finSumFinEquiv (Sum.inl b : Fin n ⊕ Fin 4) ≠ finSumFinEquiv (Sum.inl v : Fin n ⊕ Fin 4) :=
            fun h => hb (Sum.inl.inj (finSumFinEquiv.injective h))
          rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hb]
      | inr k =>
        have hne : finSumFinEquiv (Sum.inr k) ≠ finSumFinEquiv (Sum.inl v) :=
          fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
        rw [Pi.single_eq_of_ne hne]
        simp [xorCoupled, h1, h2]
    · have hne : finSumFinEquiv (Sum.inl a : Fin n ⊕ Fin 4) ≠ finSumFinEquiv (Sum.inl u : Fin n ⊕ Fin 4) :=
        fun h => ha (Sum.inl.inj (finSumFinEquiv.injective h))
      rw [Matrix.updateRow_ne hne]
      unfold xorCoupledFin
      rw [Matrix.submatrix_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      cases y with
      | inl b => simp [xorCoupled, ha]
      | inr k => rfl
  | inr r =>
    have hne : finSumFinEquiv (Sum.inr r) ≠ finSumFinEquiv (Sum.inl u) :=
      fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
    rw [Matrix.updateRow_ne hne]
    unfold xorCoupledFin
    rw [Matrix.submatrix_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    cases y <;> rfl

/-- Lift an `XorPair n` into `Fin (n + m)` via `Fin.castAdd m`. -/
def liftXorPair {n : ℕ} (m : ℕ) (p : XorPair n) : XorPair (n + m) :=
  ((Fin.castAdd m p.1.1, Fin.castAdd m p.1.2), (Fin.castAdd m p.2.1, Fin.castAdd m p.2.2))

/-- Iteratively attach `k` XOR gadgets to `A : Matrix (Fin n) (Fin n) ℤ`, yielding a matrix of size
`n + 4 * k`. -/
def iterXorCoupled : (k : ℕ) → {n : ℕ} →
    Matrix (Fin n) (Fin n) ℤ → (Fin k → XorPair n) →
    Matrix (Fin (n + 4 * k)) (Fin (n + 4 * k)) ℤ
  | 0, _, A, _ => A
  | k + 1, n, A, pairs =>
    let prev := iterXorCoupled k A (fun i => pairs i.castSucc)
    let pLast := liftXorPair (4 * k) (pairs (Fin.last k))
    (xorCoupledFin prev pLast).submatrix (finCongr (by omega)) (finCongr (by omega))

/-- Apply a Boolean choice vector `b : Fin k → Bool` to `A`: for each `i : Fin k`,
if `b i = false`, force edge `(pairs i).1`; if `b i = true`, force edge `(pairs i).2`. -/
def applyXorChoice : {k n : ℕ} →
    Matrix (Fin n) (Fin n) ℤ → (Fin k → XorPair n) → (Fin k → Bool) →
    Matrix (Fin n) (Fin n) ℤ
  | 0, _, A, _, _ => A
  | k + 1, _, A, pairs, b =>
    let A' := applyXorChoice A (fun i => pairs i.castSucc) (fun i => b i.castSucc)
    let p := pairs (Fin.last k)
    if b (Fin.last k) then A'.updateRow p.2.1 (Pi.single p.2.2 1)
    else A'.updateRow p.1.1 (Pi.single p.1.2 1)

/-- Pairwise distinctness of all `2 * k` source rows of `pairs : Fin k → XorPair n`. -/
def DisjointXorSources {k n : ℕ} (pairs : Fin k → XorPair n) : Prop :=
  (∀ i : Fin k, (pairs i).1.1 ≠ (pairs i).2.1) ∧
  (∀ i j : Fin k, i ≠ j →
    (pairs i).1.1 ≠ (pairs j).1.1 ∧
    (pairs i).1.1 ≠ (pairs j).2.1 ∧
    (pairs i).2.1 ≠ (pairs j).1.1 ∧
    (pairs i).2.1 ≠ (pairs j).2.1)

/-- Updating a row outside all source rows of `pairs` commutes with `iterXorCoupled`. -/
theorem updateRow_iterXorCoupled_comm (k : ℕ) :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (pairs : Fin k → XorPair n)
      (u v : Fin n),
      (∀ i : Fin k, u ≠ (pairs i).1.1 ∧ u ≠ (pairs i).2.1) →
      (iterXorCoupled k A pairs).updateRow (Fin.castAdd (4 * k) u) (Pi.single (Fin.castAdd (4 * k) v) 1) =
      iterXorCoupled k (A.updateRow u (Pi.single v 1)) pairs := by
  induction k with
  | zero =>
    intro n A pairs u v _
    rfl
  | succ k ih =>
    intro n A pairs u v hdisj
    unfold iterXorCoupled
    dsimp only
    let prev := iterXorCoupled k A (fun i => pairs i.castSucc)
    let pLast := liftXorPair (4 * k) (pairs (Fin.last k))
    have hdisj_prev : ∀ i : Fin k, u ≠ (pairs i.castSucc).1.1 ∧ u ≠ (pairs i.castSucc).2.1 :=
      fun i => hdisj i.castSucc
    have hlast := hdisj (Fin.last k)
    have hu1 : Fin.castAdd (4 * k) u ≠ pLast.1.1 := by
      intro h; exact hlast.1 (Fin.castAdd_injective _ _ h)
    have hu2 : Fin.castAdd (4 * k) u ≠ pLast.2.1 := by
      intro h; exact hlast.2 (Fin.castAdd_injective _ _ h)
    have hcomm := updateRow_xorCoupledFin_comm prev pLast (Fin.castAdd (4 * k) u) (Fin.castAdd (4 * k) v) hu1 hu2
    have hprev := ih A (fun i => pairs i.castSucc) u v hdisj_prev
    rw [hprev] at hcomm
    ext i j
    have hidx_u : finCongr (by omega : n + 4 * (k + 1) = n + 4 * k + 4) (Fin.castAdd (4 * (k + 1)) u) =
        Fin.castAdd 4 (Fin.castAdd (4 * k) u) := by
      ext; simp
    have hidx_v : finCongr (by omega : n + 4 * (k + 1) = n + 4 * k + 4) (Fin.castAdd (4 * (k + 1)) v) =
        Fin.castAdd 4 (Fin.castAdd (4 * k) v) := by
      ext; simp
    by_cases hi : i = Fin.castAdd (4 * (k + 1)) u
    · subst hi
      rw [Matrix.updateRow_self, Matrix.submatrix_apply, hidx_u]
      have hcomm_ij := congrFun (congrFun hcomm (Fin.castAdd 4 (Fin.castAdd (4 * k) u)))
        (finCongr (by omega) j)
      rw [Matrix.updateRow_self] at hcomm_ij
      rw [← hcomm_ij]
      by_cases hj : j = Fin.castAdd (4 * (k + 1)) v
      · subst hj; rw [hidx_v]; simp
      · have hj' : finCongr (by omega : n + 4 * (k + 1) = n + 4 * k + 4) j ≠
            Fin.castAdd 4 (Fin.castAdd (4 * k) v) := by
          rw [← hidx_v]; exact fun h => hj ((finCongr _).injective h)
        simp [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj']
    · rw [Matrix.updateRow_ne hi, Matrix.submatrix_apply, Matrix.submatrix_apply]
      have hi' : finCongr (by omega : n + 4 * (k + 1) = n + 4 * k + 4) i ≠
          Fin.castAdd 4 (Fin.castAdd (4 * k) u) := by
        rw [← hidx_u]; exact fun h => hi ((finCongr _).injective h)
      have hcomm_ij := congrFun (congrFun hcomm (finCongr (by omega) i)) (finCongr (by omega) j)
      rw [Matrix.updateRow_ne hi'] at hcomm_ij
      exact hcomm_ij

/-- **Iterated Multi-XOR Expansion Theorem**:
When all `2 * k` source rows of `pairs` are pairwise distinct,
`(iterXorCoupled k A pairs).permanent = 4 ^ k * ∑ b : Fin k → Bool, (applyXorChoice A pairs b).permanent`. -/
theorem permanent_iterXorCoupled (k : ℕ) :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (pairs : Fin k → XorPair n),
      DisjointXorSources pairs →
      (iterXorCoupled k A pairs).permanent =
        (4 : ℤ) ^ k * ∑ b : Fin k → Bool, (applyXorChoice A pairs b).permanent := by
  induction k with
  | zero =>
    intro n A pairs _
    simp [iterXorCoupled, applyXorChoice]
  | succ k ih =>
    intro n A pairs hdisj
    unfold iterXorCoupled
    dsimp only
    rw [permanent_submatrix_equiv, permanent_xorCoupledFin]
    let pLast := pairs (Fin.last k)
    have hdisj_sub : DisjointXorSources (fun i : Fin k => pairs i.castSucc) := by
      refine ⟨fun i => hdisj.1 i.castSucc, fun i j hij => hdisj.2 i.castSucc j.castSucc ?_⟩
      intro h; exact hij (Fin.castSucc_inj.mp h)
    have hlast1 : ∀ i : Fin k, pLast.1.1 ≠ (pairs i.castSucc).1.1 ∧ pLast.1.1 ≠ (pairs i.castSucc).2.1 := by
      intro i
      have hne : Fin.last k ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
      have h := hdisj.2 (Fin.last k) i.castSucc hne
      exact ⟨h.1, h.2.1⟩
    have hlast2 : ∀ i : Fin k, pLast.2.1 ≠ (pairs i.castSucc).1.1 ∧ pLast.2.1 ≠ (pairs i.castSucc).2.1 := by
      intro i
      have hne : Fin.last k ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
      have h := hdisj.2 (Fin.last k) i.castSucc hne
      exact ⟨h.2.2.1, h.2.2.2⟩
    simp only [liftXorPair]
    rw [updateRow_iterXorCoupled_comm k A (fun i => pairs i.castSucc) pLast.1.1 pLast.1.2 hlast1,
        updateRow_iterXorCoupled_comm k A (fun i => pairs i.castSucc) pLast.2.1 pLast.2.2 hlast2,
        ih _ _ hdisj_sub, ih _ _ hdisj_sub]
    -- Commute the row update for `pLast` past `applyXorChoice` on the prefix `Fin k`
    have hcomm_choice : ∀ (u v : Fin n) (b : Fin k → Bool),
        (∀ i : Fin k, u ≠ (pairs i.castSucc).1.1 ∧ u ≠ (pairs i.castSucc).2.1) →
        applyXorChoice (A.updateRow u (Pi.single v 1)) (fun i => pairs i.castSucc) b =
        (applyXorChoice A (fun i => pairs i.castSucc) b).updateRow u (Pi.single v 1) := by
      intro u v b hu
      clear ih hdisj hdisj_sub hlast1 hlast2
      induction k with
      | zero => rfl
      | succ k' ih' =>
        unfold applyXorChoice
        dsimp only
        have hu_prev : ∀ i : Fin k', u ≠ (pairs i.castSucc.castSucc).1.1 ∧
            u ≠ (pairs i.castSucc.castSucc).2.1 := fun i => hu i.castSucc
        have hu_last := hu (Fin.last k')
        rw [ih' (fun i => pairs i.castSucc) (fun i => b i.castSucc) hu_prev]
        have hcomm : ∀ (M : Matrix (Fin n) (Fin n) ℤ) (i₁ i₂ : Fin n) (r₁ r₂ : Fin n → ℤ),
            i₁ ≠ i₂ → (M.updateRow i₁ r₁).updateRow i₂ r₂ = (M.updateRow i₂ r₂).updateRow i₁ r₁ := by
          intro M i₁ i₂ r₁ r₂ hne
          ext a b
          by_cases h2 : a = i₂
          · subst h2; simp [hne.symm]
          · by_cases h1 : a = i₁
            · subst h1; simp [hne]
            · simp [h1, h2]
        split_ifs
        · exact hcomm _ _ _ _ _ hu_last.2
        · exact hcomm _ _ _ _ _ hu_last.1
    have hsum1 :
        ∑ b : Fin k → Bool,
          (applyXorChoice (A.updateRow pLast.1.1 (Pi.single pLast.1.2 1))
            (fun i => pairs i.castSucc) b).permanent =
        ∑ b : Fin k → Bool,
          ((applyXorChoice A (fun i => pairs i.castSucc) b).updateRow
            pLast.1.1 (Pi.single pLast.1.2 1)).permanent :=
      Finset.sum_congr rfl fun b _ => by rw [hcomm_choice pLast.1.1 pLast.1.2 b hlast1]
    have hsum2 :
        ∑ b : Fin k → Bool,
          (applyXorChoice (A.updateRow pLast.2.1 (Pi.single pLast.2.2 1))
            (fun i => pairs i.castSucc) b).permanent =
        ∑ b : Fin k → Bool,
          ((applyXorChoice A (fun i => pairs i.castSucc) b).updateRow
            pLast.2.1 (Pi.single pLast.2.2 1)).permanent :=
      Finset.sum_congr rfl fun b _ => by rw [hcomm_choice pLast.2.1 pLast.2.2 b hlast2]
    rw [hsum1, hsum2]
    -- Recombine the two sums (`b (Fin.last k) = false` and `b (Fin.last k) = true`)
    have hsplit_sum :
        (∑ b : Fin (k + 1) → Bool, (applyXorChoice A pairs b).permanent) =
        (∑ b : Fin k → Bool,
          ((applyXorChoice A (fun i => pairs i.castSucc) b).updateRow
            pLast.1.1 (Pi.single pLast.1.2 1)).permanent) +
        (∑ b : Fin k → Bool,
          ((applyXorChoice A (fun i => pairs i.castSucc) b).updateRow
            pLast.2.1 (Pi.single pLast.2.2 1)).permanent) := by
      let e : ((Fin k → Bool) × Bool) ≃ (Fin (k + 1) → Bool) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun f => (fun i => f i.castSucc, f (Fin.last k))
          left_inv := fun p => by
            ext i
            · simp [Fin.snoc_castSucc]
            · simp [Fin.snoc_last]
          right_inv := fun f => by
            ext i
            refine Fin.lastCases ?_ ?_ i
            · simp [Fin.snoc_last]
            · intro j; simp [Fin.snoc_castSucc] }
      rw [← Fintype.sum_equiv e (fun p => (applyXorChoice A pairs (e p)).permanent)
        (fun f => (applyXorChoice A pairs f).permanent) (fun _ => rfl)]
      rw [Fintype.sum_prod_type_right, Fintype.sum_bool, add_comm]
      congr 1
      · apply Finset.sum_congr rfl; intro b _
        simp [e, applyXorChoice, pLast, Fin.snoc_last, Fin.snoc_castSucc]
      · apply Finset.sum_congr rfl; intro b _
        simp [e, applyXorChoice, pLast, Fin.snoc_last, Fin.snoc_castSucc]
    rw [hsplit_sum, pow_succ]
    ring

/-! ### Valiant's Variable Track Gadget & `4 × 4` `{0, 1}` 3-SAT Clause Gadget -/

/-- Next vertex on the cycle of length `L + 2`: `i ↦ (i + 1) mod (L + 2)`. -/
def cycleNext (L : ℕ) (i : Fin (L + 2)) : Fin (L + 2) :=
  ⟨(i.1 + 1) % (L + 2), Nat.mod_lt _ (by omega)⟩

/-- Previous vertex on the cycle of length `L + 2`: `i ↦ (i + L + 1) mod (L + 2)`. -/
def cyclePrev (L : ℕ) (i : Fin (L + 2)) : Fin (L + 2) :=
  ⟨(i.1 + L + 1) % (L + 2), Nat.mod_lt _ (by omega)⟩

/-- `cycleNext L` is a permutation of `Fin (L + 2)`. -/
def cycleShift (L : ℕ) : Equiv.Perm (Fin (L + 2)) where
  toFun := cycleNext L
  invFun := cyclePrev L
  left_inv i := by
    ext
    simp only [cycleNext, cyclePrev]
    have hi := i.2
    rw [show (i.1 + 1) % (L + 2) + L + 1 = (i.1 + 1) % (L + 2) + (L + 1) by omega,
      Nat.mod_add_mod,
      show i.1 + 1 + (L + 1) = i.1 + (L + 2) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  right_inv i := by
    ext
    simp only [cycleNext, cyclePrev]
    have hi := i.2
    rw [Nat.mod_add_mod,
      show i.1 + L + 1 + 1 = i.1 + (L + 2) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi]

theorem cycleShift_ne_id (L : ℕ) : cycleShift L ≠ 1 := by
  intro h
  have h0 := Equiv.congr_fun h ⟨0, by omega⟩
  have hval : (0 + 1) % (L + 2) = 0 := congrArg Fin.val h0
  rw [Nat.mod_eq_of_lt (by omega)] at hval
  omega

/-- Every permutation `σ : Perm (Fin (L + 2))` satisfying `∀ i, σ i = i ∨ σ i = cycleNext L i`
is either the identity `1` or the full cycle `cycleShift L`. -/
theorem perm_eq_one_or_cycleShift {L : ℕ} {σ : Equiv.Perm (Fin (L + 2))}
    (hsupp : ∀ i : Fin (L + 2), σ i = i ∨ σ i = cycleNext L i) :
    σ = 1 ∨ σ = cycleShift L := by
  by_cases hfix : ∃ i : Fin (L + 2), σ i = i
  · left
    -- If `σ i = i`, then `σ` must fix every vertex around the cycle
    have hstep : ∀ k : Fin (L + 2), σ (cycleNext L k) = cycleNext L k → σ k = k := by
      intro k hk
      rcases hsupp k with h | h
      · exact h
      · have hne : k ≠ cycleNext L k := by
          intro heq
          have hv : k.1 = (k.1 + 1) % (L + 2) := congrArg Fin.val heq
          have hk2 := k.2
          by_cases hlt : k.1 + 1 < L + 2
          · rw [Nat.mod_eq_of_lt hlt] at hv; omega
          · have : k.1 + 1 = L + 2 := by omega
            rw [this, Nat.mod_self] at hv; omega
        exact absurd (σ.injective (h.trans hk.symm)) hne
    -- Propagate backward `(L + 2)` steps from the fixed point
    have hiter : ∀ (d : ℕ) (k : Fin (L + 2)),
        σ ((cycleShift L ^ d) k) = (cycleShift L ^ d) k → σ k = k := by
      intro d
      induction d with
      | zero => intro k hk; simpa using hk
      | succ d ih =>
        intro k hk
        apply hstep k
        apply ih (cycleNext L k)
        have hpow : (cycleShift L ^ (d + 1)) k = (cycleShift L ^ d) (cycleNext L k) := by
          rw [pow_succ, Equiv.Perm.mul_apply]; rfl
        rw [← hpow]
        exact hk
    rcases hfix with ⟨i₀, hi₀⟩
    ext j
    -- Every `j` reaches `i₀` by applying `cycleShift L` some `d` times
    have hreach : ∃ d : ℕ, (cycleShift L ^ d) j = i₀ := by
      have hpow_val : ∀ (d : ℕ) (x : Fin (L + 2)),
          ((cycleShift L ^ d) x).1 = (x.1 + d) % (L + 2) := by
        intro d
        induction d with
        | zero => intro x; simp [Nat.mod_eq_of_lt x.2]
        | succ d ih =>
          intro x
          rw [pow_succ', Equiv.Perm.mul_apply]
          change (((cycleShift L ^ d) x).1 + 1) % (L + 2) = (x.1 + (d + 1)) % (L + 2)
          rw [ih x, Nat.mod_add_mod, add_assoc]
      refine ⟨(i₀.1 + (L + 2) - j.1) % (L + 2), ?_⟩
      ext
      rw [hpow_val]
      have h1 : j.1 + (i₀.1 + (L + 2) - j.1) = i₀.1 + (L + 2) := by omega
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h1, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.2]
    rcases hreach with ⟨d, hd⟩
    exact congrArg Fin.val (hiter d j (by rw [hd, hi₀]))
  · right
    push Not at hfix
    ext i
    exact congrArg Fin.val ((hsupp i).resolve_left (hfix i))

/-- Variable track matrix on `Fin (L + 2)` for a specification `slotSpec : Fin L → Option Bool`:
- `slotSpec s = none`: uncoupled slot, both `(s, s) = 1` and `(s, s + 1) = 1`,
- `slotSpec s = some true` (positive literal): zeroed `(s, s + 1)`, kept `(s, s) = 1`,
- `slotSpec s = some false` (negative literal): zeroed `(s, s)`, kept `(s, s + 1) = 1`,
- Guard rows `L, L + 1`: both `(i, i) = 1` and `(i, cycleNext L i) = 1`. -/
def varTrackMatrix {L : ℕ} (slotSpec : Fin L → Option Bool) : Matrix (Fin (L + 2)) (Fin (L + 2)) ℤ :=
  fun i j =>
    if hi : i.1 < L then
      match slotSpec ⟨i.1, hi⟩ with
      | none => if j = i ∨ j = cycleNext L i then 1 else 0
      | some true => if j = i then 1 else 0
      | some false => if j = cycleNext L i then 1 else 0
    else
      if j = i ∨ j = cycleNext L i then 1 else 0

/-- Resulting variable track matrix after XOR choice `b : Fin L → Bool` (where `b s = false`
forces the literal-true edge at slot `s` and `b s = true` leaves it forbidden). -/
def varTrackChoice {L : ℕ} (slotSpec : Fin L → Option Bool) (b : Fin L → Bool) :
    Matrix (Fin (L + 2)) (Fin (L + 2)) ℤ :=
  fun i j =>
    if hi : i.1 < L then
      let s : Fin L := ⟨i.1, hi⟩
      match slotSpec s with
      | none => if j = i ∨ j = cycleNext L i then 1 else 0
      | some true =>
          if b s then (if j = i then 1 else 0) else (if j = cycleNext L i then 1 else 0)
      | some false =>
          if b s then (if j = cycleNext L i then 1 else 0) else (if j = i then 1 else 0)
    else
      if j = i ∨ j = cycleNext L i then 1 else 0

/-- Exact permanent of `varTrackChoice`: equals `∑ bit : Bool, if (∀ s pos, slotSpec s = some pos → b s = !(if pos then bit else !bit)) then 1 else 0`. -/
theorem permanent_varTrackChoice {L : ℕ} (slotSpec : Fin L → Option Bool) (b : Fin L → Bool) :
    (varTrackChoice slotSpec b).permanent =
      ∑ bit : Bool,
        if ∀ (s : Fin L) (pos : Bool), slotSpec s = some pos →
            b s = !(if pos then bit else !bit) then (1 : ℤ) else 0 := by
  rw [permanent_eq_sum_cycleCovers]
  -- Every permutation outside `{1, cycleShift L}` contributes `0`
  have hsub :
      (∑ σ : Equiv.Perm (Fin (L + 2)), ∏ i : Fin (L + 2), varTrackChoice slotSpec b i (σ i)) =
      ∑ σ ∈ ({1, cycleShift L} : Finset (Equiv.Perm (Fin (L + 2)))),
        ∏ i : Fin (L + 2), varTrackChoice slotSpec b i (σ i) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro σ _ hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hnot_supp : ¬ (∀ i : Fin (L + 2), σ i = i ∨ σ i = cycleNext L i) := by
      intro hsupp
      rcases perm_eq_one_or_cycleShift hsupp with rfl | rfl
      · exact hnot.1 rfl
      · exact hnot.2 rfl
    push Not at hnot_supp
    rcases hnot_supp with ⟨i, hne1, hne2⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    unfold varTrackChoice
    by_cases hi : i.1 < L
    · simp only [dif_pos hi]
      cases slotSpec ⟨i.1, hi⟩ with
      | none => simp [hne1, hne2]
      | some pos => cases pos <;> cases b ⟨i.1, hi⟩ <;> simp [hne1, hne2]
    · simp [dif_neg hi, hne1, hne2]
  rw [hsub, Finset.sum_pair (cycleShift_ne_id L).symm, Fintype.sum_bool]
  conv_lhs => rw [add_comm]
  have hne_next : ∀ i : Fin (L + 2), cycleNext L i ≠ i := by
    intro i heq
    have hv : (i.1 + 1) % (L + 2) = i.1 := congrArg Fin.val heq
    have hi2 := i.2
    by_cases hlt : i.1 + 1 < L + 2
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have : i.1 + 1 = L + 2 := by omega
      rw [this, Nat.mod_self] at hv; omega
  congr 1
  · -- `σ = cycleShift L` corresponds to `bit = true`
    by_cases h : ∀ (s : Fin L) (pos : Bool), slotSpec s = some pos →
        b s = !(if pos then true else !true)
    · rw [if_pos h]
      apply Finset.prod_eq_one
      intro i _
      have hcs : cycleShift L i = cycleNext L i := rfl
      rw [hcs]
      simp only [varTrackChoice]
      by_cases hi : i.1 < L
      · simp only [dif_pos hi]
        cases hsp : slotSpec ⟨i.1, hi⟩ with
        | none => simp
        | some pos =>
          have hb := h ⟨i.1, hi⟩ pos hsp
          cases pos <;> simp [hb]
      · simp [dif_neg hi]
    · rw [if_neg h]
      push Not at h
      rcases h with ⟨s, pos, hsp, hb⟩
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨s.1, by omega⟩) ?_
      have hcs : cycleShift L ⟨s.1, by omega⟩ = cycleNext L ⟨s.1, by omega⟩ := rfl
      rw [hcs]
      simp only [varTrackChoice, dif_pos s.2, Fin.eta, hsp]
      cases pos <;> cases hbs : b s <;> simp_all
  · -- `σ = 1` corresponds to `bit = false`
    by_cases h : ∀ (s : Fin L) (pos : Bool), slotSpec s = some pos →
        b s = !(if pos then false else !false)
    · rw [if_pos h]
      apply Finset.prod_eq_one
      intro i _
      simp only [Equiv.Perm.one_apply, varTrackChoice]
      by_cases hi : i.1 < L
      · simp only [dif_pos hi]
        cases hsp : slotSpec ⟨i.1, hi⟩ with
        | none => simp
        | some pos =>
          have hb := h ⟨i.1, hi⟩ pos hsp
          cases pos <;> simp [hb]
      · simp [dif_neg hi]
    · rw [if_neg h]
      push Not at h
      rcases h with ⟨s, pos, hsp, hb⟩
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨s.1, by omega⟩) ?_
      simp only [Equiv.Perm.one_apply, varTrackChoice, dif_pos s.2, Fin.eta, hsp]
      cases pos <;> cases hbs : b s <;> simp_all [(hne_next _).symm]

/-- Valiant's `4 × 4` `{0, 1}` 3-SAT clause gadget matrix:
```
    [ 0  1  1  1 ]
C = [ 0  0  1  1 ]
    [ 0  0  0  1 ]
    [ 1  1  1  0 ]
```
Self-loops `(0, 0)`, `(1, 1)`, `(2, 2)` correspond to the 3 literals of a clause being FALSE. -/
def valiantClauseMatrix : Matrix (Fin 4) (Fin 4) ℤ
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 1 | 0, 3 => 1
  | 1, 0 => 0 | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => 1
  | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 0 | 2, 3 => 1
  | 3, 0 => 1 | 3, 1 => 1 | 3, 2 => 1 | 3, 3 => 0

/-- Clause matrix after XOR choices `t : Fin 3 → Bool` (where `t j = true` forces self-loop `(j, j)`). -/
def clauseChoice (t : Fin 3 → Bool) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun i j =>
    if hi : i.1 < 3 then
      if t ⟨i.1, hi⟩ then (if j = i then 1 else 0) else valiantClauseMatrix i j
    else valiantClauseMatrix i j

/-- **Exact 3-SAT Clause Gadget Theorem**:
`(clauseChoice t).permanent = if !(t 0 && t 1 && t 2) then 1 else 0`. -/
theorem permanent_clauseChoice (t : Fin 3 → Bool) :
    (clauseChoice t).permanent = if !(t 0 && t 1 && t 2) then (1 : ℤ) else 0 := by
  have ht : t = fun j : Fin 3 => match j with | 0 => t 0 | 1 => t 1 | 2 => t 2 := by
    funext j; fin_cases j <;> rfl
  rw [ht]
  cases t 0 <;> cases t 1 <;> cases t 2 <;> decide

/-! ### Full Valiant Matrix Construction & Exact Master Identity -/

/-- Number of base vertices (variables + clauses) before attaching the `3 * m` XOR gadgets. -/
def valiantBaseSize (φ : CNF3) : ℕ :=
  φ.numVars * (3 * φ.clauses.length + 2) + 4 * φ.clauses.length

/-- Total number of vertices in Valiant's integer matrix `valiantMatrix φ`. -/
abbrev valiantSize (φ : CNF3) : ℕ :=
  valiantBaseSize φ + 4 * (3 * φ.clauses.length)

/-- Explicit literal at flat occurrence index `idx : Fin (3 * φ.clauses.length)`. -/
def flatLit (φ : CNF3) (idx : Fin (3 * φ.clauses.length)) : Lit φ.numVars :=
  let p := finProdFinEquiv.symm idx
  (φ.clauses.get p.2).lits p.1

/-- Polarity specification for variable `v` at flat slot `idx : Fin (3 * φ.clauses.length)`. -/
def varSlotSpec (φ : CNF3) (v : Fin φ.numVars) (idx : Fin (3 * φ.clauses.length)) : Option Bool :=
  let ℓ := flatLit φ idx
  if ℓ.var = v then some ℓ.pos else none

/-- Equivalence between base vertices `(Fin n × Fin (3m+2)) ⊕ (Fin m × Fin 4)` and
`Fin (valiantBaseSize φ)`. -/
def valiantBaseEquiv (φ : CNF3) :
    ((Fin φ.numVars × Fin (3 * φ.clauses.length + 2)) ⊕ (Fin φ.clauses.length × Fin 4)) ≃
      Fin (valiantBaseSize φ) :=
  (Equiv.sumCongr finProdFinEquiv (finProdFinEquiv.trans (finCongr (Nat.mul_comm _ _)))).trans
    finSumFinEquiv

/-- Base block-diagonal matrix before attaching XOR gadgets: `n` variable tracks and `m` clause
gadgets, with all entries in `{0, 1}`. -/
def valiantBaseMatrix (φ : CNF3) : Matrix (Fin (valiantBaseSize φ)) (Fin (valiantBaseSize φ)) ℤ :=
  (Matrix.fromBlocks
    (blockDiagProd fun v : Fin φ.numVars => varTrackMatrix (varSlotSpec φ v))
    0 0
    (blockDiagProd fun _ : Fin φ.clauses.length => valiantClauseMatrix)).submatrix
    (valiantBaseEquiv φ).symm (valiantBaseEquiv φ).symm

/-- The `3 * m` XOR edge pairs coupling each literal occurrence `idx` in its variable track to
its clause gadget self-loop. -/
def valiantXorPairs (φ : CNF3) (idx : Fin (3 * φ.clauses.length)) : XorPair (valiantBaseSize φ) :=
  let ℓ := flatLit φ idx
  let p := finProdFinEquiv.symm idx
  let slot : Fin (3 * φ.clauses.length + 2) := ⟨idx.1, by omega⟩
  let u₁ := valiantBaseEquiv φ (Sum.inl (ℓ.var, slot))
  let v₁ := valiantBaseEquiv φ (Sum.inl (ℓ.var, if ℓ.pos then cycleNext _ slot else slot))
  let u₂ := valiantBaseEquiv φ (Sum.inr (p.2, ⟨p.1.1, by omega⟩))
  let v₂ := u₂
  ((u₁, v₁), (u₂, v₂))

/-- All `6 * m` source rows of `valiantXorPairs φ` are pairwise distinct. -/
theorem valiantXorPairs_disjoint (φ : CNF3) : DisjointXorSources (valiantXorPairs φ) := by
  constructor
  · intro idx h
    have hinj := (valiantBaseEquiv φ).injective h
    exact Sum.inl_ne_inr hinj
  · intro i j hij
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      have h1 := Sum.inl.inj ((valiantBaseEquiv φ).injective h)
      have h2 := congrArg (fun p => p.2.1) h1
      exact hij (Fin.ext h2)
    · intro h
      exact Sum.inl_ne_inr ((valiantBaseEquiv φ).injective h)
    · intro h
      exact Sum.inr_ne_inl ((valiantBaseEquiv φ).injective h)
    · intro h
      have h1 := Sum.inr.inj ((valiantBaseEquiv φ).injective h)
      have hc : (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm j).2 := congrArg Prod.fst h1
      have hj : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 :=
        Fin.ext (congrArg (fun p => p.2.1) h1)
      have hp : finProdFinEquiv.symm i = finProdFinEquiv.symm j := Prod.ext hj hc
      exact hij (finProdFinEquiv.symm.injective hp)

/-- **Valiant's (1979) Integer Matrix `valiantMatrix φ`** for a 3-CNF formula `φ`:
an explicit square matrix over `ℤ` of size `n * (3 * m + 2) + 16 * m` with entries in `[-1, 3]`
whose permanent equals `4 ^ (3 * m) * numSatAssignments φ`. -/
def valiantMatrix (φ : CNF3) : Matrix (Fin (valiantSize φ)) (Fin (valiantSize φ)) ℤ :=
  iterXorCoupled (3 * φ.clauses.length) (valiantBaseMatrix φ) (valiantXorPairs φ)

/-- Applying `applyXorChoice` to `valiantBaseMatrix φ` keeps the matrix block-diagonal with
blocks `varTrackChoice` and `clauseChoice`. -/
theorem applyXorChoice_valiantBaseMatrix (φ : CNF3) (b : Fin (3 * φ.clauses.length) → Bool) :
    applyXorChoice (valiantBaseMatrix φ) (valiantXorPairs φ) b =
      (Matrix.fromBlocks
        (blockDiagProd fun v : Fin φ.numVars => varTrackChoice (varSlotSpec φ v) b)
        0 0
        (blockDiagProd fun c : Fin φ.clauses.length =>
          clauseChoice fun j : Fin 3 => b (finProdFinEquiv (j, c)))).submatrix
        (valiantBaseEquiv φ).symm (valiantBaseEquiv φ).symm := by
  have hrow : ∀ (r : ℕ) (hr : r ≤ 3 * φ.clauses.length) (x : Fin (valiantBaseSize φ)),
      applyXorChoice (valiantBaseMatrix φ)
        (fun i : Fin r => valiantXorPairs φ ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩)
        (fun i : Fin r => b ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩) x =
      if h1 : ∃ i : Fin r, x = (valiantXorPairs φ ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩).1.1 ∧
          b ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ = false then
        let i := Classical.choose h1
        Pi.single (valiantXorPairs φ ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩).1.2 1
      else if h2 : ∃ i : Fin r, x = (valiantXorPairs φ ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩).2.1 ∧
          b ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ = true then
        let i := Classical.choose h2
        Pi.single (valiantXorPairs φ ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩).2.2 1
      else
        valiantBaseMatrix φ x := by
    intro r
    induction r with
    | zero =>
      intro _ x
      simp [applyXorChoice]
    | succ r ih =>
      intro hr x
      have hr' : r ≤ 3 * φ.clauses.length := by omega
      unfold applyXorChoice
      simp only [Fin.val_last, Fin.val_castSucc]
      let lastIdx : Fin (3 * φ.clauses.length) := ⟨r, by omega⟩
      have hdisj := valiantXorPairs_disjoint φ
      by_cases hb : b lastIdx = true
      · rw [if_pos hb]
        by_cases hx : x = (valiantXorPairs φ lastIdx).2.1
        · subst hx
          rw [Matrix.updateRow_self]
          have hno1 : ¬ ∃ i : Fin (r + 1), (valiantXorPairs φ lastIdx).2.1 =
              (valiantXorPairs φ ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩).1.1 ∧
              b ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ = false := by
            rintro ⟨i, hi, _⟩
            by_cases hieq : (⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ : Fin (3 * φ.clauses.length)) = lastIdx
            · rw [hieq] at hi; exact (hdisj.1 lastIdx) hi.symm
            · exact (hdisj.2 lastIdx _ (Ne.symm hieq)).2.2.1 hi
          have hex2 : ∃ i : Fin (r + 1), (valiantXorPairs φ lastIdx).2.1 =
              (valiantXorPairs φ ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩).2.1 ∧
              b ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ = true :=
            ⟨Fin.last r, rfl, hb⟩
          rw [dif_neg hno1, dif_pos hex2]
          have hch : (⟨(Classical.choose hex2).1, Nat.lt_of_lt_of_le (Classical.choose hex2).2 hr⟩ :
              Fin (3 * φ.clauses.length)) = lastIdx := by
            by_contra hne
            exact (hdisj.2 lastIdx _ (Ne.symm hne)).2.2.2 (Classical.choose_spec hex2).1
          rw [hch]
        · rw [Matrix.updateRow_ne hx, ih hr' x]
          have hiff1 :
              (∃ i : Fin r, x = (valiantXorPairs φ ⟨i.1, Nat.lt_of_lt_of_le i.2 hr'⟩).1.1 ∧
                b ⟨i.1, Nat.lt_of_lt_of_le i.2 hr'⟩ = false) ↔
              (∃ i : Fin (r + 1), x = (valiantXorPairs φ ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩).1.1 ∧
                b ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ = false) := by
            constructor
            · rintro ⟨i, h1, h2⟩; exact ⟨i.castSucc, h1, h2⟩
            · rintro ⟨i, h1, h2⟩
              refine Fin.lastCases ?_ (fun j h1' h2' => ⟨j, h1', h2'⟩) i h1 h2
              intro _ hbf
              exact Bool.noConfusion (hb.symm.trans hbf)
          have hiff2 :
              (∃ i : Fin r, x = (valiantXorPairs φ ⟨i.1, Nat.lt_of_lt_of_le i.2 hr'⟩).2.1 ∧
                b ⟨i.1, Nat.lt_of_lt_of_le i.2 hr'⟩ = true) ↔
              (∃ i : Fin (r + 1), x = (valiantXorPairs φ ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩).2.1 ∧
                b ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ = true) := by
            constructor
            · rintro ⟨i, h1, h2⟩; exact ⟨i.castSucc, h1, h2⟩
            · rintro ⟨i, h1, h2⟩
              refine Fin.lastCases ?_ (fun j h1' h2' => ⟨j, h1', h2'⟩) i h1 h2
              intro hx' _
              exact (hx hx').elim
          by_cases h1 : ∃ i : Fin r, x = (valiantXorPairs φ ⟨i.1, Nat.lt_of_lt_of_le i.2 hr'⟩).1.1 ∧
              b ⟨i.1, Nat.lt_of_lt_of_le i.2 hr'⟩ = false
          · rw [dif_pos h1, dif_pos (hiff1.mp h1)]
            have hch :
                (⟨(Classical.choose h1).1, Nat.lt_of_lt_of_le (Classical.choose h1).2 hr'⟩ :
                  Fin (3 * φ.clauses.length)) =
                ⟨(Classical.choose (hiff1.mp h1)).1,
                  Nat.lt_of_lt_of_le (Classical.choose (hiff1.mp h1)).2 hr⟩ := by
              by_contra hne
              exact (hdisj.2 _ _ hne).1
                ((Classical.choose_spec h1).1.symm.trans (Classical.choose_spec (hiff1.mp h1)).1)
            dsimp only
            rw [hch]
          · rw [dif_neg h1, dif_neg (mt hiff1.mpr h1)]
            by_cases h2 : ∃ i : Fin r, x = (valiantXorPairs φ ⟨i.1, Nat.lt_of_lt_of_le i.2 hr'⟩).2.1 ∧
                b ⟨i.1, Nat.lt_of_lt_of_le i.2 hr'⟩ = true
            · rw [dif_pos h2, dif_pos (hiff2.mp h2)]
              have hch :
                  (⟨(Classical.choose h2).1, Nat.lt_of_lt_of_le (Classical.choose h2).2 hr'⟩ :
                    Fin (3 * φ.clauses.length)) =
                  ⟨(Classical.choose (hiff2.mp h2)).1,
                    Nat.lt_of_lt_of_le (Classical.choose (hiff2.mp h2)).2 hr⟩ := by
                by_contra hne
                exact (hdisj.2 _ _ hne).2.2.2
                  ((Classical.choose_spec h2).1.symm.trans (Classical.choose_spec (hiff2.mp h2)).1)
              dsimp only
              rw [hch]
            · rw [dif_neg h2, dif_neg (mt hiff2.mpr h2)]
      · have hbf : b lastIdx = false := Bool.eq_false_iff.mpr hb
        rw [if_neg hb]
        by_cases hx : x = (valiantXorPairs φ lastIdx).1.1
        · subst hx
          rw [Matrix.updateRow_self]
          have hex1 : ∃ i : Fin (r + 1), (valiantXorPairs φ lastIdx).1.1 =
              (valiantXorPairs φ ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩).1.1 ∧
              b ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ = false :=
            ⟨Fin.last r, rfl, hbf⟩
          rw [dif_pos hex1]
          have hch : (⟨(Classical.choose hex1).1, Nat.lt_of_lt_of_le (Classical.choose hex1).2 hr⟩ :
              Fin (3 * φ.clauses.length)) = lastIdx := by
            by_contra hne
            exact (hdisj.2 lastIdx _ (Ne.symm hne)).1 (Classical.choose_spec hex1).1
          rw [hch]
        · rw [Matrix.updateRow_ne hx, ih hr' x]
          have hiff1 :
              (∃ i : Fin r, x = (valiantXorPairs φ ⟨i.1, Nat.lt_of_lt_of_le i.2 hr'⟩).1.1 ∧
                b ⟨i.1, Nat.lt_of_lt_of_le i.2 hr'⟩ = false) ↔
              (∃ i : Fin (r + 1), x = (valiantXorPairs φ ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩).1.1 ∧
                b ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ = false) := by
            constructor
            · rintro ⟨i, h1, h2⟩; exact ⟨i.castSucc, h1, h2⟩
            · rintro ⟨i, h1, h2⟩
              refine Fin.lastCases ?_ (fun j h1' h2' => ⟨j, h1', h2'⟩) i h1 h2
              intro hx' _
              exact (hx hx').elim
          have hiff2 :
              (∃ i : Fin r, x = (valiantXorPairs φ ⟨i.1, Nat.lt_of_lt_of_le i.2 hr'⟩).2.1 ∧
                b ⟨i.1, Nat.lt_of_lt_of_le i.2 hr'⟩ = true) ↔
              (∃ i : Fin (r + 1), x = (valiantXorPairs φ ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩).2.1 ∧
                b ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ = true) := by
            constructor
            · rintro ⟨i, h1, h2⟩; exact ⟨i.castSucc, h1, h2⟩
            · rintro ⟨i, h1, h2⟩
              refine Fin.lastCases ?_ (fun j h1' h2' => ⟨j, h1', h2'⟩) i h1 h2
              intro _ hbt
              exact Bool.noConfusion (hbf.symm.trans hbt)
          by_cases h1 : ∃ i : Fin r, x = (valiantXorPairs φ ⟨i.1, Nat.lt_of_lt_of_le i.2 hr'⟩).1.1 ∧
              b ⟨i.1, Nat.lt_of_lt_of_le i.2 hr'⟩ = false
          · rw [dif_pos h1, dif_pos (hiff1.mp h1)]
            have hch :
                (⟨(Classical.choose h1).1, Nat.lt_of_lt_of_le (Classical.choose h1).2 hr'⟩ :
                  Fin (3 * φ.clauses.length)) =
                ⟨(Classical.choose (hiff1.mp h1)).1,
                  Nat.lt_of_lt_of_le (Classical.choose (hiff1.mp h1)).2 hr⟩ := by
              by_contra hne
              exact (hdisj.2 _ _ hne).1
                ((Classical.choose_spec h1).1.symm.trans (Classical.choose_spec (hiff1.mp h1)).1)
            dsimp only
            rw [hch]
          · rw [dif_neg h1, dif_neg (mt hiff1.mpr h1)]
            by_cases h2 : ∃ i : Fin r, x = (valiantXorPairs φ ⟨i.1, Nat.lt_of_lt_of_le i.2 hr'⟩).2.1 ∧
                b ⟨i.1, Nat.lt_of_lt_of_le i.2 hr'⟩ = true
            · rw [dif_pos h2, dif_pos (hiff2.mp h2)]
              have hch :
                  (⟨(Classical.choose h2).1, Nat.lt_of_lt_of_le (Classical.choose h2).2 hr'⟩ :
                    Fin (3 * φ.clauses.length)) =
                  ⟨(Classical.choose (hiff2.mp h2)).1,
                    Nat.lt_of_lt_of_le (Classical.choose (hiff2.mp h2)).2 hr⟩ := by
                by_contra hne
                exact (hdisj.2 _ _ hne).2.2.2
                  ((Classical.choose_spec h2).1.symm.trans (Classical.choose_spec (hiff2.mp h2)).1)
              dsimp only
              rw [hch]
            · rw [dif_neg h2, dif_neg (mt hiff2.mpr h2)]
  ext x y
  have hx := congrFun (hrow (3 * φ.clauses.length) le_rfl x) y
  simp only [Fin.eta] at hx
  rw [hx]
  obtain ⟨sx, rfl⟩ := (valiantBaseEquiv φ).surjective x
  obtain ⟨sy, rfl⟩ := (valiantBaseEquiv φ).surjective y
  cases sx with
  | inl vp =>
    rcases vp with ⟨v, s⟩
    have hno2 : ¬ ∃ i : Fin (3 * φ.clauses.length),
        valiantBaseEquiv φ (Sum.inl (v, s)) = (valiantXorPairs φ i).2.1 ∧ b i = true := by
      rintro ⟨i, hi, _⟩
      exact Sum.inl_ne_inr ((valiantBaseEquiv φ).injective hi)
    by_cases hs : s.1 < 3 * φ.clauses.length
    · let idx : Fin (3 * φ.clauses.length) := ⟨s.1, hs⟩
      by_cases hvar : (flatLit φ idx).var = v
      · by_cases hb : b idx = false
        · have hex1 : ∃ i : Fin (3 * φ.clauses.length),
              valiantBaseEquiv φ (Sum.inl (v, s)) = (valiantXorPairs φ i).1.1 ∧ b i = false := by
            refine ⟨idx, ?_, hb⟩
            simp [valiantXorPairs, hvar, idx]
          rw [dif_pos hex1]
          have hch : Classical.choose hex1 = idx := by
            have h1 := Sum.inl.inj ((valiantBaseEquiv φ).injective (Classical.choose_spec hex1).1)
            exact Fin.ext (congrArg (fun p => p.2.1) h1).symm
          rw [hch]
          cases sy with
          | inl wq =>
            rcases wq with ⟨w, q⟩
            simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁,
              blockDiagProd, varTrackChoice, dif_pos hs, varSlotSpec]
            have hvar' : (flatLit φ ⟨s.1, hs⟩).var = v := hvar
            have hb' : b ⟨s.1, hs⟩ = false := hb
            rw [if_pos hvar']
            have htarget : (valiantXorPairs φ idx).1.2 =
                valiantBaseEquiv φ (Sum.inl (v, if (flatLit φ idx).pos then cycleNext _ s else s)) := by
              simp [valiantXorPairs, hvar, idx]
            rw [htarget]
            by_cases hw : v = w
            · subst hw
              simp only [ite_true]
              cases hpos : (flatLit φ ⟨s.1, hs⟩).pos
              · simp only [Bool.false_eq_true, ite_false, hb']
                by_cases hq : q = s
                · subst hq; simp
                · rw [if_neg hq, Pi.single_eq_of_ne]
                  intro heq; exact hq (congrArg Prod.snd (Sum.inl.inj ((valiantBaseEquiv φ).injective heq)))
              · simp only [ite_true, hb', Bool.false_eq_true, ite_false]
                by_cases hq : q = cycleNext _ s
                · subst hq; simp
                · rw [if_neg hq, Pi.single_eq_of_ne]
                  intro heq; exact hq (congrArg Prod.snd (Sum.inl.inj ((valiantBaseEquiv φ).injective heq)))
            · simp only [if_neg hw]
              rw [Pi.single_eq_of_ne]
              intro heq; exact hw (congrArg Prod.fst (Sum.inl.inj ((valiantBaseEquiv φ).injective heq))).symm
          | inr cq =>
            simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂,
              Matrix.zero_apply]
            rw [Pi.single_eq_of_ne]
            intro heq; exact Sum.inr_ne_inl ((valiantBaseEquiv φ).injective heq)
        · have hbt : b idx = true := Bool.eq_true_of_not_eq_false hb
          have hno1 : ¬ ∃ i : Fin (3 * φ.clauses.length),
              valiantBaseEquiv φ (Sum.inl (v, s)) = (valiantXorPairs φ i).1.1 ∧ b i = false := by
            rintro ⟨i, hi, hbi⟩
            have h1 := Sum.inl.inj ((valiantBaseEquiv φ).injective hi)
            have hi_eq : i = idx := Fin.ext (congrArg (fun p => p.2.1) h1).symm
            rw [hi_eq, hbt] at hbi
            exact Bool.noConfusion hbi
          rw [dif_neg hno1, dif_neg hno2]
          cases sy with
          | inl wq =>
            rcases wq with ⟨w, q⟩
            simp only [valiantBaseMatrix, Matrix.submatrix_apply, Equiv.symm_apply_apply,
              Matrix.fromBlocks_apply₁₁, blockDiagProd, varTrackMatrix, varTrackChoice,
              dif_pos hs, varSlotSpec]
            have hvar' : (flatLit φ ⟨s.1, hs⟩).var = v := hvar
            have hbt' : b ⟨s.1, hs⟩ = true := hbt
            rw [if_pos hvar']
            by_cases hw : v = w
            · subst hw; cases (flatLit φ ⟨s.1, hs⟩).pos <;> simp [hbt']
            · simp [hw]
          | inr cq =>
            simp [valiantBaseMatrix]
      · have hno1 : ¬ ∃ i : Fin (3 * φ.clauses.length),
            valiantBaseEquiv φ (Sum.inl (v, s)) = (valiantXorPairs φ i).1.1 ∧ b i = false := by
          rintro ⟨i, hi, _⟩
          have h1 := Sum.inl.inj ((valiantBaseEquiv φ).injective hi)
          have hi_eq : i = idx := Fin.ext (congrArg (fun p => p.2.1) h1).symm
          rw [hi_eq] at h1
          exact hvar (congrArg Prod.fst h1).symm
        rw [dif_neg hno1, dif_neg hno2]
        cases sy with
        | inl wq =>
          rcases wq with ⟨w, q⟩
          simp only [valiantBaseMatrix, Matrix.submatrix_apply, Equiv.symm_apply_apply,
            Matrix.fromBlocks_apply₁₁, blockDiagProd, varTrackMatrix, varTrackChoice,
            dif_pos hs, varSlotSpec]
          have hvar' : (flatLit φ ⟨s.1, hs⟩).var ≠ v := hvar
          rw [if_neg hvar']
        | inr cq =>
          simp [valiantBaseMatrix]
    · have hno1 : ¬ ∃ i : Fin (3 * φ.clauses.length),
          valiantBaseEquiv φ (Sum.inl (v, s)) = (valiantXorPairs φ i).1.1 ∧ b i = false := by
        rintro ⟨i, hi, _⟩
        have h1 := Sum.inl.inj ((valiantBaseEquiv φ).injective hi)
        have hval : s.1 = i.1 := congrArg (fun p => p.2.1) h1
        omega
      rw [dif_neg hno1, dif_neg hno2]
      cases sy with
      | inl wq =>
        rcases wq with ⟨w, q⟩
        simp only [valiantBaseMatrix, Matrix.submatrix_apply, Equiv.symm_apply_apply,
          Matrix.fromBlocks_apply₁₁, blockDiagProd, varTrackMatrix, varTrackChoice, dif_neg hs]
      | inr cq =>
        simp [valiantBaseMatrix]
  | inr cp =>
    rcases cp with ⟨c, j⟩
    have hno1 : ¬ ∃ i : Fin (3 * φ.clauses.length),
        valiantBaseEquiv φ (Sum.inr (c, j)) = (valiantXorPairs φ i).1.1 ∧ b i = false := by
      rintro ⟨i, hi, _⟩
      exact Sum.inr_ne_inl ((valiantBaseEquiv φ).injective hi)
    rw [dif_neg hno1]
    by_cases hj : j.1 < 3
    · let j3 : Fin 3 := ⟨j.1, hj⟩
      let idx : Fin (3 * φ.clauses.length) := finProdFinEquiv (j3, c)
      by_cases hb : b idx = true
      · have hex2 : ∃ i : Fin (3 * φ.clauses.length),
            valiantBaseEquiv φ (Sum.inr (c, j)) = (valiantXorPairs φ i).2.1 ∧ b i = true := by
          refine ⟨idx, ?_, hb⟩
          simp [valiantXorPairs, idx, j3]
        rw [dif_pos hex2]
        have hch : Classical.choose hex2 = idx := by
          have h1 := Sum.inr.inj ((valiantBaseEquiv φ).injective (Classical.choose_spec hex2).1)
          have hc' : c = (finProdFinEquiv.symm (Classical.choose hex2)).2 := congrArg Prod.fst h1
          have hj' : j3 = (finProdFinEquiv.symm (Classical.choose hex2)).1 :=
            Fin.ext (congrArg (fun p => p.2.1) h1)
          have hp : (j3, c) = finProdFinEquiv.symm (Classical.choose hex2) := Prod.ext hj' hc'
          exact (finProdFinEquiv.eq_symm_apply.mp hp).symm
        rw [hch]
        have htarget : (valiantXorPairs φ idx).2.2 = valiantBaseEquiv φ (Sum.inr (c, j)) := by
          simp [valiantXorPairs, idx, j3]
        rw [htarget]
        cases sy with
        | inl wq =>
          simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁,
            Matrix.zero_apply]
          rw [Pi.single_eq_of_ne]
          intro heq; exact Sum.inl_ne_inr ((valiantBaseEquiv φ).injective heq)
        | inr dq =>
          rcases dq with ⟨d, k⟩
          simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₂,
            blockDiagProd, clauseChoice, dif_pos hj]
          have hb' : b (finProdFinEquiv (⟨j.1, hj⟩, c)) = true := hb
          rw [if_pos hb']
          by_cases hcd : c = d
          · subst hcd
            simp only [ite_true]
            by_cases hkj : k = j
            · subst hkj; simp
            · rw [if_neg hkj, Pi.single_eq_of_ne]
              intro heq; exact hkj (congrArg Prod.snd (Sum.inr.inj ((valiantBaseEquiv φ).injective heq)))
          · rw [if_neg hcd, Pi.single_eq_of_ne]
            intro heq; exact hcd (congrArg Prod.fst (Sum.inr.inj ((valiantBaseEquiv φ).injective heq))).symm
      · have hbf : b idx = false := Bool.eq_false_iff.mpr hb
        have hno2 : ¬ ∃ i : Fin (3 * φ.clauses.length),
            valiantBaseEquiv φ (Sum.inr (c, j)) = (valiantXorPairs φ i).2.1 ∧ b i = true := by
          rintro ⟨i, hi, hbi⟩
          have h1 := Sum.inr.inj ((valiantBaseEquiv φ).injective hi)
          have hc' : c = (finProdFinEquiv.symm i).2 := congrArg Prod.fst h1
          have hj' : j3 = (finProdFinEquiv.symm i).1 := Fin.ext (congrArg (fun p => p.2.1) h1)
          have hi_eq : i = idx := (finProdFinEquiv.eq_symm_apply.mp (Prod.ext hj' hc')).symm
          rw [hi_eq, hbf] at hbi
          exact Bool.noConfusion hbi
        rw [dif_neg hno2]
        cases sy with
        | inl wq => simp [valiantBaseMatrix]
        | inr dq =>
          rcases dq with ⟨d, k⟩
          simp only [valiantBaseMatrix, Matrix.submatrix_apply, Equiv.symm_apply_apply,
            Matrix.fromBlocks_apply₂₂, blockDiagProd, clauseChoice, dif_pos hj]
          have hbf' : b (finProdFinEquiv (⟨j.1, hj⟩, c)) = false := hbf
          rw [hbf']
          simp
    · have hno2 : ¬ ∃ i : Fin (3 * φ.clauses.length),
          valiantBaseEquiv φ (Sum.inr (c, j)) = (valiantXorPairs φ i).2.1 ∧ b i = true := by
        rintro ⟨i, hi, _⟩
        have h1 := Sum.inr.inj ((valiantBaseEquiv φ).injective hi)
        have hv : j.1 = (finProdFinEquiv.symm i).1.1 := congrArg (fun p => p.2.1) h1
        have hlt := (finProdFinEquiv.symm i).1.2
        omega
      rw [dif_neg hno2]
      cases sy with
      | inl wq => simp [valiantBaseMatrix]
      | inr dq =>
        rcases dq with ⟨d, k⟩
        simp [valiantBaseMatrix, blockDiagProd, clauseChoice, dif_neg hj]

/-- **Master Valiant Identity (Valiant 1979)**:
For EVERY 3-CNF formula `φ`, the permanent of the explicit integer matrix `valiantMatrix φ`
equals `4 ^ (3 * φ.clauses.length) * numSatAssignments φ` identically. -/
theorem valiant_permanent_eq (φ : CNF3) :
    (valiantMatrix φ).permanent =
      (4 : ℤ) ^ (3 * φ.clauses.length) * (numSatAssignments φ : ℤ) := by
  unfold valiantMatrix
  rw [permanent_iterXorCoupled (3 * φ.clauses.length) (valiantBaseMatrix φ) (valiantXorPairs φ)
    (valiantXorPairs_disjoint φ)]
  congr 1
  -- Evaluate each term in the sum over `b : Fin (3 * m) → Bool`
  have hterm : ∀ b : Fin (3 * φ.clauses.length) → Bool,
      (applyXorChoice (valiantBaseMatrix φ) (valiantXorPairs φ) b).permanent =
      (∑ a : Fin φ.numVars → Bool,
        if (∀ idx : Fin (3 * φ.clauses.length), b idx = !(evalLit a (flatLit φ idx)))
        then (1 : ℤ) else 0) *
      (∏ c : Fin φ.clauses.length,
        (clauseChoice fun j : Fin 3 => b (finProdFinEquiv (j, c))).permanent) := by
    intro b
    rw [applyXorChoice_valiantBaseMatrix, permanent_submatrix_equiv, permanent_fromBlocks_zero,
      permanent_blockDiagProd, permanent_blockDiagProd]
    congr 1
    have hvar :
        (∏ v : Fin φ.numVars, (varTrackChoice (varSlotSpec φ v) b).permanent) =
        ∏ v : Fin φ.numVars, ∑ bit : Bool,
          if ∀ idx : Fin (3 * φ.clauses.length), (flatLit φ idx).var = v →
              b idx = !(if (flatLit φ idx).pos then bit else !bit)
          then (1 : ℤ) else 0 := by
      apply Finset.prod_congr rfl
      intro v _
      rw [permanent_varTrackChoice]
      apply Finset.sum_congr rfl
      intro bit _
      congr 1
      apply propext
      constructor
      · intro h idx hvar
        exact h idx (flatLit φ idx).pos (by simp [varSlotSpec, hvar])
      · intro h idx pos hsp
        unfold varSlotSpec at hsp
        dsimp only at hsp
        by_cases hvar : (flatLit φ idx).var = v
        · rw [if_pos hvar] at hsp
          simp only [Option.some.injEq] at hsp
          subst hsp
          exact h idx hvar
        · rw [if_neg hvar] at hsp
          cases hsp
    rw [hvar, Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hall : ∀ idx : Fin (3 * φ.clauses.length), b idx = !(evalLit a (flatLit φ idx))
    · rw [if_pos hall]
      apply Finset.prod_eq_one
      intro v _
      rw [if_pos]
      intro idx hv
      have := hall idx
      simpa [evalLit, hv] using this
    · rw [if_neg hall]
      push Not at hall
      rcases hall with ⟨idx, hidx⟩
      refine Finset.prod_eq_zero (Finset.mem_univ (flatLit φ idx).var) ?_
      rw [if_neg]
      intro h
      exact hidx (by simpa [evalLit] using h idx rfl)
  simp_rw [hterm, Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold numSatAssignments
  have hcast :
      ((Finset.univ.filter fun a : Fin φ.numVars → Bool => evalCNF3 φ a = true).card : ℤ) =
      ∑ a : Fin φ.numVars → Bool, if evalCNF3 φ a = true then (1 : ℤ) else 0 := by
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> simp
  rw [hcast]
  apply Finset.sum_congr rfl
  intro a _
  let ba : Fin (3 * φ.clauses.length) → Bool := fun idx => !(evalLit a (flatLit φ idx))
  rw [Finset.sum_eq_single ba]
  · rw [if_pos (fun _ => rfl), one_mul]
    have hprod :
        (∏ c : Fin φ.clauses.length,
          (clauseChoice fun j : Fin 3 => ba (finProdFinEquiv (j, c))).permanent) =
        ∏ c : Fin φ.clauses.length,
          if evalClause3 a (φ.clauses.get c) = true then (1 : ℤ) else 0 := by
      apply Finset.prod_congr rfl
      intro c _
      rw [permanent_clauseChoice]
      have hbool :
          (!(ba (finProdFinEquiv (0, c)) && ba (finProdFinEquiv (1, c)) &&
            ba (finProdFinEquiv (2, c)))) =
          evalClause3 a (φ.clauses.get c) := by
        simp only [ba, flatLit, Equiv.symm_apply_apply, evalClause3, Bool.not_and, Bool.not_not]
      rw [hbool]
    rw [hprod]
    by_cases hsat : evalCNF3 φ a = true
    · rw [if_pos hsat]
      rw [evalCNF3_eq_true_iff] at hsat
      apply Finset.prod_eq_one
      intro c _
      rw [if_pos (hsat c)]
    · rw [if_neg hsat]
      rw [evalCNF3_eq_true_iff] at hsat
      push Not at hsat
      rcases hsat with ⟨c, hc⟩
      refine Finset.prod_eq_zero (Finset.mem_univ c) ?_
      rw [if_neg hc]
  · intro b _ hne
    have hnot : ¬ (∀ idx : Fin (3 * φ.clauses.length), b idx = !(evalLit a (flatLit φ idx))) := by
      intro h
      exact hne (funext h)
    rw [if_neg hnot, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Corollary: `(valiantMatrix φ).permanent = 0` iff `φ` is unsatisfiable. -/
theorem valiant_permanent_eq_zero_iff_unsat (φ : CNF3) :
    (valiantMatrix φ).permanent = 0 ↔ ¬ ∃ a : Fin φ.numVars → Bool, evalCNF3 φ a = true := by
  rw [valiant_permanent_eq, mul_eq_zero, Int.natCast_eq_zero, numSatAssignments_eq_zero_iff_unsat]
  have h4 : (4 : ℤ) ^ (3 * φ.clauses.length) ≠ 0 := by positivity
  simp [h4]

/-!
## Section 4: Signed `ℤ` → Nonnegative `ℕ` → `{0, 1}` Permanent Reductions
-/

/-! ### 4A. Signed-to-Nonnegative Modular Reduction (`ℤ → ℕ`) -/

/-- Upper bound on the magnitude of the permanent of an `N × N` integer matrix with entries in
`[-B, B]`: `|A.permanent| ≤ N! * B ^ N`. -/
theorem permanent_abs_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℤ) (B : ℤ)
    (hB : 0 ≤ B) (hbound : ∀ i j, |A i j| ≤ B) :
    |A.permanent| ≤ (N.factorial : ℤ) * B ^ N := by
  rw [permanent_eq_sum_cycleCovers]
  calc
    |∑ σ : Equiv.Perm (Fin N), ∏ i : Fin N, A i (σ i)|
      ≤ ∑ σ : Equiv.Perm (Fin N), |∏ i : Fin N, A i (σ i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin N), B ^ N := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have hprod_le : ∀ (s : Finset (Fin N)),
            |∏ i ∈ s, A i (σ i)| ≤ B ^ s.card := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp
          | cons i s hi ih =>
            rw [Finset.prod_cons, Finset.card_cons, pow_succ', abs_mul]
            exact mul_le_mul (hbound i (σ i)) ih (abs_nonneg _) hB
        simpa using hprod_le Finset.univ
    _ = (N.factorial : ℤ) * B ^ N := by
        simp [Fintype.card_perm, Fintype.card_fin]

/-- Entrywise nonnegative residue matrix modulo `M`: each entry `A i j : ℤ` is mapped to its
canonical representative in `[0, M - 1]` via `Int.emod`. -/
def modMatrix {V : Type*} (M : ℕ) (A : Matrix V V ℤ) : Matrix V V ℕ :=
  fun i j => (A i j % (M : ℤ)).toNat

/-- Every entry of `modMatrix M A` is strictly less than `M` whenever `0 < M`. -/
theorem modMatrix_lt {V : Type*} {M : ℕ} (hM : 0 < M) (A : Matrix V V ℤ) (i j : V) :
    modMatrix M A i j < M := by
  unfold modMatrix
  have hM' : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM
  have hlt : A i j % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos _ hM'
  omega

/-- Each entry of `modMatrix M A` is congruent to `A i j` modulo `M`. -/
theorem modMatrix_cast_modEq {V : Type*} {M : ℕ} (hM : 0 < M) (A : Matrix V V ℤ) (i j : V) :
    ((modMatrix M A i j : ℕ) : ℤ) ≡ A i j [ZMOD (M : ℤ)] := by
  unfold modMatrix
  have hM' : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM
  have hnn : 0 ≤ A i j % (M : ℤ) := Int.emod_nonneg _ (ne_of_gt hM')
  rw [Int.toNat_of_nonneg hnn]
  exact Int.mod_modEq (A i j) (M : ℤ)

/-- The permanent of `modMatrix M A` (cast to `ℤ`) is congruent to `A.permanent` modulo `M`. -/
theorem permanent_modMatrix_modEq {V : Type*} [DecidableEq V] [Fintype V]
    {M : ℕ} (hM : 0 < M) (A : Matrix V V ℤ) :
    ((modMatrix M A).permanent : ℤ) ≡ A.permanent [ZMOD (M : ℤ)] := by
  rw [permanent_eq_sum_cycleCovers, permanent_eq_sum_cycleCovers, Nat.cast_sum]
  have hsum : ∀ (s : Finset (Equiv.Perm V)),
      (∑ σ ∈ s, ((∏ i : V, modMatrix M A i (σ i) : ℕ) : ℤ)) ≡
      (∑ σ ∈ s, ∏ i : V, A i (σ i)) [ZMOD (M : ℤ)] := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons σ s hσ ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      refine Int.ModEq.add ?_ ih
      rw [Nat.cast_prod]
      have hprod : ∀ (t : Finset V),
          (∏ i ∈ t, ((modMatrix M A i (σ i) : ℕ) : ℤ)) ≡
          (∏ i ∈ t, A i (σ i)) [ZMOD (M : ℤ)] := by
        intro t
        induction t using Finset.cons_induction with
        | empty => simp
        | cons i t hi iht =>
          rw [Finset.prod_cons, Finset.prod_cons]
          exact Int.ModEq.mul (modMatrix_cast_modEq hM A i (σ i)) iht
      exact hprod Finset.univ
  exact hsum Finset.univ

/-- Signed recovery map from a residue `r ∈ [0, M - 1]` to `(-(M/2), M/2)`. -/
def recoverSignedPerm (M r : ℕ) : ℤ :=
  if 2 * r < M then (r : ℤ) else (r : ℤ) - (M : ℤ)

/-- **Exact Signed-to-Nonnegative Recovery Theorem**:
For any `N × N` integer matrix `A` with entries in `[-B, B]` and any modulus
`M > 2 * N! * B ^ N`, the exact signed permanent `A.permanent` is uniquely recovered from
`(modMatrix M A).permanent % M`. -/
theorem recoverSignedPerm_permanent_modMatrix {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℤ) (B : ℤ) (M : ℕ)
    (hB : 0 ≤ B) (hbound : ∀ i j, |A i j| ≤ B)
    (hM_big : 2 * (N.factorial : ℤ) * B ^ N < (M : ℤ)) :
    recoverSignedPerm M ((modMatrix M A).permanent % M) = A.permanent := by
  have habs : |A.permanent| ≤ (N.factorial : ℤ) * B ^ N :=
    permanent_abs_le A B hB hbound
  have hfac : (0 : ℤ) ≤ (N.factorial : ℤ) * B ^ N := by positivity
  have h2bound : 2 * |A.permanent| < (M : ℤ) := by linarith
  have hM_pos : 0 < M := by
    have : (0 : ℤ) < (M : ℤ) := by linarith [abs_nonneg A.permanent]
    exact Int.natCast_pos.mp this
  have hmod : ((modMatrix M A).permanent : ℤ) ≡ A.permanent [ZMOD (M : ℤ)] :=
    permanent_modMatrix_modEq hM_pos A
  have hrem_eq : (((modMatrix M A).permanent % M : ℕ) : ℤ) = A.permanent % (M : ℤ) := by
    rw [Int.natCast_emod]
    exact hmod
  unfold recoverSignedPerm
  by_cases hnn : 0 ≤ A.permanent
  · have h2 : 2 * A.permanent < (M : ℤ) := by
      rw [abs_of_nonneg hnn] at h2bound; exact h2bound
    have hlt : A.permanent < (M : ℤ) := by omega
    have hrem : (((modMatrix M A).permanent % M : ℕ) : ℤ) = A.permanent := by
      rw [hrem_eq, Int.emod_eq_of_lt hnn hlt]
    rw [if_pos (by omega)]
    exact hrem
  · push Not at hnn
    have h2neg : 2 * (-A.permanent) < (M : ℤ) := by
      rw [abs_of_neg hnn] at h2bound; exact h2bound
    have hrem : (((modMatrix M A).permanent % M : ℕ) : ℤ) = A.permanent + (M : ℤ) := by
      rw [hrem_eq]
      have hadd : A.permanent % (M : ℤ) = (A.permanent + (M : ℤ)) % (M : ℤ) := by
        rw [Int.add_emod_right]
      rw [hadd, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [if_neg (by omega)]
    omega

/-! ### 4B. General Nonnegative `ℕ` → `{0, 1}` Parsimonious Matrix Reduction -/

/-- `addBinaryEdge k B u v w` leaves every original entry `(i, j) ≠ (u, v)` unchanged. -/
theorem addBinaryEdge_eq_of_lt (k : ℕ) :
    ∀ {n : ℕ} (B : Matrix (Fin n) (Fin n) ℕ) (u v : Fin n) (w : ℕ)
      (i j : Fin (n + 2 * k)) (hi : i.1 < n) (hj : j.1 < n),
      (⟨i.1, hi⟩ ≠ u ∨ ⟨j.1, hj⟩ ≠ v) →
      addBinaryEdge k B u v w i j = B ⟨i.1, hi⟩ ⟨j.1, hj⟩ := by
  induction k with
  | zero =>
    intro n B u v w i j hi hj hne
    unfold addBinaryEdge addEntry
    have hneq : ¬ (i = u ∧ j = v) := by
      rintro ⟨rfl, rfl⟩
      rcases hne with h | h <;> exact h rfl
    rw [if_neg hneq]
    rfl
  | succ k ih =>
    intro n B u v w i j hi hj hne
    unfold addBinaryEdge
    dsimp only
    rw [Matrix.submatrix_apply]
    let A₁ := addEntry B u v (w % 2)
    let A₂ := addPath2Fin A₁ u v 1 0
    let A₃ := addPath2Fin A₂ u.castSucc (Fin.last n) 1 1
    let z : Fin (n + 2) := (Fin.last n).castSucc
    let v' : Fin (n + 2) := v.castSucc.castSucc
    have hi2 : (finCongr (by omega) i : Fin (n + 2 + 2 * k)).1 < n + 2 := by
      simp only [finCongr_apply, Fin.val_cast]; omega
    have hj2 : (finCongr (by omega) j : Fin (n + 2 + 2 * k)).1 < n + 2 := by
      simp only [finCongr_apply, Fin.val_cast]; omega
    have hnez : (⟨(finCongr (by omega) i : Fin (n + 2 + 2 * k)).1, hi2⟩ : Fin (n + 2)) ≠ z := by
      intro heq
      have hval := congrArg Fin.val heq
      simp only [finCongr_apply, Fin.val_cast, z, Fin.val_castSucc, Fin.val_last] at hval
      omega
    rw [ih A₃ z v' (w / 2) _ _ hi2 hj2 (Or.inl hnez)]
    have hi_eq : (⟨(finCongr (by omega) i : Fin (n + 2 + 2 * k)).1, hi2⟩ : Fin (n + 2)) =
        (⟨i.1, hi⟩ : Fin n).castSucc.castSucc := by
      ext; simp
    have hj_eq : (⟨(finCongr (by omega) j : Fin (n + 2 + 2 * k)).1, hj2⟩ : Fin (n + 2)) =
        (⟨j.1, hj⟩ : Fin n).castSucc.castSucc := by
      ext; simp
    rw [hi_eq, hj_eq]
    simp only [A₃, A₂, addPath2Fin, Fin.lastCases_castSucc]
    unfold A₁ addEntry
    have hneq : ¬ ((⟨i.1, hi⟩ : Fin n) = u ∧ (⟨j.1, hj⟩ : Fin n) = v) := by
      rintro ⟨h1, h2⟩
      rcases hne with h | h
      · exact h h1
      · exact h h2
    rw [if_neg hneq]

/-- Every entry of `addBinaryEdge k B u v w` that is EITHER at `(u, v)` OR outside the top-left
`n × n` block lies in `{0, 1}`, whenever `B u v = 0` and `w < 2 ^ (k + 1)`. -/
theorem addBinaryEdge_zero_or_one_of_other (k : ℕ) :
    ∀ {n : ℕ} (B : Matrix (Fin n) (Fin n) ℕ) (u v : Fin n) (w : ℕ),
      B u v = 0 → w < 2 ^ (k + 1) →
      ∀ (i j : Fin (n + 2 * k)),
        (∀ (hi : i.1 < n) (hj : j.1 < n), ⟨i.1, hi⟩ = u ∧ ⟨j.1, hj⟩ = v) →
        addBinaryEdge k B u v w i j = 0 ∨ addBinaryEdge k B u v w i j = 1 := by
  induction k with
  | zero =>
    intro n B u v w huv hw i j hother
    have h1 := hother i.2 j.2
    have hi_eq : i = u := by simpa [Fin.eta] using h1.1
    have hj_eq : j = v := by simpa [Fin.eta] using h1.2
    subst hi_eq; subst hj_eq
    unfold addBinaryEdge addEntry
    rw [if_pos ⟨rfl, rfl⟩, huv, zero_add]
    omega
  | succ k ih =>
    intro n B u v w huv hw i j hother
    unfold addBinaryEdge
    dsimp only
    rw [Matrix.submatrix_apply]
    let A₁ := addEntry B u v (w % 2)
    let A₂ := addPath2Fin A₁ u v 1 0
    let A₃ := addPath2Fin A₂ u.castSucc (Fin.last n) 1 1
    let z : Fin (n + 2) := (Fin.last n).castSucc
    let v' : Fin (n + 2) := v.castSucc.castSucc
    let i' : Fin (n + 2 + 2 * k) := finCongr (by omega) i
    let j' : Fin (n + 2 + 2 * k) := finCongr (by omega) j
    change addBinaryEdge k A₃ z v' (w / 2) i' j' = 0 ∨
      addBinaryEdge k A₃ z v' (w / 2) i' j' = 1
    by_cases hcase : ∃ (hi2 : i'.1 < n + 2) (hj2 : j'.1 < n + 2),
        (⟨i'.1, hi2⟩ : Fin (n + 2)) ≠ z ∨ (⟨j'.1, hj2⟩ : Fin (n + 2)) ≠ v'
    · rcases hcase with ⟨hi2, hj2, hne⟩
      rw [addBinaryEdge_eq_of_lt k A₃ z v' (w / 2) i' j' hi2 hj2 hne]
      have hi'_val : i'.1 = i.1 := by simp [i']
      have hj'_val : j'.1 = j.1 := by simp [j']
      let r : Fin (n + 2) := ⟨i'.1, hi2⟩
      let c : Fin (n + 2) := ⟨j'.1, hj2⟩
      change A₃ r c = 0 ∨ A₃ r c = 1
      by_cases hr1 : r = Fin.last (n + 1)
      · rw [hr1]
        refine Fin.lastCases ?_ ?_ c
        · simp [A₃, addPath2Fin]
        · intro c'
          simp only [A₃, addPath2Fin, Fin.lastCases_last, Fin.lastCases_castSucc]
          split_ifs <;> simp
      · have hr_lt1 : r.1 < n + 1 := by
          have := r.2
          have : r.1 ≠ n + 1 := fun h => hr1 (Fin.ext h)
          omega
        let r' : Fin (n + 1) := ⟨r.1, hr_lt1⟩
        have hr_eq : r = r'.castSucc := by ext; rfl
        rw [hr_eq]
        by_cases hc1 : c = Fin.last (n + 1)
        · rw [hc1]
          simp only [A₃, addPath2Fin, Fin.lastCases_castSucc, Fin.lastCases_last]
          split_ifs <;> simp
        · have hc_lt1 : c.1 < n + 1 := by
            have := c.2
            have : c.1 ≠ n + 1 := fun h => hc1 (Fin.ext h)
            omega
          let c' : Fin (n + 1) := ⟨c.1, hc_lt1⟩
          have hc_eq : c = c'.castSucc := by ext; rfl
          rw [hc_eq]
          simp only [A₃, addPath2Fin, Fin.lastCases_castSucc]
          by_cases hr0 : r' = Fin.last n
          · rw [hr0]
            refine Fin.lastCases ?_ ?_ c'
            · simp [A₂, addPath2Fin]
            · intro c''
              simp only [A₂, addPath2Fin, Fin.lastCases_last, Fin.lastCases_castSucc]
              split_ifs <;> simp
          · have hr_lt0 : r'.1 < n := by
              have := r'.2
              have : r'.1 ≠ n := fun h => hr0 (Fin.ext h)
              omega
            let r'' : Fin n := ⟨r'.1, hr_lt0⟩
            have hr'_eq : r' = r''.castSucc := by ext; rfl
            rw [hr'_eq]
            by_cases hc0 : c' = Fin.last n
            · rw [hc0]
              simp only [A₂, addPath2Fin, Fin.lastCases_castSucc, Fin.lastCases_last]
              split_ifs <;> simp
            · have hc_lt0 : c'.1 < n := by
                have := c'.2
                have : c'.1 ≠ n := fun h => hc0 (Fin.ext h)
                omega
              let c'' : Fin n := ⟨c'.1, hc_lt0⟩
              have hc'_eq : c' = c''.castSucc := by ext; rfl
              rw [hc'_eq]
              simp only [A₂, addPath2Fin, Fin.lastCases_castSucc]
              have hi_lt : i.1 < n := by simpa [r', r, hi'_val] using hr_lt0
              have hj_lt : j.1 < n := by simpa [c', c, hj'_val] using hc_lt0
              have huv_eq := hother hi_lt hj_lt
              have hr_u : r'' = u := by
                ext; simpa [r'', r', r, hi'_val] using congrArg Fin.val huv_eq.1
              have hc_v : c'' = v := by
                ext; simpa [c'', c', c, hj'_val] using congrArg Fin.val huv_eq.2
              rw [hr_u, hc_v]
              simp only [A₁, addEntry, and_self, ite_true, huv, zero_add]
              omega
    · have hA3_zero : A₃ z v' = 0 := by
        simp [A₃, A₂, z, v', addPath2Fin]
      have hq : w / 2 < 2 ^ (k + 1) := by
        have hpow : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by rw [pow_succ, mul_comm]
        omega
      refine ih A₃ z v' (w / 2) hA3_zero hq i' j' ?_
      intro hi2 hj2
      by_contra hnot
      have hne : (⟨i'.1, hi2⟩ : Fin (n + 2)) ≠ z ∨ (⟨j'.1, hj2⟩ : Fin (n + 2)) ≠ v' := by
        tauto
      exact hcase ⟨hi2, hj2, hne⟩

/-- Stepwise replacement of the first `r` entries (in `finProdFinEquiv` order) of a nonnegative
integer matrix `A : Matrix (Fin N) (Fin N) ℕ` by `k`-bit binary `{0, 1}` gadgets. -/
def toZeroOneMatrixAux (k : ℕ) {N : ℕ} (A : Matrix (Fin N) (Fin N) ℕ) :
    (r : ℕ) → r ≤ N * N →
    Matrix (Fin (N + 2 * k * r)) (Fin (N + 2 * k * r)) ℕ
  | 0, _ => A
  | r + 1, hr =>
    let prev := toZeroOneMatrixAux k A r (Nat.le_of_succ_le hr)
    let p : Fin N × Fin N := finProdFinEquiv.symm ⟨r, hr⟩
    let u : Fin (N + 2 * k * r) := Fin.castAdd (2 * k * r) p.1
    let v : Fin (N + 2 * k * r) := Fin.castAdd (2 * k * r) p.2
    let w : ℕ := prev u v
    let cleared := setEntry prev u v 0
    let next := addBinaryEdge k cleared u v w
    next.submatrix (finCongr (by ring)) (finCongr (by ring))

/-- `toZeroOneMatrixAux` preserves the permanent at every step `r ≤ N * N`. -/
theorem permanent_toZeroOneMatrixAux (k : ℕ) {N : ℕ} (A : Matrix (Fin N) (Fin N) ℕ) :
    ∀ (r : ℕ) (hr : r ≤ N * N),
      (toZeroOneMatrixAux k A r hr).permanent = A.permanent
  | 0, _ => rfl
  | r + 1, hr => by
    unfold toZeroOneMatrixAux
    dsimp only
    rw [permanent_submatrix_equiv, permanent_addBinaryEdge]
    have hrestore :
        ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) (u v : Fin n),
          addEntry (setEntry M u v 0) u v (M u v) = M := by
      intro n M u v
      ext i j
      unfold addEntry setEntry
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩; simp
      · rfl
    rw [hrestore]
    exact permanent_toZeroOneMatrixAux k A r (Nat.le_of_succ_le hr)

/-- Entry invariant for `toZeroOneMatrixAux`: unprocessed original entries retain their values in
`A`, while all processed entries and all gadget vertices have values in `{0, 1}`. -/
theorem toZeroOneMatrixAux_inv (k : ℕ) {N : ℕ} (A : Matrix (Fin N) (Fin N) ℕ)
    (hA : ∀ i j, A i j < 2 ^ (k + 1)) :
    ∀ (r : ℕ) (hr : r ≤ N * N) (i j : Fin (N + 2 * k * r)),
      (∀ (hi : i.1 < N) (hj : j.1 < N),
        r ≤ (finProdFinEquiv (⟨i.1, hi⟩, ⟨j.1, hj⟩)).1 →
        toZeroOneMatrixAux k A r hr i j = A ⟨i.1, hi⟩ ⟨j.1, hj⟩) ∧
      ((∀ (hi : i.1 < N) (hj : j.1 < N), (finProdFinEquiv (⟨i.1, hi⟩, ⟨j.1, hj⟩)).1 < r) →
        toZeroOneMatrixAux k A r hr i j = 0 ∨ toZeroOneMatrixAux k A r hr i j = 1) := by
  intro r
  induction r with
  | zero =>
    intro hr i j
    constructor
    · intro hi hj _
      rfl
    · intro hlt
      have h0 := hlt i.2 j.2
      omega
  | succ r ih =>
    intro hr i j
    have hr' : r ≤ N * N := Nat.le_of_succ_le hr
    let prev := toZeroOneMatrixAux k A r hr'
    let p : Fin N × Fin N := finProdFinEquiv.symm ⟨r, hr⟩
    let u : Fin (N + 2 * k * r) := Fin.castAdd (2 * k * r) p.1
    let v : Fin (N + 2 * k * r) := Fin.castAdd (2 * k * r) p.2
    let w : ℕ := prev u v
    let cleared := setEntry prev u v 0
    let i' : Fin (N + 2 * k * r + 2 * k) := finCongr (by ring) i
    let j' : Fin (N + 2 * k * r + 2 * k) := finCongr (by ring) j
    have hval_def : toZeroOneMatrixAux k A (r + 1) hr i j =
        addBinaryEdge k cleared u v w i' j' := rfl
    have hi'_val : i'.1 = i.1 := by simp [i']
    have hj'_val : j'.1 = j.1 := by simp [j']
    have hp_idx : finProdFinEquiv p = ⟨r, hr⟩ := Equiv.apply_symm_apply finProdFinEquiv ⟨r, hr⟩
    have hw_eq : w = A p.1 p.2 := by
      have hinv := (ih hr' u v).1 p.1.2 p.2.2
      have hidx_val : (finProdFinEquiv (⟨u.1, p.1.2⟩, ⟨v.1, p.2.2⟩)).1 = r := by
        have hp_eq : (⟨u.1, p.1.2⟩, ⟨v.1, p.2.2⟩) = p := by
          ext <;> simp [u, v]
        rw [hp_eq, hp_idx]
      have hres := hinv (by omega)
      simpa [w, prev, u, v, Fin.eta] using hres
    have hw_lt : w < 2 ^ (k + 1) := by rw [hw_eq]; exact hA p.1 p.2
    have hcl_zero : cleared u v = 0 := by simp [cleared, setEntry]
    constructor
    · intro hi hj hge
      rw [hval_def]
      have hi_prev : i'.1 < N + 2 * k * r := by omega
      have hj_prev : j'.1 < N + 2 * k * r := by omega
      have hne_uv : (⟨i'.1, hi_prev⟩ : Fin (N + 2 * k * r)) ≠ u ∨
          (⟨j'.1, hj_prev⟩ : Fin (N + 2 * k * r)) ≠ v := by
        by_contra hboth
        push Not at hboth
        have h1 : (⟨i.1, hi⟩ : Fin N) = p.1 := by
          ext; have := congrArg Fin.val hboth.1; simpa [hi'_val, u] using this
        have h2 : (⟨j.1, hj⟩ : Fin N) = p.2 := by
          ext; have := congrArg Fin.val hboth.2; simpa [hj'_val, v] using this
        have hpair : ((⟨i.1, hi⟩ : Fin N), (⟨j.1, hj⟩ : Fin N)) = p := Prod.ext h1 h2
        rw [hpair, hp_idx] at hge
        simp only at hge
        omega
      rw [addBinaryEdge_eq_of_lt k cleared u v w i' j' hi_prev hj_prev hne_uv]
      have hcl_eq : cleared ⟨i'.1, hi_prev⟩ ⟨j'.1, hj_prev⟩ = prev ⟨i'.1, hi_prev⟩ ⟨j'.1, hj_prev⟩ := by
        unfold cleared setEntry
        rw [if_neg (by rintro ⟨h1, h2⟩; rcases hne_uv with h | h; exact h h1; exact h h2)]
      rw [hcl_eq]
      have hi'N : (⟨i'.1, hi_prev⟩ : Fin (N + 2 * k * r)).1 < N := by simpa [hi'_val] using hi
      have hj'N : (⟨j'.1, hj_prev⟩ : Fin (N + 2 * k * r)).1 < N := by simpa [hj'_val] using hj
      have hinv := (ih hr' ⟨i'.1, hi_prev⟩ ⟨j'.1, hj_prev⟩).1 hi'N hj'N
      have hge' : r ≤ (finProdFinEquiv (⟨(⟨i'.1, hi_prev⟩ : Fin (N + 2 * k * r)).1, hi'N⟩,
          ⟨(⟨j'.1, hj_prev⟩ : Fin (N + 2 * k * r)).1, hj'N⟩)).1 := by
        have hpeq : (⟨(⟨i'.1, hi_prev⟩ : Fin (N + 2 * k * r)).1, hi'N⟩,
            ⟨(⟨j'.1, hj_prev⟩ : Fin (N + 2 * k * r)).1, hj'N⟩) =
            ((⟨i.1, hi⟩ : Fin N), (⟨j.1, hj⟩ : Fin N)) := by
          ext <;> simp [hi'_val, hj'_val]
        rw [hpeq]; omega
      have hres := hinv hge'
      simpa [prev, hi'_val, hj'_val] using hres
    · intro hlt
      rw [hval_def]
      by_cases hcase : ∃ (hi_prev : i'.1 < N + 2 * k * r) (hj_prev : j'.1 < N + 2 * k * r),
          (⟨i'.1, hi_prev⟩ : Fin (N + 2 * k * r)) ≠ u ∨
          (⟨j'.1, hj_prev⟩ : Fin (N + 2 * k * r)) ≠ v
      · rcases hcase with ⟨hi_prev, hj_prev, hne_uv⟩
        rw [addBinaryEdge_eq_of_lt k cleared u v w i' j' hi_prev hj_prev hne_uv]
        have hcl_eq : cleared ⟨i'.1, hi_prev⟩ ⟨j'.1, hj_prev⟩ = prev ⟨i'.1, hi_prev⟩ ⟨j'.1, hj_prev⟩ := by
          unfold cleared setEntry
          rw [if_neg (by rintro ⟨h1, h2⟩; rcases hne_uv with h | h; exact h h1; exact h h2)]
        rw [hcl_eq]
        refine (ih hr' ⟨i'.1, hi_prev⟩ ⟨j'.1, hj_prev⟩).2 ?_
        intro hiN hjN
        have hiN' : i.1 < N := by simpa [hi'_val] using hiN
        have hjN' : j.1 < N := by simpa [hj'_val] using hjN
        have hlt_r1 := hlt hiN' hjN'
        have hne_r : (finProdFinEquiv ((⟨i.1, hiN'⟩ : Fin N), (⟨j.1, hjN'⟩ : Fin N))).1 ≠ r := by
          intro heq
          have hfin : finProdFinEquiv ((⟨i.1, hiN'⟩ : Fin N), (⟨j.1, hjN'⟩ : Fin N)) = ⟨r, hr⟩ :=
            Fin.ext heq
          have hpair : ((⟨i.1, hiN'⟩ : Fin N), (⟨j.1, hjN'⟩ : Fin N)) = p := by
            rw [← hp_idx] at hfin
            exact finProdFinEquiv.injective hfin
          rcases hne_uv with h | h
          · apply h; ext; simp [hi'_val, u, ← congrArg Prod.fst hpair]
          · apply h; ext; simp [hj'_val, v, ← congrArg Prod.snd hpair]
        have hpeq : (⟨(⟨i'.1, hi_prev⟩ : Fin (N + 2 * k * r)).1, hiN⟩,
            ⟨(⟨j'.1, hj_prev⟩ : Fin (N + 2 * k * r)).1, hjN⟩) =
            ((⟨i.1, hiN'⟩ : Fin N), (⟨j.1, hjN'⟩ : Fin N)) := by
          ext <;> simp [hi'_val, hj'_val]
        rw [hpeq]
        omega
      · refine addBinaryEdge_zero_or_one_of_other k cleared u v w hcl_zero hw_lt i' j' ?_
        intro hi_prev hj_prev
        by_contra hnot
        have hne : (⟨i'.1, hi_prev⟩ : Fin (N + 2 * k * r)) ≠ u ∨
            (⟨j'.1, hj_prev⟩ : Fin (N + 2 * k * r)) ≠ v := by
          tauto
        exact hcase ⟨hi_prev, hj_prev, hne⟩

/-- **General Nonnegative-to-`{0, 1}` Matrix Construction**:
Given `A : Matrix (Fin N) (Fin N) ℕ` with all entries `< 2 ^ (k + 1)`, constructs a
`(N + 2 * k * N^2) × (N + 2 * k * N^2)` matrix with entries in `{0, 1}` and identical permanent. -/
def toZeroOneMatrix (k : ℕ) {N : ℕ} (A : Matrix (Fin N) (Fin N) ℕ) :
    Matrix (Fin (N + 2 * k * (N * N))) (Fin (N + 2 * k * (N * N))) ℕ :=
  toZeroOneMatrixAux k A (N * N) le_rfl

/-- **Parsimonious Permanent Preservation (`ℕ → {0, 1}`)**:
`(toZeroOneMatrix k A).permanent = A.permanent` for every nonnegative integer matrix `A`. -/
theorem permanent_toZeroOneMatrix (k : ℕ) {N : ℕ} (A : Matrix (Fin N) (Fin N) ℕ) :
    (toZeroOneMatrix k A).permanent = A.permanent :=
  permanent_toZeroOneMatrixAux k A (N * N) le_rfl

/-- Every entry of `toZeroOneMatrix k A` lies in `{0, 1}` whenever all entries of `A` are
`< 2 ^ (k + 1)`. -/
theorem toZeroOneMatrix_isZeroOne (k : ℕ) {N : ℕ} (A : Matrix (Fin N) (Fin N) ℕ)
    (hA : ∀ i j, A i j < 2 ^ (k + 1)) :
    IsZeroOneMatrix (toZeroOneMatrix k A) := by
  intro i j
  refine (toZeroOneMatrixAux_inv k A hA (N * N) le_rfl i j).2 ?_
  intro hi hj
  exact (finProdFinEquiv (⟨i.1, hi⟩, ⟨j.1, hj⟩)).2

/-!
## Section 5: Headline Theorems (`#3SAT → 0/1-Permanent` & Bitstring Turing Reduction)
-/

/-- Number of modulus bits `6 * m + n + 1` for a 3-CNF formula `φ` with `n` variables and `m`
clauses: strictly exceeds `log₂(4^(3m) * 2^n)`. -/
def valiantModBits (φ : CNF3) : ℕ :=
  6 * φ.clauses.length + φ.numVars + 1

/-- Power-of-two modulus `2 ^ (6 * m + n + 1)` strictly greater than the exact permanent
`4 ^ (3 * m) * numSatAssignments φ`. -/
def valiantModulus (φ : CNF3) : ℕ :=
  2 ^ valiantModBits φ

/-- Exact dimension of the final `{0, 1}` matrix `valiantZeroOneMatrix φ` (polynomial in
`φ.numVars + φ.clauses.length`). -/
abbrev valiantZeroOneSize (φ : CNF3) : ℕ :=
  valiantSize φ + 2 * valiantModBits φ * (valiantSize φ * valiantSize φ)

/-- The explicit polynomial-size `{0, 1}` matrix constructed from a 3-CNF formula `φ` by
composing Valiant's integer matrix `valiantMatrix φ`, modular reduction `modMatrix`, and binary
`{0, 1}` edge expansion `toZeroOneMatrix`. -/
def valiantZeroOneMatrix (φ : CNF3) :
    Matrix (Fin (valiantZeroOneSize φ)) (Fin (valiantZeroOneSize φ)) ℕ :=
  toZeroOneMatrix (valiantModBits φ) (modMatrix (valiantModulus φ) (valiantMatrix φ))

/-- `valiantZeroOneMatrix φ` is a genuine `{0, 1}` matrix. -/
theorem valiantZeroOneMatrix_isZeroOne (φ : CNF3) :
    IsZeroOneMatrix (valiantZeroOneMatrix φ) := by
  refine toZeroOneMatrix_isZeroOne (valiantModBits φ) _ fun i j => ?_
  have hpos : 0 < valiantModulus φ := by unfold valiantModulus; positivity
  have hlt := modMatrix_lt hpos (valiantMatrix φ) i j
  unfold valiantModulus at hlt
  have hpow : 2 ^ valiantModBits φ < 2 ^ (valiantModBits φ + 1) :=
    Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  exact lt_trans hlt hpow

/-- Explicit polynomial size bound for `valiantZeroOneSize φ`:
`valiantZeroOneSize φ ≤ 6000 * (φ.numVars + φ.clauses.length + 1) ^ 5`. -/
theorem valiantZeroOneSize_poly_bound (φ : CNF3) :
    valiantZeroOneSize φ ≤ 6000 * (φ.numVars + φ.clauses.length + 1) ^ 5 := by
  set n := φ.numVars
  set m := φ.clauses.length
  set S := n + m + 1
  have hS1 : 1 ≤ S := by omega
  have hnS : n ≤ S := by omega
  have hmS : m ≤ S := by omega
  have hN : valiantSize φ ≤ 21 * S ^ 2 := by
    unfold valiantSize valiantBaseSize
    nlinarith
  have hK : valiantModBits φ ≤ 6 * S := by
    unfold valiantModBits; omega
  have hN2 : valiantSize φ * valiantSize φ ≤ (21 * S ^ 2) * (21 * S ^ 2) :=
    Nat.mul_le_mul hN hN
  have hterm : 2 * valiantModBits φ * (valiantSize φ * valiantSize φ) ≤
      2 * (6 * S) * ((21 * S ^ 2) * (21 * S ^ 2)) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 hK) hN2
  have hS2_le_S5 : S ^ 2 ≤ S ^ 5 := Nat.pow_le_pow_right hS1 (by decide)
  change valiantSize φ + 2 * valiantModBits φ * (valiantSize φ * valiantSize φ) ≤ 6000 * S ^ 5
  nlinarith

/-- Exact modular permanent identity for `valiantZeroOneMatrix φ`:
`(valiantZeroOneMatrix φ).permanent % valiantModulus φ = 4 ^ (3 * m) * numSatAssignments φ`. -/
theorem valiant_sharp3SAT_perm01_mod_eq (φ : CNF3) :
    (valiantZeroOneMatrix φ).permanent % valiantModulus φ =
      4 ^ (3 * φ.clauses.length) * numSatAssignments φ := by
  have hperm_eq : (valiantZeroOneMatrix φ).permanent =
      (modMatrix (valiantModulus φ) (valiantMatrix φ)).permanent :=
    permanent_toZeroOneMatrix (valiantModBits φ) _
  rw [hperm_eq]
  have hM_pos : 0 < valiantModulus φ := by unfold valiantModulus; positivity
  have hmod :
      ((modMatrix (valiantModulus φ) (valiantMatrix φ)).permanent : ℤ) ≡
        (valiantMatrix φ).permanent [ZMOD (valiantModulus φ : ℤ)] :=
    permanent_modMatrix_modEq hM_pos (valiantMatrix φ)
  rw [valiant_permanent_eq] at hmod
  have hlt : 4 ^ (3 * φ.clauses.length) * numSatAssignments φ < valiantModulus φ := by
    have h4 : 4 ^ (3 * φ.clauses.length) = 2 ^ (6 * φ.clauses.length) := by
      have : (4 : ℕ) = 2 ^ 2 := by norm_num
      rw [this, ← pow_mul]
      ring_nf
    have hsat : numSatAssignments φ ≤ 2 ^ φ.numVars := numSatAssignments_le_two_pow φ
    calc
      4 ^ (3 * φ.clauses.length) * numSatAssignments φ
        = 2 ^ (6 * φ.clauses.length) * numSatAssignments φ := by rw [h4]
      _ ≤ 2 ^ (6 * φ.clauses.length) * 2 ^ φ.numVars :=
          Nat.mul_le_mul_left _ hsat
      _ = 2 ^ (6 * φ.clauses.length + φ.numVars) := by rw [← pow_add]
      _ < 2 ^ (6 * φ.clauses.length + φ.numVars + 1) :=
          Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
      _ = valiantModulus φ := rfl
  have hz :
      (((modMatrix (valiantModulus φ) (valiantMatrix φ)).permanent % valiantModulus φ : ℕ) : ℤ) =
      ((4 ^ (3 * φ.clauses.length) * numSatAssignments φ : ℕ) : ℤ) := by
    rw [Int.natCast_emod]
    have hmod' :
        (((modMatrix (valiantModulus φ) (valiantMatrix φ)).permanent : ℤ) % (valiantModulus φ : ℤ)) =
        (((4 ^ (3 * φ.clauses.length) * numSatAssignments φ : ℕ) : ℤ) % (valiantModulus φ : ℤ)) := by
      simpa [Int.ModEq, Nat.cast_mul, Nat.cast_pow] using hmod
    rw [hmod', Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt)]
  exact Int.ofNat.inj hz

/-- **Headline Theorem (Valiant 1979 — `#3SAT → 0/1-Permanent`)**:
For EVERY 3-CNF formula `φ`, the explicit polynomial-size `{0, 1}` matrix `valiantZeroOneMatrix φ`
satisfies
`numSatAssignments φ = ((valiantZeroOneMatrix φ).permanent % valiantModulus φ) / 4 ^ (3 * m)`. -/
theorem valiant_sharp3SAT_to_perm01 (φ : CNF3) :
    numSatAssignments φ =
      ((valiantZeroOneMatrix φ).permanent % valiantModulus φ) /
        (4 ^ (3 * φ.clauses.length)) := by
  rw [valiant_sharp3SAT_perm01_mod_eq]
  have h4pos : 0 < 4 ^ (3 * φ.clauses.length) := by positivity
  exact (Nat.mul_div_cancel_left (numSatAssignments φ) h4pos).symm

/-- **Headline Corollary**: `(valiantZeroOneMatrix φ).permanent % valiantModulus φ = 0` iff `φ`
is unsatisfiable. -/
theorem valiant_perm01_mod_eq_zero_iff_unsat (φ : CNF3) :
    (valiantZeroOneMatrix φ).permanent % valiantModulus φ = 0 ↔
      ¬ ∃ a : Fin φ.numVars → Bool, evalCNF3 φ a = true := by
  rw [valiant_sharp3SAT_perm01_mod_eq, mul_eq_zero, numSatAssignments_eq_zero_iff_unsat]
  simp

/-- **Headline Theorem (`#3SAT → ℤ-Permanent` on Bitstrings)**:
On every canonically encoded 3-CNF formula `φ`, `PermIntCount` on `encodeMatrixInt (valiantMatrix φ)`
equals `4 ^ (3 * m) * Sharp3SATCount (encodeCNF3 φ)`. -/
theorem valiant_sharp3SAT_to_permInt (φ : CNF3) :
    PermIntCount (encodeMatrixInt (valiantMatrix φ)) =
      (4 : ℤ) ^ (3 * φ.clauses.length) * (Sharp3SATCount (encodeCNF3 φ) : ℤ) := by
  unfold PermIntCount Sharp3SATCount
  rw [decodeMatrixInt_encodeMatrixInt, decodeCNF3_encodeCNF3]
  exact valiant_permanent_eq φ

/-- Bitstring query map for the `#3SAT ≤_T^{FP[1]} 0/1-Permanent` counting Turing reduction. -/
def valiantQueryBits (x : List Bool) : List Bool :=
  match decodeCNF3 x with
  | none => []
  | some φ => encodeMatrix01 (valiantZeroOneMatrix φ)

/-- Bitstring postprocessing map recovering `#3SAT(x)` from a single `Perm01Count` oracle answer. -/
def valiantPostBits (p : List Bool × ℕ) : ℕ :=
  match decodeCNF3 p.1 with
  | none => 0
  | some φ => (p.2 % valiantModulus φ) / (4 ^ (3 * φ.clauses.length))

/-- Exact single-query bitstring identity:
`Sharp3SATCount x = valiantPostBits (x, Perm01Count (valiantQueryBits x))` for EVERY `x : List Bool`. -/
theorem valiant_sharp3SAT_turing_reduces_to_perm01_exact (x : List Bool) :
    Sharp3SATCount x = valiantPostBits (x, Perm01Count (valiantQueryBits x)) := by
  unfold Sharp3SATCount valiantPostBits valiantQueryBits
  cases h : decodeCNF3 x with
  | none => rfl
  | some φ =>
    unfold Perm01Count
    rw [decodeMatrix01_encodeMatrix01 (valiantZeroOneMatrix_isZeroOne φ)]
    exact valiant_sharp3SAT_to_perm01 φ

/-- **Headline Theorem (`#3SAT ≤_T^{FP[1]} 0/1-Permanent`)**:
Relative to any query/postprocessing complexity classes containing the explicit polynomial-size
maps `valiantQueryBits` and `valiantPostBits`, `Sharp3SATCount` single-query counting-Turing-reduces
to `Perm01Count`. -/
theorem valiant_sharp3SAT_turing_reduces_to_perm01
    {Q : Set (List Bool → List Bool)} {Post : Set (List Bool × ℕ → ℕ)}
    (hq : valiantQueryBits ∈ Q) (hpost : valiantPostBits ∈ Post) :
    SharpPTuringReduces1With Q Post Sharp3SATCount Perm01Count :=
  ⟨valiantQueryBits, hq, valiantPostBits, hpost, valiant_sharp3SAT_turing_reduces_to_perm01_exact⟩

end ComplexityTheory.ValiantSharpP



