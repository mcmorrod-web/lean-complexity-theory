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

public import LeanComplexity.PolynomialMethod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-End Razborov–Smolensky Lower Bound: `PARITY ∉ AC⁰[p]` for Odd Primes `p`

This module formalizes the complete Razborov (1987) – Smolensky (1987) exponential circuit lower
bound showing that `PARITY` cannot be computed by constant-depth polynomial-size circuits with
unbounded fan-in `AND`, `OR`, `NOT`, and `MOD_p` gates for any odd prime `p`, extending
`LeanComplexity.PolynomialMethod`.

## Main Definitions

* `ComplexityTheory.SmolenskyAC0p.AC0pCircuit n p`: concrete unbounded fan-in Boolean circuits with
  constants, input wires, `NOT`, `OR`, `AND`, and `MOD_p` gates, together with `eval`, `size`,
  `depth`, and `Computes`.
* `ComplexityTheory.SmolenskyAC0p.InAC0p p f`: the complexity class `AC⁰[p]` of Boolean function
  families computable by constant-depth, polynomial-size `AC0pCircuit` families.
* `ComplexityTheory.SmolenskyAC0p.parityBool n`: the `n`-bit Boolean `PARITY` function.
* `ComplexityTheory.SmolenskyAC0p.mul01`, `pow01`, `prodFin01`: multilinear polynomial
  multiplication, exponentiation, and finite products on `{0, 1}^n` modulo `x_i² = x_i`.
* `ComplexityTheory.SmolenskyAC0p.razborovOrPoly`: Razborov's randomized low-degree `OR`
  approximation polynomial over `ZMod p`.
* `ComplexityTheory.SmolenskyAC0p.parityAC02Circuit`: depth-1, size-1 `AC⁰[2]` circuit computing
  `PARITY`.

## Main Results

* `razborov_or_prob_error_exact`: exact error probability `1 / p^ℓ` (zero false positives) for
  Razborov's randomized `OR` polynomial over `ZMod p`.
* `ac0p_prob_poly_approx` and `ac0p_deterministic_poly_approx`: every `AC0pCircuit n p` of depth
  `d` and size `S` is approximated over `ZMod p` by a deterministic multilinear polynomial of
  degree at most `((p - 1) * ℓ)^d` with error count at most `S * 2^n / p^ℓ`.
* `central_binomial_sq_bound`: elementary upper bound `(n.choose (n / 2))² * (n + 1) ≤ 4^n`.
* `binomial_tail_lower_bound`: for `1 ≤ n` and `16 * D² ≤ n`,
  `2^n ≤ 8 * ∑ k ∈ Finset.Ioc (n / 2 + D) n, n.choose k`.
* `smolensky_ac0p_size_lower_bound_nat`: for every odd prime `p`, if `1 ≤ n`, `1 ≤ ℓ`, and
  `16 * (((p - 1) * ℓ)^d)² ≤ n`, every depth-`≤ d` `AC0pCircuit n p` computing `parityBool n`
  satisfies `p^ℓ ≤ 8 * C.size`.
* `smolensky_ac0p_size_lower_bound`: explicit `2^(Ω(n^(1/(2d))))` exponential lower bound on
  `C.size` for every odd prime `p` and depth `d ≥ 1`.
* `parity_not_in_AC0p`: for every odd prime `p`, `¬ InAC0p p parityBool` (`PARITY ∉ AC⁰[p]`).
* `parity_in_AC02` and `AC02_not_subset_AC0p`: `PARITY ∈ AC⁰[2]` and hence `AC⁰[2] ⊈ AC⁰[p]`
  for every odd prime `p`.

*References:*
* Alexander A. Razborov. *Lower bounds on the size of bounded depth circuits over a complete basis
  with logical addition*. Matematicheskie Zametki 41(4):598–607, 1987.
* Roman Smolensky. *Algebraic methods in the theory of lower bounds for Boolean circuit
  complexity*. STOC 1987, pp. 77–82.
* Sanjeev Arora and Boaz Barak. *Computational Complexity: A Modern Approach*.
  Cambridge University Press, 2009, Chapter 14.
* Stasys Jukna. *Boolean Function Complexity: Advances and Frontiers*.
  Springer, 2012, Chapter 12.
-/

@[expose] public section

namespace ComplexityTheory.SmolenskyAC0p

open ComplexityTheory.PolynomialMethod

/-! ## Section 1: Concrete Unbounded Fan-In `AC⁰[p]` Circuits and `PARITY` -/

/-- Unbounded fan-in Boolean circuits with `NOT`, `OR`, `AND`, and `MOD_p` gates.
A `modp cs` gate outputs `true` iff the number of `true` child outputs is not divisible by `p`. -/
inductive AC0pCircuit (n p : ℕ) where
  | const (b : Bool)
  | input (i : Fin n)
  | not (c : AC0pCircuit n p)
  | or (cs : List (AC0pCircuit n p))
  | and (cs : List (AC0pCircuit n p))
  | modp (cs : List (AC0pCircuit n p))

namespace AC0pCircuit

mutual

/-- Evaluate an `AC0pCircuit n p` on a Boolean input `x : Fin n → Bool`. -/
def eval {n p : ℕ} (x : Fin n → Bool) : AC0pCircuit n p → Bool
  | .const b => b
  | .input i => x i
  | .not c => !(eval x c)
  | .or cs => (evalList x cs).any id
  | .and cs => (evalList x cs).all id
  | .modp cs => decide (((evalList x cs).countP id) % p ≠ 0)

/-- Auxiliary list evaluation for `AC0pCircuit.eval`. -/
def evalList {n p : ℕ} (x : Fin n → Bool) : List (AC0pCircuit n p) → List Bool
  | [] => []
  | c :: cs => eval x c :: evalList x cs

end

lemma evalList_eq_map {n p : ℕ} (x : Fin n → Bool) (cs : List (AC0pCircuit n p)) :
    evalList x cs = cs.map (eval x) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [evalList, ih]

@[simp] lemma eval_const {n p : ℕ} (b : Bool) (x : Fin n → Bool) :
    (AC0pCircuit.const (n := n) (p := p) b).eval x = b := rfl

@[simp] lemma eval_input {n p : ℕ} (i : Fin n) (x : Fin n → Bool) :
    (AC0pCircuit.input (p := p) i).eval x = x i := rfl

@[simp] lemma eval_not {n p : ℕ} (c : AC0pCircuit n p) (x : Fin n → Bool) :
    (AC0pCircuit.not c).eval x = !(c.eval x) := rfl

@[simp] lemma eval_or {n p : ℕ} (cs : List (AC0pCircuit n p)) (x : Fin n → Bool) :
    (AC0pCircuit.or cs).eval x = cs.any (fun c => c.eval x) := by
  simp [eval, evalList_eq_map, List.any_map]

@[simp] lemma eval_and {n p : ℕ} (cs : List (AC0pCircuit n p)) (x : Fin n → Bool) :
    (AC0pCircuit.and cs).eval x = cs.all (fun c => c.eval x) := by
  simp [eval, evalList_eq_map, List.all_map]

@[simp] lemma eval_modp {n p : ℕ} (cs : List (AC0pCircuit n p)) (x : Fin n → Bool) :
    (AC0pCircuit.modp cs).eval x = decide ((cs.countP (fun c => c.eval x)) % p ≠ 0) := by
  simp [eval, evalList_eq_map, List.countP_map]

mutual

/-- Gate count (size) of an `AC0pCircuit`: constants and input wires have size `0`,
while `not`, `or`, `and`, and `modp` gates each contribute `1` plus the sizes of their children. -/
def size {n p : ℕ} : AC0pCircuit n p → ℕ
  | .const _ => 0
  | .input _ => 0
  | .not c => 1 + size c
  | .or cs => 1 + sizeList cs
  | .and cs => 1 + sizeList cs
  | .modp cs => 1 + sizeList cs

/-- Auxiliary sum of sizes for a list of subcircuits. -/
def sizeList {n p : ℕ} : List (AC0pCircuit n p) → ℕ
  | [] => 0
  | c :: cs => size c + sizeList cs

end

lemma sizeList_eq_sum {n p : ℕ} (cs : List (AC0pCircuit n p)) :
    sizeList cs = (cs.map size).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [sizeList, ih]

@[simp] lemma size_const {n p : ℕ} (b : Bool) :
    (AC0pCircuit.const (n := n) (p := p) b).size = 0 := rfl

@[simp] lemma size_input {n p : ℕ} (i : Fin n) :
    (AC0pCircuit.input (p := p) i).size = 0 := rfl

@[simp] lemma size_not {n p : ℕ} (c : AC0pCircuit n p) :
    (AC0pCircuit.not c).size = 1 + c.size := rfl

@[simp] lemma size_or {n p : ℕ} (cs : List (AC0pCircuit n p)) :
    (AC0pCircuit.or cs).size = 1 + (cs.map size).sum := by
  simp [size, sizeList_eq_sum]

@[simp] lemma size_and {n p : ℕ} (cs : List (AC0pCircuit n p)) :
    (AC0pCircuit.and cs).size = 1 + (cs.map size).sum := by
  simp [size, sizeList_eq_sum]

@[simp] lemma size_modp {n p : ℕ} (cs : List (AC0pCircuit n p)) :
    (AC0pCircuit.modp cs).size = 1 + (cs.map size).sum := by
  simp [size, sizeList_eq_sum]

mutual

/-- Depth of an `AC0pCircuit`: constants and input wires have depth `0`, `not` preserves depth
(standard in `AC⁰[p]` since negations can be absorbed without increasing polynomial degree),
and each unbounded fan-in gate (`or`, `and`, `modp`) increases depth by `1`. -/
def depth {n p : ℕ} : AC0pCircuit n p → ℕ
  | .const _ => 0
  | .input _ => 0
  | .not c => depth c
  | .or cs => 1 + depthList cs
  | .and cs => 1 + depthList cs
  | .modp cs => 1 + depthList cs

/-- Maximum depth among a list of subcircuits (or `0` for the empty list). -/
def depthList {n p : ℕ} : List (AC0pCircuit n p) → ℕ
  | [] => 0
  | c :: cs => max (depth c) (depthList cs)

end

lemma depthList_eq_foldr {n p : ℕ} (cs : List (AC0pCircuit n p)) :
    depthList cs = (cs.map depth).foldr max 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [depthList, ih]

lemma le_depthList_of_mem {n p : ℕ} {cs : List (AC0pCircuit n p)} {c : AC0pCircuit n p}
    (hc : c ∈ cs) : c.depth ≤ depthList cs := by
  induction cs with
  | nil => cases hc
  | cons a as ih =>
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hmem
    · exact le_max_left _ _
    · exact (ih hmem).trans (le_max_right _ _)

@[simp] lemma depth_const {n p : ℕ} (b : Bool) :
    (AC0pCircuit.const (n := n) (p := p) b).depth = 0 := rfl

@[simp] lemma depth_input {n p : ℕ} (i : Fin n) :
    (AC0pCircuit.input (p := p) i).depth = 0 := rfl

@[simp] lemma depth_not {n p : ℕ} (c : AC0pCircuit n p) :
    (AC0pCircuit.not c).depth = c.depth := rfl

@[simp] lemma depth_or {n p : ℕ} (cs : List (AC0pCircuit n p)) :
    (AC0pCircuit.or cs).depth = 1 + depthList cs := rfl

@[simp] lemma depth_and {n p : ℕ} (cs : List (AC0pCircuit n p)) :
    (AC0pCircuit.and cs).depth = 1 + depthList cs := rfl

@[simp] lemma depth_modp {n p : ℕ} (cs : List (AC0pCircuit n p)) :
    (AC0pCircuit.modp cs).depth = 1 + depthList cs := rfl

mutual

/-- Total node count of an `AC0pCircuit` (strictly decreasing on all immediate subcircuits,
used for well-founded structural induction). -/
def nodeCount {n p : ℕ} : AC0pCircuit n p → ℕ
  | .const _ => 1
  | .input _ => 1
  | .not c => 1 + nodeCount c
  | .or cs => 1 + nodeCountList cs
  | .and cs => 1 + nodeCountList cs
  | .modp cs => 1 + nodeCountList cs

/-- Auxiliary sum of node counts for a list of subcircuits. -/
def nodeCountList {n p : ℕ} : List (AC0pCircuit n p) → ℕ
  | [] => 0
  | c :: cs => nodeCount c + nodeCountList cs

end

lemma nodeCount_lt_nodeCountList_succ {n p : ℕ} {cs : List (AC0pCircuit n p)} {c : AC0pCircuit n p}
    (hc : c ∈ cs) : c.nodeCount < 1 + nodeCountList cs := by
  induction cs with
  | nil => cases hc
  | cons a as ih =>
    simp only [List.mem_cons] at hc
    simp only [nodeCountList]
    rcases hc with rfl | hmem
    · omega
    · have := ih hmem
      omega

/-- Circuit `C` computes Boolean function `f` if `C.eval x = f x` for every input `x`. -/
def Computes {n p : ℕ} (C : AC0pCircuit n p) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x : Fin n → Bool, C.eval x = f x

end AC0pCircuit

/-- The complexity class `AC⁰[p]`: a family of Boolean functions `f n : (Fin n → Bool) → Bool`
belongs to `AC⁰[p]` if there exist constants `d c : ℕ` such that for all `n ≥ 1`, there is an
`AC0pCircuit n p` of depth `≤ d` and size `≤ (n + 1)^c` computing `f n`. -/
def InAC0p (p : ℕ) (f : ∀ n, (Fin n → Bool) → Bool) : Prop :=
  ∃ d c : ℕ, ∀ n : ℕ, 1 ≤ n →
    ∃ C : AC0pCircuit n p, C.depth ≤ d ∧ C.size ≤ (n + 1) ^ c ∧ C.Computes (f n)

/-- The `n`-bit Boolean `PARITY` function: returns `true` iff an odd number of input bits are
`true`. -/
def parityBool (n : ℕ) (x : Fin n → Bool) : Bool :=
  decide ((Finset.univ.filter (fun i : Fin n => x i = true)).card % 2 ≠ 0)

lemma bitPM_parityBool_eq_parityPM {K : Type*} [CommRing K] (n : ℕ) (x : Fin n → Bool) :
    bitPM K (parityBool n x) = parityPM K n x := by
  have hprod : parityPM K n x =
      (-1 : K) ^ (Finset.univ.filter (fun i : Fin n => x i = true)).card := by
    unfold parityPM
    have hsplit :
        ∏ i : Fin n, (if x i = true then (-1 : K) else 1) =
        ∏ i ∈ Finset.univ.filter (fun i : Fin n => x i = true), (-1 : K) := by
      rw [Finset.prod_filter]
    rw [hsplit, Finset.prod_const]
  rw [hprod]
  unfold parityBool bitPM
  set m := (Finset.univ.filter (fun i : Fin n => x i = true)).card
  by_cases hodd : m % 2 ≠ 0
  · have hdec : decide (m % 2 ≠ 0) = true := decide_eq_true hodd
    rw [hdec, if_pos rfl]
    have hm : m = 2 * (m / 2) + 1 := by omega
    rw [hm, pow_succ, pow_mul]
    simp
  · have hdec : decide (m % 2 ≠ 0) = false := decide_eq_false hodd
    rw [hdec]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hm : m = 2 * (m / 2) := by omega
    rw [hm, pow_mul]
    simp

/-! ## Section 2: Multilinear Polynomial Algebra on `{0, 1}^n` -/

section MultilinearAlgebra01

lemma MultilinearPoly.eval01_neg {K : Type*} [CommRing K] {n : ℕ}
    (P : MultilinearPoly K n) (x : Fin n → Bool) :
    (-P).eval01 x = -(P.eval01 x) := by
  simp [MultilinearPoly.eval01, Finset.sum_neg_distrib]

lemma MultilinearPoly.eval01_sub {K : Type*} [CommRing K] {n : ℕ}
    (P Q : MultilinearPoly K n) (x : Fin n → Bool) :
    (P - Q).eval01 x = P.eval01 x - Q.eval01 x := by
  rw [sub_eq_add_neg, MultilinearPoly.eval01_add, MultilinearPoly.eval01_neg, sub_eq_add_neg]

lemma MultilinearPoly.eval01_sum {K : Type*} [CommSemiring K] {n : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → MultilinearPoly K n) (x : Fin n → Bool) :
    (∑ i ∈ s, f i).eval01 x = ∑ i ∈ s, (f i).eval01 x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MultilinearPoly.eval01_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, MultilinearPoly.eval01_add, ih, Finset.sum_insert ha]

/-- Constant multilinear polynomial with value `c` everywhere on `{0, 1}^n`. -/
def constPoly01 {K : Type*} [CommRing K] {n : ℕ} (c : K) : MultilinearPoly K n :=
  Pi.single (∅ : Finset (Fin n)) c

/-- Constant `1` multilinear polynomial on `{0, 1}^n`. -/
def onePoly01 {K : Type*} [CommRing K] {n : ℕ} : MultilinearPoly K n :=
  constPoly01 1

/-- Single-variable multilinear polynomial `x_i` on `{0, 1}^n`. -/
def varPoly01 {K : Type*} [CommRing K] {n : ℕ} (i : Fin n) : MultilinearPoly K n :=
  Pi.single ({i} : Finset (Fin n)) 1

lemma constPoly01_eval01 {K : Type*} [CommRing K] {n : ℕ} (c : K) (x : Fin n → Bool) :
    (constPoly01 c).eval01 x = c := by
  unfold constPoly01
  rw [MultilinearPoly.eval01_single]
  simp [monomial01]

lemma onePoly01_eval01 {K : Type*} [CommRing K] {n : ℕ} (x : Fin n → Bool) :
    (onePoly01 (K := K) (n := n)).eval01 x = 1 :=
  constPoly01_eval01 1 x

lemma varPoly01_eval01 {K : Type*} [CommRing K] {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    (varPoly01 (K := K) i).eval01 x = bit01 K (x i) := by
  unfold varPoly01
  rw [MultilinearPoly.eval01_single]
  simp [monomial01]

lemma constPoly01_isDegLe {K : Type*} [CommRing K] {n d : ℕ} (c : K) :
    (constPoly01 (n := n) c).IsDegLe d :=
  MultilinearPoly.isDegLe_single ∅ c (Nat.zero_le d)

lemma onePoly01_isDegLe {K : Type*} [CommRing K] {n d : ℕ} :
    (onePoly01 (K := K) (n := n)).IsDegLe d :=
  constPoly01_isDegLe 1

lemma varPoly01_isDegLe {K : Type*} [CommRing K] {n : ℕ} (i : Fin n) :
    (varPoly01 (K := K) i).IsDegLe 1 :=
  MultilinearPoly.isDegLe_single {i} 1 (by simp)

/-- On `{0, 1}^n`, monomials multiply via union of variable sets (since `x_i² = x_i`). -/
lemma monomial01_mul {K : Type*} [CommSemiring K] {n : ℕ}
    (S T : Finset (Fin n)) (x : Fin n → Bool) :
    monomial01 K S x * monomial01 K T x = monomial01 K (S ∪ T) x := by
  rw [monomial01_eq_ite, monomial01_eq_ite, monomial01_eq_ite]
  by_cases hS : S ⊆ supportSet x <;> by_cases hT : T ⊆ supportSet x
  · have hU : S ∪ T ⊆ supportSet x := Finset.union_subset hS hT
    simp [hS, hT, hU]
  · have hU : ¬ S ∪ T ⊆ supportSet x := fun h => hT (Finset.subset_union_right.trans h)
    simp [hS, hT, hU]
  · have hU : ¬ S ∪ T ⊆ supportSet x := fun h => hS (Finset.subset_union_left.trans h)
    simp [hS, hT, hU]
  · have hU : ¬ S ∪ T ⊆ supportSet x := fun h => hS (Finset.subset_union_left.trans h)
    simp [hS, hT, hU]

/-- Multilinear product of two `{0, 1}`-polynomials reduced modulo `x_i² = x_i`. -/
def mul01 {K : Type*} [CommRing K] {n : ℕ}
    (P Q : MultilinearPoly K n) : MultilinearPoly K n :=
  fun U => ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
    if S ∪ T = U then P S * Q T else 0

lemma mul01_eval01 {K : Type*} [CommRing K] {n : ℕ}
    (P Q : MultilinearPoly K n) (x : Fin n → Bool) :
    (mul01 P Q).eval01 x = P.eval01 x * Q.eval01 x := by
  unfold MultilinearPoly.eval01 mul01
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  have hswap :
      (∑ S : Finset (Fin n), ∑ U : Finset (Fin n), ∑ T : Finset (Fin n),
        if S ∪ T = U then P S * Q T * monomial01 K U x else 0) =
      (∑ S : Finset (Fin n), ∑ T : Finset (Fin n), ∑ U : Finset (Fin n),
        if S ∪ T = U then P S * Q T * monomial01 K U x else 0) := by
    apply Finset.sum_congr rfl
    intro S _
    exact Finset.sum_comm
  rw [hswap]
  have hcollapse : ∀ S T : Finset (Fin n),
      (∑ U : Finset (Fin n), if S ∪ T = U then P S * Q T * monomial01 K U x else 0) =
      (P S * monomial01 K S x) * (Q T * monomial01 K T x) := by
    intro S T
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← monomial01_mul]
    ring
  simp_rw [hcollapse, ← Finset.mul_sum]

lemma mul01_isDegLe {K : Type*} [CommRing K] {n d₁ d₂ : ℕ}
    {P Q : MultilinearPoly K n} (hP : P.IsDegLe d₁) (hQ : Q.IsDegLe d₂) :
    (mul01 P Q).IsDegLe (d₁ + d₂) := by
  intro U hU
  by_contra hgt
  apply hU
  unfold mul01
  apply Finset.sum_eq_zero
  intro S _
  apply Finset.sum_eq_zero
  intro T _
  split_ifs with hST
  · by_cases hPS : P S = 0
    · simp [hPS]
    · by_cases hQT : Q T = 0
      · simp [hQT]
      · exfalso
        apply hgt
        calc
          U.card = (S ∪ T).card := by rw [← hST]
          _ ≤ S.card + T.card := Finset.card_union_le S T
          _ ≤ d₁ + d₂ := Nat.add_le_add (hP S hPS) (hQ T hQT)
  · rfl

/-- Multilinear `k`-th power of a `{0, 1}`-polynomial reduced modulo `x_i² = x_i`. -/
def pow01 {K : Type*} [CommRing K] {n : ℕ} (P : MultilinearPoly K n) :
    ℕ → MultilinearPoly K n
  | 0 => onePoly01
  | k + 1 => mul01 (pow01 P k) P

lemma pow01_eval01 {K : Type*} [CommRing K] {n : ℕ}
    (P : MultilinearPoly K n) (k : ℕ) (x : Fin n → Bool) :
    (pow01 P k).eval01 x = (P.eval01 x) ^ k := by
  induction k with
  | zero => simp [pow01, onePoly01_eval01]
  | succ k ih => simp [pow01, mul01_eval01, ih, pow_succ]

lemma pow01_isDegLe {K : Type*} [CommRing K] {n d : ℕ}
    {P : MultilinearPoly K n} (hP : P.IsDegLe d) (k : ℕ) :
    (pow01 P k).IsDegLe (k * d) := by
  induction k with
  | zero =>
    simpa [pow01] using onePoly01_isDegLe (K := K) (n := n) (d := 0)
  | succ k ih =>
    have hmul := mul01_isDegLe ih hP
    simpa [pow01, Nat.succ_mul] using hmul

/-- Multilinear product of a `Fin ℓ`-indexed family of `{0, 1}`-polynomials. -/
def prodFin01 {K : Type*} [CommRing K] {n : ℕ} :
    ∀ ℓ : ℕ, (Fin ℓ → MultilinearPoly K n) → MultilinearPoly K n
  | 0, _ => onePoly01
  | ℓ + 1, f => mul01 (f 0) (prodFin01 ℓ (fun j => f j.succ))

lemma prodFin01_eval01 {K : Type*} [CommRing K] {n : ℕ} :
    ∀ (ℓ : ℕ) (f : Fin ℓ → MultilinearPoly K n) (x : Fin n → Bool),
      (prodFin01 ℓ f).eval01 x = ∏ j : Fin ℓ, (f j).eval01 x
  | 0, _, x => by simp [prodFin01, onePoly01_eval01]
  | ℓ + 1, f, x => by
    simp only [prodFin01, mul01_eval01, Fin.prod_univ_succ]
    rw [prodFin01_eval01 ℓ (fun j => f j.succ) x]

lemma prodFin01_isDegLe {K : Type*} [CommRing K] {n d : ℕ} :
    ∀ (ℓ : ℕ) (f : Fin ℓ → MultilinearPoly K n),
      (∀ j : Fin ℓ, (f j).IsDegLe d) → (prodFin01 ℓ f).IsDegLe (ℓ * d)
  | 0, _, _ => by
    simpa [prodFin01] using onePoly01_isDegLe (K := K) (n := n) (d := 0)
  | ℓ + 1, f, hf => by
    have hhead := hf 0
    have htail := prodFin01_isDegLe ℓ (fun j => f j.succ) (fun j => hf j.succ)
    have hmul := mul01_isDegLe hhead htail
    have hdeg : d + ℓ * d = (ℓ + 1) * d := by ring
    simpa [prodFin01, hdeg] using hmul

end MultilinearAlgebra01

/-! ## Section 3: Razborov–Smolensky Probabilistic Polynomials over `ZMod p` -/

section RazborovProbabilisticPolynomials

/-- Fermat's Little Theorem indicator over `ZMod p`: for prime `p`, `a^(p - 1)` is `0` if `a = 0`
and `1` if `a ≠ 0`. -/
lemma zmod_pow_pred_eq_ite {p : ℕ} [hp : Fact p.Prime] (a : ZMod p) :
    a ^ (p - 1) = if a = 0 then 0 else 1 := by
  by_cases ha : a = 0
  · subst ha
    have hne : p - 1 ≠ 0 := by
      have := hp.out.two_le
      omega
    simp [zero_pow hne]
  · simp [ha, ZMod.pow_card_sub_one_eq_one ha]

lemma bit01_not {K : Type*} [CommRing K] (b : Bool) :
    bit01 K (!b) = 1 - bit01 K b := by
  cases b <;> simp

lemma sum_bit01_fin_eq_countP {α : Type*} (l : List α) (f : α → Bool) (p : ℕ) :
    (∑ i : Fin l.length, bit01 (ZMod p) (f l[i])) = ((l.countP f : ℕ) : ZMod p) := by
  induction l with
  | nil => simp
  | cons a as ih =>
    change (∑ i : Fin (as.length + 1), bit01 (ZMod p) (f (a :: as)[i])) = _
    rw [Fin.sum_univ_succ]
    have h0 : (a :: as)[(0 : Fin (as.length + 1))] = a := rfl
    have hs : ∀ i : Fin as.length, (a :: as)[i.succ] = as[i] := fun _ => rfl
    simp only [h0, hs, List.countP_cons]
    rw [ih]
    cases hfa : f a <;> simp [add_comm]

/-- Exact Fermat representation of a `MOD_p` gate over `ZMod p`: for prime `p`,
`(∑ i, bit01 (ZMod p) (cs[i].eval x))^(p - 1)` equals `bit01 (ZMod p) ((modp cs).eval x)`. -/
lemma modp_exact_fermat {n p : ℕ} [Fact p.Prime] (cs : List (AC0pCircuit n p))
    (x : Fin n → Bool) :
    (∑ i : Fin cs.length, bit01 (ZMod p) ((cs[i]).eval x)) ^ (p - 1) =
      bit01 (ZMod p) ((AC0pCircuit.modp cs).eval x) := by
  rw [sum_bit01_fin_eq_countP cs (fun c => c.eval x) p, zmod_pow_pred_eq_ite,
    AC0pCircuit.eval_modp]
  have hiff : ((cs.countP (fun c => c.eval x) : ℕ) : ZMod p) = 0 ↔
      (cs.countP (fun c => c.eval x)) % p = 0 := by
    rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  by_cases h0 : (cs.countP (fun c => c.eval x)) % p = 0
  · have hz : ((cs.countP (fun c => c.eval x) : ℕ) : ZMod p) = 0 := hiff.mpr h0
    simp [hz, h0]
  · have hnz : ((cs.countP (fun c => c.eval x) : ℕ) : ZMod p) ≠ 0 := mt hiff.mp h0
    simp [hnz, h0]

/-- Single Razborov random linear-combination trial `(∑_i r_i Q_i)^(p - 1)` reduced to a
multilinear `{0, 1}`-polynomial. -/
def razborovOrTrial {n p m : ℕ} (r : Fin m → ZMod p)
    (Q : Fin m → MultilinearPoly (ZMod p) n) : MultilinearPoly (ZMod p) n :=
  pow01 (∑ i : Fin m, r i • Q i) (p - 1)

/-- Razborov's `ℓ`-trial randomized `OR` polynomial:
`1 - ∏_{j=1}^ℓ (1 - (∑_i r_{j,i} Q_i)^(p - 1))`. -/
def razborovOrPoly {n p m ℓ : ℕ} (r : Fin ℓ → Fin m → ZMod p)
    (Q : Fin m → MultilinearPoly (ZMod p) n) : MultilinearPoly (ZMod p) n :=
  onePoly01 - prodFin01 ℓ (fun j => onePoly01 - razborovOrTrial (r j) Q)

lemma razborovOrTrial_isDegLe {n p m D : ℕ} (r : Fin m → ZMod p)
    (Q : Fin m → MultilinearPoly (ZMod p) n) (hQ : ∀ i, (Q i).IsDegLe D) :
    (razborovOrTrial r Q).IsDegLe ((p - 1) * D) := by
  unfold razborovOrTrial
  apply pow01_isDegLe
  exact MultilinearPoly.IsDegLe.sum Finset.univ _ (fun i _ => (hQ i).smul (r i))

lemma razborovOrPoly_isDegLe {n p m ℓ D : ℕ} (r : Fin ℓ → Fin m → ZMod p)
    (Q : Fin m → MultilinearPoly (ZMod p) n) (hQ : ∀ i, (Q i).IsDegLe D) :
    (razborovOrPoly r Q).IsDegLe (((p - 1) * ℓ) * D) := by
  unfold razborovOrPoly
  have hprod : (prodFin01 ℓ (fun j => onePoly01 - razborovOrTrial (r j) Q)).IsDegLe
      (ℓ * ((p - 1) * D)) := by
    apply prodFin01_isDegLe
    intro j
    exact onePoly01_isDegLe.sub (razborovOrTrial_isDegLe (r j) Q hQ)
  have hdeg : ℓ * ((p - 1) * D) = ((p - 1) * ℓ) * D := by ring
  rw [hdeg] at hprod
  exact onePoly01_isDegLe.sub hprod

/-- Exact evaluation formula for `razborovOrPoly` on any point `x` where each `Q i` takes value
`bit01 (ZMod p) (y i)`. -/
lemma razborovOrPoly_eval01 {n p m ℓ : ℕ} [Fact p.Prime]
    (r : Fin ℓ → Fin m → ZMod p)
    (Q : Fin m → MultilinearPoly (ZMod p) n)
    (x : Fin n → Bool) (y : Fin m → Bool)
    (hQy : ∀ i : Fin m, (Q i).eval01 x = bit01 (ZMod p) (y i)) :
    (razborovOrPoly r Q).eval01 x =
      if ∀ j : Fin ℓ, ∑ i : Fin m, r j i * bit01 (ZMod p) (y i) = 0 then 0 else 1 := by
  unfold razborovOrPoly razborovOrTrial
  rw [MultilinearPoly.eval01_sub, onePoly01_eval01, prodFin01_eval01]
  have hfac : ∀ j : Fin ℓ,
      (onePoly01 - pow01 (∑ i : Fin m, r j i • Q i) (p - 1)).eval01 x =
        if ∑ i : Fin m, r j i * bit01 (ZMod p) (y i) = 0 then 1 else 0 := by
    intro j
    rw [MultilinearPoly.eval01_sub, onePoly01_eval01, pow01_eval01, MultilinearPoly.eval01_sum]
    have hsum : (∑ i : Fin m, (r j i • Q i).eval01 x) =
        ∑ i : Fin m, r j i * bit01 (ZMod p) (y i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [MultilinearPoly.eval01_smul, hQy i]
    rw [hsum, zmod_pow_pred_eq_ite]
    split_ifs <;> simp
  simp_rw [hfac]
  by_cases hall : ∀ j : Fin ℓ, ∑ i : Fin m, r j i * bit01 (ZMod p) (y i) = 0
  · simp [hall]
  · have hex : ∃ j : Fin ℓ, ∑ i : Fin m, r j i * bit01 (ZMod p) (y i) ≠ 0 := by
      simpa using hall
    rcases hex with ⟨j₀, hj₀⟩
    have hprod0 : (∏ j : Fin ℓ,
        if ∑ i : Fin m, r j i * bit01 (ZMod p) (y i) = 0 then (1 : ZMod p) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
    simp [hall, hprod0]

/-- Exact hyperplane count over `ZMod p`: when `y i₀ = true`, exactly `p^(m - 1)` of the `p^m`
weight vectors `v : Fin m → ZMod p` satisfy `∑ i, v i * bit01 (y i) = 0`. -/
lemma card_hyperplane_zmod {p m : ℕ} [Fact p.Prime] (y : Fin m → Bool)
    (hy : ∃ i₀ : Fin m, y i₀ = true) :
    (Finset.univ.filter (fun v : Fin m → ZMod p =>
      ∑ i : Fin m, v i * bit01 (ZMod p) (y i) = 0)).card * p =
    Fintype.card (Fin m → ZMod p) := by
  classical
  rcases hy with ⟨i₀, hy₀⟩
  have hsum_split : ∀ v : Fin m → ZMod p,
      ∑ i : Fin m, v i * bit01 (ZMod p) (y i) =
      v i₀ + ∑ j : {k : Fin m // k ≠ i₀}, v j.1 * bit01 (ZMod p) (y j.1) := by
    intro v
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    congr 1
    · simp [hy₀]
    · symm
      refine Finset.sum_bij (fun (j : {k : Fin m // k ≠ i₀}) _ => j.1) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩
      · intro j₁ _ j₂ _ h; exact Subtype.ext h
      · intro k hk
        exact ⟨⟨k, (Finset.mem_erase.mp hk).1⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
  let e : {v : Fin m → ZMod p // ∑ i : Fin m, v i * bit01 (ZMod p) (y i) = 0} ≃
      ({k : Fin m // k ≠ i₀} → ZMod p) :=
    { toFun := fun v j => v.1 j.1
      invFun := fun w =>
        ⟨fun i => if h : i = i₀ then
            -(∑ j : {k : Fin m // k ≠ i₀}, w j * bit01 (ZMod p) (y j.1))
          else w ⟨i, h⟩, by
            rw [hsum_split]
            simp only [↓reduceDIte]
            have hrest :
                (∑ j : {k : Fin m // k ≠ i₀},
                  (if h : j.1 = i₀ then
                    -(∑ j' : {k : Fin m // k ≠ i₀}, w j' * bit01 (ZMod p) (y j'.1))
                  else w ⟨j.1, h⟩) * bit01 (ZMod p) (y j.1)) =
                ∑ j : {k : Fin m // k ≠ i₀}, w j * bit01 (ZMod p) (y j.1) := by
              apply Finset.sum_congr rfl
              intro j _
              simp [j.2]
            rw [hrest, neg_add_cancel]⟩
      left_inv := fun ⟨v, hv⟩ => by
        apply Subtype.ext
        funext i
        by_cases h : i = i₀
        · subst h
          simp only [↓reduceDIte]
          have h0 := hsum_split v
          rw [hv] at h0
          exact (eq_neg_of_add_eq_zero_left h0.symm).symm
        · simp [h]
      right_inv := fun w => by
        funext j
        simp [j.2] }
  have hcard_sub :
      (Finset.univ.filter (fun v : Fin m → ZMod p =>
        ∑ i : Fin m, v i * bit01 (ZMod p) (y i) = 0)).card =
      Fintype.card ({k : Fin m // k ≠ i₀} → ZMod p) := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr e
  have hcard_idx : Fintype.card {k : Fin m // k ≠ i₀} = m - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have huniq : Fintype.card {k : Fin m // k = i₀} = 1 := Fintype.card_unique
    omega
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 i₀)
  rw [hcard_sub, Fintype.card_fun, hcard_idx, ZMod.card, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, ← pow_succ, Nat.sub_add_cancel hm_pos]

/-- **Exact Error Probability of Razborov's Randomized `OR` Polynomial**:
- If all `y_i = false`, the polynomial ALWAYS evaluates to `0` (zero error).
- If some `y_{i₀} = true`, the fraction of random coin matrices `r : Fin ℓ → Fin m → ZMod p`
  on which the polynomial erroneously outputs `0` is **exact**:
  `#{r | bad r} * p^ℓ = Fintype.card (Fin ℓ → Fin m → ZMod p)`. -/
theorem razborov_or_prob_error_exact {p m ℓ : ℕ} [Fact p.Prime] (y : Fin m → Bool) :
    (Finset.univ.filter (fun r : Fin ℓ → Fin m → ZMod p =>
      (if ∀ j : Fin ℓ, ∑ i : Fin m, r j i * bit01 (ZMod p) (y i) = 0 then (0 : ZMod p) else 1) ≠
      bit01 (ZMod p) (decide (∃ i : Fin m, y i = true)))).card * p ^ ℓ =
    if ∃ i : Fin m, y i = true then Fintype.card (Fin ℓ → Fin m → ZMod p) else 0 := by
  classical
  by_cases hy : ∃ i : Fin m, y i = true
  · rw [if_pos hy]
    have hpred : ∀ r : Fin ℓ → Fin m → ZMod p,
        ((if ∀ j : Fin ℓ, ∑ i : Fin m, r j i * bit01 (ZMod p) (y i) = 0 then (0 : ZMod p) else 1) ≠
          bit01 (ZMod p) (decide (∃ i : Fin m, y i = true))) ↔
        (∀ j : Fin ℓ, ∑ i : Fin m, r j i * bit01 (ZMod p) (y i) = 0) := by
      intro r
      simp only [hy, decide_true, bit01_true]
      split_ifs with h
      · exact ⟨fun _ => h, fun _ => zero_ne_one⟩
      · exact ⟨fun h1 => absurd rfl h1, fun h1 => absurd h1 h⟩
    have hfilt :
        (Finset.univ.filter (fun r : Fin ℓ → Fin m → ZMod p =>
          (if ∀ j : Fin ℓ, ∑ i : Fin m, r j i * bit01 (ZMod p) (y i) = 0 then (0 : ZMod p) else 1) ≠
          bit01 (ZMod p) (decide (∃ i : Fin m, y i = true)))) =
        Finset.univ.filter (fun r : Fin ℓ → Fin m → ZMod p =>
          ∀ j : Fin ℓ, ∑ i : Fin m, r j i * bit01 (ZMod p) (y i) = 0) := by
      ext r; simp [hpred]
    rw [hfilt]
    let e : {r : Fin ℓ → Fin m → ZMod p //
        ∀ j : Fin ℓ, ∑ i : Fin m, r j i * bit01 (ZMod p) (y i) = 0} ≃
        (Fin ℓ → {v : Fin m → ZMod p // ∑ i : Fin m, v i * bit01 (ZMod p) (y i) = 0}) :=
      { toFun := fun r j => ⟨r.1 j, r.2 j⟩
        invFun := fun f => ⟨fun j => (f j).1, fun j => (f j).2⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    have hcard :
        (Finset.univ.filter (fun r : Fin ℓ → Fin m → ZMod p =>
          ∀ j : Fin ℓ, ∑ i : Fin m, r j i * bit01 (ZMod p) (y i) = 0)).card =
        ((Finset.univ.filter (fun v : Fin m → ZMod p =>
          ∑ i : Fin m, v i * bit01 (ZMod p) (y i) = 0)).card) ^ ℓ := by
      rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_subtype]
    rw [hcard, ← mul_pow, card_hyperplane_zmod y hy]
    simp
  · rw [if_neg hy]
    have hall_false : ∀ i : Fin m, y i = false := by
      intro i
      by_contra h
      exact hy ⟨i, Bool.eq_true_of_not_eq_false h⟩
    have hemp :
        (Finset.univ.filter (fun r : Fin ℓ → Fin m → ZMod p =>
          (if ∀ j : Fin ℓ, ∑ i : Fin m, r j i * bit01 (ZMod p) (y i) = 0 then (0 : ZMod p) else 1) ≠
          bit01 (ZMod p) (decide (∃ i : Fin m, y i = true)))) = ∅ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_not]
      have hzero : ∀ j : Fin ℓ, ∑ i : Fin m, r j i * bit01 (ZMod p) (y i) = 0 := by
        intro j
        apply Finset.sum_eq_zero
        intro i _
        simp [hall_false i]
      simp [hy, hzero]
    rw [hemp, Finset.card_empty, zero_mul]

/-- Consequence of `razborov_or_prob_error_exact`: for any `y : Fin m → Bool`, the error count
over all random coin matrices satisfies `#{r | bad r} * p^ℓ ≤ Fintype.card (Fin ℓ → Fin m → ZMod p)`. -/
lemma razborov_or_prob_error_le {p m ℓ : ℕ} [Fact p.Prime] (y : Fin m → Bool) :
    (Finset.univ.filter (fun r : Fin ℓ → Fin m → ZMod p =>
      (if ∀ j : Fin ℓ, ∑ i : Fin m, r j i * bit01 (ZMod p) (y i) = 0 then (0 : ZMod p) else 1) ≠
      bit01 (ZMod p) (decide (∃ i : Fin m, y i = true)))).card * p ^ ℓ ≤
    Fintype.card (Fin ℓ → Fin m → ZMod p) := by
  rw [razborov_or_prob_error_exact y]
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

/-- Combine probabilistic polynomials for a list of subcircuits over the product of their
independent sample spaces via a union bound. -/
private lemma combine_list_prob_poly {n p ℓ : ℕ}
    (cs : List (AC0pCircuit n p))
    (hcs : ∀ c ∈ cs,
      ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω)
        (P : Ω → MultilinearPoly (ZMod p) n),
        (∀ ω, (P ω).IsDegLe (((p - 1) * ℓ) ^ c.depth)) ∧
        (∀ x : Fin n → Bool,
          (Finset.univ.filter (fun ω : Ω => (P ω).eval01 x ≠ bit01 (ZMod p) (c.eval x))).card *
            p ^ ℓ ≤ c.size * Fintype.card Ω)) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω)
      (Ps : Ω → Fin cs.length → MultilinearPoly (ZMod p) n),
      (∀ ω (i : Fin cs.length), (Ps ω i).IsDegLe (((p - 1) * ℓ) ^ (cs[i]).depth)) ∧
      (∀ x : Fin n → Bool,
        (Finset.univ.filter (fun ω : Ω =>
          ∃ i : Fin cs.length, (Ps ω i).eval01 x ≠ bit01 (ZMod p) ((cs[i]).eval x))).card *
          p ^ ℓ ≤ (cs.map AC0pCircuit.size).sum * Fintype.card Ω) := by
  classical
  induction cs with
  | nil =>
    refine ⟨Unit, inferInstance, ⟨()⟩, fun _ i => Fin.elim0 i, fun _ i => Fin.elim0 i, ?_⟩
    intro x
    simp
  | cons c cs ih =>
    obtain ⟨Ω₁, hF₁, hN₁, P₁, hdeg₁, herr₁⟩ := hcs c List.mem_cons_self
    obtain ⟨Ω₂, hF₂, hN₂, P₂, hdeg₂, herr₂⟩ := ih (fun c' hc' => hcs c' (List.mem_cons_of_mem c hc'))
    let : Fintype Ω₁ := hF₁
    let : Fintype Ω₂ := hF₂
    let Ps : Ω₁ × Ω₂ → Fin (c :: cs).length → MultilinearPoly (ZMod p) n :=
      fun ⟨ω₁, ω₂⟩ i => Fin.cases (P₁ ω₁) (fun j => P₂ ω₂ j) i
    refine ⟨Ω₁ × Ω₂, inferInstance, ⟨(Classical.arbitrary Ω₁, Classical.arbitrary Ω₂)⟩, Ps, ?_, ?_⟩
    · intro ⟨ω₁, ω₂⟩ i
      refine Fin.cases ?_ ?_ i
      · exact hdeg₁ ω₁
      · intro j
        exact hdeg₂ ω₂ j
    · intro x
      let bad₁ : Finset Ω₁ :=
        Finset.univ.filter (fun ω₁ : Ω₁ => (P₁ ω₁).eval01 x ≠ bit01 (ZMod p) (c.eval x))
      let bad₂ : Finset Ω₂ :=
        Finset.univ.filter (fun ω₂ : Ω₂ =>
          ∃ j : Fin cs.length, (P₂ ω₂ j).eval01 x ≠ bit01 (ZMod p) ((cs[j]).eval x))
      have hsub :
          Finset.univ.filter (fun ω : Ω₁ × Ω₂ =>
            ∃ i : Fin (c :: cs).length, (Ps ω i).eval01 x ≠ bit01 (ZMod p) (((c :: cs)[i]).eval x)) ⊆
          (bad₁ ×ˢ (Finset.univ : Finset Ω₂)) ∪ ((Finset.univ : Finset Ω₁) ×ˢ bad₂) := by
        intro ⟨ω₁, ω₂⟩ hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        rcases hmem with ⟨i, hi⟩
        rw [Finset.mem_union, Finset.mem_product, Finset.mem_product]
        refine Fin.cases ?_ ?_ i hi
        · intro h0
          left
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩, Finset.mem_univ _⟩
        · intro j hj
          right
          exact ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hj⟩⟩⟩
      have hcard :
          (Finset.univ.filter (fun ω : Ω₁ × Ω₂ =>
            ∃ i : Fin (c :: cs).length,
              (Ps ω i).eval01 x ≠ bit01 (ZMod p) (((c :: cs)[i]).eval x))).card ≤
          bad₁.card * Fintype.card Ω₂ + Fintype.card Ω₁ * bad₂.card := by
        calc
          _ ≤ ((bad₁ ×ˢ (Finset.univ : Finset Ω₂)) ∪ ((Finset.univ : Finset Ω₁) ×ˢ bad₂)).card :=
            Finset.card_le_card hsub
          _ ≤ (bad₁ ×ˢ (Finset.univ : Finset Ω₂)).card +
              ((Finset.univ : Finset Ω₁) ×ˢ bad₂).card := Finset.card_union_le _ _
          _ = bad₁.card * Fintype.card Ω₂ + Fintype.card Ω₁ * bad₂.card := by
            simp [Finset.card_product]
      have h1 := herr₁ x
      have h2 := herr₂ x
      calc
        (Finset.univ.filter (fun ω : Ω₁ × Ω₂ =>
            ∃ i : Fin (c :: cs).length,
              (Ps ω i).eval01 x ≠ bit01 (ZMod p) (((c :: cs)[i]).eval x))).card * p ^ ℓ
          ≤ (bad₁.card * Fintype.card Ω₂ + Fintype.card Ω₁ * bad₂.card) * p ^ ℓ :=
            Nat.mul_le_mul_right _ hcard
        _ = (bad₁.card * p ^ ℓ) * Fintype.card Ω₂ + Fintype.card Ω₁ * (bad₂.card * p ^ ℓ) := by
            ring
        _ ≤ (c.size * Fintype.card Ω₁) * Fintype.card Ω₂ +
            Fintype.card Ω₁ * ((cs.map AC0pCircuit.size).sum * Fintype.card Ω₂) :=
            Nat.add_le_add (Nat.mul_le_mul_right _ h1) (Nat.mul_le_mul_left _ h2)
        _ = ((c :: cs).map AC0pCircuit.size).sum * Fintype.card (Ω₁ × Ω₂) := by
            simp only [List.map_cons, List.sum_cons, Fintype.card_prod]
            ring

/-- **Razborov–Smolensky Probabilistic Polynomial Approximation for `AC⁰[p]`**:
For every prime `p`, every `ℓ ≥ 1`, and every `C : AC0pCircuit n p`, there exists a finite
nonempty probability space `Ω` and a family of multilinear polynomials `P : Ω → MultilinearPoly (ZMod p) n`
such that every `P ω` has degree at most `((p - 1) * ℓ) ^ C.depth`, and for every input `x`,
`#{ω | (P ω).eval01 x ≠ bit01 (ZMod p) (C.eval x)} * p^ℓ ≤ C.size * |Ω|`. -/
theorem ac0p_prob_poly_approx {n p ℓ : ℕ} [hp : Fact p.Prime] (hℓ : 1 ≤ ℓ)
    (C : AC0pCircuit n p) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω)
      (P : Ω → MultilinearPoly (ZMod p) n),
      (∀ ω, (P ω).IsDegLe (((p - 1) * ℓ) ^ C.depth)) ∧
      (∀ x : Fin n → Bool,
        (Finset.univ.filter (fun ω : Ω => (P ω).eval01 x ≠ bit01 (ZMod p) (C.eval x))).card *
          p ^ ℓ ≤ C.size * Fintype.card Ω) := by
  classical
  have hbase_pos : 1 ≤ (p - 1) * ℓ := by
    have hp2 : 2 ≤ p := hp.out.two_le
    exact Nat.mul_pos (by omega) hℓ
  suffices h : ∀ k : ℕ, ∀ C : AC0pCircuit n p, C.nodeCount ≤ k →
      ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω)
        (P : Ω → MultilinearPoly (ZMod p) n),
        (∀ ω, (P ω).IsDegLe (((p - 1) * ℓ) ^ C.depth)) ∧
        (∀ x : Fin n → Bool,
          (Finset.univ.filter (fun ω : Ω => (P ω).eval01 x ≠ bit01 (ZMod p) (C.eval x))).card *
            p ^ ℓ ≤ C.size * Fintype.card Ω) from h C.nodeCount C le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro C hCk
    cases C with
    | const b =>
      refine ⟨Unit, inferInstance, ⟨()⟩, fun _ => constPoly01 (bit01 (ZMod p) b), ?_, ?_⟩
      · intro _
        exact constPoly01_isDegLe _
      · intro x
        have hemp : (Finset.univ.filter (fun _ : Unit =>
            (constPoly01 (bit01 (ZMod p) b)).eval01 x ≠ bit01 (ZMod p) b)) = ∅ := by
          ext u; simp [constPoly01_eval01]
        rw [AC0pCircuit.eval_const, hemp, Finset.card_empty, zero_mul]
        exact Nat.zero_le _
    | input i =>
      refine ⟨Unit, inferInstance, ⟨()⟩, fun _ => varPoly01 i, ?_, ?_⟩
      · intro _
        simpa using varPoly01_isDegLe (K := ZMod p) i
      · intro x
        have hemp : (Finset.univ.filter (fun _ : Unit =>
            (varPoly01 (K := ZMod p) i).eval01 x ≠ bit01 (ZMod p) (x i))) = ∅ := by
          ext u; simp [varPoly01_eval01]
        rw [AC0pCircuit.eval_input, hemp, Finset.card_empty, zero_mul]
        exact Nat.zero_le _
    | not c =>
      have hlt : c.nodeCount < k := by
        simp only [AC0pCircuit.nodeCount] at hCk
        omega
      obtain ⟨Ω, hF, hN, P, hdeg, herr⟩ := ih c.nodeCount hlt c le_rfl
      let : Fintype Ω := hF
      refine ⟨Ω, hF, hN, fun ω => onePoly01 - P ω, ?_, ?_⟩
      · intro ω
        exact onePoly01_isDegLe.sub (hdeg ω)
      · intro x
        have heq :
            Finset.univ.filter (fun ω : Ω =>
              (onePoly01 - P ω).eval01 x ≠ bit01 (ZMod p) (!(c.eval x))) =
            Finset.univ.filter (fun ω : Ω =>
              (P ω).eval01 x ≠ bit01 (ZMod p) (c.eval x)) := by
          ext ω
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            MultilinearPoly.eval01_sub, onePoly01_eval01, bit01_not, ne_eq]
          constructor <;> intro h heq' <;> apply h
          · rw [heq']
          · exact sub_right_inj.mp heq'
        rw [AC0pCircuit.eval_not, heq, AC0pCircuit.size_not]
        calc
          (Finset.univ.filter (fun ω : Ω => (P ω).eval01 x ≠ bit01 (ZMod p) (c.eval x))).card *
              p ^ ℓ ≤ c.size * Fintype.card Ω := herr x
          _ ≤ (1 + c.size) * Fintype.card Ω := Nat.mul_le_mul_right _ (by omega)
    | modp cs =>
      have hchildren : ∀ c ∈ cs,
          ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω)
            (P : Ω → MultilinearPoly (ZMod p) n),
            (∀ ω, (P ω).IsDegLe (((p - 1) * ℓ) ^ c.depth)) ∧
            (∀ x : Fin n → Bool,
              (Finset.univ.filter (fun ω : Ω => (P ω).eval01 x ≠ bit01 (ZMod p) (c.eval x))).card *
                p ^ ℓ ≤ c.size * Fintype.card Ω) := by
        intro c hc
        have hlt : c.nodeCount < k :=
          (AC0pCircuit.nodeCount_lt_nodeCountList_succ hc).trans_le hCk
        exact ih c.nodeCount hlt c le_rfl
      obtain ⟨Ω, hF, hN, Ps, hdeg, herr⟩ := combine_list_prob_poly cs hchildren
      let : Fintype Ω := hF
      let P : Ω → MultilinearPoly (ZMod p) n :=
        fun ω => pow01 (∑ i : Fin cs.length, Ps ω i) (p - 1)
      refine ⟨Ω, hF, hN, P, ?_, ?_⟩
      · intro ω
        have hsum_deg : (∑ i : Fin cs.length, Ps ω i).IsDegLe
            (((p - 1) * ℓ) ^ AC0pCircuit.depthList cs) := by
          apply MultilinearPoly.IsDegLe.sum Finset.univ
          intro i _
          have hdi : (cs[i]).depth ≤ AC0pCircuit.depthList cs :=
            AC0pCircuit.le_depthList_of_mem (List.getElem_mem i.isLt)
          exact (hdeg ω i).mono (Nat.pow_le_pow_right hbase_pos hdi)
        have hpow_deg := pow01_isDegLe hsum_deg (p - 1)
        refine hpow_deg.mono ?_
        rw [AC0pCircuit.depth_modp, add_comm 1, pow_succ']
        exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right (p - 1) hℓ)
      · intro x
        have hsub :
            Finset.univ.filter (fun ω : Ω =>
              (P ω).eval01 x ≠ bit01 (ZMod p) ((AC0pCircuit.modp cs).eval x)) ⊆
            Finset.univ.filter (fun ω : Ω =>
              ∃ i : Fin cs.length, (Ps ω i).eval01 x ≠ bit01 (ZMod p) ((cs[i]).eval x)) := by
          intro ω hω
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
          by_contra hall
          push Not at hall
          apply hω
          dsimp only [P]
          rw [pow01_eval01, MultilinearPoly.eval01_sum]
          have hsum_eq : (∑ i : Fin cs.length, (Ps ω i).eval01 x) =
              ∑ i : Fin cs.length, bit01 (ZMod p) ((cs[i]).eval x) := by
            apply Finset.sum_congr rfl
            intro i _
            exact hall i
          rw [hsum_eq, modp_exact_fermat]
        rw [AC0pCircuit.size_modp]
        calc
          (Finset.univ.filter (fun ω : Ω =>
              (P ω).eval01 x ≠ bit01 (ZMod p) ((AC0pCircuit.modp cs).eval x))).card * p ^ ℓ
            ≤ (Finset.univ.filter (fun ω : Ω =>
                ∃ i : Fin cs.length, (Ps ω i).eval01 x ≠ bit01 (ZMod p) ((cs[i]).eval x))).card *
                p ^ ℓ := Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
          _ ≤ (cs.map AC0pCircuit.size).sum * Fintype.card Ω := herr x
          _ ≤ (1 + (cs.map AC0pCircuit.size).sum) * Fintype.card Ω :=
              Nat.mul_le_mul_right _ (by omega)
    | or cs =>
      have hchildren : ∀ c ∈ cs,
          ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω)
            (P : Ω → MultilinearPoly (ZMod p) n),
            (∀ ω, (P ω).IsDegLe (((p - 1) * ℓ) ^ c.depth)) ∧
            (∀ x : Fin n → Bool,
              (Finset.univ.filter (fun ω : Ω => (P ω).eval01 x ≠ bit01 (ZMod p) (c.eval x))).card *
                p ^ ℓ ≤ c.size * Fintype.card Ω) := by
        intro c hc
        have hlt : c.nodeCount < k :=
          (AC0pCircuit.nodeCount_lt_nodeCountList_succ hc).trans_le hCk
        exact ih c.nodeCount hlt c le_rfl
      obtain ⟨Ω₁, hF₁, hN₁, Ps, hdeg, herr⟩ := combine_list_prob_poly cs hchildren
      let : Fintype Ω₁ := hF₁
      let Ω₂ := Fin ℓ → Fin cs.length → ZMod p
      let P : Ω₁ × Ω₂ → MultilinearPoly (ZMod p) n := fun ⟨ω₁, r⟩ => razborovOrPoly r (Ps ω₁)
      refine ⟨Ω₁ × Ω₂, inferInstance, ⟨(Classical.arbitrary Ω₁, fun _ _ => 0)⟩, P, ?_, ?_⟩
      · intro ⟨ω₁, r⟩
        have hchild_deg : ∀ i : Fin cs.length,
            (Ps ω₁ i).IsDegLe (((p - 1) * ℓ) ^ AC0pCircuit.depthList cs) := by
          intro i
          have hdi : (cs[i]).depth ≤ AC0pCircuit.depthList cs :=
            AC0pCircuit.le_depthList_of_mem (List.getElem_mem i.isLt)
          exact (hdeg ω₁ i).mono (Nat.pow_le_pow_right hbase_pos hdi)
        have hpoly := razborovOrPoly_isDegLe r (Ps ω₁) hchild_deg
        simpa [P, AC0pCircuit.depth_or, add_comm 1, pow_succ'] using hpoly
      · intro x
        let y : Fin cs.length → Bool := fun i => (cs[i]).eval x
        have hor_eq : (AC0pCircuit.or cs).eval x = decide (∃ i : Fin cs.length, y i = true) := by
          rw [AC0pCircuit.eval_or]
          apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true, decide_eq_true_eq, y]
          constructor
          · rintro ⟨c, hc, hce⟩
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
            exact ⟨⟨i, hi⟩, hce⟩
          · rintro ⟨i, hi⟩
            exact ⟨cs[i], List.getElem_mem i.isLt, hi⟩
        let bad₁ : Finset Ω₁ :=
          Finset.univ.filter (fun ω₁ : Ω₁ =>
            ∃ i : Fin cs.length, (Ps ω₁ i).eval01 x ≠ bit01 (ZMod p) (y i))
        let bad₂ : Finset Ω₂ :=
          Finset.univ.filter (fun r : Ω₂ =>
            (if ∀ j : Fin ℓ, ∑ i : Fin cs.length, r j i * bit01 (ZMod p) (y i) = 0
              then (0 : ZMod p) else 1) ≠
            bit01 (ZMod p) (decide (∃ i : Fin cs.length, y i = true)))
        have hsub :
            Finset.univ.filter (fun ω : Ω₁ × Ω₂ =>
              (P ω).eval01 x ≠ bit01 (ZMod p) ((AC0pCircuit.or cs).eval x)) ⊆
            (bad₁ ×ˢ (Finset.univ : Finset Ω₂)) ∪ ((Finset.univ : Finset Ω₁) ×ˢ bad₂) := by
          intro ⟨ω₁, r⟩ hmem
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          rw [Finset.mem_union, Finset.mem_product, Finset.mem_product]
          by_cases hgood : ∀ i : Fin cs.length, (Ps ω₁ i).eval01 x = bit01 (ZMod p) (y i)
          · right
            refine ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            have hev := razborovOrPoly_eval01 r (Ps ω₁) x y hgood
            rwa [← hev, ← hor_eq]
          · left
            push Not at hgood
            exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood⟩, Finset.mem_univ _⟩
        have hcard :
            (Finset.univ.filter (fun ω : Ω₁ × Ω₂ =>
              (P ω).eval01 x ≠ bit01 (ZMod p) ((AC0pCircuit.or cs).eval x))).card ≤
            bad₁.card * Fintype.card Ω₂ + Fintype.card Ω₁ * bad₂.card := by
          calc
            _ ≤ ((bad₁ ×ˢ (Finset.univ : Finset Ω₂)) ∪ ((Finset.univ : Finset Ω₁) ×ˢ bad₂)).card :=
              Finset.card_le_card hsub
            _ ≤ (bad₁ ×ˢ (Finset.univ : Finset Ω₂)).card +
                ((Finset.univ : Finset Ω₁) ×ˢ bad₂).card := Finset.card_union_le _ _
            _ = bad₁.card * Fintype.card Ω₂ + Fintype.card Ω₁ * bad₂.card := by
              simp [Finset.card_product]
        have h1 : bad₁.card * p ^ ℓ ≤ (cs.map AC0pCircuit.size).sum * Fintype.card Ω₁ := herr x
        have h2 : bad₂.card * p ^ ℓ ≤ Fintype.card Ω₂ := razborov_or_prob_error_le y
        rw [AC0pCircuit.size_or]
        calc
          (Finset.univ.filter (fun ω : Ω₁ × Ω₂ =>
              (P ω).eval01 x ≠ bit01 (ZMod p) ((AC0pCircuit.or cs).eval x))).card * p ^ ℓ
            ≤ (bad₁.card * Fintype.card Ω₂ + Fintype.card Ω₁ * bad₂.card) * p ^ ℓ :=
              Nat.mul_le_mul_right _ hcard
          _ = (bad₁.card * p ^ ℓ) * Fintype.card Ω₂ + Fintype.card Ω₁ * (bad₂.card * p ^ ℓ) := by
              ring
          _ ≤ ((cs.map AC0pCircuit.size).sum * Fintype.card Ω₁) * Fintype.card Ω₂ +
              Fintype.card Ω₁ * Fintype.card Ω₂ :=
              Nat.add_le_add (Nat.mul_le_mul_right _ h1) (Nat.mul_le_mul_left _ h2)
          _ = (1 + (cs.map AC0pCircuit.size).sum) * Fintype.card (Ω₁ × Ω₂) := by
              simp only [Fintype.card_prod]
              ring
    | and cs =>
      have hchildren : ∀ c ∈ cs,
          ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω)
            (P : Ω → MultilinearPoly (ZMod p) n),
            (∀ ω, (P ω).IsDegLe (((p - 1) * ℓ) ^ c.depth)) ∧
            (∀ x : Fin n → Bool,
              (Finset.univ.filter (fun ω : Ω => (P ω).eval01 x ≠ bit01 (ZMod p) (c.eval x))).card *
                p ^ ℓ ≤ c.size * Fintype.card Ω) := by
        intro c hc
        have hlt : c.nodeCount < k :=
          (AC0pCircuit.nodeCount_lt_nodeCountList_succ hc).trans_le hCk
        exact ih c.nodeCount hlt c le_rfl
      obtain ⟨Ω₁, hF₁, hN₁, Ps, hdeg, herr⟩ := combine_list_prob_poly cs hchildren
      let : Fintype Ω₁ := hF₁
      let Ω₂ := Fin ℓ → Fin cs.length → ZMod p
      let P : Ω₁ × Ω₂ → MultilinearPoly (ZMod p) n :=
        fun ⟨ω₁, r⟩ => onePoly01 - razborovOrPoly r (fun i => onePoly01 - Ps ω₁ i)
      refine ⟨Ω₁ × Ω₂, inferInstance, ⟨(Classical.arbitrary Ω₁, fun _ _ => 0)⟩, P, ?_, ?_⟩
      · intro ⟨ω₁, r⟩
        have hchild_deg : ∀ i : Fin cs.length,
            (onePoly01 - Ps ω₁ i).IsDegLe (((p - 1) * ℓ) ^ AC0pCircuit.depthList cs) := by
          intro i
          have hdi : (cs[i]).depth ≤ AC0pCircuit.depthList cs :=
            AC0pCircuit.le_depthList_of_mem (List.getElem_mem i.isLt)
          exact onePoly01_isDegLe.sub ((hdeg ω₁ i).mono (Nat.pow_le_pow_right hbase_pos hdi))
        have hpoly := onePoly01_isDegLe.sub
          (razborovOrPoly_isDegLe r (fun i => onePoly01 - Ps ω₁ i) hchild_deg)
        simpa [P, AC0pCircuit.depth_and, add_comm 1, pow_succ'] using hpoly
      · intro x
        let y : Fin cs.length → Bool := fun i => !((cs[i]).eval x)
        have hand_eq : (AC0pCircuit.and cs).eval x = !(decide (∃ i : Fin cs.length, y i = true)) := by
          rw [AC0pCircuit.eval_and]
          apply Bool.eq_iff_iff.mpr
          simp only [List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_exists, y]
          constructor
          · intro hall i
            rw [hall (cs[i]) (List.getElem_mem i.isLt)]
            decide
          · intro h c hc
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
            exact Bool.eq_true_of_not_eq_false (h ⟨i, hi⟩)
        let bad₁ : Finset Ω₁ :=
          Finset.univ.filter (fun ω₁ : Ω₁ =>
            ∃ i : Fin cs.length, (Ps ω₁ i).eval01 x ≠ bit01 (ZMod p) ((cs[i]).eval x))
        let bad₂ : Finset Ω₂ :=
          Finset.univ.filter (fun r : Ω₂ =>
            (if ∀ j : Fin ℓ, ∑ i : Fin cs.length, r j i * bit01 (ZMod p) (y i) = 0
              then (0 : ZMod p) else 1) ≠
            bit01 (ZMod p) (decide (∃ i : Fin cs.length, y i = true)))
        have hsub :
            Finset.univ.filter (fun ω : Ω₁ × Ω₂ =>
              (P ω).eval01 x ≠ bit01 (ZMod p) ((AC0pCircuit.and cs).eval x)) ⊆
            (bad₁ ×ˢ (Finset.univ : Finset Ω₂)) ∪ ((Finset.univ : Finset Ω₁) ×ˢ bad₂) := by
          intro ⟨ω₁, r⟩ hmem
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          rw [Finset.mem_union, Finset.mem_product, Finset.mem_product]
          by_cases hgood : ∀ i : Fin cs.length, (Ps ω₁ i).eval01 x = bit01 (ZMod p) ((cs[i]).eval x)
          · right
            refine ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            have hgood' : ∀ i : Fin cs.length,
                (onePoly01 - Ps ω₁ i).eval01 x = bit01 (ZMod p) (y i) := by
              intro i
              rw [MultilinearPoly.eval01_sub, onePoly01_eval01, hgood i, ← bit01_not]
            have hev := razborovOrPoly_eval01 r (fun i => onePoly01 - Ps ω₁ i) x y hgood'
            intro hbad
            apply hmem
            dsimp only [P]
            rw [MultilinearPoly.eval01_sub, onePoly01_eval01, hev, hbad, hand_eq, bit01_not]
          · left
            push Not at hgood
            exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood⟩, Finset.mem_univ _⟩
        have hcard :
            (Finset.univ.filter (fun ω : Ω₁ × Ω₂ =>
              (P ω).eval01 x ≠ bit01 (ZMod p) ((AC0pCircuit.and cs).eval x))).card ≤
            bad₁.card * Fintype.card Ω₂ + Fintype.card Ω₁ * bad₂.card := by
          calc
            _ ≤ ((bad₁ ×ˢ (Finset.univ : Finset Ω₂)) ∪ ((Finset.univ : Finset Ω₁) ×ˢ bad₂)).card :=
              Finset.card_le_card hsub
            _ ≤ (bad₁ ×ˢ (Finset.univ : Finset Ω₂)).card +
                ((Finset.univ : Finset Ω₁) ×ˢ bad₂).card := Finset.card_union_le _ _
            _ = bad₁.card * Fintype.card Ω₂ + Fintype.card Ω₁ * bad₂.card := by
              simp [Finset.card_product]
        have h1 : bad₁.card * p ^ ℓ ≤ (cs.map AC0pCircuit.size).sum * Fintype.card Ω₁ := herr x
        have h2 : bad₂.card * p ^ ℓ ≤ Fintype.card Ω₂ := razborov_or_prob_error_le y
        rw [AC0pCircuit.size_and]
        calc
          (Finset.univ.filter (fun ω : Ω₁ × Ω₂ =>
              (P ω).eval01 x ≠ bit01 (ZMod p) ((AC0pCircuit.and cs).eval x))).card * p ^ ℓ
            ≤ (bad₁.card * Fintype.card Ω₂ + Fintype.card Ω₁ * bad₂.card) * p ^ ℓ :=
              Nat.mul_le_mul_right _ hcard
          _ = (bad₁.card * p ^ ℓ) * Fintype.card Ω₂ + Fintype.card Ω₁ * (bad₂.card * p ^ ℓ) := by
              ring
          _ ≤ ((cs.map AC0pCircuit.size).sum * Fintype.card Ω₁) * Fintype.card Ω₂ +
              Fintype.card Ω₁ * Fintype.card Ω₂ :=
              Nat.add_le_add (Nat.mul_le_mul_right _ h1) (Nat.mul_le_mul_left _ h2)
          _ = (1 + (cs.map AC0pCircuit.size).sum) * Fintype.card (Ω₁ × Ω₂) := by
              simp only [Fintype.card_prod]
              ring

/-- **Depth-`d` Deterministic Polynomial Approximation for `AC⁰[p]`**:
By finite averaging over the Razborov–Smolensky product probability space, for every prime `p`,
every `ℓ ≥ 1`, and every `C : AC0pCircuit n p` of depth `≤ d`, there exists a **deterministic**
multilinear polynomial `P : MultilinearPoly (ZMod p) n` of degree at most `((p - 1) * ℓ) ^ d`
whose error count on `{0, 1}^n` satisfies
`#{x | P.eval01 x ≠ bit01 (ZMod p) (C.eval x)} * p ^ ℓ ≤ C.size * 2 ^ n`. -/
theorem ac0p_deterministic_poly_approx {n p d ℓ : ℕ} [hp : Fact p.Prime] (hℓ : 1 ≤ ℓ)
    (C : AC0pCircuit n p) (hdepth : C.depth ≤ d) :
    ∃ P : MultilinearPoly (ZMod p) n,
      P.IsDegLe (((p - 1) * ℓ) ^ d) ∧
      (Finset.univ.filter (fun x : Fin n → Bool =>
        P.eval01 x ≠ bit01 (ZMod p) (C.eval x))).card * p ^ ℓ ≤ C.size * 2 ^ n := by
  classical
  have hbase_pos : 1 ≤ (p - 1) * ℓ := Nat.mul_pos (by have := hp.out.two_le; omega) hℓ
  obtain ⟨Ω, hF, hN, P, hdeg, herr⟩ := ac0p_prob_poly_approx hℓ C
  let : Fintype Ω := hF
  -- Double-count failing pairs `(x, ω)` across `x : Fin n → Bool` and `ω : Ω`
  have hsum_err :
      (∑ ω : Ω, (Finset.univ.filter (fun x : Fin n → Bool =>
        (P ω).eval01 x ≠ bit01 (ZMod p) (C.eval x))).card) * p ^ ℓ ≤
      Fintype.card Ω * (C.size * 2 ^ n) := by
    have hfubini :
        (∑ ω : Ω, (Finset.univ.filter (fun x : Fin n → Bool =>
          (P ω).eval01 x ≠ bit01 (ZMod p) (C.eval x))).card) =
        ∑ x : Fin n → Bool, (Finset.univ.filter (fun ω : Ω =>
          (P ω).eval01 x ≠ bit01 (ZMod p) (C.eval x))).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hfubini, Finset.sum_mul]
    calc
      ∑ x : Fin n → Bool,
          (Finset.univ.filter (fun ω : Ω =>
            (P ω).eval01 x ≠ bit01 (ZMod p) (C.eval x))).card * p ^ ℓ
        ≤ ∑ _x : Fin n → Bool, C.size * Fintype.card Ω :=
          Finset.sum_le_sum (fun x _ => herr x)
      _ = Fintype.card (Fin n → Bool) * (C.size * Fintype.card Ω) := by
          simp
      _ = Fintype.card Ω * (C.size * 2 ^ n) := by
          simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
          ring
  -- Pigeonhole / averaging: there exists `ω₀ : Ω` achieving at most the average error count
  have hex : ∃ ω₀ : Ω,
      (Finset.univ.filter (fun x : Fin n → Bool =>
        (P ω₀).eval01 x ≠ bit01 (ZMod p) (C.eval x))).card * p ^ ℓ ≤ C.size * 2 ^ n := by
    by_contra hall
    push Not at hall
    have hgt :
        ∑ _ω : Ω, (C.size * 2 ^ n) <
        ∑ ω : Ω, (Finset.univ.filter (fun x : Fin n → Bool =>
          (P ω).eval01 x ≠ bit01 (ZMod p) (C.eval x))).card * p ^ ℓ :=
      Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset Ω))
        (Finset.univ_nonempty_iff.mpr hN) (fun ω _ => hall ω)
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Finset.sum_mul] at hgt
    omega
  obtain ⟨ω₀, hω₀⟩ := hex
  exact ⟨P ω₀, (hdeg ω₀).mono (Nat.pow_le_pow_right hbase_pos hdepth), hω₀⟩

end RazborovProbabilisticPolynomials

/-! ## Section 4: Central Binomial Upper Bound and Binomial Tail Lower Bound -/

section BinomialBounds

private lemma central_binom_succ_eq (m : ℕ) :
    (m + 1) * (2 * m + 2).choose (m + 1) = (4 * m + 2) * (2 * m).choose m := by
  have h1 : (2 * m + 2).choose (m + 1) * (m + 1) = (2 * m + 2) * (2 * m + 1).choose m := by
    have := Nat.add_one_mul_choose_eq (2 * m + 1) m
    linarith
  have h2 : (2 * m + 1).choose m * (m + 1) = (2 * m + 1) * (2 * m).choose m := by
    have hsym : (2 * m + 1).choose m = (2 * m + 1).choose (m + 1) := by
      have := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
      simpa [show 2 * m + 1 - m = m + 1 by omega] using this.symm
    rw [hsym]
    have := Nat.add_one_mul_choose_eq (2 * m) m
    linarith
  have h3 : (m + 1) * ((m + 1) * (2 * m + 2).choose (m + 1)) =
      (m + 1) * ((4 * m + 2) * (2 * m).choose m) := by
    calc
      (m + 1) * ((m + 1) * (2 * m + 2).choose (m + 1))
        = (m + 1) * ((2 * m + 2).choose (m + 1) * (m + 1)) := by ring
      _ = (m + 1) * ((2 * m + 2) * (2 * m + 1).choose m) := by rw [h1]
      _ = 2 * (m + 1) * ((2 * m + 1).choose m * (m + 1)) := by ring
      _ = 2 * (m + 1) * ((2 * m + 1) * (2 * m).choose m) := by rw [h2]
      _ = (m + 1) * ((4 * m + 2) * (2 * m).choose m) := by ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) h3

private lemma central_binomial_even_sq_bound (m : ℕ) :
    ((2 * m).choose m) ^ 2 * (2 * m + 1) ≤ 4 ^ (2 * m) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hrec := central_binom_succ_eq m
    have hstep :
        (m + 1) ^ 2 * (((2 * (m + 1)).choose (m + 1)) ^ 2 * (2 * (m + 1) + 1)) ≤
        (m + 1) ^ 2 * 4 ^ (2 * (m + 1)) := by
      have hsq : ((m + 1) * (2 * m + 2).choose (m + 1)) ^ 2 =
          ((4 * m + 2) * (2 * m).choose m) ^ 2 := by rw [hrec]
      have hmul_le : 4 * (2 * m + 1) * (2 * m + 3) ≤ 16 * (m + 1) ^ 2 := by nlinarith
      calc
        (m + 1) ^ 2 * (((2 * (m + 1)).choose (m + 1)) ^ 2 * (2 * (m + 1) + 1))
          = ((m + 1) * (2 * m + 2).choose (m + 1)) ^ 2 * (2 * m + 3) := by
              rw [show 2 * (m + 1) = 2 * m + 2 by ring]
              ring
        _ = ((4 * m + 2) * (2 * m).choose m) ^ 2 * (2 * m + 3) := by rw [hsq]
        _ = (4 * (2 * m + 1) * (2 * m + 3)) * (((2 * m).choose m) ^ 2 * (2 * m + 1)) := by ring
        _ ≤ (16 * (m + 1) ^ 2) * 4 ^ (2 * m) := Nat.mul_le_mul hmul_le ih
        _ = (m + 1) ^ 2 * 4 ^ (2 * (m + 1)) := by
            rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]
            ring
    exact Nat.le_of_mul_le_mul_left hstep (pow_pos (Nat.succ_pos m) 2)

/-- **Elementary Central Binomial Upper Bound**: for every `n : ℕ`,
`(n.choose (n / 2))² * (n + 1) ≤ 4^n`. -/
theorem central_binomial_sq_bound (n : ℕ) :
    (n.choose (n / 2)) ^ 2 * (n + 1) ≤ 4 ^ n := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hhalf : (m + m) / 2 = m := by omega
    rw [hhalf, show m + m = 2 * m by ring]
    exact central_binomial_even_sq_bound m
  · have hhalf : (2 * m + 1) / 2 = m := by omega
    rw [hhalf]
    have hdouble : 2 * (2 * m + 1).choose m = (2 * m + 2).choose (m + 1) := by
      have hsym : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
        have := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
        simpa [show 2 * m + 1 - m = m + 1 by omega] using this
      rw [Nat.choose_succ_succ, hsym]
      ring
    have heven := central_binomial_even_sq_bound (m + 1)
    have h4 : 4 * (((2 * m + 1).choose m) ^ 2 * (2 * m + 1 + 1)) ≤ 4 * 4 ^ (2 * m + 1) := by
      calc
        4 * (((2 * m + 1).choose m) ^ 2 * (2 * m + 1 + 1))
          = (2 * (2 * m + 1).choose m) ^ 2 * (2 * m + 2) := by ring
        _ = ((2 * m + 2).choose (m + 1)) ^ 2 * (2 * m + 2) := by rw [hdouble]
        _ ≤ ((2 * (m + 1)).choose (m + 1)) ^ 2 * (2 * (m + 1) + 1) := by
            have : 2 * m + 2 = 2 * (m + 1) := by ring
            rw [this]
            exact Nat.mul_le_mul_left _ (by omega)
        _ ≤ 4 ^ (2 * (m + 1)) := heven
        _ = 4 * 4 ^ (2 * m + 1) := by
            rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, pow_succ, mul_comm]
    exact Nat.le_of_mul_le_mul_left h4 (by decide)

/-- Symmetry lower bound on the upper half of Pascal's row:
`2^n ≤ 2 * (∑ k ∈ Finset.Ioc (n / 2) n, n.choose k) + n.choose (n / 2)`. -/
private lemma two_pow_le_two_mul_upper_half_add_mid (n : ℕ) :
    2 ^ n ≤ 2 * (∑ k ∈ Finset.Ioc (n / 2) n, n.choose k) + n.choose (n / 2) := by
  have hsplit :
      (∑ k ∈ Finset.range (n / 2 + 1), n.choose k) +
      (∑ k ∈ Finset.Ioc (n / 2) n, n.choose k) = 2 ^ n := by
    have hunion :
        Finset.range (n / 2 + 1) ∪ Finset.Ioc (n / 2) n = Finset.range (n + 1) := by
      ext k
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ioc]
      omega
    have hdisj : Disjoint (Finset.range (n / 2 + 1)) (Finset.Ioc (n / 2) n) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_range, Finset.mem_Ioc] at hk1 hk2
      omega
    rw [← Finset.sum_union hdisj, hunion, Nat.sum_range_choose]
  have hlow_le :
      ∑ k ∈ Finset.range (n / 2 + 1), n.choose k ≤
      (∑ k ∈ Finset.Ioc (n / 2) n, n.choose k) + n.choose (n / 2) := by
    rw [Finset.sum_range_succ]
    refine Nat.add_le_add_right ?_ _
    have hbij :
        ∑ k ∈ Finset.range (n / 2), n.choose k =
        ∑ k ∈ Finset.Ioc (n - n / 2) n, n.choose k := by
      refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_range, Finset.mem_Ioc] at hk ⊢
        omega
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.mem_range] at hk₁ hk₂
        omega
      · intro j hj
        simp only [Finset.mem_Ioc] at hj
        refine ⟨n - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k hk
        simp only [Finset.mem_range] at hk
        exact (Nat.choose_symm (by omega)).symm
    rw [hbij]
    refine Finset.sum_le_sum_of_subset ?_
    intro k hk
    simp only [Finset.mem_Ioc] at hk ⊢
    omega
  omega

/-- **Binomial Tail Lower Bound**: for every `n ≥ 1` and `D` satisfying `16 * D² ≤ n`,
the upper binomial tail beyond `n / 2 + D` carries at least a `1 / 8` fraction of `2^n`:
`2^n ≤ 8 * ∑ k ∈ Finset.Ioc (n / 2 + D) n, n.choose k`. -/
theorem binomial_tail_lower_bound {n D : ℕ} (hn : 1 ≤ n) (hD : 16 * D ^ 2 ≤ n) :
    2 ^ n ≤ 8 * ∑ k ∈ Finset.Ioc (n / 2 + D) n, n.choose k := by
  have hmid :
      ∑ k ∈ Finset.Ioc (n / 2) n, n.choose k ≤
      D * n.choose (n / 2) + ∑ k ∈ Finset.Ioc (n / 2 + D) n, n.choose k := by
    have hsub :
        Finset.Ioc (n / 2) n ⊆
        Finset.Ioc (n / 2) (n / 2 + D) ∪ Finset.Ioc (n / 2 + D) n := by
      intro k hk
      simp only [Finset.mem_Ioc, Finset.mem_union] at hk ⊢
      omega
    have hband :
        ∑ k ∈ Finset.Ioc (n / 2) (n / 2 + D), n.choose k ≤ D * n.choose (n / 2) := by
      calc
        ∑ k ∈ Finset.Ioc (n / 2) (n / 2 + D), n.choose k
          ≤ ∑ _k ∈ Finset.Ioc (n / 2) (n / 2 + D), n.choose (n / 2) :=
            Finset.sum_le_sum (fun k _ => Nat.choose_le_middle k n)
        _ = (Finset.Ioc (n / 2) (n / 2 + D)).card * n.choose (n / 2) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ = D * n.choose (n / 2) := by
            rw [Nat.card_Ioc, Nat.add_sub_cancel_left]
    have hdisj : Disjoint (Finset.Ioc (n / 2) (n / 2 + D)) (Finset.Ioc (n / 2 + D) n) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Ioc] at hk1 hk2
      omega
    calc
      ∑ k ∈ Finset.Ioc (n / 2) n, n.choose k
        ≤ ∑ k ∈ Finset.Ioc (n / 2) (n / 2 + D) ∪ Finset.Ioc (n / 2 + D) n, n.choose k :=
          Finset.sum_le_sum_of_subset hsub
      _ = (∑ k ∈ Finset.Ioc (n / 2) (n / 2 + D), n.choose k) +
          (∑ k ∈ Finset.Ioc (n / 2 + D) n, n.choose k) :=
          Finset.sum_union hdisj
      _ ≤ D * n.choose (n / 2) + ∑ k ∈ Finset.Ioc (n / 2 + D) n, n.choose k :=
          Nat.add_le_add_right hband _
  have hcombine :
      2 ^ n ≤
      2 * (∑ k ∈ Finset.Ioc (n / 2 + D) n, n.choose k) + (2 * D + 1) * n.choose (n / 2) := by
    have hhalf := two_pow_le_two_mul_upper_half_add_mid n
    linarith
  have hconst : 16 * (2 * D + 1) ^ 2 ≤ 9 * (n + 1) := by
    cases D with
    | zero => omega
    | succ d =>
      have h3 : 2 * (d + 1) + 1 ≤ 3 * (d + 1) := by omega
      have hsq : (2 * (d + 1) + 1) ^ 2 ≤ (3 * (d + 1)) ^ 2 := Nat.pow_le_pow_left h3 2
      have : 16 * (3 * (d + 1)) ^ 2 = 9 * (16 * (d + 1) ^ 2) := by ring
      nlinarith
  have hsq_bound :
      (4 * (2 * D + 1) * n.choose (n / 2)) ^ 2 ≤ (3 * 2 ^ n) ^ 2 := by
    have hmul :
        (4 * (2 * D + 1) * n.choose (n / 2)) ^ 2 * (n + 1) ≤ (3 * 2 ^ n) ^ 2 * (n + 1) := by
      have hcb := central_binomial_sq_bound n
      have h4n : (2 ^ n) ^ 2 = 4 ^ n := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      calc
        (4 * (2 * D + 1) * n.choose (n / 2)) ^ 2 * (n + 1)
          = (16 * (2 * D + 1) ^ 2) * ((n.choose (n / 2)) ^ 2 * (n + 1)) := by ring
        _ ≤ (9 * (n + 1)) * 4 ^ n := Nat.mul_le_mul hconst hcb
        _ = (3 * 2 ^ n) ^ 2 * (n + 1) := by rw [← h4n]; ring
    exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos n)
  have hlin : 4 * (2 * D + 1) * n.choose (n / 2) ≤ 3 * 2 ^ n := by
    by_contra hgt
    push Not at hgt
    have hlt := Nat.pow_lt_pow_left hgt (by decide : 2 ≠ 0)
    omega
  linarith

end BinomialBounds

/-! ## Section 5: Headline Razborov–Smolensky Lower Bounds and Separations -/

section HeadlineTheorems

/-- **Quantitative Razborov–Smolensky Size Lower Bound (Natural-Number Form)**:
For every odd prime `p`, every `n ≥ 1`, `ℓ ≥ 1`, depth `d`, and `AC0pCircuit n p` of depth `≤ d`
computing `parityBool n`: whenever `16 * (((p - 1) * ℓ)^d)² ≤ n`, we have `p^ℓ ≤ 8 * C.size`. -/
theorem smolensky_ac0p_size_lower_bound_nat {p n d ℓ : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    (hdeg_cond : 16 * (((p - 1) * ℓ) ^ d) ^ 2 ≤ n)
    (C : AC0pCircuit n p) (hdepth : C.depth ≤ d) (hcomp : C.Computes (parityBool n)) :
    p ^ ℓ ≤ 8 * C.size := by
  classical
  set D := ((p - 1) * ℓ) ^ d
  obtain ⟨P, hPdeg, hPerr⟩ := ac0p_deterministic_poly_approx (p := p) hℓ C hdepth
  have h2 : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero_of_odd_prime hp2
  -- Map `P` (approximating `{0, 1}`-parity) to `Q` in `{-1, 1}` coordinates approximating `parityPM`
  let P' : MultilinearPoly (ZMod p) n := onePoly01 - (2 : ZMod p) • P
  have hP'deg : P'.IsDegLe D := onePoly01_isDegLe.sub (hPdeg.smul 2)
  let Q : MultilinearPoly (ZMod p) n := P'.toPolyPM
  have hQdeg : Q.IsDegLe D := MultilinearPoly.toPolyPM_isDegLe hP'deg
  let S : Finset (Fin n → Bool) :=
    Finset.univ.filter (fun x : Fin n → Bool => P.eval01 x = bit01 (ZMod p) (C.eval x))
  have hSagree : ∀ x ∈ S, Q.evalPM x = parityPM (ZMod p) n x := by
    intro x hx
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    dsimp only [Q, P']
    rw [MultilinearPoly.toPolyPM_evalPM h2, MultilinearPoly.eval01_sub, onePoly01_eval01,
      MultilinearPoly.eval01_smul, hx, hcomp x, ← bitPM_eq_one_sub_two_mul_bit01,
      bitPM_parityBool_eq_parityPM]
  -- Apply Smolensky's inapproximability lower bound from `LeanComplexity.PolynomialMethod`
  have hsmol : ∑ k ∈ Finset.Ioc (n / 2 + D) n, n.choose k ≤ (Finset.univ \ S).card :=
    smolensky_error_lower_bound h2 Q hQdeg S hSagree
  have hsdiff : Finset.univ \ S =
      Finset.univ.filter (fun x : Fin n → Bool => P.eval01 x ≠ bit01 (ZMod p) (C.eval x)) := by
    ext x
    simp [S]
  rw [hsdiff] at hsmol
  -- Combine with the binomial tail lower bound
  have htail : 2 ^ n ≤ 8 * ∑ k ∈ Finset.Ioc (n / 2 + D) n, n.choose k :=
    binomial_tail_lower_bound hn hdeg_cond
  have hmul : 2 ^ n * p ^ ℓ ≤ (8 * C.size) * 2 ^ n := by
    calc
      2 ^ n * p ^ ℓ
        ≤ (8 * ∑ k ∈ Finset.Ioc (n / 2 + D) n, n.choose k) * p ^ ℓ :=
          Nat.mul_le_mul_right _ htail
      _ ≤ (8 * (Finset.univ.filter (fun x : Fin n → Bool =>
            P.eval01 x ≠ bit01 (ZMod p) (C.eval x))).card) * p ^ ℓ :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hsmol)
      _ = 8 * ((Finset.univ.filter (fun x : Fin n → Bool =>
            P.eval01 x ≠ bit01 (ZMod p) (C.eval x))).card * p ^ ℓ) := by ring
      _ ≤ 8 * (C.size * 2 ^ n) := Nat.mul_le_mul_left 8 hPerr
      _ = (8 * C.size) * 2 ^ n := by ring
  rw [mul_comm (2 ^ n) (p ^ ℓ)] at hmul
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos (by decide : 0 < 2) n)

/-- **Quantitative Exponential Size Lower Bound (`2^(Ω(n^(1/(2d))))`)**:
For every odd prime `p`, every depth `d ≥ 1`, and every `n ≥ (4 * (p - 1)) ^ (2 * d)`,
any `AC0pCircuit n p` of depth `≤ d` computing `parityBool n` satisfies
`(p : ℝ) ^ ((n : ℝ) ^ (1 / (2 * d : ℝ)) / (4 * (p - 1) : ℝ)) ≤ (8 * p : ℝ) * (C.size : ℝ)`. -/
theorem smolensky_ac0p_size_lower_bound {p n d : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hd : 1 ≤ d) (hn : (4 * (p - 1)) ^ (2 * d) ≤ n)
    (C : AC0pCircuit n p) (hdepth : C.depth ≤ d) (hcomp : C.Computes (parityBool n)) :
    (p : ℝ) ^ ((n : ℝ) ^ (1 / ((2 * d : ℕ) : ℝ)) / ((4 * (p - 1) : ℕ) : ℝ)) ≤
      (8 * p : ℝ) * (C.size : ℝ) := by
  have hp3 : 3 ≤ p := by
    have := hp.out.two_le
    omega
  have h4p_pos : 0 < (4 * (p - 1) : ℕ) := by omega
  have h4p_real_pos : (0 : ℝ) < ((4 * (p - 1) : ℕ) : ℝ) := Nat.cast_pos.mpr h4p_pos
  have hn_pos : 1 ≤ n := by
    have hpow_pos : 1 ≤ (4 * (p - 1)) ^ (2 * d) := Nat.one_le_pow _ _ (by omega)
    omega
  have hn_real_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  set x : ℝ := (n : ℝ) ^ (1 / ((2 * d : ℕ) : ℝ)) / ((4 * (p - 1) : ℕ) : ℝ)
  set ℓ : ℕ := Nat.floor x
  have h2d_pos : (0 : ℝ) < ((2 * d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx_ge_one : 1 ≤ x := by
    dsimp only [x]
    rw [one_le_div h4p_real_pos]
    have hpow_le : (((4 * (p - 1) : ℕ) : ℝ)) ^ (2 * d) ≤ (n : ℝ) := by
      exact_mod_cast hn
    calc
      ((4 * (p - 1) : ℕ) : ℝ)
        = (((4 * (p - 1) : ℕ) : ℝ) ^ ((2 * d : ℕ) : ℝ)) ^ (1 / ((2 * d : ℕ) : ℝ)) := by
          rw [← Real.rpow_mul h4p_real_pos.le, mul_one_div_cancel h2d_pos.ne', Real.rpow_one]
      _ = ((((4 * (p - 1) : ℕ) : ℝ)) ^ (2 * d)) ^ (1 / ((2 * d : ℕ) : ℝ)) := by
          rw [Real.rpow_natCast]
      _ ≤ (n : ℝ) ^ (1 / ((2 * d : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hpow_le (by positivity)
  have hℓ_pos : 1 ≤ ℓ := Nat.le_floor (by simpa using hx_ge_one)
  have hdeg_cond : 16 * (((p - 1) * ℓ) ^ d) ^ 2 ≤ n := by
    have hℓ_le_x : (ℓ : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hmul_le : ((4 * (p - 1) : ℕ) : ℝ) * (ℓ : ℝ) ≤ (n : ℝ) ^ (1 / ((2 * d : ℕ) : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hℓ_le_x h4p_real_pos.le
      dsimp only [x] at this
      rwa [mul_div_cancel₀ _ h4p_real_pos.ne'] at this
    have hpow_real : (((4 * (p - 1) : ℕ) : ℝ) * (ℓ : ℝ)) ^ (2 * d) ≤ (n : ℝ) := by
      calc
        (((4 * (p - 1) : ℕ) : ℝ) * (ℓ : ℝ)) ^ (2 * d)
          ≤ ((n : ℝ) ^ (1 / ((2 * d : ℕ) : ℝ))) ^ (2 * d) :=
            pow_le_pow_left₀ (by positivity) hmul_le (2 * d)
        _ = ((n : ℝ) ^ (1 / ((2 * d : ℕ) : ℝ))) ^ ((2 * d : ℕ) : ℝ) := by
            rw [Real.rpow_natCast]
        _ = (n : ℝ) := by
            rw [← Real.rpow_mul hn_real_nonneg, one_div_mul_cancel h2d_pos.ne', Real.rpow_one]
    have hpow_nat : (4 * (p - 1) * ℓ) ^ (2 * d) ≤ n := by
      have hcast : (((4 * (p - 1) * ℓ) ^ (2 * d) : ℕ) : ℝ) ≤ (n : ℝ) := by
        simpa [Nat.cast_pow, Nat.cast_mul, mul_assoc] using hpow_real
      exact_mod_cast hcast
    have h4_le : 16 ≤ 4 ^ (2 * d) := by
      calc
        16 = 4 ^ 2 := by norm_num
        _ ≤ 4 ^ (2 * d) := Nat.pow_le_pow_right (by decide) (by omega)
    calc
      16 * (((p - 1) * ℓ) ^ d) ^ 2
        = 16 * ((p - 1) * ℓ) ^ (2 * d) := by
          rw [← pow_mul, mul_comm d 2]
      _ ≤ 4 ^ (2 * d) * ((p - 1) * ℓ) ^ (2 * d) := Nat.mul_le_mul_right _ h4_le
      _ = (4 * (p - 1) * ℓ) ^ (2 * d) := by
          rw [← mul_pow, mul_assoc]
      _ ≤ n := hpow_nat
  have hnat : p ^ ℓ ≤ 8 * C.size :=
    smolensky_ac0p_size_lower_bound_nat hp2 hn_pos hℓ_pos hdeg_cond C hdepth hcomp
  have hx_lt : x < ((ℓ + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_floor_add_one x
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  calc
    (p : ℝ) ^ x
      ≤ (p : ℝ) ^ ((ℓ + 1 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hp1 hx_lt.le
    _ = (p : ℝ) ^ (ℓ + 1) := Real.rpow_natCast _ _
    _ = (p : ℝ) * (p : ℝ) ^ ℓ := by rw [pow_succ, mul_comm]
    _ ≤ (p : ℝ) * (8 * (C.size : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast hnat
    _ = (8 * p : ℝ) * (C.size : ℝ) := by ring

/-- Base-2 corollary of `smolensky_ac0p_size_lower_bound`. -/
theorem smolensky_ac0p_size_lower_bound_base2 {p n d : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hd : 1 ≤ d) (hn : (4 * (p - 1)) ^ (2 * d) ≤ n)
    (C : AC0pCircuit n p) (hdepth : C.depth ≤ d) (hcomp : C.Computes (parityBool n)) :
    (2 : ℝ) ^ ((n : ℝ) ^ (1 / ((2 * d : ℕ) : ℝ)) / ((4 * (p - 1) : ℕ) : ℝ)) ≤
      (8 * p : ℝ) * (C.size : ℝ) := by
  have hbase : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.two_le
  have hexp_nonneg :
      (0 : ℝ) ≤ (n : ℝ) ^ (1 / ((2 * d : ℕ) : ℝ)) / ((4 * (p - 1) : ℕ) : ℝ) := by
    positivity
  calc
    (2 : ℝ) ^ ((n : ℝ) ^ (1 / ((2 * d : ℕ) : ℝ)) / ((4 * (p - 1) : ℕ) : ℝ))
      ≤ (p : ℝ) ^ ((n : ℝ) ^ (1 / ((2 * d : ℕ) : ℝ)) / ((4 * (p - 1) : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hbase hexp_nonneg
    _ ≤ (8 * p : ℝ) * (C.size : ℝ) :=
        smolensky_ac0p_size_lower_bound hp2 hd hn C hdepth hcomp

private lemma sq_le_two_pow_of_four_le {t : ℕ} (ht : 4 ≤ t) : t * t ≤ 2 ^ t := by
  induction t with
  | zero => omega
  | succ m ih =>
    by_cases hm : 4 ≤ m
    · have ih' := ih hm
      have h2m : 2 * m + 1 ≤ m * m := by nlinarith
      calc
        (m + 1) * (m + 1) = m * m + (2 * m + 1) := by ring
        _ ≤ m * m + m * m := Nat.add_le_add_left h2m _
        _ = 2 * (m * m) := by ring
        _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih'
        _ = 2 ^ (m + 1) := by rw [pow_succ, mul_comm]
    · have hm3 : m = 3 := by omega
      subst hm3
      decide

private lemma exists_two_pow_gt_mul_pow (A k : ℕ) :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ A * ℓ ^ k < 2 ^ ℓ := by
  let t : ℕ := max 4 (A + k + 1)
  have ht4 : 4 ≤ t := le_max_left _ _
  have htAk : A + k + 1 ≤ t := le_max_right _ _
  have ht_sq : t * t ≤ 2 ^ t := sq_le_two_pow_of_four_le ht4
  have hlin : A + k * t ≤ 2 ^ t := by
    have h1 : A ≤ A * t := Nat.le_mul_of_pos_right A (by omega)
    have h2 : A + k * t ≤ (A + k) * t := by nlinarith
    have h3 : (A + k) * t ≤ t * t := Nat.mul_le_mul_right t (by omega)
    exact (h2.trans h3).trans ht_sq
  refine ⟨2 ^ t, Nat.one_le_pow _ _ (by decide), ?_⟩
  have hA : A < 2 ^ A := Nat.lt_two_pow_self
  calc
    A * (2 ^ t) ^ k
      = A * 2 ^ (k * t) := by rw [← pow_mul, mul_comm t k]
    _ < 2 ^ A * 2 ^ (k * t) := Nat.mul_lt_mul_of_pos_right hA (pow_pos (by decide) _)
    _ = 2 ^ (A + k * t) := (pow_add 2 A (k * t)).symm
    _ ≤ 2 ^ (2 ^ t) := Nat.pow_le_pow_right (by decide) hlin

/-- **Headline Asymptotic Separation (`PARITY ∉ AC⁰[p]`)**:
For every odd prime `p`, the `PARITY` family is NOT in `AC⁰[p]`. -/
theorem parity_not_in_AC0p {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    ¬ InAC0p p parityBool := by
  rintro ⟨d, c, hf⟩
  have hp_ge2 : 2 ≤ p := hp.out.two_le
  -- Choose constants `A, k` bounding `8 * (n + 1)^c` when `n = 16 * ((p - 1) * ℓ)^(2d)`
  let B : ℕ := 17 * (p - 1) ^ (2 * d)
  let A : ℕ := 8 * B ^ c
  let k : ℕ := 2 * d * c
  obtain ⟨ℓ, hℓ, hlt⟩ := exists_two_pow_gt_mul_pow A k
  let n : ℕ := 16 * (((p - 1) * ℓ) ^ d) ^ 2
  have hn_pos : 1 ≤ n := by
    have hbase : 1 ≤ (p - 1) * ℓ := Nat.mul_pos (by omega) hℓ
    have hpow : 1 ≤ (((p - 1) * ℓ) ^ d) ^ 2 := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ hbase)
    dsimp only [n]
    omega
  obtain ⟨C, hdepth, hsize, hcomp⟩ := hf n hn_pos
  have hlb : p ^ ℓ ≤ 8 * C.size :=
    smolensky_ac0p_size_lower_bound_nat hp2 hn_pos hℓ le_rfl C hdepth hcomp
  have hn_le : n + 1 ≤ B * ℓ ^ (2 * d) := by
    have h1 : 1 ≤ (p - 1) ^ (2 * d) * ℓ ^ (2 * d) :=
      Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ hℓ)
    have hn_eq : n = 16 * ((p - 1) ^ (2 * d) * ℓ ^ (2 * d)) := by
      dsimp only [n]
      rw [← pow_mul, mul_comm d 2, mul_pow]
    dsimp only [B]
    linarith
  have hub : 8 * C.size ≤ A * ℓ ^ k := by
    calc
      8 * C.size
        ≤ 8 * (n + 1) ^ c := Nat.mul_le_mul_left 8 hsize
      _ ≤ 8 * (B * ℓ ^ (2 * d)) ^ c := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hn_le c)
      _ = 8 * (B ^ c * (ℓ ^ (2 * d)) ^ c) := by rw [mul_pow]
      _ = A * ℓ ^ k := by
          dsimp only [A, k]
          rw [← pow_mul]
          ring
  have h2p : 2 ^ ℓ ≤ p ^ ℓ := Nat.pow_le_pow_left hp_ge2 ℓ
  omega

/-! ### Bonus: `PARITY ∈ AC⁰[2]` and Concrete Separation `AC⁰[2] ⊈ AC⁰[p]` -/

/-- Explicit depth-1, size-1 `AC⁰[2]` circuit computing `parityBool n`: a single `MOD_2` gate
wired directly to all `n` input variables. -/
def parityAC02Circuit (n : ℕ) : AC0pCircuit n 2 :=
  AC0pCircuit.modp (List.ofFn AC0pCircuit.input)

lemma parityAC02Circuit_depth (n : ℕ) : (parityAC02Circuit n).depth = 1 := by
  unfold parityAC02Circuit
  rw [AC0pCircuit.depth_modp]
  suffices h : AC0pCircuit.depthList (List.ofFn (AC0pCircuit.input (n := n) (p := 2))) = 0 by
    omega
  rw [AC0pCircuit.depthList_eq_foldr]
  have hmap : (List.ofFn (AC0pCircuit.input (n := n) (p := 2))).map AC0pCircuit.depth =
      List.replicate n 0 := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      simp
  rw [hmap]
  have hfold : ∀ m : ℕ, (List.replicate m 0).foldr max 0 = 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ, ih]
  exact hfold n

lemma parityAC02Circuit_size (n : ℕ) : (parityAC02Circuit n).size = 1 := by
  unfold parityAC02Circuit
  rw [AC0pCircuit.size_modp]
  have hmap : (List.ofFn (AC0pCircuit.input (n := n) (p := 2))).map AC0pCircuit.size =
      List.replicate n 0 := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      simp
  rw [hmap, List.sum_replicate, smul_zero, add_zero]

private lemma countP_ofFn_eq_card_filter {n : ℕ} (f : Fin n → Bool) :
    (List.ofFn f).countP id = (Finset.univ.filter (fun i : Fin n => f i = true)).card := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.countP_cons, ih (fun i => f i.succ)]
    have hcard :
        (Finset.univ.filter (fun i : Fin (m + 1) => f i = true)).card =
        (if f 0 = true then 1 else 0) +
        (Finset.univ.filter (fun i : Fin m => f i.succ = true)).card := by
      simp_rw [Finset.card_filter]
      rw [Fin.sum_univ_succ]
    rw [hcard]
    cases hf0 : f 0 <;> simp [add_comm]

lemma parityAC02Circuit_computes (n : ℕ) :
    (parityAC02Circuit n).Computes (parityBool n) := by
  intro x
  unfold parityAC02Circuit parityBool
  rw [AC0pCircuit.eval_modp]
  have hcount :
      (List.ofFn (AC0pCircuit.input (n := n) (p := 2))).countP (fun c => c.eval x) =
      (Finset.univ.filter (fun i : Fin n => x i = true)).card := by
    have hmap : (List.ofFn (AC0pCircuit.input (n := n) (p := 2))).map (fun c => c.eval x) =
        List.ofFn x := by
      apply List.ext_getElem
      · simp
      · intro i hi _
        simp
    have hcm := List.countP_map (p := id)
      (f := fun c : AC0pCircuit n 2 => c.eval x)
      (l := List.ofFn (AC0pCircuit.input (n := n) (p := 2)))
    simp only [Function.id_comp] at hcm
    rw [← hcm, hmap]
    exact countP_ofFn_eq_card_filter x
  rw [hcount]

/-- `PARITY ∈ AC⁰[2]` (witnessed by a depth-1, size-1 circuit for every `n`). -/
theorem parity_in_AC02 : InAC0p 2 parityBool := by
  refine ⟨1, 0, fun n _ => ⟨parityAC02Circuit n, ?_, ?_, parityAC02Circuit_computes n⟩⟩
  · rw [parityAC02Circuit_depth]
  · rw [parityAC02Circuit_size, pow_zero]

/-- **Concrete Class Separation (`AC⁰[2] ⊈ AC⁰[p]`)**:
For every odd prime `p`, `PARITY` witnesses `AC⁰[2] ⊈ AC⁰[p]`. -/
theorem AC02_not_subset_AC0p {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ f : ∀ n, (Fin n → Bool) → Bool, InAC0p 2 f ∧ ¬ InAC0p p f :=
  ⟨parityBool, parity_in_AC02, parity_not_in_AC0p hp2⟩

end HeadlineTheorems

end ComplexityTheory.SmolenskyAC0p
