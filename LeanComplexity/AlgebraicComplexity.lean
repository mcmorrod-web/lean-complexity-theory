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

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Correctness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Complexity Theory (`VP`, `VNP`, Strassen Homogenization, Baur–Strassen, Ryser, Det ∈ VP)

This module develops Valiant's (1979) algebraic complexity theory over an arbitrary commutative
ring `R` with concrete straight-line arithmetic circuits (DAGs), and proves five foundational
theorems with complete proofs and zero custom axioms:

1. **Straight-Line Arithmetic Circuits & Valiant's Classes (`VP` and `VNP`):**
   - Concrete acyclic straight-line programs `ArithProgram R n` and single-output circuits
     `ArithCircuit R n` with gates `{const c, var i, add w₁ w₂, mul w₁ w₂}`, exact multivariate
     polynomial semantics `evalPoly : ArithCircuit R n → MvPolynomial (Fin n) R`, pointwise
     evaluation `eval` (`eval_eq_mvEval`), and syntactic formal degree `formalDeg`
     (`totalDegree_evalPoly_le_formalDeg`).
   - Valiant's algebraic complexity classes `InVP` (polynomial size and polynomial formal degree)
     and `InVNP` (Boolean hypercube sums of `VP` families), together with `VP_subset_VNP`.
2. **Strassen's (1973) Homogenization Theorem (`strassen_homogenization`):**
   - Syntactic homogeneity `IsHomogeneousWith` / `IsHomogeneous` for straight-line arithmetic
     programs (`IsHomogeneousWith.evalWirePoly_isHomogeneous`).
   - Cauchy convolution identity `homogeneousComponent_mul` for `MvPolynomial.homogeneousComponent`.
   - For any straight-line circuit `C` of size `s` and target degree `d`, construction of a
     homogeneous straight-line program of size at most `s * (d + 1) ^ 2` computing all
     homogeneous components `0, 1, ..., d` of `C.evalPoly` simultaneously.
3. **Baur–Strassen (1983) Partial Derivative Theorem (`baur_strassen_theorem`):**
   - Exact algebraic reverse-mode adjoint identity (`sum_var_adjointPoly_eq_pderiv`) holding for
     every commutative ring `R` via double-sum transposition of the circuit's DAG dependencies.
   - Explicit reverse-mode automatic differentiation circuit computing both `P = C.evalPoly` and
     all `n` partial derivatives `MvPolynomial.pderiv i P` simultaneously with total size at most
     `5 * C.size` (`baur_strassen_val_correct`, `baur_strassen_correct`, `baur_strassen_size_le`).
   - Algebraic lower-bound application: over any field `K`, the span of `{1}` together with all
     partial derivatives of `C.evalPoly` has dimension at most `1 + 2 * C.numMul`
     (`baur_strassen_pderiv_finrank_le`), yielding `baur_strassen_power_sum_lower_bound` for
     `∑ i, X i ^ d` (`d ≥ 2`, `(d : K) ≠ 0`).
4. **Permanent, Determinant, Ryser's Formula, and Characteristic 2:**
   - Ryser's (1963) inclusion-exclusion formula `ryser_formula` for `Matrix.permanent` over any
     commutative ring `R`.
   - Explicit `O(n² · 2ⁿ)` arithmetic circuit upper bound `permanent_circuit_upper_bound`.
   - `permanent_in_VNP`: `permanentPoly R` belongs to `VNP` over every commutative ring `R`
     via the Ryser Boolean-hypercube polynomial `∏ j, (1 - 2 * y_j) * ∏ i, ∑ j, y_j * X_{i,j}`.
   - `determinant_permanent_eq_char2`: `M.permanent = M.det` over any ring of characteristic `2`.
5. **Determinant is in `VP` (`determinant_in_VP`):**
   - Division-free `O(n⁴)` straight-line arithmetic circuit of formal degree `≤ n` computing
     `detPoly R n` over any commutative ring `R` via Bird's (2011) matrix recurrence, proving
     `determinant_circuit_upper_bound` and `determinant_in_VP` unconditionally.

## References

- Leslie G. Valiant, *Completeness Classes in Algebra*, STOC 1979, pp. 249–261.
- Volker Strassen, *Vermeidung von Divisionen*, J. Reine Angew. Math. 264:184–202, 1973.
- Walter Baur and Volker Strassen, *The Complexity of Partial Derivatives*,
  Theoretical Computer Science 22(3):317–330, 1983.
- Herbert J. Ryser, *Combinatorial Mathematics*, Carus Mathematical Monographs 14, MAA, 1963.
- Richard S. Bird, *A Simple Division-Free Algorithm for Computing Determinants*,
  Information Processing Letters 111(21–22):1072–1074, 2011.
-/

@[expose] public section

namespace ComplexityTheory.AlgebraicComplexity

open MvPolynomial

/-!
## Section 1: Straight-Line Arithmetic Circuits (`ArithProgram`, `ArithCircuit`) & Valiant's `VP` / `VNP`
-/

/-- A single instruction (gate) in a straight-line arithmetic program over `R` with `n` input
variables. Binary gates reference earlier wires by natural-number indices; acyclicity is enforced
by `ArithGate.WellFormed`. -/
inductive ArithGate (R : Type*) (n : ℕ) : Type _
  | const (c : R)
  | var (i : Fin n)
  | add (w₁ w₂ : ℕ)
  | mul (w₁ w₂ : ℕ)

/-- A gate at wire index `k` is well-formed if any referenced input wires strictly precede `k`. -/
def ArithGate.WellFormed {R : Type*} {n : ℕ} (k : ℕ) : ArithGate R n → Prop
  | .const _ => True
  | .var _ => True
  | .add w₁ w₂ => w₁ < k ∧ w₂ < k
  | .mul w₁ w₂ => w₁ < k ∧ w₂ < k

/-- A concrete acyclic straight-line arithmetic program (DAG) over `R` with `n` input variables
and `size` wires. -/
structure ArithProgram (R : Type*) (n : ℕ) : Type _ where
  size : ℕ
  gates : Fin size → ArithGate R n
  wf : ∀ (k : Fin size), (gates k).WellFormed k.val

/-- A single-output straight-line arithmetic circuit over `R` with `n` input variables. -/
structure ArithCircuit (R : Type*) (n : ℕ) : Type _ where
  program : ArithProgram R n
  out : Fin program.size

namespace ArithProgram

/-- The empty straight-line arithmetic program with `0` wires. -/
def empty (R : Type*) (n : ℕ) : ArithProgram R n where
  size := 0
  gates k := Fin.elim0 k
  wf k := Fin.elim0 k

/-- Exact multivariate polynomial computed at wire `w` of `P`. -/
noncomputable def evalWirePoly {R : Type*} [CommSemiring R] {n : ℕ}
    (P : ArithProgram R n) : Fin P.size → MvPolynomial (Fin n) R :=
  fun w =>
    match h : P.gates w with
    | .const c => MvPolynomial.C c
    | .var i => MvPolynomial.X i
    | .add w₁ w₂ =>
      have hwf : (P.gates w).WellFormed w.val := P.wf w
      have h1 : w₁ < w.val := by rw [h] at hwf; exact hwf.1
      have h2 : w₂ < w.val := by rw [h] at hwf; exact hwf.2
      P.evalWirePoly ⟨w₁, lt_trans h1 w.isLt⟩ + P.evalWirePoly ⟨w₂, lt_trans h2 w.isLt⟩
    | .mul w₁ w₂ =>
      have hwf : (P.gates w).WellFormed w.val := P.wf w
      have h1 : w₁ < w.val := by rw [h] at hwf; exact hwf.1
      have h2 : w₂ < w.val := by rw [h] at hwf; exact hwf.2
      P.evalWirePoly ⟨w₁, lt_trans h1 w.isLt⟩ * P.evalWirePoly ⟨w₂, lt_trans h2 w.isLt⟩
termination_by w => w.val

/-- Pointwise evaluation of wire `w` of `P` at an input assignment `x : Fin n → R`. -/
def evalWire {R : Type*} [CommSemiring R] {n : ℕ}
    (P : ArithProgram R n) (x : Fin n → R) : Fin P.size → R :=
  fun w =>
    match h : P.gates w with
    | .const c => c
    | .var i => x i
    | .add w₁ w₂ =>
      have hwf : (P.gates w).WellFormed w.val := P.wf w
      have h1 : w₁ < w.val := by rw [h] at hwf; exact hwf.1
      have h2 : w₂ < w.val := by rw [h] at hwf; exact hwf.2
      P.evalWire x ⟨w₁, lt_trans h1 w.isLt⟩ + P.evalWire x ⟨w₂, lt_trans h2 w.isLt⟩
    | .mul w₁ w₂ =>
      have hwf : (P.gates w).WellFormed w.val := P.wf w
      have h1 : w₁ < w.val := by rw [h] at hwf; exact hwf.1
      have h2 : w₂ < w.val := by rw [h] at hwf; exact hwf.2
      P.evalWire x ⟨w₁, lt_trans h1 w.isLt⟩ * P.evalWire x ⟨w₂, lt_trans h2 w.isLt⟩
termination_by w => w.val

/-- Syntactic formal degree of wire `w` of `P`. -/
def wireFormalDeg {R : Type*} {n : ℕ} (P : ArithProgram R n) : Fin P.size → ℕ :=
  fun w =>
    match h : P.gates w with
    | .const _ => 0
    | .var _ => 1
    | .add w₁ w₂ =>
      have hwf : (P.gates w).WellFormed w.val := P.wf w
      have h1 : w₁ < w.val := by rw [h] at hwf; exact hwf.1
      have h2 : w₂ < w.val := by rw [h] at hwf; exact hwf.2
      max (P.wireFormalDeg ⟨w₁, lt_trans h1 w.isLt⟩) (P.wireFormalDeg ⟨w₂, lt_trans h2 w.isLt⟩)
    | .mul w₁ w₂ =>
      have hwf : (P.gates w).WellFormed w.val := P.wf w
      have h1 : w₁ < w.val := by rw [h] at hwf; exact hwf.1
      have h2 : w₂ < w.val := by rw [h] at hwf; exact hwf.2
      P.wireFormalDeg ⟨w₁, lt_trans h1 w.isLt⟩ + P.wireFormalDeg ⟨w₂, lt_trans h2 w.isLt⟩
termination_by w => w.val

theorem evalWirePoly_const {R : Type*} [CommSemiring R] {n : ℕ}
    (P : ArithProgram R n) (w : Fin P.size) {c : R} (h : P.gates w = .const c) :
    P.evalWirePoly w = MvPolynomial.C c := by
  rw [evalWirePoly]; split <;> simp_all

theorem evalWirePoly_var {R : Type*} [CommSemiring R] {n : ℕ}
    (P : ArithProgram R n) (w : Fin P.size) {i : Fin n} (h : P.gates w = .var i) :
    P.evalWirePoly w = MvPolynomial.X i := by
  rw [evalWirePoly]; split <;> simp_all

theorem evalWirePoly_add {R : Type*} [CommSemiring R] {n : ℕ}
    (P : ArithProgram R n) (w : Fin P.size) {w₁ w₂ : ℕ} (h : P.gates w = .add w₁ w₂)
    (h1 : w₁ < P.size) (h2 : w₂ < P.size) :
    P.evalWirePoly w = P.evalWirePoly ⟨w₁, h1⟩ + P.evalWirePoly ⟨w₂, h2⟩ := by
  rw [evalWirePoly]; split <;> simp_all

theorem evalWirePoly_mul {R : Type*} [CommSemiring R] {n : ℕ}
    (P : ArithProgram R n) (w : Fin P.size) {w₁ w₂ : ℕ} (h : P.gates w = .mul w₁ w₂)
    (h1 : w₁ < P.size) (h2 : w₂ < P.size) :
    P.evalWirePoly w = P.evalWirePoly ⟨w₁, h1⟩ * P.evalWirePoly ⟨w₂, h2⟩ := by
  rw [evalWirePoly]; split <;> simp_all

theorem evalWire_const {R : Type*} [CommSemiring R] {n : ℕ}
    (P : ArithProgram R n) (x : Fin n → R) (w : Fin P.size) {c : R} (h : P.gates w = .const c) :
    P.evalWire x w = c := by
  rw [evalWire]; split <;> simp_all

theorem evalWire_var {R : Type*} [CommSemiring R] {n : ℕ}
    (P : ArithProgram R n) (x : Fin n → R) (w : Fin P.size) {i : Fin n} (h : P.gates w = .var i) :
    P.evalWire x w = x i := by
  rw [evalWire]; split <;> simp_all

theorem evalWire_add {R : Type*} [CommSemiring R] {n : ℕ}
    (P : ArithProgram R n) (x : Fin n → R) (w : Fin P.size) {w₁ w₂ : ℕ}
    (h : P.gates w = .add w₁ w₂) (h1 : w₁ < P.size) (h2 : w₂ < P.size) :
    P.evalWire x w = P.evalWire x ⟨w₁, h1⟩ + P.evalWire x ⟨w₂, h2⟩ := by
  rw [evalWire]; split <;> simp_all

theorem evalWire_mul {R : Type*} [CommSemiring R] {n : ℕ}
    (P : ArithProgram R n) (x : Fin n → R) (w : Fin P.size) {w₁ w₂ : ℕ}
    (h : P.gates w = .mul w₁ w₂) (h1 : w₁ < P.size) (h2 : w₂ < P.size) :
    P.evalWire x w = P.evalWire x ⟨w₁, h1⟩ * P.evalWire x ⟨w₂, h2⟩ := by
  rw [evalWire]; split <;> simp_all

theorem wireFormalDeg_const {R : Type*} {n : ℕ}
    (P : ArithProgram R n) (w : Fin P.size) {c : R} (h : P.gates w = .const c) :
    P.wireFormalDeg w = 0 := by
  rw [wireFormalDeg]; split <;> simp_all

theorem wireFormalDeg_var {R : Type*} {n : ℕ}
    (P : ArithProgram R n) (w : Fin P.size) {i : Fin n} (h : P.gates w = .var i) :
    P.wireFormalDeg w = 1 := by
  rw [wireFormalDeg]; split <;> simp_all

theorem wireFormalDeg_add {R : Type*} {n : ℕ}
    (P : ArithProgram R n) (w : Fin P.size) {w₁ w₂ : ℕ} (h : P.gates w = .add w₁ w₂)
    (h1 : w₁ < P.size) (h2 : w₂ < P.size) :
    P.wireFormalDeg w = max (P.wireFormalDeg ⟨w₁, h1⟩) (P.wireFormalDeg ⟨w₂, h2⟩) := by
  rw [wireFormalDeg]; split <;> simp_all

theorem wireFormalDeg_mul {R : Type*} {n : ℕ}
    (P : ArithProgram R n) (w : Fin P.size) {w₁ w₂ : ℕ} (h : P.gates w = .mul w₁ w₂)
    (h1 : w₁ < P.size) (h2 : w₂ < P.size) :
    P.wireFormalDeg w = P.wireFormalDeg ⟨w₁, h1⟩ + P.wireFormalDeg ⟨w₂, h2⟩ := by
  rw [wireFormalDeg]; split <;> simp_all

/-- Pointwise wire evaluation agrees with `MvPolynomial.eval` of the wire polynomial. -/
theorem evalWire_eq_mvEval {R : Type*} [CommSemiring R] {n : ℕ}
    (P : ArithProgram R n) (x : Fin n → R) (w : Fin P.size) :
    P.evalWire x w = MvPolynomial.eval x (P.evalWirePoly w) := by
  rcases w with ⟨k, hk⟩
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hwf := P.wf ⟨k, hk⟩
    match h : P.gates ⟨k, hk⟩ with
    | .const c =>
      rw [evalWire_const P x ⟨k, hk⟩ h, evalWirePoly_const P ⟨k, hk⟩ h, MvPolynomial.eval_C]
    | .var i =>
      rw [evalWire_var P x ⟨k, hk⟩ h, evalWirePoly_var P ⟨k, hk⟩ h, MvPolynomial.eval_X]
    | .add w₁ w₂ =>
      rw [h] at hwf
      have h1 : w₁ < P.size := lt_trans hwf.1 hk
      have h2 : w₂ < P.size := lt_trans hwf.2 hk
      rw [evalWire_add P x ⟨k, hk⟩ h h1 h2, evalWirePoly_add P ⟨k, hk⟩ h h1 h2, map_add,
        ih w₁ hwf.1 h1, ih w₂ hwf.2 h2]
    | .mul w₁ w₂ =>
      rw [h] at hwf
      have h1 : w₁ < P.size := lt_trans hwf.1 hk
      have h2 : w₂ < P.size := lt_trans hwf.2 hk
      rw [evalWire_mul P x ⟨k, hk⟩ h h1 h2, evalWirePoly_mul P ⟨k, hk⟩ h h1 h2, map_mul,
        ih w₁ hwf.1 h1, ih w₂ hwf.2 h2]

/-- The semantic total degree of every wire polynomial is bounded by its syntactic formal degree. -/
theorem totalDegree_evalWirePoly_le {R : Type*} [CommSemiring R] {n : ℕ}
    (P : ArithProgram R n) (w : Fin P.size) :
    (P.evalWirePoly w).totalDegree ≤ P.wireFormalDeg w := by
  rcases w with ⟨k, hk⟩
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hwf := P.wf ⟨k, hk⟩
    match h : P.gates ⟨k, hk⟩ with
    | .const c =>
      rw [evalWirePoly_const P ⟨k, hk⟩ h, wireFormalDeg_const P ⟨k, hk⟩ h,
        MvPolynomial.totalDegree_C]
    | .var i =>
      rw [evalWirePoly_var P ⟨k, hk⟩ h, wireFormalDeg_var P ⟨k, hk⟩ h]
      exact (MvPolynomial.isHomogeneous_X R i).totalDegree_le
    | .add w₁ w₂ =>
      rw [h] at hwf
      have h1 : w₁ < P.size := lt_trans hwf.1 hk
      have h2 : w₂ < P.size := lt_trans hwf.2 hk
      rw [evalWirePoly_add P ⟨k, hk⟩ h h1 h2, wireFormalDeg_add P ⟨k, hk⟩ h h1 h2]
      exact le_trans (MvPolynomial.totalDegree_add _ _)
        (max_le_max (ih w₁ hwf.1 h1) (ih w₂ hwf.2 h2))
    | .mul w₁ w₂ =>
      rw [h] at hwf
      have h1 : w₁ < P.size := lt_trans hwf.1 hk
      have h2 : w₂ < P.size := lt_trans hwf.2 hk
      rw [evalWirePoly_mul P ⟨k, hk⟩ h h1 h2, wireFormalDeg_mul P ⟨k, hk⟩ h h1 h2]
      exact le_trans (MvPolynomial.totalDegree_mul _ _)
        (Nat.add_le_add (ih w₁ hwf.1 h1) (ih w₂ hwf.2 h2))

/-- Program `P` extends `Q` if `P` keeps every gate of `Q` at the same wire index. -/
structure Extends {R : Type*} {n : ℕ} (P Q : ArithProgram R n) : Prop where
  le : Q.size ≤ P.size
  gates_eq : ∀ (k : ℕ) (hk : k < Q.size),
    P.gates ⟨k, lt_of_lt_of_le hk le⟩ = Q.gates ⟨k, hk⟩

theorem Extends.refl {R : Type*} {n : ℕ} (P : ArithProgram R n) : P.Extends P :=
  ⟨le_rfl, fun _ _ => rfl⟩

theorem Extends.trans {R : Type*} {n : ℕ} {P Q S : ArithProgram R n}
    (hPQ : P.Extends Q) (hQS : Q.Extends S) : P.Extends S :=
  ⟨le_trans hQS.le hPQ.le, fun k hk => by
    rw [hPQ.gates_eq k (lt_of_lt_of_le hk hQS.le), hQS.gates_eq k hk]⟩

/-- Extending a program preserves the polynomial semantics of all existing wires. -/
theorem evalWirePoly_of_extends {R : Type*} [CommSemiring R] {n : ℕ}
    {P Q : ArithProgram R n} (hExt : P.Extends Q) (k : ℕ) (hk : k < Q.size) :
    P.evalWirePoly ⟨k, lt_of_lt_of_le hk hExt.le⟩ = Q.evalWirePoly ⟨k, hk⟩ := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hwf := Q.wf ⟨k, hk⟩
    have hg := hExt.gates_eq k hk
    match h : Q.gates ⟨k, hk⟩ with
    | .const c =>
      rw [h] at hg
      rw [evalWirePoly_const P _ hg, evalWirePoly_const Q _ h]
    | .var i =>
      rw [h] at hg
      rw [evalWirePoly_var P _ hg, evalWirePoly_var Q _ h]
    | .add w₁ w₂ =>
      rw [h] at hwf hg
      have h1Q : w₁ < Q.size := lt_trans hwf.1 hk
      have h2Q : w₂ < Q.size := lt_trans hwf.2 hk
      have h1P : w₁ < P.size := lt_of_lt_of_le h1Q hExt.le
      have h2P : w₂ < P.size := lt_of_lt_of_le h2Q hExt.le
      rw [evalWirePoly_add P _ hg h1P h2P, evalWirePoly_add Q _ h h1Q h2Q,
        ih w₁ hwf.1 h1Q, ih w₂ hwf.2 h2Q]
    | .mul w₁ w₂ =>
      rw [h] at hwf hg
      have h1Q : w₁ < Q.size := lt_trans hwf.1 hk
      have h2Q : w₂ < Q.size := lt_trans hwf.2 hk
      have h1P : w₁ < P.size := lt_of_lt_of_le h1Q hExt.le
      have h2P : w₂ < P.size := lt_of_lt_of_le h2Q hExt.le
      rw [evalWirePoly_mul P _ hg h1P h2P, evalWirePoly_mul Q _ h h1Q h2Q,
        ih w₁ hwf.1 h1Q, ih w₂ hwf.2 h2Q]

/-- Extending a program preserves the formal degree of all existing wires. -/
theorem wireFormalDeg_of_extends {R : Type*} {n : ℕ}
    {P Q : ArithProgram R n} (hExt : P.Extends Q) (k : ℕ) (hk : k < Q.size) :
    P.wireFormalDeg ⟨k, lt_of_lt_of_le hk hExt.le⟩ = Q.wireFormalDeg ⟨k, hk⟩ := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hwf := Q.wf ⟨k, hk⟩
    have hg := hExt.gates_eq k hk
    match h : Q.gates ⟨k, hk⟩ with
    | .const c =>
      rw [h] at hg
      rw [wireFormalDeg_const P _ hg, wireFormalDeg_const Q _ h]
    | .var i =>
      rw [h] at hg
      rw [wireFormalDeg_var P _ hg, wireFormalDeg_var Q _ h]
    | .add w₁ w₂ =>
      rw [h] at hwf hg
      have h1Q : w₁ < Q.size := lt_trans hwf.1 hk
      have h2Q : w₂ < Q.size := lt_trans hwf.2 hk
      have h1P : w₁ < P.size := lt_of_lt_of_le h1Q hExt.le
      have h2P : w₂ < P.size := lt_of_lt_of_le h2Q hExt.le
      rw [wireFormalDeg_add P _ hg h1P h2P, wireFormalDeg_add Q _ h h1Q h2Q,
        ih w₁ hwf.1 h1Q, ih w₂ hwf.2 h2Q]
    | .mul w₁ w₂ =>
      rw [h] at hwf hg
      have h1Q : w₁ < Q.size := lt_trans hwf.1 hk
      have h2Q : w₂ < Q.size := lt_trans hwf.2 hk
      have h1P : w₁ < P.size := lt_of_lt_of_le h1Q hExt.le
      have h2P : w₂ < P.size := lt_of_lt_of_le h2Q hExt.le
      rw [wireFormalDeg_mul P _ hg h1P h2P, wireFormalDeg_mul Q _ h h1Q h2Q,
        ih w₁ hwf.1 h1Q, ih w₂ hwf.2 h2Q]

/-- Append one well-formed gate `g` to the end of `P`. The new wire index is `P.size`. -/
def push {R : Type*} {n : ℕ} (P : ArithProgram R n) (g : ArithGate R n)
    (hwf : g.WellFormed P.size) : ArithProgram R n where
  size := P.size + 1
  gates k := if h : k.val < P.size then P.gates ⟨k.val, h⟩ else g
  wf k := by
    by_cases h : k.val < P.size
    · simp only [h, ↓reduceDIte]
      exact P.wf ⟨k.val, h⟩
    · simp only [h, ↓reduceDIte]
      have hk : k.val = P.size := by omega
      rw [hk]
      exact hwf

@[simp]
theorem size_push {R : Type*} {n : ℕ} (P : ArithProgram R n) (g : ArithGate R n)
    (hwf : g.WellFormed P.size) : (P.push g hwf).size = P.size + 1 := rfl

theorem extends_push {R : Type*} {n : ℕ} (P : ArithProgram R n) (g : ArithGate R n)
    (hwf : g.WellFormed P.size) : (P.push g hwf).Extends P :=
  ⟨Nat.le_succ P.size, fun k hk => by simp [push, hk]⟩

theorem gates_push_last {R : Type*} {n : ℕ} (P : ArithProgram R n) (g : ArithGate R n)
    (hwf : g.WellFormed P.size) :
    (P.push g hwf).gates ⟨P.size, Nat.lt_succ_self P.size⟩ = g := by
  simp [push]

theorem evalWirePoly_push_const {R : Type*} [CommSemiring R] {n : ℕ}
    (P : ArithProgram R n) (c : R) :
    (P.push (.const c) trivial).evalWirePoly ⟨P.size, Nat.lt_succ_self P.size⟩ =
      MvPolynomial.C c :=
  evalWirePoly_const _ _ (gates_push_last P (.const c) trivial)

theorem evalWirePoly_push_var {R : Type*} [CommSemiring R] {n : ℕ}
    (P : ArithProgram R n) (i : Fin n) :
    (P.push (.var i) trivial).evalWirePoly ⟨P.size, Nat.lt_succ_self P.size⟩ =
      MvPolynomial.X i :=
  evalWirePoly_var _ _ (gates_push_last P (.var i) trivial)

theorem evalWirePoly_push_add {R : Type*} [CommSemiring R] {n : ℕ}
    (P : ArithProgram R n) {w₁ w₂ : ℕ} (h1 : w₁ < P.size) (h2 : w₂ < P.size) :
    (P.push (.add w₁ w₂) ⟨h1, h2⟩).evalWirePoly ⟨P.size, Nat.lt_succ_self P.size⟩ =
      P.evalWirePoly ⟨w₁, h1⟩ + P.evalWirePoly ⟨w₂, h2⟩ := by
  rw [evalWirePoly_add _ _ (gates_push_last P (.add w₁ w₂) ⟨h1, h2⟩)
      (Nat.lt_succ_of_lt h1) (Nat.lt_succ_of_lt h2),
    evalWirePoly_of_extends (extends_push P (.add w₁ w₂) ⟨h1, h2⟩) w₁ h1,
    evalWirePoly_of_extends (extends_push P (.add w₁ w₂) ⟨h1, h2⟩) w₂ h2]

theorem evalWirePoly_push_mul {R : Type*} [CommSemiring R] {n : ℕ}
    (P : ArithProgram R n) {w₁ w₂ : ℕ} (h1 : w₁ < P.size) (h2 : w₂ < P.size) :
    (P.push (.mul w₁ w₂) ⟨h1, h2⟩).evalWirePoly ⟨P.size, Nat.lt_succ_self P.size⟩ =
      P.evalWirePoly ⟨w₁, h1⟩ * P.evalWirePoly ⟨w₂, h2⟩ := by
  rw [evalWirePoly_mul _ _ (gates_push_last P (.mul w₁ w₂) ⟨h1, h2⟩)
      (Nat.lt_succ_of_lt h1) (Nat.lt_succ_of_lt h2),
    evalWirePoly_of_extends (extends_push P (.mul w₁ w₂) ⟨h1, h2⟩) w₁ h1,
    evalWirePoly_of_extends (extends_push P (.mul w₁ w₂) ⟨h1, h2⟩) w₂ h2]

theorem wireFormalDeg_push_const {R : Type*} {n : ℕ}
    (P : ArithProgram R n) (c : R) :
    (P.push (.const c) trivial).wireFormalDeg ⟨P.size, Nat.lt_succ_self P.size⟩ = 0 :=
  wireFormalDeg_const _ _ (gates_push_last P (.const c) trivial)

theorem wireFormalDeg_push_var {R : Type*} {n : ℕ}
    (P : ArithProgram R n) (i : Fin n) :
    (P.push (.var i) trivial).wireFormalDeg ⟨P.size, Nat.lt_succ_self P.size⟩ = 1 :=
  wireFormalDeg_var _ _ (gates_push_last P (.var i) trivial)

theorem wireFormalDeg_push_add {R : Type*} {n : ℕ}
    (P : ArithProgram R n) {w₁ w₂ : ℕ} (h1 : w₁ < P.size) (h2 : w₂ < P.size) :
    (P.push (.add w₁ w₂) ⟨h1, h2⟩).wireFormalDeg ⟨P.size, Nat.lt_succ_self P.size⟩ =
      max (P.wireFormalDeg ⟨w₁, h1⟩) (P.wireFormalDeg ⟨w₂, h2⟩) := by
  rw [wireFormalDeg_add _ _ (gates_push_last P (.add w₁ w₂) ⟨h1, h2⟩)
      (Nat.lt_succ_of_lt h1) (Nat.lt_succ_of_lt h2),
    wireFormalDeg_of_extends (extends_push P (.add w₁ w₂) ⟨h1, h2⟩) w₁ h1,
    wireFormalDeg_of_extends (extends_push P (.add w₁ w₂) ⟨h1, h2⟩) w₂ h2]

theorem wireFormalDeg_push_mul {R : Type*} {n : ℕ}
    (P : ArithProgram R n) {w₁ w₂ : ℕ} (h1 : w₁ < P.size) (h2 : w₂ < P.size) :
    (P.push (.mul w₁ w₂) ⟨h1, h2⟩).wireFormalDeg ⟨P.size, Nat.lt_succ_self P.size⟩ =
      P.wireFormalDeg ⟨w₁, h1⟩ + P.wireFormalDeg ⟨w₂, h2⟩ := by
  rw [wireFormalDeg_mul _ _ (gates_push_last P (.mul w₁ w₂) ⟨h1, h2⟩)
      (Nat.lt_succ_of_lt h1) (Nat.lt_succ_of_lt h2),
    wireFormalDeg_of_extends (extends_push P (.mul w₁ w₂) ⟨h1, h2⟩) w₁ h1,
    wireFormalDeg_of_extends (extends_push P (.mul w₁ w₂) ⟨h1, h2⟩) w₂ h2]

/-- Boolean predicate testing whether a gate is a multiplication gate. -/
def isMulGate {R : Type*} {n : ℕ} : ArithGate R n → Bool
  | .mul _ _ => true
  | _ => false

/-- Boolean predicate testing whether a gate is a variable-input gate. -/
def isVarGate {R : Type*} {n : ℕ} : ArithGate R n → Bool
  | .var _ => true
  | _ => false

/-- Number of multiplication gates in `P`. -/
def numMul {R : Type*} {n : ℕ} (P : ArithProgram R n) : ℕ :=
  (Finset.univ.filter fun k : Fin P.size => isMulGate (P.gates k) = true).card

/-- Number of variable-input gates in `P`. -/
def numVar {R : Type*} {n : ℕ} (P : ArithProgram R n) : ℕ :=
  (Finset.univ.filter fun k : Fin P.size => isVarGate (P.gates k) = true).card

end ArithProgram

namespace ArithCircuit

/-- The size (total gate count) of an arithmetic circuit. -/
def size {R : Type*} {n : ℕ} (C : ArithCircuit R n) : ℕ := C.program.size

/-- The syntactic formal degree of the output wire of an arithmetic circuit. -/
def formalDeg {R : Type*} {n : ℕ} (C : ArithCircuit R n) : ℕ := C.program.wireFormalDeg C.out

/-- The multivariate polynomial computed by an arithmetic circuit. -/
noncomputable def evalPoly {R : Type*} [CommSemiring R] {n : ℕ}
    (C : ArithCircuit R n) : MvPolynomial (Fin n) R :=
  C.program.evalWirePoly C.out

/-- Pointwise evaluation of an arithmetic circuit at `x : Fin n → R`. -/
def eval {R : Type*} [CommSemiring R] {n : ℕ}
    (C : ArithCircuit R n) (x : Fin n → R) : R :=
  C.program.evalWire x C.out

/-- Number of multiplication gates in `C`. -/
def numMul {R : Type*} {n : ℕ} (C : ArithCircuit R n) : ℕ := C.program.numMul

/-- Number of variable-input gates in `C`. -/
def numVar {R : Type*} {n : ℕ} (C : ArithCircuit R n) : ℕ := C.program.numVar

/-- Pointwise circuit evaluation equals evaluating the circuit's polynomial. -/
theorem eval_eq_mvEval {R : Type*} [CommSemiring R] {n : ℕ}
    (C : ArithCircuit R n) (x : Fin n → R) :
    C.eval x = MvPolynomial.eval x C.evalPoly :=
  C.program.evalWire_eq_mvEval x C.out

/-- The semantic total degree of `C.evalPoly` is bounded by `C.formalDeg`. -/
theorem totalDegree_evalPoly_le_formalDeg {R : Type*} [CommSemiring R] {n : ℕ}
    (C : ArithCircuit R n) :
    C.evalPoly.totalDegree ≤ C.formalDeg :=
  C.program.totalDegree_evalWirePoly_le C.out

end ArithCircuit

/-! ### Valiant's Algebraic Complexity Classes `VP` and `VNP` -/

/-- A family of multivariate polynomials over `R`, where the `n`-th polynomial has `v n`
variables. -/
abbrev PolyFamily (R : Type*) [CommSemiring R] (v : ℕ → ℕ) :=
  (n : ℕ) → MvPolynomial (Fin (v n)) R

/-- Valiant's class `VP`: a polynomial family `f` belongs to `VP` if there exist constants
`c, k : ℕ` such that for every `n`, `f n` is computed by a straight-line arithmetic circuit of
size at most `c * (n + 1) ^ k` and formal degree at most `c * (n + 1) ^ k`. -/
def InVP {R : Type*} [CommSemiring R] {v : ℕ → ℕ} (f : PolyFamily R v) : Prop :=
  ∃ c k : ℕ, ∀ n : ℕ, ∃ C : ArithCircuit R (v n),
    C.evalPoly = f n ∧
    C.size ≤ c * (n + 1) ^ k ∧
    C.formalDeg ≤ c * (n + 1) ^ k

/-- Substitute Boolean values `y : Fin m → Bool` (`false ↦ 0`, `true ↦ 1`) for the last `m`
variables of a polynomial in `v + m` variables, preserving the first `v` variables `X 0, ..., X (v-1)`. -/
noncomputable def substBool {R : Type*} [CommSemiring R] {v m : ℕ}
    (y : Fin m → Bool) : MvPolynomial (Fin (v + m)) R →+* MvPolynomial (Fin v) R :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun idx : Fin (v + m) =>
    if h : idx.val < v then
      MvPolynomial.X ⟨idx.val, h⟩
    else
      if y ⟨idx.val - v, by omega⟩ then 1 else 0)

@[simp]
theorem substBool_C {R : Type*} [CommSemiring R] {v m : ℕ}
    (y : Fin m → Bool) (r : R) :
    substBool y (MvPolynomial.C r : MvPolynomial (Fin (v + m)) R) = MvPolynomial.C r :=
  MvPolynomial.eval₂Hom_C _ _ r

theorem substBool_X_left {R : Type*} [CommSemiring R] {v m : ℕ}
    (y : Fin m → Bool) (i : Fin v) :
    substBool y (MvPolynomial.X ⟨i.val, Nat.lt_add_right m i.isLt⟩ :
      MvPolynomial (Fin (v + m)) R) = MvPolynomial.X i := by
  simp [substBool, i.isLt]

theorem substBool_X_right {R : Type*} [CommSemiring R] {v m : ℕ}
    (y : Fin m → Bool) (j : Fin m) :
    substBool y (MvPolynomial.X ⟨v + j.val, Nat.add_lt_add_left j.isLt v⟩ :
      MvPolynomial (Fin (v + m)) R) = if y j then 1 else 0 := by
  have hnot : ¬ (v + j.val < v) := by omega
  simp [substBool, hnot]

/-- Valiant's class `VNP`: a polynomial family `f` belongs to `VNP` if there exist a
polynomially bounded auxiliary variable count `m : ℕ → ℕ` and a `VP` family
`g : PolyFamily R (fun n => v n + m n)` such that for every `n`,
`f n = ∑ y : Fin (m n) → Bool, substBool y (g n)`. -/
def InVNP {R : Type*} [CommSemiring R] {v : ℕ → ℕ} (f : PolyFamily R v) : Prop :=
  ∃ (m : ℕ → ℕ) (cm km : ℕ),
    (∀ n, m n ≤ cm * (n + 1) ^ km) ∧
    ∃ (g : PolyFamily R (fun n => v n + m n)),
      InVP g ∧
      ∀ n, f n = ∑ y : Fin (m n) → Bool, substBool y (g n)

/-- Every `VP` family belongs to `VNP` (`VP ⊆ VNP`), using `0` auxiliary Boolean variables. -/
theorem VP_subset_VNP {R : Type*} [CommSemiring R] {v : ℕ → ℕ} {f : PolyFamily R v}
    (hf : InVP f) : InVNP f := by
  refine ⟨fun _ => 0, 0, 0, fun _ => by simp, f, hf, fun n => ?_⟩
  have huniq : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
    ext y
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext i
    exact Fin.elim0 i
  rw [huniq, Finset.sum_singleton]
  have hid : substBool (R := R) (v := v n) (m := 0) Fin.elim0 = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r; exact substBool_C _ r
    · intro idx
      simp [substBool]
  rw [hid, RingHom.id_apply]

/-!
## Section 2: Strassen's (1973) Homogenization Theorem
-/

/-- Syntactic homogeneity of a straight-line arithmetic program with explicit wire degree
assignment `deg : Fin P.size → ℕ`:
- nonzero constants have degree `0` (while `const 0` may be placed at any homogeneous degree),
- variables have degree `1`,
- addition gates combine wires of identical homogeneous degree,
- multiplication gates sum the homogeneous degrees of their inputs. -/
def ArithProgram.IsHomogeneousWith {R : Type*} [Zero R] {n : ℕ}
    (P : ArithProgram R n) (deg : Fin P.size → ℕ) : Prop :=
  ∀ w : Fin P.size,
    match P.gates w with
    | .const c => c ≠ 0 → deg w = 0
    | .var _ => deg w = 1
    | .add w₁ w₂ =>
      ∀ (h1 : w₁ < P.size) (h2 : w₂ < P.size),
        deg ⟨w₁, h1⟩ = deg w ∧ deg ⟨w₂, h2⟩ = deg w
    | .mul w₁ w₂ =>
      ∀ (h1 : w₁ < P.size) (h2 : w₂ < P.size),
        deg ⟨w₁, h1⟩ + deg ⟨w₂, h2⟩ = deg w

/-- A straight-line arithmetic program is homogeneous if it admits a valid homogeneous degree
assignment. -/
def ArithProgram.IsHomogeneous {R : Type*} [Zero R] {n : ℕ} (P : ArithProgram R n) : Prop :=
  ∃ deg : Fin P.size → ℕ, P.IsHomogeneousWith deg

/-- Soundness of syntactic homogeneity: every wire `w` of a syntactically homogeneous program
computes a homogeneous multivariate polynomial of degree `deg w`. -/
theorem ArithProgram.IsHomogeneousWith.evalWirePoly_isHomogeneous {R : Type*} [CommSemiring R]
    {n : ℕ} {P : ArithProgram R n} {deg : Fin P.size → ℕ}
    (hH : P.IsHomogeneousWith deg) (w : Fin P.size) :
    (P.evalWirePoly w).IsHomogeneous (deg w) := by
  rcases w with ⟨k, hk⟩
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hwf := P.wf ⟨k, hk⟩
    have hwH := hH ⟨k, hk⟩
    match h : P.gates ⟨k, hk⟩ with
    | .const c =>
      rw [h] at hwH
      rw [P.evalWirePoly_const ⟨k, hk⟩ h]
      by_cases hc : c = 0
      · subst hc
        rw [map_zero]
        exact MvPolynomial.isHomogeneous_zero (Fin n) R (deg ⟨k, hk⟩)
      · rw [hwH hc]
        exact MvPolynomial.isHomogeneous_C (Fin n) c
    | .var i =>
      rw [h] at hwH
      rw [P.evalWirePoly_var ⟨k, hk⟩ h, hwH]
      exact MvPolynomial.isHomogeneous_X R i
    | .add w₁ w₂ =>
      rw [h] at hwf hwH
      have h1 : w₁ < P.size := lt_trans hwf.1 hk
      have h2 : w₂ < P.size := lt_trans hwf.2 hk
      obtain ⟨hd1, hd2⟩ := hwH h1 h2
      rw [P.evalWirePoly_add ⟨k, hk⟩ h h1 h2]
      have ih1 := ih w₁ hwf.1 h1
      have ih2 := ih w₂ hwf.2 h2
      rw [hd1] at ih1
      rw [hd2] at ih2
      exact ih1.add ih2
    | .mul w₁ w₂ =>
      rw [h] at hwf hwH
      have h1 : w₁ < P.size := lt_trans hwf.1 hk
      have h2 : w₂ < P.size := lt_trans hwf.2 hk
      have hd := hwH h1 h2
      rw [P.evalWirePoly_mul ⟨k, hk⟩ h h1 h2, ← hd]
      exact (ih w₁ hwf.1 h1).mul (ih w₂ hwf.2 h2)

/-- Every wire of a syntactically homogeneous program has formal degree at most its assigned
homogeneous degree. -/
theorem ArithProgram.IsHomogeneousWith.wireFormalDeg_le {R : Type*} [Zero R] {n : ℕ}
    {P : ArithProgram R n} {deg : Fin P.size → ℕ}
    (hH : P.IsHomogeneousWith deg) (w : Fin P.size) :
    P.wireFormalDeg w ≤ deg w := by
  rcases w with ⟨k, hk⟩
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hwf := P.wf ⟨k, hk⟩
    have hwH := hH ⟨k, hk⟩
    match h : P.gates ⟨k, hk⟩ with
    | .const c =>
      rw [P.wireFormalDeg_const ⟨k, hk⟩ h]
      exact Nat.zero_le _
    | .var i =>
      rw [h] at hwH
      rw [P.wireFormalDeg_var ⟨k, hk⟩ h, hwH]
    | .add w₁ w₂ =>
      rw [h] at hwf hwH
      have h1 : w₁ < P.size := lt_trans hwf.1 hk
      have h2 : w₂ < P.size := lt_trans hwf.2 hk
      obtain ⟨hd1, hd2⟩ := hwH h1 h2
      rw [P.wireFormalDeg_add ⟨k, hk⟩ h h1 h2]
      exact max_le (hd1 ▸ ih w₁ hwf.1 h1) (hd2 ▸ ih w₂ hwf.2 h2)
    | .mul w₁ w₂ =>
      rw [h] at hwf hwH
      have h1 : w₁ < P.size := lt_trans hwf.1 hk
      have h2 : w₂ < P.size := lt_trans hwf.2 hk
      have hd := hwH h1 h2
      rw [P.wireFormalDeg_mul ⟨k, hk⟩ h h1 h2, ← hd]
      exact Nat.add_le_add (ih w₁ hwf.1 h1) (ih w₂ hwf.2 h2)

/-- Cauchy convolution formula for the `k`-th homogeneous component of a product of multivariate
polynomials. -/
theorem homogeneousComponent_mul {R : Type*} [CommSemiring R] {σ : Type*}
    (k : ℕ) (p q : MvPolynomial σ R) :
    MvPolynomial.homogeneousComponent k (p * q) =
      ∑ a ∈ Finset.range (k + 1),
        MvPolynomial.homogeneousComponent a p *
          MvPolynomial.homogeneousComponent (k - a) q := by
  classical
  ext m
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_mul, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_homogeneousComponent]
  rw [Finset.sum_comm]
  have hterm : ∀ x ∈ Finset.antidiagonal m,
      (∑ a ∈ Finset.range (k + 1),
        (if x.1.degree = a then MvPolynomial.coeff x.1 p else 0) *
        (if x.2.degree = k - a then MvPolynomial.coeff x.2 q else 0)) =
      if m.degree = k then MvPolynomial.coeff x.1 p * MvPolynomial.coeff x.2 q else 0 := by
    intro x hx
    have hsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
    have hdeg : x.1.degree + x.2.degree = m.degree := by
      rw [← hsum, map_add]
    by_cases hmk : m.degree = k
    · rw [if_pos hmk]
      have ha_mem : x.1.degree ∈ Finset.range (k + 1) := by
        rw [Finset.mem_range]; omega
      rw [Finset.sum_eq_single x.1.degree]
      · have hsub : x.2.degree = k - x.1.degree := by omega
        simp [hsub]
      · intro a _ hne
        simp [Ne.symm hne]
      · intro hnot; exact (hnot ha_mem).elim
    · rw [if_neg hmk]
      apply Finset.sum_eq_zero
      intro a ha
      rw [Finset.mem_range] at ha
      by_cases h1 : x.1.degree = a
      · have h2 : x.2.degree ≠ k - a := by omega
        simp [h1, h2]
      · simp [h1]
  rw [Finset.sum_congr rfl hterm]
  by_cases hmk : m.degree = k
  · simp [hmk]
  · simp [hmk]

theorem homogeneousComponent_C_eq {R : Type*} [CommSemiring R] {σ : Type*}
    (k : ℕ) (c : R) :
    MvPolynomial.homogeneousComponent k (MvPolynomial.C c : MvPolynomial σ R) =
      if k = 0 then MvPolynomial.C c else 0 := by
  rw [MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_C σ c)]

theorem homogeneousComponent_X_eq {R : Type*} [CommSemiring R] {σ : Type*}
    (k : ℕ) (i : σ) :
    MvPolynomial.homogeneousComponent k (MvPolynomial.X i : MvPolynomial σ R) =
      if k = 1 then MvPolynomial.X i else 0 := by
  rw [MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_X R i)]

/-- State carried during Strassen's homogenization construction: a homogeneous program `prog`
together with its degree assignment `deg`. -/
structure HomBuilder (R : Type*) [Zero R] (n : ℕ) : Type _ where
  prog : ArithProgram R n
  deg : Fin prog.size → ℕ
  hom : prog.IsHomogeneousWith deg

namespace HomBuilder

/-- Empty homogeneous builder. -/
def empty (R : Type*) [Zero R] (n : ℕ) : HomBuilder R n where
  prog := ArithProgram.empty R n
  deg k := Fin.elim0 k
  hom k := Fin.elim0 k

/-- Builder `B'` extends `B` if the underlying program extends `B.prog` and preserves degrees. -/
structure Extends {R : Type*} [Zero R] {n : ℕ} (B' B : HomBuilder R n) : Prop where
  progExt : B'.prog.Extends B.prog
  deg_eq : ∀ (k : ℕ) (hk : k < B.prog.size),
    B'.deg ⟨k, lt_of_lt_of_le hk progExt.le⟩ = B.deg ⟨k, hk⟩

theorem Extends.refl {R : Type*} [Zero R] {n : ℕ} (B : HomBuilder R n) : B.Extends B :=
  ⟨ArithProgram.Extends.refl B.prog, fun _ _ => rfl⟩

theorem Extends.trans {R : Type*} [Zero R] {n : ℕ} {B₁ B₂ B₃ : HomBuilder R n}
    (h12 : B₁.Extends B₂) (h23 : B₂.Extends B₃) : B₁.Extends B₃ :=
  ⟨h12.progExt.trans h23.progExt, fun k hk => by
    rw [h12.deg_eq k (lt_of_lt_of_le hk h23.progExt.le), h23.deg_eq k hk]⟩

/-- Append a constant `0` gate assigned any homogeneous degree `k`. -/
def pushZero {R : Type*} [Zero R] {n : ℕ} (B : HomBuilder R n) (k : ℕ) : HomBuilder R n where
  prog := B.prog.push (.const 0) trivial
  deg w := if h : w.val < B.prog.size then B.deg ⟨w.val, h⟩ else k
  hom w := by
    by_cases h : w.val < B.prog.size
    · have hg : (B.prog.push (.const 0) trivial).gates w = B.prog.gates ⟨w.val, h⟩ := by
        simp [ArithProgram.push, h]
      rw [hg]
      have hprev := B.hom ⟨w.val, h⟩
      have hwf := B.prog.wf ⟨w.val, h⟩
      cases hg' : B.prog.gates ⟨w.val, h⟩ with
      | const c =>
        rw [hg'] at hprev
        intro hc
        simp only [h, ↓reduceDIte]
        exact hprev hc
      | var i =>
        rw [hg'] at hprev
        simp only [h, ↓reduceDIte]
        exact hprev
      | add w₁ w₂ =>
        rw [hg'] at hprev hwf
        intro _ _
        have h1 : w₁ < B.prog.size := lt_trans hwf.1 h
        have h2 : w₂ < B.prog.size := lt_trans hwf.2 h
        simp only [h, h1, h2, ↓reduceDIte]
        exact hprev h1 h2
      | mul w₁ w₂ =>
        rw [hg'] at hprev hwf
        intro _ _
        have h1 : w₁ < B.prog.size := lt_trans hwf.1 h
        have h2 : w₂ < B.prog.size := lt_trans hwf.2 h
        simp only [h, h1, h2, ↓reduceDIte]
        exact hprev h1 h2
    · have hg : (B.prog.push (.const 0) trivial).gates w = .const 0 := by
        simp [ArithProgram.push, h]
      rw [hg]
      intro h0
      exact (h0 rfl).elim

/-- Append a constant `c` gate at degree `0`. -/
def pushConst {R : Type*} [Zero R] {n : ℕ} (B : HomBuilder R n) (c : R) : HomBuilder R n where
  prog := B.prog.push (.const c) trivial
  deg w := if h : w.val < B.prog.size then B.deg ⟨w.val, h⟩ else 0
  hom w := by
    by_cases h : w.val < B.prog.size
    · have hg : (B.prog.push (.const c) trivial).gates w = B.prog.gates ⟨w.val, h⟩ := by
        simp [ArithProgram.push, h]
      rw [hg]
      have hprev := B.hom ⟨w.val, h⟩
      have hwf := B.prog.wf ⟨w.val, h⟩
      cases hg' : B.prog.gates ⟨w.val, h⟩ with
      | const c' =>
        rw [hg'] at hprev
        intro hc; simp only [h, ↓reduceDIte]; exact hprev hc
      | var i =>
        rw [hg'] at hprev
        simp only [h, ↓reduceDIte]; exact hprev
      | add w₁ w₂ =>
        rw [hg'] at hprev hwf
        intro _ _
        have h1 : w₁ < B.prog.size := lt_trans hwf.1 h
        have h2 : w₂ < B.prog.size := lt_trans hwf.2 h
        simp only [h, h1, h2, ↓reduceDIte]
        exact hprev h1 h2
      | mul w₁ w₂ =>
        rw [hg'] at hprev hwf
        intro _ _
        have h1 : w₁ < B.prog.size := lt_trans hwf.1 h
        have h2 : w₂ < B.prog.size := lt_trans hwf.2 h
        simp only [h, h1, h2, ↓reduceDIte]
        exact hprev h1 h2
    · have hg : (B.prog.push (.const c) trivial).gates w = .const c := by
        simp [ArithProgram.push, h]
      rw [hg]
      intro _; simp [h]

/-- Append a variable `i` gate at degree `1`. -/
def pushVar {R : Type*} [Zero R] {n : ℕ} (B : HomBuilder R n) (i : Fin n) : HomBuilder R n where
  prog := B.prog.push (.var i) trivial
  deg w := if h : w.val < B.prog.size then B.deg ⟨w.val, h⟩ else 1
  hom w := by
    by_cases h : w.val < B.prog.size
    · have hg : (B.prog.push (.var i) trivial).gates w = B.prog.gates ⟨w.val, h⟩ := by
        simp [ArithProgram.push, h]
      rw [hg]
      have hprev := B.hom ⟨w.val, h⟩
      have hwf := B.prog.wf ⟨w.val, h⟩
      cases hg' : B.prog.gates ⟨w.val, h⟩ with
      | const c' =>
        rw [hg'] at hprev
        intro hc; simp only [h, ↓reduceDIte]; exact hprev hc
      | var i' =>
        rw [hg'] at hprev
        simp only [h, ↓reduceDIte]; exact hprev
      | add w₁ w₂ =>
        rw [hg'] at hprev hwf
        intro _ _
        have h1 : w₁ < B.prog.size := lt_trans hwf.1 h
        have h2 : w₂ < B.prog.size := lt_trans hwf.2 h
        simp only [h, h1, h2, ↓reduceDIte]
        exact hprev h1 h2
      | mul w₁ w₂ =>
        rw [hg'] at hprev hwf
        intro _ _
        have h1 : w₁ < B.prog.size := lt_trans hwf.1 h
        have h2 : w₂ < B.prog.size := lt_trans hwf.2 h
        simp only [h, h1, h2, ↓reduceDIte]
        exact hprev h1 h2
    · have hg : (B.prog.push (.var i) trivial).gates w = .var i := by
        simp [ArithProgram.push, h]
      rw [hg]
      simp [h]

/-- Append an addition gate of two wires of equal homogeneous degree `k`. -/
def pushAdd {R : Type*} [Zero R] {n : ℕ} (B : HomBuilder R n)
    (w₁ w₂ k : ℕ) (h1 : w₁ < B.prog.size) (h2 : w₂ < B.prog.size)
    (hd1 : B.deg ⟨w₁, h1⟩ = k) (hd2 : B.deg ⟨w₂, h2⟩ = k) : HomBuilder R n where
  prog := B.prog.push (.add w₁ w₂) ⟨h1, h2⟩
  deg w := if h : w.val < B.prog.size then B.deg ⟨w.val, h⟩ else k
  hom w := by
    by_cases h : w.val < B.prog.size
    · have hg : (B.prog.push (.add w₁ w₂) ⟨h1, h2⟩).gates w = B.prog.gates ⟨w.val, h⟩ := by
        simp [ArithProgram.push, h]
      rw [hg]
      have hprev := B.hom ⟨w.val, h⟩
      have hwf := B.prog.wf ⟨w.val, h⟩
      cases hg' : B.prog.gates ⟨w.val, h⟩ with
      | const c' =>
        rw [hg'] at hprev
        intro hc; simp only [h, ↓reduceDIte]; exact hprev hc
      | var i' =>
        rw [hg'] at hprev
        simp only [h, ↓reduceDIte]; exact hprev
      | add u₁ u₂ =>
        rw [hg'] at hprev hwf
        intro _ _
        have hu1 : u₁ < B.prog.size := lt_trans hwf.1 h
        have hu2 : u₂ < B.prog.size := lt_trans hwf.2 h
        simp only [h, hu1, hu2, ↓reduceDIte]
        exact hprev hu1 hu2
      | mul u₁ u₂ =>
        rw [hg'] at hprev hwf
        intro _ _
        have hu1 : u₁ < B.prog.size := lt_trans hwf.1 h
        have hu2 : u₂ < B.prog.size := lt_trans hwf.2 h
        simp only [h, hu1, hu2, ↓reduceDIte]
        exact hprev hu1 hu2
    · have hg : (B.prog.push (.add w₁ w₂) ⟨h1, h2⟩).gates w = .add w₁ w₂ := by
        simp [ArithProgram.push, h]
      rw [hg]
      intro _ _
      simp [h, h1, h2, hd1, hd2]

/-- Append a multiplication gate of wires of homogeneous degrees `k₁` and `k₂`. -/
def pushMul {R : Type*} [Zero R] {n : ℕ} (B : HomBuilder R n)
    (w₁ w₂ k₁ k₂ : ℕ) (h1 : w₁ < B.prog.size) (h2 : w₂ < B.prog.size)
    (hd1 : B.deg ⟨w₁, h1⟩ = k₁) (hd2 : B.deg ⟨w₂, h2⟩ = k₂) : HomBuilder R n where
  prog := B.prog.push (.mul w₁ w₂) ⟨h1, h2⟩
  deg w := if h : w.val < B.prog.size then B.deg ⟨w.val, h⟩ else k₁ + k₂
  hom w := by
    by_cases h : w.val < B.prog.size
    · have hg : (B.prog.push (.mul w₁ w₂) ⟨h1, h2⟩).gates w = B.prog.gates ⟨w.val, h⟩ := by
        simp [ArithProgram.push, h]
      rw [hg]
      have hprev := B.hom ⟨w.val, h⟩
      have hwf := B.prog.wf ⟨w.val, h⟩
      cases hg' : B.prog.gates ⟨w.val, h⟩ with
      | const c' =>
        rw [hg'] at hprev
        intro hc; simp only [h, ↓reduceDIte]; exact hprev hc
      | var i' =>
        rw [hg'] at hprev
        simp only [h, ↓reduceDIte]; exact hprev
      | add u₁ u₂ =>
        rw [hg'] at hprev hwf
        intro _ _
        have hu1 : u₁ < B.prog.size := lt_trans hwf.1 h
        have hu2 : u₂ < B.prog.size := lt_trans hwf.2 h
        simp only [h, hu1, hu2, ↓reduceDIte]
        exact hprev hu1 hu2
      | mul u₁ u₂ =>
        rw [hg'] at hprev hwf
        intro _ _
        have hu1 : u₁ < B.prog.size := lt_trans hwf.1 h
        have hu2 : u₂ < B.prog.size := lt_trans hwf.2 h
        simp only [h, hu1, hu2, ↓reduceDIte]
        exact hprev hu1 hu2
    · have hg : (B.prog.push (.mul w₁ w₂) ⟨h1, h2⟩).gates w = .mul w₁ w₂ := by
        simp [ArithProgram.push, h]
      rw [hg]
      intro _ _
      simp [h, h1, h2, hd1, hd2]

theorem extends_pushZero {R : Type*} [Zero R] {n : ℕ} (B : HomBuilder R n) (k : ℕ) :
    (B.pushZero k).Extends B :=
  ⟨ArithProgram.extends_push B.prog (.const 0) trivial, fun m hm => by simp [pushZero, hm]⟩

theorem extends_pushConst {R : Type*} [Zero R] {n : ℕ} (B : HomBuilder R n) (c : R) :
    (B.pushConst c).Extends B :=
  ⟨ArithProgram.extends_push B.prog (.const c) trivial, fun m hm => by simp [pushConst, hm]⟩

theorem extends_pushVar {R : Type*} [Zero R] {n : ℕ} (B : HomBuilder R n) (i : Fin n) :
    (B.pushVar i).Extends B :=
  ⟨ArithProgram.extends_push B.prog (.var i) trivial, fun m hm => by simp [pushVar, hm]⟩

theorem extends_pushAdd {R : Type*} [Zero R] {n : ℕ} (B : HomBuilder R n)
    (w₁ w₂ k : ℕ) (h1 : w₁ < B.prog.size) (h2 : w₂ < B.prog.size)
    (hd1 : B.deg ⟨w₁, h1⟩ = k) (hd2 : B.deg ⟨w₂, h2⟩ = k) :
    (B.pushAdd w₁ w₂ k h1 h2 hd1 hd2).Extends B :=
  ⟨ArithProgram.extends_push B.prog (.add w₁ w₂) ⟨h1, h2⟩, fun m hm => by simp [pushAdd, hm]⟩

theorem extends_pushMul {R : Type*} [Zero R] {n : ℕ} (B : HomBuilder R n)
    (w₁ w₂ k₁ k₂ : ℕ) (h1 : w₁ < B.prog.size) (h2 : w₂ < B.prog.size)
    (hd1 : B.deg ⟨w₁, h1⟩ = k₁) (hd2 : B.deg ⟨w₂, h2⟩ = k₂) :
    (B.pushMul w₁ w₂ k₁ k₂ h1 h2 hd1 hd2).Extends B :=
  ⟨ArithProgram.extends_push B.prog (.mul w₁ w₂) ⟨h1, h2⟩, fun m hm => by simp [pushMul, hm]⟩

/-- Build the Cauchy convolution `∑_{a = 0}^{j} u(a) * v(j - a)` in `2 * j + 1` homogeneous gates
of degree `j`. -/
def pushCauchyAux {R : Type*} [CommSemiring R] {n : ℕ}
    (B : HomBuilder R n) (j : ℕ)
    (u v : ℕ → ℕ)
    (hu : ∀ a ≤ j, u a < B.prog.size)
    (hv : ∀ b ≤ j, v b < B.prog.size)
    (hdu : ∀ (a : ℕ) (ha : a ≤ j), B.deg ⟨u a, hu a ha⟩ = a)
    (hdv : ∀ (b : ℕ) (hb : b ≤ j), B.deg ⟨v b, hv b hb⟩ = b) :
    (m : ℕ) → (hm : m ≤ j) →
    { res : HomBuilder R n × ℕ //
      res.1.Extends B ∧
      res.1.prog.size = B.prog.size + (2 * m + 1) ∧
      ∃ hlt : res.2 < res.1.prog.size,
        res.1.deg ⟨res.2, hlt⟩ = j ∧
        res.1.prog.evalWirePoly ⟨res.2, hlt⟩ =
          ∑ a : Fin (m + 1),
            B.prog.evalWirePoly ⟨u a.val, hu a.val (by omega)⟩ *
              B.prog.evalWirePoly ⟨v (j - a.val), hv (j - a.val) (Nat.sub_le _ _)⟩ }
  | 0, hm =>
    let B1 := B.pushMul (u 0) (v j) 0 j (hu 0 (Nat.zero_le j)) (hv j le_rfl)
      (hdu 0 (Nat.zero_le j)) (hdv j le_rfl)
    ⟨(B1, B.prog.size), by
      refine ⟨B.extends_pushMul (u 0) (v j) 0 j (hu 0 (Nat.zero_le j)) (hv j le_rfl)
        (hdu 0 (Nat.zero_le j)) (hdv j le_rfl), rfl, ?_⟩
      refine ⟨Nat.lt_succ_self B.prog.size, ?_, ?_⟩
      · simp [B1, pushMul]
      · change (B.prog.push (.mul (u 0) (v j)) ⟨hu 0 (Nat.zero_le j), hv j le_rfl⟩).evalWirePoly
          ⟨B.prog.size, Nat.lt_succ_self B.prog.size⟩ = _
        rw [Fin.sum_univ_one]
        exact B.prog.evalWirePoly_push_mul (hu 0 (Nat.zero_le j)) (hv j le_rfl)⟩
  | m + 1, hm =>
    let prev := pushCauchyAux B j u v hu hv hdu hdv m (Nat.le_of_succ_le hm)
    let B1 := prev.1.1
    let acc := prev.1.2
    have hExt1 : B1.Extends B := prev.2.1
    have hSize1 : B1.prog.size = B.prog.size + (2 * m + 1) := prev.2.2.1
    let hAcc : acc < B1.prog.size := prev.2.2.2.choose
    have hAccDeg : B1.deg ⟨acc, hAcc⟩ = j := prev.2.2.2.choose_spec.1
    have hAccEval := prev.2.2.2.choose_spec.2
    have hu1 : u (m + 1) < B1.prog.size := lt_of_lt_of_le (hu (m + 1) hm) hExt1.progExt.le
    have hv1 : v (j - (m + 1)) < B1.prog.size :=
      lt_of_lt_of_le (hv (j - (m + 1)) (Nat.sub_le _ _)) hExt1.progExt.le
    have hdu1 : B1.deg ⟨u (m + 1), hu1⟩ = m + 1 := by
      rw [hExt1.deg_eq _ (hu (m + 1) hm), hdu (m + 1) hm]
    have hdv1 : B1.deg ⟨v (j - (m + 1)), hv1⟩ = j - (m + 1) := by
      rw [hExt1.deg_eq _ (hv (j - (m + 1)) (Nat.sub_le _ _)),
        hdv (j - (m + 1)) (Nat.sub_le _ _)]
    let B2 := B1.pushMul (u (m + 1)) (v (j - (m + 1))) (m + 1) (j - (m + 1)) hu1 hv1 hdu1 hdv1
    have hExt2 : B2.Extends B1 :=
      B1.extends_pushMul (u (m + 1)) (v (j - (m + 1))) (m + 1) (j - (m + 1)) hu1 hv1 hdu1 hdv1
    have hAcc2 : acc < B2.prog.size := lt_of_lt_of_le hAcc hExt2.progExt.le
    have hProd2 : B1.prog.size < B2.prog.size := Nat.lt_succ_self B1.prog.size
    have hAccDeg2 : B2.deg ⟨acc, hAcc2⟩ = j := by
      rw [hExt2.deg_eq _ hAcc, hAccDeg]
    have hProdDeg2 : B2.deg ⟨B1.prog.size, hProd2⟩ = j := by
      simp [B2, pushMul]; omega
    let B3 := B2.pushAdd acc B1.prog.size j hAcc2 hProd2 hAccDeg2 hProdDeg2
    ⟨(B3, B2.prog.size), by
      have hExt3 : B3.Extends B2 :=
        B2.extends_pushAdd acc B1.prog.size j hAcc2 hProd2 hAccDeg2 hProdDeg2
      refine ⟨hExt3.trans (hExt2.trans hExt1), ?_, ?_⟩
      · change (B1.prog.size + 1) + 1 = B.prog.size + (2 * (m + 1) + 1); omega
      · refine ⟨Nat.lt_succ_self B2.prog.size, ?_, ?_⟩
        · simp [B3, pushAdd]
        · change (B2.prog.push (.add acc B1.prog.size) ⟨hAcc2, hProd2⟩).evalWirePoly
            ⟨B2.prog.size, Nat.lt_succ_self B2.prog.size⟩ = _
          rw [B2.prog.evalWirePoly_push_add hAcc2 hProd2]
          rw [ArithProgram.evalWirePoly_of_extends hExt2.progExt acc hAcc, hAccEval]
          have hB2mul : B2.prog.evalWirePoly ⟨B1.prog.size, hProd2⟩ =
              B1.prog.evalWirePoly ⟨u (m + 1), hu1⟩ *
                B1.prog.evalWirePoly ⟨v (j - (m + 1)), hv1⟩ :=
            B1.prog.evalWirePoly_push_mul hu1 hv1
          rw [hB2mul,
            ArithProgram.evalWirePoly_of_extends hExt1.progExt (u (m + 1)) (hu (m + 1) hm),
            ArithProgram.evalWirePoly_of_extends hExt1.progExt (v (j - (m + 1)))
              (hv (j - (m + 1)) (Nat.sub_le _ _))]
          symm
          rw [Fin.sum_univ_castSucc]
          rfl⟩

end HomBuilder

/-- Compute the single degree-`m` homogeneous component of gate `k` of `P`, extending `B` by at
most `2 * m + 1` homogeneous gates. -/
def homogenizeSingleDeg {R : Type*} [CommSemiring R] {n : ℕ}
    (P : ArithProgram R n) (d : ℕ)
    (k : ℕ) (hk : k < P.size)
    (B : HomBuilder R n)
    (wire : (w : ℕ) → w < k → ℕ → ℕ)
    (hWireLt : ∀ (w : ℕ) (hw : w < k) (j : ℕ), j ≤ d → wire w hw j < B.prog.size)
    (hWireDeg : ∀ (w : ℕ) (hw : w < k) (j : ℕ) (hj : j ≤ d),
      B.deg ⟨wire w hw j, hWireLt w hw j hj⟩ = j)
    (hWireEval : ∀ (w : ℕ) (hw : w < k) (j : ℕ) (hj : j ≤ d),
      B.prog.evalWirePoly ⟨wire w hw j, hWireLt w hw j hj⟩ =
        MvPolynomial.homogeneousComponent j (P.evalWirePoly ⟨w, lt_trans hw hk⟩))
    (m : ℕ) (hm : m ≤ d) :
    { res : HomBuilder R n × ℕ //
      res.1.Extends B ∧
      res.1.prog.size ≤ B.prog.size + (2 * m + 1) ∧
      ∃ hlt : res.2 < res.1.prog.size,
        res.1.deg ⟨res.2, hlt⟩ = m ∧
        res.1.prog.evalWirePoly ⟨res.2, hlt⟩ =
          MvPolynomial.homogeneousComponent m (P.evalWirePoly ⟨k, hk⟩) } :=
  have hwf := P.wf ⟨k, hk⟩
  match hg : P.gates ⟨k, hk⟩ with
  | .const c =>
    if hm0 : m = 0 then
      let B2 := B.pushConst c
      ⟨(B2, B.prog.size), by
        refine ⟨B.extends_pushConst c, by change B.prog.size + 1 ≤ _; omega, ?_⟩
        refine ⟨Nat.lt_succ_self B.prog.size, by simp [B2, HomBuilder.pushConst, hm0], ?_⟩
        change (B.prog.push (.const c) trivial).evalWirePoly
          ⟨B.prog.size, Nat.lt_succ_self B.prog.size⟩ = _
        rw [B.prog.evalWirePoly_push_const c, P.evalWirePoly_const ⟨k, hk⟩ hg,
          homogeneousComponent_C_eq, if_pos hm0]⟩
    else
      let B2 := B.pushZero m
      ⟨(B2, B.prog.size), by
        refine ⟨B.extends_pushZero m, by change B.prog.size + 1 ≤ _; omega, ?_⟩
        refine ⟨Nat.lt_succ_self B.prog.size, by simp [B2, HomBuilder.pushZero], ?_⟩
        change (B.prog.push (.const 0) trivial).evalWirePoly
          ⟨B.prog.size, Nat.lt_succ_self B.prog.size⟩ = _
        rw [B.prog.evalWirePoly_push_const 0, map_zero, P.evalWirePoly_const ⟨k, hk⟩ hg,
          homogeneousComponent_C_eq, if_neg hm0]⟩
  | .var i =>
    if hm1 : m = 1 then
      let B2 := B.pushVar i
      ⟨(B2, B.prog.size), by
        refine ⟨B.extends_pushVar i, by change B.prog.size + 1 ≤ _; omega, ?_⟩
        refine ⟨Nat.lt_succ_self B.prog.size, by simp [B2, HomBuilder.pushVar, hm1], ?_⟩
        change (B.prog.push (.var i) trivial).evalWirePoly
          ⟨B.prog.size, Nat.lt_succ_self B.prog.size⟩ = _
        rw [B.prog.evalWirePoly_push_var i, P.evalWirePoly_var ⟨k, hk⟩ hg,
          homogeneousComponent_X_eq, if_pos hm1]⟩
    else
      let B2 := B.pushZero m
      ⟨(B2, B.prog.size), by
        refine ⟨B.extends_pushZero m, by change B.prog.size + 1 ≤ _; omega, ?_⟩
        refine ⟨Nat.lt_succ_self B.prog.size, by simp [B2, HomBuilder.pushZero], ?_⟩
        change (B.prog.push (.const 0) trivial).evalWirePoly
          ⟨B.prog.size, Nat.lt_succ_self B.prog.size⟩ = _
        rw [B.prog.evalWirePoly_push_const 0, map_zero, P.evalWirePoly_var ⟨k, hk⟩ hg,
          homogeneousComponent_X_eq, if_neg hm1]⟩
  | .add w₁ w₂ =>
    have hw1 : w₁ < k := by rw [hg] at hwf; exact hwf.1
    have hw2 : w₂ < k := by rw [hg] at hwf; exact hwf.2
    have h1lt := hWireLt w₁ hw1 m hm
    have h2lt := hWireLt w₂ hw2 m hm
    let B2 := B.pushAdd (wire w₁ hw1 m) (wire w₂ hw2 m) m h1lt h2lt
      (hWireDeg w₁ hw1 m hm) (hWireDeg w₂ hw2 m hm)
    ⟨(B2, B.prog.size), by
      refine ⟨B.extends_pushAdd (wire w₁ hw1 m) (wire w₂ hw2 m) m h1lt h2lt
        (hWireDeg w₁ hw1 m hm) (hWireDeg w₂ hw2 m hm),
        by change B.prog.size + 1 ≤ _; omega, ?_⟩
      refine ⟨Nat.lt_succ_self B.prog.size, by simp [B2, HomBuilder.pushAdd], ?_⟩
      change (B.prog.push (.add (wire w₁ hw1 m) (wire w₂ hw2 m)) ⟨h1lt, h2lt⟩).evalWirePoly
        ⟨B.prog.size, Nat.lt_succ_self B.prog.size⟩ = _
      rw [B.prog.evalWirePoly_push_add h1lt h2lt, hWireEval w₁ hw1 m hm, hWireEval w₂ hw2 m hm,
        P.evalWirePoly_add ⟨k, hk⟩ hg (lt_trans hw1 hk) (lt_trans hw2 hk), map_add]⟩
  | .mul w₁ w₂ =>
    have hw1 : w₁ < k := by rw [hg] at hwf; exact hwf.1
    have hw2 : w₂ < k := by rw [hg] at hwf; exact hwf.2
    have hu : ∀ a ≤ m, wire w₁ hw1 a < B.prog.size := fun a ha =>
      hWireLt w₁ hw1 a (le_trans ha hm)
    have hv : ∀ b ≤ m, wire w₂ hw2 b < B.prog.size := fun b hb =>
      hWireLt w₂ hw2 b (le_trans hb hm)
    let conv := HomBuilder.pushCauchyAux B m (wire w₁ hw1) (wire w₂ hw2) hu hv
      (fun a ha => hWireDeg w₁ hw1 a (le_trans ha hm))
      (fun b hb => hWireDeg w₂ hw2 b (le_trans hb hm)) m le_rfl
    ⟨conv.1, by
      refine ⟨conv.2.1, le_of_eq conv.2.2.1, ?_⟩
      obtain ⟨hlt, hdeg, heval⟩ := conv.2.2.2
      refine ⟨hlt, hdeg, ?_⟩
      rw [heval, P.evalWirePoly_mul ⟨k, hk⟩ hg (lt_trans hw1 hk) (lt_trans hw2 hk),
        homogeneousComponent_mul, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro a _
      have ha' : a.val ≤ m := Nat.lt_succ_iff.mp a.isLt
      rw [hWireEval w₁ hw1 a.val (le_trans ha' hm),
        hWireEval w₂ hw2 (m - a.val) (le_trans (Nat.sub_le _ _) hm)]⟩

/-- Build the homogeneous components `0..m-1` of a single gate `k` of `P`, extending a builder `B`
that already holds homogeneous components `0..d` of all wires `< k`. Adds at most `m * m` gates. -/
def homogenizeGateStep {R : Type*} [CommSemiring R] {n : ℕ}
    (P : ArithProgram R n) (d : ℕ)
    (k : ℕ) (hk : k < P.size)
    (B : HomBuilder R n)
    (wire : (w : ℕ) → w < k → ℕ → ℕ)
    (hWireLt : ∀ (w : ℕ) (hw : w < k) (j : ℕ), j ≤ d → wire w hw j < B.prog.size)
    (hWireDeg : ∀ (w : ℕ) (hw : w < k) (j : ℕ) (hj : j ≤ d),
      B.deg ⟨wire w hw j, hWireLt w hw j hj⟩ = j)
    (hWireEval : ∀ (w : ℕ) (hw : w < k) (j : ℕ) (hj : j ≤ d),
      B.prog.evalWirePoly ⟨wire w hw j, hWireLt w hw j hj⟩ =
        MvPolynomial.homogeneousComponent j (P.evalWirePoly ⟨w, lt_trans hw hk⟩)) :
    (m : ℕ) → (hm : m ≤ d + 1) →
    { res : HomBuilder R n × (ℕ → ℕ) //
      res.1.Extends B ∧
      res.1.prog.size ≤ B.prog.size + m * m ∧
      (∀ j < m, ∃ hlt : res.2 j < res.1.prog.size,
        res.1.deg ⟨res.2 j, hlt⟩ = j ∧
        res.1.prog.evalWirePoly ⟨res.2 j, hlt⟩ =
          MvPolynomial.homogeneousComponent j (P.evalWirePoly ⟨k, hk⟩)) }
  | 0, _ =>
    ⟨(B, fun _ => 0), ⟨HomBuilder.Extends.refl B, by simp, fun j hj => by omega⟩⟩
  | m + 1, hm =>
    let prev := homogenizeGateStep P d k hk B wire hWireLt hWireDeg hWireEval m (Nat.le_of_succ_le hm)
    let B1 := prev.1.1
    let row := prev.1.2
    have hExt1 : B1.Extends B := prev.2.1
    have hSize1 : B1.prog.size ≤ B.prog.size + m * m := prev.2.2.1
    have hRow1 := prev.2.2.2
    have hm_le : m ≤ d := by omega
    have hWireLt1 : ∀ (w : ℕ) (hw : w < k) (j : ℕ), j ≤ d → wire w hw j < B1.prog.size :=
      fun w hw j hj => lt_of_lt_of_le (hWireLt w hw j hj) hExt1.progExt.le
    have hWireDeg1 : ∀ (w : ℕ) (hw : w < k) (j : ℕ) (hj : j ≤ d),
        B1.deg ⟨wire w hw j, hWireLt1 w hw j hj⟩ = j :=
      fun w hw j hj => by rw [hExt1.deg_eq _ (hWireLt w hw j hj), hWireDeg w hw j hj]
    have hWireEval1 : ∀ (w : ℕ) (hw : w < k) (j : ℕ) (hj : j ≤ d),
        B1.prog.evalWirePoly ⟨wire w hw j, hWireLt1 w hw j hj⟩ =
          MvPolynomial.homogeneousComponent j (P.evalWirePoly ⟨w, lt_trans hw hk⟩) :=
      fun w hw j hj => by
        rw [ArithProgram.evalWirePoly_of_extends hExt1.progExt _ (hWireLt w hw j hj),
          hWireEval w hw j hj]
    let step := homogenizeSingleDeg P d k hk B1 wire hWireLt1 hWireDeg1 hWireEval1 m hm_le
    let B2 := step.1.1
    let newW := step.1.2
    have hExt2 : B2.Extends B1 := step.2.1
    have hSize2 : B2.prog.size ≤ B1.prog.size + (2 * m + 1) := step.2.2.1
    ⟨(B2, fun j => if j = m then newW else row j), by
      refine ⟨hExt2.trans hExt1, by nlinarith, ?_⟩
      intro j hj
      by_cases hjm : j = m
      · obtain ⟨hlt, hdeg, heval⟩ := step.2.2.2
        exact ⟨by simpa only [hjm, ↓reduceIte] using hlt,
          by simpa only [hjm, ↓reduceIte] using hdeg,
          by simpa only [hjm, ↓reduceIte] using heval⟩
      · have hj' : j < m := by omega
        obtain ⟨hlt, hdeg, heval⟩ := hRow1 j hj'
        refine ⟨by simp only [hjm, ↓reduceIte]; exact lt_of_lt_of_le hlt hExt2.progExt.le, ?_, ?_⟩
        · simp only [hjm, ↓reduceIte]
          rw [hExt2.deg_eq _ hlt, hdeg]
        · simp only [hjm, ↓reduceIte]
          rw [ArithProgram.evalWirePoly_of_extends hExt2.progExt _ hlt, heval]⟩

/-- Recursive prefix homogenization of `P` up to the first `s ≤ P.size` wires, computing all
homogeneous components `0..d` of every wire `w < s` in at most `s * (d + 1) ^ 2` homogeneous gates. -/
def homogenizePrefix {R : Type*} [CommSemiring R] {n : ℕ}
    (P : ArithProgram R n) (d : ℕ) :
    (s : ℕ) → (hs : s ≤ P.size) →
    { res : HomBuilder R n × (ℕ → ℕ → ℕ) //
      res.1.prog.size ≤ s * (d + 1) ^ 2 ∧
      (∀ (w : ℕ) (hw : w < s), ∀ j ≤ d,
        ∃ hlt : res.2 w j < res.1.prog.size,
          res.1.deg ⟨res.2 w j, hlt⟩ = j ∧
          res.1.prog.evalWirePoly ⟨res.2 w j, hlt⟩ =
            MvPolynomial.homogeneousComponent j (P.evalWirePoly ⟨w, lt_of_lt_of_le hw hs⟩)) }
  | 0, _ =>
    ⟨(HomBuilder.empty R n, fun _ _ => 0), ⟨by simp [HomBuilder.empty, ArithProgram.empty],
      fun _ hw => by omega⟩⟩
  | s + 1, hs =>
    let prev := homogenizePrefix P d s (Nat.le_of_succ_le hs)
    let B := prev.1.1
    let tbl := prev.1.2
    have hSize : B.prog.size ≤ s * (d + 1) ^ 2 := prev.2.1
    have hTbl := prev.2.2
    have hWireLt : ∀ (w : ℕ) (hw : w < s) (j : ℕ), j ≤ d → tbl w j < B.prog.size :=
      fun w hw j hj => (hTbl w hw j hj).choose
    have hWireDeg : ∀ (w : ℕ) (hw : w < s) (j : ℕ) (hj : j ≤ d),
        B.deg ⟨tbl w j, hWireLt w hw j hj⟩ = j :=
      fun w hw j hj => (hTbl w hw j hj).choose_spec.1
    have hWireEval : ∀ (w : ℕ) (hw : w < s) (j : ℕ) (hj : j ≤ d),
        B.prog.evalWirePoly ⟨tbl w j, hWireLt w hw j hj⟩ =
          MvPolynomial.homogeneousComponent j (P.evalWirePoly ⟨w, lt_trans hw hs⟩) :=
      fun w hw j hj => (hTbl w hw j hj).choose_spec.2
    let step := homogenizeGateStep P d s hs B (fun w _ j => tbl w j)
      hWireLt hWireDeg hWireEval (d + 1) le_rfl
    let B' := step.1.1
    let row := step.1.2
    have hExt : B'.Extends B := step.2.1
    have hSize' : B'.prog.size ≤ B.prog.size + (d + 1) * (d + 1) := step.2.2.1
    have hRow := step.2.2.2
    ⟨(B', fun w j => if w = s then row j else tbl w j), by
      refine ⟨?_, ?_⟩
      · have hsq : (d + 1) ^ 2 = (d + 1) * (d + 1) := sq (d + 1)
        rw [hsq] at hSize ⊢
        calc B'.prog.size ≤ B.prog.size + (d + 1) * (d + 1) := hSize'
          _ ≤ s * ((d + 1) * (d + 1)) + (d + 1) * (d + 1) := Nat.add_le_add_right hSize _
          _ = (s + 1) * ((d + 1) * (d + 1)) := by ring
      · intro w hw j hj
        by_cases hws : w = s
        · obtain ⟨hlt, hdeg, heval⟩ := hRow j (Nat.lt_succ_of_le hj)
          have hfin : (⟨w, lt_of_lt_of_le hw hs⟩ : Fin P.size) = ⟨s, hs⟩ := Fin.ext hws
          refine ⟨by simpa only [hws, ↓reduceIte] using hlt,
            by simpa only [hws, ↓reduceIte] using hdeg, ?_⟩
          rw [hfin]
          simpa only [hws, ↓reduceIte] using heval
        · have hw' : w < s := by omega
          have hlt0 := hWireLt w hw' j hj
          refine ⟨by simp only [hws, ↓reduceIte]; exact lt_of_lt_of_le hlt0 hExt.progExt.le, ?_, ?_⟩
          · simp only [hws, ↓reduceIte]
            rw [hExt.deg_eq _ hlt0, hWireDeg w hw' j hj]
          · simp only [hws, ↓reduceIte]
            rw [ArithProgram.evalWirePoly_of_extends hExt.progExt _ hlt0, hWireEval w hw' j hj]⟩

/-- **Strassen's (1973) Homogenization Theorem** (multi-wire form):
For any straight-line arithmetic program `P` of size `s` and target degree `d`, there exists a
syntactically homogeneous straight-line program `H` of size at most `s * (d + 1) ^ 2` with degree
assignment `deg` and wire map `wire : Fin P.size → Fin (d + 1) → Fin H.size` such that every
wire `(w, k)` has syntactic homogeneous degree `k` and computes
`MvPolynomial.homogeneousComponent k (P.evalWirePoly w)`. -/
theorem strassen_homogenization {R : Type*} [CommSemiring R] {n : ℕ}
    (P : ArithProgram R n) (d : ℕ) :
    ∃ (H : ArithProgram R n) (deg : Fin H.size → ℕ)
      (wire : Fin P.size → Fin (d + 1) → Fin H.size),
      H.IsHomogeneousWith deg ∧
      H.size ≤ P.size * (d + 1) ^ 2 ∧
      (∀ (w : Fin P.size) (k : Fin (d + 1)), deg (wire w k) = k.val) ∧
      (∀ (w : Fin P.size) (k : Fin (d + 1)),
        H.evalWirePoly (wire w k) = MvPolynomial.homogeneousComponent k.val (P.evalWirePoly w)) := by
  let res := homogenizePrefix P d P.size le_rfl
  let B := res.1.1
  let tbl := res.1.2
  have hSize : B.prog.size ≤ P.size * (d + 1) ^ 2 := res.2.1
  have hTbl := res.2.2
  refine ⟨B.prog, B.deg,
    fun w k => ⟨tbl w.val k.val, (hTbl w.val w.isLt k.val (Nat.lt_succ_iff.mp k.isLt)).choose⟩,
    B.hom, hSize, ?_, ?_⟩
  · intro w k
    exact (hTbl w.val w.isLt k.val (Nat.lt_succ_iff.mp k.isLt)).choose_spec.1
  · intro w k
    exact (hTbl w.val w.isLt k.val (Nat.lt_succ_iff.mp k.isLt)).choose_spec.2

/-- **Strassen's Homogenization Theorem** (single-output circuit form):
For any straight-line arithmetic circuit `C` and any target degree `d`, there exists a
syntactically homogeneous arithmetic circuit `H` computing `homogeneousComponent d C.evalPoly`
with `H.size ≤ C.size * (d + 1) ^ 2` and `H.formalDeg ≤ d`. -/
theorem strassen_homogenization_circuit {R : Type*} [CommSemiring R] {n : ℕ}
    (C : ArithCircuit R n) (d : ℕ) :
    ∃ (H : ArithCircuit R n),
      H.program.IsHomogeneous ∧
      H.size ≤ C.size * (d + 1) ^ 2 ∧
      H.formalDeg ≤ d ∧
      H.evalPoly = MvPolynomial.homogeneousComponent d C.evalPoly := by
  obtain ⟨P', deg, wire, hHom, hSize, hDeg, hEval⟩ := strassen_homogenization C.program d
  let outW := wire C.out ⟨d, Nat.lt_succ_self d⟩
  refine ⟨⟨P', outW⟩, ⟨deg, hHom⟩, hSize, ?_, ?_⟩
  · calc (⟨P', outW⟩ : ArithCircuit R n).formalDeg
        = P'.wireFormalDeg outW := rfl
      _ ≤ deg outW := hHom.wireFormalDeg_le outW
      _ = d := hDeg C.out ⟨d, Nat.lt_succ_self d⟩
  · exact hEval C.out ⟨d, Nat.lt_succ_self d⟩

/-!
## Section 3: Baur–Strassen (1983) Partial Derivative Theorem & Lower Bound
-/

/-- Boolean test for whether a gate is the variable input `var i`. -/
def isVarGateOf {R : Type*} {n : ℕ} (i : Fin n) : ArithGate R n → Bool
  | .var i' => decide (i' = i)
  | _ => false

/-- Local partial derivative `∂(gate j) / ∂(wire k)` inside a straight-line program `P`. -/
noncomputable def gateContrib {R : Type*} [CommRing R] {n : ℕ}
    (P : ArithProgram R n) (j k : Fin P.size) : MvPolynomial (Fin n) R :=
  match hg : P.gates j with
  | .const _ => 0
  | .var _ => 0
  | .add w₁ w₂ =>
    (if w₁ = k.val then 1 else 0) + (if w₂ = k.val then 1 else 0)
  | .mul w₁ w₂ =>
    have hwf := P.wf j
    have h1 : w₁ < P.size := lt_trans (by rw [hg] at hwf; exact hwf.1) j.isLt
    have h2 : w₂ < P.size := lt_trans (by rw [hg] at hwf; exact hwf.2) j.isLt
    (if w₁ = k.val then P.evalWirePoly ⟨w₂, h2⟩ else 0) +
    (if w₂ = k.val then P.evalWirePoly ⟨w₁, h1⟩ else 0)

theorem gateContrib_const {R : Type*} [CommRing R] {n : ℕ}
    (P : ArithProgram R n) (j k : Fin P.size) {c : R} (h : P.gates j = .const c) :
    gateContrib P j k = 0 := by
  unfold gateContrib; split <;> simp_all

theorem gateContrib_var {R : Type*} [CommRing R] {n : ℕ}
    (P : ArithProgram R n) (j k : Fin P.size) {i : Fin n} (h : P.gates j = .var i) :
    gateContrib P j k = 0 := by
  unfold gateContrib; split <;> simp_all

theorem gateContrib_add {R : Type*} [CommRing R] {n : ℕ}
    (P : ArithProgram R n) (j k : Fin P.size) {w₁ w₂ : ℕ} (h : P.gates j = .add w₁ w₂) :
    gateContrib P j k = (if w₁ = k.val then 1 else 0) + (if w₂ = k.val then 1 else 0) := by
  unfold gateContrib; split <;> simp_all

theorem gateContrib_mul {R : Type*} [CommRing R] {n : ℕ}
    (P : ArithProgram R n) (j k : Fin P.size) {w₁ w₂ : ℕ} (h : P.gates j = .mul w₁ w₂)
    (h1 : w₁ < P.size) (h2 : w₂ < P.size) :
    gateContrib P j k =
      (if w₁ = k.val then P.evalWirePoly ⟨w₂, h2⟩ else 0) +
      (if w₂ = k.val then P.evalWirePoly ⟨w₁, h1⟩ else 0) := by
  unfold gateContrib; split <;> simp_all

/-- A gate at index `j` can only depend on strictly earlier wires `k < j`. -/
theorem gateContrib_eq_zero_of_le {R : Type*} [CommRing R] {n : ℕ}
    (P : ArithProgram R n) {j k : Fin P.size} (hjk : j.val ≤ k.val) :
    gateContrib P j k = 0 := by
  have hwf := P.wf j
  cases hg : P.gates j with
  | const c => exact gateContrib_const P j k hg
  | var i => exact gateContrib_var P j k hg
  | add w₁ w₂ =>
    rw [hg] at hwf
    dsimp only [ArithGate.WellFormed] at hwf
    rw [gateContrib_add P j k hg]
    have h1 : w₁ ≠ k.val := by omega
    have h2 : w₂ ≠ k.val := by omega
    simp [h1, h2]
  | mul w₁ w₂ =>
    rw [hg] at hwf
    dsimp only [ArithGate.WellFormed] at hwf
    have h1lt : w₁ < P.size := lt_trans hwf.1 j.isLt
    have h2lt : w₂ < P.size := lt_trans hwf.2 j.isLt
    rw [gateContrib_mul P j k hg h1lt h2lt]
    have h1 : w₁ ≠ k.val := by omega
    have h2 : w₂ ≠ k.val := by omega
    simp [h1, h2]

/-- Local chain-rule decomposition of `MvPolynomial.pderiv i (P.evalWirePoly j)` in terms of
`gateContrib P j k` and `pderiv i` of earlier wires. -/
theorem pderiv_evalWirePoly_eq {R : Type*} [CommRing R] {n : ℕ}
    (P : ArithProgram R n) (j : Fin P.size) (i : Fin n) :
    MvPolynomial.pderiv i (P.evalWirePoly j) =
      (if isVarGateOf i (P.gates j) then 1 else 0) +
      ∑ k : Fin P.size, gateContrib P j k * MvPolynomial.pderiv i (P.evalWirePoly k) := by
  have hwf := P.wf j
  cases hg : P.gates j with
  | const c =>
    rw [P.evalWirePoly_const j hg, MvPolynomial.pderiv_C]
    simp [isVarGateOf, gateContrib_const P j _ hg]
  | var i' =>
    rw [P.evalWirePoly_var j hg, MvPolynomial.pderiv_X]
    simp only [isVarGateOf, gateContrib_var P j _ hg, zero_mul, Finset.sum_const_zero, add_zero,
      decide_eq_true_eq]
    by_cases h : i' = i
    · subst h; simp
    · simp [h]
  | add w₁ w₂ =>
    rw [hg] at hwf
    have h1 : w₁ < P.size := lt_trans hwf.1 j.isLt
    have h2 : w₂ < P.size := lt_trans hwf.2 j.isLt
    rw [P.evalWirePoly_add j hg h1 h2, map_add]
    simp only [isVarGateOf, Bool.false_eq_true, ↓reduceIte, zero_add]
    have hsum :
        (∑ k : Fin P.size, gateContrib P j k * MvPolynomial.pderiv i (P.evalWirePoly k)) =
        (∑ k : Fin P.size, (if w₁ = k.val then MvPolynomial.pderiv i (P.evalWirePoly k) else 0)) +
        (∑ k : Fin P.size, (if w₂ = k.val then MvPolynomial.pderiv i (P.evalWirePoly k) else 0)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [gateContrib_add P j k hg, add_mul]
      congr 1 <;> split_ifs <;> simp
    rw [hsum]
    have h1s :
        (∑ k : Fin P.size, if w₁ = k.val then MvPolynomial.pderiv i (P.evalWirePoly k) else 0) =
        MvPolynomial.pderiv i (P.evalWirePoly ⟨w₁, h1⟩) := by
      rw [Finset.sum_eq_single ⟨w₁, h1⟩]
      · simp
      · intro k _ hk
        have hne : w₁ ≠ k.val := fun heq => hk (Fin.ext heq.symm)
        simp [hne]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    have h2s :
        (∑ k : Fin P.size, if w₂ = k.val then MvPolynomial.pderiv i (P.evalWirePoly k) else 0) =
        MvPolynomial.pderiv i (P.evalWirePoly ⟨w₂, h2⟩) := by
      rw [Finset.sum_eq_single ⟨w₂, h2⟩]
      · simp
      · intro k _ hk
        have hne : w₂ ≠ k.val := fun heq => hk (Fin.ext heq.symm)
        simp [hne]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    rw [h1s, h2s]
  | mul w₁ w₂ =>
    rw [hg] at hwf
    have h1 : w₁ < P.size := lt_trans hwf.1 j.isLt
    have h2 : w₂ < P.size := lt_trans hwf.2 j.isLt
    rw [P.evalWirePoly_mul j hg h1 h2, MvPolynomial.pderiv_mul]
    simp only [isVarGateOf, Bool.false_eq_true, ↓reduceIte, zero_add]
    have hsum :
        (∑ k : Fin P.size, gateContrib P j k * MvPolynomial.pderiv i (P.evalWirePoly k)) =
        (∑ k : Fin P.size,
          if w₁ = k.val then P.evalWirePoly ⟨w₂, h2⟩ * MvPolynomial.pderiv i (P.evalWirePoly k)
          else 0) +
        (∑ k : Fin P.size,
          if w₂ = k.val then P.evalWirePoly ⟨w₁, h1⟩ * MvPolynomial.pderiv i (P.evalWirePoly k)
          else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [gateContrib_mul P j k hg h1 h2, add_mul]
      congr 1 <;> split_ifs <;> simp
    rw [hsum]
    have h1s :
        (∑ k : Fin P.size,
          if w₁ = k.val then P.evalWirePoly ⟨w₂, h2⟩ * MvPolynomial.pderiv i (P.evalWirePoly k)
          else 0) =
        P.evalWirePoly ⟨w₂, h2⟩ * MvPolynomial.pderiv i (P.evalWirePoly ⟨w₁, h1⟩) := by
      rw [Finset.sum_eq_single ⟨w₁, h1⟩]
      · simp
      · intro k _ hk
        have hne : w₁ ≠ k.val := fun heq => hk (Fin.ext heq.symm)
        simp [hne]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    have h2s :
        (∑ k : Fin P.size,
          if w₂ = k.val then P.evalWirePoly ⟨w₁, h1⟩ * MvPolynomial.pderiv i (P.evalWirePoly k)
          else 0) =
        P.evalWirePoly ⟨w₁, h1⟩ * MvPolynomial.pderiv i (P.evalWirePoly ⟨w₂, h2⟩) := by
      rw [Finset.sum_eq_single ⟨w₂, h2⟩]
      · simp
      · intro k _ hk
        have hne : w₂ ≠ k.val := fun heq => hk (Fin.ext heq.symm)
        simp [hne]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    rw [h1s, h2s]
    ring

/-- Reverse-mode algebraic adjoint `∂(evalWirePoly out) / ∂(wire k)` defined by downward recursion
over the circuit DAG. -/
noncomputable def ArithProgram.adjointPoly {R : Type*} [CommRing R] {n : ℕ}
    (P : ArithProgram R n) (out : Fin P.size) : Fin P.size → MvPolynomial (Fin n) R :=
  fun k =>
    (if k = out then 1 else 0) +
    ∑ j : Fin P.size,
      if _h : k.val < j.val then
        gateContrib P j k * P.adjointPoly out j
      else 0
termination_by k => P.size - k.val
decreasing_by omega

/-- Defining recurrence for `adjointPoly`, summing over all wires `j : Fin P.size`. -/
theorem ArithProgram.adjointPoly_eq {R : Type*} [CommRing R] {n : ℕ}
    (P : ArithProgram R n) (out k : Fin P.size) :
    P.adjointPoly out k =
      (if k = out then 1 else 0) +
      ∑ j : Fin P.size, gateContrib P j k * P.adjointPoly out j := by
  rw [adjointPoly]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : k.val < j.val
  · simp [h]
  · simp only [h, ↓reduceDIte]
    rw [gateContrib_eq_zero_of_le P (by omega), zero_mul]

/-- **Universal Reverse-Mode Adjoint Identity**: over ANY commutative ring `R`, the partial
derivative `∂(evalWirePoly out) / ∂x_i` equals the sum of the adjoints `adjointPoly out j` over
all `var i` gates `j` of `P`. -/
theorem sum_var_adjointPoly_eq_pderiv {R : Type*} [CommRing R] {n : ℕ}
    (P : ArithProgram R n) (out : Fin P.size) (i : Fin n) :
    (∑ j : Fin P.size, if isVarGateOf i (P.gates j) then P.adjointPoly out j else 0) =
      MvPolynomial.pderiv i (P.evalWirePoly out) := by
  let S : MvPolynomial (Fin n) R :=
    ∑ j : Fin P.size, P.adjointPoly out j * MvPolynomial.pderiv i (P.evalWirePoly j)
  have hS1 :
      S = (∑ j : Fin P.size, if isVarGateOf i (P.gates j) then P.adjointPoly out j else 0) +
          ∑ j : Fin P.size, ∑ k : Fin P.size,
            P.adjointPoly out j * (gateContrib P j k * MvPolynomial.pderiv i (P.evalWirePoly k)) := by
    simp only [S]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    conv_lhs => rw [pderiv_evalWirePoly_eq P j i]
    rw [mul_add, Finset.mul_sum]
    congr 1
    split_ifs <;> simp
  have hDouble :
      (∑ j : Fin P.size, ∑ k : Fin P.size,
        P.adjointPoly out j * (gateContrib P j k * MvPolynomial.pderiv i (P.evalWirePoly k))) =
      S - MvPolynomial.pderiv i (P.evalWirePoly out) := by
    rw [Finset.sum_comm]
    have hinner : ∀ k : Fin P.size,
        (∑ j : Fin P.size,
          P.adjointPoly out j * (gateContrib P j k * MvPolynomial.pderiv i (P.evalWirePoly k))) =
        P.adjointPoly out k * MvPolynomial.pderiv i (P.evalWirePoly k) -
          (if k = out then MvPolynomial.pderiv i (P.evalWirePoly k) else 0) := by
      intro k
      have hfac :
          (∑ j : Fin P.size,
            P.adjointPoly out j * (gateContrib P j k * MvPolynomial.pderiv i (P.evalWirePoly k))) =
          (∑ j : Fin P.size, gateContrib P j k * P.adjointPoly out j) *
            MvPolynomial.pderiv i (P.evalWirePoly k) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [hfac]
      have hadj := P.adjointPoly_eq out k
      have hsub :
          (∑ j : Fin P.size, gateContrib P j k * P.adjointPoly out j) =
          P.adjointPoly out k - (if k = out then 1 else 0) := by
        rw [hadj]; ring
      rw [hsub, sub_mul]
      congr 1
      split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun k _ => hinner k), Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single out]
    · simp
    · intro k _ hk; simp [hk]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  rw [hDouble] at hS1
  have h0 : S = S + ((∑ j : Fin P.size,
      if isVarGateOf i (P.gates j) then P.adjointPoly out j else 0) -
      MvPolynomial.pderiv i (P.evalWirePoly out)) := by
    calc S = (∑ j : Fin P.size,
              if isVarGateOf i (P.gates j) then P.adjointPoly out j else 0) +
              (S - MvPolynomial.pderiv i (P.evalWirePoly out)) := hS1
      _ = S + ((∑ j : Fin P.size,
              if isVarGateOf i (P.gates j) then P.adjointPoly out j else 0) -
              MvPolynomial.pderiv i (P.evalWirePoly out)) := by ring
  have hdiff : (∑ j : Fin P.size,
      if isVarGateOf i (P.gates j) then P.adjointPoly out j else 0) -
      MvPolynomial.pderiv i (P.evalWirePoly out) = 0 := by
    have := add_left_cancel (show S + 0 = S + ((∑ j : Fin P.size,
      if isVarGateOf i (P.gates j) then P.adjointPoly out j else 0) -
      MvPolynomial.pderiv i (P.evalWirePoly out)) by rw [add_zero]; exact h0)
    exact this.symm
  exact sub_eq_zero.mp hdiff

/-- Immediate corollary of the reverse-mode adjoint identity: if variable `i` does not appear
in any `var i` gate of `C`, then `MvPolynomial.pderiv i C.evalPoly = 0`. -/
theorem pderiv_eq_zero_of_no_var_gate {R : Type*} [CommRing R] {n : ℕ}
    (C : ArithCircuit R n) (i : Fin n)
    (hno : ∀ j : Fin C.program.size, C.program.gates j ≠ .var i) :
    MvPolynomial.pderiv i C.evalPoly = 0 := by
  rw [ArithCircuit.evalPoly, ← sum_var_adjointPoly_eq_pderiv C.program C.out i]
  apply Finset.sum_eq_zero
  intro j _
  have hf : isVarGateOf i (C.program.gates j) = false := by
    cases hg : C.program.gates j with
    | const _ => rfl
    | var i' =>
      have hne : i' ≠ i := fun h => hno j (by rw [hg, h])
      simp [isVarGateOf, hne]
    | add _ _ => rfl
    | mul _ _ => rfl
  simp [hf]

/-- Gate-count budget after processing gates `m .. s - 1` during the Baur–Strassen backward sweep. -/
def bsBudget (s m : ℕ) : ℕ :=
  if m = 0 then 5 * s else s + 2 + 4 * (s - m)

/-- Loop invariant state for the Baur–Strassen reverse-mode sweep at stage `m ≤ P.size`. -/
structure BSState {R : Type*} [CommRing R] {n : ℕ}
    (P : ArithProgram R n) (out : Fin P.size) (m : ℕ) : Type _ where
  prog : ArithProgram R n
  ext : prog.Extends P
  size_le : prog.size ≤ bsBudget P.size m
  acc : Fin P.size → ℕ
  acc_lt : ∀ k : Fin P.size, acc k < prog.size
  acc_eval : ∀ k : Fin P.size,
    prog.evalWirePoly ⟨acc k, acc_lt k⟩ =
      (if k = out then 1 else 0) +
      ∑ j : Fin P.size, if m ≤ j.val then gateContrib P j k * P.adjointPoly out j else 0
  grad : Fin n → ℕ
  grad_lt : ∀ i : Fin n, grad i < prog.size
  grad_eval : ∀ i : Fin n,
    prog.evalWirePoly ⟨grad i, grad_lt i⟩ =
      ∑ j : Fin P.size,
        if m ≤ j.val then
          (if isVarGateOf i (P.gates j) then P.adjointPoly out j else 0)
        else 0

/-- Initial state at stage `m = P.size` (after emitting shared `const 0` and `const 1` wires). -/
def baurStrassenInit {R : Type*} [CommRing R] {n : ℕ}
    (P : ArithProgram R n) (out : Fin P.size) : BSState P out P.size :=
  let Q1 := P.push (.const 0) trivial
  let Q2 := Q1.push (.const 1) trivial
  let zeroW := P.size
  let oneW := P.size + 1
  have hExt : Q2.Extends P :=
    (Q1.extends_push (.const 1) trivial).trans (P.extends_push (.const 0) trivial)
  have hQ2size : Q2.size = P.size + 2 := rfl
  have hZeroLt : zeroW < Q2.size := by omega
  have hOneLt : oneW < Q2.size := by omega
  have hZeroEval : Q2.evalWirePoly ⟨zeroW, hZeroLt⟩ = 0 := by
    rw [ArithProgram.evalWirePoly_of_extends (Q1.extends_push (.const 1) trivial) zeroW
      (Nat.lt_succ_self P.size), P.evalWirePoly_push_const 0, map_zero]
  have hOneEval : Q2.evalWirePoly ⟨oneW, hOneLt⟩ = 1 := by
    change (Q1.push (.const 1) trivial).evalWirePoly ⟨Q1.size, Nat.lt_succ_self Q1.size⟩ = 1
    rw [Q1.evalWirePoly_push_const 1, map_one]
  { prog := Q2
    ext := hExt
    size_le := by
      have hpos : P.size ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) out.isLt)
      simp [bsBudget, hpos, hQ2size]
    acc := fun k => if k = out then oneW else zeroW
    acc_lt := fun k => by split_ifs <;> assumption
    acc_eval := fun k => by
      have hsum0 : (∑ j : Fin P.size,
          if P.size ≤ j.val then gateContrib P j k * P.adjointPoly out j else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [Nat.not_le_of_lt j.isLt]
      rw [hsum0, add_zero]
      by_cases hk : k = out
      · simp only [hk, ↓reduceIte]; exact hOneEval
      · simp only [hk, ↓reduceIte]; exact hZeroEval
    grad := fun _ => zeroW
    grad_lt := fun _ => hZeroLt
    grad_eval := fun i => by
      have hsum0 : (∑ j : Fin P.size,
          if P.size ≤ j.val then
            (if isVarGateOf i (P.gates j) then P.adjointPoly out j else 0)
          else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [Nat.not_le_of_lt j.isLt]
      rw [hsum0]; exact hZeroEval }

/-- Helper lemma: splitting `∑_{j ≥ m}` into `j = ⟨m, hm⟩` plus `∑_{j ≥ m + 1}`. -/
theorem sum_ge_eq_single_add_succ {M : Type*} [AddCommMonoid M] {s m : ℕ} (hm : m < s)
    (f : Fin s → M) :
    (∑ j : Fin s, if m ≤ j.val then f j else 0) =
      f ⟨m, hm⟩ + ∑ j : Fin s, if m + 1 ≤ j.val then f j else 0 := by
  have hsplit : ∀ j : Fin s,
      (if m ≤ j.val then f j else 0) =
      (if j = ⟨m, hm⟩ then f j else 0) + (if m + 1 ≤ j.val then f j else 0) := by
    intro j
    by_cases hjm : j.val = m
    · have hjeq : j = ⟨m, hm⟩ := Fin.ext hjm
      simp [hjeq]
    · have hjeq : j ≠ ⟨m, hm⟩ := fun h => hjm (congrArg Fin.val h)
      by_cases hlt : m ≤ j.val
      · have hsucc : m + 1 ≤ j.val := by omega
        simp [hjeq, hlt, hsucc]
      · have hnsucc : ¬ m + 1 ≤ j.val := by omega
        simp [hjeq, hlt, hnsucc]
  rw [Finset.sum_congr rfl (fun j _ => hsplit j), Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single ⟨m, hm⟩]
  · simp
  · intro j _ hne; simp [hne]
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

/-- Single backward step of the Baur–Strassen sweep: process gate `⟨m, hm⟩`, advancing from
stage `m + 1` to stage `m`. Uses `0` gates for `const`, `1` for `var`, `2` for `add`, and `4`
for `mul` (and at `m = 0`, `add`/`mul` are impossible by well-formedness, so at most `1` gate). -/
def baurStrassenStep {R : Type*} [CommRing R] {n : ℕ}
    (P : ArithProgram R n) (out : Fin P.size)
    (m : ℕ) (hm : m < P.size)
    (st : BSState P out (m + 1)) : BSState P out m :=
  let j₀ : Fin P.size := ⟨m, hm⟩
  let Q := st.prog
  let aW := st.acc j₀
  have haW_lt : aW < Q.size := st.acc_lt j₀
  have haW_eval : Q.evalWirePoly ⟨aW, haW_lt⟩ = P.adjointPoly out j₀ := by
    rw [st.acc_eval j₀, P.adjointPoly_eq out j₀]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : m + 1 ≤ j.val
    · simp [h]
    · simp only [h, ↓reduceIte]
      have hle : j.val ≤ j₀.val := by change j.val ≤ m; omega
      rw [gateContrib_eq_zero_of_le P hle, zero_mul]
  have hwf := P.wf j₀
  have hstSize : Q.size ≤ bsBudget P.size (m + 1) := st.size_le
  have hbudget1 : Q.size + 1 ≤ bsBudget P.size m := by
    unfold bsBudget at hstSize ⊢
    split_ifs with h0
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hstSize
      omega
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hstSize
      omega
  match hg : P.gates j₀ with
  | .const c =>
    { prog := Q
      ext := st.ext
      size_le := le_trans (Nat.le_succ _) hbudget1
      acc := st.acc
      acc_lt := st.acc_lt
      acc_eval := fun k => by
        rw [st.acc_eval k, sum_ge_eq_single_add_succ hm, gateContrib_const P j₀ k hg, zero_mul,
          zero_add]
      grad := st.grad
      grad_lt := st.grad_lt
      grad_eval := fun i => by
        rw [st.grad_eval i, sum_ge_eq_single_add_succ hm, hg]
        simp [isVarGateOf] }
  | .var i₀ =>
    let Q1 := Q.push (.add (st.grad i₀) aW) ⟨st.grad_lt i₀, haW_lt⟩
    let newW := Q.size
    have hExt1 : Q1.Extends Q := Q.extends_push (.add (st.grad i₀) aW) ⟨st.grad_lt i₀, haW_lt⟩
    { prog := Q1
      ext := hExt1.trans st.ext
      size_le := hbudget1
      acc := st.acc
      acc_lt := fun k => lt_of_lt_of_le (st.acc_lt k) hExt1.le
      acc_eval := fun k => by
        rw [ArithProgram.evalWirePoly_of_extends hExt1 _ (st.acc_lt k), st.acc_eval k,
          sum_ge_eq_single_add_succ hm, gateContrib_var P j₀ k hg, zero_mul, zero_add]
      grad := fun i => if i = i₀ then newW else st.grad i
      grad_lt := fun i => by
        by_cases hi : i = i₀
        · simp only [hi, ↓reduceIte]; exact Nat.lt_succ_self Q.size
        · simp only [hi, ↓reduceIte]; exact lt_of_lt_of_le (st.grad_lt i) hExt1.le
      grad_eval := fun i => by
        rw [sum_ge_eq_single_add_succ hm, hg]
        by_cases hi : i = i₀
        · subst hi
          have hfin : (⟨if i = i then newW else st.grad i, by
              simp only [↓reduceIte]; exact Nat.lt_succ_self Q.size⟩ : Fin Q1.size) =
              ⟨newW, Nat.lt_succ_self Q.size⟩ := Fin.ext (if_pos rfl)
          rw [hfin]
          have hvg : isVarGateOf i (ArithGate.var (R := R) i) = true := by simp [isVarGateOf]
          rw [hvg, if_pos rfl]
          have hev : Q1.evalWirePoly ⟨newW, Nat.lt_succ_self Q.size⟩ =
              Q.evalWirePoly ⟨st.grad i, st.grad_lt i⟩ + Q.evalWirePoly ⟨aW, haW_lt⟩ :=
            Q.evalWirePoly_push_add (st.grad_lt i) haW_lt
          rw [hev, st.grad_eval i, haW_eval, add_comm]
        · have hne : ¬ (i₀ = i) := Ne.symm hi
          have hfin : (⟨if i = i₀ then newW else st.grad i, by
              simp only [hi, ↓reduceIte]; exact lt_of_lt_of_le (st.grad_lt i) hExt1.le⟩ :
              Fin Q1.size) = ⟨st.grad i, lt_of_lt_of_le (st.grad_lt i) hExt1.le⟩ :=
            Fin.ext (if_neg hi)
          rw [hfin]
          have hvg : isVarGateOf i (ArithGate.var (R := R) i₀) = false := by simp [isVarGateOf, hne]
          rw [hvg, if_neg Bool.false_ne_true, zero_add]
          rw [ArithProgram.evalWirePoly_of_extends hExt1 _ (st.grad_lt i), st.grad_eval i] }
  | .add w₁ w₂ =>
    have hw : w₁ < m ∧ w₂ < m := by rw [hg] at hwf; exact hwf
    have hm_ne : m ≠ 0 := by omega
    have h1P : w₁ < P.size := lt_trans hw.1 hm
    have h2P : w₂ < P.size := lt_trans hw.2 hm
    let k₁ : Fin P.size := ⟨w₁, h1P⟩
    let k₂ : Fin P.size := ⟨w₂, h2P⟩
    let Q1 := Q.push (.add (st.acc k₁) aW) ⟨st.acc_lt k₁, haW_lt⟩
    let newW1 := Q.size
    have hExt1 : Q1.Extends Q := Q.extends_push (.add (st.acc k₁) aW) ⟨st.acc_lt k₁, haW_lt⟩
    let acc1 : Fin P.size → ℕ := fun k => if k = k₁ then newW1 else st.acc k
    have hAcc1Lt : ∀ k : Fin P.size, acc1 k < Q1.size := fun k => by
      dsimp only [acc1]
      split_ifs
      · exact Nat.lt_succ_self Q.size
      · exact lt_of_lt_of_le (st.acc_lt k) hExt1.le
    have haW1Lt : aW < Q1.size := lt_of_lt_of_le haW_lt hExt1.le
    let Q2 := Q1.push (.add (acc1 k₂) aW) ⟨hAcc1Lt k₂, haW1Lt⟩
    let newW2 := Q1.size
    have hExt2 : Q2.Extends Q1 := Q1.extends_push (.add (acc1 k₂) aW) ⟨hAcc1Lt k₂, haW1Lt⟩
    have hExt20 : Q2.Extends Q := hExt2.trans hExt1
    have hAcc1Eval : ∀ k : Fin P.size,
        Q1.evalWirePoly ⟨acc1 k, hAcc1Lt k⟩ =
          Q.evalWirePoly ⟨st.acc k, st.acc_lt k⟩ +
            (if w₁ = k.val then P.adjointPoly out j₀ else 0) := fun k => by
      dsimp only [acc1]
      by_cases hk : k = k₁
      · subst hk
        simp only [↓reduceIte, k₁]
        rw [Q.evalWirePoly_push_add (st.acc_lt ⟨w₁, h1P⟩) haW_lt, haW_eval]
      · have hne : w₁ ≠ k.val := fun heq => hk (Fin.ext heq.symm)
        simp only [hk, hne, ↓reduceIte, add_zero]
        exact ArithProgram.evalWirePoly_of_extends hExt1 _ (st.acc_lt k)
    { prog := Q2
      ext := hExt20.trans st.ext
      size_le := by
        unfold bsBudget at hstSize ⊢
        simp only [hm_ne, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hstSize ⊢
        change (Q.size + 1) + 1 ≤ _
        omega
      acc := fun k => if k = k₂ then newW2 else acc1 k
      acc_lt := fun k => by
        split_ifs
        · exact Nat.lt_succ_self Q1.size
        · exact lt_of_lt_of_le (hAcc1Lt k) hExt2.le
      acc_eval := fun k => by
        rw [sum_ge_eq_single_add_succ hm, gateContrib_add P j₀ k hg, add_mul]
        have hstep2 :
            Q2.evalWirePoly ⟨if k = k₂ then newW2 else acc1 k, by
              split_ifs
              · exact Nat.lt_succ_self Q1.size
              · exact lt_of_lt_of_le (hAcc1Lt k) hExt2.le⟩ =
            Q1.evalWirePoly ⟨acc1 k, hAcc1Lt k⟩ +
              (if w₂ = k.val then P.adjointPoly out j₀ else 0) := by
          by_cases hk : k = k₂
          · subst hk
            simp only [↓reduceIte, k₂]
            rw [Q1.evalWirePoly_push_add (hAcc1Lt ⟨w₂, h2P⟩) haW1Lt,
              ArithProgram.evalWirePoly_of_extends hExt1 aW haW_lt, haW_eval]
          · have hne : w₂ ≠ k.val := fun heq => hk (Fin.ext heq.symm)
            simp only [hk, hne, ↓reduceIte, add_zero]
            exact ArithProgram.evalWirePoly_of_extends hExt2 _ (hAcc1Lt k)
        rw [hstep2, hAcc1Eval k, st.acc_eval k]
        have ht1 : (if w₁ = k.val then (1 : MvPolynomial (Fin n) R) else 0) * P.adjointPoly out j₀ =
            if w₁ = k.val then P.adjointPoly out j₀ else 0 := by split_ifs <;> simp
        have ht2 : (if w₂ = k.val then (1 : MvPolynomial (Fin n) R) else 0) * P.adjointPoly out j₀ =
            if w₂ = k.val then P.adjointPoly out j₀ else 0 := by split_ifs <;> simp
        rw [ht1, ht2]
        ring
      grad := st.grad
      grad_lt := fun i => lt_of_lt_of_le (st.grad_lt i) hExt20.le
      grad_eval := fun i => by
        rw [ArithProgram.evalWirePoly_of_extends hExt20 _ (st.grad_lt i), st.grad_eval i,
          sum_ge_eq_single_add_succ hm, hg]
        simp [isVarGateOf] }
  | .mul w₁ w₂ =>
    have hw : w₁ < m ∧ w₂ < m := by rw [hg] at hwf; exact hwf
    have hm_ne : m ≠ 0 := by omega
    have h1P : w₁ < P.size := lt_trans hw.1 hm
    have h2P : w₂ < P.size := lt_trans hw.2 hm
    let k₁ : Fin P.size := ⟨w₁, h1P⟩
    let k₂ : Fin P.size := ⟨w₂, h2P⟩
    have h1Q : w₁ < Q.size := lt_of_lt_of_le h1P st.ext.le
    have h2Q : w₂ < Q.size := lt_of_lt_of_le h2P st.ext.le
    -- Gate 1: t₁ = aW * w₂
    let Q1 := Q.push (.mul aW w₂) ⟨haW_lt, h2Q⟩
    let t1W := Q.size
    have hExt1 : Q1.Extends Q := Q.extends_push (.mul aW w₂) ⟨haW_lt, h2Q⟩
    -- Gate 2: acc1(k₁) = acc(k₁) + t₁
    have hAccK1_1 : st.acc k₁ < Q1.size := lt_of_lt_of_le (st.acc_lt k₁) hExt1.le
    have ht1_1 : t1W < Q1.size := Nat.lt_succ_self Q.size
    let Q2 := Q1.push (.add (st.acc k₁) t1W) ⟨hAccK1_1, ht1_1⟩
    let newW1 := Q1.size
    have hExt2 : Q2.Extends Q1 := Q1.extends_push (.add (st.acc k₁) t1W) ⟨hAccK1_1, ht1_1⟩
    have hExt20 : Q2.Extends Q := hExt2.trans hExt1
    let acc1 : Fin P.size → ℕ := fun k => if k = k₁ then newW1 else st.acc k
    have hAcc1Lt : ∀ k : Fin P.size, acc1 k < Q2.size := fun k => by
      dsimp only [acc1]
      split_ifs
      · exact Nat.lt_succ_self Q1.size
      · exact lt_of_lt_of_le (st.acc_lt k) hExt20.le
    -- Gate 3: t₂ = aW * w₁
    have haW_2 : aW < Q2.size := lt_of_lt_of_le haW_lt hExt20.le
    have h1_2 : w₁ < Q2.size := lt_of_lt_of_le h1Q hExt20.le
    let Q3 := Q2.push (.mul aW w₁) ⟨haW_2, h1_2⟩
    let t2W := Q2.size
    have hExt3 : Q3.Extends Q2 := Q2.extends_push (.mul aW w₁) ⟨haW_2, h1_2⟩
    -- Gate 4: acc2(k₂) = acc1(k₂) + t₂
    have hAcc1K2_3 : acc1 k₂ < Q3.size := lt_of_lt_of_le (hAcc1Lt k₂) hExt3.le
    have ht2_3 : t2W < Q3.size := Nat.lt_succ_self Q2.size
    let Q4 := Q3.push (.add (acc1 k₂) t2W) ⟨hAcc1K2_3, ht2_3⟩
    let newW2 := Q3.size
    have hExt4 : Q4.Extends Q3 := Q3.extends_push (.add (acc1 k₂) t2W) ⟨hAcc1K2_3, ht2_3⟩
    have hExt42 : Q4.Extends Q2 := hExt4.trans hExt3
    have hExt40 : Q4.Extends Q := hExt42.trans hExt20
    have hAcc1Eval : ∀ k : Fin P.size,
        Q2.evalWirePoly ⟨acc1 k, hAcc1Lt k⟩ =
          Q.evalWirePoly ⟨st.acc k, st.acc_lt k⟩ +
            (if w₁ = k.val then P.evalWirePoly k₂ * P.adjointPoly out j₀ else 0) := fun k => by
      dsimp only [acc1]
      by_cases hk : k = k₁
      · subst hk
        simp only [↓reduceIte, k₁]
        rw [Q1.evalWirePoly_push_add hAccK1_1 ht1_1,
          ArithProgram.evalWirePoly_of_extends hExt1 _ (st.acc_lt ⟨w₁, h1P⟩),
          Q.evalWirePoly_push_mul haW_lt h2Q, haW_eval,
          ArithProgram.evalWirePoly_of_extends st.ext w₂ h2P, mul_comm]
      · have hne : w₁ ≠ k.val := fun heq => hk (Fin.ext heq.symm)
        simp only [hk, hne, ↓reduceIte, add_zero]
        exact ArithProgram.evalWirePoly_of_extends hExt20 _ (st.acc_lt k)
    { prog := Q4
      ext := hExt40.trans st.ext
      size_le := by
        unfold bsBudget at hstSize ⊢
        simp only [hm_ne, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hstSize ⊢
        change (((Q.size + 1) + 1) + 1) + 1 ≤ _
        omega
      acc := fun k => if k = k₂ then newW2 else acc1 k
      acc_lt := fun k => by
        split_ifs
        · exact Nat.lt_succ_self Q3.size
        · exact lt_of_lt_of_le (hAcc1Lt k) hExt42.le
      acc_eval := fun k => by
        rw [sum_ge_eq_single_add_succ hm, gateContrib_mul P j₀ k hg h1P h2P, add_mul]
        have hstep4 :
            Q4.evalWirePoly ⟨if k = k₂ then newW2 else acc1 k, by
              split_ifs
              · exact Nat.lt_succ_self Q3.size
              · exact lt_of_lt_of_le (hAcc1Lt k) hExt42.le⟩ =
            Q2.evalWirePoly ⟨acc1 k, hAcc1Lt k⟩ +
              (if w₂ = k.val then P.evalWirePoly k₁ * P.adjointPoly out j₀ else 0) := by
          by_cases hk : k = k₂
          · subst hk
            simp only [↓reduceIte, k₂]
            rw [Q3.evalWirePoly_push_add hAcc1K2_3 ht2_3,
              ArithProgram.evalWirePoly_of_extends hExt3 _ (hAcc1Lt ⟨w₂, h2P⟩),
              Q2.evalWirePoly_push_mul haW_2 h1_2,
              ArithProgram.evalWirePoly_of_extends hExt20 aW haW_lt, haW_eval,
              ArithProgram.evalWirePoly_of_extends (hExt20.trans st.ext) w₁ h1P, mul_comm]
          · have hne : w₂ ≠ k.val := fun heq => hk (Fin.ext heq.symm)
            simp only [hk, hne, ↓reduceIte, add_zero]
            exact ArithProgram.evalWirePoly_of_extends hExt42 _ (hAcc1Lt k)
        rw [hstep4, hAcc1Eval k, st.acc_eval k]
        have ht1 : (if w₁ = k.val then P.evalWirePoly k₂ else 0) * P.adjointPoly out j₀ =
            if w₁ = k.val then P.evalWirePoly k₂ * P.adjointPoly out j₀ else 0 := by
          split_ifs <;> simp
        have ht2 : (if w₂ = k.val then P.evalWirePoly k₁ else 0) * P.adjointPoly out j₀ =
            if w₂ = k.val then P.evalWirePoly k₁ * P.adjointPoly out j₀ else 0 := by
          split_ifs <;> simp
        rw [ht1, ht2]
        ring
      grad := st.grad
      grad_lt := fun i => lt_of_lt_of_le (st.grad_lt i) hExt40.le
      grad_eval := fun i => by
        rw [ArithProgram.evalWirePoly_of_extends hExt40 _ (st.grad_lt i), st.grad_eval i,
          sum_ge_eq_single_add_succ hm, hg]
        simp [isVarGateOf] }

/-- Run `r` backward steps of the Baur–Strassen reverse-mode sweep, descending from stage `m`
to stage `m - r`. -/
def baurStrassenLoop {R : Type*} [CommRing R] {n : ℕ}
    (P : ArithProgram R n) (out : Fin P.size) :
    (r : ℕ) → (hr : r ≤ P.size) → BSState P out (P.size - r)
  | 0, _ =>
    cast (by rw [Nat.sub_zero]) (baurStrassenInit P out)
  | r + 1, hr =>
    let prev := baurStrassenLoop P out r (Nat.le_of_succ_le hr)
    have hsucc : P.size - r = (P.size - (r + 1)) + 1 := by omega
    let prev' : BSState P out ((P.size - (r + 1)) + 1) := cast (by rw [hsucc]) prev
    baurStrassenStep P out (P.size - (r + 1)) (by omega) prev'

/-- Final Baur–Strassen reverse-mode AD state (at stage `0`). -/
def baurStrassenFinal {R : Type*} [CommRing R] {n : ℕ}
    (C : ArithCircuit R n) : BSState C.program C.out 0 :=
  cast (by rw [Nat.sub_self]) (baurStrassenLoop C.program C.out C.program.size le_rfl)

/-- The multi-output Baur–Strassen straight-line arithmetic program computing `C.evalPoly`
together with all `n` partial derivatives `MvPolynomial.pderiv i C.evalPoly`. -/
def baurStrassenProgram {R : Type*} [CommRing R] {n : ℕ}
    (C : ArithCircuit R n) : ArithProgram R n :=
  (baurStrassenFinal C).prog

/-- The output wire in `baurStrassenProgram C` that computes `C.evalPoly`. -/
def baurStrassenValOut {R : Type*} [CommRing R] {n : ℕ}
    (C : ArithCircuit R n) : Fin (baurStrassenProgram C).size :=
  ⟨C.out.val, lt_of_lt_of_le C.out.isLt (baurStrassenFinal C).ext.le⟩

/-- The `i`-th gradient output wire in `baurStrassenProgram C` computing
`MvPolynomial.pderiv i C.evalPoly`. -/
def baurStrassenGradOut {R : Type*} [CommRing R] {n : ℕ}
    (C : ArithCircuit R n) (i : Fin n) : Fin (baurStrassenProgram C).size :=
  ⟨(baurStrassenFinal C).grad i, (baurStrassenFinal C).grad_lt i⟩

/-- Exact value correctness of the Baur–Strassen reverse-mode AD circuit. -/
theorem baur_strassen_val_correct {R : Type*} [CommRing R] {n : ℕ}
    (C : ArithCircuit R n) :
    (baurStrassenProgram C).evalWirePoly (baurStrassenValOut C) = C.evalPoly :=
  ArithProgram.evalWirePoly_of_extends (baurStrassenFinal C).ext C.out.val C.out.isLt

/-- Exact gradient correctness of the Baur–Strassen reverse-mode AD circuit over any commutative
ring `R`: every gradient output wire `i` computes `MvPolynomial.pderiv i C.evalPoly`. -/
theorem baur_strassen_correct {R : Type*} [CommRing R] {n : ℕ}
    (C : ArithCircuit R n) (i : Fin n) :
    (baurStrassenProgram C).evalWirePoly (baurStrassenGradOut C i) =
      MvPolynomial.pderiv i C.evalPoly := by
  have hev := (baurStrassenFinal C).grad_eval i
  simp only [Nat.zero_le, ↓reduceIte] at hev
  exact hev.trans (sum_var_adjointPoly_eq_pderiv C.program C.out i)

/-- Exact linear size bound of the Baur–Strassen circuit: total size is at most `5 * C.size`. -/
theorem baur_strassen_size_le {R : Type*} [CommRing R] {n : ℕ}
    (C : ArithCircuit R n) :
    (baurStrassenProgram C).size ≤ 5 * C.size := by
  have h := (baurStrassenFinal C).size_le
  simpa [baurStrassenProgram, bsBudget, ArithCircuit.size] using h

/-- **Baur–Strassen (1983) Partial Derivative Theorem**:
Given any straight-line arithmetic circuit `C` of size `s` over any commutative ring `R`
computing `P = C.evalPoly : MvPolynomial (Fin n) R`, there exists a single multi-output
straight-line arithmetic program `Q` of size at most `5 * s` with a value wire computing `P`
and `n` gradient wires simultaneously computing all partial derivatives
`MvPolynomial.pderiv i P` (`i : Fin n`). -/
theorem baur_strassen_theorem {R : Type*} [CommRing R] {n : ℕ}
    (C : ArithCircuit R n) :
    ∃ (Q : ArithProgram R n) (valOut : Fin Q.size) (gradOut : Fin n → Fin Q.size),
      Q.size ≤ 5 * C.size ∧
      Q.evalWirePoly valOut = C.evalPoly ∧
      ∀ i : Fin n, Q.evalWirePoly (gradOut i) = MvPolynomial.pderiv i C.evalPoly :=
  ⟨baurStrassenProgram C, baurStrassenValOut C, baurStrassenGradOut C,
    baur_strassen_size_le C, baur_strassen_val_correct C, baur_strassen_correct C⟩

/-! ### Baur–Strassen Application: Partial Derivative Dimension Bound & Power-Sum Lower Bound -/

/-- Left adjoint-product generator contributed by gate `j` if `j` is a multiplication gate. -/
noncomputable def mulGateLeftGen {R : Type*} [CommRing R] {n : ℕ}
    (P : ArithProgram R n) (out j : Fin P.size) : MvPolynomial (Fin n) R :=
  match hg : P.gates j with
  | .mul _ w₂ =>
    have hwf := P.wf j
    have h2 : w₂ < P.size := lt_trans (by rw [hg] at hwf; exact hwf.2) j.isLt
    P.evalWirePoly ⟨w₂, h2⟩ * P.adjointPoly out j
  | _ => 0

/-- Right adjoint-product generator contributed by gate `j` if `j` is a multiplication gate. -/
noncomputable def mulGateRightGen {R : Type*} [CommRing R] {n : ℕ}
    (P : ArithProgram R n) (out j : Fin P.size) : MvPolynomial (Fin n) R :=
  match hg : P.gates j with
  | .mul w₁ _ =>
    have hwf := P.wf j
    have h1 : w₁ < P.size := lt_trans (by rw [hg] at hwf; exact hwf.1) j.isLt
    P.evalWirePoly ⟨w₁, h1⟩ * P.adjointPoly out j
  | _ => 0

/-- Finite generating set (of size at most `1 + 2 * C.numMul`) whose `K`-span contains every
adjoint polynomial `adjointPoly C.out k` and hence every partial derivative `pderiv i C.evalPoly`. -/
noncomputable def baurStrassenGenSet {K : Type*} [Field K] {n : ℕ}
    (C : ArithCircuit K n) : Finset (MvPolynomial (Fin n) K) :=
  letI := Classical.decEq (MvPolynomial (Fin n) K)
  let mulGates := Finset.univ.filter fun j : Fin C.program.size =>
    ArithProgram.isMulGate (C.program.gates j) = true
  insert (1 : MvPolynomial (Fin n) K)
    (mulGates.image (mulGateLeftGen C.program C.out) ∪
      mulGates.image (mulGateRightGen C.program C.out))

theorem card_baurStrassenGenSet_le {K : Type*} [Field K] {n : ℕ}
    (C : ArithCircuit K n) :
    (baurStrassenGenSet C).card ≤ 1 + 2 * C.numMul := by
  let _ := Classical.decEq (MvPolynomial (Fin n) K)
  let mulGates := Finset.univ.filter fun j : Fin C.program.size =>
    ArithProgram.isMulGate (C.program.gates j) = true
  have hdef : baurStrassenGenSet C =
      insert (1 : MvPolynomial (Fin n) K)
        (mulGates.image (mulGateLeftGen C.program C.out) ∪
          mulGates.image (mulGateRightGen C.program C.out)) := rfl
  rw [hdef]
  have h1 : (insert (1 : MvPolynomial (Fin n) K)
      (mulGates.image (mulGateLeftGen C.program C.out) ∪
        mulGates.image (mulGateRightGen C.program C.out))).card ≤
      (mulGates.image (mulGateLeftGen C.program C.out) ∪
        mulGates.image (mulGateRightGen C.program C.out)).card + 1 :=
    Finset.card_insert_le _ _
  have h2 : (mulGates.image (mulGateLeftGen C.program C.out) ∪
      mulGates.image (mulGateRightGen C.program C.out)).card ≤
      (mulGates.image (mulGateLeftGen C.program C.out)).card +
      (mulGates.image (mulGateRightGen C.program C.out)).card :=
    Finset.card_union_le _ _
  have h3 := Finset.card_image_le (f := mulGateLeftGen C.program C.out) (s := mulGates)
  have h4 := Finset.card_image_le (f := mulGateRightGen C.program C.out) (s := mulGates)
  have hcard : mulGates.card = C.numMul := rfl
  omega

/-- Every reverse-mode adjoint polynomial `C.program.adjointPoly C.out k` lies in the `K`-span of
`baurStrassenGenSet C`. -/
theorem adjointPoly_mem_genSpan {K : Type*} [Field K] {n : ℕ}
    (C : ArithCircuit K n) (k : Fin C.program.size) :
    C.program.adjointPoly C.out k ∈
      Submodule.span K (baurStrassenGenSet C : Set (MvPolynomial (Fin n) K)) := by
  let _ := Classical.decEq (MvPolynomial (Fin n) K)
  let V := Submodule.span K (baurStrassenGenSet C : Set (MvPolynomial (Fin n) K))
  change C.program.adjointPoly C.out k ∈ V
  have h1V : (1 : MvPolynomial (Fin n) K) ∈ V :=
    Submodule.subset_span (by simp [baurStrassenGenSet])
  suffices h : ∀ d (k : Fin C.program.size), C.program.size - k.val = d →
      C.program.adjointPoly C.out k ∈ V from h _ k rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro k hk
    rw [C.program.adjointPoly_eq C.out k]
    apply Submodule.add_mem
    · split_ifs
      · exact h1V
      · exact Submodule.zero_mem V
    · apply Submodule.sum_mem
      intro j _
      by_cases hkj : k.val < j.val
      · have hwf := C.program.wf j
        cases hg : C.program.gates j with
        | const c =>
          rw [gateContrib_const C.program j k hg, zero_mul]
          exact Submodule.zero_mem V
        | var i =>
          rw [gateContrib_var C.program j k hg, zero_mul]
          exact Submodule.zero_mem V
        | add w₁ w₂ =>
          rw [gateContrib_add C.program j k hg, add_mul]
          have hjV : C.program.adjointPoly C.out j ∈ V :=
            ih (C.program.size - j.val) (by omega) j rfl
          apply Submodule.add_mem <;> (split_ifs <;> simp [hjV])
        | mul w₁ w₂ =>
          rw [hg] at hwf
          have h1 : w₁ < C.program.size := lt_trans hwf.1 j.isLt
          have h2 : w₂ < C.program.size := lt_trans hwf.2 j.isLt
          rw [gateContrib_mul C.program j k hg h1 h2, add_mul]
          have hjMem : j ∈ Finset.univ.filter fun j' : Fin C.program.size =>
              ArithProgram.isMulGate (C.program.gates j') = true := by
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, by rw [hg]; rfl⟩
          have hLeftEq : mulGateLeftGen C.program C.out j =
              C.program.evalWirePoly ⟨w₂, h2⟩ * C.program.adjointPoly C.out j := by
            unfold mulGateLeftGen; split <;> simp_all
          have hRightEq : mulGateRightGen C.program C.out j =
              C.program.evalWirePoly ⟨w₁, h1⟩ * C.program.adjointPoly C.out j := by
            unfold mulGateRightGen; split <;> simp_all
          have hLeftV : C.program.evalWirePoly ⟨w₂, h2⟩ * C.program.adjointPoly C.out j ∈ V := by
            rw [← hLeftEq]
            apply Submodule.subset_span
            simp only [baurStrassenGenSet, Finset.mem_coe, Finset.mem_insert, Finset.mem_union,
              Finset.mem_image]
            exact Or.inr (Or.inl ⟨j, hjMem, rfl⟩)
          have hRightV : C.program.evalWirePoly ⟨w₁, h1⟩ * C.program.adjointPoly C.out j ∈ V := by
            rw [← hRightEq]
            apply Submodule.subset_span
            simp only [baurStrassenGenSet, Finset.mem_coe, Finset.mem_insert, Finset.mem_union,
              Finset.mem_image]
            exact Or.inr (Or.inr ⟨j, hjMem, rfl⟩)
          apply Submodule.add_mem
          · split_ifs
            · exact hLeftV
            · rw [zero_mul]; exact Submodule.zero_mem V
          · split_ifs
            · exact hRightV
            · rw [zero_mul]; exact Submodule.zero_mem V
      · rw [gateContrib_eq_zero_of_le C.program (by omega), zero_mul]
        exact Submodule.zero_mem V

/-- Every partial derivative `MvPolynomial.pderiv i C.evalPoly` lies in the `K`-span of
`baurStrassenGenSet C`. -/
theorem pderiv_mem_genSpan {K : Type*} [Field K] {n : ℕ}
    (C : ArithCircuit K n) (i : Fin n) :
    MvPolynomial.pderiv i C.evalPoly ∈
      Submodule.span K (baurStrassenGenSet C : Set (MvPolynomial (Fin n) K)) := by
  rw [ArithCircuit.evalPoly, ← sum_var_adjointPoly_eq_pderiv C.program C.out i]
  apply Submodule.sum_mem
  intro j _
  split_ifs
  · exact adjointPoly_mem_genSpan C j
  · exact Submodule.zero_mem _

/-- **Baur–Strassen Partial Derivative Dimension Bound**: over any field `K`, the `K`-subspace
spanned by `{1}` together with all `n` partial derivatives of `C.evalPoly` has dimension at most
`1 + 2 * C.numMul`. -/
theorem baur_strassen_pderiv_finrank_le {K : Type*} [Field K] {n : ℕ}
    (C : ArithCircuit K n) :
    Module.finrank K
      (Submodule.span K
        (Set.insert (1 : MvPolynomial (Fin n) K)
          (Set.range fun i : Fin n => MvPolynomial.pderiv i C.evalPoly))) ≤
      1 + 2 * C.numMul := by
  let V := Submodule.span K (baurStrassenGenSet C : Set (MvPolynomial (Fin n) K))
  have hle : Submodule.span K
      (Set.insert (1 : MvPolynomial (Fin n) K)
        (Set.range fun i : Fin n => MvPolynomial.pderiv i C.evalPoly)) ≤ V := by
    rw [Submodule.span_le]
    intro p hp
    rcases hp with rfl | ⟨i, rfl⟩
    · exact Submodule.subset_span (by simp [baurStrassenGenSet])
    · exact pderiv_mem_genSpan C i
  have hfin : Module.Finite K V :=
    Module.Finite.span_of_finite K (baurStrassenGenSet C).finite_toSet
  have h1 : Module.finrank K
      (Submodule.span K
        (Set.insert (1 : MvPolynomial (Fin n) K)
          (Set.range fun i : Fin n => MvPolynomial.pderiv i C.evalPoly))) ≤
      Module.finrank K V :=
    Submodule.finrank_mono hle
  have h2 : Module.finrank K V ≤ (baurStrassenGenSet C).card := by
    simpa [V] using finrank_span_le_card (R := K)
      (baurStrassenGenSet C : Set (MvPolynomial (Fin n) K))
  exact le_trans h1 (le_trans h2 (card_baurStrassenGenSet_le C))

/-- The `n`-variate degree-`d` power-sum polynomial `∑_{i : Fin n} X_i^d`. -/
noncomputable def powerSumPoly (R : Type*) [CommSemiring R] (n d : ℕ) : MvPolynomial (Fin n) R :=
  ∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ d

theorem pderiv_powerSumPoly {R : Type*} [CommRing R] (n d : ℕ) (i : Fin n) :
    MvPolynomial.pderiv i (powerSumPoly R n d) =
      (d : R) • (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ (d - 1) := by
  unfold powerSumPoly
  rw [map_sum]
  rw [Finset.sum_eq_single i]
  · rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one,
      MvPolynomial.smul_eq_C_mul, map_natCast]
  · intro j _ hji
    rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne hji, mul_zero]
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

/-- **Baur–Strassen Application (Power-Sum Arithmetic Circuit Lower Bound)**:
Over any field `K`, for any `d ≥ 2` with `(d : K) ≠ 0`, every straight-line arithmetic circuit
`C` computing `∑_{i : Fin n} X_i^d` must use at least `n / 2` multiplication gates
(`n ≤ 2 * C.numMul`), at least `n` variable-input gates (`n ≤ C.numVar`), and total size at
least `3 * n / 2` (`3 * n ≤ 2 * C.size`). -/
theorem baur_strassen_power_sum_lower_bound {K : Type*} [Field K] {n d : ℕ}
    (hd : 2 ≤ d) (hdK : (d : K) ≠ 0)
    (C : ArithCircuit K n) (hC : C.evalPoly = powerSumPoly K n d) :
    n ≤ 2 * C.numMul ∧ n ≤ C.numVar ∧ 3 * n ≤ 2 * C.size := by
  let W := Submodule.span K
    (Set.insert (1 : MvPolynomial (Fin n) K)
      (Set.range fun i : Fin n => MvPolynomial.pderiv i C.evalPoly))
  let f : Option (Fin n) → W := fun o =>
    match o with
    | none => ⟨1, Submodule.subset_span (Set.mem_insert _ _)⟩
    | some i => ⟨MvPolynomial.pderiv i C.evalPoly,
        Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩
  have hLI : LinearIndependent K f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg0 : (∑ o : Option (Fin n), g o • (f o : MvPolynomial (Fin n) K)) = 0 := by
      have := congrArg Subtype.val hg
      simpa using this
    have hcoeff_none : g none = 0 := by
      have h0 := congrArg (MvPolynomial.coeff 0) hg0
      rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum, Fintype.sum_option] at h0
      have hsum_some : (∑ i : Fin n,
          MvPolynomial.coeff 0 (g (some i) • (f (some i) : MvPolynomial (Fin n) K))) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        change MvPolynomial.coeff 0 (g (some i) • MvPolynomial.pderiv i C.evalPoly) = 0
        rw [hC, pderiv_powerSumPoly, MvPolynomial.coeff_smul, MvPolynomial.coeff_smul,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
        have hne : Finsupp.single i (d - 1) ≠ 0 := by
          intro heq
          have := congrArg (fun m : Fin n →₀ ℕ => m i) heq
          simp only [Finsupp.single_eq_same, Finsupp.coe_zero, Pi.zero_apply] at this
          omega
        rw [if_neg hne]
        simp
      rw [hsum_some, add_zero] at h0
      change MvPolynomial.coeff 0 (g none • (1 : MvPolynomial (Fin n) K)) = 0 at h0
      simpa [MvPolynomial.coeff_smul] using h0
    intro o
    cases o with
    | none => exact hcoeff_none
    | some i =>
      have hi := congrArg (MvPolynomial.coeff (Finsupp.single i (d - 1))) hg0
      rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum, Fintype.sum_option, hcoeff_none,
        zero_smul, MvPolynomial.coeff_zero, zero_add] at hi
      have hsingle :
          (∑ j : Fin n, MvPolynomial.coeff (Finsupp.single i (d - 1))
            (g (some j) • (f (some j) : MvPolynomial (Fin n) K))) =
          g (some i) * (d : K) := by
        rw [Finset.sum_eq_single i]
        · change MvPolynomial.coeff (Finsupp.single i (d - 1))
            (g (some i) • MvPolynomial.pderiv i C.evalPoly) = _
          rw [hC, pderiv_powerSumPoly, MvPolynomial.coeff_smul, MvPolynomial.coeff_smul,
            MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
          simp [smul_eq_mul]
        · intro j _ hji
          change MvPolynomial.coeff (Finsupp.single i (d - 1))
            (g (some j) • MvPolynomial.pderiv j C.evalPoly) = 0
          rw [hC, pderiv_powerSumPoly, MvPolynomial.coeff_smul, MvPolynomial.coeff_smul,
            MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
          have hne : Finsupp.single j (d - 1) ≠ Finsupp.single i (d - 1) := by
            intro heq
            have := congrArg (fun m : Fin n →₀ ℕ => m j) heq
            simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hji] at this
            omega
          rw [if_neg hne]
          simp
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      rw [hsingle] at hi
      exact (mul_eq_zero.mp hi).resolve_right hdK
  have hfinW : Module.Finite K W := by
    have hV : Module.Finite K
        (Submodule.span K (baurStrassenGenSet C : Set (MvPolynomial (Fin n) K))) :=
      Module.Finite.span_of_finite K (baurStrassenGenSet C).finite_toSet
    have hle : W ≤ Submodule.span K (baurStrassenGenSet C : Set (MvPolynomial (Fin n) K)) := by
      rw [Submodule.span_le]
      intro p hp
      rcases hp with rfl | ⟨i, rfl⟩
      · exact Submodule.subset_span (by simp [baurStrassenGenSet])
      · exact pderiv_mem_genSpan C i
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have hcard_le : Fintype.card (Option (Fin n)) ≤ Module.finrank K W :=
    LinearIndependent.fintype_card_le_finrank hLI
  have hmul : n ≤ 2 * C.numMul := by
    have hfr : Module.finrank K W ≤ 1 + 2 * C.numMul := baur_strassen_pderiv_finrank_le C
    simp only [Fintype.card_option, Fintype.card_fin] at hcard_le
    omega
  have hexVar : ∀ i : Fin n, ∃ j : Fin C.program.size, C.program.gates j = .var i := by
    intro i
    by_contra hno
    push Not at hno
    have hz := pderiv_eq_zero_of_no_var_gate C i hno
    rw [hC, pderiv_powerSumPoly] at hz
    have hc := congrArg (MvPolynomial.coeff (Finsupp.single i (d - 1))) hz
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_smul, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.coeff_monomial] at hc
    simp only [↓reduceIte, smul_eq_mul, mul_one] at hc
    exact hdK hc
  let pick : Fin n → Fin C.program.size := fun i => (hexVar i).choose
  have hpick_spec : ∀ i, C.program.gates (pick i) = .var i := fun i => (hexVar i).choose_spec
  have hpick_inj : Function.Injective pick := by
    intro i₁ i₂ h
    have hg1 := hpick_spec i₁
    have hg2 := hpick_spec i₂
    rw [h] at hg1
    rw [hg1] at hg2
    exact ArithGate.var.inj hg2
  have hvar : n ≤ C.numVar := by
    have hsub : Finset.univ.image pick ⊆
        Finset.univ.filter fun k : Fin C.program.size =>
          ArithProgram.isVarGate (C.program.gates k) = true := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [hpick_spec i]; rfl⟩
    calc n = (Finset.univ : Finset (Fin n)).card := by simp
      _ = (Finset.univ.image pick).card := (Finset.card_image_of_injective _ hpick_inj).symm
      _ ≤ C.numVar := Finset.card_le_card hsub
  have hdisj : Disjoint
      (Finset.univ.filter fun k : Fin C.program.size =>
        ArithProgram.isMulGate (C.program.gates k) = true)
      (Finset.univ.filter fun k : Fin C.program.size =>
        ArithProgram.isVarGate (C.program.gates k) = true) := by
    rw [Finset.disjoint_left]
    intro k hm1 hv1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm1 hv1
    cases hg : C.program.gates k <;>
      simp [ArithProgram.isMulGate, ArithProgram.isVarGate, hg] at hm1 hv1
  have hsum_le : C.numMul + C.numVar ≤ C.size := by
    change (Finset.univ.filter fun k : Fin C.program.size =>
        ArithProgram.isMulGate (C.program.gates k) = true).card +
      (Finset.univ.filter fun k : Fin C.program.size =>
        ArithProgram.isVarGate (C.program.gates k) = true).card ≤ C.program.size
    rw [← Finset.card_union_of_disjoint hdisj]
    exact le_trans (Finset.card_le_univ _) (by simp)
  exact ⟨hmul, hvar, by omega⟩

/-!
## Section 4: Permanent, Determinant, Ryser's Formula, Characteristic 2, and `Permanent ∈ VNP`
-/

/-- Over any commutative ring of characteristic `2`, the permanent and determinant coincide. -/
theorem determinant_permanent_eq_char2 {R : Type*} [CommRing R] [CharP R 2] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    M.permanent = M.det := by
  rw [Matrix.permanent, Matrix.det_apply]
  apply Finset.sum_congr rfl
  intro σ _
  have hsign : ((Equiv.Perm.sign σ : ℤ) : R) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h]; simp
    · rw [h]; simp [CharTwo.neg_eq]
  rw [Units.smul_def, zsmul_eq_mul, hsign, one_mul]

/-- Alternating subset sum identity over any commutative ring `R`:
`∑ T ∈ U.powerset, (-1 : R) ^ T.card = if U = ∅ then 1 else 0`. -/
theorem sum_powerset_neg_one_pow {R : Type*} [CommRing R] {α : Type*} [DecidableEq α]
    (U : Finset α) :
    (∑ T ∈ U.powerset, (-1 : R) ^ T.card) = if U = ∅ then 1 else 0 := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have hcard : ∀ T ∈ s.powerset, (-1 : R) ^ (insert a T).card = -((-1 : R) ^ T.card) := by
          intro T hT
          have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
          rw [Finset.card_insert_of_notMem haT, pow_succ]
          ring
        rw [Finset.sum_congr rfl hcard, Finset.sum_neg_distrib, add_neg_cancel,
          if_neg (Finset.insert_ne_empty a s)]
      · intro T₁ hT₁ T₂ hT₂ heq
        have h1 : a ∉ T₁ := fun h => ha (Finset.mem_powerset.mp hT₁ h)
        have h2 : a ∉ T₂ := fun h => ha (Finset.mem_powerset.mp hT₂ h)
        have := congrArg (fun S => S.erase a) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    · rw [Finset.disjoint_left]
      intro S hS hSim
      rcases Finset.mem_image.mp hSim with ⟨T, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hS (Finset.mem_insert_self a T))

/-- **Ryser's (1963) Formula** over an arbitrary commutative ring `R`:
`M.permanent = (-1)^n * ∑ S : Finset (Fin n), (-1)^S.card * ∏ i : Fin n, ∑ j ∈ S, M i j`. -/
theorem ryser_formula {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    M.permanent =
      (-1 : R) ^ n *
        ∑ S : Finset (Fin n), (-1 : R) ^ S.card * ∏ i : Fin n, ∑ j ∈ S, M i j := by
  -- Expand each row-sum product over all functions `f : Fin n → Fin n`
  have hrow : ∀ S : Finset (Fin n),
      (∏ i : Fin n, ∑ j ∈ S, M i j) =
      ∑ f : Fin n → Fin n,
        if Finset.image f Finset.univ ⊆ S then ∏ i : Fin n, M i (f i) else 0 := by
    intro S
    have h1 : (∏ i : Fin n, ∑ j ∈ S, M i j) =
        ∏ i : Fin n, ∑ j : Fin n, if j ∈ S then M i j else 0 := by
      apply Finset.prod_congr rfl
      intro i _
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp
    rw [h1, Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro f _
    by_cases hsub : Finset.image f Finset.univ ⊆ S
    · rw [if_pos hsub]
      apply Finset.prod_congr rfl
      intro i _
      have hi : f i ∈ S := hsub (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      simp [hi]
    · rw [if_neg hsub]
      rw [Finset.subset_iff] at hsub
      push Not at hsub
      rcases hsub with ⟨y, hy, hyS⟩
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hyS])
  -- Substitute expansion and interchange sums over `S` and `f`
  have hRHS :
      (-1 : R) ^ n *
        ∑ S : Finset (Fin n), (-1 : R) ^ S.card * ∏ i : Fin n, ∑ j ∈ S, M i j =
      ∑ f : Fin n → Fin n,
        (∏ i : Fin n, M i (f i)) *
          ((-1 : R) ^ n *
            ∑ S : Finset (Fin n),
              if Finset.image f Finset.univ ⊆ S then (-1 : R) ^ S.card else 0) := by
    simp_rw [hrow, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    apply Finset.sum_congr rfl
    intro S _
    split_ifs <;> ring
  rw [hRHS]
  -- Evaluate the alternating sum over supersets `S ⊇ image f univ`
  have hsup : ∀ A : Finset (Fin n),
      (∑ S : Finset (Fin n), if A ⊆ S then (-1 : R) ^ S.card else 0) =
        (-1 : R) ^ A.card * ∑ T ∈ Aᶜ.powerset, (-1 : R) ^ T.card := by
    intro A
    rw [Finset.mul_sum]
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun T _ => A ∪ T) ?_ ?_ ?_ ?_
    · intro T _
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Finset.subset_union_left⟩
    · intro T₁ hT₁ T₂ hT₂ heq
      have hd1 : Disjoint A T₁ :=
        disjoint_compl_right.mono_right (Finset.mem_powerset.mp hT₁)
      have hd2 : Disjoint A T₂ :=
        disjoint_compl_right.mono_right (Finset.mem_powerset.mp hT₂)
      have h1 : (A ∪ T₁) \ A = T₁ := Finset.union_sdiff_cancel_left hd1
      have h2 : (A ∪ T₂) \ A = T₂ := Finset.union_sdiff_cancel_left hd2
      rw [← h1, ← h2, heq]
    · intro S hS
      rw [Finset.mem_filter] at hS
      refine ⟨S \ A, ?_, Finset.union_sdiff_of_subset hS.2⟩
      rw [Finset.mem_powerset]
      intro x hx
      rw [Finset.mem_sdiff] at hx
      exact Finset.mem_compl.mpr hx.2
    · intro T hT
      have hd : Disjoint A T :=
        disjoint_compl_right.mono_right (Finset.mem_powerset.mp hT)
      rw [Finset.card_union_of_disjoint hd, pow_add]
  have hterm : ∀ f : Fin n → Fin n,
      (∏ i : Fin n, M i (f i)) *
        ((-1 : R) ^ n *
          ∑ S : Finset (Fin n),
            if Finset.image f Finset.univ ⊆ S then (-1 : R) ^ S.card else 0) =
      if Function.Bijective f then ∏ i : Fin n, M i (f i) else 0 := by
    intro f
    rw [hsup, sum_powerset_neg_one_pow]
    by_cases hbij : Function.Bijective f
    · rw [if_pos hbij]
      have him : Finset.image f Finset.univ = Finset.univ := by
        ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        exact hbij.2 y
      have hcomp : (Finset.image f Finset.univ)ᶜ = ∅ := by rw [him]; simp
      have hcard : (Finset.image f Finset.univ).card = n := by rw [him]; simp
      rw [if_pos hcomp, hcard, mul_one, ← pow_add, ← two_mul, pow_mul]
      norm_num
    · rw [if_neg hbij]
      have hnsurj : ¬ Function.Surjective f := fun hs =>
        hbij ⟨(Finite.injective_iff_surjective (f := f)).mpr hs, hs⟩
      have hne : (Finset.image f Finset.univ)ᶜ ≠ ∅ := by
        intro hemp
        apply hnsurj
        intro y
        have hy : y ∉ (Finset.image f Finset.univ)ᶜ := by rw [hemp]; simp
        rw [Finset.mem_compl, not_not] at hy
        rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
        exact ⟨x, rfl⟩
      rw [if_neg hne, mul_zero, mul_zero, mul_zero]
  rw [Finset.sum_congr rfl (fun f _ => hterm f), ← Finset.sum_filter]
  -- Biject `{f : Fin n → Fin n | Function.Bijective f}` with `Equiv.Perm (Fin n)`
  rw [← Matrix.permanent_transpose, Matrix.permanent]
  refine Finset.sum_bij (fun σ _ => (σ : Fin n → Fin n)) ?_ ?_ ?_ ?_
  · intro σ _
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, σ.bijective⟩
  · intro σ₁ _ σ₂ _ h
    exact Equiv.ext (congrFun h)
  · intro f hf
    rw [Finset.mem_filter] at hf
    exact ⟨Equiv.ofBijective f hf.2, Finset.mem_univ _, rfl⟩
  · intro σ _
    simp [Matrix.transpose_apply]

/-! ### Generic Matrix Polynomials `permanentPoly` and `detPoly` -/

/-- The generic `n × n` matrix of distinct variables `X (finProdFinEquiv (i, j))`. -/
noncomputable def genericMatrix (R : Type*) [CommSemiring R] (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin (n * n)) R) :=
  Matrix.of fun i j => MvPolynomial.X (finProdFinEquiv (i, j))

/-- The `n × n` Permanent polynomial in `n * n` variables over `R`. -/
noncomputable def permanentPoly (R : Type*) [CommSemiring R] (n : ℕ) :
    MvPolynomial (Fin (n * n)) R :=
  (genericMatrix R n).permanent

/-- The `n × n` Determinant polynomial in `n * n` variables over `R`. -/
noncomputable def detPoly (R : Type*) [CommRing R] (n : ℕ) :
    MvPolynomial (Fin (n * n)) R :=
  (genericMatrix R n).det

/-! ### Reusable Circuit-Building Combinators (`pushFinAdd`, `pushFinMul`, `pushFinSeq`) -/

/-- Fold `m` additions of wires `f 0, ..., f (m - 1)` onto `acc` in `m` gates, preserving formal
degree bound `d`. -/
def pushFinAdd {R : Type*} [CommSemiring R] {n : ℕ}
    (P : ArithProgram R n) (acc : ℕ) (hacc : acc < P.size)
    (d : ℕ) (hdegAcc : P.wireFormalDeg ⟨acc, hacc⟩ ≤ d) :
    (m : ℕ) → (f : Fin m → ℕ) → (hf : ∀ i : Fin m, f i < P.size) →
    (hdegF : ∀ i : Fin m, P.wireFormalDeg ⟨f i, hf i⟩ ≤ d) →
    { res : ArithProgram R n × ℕ //
      res.1.Extends P ∧
      res.1.size = P.size + m ∧
      ∃ hlt : res.2 < res.1.size,
        res.1.wireFormalDeg ⟨res.2, hlt⟩ ≤ d ∧
        res.1.evalWirePoly ⟨res.2, hlt⟩ =
          P.evalWirePoly ⟨acc, hacc⟩ + ∑ i : Fin m, P.evalWirePoly ⟨f i, hf i⟩ }
  | 0, _, _, _ =>
    ⟨(P, acc), ⟨ArithProgram.Extends.refl P, rfl, hacc, hdegAcc, by simp⟩⟩
  | m + 1, f, hf, hdegF =>
    let prev := pushFinAdd P acc hacc d hdegAcc m
      (fun i => f i.castSucc) (fun i => hf i.castSucc) (fun i => hdegF i.castSucc)
    let P1 := prev.1.1
    let wAcc := prev.1.2
    have hExt1 : P1.Extends P := prev.2.1
    have hSize1 : P1.size = P.size + m := prev.2.2.1
    let hAcc1 : wAcc < P1.size := prev.2.2.2.choose
    have hDeg1 : P1.wireFormalDeg ⟨wAcc, hAcc1⟩ ≤ d := prev.2.2.2.choose_spec.1
    have hEval1 := prev.2.2.2.choose_spec.2
    have hLast1 : f (Fin.last m) < P1.size := lt_of_lt_of_le (hf (Fin.last m)) hExt1.le
    let P2 := P1.push (.add wAcc (f (Fin.last m))) ⟨hAcc1, hLast1⟩
    ⟨(P2, P1.size), by
      have hExt2 : P2.Extends P1 := P1.extends_push (.add wAcc (f (Fin.last m))) ⟨hAcc1, hLast1⟩
      refine ⟨hExt2.trans hExt1, by change P1.size + 1 = P.size + (m + 1); omega,
        Nat.lt_succ_self P1.size, ?_, ?_⟩
      · change (P1.push (.add wAcc (f (Fin.last m))) ⟨hAcc1, hLast1⟩).wireFormalDeg
          ⟨P1.size, Nat.lt_succ_self P1.size⟩ ≤ d
        rw [P1.wireFormalDeg_push_add hAcc1 hLast1,
          ArithProgram.wireFormalDeg_of_extends hExt1 _ (hf (Fin.last m))]
        exact max_le hDeg1 (hdegF (Fin.last m))
      · change (P1.push (.add wAcc (f (Fin.last m))) ⟨hAcc1, hLast1⟩).evalWirePoly
          ⟨P1.size, Nat.lt_succ_self P1.size⟩ = _
        rw [P1.evalWirePoly_push_add hAcc1 hLast1, hEval1,
          ArithProgram.evalWirePoly_of_extends hExt1 _ (hf (Fin.last m)),
          Fin.sum_univ_castSucc, add_assoc]⟩

/-- Fold `m` multiplications of wires `f 0, ..., f (m - 1)` onto `acc` in `m` gates, adding at
most `m * d` to formal degree. -/
def pushFinMul {R : Type*} [CommSemiring R] {n : ℕ}
    (P : ArithProgram R n) (acc : ℕ) (hacc : acc < P.size)
    (d : ℕ) :
    (m : ℕ) → (f : Fin m → ℕ) → (hf : ∀ i : Fin m, f i < P.size) →
    (hdegF : ∀ i : Fin m, P.wireFormalDeg ⟨f i, hf i⟩ ≤ d) →
    { res : ArithProgram R n × ℕ //
      res.1.Extends P ∧
      res.1.size = P.size + m ∧
      ∃ hlt : res.2 < res.1.size,
        res.1.wireFormalDeg ⟨res.2, hlt⟩ ≤ P.wireFormalDeg ⟨acc, hacc⟩ + m * d ∧
        res.1.evalWirePoly ⟨res.2, hlt⟩ =
          P.evalWirePoly ⟨acc, hacc⟩ * ∏ i : Fin m, P.evalWirePoly ⟨f i, hf i⟩ }
  | 0, _, _, _ =>
    ⟨(P, acc), ⟨ArithProgram.Extends.refl P, rfl, hacc, by simp, by simp⟩⟩
  | m + 1, f, hf, hdegF =>
    let prev := pushFinMul P acc hacc d m
      (fun i => f i.castSucc) (fun i => hf i.castSucc) (fun i => hdegF i.castSucc)
    let P1 := prev.1.1
    let wAcc := prev.1.2
    have hExt1 : P1.Extends P := prev.2.1
    have hSize1 : P1.size = P.size + m := prev.2.2.1
    let hAcc1 : wAcc < P1.size := prev.2.2.2.choose
    have hDeg1 : P1.wireFormalDeg ⟨wAcc, hAcc1⟩ ≤ P.wireFormalDeg ⟨acc, hacc⟩ + m * d :=
      prev.2.2.2.choose_spec.1
    have hEval1 := prev.2.2.2.choose_spec.2
    have hLast1 : f (Fin.last m) < P1.size := lt_of_lt_of_le (hf (Fin.last m)) hExt1.le
    let P2 := P1.push (.mul wAcc (f (Fin.last m))) ⟨hAcc1, hLast1⟩
    ⟨(P2, P1.size), by
      have hExt2 : P2.Extends P1 := P1.extends_push (.mul wAcc (f (Fin.last m))) ⟨hAcc1, hLast1⟩
      refine ⟨hExt2.trans hExt1, by change P1.size + 1 = P.size + (m + 1); omega,
        Nat.lt_succ_self P1.size, ?_, ?_⟩
      · change (P1.push (.mul wAcc (f (Fin.last m))) ⟨hAcc1, hLast1⟩).wireFormalDeg
          ⟨P1.size, Nat.lt_succ_self P1.size⟩ ≤ _
        rw [P1.wireFormalDeg_push_mul hAcc1 hLast1,
          ArithProgram.wireFormalDeg_of_extends hExt1 _ (hf (Fin.last m))]
        have hL := hdegF (Fin.last m)
        calc P1.wireFormalDeg ⟨wAcc, hAcc1⟩ + P.wireFormalDeg ⟨f (Fin.last m), hf (Fin.last m)⟩
            ≤ (P.wireFormalDeg ⟨acc, hacc⟩ + m * d) + d := Nat.add_le_add hDeg1 hL
          _ = P.wireFormalDeg ⟨acc, hacc⟩ + (m + 1) * d := by ring
      · change (P1.push (.mul wAcc (f (Fin.last m))) ⟨hAcc1, hLast1⟩).evalWirePoly
          ⟨P1.size, Nat.lt_succ_self P1.size⟩ = _
        rw [P1.evalWirePoly_push_mul hAcc1 hLast1, hEval1,
          ArithProgram.evalWirePoly_of_extends hExt1 _ (hf (Fin.last m)),
          Fin.prod_univ_castSucc, mul_assoc]⟩

/-- Generic table builder: given a step function that computes a wire `w_k` for each `k < m`
adding at most `cost` gates and achieving formal degree `≤ degBound` and target polynomial `spec k`,
run it sequentially for `k = 0, ..., m - 1` in at most `m * cost` gates. -/
def pushFinTable {R : Type*} [CommSemiring R] {n : ℕ}
    (P0 : ArithProgram R n) (cost degBound : ℕ) :
    (m : ℕ) → (spec : Fin m → MvPolynomial (Fin n) R) →
    (step : (i : Fin m) → (P : ArithProgram R n) → P.Extends P0 →
      { res : ArithProgram R n × ℕ //
        res.1.Extends P ∧
        res.1.size ≤ P.size + cost ∧
        ∃ hlt : res.2 < res.1.size,
          res.1.wireFormalDeg ⟨res.2, hlt⟩ ≤ degBound ∧
          res.1.evalWirePoly ⟨res.2, hlt⟩ = spec i }) →
    { res : ArithProgram R n × (Fin m → ℕ) //
      res.1.Extends P0 ∧
      res.1.size ≤ P0.size + m * cost ∧
      ∀ i : Fin m, ∃ hlt : res.2 i < res.1.size,
        res.1.wireFormalDeg ⟨res.2 i, hlt⟩ ≤ degBound ∧
        res.1.evalWirePoly ⟨res.2 i, hlt⟩ = spec i }
  | 0, _, _ =>
    ⟨(P0, Fin.elim0), ⟨ArithProgram.Extends.refl P0, by simp, fun i => Fin.elim0 i⟩⟩
  | m + 1, spec, step =>
    let prev := pushFinTable P0 cost degBound m
      (fun i => spec i.castSucc) (fun i P hP => step i.castSucc P hP)
    let P1 := prev.1.1
    let tbl := prev.1.2
    have hExt1 : P1.Extends P0 := prev.2.1
    have hSize1 : P1.size ≤ P0.size + m * cost := prev.2.2.1
    have hTbl := prev.2.2.2
    let lastStep := step (Fin.last m) P1 hExt1
    let P2 := lastStep.1.1
    let wLast := lastStep.1.2
    have hExt2 : P2.Extends P1 := lastStep.2.1
    have hSize2 : P2.size ≤ P1.size + cost := lastStep.2.2.1
    ⟨(P2, Fin.snoc tbl wLast), by
      refine ⟨hExt2.trans hExt1, ?_, ?_⟩
      · calc P2.size ≤ P1.size + cost := hSize2
          _ ≤ (P0.size + m * cost) + cost := Nat.add_le_add_right hSize1 cost
          _ = P0.size + (m + 1) * cost := by ring
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simp only [Fin.snoc_last]
          exact lastStep.2.2.2
        · intro j
          simp only [Fin.snoc_castSucc]
          obtain ⟨hlt, hdeg, heval⟩ := hTbl j
          refine ⟨lt_of_lt_of_le hlt hExt2.le, ?_, ?_⟩
          · rw [ArithProgram.wireFormalDeg_of_extends hExt2 _ hlt]; exact hdeg
          · rw [ArithProgram.evalWirePoly_of_extends hExt2 _ hlt]; exact heval⟩

/-- Emit all `n` variable wires `X 0, ..., X (n - 1)` starting from the empty program. -/
def varBaseProgram (R : Type*) [CommSemiring R] (n : ℕ) : ArithProgram R n where
  size := n
  gates k := .var k
  wf _ := trivial

theorem evalWirePoly_varBaseProgram {R : Type*} [CommSemiring R] (n : ℕ) (k : Fin n) :
    (varBaseProgram R n).evalWirePoly k = MvPolynomial.X k :=
  ArithProgram.evalWirePoly_var (varBaseProgram R n) k rfl

theorem wireFormalDeg_varBaseProgram {R : Type*} [CommSemiring R] (n : ℕ) (k : Fin n) :
    (varBaseProgram R n).wireFormalDeg k = 1 :=
  ArithProgram.wireFormalDeg_var (varBaseProgram R n) k rfl

/-! ### Explicit `O(n² · 2ⁿ)` Arithmetic Circuit for the Permanent (via Ryser's Formula) -/

/-- Build a single Ryser summand `(-1)^(n + S.card) * ∏ i, ∑ j ∈ S, X_{i,j}` extending a base
program `P0` that contains `zeroW`, `oneW`, and all `n * n` variable wires. Uses at most
`n * n + n + 2` gates and has formal degree at most `n`. -/
noncomputable def pushRyserTerm {R : Type*} [CommRing R] (n : ℕ)
    (P0 : ArithProgram R (n * n))
    (zeroW oneW : ℕ) (hZero : zeroW < P0.size) (hOne : oneW < P0.size)
    (hZeroEval : P0.evalWirePoly ⟨zeroW, hZero⟩ = 0)
    (hOneEval : P0.evalWirePoly ⟨oneW, hOne⟩ = 1)
    (hZeroDeg : P0.wireFormalDeg ⟨zeroW, hZero⟩ = 0)
    (hOneDeg : P0.wireFormalDeg ⟨oneW, hOne⟩ = 0)
    (hVarLt : ∀ k : Fin (n * n), k.val < P0.size)
    (hVarEval : ∀ k : Fin (n * n), P0.evalWirePoly ⟨k.val, hVarLt k⟩ = MvPolynomial.X k)
    (hVarDeg : ∀ k : Fin (n * n), P0.wireFormalDeg ⟨k.val, hVarLt k⟩ = 1)
    (S : Finset (Fin n)) (P : ArithProgram R (n * n)) (hExtP : P.Extends P0) :
    { res : ArithProgram R (n * n) × ℕ //
      res.1.Extends P ∧
      res.1.size ≤ P.size + (n * n + n + 2) ∧
      ∃ hlt : res.2 < res.1.size,
        res.1.wireFormalDeg ⟨res.2, hlt⟩ ≤ n ∧
        res.1.evalWirePoly ⟨res.2, hlt⟩ =
          (-1 : MvPolynomial (Fin (n * n)) R) ^ n *
            ((-1 : MvPolynomial (Fin (n * n)) R) ^ S.card *
              ∏ i : Fin n, ∑ j ∈ S, genericMatrix R n i j) } :=
  let rows := pushFinTable P n 1 n
    (fun i => ∑ j ∈ S, genericMatrix R n i j)
    (fun i Pcur hExtCur =>
      let hExt0 : Pcur.Extends P0 := hExtCur.trans hExtP
      have hZ : zeroW < Pcur.size := lt_of_lt_of_le hZero hExt0.le
      have hZdeg : Pcur.wireFormalDeg ⟨zeroW, hZ⟩ ≤ 1 := by
        rw [ArithProgram.wireFormalDeg_of_extends hExt0 _ hZero, hZeroDeg]; omega
      let rowAdd := pushFinAdd Pcur zeroW hZ 1 hZdeg n
        (fun j => if j ∈ S then (finProdFinEquiv (i, j)).val else zeroW)
        (fun j => by
          split_ifs
          · exact lt_of_lt_of_le (hVarLt _) hExt0.le
          · exact hZ)
        (fun j => by
          split_ifs
          · rw [ArithProgram.wireFormalDeg_of_extends hExt0 _ (hVarLt _), hVarDeg]
          · exact hZdeg)
      ⟨rowAdd.1, by
        refine ⟨rowAdd.2.1, le_of_eq rowAdd.2.2.1, ?_⟩
        obtain ⟨hlt, hdeg, heval⟩ := rowAdd.2.2.2
        refine ⟨hlt, hdeg, ?_⟩
        rw [heval, ArithProgram.evalWirePoly_of_extends hExt0 _ hZero, hZeroEval, zero_add]
        have hterm : ∀ j : Fin n,
            Pcur.evalWirePoly ⟨if j ∈ S then (finProdFinEquiv (i, j)).val else zeroW, by
              split_ifs
              · exact lt_of_lt_of_le (hVarLt _) hExt0.le
              · exact hZ⟩ =
            if j ∈ S then genericMatrix R n i j else 0 := by
          intro j
          by_cases hj : j ∈ S
          · simp only [hj, ↓reduceIte]
            rw [ArithProgram.evalWirePoly_of_extends hExt0 _ (hVarLt _), hVarEval]
            rfl
          · simp only [hj, ↓reduceIte]
            rw [ArithProgram.evalWirePoly_of_extends hExt0 _ hZero, hZeroEval]
        rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.sum_filter]
        congr 1; ext j; simp⟩)
  let P1 := rows.1.1
  let rowW := rows.1.2
  have hExt1 : P1.Extends P := rows.2.1
  have hSize1 : P1.size ≤ P.size + n * n := rows.2.2.1
  have hRows := rows.2.2.2
  have hOne1 : oneW < P1.size := lt_of_lt_of_le hOne (hExt1.trans hExtP).le
  let prodRes := pushFinMul P1 oneW hOne1 1 n rowW
    (fun i => (hRows i).choose) (fun i => (hRows i).choose_spec.1)
  let P2 := prodRes.1.1
  let prodW := prodRes.1.2
  have hExt2 : P2.Extends P1 := prodRes.2.1
  have hSize2 : P2.size = P1.size + n := prodRes.2.2.1
  let hProd2 : prodW < P2.size := prodRes.2.2.2.choose
  have hProdDeg : P2.wireFormalDeg ⟨prodW, hProd2⟩ ≤ n := by
    have h : P2.wireFormalDeg ⟨prodW, hProd2⟩ ≤ P1.wireFormalDeg ⟨oneW, hOne1⟩ + n * 1 :=
      prodRes.2.2.2.choose_spec.1
    have h1 : P1.wireFormalDeg ⟨oneW, hOne1⟩ = 0 :=
      (ArithProgram.wireFormalDeg_of_extends (hExt1.trans hExtP) oneW hOne).trans hOneDeg
    omega
  have hProdEval : P2.evalWirePoly ⟨prodW, hProd2⟩ = ∏ i : Fin n, ∑ j ∈ S, genericMatrix R n i j := by
    have h : P2.evalWirePoly ⟨prodW, hProd2⟩ =
        P1.evalWirePoly ⟨oneW, hOne1⟩ *
          ∏ i : Fin n, P1.evalWirePoly ⟨rowW i, (hRows i).choose⟩ :=
      prodRes.2.2.2.choose_spec.2
    have h1 : P1.evalWirePoly ⟨oneW, hOne1⟩ = 1 :=
      (ArithProgram.evalWirePoly_of_extends (hExt1.trans hExtP) oneW hOne).trans hOneEval
    rw [h, h1, one_mul]
    apply Finset.prod_congr rfl
    intro i _
    exact (hRows i).choose_spec.2
  let cSign : R := (-1 : R) ^ n * (-1 : R) ^ S.card
  let P3 := P2.push (.const cSign) trivial
  let signW := P2.size
  have hExt3 : P3.Extends P2 := P2.extends_push (.const cSign) trivial
  have hSign3 : signW < P3.size := Nat.lt_succ_self P2.size
  have hProd3 : prodW < P3.size := lt_of_lt_of_le hProd2 hExt3.le
  let P4 := P3.push (.mul signW prodW) ⟨hSign3, hProd3⟩
  ⟨(P4, P3.size), by
    have hExt4 : P4.Extends P3 := P3.extends_push (.mul signW prodW) ⟨hSign3, hProd3⟩
    refine ⟨hExt4.trans (hExt3.trans (hExt2.trans hExt1)), ?_, Nat.lt_succ_self P3.size, ?_, ?_⟩
    · change (P2.size + 1) + 1 ≤ _; omega
    · change (P3.push (.mul signW prodW) ⟨hSign3, hProd3⟩).wireFormalDeg
        ⟨P3.size, Nat.lt_succ_self P3.size⟩ ≤ n
      rw [P3.wireFormalDeg_push_mul hSign3 hProd3,
        P2.wireFormalDeg_push_const cSign,
        ArithProgram.wireFormalDeg_of_extends hExt3 _ hProd2, zero_add]
      exact hProdDeg
    · change (P3.push (.mul signW prodW) ⟨hSign3, hProd3⟩).evalWirePoly
        ⟨P3.size, Nat.lt_succ_self P3.size⟩ = _
      rw [P3.evalWirePoly_push_mul hSign3 hProd3,
        P2.evalWirePoly_push_const cSign,
        ArithProgram.evalWirePoly_of_extends hExt3 _ hProd2, hProdEval]
      simp only [cSign, map_mul, map_pow, map_neg, map_one, mul_assoc]⟩

/-- **Explicit Arithmetic Circuit Upper Bound for the Permanent** (via Ryser's Formula):
Over any commutative ring `R`, the `n × n` permanent polynomial `permanentPoly R n` is computed
by a straight-line arithmetic circuit of size at most `(2 * n ^ 2 + 2 * n + 5) * 2 ^ n`
(i.e. `O(n² · 2ⁿ)`) and formal degree at most `n`. -/
theorem permanent_circuit_upper_bound {R : Type*} [CommRing R] (n : ℕ) :
    ∃ C : ArithCircuit R (n * n),
      C.evalPoly = permanentPoly R n ∧
      C.size ≤ (2 * n ^ 2 + 2 * n + 5) * 2 ^ n ∧
      C.formalDeg ≤ n := by
  let Pbase := varBaseProgram R (n * n)
  let P0a := Pbase.push (.const 0) trivial
  let P0 := P0a.push (.const 1) trivial
  let zeroW := n * n
  let oneW := n * n + 1
  have hP0size : P0.size = n * n + 2 := rfl
  have hExt0a : P0a.Extends Pbase := Pbase.extends_push (.const 0) trivial
  have hExt0 : P0.Extends P0a := P0a.extends_push (.const 1) trivial
  have hExt0base : P0.Extends Pbase := hExt0.trans hExt0a
  have hZero : zeroW < P0.size := by omega
  have hOne : oneW < P0.size := by omega
  have hZeroEval : P0.evalWirePoly ⟨zeroW, hZero⟩ = 0 :=
    (ArithProgram.evalWirePoly_of_extends hExt0 Pbase.size (Nat.lt_succ_self Pbase.size)).trans
      (by rw [Pbase.evalWirePoly_push_const 0, map_zero])
  have hOneEval : P0.evalWirePoly ⟨oneW, hOne⟩ = 1 :=
    (P0a.evalWirePoly_push_const 1).trans (map_one MvPolynomial.C)
  have hZeroDeg : P0.wireFormalDeg ⟨zeroW, hZero⟩ = 0 :=
    (ArithProgram.wireFormalDeg_of_extends hExt0 Pbase.size (Nat.lt_succ_self Pbase.size)).trans
      (Pbase.wireFormalDeg_push_const 0)
  have hOneDeg : P0.wireFormalDeg ⟨oneW, hOne⟩ = 0 :=
    P0a.wireFormalDeg_push_const 1
  have hVarLt : ∀ k : Fin (n * n), k.val < P0.size := fun k => lt_of_lt_of_le k.isLt hExt0base.le
  have hVarEval : ∀ k : Fin (n * n), P0.evalWirePoly ⟨k.val, hVarLt k⟩ = MvPolynomial.X k :=
    fun k => by
      rw [ArithProgram.evalWirePoly_of_extends hExt0base k.val k.isLt]
      exact evalWirePoly_varBaseProgram (n * n) k
  have hVarDeg : ∀ k : Fin (n * n), P0.wireFormalDeg ⟨k.val, hVarLt k⟩ = 1 :=
    fun k => by
      rw [ArithProgram.wireFormalDeg_of_extends hExt0base k.val k.isLt]
      exact wireFormalDeg_varBaseProgram (n * n) k
  let e : Finset (Fin n) ≃ Fin (2 ^ n) :=
    (Fintype.equivFin (Finset (Fin n))).trans
      (finCongr (by simp [Fintype.card_finset]))
  let terms := pushFinTable P0 (n * n + n + 2) n (2 ^ n)
    (fun idx => (-1 : MvPolynomial (Fin (n * n)) R) ^ n *
      ((-1 : MvPolynomial (Fin (n * n)) R) ^ (e.symm idx).card *
        ∏ i : Fin n, ∑ j ∈ e.symm idx, genericMatrix R n i j))
    (fun idx P hExtP =>
      pushRyserTerm n P0 zeroW oneW hZero hOne hZeroEval hOneEval hZeroDeg hOneDeg
        hVarLt hVarEval hVarDeg (e.symm idx) P hExtP)
  let P1 := terms.1.1
  let termW := terms.1.2
  have hExt1 : P1.Extends P0 := terms.2.1
  have hSize1 : P1.size ≤ P0.size + 2 ^ n * (n * n + n + 2) := terms.2.2.1
  have hTerms := terms.2.2.2
  have hZero1 : zeroW < P1.size := lt_of_lt_of_le hZero hExt1.le
  have hZeroDeg1 : P1.wireFormalDeg ⟨zeroW, hZero1⟩ ≤ n := by
    rw [ArithProgram.wireFormalDeg_of_extends hExt1 _ hZero, hZeroDeg]; omega
  let finalRes := pushFinAdd P1 zeroW hZero1 n hZeroDeg1 (2 ^ n) termW
    (fun idx => (hTerms idx).choose) (fun idx => (hTerms idx).choose_spec.1)
  let P2 := finalRes.1.1
  let outW := finalRes.1.2
  have hExt2 : P2.Extends P1 := finalRes.2.1
  have hSize2 : P2.size = P1.size + 2 ^ n := finalRes.2.2.1
  obtain ⟨hOutLt, hOutDeg, hOutEval⟩ := finalRes.2.2.2
  refine ⟨⟨P2, ⟨outW, hOutLt⟩⟩, ?_, ?_, hOutDeg⟩
  · change P2.evalWirePoly ⟨outW, hOutLt⟩ = permanentPoly R n
    rw [hOutEval, ArithProgram.evalWirePoly_of_extends hExt1 _ hZero, hZeroEval, zero_add]
    have hcongr : (∑ idx : Fin (2 ^ n), P1.evalWirePoly ⟨termW idx, (hTerms idx).choose⟩) =
        ∑ idx : Fin (2 ^ n), (-1 : MvPolynomial (Fin (n * n)) R) ^ n *
          ((-1 : MvPolynomial (Fin (n * n)) R) ^ (e.symm idx).card *
            ∏ i : Fin n, ∑ j ∈ e.symm idx, genericMatrix R n i j) :=
      Finset.sum_congr rfl (fun idx _ => (hTerms idx).choose_spec.2)
    have hsum :
        (∑ idx : Fin (2 ^ n), (-1 : MvPolynomial (Fin (n * n)) R) ^ n *
          ((-1 : MvPolynomial (Fin (n * n)) R) ^ (e.symm idx).card *
            ∏ i : Fin n, ∑ j ∈ e.symm idx, genericMatrix R n i j)) =
        ∑ S : Finset (Fin n), (-1 : MvPolynomial (Fin (n * n)) R) ^ n *
          ((-1 : MvPolynomial (Fin (n * n)) R) ^ S.card *
            ∏ i : Fin n, ∑ j ∈ S, genericMatrix R n i j) :=
      Equiv.sum_comp e.symm (fun S =>
        (-1 : MvPolynomial (Fin (n * n)) R) ^ n *
          ((-1 : MvPolynomial (Fin (n * n)) R) ^ S.card *
            ∏ i : Fin n, ∑ j ∈ S, genericMatrix R n i j))
    rw [hcongr, hsum, ← Finset.mul_sum]
    exact (ryser_formula (genericMatrix R n)).symm
  · change P2.size ≤ (2 * n ^ 2 + 2 * n + 5) * 2 ^ n
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hsq : n ^ 2 = n * n := sq n
    nlinarith

/-! ### `Permanent ∈ VNP` over Any Commutative Ring `R` -/

/-- Auxiliary polynomial `g_n(X, y)` witnessing `permanentPoly R ∈ VNP` via Ryser's formula:
`g_n(X, y) = (-1)^n * (∏ j, (1 - 2 * y_j)) * (∏ i, ∑ j, y_j * X_{i,j})`. -/
noncomputable def ryserVNPPoly (R : Type*) [CommRing R] (n : ℕ) :
    MvPolynomial (Fin (n * n + n)) R :=
  (-1 : MvPolynomial (Fin (n * n + n)) R) ^ n *
    (∏ j : Fin n,
      (1 + MvPolynomial.C (-2 : R) *
        MvPolynomial.X ⟨n * n + j.val, Nat.add_lt_add_left j.isLt (n * n)⟩)) *
    (∏ i : Fin n, ∑ j : Fin n,
      MvPolynomial.X ⟨n * n + j.val, Nat.add_lt_add_left j.isLt (n * n)⟩ *
      MvPolynomial.X ⟨(finProdFinEquiv (i, j)).val,
        Nat.lt_add_right n (finProdFinEquiv (i, j)).isLt⟩)

/-- Explicit `O(n²)` arithmetic circuit of formal degree `≤ 3 * n` computing `ryserVNPPoly R n`. -/
theorem ryserVNPPoly_circuit {R : Type*} [CommRing R] (n : ℕ) :
    ∃ C : ArithCircuit R (n * n + n),
      C.evalPoly = ryserVNPPoly R n ∧
      C.size ≤ 3 * n ^ 2 + 5 * n + 5 ∧
      C.formalDeg ≤ 3 * n := by
  let N := n * n + n
  let Pbase := varBaseProgram R N
  let P0a := Pbase.push (.const 0) trivial
  let P0b := P0a.push (.const 1) trivial
  let P0c := P0b.push (.const (-2 : R)) trivial
  let P0 := P0c.push (.const ((-1 : R) ^ n)) trivial
  let zeroW := N
  let oneW := N + 1
  let negTwoW := N + 2
  let signNW := N + 3
  have hP0size : P0.size = N + 4 := rfl
  have hExtA : P0a.Extends Pbase := Pbase.extends_push (.const 0) trivial
  have hExtB : P0b.Extends P0a := P0a.extends_push (.const 1) trivial
  have hExtC : P0c.Extends P0b := P0b.extends_push (.const (-2 : R)) trivial
  have hExtD : P0.Extends P0c := P0c.extends_push (.const ((-1 : R) ^ n)) trivial
  have hExt0base : P0.Extends Pbase := hExtD.trans (hExtC.trans (hExtB.trans hExtA))
  have hZero : zeroW < P0.size := by omega
  have hOne : oneW < P0.size := by omega
  have hNegTwo : negTwoW < P0.size := by omega
  have hSignN : signNW < P0.size := by omega
  have hZeroEval : P0.evalWirePoly ⟨zeroW, hZero⟩ = 0 :=
    (ArithProgram.evalWirePoly_of_extends (hExtD.trans (hExtC.trans hExtB)) Pbase.size
      (Nat.lt_succ_self Pbase.size)).trans (by rw [Pbase.evalWirePoly_push_const 0, map_zero])
  have hOneEval : P0.evalWirePoly ⟨oneW, hOne⟩ = 1 :=
    (ArithProgram.evalWirePoly_of_extends (hExtD.trans hExtC) P0a.size
      (Nat.lt_succ_self P0a.size)).trans (by rw [P0a.evalWirePoly_push_const 1, map_one])
  have hNegTwoEval : P0.evalWirePoly ⟨negTwoW, hNegTwo⟩ = MvPolynomial.C (-2 : R) :=
    (ArithProgram.evalWirePoly_of_extends hExtD P0b.size (Nat.lt_succ_self P0b.size)).trans
      (P0b.evalWirePoly_push_const (-2 : R))
  have hSignNEval : P0.evalWirePoly ⟨signNW, hSignN⟩ = (-1 : MvPolynomial (Fin N) R) ^ n :=
    (P0c.evalWirePoly_push_const ((-1 : R) ^ n)).trans (by rw [map_pow, map_neg, map_one])
  have hZeroDeg : P0.wireFormalDeg ⟨zeroW, hZero⟩ = 0 :=
    (ArithProgram.wireFormalDeg_of_extends (hExtD.trans (hExtC.trans hExtB)) Pbase.size
      (Nat.lt_succ_self Pbase.size)).trans (Pbase.wireFormalDeg_push_const 0)
  have hOneDeg : P0.wireFormalDeg ⟨oneW, hOne⟩ = 0 :=
    (ArithProgram.wireFormalDeg_of_extends (hExtD.trans hExtC) P0a.size
      (Nat.lt_succ_self P0a.size)).trans (P0a.wireFormalDeg_push_const 1)
  have hNegTwoDeg : P0.wireFormalDeg ⟨negTwoW, hNegTwo⟩ = 0 :=
    (ArithProgram.wireFormalDeg_of_extends hExtD P0b.size (Nat.lt_succ_self P0b.size)).trans
      (P0b.wireFormalDeg_push_const (-2 : R))
  have hSignNDeg : P0.wireFormalDeg ⟨signNW, hSignN⟩ = 0 :=
    P0c.wireFormalDeg_push_const ((-1 : R) ^ n)
  have hVarLt : ∀ k : Fin N, k.val < P0.size := fun k => lt_of_lt_of_le k.isLt hExt0base.le
  have hVarEval : ∀ k : Fin N, P0.evalWirePoly ⟨k.val, hVarLt k⟩ = MvPolynomial.X k := fun k => by
    rw [ArithProgram.evalWirePoly_of_extends hExt0base k.val k.isLt]
    exact evalWirePoly_varBaseProgram N k
  have hVarDeg : ∀ k : Fin N, P0.wireFormalDeg ⟨k.val, hVarLt k⟩ = 1 := fun k => by
    rw [ArithProgram.wireFormalDeg_of_extends hExt0base k.val k.isLt]
    exact wireFormalDeg_varBaseProgram N k
  -- Step 1: Compute `1 + C (-2) * y_j` for each `j : Fin n` (2 gates each)
  let yIdx : Fin n → Fin N := fun j => ⟨n * n + j.val, Nat.add_lt_add_left j.isLt (n * n)⟩
  let xIdx : Fin n → Fin n → Fin N := fun i j =>
    ⟨(finProdFinEquiv (i, j)).val, Nat.lt_add_right n (finProdFinEquiv (i, j)).isLt⟩
  let signFactors := pushFinTable P0 2 1 n
    (fun j => 1 + MvPolynomial.C (-2 : R) * MvPolynomial.X (yIdx j))
    (fun j P hExtP =>
      have hNT : negTwoW < P.size := lt_of_lt_of_le hNegTwo hExtP.le
      have hY : (yIdx j).val < P.size := lt_of_lt_of_le (hVarLt (yIdx j)) hExtP.le
      let Pa := P.push (.mul negTwoW (yIdx j).val) ⟨hNT, hY⟩
      have hExtPa : Pa.Extends P := P.extends_push (.mul negTwoW (yIdx j).val) ⟨hNT, hY⟩
      have hOneA : oneW < Pa.size := lt_of_lt_of_le hOne (hExtPa.trans hExtP).le
      let Pb := Pa.push (.add oneW P.size) ⟨hOneA, Nat.lt_succ_self P.size⟩
      have hExtPb : Pb.Extends Pa := Pa.extends_push (.add oneW P.size) ⟨hOneA, Nat.lt_succ_self P.size⟩
      ⟨(Pb, Pa.size), by
        refine ⟨hExtPb.trans hExtPa, by change (P.size + 1) + 1 ≤ P.size + 2; omega,
          Nat.lt_succ_self Pa.size, ?_, ?_⟩
        · change (Pa.push (.add oneW P.size) ⟨hOneA, Nat.lt_succ_self P.size⟩).wireFormalDeg
            ⟨Pa.size, Nat.lt_succ_self Pa.size⟩ ≤ 1
          rw [Pa.wireFormalDeg_push_add hOneA (Nat.lt_succ_self P.size),
            ArithProgram.wireFormalDeg_of_extends (hExtPa.trans hExtP) _ hOne, hOneDeg,
            P.wireFormalDeg_push_mul hNT hY,
            ArithProgram.wireFormalDeg_of_extends hExtP _ hNegTwo, hNegTwoDeg,
            ArithProgram.wireFormalDeg_of_extends hExtP _ (hVarLt (yIdx j)), hVarDeg]
          omega
        · change (Pa.push (.add oneW P.size) ⟨hOneA, Nat.lt_succ_self P.size⟩).evalWirePoly
            ⟨Pa.size, Nat.lt_succ_self Pa.size⟩ = _
          rw [Pa.evalWirePoly_push_add hOneA (Nat.lt_succ_self P.size),
            ArithProgram.evalWirePoly_of_extends (hExtPa.trans hExtP) _ hOne, hOneEval,
            P.evalWirePoly_push_mul hNT hY,
            ArithProgram.evalWirePoly_of_extends hExtP _ hNegTwo, hNegTwoEval,
            ArithProgram.evalWirePoly_of_extends hExtP _ (hVarLt (yIdx j)), hVarEval]⟩)
  let P1 := signFactors.1.1
  let sfW := signFactors.1.2
  have hExt1 : P1.Extends P0 := signFactors.2.1
  have hSize1 : P1.size ≤ P0.size + n * 2 := signFactors.2.2.1
  have hSF := signFactors.2.2.2
  -- Step 2: Multiply `(-1)^n` by `∏ j, (1 + C (-2) * y_j)` (`n` gates, formalDeg ≤ `n`)
  have hSignN1 : signNW < P1.size := lt_of_lt_of_le hSignN hExt1.le
  let signProd := pushFinMul P1 signNW hSignN1 1 n sfW
    (fun j => (hSF j).choose) (fun j => (hSF j).choose_spec.1)
  let P2 := signProd.1.1
  let spW := signProd.1.2
  have hExt2 : P2.Extends P1 := signProd.2.1
  have hSize2 : P2.size = P1.size + n := signProd.2.2.1
  let hSpLt : spW < P2.size := signProd.2.2.2.choose
  have hSpDeg : P2.wireFormalDeg ⟨spW, hSpLt⟩ ≤ n := by
    have h : P2.wireFormalDeg ⟨spW, hSpLt⟩ ≤ P1.wireFormalDeg ⟨signNW, hSignN1⟩ + n * 1 :=
      signProd.2.2.2.choose_spec.1
    have h1 : P1.wireFormalDeg ⟨signNW, hSignN1⟩ = 0 :=
      (ArithProgram.wireFormalDeg_of_extends hExt1 signNW hSignN).trans hSignNDeg
    omega
  have hSpEval : P2.evalWirePoly ⟨spW, hSpLt⟩ =
      (-1 : MvPolynomial (Fin N) R) ^ n *
        ∏ j : Fin n, (1 + MvPolynomial.C (-2 : R) * MvPolynomial.X (yIdx j)) := by
    have h : P2.evalWirePoly ⟨spW, hSpLt⟩ =
        P1.evalWirePoly ⟨signNW, hSignN1⟩ *
          ∏ j : Fin n, P1.evalWirePoly ⟨sfW j, (hSF j).choose⟩ :=
      signProd.2.2.2.choose_spec.2
    have h1 : P1.evalWirePoly ⟨signNW, hSignN1⟩ = (-1 : MvPolynomial (Fin N) R) ^ n :=
      (ArithProgram.evalWirePoly_of_extends hExt1 signNW hSignN).trans hSignNEval
    rw [h, h1]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    exact (hSF j).choose_spec.2
  -- Step 3: For each `i : Fin n`, compute `∑ j, y_j * X_{i,j}` (`2 * n` gates, formalDeg ≤ 2)
  let rowSums := pushFinTable P2 (2 * n) 2 n
    (fun i => ∑ j : Fin n, MvPolynomial.X (yIdx j) * MvPolynomial.X (xIdx i j))
    (fun i P hExtP =>
      have hExt0 : P.Extends P0 := hExtP.trans (hExt2.trans hExt1)
      let prods := pushFinTable P 1 2 n
        (fun j => MvPolynomial.X (yIdx j) * MvPolynomial.X (xIdx i j))
        (fun j Pcur hExtCur =>
          have hExtCur0 : Pcur.Extends P0 := hExtCur.trans hExt0
          have hY : (yIdx j).val < Pcur.size := lt_of_lt_of_le (hVarLt (yIdx j)) hExtCur0.le
          have hX : (xIdx i j).val < Pcur.size := lt_of_lt_of_le (hVarLt (xIdx i j)) hExtCur0.le
          let Pnext := Pcur.push (.mul (yIdx j).val (xIdx i j).val) ⟨hY, hX⟩
          ⟨(Pnext, Pcur.size), by
            refine ⟨Pcur.extends_push (.mul (yIdx j).val (xIdx i j).val) ⟨hY, hX⟩, le_rfl,
              Nat.lt_succ_self Pcur.size, ?_, ?_⟩
            · change (Pcur.push (.mul (yIdx j).val (xIdx i j).val) ⟨hY, hX⟩).wireFormalDeg
                ⟨Pcur.size, Nat.lt_succ_self Pcur.size⟩ ≤ 2
              rw [Pcur.wireFormalDeg_push_mul hY hX,
                ArithProgram.wireFormalDeg_of_extends hExtCur0 _ (hVarLt (yIdx j)), hVarDeg,
                ArithProgram.wireFormalDeg_of_extends hExtCur0 _ (hVarLt (xIdx i j)), hVarDeg]
            · change (Pcur.push (.mul (yIdx j).val (xIdx i j).val) ⟨hY, hX⟩).evalWirePoly
                ⟨Pcur.size, Nat.lt_succ_self Pcur.size⟩ = _
              rw [Pcur.evalWirePoly_push_mul hY hX,
                ArithProgram.evalWirePoly_of_extends hExtCur0 _ (hVarLt (yIdx j)), hVarEval,
                ArithProgram.evalWirePoly_of_extends hExtCur0 _ (hVarLt (xIdx i j)), hVarEval]⟩)
      let Pa := prods.1.1
      let prodW := prods.1.2
      have hExtPa : Pa.Extends P := prods.2.1
      have hSizePa : Pa.size ≤ P.size + n * 1 := prods.2.2.1
      have hProds := prods.2.2.2
      have hZ : zeroW < Pa.size := lt_of_lt_of_le hZero (hExtPa.trans hExt0).le
      have hZdeg : Pa.wireFormalDeg ⟨zeroW, hZ⟩ ≤ 2 := by
        rw [ArithProgram.wireFormalDeg_of_extends (hExtPa.trans hExt0) _ hZero, hZeroDeg]; omega
      let sumRes := pushFinAdd Pa zeroW hZ 2 hZdeg n prodW
        (fun j => (hProds j).choose) (fun j => (hProds j).choose_spec.1)
      ⟨sumRes.1, by
        refine ⟨sumRes.2.1.trans hExtPa, by rw [sumRes.2.2.1]; omega, ?_⟩
        obtain ⟨hlt, hdeg, heval⟩ := sumRes.2.2.2
        refine ⟨hlt, hdeg, ?_⟩
        rw [heval, ArithProgram.evalWirePoly_of_extends (hExtPa.trans hExt0) _ hZero, hZeroEval,
          zero_add]
        exact Finset.sum_congr rfl (fun j _ => (hProds j).choose_spec.2)⟩)
  let P3 := rowSums.1.1
  let rsW := rowSums.1.2
  have hExt3 : P3.Extends P2 := rowSums.2.1
  have hSize3 : P3.size ≤ P2.size + n * (2 * n) := rowSums.2.2.1
  have hRS := rowSums.2.2.2
  -- Step 4: Multiply all `n` row sums (`n` gates, formalDeg ≤ `2 * n`)
  have hOne3 : oneW < P3.size := lt_of_lt_of_le hOne (hExt3.trans (hExt2.trans hExt1)).le
  let rowProd := pushFinMul P3 oneW hOne3 2 n rsW
    (fun i => (hRS i).choose) (fun i => (hRS i).choose_spec.1)
  let P4 := rowProd.1.1
  let rpW := rowProd.1.2
  have hExt4 : P4.Extends P3 := rowProd.2.1
  have hSize4 : P4.size = P3.size + n := rowProd.2.2.1
  let hRpLt : rpW < P4.size := rowProd.2.2.2.choose
  have hRpDeg : P4.wireFormalDeg ⟨rpW, hRpLt⟩ ≤ 2 * n := by
    have h : P4.wireFormalDeg ⟨rpW, hRpLt⟩ ≤ P3.wireFormalDeg ⟨oneW, hOne3⟩ + n * 2 :=
      rowProd.2.2.2.choose_spec.1
    have h1 : P3.wireFormalDeg ⟨oneW, hOne3⟩ = 0 :=
      (ArithProgram.wireFormalDeg_of_extends (hExt3.trans (hExt2.trans hExt1)) oneW hOne).trans
        hOneDeg
    omega
  have hRpEval : P4.evalWirePoly ⟨rpW, hRpLt⟩ =
      ∏ i : Fin n, ∑ j : Fin n, MvPolynomial.X (yIdx j) * MvPolynomial.X (xIdx i j) := by
    have h : P4.evalWirePoly ⟨rpW, hRpLt⟩ =
        P3.evalWirePoly ⟨oneW, hOne3⟩ *
          ∏ i : Fin n, P3.evalWirePoly ⟨rsW i, (hRS i).choose⟩ :=
      rowProd.2.2.2.choose_spec.2
    have h1 : P3.evalWirePoly ⟨oneW, hOne3⟩ = 1 :=
      (ArithProgram.evalWirePoly_of_extends (hExt3.trans (hExt2.trans hExt1)) oneW hOne).trans
        hOneEval
    rw [h, h1, one_mul]
    apply Finset.prod_congr rfl
    intro i _
    exact (hRS i).choose_spec.2
  -- Step 5: Final multiplication `spW * rpW` (1 gate, formalDeg ≤ `3 * n`)
  have hSp4 : spW < P4.size := lt_of_lt_of_le hSpLt (hExt4.trans hExt3).le
  let P5 := P4.push (.mul spW rpW) ⟨hSp4, hRpLt⟩
  refine ⟨⟨P5, ⟨P4.size, Nat.lt_succ_self P4.size⟩⟩, ?_, ?_, ?_⟩
  · change (P4.push (.mul spW rpW) ⟨hSp4, hRpLt⟩).evalWirePoly
      ⟨P4.size, Nat.lt_succ_self P4.size⟩ = ryserVNPPoly R n
    rw [P4.evalWirePoly_push_mul hSp4 hRpLt,
      ArithProgram.evalWirePoly_of_extends (hExt4.trans hExt3) _ hSpLt, hSpEval, hRpEval]
    rfl
  · change P4.size + 1 ≤ 3 * n ^ 2 + 5 * n + 5
    have hN : N = n * n + n := rfl
    have hsq : n ^ 2 = n * n := sq n
    nlinarith
  · change (P4.push (.mul spW rpW) ⟨hSp4, hRpLt⟩).wireFormalDeg
      ⟨P4.size, Nat.lt_succ_self P4.size⟩ ≤ 3 * n
    rw [P4.wireFormalDeg_push_mul hSp4 hRpLt,
      ArithProgram.wireFormalDeg_of_extends (hExt4.trans hExt3) _ hSpLt]
    omega

/-- Substituting `y : Fin n → Bool` into `ryserVNPPoly R n` recovers the Ryser summand for the
subset `S = {j | y j = true}`. -/
theorem substBool_ryserVNPPoly {R : Type*} [CommRing R] (n : ℕ) (y : Fin n → Bool) :
    substBool (v := n * n) (m := n) y (ryserVNPPoly R n) =
      (-1 : MvPolynomial (Fin (n * n)) R) ^ n *
        ((-1 : MvPolynomial (Fin (n * n)) R) ^
          (Finset.univ.filter fun j : Fin n => y j = true).card *
          ∏ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => y j = true),
            genericMatrix R n i j) := by
  unfold ryserVNPPoly
  rw [map_mul, map_mul, map_pow, map_neg, map_one, map_prod, map_prod]
  have h1 :
      (∏ j : Fin n, substBool (v := n * n) (m := n) y
        (1 + MvPolynomial.C (-2 : R) *
          MvPolynomial.X ⟨n * n + j.val, Nat.add_lt_add_left j.isLt (n * n)⟩)) =
      (-1 : MvPolynomial (Fin (n * n)) R) ^
        (Finset.univ.filter fun j : Fin n => y j = true).card := by
    have hterm : ∀ j : Fin n,
        substBool (v := n * n) (m := n) y
          (1 + MvPolynomial.C (-2 : R) *
            MvPolynomial.X ⟨n * n + j.val, Nat.add_lt_add_left j.isLt (n * n)⟩) =
        if y j = true then (-1 : MvPolynomial (Fin (n * n)) R) else 1 := by
      intro j
      rw [map_add, map_one, map_mul, substBool_C, substBool_X_right]
      cases hy : y j
      · simp
      · simp only [↓reduceIte, mul_one]
        have h2 : MvPolynomial.C (-2 : R) = (-2 : MvPolynomial (Fin (n * n)) R) := by
          simp [map_neg, map_ofNat]
        rw [h2]; ring
    rw [Finset.prod_congr rfl (fun j _ => hterm j), Finset.prod_ite, Finset.prod_const,
      Finset.prod_const_one, mul_one]
  have h2 :
      (∏ i : Fin n, substBool (v := n * n) (m := n) y
        (∑ j : Fin n,
          MvPolynomial.X ⟨n * n + j.val, Nat.add_lt_add_left j.isLt (n * n)⟩ *
          MvPolynomial.X ⟨(finProdFinEquiv (i, j)).val,
            Nat.lt_add_right n (finProdFinEquiv (i, j)).isLt⟩)) =
      ∏ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => y j = true),
        genericMatrix R n i j := by
    apply Finset.prod_congr rfl
    intro i _
    rw [map_sum]
    have hterm : ∀ j : Fin n,
        substBool (v := n * n) (m := n) y
          (MvPolynomial.X ⟨n * n + j.val, Nat.add_lt_add_left j.isLt (n * n)⟩ *
           MvPolynomial.X ⟨(finProdFinEquiv (i, j)).val,
             Nat.lt_add_right n (finProdFinEquiv (i, j)).isLt⟩) =
        if y j = true then genericMatrix R n i j else 0 := by
      intro j
      rw [map_mul, substBool_X_right, substBool_X_left]
      cases hy : y j <;> simp [genericMatrix]
    rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.sum_filter]
  rw [h1, h2]
  simp only [mul_assoc]

/-- **Valiant (1979): Permanent is in `VNP`** over EVERY commutative ring `R`!
Witnessed via Ryser's `2^n`-term Boolean hypercube sum with `m(n) = n` auxiliary Boolean
variables and `O(n²)` inner circuit of formal degree `≤ 3 * n`. -/
theorem permanent_in_VNP (R : Type*) [CommRing R] :
    InVNP (permanentPoly R) := by
  refine ⟨fun n => n, 1, 1, fun n => by simp, ryserVNPPoly R, ?_, ?_⟩
  · refine ⟨13, 2, fun n => ?_⟩
    obtain ⟨C, hEval, hSize, hDeg⟩ := ryserVNPPoly_circuit (R := R) n
    refine ⟨C, hEval, ?_, ?_⟩
    · calc C.size ≤ 3 * n ^ 2 + 5 * n + 5 := hSize
        _ ≤ 13 * (n + 1) ^ 2 := by nlinarith
    · calc C.formalDeg ≤ 3 * n := hDeg
        _ ≤ 13 * (n + 1) ^ 2 := by nlinarith
  · intro n
    simp_rw [substBool_ryserVNPPoly]
    rw [← Finset.mul_sum]
    let eBool : (Fin n → Bool) ≃ Finset (Fin n) :=
      { toFun := fun y => Finset.univ.filter fun j => y j = true
        invFun := fun S j => decide (j ∈ S)
        left_inv := fun y => by ext j; simp
        right_inv := fun S => by ext j; simp }
    have hsum :
        (∑ y : Fin n → Bool,
          (-1 : MvPolynomial (Fin (n * n)) R) ^ (eBool y).card *
            ∏ i : Fin n, ∑ j ∈ eBool y, genericMatrix R n i j) =
        ∑ S : Finset (Fin n),
          (-1 : MvPolynomial (Fin (n * n)) R) ^ S.card *
            ∏ i : Fin n, ∑ j ∈ S, genericMatrix R n i j :=
      Equiv.sum_comp eBool (fun S =>
        (-1 : MvPolynomial (Fin (n * n)) R) ^ S.card *
          ∏ i : Fin n, ∑ j ∈ S, genericMatrix R n i j)
    change permanentPoly R n = (-1 : MvPolynomial (Fin (n * n)) R) ^ n *
      ∑ y : Fin n → Bool,
        (-1 : MvPolynomial (Fin (n * n)) R) ^ (eBool y).card *
          ∏ i : Fin n, ∑ j ∈ eBool y, genericMatrix R n i j
    rw [hsum]
    exact ryser_formula (genericMatrix R n)

/-!
## Section 5: Determinant is in `VP` (`determinant_in_VP`) via Bird's (2011) `O(n⁴)` Division-Free Recurrence
-/

/-- Bridge from Mathlib's `BirdDet.det_eq_birdDet` to the clean matrix recurrence
`BirdDet.Spec.birdDet`: for every matrix `M : Matrix (Fin n) (Fin n) R` over any commutative
ring `R`, `M.det = BirdDet.Spec.birdDet M`. -/
theorem matrix_det_eq_birdDetSpec {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    M.det = BirdDet.Spec.birdDet M := by
  let A : Array R := Array.ofFn fun k : Fin (n * n) => M k.divNat k.modNat
  have hA : A.size = n * n := Array.size_ofFn
  have hof : Matrix.ofArray A hA = M := Matrix.ofArray_ofFn M
  have hdet : M.det = BirdDet.birdDet n A := by
    rw [← hof]
    exact BirdDet.det_eq_birdDet A hA
  rw [hdet]
  -- Prove `sumFrom` matches `Finset.Ioi`
  have hsumFrom : ∀ (lo : ℕ) (f : ℕ → R),
      BirdDet.sumFrom n lo f = ∑ k ∈ Finset.Ico lo n, f k := by
    intro lo f
    induction lo using BirdDet.sumFrom_induct n with
    | step lo hlo ih =>
      rw [BirdDet.sumFrom_step n lo f hlo, ih, ← Finset.sum_eq_sum_Ico_succ_bot hlo f]
    | stop lo hlo =>
      rw [BirdDet.sumFrom_stop n lo f hlo, Finset.Ico_eq_empty hlo, Finset.sum_empty]
  have hsumIoi : ∀ (i : Fin n) (f : ℕ → R),
      BirdDet.sumFrom n (i.val + 1) f = ∑ k ∈ Finset.Ioi i, f k.val := by
    intro i f
    rw [hsumFrom]
    have h1 : Finset.Ico (i.val + 1) n = (Finset.range n).filter (i.val < ·) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
    rw [h1, Finset.sum_filter, ← Fin.sum_univ_eq_sum_range, ← Finset.sum_filter]
    congr 1
    ext k
    simp [Finset.mem_Ioi]
  have hget : ∀ (i j : Fin n), BirdDet.get n A i.val j.val = M i j := by
    intro i j
    rw [BirdDet.get_eq]
    have hlt : n * i.val + j.val < A.size := by
      rw [hA]
      calc n * i.val + j.val < n * i.val + n := Nat.add_lt_add_left j.isLt _
        _ = n * (i.val + 1) := by ring
        _ ≤ n * n := Nat.mul_le_mul_left n i.isLt
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some]
    simp only [A, Array.getElem_ofFn]
    have hdiv : (⟨n * i.val + j.val, by omega⟩ : Fin (n * n)).divNat = i := by
      ext
      change (n * i.val + j.val) / n = i.val
      rw [Nat.mul_add_div (lt_of_le_of_lt (Nat.zero_le _) j.isLt), Nat.div_eq_of_lt j.isLt, add_zero]
    have hmod : (⟨n * i.val + j.val, by omega⟩ : Fin (n * n)).modNat = j := by
      ext
      change (n * i.val + j.val) % n = j.val
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    rw [hdiv, hmod]
  have hiter : ∀ (t : ℕ) (i j : Fin n),
      ((BirdDet.stepEntry n A)^[t] (BirdDet.get n A)) i.val j.val =
        (BirdDet.Spec.stepEntry M)^[t] M i j := by
    intro t
    induction t with
    | zero => intro i j; exact hget i j
    | succ t ih =>
      intro i j
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        BirdDet.stepEntry_eq, BirdDet.Spec.stepEntry_eq, Matrix.of_apply,
        hsumIoi, hsumIoi, hget i j]
      congr 1
      · congr 1; congr 1
        exact Finset.sum_congr rfl (fun k _ => ih k k)
      · exact Finset.sum_congr rfl (fun k _ => by rw [ih i k, hget k j])
  cases n with
  | zero => rw [BirdDet.birdDet_zero, BirdDet.Spec.birdDetSpec_zero]
  | succ k =>
    rw [BirdDet.birdDet_succ, BirdDet.Spec.birdDetSpec_succ]
    congr 1
    exact hiter k 0 0

/-- Single matrix-step circuit gadget implementing `BirdDet.Spec.stepEntry (genericMatrix R n) M`
in at most `2 * n ^ 3 + 2 * n ^ 2 + n` arithmetic gates, increasing formal degree by at most `1`. -/
noncomputable def pushBirdStep {R : Type*} [CommRing R] (n : ℕ)
    (P0 : ArithProgram R (n * n))
    (zeroW negOneW : ℕ) (hZero : zeroW < P0.size) (hNegOne : negOneW < P0.size)
    (hZeroEval : P0.evalWirePoly ⟨zeroW, hZero⟩ = 0)
    (hNegOneEval : P0.evalWirePoly ⟨negOneW, hNegOne⟩ = -1)
    (hZeroDeg : P0.wireFormalDeg ⟨zeroW, hZero⟩ = 0)
    (hNegOneDeg : P0.wireFormalDeg ⟨negOneW, hNegOne⟩ = 0)
    (hVarLt : ∀ k : Fin (n * n), k.val < P0.size)
    (hVarEval : ∀ k : Fin (n * n), P0.evalWirePoly ⟨k.val, hVarLt k⟩ = MvPolynomial.X k)
    (hVarDeg : ∀ k : Fin (n * n), P0.wireFormalDeg ⟨k.val, hVarLt k⟩ = 1)
    (P : ArithProgram R (n * n)) (hExtP : P.Extends P0)
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (n * n)) R))
    (d : ℕ) (F : Fin n → Fin n → ℕ)
    (hFLt : ∀ i j : Fin n, F i j < P.size)
    (hFDeg : ∀ i j : Fin n, P.wireFormalDeg ⟨F i j, hFLt i j⟩ ≤ d)
    (hFEval : ∀ i j : Fin n, P.evalWirePoly ⟨F i j, hFLt i j⟩ = M i j) :
    { res : ArithProgram R (n * n) × (Fin n → Fin n → ℕ) //
      res.1.Extends P ∧
      res.1.size ≤ P.size + (2 * n ^ 3 + 2 * n ^ 2 + n) ∧
      ∀ i j : Fin n, ∃ hlt : res.2 i j < res.1.size,
        res.1.wireFormalDeg ⟨res.2 i j, hlt⟩ ≤ d + 1 ∧
        res.1.evalWirePoly ⟨res.2 i j, hlt⟩ =
          BirdDet.Spec.stepEntry (genericMatrix R n) M i j } :=
  -- Phase 1: For each `i : Fin n`, compute `diagNeg i = -(∑ r ∈ Ioi i, M r r)` (`n + 1` gates each)
  let diagNegRes := pushFinTable P (n + 1) d n
    (fun i => -(∑ r ∈ Finset.Ioi i, M r r))
    (fun i Pcur hExtCur =>
      have hExt0 : Pcur.Extends P0 := hExtCur.trans hExtP
      have hZ : zeroW < Pcur.size := lt_of_lt_of_le hZero hExt0.le
      have hZdeg : Pcur.wireFormalDeg ⟨zeroW, hZ⟩ ≤ d := by
        rw [ArithProgram.wireFormalDeg_of_extends hExt0 _ hZero, hZeroDeg]; omega
      let sumRes := pushFinAdd Pcur zeroW hZ d hZdeg n
        (fun r => if i < r then F r r else zeroW)
        (fun r => by
          split_ifs
          · exact lt_of_lt_of_le (hFLt r r) hExtCur.le
          · exact hZ)
        (fun r => by
          split_ifs
          · rw [ArithProgram.wireFormalDeg_of_extends hExtCur _ (hFLt r r)]; exact hFDeg r r
          · exact hZdeg)
      let Pa := sumRes.1.1
      let sumW := sumRes.1.2
      have hExtPa : Pa.Extends Pcur := sumRes.2.1
      have hSizePa : Pa.size = Pcur.size + n := sumRes.2.2.1
      let hSumLt : sumW < Pa.size := sumRes.2.2.2.choose
      have hSumDeg : Pa.wireFormalDeg ⟨sumW, hSumLt⟩ ≤ d := sumRes.2.2.2.choose_spec.1
      have hSumEval := sumRes.2.2.2.choose_spec.2
      have hNeg1A : negOneW < Pa.size := lt_of_lt_of_le hNegOne (hExtPa.trans hExt0).le
      let Pb := Pa.push (.mul negOneW sumW) ⟨hNeg1A, hSumLt⟩
      ⟨(Pb, Pa.size), by
        have hExtPb : Pb.Extends Pa := Pa.extends_push (.mul negOneW sumW) ⟨hNeg1A, hSumLt⟩
        refine ⟨hExtPb.trans hExtPa, by change Pa.size + 1 ≤ Pcur.size + (n + 1); omega,
          Nat.lt_succ_self Pa.size, ?_, ?_⟩
        · change (Pa.push (.mul negOneW sumW) ⟨hNeg1A, hSumLt⟩).wireFormalDeg
            ⟨Pa.size, Nat.lt_succ_self Pa.size⟩ ≤ d
          rw [Pa.wireFormalDeg_push_mul hNeg1A hSumLt,
            ArithProgram.wireFormalDeg_of_extends (hExtPa.trans hExt0) _ hNegOne, hNegOneDeg,
            zero_add]
          exact hSumDeg
        · change (Pa.push (.mul negOneW sumW) ⟨hNeg1A, hSumLt⟩).evalWirePoly
            ⟨Pa.size, Nat.lt_succ_self Pa.size⟩ = _
          rw [Pa.evalWirePoly_push_mul hNeg1A hSumLt,
            ArithProgram.evalWirePoly_of_extends (hExtPa.trans hExt0) _ hNegOne, hNegOneEval,
            hSumEval, ArithProgram.evalWirePoly_of_extends hExt0 _ hZero, hZeroEval, zero_add,
            neg_one_mul]
          congr 1
          have hterm : ∀ r : Fin n,
              Pcur.evalWirePoly ⟨if i < r then F r r else zeroW, by
                split_ifs
                · exact lt_of_lt_of_le (hFLt r r) hExtCur.le
                · exact hZ⟩ = if i < r then M r r else 0 := by
            intro r
            by_cases hr : i < r
            · simp only [hr, ↓reduceIte]
              rw [ArithProgram.evalWirePoly_of_extends hExtCur _ (hFLt r r), hFEval r r]
            · simp only [hr, ↓reduceIte]
              rw [ArithProgram.evalWirePoly_of_extends hExt0 _ hZero, hZeroEval]
          rw [Finset.sum_congr rfl (fun r _ => hterm r), ← Finset.sum_filter]
          congr 1; ext r; simp [Finset.mem_Ioi]⟩)
  let P1 := diagNegRes.1.1
  let dW := diagNegRes.1.2
  have hExt1 : P1.Extends P := diagNegRes.2.1
  have hSize1 : P1.size ≤ P.size + n * (n + 1) := diagNegRes.2.2.1
  have hD := diagNegRes.2.2.2
  -- Phase 2: For each `(i, j) : Fin n × Fin n` (indexed via `Fin (n * n)`), compute
  -- `diagNeg i * A i j + ∑ r ∈ Ioi i, M i r * A r j` (`2 * n + 1` gates each)
  let entriesRes := pushFinTable P1 (2 * n + 1) (d + 1) (n * n)
    (fun idx =>
      let ij := finProdFinEquiv.symm idx
      BirdDet.Spec.stepEntry (genericMatrix R n) M ij.1 ij.2)
    (fun idx Pcur hExtCur =>
      let ij := finProdFinEquiv.symm idx
      let i := ij.1
      let j := ij.2
      have hExtP' : Pcur.Extends P := hExtCur.trans hExt1
      have hExt0 : Pcur.Extends P0 := hExtP'.trans hExtP
      have hDi : dW i < Pcur.size := lt_of_lt_of_le (hD i).choose hExtCur.le
      have hAij : (finProdFinEquiv (i, j)).val < Pcur.size :=
        lt_of_lt_of_le (hVarLt (finProdFinEquiv (i, j))) hExt0.le
      -- First gate: `t0 = dW i * A i j`
      let Pa := Pcur.push (.mul (dW i) (finProdFinEquiv (i, j)).val) ⟨hDi, hAij⟩
      let t0W := Pcur.size
      have hExtPa : Pa.Extends Pcur :=
        Pcur.extends_push (.mul (dW i) (finProdFinEquiv (i, j)).val) ⟨hDi, hAij⟩
      have ht0Lt : t0W < Pa.size := Nat.lt_succ_self Pcur.size
      have ht0Deg : Pa.wireFormalDeg ⟨t0W, ht0Lt⟩ ≤ d + 1 := by
        change (Pcur.push (.mul (dW i) (finProdFinEquiv (i, j)).val) ⟨hDi, hAij⟩).wireFormalDeg
          ⟨Pcur.size, Nat.lt_succ_self Pcur.size⟩ ≤ d + 1
        rw [Pcur.wireFormalDeg_push_mul hDi hAij,
          ArithProgram.wireFormalDeg_of_extends hExtCur _ (hD i).choose,
          ArithProgram.wireFormalDeg_of_extends hExt0 _ (hVarLt _), hVarDeg]
        exact Nat.add_le_add_right (hD i).choose_spec.1 1
      have ht0Eval : Pa.evalWirePoly ⟨t0W, ht0Lt⟩ =
          (-(∑ r ∈ Finset.Ioi i, M r r)) * genericMatrix R n i j := by
        change (Pcur.push (.mul (dW i) (finProdFinEquiv (i, j)).val) ⟨hDi, hAij⟩).evalWirePoly
          ⟨Pcur.size, Nat.lt_succ_self Pcur.size⟩ = _
        rw [Pcur.evalWirePoly_push_mul hDi hAij,
          ArithProgram.evalWirePoly_of_extends hExtCur _ (hD i).choose,
          (hD i).choose_spec.2,
          ArithProgram.evalWirePoly_of_extends hExt0 _ (hVarLt _), hVarEval]
        rfl
      -- Next `n` gates: products `M i r * A r j` for `r : Fin n`
      let prods := pushFinTable Pa 1 (d + 1) n
        (fun r => M i r * genericMatrix R n r j)
        (fun r Pb hExtPb =>
          have hExtPbP : Pb.Extends P := hExtPb.trans (hExtPa.trans hExtP')
          have hExtPb0 : Pb.Extends P0 := hExtPbP.trans hExtP
          have hFir : F i r < Pb.size := lt_of_lt_of_le (hFLt i r) hExtPbP.le
          have hArj : (finProdFinEquiv (r, j)).val < Pb.size :=
            lt_of_lt_of_le (hVarLt (finProdFinEquiv (r, j))) hExtPb0.le
          let Pc := Pb.push (.mul (F i r) (finProdFinEquiv (r, j)).val) ⟨hFir, hArj⟩
          ⟨(Pc, Pb.size), by
            refine ⟨Pb.extends_push (.mul (F i r) (finProdFinEquiv (r, j)).val) ⟨hFir, hArj⟩,
              le_rfl, Nat.lt_succ_self Pb.size, ?_, ?_⟩
            · change (Pb.push (.mul (F i r) (finProdFinEquiv (r, j)).val) ⟨hFir, hArj⟩).wireFormalDeg
                ⟨Pb.size, Nat.lt_succ_self Pb.size⟩ ≤ d + 1
              rw [Pb.wireFormalDeg_push_mul hFir hArj,
                ArithProgram.wireFormalDeg_of_extends hExtPbP _ (hFLt i r),
                ArithProgram.wireFormalDeg_of_extends hExtPb0 _ (hVarLt _), hVarDeg]
              exact Nat.add_le_add_right (hFDeg i r) 1
            · change (Pb.push (.mul (F i r) (finProdFinEquiv (r, j)).val) ⟨hFir, hArj⟩).evalWirePoly
                ⟨Pb.size, Nat.lt_succ_self Pb.size⟩ = _
              rw [Pb.evalWirePoly_push_mul hFir hArj,
                ArithProgram.evalWirePoly_of_extends hExtPbP _ (hFLt i r), hFEval i r,
                ArithProgram.evalWirePoly_of_extends hExtPb0 _ (hVarLt _), hVarEval]
              rfl⟩)
      let Pb := prods.1.1
      let prodW := prods.1.2
      have hExtPb : Pb.Extends Pa := prods.2.1
      have hSizePb : Pb.size ≤ Pa.size + n * 1 := prods.2.2.1
      have hProds := prods.2.2.2
      have hExtPb0 : Pb.Extends P0 := hExtPb.trans (hExtPa.trans hExt0)
      have ht0B : t0W < Pb.size := lt_of_lt_of_le ht0Lt hExtPb.le
      have ht0DegB : Pb.wireFormalDeg ⟨t0W, ht0B⟩ ≤ d + 1 := by
        rw [ArithProgram.wireFormalDeg_of_extends hExtPb _ ht0Lt]; exact ht0Deg
      have hZB : zeroW < Pb.size := lt_of_lt_of_le hZero hExtPb0.le
      -- Final `n` gates: add `if i < r then prodW r else zeroW` onto `t0W`
      let sumRes := pushFinAdd Pb t0W ht0B (d + 1) ht0DegB n
        (fun r => if i < r then prodW r else zeroW)
        (fun r => by
          split_ifs
          · exact (hProds r).choose
          · exact hZB)
        (fun r => by
          split_ifs
          · exact (hProds r).choose_spec.1
          · rw [ArithProgram.wireFormalDeg_of_extends hExtPb0 _ hZero, hZeroDeg]; omega)
      ⟨sumRes.1, by
        refine ⟨sumRes.2.1.trans (hExtPb.trans hExtPa), ?_, ?_⟩
        · rw [sumRes.2.2.1]
          have hPaSize : Pa.size = Pcur.size + 1 := rfl
          omega
        · obtain ⟨hlt, hdeg, heval⟩ := sumRes.2.2.2
          refine ⟨hlt, hdeg, ?_⟩
          rw [heval, ArithProgram.evalWirePoly_of_extends hExtPb _ ht0Lt, ht0Eval,
            BirdDet.Spec.stepEntry_eq, Matrix.of_apply]
          congr 1
          have hterm : ∀ r : Fin n,
              Pb.evalWirePoly ⟨if i < r then prodW r else zeroW, by
                split_ifs
                · exact (hProds r).choose
                · exact hZB⟩ = if i < r then M i r * genericMatrix R n r j else 0 := by
            intro r
            by_cases hr : i < r
            · simp only [hr, ↓reduceIte]; exact (hProds r).choose_spec.2
            · simp only [hr, ↓reduceIte]
              rw [ArithProgram.evalWirePoly_of_extends hExtPb0 _ hZero, hZeroEval]
          rw [Finset.sum_congr rfl (fun r _ => hterm r), ← Finset.sum_filter]
          congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi]; rfl⟩)
  let P2 := entriesRes.1.1
  let eW := entriesRes.1.2
  have hExt2 : P2.Extends P1 := entriesRes.2.1
  have hSize2 : P2.size ≤ P1.size + (n * n) * (2 * n + 1) := entriesRes.2.2.1
  have hEntries := entriesRes.2.2.2
  ⟨(P2, fun i j => eW (finProdFinEquiv (i, j))), by
    refine ⟨hExt2.trans hExt1, ?_, ?_⟩
    · have h2 : n ^ 2 = n * n := sq n
      have h3 : n ^ 3 = n * n * n := by ring
      nlinarith
    · intro i j
      obtain ⟨hlt, hdeg, heval⟩ := hEntries (finProdFinEquiv (i, j))
      refine ⟨hlt, hdeg, ?_⟩
      simpa using heval⟩

/-- Iterate `t` steps of Bird's division-free determinant circuit, computing
`(BirdDet.Spec.stepEntry (genericMatrix R n))^[t] (genericMatrix R n)` with formal degree `≤ t + 1`
and at most `t * (2 * n ^ 3 + 2 * n ^ 2 + n)` additional gates. -/
noncomputable def pushBirdIter {R : Type*} [CommRing R] (n : ℕ)
    (P0 : ArithProgram R (n * n))
    (zeroW negOneW : ℕ) (hZero : zeroW < P0.size) (hNegOne : negOneW < P0.size)
    (hZeroEval : P0.evalWirePoly ⟨zeroW, hZero⟩ = 0)
    (hNegOneEval : P0.evalWirePoly ⟨negOneW, hNegOne⟩ = -1)
    (hZeroDeg : P0.wireFormalDeg ⟨zeroW, hZero⟩ = 0)
    (hNegOneDeg : P0.wireFormalDeg ⟨negOneW, hNegOne⟩ = 0)
    (hVarLt : ∀ k : Fin (n * n), k.val < P0.size)
    (hVarEval : ∀ k : Fin (n * n), P0.evalWirePoly ⟨k.val, hVarLt k⟩ = MvPolynomial.X k)
    (hVarDeg : ∀ k : Fin (n * n), P0.wireFormalDeg ⟨k.val, hVarLt k⟩ = 1) :
    (t : ℕ) →
    { res : ArithProgram R (n * n) × (Fin n → Fin n → ℕ) //
      res.1.Extends P0 ∧
      res.1.size ≤ P0.size + t * (2 * n ^ 3 + 2 * n ^ 2 + n) ∧
      ∀ i j : Fin n, ∃ hlt : res.2 i j < res.1.size,
        res.1.wireFormalDeg ⟨res.2 i j, hlt⟩ ≤ t + 1 ∧
        res.1.evalWirePoly ⟨res.2 i j, hlt⟩ =
          (BirdDet.Spec.stepEntry (genericMatrix R n))^[t] (genericMatrix R n) i j }
  | 0 =>
    ⟨(P0, fun i j => (finProdFinEquiv (i, j)).val), by
      refine ⟨ArithProgram.Extends.refl P0, by simp, fun i j => ?_⟩
      refine ⟨hVarLt (finProdFinEquiv (i, j)), ?_, ?_⟩
      · rw [hVarDeg]
      · rw [hVarEval]; rfl⟩
  | t + 1 =>
    let prev := pushBirdIter n P0 zeroW negOneW hZero hNegOne hZeroEval hNegOneEval
      hZeroDeg hNegOneDeg hVarLt hVarEval hVarDeg t
    let P1 := prev.1.1
    let F1 := prev.1.2
    have hExt1 : P1.Extends P0 := prev.2.1
    have hSize1 : P1.size ≤ P0.size + t * (2 * n ^ 3 + 2 * n ^ 2 + n) := prev.2.2.1
    have hF1 := prev.2.2.2
    let step := pushBirdStep n P0 zeroW negOneW hZero hNegOne hZeroEval hNegOneEval
      hZeroDeg hNegOneDeg hVarLt hVarEval hVarDeg P1 hExt1
      ((BirdDet.Spec.stepEntry (genericMatrix R n))^[t] (genericMatrix R n))
      (t + 1) F1
      (fun i j => (hF1 i j).choose)
      (fun i j => (hF1 i j).choose_spec.1)
      (fun i j => (hF1 i j).choose_spec.2)
    ⟨step.1, by
      refine ⟨step.2.1.trans hExt1, ?_, ?_⟩
      · calc step.1.1.size ≤ P1.size + (2 * n ^ 3 + 2 * n ^ 2 + n) := step.2.2.1
          _ ≤ (P0.size + t * (2 * n ^ 3 + 2 * n ^ 2 + n)) + (2 * n ^ 3 + 2 * n ^ 2 + n) :=
            Nat.add_le_add_right hSize1 _
          _ = P0.size + (t + 1) * (2 * n ^ 3 + 2 * n ^ 2 + n) := by ring
      · intro i j
        obtain ⟨hlt, hdeg, heval⟩ := step.2.2.2 i j
        refine ⟨hlt, hdeg, ?_⟩
        rw [heval, Function.iterate_succ_apply']⟩

/-- **Division-Free `O(n⁴)` Arithmetic Circuit Upper Bound for the Determinant** (via Bird 2011):
Over EVERY commutative ring `R`, `detPoly R n` is computed by a straight-line arithmetic circuit
of size at most `6 * (n + 1) ^ 4` and formal degree at most `n`. -/
theorem determinant_circuit_upper_bound {R : Type*} [CommRing R] (n : ℕ) :
    ∃ C : ArithCircuit R (n * n),
      C.evalPoly = detPoly R n ∧
      C.size ≤ 6 * (n + 1) ^ 4 ∧
      C.formalDeg ≤ n := by
  cases n with
  | zero =>
    let P := (ArithProgram.empty R 0).push (.const 1) trivial
    refine ⟨⟨P, ⟨0, Nat.lt_succ_self 0⟩⟩, ?_, by change 1 ≤ 6 * (0 + 1) ^ 4; omega, ?_⟩
    · exact ((ArithProgram.empty R 0).evalWirePoly_push_const 1).trans (by simp [detPoly])
    · exact le_of_eq ((ArithProgram.empty R 0).wireFormalDeg_push_const 1)
  | succ k =>
    let n := k + 1
    let Pbase := varBaseProgram R (n * n)
    let P0a := Pbase.push (.const 0) trivial
    let P0b := P0a.push (.const (-1 : R)) trivial
    let P0 := P0b.push (.const ((-1 : R) ^ k)) trivial
    let zeroW := n * n
    let negOneW := n * n + 1
    let signKW := n * n + 2
    have hP0size : P0.size = n * n + 3 := rfl
    have hExtA : P0a.Extends Pbase := Pbase.extends_push (.const 0) trivial
    have hExtB : P0b.Extends P0a := P0a.extends_push (.const (-1 : R)) trivial
    have hExtC : P0.Extends P0b := P0b.extends_push (.const ((-1 : R) ^ k)) trivial
    have hExt0base : P0.Extends Pbase := hExtC.trans (hExtB.trans hExtA)
    have hZero : zeroW < P0.size := by omega
    have hNegOne : negOneW < P0.size := by omega
    have hSignK : signKW < P0.size := by omega
    have hZeroEval : P0.evalWirePoly ⟨zeroW, hZero⟩ = 0 :=
      (ArithProgram.evalWirePoly_of_extends (hExtC.trans hExtB) Pbase.size
        (Nat.lt_succ_self Pbase.size)).trans (by rw [Pbase.evalWirePoly_push_const 0, map_zero])
    have hNegOneEval : P0.evalWirePoly ⟨negOneW, hNegOne⟩ = -1 :=
      (ArithProgram.evalWirePoly_of_extends hExtC P0a.size (Nat.lt_succ_self P0a.size)).trans
        (by rw [P0a.evalWirePoly_push_const (-1 : R), map_neg, map_one])
    have hSignKEval : P0.evalWirePoly ⟨signKW, hSignK⟩ = (-1 : MvPolynomial (Fin (n * n)) R) ^ k :=
      (P0b.evalWirePoly_push_const ((-1 : R) ^ k)).trans (by rw [map_pow, map_neg, map_one])
    have hZeroDeg : P0.wireFormalDeg ⟨zeroW, hZero⟩ = 0 :=
      (ArithProgram.wireFormalDeg_of_extends (hExtC.trans hExtB) Pbase.size
        (Nat.lt_succ_self Pbase.size)).trans (Pbase.wireFormalDeg_push_const 0)
    have hNegOneDeg : P0.wireFormalDeg ⟨negOneW, hNegOne⟩ = 0 :=
      (ArithProgram.wireFormalDeg_of_extends hExtC P0a.size (Nat.lt_succ_self P0a.size)).trans
        (P0a.wireFormalDeg_push_const (-1 : R))
    have hSignKDeg : P0.wireFormalDeg ⟨signKW, hSignK⟩ = 0 :=
      P0b.wireFormalDeg_push_const ((-1 : R) ^ k)
    have hVarLt : ∀ idx : Fin (n * n), idx.val < P0.size :=
      fun idx => lt_of_lt_of_le idx.isLt hExt0base.le
    have hVarEval : ∀ idx : Fin (n * n), P0.evalWirePoly ⟨idx.val, hVarLt idx⟩ = MvPolynomial.X idx :=
      fun idx => by
        rw [ArithProgram.evalWirePoly_of_extends hExt0base idx.val idx.isLt]
        exact evalWirePoly_varBaseProgram (n * n) idx
    have hVarDeg : ∀ idx : Fin (n * n), P0.wireFormalDeg ⟨idx.val, hVarLt idx⟩ = 1 :=
      fun idx => by
        rw [ArithProgram.wireFormalDeg_of_extends hExt0base idx.val idx.isLt]
        exact wireFormalDeg_varBaseProgram (n * n) idx
    let iter := pushBirdIter n P0 zeroW negOneW hZero hNegOne hZeroEval hNegOneEval
      hZeroDeg hNegOneDeg hVarLt hVarEval hVarDeg k
    let P1 := iter.1.1
    let Fk := iter.1.2
    have hExt1 : P1.Extends P0 := iter.2.1
    have hSize1 : P1.size ≤ P0.size + k * (2 * n ^ 3 + 2 * n ^ 2 + n) := iter.2.2.1
    obtain ⟨h00Lt, h00Deg, h00Eval⟩ := iter.2.2.2 0 0
    have hSignK1 : signKW < P1.size := lt_of_lt_of_le hSignK hExt1.le
    let P2 := P1.push (.mul signKW (Fk 0 0)) ⟨hSignK1, h00Lt⟩
    refine ⟨⟨P2, ⟨P1.size, Nat.lt_succ_self P1.size⟩⟩, ?_, ?_, ?_⟩
    · change (P1.push (.mul signKW (Fk 0 0)) ⟨hSignK1, h00Lt⟩).evalWirePoly
        ⟨P1.size, Nat.lt_succ_self P1.size⟩ = detPoly R n
      rw [P1.evalWirePoly_push_mul hSignK1 h00Lt,
        ArithProgram.evalWirePoly_of_extends hExt1 _ hSignK, hSignKEval, h00Eval,
        detPoly, matrix_det_eq_birdDetSpec, BirdDet.Spec.birdDetSpec_succ]
    · change P1.size + 1 ≤ 6 * (n + 1) ^ 4
      have hk_le : k ≤ n := Nat.le_succ k
      have h1 : k * (2 * n ^ 3 + 2 * n ^ 2 + n) ≤ n * (2 * n ^ 3 + 2 * n ^ 2 + n) :=
        Nat.mul_le_mul_right _ hk_le
      nlinarith [sq_nonneg n, sq_nonneg (n * n)]
    · change (P1.push (.mul signKW (Fk 0 0)) ⟨hSignK1, h00Lt⟩).wireFormalDeg
        ⟨P1.size, Nat.lt_succ_self P1.size⟩ ≤ n
      rw [P1.wireFormalDeg_push_mul hSignK1 h00Lt,
        ArithProgram.wireFormalDeg_of_extends hExt1 _ hSignK, hSignKDeg, zero_add]
      exact h00Deg

/-- **Determinant is in `VP`** over EVERY commutative ring `R`!
Unconditionally proved via Bird's (2011) division-free `O(n⁴)` straight-line arithmetic circuit
of formal degree `≤ n`. -/
theorem determinant_in_VP (R : Type*) [CommRing R] :
    InVP (detPoly R) := by
  refine ⟨6, 4, fun n => ?_⟩
  obtain ⟨C, hEval, hSize, hDeg⟩ := determinant_circuit_upper_bound (R := R) n
  refine ⟨C, hEval, hSize, ?_⟩
  calc C.formalDeg ≤ n := hDeg
    _ ≤ 6 * (n + 1) ^ 4 := by
      have h1 : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow 3 (n + 1) (Nat.succ_pos n)
      nlinarith

end ComplexityTheory.AlgebraicComplexity
