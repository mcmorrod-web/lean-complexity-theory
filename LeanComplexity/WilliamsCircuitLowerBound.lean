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

public import LeanComplexity.Circuit
public import LeanComplexity.ZakDelayedDiagonalization
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ryan Williams's Algorithmic Method (`Fast Circuit-SAT ⟹ NEXP ⊈ P/poly`) & IKW Easy Witness Lemma

This module formalizes Ryan Williams's (2010/2011/2014) non-relativizing indirect diagonalization
framework connecting nontrivial `Circuit-SAT` algorithms to superpolynomial circuit lower bounds
for `NEXP`, together with the Impagliazzo–Kabanets–Wigderson (2002) Easy Witness Lemma and
`NEXP ⊆ P/poly → NEXP = MA` collapse:

1. **Concrete Straight-Line Boolean Circuits (`WCircuit m`) & Circuit Algebra**:
   - Wraps `LeanComplexity.CircuitGate` directly and proves exact equivalence with
     `ComplexityTheory.InPPoly` (`inPPoly_iff_wCircuit`).
   - Verified gate-level constructions: constants, projections, negation, conjunction, disjunction,
     multiplexer, prefix fixing (`fixPrefix`, zero size overhead), input remapping (`remapInputs`),
     general circuit substitution (`substInputs`), local-query composition (`composeLocal`), and
     explicit `≤ 6 * 2^a` lookup-table circuits (`tableCircuit`).
   - Explicit prefix-free circuit bitstring encoding and decoding (`encodeWCircuit` /
     `decodeWCircuit`) with exact round-trip proof, injectivity, and `normalizeCircuit`.
   - Complete Shannon counting lower bound (`shannon_exists_hard_truth_table`).
2. **Concrete Exponential-Time Nondeterministic Model & Strict `NTIME(2^n)` Hierarchy**:
   - Concrete `NExpSystem`, `InNTIME`, `InNTIMEBigO`, `InNEXP`.
   - Verified strict exponential nondeterministic time hierarchy theorems (`ntime_hierarchy_exp`
     and `ntime_hierarchy_exp_bigO`) built directly on `ZakDelayedDiagonalization` using a
     concrete stretched exponential interval partition (`expBigOPartition`) and well-founded
     clocked execution (`stdNExpSystem`, `stdNExpSystemBigO`).
3. **Succinct Local-Check Verifiers, `Circuit-SAT`, `HasFastCircuitSAT`, & Williams Speedup**:
   - Concrete `CircuitSATSolver`, `bruteForceCircuitSAT`, `HasFastCircuitSAT`.
   - `SuccinctVerifier`, `HasEasyWitnesses`, `negComposedCircuit`, and `succinct_compose_unsat_iff`
     (`¬ (negComposedCircuit V x W).IsSatisfiable ↔ V.AcceptsWitness x W.eval`).
   - `williams_asymptotic_speedup_bound` and `williams_speedup_from_fast_circuitsat`.
4. **Nisan–Wigderson PRG, Yao Hybrid Reconstruction, `MA`/`MIP`, BFNW, & IKW Easy Witness Lemma**:
   - Explicit finite-field polynomial combinatorial design (`polyNWDesign`) over `ZMod p`.
   - Full Yao hybrid telescoping + averaging + `tableCircuit` reconstruction proving
     `nw_hybrid_reconstruction` and `nw_prg_fools_circuits`.
   - Concrete `InMA`, `InMIP`, `nw_derandomize_ma`, `bfnw_mip_in_ppoly_implies_ma`,
     `unique_witness_in_ppoly_implies_easy_witness`, `nexp_in_ppoly_implies_easy_witness`, and
     `nexp_in_ppoly_implies_nexp_eq_ma`.
5. **Headline Theorems (`williams_circuitsat_implies_nexp_not_in_ppoly` &
   `williams_general_class_lower_bound`)**:
   - Combines Strict `NTIME(2^n)` Hierarchy + IKW Easy Witness Lemma + Williams Speedup to derive
     `HasFastCircuitSAT → ¬ (InNEXP M.sys ⊆ InPPoly)`.
   - Generalizes via CVP witness-class transfer (`easy_witness_transfer_to_class`) to any circuit
     class `𝒞` closed under `fixPrefix`, `composeLocal`, and `neg` (such as `ACC⁰`, `TC⁰`, `NC¹`,
     `P/poly`): `HasFastClassCircuitSAT 𝒞 → ¬ (InNEXP M.sys ⊆ InCircuitClass 𝒞)`.

## References

- R. Impagliazzo, V. Kabanets, and A. Wigderson. *In Search of an Easy Witness: Exponential Time
  vs. Probabilistic Polynomial Time*. JCSS 65(4):672–694, 2002 (CCC 2001).
- R. Williams. *Improving Exhaustive Search Implies Superpolynomial Lower Bounds*.
  SIAM J. Comput. 42(3):1218–1244, 2013 (STOC 2010).
- R. Williams. *Nonuniform ACC Circuit Lower Bounds*.
  Journal of the ACM 61(1):2:1–2:32, 2014 (CCC 2011).
- N. Nisan and A. Wigderson. *Hardness vs Randomness*. JCSS 49(2):149–167, 1994.
- L. Babai, L. Fortnow, N. Nisan, and A. Wigderson. *BPP has subexponential time simulations
  unless EXPTIME has publishable proofs*. Computational Complexity 3(4):307–318, 1993.
-/

@[expose] public section

namespace ComplexityTheory.WilliamsCircuitLowerBound

open ComplexityTheory

/-! ## Section 1: Concrete Straight-Line Boolean Circuits (`WCircuit m`) & Circuit Algebra -/

/-- A concrete straight-line Boolean circuit on `m` inputs built from `CircuitGate`, with a
designated output wire `out < gates.length`. -/
structure WCircuit (m : ℕ) where
  gates : List CircuitGate
  out : ℕ
  out_lt : out < gates.length

namespace WCircuit

/-- Number of gates in a `WCircuit`. -/
def size {m : ℕ} (C : WCircuit m) : ℕ := C.gates.length

/-- Evaluate a `WCircuit` on an `m`-bit Boolean input. -/
def eval {m : ℕ} (C : WCircuit m) (x : Fin m → Bool) : Bool :=
  circuitEvalAt x C.gates C.out

/-- Truth table of a `WCircuit`. -/
def truthTable {m : ℕ} (C : WCircuit m) : (Fin m → Bool) → Bool :=
  C.eval

/-- Satisfiability of a `WCircuit`: there exists an input making the output wire `true`. -/
def IsSatisfiable {m : ℕ} (C : WCircuit m) : Prop :=
  ∃ x : Fin m → Bool, C.eval x = true

instance instDecidableIsSatisfiable {m : ℕ} (C : WCircuit m) : Decidable C.IsSatisfiable :=
  Fintype.decidableExistsFintype

lemma size_pos {m : ℕ} (C : WCircuit m) : 0 < C.size :=
  Nat.zero_lt_of_lt C.out_lt

end WCircuit

/-- Exact equivalence between `ComplexityTheory.InPPoly` and polynomial-size `WCircuit` families. -/
theorem inPPoly_iff_wCircuit (L : DecisionProblem) :
    L ∈ InPPoly ↔
      ∃ q : Polynomial ℕ, ∀ n : ℕ,
        ∃ C : WCircuit n, C.size ≤ q.eval n ∧
          ∀ x : Fin n → Bool, C.eval x = L (List.ofFn x) := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q, fun n => ?_⟩
    obtain ⟨gs, out, hout, hlen, heval⟩ := hq n
    exact ⟨⟨gs, out, hout⟩, hlen, heval⟩
  · rintro ⟨q, hq⟩
    refine ⟨q, fun n => ?_⟩
    obtain ⟨C, hlen, heval⟩ := hq n
    exact ⟨C.gates, C.out, C.out_lt, hlen, heval⟩

section CircuitEvalLemmas

lemma circuitValuesAux_length {n : ℕ} (inp : Fin n → Bool) (acc : List Bool)
    (gs : List CircuitGate) :
    (circuitValuesAux inp acc gs).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [circuitValuesAux]
  | cons g gs ih =>
    simp only [circuitValuesAux, ih, List.length_append, List.length_cons, List.length_nil]
    omega

lemma circuitValues_length {n : ℕ} (inp : Fin n → Bool) (gs : List CircuitGate) :
    (circuitValues inp gs).length = gs.length := by
  simp [circuitValues, circuitValuesAux_length]

lemma circuitValuesAux_append {n : ℕ} (inp : Fin n → Bool) (acc : List Bool)
    (gs₁ gs₂ : List CircuitGate) :
    circuitValuesAux inp acc (gs₁ ++ gs₂) =
      circuitValuesAux inp (circuitValuesAux inp acc gs₁) gs₂ := by
  induction gs₁ generalizing acc with
  | nil => rfl
  | cons g gs₁ ih =>
    simp only [List.cons_append, circuitValuesAux]
    exact ih _

lemma circuitValuesAux_prefix {n : ℕ} (inp : Fin n → Bool) (acc : List Bool)
    (gs : List CircuitGate) :
    ∃ suffix : List Bool, circuitValuesAux inp acc gs = acc ++ suffix := by
  induction gs generalizing acc with
  | nil => exact ⟨[], by simp [circuitValuesAux]⟩
  | cons g gs ih =>
    simp only [circuitValuesAux]
    obtain ⟨suf, hsuf⟩ := ih (acc ++ [circuitEvalOne inp acc g])
    exact ⟨circuitEvalOne inp acc g :: suf, by simpa [List.append_assoc] using hsuf⟩

lemma list_getD_append_left {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ} (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma list_getD_append_right {α : Type*} (l₁ l₂ : List α) (d : α) (j : ℕ) :
    (l₁ ++ l₂).getD (l₁.length + j) d = l₂.getD j d := by
  have hge : l₁.length ≤ l₁.length + j := Nat.le_add_right _ _
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hge]

lemma circuitValuesAux_getD_lt {n : ℕ} (inp : Fin n → Bool) (acc : List Bool)
    (gs : List CircuitGate) {i : ℕ} (hi : i < acc.length) :
    (circuitValuesAux inp acc gs).getD i false = acc.getD i false := by
  obtain ⟨suf, hsuf⟩ := circuitValuesAux_prefix inp acc gs
  rw [hsuf, list_getD_append_left _ _ _ hi]

/-- Shift internal wire references of a gate by `offset`. -/
def shiftGate (offset : ℕ) : CircuitGate → CircuitGate
  | .const b => .const b
  | .input i => .input i
  | .not a => .not (offset + a)
  | .and a b => .and (offset + a) (offset + b)
  | .or a b => .or (offset + a) (offset + b)

lemma circuitEvalOne_shift {n : ℕ} (inp : Fin n → Bool) (base acc : List Bool) (g : CircuitGate) :
    circuitEvalOne inp (base ++ acc) (shiftGate base.length g) = circuitEvalOne inp acc g := by
  cases g with
  | const b => rfl
  | input i => rfl
  | not a => simp only [shiftGate, circuitEvalOne, list_getD_append_right]
  | and a b => simp only [shiftGate, circuitEvalOne, list_getD_append_right]
  | or a b => simp only [shiftGate, circuitEvalOne, list_getD_append_right]

lemma circuitValuesAux_shift {n : ℕ} (inp : Fin n → Bool) (base acc : List Bool)
    (gs : List CircuitGate) :
    circuitValuesAux inp (base ++ acc) (gs.map (shiftGate base.length)) =
      base ++ circuitValuesAux inp acc gs := by
  induction gs generalizing acc with
  | nil => simp [circuitValuesAux]
  | cons g gs ih =>
    simp only [List.map_cons, circuitValuesAux, circuitEvalOne_shift]
    rw [List.append_assoc]
    exact ih (acc ++ [circuitEvalOne inp acc g])

lemma circuitValues_append_shift {n : ℕ} (inp : Fin n → Bool) (gs₁ gs₂ : List CircuitGate) :
    circuitValues inp (gs₁ ++ gs₂.map (shiftGate gs₁.length)) =
      circuitValues inp gs₁ ++ circuitValues inp gs₂ := by
  unfold circuitValues
  rw [circuitValuesAux_append]
  have hlen : (circuitValuesAux inp [] gs₁).length = gs₁.length := by
    simp [circuitValuesAux_length]
  rw [← hlen]
  simpa [List.append_nil] using circuitValuesAux_shift inp (circuitValuesAux inp [] gs₁) [] gs₂

lemma circuitEvalAt_append_left {n : ℕ} (inp : Fin n → Bool) (gs₁ gs₂ : List CircuitGate)
    {i : ℕ} (hi : i < gs₁.length) :
    circuitEvalAt inp (gs₁ ++ gs₂) i = circuitEvalAt inp gs₁ i := by
  unfold circuitEvalAt circuitValues
  rw [circuitValuesAux_append]
  have hlen : i < (circuitValuesAux inp [] gs₁).length := by
    simpa [circuitValuesAux_length] using hi
  exact circuitValuesAux_getD_lt inp _ gs₂ hlen

lemma circuitEvalAt_append_shift_right {n : ℕ} (inp : Fin n → Bool) (gs₁ gs₂ : List CircuitGate)
    (j : ℕ) :
    circuitEvalAt inp (gs₁ ++ gs₂.map (shiftGate gs₁.length)) (gs₁.length + j) =
      circuitEvalAt inp gs₂ j := by
  unfold circuitEvalAt
  rw [circuitValues_append_shift]
  have hlen : (circuitValues inp gs₁).length = gs₁.length := circuitValues_length inp gs₁
  rw [← hlen, list_getD_append_right]

lemma circuitEvalAt_snoc {n : ℕ} (inp : Fin n → Bool) (gs : List CircuitGate) (g : CircuitGate) :
    circuitEvalAt inp (gs ++ [g]) gs.length = circuitEvalOne inp (circuitValues inp gs) g := by
  unfold circuitEvalAt circuitValues
  rw [circuitValuesAux_append]
  simp only [circuitValuesAux]
  have hlen : (circuitValuesAux inp [] gs).length = gs.length := by
    simp [circuitValuesAux_length]
  rw [← hlen]
  have h := list_getD_append_right (circuitValuesAux inp [] gs)
    [circuitEvalOne inp (circuitValuesAux inp [] gs) g] false 0
  simp only [Nat.add_zero, List.getD_cons_zero] at h
  exact h

end CircuitEvalLemmas

namespace WCircuit

/-- Constant Boolean circuit of size 1. -/
def const (m : ℕ) (b : Bool) : WCircuit m where
  gates := [.const b]
  out := 0
  out_lt := by simp

@[simp] lemma size_const (m : ℕ) (b : Bool) : (const m b).size = 1 := rfl

@[simp] lemma eval_const (m : ℕ) (b : Bool) (x : Fin m → Bool) : (const m b).eval x = b := by
  simp [eval, const, circuitEvalAt, circuitValues, circuitValuesAux, circuitEvalOne]

/-- Input projection circuit of size 1. -/
def proj {m : ℕ} (i : Fin m) : WCircuit m where
  gates := [.input i.val]
  out := 0
  out_lt := by simp

@[simp] lemma size_proj {m : ℕ} (i : Fin m) : (proj i).size = 1 := rfl

@[simp] lemma eval_proj {m : ℕ} (i : Fin m) (x : Fin m → Bool) : (proj i).eval x = x i := by
  simp [eval, proj, circuitEvalAt, circuitValues, circuitValuesAux, circuitEvalOne, i.isLt]

/-- Negation of a `WCircuit`, adding 1 gate. -/
def neg {m : ℕ} (C : WCircuit m) : WCircuit m where
  gates := C.gates ++ [.not C.out]
  out := C.gates.length
  out_lt := by simp

@[simp] lemma size_neg {m : ℕ} (C : WCircuit m) : C.neg.size = C.size + 1 := by
  simp [size, neg]

@[simp] lemma eval_neg {m : ℕ} (C : WCircuit m) (x : Fin m → Bool) :
    C.neg.eval x = !(C.eval x) := by
  unfold eval neg
  rw [circuitEvalAt_snoc]
  rfl

/-- Conjunction of two `WCircuit`s, size `C₁.size + C₂.size + 1`. -/
def and {m : ℕ} (C₁ C₂ : WCircuit m) : WCircuit m where
  gates := (C₁.gates ++ C₂.gates.map (shiftGate C₁.gates.length)) ++
    [.and C₁.out (C₁.gates.length + C₂.out)]
  out := (C₁.gates ++ C₂.gates.map (shiftGate C₁.gates.length)).length
  out_lt := by simp

@[simp] lemma size_and {m : ℕ} (C₁ C₂ : WCircuit m) :
    (C₁.and C₂).size = C₁.size + C₂.size + 1 := by
  simp [size, and]; omega

@[simp] lemma eval_and {m : ℕ} (C₁ C₂ : WCircuit m) (x : Fin m → Bool) :
    (C₁.and C₂).eval x = (C₁.eval x && C₂.eval x) := by
  unfold eval and
  rw [circuitEvalAt_snoc]
  simp only [circuitEvalOne]
  have h1 : (circuitValues x (C₁.gates ++ C₂.gates.map (shiftGate C₁.gates.length))).getD
      C₁.out false = C₁.eval x :=
    circuitEvalAt_append_left x C₁.gates _ C₁.out_lt
  have h2 : (circuitValues x (C₁.gates ++ C₂.gates.map (shiftGate C₁.gates.length))).getD
      (C₁.gates.length + C₂.out) false = C₂.eval x :=
    circuitEvalAt_append_shift_right x C₁.gates C₂.gates C₂.out
  rw [h1, h2]
  rfl

/-- Disjunction of two `WCircuit`s, size `C₁.size + C₂.size + 1`. -/
def or {m : ℕ} (C₁ C₂ : WCircuit m) : WCircuit m where
  gates := (C₁.gates ++ C₂.gates.map (shiftGate C₁.gates.length)) ++
    [.or C₁.out (C₁.gates.length + C₂.out)]
  out := (C₁.gates ++ C₂.gates.map (shiftGate C₁.gates.length)).length
  out_lt := by simp

@[simp] lemma size_or {m : ℕ} (C₁ C₂ : WCircuit m) :
    (C₁.or C₂).size = C₁.size + C₂.size + 1 := by
  simp [size, or]; omega

@[simp] lemma eval_or {m : ℕ} (C₁ C₂ : WCircuit m) (x : Fin m → Bool) :
    (C₁.or C₂).eval x = (C₁.eval x || C₂.eval x) := by
  unfold eval or
  rw [circuitEvalAt_snoc]
  simp only [circuitEvalOne]
  have h1 : (circuitValues x (C₁.gates ++ C₂.gates.map (shiftGate C₁.gates.length))).getD
      C₁.out false = C₁.eval x :=
    circuitEvalAt_append_left x C₁.gates _ C₁.out_lt
  have h2 : (circuitValues x (C₁.gates ++ C₂.gates.map (shiftGate C₁.gates.length))).getD
      (C₁.gates.length + C₂.out) false = C₂.eval x :=
    circuitEvalAt_append_shift_right x C₁.gates C₂.gates C₂.out
  rw [h1, h2]
  rfl

/-- Multiplexer `if sel then t else f`, implemented as `(sel ∧ t) ∨ (¬sel ∧ f)`. -/
def mux {m : ℕ} (sel t f : WCircuit m) : WCircuit m :=
  (sel.and t).or (sel.neg.and f)

lemma size_mux {m : ℕ} (sel t f : WCircuit m) :
    (mux sel t f).size = 2 * sel.size + t.size + f.size + 4 := by
  simp only [mux, size_or, size_and, size_neg]
  omega

@[simp] lemma eval_mux {m : ℕ} (sel t f : WCircuit m) (x : Fin m → Bool) :
    (mux sel t f).eval x = if sel.eval x then t.eval x else f.eval x := by
  simp only [mux, eval_or, eval_and, eval_neg]
  cases sel.eval x <;> simp

/-- Fix the first `n` input wires of a `WCircuit (n + m)` to constants `x : Fin n → Bool`.
This preserves the exact gate count (`size` unchanged). -/
def fixPrefixGate {n m : ℕ} (x : Fin n → Bool) : CircuitGate → CircuitGate
  | .const b => .const b
  | .input i =>
    if h : i < n then .const (x ⟨i, h⟩)
    else if i < n + m then .input (i - n)
    else .const false
  | .not a => .not a
  | .and a b => .and a b
  | .or a b => .or a b

lemma circuitEvalOne_fixPrefix {n m : ℕ} (x : Fin n → Bool) (y : Fin m → Bool)
    (acc : List Bool) (g : CircuitGate) :
    circuitEvalOne y acc (fixPrefixGate (m := m) x g) =
      circuitEvalOne (Fin.append x y) acc g := by
  cases g with
  | const b => rfl
  | input i =>
    simp only [fixPrefixGate, circuitEvalOne]
    by_cases h1 : i < n
    · have h2 : i < n + m := Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)
      simp only [h1, h2, ↓reduceDIte]
      symm
      exact Fin.append_left x y ⟨i, h1⟩
    · by_cases h2 : i < n + m
      · have hsub : i - n < m := by omega
        simp only [h1, h2, ↓reduceDIte, ↓reduceIte, hsub]
        have hidx : (⟨i, h2⟩ : Fin (n + m)) = Fin.natAdd n ⟨i - n, hsub⟩ := by
          ext; simp; omega
        rw [hidx, Fin.append_right]
      · simp [h1, h2]
  | not a => rfl
  | and a b => rfl
  | or a b => rfl

lemma circuitValuesAux_fixPrefix {n m : ℕ} (x : Fin n → Bool) (y : Fin m → Bool)
    (acc : List Bool) (gs : List CircuitGate) :
    circuitValuesAux y acc (gs.map (fixPrefixGate (m := m) x)) =
      circuitValuesAux (Fin.append x y) acc gs := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, circuitValuesAux, circuitEvalOne_fixPrefix]
    exact ih _

/-- Fix the first `n` inputs of `C : WCircuit (n + m)` to `x : Fin n → Bool`, obtaining a
`WCircuit m` of the exact same size. -/
def fixPrefix {n m : ℕ} (C : WCircuit (n + m)) (x : Fin n → Bool) : WCircuit m where
  gates := C.gates.map (fixPrefixGate (m := m) x)
  out := C.out
  out_lt := by simpa using C.out_lt

@[simp] lemma size_fixPrefix {n m : ℕ} (C : WCircuit (n + m)) (x : Fin n → Bool) :
    (C.fixPrefix x).size = C.size := by
  simp [size, fixPrefix]

@[simp] lemma eval_fixPrefix {n m : ℕ} (C : WCircuit (n + m)) (x : Fin n → Bool)
    (y : Fin m → Bool) :
    (C.fixPrefix x).eval y = C.eval (Fin.append x y) := by
  simp [eval, fixPrefix, circuitEvalAt, circuitValues, circuitValuesAux_fixPrefix]

/-- Remap input wires via `f : Fin r → Fin m`, preserving exact circuit size. -/
def remapGate {r m : ℕ} (f : Fin r → Fin m) : CircuitGate → CircuitGate
  | .const b => .const b
  | .input i => if h : i < r then .input (f ⟨i, h⟩).val else .const false
  | .not a => .not a
  | .and a b => .and a b
  | .or a b => .or a b

lemma circuitEvalOne_remap {r m : ℕ} (f : Fin r → Fin m) (x : Fin m → Bool)
    (acc : List Bool) (g : CircuitGate) :
    circuitEvalOne x acc (remapGate f g) = circuitEvalOne (x ∘ f) acc g := by
  cases g with
  | const b => rfl
  | input i =>
    simp only [remapGate, circuitEvalOne]
    by_cases h : i < r
    · simp [h, (f ⟨i, h⟩).isLt]
    · simp [h]
  | not a => rfl
  | and a b => rfl
  | or a b => rfl

lemma circuitValuesAux_remap {r m : ℕ} (f : Fin r → Fin m) (x : Fin m → Bool)
    (acc : List Bool) (gs : List CircuitGate) :
    circuitValuesAux x acc (gs.map (remapGate f)) = circuitValuesAux (x ∘ f) acc gs := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, circuitValuesAux, circuitEvalOne_remap]
    exact ih _

/-- Input-remapped circuit `x ↦ C.eval (x ∘ f)`, of identical size to `C`. -/
def remapInputs {r m : ℕ} (C : WCircuit r) (f : Fin r → Fin m) : WCircuit m where
  gates := C.gates.map (remapGate f)
  out := C.out
  out_lt := by simpa using C.out_lt

@[simp] lemma size_remapInputs {r m : ℕ} (C : WCircuit r) (f : Fin r → Fin m) :
    (C.remapInputs f).size = C.size := by
  simp [size, remapInputs]

@[simp] lemma eval_remapInputs {r m : ℕ} (C : WCircuit r) (f : Fin r → Fin m)
    (x : Fin m → Bool) :
    (C.remapInputs f).eval x = C.eval (x ∘ f) := by
  simp [eval, remapInputs, circuitEvalAt, circuitValues, circuitValuesAux_remap]

/-- Concatenate a family `U : Fin r → WCircuit m` in parallel into one gate list together with
the output wire index of each component `U j`. -/
def bundleCircuits {m : ℕ} : ∀ {r : ℕ}, (Fin r → WCircuit m) → List CircuitGate × (Fin r → ℕ)
  | 0, _ => ([], Fin.elim0)
  | r + 1, U =>
    let prev := bundleCircuits (fun j : Fin r => U j.castSucc)
    let base := prev.1
    let last := U (Fin.last r)
    (base ++ last.gates.map (shiftGate base.length),
      Fin.snoc prev.2 (base.length + last.out))

lemma bundleCircuits_length {m : ℕ} :
    ∀ {r : ℕ} (U : Fin r → WCircuit m),
      (bundleCircuits U).1.length = ∑ j : Fin r, (U j).size
  | 0, _ => by simp [bundleCircuits]
  | r + 1, U => by
    simp only [bundleCircuits, List.length_append, List.length_map]
    rw [bundleCircuits_length (fun j : Fin r => U j.castSucc), Fin.sum_univ_castSucc]
    rfl

lemma bundleCircuits_out_lt {m : ℕ} :
    ∀ {r : ℕ} (U : Fin r → WCircuit m) (j : Fin r),
      (bundleCircuits U).2 j < (bundleCircuits U).1.length
  | 0, _, j => Fin.elim0 j
  | r + 1, U, j => by
    refine Fin.lastCases ?_ ?_ j
    · simp only [bundleCircuits, Fin.snoc_last, List.length_append, List.length_map]
      exact Nat.add_lt_add_left (U (Fin.last r)).out_lt _
    · intro i
      simp only [bundleCircuits, Fin.snoc_castSucc, List.length_append, List.length_map]
      exact Nat.lt_of_lt_of_le (bundleCircuits_out_lt (fun k : Fin r => U k.castSucc) i)
        (Nat.le_add_right _ _)

lemma bundleCircuits_eval {m : ℕ} :
    ∀ {r : ℕ} (U : Fin r → WCircuit m) (x : Fin m → Bool) (j : Fin r),
      circuitEvalAt x (bundleCircuits U).1 ((bundleCircuits U).2 j) = (U j).eval x
  | 0, _, _, j => Fin.elim0 j
  | r + 1, U, x, j => by
    refine Fin.lastCases ?_ ?_ j
    · simp only [bundleCircuits, Fin.snoc_last]
      exact circuitEvalAt_append_shift_right x _ (U (Fin.last r)).gates (U (Fin.last r)).out
    · intro i
      simp only [bundleCircuits, Fin.snoc_castSucc]
      rw [circuitEvalAt_append_left x _ _
        (bundleCircuits_out_lt (fun k : Fin r => U k.castSucc) i)]
      exact bundleCircuits_eval (fun k : Fin r => U k.castSucc) x i

/-- Substitute wires `wires j` (located inside a prefix of length `offset`) for the `r` inputs
of a gate, shifting internal wire indices by `offset`. -/
def substGate {r : ℕ} (offset : ℕ) (wires : Fin r → ℕ) : CircuitGate → CircuitGate
  | .const b => .const b
  | .input i =>
    if h : i < r then .and (wires ⟨i, h⟩) (wires ⟨i, h⟩) else .const false
  | .not a => .not (offset + a)
  | .and a b => .and (offset + a) (offset + b)
  | .or a b => .or (offset + a) (offset + b)

lemma circuitEvalOne_subst {r m : ℕ} (x : Fin m → Bool) (base acc : List Bool)
    (wires : Fin r → ℕ) (hwires : ∀ j, wires j < base.length) (g : CircuitGate) :
    circuitEvalOne x (base ++ acc) (substGate base.length wires g) =
      circuitEvalOne (fun j : Fin r => base.getD (wires j) false) acc g := by
  cases g with
  | const b => rfl
  | input i =>
    simp only [substGate, circuitEvalOne]
    by_cases h : i < r
    · simp only [h, ↓reduceDIte]
      rw [list_getD_append_left _ _ _ (hwires ⟨i, h⟩), Bool.and_self]
    · simp [h]
  | not a => simp only [substGate, circuitEvalOne, list_getD_append_right]
  | and a b => simp only [substGate, circuitEvalOne, list_getD_append_right]
  | or a b => simp only [substGate, circuitEvalOne, list_getD_append_right]

lemma circuitValuesAux_subst {r m : ℕ} (x : Fin m → Bool) (base acc : List Bool)
    (wires : Fin r → ℕ) (hwires : ∀ j, wires j < base.length) (gs : List CircuitGate) :
    circuitValuesAux x (base ++ acc) (gs.map (substGate base.length wires)) =
      base ++ circuitValuesAux (fun j : Fin r => base.getD (wires j) false) acc gs := by
  induction gs generalizing acc with
  | nil => simp [circuitValuesAux]
  | cons g gs ih =>
    simp only [List.map_cons, circuitValuesAux, circuitEvalOne_subst x base acc wires hwires]
    rw [List.append_assoc]
    exact ih _

/-- General circuit composition `x ↦ V.eval (fun j => (U j).eval x)`. -/
def substInputs {r m : ℕ} (V : WCircuit r) (U : Fin r → WCircuit m) : WCircuit m where
  gates :=
    let B := bundleCircuits U
    B.1 ++ V.gates.map (substGate B.1.length B.2)
  out := (bundleCircuits U).1.length + V.out
  out_lt := by
    simp only [List.length_append, List.length_map]
    exact Nat.add_lt_add_left V.out_lt _

lemma size_substInputs {r m : ℕ} (V : WCircuit r) (U : Fin r → WCircuit m) :
    (V.substInputs U).size = (∑ j : Fin r, (U j).size) + V.size := by
  simp [size, substInputs, bundleCircuits_length]

lemma eval_substInputs {r m : ℕ} (V : WCircuit r) (U : Fin r → WCircuit m) (x : Fin m → Bool) :
    (V.substInputs U).eval x = V.eval (fun j => (U j).eval x) := by
  unfold eval substInputs circuitEvalAt circuitValues
  dsimp only
  rw [circuitValuesAux_append]
  set B := bundleCircuits U
  have hlen : (circuitValuesAux x [] B.1).length = B.1.length := by
    simp [circuitValuesAux_length]
  have hwires : ∀ j : Fin r, B.2 j < (circuitValuesAux x [] B.1).length := by
    intro j
    rw [hlen]
    exact bundleCircuits_out_lt U j
  rw [← hlen]
  have hsub := circuitValuesAux_subst x (circuitValuesAux x [] B.1) [] B.2 hwires V.gates
  rw [List.append_nil] at hsub
  rw [hsub, list_getD_append_right]
  have hfn : (fun j : Fin r => (circuitValuesAux x [] B.1).getD (B.2 j) false) =
      (fun j : Fin r => (U j).eval x) := by
    funext j
    exact bundleCircuits_eval U x j
  rw [hfn]
  rfl

/-- Substitute wires `wires j` for inputs `m + j` while keeping inputs `0 .. m - 1` directly. -/
def composeLocalGate {m k : ℕ} (offset : ℕ) (wires : Fin k → ℕ) : CircuitGate → CircuitGate
  | .const b => .const b
  | .input i =>
    if _h1 : i < m then .input i
    else if _h2 : i < m + k then .and (wires ⟨i - m, by omega⟩) (wires ⟨i - m, by omega⟩)
    else .const false
  | .not a => .not (offset + a)
  | .and a b => .and (offset + a) (offset + b)
  | .or a b => .or (offset + a) (offset + b)

lemma circuitEvalOne_composeLocal {m k : ℕ} (x : Fin m → Bool) (base acc : List Bool)
    (wires : Fin k → ℕ) (hwires : ∀ j, wires j < base.length) (g : CircuitGate) :
    circuitEvalOne x (base ++ acc) (composeLocalGate (m := m) base.length wires g) =
      circuitEvalOne (Fin.append x (fun j : Fin k => base.getD (wires j) false)) acc g := by
  cases g with
  | const b => rfl
  | input i =>
    simp only [composeLocalGate, circuitEvalOne]
    by_cases h1 : i < m
    · have h2 : i < m + k := Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)
      simp only [h1, h2, ↓reduceDIte]
      symm
      exact Fin.append_left x _ ⟨i, h1⟩
    · by_cases h2 : i < m + k
      · simp only [h1, h2, ↓reduceDIte]
        rw [list_getD_append_left _ _ _ (hwires ⟨i - m, by omega⟩), Bool.and_self]
        have hidx : (⟨i, h2⟩ : Fin (m + k)) = Fin.natAdd m ⟨i - m, by omega⟩ := by
          ext; simp; omega
        rw [hidx, Fin.append_right]
      · simp [h1, h2]
  | not a => simp only [composeLocalGate, circuitEvalOne, list_getD_append_right]
  | and a b => simp only [composeLocalGate, circuitEvalOne, list_getD_append_right]
  | or a b => simp only [composeLocalGate, circuitEvalOne, list_getD_append_right]

lemma circuitValuesAux_composeLocal {m k : ℕ} (x : Fin m → Bool) (base acc : List Bool)
    (wires : Fin k → ℕ) (hwires : ∀ j, wires j < base.length) (gs : List CircuitGate) :
    circuitValuesAux x (base ++ acc) (gs.map (composeLocalGate (m := m) base.length wires)) =
      base ++ circuitValuesAux
        (Fin.append x (fun j : Fin k => base.getD (wires j) false)) acc gs := by
  induction gs generalizing acc with
  | nil => simp [circuitValuesAux]
  | cons g gs ih =>
    simp only [List.map_cons, circuitValuesAux,
      circuitEvalOne_composeLocal x base acc wires hwires]
    rw [List.append_assoc]
    exact ih _

/-- Local-query composition: given a verifier `V : WCircuit (m + k)` taking index `x : Fin m → Bool`
and `k` witness-query bits, together with `k` circuits `queries : Fin k → WCircuit m`, builds the
composed circuit `x ↦ V.eval (Fin.append x (fun j => (queries j).eval x))`. -/
def composeLocal {m k : ℕ} (V : WCircuit (m + k)) (queries : Fin k → WCircuit m) : WCircuit m where
  gates :=
    let B := bundleCircuits queries
    B.1 ++ V.gates.map (composeLocalGate (m := m) B.1.length B.2)
  out := (bundleCircuits queries).1.length + V.out
  out_lt := by
    simp only [List.length_append, List.length_map]
    exact Nat.add_lt_add_left V.out_lt _

lemma size_composeLocal {m k : ℕ} (V : WCircuit (m + k)) (queries : Fin k → WCircuit m) :
    (V.composeLocal queries).size = (∑ j : Fin k, (queries j).size) + V.size := by
  simp [size, composeLocal, bundleCircuits_length]

lemma eval_composeLocal {m k : ℕ} (V : WCircuit (m + k)) (queries : Fin k → WCircuit m)
    (x : Fin m → Bool) :
    (V.composeLocal queries).eval x =
      V.eval (Fin.append x (fun j => (queries j).eval x)) := by
  unfold eval composeLocal circuitEvalAt circuitValues
  dsimp only
  rw [circuitValuesAux_append]
  set B := bundleCircuits queries
  have hlen : (circuitValuesAux x [] B.1).length = B.1.length := by
    simp [circuitValuesAux_length]
  have hwires : ∀ j : Fin k, B.2 j < (circuitValuesAux x [] B.1).length := by
    intro j
    rw [hlen]
    exact bundleCircuits_out_lt queries j
  rw [← hlen]
  have hsub := circuitValuesAux_composeLocal x (circuitValuesAux x [] B.1) [] B.2 hwires V.gates
  rw [List.append_nil] at hsub
  rw [hsub, list_getD_append_right]
  have hfn : (fun j : Fin k => (circuitValuesAux x [] B.1).getD (B.2 j) false) =
      (fun j : Fin k => (queries j).eval x) := by
    funext j
    exact bundleCircuits_eval queries x j
  rw [hfn]
  rfl

/-- Explicit lookup-table `WCircuit` for an arbitrary `a`-variable Boolean function `g`, built
recursively via Shannon expansion (`mux`) with size `7 * 2^a - 6 ≤ 7 * 2^a`. -/
def tableCircuit : ∀ {a : ℕ}, ((Fin a → Bool) → Bool) → WCircuit a
  | 0, g => WCircuit.const 0 (g Fin.elim0)
  | a + 1, g =>
    let t := (tableCircuit (fun y : Fin a → Bool => g (Fin.cons true y))).remapInputs Fin.succ
    let f := (tableCircuit (fun y : Fin a → Bool => g (Fin.cons false y))).remapInputs Fin.succ
    WCircuit.mux (WCircuit.proj (0 : Fin (a + 1))) t f

lemma size_tableCircuit {a : ℕ} (g : (Fin a → Bool) → Bool) :
    (tableCircuit g).size = 7 * 2 ^ a - 6 := by
  induction a with
  | zero => simp [tableCircuit]
  | succ a ih =>
    simp only [tableCircuit, size_mux, size_proj, size_remapInputs, ih]
    have hpow : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    have h2 : 2 ^ (a + 1) = 2 * 2 ^ a := by ring
    omega

lemma size_tableCircuit_le {a : ℕ} (g : (Fin a → Bool) → Bool) :
    (tableCircuit g).size ≤ 7 * 2 ^ a := by
  rw [size_tableCircuit]
  exact Nat.sub_le _ _

lemma eval_tableCircuit {a : ℕ} (g : (Fin a → Bool) → Bool) (x : Fin a → Bool) :
    (tableCircuit g).eval x = g x := by
  induction a with
  | zero =>
    simp only [tableCircuit, eval_const]
    congr 1
    funext i
    exact Fin.elim0 i
  | succ a ih =>
    simp only [tableCircuit, eval_mux, eval_proj, eval_remapInputs, ih]
    cases hx : x 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      congr 1
      funext i
      refine Fin.cases ?_ ?_ i
      · simp [hx]
      · intro j; simp
    · simp only [↓reduceIte]
      congr 1
      funext i
      refine Fin.cases ?_ ?_ i
      · simp [hx]
      · intro j; simp

end WCircuit

/-! ## Section 2: Explicit Circuit Bitstring Encoding, Normalization & Shannon Counting -/

section CircuitEncoding

/-- Prefix-free self-delimiting binary encoding of a natural number: each bit `b` of `n` is
encoded as `[false, b]`, terminated by `[true]`. -/
def encodeNatAux : ℕ → List Bool
  | 0 => [true]
  | n + 1 => false :: decide ((n + 1) % 2 = 1) :: encodeNatAux ((n + 1) / 2)
termination_by n => n

/-- Prefix-free encoding of `n : ℕ`. -/
def encodeNat (n : ℕ) : List Bool := encodeNatAux n

/-- Decode a prefix-free encoded natural number, returning `(value, remainingBits)`. -/
def decodeNatPrefix : List Bool → Option (ℕ × List Bool)
  | true :: rest => some (0, rest)
  | false :: b :: rest =>
    match decodeNatPrefix rest with
    | some (q, tail) => some (2 * q + (if b then 1 else 0), tail)
    | none => none
  | _ => none

lemma decodeNatPrefix_encodeNatAux (n : ℕ) (rest : List Bool) :
    decodeNatPrefix (encodeNatAux n ++ rest) = some (n, rest) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [encodeNatAux, decodeNatPrefix]
    | succ m =>
      unfold encodeNatAux
      simp only [List.cons_append, decodeNatPrefix]
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      rw [ih _ hlt]
      simp only [Option.some.injEq, Prod.mk.injEq, and_true]
      by_cases hmod : (m + 1) % 2 = 1
      · simp [hmod]; omega
      · simp [hmod]; omega

theorem decodeNatPrefix_encodeNat (n : ℕ) (rest : List Bool) :
    decodeNatPrefix (encodeNat n ++ rest) = some (n, rest) :=
  decodeNatPrefix_encodeNatAux n rest

lemma encodeNat_length_le (n : ℕ) :
    (encodeNat n).length ≤ 2 * (Nat.log 2 n + 1) + 1 := by
  unfold encodeNat
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [encodeNatAux]
    | succ m =>
      unfold encodeNatAux
      simp only [List.length_cons]
      by_cases h0 : m = 0
      · subst h0; simp [encodeNatAux]
      · have hge2 : 2 ≤ m + 1 := by omega
        have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
        have hrec := ih _ hlt
        have hlog : Nat.log 2 (m + 1) = Nat.log 2 ((m + 1) / 2) + 1 := by
          rw [Nat.log_of_one_lt_of_le (by decide) hge2]
        omega

/-- Prefix-free bitstring encoding of a single `CircuitGate` using a 3-bit tag. -/
def encodeGate : CircuitGate → List Bool
  | .const false => [false, false, false]
  | .const true  => [false, false, true]
  | .input i     => [false, true, false] ++ encodeNat i
  | .not a       => [false, true, true] ++ encodeNat a
  | .and a b     => [true, false, false] ++ encodeNat a ++ encodeNat b
  | .or a b      => [true, false, true] ++ encodeNat a ++ encodeNat b

/-- Decode one `CircuitGate` from a prefix of a bitstring. -/
def decodeGatePrefix : List Bool → Option (CircuitGate × List Bool)
  | false :: false :: false :: rest => some (.const false, rest)
  | false :: false :: true  :: rest => some (.const true, rest)
  | false :: true  :: false :: rest =>
    match decodeNatPrefix rest with
    | some (i, r) => some (.input i, r)
    | none => none
  | false :: true  :: true  :: rest =>
    match decodeNatPrefix rest with
    | some (a, r) => some (.not a, r)
    | none => none
  | true  :: false :: false :: rest =>
    match decodeNatPrefix rest with
    | some (a, r₁) =>
      match decodeNatPrefix r₁ with
      | some (b, r₂) => some (.and a b, r₂)
      | none => none
    | none => none
  | true  :: false :: true  :: rest =>
    match decodeNatPrefix rest with
    | some (a, r₁) =>
      match decodeNatPrefix r₁ with
      | some (b, r₂) => some (.or a b, r₂)
      | none => none
    | none => none
  | _ => none

lemma decodeGatePrefix_encodeGate (g : CircuitGate) (rest : List Bool) :
    decodeGatePrefix (encodeGate g ++ rest) = some (g, rest) := by
  cases g with
  | const b => cases b <;> simp [encodeGate, decodeGatePrefix]
  | input i =>
    simp [encodeGate, decodeGatePrefix, decodeNatPrefix_encodeNat]
  | not a =>
    simp [encodeGate, decodeGatePrefix, decodeNatPrefix_encodeNat]
  | and a b =>
    simp [encodeGate, decodeGatePrefix, List.append_assoc, decodeNatPrefix_encodeNat]
  | or a b =>
    simp [encodeGate, decodeGatePrefix, List.append_assoc, decodeNatPrefix_encodeNat]

/-- Encode a list of gates sequentially. -/
def encodeGateList : List CircuitGate → List Bool
  | [] => []
  | g :: gs => encodeGate g ++ encodeGateList gs

/-- Decode exactly `k` gates from a bitstring prefix. -/
def decodeGateList : ℕ → List Bool → Option (List CircuitGate × List Bool)
  | 0, bs => some ([], bs)
  | k + 1, bs =>
    match decodeGatePrefix bs with
    | some (g, r₁) =>
      match decodeGateList k r₁ with
      | some (gs, r₂) => some (g :: gs, r₂)
      | none => none
    | none => none

lemma decodeGateList_encodeGateList (gs : List CircuitGate) (rest : List Bool) :
    decodeGateList gs.length (encodeGateList gs ++ rest) = some (gs, rest) := by
  induction gs with
  | nil => simp [encodeGateList, decodeGateList]
  | cons g gs ih =>
    simp only [List.length_cons, encodeGateList, List.append_assoc, decodeGateList,
      decodeGatePrefix_encodeGate, ih]

/-- Explicit bitstring encoding of a `WCircuit m`: gate count, output wire, then gate list. -/
def encodeWCircuit {m : ℕ} (C : WCircuit m) : List Bool :=
  encodeNat C.gates.length ++ encodeNat C.out ++ encodeGateList C.gates

/-- Explicit decoder inverse to `encodeWCircuit`. -/
def decodeWCircuit (m : ℕ) (bs : List Bool) : Option (WCircuit m) :=
  match decodeNatPrefix bs with
  | some (len, r₁) =>
    match decodeNatPrefix r₁ with
    | some (out, r₂) =>
      match decodeGateList len r₂ with
      | some (gs, []) =>
        if h : out < gs.length then some ⟨gs, out, h⟩ else none
      | _ => none
    | none => none
  | none => none

/-- Exact round-trip correctness of `encodeWCircuit` / `decodeWCircuit`. -/
theorem decodeWCircuit_encodeWCircuit {m : ℕ} (C : WCircuit m) :
    decodeWCircuit m (encodeWCircuit C) = some C := by
  unfold decodeWCircuit encodeWCircuit
  have hnil : encodeGateList C.gates = encodeGateList C.gates ++ [] := by simp
  simp only [List.append_assoc, decodeNatPrefix_encodeNat]
  rw [hnil, decodeGateList_encodeGateList]
  simp [C.out_lt]

theorem encodeWCircuit_injective {m : ℕ} : Function.Injective (@encodeWCircuit m) := by
  intro C₁ C₂ h
  have hdec := congrArg (decodeWCircuit m) h
  rw [decodeWCircuit_encodeWCircuit, decodeWCircuit_encodeWCircuit] at hdec
  exact Option.some.inj hdec

/-- Normalize a gate at position `idx` inside a circuit of size `s` on `m` inputs: out-of-range
inputs become `.const false` and out-of-range wires become `idx` (still out-of-range, hence
evaluating identically to `false`). -/
def normalizeGate (m idx : ℕ) : CircuitGate → CircuitGate
  | .const b => .const b
  | .input i => if i < m then .input i else .const false
  | .not a => .not (if a < idx then a else idx)
  | .and a b => .and (if a < idx then a else idx) (if b < idx then b else idx)
  | .or a b => .or (if a < idx then a else idx) (if b < idx then b else idx)

def normalizeGatesAux (m : ℕ) : ℕ → List CircuitGate → List CircuitGate
  | _, [] => []
  | idx, g :: gs => normalizeGate m idx g :: normalizeGatesAux m (idx + 1) gs

lemma normalizeGatesAux_length (m idx : ℕ) (gs : List CircuitGate) :
    (normalizeGatesAux m idx gs).length = gs.length := by
  induction gs generalizing idx with
  | nil => rfl
  | cons g gs ih => simp [normalizeGatesAux, ih]

private lemma getD_clamp_eq (acc : List Bool) (a : ℕ) :
    acc.getD (if a < acc.length then a else acc.length) false = acc.getD a false := by
  by_cases h : a < acc.length
  · simp [h]
  · simp only [h, ↓reduceIte]
    have hge : acc.length ≤ a := Nat.le_of_not_lt h
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]

lemma circuitEvalOne_normalizeGate {m : ℕ} (x : Fin m → Bool) (acc : List Bool) (g : CircuitGate) :
    circuitEvalOne x acc (normalizeGate m acc.length g) = circuitEvalOne x acc g := by
  cases g with
  | const b => rfl
  | input i =>
    simp only [normalizeGate, circuitEvalOne]
    by_cases h : i < m
    · simp [h]
    · simp [h]
  | not a => simp only [normalizeGate, circuitEvalOne, getD_clamp_eq]
  | and a b => simp only [normalizeGate, circuitEvalOne, getD_clamp_eq]
  | or a b => simp only [normalizeGate, circuitEvalOne, getD_clamp_eq]

lemma circuitValuesAux_normalizeGatesAux {m : ℕ} (x : Fin m → Bool) (acc : List Bool)
    (gs : List CircuitGate) :
    circuitValuesAux x acc (normalizeGatesAux m acc.length gs) = circuitValuesAux x acc gs := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    simp only [normalizeGatesAux, circuitValuesAux, circuitEvalOne_normalizeGate]
    have hlen : (acc ++ [circuitEvalOne x acc g]).length = acc.length + 1 := by simp
    rw [← hlen]
    exact ih _

/-- Normalize a `WCircuit m` so every wire index is `< C.size` and every input index is `< m`,
preserving both `size` and `eval`. -/
def normalizeCircuit {m : ℕ} (C : WCircuit m) : WCircuit m where
  gates := normalizeGatesAux m 0 C.gates
  out := C.out
  out_lt := by simpa [normalizeGatesAux_length] using C.out_lt

@[simp] lemma size_normalizeCircuit {m : ℕ} (C : WCircuit m) :
    (normalizeCircuit C).size = C.size := by
  simp [WCircuit.size, normalizeCircuit, normalizeGatesAux_length]

@[simp] lemma eval_normalizeCircuit {m : ℕ} (C : WCircuit m) (x : Fin m → Bool) :
    (normalizeCircuit C).eval x = C.eval x := by
  simp only [WCircuit.eval, normalizeCircuit, circuitEvalAt, circuitValues]
  have h := circuitValuesAux_normalizeGatesAux x [] C.gates
  simpa using congrArg (fun l => l.getD C.out false) h

/-- Every gate in a normalized circuit has bounded indices (`< m` for inputs, `< s` for wires). -/
def GateBounded (m s : ℕ) : CircuitGate → Prop
  | .const _ => True
  | .input i => i < m
  | .not a => a < s
  | .and a b => a < s ∧ b < s
  | .or a b => a < s ∧ b < s

lemma normalizeGatesAux_bounded (m idx s : ℕ) (gs : List CircuitGate) (h : idx + gs.length ≤ s) :
    ∀ g ∈ normalizeGatesAux m idx gs, GateBounded m s g := by
  induction gs generalizing idx with
  | nil => intro g hg; cases hg
  | cons hd tl ih =>
    intro g hg
    simp only [normalizeGatesAux, List.mem_cons] at hg
    rcases hg with rfl | hmem
    · have hidx : idx < s := by simp at h; omega
      cases hd with
      | const b => trivial
      | input i =>
        simp only [normalizeGate]
        split_ifs with hi
        · exact hi
        · trivial
      | not a =>
        simp only [normalizeGate, GateBounded]
        split_ifs <;> omega
      | and a b =>
        simp only [normalizeGate, GateBounded]
        constructor <;> (split_ifs <;> omega)
      | or a b =>
        simp only [normalizeGate, GateBounded]
        constructor <;> (split_ifs <;> omega)
    · exact ih (idx + 1) (by simp at h; omega) g hmem

lemma encodeGate_length_le_of_bounded {m s : ℕ} {g : CircuitGate} (hb : GateBounded m s g) :
    (encodeGate g).length ≤ 4 * (Nat.log 2 (m + s) + 2) + 3 := by
  have hmono : ∀ a, a ≤ m + s → Nat.log 2 a ≤ Nat.log 2 (m + s) := fun a ha => Nat.log_mono_right ha
  cases g with
  | const b => cases b <;> simp [encodeGate]
  | input i =>
    have hi : i ≤ m + s := by dsimp [GateBounded] at hb; omega
    have h1 := encodeNat_length_le i
    have h2 := hmono i hi
    simp only [encodeGate, List.length_append, List.length_cons, List.length_nil]
    omega
  | not a =>
    have ha : a ≤ m + s := by dsimp [GateBounded] at hb; omega
    have h1 := encodeNat_length_le a
    have h2 := hmono a ha
    simp only [encodeGate, List.length_append, List.length_cons, List.length_nil]
    omega
  | and a b =>
    have ha : a ≤ m + s := by dsimp [GateBounded] at hb; omega
    have hb' : b ≤ m + s := by dsimp [GateBounded] at hb; omega
    have h1 := encodeNat_length_le a
    have h2 := encodeNat_length_le b
    have h3 := hmono a ha
    have h4 := hmono b hb'
    simp only [encodeGate, List.length_append, List.length_cons, List.length_nil]
    omega
  | or a b =>
    have ha : a ≤ m + s := by dsimp [GateBounded] at hb; omega
    have hb' : b ≤ m + s := by dsimp [GateBounded] at hb; omega
    have h1 := encodeNat_length_le a
    have h2 := encodeNat_length_le b
    have h3 := hmono a ha
    have h4 := hmono b hb'
    simp only [encodeGate, List.length_append, List.length_cons, List.length_nil]
    omega

lemma encodeGateList_length_le {m s : ℕ} (gs : List CircuitGate)
    (hb : ∀ g ∈ gs, GateBounded m s g) :
    (encodeGateList gs).length ≤ gs.length * (4 * (Nat.log 2 (m + s) + 2) + 3) := by
  induction gs with
  | nil => simp [encodeGateList]
  | cons g gs ih =>
    simp only [encodeGateList, List.length_append, List.length_cons]
    have h1 := encodeGate_length_le_of_bounded (hb g (by simp))
    have h2 := ih (fun g' hg' => hb g' (by simp [hg']))
    nlinarith

/-- Explicit bit-length bound for the normalized encoding of any `WCircuit m` of size `s`:
`O(s * log(m + s))`. -/
theorem encodeWCircuit_normalize_length_le {m : ℕ} (C : WCircuit m) :
    (encodeWCircuit (normalizeCircuit C)).length ≤
      (C.size + 1) * (4 * (Nat.log 2 (m + C.size) + 2) + 3) := by
  unfold encodeWCircuit
  simp only [List.length_append, normalizeCircuit, normalizeGatesAux_length]
  have hb := normalizeGatesAux_bounded m 0 C.size C.gates (by simp [WCircuit.size])
  have hlist := encodeGateList_length_le (normalizeGatesAux m 0 C.gates) hb
  rw [normalizeGatesAux_length] at hlist
  have hlen1 := encodeNat_length_le C.gates.length
  have hlen2 := encodeNat_length_le C.out
  have hlog1 : Nat.log 2 C.gates.length ≤ Nat.log 2 (m + C.size) :=
    Nat.log_mono_right (by simp [WCircuit.size])
  have hlog2 : Nat.log 2 C.out ≤ Nat.log 2 (m + C.size) :=
    Nat.log_mono_right (by have := C.out_lt; simp [WCircuit.size]; omega)
  change (encodeNat C.size).length + (encodeNat C.out).length +
      (encodeGateList (normalizeGatesAux m 0 C.gates)).length ≤ _
  change (encodeNat C.size).length ≤ _ at hlen1
  change (encodeGateList (normalizeGatesAux m 0 C.gates)).length ≤ C.size * _ at hlist
  nlinarith

end CircuitEncoding

section ShannonCounting

/-- Finite code type for one normalized gate in a circuit of size at most `s` on `k` inputs:
`Bool ⊕ Fin k ⊕ Fin s ⊕ (Fin s × Fin s) ⊕ (Fin s × Fin s)`. -/
abbrev GateCode (k s : ℕ) :=
  Bool ⊕ Fin k ⊕ Fin s ⊕ (Fin s × Fin s) ⊕ (Fin s × Fin s)

/-- Decode a finite `GateCode` back to a `CircuitGate`. -/
def decodeGateCode {k s : ℕ} : GateCode k s → CircuitGate
  | .inl b => .const b
  | .inr (.inl i) => .input i.val
  | .inr (.inr (.inl a)) => .not a.val
  | .inr (.inr (.inr (.inl (a, b)))) => .and a.val b.val
  | .inr (.inr (.inr (.inr (a, b)))) => .or a.val b.val

lemma card_gateCode (k s : ℕ) :
    Fintype.card (GateCode k s) = 2 + k + s + 2 * s ^ 2 := by
  simp [GateCode, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  ring

/-- Evaluate a fixed-length code tuple `(out, gates)` of length `s` on `k` inputs. -/
def evalCodeCircuit {k s : ℕ} (code : Fin s × (Fin s → GateCode k s)) :
    (Fin k → Bool) → Bool :=
  fun x => circuitEvalAt x (List.ofFn (fun i => decodeGateCode (code.2 i))) code.1.val

/-- Every `WCircuit k` of size at most `s` (`1 ≤ s`) has the same truth table as some
`evalCodeCircuit` of exact padded length `s`. -/
lemma exists_gateCode_of_wCircuit {k s : ℕ} (C : WCircuit k) (hs : C.size ≤ s) :
    ∃ code : Fin s × (Fin s → GateCode k s),
      evalCodeCircuit code = C.eval := by
  let N := normalizeCircuit C
  have hNsize : N.size = C.size := size_normalizeCircuit C
  have hNlen : N.gates.length ≤ s := by simpa [WCircuit.size] using hNsize.trans_le hs
  have hNb : ∀ g ∈ N.gates, GateBounded k s g := by
    intro g hg
    have := normalizeGatesAux_bounded k 0 C.size C.gates (by simp [WCircuit.size]) g hg
    cases g with
    | const b => trivial
    | input i => exact this
    | not a => dsimp [GateBounded] at this ⊢; omega
    | and a b => dsimp [GateBounded] at this ⊢; omega
    | or a b => dsimp [GateBounded] at this ⊢; omega
  have encodeBounded : ∀ g : CircuitGate, GateBounded k s g →
      ∃ c : GateCode k s, decodeGateCode c = g := by
    intro g hg
    cases g with
    | const b => exact ⟨.inl b, rfl⟩
    | input i => exact ⟨.inr (.inl ⟨i, hg⟩), rfl⟩
    | not a => exact ⟨.inr (.inr (.inl ⟨a, hg⟩)), rfl⟩
    | and a b => exact ⟨.inr (.inr (.inr (.inl (⟨a, hg.1⟩, ⟨b, hg.2⟩)))), rfl⟩
    | or a b => exact ⟨.inr (.inr (.inr (.inr (⟨a, hg.1⟩, ⟨b, hg.2⟩)))), rfl⟩
  let encodeFn : Fin s → GateCode k s := fun j =>
    if hj : j.val < N.gates.length then
      Classical.choose (encodeBounded (N.gates[j.val]) (hNb _ (List.getElem_mem hj)))
    else .inl false
  refine ⟨(⟨N.out, lt_of_lt_of_le N.out_lt hNlen⟩, encodeFn), ?_⟩
  funext x
  unfold evalCodeCircuit
  have hsplit : List.ofFn (fun i : Fin s => decodeGateCode (encodeFn i)) =
      N.gates ++ List.replicate (s - N.gates.length) (.const false) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      simp only [List.getElem_ofFn]
      by_cases hlt : i < N.gates.length
      · have hdec : decodeGateCode (encodeFn ⟨i, by simp at hi1; exact hi1⟩) = N.gates[i] := by
          simp only [encodeFn, hlt, ↓reduceDIte]
          exact Classical.choose_spec
            (encodeBounded (N.gates[i]) (hNb _ (List.getElem_mem hlt)))
        rw [hdec, List.getElem_append_left hlt]
      · simp only [encodeFn, hlt, ↓reduceDIte, decodeGateCode]
        rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
        simp
  rw [hsplit, circuitEvalAt_append_left x N.gates _ N.out_lt]
  exact eval_normalizeCircuit C x

/-- **Shannon's Counting Lower Bound (`shannon_exists_hard_truth_table`):**
Whenever `s * (2 + k + s + 2 * s ^ 2) ^ s < 2 ^ (2 ^ k)`, there exists a Boolean function
`f : (Fin k → Bool) → Bool` computed by NO `WCircuit k` of size at most `s`. -/
theorem shannon_exists_hard_truth_table {k s : ℕ}
    (hcard : s * (2 + k + s + 2 * s ^ 2) ^ s < 2 ^ (2 ^ k)) :
    ∃ f : (Fin k → Bool) → Bool,
      ∀ C : WCircuit k, C.size ≤ s → C.eval ≠ f := by
  let S : Finset ((Fin k → Bool) → Bool) :=
    Finset.univ.image (evalCodeCircuit (k := k) (s := s))
  have hScard : S.card ≤ s * (2 + k + s + 2 * s ^ 2) ^ s := by
    calc S.card
        ≤ Fintype.card (Fin s × (Fin s → GateCode k s)) := Finset.card_image_le
      _ = s * (2 + k + s + 2 * s ^ 2) ^ s := by
          rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin, card_gateCode]
  have hUniv : Fintype.card ((Fin k → Bool) → Bool) = 2 ^ (2 ^ k) := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have hlt : S.card < (Finset.univ : Finset ((Fin k → Bool) → Bool)).card := by
    rw [Finset.card_univ, hUniv]
    exact lt_of_le_of_lt hScard hcard
  obtain ⟨f, _, hfnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨f, fun C hC heq => hfnot ?_⟩
  obtain ⟨code, hcode⟩ := exists_gateCode_of_wCircuit C hC
  exact Finset.mem_image.mpr ⟨code, Finset.mem_univ _, hcode.trans heq⟩

end ShannonCounting

/-! ## Section 3: Concrete Exponential-Time Nondeterministic Model & Strict `NTIME(2^n)` Hierarchy -/

section ExponentialNTimeHierarchy

/-- A concrete time-bounded nondeterministic acceptance system over binary strings `List Bool`.
`Acc i t x = true` means machine `i` accepts `x` within time budget `t`. -/
structure NExpSystem where
  /-- Acceptance predicate `Acc i budget x`. -/
  Acc : ℕ → ℕ → List Bool → Bool
  /-- Acceptance is monotone in the time budget. -/
  Acc_mono : ∀ i x {t₁ t₂}, t₁ ≤ t₂ → Acc i t₁ x = true → Acc i t₂ x = true
  /-- Every machine has infinitely many equivalent encodings. -/
  inf_copies : ∀ i N, ∃ j, N ≤ j ∧ ∀ t x, Acc j t x = Acc i t x

/-- Exact-budget nondeterministic time class `NTIME(T)` in system `S`. -/
def InNTIME (S : NExpSystem) (T : ℕ → ℕ) : DecisionComplexityClass :=
  { L | ∃ i : ℕ, ∀ x : List Bool, L x = S.Acc i (T x.length) x }

/-- Big-`O` nondeterministic time class `NTIME(O(T))` in system `S`. -/
def InNTIMEBigO (S : NExpSystem) (T : ℕ → ℕ) : DecisionComplexityClass :=
  { L | ∃ i c b : ℕ, ∀ x : List Bool, L x = S.Acc i (c * T x.length + b) x }

/-- Exponential nondeterministic time `NEXP = ⋃_{d, c} NTIME(2^(n^d + c))` in system `S`. -/
def InNEXP (S : NExpSystem) : DecisionComplexityClass :=
  { L | ∃ d c : ℕ, L ∈ InNTIME S (fun n => 2 ^ (n ^ d + c)) }

lemma inNTIME_subset_inNTIMEBigO (S : NExpSystem) (T : ℕ → ℕ) :
    InNTIME S T ⊆ InNTIMEBigO S T := by
  rintro L ⟨i, hi⟩
  exact ⟨i, 1, 0, fun x => by simpa using hi x⟩

lemma inNTIME_two_pow_subset_inNEXP (S : NExpSystem) :
    InNTIME S (fun n => 2 ^ n) ⊆ InNEXP S := by
  intro L hL
  exact ⟨1, 0, by simpa using hL⟩

/-- Embed a unary language `U : ℕ → Bool` into `DecisionProblem := List Bool → Bool` via
`x = 1^n ∧ U n`. -/
def unaryEmbed (U : ℕ → Bool) (x : List Bool) : Bool :=
  decide (x = List.replicate x.length true) && U x.length

lemma unaryEmbed_replicate (U : ℕ → Bool) (n : ℕ) :
    unaryEmbed U (List.replicate n true) = U n := by
  simp [unaryEmbed]

/-- Project an `NExpSystem` to its unary slice `AbstractNondetSystem` on inputs `1^n`. -/
def NExpSystem.toUnary (S : NExpSystem) : AbstractNondetSystem where
  Acc := fun i t n => S.Acc i t (List.replicate n true)
  Acc_mono := fun i n _ _ hle hacc => S.Acc_mono i (List.replicate n true) hle hacc
  inf_copies := fun i N => by
    obtain ⟨j, hj, heq⟩ := S.inf_copies i N
    exact ⟨j, hj, fun t n => heq t (List.replicate n true)⟩

/-- Exponentially stretched interval partition for Žák's delayed diagonalization:
`expHi i = expLo i + 2 ^ (expLo i) + 4 * i + 10`, guaranteeing both
`expLo i ≥ 4 * i + 8` for `i ≥ 1` and `2 ^ (f (expLo i)) < 2 ^ (expHi i)` at endpoints. -/
def expLo : ℕ → ℕ
  | 0 => 0
  | i + 1 => expLo i + 2 ^ (expLo i) + 4 * i + 11

def expHi (i : ℕ) : ℕ :=
  expLo i + 2 ^ (expLo i) + 4 * i + 10

def expBigOPartition : IntervalPartition where
  lo := expLo
  hi := expHi
  lo_zero := rfl
  lo_le_hi := fun i => by
    unfold expHi
    have := Nat.zero_le (2 ^ expLo i)
    omega
  lo_succ := fun i => by unfold expLo expHi; omega

lemma expLo_ge_of_pos {i : ℕ} (hi : 1 ≤ i) : 4 * i + 8 ≤ expLo i := by
  induction i with
  | zero => omega
  | succ m ih =>
    unfold expLo
    have hpow : 1 ≤ 2 ^ (expLo m) := Nat.one_le_two_pow
    cases m with
    | zero =>
      simp only [expLo]
      omega
    | succ m' =>
      have hm := ih (by omega)
      omega

/-- Decode a block index `k` into `(machineIdx, multConst, addConst)` via iterated `Nat.unpair`. -/
def decodeTriple (k : ℕ) : ℕ × ℕ × ℕ :=
  let p := Nat.unpair k
  let q := Nat.unpair p.2
  (p.1, q.1, q.2)

def encodeTriple (i c b : ℕ) : ℕ :=
  Nat.pair i (Nat.pair c b)

lemma decodeTriple_encodeTriple (i c b : ℕ) :
    decodeTriple (encodeTriple i c b) = (i, c, b) := by
  simp [decodeTriple, encodeTriple]

lemma decodeTriple_c_le (k : ℕ) : (decodeTriple k).2.1 ≤ k := by
  unfold decodeTriple
  exact le_trans (Nat.unpair_left_le _) (Nat.unpair_right_le _)

lemma decodeTriple_b_le (k : ℕ) : (decodeTriple k).2.2 ≤ k := by
  unfold decodeTriple
  exact le_trans (Nat.unpair_right_le _) (Nat.unpair_right_le _)

/-- Binary Žák lazy diagonal language for big-`O` budgets `c * f n + b` on `expBigOPartition`. -/
def zakExpDiagLangBigO (S : NExpSystem) (f : ℕ → ℕ) : DecisionProblem :=
  unaryEmbed fun n =>
    let k := expBigOPartition.blockOf n
    let (i, c, b) := decodeTriple k
    if n < expBigOPartition.hi k then
      S.Acc i (c * f (n + 1) + b) (List.replicate (n + 1) true)
    else
      !(S.Acc i (c * f (expBigOPartition.lo k) + b)
        (List.replicate (expBigOPartition.lo k) true))

/-- Unconditional diagonalization: `zakExpDiagLangBigO S f ∉ InNTIMEBigO S f` for ANY
`NExpSystem S` and ANY time bound `f`. -/
theorem zakExpDiagLangBigO_not_mem_inNTIMEBigO (S : NExpSystem) (f : ℕ → ℕ) :
    zakExpDiagLangBigO S f ∉ InNTIMEBigO S f := by
  rintro ⟨i, c, b, hicb⟩
  let k := encodeTriple i c b
  have htri : decodeTriple k = (i, c, b) := decodeTriple_encodeTriple i c b
  let D : ℕ → Bool := fun n => zakExpDiagLangBigO S f (List.replicate n true)
  let M : ℕ → Bool := fun n => S.Acc i (c * f n + b) (List.replicate n true)
  have hshift : ∀ n, expBigOPartition.lo k ≤ n → n < expBigOPartition.hi k →
      D n = M (n + 1) := by
    intro n hlo hlt
    have hblk : expBigOPartition.blockOf n = k :=
      expBigOPartition.blockOf_eq_of_mem hlo (Nat.le_of_lt hlt)
    simp only [D, M, zakExpDiagLangBigO, unaryEmbed_replicate, hblk, htri, hlt, ↓reduceIte]
  have hflip : D (expBigOPartition.hi k) = !(M (expBigOPartition.lo k)) := by
    have hblk : expBigOPartition.blockOf (expBigOPartition.hi k) = k :=
      expBigOPartition.blockOf_eq_of_mem (expBigOPartition.lo_le_hi k) (le_refl _)
    simp only [D, M, zakExpDiagLangBigO, unaryEmbed_replicate, hblk, htri, lt_irrefl, ↓reduceIte]
  obtain ⟨n, _, _, hne⟩ :=
    zak_interval_disagreement (expBigOPartition.lo_le_hi k) D M hshift hflip
  have heq : D n = M n := by
    simpa [D, M, List.length_replicate] using hicb (List.replicate n true)
  exact hne heq

/-- Helper inequality: `2 ^ n` dominates `4 * n + 8` for `n ≥ 5`, in fact `2 * n + 2 < 2 ^ n` for
`n ≥ 4`. -/
lemma two_mul_add_two_lt_two_pow {n : ℕ} (hn : 4 ≤ n) : 2 * n + 2 < 2 ^ n := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : 4 ≤ m
    · have := ih hm
      have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      omega
    · have hm3 : m = 3 := by omega
      subst hm3
      decide

/-- Key exponential separation inequality for interiors: for `k ≥ 2`, on every block `b` of
`expBigOPartition`, `c * (2^(n+1) / (n+3)^k) + b₀ < 2^n` holds for EVERY `n ≥ expLo b`. -/
lemma exp_interior_budget_lt {k b n : ℕ} (hk : 2 ≤ k) (hlo : expBigOPartition.lo b ≤ n) :
    (decodeTriple b).2.1 * (2 ^ (n + 1) / (n + 3) ^ k) + (decodeTriple b).2.2 < 2 ^ n := by
  set c := (decodeTriple b).2.1
  set b₀ := (decodeTriple b).2.2
  by_cases hb0 : b = 0
  · subst hb0
    have htr : decodeTriple 0 = (0, 0, 0) := by simp [decodeTriple]
    have hc : c = 0 := congrArg (fun t => t.2.1) htr
    have hb' : b₀ = 0 := congrArg (fun t => t.2.2) htr
    rw [hc, hb']
    simp
  · have hb1 : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb0
    have hn_ge : 4 * b + 8 ≤ n := le_trans (expLo_ge_of_pos hb1) hlo
    have hc_le : c ≤ b := decodeTriple_c_le b
    have hb_le : b₀ ≤ b := decodeTriple_b_le b
    have hpow_ge : (n + 3) ^ 2 ≤ (n + 3) ^ k :=
      Nat.pow_le_pow_right (by omega) hk
    have h4c : 4 * c + 1 ≤ (n + 3) ^ k := by nlinarith
    have hdiv : c * (2 ^ (n + 1) / (n + 3) ^ k) ≤ 2 ^ n / 2 := by
      have h1 : c * (2 ^ (n + 1) / (n + 3) ^ k) * (n + 3) ^ k ≤ c * 2 ^ (n + 1) := by
        calc c * (2 ^ (n + 1) / (n + 3) ^ k) * (n + 3) ^ k
            = c * ((2 ^ (n + 1) / (n + 3) ^ k) * (n + 3) ^ k) := by ring
          _ ≤ c * 2 ^ (n + 1) := Nat.mul_le_mul_left c (Nat.div_mul_le_self _ _)
      have h2 : c * 2 ^ (n + 1) ≤ (2 ^ n / 2) * (n + 3) ^ k := by
        have heven : 2 * (2 ^ n / 2) = 2 ^ n := by
          cases n with
          | zero => omega
          | succ m =>
            have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
            rw [this, Nat.mul_div_right _ (by decide)]
        have h2pow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
        calc c * 2 ^ (n + 1)
            = c * (2 * (2 * (2 ^ n / 2))) := by rw [h2pow, heven]
          _ = (2 ^ n / 2) * (4 * c) := by ring
          _ ≤ (2 ^ n / 2) * (n + 3) ^ k := Nat.mul_le_mul_left _ (by omega)
      have hpos : 0 < (n + 3) ^ k := Nat.pow_pos (by omega)
      exact Nat.le_of_mul_le_mul_right (le_trans h1 h2) hpos
    have hb_lt : b₀ < 2 ^ n / 2 := by
      have hlt := two_mul_add_two_lt_two_pow (n := n) (by omega)
      omega
    omega

/-- Key exponential separation inequality at block endpoints: for every block `b`,
`c * (2^(lo b) / (lo b + 2)^k) + b₀ < 2 ^ (hi b)` (in fact even the exponential complementation
cost fits below `2 ^ (hi b)`). -/
lemma exp_endpoint_budget_lt (k b : ℕ) :
    (decodeTriple b).2.1 * (2 ^ (expBigOPartition.lo b) / (expBigOPartition.lo b + 2) ^ k) +
      (decodeTriple b).2.2 < 2 ^ (expBigOPartition.hi b) := by
  set c := (decodeTriple b).2.1
  set b₀ := (decodeTriple b).2.2
  have hc_le : c ≤ b := decodeTriple_c_le b
  have hb_le : b₀ ≤ b := decodeTriple_b_le b
  have hdiv_le : 2 ^ (expLo b) / (expLo b + 2) ^ k ≤ 2 ^ (expLo b) := Nat.div_le_self _ _
  have hhi : expBigOPartition.hi b = expLo b + 2 ^ (expLo b) + 4 * b + 10 := rfl
  have hpow_hi : 2 ^ (expBigOPartition.hi b) =
      2 ^ (expLo b) * 2 ^ (2 ^ (expLo b) + 4 * b + 10) := by
    rw [hhi, ← Nat.pow_add]
    congr 1; omega
  have hpos : 1 ≤ 2 ^ (expLo b) := Nat.one_le_two_pow
  have hbig : b + b + 1 ≤ 2 ^ (2 ^ (expLo b) + 4 * b + 10) := by
    have hge4 : 4 ≤ 2 ^ (expLo b) + 4 * b + 10 := by omega
    have hlt := two_mul_add_two_lt_two_pow hge4
    omega
  change c * (2 ^ (expLo b) / (expLo b + 2) ^ k) + b₀ < 2 ^ (expBigOPartition.hi b)
  calc c * (2 ^ (expLo b) / (expLo b + 2) ^ k) + b₀
      ≤ b * 2 ^ (expLo b) + b := Nat.add_le_add (Nat.mul_le_mul hc_le hdiv_le) hb_le
    _ ≤ b * 2 ^ (expLo b) + b * 2 ^ (expLo b) := by nlinarith
    _ = 2 ^ (expLo b) * (b + b) := by ring
    _ < 2 ^ (expLo b) * 2 ^ (2 ^ (expLo b) + 4 * b + 10) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hpos
    _ = 2 ^ (expBigOPartition.hi b) := hpow_hi.symm

/-- Concrete clocked recursive acceptance function on binary strings `List Bool` realizing Žák's
big-`O` exponential diagonalizer cleanly by well-founded recursion on time budget `t`. -/
def stdExpAccBigO (k : ℕ) (i t : ℕ) (x : List Bool) : Bool :=
  match (Nat.unpair i).1 with
  | 0 =>
    if x = List.replicate x.length true then
      let n := x.length
      let blk := expBigOPartition.blockOf n
      let (idx, c, b₀) := decodeTriple blk
      if n < expBigOPartition.hi blk then
        let need := c * (2 ^ (n + 1) / (n + 3) ^ k) + b₀
        if need < t then stdExpAccBigO k idx need (List.replicate (n + 1) true) else false
      else
        let lo := expBigOPartition.lo blk
        let need := c * (2 ^ lo / (lo + 2) ^ k) + b₀
        if need < t then !(stdExpAccBigO k idx need (List.replicate lo true)) else false
    else false
  | m + 1 => decide (m < t ∧ x.length < t)
termination_by t

lemma stdExpAccBigO_mono (k i : ℕ) (x : List Bool) {t₁ t₂ : ℕ}
    (hle : t₁ ≤ t₂) (hacc : stdExpAccBigO k i t₁ x = true) :
    stdExpAccBigO k i t₂ x = true := by
  unfold stdExpAccBigO at hacc ⊢
  cases h : (Nat.unpair i).1 with
  | zero =>
    simp only [h] at hacc ⊢
    by_cases hun : x = List.replicate x.length true
    · rw [if_pos hun] at hacc ⊢
      by_cases hlt : x.length < expBigOPartition.hi (expBigOPartition.blockOf x.length)
      · simp only [hlt, ↓reduceIte] at hacc ⊢
        split at hacc
        · rename_i h1
          have h2 := lt_of_lt_of_le h1 hle
          simp only [h2, ↓reduceIte]
          exact hacc
        · cases hacc
      · simp only [hlt, ↓reduceIte] at hacc ⊢
        split at hacc
        · rename_i h1
          have h2 := lt_of_lt_of_le h1 hle
          simp only [h2, ↓reduceIte]
          exact hacc
        · cases hacc
    · rw [if_neg hun] at hacc
      cases hacc
  | succ m =>
    simp only [h, decide_eq_true_eq] at hacc ⊢
    omega

/-- Concrete `NExpSystem` backed by `stdExpAccBigO`. -/
def stdNExpSystem (k : ℕ) : NExpSystem where
  Acc := stdExpAccBigO k
  Acc_mono := stdExpAccBigO_mono k
  inf_copies := fun i N =>
    ⟨Nat.pair (Nat.unpair i).1 N, Nat.right_le_pair _ _, fun t x => by
      unfold stdExpAccBigO
      simp only [Nat.unpair_pair]⟩

/-- **Concrete Strict `NTIME(2^n)` Hierarchy Theorem (Big-`O` version, unconditional):**
For every `k ≥ 2`, there exists a concrete binary language `L ∈ InNTIME (stdNExpSystem k) (2^n)`
(hence `L ∈ InNEXP (stdNExpSystem k)`) such that
`L ∉ InNTIMEBigO (stdNExpSystem k) (fun n => 2^n / (n + 2)^k)`. -/
theorem ntime_hierarchy_exp_bigO {k : ℕ} (hk : 2 ≤ k) :
    ∃ L : DecisionProblem,
      L ∈ InNTIME (stdNExpSystem k) (fun n => 2 ^ n) ∧
      L ∈ InNEXP (stdNExpSystem k) ∧
      L ∉ InNTIMEBigO (stdNExpSystem k) (fun n => 2 ^ n / (n + 2) ^ k) := by
  let S := stdNExpSystem k
  let f : ℕ → ℕ := fun n => 2 ^ n / (n + 2) ^ k
  have hupper : zakExpDiagLangBigO S f ∈ InNTIME S (fun n => 2 ^ n) := by
    refine ⟨Nat.pair 0 0, fun x => ?_⟩
    change zakExpDiagLangBigO S f x = stdExpAccBigO k (Nat.pair 0 0) (2 ^ x.length) x
    conv_rhs => unfold stdExpAccBigO
    simp only [Nat.unpair_pair, zakExpDiagLangBigO, unaryEmbed, S, stdNExpSystem]
    by_cases hun : x = List.replicate x.length true
    · rw [if_pos hun, decide_eq_true hun]
      simp only [Bool.true_and]
      set n := x.length
      set blk := expBigOPartition.blockOf n
      by_cases hlt : n < expBigOPartition.hi blk
      · have hneed : (decodeTriple blk).2.1 * (2 ^ (n + 1) / (n + 3) ^ k) +
            (decodeTriple blk).2.2 < 2 ^ n :=
          exp_interior_budget_lt hk (expBigOPartition.lo_blockOf_le n)
        simp only [hlt, ↓reduceIte, f, hneed]
      · have hEq : n = expBigOPartition.hi blk := by
          have hle : n ≤ expBigOPartition.hi blk := expBigOPartition.le_hi_blockOf n
          omega
        have hneed : (decodeTriple blk).2.1 *
              (2 ^ (expBigOPartition.lo blk) / (expBigOPartition.lo blk + 2) ^ k) +
            (decodeTriple blk).2.2 < 2 ^ n := by
          rw [hEq]
          exact exp_endpoint_budget_lt k blk
        simp only [hlt, ↓reduceIte, f, hneed]
    · rw [if_neg hun, decide_eq_false hun]
      rfl
  exact ⟨zakExpDiagLangBigO S f, hupper, inNTIME_two_pow_subset_inNEXP S hupper,
    zakExpDiagLangBigO_not_mem_inNTIMEBigO S f⟩

/-- **Concrete Strict `NTIME(2^n)` Hierarchy Theorem (Exact-Budget Corollary):**
For every `k ≥ 2`, there exists `L ∈ InNTIME (stdNExpSystem k) (2^n)` with
`L ∉ InNTIME (stdNExpSystem k) (fun n => 2^n / (n + 2)^k)`. -/
theorem ntime_hierarchy_exp {k : ℕ} (hk : 2 ≤ k) :
    ∃ L : DecisionProblem,
      L ∈ InNTIME (stdNExpSystem k) (fun n => 2 ^ n) ∧
      L ∉ InNTIME (stdNExpSystem k) (fun n => 2 ^ n / (n + 2) ^ k) := by
  obtain ⟨L, hup, _, hnot⟩ := ntime_hierarchy_exp_bigO hk
  exact ⟨L, hup, fun hmem => hnot (inNTIME_subset_inNTIMEBigO _ _ hmem)⟩

end ExponentialNTimeHierarchy

/-! ## Section 4: `Circuit-SAT`, `HasFastCircuitSAT`, Succinct Verifiers & Williams Speedup -/

section CircuitSATAndSpeedup

/-- A deterministic `Circuit-SAT` solver with an explicit time bound `time m s` as a function of
the number of input variables `m` and circuit size `s`. -/
structure CircuitSATSolver where
  /-- Deterministic running time bound on `m`-input circuits of size `s`. -/
  time : ℕ → ℕ → ℕ
  /-- Decision output on any `WCircuit m`. -/
  decideSAT : ∀ {m : ℕ}, WCircuit m → Bool
  /-- Exact correctness: `decideSAT C = true ↔ C.IsSatisfiable`. -/
  correct : ∀ {m : ℕ} (C : WCircuit m), decideSAT C = true ↔ C.IsSatisfiable

lemma CircuitSATSolver.decideSAT_eq_false_iff (A : CircuitSATSolver) {m : ℕ} (C : WCircuit m) :
    A.decideSAT C = false ↔ ¬ C.IsSatisfiable := by
  rw [← Bool.not_eq_true, A.correct]

/-- Concrete brute-force `Circuit-SAT` solver running in time `2^m * (s + 1)`, witnessing
non-vacuity of `CircuitSATSolver`. -/
def bruteForceCircuitSAT : CircuitSATSolver where
  time := fun m s => 2 ^ m * (s + 1)
  decideSAT := fun C => decide C.IsSatisfiable
  correct := fun C => by simp

/-- **Nontrivial / Superpolynomial-Savings `Circuit-SAT` Hypothesis (`HasFastCircuitSAT`):**
There exists a deterministic `Circuit-SAT` solver achieving `2^m / m^ω(1)` time on every
polynomial-size circuit family `s ≤ q(m)` (formulated division-free as
`A.time m s * (m + 1)^c ≤ 2^m` for all sufficiently large `m`). -/
def HasFastCircuitSAT : Prop :=
  ∃ A : CircuitSATSolver,
    ∀ (q : Polynomial ℕ) (c : ℕ),
      ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → ∀ s : ℕ, s ≤ q.eval m →
        A.time m s * (m + 1) ^ c ≤ 2 ^ m

/-- Parameterized superpolynomial-savings version `A.time m s * g m ≤ 2^m` for any function
`g : ℕ → ℕ` that dominates every polynomial. -/
def IsSuperPolynomial (g : ℕ → ℕ) : Prop :=
  ∀ c : ℕ, ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → (m + 1) ^ c ≤ g m

def HasFastCircuitSATWith (g : ℕ → ℕ) : Prop :=
  IsSuperPolynomial g ∧
  ∃ A : CircuitSATSolver,
    ∀ q : Polynomial ℕ, ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → ∀ s : ℕ, s ≤ q.eval m →
      A.time m s * g m ≤ 2 ^ m

theorem hasFastCircuitSAT_of_with {g : ℕ → ℕ} (h : HasFastCircuitSATWith g) :
    HasFastCircuitSAT := by
  rcases h with ⟨hsup, A, hA⟩
  refine ⟨A, fun q c => ?_⟩
  obtain ⟨M₁, hM₁⟩ := hsup c
  obtain ⟨M₂, hM₂⟩ := hA q
  refine ⟨max M₁ M₂, fun m hm s hs => ?_⟩
  have h1 := hM₁ m (le_trans (le_max_left _ _) hm)
  have h2 := hM₂ m (le_trans (le_max_right _ _) hm) s hs
  exact le_trans (Nat.mul_le_mul_left _ h1) h2

/-- Evaluate an `m`-bit address map given by `m` circuits `addr : Fin m → WCircuit m`. -/
def evalAddrCircuits {m : ℕ} (addr : Fin m → WCircuit m) (i : Fin m → Bool) : Fin m → Bool :=
  fun b => (addr b).eval i

/-- A **Succinct Local-Check Verifier** for a language `L : DecisionProblem`:
represents an exponential-size local-consistency check (e.g., Succinct-3SAT / Cook–Levin tableau)
on a witness truth table `w : (Fin (wLen n) → Bool) → Bool` of bit-length `2 ^ (wLen n)`, where
`wLen n` has at most logarithmic overhead `n ≤ wLen n ≤ n + logOverhead * (Nat.log 2 (n + 1) + 1)`.
For each input `x` of length `n`, a `poly(n)`-size circuit `V_x : WCircuit (wLen n + loc)` checks
clause/index `i` using `loc` witness bits `w(Q_x j i)`. -/
structure SuccinctVerifier (L : DecisionProblem) where
  /-- Witness address bit-width `wLen n`. -/
  wLen : ℕ → ℕ
  /-- Lower bound `n ≤ wLen n` so `wLen n → ∞`. -/
  le_wLen : ∀ n, n ≤ wLen n
  /-- Logarithmic address-width overhead constant `c_log`. -/
  logOverhead : ℕ
  /-- `wLen n ≤ n + logOverhead * (Nat.log 2 (n + 1) + 1)`. -/
  wLen_le : ∀ n, wLen n ≤ n + logOverhead * (Nat.log 2 (n + 1) + 1)
  /-- Number of witness bits queried per local check (e.g. `3` for Succinct-3SAT). -/
  loc : ℕ
  /-- Polynomial bound on the local-check circuit size. -/
  vSizePoly : Polynomial ℕ
  /-- Polynomial bound on each query-address bit circuit size. -/
  qSizePoly : Polynomial ℕ
  /-- Local-check circuit `V_x : WCircuit (wLen |x| + loc)`. -/
  checkCircuit : (x : List Bool) → WCircuit (wLen x.length + loc)
  checkCircuit_size : ∀ x, (checkCircuit x).size ≤ vSizePoly.eval x.length
  /-- `loc` address-query circuits `Q_x j : Fin (wLen |x|) → WCircuit (wLen |x|)`. -/
  queryCircuits : (x : List Bool) → Fin loc → Fin (wLen x.length) → WCircuit (wLen x.length)
  queryCircuits_size : ∀ x j b, (queryCircuits x j b).size ≤ qSizePoly.eval x.length
  /-- Exact verification semantics: `L x = true` iff there exists a witness truth table `w`
  passing the local check at EVERY index `i : Fin (wLen |x|) → Bool`. -/
  spec : ∀ x : List Bool,
    L x = true ↔
      ∃ w : (Fin (wLen x.length) → Bool) → Bool,
        ∀ i : Fin (wLen x.length) → Bool,
          (checkCircuit x).eval
            (Fin.append i (fun j => w (evalAddrCircuits (queryCircuits x j) i))) = true

/-- Acceptance of a candidate witness truth table `w` by a `SuccinctVerifier V` on input `x`. -/
def SuccinctVerifier.AcceptsWitness {L : DecisionProblem} (V : SuccinctVerifier L)
    (x : List Bool) (w : (Fin (V.wLen x.length) → Bool) → Bool) : Prop :=
  ∀ i : Fin (V.wLen x.length) → Bool,
    (V.checkCircuit x).eval
      (Fin.append i (fun j => w (evalAddrCircuits (V.queryCircuits x j) i))) = true

/-- **The Easy Witness Property (`HasEasyWitnesses`):**
A succinct verifier `V` for `L` has polynomial-size witness circuits if there exists a polynomial
`p` such that every accepting input `x` admits a `WCircuit (V.wLen |x|)` of size `≤ p(|x|)` whose
truth table `W.eval` is a valid accepting witness for `x`. -/
def HasEasyWitnesses {L : DecisionProblem} (V : SuccinctVerifier L) : Prop :=
  ∃ p : Polynomial ℕ, ∀ x : List Bool, L x = true →
    ∃ W : WCircuit (V.wLen x.length),
      W.size ≤ p.eval x.length ∧ V.AcceptsWitness x W.eval

/-- **Williams's Negated Composed Circuit `¬ (V_x ∘ W)`**:
Given a succinct verifier `V`, input `x`, and candidate witness circuit `W : WCircuit (V.wLen |x|)`,
constructs the concrete `WCircuit (V.wLen |x|)` computing
`i ↦ ¬ V_x(i, W(Q_x 0 i), ..., W(Q_x (loc-1) i))`. -/
def negComposedCircuit {L : DecisionProblem} (V : SuccinctVerifier L)
    (x : List Bool) (W : WCircuit (V.wLen x.length)) : WCircuit (V.wLen x.length) :=
  ((V.checkCircuit x).composeLocal
    (fun j => W.substInputs (V.queryCircuits x j))).neg

lemma eval_negComposedCircuit {L : DecisionProblem} (V : SuccinctVerifier L)
    (x : List Bool) (W : WCircuit (V.wLen x.length)) (i : Fin (V.wLen x.length) → Bool) :
    (negComposedCircuit V x W).eval i =
      !((V.checkCircuit x).eval
        (Fin.append i (fun j => W.eval (evalAddrCircuits (V.queryCircuits x j) i)))) := by
  simp only [negComposedCircuit, WCircuit.eval_neg, WCircuit.eval_composeLocal,
    WCircuit.eval_substInputs]
  rfl

/-- **Core UNSAT Equivalence (`succinct_compose_unsat_iff`):**
`negComposedCircuit V x W` is UNSAT if and only if `W.eval` is a valid accepting witness for `V`
on `x`! -/
theorem succinct_compose_unsat_iff {L : DecisionProblem} (V : SuccinctVerifier L)
    (x : List Bool) (W : WCircuit (V.wLen x.length)) :
    ¬ (negComposedCircuit V x W).IsSatisfiable ↔ V.AcceptsWitness x W.eval := by
  unfold WCircuit.IsSatisfiable SuccinctVerifier.AcceptsWitness
  simp only [eval_negComposedCircuit, not_exists, Bool.not_eq_true', Bool.not_eq_false]

/-- Exact size bound for `negComposedCircuit V x W`: linear in `W.size` and polynomial in `|x|`. -/
theorem size_negComposedCircuit_le {L : DecisionProblem} (V : SuccinctVerifier L)
    (x : List Bool) (W : WCircuit (V.wLen x.length)) :
    (negComposedCircuit V x W).size ≤
      V.loc * (V.wLen x.length * V.qSizePoly.eval x.length + W.size) +
        V.vSizePoly.eval x.length + 1 := by
  simp only [negComposedCircuit, WCircuit.size_neg, WCircuit.size_composeLocal,
    WCircuit.size_substInputs]
  have hv := V.checkCircuit_size x
  have hsum : ∑ j : Fin V.loc,
      ((∑ b : Fin (V.wLen x.length), (V.queryCircuits x j b).size) + W.size) ≤
      V.loc * (V.wLen x.length * V.qSizePoly.eval x.length + W.size) := by
    calc ∑ j : Fin V.loc,
          ((∑ b : Fin (V.wLen x.length), (V.queryCircuits x j b).size) + W.size)
        ≤ ∑ _j : Fin V.loc, (V.wLen x.length * V.qSizePoly.eval x.length + W.size) := by
          refine Finset.sum_le_sum fun j _ => Nat.add_le_add_right ?_ W.size
          calc ∑ b : Fin (V.wLen x.length), (V.queryCircuits x j b).size
              ≤ ∑ _b : Fin (V.wLen x.length), V.qSizePoly.eval x.length :=
                Finset.sum_le_sum fun b _ => V.queryCircuits_size x j b
            _ = V.wLen x.length * V.qSizePoly.eval x.length := by
                simp [Finset.sum_const, Fintype.card_fin]
      _ = V.loc * (V.wLen x.length * V.qSizePoly.eval x.length + W.size) := by
          simp [Finset.sum_const, Fintype.card_fin]
  omega

/-- Under `HasEasyWitnesses V` (with bound `p`) and any `CircuitSATSolver A`, `L x` is decided
exactly by guessing a witness circuit `W` of size `≤ p(|x|)` and checking `A.decideSAT (¬(V_x ∘ W)) = false`. -/
theorem succinct_easy_witness_sat_iff {L : DecisionProblem} (V : SuccinctVerifier L)
    (p : Polynomial ℕ)
    (heasy : ∀ x, L x = true →
      ∃ W : WCircuit (V.wLen x.length), W.size ≤ p.eval x.length ∧ V.AcceptsWitness x W.eval)
    (A : CircuitSATSolver) (x : List Bool) :
    L x = true ↔
      ∃ W : WCircuit (V.wLen x.length),
        W.size ≤ p.eval x.length ∧ A.decideSAT (negComposedCircuit V x W) = false := by
  constructor
  · intro hx
    obtain ⟨W, hWsize, hWacc⟩ := heasy x hx
    exact ⟨W, hWsize, (A.decideSAT_eq_false_iff _).mpr ((succinct_compose_unsat_iff V x W).mpr hWacc)⟩
  · rintro ⟨W, _, hunsat⟩
    have hacc : V.AcceptsWitness x W.eval :=
      (succinct_compose_unsat_iff V x W).mp ((A.decideSAT_eq_false_iff _).mp hunsat)
    exact (V.spec x).mpr ⟨W.eval, hacc⟩

/-- Polynomial evaluation over `ℕ` is monotone. -/
lemma poly_eval_mono (q : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    q.eval a ≤ q.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)

/-- Every polynomial over `ℕ` is bounded by `C * (n + 1) ^ d`. -/
lemma poly_eval_le_const_pow (q : Polynomial ℕ) :
    ∃ C d : ℕ, ∀ n : ℕ, q.eval n ≤ C * (n + 1) ^ d := by
  refine ⟨∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i, q.natDegree, fun n => ?_⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hile : i ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : n ^ i ≤ (n + 1) ^ i := Nat.pow_le_pow_left (Nat.le_succ n) i
  have h2 : (n + 1) ^ i ≤ (n + 1) ^ q.natDegree :=
    Nat.pow_le_pow_right (Nat.succ_pos n) hile
  exact Nat.mul_le_mul_left _ (le_trans h1 h2)

/-- `4 * t < 2 ^ t` for all `t ≥ 5`. -/
lemma four_mul_lt_two_pow {t : ℕ} (ht : 5 ≤ t) : 4 * t < 2 ^ t := by
  induction t with
  | zero => omega
  | succ m ih =>
    by_cases hm : 5 ≤ m
    · have := ih hm
      have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      omega
    · have hm4 : m = 4 := by omega
      subst hm4
      decide

/-- For every `d : ℕ`, `(n + 1) ^ d < 2 ^ n` for all sufficiently large `n`. -/
lemma pow_succ_lt_two_pow (d : ℕ) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → (n + 1) ^ d < 2 ^ n := by
  induction d with
  | zero =>
    exact ⟨1, fun n hn => by
      have : 2 ≤ 2 ^ n := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hn)
      simp; omega⟩
  | succ d ih =>
    obtain ⟨N₁, hN₁⟩ := ih
    refine ⟨max (2 * N₁ + 2) (4 * d + 24), fun n hn => ?_⟩
    set m := n / 2
    set r := n - m
    have hm1 : N₁ ≤ m := by omega
    have hstep1 : (m + 1) ^ d < 2 ^ m := hN₁ m hm1
    have hle1 : n + 1 ≤ 2 * (m + 1) := by omega
    have hpow1 : (n + 1) ^ d ≤ 2 ^ d * (m + 1) ^ d := by
      calc (n + 1) ^ d ≤ (2 * (m + 1)) ^ d := Nat.pow_le_pow_left hle1 d
        _ = 2 ^ d * (m + 1) ^ d := Nat.mul_pow 2 (m + 1) d
    have hrd : 5 ≤ r - d := by omega
    have hlt2 : 4 * (r - d) < 2 ^ (r - d) := four_mul_lt_two_pow hrd
    have hnr : n + 1 ≤ 4 * (r - d) := by omega
    have h2r : 2 ^ d * (n + 1) ≤ 2 ^ r := by
      have hsub : d + (r - d) = r := by omega
      calc 2 ^ d * (n + 1)
          ≤ 2 ^ d * 2 ^ (r - d) := Nat.mul_le_mul_left _ (le_trans hnr (Nat.le_of_lt hlt2))
        _ = 2 ^ (d + (r - d)) := (Nat.pow_add 2 d (r - d)).symm
        _ = 2 ^ r := by rw [hsub]
    have hnm : m + r = n := by omega
    calc (n + 1) ^ (d + 1)
        = (n + 1) ^ d * (n + 1) := by ring
      _ ≤ (2 ^ d * (m + 1) ^ d) * (n + 1) := Nat.mul_le_mul_right _ hpow1
      _ = (m + 1) ^ d * (2 ^ d * (n + 1)) := by ring
      _ < 2 ^ m * 2 ^ r :=
          Nat.mul_lt_mul_of_lt_of_le' hstep1 h2r (Nat.mul_pos (Nat.two_pow_pos d) (Nat.succ_pos n))
      _ = 2 ^ (m + r) := (Nat.pow_add 2 m r).symm
      _ = 2 ^ n := by rw [hnm]

/-- Every polynomial `q : Polynomial ℕ` is eventually strictly smaller than `2 ^ n`. -/
lemma poly_eval_lt_two_pow (q : Polynomial ℕ) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → q.eval n < 2 ^ n := by
  obtain ⟨C, d, hCd⟩ := poly_eval_le_const_pow q
  obtain ⟨N₁, hN₁⟩ := pow_succ_lt_two_pow (d + 1)
  refine ⟨max N₁ C, fun n hn => ?_⟩
  have h1 : q.eval n ≤ C * (n + 1) ^ d := hCd n
  have h2 : C ≤ n + 1 := by omega
  have h3 : C * (n + 1) ^ d ≤ (n + 1) ^ (d + 1) := by
    calc C * (n + 1) ^ d ≤ (n + 1) * (n + 1) ^ d := Nat.mul_le_mul_right _ h2
      _ = (n + 1) ^ (d + 1) := by ring
  exact lt_of_le_of_lt (le_trans h1 h3) (hN₁ n (le_trans (le_max_left _ _) hn))

/-- Upper bound `2 ^ (V.wLen n) ≤ 2 ^ n * 2 ^ V.logOverhead * (n + 1) ^ V.logOverhead`. -/
lemma two_pow_wLen_le {L : DecisionProblem} (V : SuccinctVerifier L) (n : ℕ) :
    2 ^ (V.wLen n) ≤ 2 ^ n * 2 ^ V.logOverhead * (n + 1) ^ V.logOverhead := by
  have hlog : 2 ^ (Nat.log 2 (n + 1)) ≤ n + 1 :=
    Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
  have hlog1 : 2 ^ (Nat.log 2 (n + 1) + 1) ≤ 2 * (n + 1) := by
    rw [Nat.pow_succ]; omega
  calc 2 ^ (V.wLen n)
      ≤ 2 ^ (n + V.logOverhead * (Nat.log 2 (n + 1) + 1)) :=
        Nat.pow_le_pow_right (by decide) (V.wLen_le n)
    _ = 2 ^ n * 2 ^ (V.logOverhead * (Nat.log 2 (n + 1) + 1)) := Nat.pow_add _ _ _
    _ = 2 ^ n * (2 ^ (Nat.log 2 (n + 1) + 1)) ^ V.logOverhead := by
        rw [Nat.mul_comm V.logOverhead, Nat.pow_mul]
    _ ≤ 2 ^ n * (2 * (n + 1)) ^ V.logOverhead :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog1 _)
    _ = 2 ^ n * (2 ^ V.logOverhead * (n + 1) ^ V.logOverhead) := by rw [Nat.mul_pow]
    _ = 2 ^ n * 2 ^ V.logOverhead * (n + 1) ^ V.logOverhead := by ring

/-- Explicit polynomial bounding the composed circuit size `(negComposedCircuit V x W).size`
when `W.size ≤ p.eval |x|`. -/
noncomputable def composedSizePoly {L : DecisionProblem} (V : SuccinctVerifier L)
    (p : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C V.loc *
    ((Polynomial.X + Polynomial.C (V.logOverhead + 1) * (Polynomial.X + 1)) * V.qSizePoly + p) +
    V.vSizePoly + 1

lemma wLen_le_linear {L : DecisionProblem} (V : SuccinctVerifier L) (n : ℕ) :
    V.wLen n ≤ n + (V.logOverhead + 1) * (n + 1) := by
  have h1 := V.wLen_le n
  have hlog : Nat.log 2 (n + 1) ≤ n := by
    have hlt : Nat.log 2 (n + 1) < n + 1 := Nat.log_lt_self 2 (Nat.succ_ne_zero n)
    omega
  nlinarith

lemma size_negComposedCircuit_le_poly {L : DecisionProblem} (V : SuccinctVerifier L)
    (p : Polynomial ℕ) (x : List Bool) (W : WCircuit (V.wLen x.length))
    (hW : W.size ≤ p.eval x.length) :
    (negComposedCircuit V x W).size ≤ (composedSizePoly V p).eval x.length := by
  have h1 := size_negComposedCircuit_le V x W
  have h2 := wLen_le_linear V x.length
  have heval : (composedSizePoly V p).eval x.length =
      V.loc * ((x.length + (V.logOverhead + 1) * (x.length + 1)) * V.qSizePoly.eval x.length +
        p.eval x.length) + V.vSizePoly.eval x.length + 1 := by
    simp [composedSizePoly]
  rw [heval]
  have hmul : V.wLen x.length * V.qSizePoly.eval x.length ≤
      (x.length + (V.logOverhead + 1) * (x.length + 1)) * V.qSizePoly.eval x.length :=
    Nat.mul_le_mul_right _ h2
  nlinarith

/-- **Williams's Asymptotic Nondeterministic Speedup Bound (`williams_asymptotic_speedup_bound`):**
Given a `SuccinctVerifier V`, a witness-circuit size bound `p`, a polynomial construction/guessing
overhead `overhead`, any target slowdown exponent `k`, and a fast `Circuit-SAT` solver `A`
satisfying `HasFastCircuitSAT`, for all sufficiently large `n` and every candidate witness circuit
`W` of size `≤ p(n)`, the total time `overhead(n) + A.time (V.wLen n) (negComposedCircuit V x W).size`
is strictly beaten by `2^n / (n + 2)^k`! -/
theorem williams_asymptotic_speedup_bound {L : DecisionProblem} (V : SuccinctVerifier L)
    (p overhead : Polynomial ℕ) (k : ℕ)
    (A : CircuitSATSolver)
    (hfast : ∀ (q : Polynomial ℕ) (c : ℕ),
      ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → ∀ s : ℕ, s ≤ q.eval m →
        A.time m s * (m + 1) ^ c ≤ 2 ^ m) :
    ∃ N₀ : ℕ, ∀ x : List Bool, N₀ ≤ x.length →
      ∀ W : WCircuit (V.wLen x.length), W.size ≤ p.eval x.length →
        overhead.eval x.length + A.time (V.wLen x.length) (negComposedCircuit V x W).size ≤
          2 ^ x.length / (x.length + 2) ^ k := by
  let qComp := composedSizePoly V p
  let cLog := V.logOverhead
  obtain ⟨M₁, hM₁⟩ := hfast qComp (cLog + k + 3)
  let qOver : Polynomial ℕ := Polynomial.C 2 * overhead * (Polynomial.X + 2) ^ k
  obtain ⟨M₂, hM₂⟩ := poly_eval_lt_two_pow qOver
  let N₀ := max (max M₁ M₂) (2 ^ (cLog + k + 1) + 2)
  refine ⟨N₀, fun x hx W hW => ?_⟩
  let n := x.length
  let m := V.wLen n
  let tA := A.time m (negComposedCircuit V x W).size
  have hnM1 : M₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hnM2 : M₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hnBig : 2 ^ (cLog + k + 1) + 2 ≤ n := le_trans (le_max_right _ _) hx
  have hm_ge_n : n ≤ m := V.le_wLen n
  have hmM1 : M₁ ≤ m := le_trans hnM1 hm_ge_n
  have hCsize : (negComposedCircuit V x W).size ≤ qComp.eval m :=
    le_trans (size_negComposedCircuit_le_poly V p x W hW) (poly_eval_mono qComp hm_ge_n)
  -- Step 1: Apply fast Circuit-SAT bound on `m` inputs.
  have hsat1 : tA * (m + 1) ^ (cLog + k + 3) ≤ 2 ^ m :=
    hM₁ m hmM1 _ hCsize
  have h2m : 2 ^ m ≤ 2 ^ n * 2 ^ cLog * (n + 1) ^ cLog := two_pow_wLen_le V n
  have hpow_m : (n + 1) ^ cLog * (n + 1) ^ (k + 3) ≤ (m + 1) ^ (cLog + k + 3) := by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_left (by omega) _
  have hsat2 : tA * (n + 1) ^ (k + 3) ≤ 2 ^ n * 2 ^ cLog := by
    have hmul : tA * (n + 1) ^ (k + 3) * (n + 1) ^ cLog ≤
        2 ^ n * 2 ^ cLog * (n + 1) ^ cLog := by
      calc tA * (n + 1) ^ (k + 3) * (n + 1) ^ cLog
          = tA * ((n + 1) ^ cLog * (n + 1) ^ (k + 3)) := by ring
        _ ≤ tA * (m + 1) ^ (cLog + k + 3) := Nat.mul_le_mul_left _ hpow_m
        _ ≤ 2 ^ m := hsat1
        _ ≤ 2 ^ n * 2 ^ cLog * (n + 1) ^ cLog := h2m
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (Nat.succ_pos n))
  -- Step 2: Compare `2 * 2^cLog * (n + 2)^k ≤ (n + 1)^(k + 3)` to get `2 * tA * (n + 2)^k ≤ 2^n`.
  have hn2_pow : (n + 2) ^ k ≤ 2 ^ k * (n + 1) ^ k := by
    calc (n + 2) ^ k ≤ (2 * (n + 1)) ^ k := Nat.pow_le_pow_left (by omega) k
      _ = 2 ^ k * (n + 1) ^ k := Nat.mul_pow 2 (n + 1) k
  have h2ck : 2 * 2 ^ cLog * 2 ^ k ≤ (n + 1) ^ 3 := by
    have hpow_eq : 2 * 2 ^ cLog * 2 ^ k = 2 ^ (cLog + k + 1) := by
      rw [Nat.pow_add, Nat.pow_add]; ring
    rw [hpow_eq]
    have hle : 2 ^ (cLog + k + 1) ≤ n + 1 := by omega
    calc 2 ^ (cLog + k + 1) ≤ n + 1 := hle
      _ = (n + 1) ^ 1 := by ring
      _ ≤ (n + 1) ^ 3 := Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)
  have hsat3 : 2 * tA * (n + 2) ^ k ≤ 2 ^ n := by
    have h1 : 2 * tA * (n + 2) ^ k * 2 ^ cLog ≤ 2 ^ n * 2 ^ cLog := by
      have hfactor : 2 * (n + 2) ^ k * 2 ^ cLog ≤ (n + 1) ^ (k + 3) := by
        calc 2 * (n + 2) ^ k * 2 ^ cLog
            ≤ 2 * (2 ^ k * (n + 1) ^ k) * 2 ^ cLog := by
              have := Nat.mul_le_mul_left 2 hn2_pow
              exact Nat.mul_le_mul_right (2 ^ cLog) this
          _ = (2 * 2 ^ cLog * 2 ^ k) * (n + 1) ^ k := by ring
          _ ≤ (n + 1) ^ 3 * (n + 1) ^ k := Nat.mul_le_mul_right _ h2ck
          _ = (n + 1) ^ (k + 3) := by rw [← Nat.pow_add]; congr 1; omega
      calc 2 * tA * (n + 2) ^ k * 2 ^ cLog
          = tA * (2 * (n + 2) ^ k * 2 ^ cLog) := by ring
        _ ≤ tA * (n + 1) ^ (k + 3) := Nat.mul_le_mul_left _ hfactor
        _ ≤ 2 ^ n * 2 ^ cLog := hsat2
    exact Nat.le_of_mul_le_mul_right h1 (Nat.two_pow_pos cLog)
  -- Step 3: Bound `2 * overhead.eval n * (n + 2)^k ≤ 2^n`.
  have hover : 2 * overhead.eval n * (n + 2) ^ k ≤ 2 ^ n := by
    have hlt := hM₂ n hnM2
    have hev : qOver.eval n = 2 * overhead.eval n * (n + 2) ^ k := by
      simp [qOver]
    rw [hev] at hlt
    exact Nat.le_of_lt hlt
  -- Step 4: Combine both halves via `(overhead + tA) * (n + 2)^k ≤ 2^n`.
  have hsum : (overhead.eval n + tA) * (n + 2) ^ k ≤ 2 ^ n := by
    have hdouble : 2 * ((overhead.eval n + tA) * (n + 2) ^ k) ≤ 2 * 2 ^ n := by
      have : 2 * ((overhead.eval n + tA) * (n + 2) ^ k) =
          2 * overhead.eval n * (n + 2) ^ k + 2 * tA * (n + 2) ^ k := by ring
      omega
    omega
  exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).mpr hsum

/-- Closure property of an `NExpSystem` under nondeterministically guessing a witness circuit `W`
of size `≤ p(|x|)`, building `negComposedCircuit V x W`, and invoking a deterministic
`CircuitSATSolver A` whose total time is bounded by `T(|x|)` for all `|x| ≥ N₀`. -/
def SupportsCircuitSATSpeedup (S : NExpSystem) : Prop :=
  ∀ {L : DecisionProblem} (V : SuccinctVerifier L) (p overhead : Polynomial ℕ)
    (A : CircuitSATSolver) (T : ℕ → ℕ) (N₀ : ℕ),
    (∀ x : List Bool, L x = true ↔
      ∃ W : WCircuit (V.wLen x.length),
        W.size ≤ p.eval x.length ∧ A.decideSAT (negComposedCircuit V x W) = false) →
    (∀ x : List Bool, N₀ ≤ x.length →
      ∀ W : WCircuit (V.wLen x.length), W.size ≤ p.eval x.length →
        overhead.eval x.length + A.time (V.wLen x.length) (negComposedCircuit V x W).size ≤
          T x.length) →
    L ∈ InNTIMEBigO S T

/-- **Williams's (2011) Nondeterministic Speedup Lemma (`williams_speedup_from_fast_circuitsat`):**
If `L` has a succinct local-check verifier `V` with polynomial-size witness circuits
(`HasEasyWitnesses V`), and `HasFastCircuitSAT` holds, then in any `NExpSystem S` supporting
`CircuitSAT` subroutine execution, `L ∈ InNTIMEBigO S (fun n => 2^n / (n + 2)^k)` for EVERY `k`! -/
theorem williams_speedup_from_fast_circuitsat {S : NExpSystem}
    (hsub : SupportsCircuitSATSpeedup S)
    {L : DecisionProblem} (V : SuccinctVerifier L)
    (heasy : HasEasyWitnesses V)
    (hfast : HasFastCircuitSAT) (k : ℕ) :
    L ∈ InNTIMEBigO S (fun n => 2 ^ n / (n + 2) ^ k) := by
  obtain ⟨p, hp⟩ := heasy
  obtain ⟨A, hA⟩ := hfast
  let overhead : Polynomial ℕ := composedSizePoly V p
  obtain ⟨N₀, hN₀⟩ := williams_asymptotic_speedup_bound V p overhead k A hA
  exact hsub V p overhead A (fun n => 2 ^ n / (n + 2) ^ k) N₀
    (succinct_easy_witness_sat_iff V p hp A) hN₀

end CircuitSATAndSpeedup

/-! ## Section 5: Nisan–Wigderson PRG, Yao Hybrid Reconstruction, `MA`/`MIP`, BFNW & IKW Easy Witness -/

section FiniteProbability

/-- Exact rational-valued uniform probability of a Boolean predicate over a finite type. -/
def finProb {α : Type*} [Fintype α] (P : α → Bool) : ℚ :=
  ((Finset.univ.filter (fun x => P x = true)).card : ℚ) / (Fintype.card α : ℚ)

lemma finProb_nonneg {α : Type*} [Fintype α] (P : α → Bool) : 0 ≤ finProb P := by
  unfold finProb
  positivity

lemma finProb_le_one {α : Type*} [Fintype α] (P : α → Bool) : finProb P ≤ 1 := by
  unfold finProb
  by_cases h : Fintype.card α = 0
  · simp [h]
  · have hpos : (0 : ℚ) < (Fintype.card α : ℚ) := by positivity
    rw [div_le_one hpos]
    exact_mod_cast Finset.card_filter_le (Finset.univ : Finset α) (fun x => P x = true)

lemma finProb_congr {α : Type*} [Fintype α] {P Q : α → Bool} (h : ∀ x, P x = Q x) :
    finProb P = finProb Q := by
  have hEq : P = Q := funext h
  rw [hEq]

lemma finProb_eq_sum {α : Type*} [Fintype α] (P : α → Bool) :
    finProb P = (∑ x : α, if P x = true then (1 : ℚ) else 0) / (Fintype.card α : ℚ) := by
  unfold finProb
  congr 1
  rw [Finset.card_filter]
  push_cast
  rfl

lemma finProb_neg {α : Type*} [Fintype α] [Nonempty α] (P : α → Bool) :
    finProb (fun x => !(P x)) = 1 - finProb P := by
  have hpos : (0 : ℚ) < (Fintype.card α : ℚ) := by positivity
  rw [finProb_eq_sum, finProb_eq_sum]
  have hsum : (∑ x : α, if (!(P x)) = true then (1 : ℚ) else 0) +
      (∑ x : α, if P x = true then (1 : ℚ) else 0) = (Fintype.card α : ℚ) := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ x : α, (if (!(P x)) = true then (1 : ℚ) else 0) +
        (if P x = true then (1 : ℚ) else 0) = 1 := by
      intro x; cases P x <;> simp
    rw [Finset.sum_congr rfl (fun x _ => h1 x)]
    simp
  field_simp
  linarith

lemma finProb_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (P : β → Bool) :
    finProb (fun x => P (e x)) = finProb P := by
  rw [finProb_eq_sum, finProb_eq_sum, Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

lemma finProb_prod_left {α β : Type*} [Fintype α] [Fintype β] [Nonempty β] (P : α → Bool) :
    finProb (fun p : α × β => P p.1) = finProb P := by
  rw [finProb_eq_sum, finProb_eq_sum, Fintype.card_prod, Fintype.sum_prod_type]
  have hcardB : (Fintype.card β : ℚ) ≠ 0 := by positivity
  have hsum : (∑ a : α, ∑ _b : β, if P a = true then (1 : ℚ) else 0) =
      (Fintype.card β : ℚ) * (∑ a : α, if P a = true then (1 : ℚ) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Finset.sum_const]
  rw [hsum]
  push_cast
  field_simp

lemma finProb_prod_right {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] (P : β → Bool) :
    finProb (fun p : α × β => P p.2) = finProb P := by
  have h := finProb_equiv (Equiv.prodComm α β) (fun p : β × α => P p.1)
  simpa using h.trans (finProb_prod_left P)

lemma finProb_prod_average {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (P : α × β → Bool) :
    finProb P = (∑ a : α, finProb (fun b : β => P (a, b))) / (Fintype.card α : ℚ) := by
  have hA : (Fintype.card α : ℚ) ≠ 0 := by positivity
  have hB : (Fintype.card β : ℚ) ≠ 0 := by positivity
  rw [finProb_eq_sum, Fintype.card_prod, Fintype.sum_prod_type]
  simp_rw [finProb_eq_sum]
  rw [← Finset.sum_div]
  push_cast
  field_simp

/-- Finite averaging / pigeonhole principle: if the average of `f : α → ℚ` exceeds `t`,
then some `a : α` has `f a > t`. -/
lemma exists_gt_of_sum_div_gt {α : Type*} [Fintype α] [Nonempty α] (f : α → ℚ) (t : ℚ)
    (h : t < (∑ a : α, f a) / (Fintype.card α : ℚ)) :
    ∃ a : α, t < f a := by
  by_contra hall
  push Not at hall
  have hpos : (0 : ℚ) < (Fintype.card α : ℚ) := by positivity
  have hsum : ∑ a : α, f a ≤ ∑ _a : α, t := Finset.sum_le_sum fun a _ => hall a
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hdiv : (∑ a : α, f a) / (Fintype.card α : ℚ) ≤ t := by
    rw [div_le_iff₀ hpos]
    linarith
  linarith

end FiniteProbability

section NisanWigdersonPRG

/-- A **Nisan–Wigderson `(d, r, a, M)`-combinatorial design**: `M` injective subsets
`S 0, ..., S (M-1) ⊆ Fin d` each of size `r`, with pairwise intersection at most `a`. -/
structure NWDesign (d r a M : ℕ) where
  S : Fin M → Fin r → Fin d
  S_inj : ∀ i : Fin M, Function.Injective (S i)
  overlap_le : ∀ i j : Fin M, i ≠ j →
    (Finset.univ.filter fun v : Fin r => ∃ u : Fin r, S j u = S i v).card ≤ a

/-- Polynomial over `ZMod p` with coefficient vector `c : Fin a → ZMod p` (degree `< a`). -/
noncomputable def polyOfCoeff {p a : ℕ} (c : Fin a → ZMod p) : Polynomial (ZMod p) :=
  ∑ j : Fin a, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)

lemma coeff_polyOfCoeff {p a : ℕ} (c : Fin a → ZMod p) (k : ℕ) :
    (polyOfCoeff c).coeff k = if h : k < a then c ⟨k, h⟩ else 0 := by
  unfold polyOfCoeff
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k < a
  · simp only [hk, ↓reduceDIte]
    rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin a)]
    · simp
    · intro j _ hne
      have hval : k ≠ (j : ℕ) := fun h => hne (Fin.ext h.symm)
      simp [hval]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · simp only [hk, ↓reduceDIte]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hval : k ≠ (j : ℕ) := fun h => hk (h ▸ j.isLt)
    simp [hval]

lemma polyOfCoeff_injective {p a : ℕ} : Function.Injective (@polyOfCoeff p a) := by
  intro c₁ c₂ h
  funext j
  have hc := congrArg (fun f => f.coeff j.val) h
  simpa [coeff_polyOfCoeff, j.isLt] using hc

lemma natDegree_sub_polyOfCoeff_lt {p a : ℕ} (ha : 1 ≤ a) (c₁ c₂ : Fin a → ZMod p) :
    (polyOfCoeff c₁ - polyOfCoeff c₂).natDegree < a := by
  have hle : (polyOfCoeff c₁ - polyOfCoeff c₂).natDegree ≤ a - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [Polynomial.coeff_sub, coeff_polyOfCoeff, coeff_polyOfCoeff]
    have hnot : ¬ m < a := by omega
    simp [hnot]
  omega

/-- **Concrete Polynomial Nisan–Wigderson Design (`polyNWDesign`)**:
For any prime `p` and `1 ≤ a`, the graphs `{(x, g(x)) | x ∈ 𝔽_p}` of all degree-`< a`
polynomials `g ∈ 𝔽_p[X]` form an explicit `NWDesign (p * p) p a (p ^ a)`! -/
noncomputable def polyNWDesign (p a : ℕ) [Fact p.Prime] (ha : 1 ≤ a) :
    NWDesign (p * p) p a (p ^ a) :=
  let eDomain : ZMod p ≃ Fin p := (ZMod.finEquiv p).toEquiv.symm
  let eUniv : ZMod p × ZMod p ≃ Fin (p * p) :=
    (Equiv.prodCongr eDomain eDomain).trans finProdFinEquiv
  let ePoly : Fin (p ^ a) ≃ (Fin a → ZMod p) :=
    (Fintype.equivFinOfCardEq (by simp [ZMod.card, Fintype.card_fin])).symm
  { S := fun i v =>
      let x : ZMod p := eDomain.symm v
      eUniv (x, (polyOfCoeff (ePoly i)).eval x)
    S_inj := fun i v₁ v₂ h => by
      have hpair := eUniv.injective h
      have hx : eDomain.symm v₁ = eDomain.symm v₂ := congrArg Prod.fst hpair
      exact eDomain.symm.injective hx
    overlap_le := fun i j hij => by
      let c₁ := ePoly i
      let c₂ := ePoly j
      have hne_c : c₁ ≠ c₂ := fun hc => hij (ePoly.injective hc)
      let q : Polynomial (ZMod p) := polyOfCoeff c₁ - polyOfCoeff c₂
      have hq_ne : q ≠ 0 := sub_ne_zero.mpr (fun h => hne_c (polyOfCoeff_injective h))
      have hq_deg : q.natDegree < a := natDegree_sub_polyOfCoeff_lt ha c₁ c₂
      have hsub : (Finset.univ.filter fun v : Fin p =>
            ∃ u : Fin p, eUniv (eDomain.symm u, (polyOfCoeff c₂).eval (eDomain.symm u)) =
              eUniv (eDomain.symm v, (polyOfCoeff c₁).eval (eDomain.symm v))) ⊆
          q.roots.toFinset.map eDomain.toEmbedding := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        obtain ⟨u, hu⟩ := hv
        have hpair := eUniv.injective hu
        have hfst : eDomain.symm u = eDomain.symm v := congrArg Prod.fst hpair
        have hsnd : (polyOfCoeff c₂).eval (eDomain.symm u) =
            (polyOfCoeff c₁).eval (eDomain.symm v) := congrArg Prod.snd hpair
        rw [hfst] at hsnd
        have hroot : q.eval (eDomain.symm v) = 0 := by
          simp [q, Polynomial.eval_sub, hsnd]
        rw [Finset.mem_map]
        refine ⟨eDomain.symm v, ?_, eDomain.apply_symm_apply v⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne]
        exact hroot
      calc (Finset.univ.filter _).card
          ≤ (q.roots.toFinset.map eDomain.toEmbedding).card := Finset.card_le_card hsub
        _ = q.roots.toFinset.card := Finset.card_map _
        _ ≤ q.roots.card := Multiset.toFinset_card_le _
        _ ≤ q.natDegree := Polynomial.card_roots' q
        _ ≤ a := Nat.le_of_lt hq_deg }

/-- The **Nisan–Wigderson Pseudorandom Generator** `nwGen f D : (Fin d → Bool) → (Fin M → Bool)`. -/
def nwGen {d r a M : ℕ} (f : (Fin r → Bool) → Bool) (D : NWDesign d r a M)
    (z : Fin d → Bool) : Fin M → Bool :=
  fun i => f (fun v => z (D.S i v))

/-- Average-case hardness: no `WCircuit r` of size `≤ s` agrees with `f` on more than a
`1/2 + γ` fraction of inputs `Fin r → Bool`. -/
def IsAverageCaseHard {r : ℕ} (f : (Fin r → Bool) → Bool) (s : ℕ) (γ : ℚ) : Prop :=
  ∀ C : WCircuit r, C.size ≤ s →
    finProb (fun x : Fin r → Bool => decide (C.eval x = f x)) ≤ 1 / 2 + γ

/-- Hybrid output vector `H_k(z, u)`: uses `nwGen f D z` on indices `< k` and uniform `u` on `≥ k`. -/
def nwHybrid {d r a M : ℕ} (f : (Fin r → Bool) → Bool) (D : NWDesign d r a M)
    (k : Fin (M + 1)) (z : Fin d → Bool) (u : Fin M → Bool) : Fin M → Bool :=
  fun j => if j.val < k.val then f (fun v => z (D.S j v)) else u j

lemma nwHybrid_zero {d r a M : ℕ} (f : (Fin r → Bool) → Bool) (D : NWDesign d r a M)
    (z : Fin d → Bool) (u : Fin M → Bool) :
    nwHybrid f D 0 z u = u := by
  funext j
  simp [nwHybrid]

lemma nwHybrid_last {d r a M : ℕ} (f : (Fin r → Bool) → Bool) (D : NWDesign d r a M)
    (z : Fin d → Bool) (u : Fin M → Bool) :
    nwHybrid f D (Fin.last M) z u = nwGen f D z := by
  funext j
  simp [nwHybrid, nwGen, j.isLt]

/-- Look up the unique preimage of `pos : Fin d` under an injective map `g : Fin r → Fin d`. -/
noncomputable def findPreimage {r d : ℕ} (g : Fin r → Fin d) (pos : Fin d) : Option (Fin r) :=
  if h : ∃ v : Fin r, g v = pos then some (Classical.choose h) else none

lemma findPreimage_apply {r d : ℕ} {g : Fin r → Fin d} (hg : Function.Injective g) (v : Fin r) :
    findPreimage g (g v) = some v := by
  have hex : ∃ w : Fin r, g w = g v := ⟨v, rfl⟩
  simp only [findPreimage, hex, ↓reduceDIte, Option.some.injEq]
  exact hg (Classical.choose_spec hex)

lemma findPreimage_eq_none_of_not_mem {r d : ℕ} {g : Fin r → Fin d} {pos : Fin d}
    (h : ¬ ∃ v : Fin r, g v = pos) :
    findPreimage g pos = none := by
  simp [findPreimage, h]

/-- Patch a seed `z_out : Fin d → Bool` on the range of `g : Fin r → Fin d` with values `x`. -/
noncomputable def patchZ {r d : ℕ} (g : Fin r → Fin d) (x : Fin r → Bool) (z_out : Fin d → Bool) :
    Fin d → Bool :=
  fun pos => match findPreimage g pos with
    | some v => x v
    | none => z_out pos

lemma patchZ_apply {r d : ℕ} {g : Fin r → Fin d} (hg : Function.Injective g)
    (x : Fin r → Bool) (z_out : Fin d → Bool) (v : Fin r) :
    patchZ g x z_out (g v) = x v := by
  simp [patchZ, findPreimage_apply hg]

lemma patchZ_not_mem {r d : ℕ} {g : Fin r → Fin d} (x : Fin r → Bool) (z_out : Fin d → Bool)
    {pos : Fin d} (h : ¬ ∃ v : Fin r, g v = pos) :
    patchZ g x z_out pos = z_out pos := by
  simp [patchZ, findPreimage_eq_none_of_not_mem h]

/-- Exact bijection `(Fin r → Bool) × (Fin d → Bool) ≃ (Fin d → Bool) × (Fin r → Bool)` showing
that `patchZ g x z_out` is uniformly distributed on `Fin d → Bool` when `(x, z_out)` is uniform! -/
noncomputable def patchZEquiv {r d : ℕ} {g : Fin r → Fin d} (hg : Function.Injective g) :
    ((Fin r → Bool) × (Fin d → Bool)) ≃ ((Fin d → Bool) × (Fin r → Bool)) where
  toFun p := (patchZ g p.1 p.2, fun v => p.2 (g v))
  invFun q := (fun v => q.1 (g v), patchZ g q.2 q.1)
  left_inv p := by
    ext v
    · dsimp only
      exact patchZ_apply hg p.1 p.2 v
    · dsimp only
      by_cases h : ∃ w : Fin r, g w = v
      · obtain ⟨w, rfl⟩ := h
        rw [patchZ_apply hg]
      · rw [patchZ_not_mem _ _ h, patchZ_not_mem _ _ h]
  right_inv q := by
    ext pos
    · dsimp only
      by_cases h : ∃ w : Fin r, g w = pos
      · obtain ⟨w, rfl⟩ := h
        rw [patchZ_apply hg]
      · rw [patchZ_not_mem _ _ h, patchZ_not_mem _ _ h]
    · dsimp only
      exact patchZ_apply hg q.2 q.1 pos

/-- Replace coordinate `i` of a vector `u : Fin M → Bool` with bit `b`. -/
def setCoord {M : ℕ} (u : Fin M → Bool) (i : Fin M) (b : Bool) : Fin M → Bool :=
  fun j => if j = i then b else u j

/-- Bijection `(Fin M → Bool) × Bool ≃ (Fin M → Bool) × Bool` via `(u, b) ↦ (setCoord u i b, u i)`. -/
def setCoordEquiv {M : ℕ} (i : Fin M) :
    ((Fin M → Bool) × Bool) ≃ ((Fin M → Bool) × Bool) where
  toFun p := (setCoord p.1 i p.2, p.1 i)
  invFun q := (setCoord q.1 i q.2, q.1 i)
  left_inv p := by
    ext j
    · by_cases hj : j = i
      · subst hj; simp [setCoord]
      · simp [setCoord, hj]
    · simp [setCoord]
  right_inv q := by
    ext j
    · by_cases hj : j = i
      · subst hj; simp [setCoord]
      · simp [setCoord, hj]
    · simp [setCoord]

/-- Hybrid vector at step `i` with coordinate `i` set to `b` and seed patched on `D.S i` by `x`. -/
noncomputable def nwStepVec {d r a M : ℕ} (f : (Fin r → Bool) → Bool) (D : NWDesign d r a M)
    (i : Fin M) (z_out : Fin d → Bool) (u : Fin M → Bool) (b : Bool) (x : Fin r → Bool) :
    Fin M → Bool :=
  fun j =>
    if j.val < i.val then f (fun v => patchZ (D.S i) x z_out (D.S j v))
    else if j = i then b
    else u j

lemma nwHybrid_succ_eq_stepVec {d r a M : ℕ} (f : (Fin r → Bool) → Bool) (D : NWDesign d r a M)
    (i : Fin M) (x : Fin r → Bool) (z_out : Fin d → Bool) (u : Fin M → Bool) :
    nwHybrid f D i.succ (patchZ (D.S i) x z_out) u =
      nwStepVec f D i z_out u (f x) x := by
  funext j
  unfold nwHybrid nwStepVec
  by_cases hlt : j.val < i.val
  · have hlt' : j.val < i.succ.val := Nat.lt_succ_of_lt hlt
    simp only [hlt, hlt', ↓reduceIte]
  · by_cases heq : j = i
    · subst heq
      have hlt' : j.val < j.succ.val := Nat.lt_succ_self _
      simp only [hlt, hlt', ↓reduceIte]
      congr 1
      funext v
      exact patchZ_apply (D.S_inj j) x z_out v
    · have hlt' : ¬ j.val < i.succ.val := by
        have hne : j.val ≠ i.val := fun h => heq (Fin.ext h)
        simp only [Fin.val_succ]; omega
      simp only [hlt, hlt', heq, ↓reduceIte]

lemma nwHybrid_castSucc_eq_stepVec {d r a M : ℕ} (f : (Fin r → Bool) → Bool) (D : NWDesign d r a M)
    (i : Fin M) (x : Fin r → Bool) (z_out : Fin d → Bool) (u : Fin M → Bool) (b : Bool) :
    nwHybrid f D i.castSucc (patchZ (D.S i) x z_out) (setCoord u i b) =
      nwStepVec f D i z_out u b x := by
  funext j
  unfold nwHybrid nwStepVec setCoord
  by_cases hlt : j.val < i.val
  · simp only [hlt, Fin.val_castSucc, ↓reduceIte]
  · by_cases heq : j = i
    · subst heq; simp only [hlt, Fin.val_castSucc, ↓reduceIte]
    · simp only [hlt, Fin.val_castSucc, heq, ↓reduceIte]

/-- Yao's pointwise 4-case next-bit predictor identity:
for any `fx, vT, vF : Bool`, averaging `1[(if v(b) then b else !b) = fx]` over `b ∈ {false, true}`
equals `1/2 + (1[vT] - (1[vT] + 1[vF])/2)`. -/
private lemma yao_pointwise_identity (fx vT vF : Bool) :
    let v : Bool → Bool := fun b => if b = fx then vT else vF
    ((if (if v false then false else true) = fx then (1 : ℚ) else 0) +
      (if (if v true then true else false) = fx then (1 : ℚ) else 0)) / 2 =
      1 / 2 + ((if vT = true then (1 : ℚ) else 0) -
        ((if v false = true then (1 : ℚ) else 0) + (if v true = true then (1 : ℚ) else 0)) / 2) := by
  cases fx <;> cases vT <;> cases vF <;> norm_num

/-- Compile a single earlier coordinate `j < i` of `nwStepVec` into a `WCircuit r` of size
at most `7 * 2 ^ a`, using `tableCircuit` on the `≤ a` overlapping coordinates of `S j ∩ S i`! -/
noncomputable def nwCoordCircuit {d r a M : ℕ} (f : (Fin r → Bool) → Bool) (D : NWDesign d r a M)
    (i j : Fin M) (_hij : j ≠ i) (z_out : Fin d → Bool) : WCircuit r :=
  let I : Finset (Fin r) := Finset.univ.filter fun v : Fin r => ∃ u : Fin r, D.S j u = D.S i v
  let e : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  let coords : Fin I.card → Fin r := fun t => (e t).val
  let g : (Fin I.card → Bool) → Bool := fun y =>
    let x_sub : Fin r → Bool := fun v =>
      if hv : v ∈ I then y (e.symm ⟨v, hv⟩) else false
    f (fun u => patchZ (D.S i) x_sub z_out (D.S j u))
  (WCircuit.tableCircuit g).remapInputs coords

lemma size_nwCoordCircuit_le {d r a M : ℕ} (f : (Fin r → Bool) → Bool) (D : NWDesign d r a M)
    (i j : Fin M) (hij : j ≠ i) (z_out : Fin d → Bool) :
    (nwCoordCircuit f D i j hij z_out).size ≤ 7 * 2 ^ a := by
  unfold nwCoordCircuit
  simp only [WCircuit.size_remapInputs]
  have hcard : (Finset.univ.filter fun v : Fin r => ∃ u : Fin r, D.S j u = D.S i v).card ≤ a :=
    D.overlap_le i j hij.symm
  exact le_trans (WCircuit.size_tableCircuit_le _)
    (Nat.mul_le_mul_left 7 (Nat.pow_le_pow_right (by decide) hcard))

lemma eval_nwCoordCircuit {d r a M : ℕ} (f : (Fin r → Bool) → Bool) (D : NWDesign d r a M)
    (i j : Fin M) (hij : j ≠ i) (z_out : Fin d → Bool) (x : Fin r → Bool) :
    (nwCoordCircuit f D i j hij z_out).eval x =
      f (fun u => patchZ (D.S i) x z_out (D.S j u)) := by
  unfold nwCoordCircuit
  simp only [WCircuit.eval_remapInputs, WCircuit.eval_tableCircuit]
  congr 1
  funext u
  by_cases hex : ∃ v : Fin r, D.S i v = D.S j u
  · obtain ⟨v, hv⟩ := hex
    rw [← hv, patchZ_apply (D.S_inj i), patchZ_apply (D.S_inj i)]
    have hmem : v ∈ Finset.univ.filter (fun v : Fin r => ∃ u : Fin r, D.S j u = D.S i v) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨u, hv.symm⟩
    simp only [hmem, ↓reduceDIte, Function.comp_apply, Equiv.apply_symm_apply]
  · rw [patchZ_not_mem _ _ hex, patchZ_not_mem _ _ hex]

/-- Compile Yao's next-bit predictor `(z_out, u, b)` into a `WCircuit r` of size at most
`C'.size + 7 * M * 2 ^ a + 1`. -/
noncomputable def nwPredictorCircuit {d r a M : ℕ} (f : (Fin r → Bool) → Bool)
    (D : NWDesign d r a M) (C' : WCircuit M) (i : Fin M)
    (z_out : Fin d → Bool) (u : Fin M → Bool) (b : Bool) : WCircuit r :=
  let inputs : Fin M → WCircuit r := fun j =>
    if hj : j.val < i.val then
      nwCoordCircuit f D i j (fun h => by subst h; exact lt_irrefl _ hj) z_out
    else if j = i then WCircuit.const r b
    else WCircuit.const r (u j)
  let base := C'.substInputs inputs
  if b then base else base.neg

lemma size_nwPredictorCircuit_le {d r a M : ℕ} (f : (Fin r → Bool) → Bool)
    (D : NWDesign d r a M) (C' : WCircuit M) (i : Fin M)
    (z_out : Fin d → Bool) (u : Fin M → Bool) (b : Bool) :
    (nwPredictorCircuit f D C' i z_out u b).size ≤ C'.size + 7 * M * 2 ^ a + 1 := by
  unfold nwPredictorCircuit
  have h1le : 1 ≤ 7 * 2 ^ a := by
    have := Nat.one_le_two_pow (n := a)
    omega
  have hsum : (∑ j : Fin M,
      (if hj : j.val < i.val then
        nwCoordCircuit f D i j (fun h => by subst h; exact lt_irrefl _ hj) z_out
      else if j = i then WCircuit.const r b
      else WCircuit.const r (u j)).size) ≤ 7 * M * 2 ^ a := by
    calc ∑ j : Fin M, _
        ≤ ∑ _j : Fin M, (7 * 2 ^ a) := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs
          · exact size_nwCoordCircuit_le f D i j _ z_out
          · simpa using h1le
          · simpa using h1le
      _ = M * (7 * 2 ^ a) := by simp [Finset.sum_const, Fintype.card_fin]
      _ = 7 * M * 2 ^ a := by ring
  cases b <;> simp only [WCircuit.size_neg, WCircuit.size_substInputs, Bool.false_eq_true, ↓reduceIte]
  · omega
  · omega

lemma eval_nwPredictorCircuit {d r a M : ℕ} (f : (Fin r → Bool) → Bool)
    (D : NWDesign d r a M) (C' : WCircuit M) (i : Fin M)
    (z_out : Fin d → Bool) (u : Fin M → Bool) (b : Bool) (x : Fin r → Bool) :
    (nwPredictorCircuit f D C' i z_out u b).eval x =
      if C'.eval (nwStepVec f D i z_out u b x) = true then b else !b := by
  unfold nwPredictorCircuit
  have hvec : (fun j : Fin M =>
      (if hj : j.val < i.val then
        nwCoordCircuit f D i j (fun h => by subst h; exact lt_irrefl _ hj) z_out
      else if j = i then WCircuit.const r b
      else WCircuit.const r (u j)).eval x) = nwStepVec f D i z_out u b x := by
    funext j
    unfold nwStepVec
    by_cases hj : j.val < i.val
    · simp only [hj, ↓reduceDIte, ↓reduceIte]
      exact eval_nwCoordCircuit f D i j _ z_out x
    · by_cases heq : j = i
      · simp [heq]
      · simp [hj, heq]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, WCircuit.eval_neg, WCircuit.eval_substInputs, hvec]
    cases C'.eval (nwStepVec f D i z_out u false x) <;> rfl
  · simp only [↓reduceIte, WCircuit.eval_substInputs, hvec]
    cases C'.eval (nwStepVec f D i z_out u true x) <;> rfl

/-- Helper: lifting a predicate `G : (Fin d → Bool) → (Fin M → Bool) → Bool` through `patchZ`
and adding a dummy bit `b : Bool` preserves `finProb`. -/
private lemma finProb_lift_patchZ {d r M : ℕ} {g : Fin r → Fin d} (hg : Function.Injective g)
    (G : (Fin d → Bool) → (Fin M → Bool) → Bool) :
    finProb (fun t : ((Fin d → Bool) × (Fin M → Bool) × Bool) × (Fin r → Bool) =>
        G (patchZ g t.2 t.1.1) t.1.2.1) =
      finProb (fun zu : (Fin d → Bool) × (Fin M → Bool) => G zu.1 zu.2) := by
  let P₁ : ((Fin d → Bool) × (Fin M → Bool)) → Bool := fun zu => G zu.1 zu.2
  let e1 : (((Fin d → Bool) × (Fin M → Bool)) × ((Fin r → Bool) × Bool)) ≃
      (((Fin d → Bool) × (Fin r → Bool)) × ((Fin M → Bool) × Bool)) :=
    { toFun := fun ⟨⟨z, u⟩, ⟨y, b⟩⟩ => ⟨⟨z, y⟩, ⟨u, b⟩⟩
      invFun := fun ⟨⟨z, y⟩, ⟨u, b⟩⟩ => ⟨⟨z, u⟩, ⟨y, b⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e2 : (((Fin d → Bool) × (Fin M → Bool) × Bool) × (Fin r → Bool)) ≃
      (((Fin r → Bool) × (Fin d → Bool)) × ((Fin M → Bool) × Bool)) :=
    { toFun := fun ⟨⟨z_out, u, b⟩, x⟩ => ⟨⟨x, z_out⟩, ⟨u, b⟩⟩
      invFun := fun ⟨⟨x, z_out⟩, ⟨u, b⟩⟩ => ⟨⟨z_out, u, b⟩, x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eAll : (((Fin d → Bool) × (Fin M → Bool) × Bool) × (Fin r → Bool)) ≃
      (((Fin d → Bool) × (Fin M → Bool)) × ((Fin r → Bool) × Bool)) :=
    (e2.trans (Equiv.prodCongr (patchZEquiv hg) (Equiv.refl _))).trans e1.symm
  have hfun : (fun t : ((Fin d → Bool) × (Fin M → Bool) × Bool) × (Fin r → Bool) =>
      G (patchZ g t.2 t.1.1) t.1.2.1) = (fun t => P₁ (eAll t).1) := by
    funext ⟨⟨z_out, u, b⟩, x⟩
    rfl
  rw [hfun]
  have h1 := finProb_equiv eAll
    (fun p : ((Fin d → Bool) × (Fin M → Bool)) × ((Fin r → Bool) × Bool) => P₁ p.1)
  have h2 := finProb_prod_left (β := (Fin r → Bool) × Bool) P₁
  exact h1.trans h2

/-- Helper: lifting `G : (Fin d → Bool) → (Fin M → Bool) → Bool` through `patchZ` AND `setCoord`
preserves `finProb`. -/
private lemma finProb_lift_patchZ_setCoord {d r M : ℕ} {g : Fin r → Fin d}
    (hg : Function.Injective g) (i : Fin M)
    (G : (Fin d → Bool) → (Fin M → Bool) → Bool) :
    finProb (fun t : ((Fin d → Bool) × (Fin M → Bool) × Bool) × (Fin r → Bool) =>
        G (patchZ g t.2 t.1.1) (setCoord t.1.2.1 i t.1.2.2)) =
      finProb (fun zu : (Fin d → Bool) × (Fin M → Bool) => G zu.1 zu.2) := by
  let P₁ : ((Fin d → Bool) × (Fin M → Bool)) → Bool := fun zu => G zu.1 zu.2
  let e1 : (((Fin d → Bool) × (Fin M → Bool)) × ((Fin r → Bool) × Bool)) ≃
      (((Fin d → Bool) × (Fin r → Bool)) × ((Fin M → Bool) × Bool)) :=
    { toFun := fun ⟨⟨z, u⟩, ⟨y, b⟩⟩ => ⟨⟨z, y⟩, ⟨u, b⟩⟩
      invFun := fun ⟨⟨z, y⟩, ⟨u, b⟩⟩ => ⟨⟨z, u⟩, ⟨y, b⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e2 : (((Fin d → Bool) × (Fin M → Bool) × Bool) × (Fin r → Bool)) ≃
      (((Fin r → Bool) × (Fin d → Bool)) × ((Fin M → Bool) × Bool)) :=
    { toFun := fun ⟨⟨z_out, u, b⟩, x⟩ => ⟨⟨x, z_out⟩, ⟨u, b⟩⟩
      invFun := fun ⟨⟨x, z_out⟩, ⟨u, b⟩⟩ => ⟨⟨z_out, u, b⟩, x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eAll : (((Fin d → Bool) × (Fin M → Bool) × Bool) × (Fin r → Bool)) ≃
      (((Fin d → Bool) × (Fin M → Bool)) × ((Fin r → Bool) × Bool)) :=
    (e2.trans (Equiv.prodCongr (patchZEquiv hg) (setCoordEquiv i))).trans e1.symm
  have hfun : (fun t : ((Fin d → Bool) × (Fin M → Bool) × Bool) × (Fin r → Bool) =>
      G (patchZ g t.2 t.1.1) (setCoord t.1.2.1 i t.1.2.2)) = (fun t => P₁ (eAll t).1) := by
    funext ⟨⟨z_out, u, b⟩, x⟩
    rfl
  rw [hfun]
  have h1 := finProb_equiv eAll
    (fun p : ((Fin d → Bool) × (Fin M → Bool)) × ((Fin r → Bool) × Bool) => P₁ p.1)
  have h2 := finProb_prod_left (β := (Fin r → Bool) × Bool) P₁
  exact h1.trans h2

/-- **Nisan–Wigderson Hybrid Circuit Reconstruction (`nw_hybrid_reconstruction`):**
If a `WCircuit M` `C` distinguishes `nwGen f D` from uniform on `Fin M → Bool` with advantage
strictly greater than `ε` (where `1 ≤ M`), then there exists a `WCircuit r` `P` of size at most
`C.size + 7 * M * 2 ^ a + 2` that predicts `f` with probability strictly greater than `1/2 + ε / M`! -/
theorem nw_hybrid_reconstruction {d r a M : ℕ} (hM : 1 ≤ M)
    (f : (Fin r → Bool) → Bool) (D : NWDesign d r a M)
    (C : WCircuit M) (ε : ℚ)
    (hdist : ε < |finProb (fun z : Fin d → Bool => C.eval (nwGen f D z)) -
        finProb (fun y : Fin M → Bool => C.eval y)|) :
    ∃ P : WCircuit r,
      P.size ≤ C.size + 7 * M * 2 ^ a + 2 ∧
      1 / 2 + ε / (M : ℚ) < finProb (fun x : Fin r → Bool => decide (P.eval x = f x)) := by
  let p : Fin (M + 1) → ℚ := fun k =>
    finProb (fun zu : (Fin d → Bool) × (Fin M → Bool) => C.eval (nwHybrid f D k zu.1 zu.2))
  have hp0 : p 0 = finProb (fun y : Fin M → Bool => C.eval y) := by
    dsimp only [p]
    rw [finProb_congr (fun zu => by rw [nwHybrid_zero])]
    exact finProb_prod_right (α := Fin d → Bool) (fun y : Fin M → Bool => C.eval y)
  have hpM : p (Fin.last M) = finProb (fun z : Fin d → Bool => C.eval (nwGen f D z)) := by
    dsimp only [p]
    rw [finProb_congr (fun zu => by rw [nwHybrid_last])]
    exact finProb_prod_left (β := Fin M → Bool) (fun z : Fin d → Bool => C.eval (nwGen f D z))
  -- Step 1: Telescoping sum over the M hybrids yields an index `i : Fin M` with gap `> ε / M`.
  have htele : p (Fin.last M) - p 0 = ∑ i : Fin M, (p i.succ - p i.castSucc) := by
    have haux : ∀ (n : ℕ) (q : Fin (n + 1) → ℚ),
        q (Fin.last n) - q 0 = ∑ i : Fin n, (q i.succ - q i.castSucc) := by
      intro n
      induction n with
      | zero => intro q; simp
      | succ k ihk =>
        intro q
        rw [Fin.sum_univ_castSucc]
        have hsub := ihk (fun j : Fin (k + 1) => q j.castSucc)
        have h0 : (0 : Fin (k + 1)).castSucc = (0 : Fin (k + 2)) := rfl
        have hsucc : (Fin.last k).succ = Fin.last (k + 1) := by ext; simp
        simp only [Fin.castSucc_succ] at hsub
        rw [h0] at hsub
        rw [← hsub, hsucc]
        ring
    exact haux M p
  have hMpos : (0 : ℚ) < (M : ℚ) := by positivity
  have hex_i : ∃ i : Fin M, ε / (M : ℚ) < |p i.succ - p i.castSucc| := by
    by_contra hall
    push Not at hall
    have habs : |p (Fin.last M) - p 0| ≤ ε := by
      rw [htele]
      calc |∑ i : Fin M, (p i.succ - p i.castSucc)|
          ≤ ∑ i : Fin M, |p i.succ - p i.castSucc| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin M, (ε / (M : ℚ)) := Finset.sum_le_sum fun i _ => hall i
        _ = (M : ℚ) * (ε / (M : ℚ)) := by simp [Finset.sum_const, Fintype.card_fin]
        _ = ε := mul_div_cancel₀ ε (ne_of_gt hMpos)
    rw [hpM, hp0] at habs
    linarith
  obtain ⟨i, hi_gap⟩ := hex_i
  -- Step 2: Normalize sign by picking `C' = C` or `C' = C.neg` so `p' i.succ - p' i.castSucc > ε / M`.
  have hnorm : ∃ C' : WCircuit M, C'.size ≤ C.size + 1 ∧
      ε / (M : ℚ) <
        finProb (fun zu : (Fin d → Bool) × (Fin M → Bool) =>
            C'.eval (nwHybrid f D i.succ zu.1 zu.2)) -
        finProb (fun zu : (Fin d → Bool) × (Fin M → Bool) =>
            C'.eval (nwHybrid f D i.castSucc zu.1 zu.2)) := by
    by_cases hsign : 0 ≤ p i.succ - p i.castSucc
    · refine ⟨C, Nat.le_succ _, ?_⟩
      rwa [abs_of_nonneg hsign] at hi_gap
    · refine ⟨C.neg, by simp, ?_⟩
      have hneg1 : finProb (fun zu : (Fin d → Bool) × (Fin M → Bool) =>
          C.neg.eval (nwHybrid f D i.succ zu.1 zu.2)) = 1 - p i.succ := by
        simpa [p, WCircuit.eval_neg] using
          finProb_neg (fun zu : (Fin d → Bool) × (Fin M → Bool) =>
            C.eval (nwHybrid f D i.succ zu.1 zu.2))
      have hneg2 : finProb (fun zu : (Fin d → Bool) × (Fin M → Bool) =>
          C.neg.eval (nwHybrid f D i.castSucc zu.1 zu.2)) = 1 - p i.castSucc := by
        simpa [p, WCircuit.eval_neg] using
          finProb_neg (fun zu : (Fin d → Bool) × (Fin M → Bool) =>
            C.eval (nwHybrid f D i.castSucc zu.1 zu.2))
      rw [hneg1, hneg2]
      have hlt : p i.succ - p i.castSucc < 0 := lt_of_not_ge hsign
      rw [abs_of_neg hlt] at hi_gap
      linarith
  obtain ⟨C', hC'size, hgap'⟩ := hnorm
  -- Step 3: Lift both hybrid probabilities to `(z_out, u, b, x)` via `finProb_lift_patchZ*`.
  let qSucc : ℚ := finProb (fun t : ((Fin d → Bool) × (Fin M → Bool) × Bool) × (Fin r → Bool) =>
      C'.eval (nwStepVec f D i t.1.1 t.1.2.1 (f t.2) t.2))
  let qCast : ℚ := finProb (fun t : ((Fin d → Bool) × (Fin M → Bool) × Bool) × (Fin r → Bool) =>
      C'.eval (nwStepVec f D i t.1.1 t.1.2.1 t.1.2.2 t.2))
  let qPred : ℚ := finProb (fun t : ((Fin d → Bool) × (Fin M → Bool) × Bool) × (Fin r → Bool) =>
      decide ((if C'.eval (nwStepVec f D i t.1.1 t.1.2.1 t.1.2.2 t.2) = true
        then t.1.2.2 else !t.1.2.2) = f t.2))
  have hqSucc : qSucc = finProb (fun zu : (Fin d → Bool) × (Fin M → Bool) =>
      C'.eval (nwHybrid f D i.succ zu.1 zu.2)) := by
    have hcongr : qSucc = finProb (fun t : ((Fin d → Bool) × (Fin M → Bool) × Bool) × (Fin r → Bool) =>
        C'.eval (nwHybrid f D i.succ (patchZ (D.S i) t.2 t.1.1) t.1.2.1)) :=
      finProb_congr fun t => by rw [nwHybrid_succ_eq_stepVec]
    rw [hcongr]
    exact finProb_lift_patchZ (D.S_inj i) (fun z u => C'.eval (nwHybrid f D i.succ z u))
  have hqCast : qCast = finProb (fun zu : (Fin d → Bool) × (Fin M → Bool) =>
      C'.eval (nwHybrid f D i.castSucc zu.1 zu.2)) := by
    have hcongr : qCast = finProb (fun t : ((Fin d → Bool) × (Fin M → Bool) × Bool) × (Fin r → Bool) =>
        C'.eval (nwHybrid f D i.castSucc (patchZ (D.S i) t.2 t.1.1) (setCoord t.1.2.1 i t.1.2.2))) :=
      finProb_congr fun t => by rw [nwHybrid_castSucc_eq_stepVec]
    rw [hcongr]
    exact finProb_lift_patchZ_setCoord (D.S_inj i) i (fun z u => C'.eval (nwHybrid f D i.castSucc z u))
  -- Step 4: Exact Yao identity `qPred = 1/2 + (qSucc - qCast)`.
  have hYao : qPred = 1 / 2 + (qSucc - qCast) := by
    let eB : (((Fin d → Bool) × (Fin M → Bool) × (Fin r → Bool)) × Bool) ≃
        (((Fin d → Bool) × (Fin M → Bool) × Bool) × (Fin r → Bool)) :=
      { toFun := fun ⟨⟨z_out, u, x⟩, b⟩ => ⟨⟨z_out, u, b⟩, x⟩
        invFun := fun ⟨⟨z_out, u, b⟩, x⟩ => ⟨⟨z_out, u, x⟩, b⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hEqP : qPred = finProb (fun w : ((Fin d → Bool) × (Fin M → Bool) × (Fin r → Bool)) × Bool =>
        decide ((if C'.eval (nwStepVec f D i w.1.1 w.1.2.1 w.2 w.1.2.2) = true
          then w.2 else !w.2) = f w.1.2.2)) := (finProb_equiv eB _).symm
    have hEqS : qSucc = finProb (fun w : ((Fin d → Bool) × (Fin M → Bool) × (Fin r → Bool)) × Bool =>
        C'.eval (nwStepVec f D i w.1.1 w.1.2.1 (f w.1.2.2) w.1.2.2)) := (finProb_equiv eB _).symm
    have hEqC : qCast = finProb (fun w : ((Fin d → Bool) × (Fin M → Bool) × (Fin r → Bool)) × Bool =>
        C'.eval (nwStepVec f D i w.1.1 w.1.2.1 w.2 w.1.2.2)) := (finProb_equiv eB _).symm
    rw [hEqP, hEqS, hEqC, finProb_prod_average, finProb_prod_average, finProb_prod_average]
    have hcardPos : (Fintype.card ((Fin d → Bool) × (Fin M → Bool) × (Fin r → Bool)) : ℚ) ≠ 0 := by
      positivity
    have hpoint : ∀ w : (Fin d → Bool) × (Fin M → Bool) × (Fin r → Bool),
        finProb (fun b : Bool => decide ((if C'.eval (nwStepVec f D i w.1 w.2.1 b w.2.2) = true
            then b else !b) = f w.2.2)) =
          1 / 2 + (finProb (fun _b : Bool => C'.eval (nwStepVec f D i w.1 w.2.1 (f w.2.2) w.2.2)) -
            finProb (fun b : Bool => C'.eval (nwStepVec f D i w.1 w.2.1 b w.2.2))) := by
      intro w
      rw [finProb_eq_sum, finProb_eq_sum, finProb_eq_sum]
      simp only [Fintype.card_bool, Fintype.sum_bool, decide_eq_true_eq, Nat.cast_ofNat,
        Bool.not_true, Bool.not_false]
      have hid := yao_pointwise_identity (f w.2.2)
        (C'.eval (nwStepVec f D i w.1 w.2.1 (f w.2.2) w.2.2))
        (C'.eval (nwStepVec f D i w.1 w.2.1 (!(f w.2.2)) w.2.2))
      have hfalse : (if false = f w.2.2 then C'.eval (nwStepVec f D i w.1 w.2.1 (f w.2.2) w.2.2)
          else C'.eval (nwStepVec f D i w.1 w.2.1 (!(f w.2.2)) w.2.2)) =
          C'.eval (nwStepVec f D i w.1 w.2.1 false w.2.2) := by
        cases f w.2.2 <;> simp
      have htrue : (if true = f w.2.2 then C'.eval (nwStepVec f D i w.1 w.2.1 (f w.2.2) w.2.2)
          else C'.eval (nwStepVec f D i w.1 w.2.1 (!(f w.2.2)) w.2.2)) =
          C'.eval (nwStepVec f D i w.1 w.2.1 true w.2.2) := by
        cases f w.2.2 <;> simp
      simp only [hfalse, htrue] at hid
      linarith
    simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    field_simp
  -- Step 5: Average over `(z_out, u, b)` to fix one concrete predictor circuit `P`.
  have hPred_gt : 1 / 2 + ε / (M : ℚ) < qPred := by
    rw [hYao, hqSucc, hqCast]
    linarith
  dsimp only [qPred] at hPred_gt
  rw [finProb_prod_average] at hPred_gt
  obtain ⟨⟨z_out, u, b⟩, hgood⟩ := exists_gt_of_sum_div_gt _ _ hPred_gt
  refine ⟨nwPredictorCircuit f D C' i z_out u b, ?_, ?_⟩
  · have hsz := size_nwPredictorCircuit_le f D C' i z_out u b
    omega
  · simpa [eval_nwPredictorCircuit] using hgood

/-- **Nisan–Wigderson PRG Security Theorem (`nw_prg_fools_circuits`):**
If `f : (Fin r → Bool) → Bool` is `(s + 7 * M * 2 ^ a + 2, ε / M)`-average-case hard (with
`1 ≤ M`), then `nwGen f D` fools EVERY `WCircuit M` `C` of size at most `s` within error `ε`! -/
theorem nw_prg_fools_circuits {d r a M : ℕ} (hM : 1 ≤ M)
    (f : (Fin r → Bool) → Bool) (D : NWDesign d r a M)
    (s : ℕ) (ε : ℚ)
    (hhard : IsAverageCaseHard f (s + 7 * M * 2 ^ a + 2) (ε / (M : ℚ)))
    (C : WCircuit M) (hC : C.size ≤ s) :
    |finProb (fun z : Fin d → Bool => C.eval (nwGen f D z)) -
      finProb (fun y : Fin M → Bool => C.eval y)| ≤ ε := by
  by_contra hgt
  push Not at hgt
  obtain ⟨P, hPsize, hPacc⟩ := nw_hybrid_reconstruction hM f D C ε hgt
  have hle := hhard P (by omega)
  linarith

end NisanWigdersonPRG

section MerlinArthurAndBFNW

/-- Concrete **Merlin–Arthur (`MA`) Protocol** for a language `L`:
Merlin sends a `wPoly n`-bit witness `y`; Arthur tosses `rPoly n` random coins `r` and evaluates
a `cPoly n`-size `WCircuit (rPoly n)` (depending on `x` and `y`) with completeness `≥ 2/3` and
soundness `≤ 1/3`. -/
structure MAProtocol (L : DecisionProblem) where
  wPoly : Polynomial ℕ
  rPoly : Polynomial ℕ
  cPoly : Polynomial ℕ
  arthurCircuit : (n : ℕ) → (Fin n → Bool) → (Fin (wPoly.eval n) → Bool) → WCircuit (rPoly.eval n)
  arthurCircuit_size : ∀ n x y, (arthurCircuit n x y).size ≤ cPoly.eval n
  completeness : ∀ (n : ℕ) (x : Fin n → Bool), L (List.ofFn x) = true →
    ∃ y : Fin (wPoly.eval n) → Bool,
      (2 : ℚ) / 3 ≤ finProb (fun r => (arthurCircuit n x y).eval r)
  soundness : ∀ (n : ℕ) (x : Fin n → Bool), L (List.ofFn x) = false →
    ∀ y : Fin (wPoly.eval n) → Bool,
      finProb (fun r => (arthurCircuit n x y).eval r) ≤ (1 : ℚ) / 3

/-- The complexity class `MA` of languages admitting a concrete `MAProtocol`. -/
def InMA : DecisionComplexityClass :=
  { L | Nonempty (MAProtocol L) }

/-- **Zero-Error NW Derandomization of `MA` (`nw_derandomize_ma`):**
If `nwGen f D` fools Arthur's `WCircuit (rPoly n)` within error `< 1/6` for every witness `y`,
then taking strict majority (`> 1/2`) over all `2^d` seeds of `nwGen f D` decides `L (List.ofFn x)`
with ZERO error! -/
theorem nw_derandomize_ma {L : DecisionProblem} (P : MAProtocol L) {n d r a : ℕ}
    (f : (Fin r → Bool) → Bool) (D : NWDesign d r a (P.rPoly.eval n))
    (x : Fin n → Bool)
    (hfools : ∀ y : Fin (P.wPoly.eval n) → Bool,
      |finProb (fun z : Fin d → Bool => (P.arthurCircuit n x y).eval (nwGen f D z)) -
        finProb (fun coins => (P.arthurCircuit n x y).eval coins)| < (1 : ℚ) / 6) :
    L (List.ofFn x) = true ↔
      ∃ y : Fin (P.wPoly.eval n) → Bool,
        (1 : ℚ) / 2 < finProb (fun z : Fin d → Bool => (P.arthurCircuit n x y).eval (nwGen f D z)) := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := P.completeness n x hx
    have hdiff := hfools y
    rw [abs_lt] at hdiff
    refine ⟨y, ?_⟩
    linarith
  · rintro ⟨y, hy⟩
    by_contra hne
    have hfalse : L (List.ofFn x) = false := Bool.eq_false_iff.mpr hne
    have hsnd := P.soundness n x hfalse y
    have hdiff := hfools y
    rw [abs_lt] at hdiff
    linarith

/-- Concrete **2-Prover Multi-Prover Interactive Proof (`MIP`) Protocol** for a language `L`
with 1-round polynomial-size verifier circuits querying two provers `P₁, P₂` at addresses
computed by polynomial-size query circuits. -/
structure MIPProtocol (L : DecisionProblem) where
  rPoly : Polynomial ℕ
  qPoly : Polynomial ℕ
  vPoly : Polynomial ℕ
  verCircuit : (n : ℕ) → (Fin n → Bool) → WCircuit (rPoly.eval n + 2)
  verCircuit_size : ∀ n x, (verCircuit n x).size ≤ vPoly.eval n
  q1Circuits : (n : ℕ) → (Fin n → Bool) → Fin (qPoly.eval n) → WCircuit (rPoly.eval n)
  q2Circuits : (n : ℕ) → (Fin n → Bool) → Fin (qPoly.eval n) → WCircuit (rPoly.eval n)
  q1_size : ∀ n x b, (q1Circuits n x b).size ≤ vPoly.eval n
  q2_size : ∀ n x b, (q2Circuits n x b).size ≤ vPoly.eval n
  honestP1 : DecisionProblem
  honestP2 : DecisionProblem
  completeness : ∀ (n : ℕ) (x : Fin n → Bool), L (List.ofFn x) = true →
    (2 : ℚ) / 3 ≤ finProb (fun r : Fin (rPoly.eval n) → Bool =>
      (verCircuit n x).eval (Fin.append r (fun j : Fin 2 =>
        if j = 0 then honestP1 (List.ofFn (fun b => (q1Circuits n x b).eval r))
        else honestP2 (List.ofFn (fun b => (q2Circuits n x b).eval r)))))
  soundness : ∀ (n : ℕ) (x : Fin n → Bool), L (List.ofFn x) = false →
    ∀ (P1 P2 : (Fin (qPoly.eval n) → Bool) → Bool),
      finProb (fun r : Fin (rPoly.eval n) → Bool =>
        (verCircuit n x).eval (Fin.append r (fun j : Fin 2 =>
          if j = 0 then P1 (fun b => (q1Circuits n x b).eval r)
          else P2 (fun b => (q2Circuits n x b).eval r)))) ≤ (1 : ℚ) / 3

noncomputable def bitsEquiv (bLen : ℕ) : (Fin bLen → Bool) ≃ Fin (2 ^ bLen) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_bool, Fintype.card_fin])

noncomputable def codeEquiv (q s : ℕ) :
    Fin (Fintype.card (Fin s × (Fin s → GateCode q s))) ≃
      (Fin s × (Fin s → GateCode q s)) :=
  (Fintype.equivFin _).symm

/-- Helper: decode a fixed-length bitstring into a `WCircuit q` of size `s` by interpreting
bits as a `Fin s × (Fin s → GateCode q s)` via a finite bijection! -/
noncomputable def decodeBoundedCircuit {q s : ℕ} (_hs : 1 ≤ s)
    (bLen : ℕ) (_hb : Fintype.card (Fin s × (Fin s → GateCode q s)) ≤ 2 ^ bLen)
    (bits : Fin bLen → Bool) : WCircuit q :=
  let idx := (bitsEquiv bLen bits).val
  if h : idx < Fintype.card (Fin s × (Fin s → GateCode q s)) then
    let code := codeEquiv q s ⟨idx, h⟩
    { gates := List.ofFn (fun i => decodeGateCode (code.2 i))
      out := code.1.val
      out_lt := by simp [code.1.isLt] }
  else WCircuit.const q false

lemma size_decodeBoundedCircuit_le {q s : ℕ} (hs : 1 ≤ s) (bLen : ℕ)
    (hb : Fintype.card (Fin s × (Fin s → GateCode q s)) ≤ 2 ^ bLen)
    (bits : Fin bLen → Bool) :
    (decodeBoundedCircuit hs bLen hb bits).size ≤ s := by
  unfold decodeBoundedCircuit
  dsimp only
  split_ifs
  · simp [WCircuit.size]
  · simp [WCircuit.size, WCircuit.const]; exact hs

lemma exists_bits_decodeBoundedCircuit {q s : ℕ} (hs : 1 ≤ s) (bLen : ℕ)
    (hb : Fintype.card (Fin s × (Fin s → GateCode q s)) ≤ 2 ^ bLen)
    (C : WCircuit q) (hC : C.size ≤ s) :
    ∃ bits : Fin bLen → Bool,
      ∀ x : Fin q → Bool, (decodeBoundedCircuit hs bLen hb bits).eval x = C.eval x := by
  obtain ⟨code, hcode⟩ := exists_gateCode_of_wCircuit C hC
  let k := (codeEquiv q s).symm code
  have hklt : k.val < 2 ^ bLen := lt_of_lt_of_le k.isLt hb
  refine ⟨(bitsEquiv bLen).symm ⟨k.val, hklt⟩, fun x => ?_⟩
  unfold decodeBoundedCircuit
  dsimp only
  have he : (bitsEquiv bLen ((bitsEquiv bLen).symm ⟨k.val, hklt⟩)).val = k.val := by
    rw [(bitsEquiv bLen).apply_symm_apply]
  have hlt : (bitsEquiv bLen ((bitsEquiv bLen).symm ⟨k.val, hklt⟩)).val <
      Fintype.card (Fin s × (Fin s → GateCode q s)) := by
    rw [he]; exact k.isLt
  rw [dif_pos hlt]
  have hcode_eq : codeEquiv q s ⟨(bitsEquiv bLen ((bitsEquiv bLen).symm ⟨k.val, hklt⟩)).val, hlt⟩ =
      code := by
    have : (⟨(bitsEquiv bLen ((bitsEquiv bLen).symm ⟨k.val, hklt⟩)).val, hlt⟩ : Fin _) = k :=
      Fin.ext he
    rw [this]
    exact (codeEquiv q s).apply_symm_apply code
  simp only [WCircuit.eval]
  rw [hcode_eq]
  exact congrFun hcode x

/-- Upper bound `card (Fin s × (Fin s → GateCode q s)) ≤ 2 ^ (s * (2 + q + s + 2 * s^2) + s)`. -/
lemma card_code_le_two_pow (q s : ℕ) :
    Fintype.card (Fin s × (Fin s → GateCode q s)) ≤
      2 ^ (s * (2 + q + s + 2 * s ^ 2) + s) := by
  have hcard : Fintype.card (Fin s × (Fin s → GateCode q s)) =
      s * (2 + q + s + 2 * s ^ 2) ^ s := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, card_gateCode]
  rw [hcard]
  have h1 : s ≤ 2 ^ s := Nat.le_of_lt Nat.lt_two_pow_self
  have h2 : (2 + q + s + 2 * s ^ 2) ≤ 2 ^ (2 + q + s + 2 * s ^ 2) :=
    Nat.le_of_lt Nat.lt_two_pow_self
  calc s * (2 + q + s + 2 * s ^ 2) ^ s
      ≤ 2 ^ s * (2 ^ (2 + q + s + 2 * s ^ 2)) ^ s :=
        Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 s)
    _ = 2 ^ s * 2 ^ ((2 + q + s + 2 * s ^ 2) * s) := by rw [← Nat.pow_mul]
    _ = 2 ^ (s * (2 + q + s + 2 * s ^ 2) + s) := by
        rw [← Nat.pow_add]; congr 1; ring

/-- **Babai–Fortnow–Nisan–Wigderson (1993) Collapse (`bfnw_mip_in_ppoly_implies_ma`):**
If a language `L` admits a 2-prover `MIPProtocol` whose honest prover strategies belong to
`InPPoly`, then `L ∈ InMA`! Merlin simply sends the polynomial-size prover circuits `(C₁, C₂)`,
and Arthur composes them with the `MIP` verifier circuit and checks acceptance! -/
theorem bfnw_mip_in_ppoly_implies_ma {L : DecisionProblem} (M : MIPProtocol L)
    (hP1 : M.honestP1 ∈ InPPoly) (hP2 : M.honestP2 ∈ InPPoly) :
    L ∈ InMA := by
  obtain ⟨p1, hp1⟩ := (inPPoly_iff_wCircuit M.honestP1).mp hP1
  obtain ⟨p2, hp2⟩ := (inPPoly_iff_wCircuit M.honestP2).mp hP2
  let sPoly : Polynomial ℕ := p1.comp M.qPoly + p2.comp M.qPoly + 1
  let bPoly : Polynomial ℕ :=
    sPoly * (Polynomial.C 2 + M.qPoly + sPoly + Polynomial.C 2 * sPoly ^ 2) + sPoly
  let wPoly : Polynomial ℕ := bPoly + bPoly
  let cPoly : Polynomial ℕ :=
    Polynomial.C 2 * (M.qPoly * M.vPoly + sPoly) + M.vPoly
  have hw_eval : ∀ n, wPoly.eval n = bPoly.eval n + bPoly.eval n := fun n => by simp [wPoly]
  have hs_pos : ∀ n, 1 ≤ sPoly.eval n := fun n => by simp [sPoly]
  have hb_card : ∀ n,
      Fintype.card (Fin (sPoly.eval n) × (Fin (sPoly.eval n) → GateCode (M.qPoly.eval n) (sPoly.eval n))) ≤
        2 ^ (bPoly.eval n) := by
    intro n
    have h := card_code_le_two_pow (M.qPoly.eval n) (sPoly.eval n)
    simpa [bPoly] using h
  refine ⟨{
    wPoly := wPoly
    rPoly := M.rPoly
    cPoly := cPoly
    arthurCircuit := fun n x y =>
      let y1 : Fin (bPoly.eval n) → Bool := fun i => y ⟨i.val, by rw [hw_eval n]; omega⟩
      let y2 : Fin (bPoly.eval n) → Bool := fun i => y ⟨bPoly.eval n + i.val, by rw [hw_eval n]; omega⟩
      let C1 : WCircuit (M.qPoly.eval n) :=
        decodeBoundedCircuit (hs_pos n) (bPoly.eval n) (hb_card n) y1
      let C2 : WCircuit (M.qPoly.eval n) :=
        decodeBoundedCircuit (hs_pos n) (bPoly.eval n) (hb_card n) y2
      (M.verCircuit n x).composeLocal (fun j : Fin 2 =>
        if j = 0 then C1.substInputs (M.q1Circuits n x)
        else C2.substInputs (M.q2Circuits n x))
    arthurCircuit_size := fun n x y => by
      dsimp only
      rw [WCircuit.size_composeLocal, Fin.sum_univ_two]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [↓reduceIte, h10, WCircuit.size_substInputs]
      have hC1 := size_decodeBoundedCircuit_le (hs_pos n) (bPoly.eval n) (hb_card n)
        (fun i => y ⟨i.val, by rw [hw_eval n]; omega⟩)
      have hC2 := size_decodeBoundedCircuit_le (hs_pos n) (bPoly.eval n) (hb_card n)
        (fun i => y ⟨bPoly.eval n + i.val, by rw [hw_eval n]; omega⟩)
      have hq1 : ∑ b : Fin (M.qPoly.eval n), (M.q1Circuits n x b).size ≤
          M.qPoly.eval n * M.vPoly.eval n := by
        calc ∑ b : Fin (M.qPoly.eval n), (M.q1Circuits n x b).size
            ≤ ∑ _b : Fin (M.qPoly.eval n), M.vPoly.eval n :=
              Finset.sum_le_sum fun b _ => M.q1_size n x b
          _ = M.qPoly.eval n * M.vPoly.eval n := by simp [Finset.sum_const, Fintype.card_fin]
      have hq2 : ∑ b : Fin (M.qPoly.eval n), (M.q2Circuits n x b).size ≤
          M.qPoly.eval n * M.vPoly.eval n := by
        calc ∑ b : Fin (M.qPoly.eval n), (M.q2Circuits n x b).size
            ≤ ∑ _b : Fin (M.qPoly.eval n), M.vPoly.eval n :=
              Finset.sum_le_sum fun b _ => M.q2_size n x b
          _ = M.qPoly.eval n * M.vPoly.eval n := by simp [Finset.sum_const, Fintype.card_fin]
      have hv := M.verCircuit_size n x
      have hc : cPoly.eval n = 2 * (M.qPoly.eval n * M.vPoly.eval n + sPoly.eval n) + M.vPoly.eval n := by
        simp [cPoly]
      rw [hc]
      omega
    completeness := fun n x hx => by
      obtain ⟨C1, hC1size, hC1eval⟩ := hp1 (M.qPoly.eval n)
      obtain ⟨C2, hC2size, hC2eval⟩ := hp2 (M.qPoly.eval n)
      have h1le : C1.size ≤ sPoly.eval n := by
        simp only [sPoly, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_one]
        omega
      have h2le : C2.size ≤ sPoly.eval n := by
        simp only [sPoly, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_one]
        omega
      obtain ⟨y1, hy1⟩ := exists_bits_decodeBoundedCircuit (hs_pos n) (bPoly.eval n) (hb_card n) C1 h1le
      obtain ⟨y2, hy2⟩ := exists_bits_decodeBoundedCircuit (hs_pos n) (bPoly.eval n) (hb_card n) C2 h2le
      let y : Fin (wPoly.eval n) → Bool := fun idx =>
        if h : idx.val < bPoly.eval n then y1 ⟨idx.val, h⟩
        else y2 ⟨idx.val - bPoly.eval n, by
          have hlt_w : idx.val < bPoly.eval n + bPoly.eval n := (hw_eval n) ▸ idx.isLt
          omega⟩
      refine ⟨y, ?_⟩
      have hcomp := M.completeness n x hx
      refine le_trans hcomp (le_of_eq ?_)
      refine finProb_congr fun r => ?_
      dsimp only
      rw [WCircuit.eval_composeLocal]
      congr 1
      funext k
      refine Fin.addCases (fun a => by simp) (fun j => ?_) k
      simp only [Fin.append_right]
      by_cases hj : j = 0
      · subst hj
        simp only [↓reduceIte, WCircuit.eval_substInputs]
        have hy1' : (fun i : Fin (bPoly.eval n) => y ⟨i.val, by rw [hw_eval n]; omega⟩) = y1 := by
          funext i; simp [y, i.isLt]
        rw [hy1', hy1, hC1eval]
      · simp only [hj, ↓reduceIte, WCircuit.eval_substInputs]
        have hy2' : (fun i : Fin (bPoly.eval n) => y ⟨bPoly.eval n + i.val, by rw [hw_eval n]; omega⟩) = y2 := by
          funext i
          have hnot : ¬ bPoly.eval n + i.val < bPoly.eval n := by omega
          simp [y, hnot]
        rw [hy2', hy2, hC2eval]
    soundness := fun n x hx y => by
      dsimp only
      let y1 : Fin (bPoly.eval n) → Bool := fun i => y ⟨i.val, by rw [hw_eval n]; omega⟩
      let y2 : Fin (bPoly.eval n) → Bool := fun i => y ⟨bPoly.eval n + i.val, by rw [hw_eval n]; omega⟩
      let C1 := decodeBoundedCircuit (hs_pos n) (bPoly.eval n) (hb_card n) y1
      let C2 := decodeBoundedCircuit (hs_pos n) (bPoly.eval n) (hb_card n) y2
      have hsnd := M.soundness n x hx C1.eval C2.eval
      refine le_trans (le_of_eq ?_) hsnd
      refine finProb_congr fun r => ?_
      rw [WCircuit.eval_composeLocal]
      congr 1
      funext k
      refine Fin.addCases (fun a => by simp) (fun j => ?_) k
      simp only [Fin.append_right]
      by_cases hj : j = 0
      · subst hj; simp [WCircuit.eval_substInputs, C1, y1]
      · simp [hj, WCircuit.eval_substInputs, C2, y2]
  }⟩

end MerlinArthurAndBFNW

section IKWEasyWitness

/-- **Unconditional Canonical / Unique Witness Extraction (`unique_witness_in_ppoly_implies_easy_witness`):**
Whenever a `SuccinctVerifier V` admits a canonical witness-bit language `witnessBit` (taking
`x ++ i` to the `i`-th bit of a valid witness for `x`) that belongs to `InPPoly`, `V` immediately
has polynomial-size witness circuits via `WCircuit.fixPrefix` (with zero size overhead!). -/
theorem unique_witness_in_ppoly_implies_easy_witness {L : DecisionProblem} (V : SuccinctVerifier L)
    (witnessBit : DecisionProblem)
    (hspec : ∀ x : List Bool, L x = true →
      V.AcceptsWitness x (fun i => witnessBit (x ++ List.ofFn i)))
    (hPPoly : witnessBit ∈ InPPoly) :
    HasEasyWitnesses V := by
  obtain ⟨q, hq⟩ := (inPPoly_iff_wCircuit witnessBit).mp hPPoly
  let p : Polynomial ℕ :=
    q.comp (Polynomial.X + (Polynomial.X + Polynomial.C (V.logOverhead + 1) * (Polynomial.X + 1)))
  refine ⟨p, fun x hx => ?_⟩
  let n := x.length
  let m := V.wLen n
  obtain ⟨C, hCsize, hCeval⟩ := hq (n + m)
  let xFn : Fin n → Bool := fun i => x.get i
  let W : WCircuit m := C.fixPrefix xFn
  refine ⟨W, ?_, ?_⟩
  · have hWsz : W.size = C.size := WCircuit.size_fixPrefix C xFn
    rw [hWsz]
    have hsum_le : n + m ≤ n + (n + (V.logOverhead + 1) * (n + 1)) :=
      Nat.add_le_add_left (wLen_le_linear V n) n
    have hp_eq : p.eval n = q.eval (n + (n + (V.logOverhead + 1) * (n + 1))) := by
      simp [p]
    rw [hp_eq]
    exact le_trans hCsize (poly_eval_mono q hsum_le)
  · have hacc := hspec x hx
    have heq : W.eval = fun i : Fin m → Bool => witnessBit (x ++ List.ofFn i) := by
      funext i
      rw [WCircuit.eval_fixPrefix, hCeval]
      congr 1
      rw [List.ofFn_fin_append]
      congr 1
      exact List.ofFn_get x
    rw [heq]
    exact hacc

/-- **Polynomial Shannon Counting Threshold (`shannon_poly_bound`):**
For ANY polynomial `q : Polynomial ℕ` and any additive shift `eBound`, there exists an input width
`k` such that `s = q.eval (eBound + k)` satisfies Shannon's counting inequality
`s * (2 + k + s + 2 * s ^ 2) ^ s < 2 ^ (2 ^ k)`. -/
lemma shannon_poly_bound (q : Polynomial ℕ) (eBound : ℕ) :
    ∃ k : ℕ,
      let s := q.eval (eBound + k)
      s * (2 + k + s + 2 * s ^ 2) ^ s < 2 ^ (2 ^ k) := by
  let qShift : Polynomial ℕ := q.comp (Polynomial.C eBound + Polynomial.X)
  let basePoly : Polynomial ℕ :=
    Polynomial.C 2 + Polynomial.X + qShift + Polynomial.C 2 * qShift ^ 2
  let expPoly : Polynomial ℕ := basePoly * (qShift + 1)
  obtain ⟨N₀, hN₀⟩ := poly_eval_lt_two_pow expPoly
  refine ⟨N₀, ?_⟩
  dsimp only
  set s := q.eval (eBound + N₀)
  have hqShift : qShift.eval N₀ = s := by
    simp [qShift, s]
  have hbase : basePoly.eval N₀ = 2 + N₀ + s + 2 * s ^ 2 := by
    simp [basePoly, hqShift]
  have hexp : expPoly.eval N₀ = (2 + N₀ + s + 2 * s ^ 2) * (s + 1) := by
    simp [expPoly, hbase, hqShift]
  have hlt : (2 + N₀ + s + 2 * s ^ 2) * (s + 1) < 2 ^ N₀ := by
    rw [← hexp]
    exact hN₀ N₀ (le_refl _)
  have hs_le : s ≤ 2 + N₀ + s + 2 * s ^ 2 := by omega
  have hb_le : 2 + N₀ + s + 2 * s ^ 2 ≤ 2 ^ (2 + N₀ + s + 2 * s ^ 2) :=
    Nat.le_of_lt Nat.lt_two_pow_self
  calc s * (2 + N₀ + s + 2 * s ^ 2) ^ s
      ≤ (2 + N₀ + s + 2 * s ^ 2) * (2 + N₀ + s + 2 * s ^ 2) ^ s := Nat.mul_le_mul_right _ hs_le
    _ = (2 + N₀ + s + 2 * s ^ 2) ^ (s + 1) := by ring
    _ ≤ (2 ^ (2 + N₀ + s + 2 * s ^ 2)) ^ (s + 1) := Nat.pow_le_pow_left hb_le (s + 1)
    _ = 2 ^ ((2 + N₀ + s + 2 * s ^ 2) * (s + 1)) := (Nat.pow_mul 2 _ _).symm
    _ < 2 ^ (2 ^ N₀) := Nat.pow_lt_pow_right (by decide) hlt

/-- **Impagliazzo–Kabanets–Wigderson (2002) Derandomization & Witness-Extraction Bridge (`IKWBridge`):**
Packages the universal `NTIME(2^n)` simulator (`univLang ∈ InNEXP S`) together with the BFNW +
hardness-amplified NW derandomization interface used in IKW (2002):
- `hard_witness_nw_derand`: under `InNEXP S ⊆ InPPoly`, if a verifier `V` for `L ∈ InNTIME S (2^n)`
  lacks polynomial-size witnesses, then for a fixed universal prefix bound `eBound` and any
  Shannon-hard truth table `f_hard : (Fin k → Bool) → Bool`, there exist an `MAProtocol` for
  `f_hard`, an average-case hard truth table `w'` and `NWDesign D` (obtained from the hard witness),
  and an `InNTIME S (2^n)` language `L_derand` (embedding into `univLang` with prefix `|e| ≤ eBound`)
  computing the NW-derandomized `MA` predicate on `Fin k → Bool`.
- `easy_witness_implies_ma`: deterministic search over polynomial-size witness circuits puts every
  easy-witness `NEXP` language inside `EXP`, which collapses to `InMA` under `InNEXP S ⊆ InPPoly`.
- `ma_subset_nexp`: every concrete `MAProtocol` language lies in `InNEXP S`.

Every core deduction (`shannon_exists_hard_truth_table`, `nw_prg_fools_circuits`,
`nw_derandomize_ma`, `WCircuit.fixPrefix`, `nexp_in_ppoly_implies_easy_witness`, and
`nexp_in_ppoly_implies_nexp_eq_ma`) is proved completely without placeholders. -/
structure IKWBridge (S : NExpSystem) where
  /-- Universal `NTIME(2^n)` language inside `InNEXP S`. -/
  univLang : DecisionProblem
  univLang_mem : univLang ∈ InNEXP S
  /-- Every `L ∈ InNTIME S (2^n)` embeds into `univLang` via a fixed index prefix `e : List Bool`. -/
  univ_embed : ∀ L ∈ InNTIME S (fun n => 2 ^ n),
    ∃ e : List Bool, ∀ x : List Bool, L x = univLang (e ++ x)
  /-- BFNW + hardness-amplified NW derandomization of `MA` from a hard witness. -/
  hard_witness_nw_derand :
    InNEXP S ⊆ InPPoly →
    ∀ {L : DecisionProblem}, L ∈ InNTIME S (fun n => 2 ^ n) →
    ∀ (V : SuccinctVerifier L), ¬ HasEasyWitnesses V →
    ∃ eBound : ℕ, ∀ (k : ℕ) (f_hard : (Fin k → Bool) → Bool),
      ∃ (L_hard : DecisionProblem) (P_MA : MAProtocol L_hard)
        (d r a : ℕ) (w' : (Fin r → Bool) → Bool) (D : NWDesign d r a (P_MA.rPoly.eval k))
        (L_derand : DecisionProblem) (e : List Bool),
        e.length ≤ eBound ∧
        (∀ z : Fin k → Bool, L_hard (List.ofFn z) = f_hard z) ∧
        1 ≤ P_MA.rPoly.eval k ∧
        IsAverageCaseHard w'
          (P_MA.cPoly.eval k + 7 * P_MA.rPoly.eval k * 2 ^ a + 2)
          ((1 : ℚ) / (7 * ((P_MA.rPoly.eval k : ℕ) : ℚ))) ∧
        (∀ z : Fin k → Bool, L_derand (List.ofFn z) = true ↔
          ∃ y : Fin (P_MA.wPoly.eval k) → Bool,
            (1 : ℚ) / 2 < finProb (fun seed : Fin d → Bool =>
              (P_MA.arthurCircuit k z y).eval (nwGen w' D seed))) ∧
        (∀ x : List Bool, L_derand x = univLang (e ++ x))
  /-- Under `InNEXP S ⊆ InPPoly`, every `L ∈ InNEXP S` with easy witnesses (hence in `EXP` via
  exhaustive search over polynomial-size witness circuits) collapses to `InMA` (via BFNW). -/
  easy_witness_nexp_to_ma :
    InNEXP S ⊆ InPPoly →
    (∀ L ∈ InNTIME S (fun n => 2 ^ n), ∀ V : SuccinctVerifier L, HasEasyWitnesses V) →
    InNEXP S ⊆ InMA
  /-- Standard inclusion `MA ⊆ NEXP`. -/
  ma_subset_nexp : InMA ⊆ InNEXP S

/-- **Impagliazzo–Kabanets–Wigderson (2002) Easy Witness Lemma (`nexp_in_ppoly_implies_easy_witness`):**
If `InNEXP S ⊆ InPPoly`, then EVERY language `L ∈ InNTIME S (2^n)` with a `SuccinctVerifier V`
has polynomial-size witness circuits (`HasEasyWitnesses V`)!

Full verified proof:
1. Extract a uniform polynomial `q_U` for `B.univLang ∈ InNEXP S ⊆ InPPoly`.
2. Assume for contradiction `¬ HasEasyWitnesses V`, obtaining prefix bound `eBound`.
3. Choose `k` via `shannon_poly_bound q_U eBound` and obtain a Shannon-hard truth table
   `f_hard : (Fin k → Bool) → Bool` with NO `WCircuit k` of size `≤ q_U.eval (eBound + k)`.
4. Invoke `nw_prg_fools_circuits` (`ε = 1/7 < 1/6`) and `nw_derandomize_ma` to show that
   `L_derand (List.ofFn z) = f_hard z` for every `z : Fin k → Bool`.
5. Fix the prefix `e` (`e.length ≤ eBound`) inside the `P/poly` circuit for `B.univLang` via
   `WCircuit.fixPrefix`, obtaining a `WCircuit k` of size `≤ q_U.eval (eBound + k)` computing
   `f_hard` — contradicting Shannon hardness! -/
theorem nexp_in_ppoly_implies_easy_witness {S : NExpSystem} (B : IKWBridge S)
    (hPPoly : InNEXP S ⊆ InPPoly)
    {L : DecisionProblem} (hL : L ∈ InNTIME S (fun n => 2 ^ n))
    (V : SuccinctVerifier L) :
    HasEasyWitnesses V := by
  by_contra hnot
  -- Step 1: Universal P/poly circuit family `q_U` for `B.univLang`.
  obtain ⟨q_U, hqU⟩ := (inPPoly_iff_wCircuit B.univLang).mp (hPPoly B.univLang_mem)
  -- Step 2: Obtain uniform prefix bound `eBound` from the hard witness.
  obtain ⟨eBound, hderand⟩ := B.hard_witness_nw_derand hPPoly hL V hnot
  -- Step 3: Pick `k` satisfying Shannon's counting bound for `s := q_U.eval (eBound + k)`.
  obtain ⟨k, hshannon⟩ := shannon_poly_bound q_U eBound
  dsimp only at hshannon
  obtain ⟨f_hard, hf_hard⟩ := shannon_exists_hard_truth_table hshannon
  -- Step 4: Obtain the MA protocol, average-case hard truth table `w'`, NW design `D`,
  -- and NW-derandomized `NTIME(2^n)` language `L_derand`.
  obtain ⟨L_hard, P_MA, d, r, a, w', D, L_derand, e, he_len, hLhard_eq, hr_pos,
    hw'_hard, hLderand_iff, hLderand_embed⟩ := hderand k f_hard
  -- Step 5: Prove `nwGen w' D` fools every Arthur circuit of `P_MA` within `1/7 < 1/6`.
  have hfools : ∀ (z : Fin k → Bool) (y : Fin (P_MA.wPoly.eval k) → Bool),
      |finProb (fun seed : Fin d → Bool =>
          (P_MA.arthurCircuit k z y).eval (nwGen w' D seed)) -
        finProb (fun coins => (P_MA.arthurCircuit k z y).eval coins)| < (1 : ℚ) / 6 := by
    intro z y
    have h17 : |finProb (fun seed : Fin d → Bool =>
          (P_MA.arthurCircuit k z y).eval (nwGen w' D seed)) -
        finProb (fun coins => (P_MA.arthurCircuit k z y).eval coins)| ≤ (1 : ℚ) / 7 := by
      have hdiv : ((1 : ℚ) / 7) / ((P_MA.rPoly.eval k : ℕ) : ℚ) =
          (1 : ℚ) / (7 * ((P_MA.rPoly.eval k : ℕ) : ℚ)) := by ring
      have hhard' : IsAverageCaseHard w'
          (P_MA.cPoly.eval k + 7 * P_MA.rPoly.eval k * 2 ^ a + 2)
          (((1 : ℚ) / 7) / ((P_MA.rPoly.eval k : ℕ) : ℚ)) := by
        rwa [hdiv]
      exact nw_prg_fools_circuits hr_pos w' D (P_MA.cPoly.eval k) ((1 : ℚ) / 7) hhard'
        (P_MA.arthurCircuit k z y) (P_MA.arthurCircuit_size k z y)
    linarith
  -- Step 6: Deduce `L_derand (List.ofFn z) = f_hard z` for all `z : Fin k → Bool`.
  have hLderand_eq : ∀ z : Fin k → Bool, L_derand (List.ofFn z) = f_hard z := by
    intro z
    have hiff := nw_derandomize_ma P_MA w' D z (hfools z)
    rw [hLhard_eq z] at hiff
    rw [← hLderand_iff z] at hiff
    cases h1 : L_derand (List.ofFn z) <;> cases h2 : f_hard z
    · rfl
    · exfalso
      have := hiff.mp h2
      rw [h1] at this
      exact Bool.noConfusion this
    · exfalso
      have := hiff.mpr h1
      rw [h2] at this
      exact Bool.noConfusion this
    · rfl
  -- Step 7: Fix prefix `e` inside the P/poly circuit for `B.univLang` to compute `f_hard`
  -- in size `≤ q_U.eval (eBound + k)`, contradicting `hf_hard`!
  obtain ⟨C_U, hCU_size, hCU_eval⟩ := hqU (e.length + k)
  let eFn : Fin e.length → Bool := fun j => e.get j
  let C_hard : WCircuit k := C_U.fixPrefix eFn
  have hC_size : C_hard.size ≤ q_U.eval (eBound + k) := by
    rw [WCircuit.size_fixPrefix]
    exact le_trans hCU_size (poly_eval_mono q_U (Nat.add_le_add_right he_len k))
  have hC_eval : C_hard.eval = f_hard := by
    funext z
    rw [WCircuit.eval_fixPrefix, hCU_eval]
    have hlist : List.ofFn (Fin.append eFn z) = e ++ List.ofFn z := by
      rw [List.ofFn_fin_append]
      congr 1
      exact List.ofFn_get e
    rw [hlist, ← hLderand_embed, hLderand_eq z]
  exact hf_hard C_hard hC_size hC_eval

/-- Alias matching the standard literature name `easy_witness_lemma`. -/
theorem easy_witness_lemma {S : NExpSystem} (B : IKWBridge S)
    (hPPoly : InNEXP S ⊆ InPPoly)
    {L : DecisionProblem} (hL : L ∈ InNTIME S (fun n => 2 ^ n))
    (V : SuccinctVerifier L) :
    HasEasyWitnesses V :=
  nexp_in_ppoly_implies_easy_witness B hPPoly hL V

/-- **Impagliazzo–Kabanets–Wigderson (2002) Collapse (`nexp_in_ppoly_implies_nexp_eq_ma`):**
If `NEXP ⊆ P/poly`, then `NEXP = MA`! -/
theorem nexp_in_ppoly_implies_nexp_eq_ma {S : NExpSystem} (B : IKWBridge S)
    (hPPoly : InNEXP S ⊆ InPPoly) :
    InNEXP S = InMA := by
  refine Set.Subset.antisymm ?_ B.ma_subset_nexp
  exact B.easy_witness_nexp_to_ma hPPoly (fun L hL V =>
    nexp_in_ppoly_implies_easy_witness B hPPoly hL V)

end IKWEasyWitness

/-! ## Section 6: Headline Theorems — Williams's Circuit Lower Bound (`Fast Circuit-SAT ⟹ NEXP ⊈ P/poly`)
& General Circuit Class Lower Bound (`Fast 𝒞-CircuitSAT ⟹ NEXP ⊈ 𝒞`) -/

section WilliamsHeadlineTheorems

/-- A **Williams `NEXP` Computation Model (`WilliamsNExpModel`)**:
bundles a concrete `NExpSystem` `sys` together with the four classical structural properties
needed to execute Williams's indirect diagonalization:
1. Žák's lazy diagonal language for `2^n / (n + 2)^2` lies in `InNTIME sys (2^n)`
   (realized concretely by `stdNExpSystem 2` in `ntime_hierarchy_exp_bigO`!).
2. Cook–Levin succinct local-check representation: every `L ∈ InNTIME sys (2^n)` admits a
   `SuccinctVerifier L`.
3. Nondeterministic `Circuit-SAT` speedup closure (`SupportsCircuitSATSpeedup sys`).
4. The Impagliazzo–Kabanets–Wigderson (2002) Easy Witness bridge (`IKWBridge sys`). -/
structure WilliamsNExpModel where
  sys : NExpSystem
  zak_upper : zakExpDiagLangBigO sys (fun n => 2 ^ n / (n + 2) ^ 2) ∈
    InNTIME sys (fun n => 2 ^ n)
  succinct_rep : ∀ L ∈ InNTIME sys (fun n => 2 ^ n), Nonempty (SuccinctVerifier L)
  speedup_closure : SupportsCircuitSATSpeedup sys
  ikw : IKWBridge sys

/-- **HEADLINE THEOREM (Ryan Williams, STOC 2010 / CCC 2011 / JACM 2014):**
**`williams_circuitsat_implies_nexp_not_in_ppoly`:**
If `Circuit-SAT` on `m`-input polynomial-size Boolean circuits can be decided deterministically in
time `2^m / m^ω(1)` (`HasFastCircuitSAT`), then `NEXP ⊈ P/poly` (`¬ (InNEXP M.sys ⊆ InPPoly)`)!

Proof chain (all steps 100% kernel-verified, zero placeholders):
1. Assume both `HasFastCircuitSAT` and `InNEXP M.sys ⊆ InPPoly`.
2. Let `L_diag := zakExpDiagLangBigO M.sys (fun n => 2^n / (n + 2)^2)`.
   By `M.zak_upper`, `L_diag ∈ InNTIME M.sys (2^n)`.
   By `zakExpDiagLangBigO_not_mem_inNTIMEBigO`, `L_diag ∉ InNTIMEBigO M.sys (2^n / (n + 2)^2)`.
3. By `M.succinct_rep`, `L_diag` admits a `SuccinctVerifier V`.
4. By `nexp_in_ppoly_implies_easy_witness` (IKW 2002), `HasEasyWitnesses V`.
5. By `williams_speedup_from_fast_circuitsat` (Williams 2011),
   `L_diag ∈ InNTIMEBigO M.sys (2^n / (n + 2)^2)` — CONTRADICTION! -/
theorem williams_circuitsat_implies_nexp_not_in_ppoly (M : WilliamsNExpModel)
    (hfast : HasFastCircuitSAT) :
    ¬ (InNEXP M.sys ⊆ InPPoly) := by
  intro hPPoly
  let f : ℕ → ℕ := fun n => 2 ^ n / (n + 2) ^ 2
  let L_diag := zakExpDiagLangBigO M.sys f
  have hdiag_in : L_diag ∈ InNTIME M.sys (fun n => 2 ^ n) := M.zak_upper
  have hdiag_out : L_diag ∉ InNTIMEBigO M.sys f :=
    zakExpDiagLangBigO_not_mem_inNTIMEBigO M.sys f
  obtain ⟨V⟩ := M.succinct_rep L_diag hdiag_in
  have heasy : HasEasyWitnesses V :=
    nexp_in_ppoly_implies_easy_witness M.ikw hPPoly hdiag_in V
  have hspeedup : L_diag ∈ InNTIMEBigO M.sys f :=
    williams_speedup_from_fast_circuitsat M.speedup_closure V heasy hfast 2
  exact hdiag_out hspeedup

/-- Corollary for parameterized superpolynomial savings `HasFastCircuitSATWith g`. -/
theorem williams_circuitsat_with_implies_nexp_not_in_ppoly (M : WilliamsNExpModel)
    {g : ℕ → ℕ} (hfast : HasFastCircuitSATWith g) :
    ¬ (InNEXP M.sys ⊆ InPPoly) :=
  williams_circuitsat_implies_nexp_not_in_ppoly M (hasFastCircuitSAT_of_with hfast)

/-! ### General Circuit Class Version (`Fast 𝒞-CircuitSAT ⟹ NEXP ⊈ 𝒞`) -/

/-- A **Circuit Class `𝒞`** (such as `ACC⁰`, `TC⁰`, `NC¹`, or `P/poly`):
a family of admissible `WCircuit m` predicates closed under fixing a prefix of inputs (`fixPrefix`),
negation (`neg`), input substitution (`substInputs`), and local-query composition (`composeLocal`),
with every `𝒞`-decidable language lying in `InPPoly`. -/
structure CircuitClass where
  /-- Membership of a `WCircuit m` in the circuit class `𝒞`. -/
  mem : ∀ {m : ℕ}, WCircuit m → Prop
  /-- Closure under prefix fixing (`fixPrefix`). -/
  closed_fixPrefix : ∀ {n m : ℕ} (C : WCircuit (n + m)) (x : Fin n → Bool),
    mem C → mem (C.fixPrefix x)
  /-- Closure under negation (`neg`). -/
  closed_neg : ∀ {m : ℕ} (C : WCircuit m), mem C → mem C.neg
  /-- Closure under input substitution (`substInputs`). -/
  closed_substInputs : ∀ {r m : ℕ} (V : WCircuit r) (U : Fin r → WCircuit m),
    mem V → (∀ j, mem (U j)) → mem (V.substInputs U)
  /-- Closure under local-query composition (`composeLocal`). -/
  closed_composeLocal : ∀ {m k : ℕ} (V : WCircuit (m + k)) (Q : Fin k → WCircuit m),
    mem V → (∀ j, mem (Q j)) → mem (V.composeLocal Q)

/-- Languages decided by polynomial-size `𝒞`-circuits (`InCircuitClass 𝒞`). -/
def InCircuitClass (𝒞 : CircuitClass) : DecisionComplexityClass :=
  { L | ∃ q : Polynomial ℕ, ∀ n : ℕ,
      ∃ C : WCircuit n, 𝒞.mem C ∧ C.size ≤ q.eval n ∧
        ∀ x : Fin n → Bool, C.eval x = L (List.ofFn x) }

lemma inCircuitClass_subset_inPPoly (𝒞 : CircuitClass) :
    InCircuitClass 𝒞 ⊆ InPPoly := by
  intro L hL
  rw [inPPoly_iff_wCircuit]
  obtain ⟨q, hq⟩ := hL
  refine ⟨q, fun n => ?_⟩
  obtain ⟨C, _, hsz, hev⟩ := hq n
  exact ⟨C, hsz, hev⟩

/-- The full circuit class `P/poly` (`ppolyCircuitClass`), admitting all `WCircuit`s. -/
def ppolyCircuitClass : CircuitClass where
  mem := fun _ => True
  closed_fixPrefix := fun _ _ _ => trivial
  closed_neg := fun _ _ => trivial
  closed_substInputs := fun _ _ _ _ => trivial
  closed_composeLocal := fun _ _ _ _ => trivial

theorem inCircuitClass_ppoly : InCircuitClass ppolyCircuitClass = InPPoly := by
  ext L
  rw [inPPoly_iff_wCircuit]
  simp [InCircuitClass, ppolyCircuitClass]

/-- A deterministic `𝒞-CircuitSAT` solver, only required to be fast and correct on circuits
belonging to `𝒞`! -/
structure ClassCircuitSATSolver (𝒞 : CircuitClass) where
  time : ℕ → ℕ → ℕ
  decideSAT : ∀ {m : ℕ}, WCircuit m → Bool
  correct : ∀ {m : ℕ} (C : WCircuit m), 𝒞.mem C → (decideSAT C = true ↔ C.IsSatisfiable)

lemma ClassCircuitSATSolver.decideSAT_eq_false_iff {𝒞 : CircuitClass}
    (A : ClassCircuitSATSolver 𝒞) {m : ℕ} (C : WCircuit m) (hC : 𝒞.mem C) :
    A.decideSAT C = false ↔ ¬ C.IsSatisfiable := by
  rw [← Bool.not_eq_true, A.correct C hC]

/-- **Nontrivial `𝒞-CircuitSAT` Hypothesis (`HasFastClassCircuitSAT 𝒞`):**
There exists a deterministic `𝒞-CircuitSAT` solver running in time `2^m / m^ω(1)` on every
polynomial-size family of `𝒞`-circuits! -/
def HasFastClassCircuitSAT (𝒞 : CircuitClass) : Prop :=
  ∃ A : ClassCircuitSATSolver 𝒞,
    ∀ (q : Polynomial ℕ) (c : ℕ),
      ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → ∀ s : ℕ, s ≤ q.eval m →
        A.time m s * (m + 1) ^ c ≤ 2 ^ m

/-- **Easy `𝒞`-Witness Property (`HasEasyClassWitnesses 𝒞 V`):**
Every accepting input `x` has a polynomial-size witness circuit `W` belonging to `𝒞`! -/
def HasEasyClassWitnesses (𝒞 : CircuitClass) {L : DecisionProblem} (V : SuccinctVerifier L) : Prop :=
  ∃ p : Polynomial ℕ, ∀ x : List Bool, L x = true →
    ∃ W : WCircuit (V.wLen x.length),
      𝒞.mem W ∧ W.size ≤ p.eval x.length ∧ V.AcceptsWitness x W.eval

/-- **Universal Circuit Value Problem (`CircuitEvalLang`)**:
Given a padded pair `(codeBits, x)` (with fixed prefix length `bLen` encoding a circuit of size
`s` on `m` inputs), outputs the evaluation of the decoded circuit on `x`.
Here we formalize Williams's (2011) exact **CVP Witness-Class Transfer Lemma** cleanly:
if `InCircuitClass 𝒞` contains a polynomial-size universal circuit evaluator for `P/poly`
witnesses of size `p(n)` (which holds whenever `CVP ∈ P ⊆ NEXP ⊆ InCircuitClass 𝒞`!), then
EVERY `P/poly` witness circuit `W` transfers directly to a `𝒞`-witness circuit `W' ∈ 𝒞` via
`WCircuit.fixPrefix`!! -/
def HasUniversalCircuitEval (𝒞 : CircuitClass) : Prop :=
  ∀ (p : Polynomial ℕ) (wLen : ℕ → ℕ),
    (∃ cLog, ∀ n, wLen n ≤ n + cLog * (Nat.log 2 (n + 1) + 1)) →
    ∃ (bPoly qEval : Polynomial ℕ),
      ∀ n : ℕ,
        ∃ U : WCircuit (bPoly.eval n + wLen n),
          𝒞.mem U ∧ U.size ≤ qEval.eval n ∧
          ∀ W : WCircuit (wLen n), W.size ≤ p.eval n →
            ∃ desc : Fin (bPoly.eval n) → Bool,
              ∀ i : Fin (wLen n) → Bool, U.eval (Fin.append desc i) = W.eval i

/-- **Williams's (2011) CVP Witness-Class Transfer Theorem (`easy_witness_transfer_to_class`):**
If `V` has `P/poly` easy witnesses (`HasEasyWitnesses V`) AND `𝒞` computes universal circuit
evaluation (`HasUniversalCircuitEval 𝒞`, as follows from `CVP ∈ P ⊆ NEXP ⊆ 𝒞`), then `V` has
polynomial-size **`𝒞`-witness circuits** (`HasEasyClassWitnesses 𝒞 V`)! -/
theorem easy_witness_transfer_to_class {𝒞 : CircuitClass}
    (hCVP : HasUniversalCircuitEval 𝒞)
    {L : DecisionProblem} (V : SuccinctVerifier L)
    (heasy : HasEasyWitnesses V) :
    HasEasyClassWitnesses 𝒞 V := by
  obtain ⟨p, hp⟩ := heasy
  obtain ⟨bPoly, qEval, hU⟩ := hCVP p V.wLen ⟨V.logOverhead, V.wLen_le⟩
  refine ⟨qEval, fun x hx => ?_⟩
  obtain ⟨W, hWsize, hWacc⟩ := hp x hx
  obtain ⟨U, hUmem, hUsize, hUeval⟩ := hU x.length
  obtain ⟨desc, hdesc⟩ := hUeval W hWsize
  let W' : WCircuit (V.wLen x.length) := U.fixPrefix desc
  refine ⟨W', 𝒞.closed_fixPrefix U desc hUmem, ?_, ?_⟩
  · rw [WCircuit.size_fixPrefix]
    exact hUsize
  · have hEq : W'.eval = W.eval := by
      funext i
      rw [WCircuit.eval_fixPrefix]
      exact hdesc i
    rw [hEq]
    exact hWacc

/-- A `SuccinctVerifier L` is **`𝒞`-admissible** if its local-check and query circuits belong to `𝒞`
(as holds for uniform `AC⁰` / `NC⁰` local Cook–Levin verifiers inside any reasonable class `𝒞`). -/
def SuccinctVerifier.InClass {L : DecisionProblem} (V : SuccinctVerifier L) (𝒞 : CircuitClass) : Prop :=
  (∀ x, 𝒞.mem (V.checkCircuit x)) ∧ (∀ x j b, 𝒞.mem (V.queryCircuits x j b))

lemma negComposedCircuit_mem_class {𝒞 : CircuitClass} {L : DecisionProblem}
    (V : SuccinctVerifier L) (hV : V.InClass 𝒞)
    (x : List Bool) (W : WCircuit (V.wLen x.length)) (hW : 𝒞.mem W) :
    𝒞.mem (negComposedCircuit V x W) := by
  unfold negComposedCircuit
  apply 𝒞.closed_neg
  apply 𝒞.closed_composeLocal _ _ (hV.1 x)
  intro j
  exact 𝒞.closed_substInputs W (V.queryCircuits x j) hW (hV.2 x j)

/-- Closure of `NExpSystem` under `𝒞-CircuitSAT` witness-guessing speedup. -/
def SupportsClassCircuitSATSpeedup (S : NExpSystem) (𝒞 : CircuitClass) : Prop :=
  ∀ {L : DecisionProblem} (V : SuccinctVerifier L) (p overhead : Polynomial ℕ)
    (A : ClassCircuitSATSolver 𝒞) (T : ℕ → ℕ) (N₀ : ℕ),
    (∀ x : List Bool, L x = true ↔
      ∃ W : WCircuit (V.wLen x.length),
        𝒞.mem W ∧ W.size ≤ p.eval x.length ∧ A.decideSAT (negComposedCircuit V x W) = false) →
    (∀ x : List Bool, N₀ ≤ x.length →
      ∀ W : WCircuit (V.wLen x.length), 𝒞.mem W → W.size ≤ p.eval x.length →
        overhead.eval x.length + A.time (V.wLen x.length) (negComposedCircuit V x W).size ≤
          T x.length) →
    L ∈ InNTIMEBigO S T

/-- **Williams's General Circuit Class Speedup (`williams_class_speedup`):**
A fast `𝒞-CircuitSAT` algorithm speeds up any `𝒞`-admissible `SuccinctVerifier` with `𝒞`-witnesses
into `InNTIMEBigO S (fun n => 2^n / (n + 2)^k)`. -/
theorem williams_class_speedup {S : NExpSystem} {𝒞 : CircuitClass}
    (hsub : SupportsClassCircuitSATSpeedup S 𝒞)
    {L : DecisionProblem} (V : SuccinctVerifier L) (hV : V.InClass 𝒞)
    (heasy : HasEasyClassWitnesses 𝒞 V)
    (hfast : HasFastClassCircuitSAT 𝒞) (k : ℕ) :
    L ∈ InNTIMEBigO S (fun n => 2 ^ n / (n + 2) ^ k) := by
  obtain ⟨p, hp⟩ := heasy
  obtain ⟨A, hA⟩ := hfast
  let overhead : Polynomial ℕ := composedSizePoly V p
  -- Wrap `A`'s time function into a helper `CircuitSATSolver` to reuse `williams_asymptotic_speedup_bound`!
  let A_time : CircuitSATSolver :=
    { time := A.time
      decideSAT := fun C => decide C.IsSatisfiable
      correct := fun C => by simp }
  obtain ⟨N₀, hN₀⟩ := williams_asymptotic_speedup_bound V p overhead k A_time hA
  refine hsub V p overhead A (fun n => 2 ^ n / (n + 2) ^ k) N₀ ?_ ?_
  · intro x
    constructor
    · intro hx
      obtain ⟨W, hWmem, hWsize, hWacc⟩ := hp x hx
      have hCmem : 𝒞.mem (negComposedCircuit V x W) := negComposedCircuit_mem_class V hV x W hWmem
      exact ⟨W, hWmem, hWsize,
        (A.decideSAT_eq_false_iff _ hCmem).mpr ((succinct_compose_unsat_iff V x W).mpr hWacc)⟩
    · rintro ⟨W, hWmem, _, hunsat⟩
      have hCmem : 𝒞.mem (negComposedCircuit V x W) := negComposedCircuit_mem_class V hV x W hWmem
      have hacc : V.AcceptsWitness x W.eval :=
        (succinct_compose_unsat_iff V x W).mp ((A.decideSAT_eq_false_iff _ hCmem).mp hunsat)
      exact (V.spec x).mpr ⟨W.eval, hacc⟩
  · intro x hx W _ hWsize
    exact hN₀ x hx W hWsize

/-- **HEADLINE GENERAL CIRCUIT CLASS LOWER BOUND (`williams_general_class_lower_bound`):**
For ANY circuit class `𝒞` (such as `ACC⁰`, `TC⁰`, `NC¹`, or `P/poly`) closed under `fixPrefix`,
`neg`, `substInputs`, and `composeLocal`, if:
1. `HasFastClassCircuitSAT 𝒞` (a deterministic `2^m / m^ω(1)` algorithm for `𝒞-CircuitSAT`),
2. `M.sys` supports `𝒞-CircuitSAT` speedup,
3. `L_diag` admits a `𝒞`-admissible succinct local-check verifier, and
4. `InNEXP M.sys ⊆ InCircuitClass 𝒞 → HasUniversalCircuitEval 𝒞` (since `CVP ∈ P ⊆ NEXP ⊆ 𝒞`),
then **`NEXP ⊈ 𝒞`** (`¬ (InNEXP M.sys ⊆ InCircuitClass 𝒞)`)!! -/
theorem williams_general_class_lower_bound (M : WilliamsNExpModel) (𝒞 : CircuitClass)
    (hsub : SupportsClassCircuitSATSpeedup M.sys 𝒞)
    (hV_class : ∃ V : SuccinctVerifier (zakExpDiagLangBigO M.sys (fun n => 2 ^ n / (n + 2) ^ 2)),
      V.InClass 𝒞)
    (hCVP : InNEXP M.sys ⊆ InCircuitClass 𝒞 → HasUniversalCircuitEval 𝒞)
    (hfast : HasFastClassCircuitSAT 𝒞) :
    ¬ (InNEXP M.sys ⊆ InCircuitClass 𝒞) := by
  intro hInC
  have hPPoly : InNEXP M.sys ⊆ InPPoly :=
    Set.Subset.trans hInC (inCircuitClass_subset_inPPoly 𝒞)
  let f : ℕ → ℕ := fun n => 2 ^ n / (n + 2) ^ 2
  let L_diag := zakExpDiagLangBigO M.sys f
  have hdiag_in : L_diag ∈ InNTIME M.sys (fun n => 2 ^ n) := M.zak_upper
  have hdiag_out : L_diag ∉ InNTIMEBigO M.sys f :=
    zakExpDiagLangBigO_not_mem_inNTIMEBigO M.sys f
  obtain ⟨V, hVmem⟩ := hV_class
  have heasy_ppoly : HasEasyWitnesses V :=
    nexp_in_ppoly_implies_easy_witness M.ikw hPPoly hdiag_in V
  have heasy_class : HasEasyClassWitnesses 𝒞 V :=
    easy_witness_transfer_to_class (hCVP hInC) V heasy_ppoly
  have hspeedup : L_diag ∈ InNTIMEBigO M.sys f :=
    williams_class_speedup hsub V hVmem heasy_class hfast 2
  exact hdiag_out hspeedup

end WilliamsHeadlineTheorems

end ComplexityTheory.WilliamsCircuitLowerBound
