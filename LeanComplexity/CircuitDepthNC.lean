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
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Circuit Depth, Formula Balancing, and the Parallel Hierarchy `NC`, `AC`, `TC` (`[PROVED]`)

This module develops foundational results in Boolean formula balancing and parallel circuit
complexity on top of `LeanComplexity.Circuit`:

## Structure & Epistemic Status

1. **Section 1 — Boolean Formulas, Separator Lemma, Spira (1971) & Brent (1974) Balancing (`[PROVED]`):**
   - `BoolFormula n`: fan-in-2 Boolean formulas over `Fin n` with `leafSize`, `depth`, `nodeCount`,
     and `eval`.
   - `nnf`: negation-normal-form pass preserving `eval` and `leafSize` while eliminating double
     negations so that `depth ≤ leafSize` and `nodeCount ≤ 3 * leafSize`.
   - `FormulaCtx n` with `plug`, `sideSize`, `comp`, `plug_eval_congr`, `leafSize_plug`, and
     constant-folding `plugElim`.
   - `formula_separator_exists`: every formula `φ` with `2 ≤ φ.leafSize` decomposes as
     `ctx.plug ψ = φ` with `φ.leafSize ≤ 3 * ψ.leafSize ≤ 2 * φ.leafSize`.
   - `threshold_separator_exists`: for any `1 ≤ A < φ.leafSize`, there exist `ctx, ψ` with
     `ctx.plug ψ = φ`, `ψ.leafSize ≤ A`, and `A < 2 * ψ.leafSize`.
   - `spira_formula_balancing`: Spira's 1971 balancing theorem yielding an equivalent `φ'` with
     `φ'.depth ≤ 6 * Nat.clog 2 φ.leafSize + 1` (and `≤ 6 * Nat.clog 2 φ.leafSize` for
     `φ.leafSize ≥ 2`) and `φ'.leafSize ≤ φ.leafSize ^ 4`.
   - `brent_formula_balancing`: Brent-style asymmetric recurrence yielding an equivalent `φ'`
     with `φ'.depth ≤ 5 * Nat.log 2 φ.leafSize + 3` and `φ'.leafSize ≤ φ.leafSize ^ 4`.
   - `spira_witness_skewed8`: concrete 8-variable right-skewed conjunction of depth `7` balanced
     to strictly smaller depth with verified equivalence on all inputs.

2. **Section 2 — Parallel Circuit Hierarchy `NC^k`, `AC^k`, `TC^k`, `NC` (`[PROVED]`):**
   - `LayerGate n` (`const`, `input`, `not`, `and`, `or`, `thr`) and `LayeredCircuit n` (acyclic
     layered DAG over input wires `0 .. n - 1`, so `depth = layers.length` is exact gate depth).
   - Non-uniform complexity classes `InNC k`, `InAC k`, `InTC k`, `InNC_union`, `InAC_union`,
     `InTC_union` over `LangFamily := ∀ n : ℕ, (Fin n → Bool) → Bool`.
   - Constructive inclusions: `inNC_subset_inAC`, `inAC_subset_inTC`, monotonicity
     `inNC_mono` / `inAC_mono` / `inTC_mono`, `inAC_subset_inNC_succ` (parallel pairwise binary
     tree reduction), `inTC_subset_inNC_succ` (parallel carry-save adder tree + ripple-carry
     threshold comparator, giving `TC⁰ ⊆ NC¹`), `inNC_union_eq_inAC_union`, and
     `inNC_union_eq_inTC_union` (`NC = AC = TC`).
   - `formula_to_NC1`: polynomial leaf-size `BoolFormula` families lie in `InNC 1` via
     Spira balancing and parallel circuit merging `LayeredCircuit.zipPar`.
   - `inNC_union_subset_inPPoly`: direct compilation of `LayeredCircuit` into
     `ComplexityTheory.CircuitGate`, proving membership in `ComplexityTheory.InPPoly`.

3. **Section 3 — Carry-Lookahead Binary Addition in `AC^0` (`[PROVED]`):**
   - `toNatLSB`, `carryBit`, closed-form carry-lookahead characterizations `carryBit_eq_cla` and
     `carryBit_eq_false_iff`, `addBits`, and `toNatLSB_addBits`.
   - Explicit `claCircuit n i : LayeredCircuit (2 * n)` computing output bit `i` of `a + b` with
     `claCircuit_isAC`, `claCircuit_depth_le` (`≤ 6`), `claCircuit_size_le`
     (`≤ 4 * n ^ 2 + 12 * n + 8`), and `claCircuit_eval`.
   - `cla_add_bit_in_AC0` and concrete numerical witness `cla_witness_4` (`5 + 11 = 16`,
     `15 + 1 = 16`).

4. **Section 4 — Basic Functions in `AC^0` and `NC^1` (`[PROVED]`):**
   - `andAll_in_AC0`, `orAll_in_AC0`, and `parity_in_NC1` via a dual-rail balanced XOR binary tree
     of depth `O(log n)` and proved size bound `O(n log n)`.
   - Concrete witness `parity_witness_4`.

*References:*
- P. M. Spira, *On time-hardware complexity tradeoffs for Boolean functions*, Proc. 4th Hawaii
  Int. Symp. on System Sciences, 1971, pp. 525–527.
- R. P. Brent, *The parallel evaluation of general arithmetic expressions*, J. ACM 21(2), 1974,
  pp. 201–206.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press,
  2009, Ch. 6.
- H. Vollmer, *Introduction to Circuit Complexity*, Springer, 1999.
-/

@[expose] public section

namespace ComplexityTheory.CircuitDepthNC

/-! ## Section 1 — Boolean Formulas, Separator Lemma, Spira (1971) & Brent (1974) Balancing -/

/-- Fan-in-2 Boolean formula over `n` input variables `Fin n`. -/
inductive BoolFormula (n : ℕ) where
  | const (b : Bool)
  | var (i : Fin n)
  | not (φ : BoolFormula n)
  | and (φ ψ : BoolFormula n)
  | or (φ ψ : BoolFormula n)
  deriving DecidableEq

/-- Number of leaves (`const` and `var` occurrences) in a Boolean formula. -/
def BoolFormula.leafSize {n : ℕ} : BoolFormula n → ℕ
  | .const _ => 1
  | .var _ => 1
  | .not φ => φ.leafSize
  | .and φ ψ => φ.leafSize + ψ.leafSize
  | .or φ ψ => φ.leafSize + ψ.leafSize

/-- Every Boolean formula has at least one leaf. -/
theorem BoolFormula.leafSize_pos {n : ℕ} (φ : BoolFormula n) : 1 ≤ φ.leafSize := by
  induction φ with
  | const _ => simp [leafSize]
  | var _ => simp [leafSize]
  | not _ ih => simpa [leafSize] using ih
  | and _ _ ih₁ ih₂ => simp [leafSize]; omega
  | or _ _ ih₁ ih₂ => simp [leafSize]; omega

/-- Gate depth of a Boolean formula (leaves have depth `0`). -/
def BoolFormula.depth {n : ℕ} : BoolFormula n → ℕ
  | .const _ => 0
  | .var _ => 0
  | .not φ => φ.depth + 1
  | .and φ ψ => max φ.depth ψ.depth + 1
  | .or φ ψ => max φ.depth ψ.depth + 1

/-- Total number of AST nodes in a Boolean formula. -/
def BoolFormula.nodeCount {n : ℕ} : BoolFormula n → ℕ
  | .const _ => 1
  | .var _ => 1
  | .not φ => φ.nodeCount + 1
  | .and φ ψ => φ.nodeCount + ψ.nodeCount + 1
  | .or φ ψ => φ.nodeCount + ψ.nodeCount + 1

/-- Evaluate a Boolean formula on an assignment `x : Fin n → Bool`. -/
def BoolFormula.eval {n : ℕ} : BoolFormula n → (Fin n → Bool) → Bool
  | .const b, _ => b
  | .var i, x => x i
  | .not φ, x => !(φ.eval x)
  | .and φ ψ, x => φ.eval x && ψ.eval x
  | .or φ ψ, x => φ.eval x || ψ.eval x

/-- Predicate characterizing formulas in negation normal form (`not` only wraps variables). -/
def BoolFormula.isNNF {n : ℕ} : BoolFormula n → Bool
  | .const _ => true
  | .var _ => true
  | .not (.var _) => true
  | .not _ => false
  | .and φ ψ => φ.isNNF && ψ.isNNF
  | .or φ ψ => φ.isNNF && ψ.isNNF

/-- Push negations to variables and fold negations of constants. -/
def BoolFormula.nnfAux {n : ℕ} : Bool → BoolFormula n → BoolFormula n
  | false, .const b => .const b
  | true, .const b => .const (!b)
  | false, .var i => .var i
  | true, .var i => .not (.var i)
  | neg, .not φ => nnfAux (!neg) φ
  | false, .and φ ψ => .and (nnfAux false φ) (nnfAux false ψ)
  | true, .and φ ψ => .or (nnfAux true φ) (nnfAux true ψ)
  | false, .or φ ψ => .or (nnfAux false φ) (nnfAux false ψ)
  | true, .or φ ψ => .and (nnfAux true φ) (nnfAux true ψ)

/-- Negation normal form transformation preserving semantics and leaf size. -/
def BoolFormula.nnf {n : ℕ} (φ : BoolFormula n) : BoolFormula n :=
  nnfAux false φ

theorem BoolFormula.nnfAux_eval {n : ℕ} (neg : Bool) (φ : BoolFormula n) (x : Fin n → Bool) :
    (nnfAux neg φ).eval x = if neg then !(φ.eval x) else φ.eval x := by
  induction φ generalizing neg with
  | const b => cases neg <;> simp [nnfAux, eval]
  | var i => cases neg <;> simp [nnfAux, eval]
  | not φ ih =>
    simp only [nnfAux, eval, ih]
    cases neg <;> simp
  | and φ ψ ih₁ ih₂ =>
    cases neg <;> simp [nnfAux, eval, ih₁, ih₂, Bool.not_and]
  | or φ ψ ih₁ ih₂ =>
    cases neg <;> simp [nnfAux, eval, ih₁, ih₂, Bool.not_or]

theorem BoolFormula.nnf_eval {n : ℕ} (φ : BoolFormula n) (x : Fin n → Bool) :
    φ.nnf.eval x = φ.eval x := by
  simpa [nnf] using nnfAux_eval false φ x

theorem BoolFormula.nnfAux_leafSize {n : ℕ} (neg : Bool) (φ : BoolFormula n) :
    (nnfAux neg φ).leafSize = φ.leafSize := by
  induction φ generalizing neg with
  | const b => cases neg <;> simp [nnfAux, leafSize]
  | var i => cases neg <;> simp [nnfAux, leafSize]
  | not φ ih => simpa [nnfAux, leafSize] using ih (!neg)
  | and φ ψ ih₁ ih₂ => cases neg <;> simp [nnfAux, leafSize, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => cases neg <;> simp [nnfAux, leafSize, ih₁, ih₂]

theorem BoolFormula.nnf_leafSize {n : ℕ} (φ : BoolFormula n) :
    φ.nnf.leafSize = φ.leafSize :=
  nnfAux_leafSize false φ

theorem BoolFormula.nnfAux_isNNF {n : ℕ} (neg : Bool) (φ : BoolFormula n) :
    (nnfAux neg φ).isNNF = true := by
  induction φ generalizing neg with
  | const b => cases neg <;> simp [nnfAux, isNNF]
  | var i => cases neg <;> simp [nnfAux, isNNF]
  | not φ ih => simpa [nnfAux] using ih (!neg)
  | and φ ψ ih₁ ih₂ => cases neg <;> simp [nnfAux, isNNF, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => cases neg <;> simp [nnfAux, isNNF, ih₁, ih₂]

theorem BoolFormula.nnf_isNNF {n : ℕ} (φ : BoolFormula n) : φ.nnf.isNNF = true :=
  nnfAux_isNNF false φ

theorem BoolFormula.nnfAux_depth_le {n : ℕ} (neg : Bool) (φ : BoolFormula n) :
    (nnfAux neg φ).depth ≤ φ.depth + if neg then 1 else 0 := by
  induction φ generalizing neg with
  | const _ => cases neg <;> simp [nnfAux, depth]
  | var _ => cases neg <;> simp [nnfAux, depth]
  | not φ ih =>
    have h := ih (!neg)
    cases neg <;> simp [nnfAux, depth] at h ⊢ <;> omega
  | and φ ψ ih₁ ih₂ =>
    have h₁ := ih₁ neg
    have h₂ := ih₂ neg
    cases neg <;> simp [nnfAux, depth] at h₁ h₂ ⊢ <;> omega
  | or φ ψ ih₁ ih₂ =>
    have h₁ := ih₁ neg
    have h₂ := ih₂ neg
    cases neg <;> simp [nnfAux, depth] at h₁ h₂ ⊢ <;> omega

theorem BoolFormula.nnf_depth_le {n : ℕ} (φ : BoolFormula n) : φ.nnf.depth ≤ φ.depth := by
  simpa [nnf] using nnfAux_depth_le false φ

theorem BoolFormula.depth_le_leafSize_of_isNNF {n : ℕ} (φ : BoolFormula n)
    (h : φ.isNNF = true) : φ.depth ≤ φ.leafSize := by
  induction φ with
  | const _ => simp [depth, leafSize]
  | var _ => simp [depth, leafSize]
  | not ψ _ =>
    cases ψ with
    | var _ => simp [depth, leafSize]
    | _ => simp [isNNF] at h
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [isNNF, Bool.and_eq_true] at h
    have h₁ := ih₁ h.1
    have h₂ := ih₂ h.2
    have p₁ := φ₁.leafSize_pos
    have p₂ := φ₂.leafSize_pos
    simp only [depth, leafSize]
    omega
  | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [isNNF, Bool.and_eq_true] at h
    have h₁ := ih₁ h.1
    have h₂ := ih₂ h.2
    have p₁ := φ₁.leafSize_pos
    have p₂ := φ₂.leafSize_pos
    simp only [depth, leafSize]
    omega

theorem BoolFormula.nodeCount_succ_le_of_isNNF {n : ℕ} (φ : BoolFormula n)
    (h : φ.isNNF = true) : φ.nodeCount + 1 ≤ 3 * φ.leafSize := by
  induction φ with
  | const _ => simp [nodeCount, leafSize]
  | var _ => simp [nodeCount, leafSize]
  | not ψ _ =>
    cases ψ with
    | var _ => simp [nodeCount, leafSize]
    | _ => simp [isNNF] at h
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [isNNF, Bool.and_eq_true] at h
    have h₁ := ih₁ h.1
    have h₂ := ih₂ h.2
    simp only [nodeCount, leafSize]
    omega
  | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [isNNF, Bool.and_eq_true] at h
    have h₁ := ih₁ h.1
    have h₂ := ih₂ h.2
    simp only [nodeCount, leafSize]
    omega

theorem BoolFormula.nodeCount_le_of_isNNF {n : ℕ} (φ : BoolFormula n)
    (h : φ.isNNF = true) : φ.nodeCount ≤ 3 * φ.leafSize := by
  have := φ.nodeCount_succ_le_of_isNNF h
  omega

/-- One-hole context for a Boolean formula. -/
inductive FormulaCtx (n : ℕ) where
  | hole
  | not (ctx : FormulaCtx n)
  | andL (ctx : FormulaCtx n) (r : BoolFormula n)
  | andR (l : BoolFormula n) (ctx : FormulaCtx n)
  | orL (ctx : FormulaCtx n) (r : BoolFormula n)
  | orR (l : BoolFormula n) (ctx : FormulaCtx n)

/-- Plug a subformula into the hole of a context. -/
def FormulaCtx.plug {n : ℕ} : FormulaCtx n → BoolFormula n → BoolFormula n
  | .hole, ψ => ψ
  | .not c, ψ => .not (c.plug ψ)
  | .andL c r, ψ => .and (c.plug ψ) r
  | .andR l c, ψ => .and l (c.plug ψ)
  | .orL c r, ψ => .or (c.plug ψ) r
  | .orR l c, ψ => .or l (c.plug ψ)

/-- Total leaf size of the sibling subformulas outside the hole. -/
def FormulaCtx.sideSize {n : ℕ} : FormulaCtx n → ℕ
  | .hole => 0
  | .not c => c.sideSize
  | .andL c r => c.sideSize + r.leafSize
  | .andR l c => l.leafSize + c.sideSize
  | .orL c r => c.sideSize + r.leafSize
  | .orR l c => l.leafSize + c.sideSize

/-- Compose two formula contexts: `(outer.comp inner).plug ψ = outer.plug (inner.plug ψ)`. -/
def FormulaCtx.comp {n : ℕ} : FormulaCtx n → FormulaCtx n → FormulaCtx n
  | .hole, inner => inner
  | .not c, inner => .not (c.comp inner)
  | .andL c r, inner => .andL (c.comp inner) r
  | .andR l c, inner => .andR l (c.comp inner)
  | .orL c r, inner => .orL (c.comp inner) r
  | .orR l c, inner => .orR l (c.comp inner)

theorem FormulaCtx.plug_comp {n : ℕ} (outer inner : FormulaCtx n) (ψ : BoolFormula n) :
    (outer.comp inner).plug ψ = outer.plug (inner.plug ψ) := by
  induction outer with
  | hole => rfl
  | not c ih => simp [comp, plug, ih]
  | andL c r ih => simp [comp, plug, ih]
  | andR l c ih => simp [comp, plug, ih]
  | orL c r ih => simp [comp, plug, ih]
  | orR l c ih => simp [comp, plug, ih]

theorem FormulaCtx.plug_eval_congr {n : ℕ} (ctx : FormulaCtx n) {ψ₁ ψ₂ : BoolFormula n}
    {x : Fin n → Bool} (h : ψ₁.eval x = ψ₂.eval x) :
    (ctx.plug ψ₁).eval x = (ctx.plug ψ₂).eval x := by
  induction ctx with
  | hole => exact h
  | not c ih => simp [plug, BoolFormula.eval, ih]
  | andL c r ih => simp [plug, BoolFormula.eval, ih]
  | andR l c ih => simp [plug, BoolFormula.eval, ih]
  | orL c r ih => simp [plug, BoolFormula.eval, ih]
  | orR l c ih => simp [plug, BoolFormula.eval, ih]

theorem FormulaCtx.leafSize_plug {n : ℕ} (ctx : FormulaCtx n) (ψ : BoolFormula n) :
    (ctx.plug ψ).leafSize = ctx.sideSize + ψ.leafSize := by
  induction ctx with
  | hole => simp [plug, sideSize]
  | not c ih => simp [plug, sideSize, BoolFormula.leafSize, ih]
  | andL c r ih => simp [plug, sideSize, BoolFormula.leafSize, ih]; omega
  | andR l c ih => simp [plug, sideSize, BoolFormula.leafSize, ih]; omega
  | orL c r ih => simp [plug, sideSize, BoolFormula.leafSize, ih]; omega
  | orR l c ih => simp [plug, sideSize, BoolFormula.leafSize, ih]; omega

/-- Constant-folding smart constructors for `BoolFormula`. -/
def mkNot {n : ℕ} : BoolFormula n → BoolFormula n
  | .const b => .const (!b)
  | φ => .not φ

def mkAnd {n : ℕ} : BoolFormula n → BoolFormula n → BoolFormula n
  | .const false, _ => .const false
  | _, .const false => .const false
  | .const true, ψ => ψ
  | φ, .const true => φ
  | φ, ψ => .and φ ψ

def mkOr {n : ℕ} : BoolFormula n → BoolFormula n → BoolFormula n
  | .const true, _ => .const true
  | _, .const true => .const true
  | .const false, ψ => ψ
  | φ, .const false => φ
  | φ, ψ => .or φ ψ

theorem mkNot_eval {n : ℕ} (φ : BoolFormula n) (x : Fin n → Bool) :
    (mkNot φ).eval x = !(φ.eval x) := by
  cases φ <;> simp [mkNot, BoolFormula.eval]

theorem mkAnd_eval {n : ℕ} (φ ψ : BoolFormula n) (x : Fin n → Bool) :
    (mkAnd φ ψ).eval x = (φ.eval x && ψ.eval x) := by
  unfold mkAnd; split <;> simp [BoolFormula.eval]

theorem mkOr_eval {n : ℕ} (φ ψ : BoolFormula n) (x : Fin n → Bool) :
    (mkOr φ ψ).eval x = (φ.eval x || ψ.eval x) := by
  unfold mkOr; split <;> simp [BoolFormula.eval]

theorem mkNot_depth_le {n : ℕ} (φ : BoolFormula n) : (mkNot φ).depth ≤ φ.depth + 1 := by
  cases φ <;> simp [mkNot, BoolFormula.depth]

theorem mkAnd_depth_le {n : ℕ} (φ ψ : BoolFormula n) :
    (mkAnd φ ψ).depth ≤ max φ.depth ψ.depth + 1 := by
  unfold mkAnd; split <;> simp [BoolFormula.depth]

theorem mkOr_depth_le {n : ℕ} (φ ψ : BoolFormula n) :
    (mkOr φ ψ).depth ≤ max φ.depth ψ.depth + 1 := by
  unfold mkOr; split <;> simp [BoolFormula.depth]

theorem mkNot_leafSize_le {n : ℕ} (φ : BoolFormula n) : (mkNot φ).leafSize ≤ φ.leafSize := by
  cases φ <;> simp [mkNot, BoolFormula.leafSize]

theorem mkAnd_leafSize_le {n : ℕ} (φ ψ : BoolFormula n) :
    (mkAnd φ ψ).leafSize ≤ φ.leafSize + ψ.leafSize := by
  unfold mkAnd; split <;> simp [BoolFormula.leafSize]

theorem mkOr_leafSize_le {n : ℕ} (φ ψ : BoolFormula n) :
    (mkOr φ ψ).leafSize ≤ φ.leafSize + ψ.leafSize := by
  unfold mkOr; split <;> simp [BoolFormula.leafSize]

/-- Plug a Boolean constant into a context while folding constants so the hole vanishes completely
whenever the context has positive side size. -/
def FormulaCtx.plugElim {n : ℕ} : FormulaCtx n → Bool → BoolFormula n
  | .hole, b => .const b
  | .not c, b => mkNot (c.plugElim b)
  | .andL c r, b => mkAnd (c.plugElim b) r
  | .andR l c, b => mkAnd l (c.plugElim b)
  | .orL c r, b => mkOr (c.plugElim b) r
  | .orR l c, b => mkOr l (c.plugElim b)

theorem FormulaCtx.plugElim_eval {n : ℕ} (ctx : FormulaCtx n) (b : Bool) (x : Fin n → Bool) :
    (ctx.plugElim b).eval x = (ctx.plug (.const b)).eval x := by
  induction ctx with
  | hole => rfl
  | not c ih => simp [plugElim, plug, BoolFormula.eval, mkNot_eval, ih]
  | andL c r ih => simp [plugElim, plug, BoolFormula.eval, mkAnd_eval, ih]
  | andR l c ih => simp [plugElim, plug, BoolFormula.eval, mkAnd_eval, ih]
  | orL c r ih => simp [plugElim, plug, BoolFormula.eval, mkOr_eval, ih]
  | orR l c ih => simp [plugElim, plug, BoolFormula.eval, mkOr_eval, ih]

private theorem mkAnd_elim_left_leafSize_le {n : ℕ} (φ r : BoolFormula n) (s : ℕ)
    (h : φ.leafSize ≤ s ∨ (s = 0 ∧ ∃ b, φ = .const b)) :
    (mkAnd φ r).leafSize ≤ s + r.leafSize := by
  have hr := r.leafSize_pos
  rcases h with hle | ⟨_, b, rfl⟩
  · exact (mkAnd_leafSize_le φ r).trans (by omega)
  · cases b <;> unfold mkAnd <;> split <;> (simp [BoolFormula.leafSize] at *; try omega)

private theorem mkAnd_elim_right_leafSize_le {n : ℕ} (l φ : BoolFormula n) (s : ℕ)
    (h : φ.leafSize ≤ s ∨ (s = 0 ∧ ∃ b, φ = .const b)) :
    (mkAnd l φ).leafSize ≤ l.leafSize + s := by
  have hl := l.leafSize_pos
  rcases h with hle | ⟨_, b, rfl⟩
  · exact (mkAnd_leafSize_le l φ).trans (by omega)
  · cases b <;> unfold mkAnd <;> split <;> (simp [BoolFormula.leafSize] at *; try omega)

private theorem mkOr_elim_left_leafSize_le {n : ℕ} (φ r : BoolFormula n) (s : ℕ)
    (h : φ.leafSize ≤ s ∨ (s = 0 ∧ ∃ b, φ = .const b)) :
    (mkOr φ r).leafSize ≤ s + r.leafSize := by
  have hr := r.leafSize_pos
  rcases h with hle | ⟨_, b, rfl⟩
  · exact (mkOr_leafSize_le φ r).trans (by omega)
  · cases b <;> unfold mkOr <;> split <;> (simp [BoolFormula.leafSize] at *; try omega)

private theorem mkOr_elim_right_leafSize_le {n : ℕ} (l φ : BoolFormula n) (s : ℕ)
    (h : φ.leafSize ≤ s ∨ (s = 0 ∧ ∃ b, φ = .const b)) :
    (mkOr l φ).leafSize ≤ l.leafSize + s := by
  have hl := l.leafSize_pos
  rcases h with hle | ⟨_, b, rfl⟩
  · exact (mkOr_leafSize_le l φ).trans (by omega)
  · cases b <;> unfold mkOr <;> split <;> (simp [BoolFormula.leafSize] at *; try omega)

private theorem FormulaCtx.plugElim_leafSize_aux {n : ℕ} (ctx : FormulaCtx n) (b : Bool) :
    (ctx.plugElim b).leafSize ≤ ctx.sideSize ∨
      (ctx.sideSize = 0 ∧ ∃ b', ctx.plugElim b = .const b') := by
  induction ctx with
  | hole => exact Or.inr ⟨rfl, b, rfl⟩
  | not c ih =>
    rcases ih with hle | ⟨hs, b', hEq⟩
    · exact Or.inl ((mkNot_leafSize_le _).trans (by simpa [sideSize] using hle))
    · exact Or.inr ⟨by simpa [sideSize] using hs, !b', by simp [plugElim, hEq, mkNot]⟩
  | andL c r ih => exact Or.inl (mkAnd_elim_left_leafSize_le _ r c.sideSize ih)
  | andR l c ih => exact Or.inl (mkAnd_elim_right_leafSize_le l _ c.sideSize ih)
  | orL c r ih => exact Or.inl (mkOr_elim_left_leafSize_le _ r c.sideSize ih)
  | orR l c ih => exact Or.inl (mkOr_elim_right_leafSize_le l _ c.sideSize ih)

/-- Whenever `ctx` has positive side size, constant elimination drops the hole entirely. -/
theorem FormulaCtx.plugElim_leafSize_le {n : ℕ} (ctx : FormulaCtx n) (b : Bool)
    (hpos : 0 < ctx.sideSize) : (ctx.plugElim b).leafSize ≤ ctx.sideSize := by
  rcases ctx.plugElim_leafSize_aux b with hle | ⟨hs, _⟩
  · exact hle
  · omega

/-- Shannon expansion of `ctx.plug ψ` around the subformula `ψ`. -/
def shannonExpand {n : ℕ} (ctx : FormulaCtx n) (ψ : BoolFormula n) : BoolFormula n :=
  mkOr (mkAnd ψ (ctx.plugElim true)) (mkAnd (mkNot ψ) (ctx.plugElim false))

theorem shannonExpand_eval {n : ℕ} (ctx : FormulaCtx n) (ψ : BoolFormula n) (x : Fin n → Bool) :
    (shannonExpand ctx ψ).eval x = (ctx.plug ψ).eval x := by
  simp only [shannonExpand, mkOr_eval, mkAnd_eval, mkNot_eval, FormulaCtx.plugElim_eval]
  cases hψ : ψ.eval x
  · simp only [Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or]
    exact ctx.plug_eval_congr (by simp [BoolFormula.eval, hψ])
  · simp only [Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false]
    exact ctx.plug_eval_congr (by simp [BoolFormula.eval, hψ])

/-! ### Separator Lemmas -/

def separatorAux {n : ℕ} (L : ℕ) : BoolFormula n → FormulaCtx n × BoolFormula n
  | .const b => (.hole, .const b)
  | .var i => (.hole, .var i)
  | .not φ =>
    let p := separatorAux L φ
    (.not p.1, p.2)
  | .and φ₁ φ₂ =>
    if 2 * L < 3 * φ₁.leafSize then
      let p := separatorAux L φ₁
      (.andL p.1 φ₂, p.2)
    else if L ≤ 3 * φ₁.leafSize then
      (.andL .hole φ₂, φ₁)
    else if 2 * L < 3 * φ₂.leafSize then
      let p := separatorAux L φ₂
      (.andR φ₁ p.1, p.2)
    else
      (.andR φ₁ .hole, φ₂)
  | .or φ₁ φ₂ =>
    if 2 * L < 3 * φ₁.leafSize then
      let p := separatorAux L φ₁
      (.orL p.1 φ₂, p.2)
    else if L ≤ 3 * φ₁.leafSize then
      (.orL .hole φ₂, φ₁)
    else if 2 * L < 3 * φ₂.leafSize then
      let p := separatorAux L φ₂
      (.orR φ₁ p.1, p.2)
    else
      (.orR φ₁ .hole, φ₂)

theorem separatorAux_spec {n : ℕ} (L : ℕ) (hL : 2 ≤ L) (φ : BoolFormula n)
    (hhi : 2 * L < 3 * φ.leafSize) :
    let p := separatorAux L φ
    p.1.plug p.2 = φ ∧ L ≤ 3 * p.2.leafSize ∧ 3 * p.2.leafSize ≤ 2 * L := by
  induction φ with
  | const _ => simp [BoolFormula.leafSize] at hhi; omega
  | var _ => simp [BoolFormula.leafSize] at hhi; omega
  | not φ ih =>
    obtain ⟨hplug, h1, h2⟩ := ih (by simpa [BoolFormula.leafSize] using hhi)
    exact ⟨by simp [separatorAux, FormulaCtx.plug, hplug], h1, h2⟩
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [BoolFormula.leafSize] at hhi
    simp only [separatorAux]
    by_cases h1 : 2 * L < 3 * φ₁.leafSize
    · rw [if_pos h1]
      obtain ⟨hplug, hlo, hup⟩ := ih₁ h1
      exact ⟨by simp [FormulaCtx.plug, hplug], hlo, hup⟩
    · rw [if_neg h1]
      by_cases h2 : L ≤ 3 * φ₁.leafSize
      · rw [if_pos h2]
        exact ⟨rfl, h2, by dsimp; omega⟩
      · rw [if_neg h2]
        by_cases h3 : 2 * L < 3 * φ₂.leafSize
        · rw [if_pos h3]
          obtain ⟨hplug, hlo, hup⟩ := ih₂ h3
          exact ⟨by simp [FormulaCtx.plug, hplug], hlo, hup⟩
        · rw [if_neg h3]
          exact ⟨rfl, by dsimp; omega, by dsimp; omega⟩
  | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [BoolFormula.leafSize] at hhi
    simp only [separatorAux]
    by_cases h1 : 2 * L < 3 * φ₁.leafSize
    · rw [if_pos h1]
      obtain ⟨hplug, hlo, hup⟩ := ih₁ h1
      exact ⟨by simp [FormulaCtx.plug, hplug], hlo, hup⟩
    · rw [if_neg h1]
      by_cases h2 : L ≤ 3 * φ₁.leafSize
      · rw [if_pos h2]
        exact ⟨rfl, h2, by dsimp; omega⟩
      · rw [if_neg h2]
        by_cases h3 : 2 * L < 3 * φ₂.leafSize
        · rw [if_pos h3]
          obtain ⟨hplug, hlo, hup⟩ := ih₂ h3
          exact ⟨by simp [FormulaCtx.plug, hplug], hlo, hup⟩
        · rw [if_neg h3]
          exact ⟨rfl, by dsimp; omega, by dsimp; omega⟩

/-- **Formula Separator Lemma (`[PROVED]`):** every Boolean formula `φ` with `2 ≤ φ.leafSize`
contains a subformula `ψ` in a context `ctx` such that `ctx.plug ψ = φ`,
`φ.leafSize ≤ 3 * ψ.leafSize`, and `3 * ψ.leafSize ≤ 2 * φ.leafSize`. -/
theorem formula_separator_exists {n : ℕ} (φ : BoolFormula n) (h : 2 ≤ φ.leafSize) :
    ∃ (ctx : FormulaCtx n) (ψ : BoolFormula n),
      ctx.plug ψ = φ ∧ φ.leafSize ≤ 3 * ψ.leafSize ∧ 3 * ψ.leafSize ≤ 2 * φ.leafSize := by
  let p := separatorAux φ.leafSize φ
  exact ⟨p.1, p.2, separatorAux_spec φ.leafSize h φ (by omega)⟩

def thresholdSepAux {n : ℕ} (A : ℕ) : BoolFormula n → FormulaCtx n × BoolFormula n
  | .const b => (.hole, .const b)
  | .var i => (.hole, .var i)
  | .not φ =>
    let p := thresholdSepAux A φ
    (.not p.1, p.2)
  | .and φ₁ φ₂ =>
    if A < φ₁.leafSize then
      let p := thresholdSepAux A φ₁
      (.andL p.1 φ₂, p.2)
    else if A < φ₂.leafSize then
      let p := thresholdSepAux A φ₂
      (.andR φ₁ p.1, p.2)
    else if A < 2 * φ₁.leafSize then
      (.andL .hole φ₂, φ₁)
    else
      (.andR φ₁ .hole, φ₂)
  | .or φ₁ φ₂ =>
    if A < φ₁.leafSize then
      let p := thresholdSepAux A φ₁
      (.orL p.1 φ₂, p.2)
    else if A < φ₂.leafSize then
      let p := thresholdSepAux A φ₂
      (.orR φ₁ p.1, p.2)
    else if A < 2 * φ₁.leafSize then
      (.orL .hole φ₂, φ₁)
    else
      (.orR φ₁ .hole, φ₂)

theorem thresholdSepAux_spec {n : ℕ} (A : ℕ) (hA : 1 ≤ A) (φ : BoolFormula n)
    (h : A < φ.leafSize) :
    let p := thresholdSepAux A φ
    p.1.plug p.2 = φ ∧ p.2.leafSize ≤ A ∧ A < 2 * p.2.leafSize := by
  induction φ with
  | const _ => simp [BoolFormula.leafSize] at h; omega
  | var _ => simp [BoolFormula.leafSize] at h; omega
  | not φ ih =>
    obtain ⟨hplug, hle, hgt⟩ := ih (by simpa [BoolFormula.leafSize] using h)
    exact ⟨by simp [thresholdSepAux, FormulaCtx.plug, hplug], hle, hgt⟩
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [BoolFormula.leafSize] at h
    simp only [thresholdSepAux]
    by_cases h1 : A < φ₁.leafSize
    · rw [if_pos h1]
      obtain ⟨hplug, hle, hgt⟩ := ih₁ h1
      exact ⟨by simp [FormulaCtx.plug, hplug], hle, hgt⟩
    · rw [if_neg h1]
      by_cases h2 : A < φ₂.leafSize
      · rw [if_pos h2]
        obtain ⟨hplug, hle, hgt⟩ := ih₂ h2
        exact ⟨by simp [FormulaCtx.plug, hplug], hle, hgt⟩
      · rw [if_neg h2]
        by_cases h3 : A < 2 * φ₁.leafSize
        · rw [if_pos h3]
          exact ⟨rfl, by dsimp; omega, h3⟩
        · rw [if_neg h3]
          exact ⟨rfl, by dsimp; omega, by dsimp; omega⟩
  | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [BoolFormula.leafSize] at h
    simp only [thresholdSepAux]
    by_cases h1 : A < φ₁.leafSize
    · rw [if_pos h1]
      obtain ⟨hplug, hle, hgt⟩ := ih₁ h1
      exact ⟨by simp [FormulaCtx.plug, hplug], hle, hgt⟩
    · rw [if_neg h1]
      by_cases h2 : A < φ₂.leafSize
      · rw [if_pos h2]
        obtain ⟨hplug, hle, hgt⟩ := ih₂ h2
        exact ⟨by simp [FormulaCtx.plug, hplug], hle, hgt⟩
      · rw [if_neg h2]
        by_cases h3 : A < 2 * φ₁.leafSize
        · rw [if_pos h3]
          exact ⟨rfl, by dsimp; omega, h3⟩
        · rw [if_neg h3]
          exact ⟨rfl, by dsimp; omega, by dsimp; omega⟩

/-- **Threshold Separator Lemma (`[PROVED]`):** for any `1 ≤ A < φ.leafSize`, there exist
`ctx` and `ψ` with `ctx.plug ψ = φ`, `ψ.leafSize ≤ A`, and `A < 2 * ψ.leafSize`. -/
theorem threshold_separator_exists {n : ℕ} (A : ℕ) (φ : BoolFormula n)
    (hA : 1 ≤ A) (h : A < φ.leafSize) :
    ∃ (ctx : FormulaCtx n) (ψ : BoolFormula n),
      ctx.plug ψ = φ ∧ ψ.leafSize ≤ A ∧ A < 2 * ψ.leafSize := by
  let p := thresholdSepAux A φ
  exact ⟨p.1, p.2, thresholdSepAux_spec A hA φ h⟩

/-! ### Spira's Formula Balancing Theorem (1971) -/

/-- Recursive Spira balancing with explicit step fuel `r`. -/
def spiraBalanceAux {n : ℕ} : ℕ → BoolFormula n → BoolFormula n
  | 0, φ => φ.nnf
  | r + 1, φ =>
    if φ.leafSize ≤ 2 then
      φ.nnf
    else
      let p := separatorAux φ.leafSize φ
      mkOr
        (mkAnd (spiraBalanceAux r p.2) (spiraBalanceAux r (p.1.plugElim true)))
        (mkAnd (mkNot (spiraBalanceAux r p.2)) (spiraBalanceAux r (p.1.plugElim false)))

private theorem spiraBalanceAux_eval {n : ℕ} (r : ℕ) (φ : BoolFormula n) (x : Fin n → Bool) :
    (spiraBalanceAux r φ).eval x = φ.eval x := by
  induction r generalizing φ with
  | zero => exact φ.nnf_eval x
  | succ r ih =>
    simp only [spiraBalanceAux]
    split_ifs with hle
    · exact φ.nnf_eval x
    · have hspec := separatorAux_spec φ.leafSize (by omega) φ (by omega)
      simp only [mkOr_eval, mkAnd_eval, mkNot_eval, ih, FormulaCtx.plugElim_eval]
      have hEval := shannonExpand_eval (separatorAux φ.leafSize φ).1
        (separatorAux φ.leafSize φ).2 x
      simp only [shannonExpand, mkOr_eval, mkAnd_eval, mkNot_eval,
        FormulaCtx.plugElim_eval] at hEval
      rw [hEval, hspec.1]

private theorem spiraBalanceAux_bounds {n : ℕ} (r : ℕ) (φ : BoolFormula n)
    (hbound : φ.leafSize * 2 ^ r ≤ 2 * 3 ^ r) :
    (spiraBalanceAux r φ).depth ≤ 3 * r + 2 ∧
      (spiraBalanceAux r φ).leafSize ≤ φ.leafSize ^ 4 := by
  induction r generalizing φ with
  | zero =>
    simp only [pow_zero, mul_one] at hbound
    simp only [spiraBalanceAux, mul_zero, zero_add]
    refine ⟨(φ.nnf.depth_le_leafSize_of_isNNF φ.nnf_isNNF).trans ?_, ?_⟩
    · rw [φ.nnf_leafSize]; exact hbound
    · rw [φ.nnf_leafSize]
      have hp := φ.leafSize_pos
      simpa using Nat.pow_le_pow_right hp (by omega : 1 ≤ 4)
  | succ r ih =>
    simp only [spiraBalanceAux]
    split_ifs with hle
    · refine ⟨(φ.nnf.depth_le_leafSize_of_isNNF φ.nnf_isNNF).trans ?_, ?_⟩
      · rw [φ.nnf_leafSize]; omega
      · rw [φ.nnf_leafSize]
        have hp := φ.leafSize_pos
        simpa using Nat.pow_le_pow_right hp (by omega : 1 ≤ 4)
    · have hspec := separatorAux_spec φ.leafSize (by omega) φ (by omega)
      set ctx := (separatorAux φ.leafSize φ).1
      set ψ := (separatorAux φ.leafSize φ).2
      have hPlugSize : ctx.sideSize + ψ.leafSize = φ.leafSize := by
        have := ctx.leafSize_plug ψ
        rw [hspec.1] at this
        exact this.symm
      have hψLo : φ.leafSize ≤ 3 * ψ.leafSize := hspec.2.1
      have hψLe : 3 * ψ.leafSize ≤ 2 * φ.leafSize := hspec.2.2
      have hSidePos : 0 < ctx.sideSize := by omega
      have hSideLe : 3 * ctx.sideSize ≤ 2 * φ.leafSize := by omega
      have hcT : (ctx.plugElim true).leafSize ≤ ctx.sideSize :=
        ctx.plugElim_leafSize_le true hSidePos
      have hcF : (ctx.plugElim false).leafSize ≤ ctx.sideSize :=
        ctx.plugElim_leafSize_le false hSidePos
      have hStep : ∀ s : ℕ, 3 * s ≤ 2 * φ.leafSize → s * 2 ^ r ≤ 2 * 3 ^ r := by
        intro s hs
        have hmul : 3 * (s * 2 ^ r) ≤ 3 * (2 * 3 ^ r) := by
          calc 3 * (s * 2 ^ r) = (3 * s) * 2 ^ r := by ring
            _ ≤ (2 * φ.leafSize) * 2 ^ r := Nat.mul_le_mul_right _ hs
            _ = φ.leafSize * 2 ^ (r + 1) := by ring
            _ ≤ 2 * 3 ^ (r + 1) := hbound
            _ = 3 * (2 * 3 ^ r) := by ring
        omega
      have ⟨hdψ, hsψ⟩ := ih ψ (hStep ψ.leafSize hψLe)
      have ⟨hdT, hsT⟩ := ih (ctx.plugElim true) (hStep _ (by omega))
      have ⟨hdF, hsF⟩ := ih (ctx.plugElim false) (hStep _ (by omega))
      constructor
      · have h1 := mkAnd_depth_le (spiraBalanceAux r ψ) (spiraBalanceAux r (ctx.plugElim true))
        have h2 := mkAnd_depth_le (mkNot (spiraBalanceAux r ψ))
          (spiraBalanceAux r (ctx.plugElim false))
        have h3 := mkNot_depth_le (spiraBalanceAux r ψ)
        have h4 := mkOr_depth_le
          (mkAnd (spiraBalanceAux r ψ) (spiraBalanceAux r (ctx.plugElim true)))
          (mkAnd (mkNot (spiraBalanceAux r ψ)) (spiraBalanceAux r (ctx.plugElim false)))
        omega
      · have h1 := mkAnd_leafSize_le (spiraBalanceAux r ψ) (spiraBalanceAux r (ctx.plugElim true))
        have h2 := mkAnd_leafSize_le (mkNot (spiraBalanceAux r ψ))
          (spiraBalanceAux r (ctx.plugElim false))
        have h3 := mkNot_leafSize_le (spiraBalanceAux r ψ)
        have h4 := mkOr_leafSize_le
          (mkAnd (spiraBalanceAux r ψ) (spiraBalanceAux r (ctx.plugElim true)))
          (mkAnd (mkNot (spiraBalanceAux r ψ)) (spiraBalanceAux r (ctx.plugElim false)))
        have hp4ψ : 81 * ψ.leafSize ^ 4 ≤ 16 * φ.leafSize ^ 4 := by
          have := Nat.pow_le_pow_left hψLe 4; linarith
        have hp4T : 81 * (ctx.plugElim true).leafSize ^ 4 ≤ 16 * φ.leafSize ^ 4 := by
          have hleT : 3 * (ctx.plugElim true).leafSize ≤ 2 * φ.leafSize := by omega
          have := Nat.pow_le_pow_left hleT 4; linarith
        have hp4F : 81 * (ctx.plugElim false).leafSize ^ 4 ≤ 16 * φ.leafSize ^ 4 := by
          have hleF : 3 * (ctx.plugElim false).leafSize ≤ 2 * φ.leafSize := by omega
          have := Nat.pow_le_pow_left hleF 4; linarith
        have hsum : 2 * ψ.leafSize ^ 4 + (ctx.plugElim true).leafSize ^ 4 +
            (ctx.plugElim false).leafSize ^ 4 ≤ φ.leafSize ^ 4 := by omega
        omega

/-- Computable Spira balancing function using `2 * Nat.clog 2 φ.leafSize - 1` steps for
`φ.leafSize ≥ 2`. -/
def spiraBalance {n : ℕ} (φ : BoolFormula n) : BoolFormula n :=
  if φ.leafSize ≤ 1 then φ.nnf
  else spiraBalanceAux (2 * Nat.clog 2 φ.leafSize - 1) φ

private theorem spira_fuel_bound (L : ℕ) (hL : 2 ≤ L) :
    L * 2 ^ (2 * Nat.clog 2 L - 1) ≤ 2 * 3 ^ (2 * Nat.clog 2 L - 1) := by
  set k := Nat.clog 2 L
  have hk : 1 ≤ k := Nat.clog_pos (by norm_num) (by omega)
  have hLpow : L ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) L
  have h89 : 8 ^ k ≤ 9 ^ k := Nat.pow_le_pow_left (by norm_num) k
  have h1 : 3 * (L * 2 ^ (2 * k - 1)) ≤ 3 * (2 * 3 ^ (2 * k - 1)) := by
    calc 3 * (L * 2 ^ (2 * k - 1))
        ≤ 3 * (2 ^ k * 2 ^ (2 * k - 1)) :=
          Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ hLpow)
      _ = 3 * 2 ^ (3 * k - 1) := by rw [← pow_add]; congr 2; omega
      _ ≤ 4 * 2 ^ (3 * k - 1) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 2 * 2 ^ (3 * k) := by
          have : 3 * k = (3 * k - 1) + 1 := by omega
          conv_rhs => rw [this, pow_succ]
          ring
      _ = 2 * 8 ^ k := by rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
      _ ≤ 2 * 9 ^ k := Nat.mul_le_mul_left 2 h89
      _ = 2 * 3 ^ (2 * k) := by rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_mul]
      _ = 3 * (2 * 3 ^ (2 * k - 1)) := by
          have : 2 * k = (2 * k - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
          ring
  omega

/-- **Spira's Formula Balancing Theorem (1971) (`[PROVED]`):** every Boolean formula `φ` admits
an equivalent formula `φ'` with `φ'.depth ≤ 6 * Nat.clog 2 φ.leafSize + 1` and
`φ'.leafSize ≤ φ.leafSize ^ 4`. -/
theorem spira_formula_balancing {n : ℕ} (φ : BoolFormula n) :
    ∃ φ' : BoolFormula n,
      (∀ x, φ'.eval x = φ.eval x) ∧
      φ'.depth ≤ 6 * Nat.clog 2 φ.leafSize + 1 ∧
      φ'.leafSize ≤ φ.leafSize ^ 4 := by
  refine ⟨spiraBalance φ, ?_, ?_, ?_⟩
  · intro x
    simp only [spiraBalance]
    split_ifs
    · exact φ.nnf_eval x
    · exact spiraBalanceAux_eval _ φ x
  · simp only [spiraBalance]
    split_ifs with hle
    · have h1 := φ.nnf.depth_le_leafSize_of_isNNF φ.nnf_isNNF
      rw [φ.nnf_leafSize] at h1; omega
    · have hL : 2 ≤ φ.leafSize := by omega
      have hb := (spiraBalanceAux_bounds (2 * Nat.clog 2 φ.leafSize - 1) φ
        (spira_fuel_bound φ.leafSize hL)).1
      have hk : 1 ≤ Nat.clog 2 φ.leafSize := Nat.clog_pos (by norm_num) (by omega)
      omega
  · simp only [spiraBalance]
    split_ifs with hle
    · rw [φ.nnf_leafSize]
      have hp := φ.leafSize_pos
      simpa using Nat.pow_le_pow_right hp (by omega : 1 ≤ 4)
    · exact (spiraBalanceAux_bounds (2 * Nat.clog 2 φ.leafSize - 1) φ
        (spira_fuel_bound φ.leafSize (by omega))).2

/-- Sharp form of Spira balancing for formulas with at least `2` leaves. -/
theorem spira_formula_balancing_sharp {n : ℕ} (φ : BoolFormula n) (hL : 2 ≤ φ.leafSize) :
    ∃ φ' : BoolFormula n,
      (∀ x, φ'.eval x = φ.eval x) ∧
      φ'.depth ≤ 6 * Nat.clog 2 φ.leafSize ∧
      φ'.leafSize ≤ φ.leafSize ^ 4 := by
  refine ⟨spiraBalance φ, ?_, ?_, ?_⟩
  · intro x
    simp [spiraBalance, show ¬ φ.leafSize ≤ 1 by omega, spiraBalanceAux_eval]
  · simp only [spiraBalance, show ¬ φ.leafSize ≤ 1 by omega, ↓reduceIte]
    have hb := (spiraBalanceAux_bounds (2 * Nat.clog 2 φ.leafSize - 1) φ
      (spira_fuel_bound φ.leafSize hL)).1
    have hk : 1 ≤ Nat.clog 2 φ.leafSize := Nat.clog_pos (by norm_num) (by omega)
    omega
  · simp only [spiraBalance, show ¬ φ.leafSize ≤ 1 by omega, ↓reduceIte]
    exact (spiraBalanceAux_bounds (2 * Nat.clog 2 φ.leafSize - 1) φ
      (spira_fuel_bound φ.leafSize hL)).2

/-! ### Brent-Style Asymmetric Formula Balancing (1974) -/

/-- Capacity sequence for asymmetric Shannon expansion:
`brentCap d = brentCap (d - 2) + (brentCap (d - 3) + 1) / 2` for `d ≥ 4`. -/
def brentCap : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | d + 4 => brentCap (d + 2) + (brentCap (d + 1) + 1) / 2

/-- Leaf-size upper bound sequence matching `brentCap`. -/
def brentSize : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | d + 4 => 2 * brentSize (d + 2) + 2 * brentSize (d + 1)

theorem brentCap_mono : ∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ → brentCap d₁ ≤ brentCap d₂ := by
  have hstep : ∀ d : ℕ, brentCap d ≤ brentCap (d + 1) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      match d with
      | 0 => decide
      | 1 => decide
      | 2 => decide
      | 3 => decide
      | d + 4 =>
        show brentCap (d + 2) + (brentCap (d + 1) + 1) / 2 ≤
          brentCap (d + 3) + (brentCap (d + 2) + 1) / 2
        have h1 : brentCap (d + 2) ≤ brentCap (d + 3) := ih (d + 2) (by omega)
        have h2 : brentCap (d + 1) ≤ brentCap (d + 2) := ih (d + 1) (by omega)
        omega
  intro d₁ d₂ h
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (hstep _)

theorem brentCap_pos (d : ℕ) : 1 ≤ brentCap d :=
  brentCap_mono (Nat.zero_le d)

theorem brentSize_mono : ∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ → brentSize d₁ ≤ brentSize d₂ := by
  have hstep : ∀ d : ℕ, brentSize d ≤ brentSize (d + 1) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      match d with
      | 0 => decide
      | 1 => decide
      | 2 => decide
      | 3 => decide
      | d + 4 =>
        show 2 * brentSize (d + 2) + 2 * brentSize (d + 1) ≤
          2 * brentSize (d + 3) + 2 * brentSize (d + 2)
        have h1 : brentSize (d + 2) ≤ brentSize (d + 3) := ih (d + 2) (by omega)
        have h2 : brentSize (d + 1) ≤ brentSize (d + 2) := ih (d + 1) (by omega)
        omega
  intro d₁ d₂ h
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (hstep _)

theorem brentCap_exp_lower : ∀ d : ℕ, 5 ≤ d → 3 * 19 ^ d ≤ 2 * 16 ^ d * brentCap d := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd
    match d with
    | 0 | 1 | 2 | 3 | 4 => omega
    | 5 => decide
    | 6 => decide
    | 7 => decide
    | 8 => decide
    | d + 9 =>
      have h1 := ih (d + 7) (by omega) (by omega)
      have h2 := ih (d + 6) (by omega) (by omega)
      have hrec : 2 * brentCap (d + 9) ≥ 2 * brentCap (d + 7) + brentCap (d + 6) := by
        show 2 * (brentCap (d + 7) + (brentCap (d + 6) + 1) / 2) ≥
          2 * brentCap (d + 7) + brentCap (d + 6)
        omega
      calc 3 * 19 ^ (d + 9)
          = 6859 * (3 * 19 ^ (d + 6)) := by ring
        _ ≤ 6912 * (3 * 19 ^ (d + 6)) := Nat.mul_le_mul_right _ (by norm_num)
        _ = 256 * (3 * 19 ^ (d + 7)) + 2048 * (3 * 19 ^ (d + 6)) := by ring
        _ ≤ 256 * (2 * 16 ^ (d + 7) * brentCap (d + 7)) +
            2048 * (2 * 16 ^ (d + 6) * brentCap (d + 6)) :=
              Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
        _ = 16 ^ (d + 9) * (2 * brentCap (d + 7) + brentCap (d + 6)) := by ring
        _ ≤ 16 ^ (d + 9) * (2 * brentCap (d + 9)) := Nat.mul_le_mul_left _ hrec
        _ = 2 * 16 ^ (d + 9) * brentCap (d + 9) := by ring

theorem brentCap_pow_two_le (k : ℕ) : 2 ^ (k + 1) ≤ brentCap (5 * k + 3) := by
  cases k with
  | zero => decide
  | succ k =>
    have hpow : 2 * 16 ^ 5 ≤ 19 ^ 5 := by norm_num
    have h5 : (2 * 16 ^ 5) ^ (k + 1) ≤ (19 ^ 5) ^ (k + 1) := Nat.pow_le_pow_left hpow (k + 1)
    have h5' : 2 ^ (k + 1) * 16 ^ (5 * (k + 1)) ≤ 19 ^ (5 * (k + 1)) := by
      rw [mul_pow, ← pow_mul, ← pow_mul] at h5
      exact h5
    have hbase := brentCap_exp_lower (5 * (k + 1) + 3) (by omega)
    have hcoef : 4 * 16 ^ 3 ≤ 3 * 19 ^ 3 := by norm_num
    have hmul : 2 * 16 ^ (5 * (k + 1) + 3) * 2 ^ (k + 2) ≤
        2 * 16 ^ (5 * (k + 1) + 3) * brentCap (5 * (k + 1) + 3) := by
      calc 2 * 16 ^ (5 * (k + 1) + 3) * 2 ^ (k + 2)
          = (4 * 16 ^ 3) * (2 ^ (k + 1) * 16 ^ (5 * (k + 1))) := by ring
        _ ≤ (3 * 19 ^ 3) * 19 ^ (5 * (k + 1)) := Nat.mul_le_mul hcoef h5'
        _ = 3 * 19 ^ (5 * (k + 1) + 3) := by ring
        _ ≤ 2 * 16 ^ (5 * (k + 1) + 3) * brentCap (5 * (k + 1) + 3) := hbase
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)

theorem brentSize_exp_upper : ∀ d : ℕ, brentSize d * 5 ^ d ≤ 9 ^ d := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    match d with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | d + 4 =>
      have h1 := ih (d + 2) (by omega)
      have h2 := ih (d + 1) (by omega)
      show (2 * brentSize (d + 2) + 2 * brentSize (d + 1)) * 5 ^ (d + 4) ≤ 9 ^ (d + 4)
      calc (2 * brentSize (d + 2) + 2 * brentSize (d + 1)) * 5 ^ (d + 4)
          = 50 * (brentSize (d + 2) * 5 ^ (d + 2)) + 250 * (brentSize (d + 1) * 5 ^ (d + 1)) := by
              ring
        _ ≤ 50 * 9 ^ (d + 2) + 250 * 9 ^ (d + 1) :=
              Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
        _ = 700 * 9 ^ (d + 1) := by ring
        _ ≤ 729 * 9 ^ (d + 1) := Nat.mul_le_mul_right _ (by norm_num)
        _ = 9 ^ (d + 4) := by ring

theorem brentSize_le_pred_pow4 (d : ℕ) (hd : 6 ≤ d) : brentSize d ≤ brentCap (d - 1) ^ 4 := by
  have hm := brentSize_exp_upper d
  have hb := brentCap_exp_lower (d - 1) (by omega)
  have hstep : 9 * 16 ^ 4 ≤ 5 * 19 ^ 4 := by norm_num
  have hpow : (9 * 16 ^ 4) ^ (d - 1) ≤ (5 * 19 ^ 4) ^ (d - 1) :=
    Nat.pow_le_pow_left hstep (d - 1)
  have hpow' : 9 ^ (d - 1) * 16 ^ (4 * (d - 1)) ≤ 5 ^ (d - 1) * 19 ^ (4 * (d - 1)) := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul] at hpow
    exact hpow
  have hb4 : (3 * 19 ^ (d - 1)) ^ 4 ≤ (2 * 16 ^ (d - 1) * brentCap (d - 1)) ^ 4 :=
    Nat.pow_le_pow_left hb 4
  have hb4' : 81 * 19 ^ (4 * (d - 1)) ≤ 16 * 16 ^ (4 * (d - 1)) * brentCap (d - 1) ^ 4 := by
    have hL : (3 * 19 ^ (d - 1)) ^ 4 = 81 * 19 ^ (4 * (d - 1)) := by
      rw [mul_pow, ← pow_mul, show (d - 1) * 4 = 4 * (d - 1) by ring]; norm_num
    have hR : (2 * 16 ^ (d - 1) * brentCap (d - 1)) ^ 4 =
        16 * 16 ^ (4 * (d - 1)) * brentCap (d - 1) ^ 4 := by
      rw [mul_pow, mul_pow, ← pow_mul, show (d - 1) * 4 = 4 * (d - 1) by ring]; norm_num
    linarith
  have hd_eq : d = (d - 1) + 1 := by omega
  have h9d : 9 ^ d = 9 * 9 ^ (d - 1) := by
    calc 9 ^ d = 9 ^ ((d - 1) + 1) := by rw [← hd_eq]
      _ = 9 * 9 ^ (d - 1) := by rw [pow_succ]; ring
  have h5d : 5 ^ d = 5 * 5 ^ (d - 1) := by
    calc 5 ^ d = 5 ^ ((d - 1) + 1) := by rw [← hd_eq]
      _ = 5 * 5 ^ (d - 1) := by rw [pow_succ]; ring
  have hcomb : 16 * 5 ^ d * 16 ^ (4 * (d - 1)) * brentSize d ≤
      16 * 5 ^ d * 16 ^ (4 * (d - 1)) * brentCap (d - 1) ^ 4 := by
    calc 16 * 5 ^ d * 16 ^ (4 * (d - 1)) * brentSize d
        = 16 * 16 ^ (4 * (d - 1)) * (brentSize d * 5 ^ d) := by ring
      _ ≤ 16 * 16 ^ (4 * (d - 1)) * 9 ^ d := Nat.mul_le_mul_left _ hm
      _ = 144 * (9 ^ (d - 1) * 16 ^ (4 * (d - 1))) := by rw [h9d]; ring
      _ ≤ 144 * (5 ^ (d - 1) * 19 ^ (4 * (d - 1))) := Nat.mul_le_mul_left _ hpow'
      _ ≤ 405 * (5 ^ (d - 1) * 19 ^ (4 * (d - 1))) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 5 ^ d * (81 * 19 ^ (4 * (d - 1))) := by rw [h5d]; ring
      _ ≤ 5 ^ d * (16 * 16 ^ (4 * (d - 1)) * brentCap (d - 1) ^ 4) :=
            Nat.mul_le_mul_left _ hb4'
      _ = 16 * 5 ^ d * 16 ^ (4 * (d - 1)) * brentCap (d - 1) ^ 4 := by ring
  exact Nat.le_of_mul_le_mul_left hcomb (by positivity)

/-- Asymmetric Brent-style balancing targeting depth `d`. -/
def brentBalanceAux {n : ℕ} : ℕ → BoolFormula n → BoolFormula n
  | 0, φ => φ.nnf
  | 1, φ => φ.nnf
  | 2, φ => φ.nnf
  | 3, φ => φ.nnf
  | d + 4, φ =>
    if φ.leafSize ≤ brentCap (d + 2) then
      brentBalanceAux (d + 2) φ
    else
      let p := thresholdSepAux (brentCap (d + 1)) φ
      mkOr
        (mkAnd (brentBalanceAux (d + 1) p.2) (brentBalanceAux (d + 2) (p.1.plugElim true)))
        (mkAnd (mkNot (brentBalanceAux (d + 1) p.2))
          (brentBalanceAux (d + 2) (p.1.plugElim false)))

private theorem brentBalanceAux_eval {n : ℕ} (d : ℕ) (φ : BoolFormula n) (x : Fin n → Bool) :
    (brentBalanceAux d φ).eval x = φ.eval x := by
  induction d using Nat.strong_induction_on generalizing φ with
  | h d ih =>
    match d with
    | 0 | 1 | 2 | 3 => exact φ.nnf_eval x
    | d + 4 =>
      simp only [brentBalanceAux]
      split_ifs with hle
      · exact ih (d + 2) (by omega) φ
      · have hA : brentCap (d + 1) < φ.leafSize := by
          have := brentCap_mono (show d + 1 ≤ d + 2 by omega)
          omega
        have hspec := thresholdSepAux_spec (brentCap (d + 1)) (brentCap_pos (d + 1)) φ hA
        have ih1 := ih (d + 1) (by omega)
        have ih2 := ih (d + 2) (by omega)
        simp only [mkOr_eval, mkAnd_eval, mkNot_eval, ih1, ih2, FormulaCtx.plugElim_eval]
        have hEval := shannonExpand_eval (thresholdSepAux (brentCap (d + 1)) φ).1
          (thresholdSepAux (brentCap (d + 1)) φ).2 x
        simp only [shannonExpand, mkOr_eval, mkAnd_eval, mkNot_eval,
          FormulaCtx.plugElim_eval] at hEval
        rw [hEval, hspec.1]

private theorem brentBalanceAux_bounds_pos {n : ℕ} (d : ℕ) (hd : 1 ≤ d) (φ : BoolFormula n)
    (hcap : φ.leafSize ≤ brentCap d) :
    (brentBalanceAux d φ).depth ≤ d ∧ (brentBalanceAux d φ).leafSize ≤ brentSize d := by
  induction d using Nat.strong_induction_on generalizing φ with
  | h d ih =>
    match d with
    | 0 => omega
    | 1 | 2 | 3 =>
      simp only [brentBalanceAux, brentSize]
      have hd' := φ.nnf.depth_le_leafSize_of_isNNF φ.nnf_isNNF
      rw [φ.nnf_leafSize] at hd' ⊢
      exact ⟨hd'.trans hcap, hcap⟩
    | d + 4 =>
      simp only [brentBalanceAux]
      split_ifs with hle
      · obtain ⟨hd', hs⟩ := ih (d + 2) (by omega) (by omega) φ hle
        exact ⟨hd'.trans (by omega), hs.trans (brentSize_mono (by omega))⟩
      · have hA : brentCap (d + 1) < φ.leafSize := by
          have := brentCap_mono (show d + 1 ≤ d + 2 by omega)
          omega
        have hspec := thresholdSepAux_spec (brentCap (d + 1)) (brentCap_pos (d + 1)) φ hA
        set ctx := (thresholdSepAux (brentCap (d + 1)) φ).1
        set ψ := (thresholdSepAux (brentCap (d + 1)) φ).2
        have hPlugSize : ctx.sideSize + ψ.leafSize = φ.leafSize := by
          have := ctx.leafSize_plug ψ
          rw [hspec.1] at this
          exact this.symm
        have hψLe : ψ.leafSize ≤ brentCap (d + 1) := hspec.2.1
        have hψGt : brentCap (d + 1) < 2 * ψ.leafSize := hspec.2.2
        have hSideLe : ctx.sideSize ≤ brentCap (d + 2) := by
          have hcap' : φ.leafSize ≤ brentCap (d + 2) + (brentCap (d + 1) + 1) / 2 := hcap
          omega
        have hSidePos : 0 < ctx.sideSize := by omega
        have hcT : (ctx.plugElim true).leafSize ≤ brentCap (d + 2) :=
          (ctx.plugElim_leafSize_le true hSidePos).trans hSideLe
        have hcF : (ctx.plugElim false).leafSize ≤ brentCap (d + 2) :=
          (ctx.plugElim_leafSize_le false hSidePos).trans hSideLe
        obtain ⟨hdψ, hsψ⟩ := ih (d + 1) (by omega) (by omega) ψ hspec.2.1
        obtain ⟨hdT, hsT⟩ := ih (d + 2) (by omega) (by omega) (ctx.plugElim true) hcT
        obtain ⟨hdF, hsF⟩ := ih (d + 2) (by omega) (by omega) (ctx.plugElim false) hcF
        constructor
        · have h1 := mkAnd_depth_le (brentBalanceAux (d + 1) ψ)
            (brentBalanceAux (d + 2) (ctx.plugElim true))
          have h2 := mkAnd_depth_le (mkNot (brentBalanceAux (d + 1) ψ))
            (brentBalanceAux (d + 2) (ctx.plugElim false))
          have h3 := mkNot_depth_le (brentBalanceAux (d + 1) ψ)
          have h4 := mkOr_depth_le
            (mkAnd (brentBalanceAux (d + 1) ψ) (brentBalanceAux (d + 2) (ctx.plugElim true)))
            (mkAnd (mkNot (brentBalanceAux (d + 1) ψ))
              (brentBalanceAux (d + 2) (ctx.plugElim false)))
          omega
        · have h1 := mkAnd_leafSize_le (brentBalanceAux (d + 1) ψ)
            (brentBalanceAux (d + 2) (ctx.plugElim true))
          have h2 := mkAnd_leafSize_le (mkNot (brentBalanceAux (d + 1) ψ))
            (brentBalanceAux (d + 2) (ctx.plugElim false))
          have h3 := mkNot_leafSize_le (brentBalanceAux (d + 1) ψ)
          have h4 := mkOr_leafSize_le
            (mkAnd (brentBalanceAux (d + 1) ψ) (brentBalanceAux (d + 2) (ctx.plugElim true)))
            (mkAnd (mkNot (brentBalanceAux (d + 1) ψ))
              (brentBalanceAux (d + 2) (ctx.plugElim false)))
          show _ ≤ 2 * brentSize (d + 2) + 2 * brentSize (d + 1)
          omega

/-- **Brent-Style Formula Balancing Theorem (1974) (`[PROVED]`):** every Boolean formula `φ`
admits an equivalent formula `φ'` with `φ'.depth ≤ 5 * Nat.log 2 φ.leafSize + 3` and
`φ'.leafSize ≤ φ.leafSize ^ 4`. -/
theorem brent_formula_balancing {n : ℕ} (φ : BoolFormula n) :
    ∃ φ' : BoolFormula n,
      (∀ x, φ'.eval x = φ.eval x) ∧
      φ'.depth ≤ 5 * Nat.log 2 φ.leafSize + 3 ∧
      φ'.leafSize ≤ φ.leafSize ^ 4 := by
  classical
  have hpos : 0 < φ.leafSize := φ.leafSize_pos
  have hex : ∃ d : ℕ, 1 ≤ d ∧ φ.leafSize ≤ brentCap d := by
    refine ⟨5 * Nat.log 2 φ.leafSize + 3, by omega, ?_⟩
    have hlt : φ.leafSize < 2 ^ (Nat.log 2 φ.leafSize + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) φ.leafSize
    exact (le_of_lt hlt).trans (brentCap_pow_two_le (Nat.log 2 φ.leafSize))
  let d := Nat.find hex
  obtain ⟨hd1, hdcap⟩ := Nat.find_spec hex
  have hdle : d ≤ 5 * Nat.log 2 φ.leafSize + 3 :=
    Nat.find_min' hex ⟨by omega, by
      have hlt : φ.leafSize < 2 ^ (Nat.log 2 φ.leafSize + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num) φ.leafSize
      exact (le_of_lt hlt).trans (brentCap_pow_two_le (Nat.log 2 φ.leafSize))⟩
  obtain ⟨hdepth, hsize⟩ := brentBalanceAux_bounds_pos d hd1 φ hdcap
  refine ⟨brentBalanceAux d φ, fun x => brentBalanceAux_eval d φ x, hdepth.trans hdle, ?_⟩
  by_cases hd6 : 6 ≤ d
  · have hmin : brentCap (d - 1) < φ.leafSize := by
      by_contra hnot
      push Not at hnot
      exact Nat.find_min hex (show d - 1 < d by omega) ⟨by omega, hnot⟩
    have h1 := brentSize_le_pred_pow4 d hd6
    have h2 : brentCap (d - 1) ^ 4 ≤ φ.leafSize ^ 4 := Nat.pow_le_pow_left (le_of_lt hmin) 4
    exact hsize.trans (h1.trans h2)
  · match hd : d with
    | 0 => omega
    | 1 =>
      simp only [brentSize] at hsize
      have h1 : φ.leafSize ≤ brentCap 1 := hd ▸ hdcap
      have : φ.leafSize = 1 := by simp only [brentCap] at h1; omega
      exact hsize.trans (by rw [this]; norm_num)
    | 2 =>
      have hmin : brentCap 1 < φ.leafSize := by
        by_contra hnot; push Not at hnot
        exact Nat.find_min hex (show 1 < d by omega) ⟨by omega, hnot⟩
      have : brentCap 1 = 1 := by decide
      have : brentSize 2 = 2 := by decide
      have h2 : 2 ≤ φ.leafSize ^ 4 := by
        have := Nat.pow_le_pow_left (show 2 ≤ φ.leafSize by omega) 4; norm_num at this; omega
      omega
    | 3 =>
      have hmin : brentCap 2 < φ.leafSize := by
        by_contra hnot; push Not at hnot
        exact Nat.find_min hex (show 2 < d by omega) ⟨by omega, hnot⟩
      have : brentCap 2 = 2 := by decide
      have : brentSize 3 = 3 := by decide
      have h3 : 3 ≤ φ.leafSize ^ 4 := by
        have := Nat.pow_le_pow_left (show 3 ≤ φ.leafSize by omega) 4; norm_num at this; omega
      omega
    | 4 =>
      exfalso
      have h4 : φ.leafSize ≤ brentCap 4 := hd ▸ hdcap
      have h34 : brentCap 4 = brentCap 3 := by decide
      exact Nat.find_min hex (show 3 < d by omega) ⟨by omega, h34 ▸ h4⟩
    | 5 =>
      have hmin : brentCap 4 < φ.leafSize := by
        by_contra hnot; push Not at hnot
        exact Nat.find_min hex (show 4 < d by omega) ⟨by omega, hnot⟩
      have : brentCap 4 = 3 := by decide
      have : brentSize 5 = 10 := by decide
      have h4 : 10 ≤ φ.leafSize ^ 4 := by
        have := Nat.pow_le_pow_left (show 4 ≤ φ.leafSize by omega) 4; norm_num at this; omega
      omega
    | _ + 6 => omega

/-! ### Concrete Non-Vacuity Witness for Spira Balancing -/

/-- Right-skewed conjunction of variables `offset, offset + 1, ..., offset + k - 1`. -/
def skewedAnd {n : ℕ} (offset : ℕ) : (k : ℕ) → offset + k ≤ n → BoolFormula n
  | 0, _ => .const true
  | 1, h => .var ⟨offset, by omega⟩
  | k + 2, h => .and (.var ⟨offset, by omega⟩) (skewedAnd (offset + 1) (k + 1) (by omega))

/-- Explicit 8-variable right-skewed conjunction of depth `7` and leaf size `8`. -/
def skewed8 : BoolFormula 8 := skewedAnd 0 8 (by omega)

theorem skewed8_depth : skewed8.depth = 7 := by decide

theorem skewed8_leafSize : skewed8.leafSize = 8 := by decide

/-- Concrete witness: `spiraBalance skewed8` is equivalent to `skewed8` on all inputs and has
strictly smaller depth (`< 7`). -/
theorem spira_witness_skewed8 :
    (∀ x : Fin 8 → Bool, (spiraBalance skewed8).eval x = skewed8.eval x) ∧
    (spiraBalance skewed8).depth < skewed8.depth ∧
    (spiraBalance skewed8).leafSize ≤ skewed8.leafSize ^ 4 := by
  refine ⟨fun x => ?_, ?_, ?_⟩
  · simp [spiraBalance, skewed8_leafSize, spiraBalanceAux_eval]
  · decide
  · decide

/-! ## Section 2 — Parallel Circuit Hierarchy `NC^k`, `AC^k`, `TC^k`, `NC` -/

/-- One gate in a layered Boolean/threshold circuit over `n` inputs.
Input variables occupy wires `0, ..., n - 1` at depth `0`. -/
inductive LayerGate (n : ℕ) where
  | const (b : Bool)
  | input (i : Fin n)
  | not (w : ℕ)
  | and (ws : List ℕ)
  | or (ws : List ℕ)
  | thr (ws : List ℕ) (k : ℕ)
  deriving DecidableEq

/-- Evaluate a single `LayerGate` against the input assignment and all prior wire values. -/
def LayerGate.eval {n : ℕ} (x : Fin n → Bool) (acc : List Bool) : LayerGate n → Bool
  | .const b => b
  | .input i => x i
  | .not w => !(acc.getD w false)
  | .and ws => ws.all (fun w => acc.getD w false)
  | .or ws => ws.any (fun w => acc.getD w false)
  | .thr ws k => decide (k ≤ (ws.map (fun w => if acc.getD w false then 1 else 0)).sum)

/-- Check that all referenced wires are strictly below `limit`. -/
def LayerGate.refsLt {n : ℕ} (limit : ℕ) : LayerGate n → Bool
  | .const _ => true
  | .input _ => true
  | .not w => w < limit
  | .and ws => ws.all (· < limit)
  | .or ws => ws.all (· < limit)
  | .thr ws _ => ws.all (· < limit)

/-- Fan-in of a gate. -/
def LayerGate.fanIn {n : ℕ} : LayerGate n → ℕ
  | .const _ => 0
  | .input _ => 0
  | .not _ => 1
  | .and ws => ws.length
  | .or ws => ws.length
  | .thr ws _ => ws.length

/-- Whether a gate has bounded fan-in `≤ 2` and is not a threshold gate. -/
def LayerGate.isBoundedFanIn2 {n : ℕ} : LayerGate n → Bool
  | .const _ => true
  | .input _ => true
  | .not _ => true
  | .and ws => ws.length ≤ 2
  | .or ws => ws.length ≤ 2
  | .thr _ _ => false

/-- Whether a gate belongs to the `AC` basis (no threshold gates). -/
def LayerGate.isAC {n : ℕ} : LayerGate n → Bool
  | .thr _ _ => false
  | _ => true

/-- Deduplicate wire lists in `and` and `or` gates (preserving `thr` multisets). -/
def LayerGate.dedup {n : ℕ} : LayerGate n → LayerGate n
  | .and ws => .and ws.dedup
  | .or ws => .or ws.dedup
  | g => g

/-- Remap every referenced wire in a gate through a lookup table `wmap`. -/
def LayerGate.remap {n : ℕ} (wmap : List ℕ) : LayerGate n → LayerGate n
  | .const b => .const b
  | .input i => .input i
  | .not w => .not (wmap.getD w 0)
  | .and ws => .and (ws.map (fun w => wmap.getD w 0))
  | .or ws => .or (ws.map (fun w => wmap.getD w 0))
  | .thr ws k => .thr (ws.map (fun w => wmap.getD w 0)) k

theorem LayerGate.eval_dedup {n : ℕ} (x : Fin n → Bool) (acc : List Bool) (g : LayerGate n) :
    g.dedup.eval x acc = g.eval x acc := by
  cases g with
  | const _ | input _ | not _ | thr _ _ => rfl
  | and ws =>
    apply Bool.eq_iff_iff.mpr
    simp [dedup, eval, List.all_eq_true, List.mem_dedup]
  | or ws =>
    apply Bool.eq_iff_iff.mpr
    simp [dedup, eval, List.any_eq_true, List.mem_dedup]

theorem LayerGate.dedup_isAC {n : ℕ} (g : LayerGate n) : g.dedup.isAC = g.isAC := by
  cases g <;> rfl

theorem LayerGate.dedup_refsLt {n : ℕ} (limit : ℕ) (g : LayerGate n)
    (h : g.refsLt limit = true) : g.dedup.refsLt limit = true := by
  cases g with
  | const _ | input _ | not _ | thr _ _ => exact h
  | and ws => simp only [dedup, refsLt, List.all_eq_true, List.mem_dedup] at h ⊢; exact h
  | or ws => simp only [dedup, refsLt, List.all_eq_true, List.mem_dedup] at h ⊢; exact h

private theorem listAll_congr {α : Type*} {f g : α → Bool} {l : List α}
    (h : ∀ a ∈ l, f a = g a) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

private theorem listAny_congr {α : Type*} {f g : α → Bool} {l : List α}
    (h : ∀ a ∈ l, f a = g a) : l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem LayerGate.eval_remap {n : ℕ} (x : Fin n → Bool) (oldAcc newAcc : List Bool)
    (wmap : List ℕ) (g : LayerGate n)
    (href : g.refsLt oldAcc.length = true)
    (hsim : ∀ w, w < oldAcc.length → newAcc.getD (wmap.getD w 0) false = oldAcc.getD w false) :
    (g.remap wmap).eval x newAcc = g.eval x oldAcc := by
  cases g with
  | const _ | input _ => rfl
  | not w =>
    simp only [refsLt, decide_eq_true_eq] at href
    simp only [remap, eval, hsim w href]
  | and ws =>
    simp only [refsLt, List.all_eq_true, decide_eq_true_eq] at href
    simp only [remap, eval, List.all_map]
    exact listAll_congr (fun w hw => hsim w (href w hw))
  | or ws =>
    simp only [refsLt, List.all_eq_true, decide_eq_true_eq] at href
    simp only [remap, eval, List.any_map]
    exact listAny_congr (fun w hw => hsim w (href w hw))
  | thr ws k =>
    simp only [refsLt, List.all_eq_true, decide_eq_true_eq] at href
    simp only [remap, eval, List.map_map]
    have hmap : ws.map ((fun w => if newAcc.getD w false then 1 else 0) ∘ fun w => wmap.getD w 0) =
        ws.map (fun w => if oldAcc.getD w false then 1 else 0) :=
      List.map_congr_left (fun w hw => by simp only [Function.comp_apply, hsim w (href w hw)])
    rw [hmap]

theorem LayerGate.remap_refsLt {n : ℕ} (oldLim newLim : ℕ) (wmap : List ℕ) (g : LayerGate n)
    (href : g.refsLt oldLim = true)
    (hmap : ∀ w, w < oldLim → wmap.getD w 0 < newLim) :
    (g.remap wmap).refsLt newLim = true := by
  cases g with
  | const _ | input _ => rfl
  | not w =>
    simp only [remap, refsLt, decide_eq_true_eq] at href ⊢
    exact hmap w href
  | and ws =>
    simp only [remap, refsLt, List.all_eq_true, decide_eq_true_eq, List.mem_map] at href ⊢
    rintro _ ⟨w, hw, rfl⟩; exact hmap w (href w hw)
  | or ws =>
    simp only [remap, refsLt, List.all_eq_true, decide_eq_true_eq, List.mem_map] at href ⊢
    rintro _ ⟨w, hw, rfl⟩; exact hmap w (href w hw)
  | thr ws k =>
    simp only [remap, refsLt, List.all_eq_true, decide_eq_true_eq, List.mem_map] at href ⊢
    rintro _ ⟨w, hw, rfl⟩; exact hmap w (href w hw)

theorem LayerGate.remap_isBoundedFanIn2 {n : ℕ} (wmap : List ℕ) (g : LayerGate n) :
    (g.remap wmap).isBoundedFanIn2 = g.isBoundedFanIn2 := by
  cases g <;> simp [remap, isBoundedFanIn2]

theorem LayerGate.remap_isAC {n : ℕ} (wmap : List ℕ) (g : LayerGate n) :
    (g.remap wmap).isAC = g.isAC := by
  cases g <;> rfl

/-- Evaluate a sequence of layers starting from accumulated wire values `acc`. -/
def evalLayersAux {n : ℕ} (x : Fin n → Bool) :
    List Bool → List (List (LayerGate n)) → List Bool
  | acc, [] => acc
  | acc, layer :: rest => evalLayersAux x (acc ++ layer.map (LayerGate.eval x acc)) rest

/-- Well-formedness check: every gate in every layer references only earlier wires. -/
def layersWF {n : ℕ} : ℕ → List (List (LayerGate n)) → Bool
  | _, [] => true
  | offset, layer :: rest =>
      layer.all (LayerGate.refsLt offset) && layersWF (offset + layer.length) rest

/-- Total gate count across layers. -/
def layersSize {n : ℕ} (ls : List (List (LayerGate n))) : ℕ :=
  (ls.map List.length).sum

/-- Maximum fan-in across all gates in a layer. -/
def layerMaxFanIn {n : ℕ} (layer : List (LayerGate n)) : ℕ :=
  (layer.map LayerGate.fanIn).foldr max 0

/-- Maximum fan-in across all gates in a sequence of layers. -/
def layersMaxFanIn {n : ℕ} (ls : List (List (LayerGate n))) : ℕ :=
  (ls.map layerMaxFanIn).foldr max 0

theorem evalLayersAux_append {n : ℕ} (x : Fin n → Bool) (acc : List Bool)
    (ls₁ ls₂ : List (List (LayerGate n))) :
    evalLayersAux x acc (ls₁ ++ ls₂) = evalLayersAux x (evalLayersAux x acc ls₁) ls₂ := by
  induction ls₁ generalizing acc with
  | nil => rfl
  | cons l rest ih => simp [evalLayersAux, ih]

theorem evalLayersAux_length {n : ℕ} (x : Fin n → Bool) (acc : List Bool)
    (ls : List (List (LayerGate n))) :
    (evalLayersAux x acc ls).length = acc.length + layersSize ls := by
  induction ls generalizing acc with
  | nil => simp [evalLayersAux, layersSize]
  | cons l rest ih =>
    simp only [evalLayersAux, layersSize, List.map_cons, List.sum_cons, ih,
      List.length_append, List.length_map]
    omega

theorem evalLayersAux_getD_lt {n : ℕ} (x : Fin n → Bool) (acc : List Bool)
    (ls : List (List (LayerGate n))) {w : ℕ} (hw : w < acc.length) :
    (evalLayersAux x acc ls).getD w false = acc.getD w false := by
  induction ls generalizing acc with
  | nil => rfl
  | cons l rest ih =>
    simp only [evalLayersAux]
    have hlt : w < (acc ++ l.map (LayerGate.eval x acc)).length := by
      simp [List.length_append]; omega
    rw [ih _ hlt, List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ hw]
    exact List.getElem_append_left hw

theorem evalLayersAux_single_getD {n : ℕ} (x : Fin n → Bool) (acc : List Bool)
    (layer : List (LayerGate n)) (j : ℕ) (hj : j < layer.length) :
    (acc ++ layer.map (LayerGate.eval x acc)).getD (acc.length + j) false =
      (layer[j]).eval x acc := by
  have hlt : acc.length + j < (acc ++ layer.map (LayerGate.eval x acc)).length := by
    simp [List.length_append, List.length_map]; omega
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_append_right (by omega)]
  simp

theorem layersWF_append {n : ℕ} (offset : ℕ) (ls₁ ls₂ : List (List (LayerGate n))) :
    layersWF offset (ls₁ ++ ls₂) =
      (layersWF offset ls₁ && layersWF (offset + layersSize ls₁) ls₂) := by
  induction ls₁ generalizing offset with
  | nil => simp [layersWF, layersSize]
  | cons l rest ih =>
    simp only [List.cons_append, layersWF, layersSize, List.map_cons, List.sum_cons,
      ih, Bool.and_assoc]
    congr 2; ring_nf

theorem fanIn_le_layerMaxFanIn {n : ℕ} {g : LayerGate n} {layer : List (LayerGate n)}
    (hg : g ∈ layer) : g.fanIn ≤ layerMaxFanIn layer := by
  induction layer with
  | nil => simp at hg
  | cons hd tl ih =>
    simp only [layerMaxFanIn, List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hg with rfl | htl
    · exact le_max_left _ _
    · exact (ih htl).trans (le_max_right _ _)

theorem layerMaxFanIn_le_layersMaxFanIn {n : ℕ} {layer : List (LayerGate n)}
    {ls : List (List (LayerGate n))} (hl : layer ∈ ls) :
    layerMaxFanIn layer ≤ layersMaxFanIn ls := by
  induction ls with
  | nil => simp at hl
  | cons hd tl ih =>
    simp only [layersMaxFanIn, List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hl with rfl | htl
    · exact le_max_left _ _
    · exact (ih htl).trans (le_max_right _ _)

/-- Layered DAG circuit over `n` Boolean inputs (occupying wires `0 .. n - 1`). -/
structure LayeredCircuit (n : ℕ) where
  layers : List (List (LayerGate n))
  out : ℕ
  wf : layersWF n layers = true
  out_lt : out < n + layersSize layers

/-- Gate depth (number of layers above the inputs). -/
def LayeredCircuit.depth {n : ℕ} (C : LayeredCircuit n) : ℕ := C.layers.length

/-- Gate count (number of non-input gates). -/
def LayeredCircuit.size {n : ℕ} (C : LayeredCircuit n) : ℕ := layersSize C.layers

/-- Maximum fan-in across all gates in `C`. -/
def LayeredCircuit.maxFanIn {n : ℕ} (C : LayeredCircuit n) : ℕ := layersMaxFanIn C.layers

/-- Every gate has fan-in `≤ 2` and no threshold gates are used. -/
def LayeredCircuit.isBoundedFanIn2 {n : ℕ} (C : LayeredCircuit n) : Bool :=
  C.layers.all (fun l => l.all LayerGate.isBoundedFanIn2)

/-- No threshold gates are used. -/
def LayeredCircuit.isAC {n : ℕ} (C : LayeredCircuit n) : Bool :=
  C.layers.all (fun l => l.all LayerGate.isAC)

/-- Values of all wires (inputs `0 .. n - 1` followed by all gates in layer order). -/
def LayeredCircuit.evalValues {n : ℕ} (C : LayeredCircuit n) (x : Fin n → Bool) : List Bool :=
  evalLayersAux x (List.ofFn x) C.layers

/-- Output Boolean computed by a layered circuit on input `x`. -/
def LayeredCircuit.eval {n : ℕ} (C : LayeredCircuit n) (x : Fin n → Bool) : Bool :=
  (C.evalValues x).getD C.out false

/-- Single-gate constant circuit of depth `1` and size `1`. -/
def LayeredCircuit.constCircuit (n : ℕ) (b : Bool) : LayeredCircuit n where
  layers := [[.const b]]
  out := n
  wf := by simp [layersWF, LayerGate.refsLt]
  out_lt := by simp [layersSize]

theorem LayeredCircuit.constCircuit_eval (n : ℕ) (b : Bool) (x : Fin n → Bool) :
    (LayeredCircuit.constCircuit n b).eval x = b := by
  simp [eval, evalValues, constCircuit, evalLayersAux, LayerGate.eval]

/-- Wire-only input circuit of depth `0` and size `0`. -/
def LayeredCircuit.inputCircuit {n : ℕ} (i : Fin n) : LayeredCircuit n where
  layers := []
  out := i.val
  wf := rfl
  out_lt := by simp [layersSize]

theorem LayeredCircuit.inputCircuit_eval {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    (LayeredCircuit.inputCircuit i).eval x = x i := by
  simp [eval, evalValues, inputCircuit, evalLayersAux]

/-! ### Deduplication of `and`/`or` Wires -/

theorem dedup_layersWF {n : ℕ} (offset : ℕ) (ls : List (List (LayerGate n)))
    (h : layersWF offset ls = true) :
    layersWF offset (ls.map (List.map LayerGate.dedup)) = true := by
  induction ls generalizing offset with
  | nil => rfl
  | cons l rest ih =>
    simp only [layersWF, Bool.and_eq_true, List.all_eq_true] at h
    simp only [List.map_cons, layersWF, List.length_map, Bool.and_eq_true, List.all_eq_true,
      List.mem_map]
    refine ⟨?_, ih _ h.2⟩
    rintro _ ⟨g, hg, rfl⟩
    exact LayerGate.dedup_refsLt offset g (h.1 g hg)

theorem dedup_evalLayersAux {n : ℕ} (x : Fin n → Bool) (acc : List Bool)
    (ls : List (List (LayerGate n))) :
    evalLayersAux x acc (ls.map (List.map LayerGate.dedup)) = evalLayersAux x acc ls := by
  induction ls generalizing acc with
  | nil => rfl
  | cons l rest ih =>
    simp only [List.map_cons, evalLayersAux, List.map_map]
    have hmap : l.map (LayerGate.eval x acc ∘ LayerGate.dedup) = l.map (LayerGate.eval x acc) :=
      List.map_congr_left (fun g _ => LayerGate.eval_dedup x acc g)
    rw [hmap, ih]

theorem dedup_layersSize {n : ℕ} (ls : List (List (LayerGate n))) :
    layersSize (ls.map (List.map LayerGate.dedup)) = layersSize ls := by
  simp [layersSize, List.map_map, Function.comp_def]

private theorem dedup_fanIn_le {n : ℕ} {g : LayerGate n} {limit : ℕ}
    (hac : g.isAC = true) (href : g.refsLt limit = true) :
    g.dedup.fanIn ≤ limit := by
  cases g with
  | const _ | input _ => simp [LayerGate.dedup, LayerGate.fanIn]
  | not w =>
    simp only [LayerGate.refsLt, decide_eq_true_eq] at href
    simp [LayerGate.dedup, LayerGate.fanIn]; omega
  | and ws =>
    simp only [LayerGate.refsLt, List.all_eq_true, decide_eq_true_eq] at href
    simp only [LayerGate.dedup, LayerGate.fanIn]
    have hsub : ws.dedup.toFinset ⊆ Finset.range limit := by
      intro w hw
      rw [List.mem_toFinset, List.mem_dedup] at hw
      exact Finset.mem_range.mpr (href w hw)
    calc ws.dedup.length = ws.dedup.toFinset.card :=
            (List.toFinset_card_of_nodup (List.nodup_dedup ws)).symm
      _ ≤ (Finset.range limit).card := Finset.card_le_card hsub
      _ = limit := Finset.card_range limit
  | or ws =>
    simp only [LayerGate.refsLt, List.all_eq_true, decide_eq_true_eq] at href
    simp only [LayerGate.dedup, LayerGate.fanIn]
    have hsub : ws.dedup.toFinset ⊆ Finset.range limit := by
      intro w hw
      rw [List.mem_toFinset, List.mem_dedup] at hw
      exact Finset.mem_range.mpr (href w hw)
    calc ws.dedup.length = ws.dedup.toFinset.card :=
            (List.toFinset_card_of_nodup (List.nodup_dedup ws)).symm
      _ ≤ (Finset.range limit).card := Finset.card_le_card hsub
      _ = limit := Finset.card_range limit
  | thr _ _ => simp [LayerGate.isAC] at hac

private theorem dedup_layersMaxFanIn_le {n : ℕ} (offset : ℕ) (ls : List (List (LayerGate n)))
    (hac : ls.all (fun l => l.all LayerGate.isAC) = true)
    (hwf : layersWF offset ls = true) :
    layersMaxFanIn (ls.map (List.map LayerGate.dedup)) ≤ offset + layersSize ls := by
  induction ls generalizing offset with
  | nil => simp [layersMaxFanIn]
  | cons l rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, List.all_eq_true] at hac
    simp only [layersWF, Bool.and_eq_true, List.all_eq_true] at hwf
    simp only [List.map_cons, layersMaxFanIn, List.foldr_cons, layersSize, List.sum_cons]
    have hhead : layerMaxFanIn (l.map LayerGate.dedup) ≤ offset := by
      unfold layerMaxFanIn
      have : ∀ (l' : List (LayerGate n)),
          (∀ g ∈ l', g.isAC = true) → (∀ g ∈ l', g.refsLt offset = true) →
          ((l'.map LayerGate.dedup).map LayerGate.fanIn).foldr max 0 ≤ offset := by
        intro l' ha hr
        induction l' with
        | nil => simp
        | cons hd tl ihtl =>
          simp only [List.map_cons, List.foldr_cons]
          exact max_le
            (dedup_fanIn_le (ha hd (by simp)) (hr hd (by simp)))
            (ihtl (fun g hg => ha g (by simp [hg])) (fun g hg => hr g (by simp [hg])))
      exact this l hac.1 hwf.1
    have htail := ih (offset + l.length) (by simpa [List.all_eq_true] using hac.2) hwf.2
    have htail' : ((rest.map (List.map LayerGate.dedup)).map layerMaxFanIn).foldr max 0 ≤
        offset + (l.length + (rest.map List.length).sum) := by
      simpa [layersMaxFanIn, layersSize, Nat.add_assoc] using htail
    exact max_le (hhead.trans (by omega)) htail'

/-- Deduplicate wire lists in every `and`/`or` gate of an `AC` circuit. -/
def LayeredCircuit.dedup {n : ℕ} (C : LayeredCircuit n) : LayeredCircuit n where
  layers := C.layers.map (List.map LayerGate.dedup)
  out := C.out
  wf := dedup_layersWF n C.layers C.wf
  out_lt := by rw [dedup_layersSize]; exact C.out_lt

theorem LayeredCircuit.dedup_eval {n : ℕ} (C : LayeredCircuit n) (x : Fin n → Bool) :
    C.dedup.eval x = C.eval x := by
  simp [eval, evalValues, dedup, dedup_evalLayersAux]

theorem LayeredCircuit.dedup_depth {n : ℕ} (C : LayeredCircuit n) :
    C.dedup.depth = C.depth := by simp [depth, dedup]

theorem LayeredCircuit.dedup_size {n : ℕ} (C : LayeredCircuit n) :
    C.dedup.size = C.size := by simp [size, dedup, dedup_layersSize]

theorem LayeredCircuit.dedup_maxFanIn_le {n : ℕ} (C : LayeredCircuit n)
    (hac : C.isAC = true) : C.dedup.maxFanIn ≤ n + C.size :=
  dedup_layersMaxFanIn_le n C.layers hac C.wf

/-! ### Parallel Circuit Complexity Classes -/

/-- A non-uniform family of Boolean functions indexed by input length. -/
abbrev LangFamily := ∀ n : ℕ, (Fin n → Bool) → Bool

/-- `NC^k`: polynomial-size, bounded-fan-in (`≤ 2`), `O(log^k n)`-depth circuits (no `thr`). -/
def InNC (k : ℕ) (F : LangFamily) : Prop :=
  ∃ (p : Polynomial ℕ) (c : ℕ), ∀ n : ℕ,
    ∃ C : LayeredCircuit n,
      C.isBoundedFanIn2 = true ∧
      C.isAC = true ∧
      C.size ≤ p.eval n ∧
      C.depth ≤ c * (Nat.clog 2 (n + 1)) ^ k + c ∧
      ∀ x, C.eval x = F n x

/-- `AC^k`: polynomial-size, unbounded-fan-in, `O(log^k n)`-depth circuits (no `thr`). -/
def InAC (k : ℕ) (F : LangFamily) : Prop :=
  ∃ (p : Polynomial ℕ) (c : ℕ), ∀ n : ℕ,
    ∃ C : LayeredCircuit n,
      C.isAC = true ∧
      C.size ≤ p.eval n ∧
      C.depth ≤ c * (Nat.clog 2 (n + 1)) ^ k + c ∧
      ∀ x, C.eval x = F n x

/-- `TC^k`: polynomial-size, polynomial-fan-in, `O(log^k n)`-depth threshold circuits. -/
def InTC (k : ℕ) (F : LangFamily) : Prop :=
  ∃ (p : Polynomial ℕ) (c : ℕ), ∀ n : ℕ,
    ∃ C : LayeredCircuit n,
      C.size ≤ p.eval n ∧
      C.maxFanIn ≤ p.eval n ∧
      C.depth ≤ c * (Nat.clog 2 (n + 1)) ^ k + c ∧
      ∀ x, C.eval x = F n x

/-- `NC = ⋃_k NC^k`. -/
def InNC_union (F : LangFamily) : Prop := ∃ k : ℕ, InNC k F

/-- `AC = ⋃_k AC^k`. -/
def InAC_union (F : LangFamily) : Prop := ∃ k : ℕ, InAC k F

/-- `TC = ⋃_k TC^k`. -/
def InTC_union (F : LangFamily) : Prop := ∃ k : ℕ, InTC k F

/-! ### Polynomial / Logarithm Helper Lemmas -/

private theorem poly_eval_le_const_mul_pow (p : Polynomial ℕ) :
    ∃ (c d : ℕ), ∀ n : ℕ, p.eval n ≤ c * (n + 1) ^ d := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    obtain ⟨cp, dp, hp⟩ := ihp
    obtain ⟨cq, dq, hq⟩ := ihq
    refine ⟨cp + cq, max dp dq, fun n => ?_⟩
    rw [Polynomial.eval_add]
    have h1 : (n + 1) ^ dp ≤ (n + 1) ^ max dp dq := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have h2 : (n + 1) ^ dq ≤ (n + 1) ^ max dp dq := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    calc p.eval n + q.eval n
        ≤ cp * (n + 1) ^ dp + cq * (n + 1) ^ dq := Nat.add_le_add (hp n) (hq n)
      _ ≤ cp * (n + 1) ^ max dp dq + cq * (n + 1) ^ max dp dq :=
          Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
      _ = (cp + cq) * (n + 1) ^ max dp dq := by ring
  | monomial k a =>
    refine ⟨a, k, fun n => ?_⟩
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left a (Nat.pow_le_pow_left (by omega) k)

private theorem clog_poly_le (p : Polynomial ℕ) :
    ∃ c : ℕ, ∀ n : ℕ, Nat.clog 2 (p.eval n + 1) ≤ c * Nat.clog 2 (n + 1) + c := by
  obtain ⟨c₀, d, hp⟩ := poly_eval_le_const_mul_pow p
  let k := Nat.clog 2 (c₀ + 1)
  refine ⟨max d k, fun n => ?_⟩
  have h1 : p.eval n + 1 ≤ (c₀ + 1) * (n + 1) ^ d := by
    have hpow : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) (by omega)
    have := hp n
    nlinarith
  have h2 : c₀ + 1 ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) (c₀ + 1)
  have h3 : (n + 1) ^ d ≤ (2 ^ Nat.clog 2 (n + 1)) ^ d :=
    Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) (n + 1)) d
  have h4 : p.eval n + 1 ≤ 2 ^ (d * Nat.clog 2 (n + 1) + k) := by
    calc p.eval n + 1
        ≤ (c₀ + 1) * (n + 1) ^ d := h1
      _ ≤ 2 ^ k * (2 ^ Nat.clog 2 (n + 1)) ^ d := Nat.mul_le_mul h2 h3
      _ = 2 ^ (d * Nat.clog 2 (n + 1) + k) := by
          rw [← pow_mul, ← pow_add]; congr 1; ring
  have hclog := (Nat.clog_le_iff_le_pow (by norm_num)).mpr h4
  calc Nat.clog 2 (p.eval n + 1)
      ≤ d * Nat.clog 2 (n + 1) + k := hclog
    _ ≤ max d k * Nat.clog 2 (n + 1) + max d k :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_left _ _)) (le_max_right _ _)

private theorem clog_bound_mono {k k' c : ℕ} (hk : k ≤ k') (n : ℕ) :
    c * (Nat.clog 2 (n + 1)) ^ k + c ≤ (2 * c) * (Nat.clog 2 (n + 1)) ^ k' + (2 * c) := by
  by_cases hn : n = 0
  · subst hn
    have hpow : (Nat.clog 2 (0 + 1)) ^ k ≤ 1 := by
      simp only [zero_add, Nat.clog_one_right]; cases k <;> simp
    have h1 : c * (Nat.clog 2 (0 + 1)) ^ k ≤ c := by nlinarith
    omega
  · have hpos : 1 ≤ Nat.clog 2 (n + 1) := Nat.clog_pos (by norm_num) (by omega)
    have hpow : (Nat.clog 2 (n + 1)) ^ k ≤ (Nat.clog 2 (n + 1)) ^ k' :=
      Nat.pow_le_pow_right hpos hk
    have hmul := Nat.mul_le_mul_left c hpow
    calc c * (Nat.clog 2 (n + 1)) ^ k + c
        ≤ c * (Nat.clog 2 (n + 1)) ^ k' + c := Nat.add_le_add_right hmul c
      _ ≤ (2 * c) * (Nat.clog 2 (n + 1)) ^ k' + (2 * c) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)

/-! ### Elementary Inclusions & Monotonicity -/

theorem inNC_subset_inAC {k : ℕ} {F : LangFamily} (h : InNC k F) : InAC k F := by
  obtain ⟨p, c, hf⟩ := h
  exact ⟨p, c, fun n => let ⟨C, _, hac, hs, hd, he⟩ := hf n; ⟨C, hac, hs, hd, he⟩⟩

theorem inAC_subset_inTC {k : ℕ} {F : LangFamily} (h : InAC k F) : InTC k F := by
  obtain ⟨p, c, hf⟩ := h
  refine ⟨p + Polynomial.X, c, fun n => ?_⟩
  obtain ⟨C, hac, hs, hd, he⟩ := hf n
  refine ⟨C.dedup, ?_, ?_, ?_, ?_⟩
  · rw [C.dedup_size, Polynomial.eval_add, Polynomial.eval_X]; omega
  · have hm := C.dedup_maxFanIn_le hac
    rw [Polynomial.eval_add, Polynomial.eval_X]; omega
  · rw [C.dedup_depth]; exact hd
  · intro x; rw [C.dedup_eval]; exact he x

theorem inNC_mono {k k' : ℕ} (hk : k ≤ k') {F : LangFamily} (h : InNC k F) : InNC k' F := by
  obtain ⟨p, c, hf⟩ := h
  refine ⟨p, 2 * c, fun n => ?_⟩
  obtain ⟨C, hb, hac, hs, hd, he⟩ := hf n
  exact ⟨C, hb, hac, hs, hd.trans (clog_bound_mono hk n), he⟩

theorem inAC_mono {k k' : ℕ} (hk : k ≤ k') {F : LangFamily} (h : InAC k F) : InAC k' F := by
  obtain ⟨p, c, hf⟩ := h
  refine ⟨p, 2 * c, fun n => ?_⟩
  obtain ⟨C, hac, hs, hd, he⟩ := hf n
  exact ⟨C, hac, hs, hd.trans (clog_bound_mono hk n), he⟩

theorem inTC_mono {k k' : ℕ} (hk : k ≤ k') {F : LangFamily} (h : InTC k F) : InTC k' F := by
  obtain ⟨p, c, hf⟩ := h
  refine ⟨p, 2 * c, fun n => ?_⟩
  obtain ⟨C, hs, hm, hd, he⟩ := hf n
  exact ⟨C, hs, hm, hd.trans (clog_bound_mono hk n), he⟩

/-! ### Parallel Full-Adder Batch Emitter (`emitFAs`) -/

/-- Emit layer `0..5` of `K` parallel full adders for triples `(a, b, c)`.
All triples are read from wires `< off0` (and carry-out uses only earlier layers).
Output wire for triple `idx`: `sum = off0 + 12*K + idx`, `carry = off0 + 7*K + 2*idx + 1`. -/
def faLayer0 {n : ℕ} : List (ℕ × ℕ × ℕ) → List (LayerGate n)
  | [] => []
  | (a, b, c) :: rest =>
    .and [a, b] :: .and [a, c] :: .and [b, c] :: .or [a, b] :: .not c :: faLayer0 rest

def faLayer1 {n : ℕ} (off0 : ℕ) (idx : ℕ) : ℕ → List (LayerGate n)
  | 0 => []
  | k + 1 =>
    .not (off0 + 5 * idx) :: .or [off0 + 5 * idx, off0 + 5 * idx + 1] ::
      faLayer1 off0 (idx + 1) k

def faLayer2 {n : ℕ} (off0 K : ℕ) (idx : ℕ) : ℕ → List (LayerGate n)
  | 0 => []
  | k + 1 =>
    .and [off0 + 5 * idx + 3, off0 + 5 * K + 2 * idx] ::
      .or [off0 + 5 * K + 2 * idx + 1, off0 + 5 * idx + 2] ::
      faLayer2 off0 K (idx + 1) k

def faLayer3 {n : ℕ} (off0 K : ℕ) (idx : ℕ) : ℕ → List (LayerGate n)
  | 0 => []
  | k + 1 =>
    .not (off0 + 7 * K + 2 * idx) :: faLayer3 off0 K (idx + 1) k

def faLayer4 {n : ℕ} (off0 K : ℕ) (idx : ℕ) : List (ℕ × ℕ × ℕ) → List (LayerGate n)
  | [] => []
  | (_, _, c) :: rest =>
    .and [off0 + 7 * K + 2 * idx, off0 + 5 * idx + 4] ::
      .and [off0 + 9 * K + idx, c] ::
      faLayer4 off0 K (idx + 1) rest

def faLayer5 {n : ℕ} (off0 K : ℕ) (idx : ℕ) : ℕ → List (LayerGate n)
  | 0 => []
  | k + 1 =>
    .or [off0 + 10 * K + 2 * idx, off0 + 10 * K + 2 * idx + 1] ::
      faLayer5 off0 K (idx + 1) k

/-- 6-layer parallel batch of `K` full adders (total `13 * K` gates, fan-in `≤ 2`, no `thr`). -/
def emitFAs {n : ℕ} (off0 : ℕ) (triples : List (ℕ × ℕ × ℕ)) : List (List (LayerGate n)) :=
  let K := triples.length
  [ faLayer0 triples,
    faLayer1 off0 0 K,
    faLayer2 off0 K 0 K,
    faLayer3 off0 K 0 K,
    faLayer4 off0 K 0 triples,
    faLayer5 off0 K 0 K ]

/-- Sum output wire of full adder `idx` in `emitFAs off0 triples`. -/
def faSumWire (off0 K idx : ℕ) : ℕ := off0 + 12 * K + idx

/-- Carry output wire of full adder `idx` in `emitFAs off0 triples`. -/
def faCarryWire (off0 K idx : ℕ) : ℕ := off0 + 7 * K + 2 * idx + 1

private theorem faLayer0_length {n : ℕ} (ts : List (ℕ × ℕ × ℕ)) :
    (faLayer0 (n := n) ts).length = 5 * ts.length := by
  induction ts with
  | nil => simp [faLayer0]
  | cons _ rest ih => simp [faLayer0, ih]; omega

private theorem faLayer1_length {n : ℕ} (off0 idx k : ℕ) :
    (faLayer1 (n := n) off0 idx k).length = 2 * k := by
  induction k generalizing idx with
  | zero => simp [faLayer1]
  | succ k ih => simp [faLayer1, ih]; omega

private theorem faLayer2_length {n : ℕ} (off0 K idx k : ℕ) :
    (faLayer2 (n := n) off0 K idx k).length = 2 * k := by
  induction k generalizing idx with
  | zero => simp [faLayer2]
  | succ k ih => simp [faLayer2, ih]; omega

private theorem faLayer3_length {n : ℕ} (off0 K idx k : ℕ) :
    (faLayer3 (n := n) off0 K idx k).length = k := by
  induction k generalizing idx with
  | zero => simp [faLayer3]
  | succ k ih => simp [faLayer3, ih]

private theorem faLayer4_length {n : ℕ} (off0 K idx : ℕ) (ts : List (ℕ × ℕ × ℕ)) :
    (faLayer4 (n := n) off0 K idx ts).length = 2 * ts.length := by
  induction ts generalizing idx with
  | nil => simp [faLayer4]
  | cons _ rest ih => simp [faLayer4, ih]; omega

private theorem faLayer5_length {n : ℕ} (off0 K idx k : ℕ) :
    (faLayer5 (n := n) off0 K idx k).length = k := by
  induction k generalizing idx with
  | zero => simp [faLayer5]
  | succ k ih => simp [faLayer5, ih]

theorem emitFAs_depth {n : ℕ} (off0 : ℕ) (ts : List (ℕ × ℕ × ℕ)) :
    (emitFAs (n := n) off0 ts).length = 6 := rfl

theorem emitFAs_size {n : ℕ} (off0 : ℕ) (ts : List (ℕ × ℕ × ℕ)) :
    layersSize (emitFAs (n := n) off0 ts) = 13 * ts.length := by
  unfold emitFAs layersSize
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    faLayer0_length, faLayer1_length, faLayer2_length, faLayer3_length, faLayer4_length,
    faLayer5_length]
  omega

private theorem faLayer0_wf {n : ℕ} (lim : ℕ) (ts : List (ℕ × ℕ × ℕ))
    (h : ∀ t ∈ ts, t.1 < lim ∧ t.2.1 < lim ∧ t.2.2 < lim) :
    (faLayer0 (n := n) ts).all (fun g => g.refsLt lim && g.isBoundedFanIn2 && g.isAC) = true := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    rcases t with ⟨a, b, c⟩
    have ht := h (a, b, c) (by simp)
    have hr := ih (fun t' ht' => h t' (by simp [ht']))
    simp only [faLayer0, List.all_cons, Bool.and_eq_true, hr, and_true]
    simp [LayerGate.refsLt, LayerGate.isBoundedFanIn2, LayerGate.isAC, ht.1, ht.2.1, ht.2.2]

private theorem faLayer1_wf {n : ℕ} (off0 idx k lim : ℕ) (h : off0 + 5 * (idx + k) ≤ lim) :
    (faLayer1 (n := n) off0 idx k).all
      (fun g => g.refsLt lim && g.isBoundedFanIn2 && g.isAC) = true := by
  induction k generalizing idx with
  | zero => rfl
  | succ k ih =>
    have hr := ih (idx + 1) (by omega)
    simp only [faLayer1, List.all_cons, Bool.and_eq_true, hr, and_true]
    simp [LayerGate.refsLt, LayerGate.isBoundedFanIn2, LayerGate.isAC]
    repeat (first | omega | constructor)

private theorem faLayer2_wf {n : ℕ} (off0 K idx k lim : ℕ)
    (h1 : off0 + 5 * (idx + k) ≤ off0 + 5 * K)
    (h2 : off0 + 5 * K + 2 * (idx + k) ≤ lim) :
    (faLayer2 (n := n) off0 K idx k).all
      (fun g => g.refsLt lim && g.isBoundedFanIn2 && g.isAC) = true := by
  induction k generalizing idx with
  | zero => rfl
  | succ k ih =>
    have hr := ih (idx + 1) (by omega) (by omega)
    simp only [faLayer2, List.all_cons, Bool.and_eq_true, hr, and_true]
    simp [LayerGate.refsLt, LayerGate.isBoundedFanIn2, LayerGate.isAC]
    repeat (first | omega | constructor)

private theorem faLayer3_wf {n : ℕ} (off0 K idx k lim : ℕ)
    (h : off0 + 7 * K + 2 * (idx + k) ≤ lim) :
    (faLayer3 (n := n) off0 K idx k).all
      (fun g => g.refsLt lim && g.isBoundedFanIn2 && g.isAC) = true := by
  induction k generalizing idx with
  | zero => rfl
  | succ k ih =>
    have hr := ih (idx + 1) (by omega)
    simp only [faLayer3, List.all_cons, Bool.and_eq_true, hr, and_true]
    simp [LayerGate.refsLt, LayerGate.isBoundedFanIn2, LayerGate.isAC]
    repeat (first | omega | constructor)

private theorem faLayer4_wf {n : ℕ} (off0 K idx lim : ℕ) (ts : List (ℕ × ℕ × ℕ))
    (hK : idx + ts.length ≤ K) (hlim : off0 + 10 * K ≤ lim)
    (hts : ∀ t ∈ ts, t.2.2 < off0) :
    (faLayer4 (n := n) off0 K idx ts).all
      (fun g => g.refsLt lim && g.isBoundedFanIn2 && g.isAC) = true := by
  induction ts generalizing idx with
  | nil => rfl
  | cons t rest ih =>
    rcases t with ⟨a, b, c⟩
    have hc : c < off0 := hts (a, b, c) (by simp)
    have hr := ih (idx + 1) (by simp at hK; omega) (fun t' ht' => hts t' (by simp [ht']))
    simp only [faLayer4, List.all_cons, Bool.and_eq_true, hr, and_true]
    simp [LayerGate.refsLt, LayerGate.isBoundedFanIn2, LayerGate.isAC]
    simp at hK
    repeat (first | omega | constructor)

private theorem faLayer5_wf {n : ℕ} (off0 K idx k lim : ℕ)
    (h : off0 + 10 * K + 2 * (idx + k) ≤ lim) :
    (faLayer5 (n := n) off0 K idx k).all
      (fun g => g.refsLt lim && g.isBoundedFanIn2 && g.isAC) = true := by
  induction k generalizing idx with
  | zero => rfl
  | succ k ih =>
    have hr := ih (idx + 1) (by omega)
    simp only [faLayer5, List.all_cons, Bool.and_eq_true, hr, and_true]
    simp [LayerGate.refsLt, LayerGate.isBoundedFanIn2, LayerGate.isAC]
    repeat (first | omega | constructor)

private theorem all_refsLt_of_bounded {n : ℕ} {lim : ℕ} {l : List (LayerGate n)}
    (h : l.all (fun g => g.refsLt lim && g.isBoundedFanIn2 && g.isAC) = true) :
    l.all (LayerGate.refsLt lim) = true ∧
    l.all LayerGate.isBoundedFanIn2 = true ∧
    l.all LayerGate.isAC = true := by
  simp only [List.all_eq_true, Bool.and_eq_true] at h ⊢
  exact ⟨fun g hg => (h g hg).1.1, fun g hg => (h g hg).1.2, fun g hg => (h g hg).2⟩

theorem emitFAs_wf_bounded {n : ℕ} (off0 : ℕ) (ts : List (ℕ × ℕ × ℕ))
    (hts : ∀ t ∈ ts, t.1 < off0 ∧ t.2.1 < off0 ∧ t.2.2 < off0) :
    layersWF off0 (emitFAs (n := n) off0 ts) = true ∧
    (emitFAs (n := n) off0 ts).all (fun l => l.all LayerGate.isBoundedFanIn2) = true ∧
    (emitFAs (n := n) off0 ts).all (fun l => l.all LayerGate.isAC) = true := by
  have h0 := all_refsLt_of_bounded (faLayer0_wf (n := n) off0 ts hts)
  have h1 := all_refsLt_of_bounded (faLayer1_wf (n := n) off0 0 ts.length (off0 + 5 * ts.length) (by omega))
  have h2 := all_refsLt_of_bounded (faLayer2_wf (n := n) off0 ts.length 0 ts.length
    (off0 + 5 * ts.length + 2 * ts.length) (by omega) (by omega))
  have h3 := all_refsLt_of_bounded (faLayer3_wf (n := n) off0 ts.length 0 ts.length
    (off0 + 5 * ts.length + 2 * ts.length + 2 * ts.length) (by omega))
  have h4 := all_refsLt_of_bounded (faLayer4_wf (n := n) off0 ts.length 0
    (off0 + 5 * ts.length + 2 * ts.length + 2 * ts.length + ts.length) ts (by omega) (by omega)
    (fun t ht => (hts t ht).2.2))
  have h5 := all_refsLt_of_bounded (faLayer5_wf (n := n) off0 ts.length 0 ts.length
    (off0 + 5 * ts.length + 2 * ts.length + 2 * ts.length + ts.length + 2 * ts.length) (by omega))
  unfold emitFAs
  simp only [layersWF, faLayer0_length, faLayer1_length, faLayer2_length,
    faLayer3_length, faLayer4_length, List.all_cons, List.all_nil,
    Bool.and_eq_true, and_true]
  exact ⟨⟨h0.1, h1.1, h2.1, h3.1, h4.1, h5.1⟩,
    ⟨h0.2.1, h1.2.1, h2.2.1, h3.2.1, h4.2.1, h5.2.1⟩,
    ⟨h0.2.2, h1.2.2, h2.2.2, h3.2.2, h4.2.2, h5.2.2⟩⟩

/-! ### Exact Boolean Full-Adder Evaluation of `emitFAs` -/

/-- Exact Boolean sum bit of three inputs. -/
def faSum (a b c : Bool) : Bool := (a ^^ b) ^^ c

/-- Exact Boolean carry bit of three inputs. -/
def faCarry (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

theorem fa_nat_eq (a b c : Bool) :
    (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) =
    (if faSum a b c then 1 else 0) + 2 * (if faCarry a b c then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> decide

private theorem faLayer0_get {n : ℕ} (x : Fin n → Bool) (acc : List Bool)
    (ts : List (ℕ × ℕ × ℕ)) (idx : ℕ) (hidx : idx < ts.length) :
    let m := (faLayer0 (n := n) ts).map (LayerGate.eval x acc)
    let (a, b, c) := ts[idx]
    let va := acc.getD a false
    let vb := acc.getD b false
    let vc := acc.getD c false
    m.getD (5 * idx) false = (va && vb) ∧
    m.getD (5 * idx + 1) false = (va && vc) ∧
    m.getD (5 * idx + 2) false = (vb && vc) ∧
    m.getD (5 * idx + 3) false = (va || vb) ∧
    m.getD (5 * idx + 4) false = !vc := by
  induction ts generalizing idx with
  | nil => simp at hidx
  | cons t rest ih =>
    rcases t with ⟨a, b, c⟩
    cases idx with
    | zero =>
      simp [faLayer0, LayerGate.eval]
    | succ idx =>
      have hi : idx < rest.length := by simpa using hidx
      have h := ih idx hi
      have heq0 : 5 * (idx + 1) = 5 * idx + 1 + 1 + 1 + 1 + 1 := by omega
      simp only [faLayer0, List.map_cons, List.getElem_cons_succ, heq0, List.getD_cons_succ]
      exact h

private theorem faLayer1_get {n : ℕ} (x : Fin n → Bool) (acc : List Bool)
    (off0 base k : ℕ) (j : ℕ) (hj : j < k) :
    let m := (faLayer1 (n := n) off0 base k).map (LayerGate.eval x acc)
    m.getD (2 * j) false = !(acc.getD (off0 + 5 * (base + j)) false) ∧
    m.getD (2 * j + 1) false =
      (acc.getD (off0 + 5 * (base + j)) false || acc.getD (off0 + 5 * (base + j) + 1) false) := by
  induction k generalizing base j with
  | zero => simp at hj
  | succ k ih =>
    cases j with
    | zero => simp [faLayer1, LayerGate.eval]
    | succ j =>
      have h := ih (base + 1) j (by omega)
      have heq1 : 2 * (j + 1) = 2 * j + 1 + 1 := by omega
      have hidx : base + 1 + j = base + (j + 1) := by omega
      rw [hidx] at h
      simp only [faLayer1, List.map_cons, heq1, List.getD_cons_succ]
      exact h

private theorem faLayer2_get {n : ℕ} (x : Fin n → Bool) (acc : List Bool)
    (off0 K base k j : ℕ) (hj : j < k) :
    let m := (faLayer2 (n := n) off0 K base k).map (LayerGate.eval x acc)
    m.getD (2 * j) false =
      (acc.getD (off0 + 5 * (base + j) + 3) false &&
        acc.getD (off0 + 5 * K + 2 * (base + j)) false) ∧
    m.getD (2 * j + 1) false =
      (acc.getD (off0 + 5 * K + 2 * (base + j) + 1) false ||
        acc.getD (off0 + 5 * (base + j) + 2) false) := by
  induction k generalizing base j with
  | zero => simp at hj
  | succ k ih =>
    cases j with
    | zero => simp [faLayer2, LayerGate.eval]
    | succ j =>
      have h := ih (base + 1) j (by omega)
      have hidx : base + 1 + j = base + (j + 1) := by omega
      rw [hidx] at h
      have heq1 : 2 * (j + 1) = 2 * j + 1 + 1 := by omega
      simp only [faLayer2, List.map_cons, heq1, List.getD_cons_succ]
      exact h

private theorem faLayer3_get {n : ℕ} (x : Fin n → Bool) (acc : List Bool)
    (off0 K base k j : ℕ) (hj : j < k) :
    ((faLayer3 (n := n) off0 K base k).map (LayerGate.eval x acc)).getD j false =
      !(acc.getD (off0 + 7 * K + 2 * (base + j)) false) := by
  induction k generalizing base j with
  | zero => simp at hj
  | succ k ih =>
    cases j with
    | zero => simp [faLayer3, LayerGate.eval]
    | succ j =>
      have h := ih (base + 1) j (by omega)
      have hidx : base + 1 + j = base + (j + 1) := by omega
      rw [hidx] at h
      simpa [faLayer3, List.getD_cons_succ] using h

private theorem faLayer4_get {n : ℕ} (x : Fin n → Bool) (acc : List Bool)
    (off0 K base : ℕ) (ts : List (ℕ × ℕ × ℕ)) (j : ℕ) (hj : j < ts.length) :
    let m := (faLayer4 (n := n) off0 K base ts).map (LayerGate.eval x acc)
    m.getD (2 * j) false =
      (acc.getD (off0 + 7 * K + 2 * (base + j)) false &&
        acc.getD (off0 + 5 * (base + j) + 4) false) ∧
    m.getD (2 * j + 1) false =
      (acc.getD (off0 + 9 * K + (base + j)) false &&
        acc.getD ts[j].2.2 false) := by
  induction ts generalizing base j with
  | nil => simp at hj
  | cons t rest ih =>
    rcases t with ⟨a, b, c⟩
    cases j with
    | zero => simp [faLayer4, LayerGate.eval]
    | succ j =>
      have h := ih (base + 1) j (by simpa using hj)
      have hidx : base + 1 + j = base + (j + 1) := by omega
      rw [hidx] at h
      have heq1 : 2 * (j + 1) = 2 * j + 1 + 1 := by omega
      simp only [faLayer4, List.map_cons, heq1, List.getD_cons_succ, List.getElem_cons_succ]
      exact h

private theorem faLayer5_get {n : ℕ} (x : Fin n → Bool) (acc : List Bool)
    (off0 K base k j : ℕ) (hj : j < k) :
    ((faLayer5 (n := n) off0 K base k).map (LayerGate.eval x acc)).getD j false =
      (acc.getD (off0 + 10 * K + 2 * (base + j)) false ||
        acc.getD (off0 + 10 * K + 2 * (base + j) + 1) false) := by
  induction k generalizing base j with
  | zero => simp at hj
  | succ k ih =>
    cases j with
    | zero => simp [faLayer5, LayerGate.eval]
    | succ j =>
      have h := ih (base + 1) j (by omega)
      have hidx : base + 1 + j = base + (j + 1) := by omega
      rw [hidx] at h
      simpa [faLayer5, List.getD_cons_succ] using h

private theorem append_getD_right {α : Type*} (a b : List α) (d : α) (j : ℕ) :
    (a ++ b).getD (a.length + j) d = b.getD j d := by
  by_cases h : j < b.length
  · have htot : a.length + j < (a ++ b).length := by simp [List.length_append]; omega
    rw [List.getD_eq_getElem _ _ htot, List.getD_eq_getElem _ _ h,
      List.getElem_append_right (by omega)]
    simp
  · rw [List.getD_eq_default _ _ (by simp [List.length_append]; omega),
      List.getD_eq_default _ _ (by omega)]

private theorem append_getD_left {α : Type*} (a b : List α) (d : α) {j : ℕ} (hj : j < a.length) :
    (a ++ b).getD j d = a.getD j d := by
  have htot : j < (a ++ b).length := by simp [List.length_append]; omega
  rw [List.getD_eq_getElem _ _ htot, List.getD_eq_getElem _ _ hj]
  exact List.getElem_append_left hj

/-- Exact correctness of `emitFAs`: every triple `(a, b, c)` computes `faSum` and `faCarry`. -/
theorem emitFAs_eval {n : ℕ} (x : Fin n → Bool) (acc : List Bool)
    (ts : List (ℕ × ℕ × ℕ))
    (hts : ∀ t ∈ ts, t.1 < acc.length ∧ t.2.1 < acc.length ∧ t.2.2 < acc.length)
    (idx : ℕ) (hidx : idx < ts.length) :
    let out := evalLayersAux x acc (emitFAs acc.length ts)
    let (a, b, c) := ts[idx]
    out.getD (faSumWire acc.length ts.length idx) false =
      faSum (acc.getD a false) (acc.getD b false) (acc.getD c false) ∧
    out.getD (faCarryWire acc.length ts.length idx) false =
      faCarry (acc.getD a false) (acc.getD b false) (acc.getD c false) := by
  set off0 := acc.length
  set K := ts.length
  set a0 := acc
  have ha0len : a0.length = off0 := rfl
  set m0 := (faLayer0 (n := n) ts).map (LayerGate.eval x a0)
  set a1 := a0 ++ m0
  have ha1len : a1.length = off0 + 5 * K := by simp [a1, m0, faLayer0_length, ha0len, K]
  set m1 := (faLayer1 (n := n) off0 0 K).map (LayerGate.eval x a1)
  set a2 := a1 ++ m1
  have ha2len : a2.length = off0 + 7 * K := by simp [a2, m1, ha1len, faLayer1_length]; omega
  set m2 := (faLayer2 (n := n) off0 K 0 K).map (LayerGate.eval x a2)
  set a3 := a2 ++ m2
  have ha3len : a3.length = off0 + 9 * K := by simp [a3, m2, ha2len, faLayer2_length]; omega
  set m3 := (faLayer3 (n := n) off0 K 0 K).map (LayerGate.eval x a3)
  set a4 := a3 ++ m3
  have ha4len : a4.length = off0 + 10 * K := by simp [a4, m3, ha3len, faLayer3_length]; omega
  set m4 := (faLayer4 (n := n) off0 K 0 ts).map (LayerGate.eval x a4)
  set a5 := a4 ++ m4
  have ha5len : a5.length = off0 + 12 * K := by simp [a5, m4, ha4len, faLayer4_length, K]; omega
  set m5 := (faLayer5 (n := n) off0 K 0 K).map (LayerGate.eval x a5)
  set a6 := a5 ++ m5
  have hout : evalLayersAux x acc (emitFAs off0 ts) = a6 := rfl
  rcases hts_idx : ts[idx] with ⟨a, b, c⟩
  set va := a0.getD a false
  set vb := a0.getD b false
  set vc := a0.getD c false
  have hc_lt : c < off0 := by
    have hmem := (hts ts[idx] (List.getElem_mem hidx)).2.2
    rw [hts_idx] at hmem
    exact hmem
  have g0 := faLayer0_get x a0 ts idx hidx
  rw [hts_idx] at g0
  have h1_0 : a1.getD (off0 + 5 * idx) false = (va && vb) := by
    rw [show a1 = a0 ++ m0 from rfl, append_getD_right]; exact g0.1
  have h1_1 : a1.getD (off0 + 5 * idx + 1) false = (va && vc) := by
    rw [show a1 = a0 ++ m0 from rfl, show off0 + 5 * idx + 1 = a0.length + (5 * idx + 1) by omega,
      append_getD_right]; exact g0.2.1
  have h1_2 : a1.getD (off0 + 5 * idx + 2) false = (vb && vc) := by
    rw [show a1 = a0 ++ m0 from rfl, show off0 + 5 * idx + 2 = a0.length + (5 * idx + 2) by omega,
      append_getD_right]; exact g0.2.2.1
  have h1_3 : a1.getD (off0 + 5 * idx + 3) false = (va || vb) := by
    rw [show a1 = a0 ++ m0 from rfl, show off0 + 5 * idx + 3 = a0.length + (5 * idx + 3) by omega,
      append_getD_right]; exact g0.2.2.2.1
  have h1_4 : a1.getD (off0 + 5 * idx + 4) false = !vc := by
    rw [show a1 = a0 ++ m0 from rfl, show off0 + 5 * idx + 4 = a0.length + (5 * idx + 4) by omega,
      append_getD_right]; exact g0.2.2.2.2
  have g1 := faLayer1_get x a1 off0 0 K idx hidx
  simp only [Nat.zero_add] at g1
  have h2_0 : a2.getD (off0 + 5 * K + 2 * idx) false = !(va && vb) := by
    rw [show a2 = a1 ++ m1 from rfl, show off0 + 5 * K + 2 * idx = a1.length + 2 * idx by omega,
      append_getD_right, g1.1, h1_0]
  have h2_1 : a2.getD (off0 + 5 * K + 2 * idx + 1) false = ((va && vb) || (va && vc)) := by
    rw [show a2 = a1 ++ m1 from rfl,
      show off0 + 5 * K + 2 * idx + 1 = a1.length + (2 * idx + 1) by omega,
      append_getD_right, g1.2, h1_0, h1_1]
  have g2 := faLayer2_get x a2 off0 K 0 K idx hidx
  simp only [Nat.zero_add] at g2
  have h2_p3 : a2.getD (off0 + 5 * idx + 3) false = (va || vb) := by
    rw [append_getD_left a1 m1 false (by omega)]; exact h1_3
  have h2_p2 : a2.getD (off0 + 5 * idx + 2) false = (vb && vc) := by
    rw [append_getD_left a1 m1 false (by omega)]; exact h1_2
  have h3_0 : a3.getD (off0 + 7 * K + 2 * idx) false = ((va || vb) && !(va && vb)) := by
    rw [show a3 = a2 ++ m2 from rfl, show off0 + 7 * K + 2 * idx = a2.length + 2 * idx by omega,
      append_getD_right, g2.1, h2_p3, h2_0]
  have h3_1 : a3.getD (off0 + 7 * K + 2 * idx + 1) false = faCarry va vb vc := by
    rw [show a3 = a2 ++ m2 from rfl,
      show off0 + 7 * K + 2 * idx + 1 = a2.length + (2 * idx + 1) by omega,
      append_getD_right, g2.2, h2_1, h2_p2]; rfl
  have g3 := faLayer3_get x a3 off0 K 0 K idx hidx
  simp only [Nat.zero_add] at g3
  have h4_nx : a4.getD (off0 + 9 * K + idx) false = !((va || vb) && !(va && vb)) := by
    rw [show a4 = a3 ++ m3 from rfl, show off0 + 9 * K + idx = a3.length + idx by omega,
      append_getD_right, g3, h3_0]
  have h4_x : a4.getD (off0 + 7 * K + 2 * idx) false = ((va || vb) && !(va && vb)) := by
    rw [append_getD_left a3 m3 false (by omega)]; exact h3_0
  have h4_nc : a4.getD (off0 + 5 * idx + 4) false = !vc := by
    rw [show a4 = a3 ++ m3 from rfl, append_getD_left a3 m3 false (by omega),
      show a3 = a2 ++ m2 from rfl, append_getD_left a2 m2 false (by omega),
      show a2 = a1 ++ m1 from rfl, append_getD_left a1 m1 false (by omega)]
    exact h1_4
  have h4_c : a4.getD c false = vc := by
    rw [show a4 = a3 ++ m3 from rfl, append_getD_left a3 m3 false (by omega),
      show a3 = a2 ++ m2 from rfl, append_getD_left a2 m2 false (by omega),
      show a2 = a1 ++ m1 from rfl, append_getD_left a1 m1 false (by omega),
      show a1 = a0 ++ m0 from rfl, append_getD_left a0 m0 false (by omega)]
  have g4 := faLayer4_get x a4 off0 K 0 ts idx hidx
  simp only [Nat.zero_add, hts_idx] at g4
  have h5_0 : a5.getD (off0 + 10 * K + 2 * idx) false =
      (((va || vb) && !(va && vb)) && !vc) := by
    rw [show a5 = a4 ++ m4 from rfl, show off0 + 10 * K + 2 * idx = a4.length + 2 * idx by omega,
      append_getD_right, g4.1, h4_x, h4_nc]
  have h5_1 : a5.getD (off0 + 10 * K + 2 * idx + 1) false =
      (!((va || vb) && !(va && vb)) && vc) := by
    rw [show a5 = a4 ++ m4 from rfl,
      show off0 + 10 * K + 2 * idx + 1 = a4.length + (2 * idx + 1) by omega,
      append_getD_right, g4.2, h4_nx, h4_c]
  have g5 := faLayer5_get x a5 off0 K 0 K idx hidx
  simp only [Nat.zero_add] at g5
  rw [hout]
  constructor
  · rw [faSumWire, show a6 = a5 ++ m5 from rfl, show off0 + 12 * K + idx = a5.length + idx by omega,
      append_getD_right, g5, h5_0, h5_1]
    simp only [faSum, va, vb, vc]
    cases a0.getD a false <;> cases a0.getD b false <;> cases a0.getD c false <;> rfl
  · rw [faCarryWire, append_getD_left a5 m5 false (by omega),
      append_getD_left a4 m4 false (by omega), append_getD_left a3 m3 false (by omega)]
    exact h3_1

/-! ### Parallel Pairwise Tree Reduction (`AC^k ⊆ NC^(k+1)`) -/

private def pairStepGates {n : ℕ} (isOr : Bool) (base : ℕ) : List ℕ → List (LayerGate n) × List ℕ
  | [] => ([], [])
  | [a] => ([], [a])
  | a :: b :: rest =>
    let g := if isOr then LayerGate.or [a, b] else LayerGate.and [a, b]
    let p := pairStepGates isOr (base + 1) rest
    (g :: p.1, base :: p.2)

private theorem pairStepGates_lens {n : ℕ} (isOr : Bool) (base : ℕ) (ws : List ℕ) :
    (pairStepGates (n := n) isOr base ws).1.length ≤ ws.length ∧
    (pairStepGates (n := n) isOr base ws).2.length = (ws.length + 1) / 2 := by
  match ws with
  | [] => simp [pairStepGates]
  | [a] => simp [pairStepGates]
  | a :: b :: rest =>
    simp only [pairStepGates, List.length_cons]
    have ⟨h1, h2⟩ := pairStepGates_lens (n := n) isOr (base + 1) rest
    exact ⟨by omega, by omega⟩

private theorem pairStepGates_wf {n : ℕ} (isOr : Bool) (base lim : ℕ) (ws : List ℕ)
    (hws : ∀ w ∈ ws, w < lim) :
    (∀ g ∈ (pairStepGates (n := n) isOr base ws).1,
      g.refsLt lim = true ∧ g.isBoundedFanIn2 = true ∧ g.isAC = true) ∧
    (∀ w ∈ (pairStepGates (n := n) isOr base ws).2,
      w < lim ∨ (base ≤ w ∧ w < base + (pairStepGates (n := n) isOr base ws).1.length)) := by
  match ws with
  | [] => simp [pairStepGates]
  | [a] =>
    simp only [pairStepGates, List.not_mem_nil, false_implies, implies_true, true_and,
      List.mem_singleton]
    intro w hw; subst hw; exact Or.inl (hws w (by simp))
  | a :: b :: rest =>
    have ⟨hg, hw⟩ := pairStepGates_wf (n := n) isOr (base + 1) lim rest
      (fun w hw => hws w (by simp [hw]))
    simp only [pairStepGates, List.length_cons, List.mem_cons]
    constructor
    · rintro g (rfl | htl)
      · have ha : a < lim := hws a (by simp)
        have hb : b < lim := hws b (by simp)
        cases isOr <;> simp [LayerGate.refsLt, LayerGate.isBoundedFanIn2, LayerGate.isAC, ha, hb]
      · exact hg g htl
    · rintro w (rfl | htl)
      · exact Or.inr ⟨le_rfl, by omega⟩
      · rcases hw w htl with hlt | ⟨hlo, hhi⟩
        · exact Or.inl hlt
        · exact Or.inr ⟨by omega, by omega⟩

private theorem pairStepGates_eval_gen {n : ℕ} (x : Fin n → Bool) (acc full : List Bool)
    (isOr : Bool) (base : ℕ) (ws : List ℕ)
    (hkeep : ∀ w ∈ ws, full.getD w false = acc.getD w false)
    (hemit : ∀ j (hj : j < (pairStepGates (n := n) isOr base ws).1.length),
      full.getD (base + j) false = ((pairStepGates (n := n) isOr base ws).1[j]).eval x acc) :
    (if isOr then (pairStepGates (n := n) isOr base ws).2.any (fun w => full.getD w false)
     else (pairStepGates (n := n) isOr base ws).2.all (fun w => full.getD w false)) =
    (if isOr then ws.any (fun w => acc.getD w false)
     else ws.all (fun w => acc.getD w false)) := by
  match ws with
  | [] => simp [pairStepGates]
  | [a] =>
    have ha := hkeep a (by simp)
    cases isOr <;> simp only [pairStepGates, List.any_cons, List.any_nil, List.all_cons,
      List.all_nil, Bool.false_eq_true, ↓reduceIte, Bool.or_false, Bool.and_true, ha]
  | a :: b :: rest =>
    have h0 := hemit 0 (by simp [pairStepGates])
    simp only [pairStepGates, Nat.add_zero, List.getElem_cons_zero] at h0
    have hrest := pairStepGates_eval_gen x acc full isOr (base + 1) rest
      (fun w hw => hkeep w (by simp [hw]))
      (fun j hj => by
        have := hemit (j + 1) (by simp [pairStepGates]; omega)
        simp only [pairStepGates, List.getElem_cons_succ] at this
        rwa [show base + (j + 1) = base + 1 + j by omega] at this)
    have ha := hkeep a (by simp)
    have hb := hkeep b (by simp)
    cases isOr <;>
      simp only [pairStepGates, Bool.false_eq_true, ↓reduceIte, LayerGate.eval,
        List.all_cons, List.any_cons] at h0 hrest ⊢ <;>
      rw [h0, hrest] <;> simp [Bool.and_assoc, Bool.or_assoc]

private def halfIter : ℕ → ℕ → ℕ
  | 0, k => k
  | r + 1, k => halfIter r ((k + 1) / 2)

private theorem halfIter_le_one (r k : ℕ) (h : k ≤ 2 ^ r) : halfIter r k ≤ 1 := by
  induction r generalizing k with
  | zero => simpa [halfIter] using h
  | succ r ih =>
    apply ih
    have : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
    omega

private def acInitState {n : ℕ} (wmap : List ℕ) : LayerGate n → Bool × List ℕ × Option (LayerGate n)
  | .const b => (false, [], some (.const b))
  | .input i => (false, [], some (.input i))
  | .not w => (false, [], some (.not (wmap.getD w 0)))
  | .and ws => (false, ws.map (fun w => wmap.getD w 0), none)
  | .or ws => (true, ws.map (fun w => wmap.getD w 0), none)
  | .thr _ _ => (false, [], some (.const false))

private def acStateTarget {n : ℕ} (x : Fin n → Bool) (acc : List Bool) :
    Bool × List ℕ × Option (LayerGate n) → Bool
  | (_, _, some g) => g.eval x acc
  | (isOr, ws, none) =>
    if isOr then ws.any (fun w => acc.getD w false) else ws.all (fun w => acc.getD w false)

private def acStateOK {n : ℕ} (lim maxLen : ℕ) : Bool × List ℕ × Option (LayerGate n) → Prop
  | (_, ws, some g) => ws = [] ∧ g.refsLt lim = true ∧ g.isBoundedFanIn2 = true ∧ g.isAC = true
  | (_, ws, none) => (∀ w ∈ ws, w < lim) ∧ ws.length ≤ maxLen

private def acReduceOnce {n : ℕ} (base : ℕ) :
    List (Bool × List ℕ × Option (LayerGate n)) →
    List (LayerGate n) × List (Bool × List ℕ × Option (LayerGate n))
  | [] => ([], [])
  | (isOr, ws, some g) :: rest =>
    let p := acReduceOnce base rest
    (p.1, (isOr, ws, some g) :: p.2)
  | (isOr, ws, none) :: rest =>
    let step := pairStepGates (n := n) isOr base ws
    let p := acReduceOnce (base + step.1.length) rest
    (step.1 ++ p.1, (isOr, step.2, none) :: p.2)

private theorem refsLt_mono {n : ℕ} {lim₁ lim₂ : ℕ} (hle : lim₁ ≤ lim₂) (g : LayerGate n)
    (h : g.refsLt lim₁ = true) : g.refsLt lim₂ = true := by
  cases g with
  | const _ | input _ => rfl
  | not w => simp only [LayerGate.refsLt, decide_eq_true_eq] at h ⊢; omega
  | and ws | or ws | thr ws _ =>
    simp only [LayerGate.refsLt, List.all_eq_true, decide_eq_true_eq] at h ⊢
    exact fun w hw => lt_of_lt_of_le (h w hw) hle

theorem LayerGate.eval_congr_prefix {n : ℕ} (x : Fin n → Bool) (g : LayerGate n)
    {acc full : List Bool} {lim : ℕ}
    (hkeep : ∀ w, w < lim → full.getD w false = acc.getD w false)
    (href : g.refsLt lim = true) :
    g.eval x full = g.eval x acc := by
  cases g with
  | const _ | input _ => rfl
  | not w =>
    simp only [LayerGate.refsLt, decide_eq_true_eq] at href
    simp only [LayerGate.eval, hkeep w href]
  | and ws =>
    simp only [LayerGate.refsLt, List.all_eq_true, decide_eq_true_eq] at href
    simp only [LayerGate.eval]
    exact listAll_congr (fun w hw => hkeep w (href w hw))
  | or ws =>
    simp only [LayerGate.refsLt, List.all_eq_true, decide_eq_true_eq] at href
    simp only [LayerGate.eval]
    exact listAny_congr (fun w hw => hkeep w (href w hw))
  | thr ws k =>
    simp only [LayerGate.refsLt, List.all_eq_true, decide_eq_true_eq] at href
    simp only [LayerGate.eval]
    congr 1
    exact congrArg (k ≤ ·) (congrArg List.sum (List.map_congr_left (fun w hw => by
      rw [hkeep w (href w hw)])))

private theorem acReduceOnce_spec {n : ℕ} (x : Fin n → Bool) (acc : List Bool)
    (base maxLen : ℕ) (st : List (Bool × List ℕ × Option (LayerGate n)))
    (hbase : base ≥ acc.length)
    (hok : ∀ s ∈ st, acStateOK acc.length maxLen s) :
    let res := acReduceOnce base st
    res.1.length ≤ (st.map (fun s => s.2.1.length)).sum ∧
    res.2.length = st.length ∧
    (∀ g ∈ res.1, g.refsLt acc.length = true ∧ g.isBoundedFanIn2 = true ∧ g.isAC = true) ∧
    (∀ s ∈ res.2, acStateOK (base + res.1.length) ((maxLen + 1) / 2) s) ∧
    (∀ (full : List Bool),
      (∀ w, w < acc.length → full.getD w false = acc.getD w false) →
      (∀ j (hj : j < res.1.length), full.getD (base + j) false = res.1[j].eval x acc) →
      res.2.map (acStateTarget x full) = st.map (acStateTarget x acc)) := by
  induction st generalizing base with
  | nil => simp [acReduceOnce]
  | cons s rest ih =>
    rcases s with ⟨isOr, ws, og⟩
    have hs := hok (isOr, ws, og) (by simp)
    cases og with
    | some g =>
      have ⟨hl1, hl2, hwf1, hok2, hev⟩ := ih base (by omega) (fun s' hs' => hok s' (by simp [hs']))
      simp only [acReduceOnce, List.map_cons, List.sum_cons, List.length_cons]
      refine ⟨by omega, by omega, hwf1, ?_, ?_⟩
      · intro s' hs'
        rcases List.mem_cons.mp hs' with rfl | htl
        · exact ⟨hs.1, refsLt_mono (by omega) g hs.2.1, hs.2.2.1, hs.2.2.2⟩
        · exact hok2 s' htl
      · intro full hkeep hemit
        exact congrArg₂ List.cons
          (LayerGate.eval_congr_prefix x g hkeep hs.2.1)
          (hev full hkeep hemit)
    | none =>
      set step := pairStepGates (n := n) isOr base ws
      have ⟨hs1, hs2⟩ := pairStepGates_lens (n := n) isOr base ws
      have ⟨hwfg, hwfw⟩ := pairStepGates_wf (n := n) isOr base acc.length ws hs.1
      have ⟨hl1, hl2, hwf1, hok2, hev⟩ :=
        ih (base + step.1.length) (by omega) (fun s' hs' => hok s' (by simp [hs']))
      change step.1.length ≤ ws.length at hs1
      change step.2.length = (ws.length + 1) / 2 at hs2
      change ∀ w ∈ step.2, w < acc.length ∨ (base ≤ w ∧ w < base + step.1.length) at hwfw
      simp only [acReduceOnce, List.map_cons, List.sum_cons, List.length_cons, List.length_append]
      change (step.1.length + (acReduceOnce (base + step.1.length) rest).1.length ≤
          ws.length + (rest.map (fun s => s.2.1.length)).sum) ∧
        ((acReduceOnce (base + step.1.length) rest).2.length + 1 = rest.length + 1) ∧ _
      refine ⟨by omega, by omega, ?_, ?_, ?_⟩
      · intro g hg
        rcases List.mem_append.mp hg with h1 | h2
        · exact hwfg g h1
        · exact hwf1 g h2
      · intro s' hs'
        rcases List.mem_cons.mp hs' with rfl | htl
        · refine ⟨fun w hw => ?_, ?_⟩
          · show w < base + (step.1.length + (acReduceOnce (base + step.1.length) rest).1.length)
            rcases hwfw w hw with hlt | ⟨_, hhi⟩ <;> omega
          · have hws_le : ws.length ≤ maxLen := hs.2
            change step.2.length ≤ (maxLen + 1) / 2
            omega
        · have hs' := hok2 s' htl
          rcases s' with ⟨isOr', ws', og'⟩
          cases og' with
          | none => exact ⟨fun w hw => lt_of_lt_of_le (hs'.1 w hw) (by
              show base + step.1.length + (acReduceOnce (base + step.1.length) rest).1.length ≤
                base + (step.1.length + (acReduceOnce (base + step.1.length) rest).1.length)
              omega), hs'.2⟩
          | some g' => exact ⟨hs'.1, refsLt_mono (by
              show base + step.1.length + (acReduceOnce (base + step.1.length) rest).1.length ≤
                base + (step.1.length + (acReduceOnce (base + step.1.length) rest).1.length)
              omega) g' hs'.2.1, hs'.2.2.1, hs'.2.2.2⟩
      · intro full hkeep hemit
        refine congrArg₂ List.cons ?_ ?_
        · exact pairStepGates_eval_gen x acc full isOr base ws
            (fun w hw => hkeep w (hs.1 w hw))
            (fun j hj => by
              have h := hemit j (lt_of_lt_of_le hj (Nat.le_add_right _ _))
              rw [List.getElem_append_left hj] at h; exact h)
        · refine hev full hkeep (fun j hj => ?_)
          have h := hemit (step.1.length + j) (Nat.add_lt_add_left hj _)
          rw [List.getElem_append_right (Nat.le_add_right _ _)] at h
          have heq : step.1.length + j - step.1.length = j := Nat.add_sub_cancel_left _ _
          simpa [heq, Nat.add_assoc] using h

private def acFinalize {n : ℕ} : List (Bool × List ℕ × Option (LayerGate n)) → List (LayerGate n)
  | [] => []
  | (_, _, some g) :: rest => g :: acFinalize rest
  | (false, [], none) :: rest => .const true :: acFinalize rest
  | (true, [], none) :: rest => .const false :: acFinalize rest
  | (false, w :: _, none) :: rest => .and [w, w] :: acFinalize rest
  | (true, w :: _, none) :: rest => .or [w, w] :: acFinalize rest

private theorem acFinalize_spec {n : ℕ} (x : Fin n → Bool) (acc : List Bool)
    (st : List (Bool × List ℕ × Option (LayerGate n)))
    (hok : ∀ s ∈ st, acStateOK acc.length 1 s) :
    (acFinalize st).length = st.length ∧
    (acFinalize st).all (LayerGate.refsLt acc.length) = true ∧
    (acFinalize st).all LayerGate.isBoundedFanIn2 = true ∧
    (acFinalize st).all LayerGate.isAC = true ∧
    (acFinalize st).map (LayerGate.eval x acc) = st.map (acStateTarget x acc) := by
  induction st with
  | nil => simp [acFinalize]
  | cons s rest ih =>
    rcases s with ⟨isOr, ws, og⟩
    have hs := hok (isOr, ws, og) (by simp)
    have ⟨hl, hr, hb, ha, he⟩ := ih (fun s' hs' => hok s' (by simp [hs']))
    cases og with
    | some g =>
      simp [acFinalize, acStateTarget, hl, hr, hb, ha, he, hs.2.1, hs.2.2.1, hs.2.2.2]
    | none =>
      cases ws with
      | nil =>
        cases isOr <;> simp [acFinalize, acStateTarget, LayerGate.refsLt,
          LayerGate.isBoundedFanIn2, LayerGate.isAC, LayerGate.eval, hl, hr, hb, ha, he]
      | cons w ws' =>
        have hw' : ws' = [] := List.eq_nil_of_length_eq_zero (by
          have hlen := hs.2; simp only [List.length_cons] at hlen; omega)
        subst hw'
        have hwlt : w < acc.length := hs.1 w (by simp)
        cases isOr <;> simp [acFinalize, acStateTarget, LayerGate.refsLt,
          LayerGate.isBoundedFanIn2, LayerGate.isAC, LayerGate.eval, hwlt, hl, hr, hb, ha, he]

private def acReduceIter {n : ℕ} (offset : ℕ) :
    ℕ → List (Bool × List ℕ × Option (LayerGate n)) →
    List (List (LayerGate n)) × List (Bool × List ℕ × Option (LayerGate n))
  | 0, st => ([], st)
  | r + 1, st =>
    let step := acReduceOnce offset st
    let p := acReduceIter (offset + step.1.length) r step.2
    (step.1 :: p.1, p.2)

private theorem acReduceIter_spec {n : ℕ} (x : Fin n → Bool) (acc : List Bool)
    (r maxLen : ℕ) (st : List (Bool × List ℕ × Option (LayerGate n)))
    (hok : ∀ s ∈ st, acStateOK acc.length maxLen s) :
    let res := acReduceIter acc.length r st
    res.1.length = r ∧
    layersSize res.1 ≤ r * (st.length * maxLen) ∧
    layersWF acc.length res.1 = true ∧
    res.1.all (fun l => l.all LayerGate.isBoundedFanIn2) = true ∧
    res.1.all (fun l => l.all LayerGate.isAC) = true ∧
    res.2.length = st.length ∧
    (∀ s ∈ res.2, acStateOK (acc.length + layersSize res.1) (halfIter r maxLen) s) ∧
    res.2.map (acStateTarget x (evalLayersAux x acc res.1)) = st.map (acStateTarget x acc) := by
  induction r generalizing acc maxLen st with
  | zero =>
    exact ⟨rfl, by simp [acReduceIter, layersSize], rfl, rfl, rfl, rfl, hok, rfl⟩
  | succ r ih =>
    have ⟨hl1, hl2, hwf1, hok2, hev⟩ := acReduceOnce_spec x acc acc.length maxLen st le_rfl hok
    set step := acReduceOnce acc.length st
    set acc1 := acc ++ step.1.map (LayerGate.eval x acc)
    have hacc1 : acc1.length = acc.length + step.1.length := by simp [acc1]
    have hok2' : ∀ s ∈ step.2, acStateOK acc1.length ((maxLen + 1) / 2) s := by
      rw [hacc1]; exact hok2
    have ⟨hdep, hsz, hwfR, hbR, haR, hsl, hokR, hevR⟩ :=
      ih acc1 ((maxLen + 1) / 2) step.2 hok2'
    have hsum_le : (st.map (fun s => s.2.1.length)).sum ≤ st.length * maxLen := by
      have : ∀ (sts : List (Bool × List ℕ × Option (LayerGate n))),
          (∀ s ∈ sts, s.2.1.length ≤ maxLen) →
          (sts.map (fun s => s.2.1.length)).sum ≤ sts.length * maxLen := by
        intro sts hsts
        induction sts with
        | nil => simp
        | cons s tl ihtl =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have h1 := hsts s (by simp)
          have h2 := ihtl (fun s' hs' => hsts s' (by simp [hs']))
          nlinarith
      apply this st
      intro s hs
      have h := hok s hs
      rcases s with ⟨isOr, ws, og⟩
      cases og with
      | none => exact h.2
      | some _ => simp [h.1]
    have hhalf_le : (maxLen + 1) / 2 ≤ maxLen ∨ maxLen = 0 := by omega
    have hsz_step : layersSize (acReduceIter acc1.length r step.2).1 ≤
        r * (st.length * maxLen) := by
      rw [hl2] at hsz
      refine hsz.trans (Nat.mul_le_mul_left r (Nat.mul_le_mul_left st.length ?_))
      rcases hhalf_le with h | rfl
      · exact h
      · simp
    have hkeep : ∀ w, w < acc.length → acc1.getD w false = acc.getD w false :=
      fun w hw => append_getD_left acc _ false hw
    have hemit : ∀ j (hj : j < step.1.length), acc1.getD (acc.length + j) false = step.1[j].eval x acc :=
      fun j hj => evalLayersAux_single_getD x acc step.1 j hj
    have hstep_ev := hev acc1 hkeep hemit
    simp only [acReduceIter, evalLayersAux, layersSize, List.map_cons, List.sum_cons,
      List.length_cons, layersWF, List.all_cons, Bool.and_eq_true, halfIter]
    rw [← hacc1]
    change ((acReduceIter acc1.length r step.2).1.length + 1 = r + 1) ∧
      (step.1.length + layersSize (acReduceIter acc1.length r step.2).1 ≤ (r + 1) * (st.length * maxLen)) ∧ _
    refine ⟨by omega, ?_, ⟨by simpa [List.all_eq_true] using fun g hg => (hwf1 g hg).1, hwfR⟩,
      ⟨by simpa [List.all_eq_true] using fun g hg => (hwf1 g hg).2.1, hbR⟩,
      ⟨by simpa [List.all_eq_true] using fun g hg => (hwf1 g hg).2.2, haR⟩,
      by change (acReduceIter acc1.length r step.2).2.length = st.length; omega, ?_, ?_⟩
    · nlinarith
    · intro s hs
      have h := hokR s hs
      rw [hacc1, Nat.add_assoc] at h
      simpa only [layersSize, step, ← hacc1] using h
    · rw [hevR, hstep_ev]

private def compileACLayers {n : ℕ} (r : ℕ) (offset : ℕ) (wmap : List ℕ) :
    List (List (LayerGate n)) → List (List (LayerGate n)) × List ℕ
  | [] => ([], wmap)
  | layer :: rest =>
    let st := layer.map (acInitState wmap)
    let iter := acReduceIter offset r st
    let off1 := offset + layersSize iter.1
    let fin := acFinalize iter.2
    let newWires := (List.range fin.length).map (off1 + ·)
    let p := compileACLayers r (off1 + fin.length) (wmap ++ newWires) rest
    (iter.1 ++ [fin] ++ p.1, p.2)

private theorem acInitState_ok {n : ℕ} (oldLim newLim M : ℕ) (wmap : List ℕ) (g : LayerGate n)
    (href : g.refsLt oldLim = true) (hac : g.isAC = true) (hfan : g.fanIn ≤ M)
    (hmap : ∀ w, w < oldLim → wmap.getD w 0 < newLim) :
    acStateOK newLim M (acInitState wmap g) ∧
    (∀ (x : Fin n → Bool) (oldAcc newAcc : List Bool),
      oldAcc.length = oldLim → newAcc.length = newLim →
      (∀ w, w < oldLim → newAcc.getD (wmap.getD w 0) false = oldAcc.getD w false) →
      acStateTarget x newAcc (acInitState wmap g) = g.eval x oldAcc) := by
  cases g with
  | const b => simp [acInitState, acStateOK, acStateTarget, LayerGate.refsLt,
      LayerGate.isBoundedFanIn2, LayerGate.isAC, LayerGate.eval]
  | input i => simp [acInitState, acStateOK, acStateTarget, LayerGate.refsLt,
      LayerGate.isBoundedFanIn2, LayerGate.isAC, LayerGate.eval]
  | not w =>
    simp only [LayerGate.refsLt, decide_eq_true_eq] at href
    refine ⟨⟨rfl, ?_, rfl, rfl⟩, ?_⟩
    · simp only [LayerGate.refsLt, decide_eq_true_eq]
      exact hmap w href
    · intro x oldAcc newAcc _ _ hsim
      simp only [acInitState, acStateTarget, LayerGate.eval]
      rw [hsim w href]
  | and ws =>
    simp only [LayerGate.refsLt, List.all_eq_true, decide_eq_true_eq] at href
    simp only [LayerGate.fanIn] at hfan
    refine ⟨⟨fun _ hw => by rcases List.mem_map.mp hw with ⟨w, hwm, rfl⟩; exact hmap w (href w hwm),
      by simpa using hfan⟩, ?_⟩
    intro x oldAcc newAcc _ _ hsim
    simp only [acInitState, acStateTarget, Bool.false_eq_true, ↓reduceIte, LayerGate.eval, List.all_map]
    exact listAll_congr (fun w hw => hsim w (href w hw))
  | or ws =>
    simp only [LayerGate.refsLt, List.all_eq_true, decide_eq_true_eq] at href
    simp only [LayerGate.fanIn] at hfan
    refine ⟨⟨fun _ hw => by rcases List.mem_map.mp hw with ⟨w, hwm, rfl⟩; exact hmap w (href w hwm),
      by simpa using hfan⟩, ?_⟩
    intro x oldAcc newAcc _ _ hsim
    simp only [acInitState, acStateTarget, ↓reduceIte, LayerGate.eval, List.any_map]
    exact listAny_congr (fun w hw => hsim w (href w hw))
  | thr _ _ => simp [LayerGate.isAC] at hac

private theorem compileACLayers_spec {n : ℕ} (x : Fin n → Bool) (r M : ℕ)
    (hM : M ≤ 2 ^ r) (oldAcc newAcc : List Bool) (wmap : List ℕ)
    (ls : List (List (LayerGate n)))
    (hwf : layersWF oldAcc.length ls = true)
    (hac : ls.all (fun l => l.all LayerGate.isAC) = true)
    (hfan : layersMaxFanIn ls ≤ M)
    (hlen : wmap.length = oldAcc.length)
    (hmap : ∀ w, w < oldAcc.length → wmap.getD w 0 < newAcc.length)
    (hsim : ∀ w, w < oldAcc.length → newAcc.getD (wmap.getD w 0) false = oldAcc.getD w false) :
    let res := compileACLayers r newAcc.length wmap ls
    let newFinal := evalLayersAux x newAcc res.1
    let oldFinal := evalLayersAux x oldAcc ls
    res.1.length = (r + 1) * ls.length ∧
    layersSize res.1 ≤ layersSize ls * (r * M + 1) ∧
    layersWF newAcc.length res.1 = true ∧
    res.1.all (fun l => l.all LayerGate.isBoundedFanIn2) = true ∧
    res.1.all (fun l => l.all LayerGate.isAC) = true ∧
    res.2.length = oldFinal.length ∧
    (∀ w, w < oldFinal.length → res.2.getD w 0 < newFinal.length) ∧
    (∀ w, w < oldFinal.length → newFinal.getD (res.2.getD w 0) false = oldFinal.getD w false) := by
  induction ls generalizing oldAcc newAcc wmap with
  | nil =>
    exact ⟨rfl, by simp [compileACLayers, layersSize], rfl, rfl, rfl, hlen, hmap, hsim⟩
  | cons layer rest ih =>
    simp only [layersWF, Bool.and_eq_true, List.all_eq_true] at hwf
    simp only [List.all_cons, Bool.and_eq_true, List.all_eq_true] at hac
    have hfan_head : layerMaxFanIn layer ≤ M :=
      (layerMaxFanIn_le_layersMaxFanIn (by simp)).trans hfan
    have hfan_rest : layersMaxFanIn rest ≤ M := by
      simp only [layersMaxFanIn, List.map_cons, List.foldr_cons] at hfan
      exact (le_max_right _ _).trans hfan
    set st := layer.map (acInitState wmap)
    have hst_ok : ∀ s ∈ st, acStateOK newAcc.length M s := by
      intro s hs
      rcases List.mem_map.mp hs with ⟨g, hg, rfl⟩
      exact (acInitState_ok oldAcc.length newAcc.length M wmap g
        (hwf.1 g hg) (hac.1 g hg) ((fanIn_le_layerMaxFanIn hg).trans hfan_head) hmap).1
    have hst_ev : st.map (acStateTarget x newAcc) = layer.map (LayerGate.eval x oldAcc) := by
      simp only [st, List.map_map]
      apply List.map_congr_left
      intro g hg
      exact (acInitState_ok oldAcc.length newAcc.length M wmap g
        (hwf.1 g hg) (hac.1 g hg) ((fanIn_le_layerMaxFanIn hg).trans hfan_head) hmap).2
        x oldAcc newAcc rfl rfl hsim
    have ⟨hdep1, hsz1, hwf1, hb1, ha1, hsl1, hok1, hev1⟩ :=
      acReduceIter_spec x newAcc r M st hst_ok
    set iter := acReduceIter newAcc.length r st
    set acc1 := evalLayersAux x newAcc iter.1
    have hacc1_len : acc1.length = newAcc.length + layersSize iter.1 := evalLayersAux_length _ _ _
    have hok1' : ∀ s ∈ iter.2, acStateOK acc1.length 1 s := by
      intro s hs
      have h := hok1 s hs
      rw [← hacc1_len] at h
      have hle : halfIter r M ≤ 1 := halfIter_le_one r M hM
      rcases s with ⟨isOr, ws, og⟩
      cases og with
      | some _ => exact h
      | none => exact ⟨h.1, h.2.trans hle⟩
    have ⟨hfin_len, hfin_wf, hfin_b, hfin_a, hfin_ev⟩ := acFinalize_spec x acc1 iter.2 hok1'
    set fin := acFinalize iter.2
    have hfin_len' : fin.length = layer.length := by simp [fin, hfin_len, hsl1, st]
    set acc2 := acc1 ++ fin.map (LayerGate.eval x acc1)
    set old1 := oldAcc ++ layer.map (LayerGate.eval x oldAcc)
    have hacc2_len : acc2.length = acc1.length + fin.length := by simp [acc2]
    have hold1_len : old1.length = oldAcc.length + layer.length := by simp [old1]
    set newWires := (List.range fin.length).map (acc1.length + ·)
    have hmap2 : ∀ w, w < old1.length → (wmap ++ newWires).getD w 0 < acc2.length := by
      intro w hw
      by_cases h : w < oldAcc.length
      · rw [append_getD_left wmap newWires 0 (by omega)]
        exact lt_of_lt_of_le (hmap w h) (by omega)
      · have hj : w - oldAcc.length < fin.length := by omega
        have heq : (wmap ++ newWires).getD w 0 = acc1.length + (w - oldAcc.length) := by
          have hw_eq : w = wmap.length + (w - oldAcc.length) := by omega
          conv_lhs => rw [hw_eq]
          rw [append_getD_right wmap newWires 0 (w - oldAcc.length)]
          simp [newWires, hj]
        omega
    have hsim2 : ∀ w, w < old1.length →
        acc2.getD ((wmap ++ newWires).getD w 0) false = old1.getD w false := by
      intro w hw
      by_cases h : w < oldAcc.length
      · rw [append_getD_left wmap newWires 0 (by omega)]
        rw [append_getD_left acc1 _ false (by
          have := hmap w h; omega)]
        rw [evalLayersAux_getD_lt x newAcc iter.1 (hmap w h), hsim w h,
          append_getD_left oldAcc _ false h]
      · have hj : w - oldAcc.length < fin.length := by omega
        have hjl : w - oldAcc.length < layer.length := by omega
        have heq : (wmap ++ newWires).getD w 0 = acc1.length + (w - oldAcc.length) := by
          have hw_eq : w = wmap.length + (w - oldAcc.length) := by omega
          conv_lhs => rw [hw_eq]
          rw [append_getD_right wmap newWires 0 (w - oldAcc.length)]
          simp [newWires, hj]
        rw [heq, append_getD_right acc1 _ false (w - oldAcc.length)]
        conv_rhs => rw [show w = oldAcc.length + (w - oldAcc.length) by omega]
        rw [append_getD_right oldAcc _ false (w - oldAcc.length)]
        have heval_eq : fin.map (LayerGate.eval x acc1) = layer.map (LayerGate.eval x oldAcc) := by
          rw [hfin_ev, hev1, hst_ev]
        rw [heval_eq]
    have hwf_rest : layersWF old1.length rest = true := by simpa [hold1_len] using hwf.2
    have hrec := ih old1 acc2 (wmap ++ newWires) hwf_rest
      (by simpa [List.all_eq_true] using hac.2) hfan_rest
      (by simp [hlen, newWires, hfin_len', hold1_len]) hmap2 hsim2
    have hres_eq : compileACLayers r newAcc.length wmap (layer :: rest) =
        (iter.1 ++ [fin] ++ (compileACLayers r acc2.length (wmap ++ newWires) rest).1,
         (compileACLayers r acc2.length (wmap ++ newWires) rest).2) := by
      simp only [compileACLayers, st, iter, fin, newWires, hacc1_len, hacc2_len]
    rw [hres_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, hrec.2.2.2.2.2.1, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil, hdep1, hrec.1]
      ring
    · have hsz1' : layersSize iter.1 ≤ layer.length * (r * M) := by
        simpa [st, mul_comm, mul_left_comm, mul_assoc] using hsz1
      have hfin_sz : fin.length = layer.length := hfin_len'
      simp only [layersSize, List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, add_zero] at hsz1' hrec ⊢
      nlinarith
    · rw [layersWF_append, layersWF_append]
      simp only [Bool.and_eq_true, hwf1, true_and]
      have hfin_wf' : layersWF (newAcc.length + layersSize iter.1) [fin] = true := by
        simpa [layersWF, ← hacc1_len] using hfin_wf
      have hrec_wf' : layersWF (newAcc.length + layersSize (iter.1 ++ [fin]))
          (compileACLayers r acc2.length (wmap ++ newWires) rest).1 = true := by
        have hlen_eq : newAcc.length + layersSize (iter.1 ++ [fin]) = acc2.length := by
          simp [layersSize, hacc2_len, hacc1_len, Nat.add_assoc]
        rw [hlen_eq]; exact hrec.2.2.1
      exact ⟨hfin_wf', hrec_wf'⟩
    · simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_eq_true, Bool.and_true]
      exact ⟨⟨hb1, hfin_b⟩, hrec.2.2.2.1⟩
    · simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_eq_true, Bool.and_true]
      exact ⟨⟨ha1, hfin_a⟩, hrec.2.2.2.2.1⟩
    · intro w hw
      have h := hrec.2.2.2.2.2.2.1 w (by simpa [evalLayersAux] using hw)
      simpa [evalLayersAux_append, evalLayersAux, acc1, acc2] using h
    · intro w hw
      have h := hrec.2.2.2.2.2.2.2 w (by simpa [evalLayersAux] using hw)
      simpa [evalLayersAux_append, evalLayersAux, acc1, acc2, old1] using h

/-- **Theorem (`[PROVED]`):** `AC^k ⊆ NC^(k+1)` via parallel pairwise binary tree reduction. -/
theorem inAC_subset_inNC_succ {k : ℕ} {F : LangFamily} (h : InAC k F) : InNC (k + 1) F := by
  obtain ⟨p, c, hf⟩ := h
  let q : Polynomial ℕ := p * (Polynomial.X + p + 1) * (Polynomial.X + p + 1) + p
  obtain ⟨clog_c, hclog⟩ := clog_poly_le (Polynomial.X + p)
  refine ⟨q, 4 * c * (clog_c + 1) + 1, fun n => ?_⟩
  obtain ⟨C0, hac0, hsz0, hdep0, hev0⟩ := hf n
  let C := C0.dedup
  have hac : C.isAC = true := by
    simp only [LayeredCircuit.isAC, C, LayeredCircuit.dedup, List.all_eq_true] at hac0 ⊢
    intro l' hl' g' hg'
    rcases List.mem_map.mp hl' with ⟨l, hl, rfl⟩
    rcases List.mem_map.mp hg' with ⟨g, hg, rfl⟩
    simpa [LayerGate.dedup_isAC] using hac0 l hl g hg
  have hsz : C.size ≤ p.eval n := by simpa [C, C0.dedup_size] using hsz0
  have hdep : C.depth ≤ c * (Nat.clog 2 (n + 1)) ^ k + c := by
    simpa [C, C0.dedup_depth] using hdep0
  have hMle : C.maxFanIn ≤ (Polynomial.X + p).eval n := by
    have := C0.dedup_maxFanIn_le hac0
    simp only [Polynomial.eval_add, Polynomial.eval_X]
    exact this.trans (by omega)
  let M := C.maxFanIn
  let r := Nat.clog 2 (M + 1)
  let wmap0 := List.range n
  let res := compileACLayers r n wmap0 C.layers
  have hspec : ∀ x : Fin n → Bool,
      res.1.length = (r + 1) * C.layers.length ∧
      layersSize res.1 ≤ C.size * (r * M + 1) ∧
      layersWF n res.1 = true ∧
      res.1.all (fun l => l.all LayerGate.isBoundedFanIn2) = true ∧
      res.1.all (fun l => l.all LayerGate.isAC) = true ∧
      res.2.length = n + C.size ∧
      (∀ w, w < n + C.size → res.2.getD w 0 < n + layersSize res.1) ∧
      (evalLayersAux x (List.ofFn x) res.1).getD (res.2.getD C.out 0) false = C.eval x := by
    intro x
    have hs := compileACLayers_spec x r M
      ((Nat.le_succ M).trans (Nat.le_pow_clog (by norm_num) (M + 1)))
      (List.ofFn x) (List.ofFn x) wmap0 C.layers
      (by simpa using C.wf) hac le_rfl (by simp [wmap0])
      (fun w hw => by simp [wmap0, by simpa using hw])
      (fun w hw => by simp [wmap0, by simpa using hw])
    simp only [List.length_ofFn] at hs
    have hlen_old : (evalLayersAux x (List.ofFn x) C.layers).length = n + C.size := by
      simp [evalLayersAux_length, LayeredCircuit.size]
    have hlen_new : (evalLayersAux x (List.ofFn x) res.1).length = n + layersSize res.1 := by
      simp [evalLayersAux_length]
    refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1,
      by rw [← hlen_old]; exact hs.2.2.2.2.2.1,
      fun w hw => by rw [← hlen_new]; exact hs.2.2.2.2.2.2.1 w (by rw [hlen_old]; exact hw),
      by have := hs.2.2.2.2.2.2.2 C.out (by rw [hlen_old]; exact C.out_lt)
         simpa [LayeredCircuit.eval, LayeredCircuit.evalValues] using this⟩
  let x0 : Fin n → Bool := fun _ => false
  have h0 := hspec x0
  let C' : LayeredCircuit n :=
    { layers := res.1
      out := res.2.getD C.out 0
      wf := h0.2.2.1
      out_lt := h0.2.2.2.2.2.2.1 C.out C.out_lt }
  refine ⟨C', h0.2.2.2.1, h0.2.2.2.2.1, ?_, ?_, fun x => ?_⟩
  · have hr_le : r ≤ M + 1 :=
      (Nat.clog_le_iff_le_pow (by norm_num)).mpr (le_of_lt Nat.lt_two_pow_self)
    have hM_le : M ≤ n + p.eval n := by simpa [Polynomial.eval_add, Polynomial.eval_X] using hMle
    have hfac : r * M + 1 ≤ (n + p.eval n + 1) * (n + p.eval n + 1) := by nlinarith
    calc C'.size ≤ C.size * (r * M + 1) := h0.2.1
      _ ≤ p.eval n * ((n + p.eval n + 1) * (n + p.eval n + 1)) := Nat.mul_le_mul hsz hfac
      _ ≤ q.eval n := by
          simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
            Polynomial.eval_one]; nlinarith
  · have hr_bound : r + 1 ≤ (clog_c + 1) * Nat.clog 2 (n + 1) + (clog_c + 1) := by
      have h1 : r ≤ Nat.clog 2 ((Polynomial.X + p).eval n + 1) :=
        Nat.clog_mono_right 2 (by omega)
      have h2 := hclog n
      nlinarith
    have hL_dep : C'.depth = (r + 1) * C.depth := h0.1
    rw [hL_dep]
    set L := Nat.clog 2 (n + 1)
    by_cases hL : L = 0
    · have hk0 : 0 ^ k ≤ 1 := by cases k <;> simp
      have hdep1 : C.depth ≤ 2 * c := by rw [hL] at hdep; nlinarith
      have hr1 : r + 1 ≤ clog_c + 1 := by rw [hL] at hr_bound; nlinarith
      calc (r + 1) * C.depth
          ≤ (clog_c + 1) * (2 * c) := Nat.mul_le_mul hr1 hdep1
        _ ≤ 4 * c * (clog_c + 1) + 1 := by nlinarith
        _ ≤ (4 * c * (clog_c + 1) + 1) * L ^ (k + 1) + (4 * c * (clog_c + 1) + 1) := by
            simp [hL]
    · have hL1 : 1 ≤ L := by omega
      have hLk : 1 ≤ L ^ k := Nat.one_le_pow k L hL1
      have hdep' : C.depth ≤ 2 * c * L ^ k := by nlinarith
      have hr' : r + 1 ≤ 2 * (clog_c + 1) * L := by nlinarith
      calc (r + 1) * C.depth
          ≤ (2 * (clog_c + 1) * L) * (2 * c * L ^ k) := Nat.mul_le_mul hr' hdep'
        _ = 4 * c * (clog_c + 1) * L ^ (k + 1) := by rw [pow_succ]; ring
        _ ≤ (4 * c * (clog_c + 1) + 1) * L ^ (k + 1) + (4 * c * (clog_c + 1) + 1) :=
            (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (Nat.le_add_right _ _)
  · exact (hspec x).2.2.2.2.2.2.2.trans ((C0.dedup_eval x).trans (hev0 x))

/-! ### Parallel Threshold Compilation (`TC^k ⊆ NC^(k+1)`) via Carry-Save Adder Tree -/

/-- Little-endian binary value of a list of Booleans. -/
def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: rest => (if b then 1 else 0) + 2 * bitsToNat rest

/-- Little-endian `B`-bit binary representation of a natural number `v`. -/
def natToBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | B + 1, v => decide (v % 2 = 1) :: natToBits B (v / 2)

theorem bitsToNat_natToBits (B v : ℕ) (hv : v < 2 ^ B) :
    bitsToNat (natToBits B v) = v := by
  induction B generalizing v with
  | zero => simp at hv; simp [natToBits, bitsToNat, hv]
  | succ B ih =>
    simp only [natToBits, bitsToNat]
    have hdiv : v / 2 < 2 ^ B := by rw [pow_succ] at hv; omega
    rw [ih (v / 2) hdiv]
    by_cases hmod : v % 2 = 1 <;> simp [hmod] <;> omega

theorem bitsToNat_lt_pow (bs : List Bool) : bitsToNat bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [bitsToNat]
  | cons b rest ih =>
    simp only [bitsToNat, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

/-- Value of a list of wires evaluated in `acc`. -/
def wiresVal (acc : List Bool) (ws : List ℕ) : ℕ :=
  bitsToNat (ws.map (fun w => acc.getD w false))

/-- Constant `B`-bit wire vector encoding `v` using shared `zWire = false`, `oWire = true`. -/
def constBitWires (zWire oWire : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | B + 1, v => (if v % 2 = 1 then oWire else zWire) :: constBitWires zWire oWire B (v / 2)

theorem wiresVal_constBitWires (acc : List Bool) (zWire oWire B v : ℕ)
    (hz : acc.getD zWire false = false) (ho : acc.getD oWire false = true)
    (hv : v < 2 ^ B) :
    wiresVal acc (constBitWires zWire oWire B v) = v := by
  unfold wiresVal
  have hmap : ∀ B' v', v' < 2 ^ B' →
      (constBitWires zWire oWire B' v').map (fun w => acc.getD w false) = natToBits B' v' := by
    intro B'
    induction B' with
    | zero => intro _ _; rfl
    | succ B' ih =>
      intro v' hv'
      have hdiv : v' / 2 < 2 ^ B' := by rw [pow_succ] at hv'; omega
      simp only [constBitWires, natToBits, List.map_cons, ih (v' / 2) hdiv]
      congr 1
      by_cases h : v' % 2 = 1
      · simp only [h, ↓reduceIte, decide_true, ho]
      · simp only [h, ↓reduceIte, decide_false, hz]
  rw [hmap B v hv, bitsToNat_natToBits B v hv]

theorem constBitWires_length (zWire oWire B v : ℕ) :
    (constBitWires zWire oWire B v).length = B := by
  induction B generalizing v with
  | zero => rfl
  | succ B ih => simp [constBitWires, ih]

theorem constBitWires_lt (zWire oWire lim B v : ℕ) (hz : zWire < lim) (ho : oWire < lim) :
    ∀ w ∈ constBitWires zWire oWire B v, w < lim := by
  induction B generalizing v with
  | zero => simp [constBitWires]
  | succ B ih =>
    intro w hw
    simp only [constBitWires, List.mem_cons] at hw
    rcases hw with rfl | htl
    · split_ifs <;> assumption
    · exact ih (v / 2) w htl

/-- One-bit-to-`B`-bit embedding of a single wire `w`. -/
def bitAsNum (zWire B w : ℕ) : List ℕ :=
  w :: List.replicate (B - 1) zWire

theorem wiresVal_bitAsNum (acc : List Bool) (zWire B w : ℕ) (_hB : 1 ≤ B)
    (hz : acc.getD zWire false = false) :
    wiresVal acc (bitAsNum zWire B w) = if acc.getD w false then 1 else 0 := by
  have hzero : ∀ k, bitsToNat (List.replicate k false) = 0 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, bitsToNat, ih]
  unfold wiresVal bitAsNum
  simp only [List.map_cons, List.map_replicate, hz, bitsToNat, hzero, mul_zero, add_zero]

/-- Collect triples of bit-wires for a 3-to-2 carry-save step on three `B`-bit numbers. -/
def csaTriples : List ℕ → List ℕ → List ℕ → List (ℕ × ℕ × ℕ)
  | a :: as, b :: bs, c :: cs => (a, b, c) :: csaTriples as bs cs
  | _, _, _ => []

theorem csaTriples_length (u v w : List ℕ) (B : ℕ)
    (hu : u.length = B) (hv : v.length = B) (hw : w.length = B) :
    (csaTriples u v w).length = B := by
  induction B generalizing u v w with
  | zero =>
    cases u <;> cases v <;> cases w <;> simp_all [csaTriples]
  | succ B ih =>
    cases u with
    | nil => simp at hu
    | cons a as =>
      cases v with
      | nil => simp at hv
      | cons b bs =>
        cases w with
        | nil => simp at hw
        | cons c cs =>
          simp only [csaTriples, List.length_cons]
          exact congrArg (· + 1) (ih as bs cs (by simpa using hu) (by simpa using hv) (by simpa using hw))

theorem csaTriples_lt (lim : ℕ) (u v w : List ℕ)
    (hu : ∀ x ∈ u, x < lim) (hv : ∀ x ∈ v, x < lim) (hw : ∀ x ∈ w, x < lim) :
    ∀ t ∈ csaTriples u v w, t.1 < lim ∧ t.2.1 < lim ∧ t.2.2 < lim := by
  induction u generalizing v w with
  | nil => simp [csaTriples]
  | cons a as ih =>
    cases v with
    | nil => simp [csaTriples]
    | cons b bs =>
      cases w with
      | nil => simp [csaTriples]
      | cons c cs =>
        intro t ht
        simp only [csaTriples, List.mem_cons] at ht
        rcases ht with rfl | htl
        · exact ⟨hu a (by simp), hv b (by simp), hw c (by simp)⟩
        · exact ih bs cs (fun x hx => hu x (by simp [hx]))
            (fun x hx => hv x (by simp [hx])) (fun x hx => hw x (by simp [hx])) t htl

/-- Sum and shifted-carry output wires of a 3-to-2 CSA step starting at FA index `idx0`. -/
def csaOutPair (off0 K zWire B idx0 : ℕ) : List ℕ × List ℕ :=
  let s := (List.range B).map (fun j => faSumWire off0 K (idx0 + j))
  let c := zWire :: (List.range (B - 1)).map (fun j => faCarryWire off0 K (idx0 + j))
  (s, c)

private theorem csa_arith_gen (B : ℕ) (u v w s c : List Bool) (cin : Bool)
    (hu : u.length = B) (hv : v.length = B) (hw : w.length = B)
    (hs_len : s.length = B) (hc_len : c.length = B)
    (hs : ∀ j, j < B → s.getD j false = faSum (u.getD j false) (v.getD j false) (w.getD j false))
    (hc0 : 0 < B → c.getD 0 false = cin)
    (hcs : ∀ j, j + 1 < B → c.getD (j + 1) false = faCarry (u.getD j false) (v.getD j false) (w.getD j false)) :
    bitsToNat s + bitsToNat c +
      2 ^ B * (if 0 < B then
        if faCarry (u.getD (B - 1) false) (v.getD (B - 1) false) (w.getD (B - 1) false) then 1 else 0
      else 0) =
    bitsToNat u + bitsToNat v + bitsToNat w + (if 0 < B then (if cin then 1 else 0) else 0) := by
  induction B generalizing u v w s c cin with
  | zero =>
    cases u <;> cases v <;> cases w <;> cases s <;> cases c <;> simp_all [bitsToNat]
  | succ B ih =>
    cases u with | nil => simp at hu | cons ub ur =>
    cases v with | nil => simp at hv | cons vb vr =>
    cases w with | nil => simp at hw | cons wb wr =>
    cases s with | nil => simp at hs_len | cons sb sr =>
    cases c with | nil => simp at hc_len | cons cb cr =>
    have hsb : sb = faSum ub vb wb := by simpa using hs 0 (by omega)
    have hcb : cb = cin := by simpa using hc0 (by omega)
    have hfa := fa_nat_eq ub vb wb
    cases B with
    | zero =>
      cases ur <;> cases vr <;> cases wr <;> cases sr <;> cases cr <;> try (simp at hu hv hw hs_len hc_len)
      simp only [bitsToNat, hsb, hcb]
      simp only [show 0 < 0 + 1 by omega, ↓reduceIte, Nat.add_sub_cancel, List.getD_cons_zero]
      omega
    | succ B' =>
      have hcin' : cr.getD 0 false = faCarry ub vb wb := by
        simpa [List.getD_cons_succ] using hcs 0 (by omega)
      have hrec := ih ur vr wr sr cr (faCarry ub vb wb)
        (by simpa using hu) (by simpa using hv) (by simpa using hw)
        (by simpa using hs_len) (by simpa using hc_len)
        (fun j hj => by simpa [List.getD_cons_succ] using hs (j + 1) (by omega))
        (fun _ => hcin')
        (fun j hj => by simpa [List.getD_cons_succ] using hcs (j + 1) (by omega))
      simp only [Nat.add_pos_iff_pos_or_pos, Nat.zero_lt_one, or_true, ↓reduceIte,
        Nat.add_sub_cancel, List.getD_cons_succ] at hrec ⊢
      set cry := if faCarry (ur.getD B' false) (vr.getD B' false) (wr.getD B' false) then 1 else 0
      have hp2 : 2 ^ (B' + 1 + 1) * cry = 2 * (2 ^ (B' + 1) * cry) := by ring
      simp only [bitsToNat, hsb, hcb]
      rw [hp2]
      omega

/-- Exact no-overflow 3-to-2 CSA identity: if `val u + val v + val w < 2 ^ B`, then
`val s + val c = val u + val v + val w` with `val s < 2 ^ B` and `val c < 2 ^ B`. -/
theorem csa_no_overflow (u v w : List Bool) (s c : List Bool) (B : ℕ)
    (hu : u.length = B) (hv : v.length = B) (hw : w.length = B)
    (hs_len : s.length = B) (hc_len : c.length = B)
    (hs : ∀ j (hj : j < B),
      s[j]'(by omega) = faSum (u.getD j false) (v.getD j false) (w.getD j false))
    (hc0 : ∀ (h0 : 0 < B), c[0]'(by omega) = false)
    (hcs : ∀ j (hj : j + 1 < B),
      c[j + 1]'(by omega) = faCarry (u.getD j false) (v.getD j false) (w.getD j false))
    (hsum : bitsToNat u + bitsToNat v + bitsToNat w < 2 ^ B) :
    bitsToNat s + bitsToNat c = bitsToNat u + bitsToNat v + bitsToNat w := by
  have h := csa_arith_gen B u v w s c false hu hv hw hs_len hc_len
    (fun j hj => by
      have hjs : j < s.length := by rw [hs_len]; exact hj
      rw [List.getD_eq_getElem s false hjs]; exact hs j hj)
    (fun h0 => by
      have h0c : 0 < c.length := by rw [hc_len]; exact h0
      rw [List.getD_eq_getElem c false h0c]; exact hc0 h0)
    (fun j hj => by
      have hjc : j + 1 < c.length := by rw [hc_len]; exact hj
      rw [List.getD_eq_getElem c false hjc]; exact hcs j hj)
  by_cases hB : B = 0
  · subst hB
    cases u <;> cases v <;> cases w <;> cases s <;> cases c <;>
      first | rfl | (simp at hu hv hw hs_len hc_len)
  · have hpos : 0 < B := Nat.pos_of_ne_zero hB
    simp only [hpos, ↓reduceIte, Bool.false_eq_true, add_zero] at h
    cases hcry : faCarry (u.getD (B - 1) false) (v.getD (B - 1) false) (w.getD (B - 1) false) with
    | false =>
      rw [hcry] at h
      simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] at h
      exact h
    | true =>
      exfalso
      have hge : 2 ^ B ≤ bitsToNat u + bitsToNat v + bitsToNat w := by
        have : ∀ (k : ℕ) (u' v' w' : List Bool),
            u'.length = k + 1 → v'.length = k + 1 → w'.length = k + 1 →
            faCarry (u'.getD k false) (v'.getD k false) (w'.getD k false) = true →
            2 ^ (k + 1) ≤ bitsToNat u' + bitsToNat v' + bitsToNat w' := by
          intro k
          induction k with
          | zero =>
            intro u' v' w' hu' hv' hw' hc'
            cases u' with | nil => simp at hu' | cons a as =>
            cases v' with | nil => simp at hv' | cons b bs =>
            cases w' with | nil => simp at hw' | cons c cs =>
            simp only [List.length_cons, Nat.add_right_cancel_iff, List.length_eq_zero_iff] at hu' hv' hw'
            subst hu'; subst hv'; subst hw'
            simp [faCarry, bitsToNat] at hc' ⊢
            cases a <;> cases b <;> cases c <;> simp_all
          | succ k ih =>
            intro u' v' w' hu' hv' hw' hc'
            cases u' with | nil => simp at hu' | cons a as =>
            cases v' with | nil => simp at hv' | cons b bs =>
            cases w' with | nil => simp at hw' | cons c cs =>
            have hrec := ih as bs cs (by simpa using hu') (by simpa using hv') (by simpa using hw')
              (by simpa [List.getD_cons_succ] using hc')
            simp only [bitsToNat, pow_succ] at hrec ⊢
            omega
        have hB' : B = (B - 1) + 1 := by omega
        have htmp := this (B - 1) u v w (by omega) (by omega) (by omega) hcry
        rwa [← hB'] at htmp
      omega

/-- Collect triples for one parallel 3-to-2 CSA reduction step across a list of `B`-bit numbers. -/
def csaRegTriples : List (List ℕ) → List (ℕ × ℕ × ℕ)
  | u :: v :: w :: rest => csaTriples u v w ++ csaRegTriples rest
  | _ => []

/-- Update a list of `B`-bit registers after `emitFAs off0 triples` starting at FA index `idx`. -/
def csaRegUpdate (off0 K zWire B : ℕ) (idx : ℕ) : List (List ℕ) → List (List ℕ)
  | _ :: _ :: _ :: rest =>
    let p := csaOutPair off0 K zWire B idx
    p.1 :: p.2 :: csaRegUpdate off0 K zWire B (idx + B) rest
  | regs => regs

private theorem csaRegTriples_len (B : ℕ) (regs : List (List ℕ))
    (hB : ∀ u ∈ regs, u.length = B) :
    (csaRegTriples regs).length = (regs.length / 3) * B := by
  induction regs using csaRegTriples.induct with
  | case1 u v w rest ih =>
    simp only [csaRegTriples, List.length_append, List.length_cons]
    have h1 := csaTriples_length u v w B (hB u (by simp)) (hB v (by simp)) (hB w (by simp))
    have h2 := ih (fun r hr => hB r (by simp [hr]))
    rw [h1, h2]
    have : (rest.length + 1 + 1 + 1) / 3 = rest.length / 3 + 1 := by omega
    rw [this]; ring
  | case2 regs hnot =>
    simp only [csaRegTriples, List.length_nil]
    have hlt : regs.length < 3 := by
      cases regs with
      | nil => simp
      | cons a tl =>
        cases tl with
        | nil => simp
        | cons b tl' =>
          cases tl' with
          | nil => simp
          | cons c tl'' => exact False.elim (hnot a b c tl'' rfl)
    simp [Nat.div_eq_of_lt hlt]

private theorem csaRegUpdate_len (off0 K zWire B idx : ℕ) (regs : List (List ℕ)) :
    (csaRegUpdate off0 K zWire B idx regs).length =
      2 * (regs.length / 3) + regs.length % 3 := by
  induction regs using csaRegTriples.induct generalizing idx with
  | case1 _ _ _ rest ih =>
    simp only [csaRegUpdate, List.length_cons, ih]
    omega
  | case2 regs hnot =>
    have hlt : regs.length < 3 := by
      cases regs with
      | nil => simp
      | cons a tl =>
        cases tl with
        | nil => simp
        | cons b tl' =>
          cases tl' with
          | nil => simp
          | cons c tl'' => exact False.elim (hnot a b c tl'' rfl)
    have hEq : csaRegUpdate off0 K zWire B idx regs = regs := by
      cases regs with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b tl' =>
          cases tl' with
          | nil => rfl
          | cons c tl'' => exact False.elim (hnot a b c tl'' rfl)
    rw [hEq, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
    omega

private theorem csaStep_len_shrink (r : ℕ) (hr : 3 ≤ r) :
    3 * (2 * (r / 3) + r % 3 - 2) ≤ 2 * (r - 2) := by omega

private def csaIterLen : ℕ → ℕ → ℕ
  | 0, r => r
  | t + 1, r => csaIterLen t (2 * (r / 3) + r % 3)

private theorem csaIterLen_le_two (t r : ℕ) (h : (r - 2) * 2 ^ t < 3 ^ t) :
    csaIterLen t r ≤ 2 := by
  induction t generalizing r with
  | zero => simp [csaIterLen] at h ⊢; omega
  | succ t ih =>
    simp only [csaIterLen]
    by_cases hr : r ≤ 2
    · apply ih
      have : 2 * (r / 3) + r % 3 = r := by omega
      rw [this, Nat.sub_eq_zero_of_le hr, zero_mul]
      exact Nat.pos_of_ne_zero (by positivity)
    · apply ih
      have hsub : 3 * (2 * (r / 3) + r % 3 - 2) ≤ 2 * (r - 2) := csaStep_len_shrink r (by omega)
      have hmul : 3 * ((2 * (r / 3) + r % 3 - 2) * 2 ^ t) < 3 * 3 ^ t := by
        calc 3 * ((2 * (r / 3) + r % 3 - 2) * 2 ^ t)
            = (3 * (2 * (r / 3) + r % 3 - 2)) * 2 ^ t := by ring
          _ ≤ (2 * (r - 2)) * 2 ^ t := Nat.mul_le_mul_right _ hsub
          _ = (r - 2) * 2 ^ (t + 1) := by ring
          _ < 3 ^ (t + 1) := h
          _ = 3 * 3 ^ t := by ring
      omega

private theorem csa_rounds_sufficient (M : ℕ) :
    csaIterLen (2 * Nat.clog 2 (M + 1)) M ≤ 2 := by
  apply csaIterLen_le_two
  set k := Nat.clog 2 (M + 1)
  have hM : M < 2 ^ k := by
    have hle := Nat.le_pow_clog (b := 2) (by norm_num) (M + 1)
    change M + 1 ≤ 2 ^ k at hle
    omega
  calc (M - 2) * 2 ^ (2 * k)
      ≤ M * 2 ^ (2 * k) := Nat.mul_le_mul_right _ (Nat.sub_le M 2)
    _ < 2 ^ k * 2 ^ (2 * k) := Nat.mul_lt_mul_of_pos_right hM (by positivity)
    _ = 2 ^ k * 4 ^ k := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    _ = 8 ^ k := by rw [← mul_pow]; norm_num
    _ ≤ 9 ^ k := Nat.pow_le_pow_left (by norm_num) k
    _ = 3 ^ (2 * k) := by rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_mul]

/-- Exact sum of a list of `B`-bit wire vectors evaluated in `acc`. -/
def regsSum (acc : List Bool) (regs : List (List ℕ)) : ℕ :=
  (regs.map (wiresVal acc)).sum

private theorem csaRegTriples_lt (lim : ℕ) (regs : List (List ℕ))
    (h : ∀ u ∈ regs, ∀ w ∈ u, w < lim) :
    ∀ t ∈ csaRegTriples regs, t.1 < lim ∧ t.2.1 < lim ∧ t.2.2 < lim := by
  induction regs using csaRegTriples.induct with
  | case1 u v w rest ih =>
    intro t ht
    simp only [csaRegTriples, List.mem_append] at ht
    rcases ht with h1 | h2
    · exact csaTriples_lt lim u v w (h u (by simp)) (h v (by simp)) (h w (by simp)) t h1
    · exact ih (fun r hr => h r (by simp [hr])) t h2
  | case2 _ _ => simp [csaRegTriples]

private theorem csaTriples_getElem (u v w : List ℕ) (B j : ℕ)
    (hu : u.length = B) (hv : v.length = B) (hw : w.length = B) (hj : j < B) :
    (csaTriples u v w)[j]'(by rw [csaTriples_length u v w B hu hv hw]; exact hj) =
      (u[j]'(by omega), v[j]'(by omega), w[j]'(by omega)) := by
  induction B generalizing u v w j with
  | zero => omega
  | succ B ih =>
    cases u with | nil => simp at hu | cons a as =>
    cases v with | nil => simp at hv | cons b bs =>
    cases w with | nil => simp at hw | cons c cs =>
    cases j with
    | zero => rfl
    | succ j =>
      exact ih as bs cs j (by simpa using hu) (by simpa using hv) (by simpa using hw) (by omega)

private theorem csaRegUpdate_spec {n : ℕ} (_x : Fin n → Bool) (acc full : List Bool)
    (off0 K zWire B idx0 _M : ℕ) (regs : List (List ℕ))
    (hz : full.getD zWire false = false)
    (hz_lt : zWire < off0 + 13 * K)
    (hBpos : 1 ≤ B)
    (hBlen : ∀ u ∈ regs, u.length = B)
    (hkeep : ∀ w ∈ regs.flatten, full.getD w false = acc.getD w false)
    (hwlt : ∀ u ∈ regs, ∀ w ∈ u, w < off0 + 13 * K)
    (hsum : regsSum acc regs < 2 ^ B)
    (hidx_bound : idx0 + (csaRegTriples regs).length ≤ K)
    (hfa : ∀ j (hj : j < (csaRegTriples regs).length),
      let (a, b, c) := (csaRegTriples regs)[j]
      full.getD (faSumWire off0 K (idx0 + j)) false =
        faSum (acc.getD a false) (acc.getD b false) (acc.getD c false) ∧
      full.getD (faCarryWire off0 K (idx0 + j)) false =
        faCarry (acc.getD a false) (acc.getD b false) (acc.getD c false)) :
    let regs' := csaRegUpdate off0 K zWire B idx0 regs
    (∀ u ∈ regs', u.length = B) ∧
    (∀ u ∈ regs', ∀ w ∈ u, w < off0 + 13 * K) ∧
    regsSum full regs' = regsSum acc regs := by
  induction regs using csaRegTriples.induct generalizing idx0 with
  | case1 u v w rest ih =>
    have hu_len : u.length = B := hBlen u (by simp)
    have hv_len : v.length = B := hBlen v (by simp)
    have hw_len : w.length = B := hBlen w (by simp)
    have htl_len : (csaTriples u v w).length = B := csaTriples_length u v w B hu_len hv_len hw_len
    have hB_le_K : idx0 + B ≤ K := by
      simp only [csaRegTriples, List.length_append, htl_len] at hidx_bound; omega
    have hsum_split : wiresVal acc u + wiresVal acc v + wiresVal acc w < 2 ^ B := by
      simp only [regsSum, List.map_cons, List.sum_cons] at hsum; omega
    have hrest_sum : regsSum acc rest < 2 ^ B := by
      simp only [regsSum, List.map_cons, List.sum_cons] at hsum ⊢; omega
    have hrec := ih (idx0 + B)
      (fun r hr => hBlen r (by simp [hr]))
      (fun w' hw' => hkeep w' (by
        rcases List.mem_flatten.mp hw' with ⟨r, hr, hwr⟩
        exact List.mem_flatten.mpr ⟨r, by simp [hr], hwr⟩))
      (fun r hr => hwlt r (by simp [hr]))
      hrest_sum
      (by simp only [csaRegTriples, List.length_append, htl_len] at hidx_bound; omega)
      (fun j hj => by
        have h1 := hfa (B + j) (by simp only [csaRegTriples, List.length_append, htl_len]; omega)
        have heq_idx : (csaRegTriples (u :: v :: w :: rest))[B + j]'(by
            simp only [csaRegTriples, List.length_append, htl_len]; omega) =
            (csaRegTriples rest)[j] := by
          simp only [csaRegTriples]
          rw [List.getElem_append_right (by omega)]
          congr 1; omega
        rw [heq_idx] at h1
        simpa [show idx0 + (B + j) = idx0 + B + j by omega] using h1)
    set sW := (csaOutPair off0 K zWire B idx0).1
    set cW := (csaOutPair off0 K zWire B idx0).2
    have hsW_len : sW.length = B := by simp [sW, csaOutPair]
    have hcW_len : cW.length = B := by simp [cW, csaOutPair]; omega
    have hsW_lt : ∀ w' ∈ sW, w' < off0 + 13 * K := by
      intro w' hw'
      simp only [sW, csaOutPair, List.mem_map, List.mem_range] at hw'
      rcases hw' with ⟨j, hj, rfl⟩
      simp only [faSumWire]; omega
    have hcW_lt : ∀ w' ∈ cW, w' < off0 + 13 * K := by
      intro w' hw'
      simp only [cW, csaOutPair, List.mem_cons, List.mem_map, List.mem_range] at hw'
      rcases hw' with rfl | ⟨j, hj, rfl⟩
      · exact hz_lt
      · simp only [faCarryWire]; omega
    have hcsa_eq : wiresVal full sW + wiresVal full cW =
        wiresVal acc u + wiresVal acc v + wiresVal acc w := by
      unfold wiresVal
      exact csa_no_overflow (u.map (fun w' => acc.getD w' false))
        (v.map (fun w' => acc.getD w' false)) (w.map (fun w' => acc.getD w' false))
        (sW.map (fun w' => full.getD w' false)) (cW.map (fun w' => full.getD w' false)) B
        (by simp [hu_len]) (by simp [hv_len]) (by simp [hw_len])
        (by simp [hsW_len]) (by simp [hcW_len])
        (fun j hj => by
          have hfa_j := hfa j (by simp only [csaRegTriples, List.length_append, htl_len]; omega)
          have heq_j : (csaRegTriples (u :: v :: w :: rest))[j]'(by
              simp only [csaRegTriples, List.length_append, htl_len]; omega) =
              (u[j]'(by omega), v[j]'(by omega), w[j]'(by omega)) := by
            simp only [csaRegTriples]
            rw [List.getElem_append_left (by omega)]
            exact csaTriples_getElem u v w B j hu_len hv_len hw_len hj
          rw [heq_j] at hfa_j
          simp only [List.getElem_map, sW, csaOutPair, List.getElem_range]
          simpa [List.getD_eq_getElem, hu_len, hv_len, hw_len, hj] using hfa_j.1)
        (fun _ => by
          simp only [cW, csaOutPair, List.map_cons, List.getElem_cons_zero]
          exact hz)
        (fun j hj => by
          have hfa_j := hfa j (by simp only [csaRegTriples, List.length_append, htl_len]; omega)
          have heq_j : (csaRegTriples (u :: v :: w :: rest))[j]'(by
              simp only [csaRegTriples, List.length_append, htl_len]; omega) =
              (u[j]'(by omega), v[j]'(by omega), w[j]'(by omega)) := by
            simp only [csaRegTriples]
            rw [List.getElem_append_left (by omega)]
            exact csaTriples_getElem u v w B j hu_len hv_len hw_len (by omega)
          rw [heq_j] at hfa_j
          simp only [cW, csaOutPair, List.map_cons, List.getElem_cons_succ, List.getElem_map,
            List.getElem_range]
          simpa [List.getD_eq_getElem, hu_len, hv_len, hw_len, show j < B by omega] using hfa_j.2)
        hsum_split
    simp only [csaRegUpdate, List.mem_cons]
    refine ⟨?_, ?_, ?_⟩
    · intro r hr
      rcases hr with rfl | rfl | htl
      · exact hsW_len
      · exact hcW_len
      · exact hrec.1 r htl
    · intro r hr
      rcases hr with rfl | rfl | htl
      · exact hsW_lt
      · exact hcW_lt
      · exact hrec.2.1 r htl
    · simp only [regsSum, List.map_cons, List.sum_cons] at hrec ⊢
      change wiresVal full sW + (wiresVal full cW + _) = _
      have := hrec.2.2
      omega
  | case2 regs hnot =>
    have hEq : csaRegUpdate off0 K zWire B idx0 regs = regs := by
      cases regs with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b tl' =>
          cases tl' with
          | nil => rfl
          | cons c tl'' => exact False.elim (hnot a b c tl'' rfl)
    rw [hEq]
    refine ⟨hBlen, hwlt, ?_⟩
    simp only [regsSum]
    congr 1
    apply List.map_congr_left
    intro u hu
    unfold wiresVal; congr 1
    apply List.map_congr_left
    intro w hw
    exact hkeep w (List.mem_flatten.mpr ⟨u, hu, hw⟩)

/-- State of one gate during parallel `TC → NC` compilation. -/
private inductive TCState (n : ℕ) where
  | ready (g : LayerGate n)
  | thr (regs : List (List ℕ)) (thresh : ℕ) (origLen : ℕ)

private def tcInitState {n : ℕ} (zWire B : ℕ) (wmap : List ℕ) : LayerGate n → TCState n
  | .const b => .ready (.const b)
  | .input i => .ready (.input i)
  | .not w => .ready (.not (wmap.getD w 0))
  | .and ws => .thr (ws.map (fun w => bitAsNum zWire B (wmap.getD w 0))) ws.length ws.length
  | .or ws => .thr (ws.map (fun w => bitAsNum zWire B (wmap.getD w 0))) 1 ws.length
  | .thr ws k => .thr (ws.map (fun w => bitAsNum zWire B (wmap.getD w 0))) k ws.length

private def tcStateValid {n : ℕ} (lim B maxR M : ℕ) : TCState n → Prop
  | .ready g => g.refsLt lim = true ∧ g.isBoundedFanIn2 = true ∧ g.isAC = true
  | .thr regs _ origLen =>
    origLen ≤ M ∧ regs.length ≤ maxR ∧
    (∀ u ∈ regs, u.length = B ∧ ∀ w ∈ u, w < lim)

private def tcStateTarget {n : ℕ} (x : Fin n → Bool) (acc : List Bool) : TCState n → Bool
  | .ready g => g.eval x acc
  | .thr regs k _ => decide (k ≤ regsSum acc regs)

private def tcCollectCSATriples {n : ℕ} : List (TCState n) → List (ℕ × ℕ × ℕ)
  | [] => []
  | .ready _ :: rest => tcCollectCSATriples rest
  | .thr regs _ _ :: rest => csaRegTriples regs ++ tcCollectCSATriples rest

private def tcUpdateCSA {n : ℕ} (off0 K zWire B idx0 : ℕ) : List (TCState n) → List (TCState n)
  | [] => []
  | .ready g :: rest => .ready g :: tcUpdateCSA off0 K zWire B idx0 rest
  | .thr regs k orig :: rest =>
    let ts := csaRegTriples regs
    .thr (csaRegUpdate off0 K zWire B idx0 regs) k orig ::
      tcUpdateCSA off0 K zWire B (idx0 + ts.length) rest

private def tcCSAStep {n : ℕ} (off0 zWire B : ℕ) (sts : List (TCState n)) :
    List (List (LayerGate n)) × List (TCState n) :=
  let ts := tcCollectCSATriples sts
  (emitFAs off0 ts, tcUpdateCSA off0 ts.length zWire B 0 sts)

private theorem tcCSAStep_triples_le {n : ℕ} (B maxR : ℕ) (sts : List (TCState n))
    (h : ∀ s ∈ sts, match s with
      | .ready _ => True
      | .thr regs _ _ => regs.length ≤ maxR ∧ ∀ u ∈ regs, u.length = B) :
    (tcCollectCSATriples sts).length ≤ sts.length * (maxR * B) := by
  induction sts with
  | nil => simp [tcCollectCSATriples]
  | cons s rest ih =>
    have hrest := ih (fun s' hs' => h s' (by simp [hs']))
    simp only [List.length_cons]
    cases s with
    | ready _ =>
      change (tcCollectCSATriples rest).length ≤ (rest.length + 1) * (maxR * B)
      nlinarith
    | thr regs k orig =>
      have hs := h (.thr regs k orig) (by simp)
      have htl := csaRegTriples_len B regs (fun u hu => hs.2 u hu)
      have hle : (csaRegTriples regs).length ≤ maxR * B := by
        rw [htl]
        exact Nat.mul_le_mul_right B (by have := Nat.div_le_self regs.length 3; omega)
      change (csaRegTriples regs ++ tcCollectCSATriples rest).length ≤ (rest.length + 1) * (maxR * B)
      rw [List.length_append]
      nlinarith

private theorem tcCSAStep_spec {n : ℕ} (x : Fin n → Bool) (acc : List Bool)
    (zWire B maxR M : ℕ) (sts : List (TCState n))
    (hBpos : 1 ≤ B) (hM_lt : M < 2 ^ B)
    (hz : acc.getD zWire false = false) (hz_lt : zWire < acc.length)
    (hvalid : ∀ s ∈ sts, tcStateValid acc.length B maxR M s)
    (hsum : ∀ s ∈ sts, match s with
      | .ready _ => True | .thr regs _ _ => regsSum acc regs ≤ M) :
    let res := tcCSAStep acc.length zWire B sts
    let acc' := evalLayersAux x acc res.1
    res.1.length = 6 ∧
    layersSize res.1 ≤ 13 * (sts.length * (maxR * B)) ∧
    layersWF acc.length res.1 = true ∧
    res.1.all (fun l => l.all LayerGate.isBoundedFanIn2) = true ∧
    res.1.all (fun l => l.all LayerGate.isAC) = true ∧
    res.2.length = sts.length ∧
    acc'.getD zWire false = false ∧
    (∀ s ∈ res.2, tcStateValid acc'.length B (2 * (maxR / 3) + maxR % 3) M s) ∧
    (∀ s ∈ res.2, match s with
      | .ready _ => True | .thr regs _ _ => regsSum acc' regs ≤ M) ∧
    res.2.map (tcStateTarget x acc') = sts.map (tcStateTarget x acc) := by
  set ts := tcCollectCSATriples sts
  set K := ts.length
  set acc' := evalLayersAux x acc (emitFAs acc.length ts)
  have hlen' : acc'.length = acc.length + 13 * K := by
    simp [acc', evalLayersAux_length, emitFAs_size, K]
  have hts_lt : ∀ t ∈ ts, t.1 < acc.length ∧ t.2.1 < acc.length ∧ t.2.2 < acc.length := by
    have : ∀ (ss : List (TCState n)),
        (∀ s ∈ ss, tcStateValid acc.length B maxR M s) →
        ∀ t ∈ tcCollectCSATriples ss, t.1 < acc.length ∧ t.2.1 < acc.length ∧ t.2.2 < acc.length := by
      intro ss hss
      induction ss with
      | nil => simp [tcCollectCSATriples]
      | cons s rest ih =>
        intro t ht
        cases s with
        | ready _ => exact ih (fun s' hs' => hss s' (by simp [hs'])) t ht
        | thr regs k orig =>
          simp only [tcCollectCSATriples, List.mem_append] at ht
          rcases ht with h1 | h2
          · exact csaRegTriples_lt acc.length regs
              (fun u hu => ((hss (.thr regs k orig) (by simp)).2.2 u hu).2) t h1
          · exact ih (fun s' hs' => hss s' (by simp [hs'])) t h2
    exact this sts hvalid
  have ⟨hwf, hb, ha⟩ := emitFAs_wf_bounded (n := n) acc.length ts hts_lt
  have hkeep : ∀ w, w < acc.length → acc'.getD w false = acc.getD w false :=
    fun w hw => evalLayersAux_getD_lt x acc _ hw
  have hz' : acc'.getD zWire false = false := by rw [hkeep zWire hz_lt, hz]
  have hfa : ∀ j (hj : j < K),
      let (a, b, c) := ts[j]
      acc'.getD (faSumWire acc.length K j) false =
        faSum (acc.getD a false) (acc.getD b false) (acc.getD c false) ∧
      acc'.getD (faCarryWire acc.length K j) false =
        faCarry (acc.getD a false) (acc.getD b false) (acc.getD c false) :=
    fun j hj => emitFAs_eval x acc ts hts_lt j hj
  have htri_le : K ≤ sts.length * (maxR * B) :=
    tcCSAStep_triples_le B maxR sts (fun s hs => by
      cases s with
      | ready _ => trivial
      | thr regs _ _ =>
        have hv := hvalid _ hs
        exact ⟨hv.2.1, fun u hu => (hv.2.2 u hu).1⟩)
  have hupd : ∀ (idx0 : ℕ) (ss : List (TCState n)),
      (∀ s ∈ ss, tcStateValid acc.length B maxR M s) →
      (∀ s ∈ ss, match s with | .ready _ => True | .thr regs _ _ => regsSum acc regs ≤ M) →
      idx0 + (tcCollectCSATriples ss).length ≤ K →
      (∀ j (hj : j < (tcCollectCSATriples ss).length),
        let (a, b, c) := (tcCollectCSATriples ss)[j]
        acc'.getD (faSumWire acc.length K (idx0 + j)) false =
          faSum (acc.getD a false) (acc.getD b false) (acc.getD c false) ∧
        acc'.getD (faCarryWire acc.length K (idx0 + j)) false =
          faCarry (acc.getD a false) (acc.getD b false) (acc.getD c false)) →
      let out := tcUpdateCSA acc.length K zWire B idx0 ss
      out.length = ss.length ∧
      (∀ s ∈ out, tcStateValid (acc.length + 13 * K) B (2 * (maxR / 3) + maxR % 3) M s) ∧
      (∀ s ∈ out, match s with | .ready _ => True | .thr regs _ _ => regsSum acc' regs ≤ M) ∧
      out.map (tcStateTarget x acc') = ss.map (tcStateTarget x acc) := by
    intro idx0 ss
    induction ss generalizing idx0 with
    | nil => simp [tcUpdateCSA]
    | cons s rest ih =>
      intro hvs hss hidx hfa_s
      cases s with
      | ready g =>
        have hrec := ih idx0 (fun s' hs' => hvs s' (by simp [hs']))
          (fun s' hs' => hss s' (by simp [hs'])) hidx hfa_s
        have hg := hvs (.ready g) (by simp)
        refine ⟨by simp [tcUpdateCSA, hrec.1], ?_, ?_, ?_⟩
        · intro s' hs'
          simp only [tcUpdateCSA, List.mem_cons] at hs'
          rcases hs' with rfl | htl
          · exact ⟨refsLt_mono (by omega) g hg.1, hg.2.1, hg.2.2⟩
          · exact hrec.2.1 s' htl
        · intro s' hs'
          simp only [tcUpdateCSA, List.mem_cons] at hs'
          rcases hs' with rfl | htl
          · trivial
          · exact hrec.2.2.1 s' htl
        · simp only [tcUpdateCSA, List.map_cons, tcStateTarget]
          exact congrArg₂ List.cons (LayerGate.eval_congr_prefix x g hkeep hg.1) hrec.2.2.2
      | thr regs k orig =>
        have hv := hvs (.thr regs k orig) (by simp)
        have hsm := hss (.thr regs k orig) (by simp)
        have htl_sub : (csaRegTriples regs).length + (tcCollectCSATriples rest).length ≤ K - idx0 := by
          simp only [tcCollectCSATriples, List.length_append] at hidx; omega
        have hreg := csaRegUpdate_spec x acc acc' acc.length K zWire B idx0 M regs
          hz' (by omega) hBpos (fun u hu => (hv.2.2 u hu).1)
          (fun w hw => by
            rcases List.mem_flatten.mp hw with ⟨u, hu, hwu⟩
            exact hkeep w ((hv.2.2 u hu).2 w hwu))
          (fun u hu w hw => lt_of_lt_of_le ((hv.2.2 u hu).2 w hw) (by omega))
          (lt_of_le_of_lt hsm hM_lt)
          (by omega)
          (fun j hj => by
            have h1 := hfa_s j (by simp only [tcCollectCSATriples, List.length_append]; omega)
            have heq_j : (tcCollectCSATriples (TCState.thr regs k orig :: rest))[j]'(by
                simp only [tcCollectCSATriples, List.length_append]; omega) =
                (csaRegTriples regs)[j] := by
              simp only [tcCollectCSATriples]
              exact List.getElem_append_left hj
            rw [heq_j] at h1
            exact h1)
        have hrec := ih (idx0 + (csaRegTriples regs).length)
          (fun s' hs' => hvs s' (by simp [hs']))
          (fun s' hs' => hss s' (by simp [hs']))
          (by simp only [tcCollectCSATriples, List.length_append] at hidx; omega)
          (fun j hj => by
            have h1 := hfa_s ((csaRegTriples regs).length + j)
              (by simp only [tcCollectCSATriples, List.length_append]; omega)
            have heq_j : (tcCollectCSATriples (TCState.thr regs k orig :: rest))[
                (csaRegTriples regs).length + j]'(by
                simp only [tcCollectCSATriples, List.length_append]; omega) =
                (tcCollectCSATriples rest)[j] := by
              simp only [tcCollectCSATriples]
              rw [List.getElem_append_right (by omega)]
              congr 1; omega
            rw [heq_j] at h1
            simpa [Nat.add_assoc] using h1)
        have hlen_shrink : (csaRegUpdate acc.length K zWire B idx0 regs).length ≤
            2 * (maxR / 3) + maxR % 3 := by
          rw [csaRegUpdate_len]
          have := hv.2.1
          omega
        refine ⟨by simp [tcUpdateCSA, hrec.1], ?_, ?_, ?_⟩
        · intro s' hs'
          simp only [tcUpdateCSA, List.mem_cons] at hs'
          rcases hs' with rfl | htl
          · exact ⟨hv.1, hlen_shrink, fun u hu => ⟨hreg.1 u hu, hreg.2.1 u hu⟩⟩
          · exact hrec.2.1 s' htl
        · intro s' hs'
          simp only [tcUpdateCSA, List.mem_cons] at hs'
          rcases hs' with rfl | htl
          · show regsSum acc' _ ≤ M; rw [hreg.2.2]; exact hsm
          · exact hrec.2.2.1 s' htl
        · simp only [tcUpdateCSA, List.map_cons, tcStateTarget, hreg.2.2]
          exact congrArg₂ List.cons rfl hrec.2.2.2
  have hres := hupd 0 sts hvalid hsum (by simp [K, ts]) (by simpa using hfa)
  refine ⟨rfl, by simp [tcCSAStep, emitFAs_size]; exact htri_le, hwf, hb, ha, hres.1, hz',
    by change ∀ s ∈ tcUpdateCSA acc.length K zWire B 0 sts, tcStateValid acc'.length B _ M s
       rw [hlen']; exact hres.2.1, hres.2.2.1, hres.2.2.2⟩

private def tcCSAIter {n : ℕ} (off0 zWire B : ℕ) :
    ℕ → List (TCState n) → List (List (LayerGate n)) × List (TCState n)
  | 0, sts => ([], sts)
  | t + 1, sts =>
    let step := tcCSAStep off0 zWire B sts
    let off1 := off0 + layersSize step.1
    let p := tcCSAIter off1 zWire B t step.2
    (step.1 ++ p.1, p.2)

/-- Parallel 1-bit ripple-carry adder step across a list of `(u, v, accSum, carry)` states. -/
private structure RipState (n : ℕ) where
  u : List ℕ
  v : List ℕ
  out : List ℕ
  carry : ℕ
  k : ℕ
  origLen : ℕ

private def ripStepLayers {n : ℕ} (off0 : ℕ) (rs : List (RipState n)) :
    List (List (LayerGate n)) × List (RipState n) :=
  let ts := rs.map (fun s => (s.u.headD 0, s.v.headD 0, s.carry))
  let K := ts.length
  let upd := rs.zipIdx.map (fun (s, idx) =>
    { s with
      u := s.u.tail
      v := s.v.tail
      out := s.out ++ [faSumWire off0 K idx]
      carry := faCarryWire off0 K idx })
  (emitFAs off0 ts, upd)

private def ripIterLayers {n : ℕ} (off0 : ℕ) :
    ℕ → List (RipState n) → List (List (LayerGate n)) × List (RipState n)
  | 0, rs => ([], rs)
  | b + 1, rs =>
    let step := ripStepLayers off0 rs
    let p := ripIterLayers (off0 + layersSize step.1) b step.2
    (step.1 ++ p.1, p.2)

private theorem ripIterLayers_length {n : ℕ} (off0 b : ℕ) (rs : List (RipState n)) :
    (ripIterLayers off0 b rs).2.length = rs.length := by
  induction b generalizing off0 rs with
  | zero => rfl
  | succ b ih =>
    simp only [ripIterLayers, ih, ripStepLayers, List.length_map, List.length_zipIdx]

private theorem ripStep_eval_bounded {n : ℕ} (x : Fin n → Bool) (acc : List Bool)
    (rs : List (RipState n))
    (hvalid : ∀ s ∈ rs, 1 ≤ s.u.length ∧ 1 ≤ s.v.length ∧
      (∀ w ∈ s.u, w < acc.length) ∧ (∀ w ∈ s.v, w < acc.length) ∧
      (∀ w ∈ s.out, w < acc.length) ∧ s.carry < acc.length) :
    let res := ripStepLayers acc.length rs
    let acc' := evalLayersAux x acc res.1
    res.1.length = 6 ∧
    layersSize res.1 = 13 * rs.length ∧
    layersWF acc.length res.1 = true ∧
    res.1.all (fun l => l.all LayerGate.isBoundedFanIn2) = true ∧
    res.1.all (fun l => l.all LayerGate.isAC) = true ∧
    res.2.length = rs.length ∧
    (∀ (i : ℕ) (hi : i < rs.length),
      let s := rs[i]
      let s' := res.2[i]'(by simp [res, ripStepLayers]; exact hi)
      s'.u = s.u.tail ∧ s'.v = s.v.tail ∧ s'.k = s.k ∧ s'.origLen = s.origLen ∧
      (∀ w ∈ s'.u, w < acc'.length) ∧ (∀ w ∈ s'.v, w < acc'.length) ∧
      (∀ w ∈ s'.out, w < acc'.length) ∧ s'.carry < acc'.length ∧
      s'.out.length = s.out.length + 1 ∧
      wiresVal acc' s'.out = wiresVal acc s.out +
        2 ^ s.out.length * (if faSum (acc.getD (s.u.headD 0) false)
          (acc.getD (s.v.headD 0) false) (acc.getD s.carry false) then 1 else 0) ∧
      acc'.getD s'.carry false =
        faCarry (acc.getD (s.u.headD 0) false) (acc.getD (s.v.headD 0) false)
          (acc.getD s.carry false)) := by
  set ts := rs.map (fun s => (s.u.headD 0, s.v.headD 0, s.carry))
  set K := ts.length
  set acc' := evalLayersAux x acc (emitFAs acc.length ts)
  have hlen' : acc'.length = acc.length + 13 * K := by
    simp [acc', evalLayersAux_length, emitFAs_size, K]
  have hhead_lt : ∀ (l : List ℕ), 1 ≤ l.length → (∀ w ∈ l, w < acc.length) →
      l.headD 0 < acc.length := by
    intro l hl hall
    cases l with
    | nil => simp at hl
    | cons hd _ => exact hall hd (by simp)
  have hts_lt : ∀ t ∈ ts, t.1 < acc.length ∧ t.2.1 < acc.length ∧ t.2.2 < acc.length := by
    intro t ht
    rcases List.mem_map.mp ht with ⟨s, hs, rfl⟩
    have hv := hvalid s hs
    exact ⟨hhead_lt s.u hv.1 hv.2.2.1, hhead_lt s.v hv.2.1 hv.2.2.2.1, hv.2.2.2.2.2⟩
  have ⟨hwf, hb, ha⟩ := emitFAs_wf_bounded (n := n) acc.length ts hts_lt
  have hkeep : ∀ w, w < acc.length → acc'.getD w false = acc.getD w false :=
    fun w hw => evalLayersAux_getD_lt x acc _ hw
  have hbits_app : ∀ (bs : List Bool) (b : Bool),
      bitsToNat (bs ++ [b]) = bitsToNat bs + 2 ^ bs.length * (if b then 1 else 0) := by
    intro bs b; induction bs with
    | nil => simp [bitsToNat]
    | cons hd tl ih => simp only [List.cons_append, bitsToNat, List.length_cons, pow_succ, ih]; ring
  refine ⟨rfl, by simp [ripStepLayers, emitFAs_size], hwf, hb, ha,
    by simp [ripStepLayers], ?_⟩
  intro i hi
  have hv := hvalid rs[i] (List.getElem_mem hi)
  have hfa := emitFAs_eval x acc ts hts_lt i (by simpa [ts] using hi)
  simp only [ts, List.getElem_map] at hfa
  have hget : (ripStepLayers acc.length rs).2[i]'(by simp [ripStepLayers]; exact hi) =
      { rs[i] with
        u := rs[i].u.tail
        v := rs[i].v.tail
        out := rs[i].out ++ [faSumWire acc.length K i]
        carry := faCarryWire acc.length K i } := by
    simp [ripStepLayers, List.getElem_map, List.getElem_zipIdx, ts, K]
  rw [hget]
  have hlen_res : (evalLayersAux x acc (ripStepLayers acc.length rs).1).length = acc.length + 13 * K := hlen'
  have hiK : i < K := by simpa [K, ts] using hi
  refine ⟨rfl, rfl, rfl, rfl,
    fun w hw => by rw [hlen_res]; exact lt_of_lt_of_le (hv.2.2.1 w (List.mem_of_mem_tail hw)) (by omega),
    fun w hw => by rw [hlen_res]; exact lt_of_lt_of_le (hv.2.2.2.1 w (List.mem_of_mem_tail hw)) (by omega),
    fun w hw => by
      rw [hlen_res]
      rcases List.mem_append.mp hw with hw' | hw'
      · exact lt_of_lt_of_le (hv.2.2.2.2.1 w hw') (by omega)
      · rw [List.mem_singleton.mp hw']; simp only [faSumWire]; omega,
    by rw [hlen_res]; simp only [faCarryWire]; omega,
    by simp,
    by
      have hfa1 : (evalLayersAux x acc (ripStepLayers acc.length rs).1).getD
          (faSumWire acc.length K i) false =
          faSum (acc.getD (rs[i].u.headD 0) false)
            (acc.getD (rs[i].v.headD 0) false) (acc.getD rs[i].carry false) := hfa.1
      simp only [wiresVal, List.map_append, List.map_singleton, hbits_app, List.length_map, hfa1]
      congr 1
      exact congrArg bitsToNat (List.map_congr_left (fun w hw => hkeep w (hv.2.2.2.2.1 w hw))),
    hfa.2⟩

private theorem ripIter_spec {n : ℕ} (x : Fin n → Bool) (acc : List Bool) (b : ℕ)
    (rs : List (RipState n))
    (hvalid : ∀ s ∈ rs, s.u.length = b ∧ s.v.length = b ∧
      (∀ w ∈ s.u, w < acc.length) ∧ (∀ w ∈ s.v, w < acc.length) ∧
      (∀ w ∈ s.out, w < acc.length) ∧ s.carry < acc.length) :
    let res := ripIterLayers acc.length b rs
    let acc' := evalLayersAux x acc res.1
    res.1.length = 6 * b ∧
    layersSize res.1 = 13 * b * rs.length ∧
    layersWF acc.length res.1 = true ∧
    res.1.all (fun l => l.all LayerGate.isBoundedFanIn2) = true ∧
    res.1.all (fun l => l.all LayerGate.isAC) = true ∧
    res.2.length = rs.length ∧
    (∀ (i : ℕ) (hi : i < rs.length),
      let s := rs[i]
      let s' := res.2[i]'(by rw [ripIterLayers_length]; exact hi)
      s'.k = s.k ∧ s'.origLen = s.origLen ∧
      (∀ w ∈ s'.out, w < acc'.length) ∧ s'.carry < acc'.length ∧
      s'.out.length = s.out.length + b ∧
      wiresVal acc' s'.out + 2 ^ s'.out.length * (if acc'.getD s'.carry false then 1 else 0) =
        wiresVal acc s.out + 2 ^ s.out.length *
          (wiresVal acc s.u + wiresVal acc s.v + (if acc.getD s.carry false then 1 else 0))) := by
  induction b generalizing acc rs with
  | zero =>
    refine ⟨rfl, by simp [ripIterLayers, layersSize], rfl, rfl, rfl, rfl, fun i hi => ?_⟩
    have hv := hvalid rs[i] (List.getElem_mem hi)
    have hu : rs[i].u = [] := List.eq_nil_of_length_eq_zero hv.1
    have hv' : rs[i].v = [] := List.eq_nil_of_length_eq_zero hv.2.1
    simp [ripIterLayers, evalLayersAux, hu, hv', wiresVal, bitsToNat]
    exact ⟨hv.2.2.2.2.1, hv.2.2.2.2.2⟩
  | succ b ih =>
    have hs := ripStep_eval_bounded x acc rs (fun s hs => by
      have hv := hvalid s hs
      exact ⟨by omega, by omega, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2⟩)
    set step := ripStepLayers acc.length rs
    set acc1 := evalLayersAux x acc step.1
    have hacc1_len : acc1.length = acc.length + layersSize step.1 := evalLayersAux_length _ _ _
    have hval1 : ∀ s ∈ step.2, s.u.length = b ∧ s.v.length = b ∧
        (∀ w ∈ s.u, w < acc1.length) ∧ (∀ w ∈ s.v, w < acc1.length) ∧
        (∀ w ∈ s.out, w < acc1.length) ∧ s.carry < acc1.length := by
      intro s hs_mem
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs_mem
      have hi' : i < rs.length := by rw [← hs.2.2.2.2.2.1]; exact hi
      have hsi := hs.2.2.2.2.2.2 i hi'
      have hvi := hvalid rs[i] (List.getElem_mem hi')
      exact ⟨by rw [hsi.1]; simp [hvi.1], by rw [hsi.2.1]; simp [hvi.2.1],
        hsi.2.2.2.2.1, hsi.2.2.2.2.2.1, hsi.2.2.2.2.2.2.1, hsi.2.2.2.2.2.2.2.1⟩
    have hrec := ih acc1 step.2 hval1
    have hkeep : ∀ w < acc.length, acc1.getD w false = acc.getD w false :=
      fun w hw => evalLayersAux_getD_lt x acc step.1 hw
    have hres_eq : ripIterLayers acc.length (b + 1) rs =
        (step.1 ++ (ripIterLayers acc1.length b step.2).1, (ripIterLayers acc1.length b step.2).2) := by
      simp only [ripIterLayers, step, hacc1_len]
    dsimp only
    simp only [hres_eq, evalLayersAux_append, List.length_append,
      layersWF_append, List.all_append, Bool.and_eq_true]
    refine ⟨by have h1 := hs.1; have h2 := hrec.1
               change step.1.length + (ripIterLayers acc1.length b step.2).1.length = 6 * (b + 1)
               rw [h1, h2]; ring,
      by simp only [layersSize, List.map_append, List.sum_append]
         change layersSize step.1 + layersSize (ripIterLayers acc1.length b step.2).1 = 13 * (b + 1) * rs.length
         rw [hs.2.1, hrec.2.1, hs.2.2.2.2.2.1]; ring,
      ⟨hs.2.2.1, by rw [← hacc1_len]; exact hrec.2.2.1⟩,
      ⟨hs.2.2.2.1, hrec.2.2.2.1⟩,
      ⟨hs.2.2.2.2.1, hrec.2.2.2.2.1⟩,
      hrec.2.2.2.2.2.1.trans hs.2.2.2.2.2.1, ?_⟩
    intro i hi
    have hi1 : i < step.2.length := by rw [hs.2.2.2.2.2.1]; exact hi
    have hsi := hs.2.2.2.2.2.2 i hi
    have hri := hrec.2.2.2.2.2.2 i hi1
    have hvi := hvalid rs[i] (List.getElem_mem hi)
    refine ⟨hri.1.trans hsi.2.2.1, hri.2.1.trans hsi.2.2.2.1, hri.2.2.1, hri.2.2.2.1,
      by rw [hri.2.2.2.2.1, hsi.2.2.2.2.2.2.2.2.1]; omega, ?_⟩
    rw [hri.2.2.2.2.2, hsi.2.2.2.2.2.2.2.2.2.1, hsi.2.2.2.2.2.2.2.2.2.2,
      hsi.2.2.2.2.2.2.2.2.1, hsi.1, hsi.2.1]
    have hu_cons : ∃ uh ut, rs[i].u = uh :: ut := by
      cases hu : rs[i].u with
      | nil => have := hvi.1; rw [hu] at this; simp at this
      | cons uh ut => exact ⟨uh, ut, rfl⟩
    have hv_cons : ∃ vh vt, rs[i].v = vh :: vt := by
      cases hv : rs[i].v with
      | nil => have := hvi.2.1; rw [hv] at this; simp at this
      | cons vh vt => exact ⟨vh, vt, rfl⟩
    rcases hu_cons with ⟨uh, ut, hu_eq⟩
    rcases hv_cons with ⟨vh, vt, hv_eq⟩
    have hut_eq : wiresVal acc1 ut = wiresVal acc ut := by
      unfold wiresVal
      exact congrArg bitsToNat (List.map_congr_left (fun w hw => hkeep w (hvi.2.2.1 w (by rw [hu_eq]; simp [hw]))))
    have hvt_eq : wiresVal acc1 vt = wiresVal acc vt := by
      unfold wiresVal
      exact congrArg bitsToNat (List.map_congr_left (fun w hw => hkeep w (hvi.2.2.2.1 w (by rw [hv_eq]; simp [hw]))))
    have hfa := fa_nat_eq (acc.getD uh false) (acc.getD vh false) (acc.getD rs[i].carry false)
    have hpow : 2 ^ (rs[i].out.length + 1) = 2 * 2 ^ rs[i].out.length := by ring
    rw [hu_eq, hv_eq, hpow]
    simp only [List.headD_cons, List.tail_cons, wiresVal, List.map_cons, bitsToNat] at hut_eq hvt_eq ⊢
    rw [hut_eq, hvt_eq]
    set P := 2 ^ rs[i].out.length
    set a := bitsToNat (List.map (fun w => acc.getD w false) rs[i].out)
    set s := if faSum (acc.getD uh false) (acc.getD vh false) (acc.getD rs[i].carry false) = true then 1 else 0
    set c := if faCarry (acc.getD uh false) (acc.getD vh false) (acc.getD rs[i].carry false) = true then 1 else 0
    set u0 := if acc.getD uh false = true then 1 else 0
    set v0 := if acc.getD vh false = true then 1 else 0
    set c0 := if acc.getD rs[i].carry false = true then 1 else 0
    set U := bitsToNat (List.map (fun w => acc.getD w false) ut)
    set V := bitsToNat (List.map (fun w => acc.getD w false) vt)
    have hfa' : u0 + v0 + c0 = s + 2 * c := hfa
    calc (a + P * s) + 2 * P * (U + V + c)
        = a + P * ((s + 2 * c) + 2 * U + 2 * V) := by ring
      _ = a + P * ((u0 + v0 + c0) + 2 * U + 2 * V) := by rw [← hfa']
      _ = a + P * (u0 + 2 * U + (v0 + 2 * V) + c0) := by ring

private theorem tcCSAIter_spec {n : ℕ} (x : Fin n → Bool) (acc : List Bool)
    (t zWire B maxR M : ℕ) (sts : List (TCState n))
    (hBpos : 1 ≤ B) (hM_lt : M < 2 ^ B)
    (hz : acc.getD zWire false = false) (hz_lt : zWire < acc.length)
    (hvalid : ∀ s ∈ sts, tcStateValid acc.length B maxR M s)
    (hsum : ∀ s ∈ sts, match s with | .ready _ => True | .thr regs _ _ => regsSum acc regs ≤ M) :
    let res := tcCSAIter acc.length zWire B t sts
    let acc' := evalLayersAux x acc res.1
    res.1.length = 6 * t ∧
    layersSize res.1 ≤ 13 * t * (sts.length * (maxR * B)) ∧
    layersWF acc.length res.1 = true ∧
    res.1.all (fun l => l.all LayerGate.isBoundedFanIn2) = true ∧
    res.1.all (fun l => l.all LayerGate.isAC) = true ∧
    res.2.length = sts.length ∧
    acc'.getD zWire false = false ∧
    (∀ s ∈ res.2, tcStateValid acc'.length B (csaIterLen t maxR) M s) ∧
    (∀ s ∈ res.2, match s with | .ready _ => True | .thr regs _ _ => regsSum acc' regs ≤ M) ∧
    res.2.map (tcStateTarget x acc') = sts.map (tcStateTarget x acc) := by
  induction t generalizing acc maxR sts with
  | zero =>
    exact ⟨rfl, by simp [tcCSAIter, layersSize], rfl, rfl, rfl, rfl, hz, hvalid, hsum, rfl⟩
  | succ t ih =>
    have hs := tcCSAStep_spec x acc zWire B maxR M sts hBpos hM_lt hz hz_lt hvalid hsum
    set step := tcCSAStep acc.length zWire B sts
    set acc1 := evalLayersAux x acc step.1
    have hacc1_len : acc1.length = acc.length + layersSize step.1 := evalLayersAux_length _ _ _
    have hrec := ih acc1 (2 * (maxR / 3) + maxR % 3) step.2 hs.2.2.2.2.2.2.1
      (lt_of_lt_of_le hz_lt (by omega)) hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.1
    have hr_le : 2 * (maxR / 3) + maxR % 3 ≤ maxR := by omega
    have hsz2 : layersSize (tcCSAIter acc1.length zWire B t step.2).1 ≤
        13 * t * (sts.length * (maxR * B)) := by
      refine hrec.2.1.trans ?_
      rw [hs.2.2.2.2.2.1]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right B hr_le))
    have hres_eq : tcCSAIter acc.length zWire B (t + 1) sts =
        (step.1 ++ (tcCSAIter acc1.length zWire B t step.2).1,
         (tcCSAIter acc1.length zWire B t step.2).2) := by
      simp only [tcCSAIter, step, hacc1_len]
    dsimp only
    simp only [hres_eq, evalLayersAux_append, List.length_append,
      layersWF_append, List.all_append, Bool.and_eq_true, csaIterLen]
    refine ⟨by omega, ?_, ⟨hs.2.2.1, by rw [← hacc1_len]; exact hrec.2.2.1⟩,
      ⟨hs.2.2.2.1, hrec.2.2.2.1⟩, ⟨hs.2.2.2.2.1, hrec.2.2.2.2.1⟩,
      hrec.2.2.2.2.2.1.trans hs.2.2.2.2.2.1, hrec.2.2.2.2.2.2.1,
      hrec.2.2.2.2.2.2.2.1, hrec.2.2.2.2.2.2.2.2.1,
      hrec.2.2.2.2.2.2.2.2.2.trans hs.2.2.2.2.2.2.2.2.2⟩
    have h1 := hs.2.1
    simp only [layersSize, List.map_append, List.sum_append] at h1 hsz2 ⊢
    nlinarith

/-- Build `RipState`s from reduced `TCState`s (each `thr` now has `≤ 2` `B`-bit registers). -/
private def padTwoRegs (zWire B : ℕ) : List (List ℕ) → List ℕ × List ℕ
  | [] => (List.replicate B zWire, List.replicate B zWire)
  | [u] => (u, List.replicate B zWire)
  | u :: v :: _ => (u, v)

private theorem padTwoRegs_spec (acc : List Bool) (zWire B : ℕ)
    (hz : acc.getD zWire false = false) (hz_lt : zWire < acc.length)
    (regs : List (List ℕ)) (hle : regs.length ≤ 2)
    (hB : ∀ u ∈ regs, u.length = B ∧ ∀ w ∈ u, w < acc.length) :
    let p := padTwoRegs zWire B regs
    p.1.length = B ∧ p.2.length = B ∧
    (∀ w ∈ p.1, w < acc.length) ∧ (∀ w ∈ p.2, w < acc.length) ∧
    wiresVal acc p.1 + wiresVal acc p.2 = regsSum acc regs := by
  have hzero : ∀ k, bitsToNat (List.replicate k false) = 0 := by
    intro k; induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, bitsToNat, ih]
  have hzw : wiresVal acc (List.replicate B zWire) = 0 := by
    unfold wiresVal; rw [List.map_replicate, hz, hzero]
  match regs with
  | [] => simp [padTwoRegs, hzw, regsSum, hz_lt]
  | [u] =>
    have hu := hB u (by simp)
    refine ⟨hu.1, by simp [padTwoRegs], hu.2, ?_, by simp [padTwoRegs, hzw, regsSum]⟩
    intro w hw; simp only [padTwoRegs, List.mem_replicate] at hw; rw [hw.2]; exact hz_lt
  | [u, v] =>
    have hu := hB u (by simp); have hv := hB v (by simp)
    exact ⟨hu.1, hv.1, hu.2, hv.2, by simp [padTwoRegs, regsSum]⟩
  | _ :: _ :: _ :: _ => simp at hle

private def tcToRip1 {n : ℕ} (zWire B : ℕ) : List (TCState n) → List (RipState n)
  | [] => []
  | .ready _ :: rest =>
    { u := List.replicate B zWire, v := List.replicate B zWire, out := [], carry := zWire,
      k := 0, origLen := 0 } :: tcToRip1 zWire B rest
  | .thr regs k orig :: rest =>
    let p := padTwoRegs zWire B regs
    { u := p.1, v := p.2, out := [], carry := zWire, k := k, origLen := orig } ::
      tcToRip1 zWire B rest

private def tcToRip2 {n : ℕ} (zWire oWire B : ℕ) (rs : List (RipState n)) : List (RipState n) :=
  rs.map (fun s =>
    let c := if 1 ≤ s.k ∧ s.k ≤ s.origLen then 2 ^ B - s.k else 0
    { s with
      u := s.out
      v := constBitWires zWire oWire B c
      out := []
      carry := zWire })

private def tcFinalize {n : ℕ} (zWire : ℕ) :
    List (TCState n) → List (RipState n) → List (LayerGate n)
  | .ready g :: sr, _ :: rr => g :: tcFinalize zWire sr rr
  | .thr _ k orig :: sr, r :: rr =>
    let g : LayerGate n :=
      if k = 0 then .const true
      else if orig < k then .const false
      else .and [r.carry, r.carry]
    g :: tcFinalize zWire sr rr
  | _, _ => []

/-- Compile one `TC` layer of max fan-in `≤ M` into `24 * Nat.clog 2 (M + 1) + 14`
bounded-fan-in `AC` layers. -/
private def compileTCLayer {n : ℕ} (M offset : ℕ) (wmap : List ℕ) (layer : List (LayerGate n)) :
    List (List (LayerGate n)) :=
  let B := Nat.clog 2 (M + 1) + 1
  let T := 2 * Nat.clog 2 (M + 1)
  let zWire := offset
  let oWire := offset + 1
  let l0 : List (LayerGate n) := [.const false, .const true]
  let sts0 := layer.map (tcInitState zWire B wmap)
  let csa := tcCSAIter (offset + 2) zWire B T sts0
  let off1 := offset + 2 + layersSize csa.1
  let rs1 := tcToRip1 zWire B csa.2
  let rip1 := ripIterLayers off1 B rs1
  let off2 := off1 + layersSize rip1.1
  let rs2 := tcToRip2 zWire oWire B rip1.2
  let rip2 := ripIterLayers off2 B rs2
  let fin := tcFinalize zWire csa.2 rip2.2
  l0 :: (csa.1 ++ rip1.1 ++ rip2.1 ++ [fin])

private def compileTCLayers {n : ℕ} (M offset : ℕ) (wmap : List ℕ) :
    List (List (LayerGate n)) → List (List (LayerGate n)) × List ℕ
  | [] => ([], wmap)
  | layer :: rest =>
    let blk := compileTCLayer M offset wmap layer
    let sz := layersSize blk
    let finOff := offset + sz - layer.length
    let newWires := (List.range layer.length).map (finOff + ·)
    let p := compileTCLayers M (offset + sz) (wmap ++ newWires) rest
    (blk ++ p.1, p.2)

private theorem tcInitState_spec {n : ℕ} (oldLim newLim zWire B M : ℕ) (wmap : List ℕ)
    (g : LayerGate n) (hB : 1 ≤ B) (hz_lt : zWire < newLim)
    (href : g.refsLt oldLim = true) (hfan : g.fanIn ≤ M)
    (hmap : ∀ w < oldLim, wmap.getD w 0 < newLim) :
    tcStateValid newLim B M M (tcInitState zWire B wmap g) ∧
    (∀ (x : Fin n → Bool) (oldAcc newAcc : List Bool),
      oldAcc.length = oldLim → newAcc.length = newLim →
      newAcc.getD zWire false = false →
      (∀ w < oldLim, newAcc.getD (wmap.getD w 0) false = oldAcc.getD w false) →
      (match tcInitState zWire B wmap g with
        | .ready _ => True | .thr regs _ _ => regsSum newAcc regs ≤ M) ∧
      tcStateTarget x newAcc (tcInitState zWire B wmap g) = g.eval x oldAcc) := by
  have hbit_sum : ∀ (oldAcc newAcc : List Bool) (ws : List ℕ),
      (∀ w ∈ ws, w < oldLim) → newAcc.getD zWire false = false →
      (∀ w < oldLim, newAcc.getD (wmap.getD w 0) false = oldAcc.getD w false) →
      regsSum newAcc (ws.map (fun w => bitAsNum zWire B (wmap.getD w 0))) =
        (ws.map (fun w => if oldAcc.getD w false then 1 else 0)).sum := by
    intro oldAcc newAcc ws hws hz hsim
    simp only [regsSum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro w hw
    simp only [Function.comp_apply, wiresVal_bitAsNum newAcc zWire B _ hB hz, hsim w (hws w hw)]
  have hsum_le_len : ∀ (oldAcc : List Bool) (ws : List ℕ),
      (ws.map (fun w => if oldAcc.getD w false then 1 else 0)).sum ≤ ws.length := by
    intro oldAcc ws; induction ws with
    | nil => simp
    | cons _ tl ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; split_ifs <;> omega
  have hsum_iff_all : ∀ (oldAcc : List Bool) (ws : List ℕ),
      ws.length ≤ (ws.map (fun w => if oldAcc.getD w false then 1 else 0)).sum ↔
        ws.all (fun w => oldAcc.getD w false) = true := by
    intro oldAcc ws; induction ws with
    | nil => simp
    | cons w tl ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons, List.all_cons, Bool.and_eq_true]
      have htl := hsum_le_len oldAcc tl
      cases hw : oldAcc.getD w false
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, false_and, iff_false]
        omega
      · simp only [↓reduceIte, true_and]
        rw [← ih]; omega
  have hsum_iff_any : ∀ (oldAcc : List Bool) (ws : List ℕ),
      1 ≤ (ws.map (fun w => if oldAcc.getD w false then 1 else 0)).sum ↔
        ws.any (fun w => oldAcc.getD w false) = true := by
    intro oldAcc ws; induction ws with
    | nil => simp
    | cons w tl ih =>
      simp only [List.map_cons, List.sum_cons, List.any_cons, Bool.or_eq_true]
      cases hw : oldAcc.getD w false
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, false_or]
        exact ih
      · simp only [↓reduceIte, true_or, iff_true]; omega
  have hbit_valid : ∀ (ws : List ℕ), (∀ w ∈ ws, w < oldLim) → ws.length ≤ M →
      ∀ u ∈ ws.map (fun w => bitAsNum zWire B (wmap.getD w 0)),
        u.length = B ∧ ∀ w ∈ u, w < newLim := by
    intro ws hws _ u hu
    rcases List.mem_map.mp hu with ⟨w, hw, rfl⟩
    refine ⟨by simp [bitAsNum]; omega, fun w' hw' => ?_⟩
    simp only [bitAsNum, List.mem_cons, List.mem_replicate] at hw'
    rcases hw' with rfl | ⟨_, rfl⟩
    · exact hmap w (hws w hw)
    · exact hz_lt
  cases g with
  | const b => simp [tcInitState, tcStateValid, tcStateTarget, LayerGate.refsLt,
      LayerGate.isBoundedFanIn2, LayerGate.isAC, LayerGate.eval]
  | input i => simp [tcInitState, tcStateValid, tcStateTarget, LayerGate.refsLt,
      LayerGate.isBoundedFanIn2, LayerGate.isAC, LayerGate.eval]
  | not w =>
    simp only [LayerGate.refsLt, decide_eq_true_eq] at href
    refine ⟨⟨?_, rfl, rfl⟩, fun x oldAcc newAcc _ _ _ hsim => ⟨trivial, ?_⟩⟩
    · simp only [LayerGate.refsLt, decide_eq_true_eq]; exact hmap w href
    · simp only [tcInitState, tcStateTarget, LayerGate.eval]; rw [hsim w href]
  | and ws =>
    simp only [LayerGate.refsLt, List.all_eq_true, decide_eq_true_eq] at href
    simp only [LayerGate.fanIn] at hfan
    refine ⟨⟨hfan, by simpa using hfan, hbit_valid ws href hfan⟩, fun x oldAcc newAcc _ _ hz hsim => ?_⟩
    dsimp only [tcInitState]
    refine ⟨by rw [hbit_sum oldAcc newAcc ws href hz hsim]; exact (hsum_le_len oldAcc ws).trans hfan, ?_⟩
    simp only [tcStateTarget, hbit_sum oldAcc newAcc ws href hz hsim, LayerGate.eval]
    exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (hsum_iff_all oldAcc ws))
  | or ws =>
    simp only [LayerGate.refsLt, List.all_eq_true, decide_eq_true_eq] at href
    simp only [LayerGate.fanIn] at hfan
    refine ⟨⟨hfan, by simpa using hfan, hbit_valid ws href hfan⟩, fun x oldAcc newAcc _ _ hz hsim => ?_⟩
    dsimp only [tcInitState]
    refine ⟨by rw [hbit_sum oldAcc newAcc ws href hz hsim]; exact (hsum_le_len oldAcc ws).trans hfan, ?_⟩
    simp only [tcStateTarget, hbit_sum oldAcc newAcc ws href hz hsim, LayerGate.eval]
    exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (hsum_iff_any oldAcc ws))
  | thr ws k =>
    simp only [LayerGate.refsLt, List.all_eq_true, decide_eq_true_eq] at href
    simp only [LayerGate.fanIn] at hfan
    refine ⟨⟨hfan, by simpa using hfan, hbit_valid ws href hfan⟩, fun x oldAcc newAcc _ _ hz hsim => ?_⟩
    dsimp only [tcInitState]
    refine ⟨by rw [hbit_sum oldAcc newAcc ws href hz hsim]; exact (hsum_le_len oldAcc ws).trans hfan, ?_⟩
    simp only [tcStateTarget, hbit_sum oldAcc newAcc ws href hz hsim, LayerGate.eval]

private theorem tcUpdateCSA_length {n : ℕ} (off0 K zWire B idx0 : ℕ) (ss : List (TCState n)) :
    (tcUpdateCSA off0 K zWire B idx0 ss).length = ss.length := by
  induction ss generalizing idx0 with
  | nil => rfl
  | cons s tl ih => cases s <;> simp [tcUpdateCSA, ih]

private theorem tcCSAIter_length {n : ℕ} (off0 zWire B t : ℕ) (ss : List (TCState n)) :
    (tcCSAIter off0 zWire B t ss).2.length = ss.length := by
  induction t generalizing off0 ss with
  | zero => rfl
  | succ t ih => simp [tcCSAIter, tcCSAStep, ih, tcUpdateCSA_length]

private theorem tcUpdateCSA_k_orig {n : ℕ} (off0 K zWire B idx0 : ℕ) (ss : List (TCState n))
    (j : ℕ) (hj : j < ss.length) :
    match ss[j], (tcUpdateCSA off0 K zWire B idx0 ss)[j]'(by rw [tcUpdateCSA_length]; exact hj) with
    | .thr _ k1 o1, .thr _ k2 o2 => k1 = k2 ∧ o1 = o2
    | .ready _, .ready _ => True
    | _, _ => False := by
  induction ss generalizing idx0 j with
  | nil => simp at hj
  | cons s tl ih =>
    cases j with
    | zero => cases s <;> simp [tcUpdateCSA]
    | succ j => cases s <;> simpa [tcUpdateCSA] using ih _ j (by simpa using hj)

private def tcStateSameKind {n : ℕ} : TCState n → TCState n → Prop
  | .thr _ k1 o1, .thr _ k2 o2 => k1 = k2 ∧ o1 = o2
  | .ready _, .ready _ => True
  | _, _ => False

private theorem tcStateSameKind_refl {n : ℕ} (s : TCState n) : tcStateSameKind s s := by
  cases s <;> simp [tcStateSameKind]

private theorem tcStateSameKind_trans {n : ℕ} {a b c : TCState n}
    (h1 : tcStateSameKind a b) (h2 : tcStateSameKind b c) : tcStateSameKind a c := by
  cases a <;> cases b <;> cases c <;> simp_all [tcStateSameKind]

private theorem tcCSAIter_k_orig {n : ℕ} (off0 zWire B t : ℕ) (ss : List (TCState n))
    (j : ℕ) (hj : j < ss.length) :
    tcStateSameKind ss[j] ((tcCSAIter off0 zWire B t ss).2[j]'(by rw [tcCSAIter_length]; exact hj)) := by
  induction t generalizing off0 ss with
  | zero =>
    simp only [tcCSAIter]
    exact tcStateSameKind_refl ss[j]
  | succ t ih =>
    have h1 : tcStateSameKind ss[j]
        ((tcUpdateCSA off0 (tcCollectCSATriples ss).length zWire B 0 ss)[j]'(by
          rw [tcUpdateCSA_length]; exact hj)) :=
      tcUpdateCSA_k_orig off0 (tcCollectCSATriples ss).length zWire B 0 ss j hj
    have hstep_eq : (tcCSAStep off0 zWire B ss).2 =
        tcUpdateCSA off0 (tcCollectCSATriples ss).length zWire B 0 ss := rfl
    have h2 := ih (off0 + layersSize (tcCSAStep off0 zWire B ss).1)
      (tcUpdateCSA off0 (tcCollectCSATriples ss).length zWire B 0 ss)
      (by rw [tcUpdateCSA_length]; exact hj)
    exact tcStateSameKind_trans h1 h2

private theorem tcToRip1_length {n : ℕ} (zWire B : ℕ) (ss : List (TCState n)) :
    (tcToRip1 zWire B ss).length = ss.length := by
  induction ss with | nil => rfl | cons s tl ih => cases s <;> simp [tcToRip1, ih]

private theorem tcToRip1_getElem {n : ℕ} (zWire B : ℕ) (ss : List (TCState n)) (j : ℕ)
    (hj : j < ss.length) :
    (tcToRip1 zWire B ss)[j]'(by rw [tcToRip1_length]; exact hj) =
      match ss[j] with
      | .ready _ =>
        { u := List.replicate B zWire, v := List.replicate B zWire,
          out := [], carry := zWire, k := 0, origLen := 0 }
      | .thr rs' k' o' =>
        { u := (padTwoRegs zWire B rs').1, v := (padTwoRegs zWire B rs').2,
          out := [], carry := zWire, k := k', origLen := o' } := by
  induction ss generalizing j with
  | nil => simp at hj
  | cons s tl ih =>
    cases j with
    | zero => cases s <;> simp [tcToRip1]
    | succ j => cases s <;> simpa [tcToRip1] using ih j (by simpa using hj)

private theorem tcFinalize_length {n : ℕ} (zWire : ℕ) (ss : List (TCState n)) (rs : List (RipState n))
    (heq : ss.length = rs.length) :
    (tcFinalize zWire ss rs).length = ss.length := by
  induction ss generalizing rs with
  | nil => cases rs <;> simp [tcFinalize] at heq ⊢
  | cons s tl ih =>
    cases rs with | nil => simp at heq | cons r rl =>
    cases s <;> simp [tcFinalize, ih rl (by simpa using heq)]

private theorem tcFinalize_getElem {n : ℕ} (zWire : ℕ) (ss : List (TCState n)) (rs : List (RipState n))
    (j : ℕ) (hss : j < ss.length) (heq : ss.length = rs.length) :
    (tcFinalize zWire ss rs)[j]'(by rw [tcFinalize_length zWire ss rs heq]; exact hss) =
      match ss[j] with
      | .ready g => g
      | .thr _ k orig =>
        if k = 0 then .const true
        else if orig < k then .const false
        else .and [(rs[j]'(by omega)).carry, (rs[j]'(by omega)).carry] := by
  induction ss generalizing rs j with
  | nil => simp at hss
  | cons s tl ih =>
    cases rs with | nil => simp at heq | cons r rl =>
    cases j with
    | zero => cases s <;> simp [tcFinalize]
    | succ j => cases s <;> simpa [tcFinalize] using ih rl j (by simpa using hss) (by simpa using heq)

private theorem compileTCLayer_spec {n : ℕ} (x : Fin n → Bool) (M : ℕ)
    (oldAcc newAcc : List Bool) (wmap : List ℕ) (layer : List (LayerGate n))
    (hwf : layer.all (LayerGate.refsLt oldAcc.length) = true)
    (hfan : layerMaxFanIn layer ≤ M)
    (hmap : ∀ w < oldAcc.length, wmap.getD w 0 < newAcc.length)
    (hsim : ∀ w < oldAcc.length, newAcc.getD (wmap.getD w 0) false = oldAcc.getD w false) :
    let B := Nat.clog 2 (M + 1) + 1
    let T := 2 * Nat.clog 2 (M + 1)
    let blk := compileTCLayer M newAcc.length wmap layer
    let accF := evalLayersAux x newAcc blk
    blk.length = 24 * Nat.clog 2 (M + 1) + 14 ∧
    layersSize blk ≤ 2 + 13 * (T * (layer.length * (M * B)) + 2 * B * layer.length) + layer.length ∧
    layersWF newAcc.length blk = true ∧
    blk.all (fun l => l.all LayerGate.isBoundedFanIn2) = true ∧
    blk.all (fun l => l.all LayerGate.isAC) = true ∧
    accF.length = newAcc.length + layersSize blk ∧
    layer.length ≤ layersSize blk ∧
    (accF.drop (newAcc.length + layersSize blk - layer.length)) = layer.map (LayerGate.eval x oldAcc) := by
  set B := Nat.clog 2 (M + 1) + 1
  set T := 2 * Nat.clog 2 (M + 1)
  have hBpos : 1 ≤ B := by omega
  have hM_lt : M < 2 ^ B := by
    have h1 : M + 1 ≤ 2 ^ Nat.clog 2 (M + 1) := Nat.le_pow_clog (by norm_num) (M + 1)
    have h2 : 2 ^ Nat.clog 2 (M + 1) ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  set zWire := newAcc.length
  set oWire := newAcc.length + 1
  set l0 : List (LayerGate n) := [.const false, .const true]
  set acc0 := newAcc ++ l0.map (LayerGate.eval x newAcc)
  have hacc0_len : acc0.length = newAcc.length + 2 := by simp [acc0, l0]
  have hz0 : acc0.getD zWire false = false := by
    rw [show zWire = newAcc.length + 0 by omega, append_getD_right]; simp [l0, LayerGate.eval]
  have ho0 : acc0.getD oWire false = true := by
    rw [show oWire = newAcc.length + 1 by omega, append_getD_right]; simp [l0, LayerGate.eval]
  have hmap0 : ∀ w < oldAcc.length, wmap.getD w 0 < acc0.length :=
    fun w hw => lt_of_lt_of_le (hmap w hw) (by omega)
  have hsim0 : ∀ w < oldAcc.length, acc0.getD (wmap.getD w 0) false = oldAcc.getD w false :=
    fun w hw => by rw [append_getD_left newAcc _ false (hmap w hw), hsim w hw]
  set sts0 := layer.map (tcInitState zWire B wmap)
  simp only [List.all_eq_true] at hwf
  have hsts0_val : ∀ s ∈ sts0, tcStateValid acc0.length B M M s := by
    intro s hs; rcases List.mem_map.mp hs with ⟨g, hg, rfl⟩
    exact (tcInitState_spec oldAcc.length acc0.length zWire B M wmap g hBpos (by omega)
      (hwf g hg) ((fanIn_le_layerMaxFanIn hg).trans hfan) hmap0).1
  have hsts0_sum : ∀ s ∈ sts0, match s with | .ready _ => True | .thr regs _ _ => regsSum acc0 regs ≤ M := by
    intro s hs; rcases List.mem_map.mp hs with ⟨g, hg, rfl⟩
    exact ((tcInitState_spec oldAcc.length acc0.length zWire B M wmap g hBpos (by omega)
      (hwf g hg) ((fanIn_le_layerMaxFanIn hg).trans hfan) hmap0).2 x oldAcc acc0 rfl rfl hz0 hsim0).1
  have hsts0_ev : sts0.map (tcStateTarget x acc0) = layer.map (LayerGate.eval x oldAcc) := by
    simp only [sts0, List.map_map]
    apply List.map_congr_left
    intro g hg
    exact ((tcInitState_spec oldAcc.length acc0.length zWire B M wmap g hBpos (by omega)
      (hwf g hg) ((fanIn_le_layerMaxFanIn hg).trans hfan) hmap0).2 x oldAcc acc0 rfl rfl hz0 hsim0).2
  have hcsa := tcCSAIter_spec x acc0 T zWire B M M sts0 hBpos hM_lt hz0 (by omega) hsts0_val hsts0_sum
  set csa := tcCSAIter acc0.length zWire B T sts0
  set acc1 := evalLayersAux x acc0 csa.1
  have hacc1_len : acc1.length = acc0.length + layersSize csa.1 := evalLayersAux_length _ _ _
  have hz1 : acc1.getD zWire false = false := hcsa.2.2.2.2.2.2.1
  have ho1 : acc1.getD oWire false = true := by
    rw [evalLayersAux_getD_lt x acc0 csa.1 (by omega), ho0]
  have hcsa_le2 : csaIterLen T M ≤ 2 := csa_rounds_sufficient M
  set rs1 := tcToRip1 zWire B csa.2
  have hrs1_len : rs1.length = layer.length := by
    have htr : ∀ (ss : List (TCState n)), (tcToRip1 zWire B ss).length = ss.length := by
      intro ss; induction ss with
      | nil => rfl
      | cons s tl ih => cases s <;> simp [tcToRip1, ih]
    rw [htr, hcsa.2.2.2.2.2.1]; simp [sts0]
  have hrs1_val : ∀ s ∈ rs1, s.u.length = B ∧ s.v.length = B ∧
      (∀ w ∈ s.u, w < acc1.length) ∧ (∀ w ∈ s.v, w < acc1.length) ∧
      (∀ w ∈ s.out, w < acc1.length) ∧ s.carry < acc1.length := by
    have hz_lt1 : zWire < acc1.length := by omega
    have : ∀ (ss : List (TCState n)), (∀ s ∈ ss, tcStateValid acc1.length B (csaIterLen T M) M s) →
        ∀ r ∈ tcToRip1 zWire B ss, r.u.length = B ∧ r.v.length = B ∧
          (∀ w ∈ r.u, w < acc1.length) ∧ (∀ w ∈ r.v, w < acc1.length) ∧
          (∀ w ∈ r.out, w < acc1.length) ∧ r.carry < acc1.length := by
      intro ss hss; induction ss with
      | nil => simp [tcToRip1]
      | cons s tl ih =>
        intro r hr; cases s with
        | ready _ =>
          simp only [tcToRip1, List.mem_cons] at hr
          rcases hr with rfl | htl
          · exact ⟨by simp, by simp, fun w hw => by simp at hw; subst hw; exact hz_lt1,
              fun w hw => by simp at hw; subst hw; exact hz_lt1, by simp, hz_lt1⟩
          · exact ih (fun s' hs' => hss s' (by simp [hs'])) r htl
        | thr regs k orig =>
          simp only [tcToRip1, List.mem_cons] at hr
          rcases hr with rfl | htl
          · have hv := hss (.thr regs k orig) (by simp)
            have hp := padTwoRegs_spec acc1 zWire B hz1 hz_lt1 regs (hv.2.1.trans hcsa_le2) hv.2.2
            exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, by simp, hz_lt1⟩
          · exact ih (fun s' hs' => hss s' (by simp [hs'])) r htl
    exact this csa.2 hcsa.2.2.2.2.2.2.2.1
  have hrip1 := ripIter_spec x acc1 B rs1 hrs1_val
  set rip1 := ripIterLayers acc1.length B rs1
  set acc2 := evalLayersAux x acc1 rip1.1
  have hacc2_len : acc2.length = acc1.length + layersSize rip1.1 := evalLayersAux_length _ _ _
  have hz2 : acc2.getD zWire false = false := by
    rw [evalLayersAux_getD_lt x acc1 rip1.1 (by omega), hz1]
  have ho2 : acc2.getD oWire false = true := by
    rw [evalLayersAux_getD_lt x acc1 rip1.1 (by omega), ho1]
  set rs2 := tcToRip2 zWire oWire B rip1.2
  have hrs2_len : rs2.length = layer.length := by
    calc rs2.length = rip1.2.length := List.length_map _
      _ = rs1.length := hrip1.2.2.2.2.2.1
      _ = layer.length := hrs1_len
  have hz_lt2 : zWire < acc2.length := by omega
  have ho_lt2 : oWire < acc2.length := by omega
  have hrs2_val : ∀ s ∈ rs2, s.u.length = B ∧ s.v.length = B ∧
      (∀ w ∈ s.u, w < acc2.length) ∧ (∀ w ∈ s.v, w < acc2.length) ∧
      (∀ w ∈ s.out, w < acc2.length) ∧ s.carry < acc2.length := by
    intro s hs; rcases List.mem_map.mp hs with ⟨r, hr, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have hi' : i < rs1.length := by rw [← hrip1.2.2.2.2.2.1]; exact hi
    have hri := hrip1.2.2.2.2.2.2 i hi'
    have hinit : rs1[i].out = [] := by
      have : ∀ (ss : List (TCState n)) (r' : RipState n), r' ∈ tcToRip1 zWire B ss → r'.out = [] := by
        intro ss; induction ss with
        | nil => simp [tcToRip1]
        | cons st tl ih =>
          intro r' hr'; cases st <;> simp only [tcToRip1, List.mem_cons] at hr'
          · rcases hr' with rfl | htl; exact rfl; exact ih r' htl
          · rcases hr' with rfl | htl; exact rfl; exact ih r' htl
      exact this csa.2 rs1[i] (List.getElem_mem hi')
    have hout_len : rip1.2[i].out.length = B := by
      have h1 := hri.2.2.2.2.1
      rw [hinit] at h1
      simpa using h1
    exact ⟨hout_len, constBitWires_length _ _ _ _,
      hri.2.2.1, constBitWires_lt zWire oWire acc2.length B _ hz_lt2 ho_lt2,
      by simp, hz_lt2⟩
  have hrip2 := ripIter_spec x acc2 B rs2 hrs2_val
  set rip2 := ripIterLayers acc2.length B rs2
  set acc3 := evalLayersAux x acc2 rip2.1
  have hacc3_len : acc3.length = acc2.length + layersSize rip2.1 := evalLayersAux_length _ _ _
  rcases hrip2 with ⟨hrip2_dep, hrip2_sz, hrip2_wf, hrip2_b, hrip2_a, hrip2_len, hrip2_ev⟩
  set fin := tcFinalize zWire csa.2 rip2.2
  have hfin_len : fin.length = layer.length := by
    have heq_len : csa.2.length = rip2.2.length := by
      rw [hcsa.2.2.2.2.2.1, hrip2_len, hrs2_len]; simp [sts0]
    rw [tcFinalize_length zWire csa.2 rip2.2 heq_len, hcsa.2.2.2.2.2.1]; simp [sts0]
  have hfin_wf_ba_ev :
      fin.all (LayerGate.refsLt acc3.length) = true ∧
      fin.all LayerGate.isBoundedFanIn2 = true ∧
      fin.all LayerGate.isAC = true ∧
      fin.map (LayerGate.eval x acc3) = csa.2.map (tcStateTarget x acc1) := by
    have hidx_eq : ∀ (i : ℕ) (hi : i < csa.2.length),
        let hi1 : i < rs1.length := by rw [hrs1_len]; simpa [hcsa.2.2.2.2.2.1, sts0] using hi
        let hi2 : i < rip1.2.length := by rw [hrip1.2.2.2.2.2.1]; exact hi1
        let hi3 : i < rs2.length := by rw [hrs2_len]; simpa [hcsa.2.2.2.2.2.1, sts0] using hi
        let hi4 : i < rip2.2.length := by rw [hrip2_len]; exact hi3
        (fin[i]'(by rw [hfin_len]; simpa [hcsa.2.2.2.2.2.1, sts0] using hi)).refsLt acc3.length = true ∧
        (fin[i]'(by rw [hfin_len]; simpa [hcsa.2.2.2.2.2.1, sts0] using hi)).isBoundedFanIn2 = true ∧
        (fin[i]'(by rw [hfin_len]; simpa [hcsa.2.2.2.2.2.1, sts0] using hi)).isAC = true ∧
        (fin[i]'(by rw [hfin_len]; simpa [hcsa.2.2.2.2.2.1, sts0] using hi)).eval x acc3 =
          tcStateTarget x acc1 csa.2[i] := by
      intro i hi
      have hi1 : i < rs1.length := by rw [hrs1_len]; simpa [hcsa.2.2.2.2.2.1, sts0] using hi
      have hi2 : i < rip1.2.length := by rw [hrip1.2.2.2.2.2.1]; exact hi1
      have hi3 : i < rs2.length := by rw [hrs2_len]; simpa [hcsa.2.2.2.2.2.1, sts0] using hi
      have hi4 : i < rip2.2.length := by rw [hrip2_len]; exact hi3
      have heq_len2 : csa.2.length = rip2.2.length := by
        rw [hcsa.2.2.2.2.2.1, hrip2_len, hrs2_len]; simp [sts0]
      have hg_eq := tcFinalize_getElem zWire csa.2 rip2.2 i hi heq_len2
      have hv_csa := hcsa.2.2.2.2.2.2.2.1 csa.2[i] (List.getElem_mem hi)
      have hsm_csa := hcsa.2.2.2.2.2.2.2.2.1 csa.2[i] (List.getElem_mem hi)
      have hr2_i := hrip2_ev i hi3
      have h12 : acc1.length ≤ acc2.length := by rw [hacc2_len]; exact Nat.le_add_right _ _
      have h23 : acc2.length ≤ acc3.length := by rw [hacc3_len]; exact Nat.le_add_right _ _
      have h13 : acc1.length ≤ acc3.length := h12.trans h23
      cases hs_eq : csa.2[i] with
      | ready g =>
        rw [hs_eq] at hv_csa hg_eq
        refine ⟨by rw [hg_eq]; exact refsLt_mono h13 g hv_csa.1,
          by rw [hg_eq]; exact hv_csa.2.1, by rw [hg_eq]; exact hv_csa.2.2, ?_⟩
        rw [hg_eq]
        exact LayerGate.eval_congr_prefix x g
          (fun w hw => by
            have hw2 : w < acc2.length := lt_of_lt_of_le hw h12
            rw [evalLayersAux_getD_lt x acc2 rip2.1 hw2,
              evalLayersAux_getD_lt x acc1 rip1.1 hw]) hv_csa.1
      | thr regs k orig =>
        rw [hs_eq] at hv_csa hsm_csa hg_eq
        rw [hg_eq]
        refine ⟨by by_cases h1 : k = 0
                   · simp [h1, LayerGate.refsLt]
                   · by_cases h2 : orig < k
                     · simp [h1, h2, LayerGate.refsLt]
                     · simp only [h1, h2, ↓reduceIte, LayerGate.refsLt, List.all_cons, List.all_nil,
                         Bool.and_true, Bool.and_self, decide_eq_true_eq]
                       exact hr2_i.2.2.2.1,
          by by_cases h1 : k = 0 <;> by_cases h2 : orig < k <;>
               simp [h1, h2, LayerGate.isBoundedFanIn2],
          by by_cases h1 : k = 0 <;> by_cases h2 : orig < k <;>
               simp [h1, h2, LayerGate.isAC], ?_⟩
        simp only [tcStateTarget]
        by_cases hk0 : k = 0
        · simp [hk0, LayerGate.eval]
        · by_cases horig : orig < k
          · have hfalse : decide (k ≤ regsSum acc1 regs) = false := by
              have hmap_eq : csa.2.map (tcStateTarget x acc1) = layer.map (LayerGate.eval x oldAcc) :=
                hcsa.2.2.2.2.2.2.2.2.2.trans hsts0_ev
              have hget_m := congrArg (fun l => l.getD i false) hmap_eq
              have hi_layer : i < layer.length := by simpa [hcsa.2.2.2.2.2.1, sts0] using hi
              rw [List.getD_eq_getElem _ _ (by simp [hi]),
                List.getD_eq_getElem _ _ (by simp [hi_layer])] at hget_m
              simp only [List.getElem_map] at hget_m
              have horig_eq : ∀ (g : LayerGate n),
                  match tcInitState zWire B wmap g with
                  | .ready _ => True
                  | .thr _ k' o' => k' ≤ o' ∨ g.eval x oldAcc = false := by
                intro g; cases g with
                | const _ | input _ | not _ => trivial
                | and _ => left; simp
                | or ws =>
                  simp only [tcInitState]
                  cases ws with | nil => right; rfl | cons _ _ => left; simp
                | thr ws k' =>
                  simp only [tcInitState]
                  by_cases hk' : k' ≤ ws.length
                  · left; exact hk'
                  · right
                    simp only [LayerGate.eval, decide_eq_false_iff_not]
                    have hsum_le : ∀ (l : List ℕ),
                        (l.map (fun w => if oldAcc.getD w false then 1 else 0)).sum ≤ l.length := by
                      intro l; induction l with
                      | nil => simp
                      | cons w tl iht =>
                        simp only [List.map_cons, List.sum_cons, List.length_cons]
                        rw [Nat.add_comm]
                        exact Nat.add_le_add iht (by cases oldAcc.getD w false <;> simp)
                    have := hsum_le ws; omega
              have hko := tcCSAIter_k_orig acc0.length zWire B T sts0 i
                (by simpa [hcsa.2.2.2.2.2.1] using hi)
              rw [hs_eq] at hko
              have hinit_i := horig_eq (layer[i]'hi_layer)
              simp only [sts0, List.getElem_map] at hko
              rw [show csa.2[i] = .thr regs k orig from hs_eq, tcStateTarget] at hget_m
              rw [hget_m]
              cases hst : tcInitState zWire B wmap (layer[i]'hi_layer) with
              | ready _ => simp [tcStateSameKind, hst] at hko
              | thr _ k1 o1 =>
                rw [hst] at hko hinit_i
                simp only [tcStateSameKind] at hko
                rcases hinit_i with hle | hf
                · omega
                · exact hf
            simp [hk0, horig, LayerGate.eval, hfalse]
          · -- Main case: `1 ≤ k ≤ orig ≤ M < 2 ^ B`
            have h1k : 1 ≤ k := by omega
            have hko : k ≤ orig := by omega
            have hk_lt : k < 2 ^ B := lt_of_le_of_lt (hko.trans hv_csa.1) hM_lt
            have hrip1_get : rs1[i]'hi1 =
                { u := (padTwoRegs zWire B regs).1, v := (padTwoRegs zWire B regs).2,
                  out := [], carry := zWire, k := k, origLen := orig } := by
              have h := tcToRip1_getElem zWire B csa.2 i hi
              rw [hs_eq] at h
              exact h
            have hpad := padTwoRegs_spec acc1 zWire B hz1 (by omega) regs (hv_csa.2.1.trans hcsa_le2) hv_csa.2.2
            have hr1_i := hrip1.2.2.2.2.2.2 i hi1
            have hr1_out_len : (rip1.2[i]'hi2).out.length = (rs1[i]'hi1).out.length + B := hr1_i.2.2.2.2.1
            have hlen_out : (rip1.2[i]'hi2).out.length = B := by
              rw [hr1_out_len, hrip1_get]; simp
            have hsum1 : wiresVal acc2 (rip1.2[i]'hi2).out = regsSum acc1 regs := by
              have heq1 := hr1_i.2.2.2.2.2
              have hr_out : (rs1[i]'hi1).out = [] := by rw [hrip1_get]
              have hr_u : (rs1[i]'hi1).u = (padTwoRegs zWire B regs).1 := by rw [hrip1_get]
              have hr_v : (rs1[i]'hi1).v = (padTwoRegs zWire B regs).2 := by rw [hrip1_get]
              have hr_c : (rs1[i]'hi1).carry = zWire := by rw [hrip1_get]
              rw [hlen_out, hr_out, hr_u, hr_v, hr_c] at heq1
              simp only [List.length_nil, pow_zero, one_mul, hz1, Bool.false_eq_true, ↓reduceIte,
                add_zero] at heq1
              have hnil : wiresVal acc1 [] = 0 := by simp [wiresVal, bitsToNat]
              rw [hnil, zero_add, hpad.2.2.2.2] at heq1
              have hlt1 : regsSum acc1 regs < 2 ^ B := lt_of_le_of_lt hsm_csa hM_lt
              have hcry0 : acc2.getD (rip1.2[i]'hi2).carry false = false := by
                by_contra hc
                have hc1 : acc2.getD (rip1.2[i]'hi2).carry false = true :=
                  Bool.eq_true_of_not_eq_false hc
                rw [hc1] at heq1
                simp only [↓reduceIte, mul_one] at heq1
                have hge : 2 ^ B ≤ regsSum acc1 regs := by rw [← heq1]; exact Nat.le_add_left _ _
                exact absurd hge (not_le_of_gt hlt1)
              rw [hcry0] at heq1
              simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] at heq1
              exact heq1
            have hrs2_get : rs2[i]'hi3 =
                { rip1.2[i]'hi2 with
                  u := (rip1.2[i]'hi2).out
                  v := constBitWires zWire oWire B (2 ^ B - k)
                  out := []
                  carry := zWire } := by
              have hr1_k : (rip1.2[i]'hi2).k = k := by rw [hr1_i.1, hrip1_get]
              have hr1_o : (rip1.2[i]'hi2).origLen = orig := by rw [hr1_i.2.1, hrip1_get]
              simp only [rs2, tcToRip2, List.getElem_map, hr1_k, hr1_o, h1k, hko, and_self,
                ↓reduceIte]
            have heq2 := hr2_i.2.2.2.2.2
            have hcval : wiresVal acc2 (constBitWires zWire oWire B (2 ^ B - k)) = 2 ^ B - k :=
              wiresVal_constBitWires acc2 zWire oWire B (2 ^ B - k) hz2 ho2 (by omega)
            have hr2_out_len : (rip2.2[i]'hi4).out.length = (rs2[i]'hi3).out.length + B := hr2_i.2.2.2.2.1
            have hlen_out2 : (rip2.2[i]'hi4).out.length = B := by
              rw [hr2_out_len, hrs2_get]; simp
            have hout_lt2 : wiresVal acc3 (rip2.2[i]'hi4).out < 2 ^ B := by
              have := bitsToNat_lt_pow ((rip2.2[i]'hi4).out.map (fun w => acc3.getD w false))
              simpa [wiresVal, hlen_out2] using this
            have hr2_out : (rs2[i]'hi3).out = [] := by rw [hrs2_get]
            have hr2_u : (rs2[i]'hi3).u = (rip1.2[i]'hi2).out := by rw [hrs2_get]
            have hr2_v : (rs2[i]'hi3).v = constBitWires zWire oWire B (2 ^ B - k) := by rw [hrs2_get]
            have hr2_c : (rs2[i]'hi3).carry = zWire := by rw [hrs2_get]
            rw [hlen_out2, hr2_out, hr2_u, hr2_v, hr2_c] at heq2
            have hnil2 : wiresVal acc2 [] = 0 := by simp [wiresVal, bitsToNat]
            rw [hnil2, zero_add, hsum1, hcval] at heq2
            simp only [List.length_nil, pow_zero, one_mul, hz2, Bool.false_eq_true, ↓reduceIte,
              add_zero] at heq2
            have hcry_iff : acc3.getD (rip2.2[i]'hi4).carry false = true ↔ k ≤ regsSum acc1 regs := by
              set S := wiresVal acc3 (rip2.2[i]'hi4).out
              set R := regsSum acc1 regs
              set P := 2 ^ B
              set cb := acc3.getD (rip2.2[i]'hi4).carry false
              have hS_lt : S < P := hout_lt2
              have hk_lt' : k < P := hk_lt
              change S + P * (if cb = true then 1 else 0) = R + (P - k) at heq2
              by_cases hcb : cb = true
              · simp only [hcb, ↓reduceIte, mul_one] at heq2
                simp only [hcb, true_iff]
                omega
              · have hcbf : cb = false := Bool.eq_false_iff.mpr hcb
                simp only [hcbf, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] at heq2
                simp only [hcbf, Bool.false_eq_true, false_iff, not_le]
                omega
            simp only [hk0, horig, ↓reduceIte, LayerGate.eval, List.all_cons, List.all_nil,
              Bool.and_true, Bool.and_self]
            exact Bool.eq_iff_iff.mpr (by simpa using hcry_iff)
    refine ⟨List.all_eq_true.mpr (fun g hg => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
        exact (hidx_eq i (by rw [hcsa.2.2.2.2.2.1]; simpa [sts0, hfin_len] using hi)).1),
      List.all_eq_true.mpr (fun g hg => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
        exact (hidx_eq i (by rw [hcsa.2.2.2.2.2.1]; simpa [sts0, hfin_len] using hi)).2.1),
      List.all_eq_true.mpr (fun g hg => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
        exact (hidx_eq i (by rw [hcsa.2.2.2.2.2.1]; simpa [sts0, hfin_len] using hi)).2.2.1),
      ?_⟩
    apply List.ext_getElem
    · simp [hfin_len, hcsa.2.2.2.2.2.1, sts0]
    · intro i h1 h2
      have hi : i < csa.2.length := by simpa using h2
      simpa using (hidx_eq i hi).2.2.2
  have hblk_eq : compileTCLayer M newAcc.length wmap layer =
      l0 :: (csa.1 ++ rip1.1 ++ rip2.1 ++ [fin]) := by
    simp only [compileTCLayer, l0, csa, rip1, rip2, fin, rs1, rs2, sts0, zWire, oWire, B, T,
      hacc0_len, hacc1_len, hacc2_len]
  have hlen_blk : (compileTCLayer M newAcc.length wmap layer).length =
      24 * Nat.clog 2 (M + 1) + 14 := by
    have hr1l : rip1.1.length = 6 * B := hrip1.1
    have hr2l : rip2.1.length = 6 * B := hrip2_dep
    simp only [hblk_eq, List.length_cons, List.length_append, List.length_nil, hcsa.1, hr1l, hr2l]
    dsimp only [T, B]; ring
  have hsz_blk : layersSize (compileTCLayer M newAcc.length wmap layer) ≤
      2 + 13 * (T * (layer.length * (M * B)) + 2 * B * layer.length) + layer.length := by
    simp only [hblk_eq, layersSize, List.map_cons, List.map_append, List.map_nil,
      List.sum_cons, List.sum_append, List.sum_nil, add_zero]
    have h1 : layersSize csa.1 ≤ 13 * T * (layer.length * (M * B)) := by
      simpa [sts0] using hcsa.2.1
    have h2 : layersSize rip1.1 = 13 * B * layer.length := by rw [hrip1.2.1, hrs1_len]
    have h3 : layersSize rip2.1 = 13 * B * layer.length := by rw [hrip2_sz, hrs2_len]
    simp only [layersSize] at h1 h2 h3
    simp only [l0, List.length_cons, List.length_nil, hfin_len]
    linarith
  have hwf_blk : layersWF newAcc.length (compileTCLayer M newAcc.length wmap layer) = true := by
    have h_csa : layersWF (newAcc.length + 2) csa.1 = true := by
      have h := hcsa.2.2.1; rw [hacc0_len] at h; exact h
    have h_rip1 : layersWF (newAcc.length + 2 + layersSize csa.1) rip1.1 = true := by
      have h : layersWF acc1.length rip1.1 = true := hrip1.2.2.1
      rw [hacc1_len, hacc0_len] at h; exact h
    have h_rip2 : layersWF (newAcc.length + 2 + layersSize csa.1 + layersSize rip1.1) rip2.1 = true := by
      have h : layersWF acc2.length rip2.1 = true := hrip2_wf
      rw [hacc2_len, hacc1_len, hacc0_len] at h; exact h
    have h_fin : fin.all (LayerGate.refsLt
        (newAcc.length + 2 + layersSize csa.1 + layersSize rip1.1 + layersSize rip2.1)) = true := by
      have h := hfin_wf_ba_ev.1; rw [hacc3_len, hacc2_len, hacc1_len, hacc0_len] at h; exact h
    simp only [hblk_eq, layersWF, List.all_cons, List.all_nil, Bool.and_eq_true, Bool.and_true,
      LayerGate.refsLt, l0, List.length_cons, List.length_nil, layersWF_append]
    refine ⟨trivial, ⟨⟨⟨h_csa, ?_⟩, ?_⟩, ?_⟩⟩
    · simpa [layersSize] using h_rip1
    · simpa [layersSize, Nat.add_assoc] using h_rip2
    · simpa [layersSize, Nat.add_assoc] using h_fin
  have hb_blk : (compileTCLayer M newAcc.length wmap layer).all
      (fun l => l.all LayerGate.isBoundedFanIn2) = true := by
    simp only [hblk_eq, List.all_cons, List.all_append, List.all_nil, Bool.and_eq_true, Bool.and_true,
      l0, LayerGate.isBoundedFanIn2]
    exact ⟨trivial, ⟨⟨⟨hcsa.2.2.2.1, hrip1.2.2.2.1⟩, hrip2_b⟩, hfin_wf_ba_ev.2.1⟩⟩
  have ha_blk : (compileTCLayer M newAcc.length wmap layer).all
      (fun l => l.all LayerGate.isAC) = true := by
    simp only [hblk_eq, List.all_cons, List.all_append, List.all_nil, Bool.and_eq_true, Bool.and_true,
      l0, LayerGate.isAC]
    exact ⟨trivial, ⟨⟨⟨hcsa.2.2.2.2.1, hrip1.2.2.2.2.1⟩, hrip2_a⟩, hfin_wf_ba_ev.2.2.1⟩⟩
  have heval_end : evalLayersAux x newAcc (compileTCLayer M newAcc.length wmap layer) =
      acc3 ++ fin.map (LayerGate.eval x acc3) := by
    simp [hblk_eq, evalLayersAux, evalLayersAux_append, acc0, acc1, acc2, acc3]
  have hsz_end : newAcc.length + layersSize (compileTCLayer M newAcc.length wmap layer) =
      acc3.length + fin.length := by
    rw [← evalLayersAux_length x newAcc, heval_end, List.length_append, List.length_map]
  refine ⟨hlen_blk, hsz_blk, hwf_blk, hb_blk, ha_blk, (evalLayersAux_length _ _ _),
    by rw [hblk_eq]; simp [layersSize, hfin_len]; omega, ?_⟩
  rw [heval_end, hsz_end, hfin_len, show acc3.length + layer.length - layer.length = acc3.length by omega,
    List.drop_left, hfin_wf_ba_ev.2.2.2, hcsa.2.2.2.2.2.2.2.2.2, hsts0_ev]

private theorem compileTCLayers_spec {n : ℕ} (x : Fin n → Bool) (M : ℕ)
    (oldAcc newAcc : List Bool) (wmap : List ℕ) (ls : List (List (LayerGate n)))
    (hwf : layersWF oldAcc.length ls = true) (hfan : layersMaxFanIn ls ≤ M)
    (hlen : wmap.length = oldAcc.length)
    (hmap : ∀ w < oldAcc.length, wmap.getD w 0 < newAcc.length)
    (hsim : ∀ w < oldAcc.length, newAcc.getD (wmap.getD w 0) false = oldAcc.getD w false) :
    let res := compileTCLayers M newAcc.length wmap ls
    let newFinal := evalLayersAux x newAcc res.1
    let oldFinal := evalLayersAux x oldAcc ls
    res.1.length = (24 * Nat.clog 2 (M + 1) + 14) * ls.length ∧
    layersSize res.1 ≤ ls.length * (2 + 13 * (2 * Nat.clog 2 (M + 1) * (layersSize ls * (M * (Nat.clog 2 (M + 1) + 1))) + 2 * (Nat.clog 2 (M + 1) + 1) * layersSize ls) + layersSize ls) ∧
    layersWF newAcc.length res.1 = true ∧
    res.1.all (fun l => l.all LayerGate.isBoundedFanIn2) = true ∧
    res.1.all (fun l => l.all LayerGate.isAC) = true ∧
    res.2.length = oldFinal.length ∧
    (∀ w < oldFinal.length, res.2.getD w 0 < newFinal.length) ∧
    (∀ w < oldFinal.length, newFinal.getD (res.2.getD w 0) false = oldFinal.getD w false) := by
  induction ls generalizing oldAcc newAcc wmap with
  | nil =>
    exact ⟨rfl, by simp [compileTCLayers, layersSize], rfl, rfl, rfl, hlen, hmap, hsim⟩
  | cons layer rest ih =>
    simp only [layersWF, Bool.and_eq_true] at hwf
    have hfan_h : layerMaxFanIn layer ≤ M := (layerMaxFanIn_le_layersMaxFanIn (by simp)).trans hfan
    have hfan_r : layersMaxFanIn rest ≤ M := by
      simp only [layersMaxFanIn, List.map_cons, List.foldr_cons] at hfan
      exact (le_max_right _ _).trans hfan
    have hs := compileTCLayer_spec x M oldAcc newAcc wmap layer hwf.1 hfan_h hmap hsim
    set blk := compileTCLayer M newAcc.length wmap layer
    set acc1 := evalLayersAux x newAcc blk
    set old1 := oldAcc ++ layer.map (LayerGate.eval x oldAcc)
    have hacc1_len : acc1.length = newAcc.length + layersSize blk := hs.2.2.2.2.2.1
    have hold1_len : old1.length = oldAcc.length + layer.length := by simp [old1]
    set finOff := newAcc.length + layersSize blk - layer.length
    set newWires := (List.range layer.length).map (finOff + ·)
    have hmap1 : ∀ w < old1.length, (wmap ++ newWires).getD w 0 < acc1.length := by
      intro w hw
      by_cases h : w < oldAcc.length
      · rw [append_getD_left wmap newWires 0 (by omega)]
        exact lt_of_lt_of_le (hmap w h) (by omega)
      · have hj : w - oldAcc.length < layer.length := by omega
        have hw_eq : w = wmap.length + (w - oldAcc.length) := by omega
        conv_lhs => rw [hw_eq]
        rw [append_getD_right wmap newWires 0 (w - oldAcc.length)]
        simp only [newWires, List.getD_eq_getElem, List.length_map, List.length_range, hj,
          List.getElem_map, List.getElem_range]
        have hle := hs.2.2.2.2.2.2.1
        omega
    have hsim1 : ∀ w < old1.length,
        acc1.getD ((wmap ++ newWires).getD w 0) false = old1.getD w false := by
      intro w hw
      by_cases h : w < oldAcc.length
      · rw [append_getD_left wmap newWires 0 (by omega),
          evalLayersAux_getD_lt x newAcc blk (hmap w h), hsim w h,
          append_getD_left oldAcc _ false h]
      · have hj : w - oldAcc.length < layer.length := by omega
        have hw_eq : w = wmap.length + (w - oldAcc.length) := by omega
        conv_lhs => rw [hw_eq]
        rw [append_getD_right wmap newWires 0 (w - oldAcc.length)]
        simp only [newWires, List.getD_eq_getElem, List.length_map, List.length_range, hj,
          List.getElem_map, List.getElem_range]
        have hdrop := congrArg (fun l => l.getD (w - oldAcc.length) false) hs.2.2.2.2.2.2.2
        have hdrop_eq : ∀ (l : List Bool) (a b : ℕ), (l.drop a).getD b false = l.getD (a + b) false := by
          intro l a b; simp [List.getElem?_drop]
        rw [hdrop_eq] at hdrop
        conv_rhs => rw [show w = oldAcc.length + (w - oldAcc.length) by omega]
        rw [append_getD_right oldAcc _ false (w - oldAcc.length)]
        simpa [finOff, List.getD_eq_getElem, hj] using hdrop
    have hrec := ih old1 acc1 (wmap ++ newWires) (by simpa [hold1_len] using hwf.2) hfan_r
      (by simp [hlen, newWires, hold1_len]) hmap1 hsim1
    have hres_eq : compileTCLayers M newAcc.length wmap (layer :: rest) =
        (blk ++ (compileTCLayers M acc1.length (wmap ++ newWires) rest).1,
         (compileTCLayers M acc1.length (wmap ++ newWires) rest).2) := by
      simp only [compileTCLayers, blk, finOff, newWires, hacc1_len]
    dsimp only
    simp only [hres_eq, evalLayersAux_append, List.length_append,
      layersWF_append, List.all_append, Bool.and_eq_true]
    refine ⟨by have h1 := hs.1; have h2 := hrec.1; rw [h1, h2, List.length_cons]; ring, ?_,
      ⟨hs.2.2.1, by rw [← hacc1_len]; exact hrec.2.2.1⟩,
      ⟨hs.2.2.2.1, hrec.2.2.2.1⟩,
      ⟨hs.2.2.2.2.1, hrec.2.2.2.2.1⟩,
      hrec.2.2.2.2.2.1,
      fun w hw => by
        simpa [evalLayersAux, acc1, old1] using
          hrec.2.2.2.2.2.2.1 w (by simpa [evalLayersAux] using hw),
      fun w hw => by
        simpa [evalLayersAux, acc1, old1] using
          hrec.2.2.2.2.2.2.2 w (by simpa [evalLayersAux] using hw)⟩
    simp only [layersSize, List.map_append, List.map_cons, List.sum_append,
      List.sum_cons, List.length_cons] at hrec hs ⊢
    set S := layer.length + (rest.map List.length).sum
    set cl := Nat.clog 2 (M + 1)
    have hhead_le : (blk.map List.length).sum ≤
        2 + 13 * (2 * cl * (S * (M * (cl + 1))) + 2 * (cl + 1) * S) + S := by
      refine hs.2.1.trans ?_
      have hL : layer.length ≤ S := Nat.le_add_right _ _
      have hM1 : layer.length * (M * (cl + 1)) ≤ S * (M * (cl + 1)) := Nat.mul_le_mul_right _ hL
      have hM2 : 2 * cl * (layer.length * (M * (cl + 1))) ≤ 2 * cl * (S * (M * (cl + 1))) :=
        Nat.mul_le_mul_left _ hM1
      have hM3 : 2 * (cl + 1) * layer.length ≤ 2 * (cl + 1) * S := Nat.mul_le_mul_left _ hL
      linarith
    have htail_le : (rest.map List.length).sum ≤ S := Nat.le_add_left _ _
    have hrec_le : ((compileTCLayers M acc1.length (wmap ++ newWires) rest).1.map List.length).sum ≤
        rest.length * (2 + 13 * (2 * cl * (S * (M * (cl + 1))) + 2 * (cl + 1) * S) + S) := by
      refine hrec.2.1.trans (Nat.mul_le_mul_left _ ?_)
      have hM1 : (rest.map List.length).sum * (M * (cl + 1)) ≤ S * (M * (cl + 1)) :=
        Nat.mul_le_mul_right _ htail_le
      have hM2 : 2 * cl * ((rest.map List.length).sum * (M * (cl + 1))) ≤
          2 * cl * (S * (M * (cl + 1))) := Nat.mul_le_mul_left _ hM1
      have hM3 : 2 * (cl + 1) * (rest.map List.length).sum ≤ 2 * (cl + 1) * S :=
        Nat.mul_le_mul_left _ htail_le
      linarith
    linarith

private def stripEmptyLayers {n : ℕ} (ls : List (List (LayerGate n))) : List (List (LayerGate n)) :=
  ls.filter (fun l => !l.isEmpty)

private theorem stripEmptyLayers_spec {n : ℕ} (x : Fin n → Bool) (acc : List Bool)
    (ls : List (List (LayerGate n))) :
    evalLayersAux x acc (stripEmptyLayers ls) = evalLayersAux x acc ls ∧
    layersSize (stripEmptyLayers ls) = layersSize ls ∧
    (stripEmptyLayers ls).length ≤ ls.length ∧
    (stripEmptyLayers ls).length ≤ layersSize ls ∧
    layersMaxFanIn (stripEmptyLayers ls) ≤ layersMaxFanIn ls ∧
    (layersWF acc.length ls = true → layersWF acc.length (stripEmptyLayers ls) = true) := by
  induction ls generalizing acc with
  | nil => simp [stripEmptyLayers, evalLayersAux, layersSize, layersMaxFanIn, layersWF]
  | cons l rest ih =>
    by_cases he : l.isEmpty = true
    · have hl : l = [] := List.isEmpty_iff.mp he
      subst hl
      have hrec := ih acc
      refine ⟨by simpa [stripEmptyLayers, evalLayersAux] using hrec.1,
        by simpa [stripEmptyLayers, layersSize] using hrec.2.1,
        by simpa [stripEmptyLayers] using hrec.2.2.1.trans (Nat.le_succ _),
        by simpa [stripEmptyLayers, layersSize] using hrec.2.2.2.1,
        by simp only [stripEmptyLayers, List.filter_cons, List.isEmpty_nil, Bool.not_true,
             Bool.false_eq_true, ↓reduceIte, layersMaxFanIn, List.map_cons, List.foldr_cons]
           exact hrec.2.2.2.2.1.trans (le_max_right _ _),
        fun hwf => by
          simp only [layersWF, List.all_nil, Bool.true_and, List.length_nil, add_zero] at hwf
          simpa [stripEmptyLayers] using hrec.2.2.2.2.2 hwf⟩
    · have hne_b : l.isEmpty = false := Bool.eq_false_iff.mpr he
      have hne : 1 ≤ l.length := by
        cases l with
        | nil => simp at he
        | cons _ _ => simp
      have hrec := ih (acc ++ l.map (LayerGate.eval x acc))
      have hlen_acc : (acc ++ l.map (LayerGate.eval x acc)).length = acc.length + l.length := by simp
      refine ⟨by simpa [stripEmptyLayers, hne_b, evalLayersAux] using hrec.1,
        by simpa [stripEmptyLayers, hne_b, layersSize] using congrArg (l.length + ·) hrec.2.1,
        by simpa [stripEmptyLayers, hne_b] using Nat.add_le_add_right hrec.2.2.1 1,
        by simp only [stripEmptyLayers, List.filter_cons, hne_b, Bool.not_false, ↓reduceIte,
             List.length_cons, layersSize, List.map_cons, List.sum_cons]
           have h := hrec.2.2.2.1
           simp only [stripEmptyLayers, layersSize] at h
           omega,
        by simp only [stripEmptyLayers, List.filter_cons, hne_b, Bool.not_false, ↓reduceIte,
             layersMaxFanIn, List.map_cons, List.foldr_cons]
           exact max_le_max_left _ hrec.2.2.2.2.1,
        fun hwf => by
          simp only [layersWF, Bool.and_eq_true] at hwf
          simp only [stripEmptyLayers, List.filter_cons, hne_b, Bool.not_false, ↓reduceIte,
            layersWF, Bool.and_eq_true, hwf.1, true_and]
          simpa [stripEmptyLayers, hlen_acc] using hrec.2.2.2.2.2 (by simpa [hlen_acc] using hwf.2)⟩

/-- **Theorem (`[PROVED]`):** `TC^k ⊆ NC^(k+1)` via parallel carry-save adder tree and
ripple-carry threshold comparison (in particular, `TC⁰ ⊆ NC¹`). -/
theorem inTC_subset_inNC_succ {k : ℕ} {F : LangFamily} (h : InTC k F) : InNC (k + 1) F := by
  obtain ⟨p, c, hf⟩ := h
  let q : Polynomial ℕ := p * (2 + 13 * (2 * (p + 1) * (p * (p * (p + 2))) + 2 * (p + 2) * p) + p)
  obtain ⟨clog_c, hclog⟩ := clog_poly_le p
  refine ⟨q, 2 * c * (24 * clog_c + 24 * clog_c + 14) + 1, fun n => ?_⟩
  obtain ⟨C0, hsz0, hmax0, hdep0, hev0⟩ := hf n
  have hst := stripEmptyLayers_spec (fun _ : Fin n => false) (List.ofFn (fun _ : Fin n => false)) C0.layers
  let C : LayeredCircuit n :=
    { layers := stripEmptyLayers C0.layers
      out := C0.out
      wf := by simpa using hst.2.2.2.2.2 (by simpa using C0.wf)
      out_lt := by rw [hst.2.1]; exact C0.out_lt }
  have hsz : C.size ≤ p.eval n := by simpa [C, LayeredCircuit.size, hst.2.1] using hsz0
  have hmax : C.maxFanIn ≤ p.eval n := hst.2.2.2.2.1.trans hmax0
  have hdep : C.depth ≤ c * (Nat.clog 2 (n + 1)) ^ k + c := hst.2.2.1.trans hdep0
  have hdep_le_sz : C.depth ≤ C.size := by
    rw [LayeredCircuit.depth, LayeredCircuit.size]
    simpa [C, hst.2.1] using hst.2.2.2.1
  have hev : ∀ x, C.eval x = F n x := fun x => by
    have hs := (stripEmptyLayers_spec x (List.ofFn x) C0.layers).1
    exact (congrArg (fun l => l.getD C0.out false) hs).trans (hev0 x)
  let M := C.maxFanIn
  let wmap0 := List.range n
  let res := compileTCLayers M n wmap0 C.layers
  have hspec : ∀ x : Fin n → Bool,
      res.1.length = (24 * Nat.clog 2 (M + 1) + 14) * C.layers.length ∧
      layersSize res.1 ≤ C.depth * (2 + 13 * (2 * Nat.clog 2 (M + 1) * (C.size * (M * (Nat.clog 2 (M + 1) + 1))) + 2 * (Nat.clog 2 (M + 1) + 1) * C.size) + C.size) ∧
      layersWF n res.1 = true ∧
      res.1.all (fun l => l.all LayerGate.isBoundedFanIn2) = true ∧
      res.1.all (fun l => l.all LayerGate.isAC) = true ∧
      res.2.length = n + C.size ∧
      (∀ w < n + C.size, res.2.getD w 0 < n + layersSize res.1) ∧
      (evalLayersAux x (List.ofFn x) res.1).getD (res.2.getD C.out 0) false = C.eval x := by
    intro x
    have hs := compileTCLayers_spec x M (List.ofFn x) (List.ofFn x) wmap0 C.layers
      (by simpa using C.wf) le_rfl (by simp [wmap0])
      (fun w hw => by
        have hw' : w < n := by simpa using hw
        simp [wmap0, hw'])
      (fun w hw => by
        have hw' : w < n := by simpa using hw
        simp [wmap0, hw'])
    simp only [List.length_ofFn] at hs
    have hold : (evalLayersAux x (List.ofFn x) C.layers).length = n + C.size := by
      simp [evalLayersAux_length, LayeredCircuit.size]
    have hnew : (evalLayersAux x (List.ofFn x) res.1).length = n + layersSize res.1 := by
      simp [evalLayersAux_length]
    refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1,
      by rw [← hold]; exact hs.2.2.2.2.2.1,
      fun w hw => by rw [← hnew]; exact hs.2.2.2.2.2.2.1 w (by rw [hold]; exact hw),
      by simpa [LayeredCircuit.eval, LayeredCircuit.evalValues] using
           hs.2.2.2.2.2.2.2 C.out (by rw [hold]; exact C.out_lt)⟩
  have h0 := hspec (fun _ => false)
  let C' : LayeredCircuit n :=
    { layers := res.1
      out := res.2.getD C.out 0
      wf := h0.2.2.1
      out_lt := h0.2.2.2.2.2.2.1 C.out C.out_lt }
  refine ⟨C', h0.2.2.2.1, h0.2.2.2.2.1, ?_, ?_, fun x => (hspec x).2.2.2.2.2.2.2.trans (hev x)⟩
  · have hcl_le : Nat.clog 2 (M + 1) ≤ p.eval n + 1 :=
      (Nat.clog_le_iff_le_pow (by norm_num)).mpr
        ((show M + 1 ≤ p.eval n + 1 by omega).trans (le_of_lt Nat.lt_two_pow_self))
    have hcd : C.depth ≤ p.eval n := hdep_le_sz.trans hsz
    simp only [q, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_ofNat]
    refine h0.2.1.trans ?_
    have h1 : M * (Nat.clog 2 (M + 1) + 1) ≤ p.eval n * (p.eval n + 2) :=
      Nat.mul_le_mul hmax (by omega)
    have h2 : C.size * (M * (Nat.clog 2 (M + 1) + 1)) ≤ p.eval n * (p.eval n * (p.eval n + 2)) :=
      Nat.mul_le_mul hsz h1
    have h3 : 2 * Nat.clog 2 (M + 1) * (C.size * (M * (Nat.clog 2 (M + 1) + 1))) ≤
        2 * (p.eval n + 1) * (p.eval n * (p.eval n * (p.eval n + 2))) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hcl_le) h2
    have h4 : 2 * (Nat.clog 2 (M + 1) + 1) * C.size ≤ 2 * (p.eval n + 2) * p.eval n :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) hsz
    exact Nat.mul_le_mul hcd (by omega)
  · have hcl_b : Nat.clog 2 (M + 1) ≤ clog_c * Nat.clog 2 (n + 1) + clog_c :=
      (Nat.clog_mono_right 2 (by omega)).trans (hclog n)
    have hL_dep : C'.depth = (24 * Nat.clog 2 (M + 1) + 14) * C.depth := h0.1
    rw [hL_dep]
    set L := Nat.clog 2 (n + 1)
    by_cases hL : L = 0
    · simp only [hL, mul_zero, zero_add, zero_pow (Nat.succ_ne_zero k)] at hdep hcl_b ⊢
      have h0pow : 0 ^ k ≤ 1 := by cases k <;> simp
      have hdep0' : C.depth ≤ 2 * c := by
        calc C.depth ≤ c * 0 ^ k + c := hdep
          _ ≤ c * 1 + c := Nat.add_le_add_right (Nat.mul_le_mul_left c h0pow) c
          _ = 2 * c := by ring
      have hfac0 : 24 * Nat.clog 2 (M + 1) + 14 ≤ 24 * clog_c + 24 * clog_c + 14 := by omega
      calc (24 * Nat.clog 2 (M + 1) + 14) * C.depth
          ≤ (24 * clog_c + 24 * clog_c + 14) * (2 * c) := Nat.mul_le_mul hfac0 hdep0'
        _ = 2 * c * (24 * clog_c + 24 * clog_c + 14) := by ring
        _ ≤ 2 * c * (24 * clog_c + 24 * clog_c + 14) + 1 := Nat.le_succ _
    · have hL1 : 1 ≤ L := by omega
      have hLk : 1 ≤ L ^ k := Nat.one_le_pow k L hL1
      have hdep' : C.depth ≤ 2 * c * L ^ k := by
        calc C.depth ≤ c * L ^ k + c := hdep
          _ ≤ c * L ^ k + c * L ^ k :=
            Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left c hLk) _
          _ = 2 * c * L ^ k := by ring
      have hfac' : 24 * Nat.clog 2 (M + 1) + 14 ≤ (48 * clog_c + 14) * L := by
        have hcl_l : clog_c * L + clog_c ≤ 2 * clog_c * L := by
          calc clog_c * L + clog_c
              ≤ clog_c * L + clog_c * L :=
                Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left clog_c hL1) _
            _ = 2 * clog_c * L := by ring
        calc 24 * Nat.clog 2 (M + 1) + 14
            ≤ 24 * (2 * clog_c * L) + 14 * L :=
              Nat.add_le_add (Nat.mul_le_mul_left 24 (hcl_b.trans hcl_l))
                (by simpa using Nat.mul_le_mul_left 14 hL1)
          _ = (48 * clog_c + 14) * L := by ring
      calc (24 * Nat.clog 2 (M + 1) + 14) * C.depth
          ≤ ((48 * clog_c + 14) * L) * (2 * c * L ^ k) := Nat.mul_le_mul hfac' hdep'
        _ = 2 * c * (24 * clog_c + 24 * clog_c + 14) * L ^ (k + 1) := by rw [pow_succ]; ring
        _ ≤ (2 * c * (24 * clog_c + 24 * clog_c + 14) + 1) * L ^ (k + 1) +
            (2 * c * (24 * clog_c + 24 * clog_c + 14) + 1) :=
            (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (Nat.le_add_right _ _)

/-- **Corollary (`[PROVED]`):** `NC = AC`. -/
theorem inNC_union_eq_inAC_union (F : LangFamily) : InNC_union F ↔ InAC_union F := by
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, inNC_subset_inAC hk⟩
  · rintro ⟨k, hk⟩; exact ⟨k + 1, inAC_subset_inNC_succ hk⟩

/-- **Corollary (`[PROVED]`):** `NC = TC`. -/
theorem inNC_union_eq_inTC_union (F : LangFamily) : InNC_union F ↔ InTC_union F := by
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, inAC_subset_inTC (inNC_subset_inAC hk)⟩
  · rintro ⟨k, hk⟩; exact ⟨k + 1, inTC_subset_inNC_succ hk⟩

/-! ### Bridge from `BoolFormula` to `NC^1` and from `NC` to `InPPoly` -/

/-- Merge two layered circuits in parallel and combine their outputs with a single binary gate. -/
def remapLayer {n : ℕ} (wmap : List ℕ) (l : List (LayerGate n)) : List (LayerGate n) :=
  l.map (LayerGate.remap wmap)

def zipParLayers {n : ℕ} (off : ℕ) (wm₁ wm₂ : List ℕ) :
    List (List (LayerGate n)) → List (List (LayerGate n)) →
    List (List (LayerGate n)) × List ℕ × List ℕ
  | [], [] => ([], wm₁, wm₂)
  | l₁ :: r₁, [] =>
    let m₁ := remapLayer wm₁ l₁
    let nw₁ := (List.range m₁.length).map (off + ·)
    let p := zipParLayers (off + m₁.length) (wm₁ ++ nw₁) wm₂ r₁ []
    (m₁ :: p.1, p.2.1, p.2.2)
  | [], l₂ :: r₂ =>
    let m₂ := remapLayer wm₂ l₂
    let nw₂ := (List.range m₂.length).map (off + ·)
    let p := zipParLayers (off + m₂.length) wm₁ (wm₂ ++ nw₂) [] r₂
    (m₂ :: p.1, p.2.1, p.2.2)
  | l₁ :: r₁, l₂ :: r₂ =>
    let m₁ := remapLayer wm₁ l₁
    let m₂ := remapLayer wm₂ l₂
    let nw₁ := (List.range m₁.length).map (off + ·)
    let nw₂ := (List.range m₂.length).map (off + m₁.length + ·)
    let p := zipParLayers (off + m₁.length + m₂.length) (wm₁ ++ nw₁) (wm₂ ++ nw₂) r₁ r₂
    ((m₁ ++ m₂) :: p.1, p.2.1, p.2.2)

private theorem zipParLayers_spec {n : ℕ} (x : Fin n → Bool)
    (acc acc₁ acc₂ : List Bool) (wm₁ wm₂ : List ℕ)
    (ls₁ ls₂ : List (List (LayerGate n)))
    (hwf₁ : layersWF acc₁.length ls₁ = true) (hwf₂ : layersWF acc₂.length ls₂ = true)
    (hb₁ : ls₁.all (fun l => l.all LayerGate.isBoundedFanIn2) = true)
    (hb₂ : ls₂.all (fun l => l.all LayerGate.isBoundedFanIn2) = true)
    (ha₁ : ls₁.all (fun l => l.all LayerGate.isAC) = true)
    (ha₂ : ls₂.all (fun l => l.all LayerGate.isAC) = true)
    (hl₁ : wm₁.length = acc₁.length) (hl₂ : wm₂.length = acc₂.length)
    (hm₁ : ∀ w < acc₁.length, wm₁.getD w 0 < acc.length)
    (hm₂ : ∀ w < acc₂.length, wm₂.getD w 0 < acc.length)
    (hs₁ : ∀ w < acc₁.length, acc.getD (wm₁.getD w 0) false = acc₁.getD w false)
    (hs₂ : ∀ w < acc₂.length, acc.getD (wm₂.getD w 0) false = acc₂.getD w false) :
    let res := zipParLayers acc.length wm₁ wm₂ ls₁ ls₂
    let fin := evalLayersAux x acc res.1
    let f₁ := evalLayersAux x acc₁ ls₁
    let f₂ := evalLayersAux x acc₂ ls₂
    res.1.length = max ls₁.length ls₂.length ∧
    layersSize res.1 = layersSize ls₁ + layersSize ls₂ ∧
    layersWF acc.length res.1 = true ∧
    res.1.all (fun l => l.all LayerGate.isBoundedFanIn2) = true ∧
    res.1.all (fun l => l.all LayerGate.isAC) = true ∧
    res.2.1.length = f₁.length ∧ res.2.2.length = f₂.length ∧
    (∀ w < f₁.length, res.2.1.getD w 0 < fin.length) ∧
    (∀ w < f₂.length, res.2.2.getD w 0 < fin.length) ∧
    (∀ w < f₁.length, fin.getD (res.2.1.getD w 0) false = f₁.getD w false) ∧
    (∀ w < f₂.length, fin.getD (res.2.2.getD w 0) false = f₂.getD w false) := by
  induction ls₁ generalizing acc acc₁ acc₂ wm₁ wm₂ ls₂ with
  | nil =>
    induction ls₂ generalizing acc acc₁ acc₂ wm₁ wm₂ with
    | nil =>
      simp only [zipParLayers, evalLayersAux, layersSize, layersWF, List.length_nil, max_self,
        List.all_nil]
      exact ⟨trivial, rfl, trivial, trivial, trivial, hl₁, hl₂, hm₁, hm₂, hs₁, hs₂⟩
    | cons l₂ r₂ ih₂ =>
      simp only [layersWF, List.all_cons, Bool.and_eq_true, List.all_eq_true] at hwf₂ hb₂ ha₂
      set m₂ := remapLayer wm₂ l₂
      set nw₂ := (List.range m₂.length).map (acc.length + ·)
      set acc' := acc ++ m₂.map (LayerGate.eval x acc)
      set acc₂' := acc₂ ++ l₂.map (LayerGate.eval x acc₂)
      have hm2_len : m₂.length = l₂.length := by simp [m₂, remapLayer]
      have hacc'_len : acc'.length = acc.length + m₂.length := by simp [acc']
      have hacc2'_len : acc₂'.length = acc₂.length + l₂.length := by simp [acc₂']
      have hev_m2 : m₂.map (LayerGate.eval x acc) = l₂.map (LayerGate.eval x acc₂) := by
        simp only [m₂, remapLayer, List.map_map]
        exact List.map_congr_left (fun g hg => LayerGate.eval_remap x acc₂ acc wm₂ g (hwf₂.1 g hg) hs₂)
      have hrec := ih₂ acc' acc₁ acc₂' wm₁ (wm₂ ++ nw₂)
        hwf₁ (by simpa [hacc2'_len] using hwf₂.2)
        (by simpa [List.all_eq_true] using hb₂.2)
        (by simpa [List.all_eq_true] using ha₂.2)
        hl₁ (by simp [hl₂, nw₂, hm2_len, hacc2'_len])
        (fun w hw => lt_of_lt_of_le (hm₁ w hw) (by rw [hacc'_len]; omega))
        (fun w hw => by
          by_cases h : w < acc₂.length
          · rw [append_getD_left wm₂ nw₂ 0 (by omega)]
            exact lt_of_lt_of_le (hm₂ w h) (by rw [hacc'_len]; omega)
          · have hj : w - acc₂.length < m₂.length := by omega
            have hw_eq : w = wm₂.length + (w - acc₂.length) := by omega
            conv_lhs => rw [hw_eq]
            rw [append_getD_right wm₂ nw₂ 0 (w - acc₂.length)]
            simp only [nw₂, List.getD_eq_getElem, List.length_map, List.length_range, hj,
              List.getElem_map, List.getElem_range]
            rw [hacc'_len]; omega)
        (fun w hw => by rw [append_getD_left acc _ false (hm₁ w hw), hs₁ w hw])
        (fun w hw => by
          by_cases h : w < acc₂.length
          · rw [append_getD_left wm₂ nw₂ 0 (by omega),
              append_getD_left acc _ false (hm₂ w h), hs₂ w h,
              append_getD_left acc₂ _ false h]
          · have hj : w - acc₂.length < m₂.length := by omega
            have hw_eq1 : w = wm₂.length + (w - acc₂.length) := by omega
            have hw_eq2 : w = acc₂.length + (w - acc₂.length) := by omega
            conv_lhs => rw [hw_eq1]
            conv_rhs => rw [hw_eq2]
            rw [append_getD_right wm₂ nw₂ 0 (w - acc₂.length)]
            simp only [nw₂, List.getD_eq_getElem, List.length_map, List.length_range, hj,
              List.getElem_map, List.getElem_range]
            rw [append_getD_right acc _ false (w - acc₂.length),
              append_getD_right acc₂ _ false (w - acc₂.length), hev_m2])
      have hres_eq : zipParLayers acc.length wm₁ wm₂ [] (l₂ :: r₂) =
          (m₂ :: (zipParLayers acc'.length wm₁ (wm₂ ++ nw₂) [] r₂).1,
           (zipParLayers acc'.length wm₁ (wm₂ ++ nw₂) [] r₂).2.1,
           (zipParLayers acc'.length wm₁ (wm₂ ++ nw₂) [] r₂).2.2) := by
        simp only [zipParLayers, m₂, nw₂, hacc'_len]
      dsimp only at hrec ⊢
      rw [hres_eq]
      refine ⟨by simp only [List.length_cons, List.length_nil, hrec.1, Nat.zero_max],
        by have hsz := hrec.2.1
           simp only [layersSize, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
             zero_add, hm2_len] at hsz ⊢
           omega,
        by simp only [layersWF, Bool.and_eq_true, List.all_eq_true, m₂, remapLayer, List.mem_map]
           exact ⟨fun _ ⟨g, hg, hge⟩ => hge ▸ LayerGate.remap_refsLt acc₂.length acc.length wm₂ g
             (hwf₂.1 g hg) hm₂, by simpa [← hacc'_len, ← hm2_len] using hrec.2.2.1⟩,
        by simp only [List.all_cons, Bool.and_eq_true, List.all_eq_true, m₂, remapLayer, List.mem_map]
           exact ⟨fun _ ⟨g, hg, hge⟩ => hge ▸ by simpa [LayerGate.remap_isBoundedFanIn2] using hb₂.1 g hg,
             by simpa [List.all_eq_true] using hrec.2.2.2.1⟩,
        by simp only [List.all_cons, Bool.and_eq_true, List.all_eq_true, m₂, remapLayer, List.mem_map]
           exact ⟨fun _ ⟨g, hg, hge⟩ => hge ▸ by simpa [LayerGate.remap_isAC] using ha₂.1 g hg,
             by simpa [List.all_eq_true] using hrec.2.2.2.2.1⟩,
        hrec.2.2.2.2.2.1, hrec.2.2.2.2.2.2.1, hrec.2.2.2.2.2.2.2.1, hrec.2.2.2.2.2.2.2.2.1,
        hrec.2.2.2.2.2.2.2.2.2.1, hrec.2.2.2.2.2.2.2.2.2.2⟩
  | cons l₁ r₁ ih₁ =>
    cases ls₂ with
    | nil =>
      simp only [layersWF, List.all_cons, Bool.and_eq_true, List.all_eq_true] at hwf₁ hb₁ ha₁
      set m₁ := remapLayer wm₁ l₁
      set nw₁ := (List.range m₁.length).map (acc.length + ·)
      set acc' := acc ++ m₁.map (LayerGate.eval x acc)
      set acc₁' := acc₁ ++ l₁.map (LayerGate.eval x acc₁)
      have hm1_len : m₁.length = l₁.length := by simp [m₁, remapLayer]
      have hacc'_len : acc'.length = acc.length + m₁.length := by simp [acc']
      have hacc1'_len : acc₁'.length = acc₁.length + l₁.length := by simp [acc₁']
      have hev_m1 : m₁.map (LayerGate.eval x acc) = l₁.map (LayerGate.eval x acc₁) := by
        simp only [m₁, remapLayer, List.map_map]
        exact List.map_congr_left (fun g hg => LayerGate.eval_remap x acc₁ acc wm₁ g (hwf₁.1 g hg) hs₁)
      have hrec := ih₁ acc' acc₁' acc₂ (wm₁ ++ nw₁) wm₂ []
        (by simpa [hacc1'_len] using hwf₁.2) rfl
        (by simpa [List.all_eq_true] using hb₁.2) rfl
        (by simpa [List.all_eq_true] using ha₁.2) rfl
        (by simp [hl₁, nw₁, hm1_len, hacc1'_len]) hl₂
        (fun w hw => by
          by_cases h : w < acc₁.length
          · rw [append_getD_left wm₁ nw₁ 0 (by omega)]
            exact lt_of_lt_of_le (hm₁ w h) (by rw [hacc'_len]; omega)
          · have hj : w - acc₁.length < m₁.length := by omega
            have hw_eq : w = wm₁.length + (w - acc₁.length) := by omega
            conv_lhs => rw [hw_eq]
            rw [append_getD_right wm₁ nw₁ 0 (w - acc₁.length)]
            simp only [nw₁, List.getD_eq_getElem, List.length_map, List.length_range, hj,
              List.getElem_map, List.getElem_range]
            rw [hacc'_len]; omega)
        (fun w hw => lt_of_lt_of_le (hm₂ w hw) (by rw [hacc'_len]; omega))
        (fun w hw => by
          by_cases h : w < acc₁.length
          · rw [append_getD_left wm₁ nw₁ 0 (by omega),
              append_getD_left acc _ false (hm₁ w h), hs₁ w h,
              append_getD_left acc₁ _ false h]
          · have hj : w - acc₁.length < m₁.length := by omega
            have hw_eq1 : w = wm₁.length + (w - acc₁.length) := by omega
            have hw_eq2 : w = acc₁.length + (w - acc₁.length) := by omega
            conv_lhs => rw [hw_eq1]
            conv_rhs => rw [hw_eq2]
            rw [append_getD_right wm₁ nw₁ 0 (w - acc₁.length)]
            simp only [nw₁, List.getD_eq_getElem, List.length_map, List.length_range, hj,
              List.getElem_map, List.getElem_range]
            rw [append_getD_right acc _ false (w - acc₁.length),
              append_getD_right acc₁ _ false (w - acc₁.length), hev_m1])
        (fun w hw => by rw [append_getD_left acc _ false (hm₂ w hw), hs₂ w hw])
      have hres_eq : zipParLayers acc.length wm₁ wm₂ (l₁ :: r₁) [] =
          (m₁ :: (zipParLayers acc'.length (wm₁ ++ nw₁) wm₂ r₁ []).1,
           (zipParLayers acc'.length (wm₁ ++ nw₁) wm₂ r₁ []).2.1,
           (zipParLayers acc'.length (wm₁ ++ nw₁) wm₂ r₁ []).2.2) := by
        simp only [zipParLayers, m₁, nw₁, hacc'_len]
      dsimp only at hrec ⊢
      rw [hres_eq]
      refine ⟨by simp only [List.length_cons, List.length_nil, hrec.1, Nat.max_zero],
        by have hsz := hrec.2.1
           simp only [layersSize, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
             add_zero, hm1_len] at hsz ⊢
           omega,
        by simp only [layersWF, Bool.and_eq_true, List.all_eq_true, m₁, remapLayer, List.mem_map]
           exact ⟨fun _ ⟨g, hg, hge⟩ => hge ▸ LayerGate.remap_refsLt acc₁.length acc.length wm₁ g
             (hwf₁.1 g hg) hm₁, by simpa [← hacc'_len, ← hm1_len] using hrec.2.2.1⟩,
        by simp only [List.all_cons, Bool.and_eq_true, List.all_eq_true, m₁, remapLayer, List.mem_map]
           exact ⟨fun _ ⟨g, hg, hge⟩ => hge ▸ by simpa [LayerGate.remap_isBoundedFanIn2] using hb₁.1 g hg,
             by simpa [List.all_eq_true] using hrec.2.2.2.1⟩,
        by simp only [List.all_cons, Bool.and_eq_true, List.all_eq_true, m₁, remapLayer, List.mem_map]
           exact ⟨fun _ ⟨g, hg, hge⟩ => hge ▸ by simpa [LayerGate.remap_isAC] using ha₁.1 g hg,
             by simpa [List.all_eq_true] using hrec.2.2.2.2.1⟩,
        hrec.2.2.2.2.2.1, hrec.2.2.2.2.2.2.1, hrec.2.2.2.2.2.2.2.1, hrec.2.2.2.2.2.2.2.2.1,
        hrec.2.2.2.2.2.2.2.2.2.1, hrec.2.2.2.2.2.2.2.2.2.2⟩
    | cons l₂ r₂ =>
      simp only [layersWF, List.all_cons, Bool.and_eq_true, List.all_eq_true] at hwf₁ hwf₂ hb₁ hb₂ ha₁ ha₂
      set m₁ := remapLayer wm₁ l₁
      set m₂ := remapLayer wm₂ l₂
      set nw₁ := (List.range m₁.length).map (acc.length + ·)
      set nw₂ := (List.range m₂.length).map (acc.length + m₁.length + ·)
      set acc' := acc ++ (m₁ ++ m₂).map (LayerGate.eval x acc)
      set acc₁' := acc₁ ++ l₁.map (LayerGate.eval x acc₁)
      set acc₂' := acc₂ ++ l₂.map (LayerGate.eval x acc₂)
      have hm1_len : m₁.length = l₁.length := by simp [m₁, remapLayer]
      have hm2_len : m₂.length = l₂.length := by simp [m₂, remapLayer]
      have hacc'_len : acc'.length = acc.length + m₁.length + m₂.length := by simp [acc']; omega
      have hacc1'_len : acc₁'.length = acc₁.length + l₁.length := by simp [acc₁']
      have hacc2'_len : acc₂'.length = acc₂.length + l₂.length := by simp [acc₂']
      have hev_m1 : m₁.map (LayerGate.eval x acc) = l₁.map (LayerGate.eval x acc₁) := by
        simp only [m₁, remapLayer, List.map_map]
        exact List.map_congr_left (fun g hg => LayerGate.eval_remap x acc₁ acc wm₁ g (hwf₁.1 g hg) hs₁)
      have hev_m2 : m₂.map (LayerGate.eval x acc) = l₂.map (LayerGate.eval x acc₂) := by
        simp only [m₂, remapLayer, List.map_map]
        exact List.map_congr_left (fun g hg => LayerGate.eval_remap x acc₂ acc wm₂ g (hwf₂.1 g hg) hs₂)
      have hrec := ih₁ acc' acc₁' acc₂' (wm₁ ++ nw₁) (wm₂ ++ nw₂) r₂
        (by simpa [hacc1'_len] using hwf₁.2) (by simpa [hacc2'_len] using hwf₂.2)
        (by simpa [List.all_eq_true] using hb₁.2) (by simpa [List.all_eq_true] using hb₂.2)
        (by simpa [List.all_eq_true] using ha₁.2) (by simpa [List.all_eq_true] using ha₂.2)
        (by simp [hl₁, nw₁, hm1_len, hacc1'_len]) (by simp [hl₂, nw₂, hm2_len, hacc2'_len])
        (fun w hw => by
          by_cases h : w < acc₁.length
          · rw [append_getD_left wm₁ nw₁ 0 (by omega)]
            exact lt_of_lt_of_le (hm₁ w h) (by rw [hacc'_len]; omega)
          · have hj : w - acc₁.length < m₁.length := by omega
            have hw_eq : w = wm₁.length + (w - acc₁.length) := by omega
            conv_lhs => rw [hw_eq]
            rw [append_getD_right wm₁ nw₁ 0 (w - acc₁.length)]
            simp only [nw₁, List.getD_eq_getElem, List.length_map, List.length_range, hj,
              List.getElem_map, List.getElem_range]
            rw [hacc'_len]; omega)
        (fun w hw => by
          by_cases h : w < acc₂.length
          · rw [append_getD_left wm₂ nw₂ 0 (by omega)]
            exact lt_of_lt_of_le (hm₂ w h) (by rw [hacc'_len]; omega)
          · have hj : w - acc₂.length < m₂.length := by omega
            have hw_eq : w = wm₂.length + (w - acc₂.length) := by omega
            conv_lhs => rw [hw_eq]
            rw [append_getD_right wm₂ nw₂ 0 (w - acc₂.length)]
            simp only [nw₂, List.getD_eq_getElem, List.length_map, List.length_range, hj,
              List.getElem_map, List.getElem_range]
            rw [hacc'_len]; omega)
        (fun w hw => by
          by_cases h : w < acc₁.length
          · rw [append_getD_left wm₁ nw₁ 0 (by omega), append_getD_left acc _ false (hm₁ w h),
              hs₁ w h, append_getD_left acc₁ _ false h]
          · have hj : w - acc₁.length < m₁.length := by omega
            have hw_eq1 : w = wm₁.length + (w - acc₁.length) := by omega
            have hw_eq2 : w = acc₁.length + (w - acc₁.length) := by omega
            conv_lhs => rw [hw_eq1]
            conv_rhs => rw [hw_eq2]
            rw [append_getD_right wm₁ nw₁ 0 (w - acc₁.length)]
            simp only [nw₁, List.getD_eq_getElem, List.length_map, List.length_range, hj,
              List.getElem_map, List.getElem_range]
            rw [append_getD_right acc _ false (w - acc₁.length), List.map_append,
              append_getD_left _ _ false (by simp; exact hj),
              append_getD_right acc₁ _ false (w - acc₁.length), hev_m1])
        (fun w hw => by
          by_cases h : w < acc₂.length
          · rw [append_getD_left wm₂ nw₂ 0 (by omega), append_getD_left acc _ false (hm₂ w h),
              hs₂ w h, append_getD_left acc₂ _ false h]
          · have hj : w - acc₂.length < m₂.length := by omega
            have hw_eq1 : w = wm₂.length + (w - acc₂.length) := by omega
            have hw_eq2 : w = acc₂.length + (w - acc₂.length) := by omega
            conv_lhs => rw [hw_eq1]
            conv_rhs => rw [hw_eq2]
            rw [append_getD_right wm₂ nw₂ 0 (w - acc₂.length)]
            simp only [nw₂, List.getD_eq_getElem, List.length_map, List.length_range, hj,
              List.getElem_map, List.getElem_range]
            rw [show acc.length + m₁.length + (w - acc₂.length) =
                  acc.length + (m₁.length + (w - acc₂.length)) by omega,
              append_getD_right acc _ false (m₁.length + (w - acc₂.length)), List.map_append,
              show m₁.length + (w - acc₂.length) =
                  (m₁.map (LayerGate.eval x acc)).length + (w - acc₂.length) by simp,
              append_getD_right (m₁.map (LayerGate.eval x acc)) _ false (w - acc₂.length),
              append_getD_right acc₂ _ false (w - acc₂.length), hev_m2])
      have hres_eq : zipParLayers acc.length wm₁ wm₂ (l₁ :: r₁) (l₂ :: r₂) =
          ((m₁ ++ m₂) :: (zipParLayers acc'.length (wm₁ ++ nw₁) (wm₂ ++ nw₂) r₁ r₂).1,
           (zipParLayers acc'.length (wm₁ ++ nw₁) (wm₂ ++ nw₂) r₁ r₂).2.1,
           (zipParLayers acc'.length (wm₁ ++ nw₁) (wm₂ ++ nw₂) r₁ r₂).2.2) := by
        simp only [zipParLayers, m₁, m₂, nw₁, nw₂, hacc'_len]
      dsimp only at hrec ⊢
      rw [hres_eq]
      refine ⟨by simp only [List.length_cons, hrec.1, Nat.succ_max_succ],
        by have hsz := hrec.2.1
           simp only [layersSize, List.map_cons, List.sum_cons, List.length_append,
             hm1_len, hm2_len] at hsz ⊢
           omega,
        by simp only [layersWF, List.all_append, Bool.and_eq_true, List.all_eq_true,
             m₁, m₂, remapLayer, List.mem_map]
           exact ⟨⟨fun _ ⟨g, hg, hge⟩ => hge ▸ LayerGate.remap_refsLt acc₁.length acc.length wm₁ g
               (hwf₁.1 g hg) hm₁,
             fun _ ⟨g, hg, hge⟩ => hge ▸ LayerGate.remap_refsLt acc₂.length acc.length wm₂ g
               (hwf₂.1 g hg) hm₂⟩,
             by have hwf_rec : layersWF acc'.length
                    (zipParLayers acc'.length (wm₁ ++ nw₁) (wm₂ ++ nw₂) r₁ r₂).1 = true := hrec.2.2.1
                have heq_len : acc.length + (List.map (LayerGate.remap wm₁) l₁ ++
                    List.map (LayerGate.remap wm₂) l₂).length = acc'.length := by
                  simp [hacc'_len, hm1_len, hm2_len, Nat.add_assoc]
                rw [heq_len]
                exact hwf_rec⟩,
        by simp only [List.all_cons, List.all_append, Bool.and_eq_true, List.all_eq_true,
             m₁, m₂, remapLayer, List.mem_map]
           exact ⟨⟨fun _ ⟨g, hg, hge⟩ => hge ▸ by simpa [LayerGate.remap_isBoundedFanIn2] using hb₁.1 g hg,
             fun _ ⟨g, hg, hge⟩ => hge ▸ by simpa [LayerGate.remap_isBoundedFanIn2] using hb₂.1 g hg⟩,
             by simpa [List.all_eq_true] using hrec.2.2.2.1⟩,
        by simp only [List.all_cons, List.all_append, Bool.and_eq_true, List.all_eq_true,
             m₁, m₂, remapLayer, List.mem_map]
           exact ⟨⟨fun _ ⟨g, hg, hge⟩ => hge ▸ by simpa [LayerGate.remap_isAC] using ha₁.1 g hg,
             fun _ ⟨g, hg, hge⟩ => hge ▸ by simpa [LayerGate.remap_isAC] using ha₂.1 g hg⟩,
             by simpa [List.all_eq_true] using hrec.2.2.2.2.1⟩,
        hrec.2.2.2.2.2.1, hrec.2.2.2.2.2.2.1, hrec.2.2.2.2.2.2.2.1, hrec.2.2.2.2.2.2.2.2.1,
        hrec.2.2.2.2.2.2.2.2.2.1, hrec.2.2.2.2.2.2.2.2.2.2⟩

/-- Combine two bounded-fan-in `AC` circuits in parallel with a binary `and` or `or` gate. -/
def LayeredCircuit.zipPar {n : ℕ} (isOr : Bool) (C₁ C₂ : LayeredCircuit n)
    (hb₁ : C₁.isBoundedFanIn2 = true) (hb₂ : C₂.isBoundedFanIn2 = true)
    (ha₁ : C₁.isAC = true) (ha₂ : C₂.isAC = true) : LayeredCircuit n :=
  let res := zipParLayers n (List.range n) (List.range n) C₁.layers C₂.layers
  let off := n + layersSize res.1
  let w1 := res.2.1.getD C₁.out 0
  let w2 := res.2.2.getD C₂.out 0
  let g := if isOr then LayerGate.or [w1, w2] else LayerGate.and [w1, w2]
  { layers := res.1 ++ [[g]]
    out := off
    wf := by
      let x0 : Fin n → Bool := fun _ => false
      have hs := zipParLayers_spec x0 (List.ofFn x0) (List.ofFn x0) (List.ofFn x0)
        (List.range n) (List.range n) C₁.layers C₂.layers
        (by simpa using C₁.wf) (by simpa using C₂.wf) hb₁ hb₂ ha₁ ha₂
        (by simp) (by simp)
        (fun w hw => by
          have hw' : w < n := by simpa using hw
          simp [hw'])
        (fun w hw => by
          have hw' : w < n := by simpa using hw
          simp [hw'])
        (fun w hw => by
          have hw' : w < n := by simpa using hw
          simp [hw'])
        (fun w hw => by
          have hw' : w < n := by simpa using hw
          simp [hw'])
      simp only [List.length_ofFn] at hs
      have hl1 : (evalLayersAux x0 (List.ofFn x0) C₁.layers).length = n + C₁.size := by
        simp [evalLayersAux_length, size]
      have hl2 : (evalLayersAux x0 (List.ofFn x0) C₂.layers).length = n + C₂.size := by
        simp [evalLayersAux_length, size]
      have hfin : (evalLayersAux x0 (List.ofFn x0) res.1).length = off := by
        simp [off, evalLayersAux_length]
      have hw1 : w1 < off := by rw [← hfin]; exact hs.2.2.2.2.2.2.2.1 C₁.out (by rw [hl1]; exact C₁.out_lt)
      have hw2 : w2 < off := by rw [← hfin]; exact hs.2.2.2.2.2.2.2.2.1 C₂.out (by rw [hl2]; exact C₂.out_lt)
      rw [layersWF_append]
      simp only [Bool.and_eq_true, layersWF, List.all_cons, List.all_nil, Bool.and_true]
      refine ⟨by simpa [evalLayersAux_length, off] using hs.2.2.1, ?_⟩
      cases isOr <;> simp [g, LayerGate.refsLt, off, hw1, hw2]
    out_lt := by simp [off, layersSize] }

theorem LayeredCircuit.zipPar_spec {n : ℕ} (isOr : Bool) (C₁ C₂ : LayeredCircuit n)
    (hb₁ : C₁.isBoundedFanIn2 = true) (hb₂ : C₂.isBoundedFanIn2 = true)
    (ha₁ : C₁.isAC = true) (ha₂ : C₂.isAC = true) :
    let C := LayeredCircuit.zipPar isOr C₁ C₂ hb₁ hb₂ ha₁ ha₂
    C.depth = max C₁.depth C₂.depth + 1 ∧
    C.size = C₁.size + C₂.size + 1 ∧
    C.isBoundedFanIn2 = true ∧
    C.isAC = true ∧
    ∀ x, C.eval x = if isOr then C₁.eval x || C₂.eval x else C₁.eval x && C₂.eval x := by
  have haux : ∀ x : Fin n → Bool,
      let res := zipParLayers n (List.range n) (List.range n) C₁.layers C₂.layers
      res.1.length = max C₁.layers.length C₂.layers.length ∧
      layersSize res.1 = C₁.size + C₂.size ∧
      res.1.all (fun l => l.all LayerGate.isBoundedFanIn2) = true ∧
      res.1.all (fun l => l.all LayerGate.isAC) = true ∧
      (LayeredCircuit.zipPar isOr C₁ C₂ hb₁ hb₂ ha₁ ha₂).eval x =
        if isOr then C₁.eval x || C₂.eval x else C₁.eval x && C₂.eval x := by
    intro x
    have hs := zipParLayers_spec x (List.ofFn x) (List.ofFn x) (List.ofFn x)
      (List.range n) (List.range n) C₁.layers C₂.layers
      (by simpa using C₁.wf) (by simpa using C₂.wf) hb₁ hb₂ ha₁ ha₂
      (by simp) (by simp)
      (fun w hw => by
        have hw' : w < n := by simpa using hw
        simp [hw'])
      (fun w hw => by
        have hw' : w < n := by simpa using hw
        simp [hw'])
      (fun w hw => by
        have hw' : w < n := by simpa using hw
        simp [hw'])
      (fun w hw => by
        have hw' : w < n := by simpa using hw
        simp [hw'])
    simp only [List.length_ofFn] at hs
    have hl1 : (evalLayersAux x (List.ofFn x) C₁.layers).length = n + C₁.size := by
      simp [evalLayersAux_length, size]
    have hl2 : (evalLayersAux x (List.ofFn x) C₂.layers).length = n + C₂.size := by
      simp [evalLayersAux_length, size]
    refine ⟨hs.1, hs.2.1, hs.2.2.2.1, hs.2.2.2.2.1, ?_⟩
    simp only [eval, evalValues, zipPar, evalLayersAux_append, evalLayersAux]
    set res := zipParLayers n (List.range n) (List.range n) C₁.layers C₂.layers
    set fin := evalLayersAux x (List.ofFn x) res.1
    have hfin_len : fin.length = n + layersSize res.1 := by simp [fin, evalLayersAux_length]
    rw [show n + layersSize res.1 = fin.length + 0 by omega, append_getD_right fin _ false 0]
    have he1 : fin.getD (res.2.1.getD C₁.out 0) false = C₁.eval x := by
      simpa [eval, evalValues] using hs.2.2.2.2.2.2.2.2.2.1 C₁.out (by rw [hl1]; exact C₁.out_lt)
    have he2 : fin.getD (res.2.2.getD C₂.out 0) false = C₂.eval x := by
      simpa [eval, evalValues] using hs.2.2.2.2.2.2.2.2.2.2 C₂.out (by rw [hl2]; exact C₂.out_lt)
    cases isOr <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
      List.getD_cons_zero, LayerGate.eval, List.all_cons, List.all_nil, List.any_cons,
      List.any_nil, Bool.and_true, Bool.or_false, he1, he2] <;> rfl
  have h0 := haux (fun _ => false)
  refine ⟨by simp [depth, zipPar, h0.1],
    by have hsz := h0.2.1
       simp only [size, zipPar, layersSize, List.map_append, List.map_cons, List.map_nil,
         List.sum_append, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil,
         add_zero] at hsz ⊢
       omega,
    ?_, ?_, fun x => (haux x).2.2.2.2⟩
  · simp only [isBoundedFanIn2, zipPar, List.all_append, List.all_cons, List.all_nil,
      Bool.and_eq_true, Bool.and_true]
    exact ⟨h0.2.2.1, by cases isOr <;> simp [LayerGate.isBoundedFanIn2]⟩
  · simp only [isAC, zipPar, List.all_append, List.all_cons, List.all_nil,
      Bool.and_eq_true, Bool.and_true]
    exact ⟨h0.2.2.2.1, by cases isOr <;> simp [LayerGate.isAC]⟩

/-- Append a single negation layer to a layered circuit. -/
def LayeredCircuit.notCircuit {n : ℕ} (C : LayeredCircuit n) : LayeredCircuit n where
  layers := C.layers ++ [[.not C.out]]
  out := n + C.size
  wf := by
    rw [layersWF_append]
    simp only [Bool.and_eq_true, C.wf, layersWF, List.all_cons, List.all_nil, Bool.and_true,
      LayerGate.refsLt, decide_eq_true_eq, true_and]
    exact C.out_lt
  out_lt := by simp [size, layersSize]

/-- Compile any `BoolFormula` directly into a bounded-fan-in `AC` `LayeredCircuit`. -/
def BoolFormula.toLayeredCircuit {n : ℕ} :
    BoolFormula n → { C : LayeredCircuit n // C.isBoundedFanIn2 = true ∧ C.isAC = true }
  | .const b => ⟨LayeredCircuit.constCircuit n b, by simp [LayeredCircuit.constCircuit,
      LayeredCircuit.isBoundedFanIn2, LayeredCircuit.isAC, LayerGate.isBoundedFanIn2,
      LayerGate.isAC]⟩
  | .var i => ⟨LayeredCircuit.inputCircuit i, by simp [LayeredCircuit.inputCircuit,
      LayeredCircuit.isBoundedFanIn2, LayeredCircuit.isAC]⟩
  | .not φ =>
    let r := φ.toLayeredCircuit
    ⟨r.val.notCircuit, by
      constructor
      · simp only [LayeredCircuit.notCircuit, LayeredCircuit.isBoundedFanIn2,
          List.all_append, List.all_cons, List.all_nil, Bool.and_true,
          LayerGate.isBoundedFanIn2]
        exact r.property.1
      · simp only [LayeredCircuit.notCircuit, LayeredCircuit.isAC,
          List.all_append, List.all_cons, List.all_nil, Bool.and_true,
          LayerGate.isAC]
        exact r.property.2⟩
  | .and φ ψ =>
    let r₁ := φ.toLayeredCircuit
    let r₂ := ψ.toLayeredCircuit
    let h := LayeredCircuit.zipPar_spec false r₁.val r₂.val r₁.property.1 r₂.property.1 r₁.property.2 r₂.property.2
    ⟨LayeredCircuit.zipPar false r₁.val r₂.val r₁.property.1 r₂.property.1 r₁.property.2 r₂.property.2,
      h.2.2.1, h.2.2.2.1⟩
  | .or φ ψ =>
    let r₁ := φ.toLayeredCircuit
    let r₂ := ψ.toLayeredCircuit
    let h := LayeredCircuit.zipPar_spec true r₁.val r₂.val r₁.property.1 r₂.property.1 r₁.property.2 r₂.property.2
    ⟨LayeredCircuit.zipPar true r₁.val r₂.val r₁.property.1 r₂.property.1 r₁.property.2 r₂.property.2,
      h.2.2.1, h.2.2.2.1⟩

theorem BoolFormula.toLayeredCircuit_spec {n : ℕ} (φ : BoolFormula n) :
    let C := φ.toLayeredCircuit.val
    C.depth ≤ φ.depth + 1 ∧
    C.size ≤ φ.nodeCount ∧
    ∀ x, C.eval x = φ.eval x := by
  induction φ with
  | const b =>
    refine ⟨by simp [toLayeredCircuit, LayeredCircuit.constCircuit, LayeredCircuit.depth, depth],
      by simp [toLayeredCircuit, LayeredCircuit.constCircuit, LayeredCircuit.size, layersSize, nodeCount],
      fun x => LayeredCircuit.constCircuit_eval n b x⟩
  | var i =>
    refine ⟨by simp [toLayeredCircuit, LayeredCircuit.inputCircuit, LayeredCircuit.depth, depth],
      by simp [toLayeredCircuit, LayeredCircuit.inputCircuit, LayeredCircuit.size, layersSize, nodeCount],
      fun x => LayeredCircuit.inputCircuit_eval i x⟩
  | not φ ih =>
    have hd : (BoolFormula.not φ).toLayeredCircuit.val.depth = φ.toLayeredCircuit.val.depth + 1 := by
      simp [toLayeredCircuit, LayeredCircuit.notCircuit, LayeredCircuit.depth]
    have hs : (BoolFormula.not φ).toLayeredCircuit.val.size = φ.toLayeredCircuit.val.size + 1 := by
      simp [toLayeredCircuit, LayeredCircuit.notCircuit, LayeredCircuit.size, layersSize]
    refine ⟨by simp only [hd, depth]; have := ih.1; omega,
      by simp only [hs, nodeCount]; have := ih.2.1; omega,
      fun x => by
        simp only [toLayeredCircuit, LayeredCircuit.eval, LayeredCircuit.evalValues,
          LayeredCircuit.notCircuit, evalLayersAux_append, evalLayersAux]
        have hlen : (evalLayersAux x (List.ofFn x) φ.toLayeredCircuit.val.layers).length =
            n + φ.toLayeredCircuit.val.size := by
          simp [evalLayersAux_length, LayeredCircuit.size]
        rw [show n + φ.toLayeredCircuit.val.size =
              (evalLayersAux x (List.ofFn x) φ.toLayeredCircuit.val.layers).length + 0 by omega,
          append_getD_right _ _ false 0]
        simp only [List.map_cons, List.map_nil, List.getD_cons_zero, LayerGate.eval]
        exact congrArg (!·) (ih.2.2 x)⟩
  | and φ ψ ih₁ ih₂ =>
    have h := LayeredCircuit.zipPar_spec false φ.toLayeredCircuit.val ψ.toLayeredCircuit.val
      φ.toLayeredCircuit.property.1 ψ.toLayeredCircuit.property.1
      φ.toLayeredCircuit.property.2 ψ.toLayeredCircuit.property.2
    have h1 := ih₁.1; have h2 := ih₂.1; have s1 := ih₁.2.1; have s2 := ih₂.2.1
    refine ⟨by simp only [toLayeredCircuit, depth]; have := h.1; omega,
      by simp only [toLayeredCircuit, nodeCount]; have := h.2.1; omega,
      fun x => by
        have he := h.2.2.2.2 x
        simp only [Bool.false_eq_true, ↓reduceIte] at he
        simpa [toLayeredCircuit, eval, ih₁.2.2 x, ih₂.2.2 x] using he⟩
  | or φ ψ ih₁ ih₂ =>
    have h := LayeredCircuit.zipPar_spec true φ.toLayeredCircuit.val ψ.toLayeredCircuit.val
      φ.toLayeredCircuit.property.1 ψ.toLayeredCircuit.property.1
      φ.toLayeredCircuit.property.2 ψ.toLayeredCircuit.property.2
    have h1 := ih₁.1; have h2 := ih₂.1; have s1 := ih₁.2.1; have s2 := ih₂.2.1
    refine ⟨by simp only [toLayeredCircuit, depth]; have := h.1; omega,
      by simp only [toLayeredCircuit, nodeCount]; have := h.2.1; omega,
      fun x => by
        have he := h.2.2.2.2 x
        simp only [↓reduceIte] at he
        simpa [toLayeredCircuit, eval, ih₁.2.2 x, ih₂.2.2 x] using he⟩

/-- **Theorem (`[PROVED]`):** every family of Boolean formulas of polynomial leaf size lies in
`NC^1` (via Spira balancing and parallel circuit compilation). -/
theorem formula_to_NC1 (φ : ∀ n, BoolFormula n) (p : Polynomial ℕ)
    (hsize : ∀ n, (φ n).leafSize ≤ p.eval n) :
    InNC 1 (fun n x => (φ n).eval x) := by
  obtain ⟨cp, hclog⟩ := clog_poly_le p
  refine ⟨3 * p ^ 4, 6 * cp + 2, fun n => ?_⟩
  obtain ⟨ψ0, hev0, hdep0, hls0⟩ := spira_formula_balancing (φ n)
  let ψ := ψ0.nnf
  have hspec := ψ.toLayeredCircuit_spec
  refine ⟨ψ.toLayeredCircuit.val, ψ.toLayeredCircuit.property.1, ψ.toLayeredCircuit.property.2,
    ?_, ?_, fun x => (hspec.2.2 x).trans ((ψ0.nnf_eval x).trans (hev0 x))⟩
  · have hnc := ψ.nodeCount_le_of_isNNF ψ0.nnf_isNNF
    rw [ψ0.nnf_leafSize] at hnc
    simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow]
    have hp4 : (φ n).leafSize ^ 4 ≤ p.eval n ^ 4 := Nat.pow_le_pow_left (hsize n) 4
    exact hspec.2.1.trans (hnc.trans (by omega))
  · have hdep_ψ : ψ.depth ≤ 6 * Nat.clog 2 (φ n).leafSize + 1 :=
      ψ0.nnf_depth_le.trans hdep0
    have hcl : Nat.clog 2 (φ n).leafSize ≤ cp * Nat.clog 2 (n + 1) + cp :=
      (Nat.clog_mono_right 2 (by have := hsize n; omega)).trans (hclog n)
    have h1 := hspec.1
    simp only [pow_one]
    nlinarith

/-! ### Bridge from `NC` to `ComplexityTheory.InPPoly` -/

/-- Lift a `LangFamily` to a `DecisionProblem` over `List Bool`. -/
def liftLang (F : LangFamily) : DecisionProblem :=
  fun w => F w.length (fun i => w.get i)

/-- Compile one bounded-fan-in `AC` `LayerGate` to one `ComplexityTheory.CircuitGate`. -/
def compileLayerGate {n : ℕ} : LayerGate n → CircuitGate
  | .const b => .const b
  | .input i => .input i.val
  | .not w => .not w
  | .and [] => .const true
  | .and [a] => .and a a
  | .and (a :: b :: _) => .and a b
  | .or [] => .const false
  | .or [a] => .or a a
  | .or (a :: b :: _) => .or a b
  | .thr _ _ => .const false

/-- Compile a bounded-fan-in `AC` `LayeredCircuit` into a flat `List CircuitGate` preserving
every wire index verbatim (`0 .. n - 1` are input gates). -/
def LayeredCircuit.toCircuit {n : ℕ} (C : LayeredCircuit n) : List CircuitGate :=
  (List.finRange n).map (fun i => CircuitGate.input i.val) ++
    C.layers.flatten.map compileLayerGate

private theorem circuitValuesAux_append {n : ℕ} (inp : Fin n → Bool) (acc : List Bool)
    (gs₁ gs₂ : List CircuitGate) :
    circuitValuesAux inp acc (gs₁ ++ gs₂) =
      circuitValuesAux inp (circuitValuesAux inp acc gs₁) gs₂ := by
  induction gs₁ generalizing acc with
  | nil => rfl
  | cons g rest ih => simp [circuitValuesAux, ih]

private theorem circuitValuesAux_length {n : ℕ} (inp : Fin n → Bool) (acc : List Bool)
    (gs : List CircuitGate) :
    (circuitValuesAux inp acc gs).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [circuitValuesAux]
  | cons g rest ih => simp [circuitValuesAux, ih]; omega

private theorem circuitValuesAux_getD_lt {n : ℕ} (inp : Fin n → Bool) (acc : List Bool)
    (gs : List CircuitGate) {w : ℕ} (hw : w < acc.length) :
    (circuitValuesAux inp acc gs).getD w false = acc.getD w false := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g rest ih =>
    simp only [circuitValuesAux]
    have hlt : w < (acc ++ [circuitEvalOne inp acc g]).length := by simp; omega
    rw [ih _ hlt, append_getD_left acc _ false hw]

private theorem compileLayerGate_eval {n : ℕ} (inp : Fin n → Bool) (acc : List Bool)
    (g : LayerGate n) (hb : g.isBoundedFanIn2 = true) (ha : g.isAC = true) :
    circuitEvalOne inp acc (compileLayerGate g) = g.eval inp acc := by
  cases g with
  | const b => rfl
  | input i => simp [compileLayerGate, circuitEvalOne, LayerGate.eval, i.isLt]
  | not w => rfl
  | and ws =>
    match ws with
    | [] => rfl
    | [a] => simp [compileLayerGate, circuitEvalOne, LayerGate.eval]
    | [a, b] => simp [compileLayerGate, circuitEvalOne, LayerGate.eval]
    | _ :: _ :: _ :: _ => simp [LayerGate.isBoundedFanIn2] at hb
  | or ws =>
    match ws with
    | [] => rfl
    | [a] => simp [compileLayerGate, circuitEvalOne, LayerGate.eval]
    | [a, b] => simp [compileLayerGate, circuitEvalOne, LayerGate.eval]
    | _ :: _ :: _ :: _ => simp [LayerGate.isBoundedFanIn2] at hb
  | thr _ _ => simp [LayerGate.isAC] at ha

private theorem compile_layers_eval {n : ℕ} (inp : Fin n → Bool)
    (acc : List Bool) (ls : List (List (LayerGate n)))
    (hwf : layersWF acc.length ls = true)
    (hb : ls.all (fun l => l.all LayerGate.isBoundedFanIn2) = true)
    (ha : ls.all (fun l => l.all LayerGate.isAC) = true) :
    circuitValuesAux inp acc (ls.flatten.map compileLayerGate) = evalLayersAux inp acc ls := by
  induction ls generalizing acc with
  | nil => rfl
  | cons layer rest ih =>
    simp only [layersWF, List.all_cons, Bool.and_eq_true, List.all_eq_true] at hwf hb ha
    have hlayer : ∀ (ext : List Bool) (l : List (LayerGate n)),
        (∀ g ∈ l, g.refsLt acc.length = true) →
        (∀ g ∈ l, g.isBoundedFanIn2 = true) →
        (∀ g ∈ l, g.isAC = true) →
        circuitValuesAux inp (acc ++ ext) (l.map compileLayerGate) =
          acc ++ ext ++ l.map (LayerGate.eval inp acc) := by
      intro ext l
      induction l generalizing ext with
      | nil => intro _ _ _; simp [circuitValuesAux]
      | cons g gl ihg =>
        intro hr hbl hal
        simp only [List.map_cons, circuitValuesAux]
        have hpref : ∀ w < acc.length, (acc ++ ext).getD w false = acc.getD w false :=
          fun w hw => append_getD_left acc ext false hw
        have hev : circuitEvalOne inp (acc ++ ext) (compileLayerGate g) = g.eval inp acc := by
          rw [compileLayerGate_eval inp (acc ++ ext) g (hbl g (by simp)) (hal g (by simp))]
          exact LayerGate.eval_congr_prefix inp g hpref (hr g (by simp))
        rw [hev, List.append_assoc,
          ihg (ext ++ [g.eval inp acc])
            (fun g' hg' => hr g' (by simp [hg']))
            (fun g' hg' => hbl g' (by simp [hg']))
            (fun g' hg' => hal g' (by simp [hg']))]
        simp [List.append_assoc]
    simp only [List.flatten_cons, List.map_append, circuitValuesAux_append, evalLayersAux]
    have h1 := hlayer [] layer hwf.1 hb.1 ha.1
    simp only [List.append_nil] at h1
    rw [h1]
    exact ih (acc ++ layer.map (LayerGate.eval inp acc))
      (by simpa [List.length_append, List.length_map] using hwf.2)
      (by simpa [List.all_eq_true] using hb.2)
      (by simpa [List.all_eq_true] using ha.2)

private theorem circuitValuesAux_inputs {n : ℕ} (inp : Fin n → Bool) (k : ℕ) (hk : k ≤ n) :
    circuitValuesAux inp [] ((List.finRange k).map (fun i => CircuitGate.input i.val)) =
      (List.finRange k).map (fun i => inp ⟨i.val, by omega⟩) := by
  induction k with
  | zero => simp [circuitValuesAux]
  | succ k ih =>
    have hsplit : List.finRange (k + 1) =
        (List.finRange k).map Fin.castSucc ++ [Fin.last k] := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_finRange]
        by_cases h : i < k
        · rw [List.getElem_append_left (by simp only [List.length_map, List.length_finRange]; exact h)]
          simp
        · have : i = k := by simp at h1; omega
          subst this
          rw [List.getElem_append_right (by simp only [List.length_map, List.length_finRange]; omega)]
          simp [Fin.ext_iff]
    rw [hsplit, List.map_append, circuitValuesAux_append]
    have hpre : (List.finRange k).map (fun i : Fin k => CircuitGate.input i.castSucc.val) =
        (List.finRange k).map (fun i : Fin k => CircuitGate.input i.val) := by
      simp
    simp only [List.map_map, Function.comp_def, Fin.val_castSucc]
    rw [ih (by omega)]
    simp [circuitValuesAux, circuitEvalOne, show k < n by omega]

theorem LayeredCircuit.toCircuit_eval {n : ℕ} (C : LayeredCircuit n)
    (hb : C.isBoundedFanIn2 = true) (ha : C.isAC = true) (inp : Fin n → Bool) :
    circuitEvalAt inp C.toCircuit C.out = C.eval inp := by
  simp only [circuitEvalAt, circuitValues, toCircuit, circuitValuesAux_append]
  have hin : circuitValuesAux inp [] ((List.finRange n).map (fun i => CircuitGate.input i.val)) =
      List.ofFn inp := by
    rw [circuitValuesAux_inputs inp n le_rfl]
    apply List.ext_getElem <;> simp
  rw [hin, compile_layers_eval inp (List.ofFn inp) C.layers (by simpa using C.wf) hb ha]
  rfl

theorem LayeredCircuit.toCircuit_length {n : ℕ} (C : LayeredCircuit n) :
    C.toCircuit.length = n + C.size := by
  simp [toCircuit, size, layersSize, List.length_flatten, Function.comp_def]

/-- **Theorem (`[PROVED]`):** `NC ⊆ P/poly`, bridging directly into `ComplexityTheory.InPPoly`. -/
theorem inNC_union_subset_inPPoly {F : LangFamily} (h : InNC_union F) :
    liftLang F ∈ ComplexityTheory.InPPoly := by
  obtain ⟨_, p, c, hf⟩ := h
  refine ⟨Polynomial.X + p, fun n => ?_⟩
  obtain ⟨C, hb, ha, hs, _, he⟩ := hf n
  refine ⟨C.toCircuit, C.out, ?_, ?_, fun inp => ?_⟩
  · rw [C.toCircuit_length]; exact C.out_lt
  · rw [C.toCircuit_length, Polynomial.eval_add, Polynomial.eval_X]; omega
  · rw [C.toCircuit_eval hb ha inp, he inp]
    have heq : ∀ {m : ℕ} (w : List Bool) (hm : w.length = m) (f : Fin m → Bool),
        (∀ i : Fin m, w.get ⟨i.val, hm ▸ i.isLt⟩ = f i) →
        F m f = liftLang F w := by
      intro m w hm f hf; subst hm; exact congrArg (F w.length) (funext (fun i => (hf i).symm))
    exact heq (List.ofFn inp) (List.length_ofFn) inp (fun i => by simp [List.get_eq_getElem])

/-! ## Section 3 — Carry-Lookahead Binary Addition in `AC^0` (`[PROVED]`) -/

/-- Natural number value of a little-endian Boolean vector `x : Fin n → Bool`. -/
def toNatLSB {n : ℕ} (x : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if x i then 2 ^ i.val else 0

/-- Ripple-carry bit `carryBit a b i` entering bit position `i` when adding `a` and `b`. -/
def carryBit {n : ℕ} (a b : Fin n → Bool) : ℕ → Bool
  | 0 => false
  | i + 1 =>
    if h : i < n then
      (a ⟨i, h⟩ && b ⟨i, h⟩) || ((a ⟨i, h⟩ || b ⟨i, h⟩) && carryBit a b i)
    else
      carryBit a b i

/-- **Carry-Lookahead Positive Characterization (`[PROVED]`):**
`carryBit a b i = true` iff some earlier position `j < i` generates a carry and all positions
`k` strictly between `j` and `i` propagate it. -/
theorem carryBit_eq_cla {n : ℕ} (a b : Fin n → Bool) (i : ℕ) (hi : i ≤ n) :
    carryBit a b i = true ↔
      ∃ j : Fin n, j.val < i ∧ (a j && b j) = true ∧
        ∀ k : Fin n, j.val < k.val → k.val < i → (a k || b k) = true := by
  induction i with
  | zero => simp [carryBit]
  | succ i ih =>
    have hlt : i < n := by omega
    have hih := ih (by omega)
    simp only [carryBit, hlt, ↓reduceDIte, Bool.or_eq_true, Bool.and_eq_true, hih]
    constructor
    · rintro (⟨ha, hb⟩ | ⟨hp, ⟨j, hji, hgen, hprop⟩⟩)
      · exact ⟨⟨i, hlt⟩, by dsimp; omega, by simp [ha, hb], fun k hk1 hk2 => by dsimp at hk1; omega⟩
      · refine ⟨j, by omega, hgen, fun k hk1 hk2 => ?_⟩
        by_cases hki : k.val = i
        · have : k = ⟨i, hlt⟩ := Fin.ext hki
          subst this; simp [hp]
        · exact hprop k hk1 (by omega)
    · rintro ⟨j, hji, hgen, hprop⟩
      by_cases hji_eq : j.val = i
      · left
        have : j = ⟨i, hlt⟩ := Fin.ext hji_eq
        subst this
        simpa [Bool.and_eq_true] using hgen
      · right
        refine ⟨?_, j, by omega, hgen, fun k hk1 hk2 => hprop k hk1 (by omega)⟩
        simpa [Bool.or_eq_true] using hprop ⟨i, hlt⟩ (by dsimp; omega) (by dsimp; omega)

/-- **Carry-Lookahead Negative Characterization (`[PROVED]`):**
`carryBit a b i = false` iff no position `< i` generates a carry, or some position `m < i`
kills any incoming carry (`¬a_m ∧ ¬b_m`) and no position `k ∈ (m, i)` generates one. -/
theorem carryBit_eq_false_iff {n : ℕ} (a b : Fin n → Bool) (i : ℕ) (hi : i ≤ n) :
    carryBit a b i = false ↔
      (∀ k : Fin n, k.val < i → !(a k && b k) = true) ∨
      (∃ m : Fin n, m.val < i ∧ (!(a m) && !(b m)) = true ∧
        ∀ k : Fin n, m.val < k.val → k.val < i → !(a k && b k) = true) := by
  induction i with
  | zero => simp [carryBit]
  | succ i ih =>
    have hlt : i < n := by omega
    have hih := ih (by omega)
    simp only [carryBit, hlt, ↓reduceDIte, Bool.or_eq_false_iff, Bool.and_eq_false_iff, hih]
    constructor
    · rintro ⟨hng, hkill | (hall | ⟨m, hmi, hmk, hmn⟩)⟩
      · right
        refine ⟨⟨i, hlt⟩, by dsimp; omega, ?_, fun k hk1 hk2 => by dsimp at hk1; omega⟩
        simp only [Bool.and_eq_true, Bool.not_eq_true']
        simpa [Bool.or_eq_false_iff] using hkill
      · left
        intro k hk
        by_cases hki : k.val = i
        · have : k = ⟨i, hlt⟩ := Fin.ext hki; subst this
          simp [hng]
        · exact hall k (by omega)
      · right
        refine ⟨m, by omega, hmk, fun k hk1 hk2 => ?_⟩
        by_cases hki : k.val = i
        · have : k = ⟨i, hlt⟩ := Fin.ext hki; subst this
          simp [hng]
        · exact hmn k hk1 (by omega)
    · rintro (hall | ⟨m, hmi, hmk, hmn⟩)
      · constructor
        · simpa [Bool.not_eq_true', Bool.and_eq_false_iff] using hall ⟨i, hlt⟩ (by dsimp; omega)
        · exact Or.inr (Or.inl (fun k hk => hall k (by omega)))
      · by_cases hmeq : m.val = i
        · have : m = ⟨i, hlt⟩ := Fin.ext hmeq; subst this
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmk
          exact ⟨Or.inl hmk.1, Or.inl (by simp [hmk.1, hmk.2])⟩
        · constructor
          · simpa [Bool.not_eq_true', Bool.and_eq_false_iff] using
              hmn ⟨i, hlt⟩ (by dsimp; omega) (by dsimp; omega)
          · exact Or.inr (Or.inr ⟨m, by omega, hmk, fun k hk1 hk2 => hmn k hk1 (by omega)⟩)

/-- Exact `(n + 1)`-bit sum of two `n`-bit little-endian binary numbers. -/
def addBits {n : ℕ} (a b : Fin n → Bool) (i : Fin (n + 1)) : Bool :=
  if h : i.val < n then
    (a ⟨i.val, h⟩ ^^ b ⟨i.val, h⟩) ^^ carryBit a b i.val
  else
    carryBit a b n

private theorem carryBit_snoc {n : ℕ} (a b : Fin (n + 1) → Bool) (i : ℕ) (hi : i ≤ n) :
    carryBit a b i = carryBit (fun j : Fin n => a j.castSucc) (fun j : Fin n => b j.castSucc) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hlt1 : i < n + 1 := by omega
    have hlt2 : i < n := by omega
    simp only [carryBit, hlt1, hlt2, ↓reduceDIte, ih (by omega)]
    rfl

/-- **Exactness of `addBits` (`[PROVED]`):**
`toNatLSB (addBits a b) = toNatLSB a + toNatLSB b`. -/
theorem toNatLSB_addBits {n : ℕ} (a b : Fin n → Bool) :
    toNatLSB (addBits a b) = toNatLSB a + toNatLSB b := by
  induction n with
  | zero => simp [toNatLSB, addBits, carryBit]
  | succ n ih =>
    let a' : Fin n → Bool := fun j => a j.castSucc
    let b' : Fin n → Bool := fun j => b j.castSucc
    have hih := ih a' b'
    have hsplit_sum : ∀ {m : ℕ} (f : Fin (m + 1) → Bool),
        toNatLSB f = toNatLSB (fun j : Fin m => f j.castSucc) +
          (if f (Fin.last m) then 2 ^ m else 0) := by
      intro m f
      simp [toNatLSB, Fin.sum_univ_castSucc]
    rw [hsplit_sum (addBits a b), hsplit_sum a, hsplit_sum b]
    rw [hsplit_sum (fun j : Fin (n + 1) => addBits a b j.castSucc)]
    have hih_split : toNatLSB (fun j : Fin n => addBits a' b' j.castSucc) +
        (if carryBit a' b' n then 2 ^ n else 0) = toNatLSB a' + toNatLSB b' := by
      have h := hsplit_sum (addBits a' b')
      have hlast : addBits a' b' (Fin.last n) = carryBit a' b' n := by
        simp [addBits]
      rw [hlast] at h
      exact h.symm.trans hih
    have hpref : (fun j : Fin n => addBits a b j.castSucc.castSucc) =
        fun j : Fin n => addBits a' b' j.castSucc := by
      funext j
      have hj1 : j.val < n + 1 := by omega
      have hj2 : j.val < n := j.isLt
      simp only [addBits, Fin.val_castSucc, hj1, hj2, ↓reduceDIte]
      rw [carryBit_snoc a b j.val (by omega)]
      rfl
    have hmid : addBits a b (Fin.last n).castSucc =
        xor (xor (a (Fin.last n)) (b (Fin.last n))) (carryBit a' b' n) := by
      simp only [addBits, Fin.val_castSucc, Fin.val_last, show n < n + 1 by omega, ↓reduceDIte]
      rw [carryBit_snoc a b n le_rfl]
      rfl
    have htop : addBits a b (Fin.last (n + 1)) =
        ((a (Fin.last n) && b (Fin.last n)) ||
          ((a (Fin.last n) || b (Fin.last n)) && carryBit a' b' n)) := by
      simp only [addBits, Fin.val_last, lt_self_iff_false, ↓reduceDIte, carryBit,
        show n < n + 1 by omega]
      rw [carryBit_snoc a b n le_rfl]
      rfl
    rw [hpref, hmid, htop]
    have hfa : ∀ x y z : Bool,
        (if xor (xor x y) z then 1 else 0) +
          2 * (if (x && y) || ((x || y) && z) then 1 else 0) =
        (if x then 1 else 0) + (if y then 1 else 0) + (if z then 1 else 0) := by
      intro x y z; cases x <;> cases y <;> cases z <;> decide
    have hscaled := congrArg (· * 2 ^ n) (hfa (a (Fin.last n)) (b (Fin.last n)) (carryBit a' b' n))
    simp only [add_mul, mul_assoc, pow_succ] at hscaled ⊢
    by_cases h1 : xor (xor (a (Fin.last n)) (b (Fin.last n))) (carryBit a' b' n) = true <;>
    by_cases h2 : ((a (Fin.last n) && b (Fin.last n)) ||
        ((a (Fin.last n) || b (Fin.last n)) && carryBit a' b' n)) = true <;>
    by_cases h3 : a (Fin.last n) = true <;>
    by_cases h4 : b (Fin.last n) = true <;>
    by_cases h5 : carryBit a' b' n = true <;>
    simp_all <;> linarith

/-- Pack two `n`-bit inputs `a, b` into a single `2 * n`-bit vector. -/
def combineAB {n : ℕ} (a b : Fin n → Bool) (idx : Fin (2 * n)) : Bool :=
  if h : idx.val < n then a ⟨idx.val, h⟩ else b ⟨idx.val - n, by omega⟩

/-- **Explicit 6-layer `AC^0` Carry-Lookahead Adder circuit** computing output bit `i` of `a + b`.
Input layout: wires `0 .. n - 1` carry `a`, wires `n .. 2n - 1` carry `b`.
Layer 0 (`4n` gates): `g_j = a_j ∧ b_j`, `p_j = a_j ∨ b_j`, `na_j = ¬a_j`, `nb_j = ¬b_j`.
Layer 1 (`3n` gates, `j < n`): `t_j = g_j ∧ ⋀_{j<k<i} p_k`, `ng_j = na_j ∨ nb_j`, `np_j = na_j ∧ nb_j`.
Layer 2 (`i + 2` gates): `c_i = ⋁_{j<i} t_j`, `q_init = ⋀_{k<i} ng_k`, `q_m = np_m ∧ ⋀_{m<k<i} ng_k`.
For the carry-out bit `i = n`, layers 3–5 are omitted (depth `3`). For `i < n`:
Layer 3 (`3` gates): `nc_i = q_init ∨ ⋁_{m<i} q_m`, `x_i = p_i ∧ ng_i`, `nx_i = g_i ∨ np_i`.
Layer 4 (`2` gates): `s1 = x_i ∧ nc_i`, `s2 = nx_i ∧ c_i`.
Layer 5 (`1` gate): `s_i = s1 ∨ s2`. -/
def claCircuit (n : ℕ) (i : Fin (n + 1)) : LayeredCircuit (2 * n) :=
  let gW := fun j : ℕ => 2 * n + j
  let pW := fun j : ℕ => 3 * n + j
  let naW := fun j : ℕ => 4 * n + j
  let nbW := fun j : ℕ => 5 * n + j
  let l0 : List (LayerGate (2 * n)) :=
    (List.range n).map (fun j => .and [j, n + j]) ++
    (List.range n).map (fun j => .or [j, n + j]) ++
    (List.range n).map (fun j => .not j) ++
    (List.range n).map (fun j => .not (n + j))
  let tW := fun j : ℕ => 6 * n + j
  let ngW := fun j : ℕ => 7 * n + j
  let npW := fun j : ℕ => 8 * n + j
  let l1 : List (LayerGate (2 * n)) :=
    (List.range n).map (fun j => .and (gW j :: (List.range (i.val - j - 1)).map (fun d => pW (j + 1 + d)))) ++
    (List.range n).map (fun j => .or [naW j, nbW j]) ++
    (List.range n).map (fun j => .and [naW j, nbW j])
  let cW := 9 * n
  let qiW := 9 * n + 1
  let qW := fun m : ℕ => 9 * n + 2 + m
  let l2 : List (LayerGate (2 * n)) :=
    .or ((List.range i.val).map tW) ::
    .and ((List.range i.val).map ngW) ::
    (List.range i.val).map (fun m => .and (npW m :: (List.range (i.val - m - 1)).map (fun d => ngW (m + 1 + d))))
  let off3 := 9 * n + 2 + i.val
  let ncW := off3
  let xW := off3 + 1
  let nxW := off3 + 2
  let l3 : List (LayerGate (2 * n)) :=
    if i.val < n then
      [ .or (qiW :: (List.range i.val).map qW),
        .and [pW i.val, ngW i.val],
        .or [gW i.val, npW i.val] ]
    else []
  let l4 : List (LayerGate (2 * n)) :=
    if i.val < n then
      [ .and [xW, ncW], .and [nxW, cW] ]
    else []
  let l5 : List (LayerGate (2 * n)) :=
    if i.val < n then
      [ .or [off3 + 3, off3 + 4] ]
    else []
  { layers := if i.val < n then [l0, l1, l2, l3, l4, l5] else [l0, l1, l2]
    out := if i.val < n then off3 + 5 else cW
    wf := by
      have hl0 : l0.all (LayerGate.refsLt (2 * n)) = true := by
        simp only [l0, List.all_append, List.all_map, Bool.and_eq_true, List.all_eq_true,
          List.mem_range, Function.comp_apply, LayerGate.refsLt, List.all_cons, List.all_nil,
          decide_eq_true_eq, Bool.and_true]
        refine ⟨⟨⟨fun j hj => ⟨by omega, by omega⟩, fun j hj => ⟨by omega, by omega⟩⟩,
          fun j hj => by omega⟩, fun j hj => by omega⟩
      have hl0_len : l0.length = 4 * n := by simp [l0]; omega
      have hl1 : l1.all (LayerGate.refsLt (6 * n)) = true := by
        simp only [l1, List.all_append, List.all_map, Bool.and_eq_true, List.all_eq_true,
          List.mem_range, Function.comp_apply, LayerGate.refsLt, List.all_cons, List.all_nil,
          decide_eq_true_eq, Bool.and_true, gW, pW, naW, nbW]
        refine ⟨⟨fun j hj => ⟨by omega, fun d hd => by omega⟩,
          fun j hj => ⟨by omega, by omega⟩⟩, fun j hj => ⟨by omega, by omega⟩⟩
      have hl1_len : l1.length = 3 * n := by simp [l1]; omega
      have hl2 : l2.all (LayerGate.refsLt (9 * n)) = true := by
        simp only [l2, List.all_cons, List.all_map, Bool.and_eq_true, List.all_eq_true,
          List.mem_range, Function.comp_apply, LayerGate.refsLt, tW, ngW, npW, decide_eq_true_eq]
        refine ⟨fun j hj => by omega, fun j hj => by omega,
          fun m hm => ⟨by omega, fun d hd => by omega⟩⟩
      have hl2_len : l2.length = 2 + i.val := by simp [l2]; omega
      split_ifs with hlt
      · have hl3 : l3.all (LayerGate.refsLt off3) = true := by
          simp only [l3, hlt, ↓reduceIte, List.all_cons, List.all_nil, List.all_map,
            Bool.and_eq_true, Bool.and_true, List.all_eq_true, List.mem_range,
            Function.comp_apply, LayerGate.refsLt, qiW, qW, pW, ngW, gW, npW, off3,
            decide_eq_true_eq]
          exact ⟨⟨by omega, fun m hm => by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
        have hl4 : l4.all (LayerGate.refsLt (off3 + 3)) = true := by
          simp [l4, hlt, LayerGate.refsLt, xW, ncW, nxW, cW, off3]; omega
        have hl5 : l5.all (LayerGate.refsLt (off3 + 5)) = true := by
          simp [l5, hlt, LayerGate.refsLt, off3]
        have hl3_len : l3.length = 3 := by simp [l3, hlt]
        have hl4_len : l4.length = 2 := by simp [l4, hlt]
        simp only [layersWF, hl0_len, hl1_len, hl2_len, hl3_len, hl4_len, Bool.and_true]
        have h6 : 2 * n + 4 * n = 6 * n := by omega
        have h9 : 6 * n + 3 * n = 9 * n := by omega
        have ho : 9 * n + (2 + i.val) = off3 := by omega
        rw [h6, h9, ho]
        simp only [hl0, hl1, hl2, hl3, hl4, hl5, Bool.and_self]
      · simp only [layersWF, hl0_len, hl1_len, Bool.and_true]
        have h6 : 2 * n + 4 * n = 6 * n := by omega
        have h9 : 6 * n + 3 * n = 9 * n := by omega
        rw [h6, h9]
        simp only [hl0, hl1, hl2, Bool.and_self]
    out_lt := by
      have hl0_len : l0.length = 4 * n := by simp [l0]; omega
      have hl1_len : l1.length = 3 * n := by simp [l1]; omega
      have hl2_len : l2.length = 2 + i.val := by simp [l2]; omega
      split_ifs with hlt <;> simp [layersSize, hl0_len, hl1_len, hl2_len, l3, l4, l5, hlt, off3, cW]
      all_goals omega }

theorem claCircuit_isAC (n : ℕ) (i : Fin (n + 1)) : (claCircuit n i).isAC = true := by
  unfold claCircuit LayeredCircuit.isAC
  by_cases hlt : i.val < n
  · simp [hlt, List.all_append, List.all_map, Function.comp_def, LayerGate.isAC]
  · simp [hlt, List.all_append, List.all_map, Function.comp_def, LayerGate.isAC]

theorem claCircuit_depth_le (n : ℕ) (i : Fin (n + 1)) : (claCircuit n i).depth ≤ 6 := by
  unfold claCircuit LayeredCircuit.depth
  by_cases hlt : i.val < n <;> simp [hlt]

theorem claCircuit_size_le (n : ℕ) (i : Fin (n + 1)) :
    (claCircuit n i).size ≤ 4 * n ^ 2 + 12 * n + 8 := by
  unfold claCircuit LayeredCircuit.size layersSize
  have hi : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
  split_ifs with hlt <;> simp [List.length_append, hlt] <;> nlinarith

theorem claCircuit_maxFanIn_le (n : ℕ) (i : Fin (n + 1)) :
    (claCircuit n i).maxFanIn ≤ n + 2 := by
  unfold claCircuit LayeredCircuit.maxFanIn layersMaxFanIn
  have hfold : ∀ (l : List (LayerGate (2 * n))), (∀ g ∈ l, g.fanIn ≤ n + 2) →
      layerMaxFanIn l ≤ n + 2 := by
    intro l hl
    induction l with
    | nil => simp [layerMaxFanIn]
    | cons g tl ih =>
      simp only [layerMaxFanIn, List.map_cons, List.foldr_cons]
      exact max_le (hl g (by simp)) (ih (fun g' hg' => hl g' (by simp [hg'])))
  have hfold2 : ∀ (ls : List (List (LayerGate (2 * n)))),
      (∀ l ∈ ls, ∀ g ∈ l, g.fanIn ≤ n + 2) → layersMaxFanIn ls ≤ n + 2 := by
    intro ls hls
    induction ls with
    | nil => simp [layersMaxFanIn]
    | cons l tl ih =>
      simp only [layersMaxFanIn, List.map_cons, List.foldr_cons]
      exact max_le (hfold l (hls l (by simp))) (ih (fun l' hl' => hls l' (by simp [hl'])))
  apply hfold2
  intro l hl g hg
  have hi : i.val ≤ n := by omega
  by_cases hlt : i.val < n
  · simp only [hlt, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [List.mem_append, List.mem_map, List.mem_range] at hg
      rcases hg with ((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;>
        simp [LayerGate.fanIn]
    · simp only [List.mem_append, List.mem_map, List.mem_range] at hg
      rcases hg with (⟨j, hj, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;>
        simp [LayerGate.fanIn]; omega
    · simp only [List.mem_cons, List.mem_map, List.mem_range] at hg
      rcases hg with rfl | rfl | ⟨m, hm, rfl⟩ <;> simp [LayerGate.fanIn] <;> omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> simp [LayerGate.fanIn]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> simp [LayerGate.fanIn]
    · simp only [List.mem_singleton] at hg
      subst hg; simp [LayerGate.fanIn]
  · simp only [hlt, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · simp only [List.mem_append, List.mem_map, List.mem_range] at hg
      rcases hg with ((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;>
        simp [LayerGate.fanIn]
    · simp only [List.mem_append, List.mem_map, List.mem_range] at hg
      rcases hg with (⟨j, hj, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;>
        simp [LayerGate.fanIn]; omega
    · simp only [List.mem_cons, List.mem_map, List.mem_range] at hg
      rcases hg with rfl | rfl | ⟨m, hm, rfl⟩ <;> simp [LayerGate.fanIn] <;> omega

/-- **Correctness of the `AC^0` Carry-Lookahead Adder (`[PROVED]`):**
for every `n`, every output bit `i : Fin (n + 1)`, and all `a, b : Fin n → Bool`,
`(claCircuit n i).eval (combineAB a b) = addBits a b i`. -/
theorem claCircuit_eval (n : ℕ) (i : Fin (n + 1)) (a b : Fin n → Bool) :
    (claCircuit n i).eval (combineAB a b) = addBits a b i := by
  set x := combineAB a b
  have ha_get : ∀ j (hj : j < n), (List.ofFn x).getD j false = a ⟨j, hj⟩ := by
    intro j hj
    simp [show j < 2 * n by omega, x, combineAB, hj]
  have hb_get : ∀ j (hj : j < n), (List.ofFn x).getD (n + j) false = b ⟨j, hj⟩ := by
    intro j hj
    simp [show n + j < 2 * n by omega, x, combineAB,
      show ¬ n + j < n by omega]
  set a0 := List.ofFn x
  have ha0_len : a0.length = 2 * n := by simp [a0]
  -- Evaluate Layer 0
  set l0 : List (LayerGate (2 * n)) :=
    (List.range n).map (fun j => .and [j, n + j]) ++
    (List.range n).map (fun j => .or [j, n + j]) ++
    (List.range n).map (fun j => .not j) ++
    (List.range n).map (fun j => .not (n + j))
  set a1 := a0 ++ l0.map (LayerGate.eval x a0)
  have ha1_len : a1.length = 6 * n := by simp [a1, l0, ha0_len]; omega
  have hgW : ∀ j (hj : j < n), a1.getD (2 * n + j) false = (a ⟨j, hj⟩ && b ⟨j, hj⟩) := by
    intro j hj
    rw [show 2 * n + j = a0.length + j by omega, append_getD_right a0 _ false j]
    simp only [l0, List.map_append]
    rw [append_getD_left _ _ false (by simp; omega),
      append_getD_left _ _ false (by simp; omega),
      append_getD_left _ _ false (by simp; exact hj)]
    simp only [List.map_map, Function.comp_def, List.getD_eq_getElem, List.length_map,
      List.length_range, hj, List.getElem_map, List.getElem_range, LayerGate.eval,
      List.all_cons, List.all_nil, Bool.and_true]
    rw [ha_get j hj, hb_get j hj]
  have hpW : ∀ j (hj : j < n), a1.getD (3 * n + j) false = (a ⟨j, hj⟩ || b ⟨j, hj⟩) := by
    intro j hj
    rw [show 3 * n + j = a0.length + (n + j) by omega, append_getD_right a0 _ false (n + j)]
    simp only [l0, List.map_append]
    rw [append_getD_left _ _ false (by simp; omega),
      append_getD_left _ _ false (by simp; omega),
      show n + j = (List.map (LayerGate.eval x a0) (List.map (fun j => LayerGate.and [j, n + j]) (List.range n))).length + j by simp,
      append_getD_right _ _ false j]
    simp only [List.map_map, Function.comp_def, List.getD_eq_getElem, List.length_map,
      List.length_range, hj, List.getElem_map, List.getElem_range, LayerGate.eval,
      List.any_cons, List.any_nil, Bool.or_false]
    rw [ha_get j hj, hb_get j hj]
  have hnaW : ∀ j (hj : j < n), a1.getD (4 * n + j) false = !(a ⟨j, hj⟩) := by
    intro j hj
    rw [show 4 * n + j = a0.length + (2 * n + j) by omega, append_getD_right a0 _ false (2 * n + j)]
    simp only [l0, List.map_append]
    rw [append_getD_left _ _ false (by simp; omega),
      show 2 * n + j = (List.map (LayerGate.eval x a0) (List.map (fun j => LayerGate.and [j, n + j]) (List.range n)) ++
          List.map (LayerGate.eval x a0) (List.map (fun j => LayerGate.or [j, n + j]) (List.range n))).length + j
        by simp; omega,
      append_getD_right _ _ false j]
    simp only [List.map_map, Function.comp_def, List.getD_eq_getElem, List.length_map,
      List.length_range, hj, List.getElem_map, List.getElem_range, LayerGate.eval]
    rw [ha_get j hj]
  have hnbW : ∀ j (hj : j < n), a1.getD (5 * n + j) false = !(b ⟨j, hj⟩) := by
    intro j hj
    rw [show 5 * n + j = a0.length + (3 * n + j) by omega, append_getD_right a0 _ false (3 * n + j)]
    simp only [l0, List.map_append]
    rw [show 3 * n + j = ((List.map (LayerGate.eval x a0) (List.map (fun j => LayerGate.and [j, n + j]) (List.range n)) ++
          List.map (LayerGate.eval x a0) (List.map (fun j => LayerGate.or [j, n + j]) (List.range n))) ++
          List.map (LayerGate.eval x a0) (List.map (fun j => LayerGate.not j) (List.range n))).length + j
        by simp; omega,
      append_getD_right _ _ false j]
    simp only [List.map_map, Function.comp_def, List.getD_eq_getElem, List.length_map,
      List.length_range, hj, List.getElem_map, List.getElem_range, LayerGate.eval]
    rw [hb_get j hj]
  -- Evaluate Layer 1
  set l1 : List (LayerGate (2 * n)) :=
    (List.range n).map (fun j => .and ((2 * n + j) :: (List.range (i.val - j - 1)).map (fun d => 3 * n + (j + 1 + d)))) ++
    (List.range n).map (fun j => .or [4 * n + j, 5 * n + j]) ++
    (List.range n).map (fun j => .and [4 * n + j, 5 * n + j])
  set a2 := a1 ++ l1.map (LayerGate.eval x a1)
  have ha2_len : a2.length = 9 * n := by simp [a2, l1, ha1_len]; omega
  have htW : ∀ j (hj : j < i.val),
      a2.getD (6 * n + j) false = true ↔
        (a ⟨j, by omega⟩ && b ⟨j, by omega⟩) = true ∧
          ∀ k : Fin n, j < k.val → k.val < i.val → (a k || b k) = true := by
    intro j hj
    have hjn : j < n := by omega
    rw [show 6 * n + j = a1.length + j by omega, append_getD_right a1 _ false j]
    simp only [l1, List.map_append]
    rw [append_getD_left _ _ false (by simp; omega),
      append_getD_left _ _ false (by simp; exact hjn)]
    simp only [List.map_map, Function.comp_def, List.getD_eq_getElem, List.length_map,
      List.length_range, hjn, List.getElem_map, List.getElem_range, LayerGate.eval,
      List.all_cons, List.all_map, Bool.and_eq_true, List.all_eq_true, List.mem_range]
    rw [hgW j hjn, Bool.and_eq_true]
    constructor
    · rintro ⟨hg, hp⟩
      refine ⟨hg, fun k hk1 hk2 => ?_⟩
      have hd : k.val - j - 1 < i.val - j - 1 := by omega
      have h := hp (k.val - j - 1) hd
      have heq : j + 1 + (k.val - j - 1) = k.val := by omega
      rw [heq, hpW k.val k.isLt] at h
      exact h
    · rintro ⟨hg, hp⟩
      refine ⟨hg, fun d hd => ?_⟩
      have hklt : j + 1 + d < n := by omega
      rw [hpW (j + 1 + d) hklt]
      exact hp ⟨j + 1 + d, hklt⟩ (by dsimp; omega) (by dsimp; omega)
  have hngW : ∀ j (hj : j < n), a2.getD (7 * n + j) false = !(a ⟨j, hj⟩ && b ⟨j, hj⟩) := by
    intro j hj
    rw [show 7 * n + j = a1.length + (n + j) by omega, append_getD_right a1 _ false (n + j)]
    simp only [l1, List.map_append]
    rw [append_getD_left _ _ false (by simp; omega),
      show n + j = (List.map (LayerGate.eval x a1)
        ((List.range n).map (fun j => LayerGate.and ((2 * n + j) :: (List.range (i.val - j - 1)).map (fun d => 3 * n + (j + 1 + d)))))).length + j
        by simp,
      append_getD_right _ _ false j]
    simp only [List.map_map, Function.comp_def, List.getD_eq_getElem, List.length_map,
      List.length_range, hj, List.getElem_map, List.getElem_range, LayerGate.eval,
      List.any_cons, List.any_nil, Bool.or_false]
    rw [hnaW j hj, hnbW j hj, Bool.not_and]
  have hnpW : ∀ j (hj : j < n), a2.getD (8 * n + j) false = (!(a ⟨j, hj⟩) && !(b ⟨j, hj⟩)) := by
    intro j hj
    rw [show 8 * n + j = a1.length + (2 * n + j) by omega, append_getD_right a1 _ false (2 * n + j)]
    simp only [l1, List.map_append]
    rw [show 2 * n + j = (List.map (LayerGate.eval x a1)
        ((List.range n).map (fun j => LayerGate.and ((2 * n + j) :: (List.range (i.val - j - 1)).map (fun d => 3 * n + (j + 1 + d))))) ++
        List.map (LayerGate.eval x a1) ((List.range n).map (fun j => LayerGate.or [4 * n + j, 5 * n + j]))).length + j
        by simp; omega,
      append_getD_right _ _ false j]
    simp only [List.map_map, Function.comp_def, List.getD_eq_getElem, List.length_map,
      List.length_range, hj, List.getElem_map, List.getElem_range, LayerGate.eval,
      List.all_cons, List.all_nil, Bool.and_true]
    rw [hnaW j hj, hnbW j hj]
  -- Evaluate Layer 2
  set l2 : List (LayerGate (2 * n)) :=
    .or ((List.range i.val).map (fun j => 6 * n + j)) ::
    .and ((List.range i.val).map (fun j => 7 * n + j)) ::
    (List.range i.val).map (fun m =>
      .and ((8 * n + m) :: (List.range (i.val - m - 1)).map (fun d => 7 * n + (m + 1 + d))))
  set a3 := a2 ++ l2.map (LayerGate.eval x a2)
  have ha3_len : a3.length = 9 * n + 2 + i.val := by simp [a3, l2, ha2_len]; omega
  have hc_eq : a3.getD (9 * n) false = carryBit a b i.val := by
    rw [show 9 * n = a2.length + 0 by omega, append_getD_right]
    simp only [l2, List.map_cons, List.getD_cons_zero, LayerGate.eval, List.any_map]
    apply Bool.eq_iff_iff.mpr
    rw [carryBit_eq_cla a b i.val (by omega)]
    simp only [List.any_eq_true, List.mem_range, Function.comp_apply]
    constructor
    · rintro ⟨j, hj, htrue⟩
      obtain ⟨hgen, hprop⟩ := (htW j hj).mp htrue
      exact ⟨⟨j, by omega⟩, hj, hgen, hprop⟩
    · rintro ⟨j, hj, hgen, hprop⟩
      exact ⟨j.val, hj, (htW j.val hj).mpr ⟨hgen, hprop⟩⟩
  by_cases hlt : i.val < n
  · -- Evaluate Layers 3, 4, 5 for sum bit `i < n`
    have hnc_eq : a3.getD (9 * n + 1) false = true ↔
        ∀ k : Fin n, k.val < i.val → !(a k && b k) = true := by
      rw [show 9 * n + 1 = a2.length + 1 by omega, append_getD_right]
      simp only [l2, List.map_cons, List.getD_cons_succ, List.getD_cons_zero, LayerGate.eval,
        List.all_map, List.all_eq_true, List.mem_range, Function.comp_apply]
      constructor
      · intro h k hk
        have h' := h k.val hk
        rw [hngW k.val k.isLt] at h'
        simpa using h'
      · intro h j hj
        rw [hngW j (by omega)]
        simpa using h ⟨j, by omega⟩ hj
    have hq_eq : ∀ m (hm : m < i.val),
        a3.getD (9 * n + 2 + m) false = true ↔
          (!(a ⟨m, by omega⟩) && !(b ⟨m, by omega⟩)) = true ∧
          ∀ k : Fin n, m < k.val → k.val < i.val → !(a k && b k) = true := by
      intro m hm
      rw [show 9 * n + 2 + m = a2.length + (m + 1 + 1) by omega, append_getD_right]
      simp only [l2, List.map_cons, List.getD_cons_succ, List.map_map, Function.comp_def,
        List.getD_eq_getElem, List.length_map, List.length_range, hm, List.getElem_map,
        List.getElem_range, LayerGate.eval, List.all_cons, List.all_map, Bool.and_eq_true,
        List.all_eq_true, List.mem_range]
      rw [hnpW m (by omega), Bool.and_eq_true]
      constructor
      · rintro ⟨hmk, hrest⟩
        refine ⟨hmk, fun k hk1 hk2 => ?_⟩
        have h := hrest (k.val - m - 1) (by omega)
        rw [show m + 1 + (k.val - m - 1) = k.val by omega, hngW k.val k.isLt] at h
        simpa [Bool.and_eq_true] using h
      · rintro ⟨hmk, hrest⟩
        refine ⟨hmk, fun d hd => ?_⟩
        rw [hngW (m + 1 + d) (by omega)]
        simpa [Bool.and_eq_true] using
          hrest ⟨m + 1 + d, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    set off3 := 9 * n + 2 + i.val
    set l3 : List (LayerGate (2 * n)) :=
      [ .or ((9 * n + 1) :: (List.range i.val).map (fun m => 9 * n + 2 + m)),
        .and [3 * n + i.val, 7 * n + i.val],
        .or [2 * n + i.val, 8 * n + i.val] ]
    set a4 := a3 ++ l3.map (LayerGate.eval x a3)
    have ha4_len : a4.length = off3 + 3 := by simp [a4, l3, ha3_len, off3]
    have hnc_a4 : a4.getD off3 false = !(carryBit a b i.val) := by
      rw [show off3 = a3.length + 0 by omega, append_getD_right]
      simp only [l3, List.map_cons, List.getD_cons_zero, LayerGate.eval, List.any_cons,
        List.any_map]
      apply Bool.eq_iff_iff.mpr
      rw [Bool.or_eq_true]
      have hnot : (!(carryBit a b i.val)) = true ↔ carryBit a b i.val = false := by
        cases carryBit a b i.val <;> simp
      rw [hnot, carryBit_eq_false_iff a b i.val (by omega), hnc_eq]
      simp only [List.any_eq_true, List.mem_range, Function.comp_apply]
      constructor
      · rintro (hl | ⟨m, hm, hr⟩)
        · exact Or.inl hl
        · obtain ⟨hmk, hmn⟩ := (hq_eq m hm).mp hr
          exact Or.inr ⟨⟨m, by omega⟩, hm, hmk, hmn⟩
      · rintro (hl | ⟨m, hm, hmk, hmn⟩)
        · exact Or.inl hl
        · exact Or.inr ⟨m.val, hm, (hq_eq m.val hm).mpr ⟨hmk, hmn⟩⟩
    have hx_a4 : a4.getD (off3 + 1) false = (a ⟨i.val, hlt⟩ ^^ b ⟨i.val, hlt⟩) := by
      rw [show off3 + 1 = a3.length + 1 by omega, append_getD_right]
      simp only [l3, List.map_cons, List.getD_cons_succ, List.getD_cons_zero, LayerGate.eval,
        List.all_cons, List.all_nil, Bool.and_true]
      rw [append_getD_left a2 _ false (by omega), append_getD_left a1 _ false (by omega),
        hpW i.val hlt, append_getD_left a2 _ false (by omega), hngW i.val hlt]
      cases a ⟨i.val, hlt⟩ <;> cases b ⟨i.val, hlt⟩ <;> decide
    have hnx_a4 : a4.getD (off3 + 2) false = !(a ⟨i.val, hlt⟩ ^^ b ⟨i.val, hlt⟩) := by
      rw [show off3 + 2 = a3.length + 2 by omega, append_getD_right]
      simp only [l3, List.map_cons, List.getD_cons_succ, List.getD_cons_zero, LayerGate.eval,
        List.any_cons, List.any_nil, Bool.or_false]
      rw [append_getD_left a2 _ false (by omega), append_getD_left a1 _ false (by omega),
        hgW i.val hlt, append_getD_left a2 _ false (by omega), hnpW i.val hlt]
      cases a ⟨i.val, hlt⟩ <;> cases b ⟨i.val, hlt⟩ <;> decide
    have hc_a4 : a4.getD (9 * n) false = carryBit a b i.val := by
      rw [append_getD_left a3 _ false (by omega), hc_eq]
    set l4 : List (LayerGate (2 * n)) := [ .and [off3 + 1, off3], .and [off3 + 2, 9 * n] ]
    set a5 := a4 ++ l4.map (LayerGate.eval x a4)
    have ha5_len : a5.length = off3 + 5 := by simp [a5, l4, ha4_len]
    set l5 : List (LayerGate (2 * n)) := [ .or [off3 + 3, off3 + 4] ]
    have hgoal : (claCircuit n i).eval x = (a5 ++ l5.map (LayerGate.eval x a5)).getD (off3 + 5) false := by
      simp [claCircuit, LayeredCircuit.eval, LayeredCircuit.evalValues, hlt, evalLayersAux,
        a0, a1, a2, a3, a4, a5, l0, l1, l2, l3, l4, l5, off3, x]
    rw [hgoal, show off3 + 5 = a5.length + 0 by omega, append_getD_right a5 _ false 0]
    simp only [l5, List.map_cons, List.getD_cons_zero, LayerGate.eval, List.any_cons, List.any_nil,
      Bool.or_false]
    have hs1 : a5.getD (off3 + 3) false =
        ((a ⟨i.val, hlt⟩ ^^ b ⟨i.val, hlt⟩) && !(carryBit a b i.val)) := by
      rw [show off3 + 3 = a4.length + 0 by omega, append_getD_right a4 _ false 0]
      simp only [l4, List.map_cons, List.getD_cons_zero, LayerGate.eval, List.all_cons, List.all_nil,
        Bool.and_true, hx_a4, hnc_a4]
    have hs2 : a5.getD (off3 + 4) false =
        (!(a ⟨i.val, hlt⟩ ^^ b ⟨i.val, hlt⟩) && carryBit a b i.val) := by
      rw [show off3 + 4 = a4.length + 1 by omega, append_getD_right a4 _ false 1]
      simp only [l4, List.map_cons, List.getD_cons_succ, List.getD_cons_zero, LayerGate.eval,
        List.all_cons, List.all_nil, Bool.and_true, hnx_a4, hc_a4]
    rw [hs1, hs2]
    simp only [addBits, dif_pos hlt]
    cases (a ⟨i.val, hlt⟩ ^^ b ⟨i.val, hlt⟩) <;> cases carryBit a b i.val <;> decide
  · -- Carry-out bit `i = n`
    have hieq : i.val = n := by omega
    have hgoal : (claCircuit n i).eval x = a3.getD (9 * n) false := by
      simp [claCircuit, LayeredCircuit.eval, LayeredCircuit.evalValues, hlt, evalLayersAux,
        a0, a1, a2, a3, l0, l1, l2, x]
    rw [hgoal, hc_eq, hieq, addBits, dif_neg (by omega)]

/-- Family extracting output bit `sel n` of `a + b` from `combineAB a b` (and `false` on odd lengths). -/
def claAddBitFamily (sel : ∀ n : ℕ, Fin (n + 1)) : LangFamily :=
  fun m x =>
    if h : m % 2 = 0 then
      let n := m / 2
      addBits (fun j : Fin n => x ⟨j.val, by omega⟩)
              (fun j : Fin n => x ⟨n + j.val, by omega⟩) (sel n)
    else false

/-- **Theorem (`[PROVED]`):** every output bit selector of binary addition is in `AC^0`. -/
theorem cla_add_bit_in_AC0 (sel : ∀ n : ℕ, Fin (n + 1)) : InAC 0 (claAddBitFamily sel) := by
  have heven : ∀ (n : ℕ), ∃ C : LayeredCircuit (2 * n),
      C.isAC = true ∧
      C.size ≤ (4 * Polynomial.X ^ 2 + 12 * Polynomial.X + 8).eval (2 * n) ∧
      C.depth ≤ 6 * (Nat.clog 2 (2 * n + 1)) ^ 0 + 6 ∧
      ∀ x, C.eval x = claAddBitFamily sel (2 * n) x := by
    intro n
    refine ⟨claCircuit n (sel n), claCircuit_isAC n (sel n), ?_, ?_, fun x => ?_⟩
    · have hs := claCircuit_size_le n (sel n)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_ofNat]
      nlinarith
    · rw [pow_zero, mul_one]
      exact (claCircuit_depth_le n (sel n)).trans (by omega)
    · simp only [claAddBitFamily, show (2 * n) % 2 = 0 by omega, ↓reduceDIte]
      have hx : combineAB (fun j : Fin n => x ⟨j.val, by omega⟩)
          (fun j : Fin n => x ⟨n + j.val, by omega⟩) = x := by
        funext idx
        simp only [combineAB]
        split_ifs with h
        · rfl
        · congr 1; apply Fin.ext; simp; omega
      have hev := claCircuit_eval n (sel n)
        (fun j : Fin n => x ⟨j.val, by omega⟩)
        (fun j : Fin n => x ⟨n + j.val, by omega⟩)
      rw [hx] at hev
      have hcast : ∀ (k : ℕ) (hk : k = n),
          addBits (fun j : Fin n => x ⟨j.val, by omega⟩)
                  (fun j : Fin n => x ⟨n + j.val, by omega⟩) (sel n) =
          addBits (fun j : Fin k => x ⟨j.val, by omega⟩)
                  (fun j : Fin k => x ⟨k + j.val, by omega⟩) (sel k) := by
        intro k hk; subst hk; rfl
      exact hev.trans (hcast (2 * n / 2) (by omega))
  refine ⟨4 * Polynomial.X ^ 2 + 12 * Polynomial.X + 8, 6, fun m => ?_⟩
  by_cases hm : m % 2 = 0
  · obtain ⟨n, rfl⟩ : ∃ n, m = 2 * n := ⟨m / 2, by omega⟩
    exact heven n
  · refine ⟨LayeredCircuit.constCircuit m false,
      by simp [LayeredCircuit.constCircuit, LayeredCircuit.isAC, LayerGate.isAC],
      by simp [LayeredCircuit.constCircuit, LayeredCircuit.size, layersSize],
      by simp [LayeredCircuit.constCircuit, LayeredCircuit.depth],
      fun x => by simp [LayeredCircuit.constCircuit_eval, claAddBitFamily, hm]⟩

/-- Concrete 4-bit witness: `5 + 11 = 16`, `15 + 1 = 16`, and `(claCircuit 4 i).depth ≤ 6`. -/
theorem cla_witness_4 :
    (let bits5 : Fin 4 → Bool := fun i => decide (i.val = 0 ∨ i.val = 2)
     let bits11 : Fin 4 → Bool := fun i => decide (i.val = 0 ∨ i.val = 1 ∨ i.val = 3)
     toNatLSB (addBits bits5 bits11) = 16) ∧
    (let bits15 : Fin 4 → Bool := fun _ => true
     let bits1 : Fin 4 → Bool := fun i => decide (i.val = 0)
     toNatLSB (addBits bits15 bits1) = 16) ∧
    (∀ i : Fin 5, (claCircuit 4 i).depth ≤ 6) := by
  refine ⟨?_, ?_, fun i => claCircuit_depth_le 4 i⟩
  · dsimp only; rw [toNatLSB_addBits]; decide
  · dsimp only; rw [toNatLSB_addBits]; decide

/-! ## Section 4 — Basic Functions in `AC^0` and `NC^1` (`[PROVED]`) -/

/-- `n`-ary conjunction. -/
def andAllFunc : LangFamily := fun n x => (List.finRange n).all (fun i => x i)

/-- `n`-ary disjunction. -/
def orAllFunc : LangFamily := fun n x => (List.finRange n).any (fun i => x i)

/-- `n`-ary parity (`XOR` of all input bits). -/
def parityFunc : LangFamily := fun n x => (List.finRange n).foldr (fun i acc => xor (x i) acc) false

/-- Depth-1, size-1 `AC^0` circuit for `AND_n`. -/
def andAllCircuit (n : ℕ) : LayeredCircuit n where
  layers := [[.and (List.range n)]]
  out := n
  wf := by simp [layersWF, LayerGate.refsLt, List.all_eq_true, List.mem_range]
  out_lt := by simp [layersSize]

/-- Depth-1, size-1 `AC^0` circuit for `OR_n`. -/
def orAllCircuit (n : ℕ) : LayeredCircuit n where
  layers := [[.or (List.range n)]]
  out := n
  wf := by simp [layersWF, LayerGate.refsLt, List.all_eq_true, List.mem_range]
  out_lt := by simp [layersSize]

/-- **Theorem (`[PROVED]`):** `AND_n ∈ AC^0`. -/
theorem andAll_in_AC0 : InAC 0 andAllFunc := by
  refine ⟨1, 1, fun n => ⟨andAllCircuit n,
    by simp [andAllCircuit, LayeredCircuit.isAC, LayerGate.isAC],
    by simp [andAllCircuit, LayeredCircuit.size, layersSize],
    by simp [andAllCircuit, LayeredCircuit.depth],
    fun x => ?_⟩⟩
  simp only [LayeredCircuit.eval, LayeredCircuit.evalValues, andAllCircuit, evalLayersAux,
    andAllFunc]
  have hlen : (List.ofFn x).length = n := List.length_ofFn
  rw [show (List.ofFn x ++ List.map (LayerGate.eval x (List.ofFn x)) [LayerGate.and (List.range n)]).getD n false =
      (List.ofFn x ++ List.map (LayerGate.eval x (List.ofFn x)) [LayerGate.and (List.range n)]).getD
        ((List.ofFn x).length + 0) false by rw [hlen, add_zero],
    append_getD_right (List.ofFn x) _ false 0]
  simp only [List.map_cons, List.map_nil, List.getD_cons_zero, LayerGate.eval]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range, List.mem_finRange, true_implies]
  constructor
  · intro h i; simpa [List.getD_eq_getElem, i.isLt] using h i.val i.isLt
  · intro h j hj; simpa [List.getD_eq_getElem, hj] using h ⟨j, hj⟩

/-- **Theorem (`[PROVED]`):** `OR_n ∈ AC^0`. -/
theorem orAll_in_AC0 : InAC 0 orAllFunc := by
  refine ⟨1, 1, fun n => ⟨orAllCircuit n,
    by simp [orAllCircuit, LayeredCircuit.isAC, LayerGate.isAC],
    by simp [orAllCircuit, LayeredCircuit.size, layersSize],
    by simp [orAllCircuit, LayeredCircuit.depth],
    fun x => ?_⟩⟩
  simp only [LayeredCircuit.eval, LayeredCircuit.evalValues, orAllCircuit, evalLayersAux,
    orAllFunc]
  have hlen : (List.ofFn x).length = n := List.length_ofFn
  rw [show (List.ofFn x ++ List.map (LayerGate.eval x (List.ofFn x)) [LayerGate.or (List.range n)]).getD n false =
      (List.ofFn x ++ List.map (LayerGate.eval x (List.ofFn x)) [LayerGate.or (List.range n)]).getD
        ((List.ofFn x).length + 0) false by rw [hlen, add_zero],
    append_getD_right (List.ofFn x) _ false 0]
  simp only [List.map_cons, List.map_nil, List.getD_cons_zero, LayerGate.eval]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, List.mem_finRange, true_and]
  constructor
  · rintro ⟨j, hj, h⟩; exact ⟨⟨j, hj⟩, by simpa [List.getD_eq_getElem, hj] using h⟩
  · rintro ⟨i, h⟩; exact ⟨i.val, i.isLt, by simpa [List.getD_eq_getElem, i.isLt] using h⟩

/-- One parallel round of dual-rail XOR pairing on a list of `(p, np)` wire pairs.
Each merged pair `(p₁, n₁), (p₂, n₂)` uses 2 layers and 6 bounded-fan-in gates:
- Layer 0: `p₁∧n₂`, `n₁∧p₂`, `p₁∧p₂`, `n₁∧n₂`
- Layer 1: `(p₁∧n₂) ∨ (n₁∧p₂)` (= `p₁ ⊕ p₂`), `(p₁∧p₂) ∨ (n₁∧n₂)` (= `¬(p₁ ⊕ p₂)`). -/
def xorPairL0 {n : ℕ} : List (ℕ × ℕ) → List (LayerGate n)
  | (p₁, n₁) :: (p₂, n₂) :: rest =>
    .and [p₁, n₂] :: .and [n₁, p₂] :: .and [p₁, p₂] :: .and [n₁, n₂] :: xorPairL0 rest
  | _ => []

def xorPairL1 {n : ℕ} (off : ℕ) (idx : ℕ) : List (ℕ × ℕ) → List (LayerGate n)
  | _ :: _ :: rest =>
    .or [off + 4 * idx, off + 4 * idx + 1] ::
      .or [off + 4 * idx + 2, off + 4 * idx + 3] ::
      xorPairL1 off (idx + 1) rest
  | _ => []

def xorPairOut (off1 : ℕ) (idx : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | _ :: _ :: rest => (off1 + 2 * idx, off1 + 2 * idx + 1) :: xorPairOut off1 (idx + 1) rest
  | ps => ps

private theorem list_pair_ind {α : Type*} {motive : List α → Prop}
    (nil : motive []) (single : ∀ a, motive [a])
    (pair : ∀ a b rest, motive rest → motive (a :: b :: rest)) : ∀ l, motive l
  | [] => nil
  | [a] => single a
  | a :: b :: rest => pair a b rest (list_pair_ind nil single pair rest)

private theorem xorPairL0_len {n : ℕ} (ps : List (ℕ × ℕ)) :
    (xorPairL0 (n := n) ps).length = 4 * (ps.length / 2) := by
  induction ps using list_pair_ind with
  | nil => simp [xorPairL0]
  | single _ => simp [xorPairL0]
  | pair _ _ rest ih => simp [xorPairL0, ih]; omega

private theorem xorPairL1_len {n : ℕ} (off idx : ℕ) (ps : List (ℕ × ℕ)) :
    (xorPairL1 (n := n) off idx ps).length = 2 * (ps.length / 2) := by
  induction ps using list_pair_ind generalizing idx with
  | nil => simp [xorPairL1]
  | single _ => simp [xorPairL1]
  | pair _ _ rest ih => simp [xorPairL1, ih]; omega

private theorem xorPairOut_len (off1 idx : ℕ) (ps : List (ℕ × ℕ)) :
    (xorPairOut off1 idx ps).length = (ps.length + 1) / 2 := by
  induction ps using list_pair_ind generalizing idx with
  | nil => simp [xorPairOut]
  | single _ => simp [xorPairOut]
  | pair _ _ rest ih => simp [xorPairOut, ih]; omega

def xorRoundIter {n : ℕ} (off : ℕ) :
    ℕ → List (ℕ × ℕ) → List (List (LayerGate n)) × List (ℕ × ℕ)
  | 0, ps => ([], ps)
  | r + 1, ps =>
    let l0 := xorPairL0 (n := n) ps
    let off1 := off + l0.length
    let l1 := xorPairL1 (n := n) off 0 ps
    let ps' := xorPairOut off1 0 ps
    let p := xorRoundIter (off1 + l1.length) r ps'
    (l0 :: l1 :: p.1, p.2)

private theorem xorRound_spec {n : ℕ} (x : Fin n → Bool) (acc : List Bool) (ps : List (ℕ × ℕ))
    (hok : ∀ p ∈ ps, p.1 < acc.length ∧ p.2 < acc.length ∧
      acc.getD p.2 false = !(acc.getD p.1 false)) :
    let l0 := xorPairL0 (n := n) ps
    let l1 := xorPairL1 (n := n) acc.length 0 ps
    let ps' := xorPairOut (acc.length + l0.length) 0 ps
    let acc' := evalLayersAux x acc [l0, l1]
    l0.all (LayerGate.refsLt acc.length) = true ∧
    l0.all LayerGate.isBoundedFanIn2 = true ∧
    l0.all LayerGate.isAC = true ∧
    l1.all (LayerGate.refsLt (acc.length + l0.length)) = true ∧
    l1.all LayerGate.isBoundedFanIn2 = true ∧
    l1.all LayerGate.isAC = true ∧
    ps'.length = (ps.length + 1) / 2 ∧
    (∀ p ∈ ps', p.1 < acc'.length ∧ p.2 < acc'.length ∧
      acc'.getD p.2 false = !(acc'.getD p.1 false)) ∧
    (ps'.map (fun p => acc'.getD p.1 false)).foldr xor false =
      (ps.map (fun p => acc.getD p.1 false)).foldr xor false := by
  set l0 := xorPairL0 (n := n) ps
  set l1 := xorPairL1 (n := n) acc.length 0 ps
  set acc1 := acc ++ l0.map (LayerGate.eval x acc)
  set acc2 := acc1 ++ l1.map (LayerGate.eval x acc1)
  have hl0_wf : ∀ (qs : List (ℕ × ℕ)), (∀ p ∈ qs, p.1 < acc.length ∧ p.2 < acc.length) →
      (xorPairL0 (n := n) qs).all (LayerGate.refsLt acc.length) = true ∧
      (xorPairL0 (n := n) qs).all LayerGate.isBoundedFanIn2 = true ∧
      (xorPairL0 (n := n) qs).all LayerGate.isAC = true := by
    intro qs hqs
    induction qs using list_pair_ind with
    | nil => simp [xorPairL0]
    | single _ => simp [xorPairL0]
    | pair a b rest ih =>
      rcases a with ⟨p₁, n₁⟩; rcases b with ⟨p₂, n₂⟩
      have h1 := hqs (p₁, n₁) (by simp)
      have h2 := hqs (p₂, n₂) (by simp)
      have hr := ih (fun q hq => hqs q (by simp [hq]))
      simp [xorPairL0, LayerGate.refsLt, LayerGate.isBoundedFanIn2, LayerGate.isAC,
        h1.1, h1.2, h2.1, h2.2, hr.1, hr.2.1, hr.2.2]
  have hl1_wf : ∀ (idx : ℕ) (qs : List (ℕ × ℕ)),
      acc.length + 4 * (idx + qs.length / 2) ≤ acc.length + l0.length →
      (xorPairL1 (n := n) acc.length idx qs).all (LayerGate.refsLt (acc.length + l0.length)) = true ∧
      (xorPairL1 (n := n) acc.length idx qs).all LayerGate.isBoundedFanIn2 = true ∧
      (xorPairL1 (n := n) acc.length idx qs).all LayerGate.isAC = true := by
    intro idx qs hle
    induction qs using list_pair_ind generalizing idx with
    | nil => simp [xorPairL1]
    | single _ => simp [xorPairL1]
    | pair _ _ rest ih =>
      have hr := ih (idx + 1) (by simp only [List.length_cons] at hle ⊢; omega)
      simp only [xorPairL1, List.all_cons, Bool.and_eq_true, LayerGate.refsLt,
        LayerGate.isBoundedFanIn2, LayerGate.isAC, decide_eq_true_eq, List.all_nil, Bool.and_true]
      simp only [List.length_cons] at hle
      exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, hr.1⟩,
        ⟨by simp, by simp, hr.2.1⟩, ⟨trivial, trivial, hr.2.2⟩⟩
  have h0 := hl0_wf ps (fun p hp => ⟨(hok p hp).1, (hok p hp).2.1⟩)
  have h1 := hl1_wf 0 ps (by simp [l0, xorPairL0_len])
  have hev : ∀ (idx : ℕ) (qs : List (ℕ × ℕ)),
      (∀ p ∈ qs, p.1 < acc.length ∧ p.2 < acc.length ∧ acc.getD p.2 false = !(acc.getD p.1 false)) →
      idx + qs.length / 2 ≤ ps.length / 2 →
      (∀ j (hj : j < qs.length / 2),
        acc2.getD (acc.length + l0.length + 2 * (idx + j)) false =
          xor (acc.getD (qs[2 * j]'(by omega)).1 false) (acc.getD (qs[2 * j + 1]'(by omega)).1 false) ∧
        acc2.getD (acc.length + l0.length + 2 * (idx + j) + 1) false =
          !(xor (acc.getD (qs[2 * j]'(by omega)).1 false) (acc.getD (qs[2 * j + 1]'(by omega)).1 false))) →
      let qs' := xorPairOut (acc.length + l0.length) idx qs
      (∀ p ∈ qs', p.1 < acc2.length ∧ p.2 < acc2.length ∧
        acc2.getD p.2 false = !(acc2.getD p.1 false)) ∧
      (qs'.map (fun p => acc2.getD p.1 false)).foldr xor false =
        (qs.map (fun p => acc.getD p.1 false)).foldr xor false := by
    intro idx qs
    induction qs using list_pair_ind generalizing idx with
    | nil =>
      intro _ _ _
      simp [xorPairOut]
    | single q =>
      intro hqs _ _
      have hkeep : ∀ w < acc.length, acc2.getD w false = acc.getD w false :=
        fun w hw => evalLayersAux_getD_lt x acc [l0, l1] hw
      have ha2_ge : acc.length ≤ acc2.length := by simp [acc2, acc1]
      have hq := hqs q (by simp)
      simp only [xorPairOut, List.mem_singleton, List.map_cons, List.map_nil, List.foldr_cons,
        List.foldr_nil]
      refine ⟨fun p hp => ?_, by rw [hkeep q.1 hq.1]⟩
      rw [hp]
      exact ⟨lt_of_lt_of_le hq.1 ha2_ge, lt_of_lt_of_le hq.2.1 ha2_ge,
        by rw [hkeep q.2 hq.2.1, hkeep q.1 hq.1, hq.2.2]⟩
    | pair a b rest ih =>
      rcases a with ⟨p₁, n₁⟩; rcases b with ⟨p₂, n₂⟩
      intro hqs hle hpair
      have h0p := hpair 0 (by simp)
      simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at h0p
      have hrec := ih (idx + 1) (fun q hq => hqs q (by simp [hq]))
        (by simp only [List.length_cons] at hle ⊢; omega)
        (fun j hj => by
          have h := hpair (j + 1) (by simp only [List.length_cons]; omega)
          have h1e : 2 * (j + 1) = (2 * j).succ.succ := by omega
          have h2e : 2 * (j + 1) + 1 = (2 * j + 1).succ.succ := by omega
          have hid : idx + (j + 1) = idx + 1 + j := by omega
          have hget1 : ((p₁, n₁) :: (p₂, n₂) :: rest)[2 * (j + 1)]'(by simp only [List.length_cons]; omega) =
              rest[2 * j]'(by omega) := by
            simp only [h1e, List.getElem_cons_succ]
          have hget2 : ((p₁, n₁) :: (p₂, n₂) :: rest)[2 * (j + 1) + 1]'(by simp only [List.length_cons]; omega) =
              rest[2 * j + 1]'(by omega) := by
            simp only [h2e, List.getElem_cons_succ]
          rw [hid, hget1, hget2] at h
          exact h)
      have ha2len : acc2.length = acc.length + l0.length + l1.length := by simp [acc2, acc1]; omega
      have hl1len : l1.length = 2 * (ps.length / 2) := xorPairL1_len _ _ _
      simp only [xorPairOut, List.mem_cons]
      refine ⟨?_, ?_⟩
      · rintro p (rfl | htl)
        · exact ⟨by simp at hle; omega, by simp at hle; omega, by rw [h0p.2, h0p.1]⟩
        · exact hrec.1 p htl
      · simp only [List.map_cons, List.foldr_cons, h0p.1, hrec.2]
        cases acc.getD p₁ false <;> cases acc.getD p₂ false <;> simp
  have hget0 : ∀ (qs : List (ℕ × ℕ)) (j : ℕ) (hj : j < qs.length / 2),
      ((xorPairL0 (n := n) qs).map (LayerGate.eval x acc)).getD (4 * j) false =
        (acc.getD (qs[2 * j]'(by omega)).1 false && acc.getD (qs[2 * j + 1]'(by omega)).2 false) ∧
      ((xorPairL0 (n := n) qs).map (LayerGate.eval x acc)).getD (4 * j + 1) false =
        (acc.getD (qs[2 * j]'(by omega)).2 false && acc.getD (qs[2 * j + 1]'(by omega)).1 false) ∧
      ((xorPairL0 (n := n) qs).map (LayerGate.eval x acc)).getD (4 * j + 2) false =
        (acc.getD (qs[2 * j]'(by omega)).1 false && acc.getD (qs[2 * j + 1]'(by omega)).1 false) ∧
      ((xorPairL0 (n := n) qs).map (LayerGate.eval x acc)).getD (4 * j + 3) false =
        (acc.getD (qs[2 * j]'(by omega)).2 false && acc.getD (qs[2 * j + 1]'(by omega)).2 false) := by
    intro qs j hj
    induction qs using list_pair_ind generalizing j with
    | nil => simp at hj
    | single _ => simp at hj
    | pair a b rest ih =>
      rcases a with ⟨p₁, n₁⟩; rcases b with ⟨p₂, n₂⟩
      cases j with
      | zero => simp [xorPairL0, LayerGate.eval]
      | succ j =>
        have h := ih j (by simp at hj; omega)
        have hidx1 : ((p₁, n₁) :: (p₂, n₂) :: rest)[2 * (j + 1)]'(by omega) =
            rest[2 * j]'(by simp at hj; omega) := by
          have : 2 * (j + 1) = (2 * j).succ.succ := by omega
          simp only [this, List.getElem_cons_succ]
        have hidx2 : ((p₁, n₁) :: (p₂, n₂) :: rest)[2 * (j + 1) + 1]'(by omega) =
            rest[2 * j + 1]'(by simp at hj; omega) := by
          have : 2 * (j + 1) + 1 = (2 * j + 1).succ.succ := by omega
          simp only [this, List.getElem_cons_succ]
        rw [hidx1, hidx2]
        have hstep : ∀ (g0 g1 g2 g3 : Bool) (t : List Bool) (k : ℕ),
            (g0 :: g1 :: g2 :: g3 :: t).getD (k.succ.succ.succ.succ) false = t.getD k false := by
          intro g0 g1 g2 g3 t k; rfl
        simp only [xorPairL0, List.map_cons,
          show 4 * (j + 1) = (4 * j).succ.succ.succ.succ by omega,
          show (4 * j).succ.succ.succ.succ + 1 = (4 * j + 1).succ.succ.succ.succ by omega,
          show (4 * j).succ.succ.succ.succ + 2 = (4 * j + 2).succ.succ.succ.succ by omega,
          show (4 * j).succ.succ.succ.succ + 3 = (4 * j + 3).succ.succ.succ.succ by omega,
          hstep]
        exact h
  have hget1 : ∀ (idx : ℕ) (qs : List (ℕ × ℕ)) (j : ℕ) (hj : j < qs.length / 2),
      ((xorPairL1 (n := n) acc.length idx qs).map (LayerGate.eval x acc1)).getD (2 * j) false =
        (acc1.getD (acc.length + 4 * (idx + j)) false ||
          acc1.getD (acc.length + 4 * (idx + j) + 1) false) ∧
      ((xorPairL1 (n := n) acc.length idx qs).map (LayerGate.eval x acc1)).getD (2 * j + 1) false =
        (acc1.getD (acc.length + 4 * (idx + j) + 2) false ||
          acc1.getD (acc.length + 4 * (idx + j) + 3) false) := by
    intro idx qs j hj
    induction qs using list_pair_ind generalizing idx j with
    | nil => simp at hj
    | single _ => simp at hj
    | pair _ _ rest ih =>
      cases j with
      | zero => simp [xorPairL1, LayerGate.eval]
      | succ j =>
        have h := ih (idx + 1) j (by simp at hj; omega)
        have hstep : ∀ (g0 g1 : Bool) (t : List Bool) (k : ℕ),
            (g0 :: g1 :: t).getD (k.succ.succ) false = t.getD k false := by
          intro g0 g1 t k; rfl
        simp only [xorPairL1, List.map_cons,
          show 2 * (j + 1) = (2 * j).succ.succ by omega,
          show (2 * j).succ.succ + 1 = (2 * j + 1).succ.succ by omega,
          hstep]
        rw [show idx + (j + 1) = idx + 1 + j by omega]
        exact h
  have hpair_all : ∀ j (hj : j < ps.length / 2),
      acc2.getD (acc.length + l0.length + 2 * (0 + j)) false =
        xor (acc.getD (ps[2 * j]'(by omega)).1 false) (acc.getD (ps[2 * j + 1]'(by omega)).1 false) ∧
      acc2.getD (acc.length + l0.length + 2 * (0 + j) + 1) false =
        !(xor (acc.getD (ps[2 * j]'(by omega)).1 false) (acc.getD (ps[2 * j + 1]'(by omega)).1 false)) := by
    intro j hj
    have g0 := hget0 ps j hj
    have g1 := hget1 0 ps j hj
    simp only [Nat.zero_add] at g1 ⊢
    have hq1 := (hok (ps[2 * j]'(by omega)) (List.getElem_mem _)).2.2
    have hq2 := (hok (ps[2 * j + 1]'(by omega)) (List.getElem_mem _)).2.2
    have ha1len : acc1.length = acc.length + l0.length := by simp [acc1]
    constructor
    · rw [show acc.length + l0.length + 2 * j = acc1.length + 2 * j by omega,
        append_getD_right acc1 _ false (2 * j), g1.1,
        append_getD_right acc _ false (4 * j), g0.1,
        show acc.length + 4 * j + 1 = acc.length + (4 * j + 1) by omega,
        append_getD_right acc _ false (4 * j + 1), g0.2.1, hq1, hq2]
      cases acc.getD (ps[2 * j]'(by omega)).1 false <;>
      cases acc.getD (ps[2 * j + 1]'(by omega)).1 false <;> decide
    · rw [show acc.length + l0.length + 2 * j + 1 = acc1.length + (2 * j + 1) by omega,
        append_getD_right acc1 _ false (2 * j + 1), g1.2,
        show acc.length + 4 * j + 2 = acc.length + (4 * j + 2) by omega,
        append_getD_right acc _ false (4 * j + 2), g0.2.2.1,
        show acc.length + 4 * j + 3 = acc.length + (4 * j + 3) by omega,
        append_getD_right acc _ false (4 * j + 3), g0.2.2.2, hq1, hq2]
      cases acc.getD (ps[2 * j]'(by omega)).1 false <;>
      cases acc.getD (ps[2 * j + 1]'(by omega)).1 false <;> decide
  have hev_final := hev 0 ps hok (by simp) hpair_all
  exact ⟨h0.1, h0.2.1, h0.2.2, h1.1, h1.2.1, h1.2.2, xorPairOut_len _ _ _,
    hev_final.1, hev_final.2⟩

private theorem xorRoundIter_spec {n : ℕ} (x : Fin n → Bool) (acc : List Bool)
    (r : ℕ) (ps : List (ℕ × ℕ))
    (hok : ∀ p ∈ ps, p.1 < acc.length ∧ p.2 < acc.length ∧
      acc.getD p.2 false = !(acc.getD p.1 false)) :
    let res := xorRoundIter acc.length r ps
    let acc' := evalLayersAux x acc res.1
    res.1.length = 2 * r ∧
    layersSize res.1 ≤ 6 * r * ps.length ∧
    layersWF acc.length res.1 = true ∧
    res.1.all (fun l => l.all LayerGate.isBoundedFanIn2) = true ∧
    res.1.all (fun l => l.all LayerGate.isAC) = true ∧
    res.2.length = halfIter r ps.length ∧
    (∀ p ∈ res.2, p.1 < acc'.length ∧ p.2 < acc'.length) ∧
    (res.2.map (fun p => acc'.getD p.1 false)).foldr xor false =
      (ps.map (fun p => acc.getD p.1 false)).foldr xor false := by
  induction r generalizing acc ps with
  | zero =>
    simp only [xorRoundIter, evalLayersAux, layersSize, layersWF, List.length_nil,
      Nat.mul_zero, List.map_nil, List.sum_nil, Nat.zero_le, List.all_nil, halfIter]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial,
      fun p hp => ⟨(hok p hp).1, (hok p hp).2.1⟩, trivial⟩
  | succ r ih =>
    have hs := xorRound_spec x acc ps hok
    set l0 := xorPairL0 (n := n) ps
    set l1 := xorPairL1 (n := n) acc.length 0 ps
    set ps' := xorPairOut (acc.length + l0.length) 0 ps
    set acc' := evalLayersAux x acc [l0, l1]
    have hacc'_len : acc'.length = acc.length + l0.length + l1.length := by
      simp [acc', evalLayersAux_length, layersSize]; omega
    have hrec := ih acc' ps' hs.2.2.2.2.2.2.2.1
    have hlen_le : ps'.length ≤ ps.length := by rw [hs.2.2.2.2.2.2.1]; omega
    have hstep_sz : l0.length + l1.length ≤ 6 * ps.length := by
      have hl0 : l0.length = 4 * (ps.length / 2) := xorPairL0_len ps
      have hl1 : l1.length = 2 * (ps.length / 2) := xorPairL1_len _ _ ps
      omega
    have hres_eq : xorRoundIter (n := n) acc.length (r + 1) ps =
        (l0 :: l1 :: (xorRoundIter (n := n) acc'.length r ps').1, (xorRoundIter (n := n) acc'.length r ps').2) := by
      simp only [xorRoundIter, l0, l1, ps', hacc'_len]
    dsimp only at hrec ⊢
    rw [hres_eq]
    refine ⟨by simp only [List.length_cons, hrec.1]; omega, ?_,
      by simp only [layersWF, Bool.and_eq_true]
         refine ⟨hs.1, hs.2.2.2.1, ?_⟩
         simpa [← hacc'_len, Nat.add_assoc] using hrec.2.2.1,
      by simp only [List.all_cons, Bool.and_eq_true]
         exact ⟨hs.2.1, hs.2.2.2.2.1, hrec.2.2.2.1⟩,
      by simp only [List.all_cons, Bool.and_eq_true]
         exact ⟨hs.2.2.1, hs.2.2.2.2.2.1, hrec.2.2.2.2.1⟩,
      by simp only [halfIter]; rw [hrec.2.2.2.2.2.1, hs.2.2.2.2.2.2.1],
      fun p hp => by simpa [evalLayersAux, acc'] using hrec.2.2.2.2.2.2.1 p hp,
      by simpa [evalLayersAux, acc'] using
           hrec.2.2.2.2.2.2.2.trans hs.2.2.2.2.2.2.2.2⟩
    have htail : layersSize (xorRoundIter (n := n) acc'.length r ps').1 ≤ 6 * r * ps.length :=
      hrec.2.1.trans (Nat.mul_le_mul_left _ hlen_le)
    simp only [layersSize, List.map_cons, List.sum_cons] at htail ⊢
    calc l0.length + (l1.length + ((xorRoundIter (n := n) acc'.length r ps').1.map List.length).sum)
        = (l0.length + l1.length) + ((xorRoundIter (n := n) acc'.length r ps').1.map List.length).sum := by omega
      _ ≤ 6 * ps.length + 6 * r * ps.length := Nat.add_le_add hstep_sz htail
      _ = 6 * (r + 1) * ps.length := by ring

/-- Balanced dual-rail XOR binary tree circuit for `PARITY_n`. -/
def parityCircuit (n : ℕ) : LayeredCircuit n :=
  if hn : n = 0 then
    LayeredCircuit.constCircuit n false
  else
    let negLayer : List (LayerGate n) := (List.range n).map (fun j => .not j)
    let ps0 : List (ℕ × ℕ) := (List.range n).map (fun j => (j, n + j))
    let r := Nat.clog 2 n
    let iter := xorRoundIter (n := n) (2 * n) r ps0
    { layers := negLayer :: iter.1
      out := (iter.2.headD (0, 0)).1
      wf := by
        let x0 : Fin n → Bool := fun _ => false
        let a1 := List.ofFn x0 ++ negLayer.map (LayerGate.eval x0 (List.ofFn x0))
        have hok : ∀ p ∈ ps0, p.1 < a1.length ∧ p.2 < a1.length ∧
            a1.getD p.2 false = !(a1.getD p.1 false) := by
          intro p hp
          rcases List.mem_map.mp hp with ⟨j, hj, rfl⟩
          have hjn : j < n := List.mem_range.mp hj
          refine ⟨by simp [a1, negLayer]; omega, by simp [a1, negLayer]; omega, ?_⟩
          rw [show n + j = (List.ofFn x0).length + j by simp, append_getD_right,
            append_getD_left (List.ofFn x0) _ false (by simp; exact hjn)]
          simp [negLayer, hjn, LayerGate.eval]
        have hs := xorRoundIter_spec x0 a1 r ps0 hok
        have ha1 : a1.length = 2 * n := by simp [a1, negLayer]; omega
        rw [ha1] at hs
        simp only [layersWF, Bool.and_eq_true, List.all_eq_true, negLayer, List.mem_map,
          List.mem_range, LayerGate.refsLt]
        refine ⟨fun _ ⟨j, hj, hje⟩ => hje ▸ by simpa [LayerGate.refsLt] using hj, ?_⟩
        rw [List.length_map, List.length_range, show n + n = 2 * n by omega]
        exact hs.2.2.1
      out_lt := by
        let x0 : Fin n → Bool := fun _ => false
        let a1 := List.ofFn x0 ++ negLayer.map (LayerGate.eval x0 (List.ofFn x0))
        have hok : ∀ p ∈ ps0, p.1 < a1.length ∧ p.2 < a1.length ∧
            a1.getD p.2 false = !(a1.getD p.1 false) := by
          intro p hp
          rcases List.mem_map.mp hp with ⟨j, hj, rfl⟩
          have hjn : j < n := List.mem_range.mp hj
          refine ⟨by simp [a1, negLayer]; omega, by simp [a1, negLayer]; omega, ?_⟩
          rw [show n + j = (List.ofFn x0).length + j by simp, append_getD_right,
            append_getD_left (List.ofFn x0) _ false (by simp; exact hjn)]
          simp [negLayer, hjn, LayerGate.eval]
        have hs := xorRoundIter_spec x0 a1 r ps0 hok
        have ha1 : a1.length = 2 * n := by simp [a1, negLayer]; omega
        have hne : iter.2 ≠ [] := by
          have : 0 < iter.2.length := by
            have hpos_it : ∀ k m, 0 < m → 0 < halfIter k m := by
              intro k; induction k with
              | zero => intro m hm; exact hm
              | succ k ihk => intro m hm; exact ihk _ (by omega)
            rw [show iter.2 = (xorRoundIter (n := n) a1.length r ps0).2 by rw [ha1], hs.2.2.2.2.2.1]
            simp only [ps0, List.length_map, List.length_range]
            exact hpos_it r n (by omega)
          exact List.ne_nil_of_length_pos this
        have hmem : iter.2.headD (0, 0) ∈ iter.2 := by
          cases h : iter.2 with
          | nil => exact absurd h hne
          | cons hd _ => simp
        have hlt := (hs.2.2.2.2.2.2.1 _ (by
          rw [show (xorRoundIter (n := n) a1.length r ps0).2 = iter.2 by rw [ha1]]; exact hmem)).1
        have hlen_end : (evalLayersAux x0 a1 (xorRoundIter (n := n) a1.length r ps0).1).length =
            n + layersSize (negLayer :: iter.1) := by
          rw [evalLayersAux_length, ha1]
          simp [layersSize, negLayer, iter]; omega
        exact lt_of_lt_of_eq hlt hlen_end }

theorem parityCircuit_depth_le (n : ℕ) :
    (parityCircuit n).depth ≤ 2 * Nat.clog 2 (n + 1) + 1 := by
  unfold parityCircuit LayeredCircuit.depth
  split_ifs with hn
  · simp [LayeredCircuit.constCircuit]
  · let x0 : Fin n → Bool := fun _ => false
    let negLayer : List (LayerGate n) := (List.range n).map (fun j => .not j)
    let ps0 : List (ℕ × ℕ) := (List.range n).map (fun j => (j, n + j))
    let a1 := List.ofFn x0 ++ negLayer.map (LayerGate.eval x0 (List.ofFn x0))
    have ha1 : a1.length = 2 * n := by simp [a1, negLayer]; omega
    have hok : ∀ p ∈ ps0, p.1 < a1.length ∧ p.2 < a1.length ∧
        a1.getD p.2 false = !(a1.getD p.1 false) := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨j, hj, rfl⟩
      have hjn : j < n := List.mem_range.mp hj
      refine ⟨by simp [a1, negLayer]; omega, by simp [a1, negLayer]; omega, ?_⟩
      rw [show n + j = (List.ofFn x0).length + j by simp, append_getD_right,
        append_getD_left (List.ofFn x0) _ false (by simp; exact hjn)]
      simp [negLayer, hjn, LayerGate.eval]
    have hs := xorRoundIter_spec x0 a1 (Nat.clog 2 n) ps0 hok
    have hdep : (xorRoundIter (n := n) (2 * n) (Nat.clog 2 n) ps0).1.length = 2 * Nat.clog 2 n := by
      rw [← ha1]; exact hs.1
    have hmono : Nat.clog 2 n ≤ Nat.clog 2 (n + 1) := Nat.clog_mono_right 2 (by omega)
    dsimp only [ps0] at hdep
    simp only [List.length_cons]
    rw [hdep]; omega

theorem parityCircuit_size_le (n : ℕ) :
    (parityCircuit n).size ≤ 6 * n * Nat.clog 2 (n + 1) + n + 1 := by
  unfold parityCircuit LayeredCircuit.size
  split_ifs with hn
  · simp [LayeredCircuit.constCircuit, layersSize]
  · let x0 : Fin n → Bool := fun _ => false
    let negLayer : List (LayerGate n) := (List.range n).map (fun j => .not j)
    let ps0 : List (ℕ × ℕ) := (List.range n).map (fun j => (j, n + j))
    let a1 := List.ofFn x0 ++ negLayer.map (LayerGate.eval x0 (List.ofFn x0))
    have ha1 : a1.length = 2 * n := by simp [a1, negLayer]; omega
    have hok : ∀ p ∈ ps0, p.1 < a1.length ∧ p.2 < a1.length ∧
        a1.getD p.2 false = !(a1.getD p.1 false) := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨j, hj, rfl⟩
      have hjn : j < n := List.mem_range.mp hj
      refine ⟨by simp [a1, negLayer]; omega, by simp [a1, negLayer]; omega, ?_⟩
      rw [show n + j = (List.ofFn x0).length + j by simp, append_getD_right,
        append_getD_left (List.ofFn x0) _ false (by simp; exact hjn)]
      simp [negLayer, hjn, LayerGate.eval]
    have hs := xorRoundIter_spec x0 a1 (Nat.clog 2 n) ps0 hok
    have hsz : layersSize (xorRoundIter (n := n) (2 * n) (Nat.clog 2 n) ps0).1 ≤
        6 * Nat.clog 2 n * n := by
      rw [← ha1]; simpa [ps0] using hs.2.1
    have hmono : Nat.clog 2 n ≤ Nat.clog 2 (n + 1) := Nat.clog_mono_right 2 (by omega)
    simp only [layersSize, List.map_cons, List.sum_cons, List.length_map, List.length_range]
    simp only [layersSize] at hsz
    nlinarith

theorem parityCircuit_eval (n : ℕ) (x : Fin n → Bool) :
    (parityCircuit n).eval x = parityFunc n x := by
  unfold parityCircuit
  split_ifs with hn
  · subst hn; simp [LayeredCircuit.constCircuit_eval, parityFunc]
  · let negLayer : List (LayerGate n) := (List.range n).map (fun j => .not j)
    let ps0 : List (ℕ × ℕ) := (List.range n).map (fun j => (j, n + j))
    let r := Nat.clog 2 n
    let a1 := List.ofFn x ++ negLayer.map (LayerGate.eval x (List.ofFn x))
    have ha1 : a1.length = 2 * n := by simp [a1, negLayer]; omega
    have hok : ∀ p ∈ ps0, p.1 < a1.length ∧ p.2 < a1.length ∧
        a1.getD p.2 false = !(a1.getD p.1 false) := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨j, hj, rfl⟩
      have hjn : j < n := List.mem_range.mp hj
      refine ⟨by simp [a1, negLayer]; omega, by simp [a1, negLayer]; omega, ?_⟩
      rw [show n + j = (List.ofFn x).length + j by simp, append_getD_right,
        append_getD_left (List.ofFn x) _ false (by simp; exact hjn)]
      simp [negLayer, hjn, LayerGate.eval]
    have hs := xorRoundIter_spec x a1 r ps0 hok
    have hres_len : (xorRoundIter (n := n) a1.length r ps0).2.length = 1 := by
      have h1 : (xorRoundIter (n := n) a1.length r ps0).2.length ≤ 1 := by
        rw [hs.2.2.2.2.2.1]; simp only [ps0, List.length_map, List.length_range]
        exact halfIter_le_one r n (Nat.le_pow_clog (by norm_num) n)
      have h2 : 0 < (xorRoundIter (n := n) a1.length r ps0).2.length := by
        rw [hs.2.2.2.2.2.1]; simp only [ps0, List.length_map, List.length_range]
        have : ∀ k m, 0 < m → 0 < halfIter k m := by
          intro k; induction k with
          | zero => intro m hm; exact hm
          | succ k ihk => intro m hm; exact ihk _ (by omega)
        exact this r n (by omega)
      omega
    obtain ⟨p0, hp0⟩ : ∃ p0, (xorRoundIter (n := n) a1.length r ps0).2 = [p0] :=
      List.length_eq_one_iff.mp hres_len
    have hev := hs.2.2.2.2.2.2.2
    rw [hp0] at hev
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Bool.xor_false] at hev
    have hfold_eq : (ps0.map (fun p => a1.getD p.1 false)).foldr xor false = parityFunc n x := by
      simp only [ps0, List.map_map, Function.comp_def, parityFunc]
      have hlist : (List.range n).map (fun j => a1.getD j false) =
          (List.finRange n).map (fun i => x i) := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.length_map, List.length_range] at h1
          simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
          rw [append_getD_left (List.ofFn x) _ false (by simp; exact h1)]
          simp [h1]
      rw [hlist, List.foldr_map]
    simp only [LayeredCircuit.eval, LayeredCircuit.evalValues, evalLayersAux]
    rw [show (xorRoundIter (n := n) (2 * n) r ps0) = (xorRoundIter (n := n) a1.length r ps0) by rw [ha1], hp0]
    simp only [List.headD_cons]
    exact hev.trans hfold_eq

/-- **Theorem (`[PROVED]`):** `PARITY_n ∈ NC^1` via balanced dual-rail XOR binary tree. -/
theorem parity_in_NC1 : InNC 1 parityFunc := by
  refine ⟨6 * Polynomial.X * (Polynomial.X + 1) + Polynomial.X + 1, 2, fun n => ?_⟩
  let C := parityCircuit n
  have hba : C.isBoundedFanIn2 = true ∧ C.isAC = true := by
    unfold C parityCircuit
    split_ifs with hn
    · simp [LayeredCircuit.constCircuit, LayeredCircuit.isBoundedFanIn2, LayeredCircuit.isAC,
        LayerGate.isBoundedFanIn2, LayerGate.isAC]
    · let x0 : Fin n → Bool := fun _ => false
      let negLayer : List (LayerGate n) := (List.range n).map (fun j => .not j)
      let ps0 : List (ℕ × ℕ) := (List.range n).map (fun j => (j, n + j))
      let a1 := List.ofFn x0 ++ negLayer.map (LayerGate.eval x0 (List.ofFn x0))
      have ha1 : a1.length = 2 * n := by simp [a1, negLayer]; omega
      have hok : ∀ p ∈ ps0, p.1 < a1.length ∧ p.2 < a1.length ∧
          a1.getD p.2 false = !(a1.getD p.1 false) := by
        intro p hp
        rcases List.mem_map.mp hp with ⟨j, hj, rfl⟩
        have hjn : j < n := List.mem_range.mp hj
        refine ⟨by simp [a1, negLayer]; omega, by simp [a1, negLayer]; omega, ?_⟩
        rw [show n + j = (List.ofFn x0).length + j by simp, append_getD_right,
          append_getD_left (List.ofFn x0) _ false (by simp; exact hjn)]
        simp [negLayer, hjn, LayerGate.eval]
      have hs := xorRoundIter_spec x0 a1 (Nat.clog 2 n) ps0 hok
      rw [ha1] at hs
      refine ⟨?_, ?_⟩
      · simp only [LayeredCircuit.isBoundedFanIn2, List.all_cons, Bool.and_eq_true]
        exact ⟨by simp [List.all_map, Function.comp_def, LayerGate.isBoundedFanIn2],
          hs.2.2.2.1⟩
      · simp only [LayeredCircuit.isAC, List.all_cons, Bool.and_eq_true]
        exact ⟨by simp [List.all_map, Function.comp_def, LayerGate.isAC],
          hs.2.2.2.2.1⟩
  refine ⟨C, hba.1, hba.2, ?_, ?_, parityCircuit_eval n⟩
  · have hs := parityCircuit_size_le n
    have hclog : Nat.clog 2 (n + 1) ≤ n + 1 :=
      (Nat.clog_le_iff_le_pow (by norm_num)).mpr (le_of_lt Nat.lt_two_pow_self)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat,
      Polynomial.eval_one]
    nlinarith
  · have hd := parityCircuit_depth_le n
    dsimp only [C]
    simp only [pow_one]
    have hclog_mono : Nat.clog 2 n ≤ Nat.clog 2 (n + 1) := Nat.clog_mono_right 2 (Nat.le_succ n)
    omega

/-- Concrete witness for `PARITY_4`. -/
theorem parity_witness_4 :
    (parityCircuit 4).depth ≤ 7 ∧
    (parityCircuit 4).eval (fun i => decide (i.val % 2 = 0)) = false ∧
    (parityCircuit 4).eval (fun i => decide (i.val = 0 ∨ i.val = 1 ∨ i.val = 3)) = true := by
  refine ⟨(parityCircuit_depth_le 4).trans (by decide), ?_, ?_⟩
  · rw [parityCircuit_eval]; decide
  · rw [parityCircuit_eval]; decide

end ComplexityTheory.CircuitDepthNC


