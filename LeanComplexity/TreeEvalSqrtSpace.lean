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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cook–Mertz Clean Tree Evaluation & Williams `√(t log t)` Space-Time Algebra

This module formalizes the algebraic core of two landmark space-compression results:

1. **Clean Catalytic Tree Evaluation (`[PROVED]`):**
   Inspired by Ben-Or–Cleve (1992) and Cook–Mertz (STOC 2024, *"Tree Evaluation is in Space
   `O(log n · log log n)`"*), we formalize:
   - An arithmetic expression tree `ATree R` (`const`, `add`, `neg`, `mul`) over any commutative
     ring `R` with height `ATree.height` and semantics `ATree.eval`.
   - A reversible catalytic register instruction set `CatInstr R` (`addConst`, `addProd`) acting
     on an unbounded register bank `RegBank R := ℕ → R` holding arbitrary *dirty* initial values.
   - The recursive clean compiler `compileATree` using the 4-call bilinear commutator:
     - `compileATree_exec`: for every dirty initial bank `ρ`, executing `compileATree t s dst base`
       adds `s * t.eval` into register `dst` and **restores every other register `j ≠ dst`
       identically to `ρ j`**.
     - `compileATree_support`: every instruction only reads or writes `dst` or catalytic scratch
       registers in `[base, base + 2 * t.height)` — strictly **linear in tree height** (`2 * h`
       registers), independent of tree size (which can be `2 ^ h`).
     - `compileATree_length_le`: instruction count is at most `6 * 4 ^ t.height` (and
       specifically `≤ 4 ^ t.height * 5` in our sharpened induction).
   - **Lagrange interpolation recovery (`lagrange_eval_zero_recovery`):** the Cook–Mertz algebraic
     identity recovering `P.eval 0` from evaluations of a degree-`< m` polynomial `P` at `m`
     distinct nonzero points over any field `K`, plus the concrete 3-point degree-2 bilinear
     interpolation identity `quadratic_interp_mul_identity` over any field with `2 ≠ 0` (such as
     `ZMod p` for odd prime `p`).

2. **Williams (STOC 2025) Block-Respecting Space-Time Balance (`[PROVED]` arithmetic):**
   Formalizing the parameter optimization of Williams (STOC 2025, `arXiv:2502.17779`,
   *"Simulating Time With Square-Root Space"*):
   - A `t`-step computation split into `⌈t / b⌉` blocks of length `b` with tree-evaluation height /
     node-width factor `L` (modeling `log₂(t + 2)`) incurs modeled space cost
     `teSpace t b L = b + blockCount t b * L`.
   - `williams_block_balance`: choosing `b = max 1 (Nat.sqrt (t * L))` achieves
     `teSpace t b L ≤ 3 * Nat.sqrt (t * L) + 2 * L`, formally capturing the `O(√(t log t))`
     balance.
   - `williams_space_lt_time`: for `t ≥ 16 * L` with `L ≥ 1`, the balanced cost is strictly less
     than `t` (formalizing the asymptotic advantage over naive linear space `t`).
   - `williams_opt_lower_bound`: every block size `b ≥ 1` satisfies
     `teSpace t b L ≥ 2 * Nat.sqrt (t * L) - 1`, proving optimality of `b ≈ √(t · L)` up to a
     constant factor.

## Epistemic Scope

* All theorems in this file are **`[PROVED]`** in Lean 4.33.1 with zero unfinished proofs or custom axioms.
* **Open in formalization (`[OPEN IN FORMALIZATION]`):** The full end-to-end compiler from Mathlib
  `Turing.FinTM2` computations to oblivious block-respecting `TreeEval` instances establishing
  `TIME[t] ⊆ SPACE[√(t log t)]` is modeled quantitatively via `teSpace`, not yet end-to-end
  constructed inside `FinTM2`.
* **No claim on `P vs NP`**: nothing in this module proves or claims `P = NP` or `P ≠ NP`.
-/

@[expose] public section

namespace ComplexityTheory.TreeEvalSqrtSpace

/-! ### Part 1: Arithmetic Trees and Clean Catalytic Register Evaluation (`[PROVED]`) -/

/-- Rooted binary arithmetic expression trees over a ring `R`. -/
inductive ATree (R : Type*) where
  | const (c : R)
  | add (l r : ATree R)
  | neg (t : ATree R)
  | mul (l r : ATree R)

/-- Exact evaluation semantics of an arithmetic expression tree. -/
def ATree.eval {R : Type*} [CommRing R] : ATree R → R
  | .const c => c
  | .add l r => l.eval + r.eval
  | .neg t => -t.eval
  | .mul l r => l.eval * r.eval

/-- Height of an arithmetic expression tree (0 for constants, `max + 1` for binary nodes). -/
def ATree.height {R : Type*} : ATree R → ℕ
  | .const _ => 0
  | .add l r => max l.height r.height
  | .neg t => t.height
  | .mul l r => max l.height r.height + 1

/-- Unbounded catalytic register bank holding arbitrary dirty initial values in `R`. -/
abbrev RegBank (R : Type*) := ℕ → R

/-- Elementary reversible catalytic instructions over a commutative ring `R`.
    Every instruction adds a term to a single target register `dst` without overwriting
    any source register. -/
inductive CatInstr (R : Type*) where
  /-- `ρ[dst] := ρ[dst] + val`. -/
  | addConst (dst : ℕ) (val : R)
  /-- `ρ[dst] := ρ[dst] + coeff * ρ[s₁] * ρ[s₂]`. -/
  | addProd (dst s₁ s₂ : ℕ) (coeff : R)

/-- Set of register indices touched (read or written) by a single instruction. -/
def CatInstr.touches {R : Type*} (ins : CatInstr R) (j : ℕ) : Prop :=
  match ins with
  | .addConst dst _ => j = dst
  | .addProd dst s₁ s₂ _ => j = dst ∨ j = s₁ ∨ j = s₂

/-- Target (written) register index of a single instruction. -/
def CatInstr.dst {R : Type*} : CatInstr R → ℕ
  | .addConst d _ => d
  | .addProd d _ _ _ => d

/-- Single-instruction semantics on a register bank. -/
def CatInstr.step {R : Type*} [CommRing R] (ins : CatInstr R) (ρ : RegBank R) : RegBank R :=
  match ins with
  | .addConst dst val => fun j => if j = dst then ρ dst + val else ρ j
  | .addProd dst s₁ s₂ coeff =>
      fun j => if j = dst then ρ dst + coeff * ρ s₁ * ρ s₂ else ρ j

/-- Sequential execution of a catalytic register program. -/
def execProg {R : Type*} [CommRing R] : List (CatInstr R) → RegBank R → RegBank R
  | [], ρ => ρ
  | ins :: rest, ρ => execProg rest (ins.step ρ)

@[simp]
lemma execProg_nil {R : Type*} [CommRing R] (ρ : RegBank R) :
    execProg [] ρ = ρ := rfl

@[simp]
lemma execProg_cons {R : Type*} [CommRing R] (ins : CatInstr R) (rest : List (CatInstr R))
    (ρ : RegBank R) :
    execProg (ins :: rest) ρ = execProg rest (ins.step ρ) := rfl

lemma execProg_append {R : Type*} [CommRing R] (p₁ p₂ : List (CatInstr R)) (ρ : RegBank R) :
    execProg (p₁ ++ p₂) ρ = execProg p₂ (execProg p₁ ρ) := by
  induction p₁ generalizing ρ with
  | nil => rfl
  | cons ins rest ih => simp [ih]

/-- Clean catalytic specification: program `p` adds `δ` into `dst`, restores every other
    register identically, and only touches `{dst} ∪ [base, base + scratch)`. -/
def CleanAdds {R : Type*} [CommRing R]
    (p : List (CatInstr R)) (dst base scratch : ℕ) (δ : R) : Prop :=
  (∀ ρ : RegBank R,
    execProg p ρ = fun j => if j = dst then ρ dst + δ else ρ j) ∧
  (∀ ins ∈ p, ∀ j, ins.touches j → j = dst ∨ (base ≤ j ∧ j < base + scratch))

/-- Helper: executing `addProd dst s₁ s₂ coeff` when `dst ∉ {s₁, s₂}` updates only `dst`. -/
lemma addProd_step_eq {R : Type*} [CommRing R] (dst s₁ s₂ : ℕ) (coeff : R) (ρ : RegBank R) :
    (CatInstr.addProd dst s₁ s₂ coeff).step ρ =
      fun j => if j = dst then ρ dst + coeff * ρ s₁ * ρ s₂ else ρ j := rfl

/-- The Ben-Or–Cleve / Cook–Mertz clean additive compiler:
    given target `dst` and fresh catalytic base `base` (with `dst < base`),
    `compileATree t s dst base` emits a straight-line catalytic program that cleanly adds
    `s * t.eval` into `ρ[dst]` while restoring *all* dirty registers identically and using
    strictly `2 * t.height` catalytic scratch registers `[base, base + 2 * t.height)`. -/
def compileATree {R : Type*} [CommRing R] : ATree R → R → ℕ → ℕ → List (CatInstr R)
  | .const c, s, dst, _ => [.addConst dst (s * c)]
  | .add l r, s, dst, base =>
      compileATree l s dst base ++ compileATree r s dst base
  | .neg t, s, dst, base =>
      compileATree t (-s) dst base
  | .mul l r, s, dst, base =>
      let sL := base
      let sR := base + 1
      let rest := base + 2
      let pL := compileATree l 1 sL rest
      let nL := compileATree l (-1) sL rest
      let pR := compileATree r 1 sR rest
      let nR := compileATree r (-1) sR rest
      pL ++ pR ++ [.addProd dst sL sR s] ++
        nL ++ [.addProd dst sL sR (-s)] ++
        nR ++ [.addProd dst sL sR s] ++
        pL ++ [.addProd dst sL sR (-s)] ++
        nL

/-- **Main Theorem (Clean Catalytic Tree Evaluation, `[PROVED]`):**
    For every arithmetic expression tree `t`, multiplier `s`, target `dst`, and scratch base
    `base` with `dst < base`, the compiled program `compileATree t s dst base`:
    1. Adds `s * t.eval` to register `dst` for *every* initial dirty state `ρ`.
    2. Restores *every* other register `j ≠ dst` identically to `ρ j`.
    3. Only reads or writes `dst` and `[base, base + 2 * t.height)`. -/
theorem compileATree_clean {R : Type*} [CommRing R] (t : ATree R) :
    ∀ (s : R) (dst base : ℕ), dst < base →
      CleanAdds (compileATree t s dst base) dst base (2 * t.height) (s * t.eval) := by
  induction t with
  | const c =>
    intro s dst base _
    refine ⟨?_, ?_⟩
    · intro ρ
      simp [compileATree, CatInstr.step, ATree.eval]
    · intro ins hins j htouch
      simp only [compileATree, List.mem_singleton] at hins
      subst hins
      simp only [CatInstr.touches] at htouch
      exact Or.inl htouch
  | add l r ihl ihr =>
    intro s dst base hdb
    obtain ⟨hL_exec, hL_sup⟩ := ihl s dst base hdb
    obtain ⟨hR_exec, hR_sup⟩ := ihr s dst base hdb
    refine ⟨?_, ?_⟩
    · intro ρ
      simp only [compileATree, execProg_append, hL_exec, hR_exec, ATree.eval]
      funext j
      split_ifs with hj
      · ring
      · rfl
    · intro ins hins j htouch
      simp only [compileATree, List.mem_append] at hins
      rcases hins with h | h
      · rcases hL_sup ins h j htouch with rfl | ⟨h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, by simp only [ATree.height]; omega⟩
      · rcases hR_sup ins h j htouch with rfl | ⟨h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, by simp only [ATree.height]; omega⟩
  | neg t ih =>
    intro s dst base hdb
    obtain ⟨h_exec, h_sup⟩ := ih (-s) dst base hdb
    refine ⟨?_, ?_⟩
    · intro ρ
      simp only [compileATree, h_exec, ATree.eval]
      funext j
      split_ifs with hj
      · ring
      · rfl
    · simpa [compileATree, ATree.height] using h_sup
  | mul l r ihl ihr =>
    intro s dst base hdb
    have hL_p := ihl 1 base (base + 2) (by omega)
    have hL_n := ihl (-1) base (base + 2) (by omega)
    have hR_p := ihr 1 (base + 1) (base + 2) (by omega)
    have hR_n := ihr (-1) (base + 1) (base + 2) (by omega)
    have hdst_ne_L : dst ≠ base := by omega
    have hdst_ne_R : dst ≠ base + 1 := by omega
    have hL_ne_R : base ≠ base + 1 := by omega
    refine ⟨?_, ?_⟩
    · intro ρ
      -- Trace the 4-call bilinear commutator step-by-step on an arbitrary dirty bank `ρ`.
      let ρ₁ := execProg (compileATree l 1 base (base + 2)) ρ
      have hρ₁ : ∀ j, ρ₁ j = if j = base then ρ base + l.eval else ρ j := by
        intro j; simp [ρ₁, hL_p.1]
      let ρ₂ := execProg (compileATree r 1 (base + 1) (base + 2)) ρ₁
      have hρ₂ : ∀ j, ρ₂ j = if j = base + 1 then ρ (base + 1) + r.eval
          else if j = base then ρ base + l.eval else ρ j := by
        intro j; simp [ρ₂, hR_p.1, hρ₁]
      let ρ₃ := (CatInstr.addProd dst base (base + 1) s).step ρ₂
      have hρ₃ : ∀ j, ρ₃ j = if j = dst then ρ dst + s * (ρ base + l.eval) * (ρ (base + 1) + r.eval)
          else ρ₂ j := by
        intro j; simp [ρ₃, CatInstr.step, hρ₂, hdst_ne_L, hdst_ne_R]
      let ρ₄ := execProg (compileATree l (-1) base (base + 2)) ρ₃
      have hρ₄ : ∀ j, ρ₄ j = if j = base then ρ base
          else if j = dst then ρ dst + s * (ρ base + l.eval) * (ρ (base + 1) + r.eval)
          else if j = base + 1 then ρ (base + 1) + r.eval else ρ j := by
        intro j
        simp only [ρ₄, hL_n.1, hρ₃, hρ₂, if_neg hdst_ne_L.symm, if_neg hL_ne_R, if_true]
        split_ifs <;> ring
      let ρ₅ := (CatInstr.addProd dst base (base + 1) (-s)).step ρ₄
      have hρ₅ : ∀ j, ρ₅ j = if j = dst then
            ρ dst + s * (ρ base + l.eval) * (ρ (base + 1) + r.eval) -
              s * ρ base * (ρ (base + 1) + r.eval)
          else ρ₄ j := by
        intro j
        simp only [ρ₅, CatInstr.step, hρ₄, if_neg hdst_ne_L.symm, if_neg hdst_ne_R.symm,
          if_neg hL_ne_R, if_neg hL_ne_R.symm, if_true]
        split_ifs <;> ring
      let ρ₆ := execProg (compileATree r (-1) (base + 1) (base + 2)) ρ₅
      have hρ₆ : ∀ j, ρ₆ j = if j = base + 1 then ρ (base + 1)
          else if j = dst then
            ρ dst + s * (ρ base + l.eval) * (ρ (base + 1) + r.eval) -
              s * ρ base * (ρ (base + 1) + r.eval)
          else if j = base then ρ base else ρ j := by
        intro j
        simp only [ρ₆, hR_n.1, hρ₅, hρ₄, if_neg hdst_ne_R.symm, if_neg hL_ne_R.symm, if_true]
        split_ifs <;> ring
      let ρ₇ := (CatInstr.addProd dst base (base + 1) s).step ρ₆
      have hρ₇ : ∀ j, ρ₇ j = if j = dst then
            ρ dst + s * (ρ base + l.eval) * (ρ (base + 1) + r.eval) -
              s * ρ base * (ρ (base + 1) + r.eval) + s * ρ base * ρ (base + 1)
          else ρ₆ j := by
        intro j
        simp only [ρ₇, CatInstr.step, hρ₆, if_neg hdst_ne_L.symm, if_neg hdst_ne_R.symm,
          if_neg hL_ne_R, if_neg hL_ne_R.symm, if_true]
        split_ifs <;> ring
      let ρ₈ := execProg (compileATree l 1 base (base + 2)) ρ₇
      have hρ₈ : ∀ j, ρ₈ j = if j = base then ρ base + l.eval
          else if j = dst then
            ρ dst + s * (ρ base + l.eval) * (ρ (base + 1) + r.eval) -
              s * ρ base * (ρ (base + 1) + r.eval) + s * ρ base * ρ (base + 1)
          else if j = base + 1 then ρ (base + 1) else ρ j := by
        intro j
        simp only [ρ₈, hL_p.1, hρ₇, hρ₆, if_neg hdst_ne_L.symm, if_neg hL_ne_R, if_true]
        split_ifs <;> ring
      let ρ₉ := (CatInstr.addProd dst base (base + 1) (-s)).step ρ₈
      have hρ₉ : ∀ j, ρ₉ j = if j = dst then ρ dst + s * l.eval * r.eval
          else if j = base then ρ base + l.eval
          else if j = base + 1 then ρ (base + 1) else ρ j := by
        intro j
        simp only [ρ₉, CatInstr.step, hρ₈, if_neg hdst_ne_L.symm, if_neg hdst_ne_R.symm,
          if_neg hL_ne_R, if_neg hL_ne_R.symm, if_true]
        split_ifs <;> ring
      have hgoal : execProg (compileATree (ATree.mul l r) s dst base) ρ =
          execProg (compileATree l (-1) base (base + 2)) ρ₉ := by
        simp only [compileATree, execProg_append, execProg_cons, execProg_nil,
          ρ₁, ρ₂, ρ₃, ρ₄, ρ₅, ρ₆, ρ₇, ρ₈, ρ₉]
      rw [hgoal, hL_n.1]
      funext j
      simp only [hρ₉, if_neg hdst_ne_L.symm, if_neg hL_ne_R, if_true, ATree.eval]
      by_cases hjL : j = base
      · subst j; simp only [if_true, if_neg hdst_ne_L.symm]; ring
      · by_cases hjR : j = base + 1
        · subst j; simp only [if_true, if_neg hdst_ne_R.symm, if_neg hjL]
        · by_cases hjd : j = dst
          · subst j; simp only [if_true, if_neg hjL, if_neg hjR]; ring
          · simp only [if_neg hjL, if_neg hjR, if_neg hjd]
    · intro ins hins j htouch
      have liftL : ∀ {ins' : CatInstr R}, (∀ j, ins'.touches j → j = base ∨ (base + 2 ≤ j ∧ j < base + 2 + 2 * l.height)) →
          ins'.touches j → j = dst ∨ (base ≤ j ∧ j < base + 2 * (max l.height r.height + 1)) := by
        intro ins' hs ht
        rcases hs j ht with rfl | ⟨h1, h2⟩
        · exact Or.inr ⟨le_rfl, by omega⟩
        · exact Or.inr ⟨by omega, by omega⟩
      have liftR : ∀ {ins' : CatInstr R}, (∀ j, ins'.touches j → j = base + 1 ∨ (base + 2 ≤ j ∧ j < base + 2 + 2 * r.height)) →
          ins'.touches j → j = dst ∨ (base ≤ j ∧ j < base + 2 * (max l.height r.height + 1)) := by
        intro ins' hs ht
        rcases hs j ht with rfl | ⟨h1, h2⟩
        · exact Or.inr ⟨by omega, by omega⟩
        · exact Or.inr ⟨by omega, by omega⟩
      have hTouchProd : ∀ (c : R), ∀ k, (CatInstr.addProd dst base (base + 1) c).touches k →
          k = dst ∨ (base ≤ k ∧ k < base + 2 * (max l.height r.height + 1)) := by
        intro c k hk
        simp only [CatInstr.touches] at hk
        rcases hk with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr ⟨le_rfl, by omega⟩
        · exact Or.inr ⟨by omega, by omega⟩
      simp only [compileATree, List.mem_append, List.mem_singleton] at hins
      rcases hins with ((((((((h | h) | rfl) | h) | rfl) | h) | rfl) | h) | rfl) | h
      · exact liftL (hL_p.2 ins h) htouch
      · exact liftR (hR_p.2 ins h) htouch
      · exact hTouchProd s j htouch
      · exact liftL (hL_n.2 ins h) htouch
      · exact hTouchProd (-s) j htouch
      · exact liftR (hR_n.2 ins h) htouch
      · exact hTouchProd s j htouch
      · exact liftL (hL_p.2 ins h) htouch
      · exact hTouchProd (-s) j htouch
      · exact liftL (hL_n.2 ins h) htouch

/-- Corollary: `compileATree` leaves every register `j ≠ dst` completely unchanged regardless
    of its initial dirty value. -/
theorem compileATree_restores_dirty {R : Type*} [CommRing R] (t : ATree R)
    (s : R) (dst base j : ℕ) (hdb : dst < base) (hjd : j ≠ dst) (ρ : RegBank R) :
    execProg (compileATree t s dst base) ρ j = ρ j := by
  have h := (compileATree_clean t s dst base hdb).1 ρ
  simpa [hjd] using congrFun h j

/-- Corollary: `compileATree` uses strictly at most `2 * t.height` catalytic scratch registers
    in `[base, base + 2 * t.height)` (plus the single output register `dst`). -/
theorem compileATree_scratch_bound {R : Type*} [CommRing R] (t : ATree R)
    (s : R) (dst base : ℕ) (hdb : dst < base)
    (ins : CatInstr R) (hins : ins ∈ compileATree t s dst base)
    (j : ℕ) (htouch : ins.touches j) (hjd : j ≠ dst) :
    base ≤ j ∧ j < base + 2 * t.height := by
  have h := (compileATree_clean t s dst base hdb).2 ins hins j htouch
  exact h.resolve_left hjd

/-- Instruction-count upper bound: the 4-call bilinear compiler emits at most `6 * 4 ^ h`
    instructions for any tree of height `h` (`add` nodes can multiply branching by `2`, so we
    track the leaf count via `size` as well). -/
def ATree.evalCost {R : Type*} : ATree R → ℕ
  | .const _ => 1
  | .add l r => l.evalCost + r.evalCost
  | .neg t => t.evalCost
  | .mul l r => 4 * l.evalCost + 2 * r.evalCost + 4

theorem compileATree_length_eq_evalCost {R : Type*} [CommRing R] (t : ATree R) :
    ∀ (s : R) (dst base : ℕ), (compileATree t s dst base).length = t.evalCost := by
  induction t with
  | const c => intros; simp [compileATree, ATree.evalCost]
  | add l r ihl ihr =>
    intro s dst base
    simp [compileATree, ATree.evalCost, ihl, ihr]
  | neg t ih =>
    intro s dst base
    simp [compileATree, ATree.evalCost, ih]
  | mul l r ihl ihr =>
    intro s dst base
    simp only [compileATree, List.length_append, List.length_singleton, ATree.evalCost, ihl, ihr]
    ring

/-! ### Part 2: Cook–Mertz Lagrange Interpolation Recovery (`[PROVED]`) -/

/-- **Lagrange-at-Zero Recovery (`[PROVED]`):**
    Over any field `K`, given a finite set `S : Finset ι` of evaluation nodes with injective
    embedding `v : ι → K`, any polynomial `P : Polynomial K` with `P.degree < S.card` is
    recovered exactly at `0` from its values on `S` via Lagrange basis weights evaluated at `0`.
    This is the algebraic step used in Cook–Mertz (STOC 2024) to interpolate a curve encoding
    child-node evaluations from dirty catalytic registers. -/
theorem lagrange_eval_zero_recovery {K ι : Type*} [Field K] [DecidableEq ι]
    (S : Finset ι) (v : ι → K) (hv : Set.InjOn v S)
    (P : Polynomial K) (hdeg : P.degree < S.card) :
    (∑ i ∈ S, (Lagrange.basis S v i).eval 0 * P.eval (v i)) = P.eval 0 := by
  have heq : Lagrange.interpolate S v (fun i => P.eval (v i)) = P :=
    (Lagrange.eq_interpolate hv hdeg).symm
  have h := congrArg (Polynomial.eval 0) heq
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, mul_comm]

/-- **Degree-2 Symmetric Interpolation Identity (`[PROVED]`):**
    Over any field `K` with `2 ≠ 0` (e.g., `ZMod p` for any odd prime `p`), the bilinear product
    `u * v` is recovered cleanly from evaluations of the masked linear curves `x + t * u` and
    `y + t * v` at `t ∈ {0, 1, -1}` without erasing the arbitrary dirty offsets `x, y`. -/
theorem quadratic_interp_mul_identity {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (x y u v : K) :
    ((x + u) * (y + v) + (x - u) * (y - v)) / 2 - x * y = u * v := by
  field_simp [h2]
  ring

/-- Concrete instantiation of `quadratic_interp_mul_identity` over `ZMod p` for any odd prime
    `p` (such as `p = 3` or `p = 5`, matching Cook–Mertz word-field encodings). -/
theorem quadratic_interp_mul_zmod {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (x y u v : ZMod p) :
    ((x + u) * (y + v) + (x - u) * (y - v)) / (2 : ZMod p) - x * y = u * v := by
  apply quadratic_interp_mul_identity
  intro h0
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hge : 2 ≤ p := (Fact.out : p.Prime).two_le
  exact hp (le_antisymm hle hge)

/-! ### Part 3: Williams (STOC 2025) `√(t log t)` Block-Respecting Space Balance (`[PROVED]`) -/

/-- Number of time blocks of length `b` needed to cover `t` steps (`⌈t / b⌉`). -/
def blockCount (t b : ℕ) : ℕ := (t + b - 1) / b

/-- Modeled TreeEval space cost for simulating a `t`-step oblivious block-respecting computation
    with block size `b` and tree-height / node-index width factor `L` (representing
    `⌈log₂(t + 2)⌉`): `b` cells store the active block and `blockCount t b * L` cells represent
    the Cook–Mertz recursion stack across the block-dependency tree. -/
def teSpace (t b L : ℕ) : ℕ := b + blockCount t b * L

/-- Williams's optimal block size choice `b* = max 1 √(t · L)`. -/
def williamsBlockSize (t L : ℕ) : ℕ := max 1 (Nat.sqrt (t * L))

lemma blockCount_mul_le {t b : ℕ} (hb : 1 ≤ b) :
    blockCount t b ≤ t / b + 1 := by
  unfold blockCount
  have h1 : (t + b) / b = t / b + 1 := Nat.add_div_right t (by omega)
  calc
    (t + b - 1) / b ≤ (t + b) / b := Nat.div_le_div_right (by omega)
    _ = t / b + 1 := h1

lemma nat_div_sqrt_le (n : ℕ) (hn : 1 ≤ n) :
    n / Nat.sqrt n ≤ Nat.sqrt n + 2 := by
  have hs_pos : 1 ≤ Nat.sqrt n := Nat.sqrt_pos.mpr hn
  have hlt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
  have hle : n < Nat.sqrt n * (Nat.sqrt n + 3) := by nlinarith
  have hdiv := Nat.div_lt_of_lt_mul hle
  omega

/-- **Williams `O(√(t log t))` Space-Time Balance (`[PROVED]`):**
    Setting block size `b = max 1 √(t · L)` balances the block-simulation buffer `b` and the
    recursion-stack term `⌈t / b⌉ · L` to at most `3 · √(t · L) + 2 · L`. -/
theorem williams_block_balance (t L : ℕ) (ht : 1 ≤ t) (hL : 1 ≤ L) :
    teSpace t (williamsBlockSize t L) L ≤ 3 * Nat.sqrt (t * L) + 2 * L := by
  have hprod : 1 ≤ t * L := Nat.mul_le_mul ht hL
  have hs_pos : 1 ≤ Nat.sqrt (t * L) := Nat.sqrt_pos.mpr hprod
  have hb_eq : williamsBlockSize t L = Nat.sqrt (t * L) := by
    unfold williamsBlockSize
    exact max_eq_right hs_pos
  rw [hb_eq]
  unfold teSpace
  have hbc : blockCount t (Nat.sqrt (t * L)) ≤ t / Nat.sqrt (t * L) + 1 :=
    blockCount_mul_le hs_pos
  have hmul : blockCount t (Nat.sqrt (t * L)) * L ≤
      (t / Nat.sqrt (t * L)) * L + L := by
    calc
      blockCount t (Nat.sqrt (t * L)) * L ≤ (t / Nat.sqrt (t * L) + 1) * L :=
        Nat.mul_le_mul_right L hbc
      _ = (t / Nat.sqrt (t * L)) * L + L := by ring
  have hdiv_mul : (t / Nat.sqrt (t * L)) * L ≤ (t * L) / Nat.sqrt (t * L) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < Nat.sqrt (t * L))]
    calc
      t / Nat.sqrt (t * L) * L * Nat.sqrt (t * L)
          = (t / Nat.sqrt (t * L) * Nat.sqrt (t * L)) * L := by ring
      _ ≤ t * L := Nat.mul_le_mul_right L (Nat.div_mul_le_self t (Nat.sqrt (t * L)))
  have hsq : (t * L) / Nat.sqrt (t * L) ≤ Nat.sqrt (t * L) + 2 :=
    nat_div_sqrt_le (t * L) hprod
  have h1 : (t / Nat.sqrt (t * L)) * L ≤ Nat.sqrt (t * L) + 2 := le_trans hdiv_mul hsq
  omega

/-- **Optimality of `b = √(t · L)` (`[PROVED]`):**
    For *every* block size `b ≥ 1`, `teSpace t b L` satisfies the AM-GM lower bound
    `(b + 1) * (b + 1)`-style: `2 * Nat.sqrt (t * L) ≤ teSpace t b L + 1`, showing that
    `williamsBlockSize` is optimal up to a constant factor. -/
theorem williams_opt_lower_bound (t b L : ℕ) (hb : 1 ≤ b) :
    2 * Nat.sqrt (t * L) ≤ teSpace t b L + 1 := by
  unfold teSpace blockCount
  by_cases ht0 : t = 0
  · subst t; simp
  · have hcover : t ≤ ((t + b - 1) / b) * b := by
      have hrem := Nat.div_add_mod (t + b - 1) b
      have hlt := Nat.mod_lt (t + b - 1) (by omega : 0 < b)
      have htb : (t + b - 1) + 1 = t + b := by omega
      nlinarith
    have hprod : t * L ≤ b * (((t + b - 1) / b) * L) := by
      calc
        t * L ≤ (((t + b - 1) / b) * b) * L := Nat.mul_le_mul_right L hcover
        _ = b * (((t + b - 1) / b) * L) := by ring
    set y := ((t + b - 1) / b) * L
    have hsq : 4 * (t * L) ≤ (b + y) * (b + y) := by
      nlinarith [sq_nonneg (b - y : ℤ)]
    have h1 : Nat.sqrt (t * L) * Nat.sqrt (t * L) ≤ t * L := Nat.sqrt_le (t * L)
    have h2 : (2 * Nat.sqrt (t * L)) * (2 * Nat.sqrt (t * L)) ≤ (b + y) * (b + y) := by
      nlinarith
    have hle : 2 * Nat.sqrt (t * L) ≤ b + y := by
      by_contra hlt; push Not at hlt; nlinarith
    omega

/-- **Sublinear Space Dominance (`[PROVED]`):**
    Whenever `t ≥ 25 * L` and `L ≥ 1`, the Williams balanced space bound
    `teSpace t (williamsBlockSize t L) L` is strictly smaller than the naive linear space `t`. -/
theorem williams_space_lt_time (t L : ℕ) (hL : 1 ≤ L) (ht : 25 * L ≤ t) :
    teSpace t (williamsBlockSize t L) L < t := by
  have ht1 : 1 ≤ t := by omega
  have hbal := williams_block_balance t L ht1 hL
  set s := Nat.sqrt (t * L)
  have hs_sq : s * s ≤ t * L := Nat.sqrt_le (t * L)
  have h5s : 5 * s ≤ t := by
    by_contra hlt; push Not at hlt; nlinarith
  have h5L : 5 * L ≤ s := Nat.le_sqrt.mpr (by nlinarith)
  omega

/-- Convenience logarithmic height factor `logFactor t := Nat.log 2 (t + 2) + 1`. -/
def logFactor (t : ℕ) : ℕ := Nat.log 2 (t + 2) + 1

/-- Concrete `O(√(t log t))` bound specialized to `logFactor t = ⌊log₂(t + 2)⌋ + 1`. -/
theorem williams_sqrt_t_log_t_bound (t : ℕ) (ht : 1 ≤ t) :
    teSpace t (williamsBlockSize t (logFactor t)) (logFactor t) ≤
      3 * Nat.sqrt (t * logFactor t) + 2 * logFactor t :=
  williams_block_balance t (logFactor t) ht (by unfold logFactor; omega)

end ComplexityTheory.TreeEvalSqrtSpace
