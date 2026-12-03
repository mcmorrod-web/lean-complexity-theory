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

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Lattice
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concrete Deterministic Time and Space Hierarchy Theorems

This file formalizes concrete, machine-level proofs of the Deterministic Time Hierarchy Theorem
(Hartmanis–Stearns 1965) and the Deterministic Space Hierarchy Theorem (Stearns–Hartmanis–Lewis
1965) over an explicit multi-tape deterministic Turing machine model `DetTM` (1 read-only input
tape with endmarkers + 2 read-write work tapes over a 4-symbol work alphabet) with ZERO abstract
complexity assumptions.

## Main Definitions and Results

1. **Concrete Multi-Tape Turing Machine Model (`DetTM`)**:
   - Finite state set `Fin numStates`, read-only input tape with endmarkers `InputSym`, two
     read-write work tapes over `WorkSym = {blank, zero, one, sep}`, explicit transition table `δ`,
     exact step/run semantics (`step`, `run`, `haltsInTime`, `haltsWith`), and exact work-tape
     head-displacement space accounting (`spaceUsed`).
   - Concrete complexity classes `DTIME`, `DSPACE`, `P_TM`, `EXP_TM`, `L_TM`, `PSPACE_TM`,
     `EXPSPACE_TM`, concrete `IsTimeConstructible` and `IsSpaceConstructible` via actual `DetTM`s
     computing `1^{f(n)}`, and padded bitstring encodings `encodeTM` and `padTM`.
2. **Typed Machines, Combinators, and Verified `MultiTM` Compiler**:
   - `TypedTM`, `toDetTM`, `seqCompose`, `cleanTape1AndRewindInput`, `clockWithTape2`.
   - `MultiTM` (arbitrary finite number `k` of virtual work tapes over a 5-symbol alphabet `MSym`)
     together with a verified concrete compiler `compileToTape1 : MultiTM Q k → DetTM` achieving
     `O(T · S)` time and `O(S)` space while optionally leaving Work Tape 2 untouched.
3. **Concrete Time- and Space-Constructible Functions**:
   - Concrete `DetTM`s establishing `IsTimeConstructible (fun n => n + 1)`,
     `IsTimeConstructible (fun n => n ^ m)` for `m ≥ 1`, and `IsTimeConstructible (fun n => 2 ^ n)`,
     together with `IsTimeConstructible.isSpaceConstructible`.
4. **Universal Time-Bounded Simulator & Concrete Deterministic Time Hierarchy Theorem**:
   - `concrete_time_hierarchy`: `DTIME t₁ ⊂ DTIME t₂` whenever `t₂` is time-constructible and
     `∀ c, ∃ N, ∀ n ≥ N, c * (t₁ n + n + 1) ^ 2 < t₂ n`.
   - `dtime_poly_strict_separation`: `∀ k ≥ 1, DTIME (fun n => n ^ k) ⊂ DTIME (fun n => n ^ (2 * k + 2))`.
   - `P_strict_subset_EXP`: `P_TM ⊂ EXP_TM`.
5. **Configuration-Count Halting Lemma & Inclusion Chain**:
   - `space_bounded_halts_or_loops` and `space_bounded_halts_or_loops_single_work_tape`: explicit
     configuration-count bounds via pigeonhole.
   - `dtime_subset_dspace`, `dspace_subset_dtime_exp`, and the full chain
     `L_TM ⊆ P_TM ⊆ PSPACE_TM ⊆ EXP_TM ⊆ EXPSPACE_TM`.
6. **Universal Space-Bounded Simulator & Concrete Deterministic Space Hierarchy Theorem**:
   - `concrete_space_hierarchy`: `DSPACE s₁ ⊂ DSPACE s₂` whenever `s₂` is space-constructible,
     `s₂ n ≥ Nat.log 2 n + 1`, and `∀ c, ∃ N, ∀ n ≥ N, c * (s₁ n + 1) < s₂ n`.
   - `L_strict_subset_PSPACE`: `L_TM ⊂ PSPACE_TM`.
   - `PSPACE_strict_subset_EXPSPACE`: `PSPACE_TM ⊂ EXPSPACE_TM`.
-/

@[expose] public section

namespace ComplexityTheory

/-! ### Section 1: Concrete Multi-Tape Deterministic Turing Machine Model (`DetTM`) -/

/-- Symbols on the read-only input tape (with explicit left and right endmarkers). -/
inductive InputSym : Type
  | leftEnd
  | bit0
  | bit1
  | rightEnd
  deriving DecidableEq, Repr

/-- Explicit equivalence `InputSym ≃ Fin 4`. -/
def InputSym.equivFin : InputSym ≃ Fin 4 where
  toFun
    | .leftEnd => 0
    | .bit0 => 1
    | .bit1 => 2
    | .rightEnd => 3
  invFun
    | ⟨0, _⟩ => .leftEnd
    | ⟨1, _⟩ => .bit0
    | ⟨2, _⟩ => .bit1
    | ⟨3, _⟩ => .rightEnd
  left_inv a := by cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype InputSym := Fintype.ofEquiv (Fin 4) InputSym.equivFin.symm

/-- Fixed 4-symbol work-tape alphabet `{blank, 0, 1, sep}`. -/
inductive WorkSym : Type
  | blank
  | zero
  | one
  | sep
  deriving DecidableEq, Repr

/-- Explicit equivalence `WorkSym ≃ Fin 4`. -/
def WorkSym.equivFin : WorkSym ≃ Fin 4 where
  toFun
    | .blank => 0
    | .zero => 1
    | .one => 2
    | .sep => 3
  invFun
    | ⟨0, _⟩ => .blank
    | ⟨1, _⟩ => .zero
    | ⟨2, _⟩ => .one
    | ⟨3, _⟩ => .sep
  left_inv a := by cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype WorkSym := Fintype.ofEquiv (Fin 4) WorkSym.equivFin.symm

lemma card_workSym : Fintype.card WorkSym = 4 := by
  rw [Fintype.card_congr WorkSym.equivFin, Fintype.card_fin]

/-- Tape head movement direction. -/
inductive Dir : Type
  | L
  | S
  | R
  deriving DecidableEq, Repr

/-- Explicit equivalence `Dir ≃ Fin 3`. -/
def Dir.equivFin : Dir ≃ Fin 3 where
  toFun
    | .L => 0
    | .S => 1
    | .R => 2
  invFun
    | ⟨0, _⟩ => .L
    | ⟨1, _⟩ => .S
    | ⟨2, _⟩ => .R
  left_inv d := by cases d <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype Dir := Fintype.ofEquiv (Fin 3) Dir.equivFin.symm

/-- Single transition action of a `DetTM` with `Q` states. -/
inductive Action (Q : ℕ) : Type
  | halt (out : Bool)
  | step (next : Fin Q) (inDir : Dir) (w1 : WorkSym) (d1 : Dir) (w2 : WorkSym) (d2 : Dir)
  deriving DecidableEq

/-- A concrete deterministic multi-tape Turing machine: 1 read-only input tape with endmarkers
and 2 read-write work tapes over `WorkSym`, with finite state set `Fin numStates`, initial state
`⟨0, numStates_pos⟩`, and explicit transition table `δ`. -/
structure DetTM where
  numStates : ℕ
  numStates_pos : 0 < numStates
  δ : Fin numStates → InputSym → WorkSym → WorkSym → Action numStates

namespace DetTM

/-- Read the read-only input tape for input `x` at position `pos`.
Position `0` holds `leftEnd`, positions `1 .. x.length` hold the bits of `x`,
and positions `≥ x.length + 1` hold `rightEnd`. -/
def readInput (x : List Bool) (pos : ℕ) : InputSym :=
  match pos with
  | 0 => .leftEnd
  | i + 1 =>
      match x[i]? with
      | some false => .bit0
      | some true => .bit1
      | none => .rightEnd

/-- Move the read-only input head, clamped to `[0, n + 1]`. -/
def moveInput (n : ℕ) (pos : ℕ) : Dir → ℕ
  | .L => pos - 1
  | .S => pos
  | .R => min (pos + 1) (n + 1)

lemma moveInput_le {n pos : ℕ} (h : pos ≤ n + 1) (d : Dir) :
    moveInput n pos d ≤ n + 1 := by
  cases d <;> simp [moveInput] <;> omega

/-- Move a work-tape head on `ℤ` by `-1`, `0`, or `+1`. -/
def moveWork (h : ℤ) : Dir → ℤ
  | .L => h - 1
  | .S => h
  | .R => h + 1

lemma moveWork_natAbs_le (h : ℤ) (d : Dir) : (moveWork h d).natAbs ≤ h.natAbs + 1 := by
  cases d <;> simp [moveWork] <;> omega

/-- Configuration of a `DetTM` with `Q` states. Halted configurations retain the final head
positions and work-tape contents so sequential composition and constructibility output checks
are completely transparent. -/
inductive Config (Q : ℕ) : Type
  | running (q : Fin Q) (inHead : ℕ) (h1 : ℤ) (t1 : ℤ → WorkSym) (h2 : ℤ) (t2 : ℤ → WorkSym)
  | halted (out : Bool) (inHead : ℕ) (h1 : ℤ) (t1 : ℤ → WorkSym) (h2 : ℤ) (t2 : ℤ → WorkSym)

namespace Config

variable {Q : ℕ}

def isHalted : Config Q → Bool
  | .running .. => false
  | .halted .. => true

def output? : Config Q → Option Bool
  | .running .. => none
  | .halted out .. => some out

def inHead : Config Q → ℕ
  | .running _ ih _ _ _ _ => ih
  | .halted _ ih _ _ _ _ => ih

def h1 : Config Q → ℤ
  | .running _ _ h1 _ _ _ => h1
  | .halted _ _ h1 _ _ _ => h1

def t1 : Config Q → (ℤ → WorkSym)
  | .running _ _ _ t1 _ _ => t1
  | .halted _ _ _ t1 _ _ => t1

def h2 : Config Q → ℤ
  | .running _ _ _ _ h2 _ => h2
  | .halted _ _ _ _ h2 _ => h2

def t2 : Config Q → (ℤ → WorkSym)
  | .running _ _ _ _ _ t2 => t2
  | .halted _ _ _ _ _ t2 => t2

/-- Maximum absolute work-tape head displacement in configuration `c`. -/
def spaceAt (c : Config Q) : ℕ :=
  max c.h1.natAbs c.h2.natAbs

end Config

/-- Initial configuration of `M`: state `0`, input head at `0`, both work heads at `0`,
and both work tapes completely blank. -/
def initConfig (M : DetTM) : Config M.numStates :=
  .running ⟨0, M.numStates_pos⟩ 0 0 (fun _ => .blank) 0 (fun _ => .blank)

/-- Single deterministic transition step of `M` on input `x`. -/
def step (M : DetTM) (x : List Bool) : Config M.numStates → Config M.numStates
  | .halted out ih h1 t1 h2 t2 => .halted out ih h1 t1 h2 t2
  | .running q ih h1 t1 h2 t2 =>
      match M.δ q (readInput x ih) (t1 h1) (t2 h2) with
      | .halt out => .halted out ih h1 t1 h2 t2
      | .step q' inDir w1 d1 w2 d2 =>
          .running q' (moveInput x.length ih inDir)
            (moveWork h1 d1) (Function.update t1 h1 w1)
            (moveWork h2 d2) (Function.update t2 h2 w2)

/-- Run `M` on input `x` for `t` steps starting from configuration `c`. -/
def runFrom (M : DetTM) (x : List Bool) : Config M.numStates → ℕ → Config M.numStates
  | c, 0 => c
  | c, t + 1 => M.runFrom x (M.step x c) t

/-- Run `M` on input `x` for `t` steps from `M.initConfig`. -/
def run (M : DetTM) (x : List Bool) (t : ℕ) : Config M.numStates :=
  M.runFrom x M.initConfig t

lemma runFrom_add (M : DetTM) (x : List Bool) (c : Config M.numStates) (a b : ℕ) :
    M.runFrom x c (a + b) = M.runFrom x (M.runFrom x c a) b := by
  induction a generalizing c with
  | zero => simp [runFrom]
  | succ a ih =>
      rw [Nat.succ_add, runFrom, runFrom]
      exact ih (M.step x c)

lemma runFrom_halted (M : DetTM) (x : List Bool) (out : Bool) (ih : ℕ)
    (h1 : ℤ) (t1 : ℤ → WorkSym) (h2 : ℤ) (t2 : ℤ → WorkSym) (t : ℕ) :
    M.runFrom x (.halted out ih h1 t1 h2 t2) t = .halted out ih h1 t1 h2 t2 := by
  induction t with
  | zero => rfl
  | succ t ih_t => simpa [runFrom, step] using ih_t

lemma run_halted_mono (M : DetTM) (x : List Bool) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    {out : Bool} (hh : (M.run x t₁).output? = some out) :
    M.run x t₂ = M.run x t₁ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  unfold run at hh ⊢
  rw [runFrom_add]
  cases hc : M.runFrom x M.initConfig t₁ with
  | running _ _ _ _ _ _ => rw [hc] at hh; simp [Config.output?] at hh
  | halted o ih h1 t1' h2 t2' => exact runFrom_halted M x o ih h1 t1' h2 t2' k

lemma run_isHalted_mono (M : DetTM) (x : List Bool) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (hh : (M.run x t₁).isHalted = true) :
    M.run x t₂ = M.run x t₁ := by
  cases hc : M.run x t₁ with
  | running _ _ _ _ _ _ => rw [hc] at hh; simp [Config.isHalted] at hh
  | halted out _ _ _ _ _ =>
      rw [← hc]
      exact run_halted_mono M x hle (out := out) (by rw [hc]; rfl)

/-- `M` halts on input `x` within `t` steps. -/
def haltsInTime (M : DetTM) (x : List Bool) (t : ℕ) : Prop :=
  (M.run x t).isHalted = true

/-- `M` halts on input `x` within `t` steps with Boolean output `out`. -/
def haltsWithIn (M : DetTM) (x : List Bool) (t : ℕ) (out : Bool) : Prop :=
  (M.run x t).output? = some out

/-- `M` eventually halts on input `x` with Boolean output `out`. -/
def haltsWith (M : DetTM) (x : List Bool) (out : Bool) : Prop :=
  ∃ t, M.haltsWithIn x t out

lemma haltsWithIn_mono {M : DetTM} {x : List Bool} {t₁ t₂ : ℕ} {out : Bool}
    (h : M.haltsWithIn x t₁ out) (hle : t₁ ≤ t₂) : M.haltsWithIn x t₂ out := by
  unfold haltsWithIn at *
  rw [run_halted_mono M x hle h]
  exact h

lemma haltsWith_unique {M : DetTM} {x : List Bool} {o₁ o₂ : Bool}
    (h₁ : M.haltsWith x o₁) (h₂ : M.haltsWith x o₂) : o₁ = o₂ := by
  rcases h₁ with ⟨t₁, ht₁⟩
  rcases h₂ with ⟨t₂, ht₂⟩
  have h1' := haltsWithIn_mono ht₁ (le_max_left t₁ t₂)
  have h2' := haltsWithIn_mono ht₂ (le_max_right t₁ t₂)
  unfold haltsWithIn at h1' h2'
  rw [h1'] at h2'
  exact Option.some.inj h2'

/-- Maximum work-tape head displacement during the first `t` steps starting from `c`. -/
def spaceUsedFrom (M : DetTM) (x : List Bool) (c : Config M.numStates) : ℕ → ℕ
  | 0 => c.spaceAt
  | t + 1 => max (M.spaceUsedFrom x c t) (M.runFrom x c (t + 1)).spaceAt

/-- Maximum work-tape head displacement of `M` on input `x` over steps `0 .. t`. -/
def spaceUsed (M : DetTM) (x : List Bool) (t : ℕ) : ℕ :=
  M.spaceUsedFrom x M.initConfig t

lemma spaceUsedFrom_mono (M : DetTM) (x : List Bool) (c : Config M.numStates)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    M.spaceUsedFrom x c t₁ ≤ M.spaceUsedFrom x c t₂ := by
  induction hle with
  | refl => exact le_refl _
  | @step m _ ih => exact le_trans ih (le_max_left _ _)

lemma spaceUsed_mono (M : DetTM) (x : List Bool) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    M.spaceUsed x t₁ ≤ M.spaceUsed x t₂ :=
  spaceUsedFrom_mono M x M.initConfig hle

lemma spaceAt_le_spaceUsedFrom (M : DetTM) (x : List Bool) (c : Config M.numStates)
    {k t : ℕ} (hk : k ≤ t) :
    (M.runFrom x c k).spaceAt ≤ M.spaceUsedFrom x c t := by
  have h1 : (M.runFrom x c k).spaceAt ≤ M.spaceUsedFrom x c k := by
    cases k with
    | zero => exact le_refl _
    | succ k => exact le_max_right _ _
  exact le_trans h1 (spaceUsedFrom_mono M x c hk)

lemma spaceAt_le_spaceUsed (M : DetTM) (x : List Bool) {k t : ℕ} (hk : k ≤ t) :
    (M.run x k).spaceAt ≤ M.spaceUsed x t :=
  spaceAt_le_spaceUsedFrom M x M.initConfig hk

lemma spaceUsedFrom_add (M : DetTM) (x : List Bool) (c : Config M.numStates) (a b : ℕ) :
    M.spaceUsedFrom x c (a + b) =
      max (M.spaceUsedFrom x c a) (M.spaceUsedFrom x (M.runFrom x c a) b) := by
  induction b with
  | zero =>
      simp only [Nat.add_zero, spaceUsedFrom]
      exact (max_eq_left (spaceAt_le_spaceUsedFrom M x c (le_refl a))).symm
  | succ b ih =>
      rw [Nat.add_succ, spaceUsedFrom, ih, spaceUsedFrom, max_assoc]
      congr 2
      rw [show a + b + 1 = a + (b + 1) by omega, runFrom_add]

lemma spaceAt_step_le (M : DetTM) (x : List Bool) (c : Config M.numStates) :
    (M.step x c).spaceAt ≤ c.spaceAt + 1 := by
  cases c with
  | halted out ih h1 t1 h2 t2 => simp [step, Config.spaceAt]
  | running q ih h1 t1 h2 t2 =>
      simp only [step]
      cases M.δ q (readInput x ih) (t1 h1) (t2 h2) with
      | halt out =>
          simp only [Config.spaceAt, Config.h1, Config.h2]
          omega
      | step q' inDir w1 d1 w2 d2 =>
          simp only [Config.spaceAt, Config.h1, Config.h2]
          have h1' := moveWork_natAbs_le h1 d1
          have h2' := moveWork_natAbs_le h2 d2
          omega

lemma spaceUsedFrom_le_add_time (M : DetTM) (x : List Bool) (c : Config M.numStates) (t : ℕ) :
    M.spaceUsedFrom x c t ≤ c.spaceAt + t := by
  induction t with
  | zero => simp [spaceUsedFrom]
  | succ t ih =>
      rw [spaceUsedFrom]
      have hrun : (M.runFrom x c (t + 1)).spaceAt ≤ c.spaceAt + (t + 1) := by
        have hstep : M.runFrom x c (t + 1) = M.step x (M.runFrom x c t) := by
          rw [runFrom_add, runFrom, runFrom]
        rw [hstep]
        have hs := spaceAt_step_le M x (M.runFrom x c t)
        have hle := spaceAt_le_spaceUsedFrom M x c (le_refl t)
        omega
      omega

lemma spaceUsed_le_time (M : DetTM) (x : List Bool) (t : ℕ) :
    M.spaceUsed x t ≤ t := by
  have h := spaceUsedFrom_le_add_time M x M.initConfig t
  simpa [spaceUsed, initConfig, Config.spaceAt, Config.h1, Config.h2] using h

lemma inHead_runFrom_le (M : DetTM) (x : List Bool) {c : Config M.numStates}
    (hc : c.inHead ≤ x.length + 1) (t : ℕ) :
    (M.runFrom x c t).inHead ≤ x.length + 1 := by
  induction t generalizing c with
  | zero => exact hc
  | succ t ih =>
      rw [runFrom]
      apply ih
      cases c with
      | halted _ _ _ _ _ _ => exact hc
      | running q ih0 h1 t1 h2 t2 =>
          simp only [step]
          cases M.δ q (readInput x ih0) (t1 h1) (t2 h2) with
          | halt _ => exact hc
          | step q' inDir w1 d1 w2 d2 =>
              simp only [Config.inHead]
              exact moveInput_le hc inDir

lemma inHead_run_le (M : DetTM) (x : List Bool) (t : ℕ) :
    (M.run x t).inHead ≤ x.length + 1 :=
  inHead_runFrom_le M x (by simp [initConfig, Config.inHead]) t

lemma inHead_runFrom_le_add_time (M : DetTM) (x : List Bool) (c : Config M.numStates) (t : ℕ) :
    (M.runFrom x c t).inHead ≤ c.inHead + t := by
  induction t generalizing c with
  | zero => simp [runFrom]
  | succ t ih =>
      rw [runFrom]
      have hstep : (M.step x c).inHead ≤ c.inHead + 1 := by
        cases c with
        | halted _ _ _ _ _ _ => simp [step]
        | running q ih0 h1 t1 h2 t2 =>
            simp only [step]
            cases M.δ q (readInput x ih0) (t1 h1) (t2 h2) with
            | halt _ => simp [Config.inHead]
            | step q' inDir w1 d1 w2 d2 =>
                cases inDir
                · simp [Config.inHead, moveInput]; omega
                · simp [Config.inHead, moveInput]
                · simp [Config.inHead, moveInput]
      have h1 := ih (M.step x c)
      omega

lemma inHead_run_le_time (M : DetTM) (x : List Bool) (t : ℕ) :
    (M.run x t).inHead ≤ t := by
  simpa [run, initConfig, Config.inHead] using inHead_runFrom_le_add_time M x M.initConfig t

lemma tape_blank_outside_space (M : DetTM) (x : List Bool) (t : ℕ) (p : ℤ)
    (hp : M.spaceUsed x t < p.natAbs) :
    (M.run x t).t1 p = .blank ∧ (M.run x t).t2 p = .blank := by
  induction t with
  | zero =>
      simp [run, runFrom, initConfig, Config.t1, Config.t2]
  | succ t ih =>
      have hle : M.spaceUsed x t ≤ M.spaceUsed x (t + 1) := spaceUsed_mono M x (Nat.le_succ t)
      have hprev := ih (lt_of_le_of_lt hle hp)
      have hstep : M.run x (t + 1) = M.step x (M.run x t) := by
        unfold run
        rw [runFrom_add, runFrom, runFrom]
      have hsp : (M.run x t).spaceAt ≤ M.spaceUsed x (t + 1) :=
        spaceAt_le_spaceUsed M x (Nat.le_succ t)
      rw [hstep]
      cases hc : M.run x t with
      | halted _ _ _ _ _ _ =>
          rw [hc] at hprev
          exact hprev
      | running q ih0 h1 t1 h2 t2 =>
          rw [hc] at hprev hsp
          simp only [Config.spaceAt, Config.h1, Config.h2] at hsp
          have hne1 : p ≠ h1 := by intro h; subst h; omega
          have hne2 : p ≠ h2 := by intro h; subst h; omega
          simp only [step]
          cases M.δ q (readInput x ih0) (t1 h1) (t2 h2) with
          | halt _ => exact hprev
          | step q' inDir w1 d1 w2 d2 =>
              simp only [Config.t1, Config.t2, Function.update_of_ne hne1,
                Function.update_of_ne hne2]
              exact hprev

/-- Shifting Work Tape 1 (head and cell coordinates) by `d : ℤ` commutes with `step` and `runFrom`. -/
def Config.shiftTape1 {Q : ℕ} (d : ℤ) : Config Q → Config Q
  | .running q ih h1 t1 h2 t2 => .running q ih (h1 + d) (fun p => t1 (p - d)) h2 t2
  | .halted out ih h1 t1 h2 t2 => .halted out ih (h1 + d) (fun p => t1 (p - d)) h2 t2

lemma step_shiftTape1 (M : DetTM) (x : List Bool) (d : ℤ) (c : Config M.numStates) :
    M.step x (c.shiftTape1 d) = (M.step x c).shiftTape1 d := by
  cases c with
  | halted out ih h1 t1 h2 t2 => rfl
  | running q ih h1 t1 h2 t2 =>
      simp only [Config.shiftTape1, step, add_sub_cancel_right]
      cases M.δ q (readInput x ih) (t1 h1) (t2 h2) with
      | halt out => rfl
      | step q' inDir w1 d1 w2 d2 =>
          dsimp only [Config.shiftTape1]
          congr 1
          · cases d1 <;> simp [moveWork] <;> omega
          · funext p
            by_cases hp : p = h1 + d
            · subst hp
              simp [Function.update]
            · have hp' : p - d ≠ h1 := by omega
              simp [Function.update, hp, hp']

lemma runFrom_shiftTape1 (M : DetTM) (x : List Bool) (d : ℤ) (c : Config M.numStates) (t : ℕ) :
    M.runFrom x (c.shiftTape1 d) t = (M.runFrom x c t).shiftTape1 d := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
      simp only [runFrom, step_shiftTape1]
      exact ih (M.step x c)

/-- A `DetTM` is `Tape2Passive` if it never modifies Work Tape 2 or moves Work Tape 2's head. -/
def Tape2Passive (M : DetTM) : Prop :=
  ∀ q a w1 w2 q' inDir nw1 d1 nw2 d2,
    M.δ q a w1 w2 = .step q' inDir nw1 d1 nw2 d2 → nw2 = w2 ∧ d2 = .S

lemma runFrom_tape2Passive {M : DetTM} (hP : M.Tape2Passive) (x : List Bool)
    (c : Config M.numStates) (t : ℕ) :
    (M.runFrom x c t).h2 = c.h2 ∧ (M.runFrom x c t).t2 = c.t2 := by
  induction t generalizing c with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
      rw [runFrom]
      have hstep : (M.step x c).h2 = c.h2 ∧ (M.step x c).t2 = c.t2 := by
        cases c with
        | halted _ _ _ _ _ _ => exact ⟨rfl, rfl⟩
        | running q ih0 h1 t1 h2 t2 =>
            simp only [step]
            cases hδ : M.δ q (readInput x ih0) (t1 h1) (t2 h2) with
            | halt _ => exact ⟨rfl, rfl⟩
            | step q' inDir nw1 d1 nw2 d2 =>
                have ⟨hnw2, hd2⟩ := hP q (readInput x ih0) (t1 h1) (t2 h2)
                  q' inDir nw1 d1 nw2 d2 hδ
                subst hnw2 hd2
                refine ⟨rfl, ?_⟩
                simp only [Config.t2]
                funext p
                by_cases hp : p = h2
                · subst hp; simp [Function.update]
                · simp [Function.update, hp]
      have hrest := ih (M.step x c)
      exact ⟨hrest.1.trans hstep.1, hrest.2.trans hstep.2⟩

end DetTM

/-! ### Complexity Classes and Concrete Constructibility -/

/-- A binary language is a subset of `List Bool`. -/
abbrev BinLang := Set (List Bool)

/-- `M` decides language `L` in time bound `T : ℕ → ℕ`. -/
def DetTM.DecidesInTime (M : DetTM) (L : BinLang) (T : ℕ → ℕ) : Prop :=
  ∀ x : List Bool, ∃ out : Bool, M.haltsWithIn x (T x.length) out ∧ (out = true ↔ x ∈ L)

/-- `M` decides language `L` in work-space bound `S : ℕ → ℕ`. -/
def DetTM.DecidesInSpace (M : DetTM) (L : BinLang) (S : ℕ → ℕ) : Prop :=
  ∀ x : List Bool, ∃ t : ℕ, ∃ out : Bool,
    M.haltsWithIn x t out ∧ M.spaceUsed x t ≤ S x.length ∧ (out = true ↔ x ∈ L)

/-- Deterministic time complexity class `DTIME(t)` (up to constant factors). -/
def DTIME (t : ℕ → ℕ) : Set BinLang :=
  { L | ∃ (M : DetTM) (c : ℕ), M.DecidesInTime L (fun n => c * t n + c) }

/-- Deterministic space complexity class `DSPACE(s)` (up to constant factors). -/
def DSPACE (s : ℕ → ℕ) : Set BinLang :=
  { L | ∃ (M : DetTM) (c : ℕ), M.DecidesInSpace L (fun n => c * s n + c) }

/-- Concrete polynomial time `P_TM = ⋃ k, DTIME(n^k)`. -/
def P_TM : Set BinLang :=
  ⋃ k : ℕ, DTIME (fun n => n ^ k)

/-- Concrete exponential time `EXP_TM = ⋃ k, DTIME(2^(n^k))`. -/
def EXP_TM : Set BinLang :=
  ⋃ k : ℕ, DTIME (fun n => 2 ^ (n ^ k))

/-- Concrete logarithmic space `L_TM = DSPACE(log₂ n + 1)`. -/
def L_TM : Set BinLang :=
  DSPACE (fun n => Nat.log 2 n + 1)

/-- Concrete polynomial space `PSPACE_TM = ⋃ k, DSPACE(n^k)`. -/
def PSPACE_TM : Set BinLang :=
  ⋃ k : ℕ, DSPACE (fun n => n ^ k)

/-- Concrete exponential space `EXPSPACE_TM = ⋃ k, DSPACE(2^(n^k))`. -/
def EXPSPACE_TM : Set BinLang :=
  ⋃ k : ℕ, DSPACE (fun n => 2 ^ (n ^ k))

/-- Configuration `c` has exact unary output `1^m` on Work Tape 2: cells `0 .. m - 1` hold
`WorkSym.one`, all other cells hold `WorkSym.blank`, and Work Tape 2 head sits at `m`. -/
def HasUnaryOutput {Q : ℕ} (c : DetTM.Config Q) (m : ℕ) : Prop :=
  c.h2 = (m : ℤ) ∧ ∀ i : ℤ, c.t2 i = if 0 ≤ i ∧ i < (m : ℤ) then .one else .blank

/-- `f : ℕ → ℕ` is concretely **time-constructible** if an actual `DetTM` computes `1^{f(|x|)}`
on Work Tape 2 in `O(f(|x|))` steps. -/
def IsTimeConstructible (f : ℕ → ℕ) : Prop :=
  ∃ (M : DetTM) (c : ℕ), ∀ x : List Bool,
    ∃ t ≤ c * f x.length + c, (M.run x t).isHalted = true ∧ HasUnaryOutput (M.run x t) (f x.length)

/-- `f : ℕ → ℕ` is concretely **space-constructible** if an actual `DetTM` computes `1^{f(|x|)}`
on Work Tape 2 using `O(f(|x|))` work-tape space. -/
def IsSpaceConstructible (f : ℕ → ℕ) : Prop :=
  ∃ (M : DetTM) (c : ℕ), ∀ x : List Bool,
    ∃ t : ℕ, (M.run x t).isHalted = true ∧
      M.spaceUsed x t ≤ c * f x.length + c ∧ HasUnaryOutput (M.run x t) (f x.length)

/-- Every time-constructible function is space-constructible (since `spaceUsed ≤ time`). -/
theorem IsTimeConstructible.isSpaceConstructible {f : ℕ → ℕ} (hf : IsTimeConstructible f) :
    IsSpaceConstructible f := by
  rcases hf with ⟨M, c, hM⟩
  refine ⟨M, c, fun x => ?_⟩
  rcases hM x with ⟨t, ht, hhalt, hout⟩
  exact ⟨t, hhalt, le_trans (M.spaceUsed_le_time x t) ht, hout⟩

/-- Monotonicity of `DTIME` under eventual linear domination. -/
theorem DTIME_mono {t₁ t₂ : ℕ → ℕ} (hdom : ∃ C N, ∀ n ≥ N, t₁ n ≤ C * t₂ n + C) :
    DTIME t₁ ⊆ DTIME t₂ := by
  intro L hL
  rcases hdom with ⟨C, N, hdom⟩
  rcases hL with ⟨M, c, hM⟩
  let B : ℕ := (Finset.range N).sup t₁
  refine ⟨M, c * (C + 1) + c * B + c, fun x => ?_⟩
  rcases hM x with ⟨out, hrun, hiff⟩
  refine ⟨out, DetTM.haltsWithIn_mono hrun ?_, hiff⟩
  dsimp only
  by_cases hn : x.length < N
  · have hle : t₁ x.length ≤ B := Finset.le_sup (f := t₁) (Finset.mem_range.mpr hn)
    have hmul : c * t₁ x.length ≤ c * B := Nat.mul_le_mul_left c hle
    have h0 : 0 ≤ (c * (C + 1) + c * B + c) * t₂ x.length := Nat.zero_le _
    omega
  · have hge : x.length ≥ N := Nat.le_of_not_lt hn
    have hle := hdom x.length hge
    have hmul : c * t₁ x.length ≤ c * (C * t₂ x.length + C) := Nat.mul_le_mul_left c hle
    have h1 : c * C * t₂ x.length ≤ (c * (C + 1) + c * B + c) * t₂ x.length :=
      Nat.mul_le_mul_right _ (by nlinarith)
    nlinarith

/-- Monotonicity of `DSPACE` under eventual linear domination. -/
theorem DSPACE_mono {s₁ s₂ : ℕ → ℕ} (hdom : ∃ C N, ∀ n ≥ N, s₁ n ≤ C * s₂ n + C) :
    DSPACE s₁ ⊆ DSPACE s₂ := by
  intro L hL
  rcases hdom with ⟨C, N, hdom⟩
  rcases hL with ⟨M, c, hM⟩
  let B : ℕ := (Finset.range N).sup s₁
  refine ⟨M, c * (C + 1) + c * B + c, fun x => ?_⟩
  rcases hM x with ⟨t, out, hrun, hsp, hiff⟩
  refine ⟨t, out, hrun, le_trans hsp ?_, hiff⟩
  dsimp only
  by_cases hn : x.length < N
  · have hle : s₁ x.length ≤ B := Finset.le_sup (f := s₁) (Finset.mem_range.mpr hn)
    have hmul : c * s₁ x.length ≤ c * B := Nat.mul_le_mul_left c hle
    have h0 : 0 ≤ (c * (C + 1) + c * B + c) * s₂ x.length := Nat.zero_le _
    omega
  · have hge : x.length ≥ N := Nat.le_of_not_lt hn
    have hle := hdom x.length hge
    have hmul : c * s₁ x.length ≤ c * (C * s₂ x.length + C) := Nat.mul_le_mul_left c hle
    have h1 : c * C * s₂ x.length ≤ (c * (C + 1) + c * B + c) * s₂ x.length :=
      Nat.mul_le_mul_right _ (by nlinarith)
    nlinarith

/-- `DTIME t ⊆ DSPACE t` for every bound `t`. -/
theorem dtime_subset_dspace (t : ℕ → ℕ) : DTIME t ⊆ DSPACE t := by
  intro L ⟨M, c, hM⟩
  refine ⟨M, c, fun x => ?_⟩
  rcases hM x with ⟨out, hrun, hiff⟩
  exact ⟨c * t x.length + c, out, hrun, M.spaceUsed_le_time x _, hiff⟩

/-! ### Section 2: Typed Deterministic Turing Machines & Combinators -/

/-- Typed transition action over an arbitrary finite state type `Q`. -/
inductive TypedAction (Q : Type) : Type
  | halt (out : Bool)
  | step (next : Q) (inDir : Dir) (w1 : WorkSym) (d1 : Dir) (w2 : WorkSym) (d2 : Dir)
  deriving DecidableEq

/-- A `DetTM` parameterized by an arbitrary finite state type `Q`, isomorphic to `DetTM`. -/
structure TypedTM (Q : Type) [Fintype Q] [DecidableEq Q] where
  q₀ : Q
  δ : Q → InputSym → WorkSym → WorkSym → TypedAction Q

namespace TypedTM

/-- Configuration of a `TypedTM Q`. -/
inductive TConfig (Q : Type) : Type
  | running (q : Q) (inHead : ℕ) (h1 : ℤ) (t1 : ℤ → WorkSym) (h2 : ℤ) (t2 : ℤ → WorkSym)
  | halted (out : Bool) (inHead : ℕ) (h1 : ℤ) (t1 : ℤ → WorkSym) (h2 : ℤ) (t2 : ℤ → WorkSym)

def TConfig.toDetConfig {Q : Type} {n : ℕ} (f : Q → Fin n) : TConfig Q → DetTM.Config n
  | .running q ih h1 t1 h2 t2 => .running (f q) ih h1 t1 h2 t2
  | .halted out ih h1 t1 h2 t2 => .halted out ih h1 t1 h2 t2

variable {Q : Type} [Fintype Q] [DecidableEq Q]

def initConfig (M : TypedTM Q) : TConfig Q :=
  .running M.q₀ 0 0 (fun _ => .blank) 0 (fun _ => .blank)

def step (M : TypedTM Q) (x : List Bool) : TConfig Q → TConfig Q
  | .halted out ih h1 t1 h2 t2 => .halted out ih h1 t1 h2 t2
  | .running q ih h1 t1 h2 t2 =>
      match M.δ q (DetTM.readInput x ih) (t1 h1) (t2 h2) with
      | .halt out => .halted out ih h1 t1 h2 t2
      | .step q' inDir w1 d1 w2 d2 =>
          .running q' (DetTM.moveInput x.length ih inDir)
            (DetTM.moveWork h1 d1) (Function.update t1 h1 w1)
            (DetTM.moveWork h2 d2) (Function.update t2 h2 w2)

def runFrom (M : TypedTM Q) (x : List Bool) : TConfig Q → ℕ → TConfig Q
  | c, 0 => c
  | c, t + 1 => M.runFrom x (M.step x c) t

def run (M : TypedTM Q) (x : List Bool) (t : ℕ) : TConfig Q :=
  M.runFrom x M.initConfig t

lemma runFrom_add (M : TypedTM Q) (x : List Bool) (c : TConfig Q) (a b : ℕ) :
    M.runFrom x c (a + b) = M.runFrom x (M.runFrom x c a) b := by
  induction a generalizing c with
  | zero => simp [runFrom]
  | succ a ih =>
      rw [Nat.succ_add, runFrom, runFrom]
      exact ih (M.step x c)

lemma runFrom_one (M : TypedTM Q) (x : List Bool) (c : TConfig Q) :
    M.runFrom x c 1 = M.step x c := rfl

lemma runFrom_halted (M : TypedTM Q) (x : List Bool) (out : Bool) (ih : ℕ)
    (h1 : ℤ) (t1 : ℤ → WorkSym) (h2 : ℤ) (t2 : ℤ → WorkSym) (t : ℕ) :
    M.runFrom x (.halted out ih h1 t1 h2 t2) t = .halted out ih h1 t1 h2 t2 := by
  induction t with
  | zero => rfl
  | succ t ih_t => simpa [runFrom, step] using ih_t

/-- Noncomputable equivalence `Q ≃ Fin (Fintype.card Q)` sending `M.q₀` to `0`. -/
noncomputable def stateEquiv (M : TypedTM Q) : Q ≃ Fin (Fintype.card Q) :=
  let hpos : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨M.q₀⟩
  let e0 : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  e0.trans (Equiv.swap (e0 M.q₀) ⟨0, hpos⟩)

lemma stateEquiv_q₀ (M : TypedTM Q) :
    M.stateEquiv M.q₀ = ⟨0, Fintype.card_pos_iff.mpr ⟨M.q₀⟩⟩ := by
  simp [stateEquiv]

/-- Compile any `TypedTM Q` into a concrete `DetTM` with `Fintype.card Q` states and
identical step-by-step execution semantics. -/
noncomputable def toDetTM (M : TypedTM Q) : DetTM where
  numStates := Fintype.card Q
  numStates_pos := Fintype.card_pos_iff.mpr ⟨M.q₀⟩
  δ q a w1 w2 :=
    match M.δ (M.stateEquiv.symm q) a w1 w2 with
    | .halt out => .halt out
    | .step q' inDir nw1 d1 nw2 d2 => .step (M.stateEquiv q') inDir nw1 d1 nw2 d2

lemma toDetTM_step (M : TypedTM Q) (x : List Bool) (c : TConfig Q) :
    M.toDetTM.step x (c.toDetConfig M.stateEquiv) =
      (M.step x c).toDetConfig M.stateEquiv := by
  cases c with
  | halted _ _ _ _ _ _ => rfl
  | running q ih h1 t1 h2 t2 =>
      simp only [TConfig.toDetConfig, DetTM.step, toDetTM, step, Equiv.symm_apply_apply]
      cases M.δ q (DetTM.readInput x ih) (t1 h1) (t2 h2) <;> rfl

lemma toDetTM_runFrom (M : TypedTM Q) (x : List Bool) (c : TConfig Q) (t : ℕ) :
    M.toDetTM.runFrom x (c.toDetConfig M.stateEquiv) t =
      (M.runFrom x c t).toDetConfig M.stateEquiv := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
      simp only [DetTM.runFrom, runFrom, toDetTM_step]
      exact ih (M.step x c)

lemma toDetTM_runFrom_init (M : TypedTM Q) (x : List Bool) (ih : ℕ)
    (h1 : ℤ) (t1 : ℤ → WorkSym) (h2 : ℤ) (t2 : ℤ → WorkSym) (t : ℕ) :
    M.toDetTM.runFrom x (.running ⟨0, M.toDetTM.numStates_pos⟩ ih h1 t1 h2 t2) t =
      (M.runFrom x (.running M.q₀ ih h1 t1 h2 t2) t).toDetConfig M.stateEquiv := by
  have hinit :
      DetTM.Config.running (Q := M.toDetTM.numStates) ⟨0, M.toDetTM.numStates_pos⟩ ih h1 t1 h2 t2 =
        (TConfig.running M.q₀ ih h1 t1 h2 t2).toDetConfig M.stateEquiv := by
    simp only [TConfig.toDetConfig, stateEquiv_q₀]
    rfl
  rw [hinit]
  exact toDetTM_runFrom M x (.running M.q₀ ih h1 t1 h2 t2) t

lemma toDetTM_run (M : TypedTM Q) (x : List Bool) (t : ℕ) :
    M.toDetTM.run x t = (M.run x t).toDetConfig M.stateEquiv :=
  toDetTM_runFrom_init M x 0 0 (fun _ => .blank) 0 (fun _ => .blank) t

lemma toDetTM_tape2Passive (M : TypedTM Q)
    (hP : ∀ q a w1 w2 q' inDir nw1 d1 nw2 d2,
      M.δ q a w1 w2 = .step q' inDir nw1 d1 nw2 d2 → nw2 = w2 ∧ d2 = .S) :
    M.toDetTM.Tape2Passive := by
  intro q a w1 w2 q' inDir nw1 d1 nw2 d2 hstep
  simp only [toDetTM] at hstep
  cases hδ : M.δ (M.stateEquiv.symm q) a w1 w2 with
  | halt out => simp [hδ] at hstep
  | step q'' inDir' nw1' d1' nw2' d2' =>
      rw [hδ] at hstep
      injection hstep with _ h2 h3 h4 h5 h6
      have ⟨hnw, hd⟩ := hP (M.stateEquiv.symm q) a w1 w2 q'' inDir' nw1' d1' nw2' d2' hδ
      exact ⟨h5.symm.trans hnw, h6.symm.trans hd⟩

end TypedTM

/-- Sequential composition of two `DetTM`s: runs `M₁` until it halts, then transfers control
(with unchanged tape contents and head positions) into `M₂`'s initial state. -/
noncomputable def seqCompose (M₁ M₂ : DetTM) : DetTM :=
  let T : TypedTM (Fin M₁.numStates ⊕ Fin M₂.numStates) :=
    { q₀ := Sum.inl ⟨0, M₁.numStates_pos⟩
      δ := fun q a w1 w2 =>
        match q with
        | .inl q1 =>
            match M₁.δ q1 a w1 w2 with
            | .halt _ => .step (.inr ⟨0, M₂.numStates_pos⟩) .S w1 .S w2 .S
            | .step q1' inDir nw1 d1 nw2 d2 => .step (.inl q1') inDir nw1 d1 nw2 d2
        | .inr q2 =>
            match M₂.δ q2 a w1 w2 with
            | .halt out => .halt out
            | .step q2' inDir nw1 d1 nw2 d2 => .step (.inr q2') inDir nw1 d1 nw2 d2 }
  T.toDetTM

lemma seqCompose_spec (M₁ M₂ : DetTM) (x : List Bool)
    {t₁ t₂ : ℕ} {out₁ out₂ : Bool} {ih₁ : ℕ} {h1₁ h2₁ : ℤ} {t1₁ t2₁ : ℤ → WorkSym}
    (h1_run : M₁.run x t₁ = .halted out₁ ih₁ h1₁ t1₁ h2₁ t2₁)
    (h1_not_before : ∀ k < t₁, (M₁.run x k).isHalted = false)
    (h2_out : (M₂.runFrom x (.running ⟨0, M₂.numStates_pos⟩ ih₁ h1₁ t1₁ h2₁ t2₁) t₂).output? =
      some out₂) :
    (seqCompose M₁ M₂).haltsWithIn x (t₁ + t₂) out₂ ∧
    (seqCompose M₁ M₂).spaceUsed x (t₁ + t₂) ≤
      max (M₁.spaceUsed x t₁)
        (M₂.spaceUsedFrom x (.running ⟨0, M₂.numStates_pos⟩ ih₁ h1₁ t1₁ h2₁ t2₁) t₂) := by
  let T : TypedTM (Fin M₁.numStates ⊕ Fin M₂.numStates) :=
    { q₀ := Sum.inl ⟨0, M₁.numStates_pos⟩
      δ := fun q a w1 w2 =>
        match q with
        | .inl q1 =>
            match M₁.δ q1 a w1 w2 with
            | .halt _ => .step (.inr ⟨0, M₂.numStates_pos⟩) .S w1 .S w2 .S
            | .step q1' inDir nw1 d1 nw2 d2 => .step (.inl q1') inDir nw1 d1 nw2 d2
        | .inr q2 =>
            match M₂.δ q2 a w1 w2 with
            | .halt out => .halt out
            | .step q2' inDir nw1 d1 nw2 d2 => .step (.inr q2') inDir nw1 d1 nw2 d2 }
  have hphase1 : ∀ k ≤ t₁,
      match M₁.run x k with
      | .running q ih h1 t1 h2 t2 =>
          T.run x k = .running (.inl q) ih h1 t1 h2 t2
      | .halted _ ih h1 t1 h2 t2 =>
          T.run x k = .running (.inr ⟨0, M₂.numStates_pos⟩) ih h1 t1 h2 t2 := by
    intro k hk
    induction k with
    | zero =>
        simp [DetTM.run, DetTM.runFrom, DetTM.initConfig, TypedTM.run, TypedTM.runFrom,
          TypedTM.initConfig, T]
    | succ k ih_k =>
        have hklt : k < t₁ := Nat.lt_of_succ_le hk
        have hnot := h1_not_before k hklt
        have hprev := ih_k (Nat.le_of_lt hklt)
        have hstep1 : M₁.run x (k + 1) = M₁.step x (M₁.run x k) := by
          unfold DetTM.run; rw [DetTM.runFrom_add, DetTM.runFrom, DetTM.runFrom]
        have hstepT : T.run x (k + 1) = T.step x (T.run x k) := by
          unfold TypedTM.run; rw [TypedTM.runFrom_add, TypedTM.runFrom, TypedTM.runFrom]
        rw [hstep1, hstepT]
        cases hc : M₁.run x k with
        | halted _ _ _ _ _ _ => simp [hc, DetTM.Config.isHalted] at hnot
        | running q1 ih0 h1 t1 h2 t2 =>
            rw [hc] at hprev
            rw [hprev]
            simp only [DetTM.step, TypedTM.step, T]
            cases hδ : M₁.δ q1 (DetTM.readInput x ih0) (t1 h1) (t2 h2) with
            | halt out =>
                simp only [DetTM.moveInput, DetTM.moveWork]
                congr 1
                · funext p; by_cases hp : p = h1 <;> simp [Function.update, hp]
                · funext p; by_cases hp : p = h2 <;> simp [Function.update, hp]
            | step q1' inDir nw1 d1 nw2 d2 => rfl
  have hphase2 : ∀ k,
      T.runFrom x (.running (.inr ⟨0, M₂.numStates_pos⟩) ih₁ h1₁ t1₁ h2₁ t2₁) k =
        match M₂.runFrom x (.running ⟨0, M₂.numStates_pos⟩ ih₁ h1₁ t1₁ h2₁ t2₁) k with
        | .running q ih h1 t1 h2 t2 => .running (.inr q) ih h1 t1 h2 t2
        | .halted out ih h1 t1 h2 t2 => .halted out ih h1 t1 h2 t2 := by
    intro k
    have hgen : ∀ (c2 : DetTM.Config M₂.numStates) (m : ℕ),
        T.runFrom x (match c2 with
          | .running q ih h1 t1 h2 t2 => .running (.inr q) ih h1 t1 h2 t2
          | .halted out ih h1 t1 h2 t2 => .halted out ih h1 t1 h2 t2) m =
        match M₂.runFrom x c2 m with
        | .running q ih h1 t1 h2 t2 => .running (.inr q) ih h1 t1 h2 t2
        | .halted out ih h1 t1 h2 t2 => .halted out ih h1 t1 h2 t2 := by
      intro c2 m
      induction m generalizing c2 with
      | zero => rfl
      | succ m ih_m =>
          rw [TypedTM.runFrom, DetTM.runFrom]
          have hst : T.step x (match c2 with
              | .running q ih h1 t1 h2 t2 => .running (.inr q) ih h1 t1 h2 t2
              | .halted out ih h1 t1 h2 t2 => .halted out ih h1 t1 h2 t2) =
            match M₂.step x c2 with
            | .running q ih h1 t1 h2 t2 => .running (.inr q) ih h1 t1 h2 t2
            | .halted out ih h1 t1 h2 t2 => .halted out ih h1 t1 h2 t2 := by
            cases c2 with
            | halted _ _ _ _ _ _ => rfl
            | running q ih h1 t1 h2 t2 =>
                simp only [TypedTM.step, DetTM.step, T]
                cases M₂.δ q (DetTM.readInput x ih) (t1 h1) (t2 h2) <;> rfl
          rw [hst]
          exact ih_m (M₂.step x c2)
    exact hgen (.running ⟨0, M₂.numStates_pos⟩ ih₁ h1₁ t1₁ h2₁ t2₁) k
  have ht1 : T.run x t₁ = .running (.inr ⟨0, M₂.numStates_pos⟩) ih₁ h1₁ t1₁ h2₁ t2₁ := by
    have h := hphase1 t₁ (le_refl t₁)
    rw [h1_run] at h
    exact h
  have hspaceAt : ∀ k ≤ t₁ + t₂,
      ((seqCompose M₁ M₂).run x k).spaceAt ≤
        max (M₁.spaceUsed x t₁)
          (M₂.spaceUsedFrom x (.running ⟨0, M₂.numStates_pos⟩ ih₁ h1₁ t1₁ h2₁ t2₁) t₂) := by
    intro k hk
    change (T.toDetTM.run x k).spaceAt ≤ _
    rw [TypedTM.toDetTM_run]
    by_cases hle : k ≤ t₁
    · have hp := hphase1 k hle
      have hsp : (M₁.run x k).spaceAt ≤ M₁.spaceUsed x t₁ := M₁.spaceAt_le_spaceUsed x hle
      apply le_trans _ (le_max_left _ _)
      cases hc : M₁.run x k with
      | running q ih h1 t1 h2 t2 =>
          rw [hc] at hp hsp; rw [hp]; exact hsp
      | halted out ih h1 t1 h2 t2 =>
          rw [hc] at hp hsp; rw [hp]; exact hsp
    · have hge : t₁ ≤ k := Nat.le_of_not_le hle
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hge
      have hj : j ≤ t₂ := by omega
      have hrunT : T.run x (t₁ + j) =
          T.runFrom x (.running (.inr ⟨0, M₂.numStates_pos⟩) ih₁ h1₁ t1₁ h2₁ t2₁) j := by
        unfold TypedTM.run; rw [TypedTM.runFrom_add]; change T.runFrom x (T.run x t₁) j = _; rw [ht1]
      rw [hrunT, hphase2 j]
      have hsp := M₂.spaceAt_le_spaceUsedFrom x (.running ⟨0, M₂.numStates_pos⟩ ih₁ h1₁ t1₁ h2₁ t2₁) hj
      apply le_trans _ (le_max_right _ _)
      cases hc : M₂.runFrom x (.running ⟨0, M₂.numStates_pos⟩ ih₁ h1₁ t1₁ h2₁ t2₁) j with
      | running q ih h1 t1 h2 t2 => rw [hc] at hsp; exact hsp
      | halted out ih h1 t1 h2 t2 => rw [hc] at hsp; exact hsp
  constructor
  · unfold DetTM.haltsWithIn
    change (T.toDetTM.run x (t₁ + t₂)).output? = some out₂
    rw [TypedTM.toDetTM_run]
    have hrunT : T.run x (t₁ + t₂) =
        T.runFrom x (.running (.inr ⟨0, M₂.numStates_pos⟩) ih₁ h1₁ t1₁ h2₁ t2₁) t₂ := by
      unfold TypedTM.run; rw [TypedTM.runFrom_add]; change T.runFrom x (T.run x t₁) t₂ = _; rw [ht1]
    rw [hrunT, hphase2 t₂]
    cases hc : M₂.runFrom x (.running ⟨0, M₂.numStates_pos⟩ ih₁ h1₁ t1₁ h2₁ t2₁) t₂ with
    | running _ _ _ _ _ _ => rw [hc] at h2_out; simp [DetTM.Config.output?] at h2_out
    | halted out _ _ _ _ _ =>
        rw [hc] at h2_out
        simpa [TypedTM.TConfig.toDetConfig, DetTM.Config.output?] using h2_out
  · have hbound : ∀ m ≤ t₁ + t₂, (seqCompose M₁ M₂).spaceUsed x m ≤
        max (M₁.spaceUsed x t₁)
          (M₂.spaceUsedFrom x (.running ⟨0, M₂.numStates_pos⟩ ih₁ h1₁ t1₁ h2₁ t2₁) t₂) := by
      intro m hm
      induction m with
      | zero =>
          simp only [DetTM.spaceUsed, DetTM.spaceUsedFrom]
          exact hspaceAt 0 (Nat.zero_le _)
      | succ m ih_m =>
          simp only [DetTM.spaceUsed, DetTM.spaceUsedFrom]
          exact max_le (ih_m (Nat.le_of_succ_le hm)) (hspaceAt (m + 1) hm)
    exact hbound (t₁ + t₂) (le_refl _)

/-- Existence of the first halting step when a `DetTM` halts within `t` steps. -/
lemma exists_first_halt (M : DetTM) (x : List Bool) {t : ℕ}
    (hh : (M.run x t).isHalted = true) :
    ∃ t₀ ≤ t, (M.run x t₀).isHalted = true ∧ ∀ k < t₀, (M.run x k).isHalted = false := by
  classical
  have hex : ∃ k, (M.run x k).isHalted = true := ⟨t, hh⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hh, Nat.find_spec hex, fun k hk => ?_⟩
  have hnot := Nat.find_min hex hk
  cases hc : (M.run x k).isHalted with
  | false => rfl
  | true => exact absurd hc hnot

/-- Clock a `Tape2Passive` simulator `U` using the unary clock `1^B` on Work Tape 2, flipping
`U`'s output if `U` halts before the clock runs out and halting with `false` otherwise. -/
noncomputable def clockWithTape2 (U : DetTM) : DetTM :=
  let T : TypedTM (Option (Fin U.numStates)) :=
    { q₀ := none
      δ := fun q a w1 w2 =>
        match q with
        | none => .step (some ⟨0, U.numStates_pos⟩) .S w1 .S w2 .L
        | some qu =>
            match w2 with
            | .blank => .halt false
            | _ =>
                match U.δ qu a w1 .blank with
                | .halt out => .halt (!out)
                | .step qu' inDir nw1 d1 _ _ => .step (some qu') inDir nw1 d1 w2 .L }
  T.toDetTM

lemma clockWithTape2_halts_in {U : DetTM} (x : List Bool)
    {ih0 : ℕ} {h10 : ℤ} {t10 : ℤ → WorkSym} {B : ℕ} {t20 : ℤ → WorkSym}
    (ht2 : ∀ i : ℤ, t20 i = if 0 ≤ i ∧ i < (B : ℤ) then .one else .blank) :
    ((clockWithTape2 U).runFrom x
      (.running ⟨0, (clockWithTape2 U).numStates_pos⟩ ih0 h10 t10 (B : ℤ) t20)
      (B + 2)).isHalted = true := by
  let T : TypedTM (Option (Fin U.numStates)) :=
    { q₀ := none
      δ := fun q a w1 w2 =>
        match q with
        | none => .step (some ⟨0, U.numStates_pos⟩) .S w1 .S w2 .L
        | some qu =>
            match w2 with
            | .blank => .halt false
            | _ =>
                match U.δ qu a w1 .blank with
                | .halt out => .halt (!out)
                | .step qu' inDir nw1 d1 _ _ => .step (some qu') inDir nw1 d1 w2 .L }
  have hloop : ∀ (k : ℕ) (q : Fin U.numStates) (ih : ℕ) (h1 : ℤ) (t1 : ℤ → WorkSym),
      ∃ out ih' h1' t1' h2' t2',
        T.runFrom x (.running (some q) ih h1 t1 ((k : ℤ) - 1) t20) (k + 1) =
          .halted out ih' h1' t1' h2' t2' := by
    intro k
    induction k with
    | zero =>
        intro q ih h1 t1
        have hbl : t20 (-1) = .blank := by rw [ht2]; simp
        refine ⟨false, ih, h1, t1, -1, t20, ?_⟩
        have hcast : ((0 : ℕ) : ℤ) - 1 = -1 := by omega
        rw [hcast]
        simp [TypedTM.runFrom, TypedTM.step, T, hbl]
    | succ k ih_k =>
        intro q ih h1 t1
        have hcast : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by omega
        rw [hcast]
        have hstep : T.runFrom x (.running (some q) ih h1 t1 (k : ℤ) t20) (k + 2) =
            T.runFrom x (T.step x (.running (some q) ih h1 t1 (k : ℤ) t20)) (k + 1) := rfl
        rw [hstep]
        simp only [TypedTM.step, T]
        cases hw : t20 (k : ℤ) with
        | blank =>
            refine ⟨false, ih, h1, t1, (k : ℤ), t20, ?_⟩
            exact T.runFrom_halted x false ih h1 t1 (k : ℤ) t20 (k + 1)
        | zero | one | sep =>
            cases U.δ q (DetTM.readInput x ih) (t1 h1) .blank with
            | halt out =>
                refine ⟨!out, ih, h1, t1, (k : ℤ), t20, ?_⟩
                exact T.runFrom_halted x (!out) ih h1 t1 (k : ℤ) t20 (k + 1)
            | step qu' inDir nw1 d1 _ _ =>
                dsimp only [DetTM.moveWork]
                have ht2eq : Function.update t20 (k : ℤ) (t20 (k : ℤ)) = t20 := by
                  funext p; by_cases hp : p = (k : ℤ) <;> simp [Function.update, hp]
                rw [← hw, ht2eq]
                exact ih_k qu' (DetTM.moveInput x.length ih inDir)
                  (DetTM.moveWork h1 d1) (Function.update t1 h1 nw1)
  have h1 : T.step x (.running none ih0 h10 t10 (B : ℤ) t20) =
      .running (some ⟨0, U.numStates_pos⟩) ih0 h10 t10 ((B : ℤ) - 1) t20 := by
    simp only [TypedTM.step, T, DetTM.moveInput, DetTM.moveWork]
    congr 1
    · funext p; by_cases hp : p = h10 <;> simp [Function.update, hp]
    · funext p; by_cases hp : p = (B : ℤ) <;> simp [Function.update, hp]
  rcases hloop B ⟨0, U.numStates_pos⟩ ih0 h10 t10 with ⟨out, ih', h1', t1', h2', t2', hrun⟩
  have htot : T.runFrom x (.running none ih0 h10 t10 (B : ℤ) t20) (B + 2) =
      .halted out ih' h1' t1' h2' t2' := by
    rw [show B + 2 = (B + 1) + 1 from rfl]
    change T.runFrom x (T.step x (.running none ih0 h10 t10 (B : ℤ) t20)) (B + 1) = _
    rw [h1]
    exact hrun
  change (T.toDetTM.runFrom x (.running ⟨0, T.toDetTM.numStates_pos⟩ ih0 h10 t10 (B : ℤ) t20)
    (B + 2)).isHalted = true
  rw [TypedTM.toDetTM_runFrom_init, htot]
  rfl

lemma clockWithTape2_flips_on_halt {U : DetTM} (hP : U.Tape2Passive) (x : List Bool)
    {ih0 : ℕ} {h10 : ℤ} {t10 : ℤ → WorkSym} {B : ℕ} {t20 : ℤ → WorkSym}
    (ht2 : ∀ i : ℤ, t20 i = if 0 ≤ i ∧ i < (B : ℤ) then .one else .blank)
    {k : ℕ} {out : Bool} (hk : k < B)
    (hU : (U.runFrom x (.running ⟨0, U.numStates_pos⟩ ih0 h10 t10 0 (fun _ => .blank)) k).output? =
      some out) :
    ((clockWithTape2 U).runFrom x
      (.running ⟨0, (clockWithTape2 U).numStates_pos⟩ ih0 h10 t10 (B : ℤ) t20)
      (B + 2)).output? = some (!out) := by
  let T : TypedTM (Option (Fin U.numStates)) :=
    { q₀ := none
      δ := fun q a w1 w2 =>
        match q with
        | none => .step (some ⟨0, U.numStates_pos⟩) .S w1 .S w2 .L
        | some qu =>
            match w2 with
            | .blank => .halt false
            | _ =>
                match U.δ qu a w1 .blank with
                | .halt out => .halt (!out)
                | .step qu' inDir nw1 d1 _ _ => .step (some qu') inDir nw1 d1 w2 .L }
  have hsim : ∀ (m : ℕ) (q : Fin U.numStates) (ih : ℕ) (h1 : ℤ) (t1 : ℤ → WorkSym) (rem : ℕ),
      m < rem → rem ≤ B →
      (U.runFrom x (.running q ih h1 t1 0 (fun _ => .blank)) m).output? = some out →
      ∃ j ≤ m + 1,
        ((T.runFrom x (.running (some q) ih h1 t1 ((rem : ℤ) - 1) t20) j).toDetConfig
          T.stateEquiv).output? = some (!out) := by
    intro m
    induction m with
    | zero =>
        intro q ih h1 t1 rem _ _ h0
        simp [DetTM.runFrom, DetTM.Config.output?] at h0
    | succ m ih_m =>
        intro q ih h1 t1 rem hm hrem hUstep
        have hpos : 0 ≤ ((rem : ℤ) - 1) ∧ ((rem : ℤ) - 1) < (B : ℤ) := by omega
        have hone : t20 ((rem : ℤ) - 1) = .one := by rw [ht2, if_pos hpos]
        rw [DetTM.runFrom] at hUstep
        simp only [DetTM.step] at hUstep
        cases hδ : U.δ q (DetTM.readInput x ih) (t1 h1) .blank with
        | halt o =>
            have ho : o = out := by
              rw [hδ] at hUstep
              rw [DetTM.runFrom_halted] at hUstep
              exact Option.some.inj hUstep
            subst ho
            refine ⟨1, by omega, ?_⟩
            simp [TypedTM.runFrom, TypedTM.step, T, hone, hδ, TypedTM.TConfig.toDetConfig,
              DetTM.Config.output?]
        | step qu' inDir nw1 d1 nw2 d2 =>
            rw [hδ] at hUstep
            have ⟨hnw2, hd2⟩ := hP q (DetTM.readInput x ih) (t1 h1) .blank
              qu' inDir nw1 d1 nw2 d2 hδ
            subst hnw2 hd2
            have hbl : Function.update (fun _ : ℤ => WorkSym.blank) 0 WorkSym.blank =
                (fun _ => WorkSym.blank) := by
              funext p; by_cases hp : p = 0 <;> simp [Function.update, hp]
            simp only [DetTM.moveWork, hbl] at hUstep
            have hrem_eq : rem = (rem - 1) + 1 := by omega
            set rem' : ℕ := rem - 1
            have hone' : t20 (rem' : ℤ) = .one := by
              have hcast : ((rem : ℤ) - 1) = (rem' : ℤ) := by omega
              rwa [hcast] at hone
            rcases ih_m qu' (DetTM.moveInput x.length ih inDir) (DetTM.moveWork h1 d1)
                (Function.update t1 h1 nw1) rem' (by omega) (by omega) hUstep with ⟨j, hj, hTj⟩
            refine ⟨j + 1, by omega, ?_⟩
            rw [TypedTM.runFrom]
            have hcast : ((rem : ℤ) - 1) = (rem' : ℤ) := by omega
            have hst : T.step x (.running (some q) ih h1 t1 ((rem : ℤ) - 1) t20) =
                .running (some qu') (DetTM.moveInput x.length ih inDir) (DetTM.moveWork h1 d1)
                  (Function.update t1 h1 nw1) ((rem' : ℤ) - 1) t20 := by
              rw [hcast]
              simp only [TypedTM.step, T, hone', hδ, DetTM.moveWork]
              congr 1
              funext p
              by_cases hp : p = (rem' : ℤ)
              · subst hp; simp [Function.update, hone']
              · simp [Function.update, hp]
            rw [hst]
            exact hTj
  rcases hsim k ⟨0, U.numStates_pos⟩ ih0 h10 t10 B hk (le_refl B) hU with ⟨j, hj, hTj⟩
  have h1 : T.step x (.running none ih0 h10 t10 (B : ℤ) t20) =
      .running (some ⟨0, U.numStates_pos⟩) ih0 h10 t10 ((B : ℤ) - 1) t20 := by
    simp only [TypedTM.step, T, DetTM.moveInput, DetTM.moveWork]
    congr 1
    · funext p; by_cases hp : p = h10 <;> simp [Function.update, hp]
    · funext p; by_cases hp : p = (B : ℤ) <;> simp [Function.update, hp]
  have hTj1 : ((clockWithTape2 U).runFrom x
      (.running ⟨0, (clockWithTape2 U).numStates_pos⟩ ih0 h10 t10 (B : ℤ) t20)
      (j + 1)).output? = some (!out) := by
    change (T.toDetTM.runFrom x (.running ⟨0, T.toDetTM.numStates_pos⟩ ih0 h10 t10 (B : ℤ) t20)
      (j + 1)).output? = some (!out)
    rw [TypedTM.toDetTM_runFrom_init, TypedTM.runFrom, h1]
    exact hTj
  have hle : j + 1 ≤ B + 2 := by omega
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hle
  rw [hr, DetTM.runFrom_add]
  cases hc : (clockWithTape2 U).runFrom x
      (.running ⟨0, (clockWithTape2 U).numStates_pos⟩ ih0 h10 t10 (B : ℤ) t20) (j + 1) with
  | running _ _ _ _ _ _ => simp [hc, DetTM.Config.output?] at hTj1
  | halted o ih h1 t1 h2 t2 =>
      rw [hc] at hTj1
      rw [DetTM.runFrom_halted]
      exact hTj1

/-- State type for `cleanTape1AndRewindInput M`, wrapping `M` to erase Work Tape 1 and rewind
the input head to `0` upon halting while preserving Work Tape 2 verbatim. -/
inductive CleanState (Q : ℕ) : Type
  | initMark
  | initBack
  | sim (q : Fin Q)
  | moveR (q : Fin Q)
  | moveL (q : Fin Q)
  | markR (q : Fin Q)
  | markRBack (q : Fin Q)
  | findLeftCheck (out : Bool)
  | findLeftStep (out : Bool)
  | eraseEven (out : Bool)
  | eraseOdd (out : Bool)
  | rewindIn (out : Bool)
  deriving DecidableEq

/-- Explicit equivalence witnessing `Fintype (CleanState Q)`. -/
def CleanState.equivSum (Q : ℕ) :
    CleanState Q ≃ (Unit ⊕ Unit) ⊕ (Fin 5 × Fin Q) ⊕ (Fin 5 × Bool) where
  toFun
    | .initMark => .inl (.inl ())
    | .initBack => .inl (.inr ())
    | .sim q => .inr (.inl (0, q))
    | .moveR q => .inr (.inl (1, q))
    | .moveL q => .inr (.inl (2, q))
    | .markR q => .inr (.inl (3, q))
    | .markRBack q => .inr (.inl (4, q))
    | .findLeftCheck b => .inr (.inr (0, b))
    | .findLeftStep b => .inr (.inr (1, b))
    | .eraseEven b => .inr (.inr (2, b))
    | .eraseOdd b => .inr (.inr (3, b))
    | .rewindIn b => .inr (.inr (4, b))
  invFun
    | .inl (.inl ()) => .initMark
    | .inl (.inr ()) => .initBack
    | .inr (.inl (⟨0, _⟩, q)) => .sim q
    | .inr (.inl (⟨1, _⟩, q)) => .moveR q
    | .inr (.inl (⟨2, _⟩, q)) => .moveL q
    | .inr (.inl (⟨3, _⟩, q)) => .markR q
    | .inr (.inl (⟨4, _⟩, q)) => .markRBack q
    | .inr (.inr (⟨0, _⟩, b)) => .findLeftCheck b
    | .inr (.inr (⟨1, _⟩, b)) => .findLeftStep b
    | .inr (.inr (⟨2, _⟩, b)) => .eraseEven b
    | .inr (.inr (⟨3, _⟩, b)) => .eraseOdd b
    | .inr (.inr (⟨4, _⟩, b)) => .rewindIn b
  left_inv s := by cases s <;> rfl
  right_inv s := by
    rcases s with (⟨⟩ | ⟨⟩) | ⟨i, q⟩ | ⟨i, b⟩
    · rfl
    · rfl
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl

instance (Q : ℕ) : Fintype (CleanState Q) :=
  Fintype.ofEquiv _ (CleanState.equivSum Q).symm

/-- Typed machine underlying `cleanTape1AndRewindInput M`. -/
def cleanTape1Typed (M : DetTM) : TypedTM (CleanState M.numStates) where
  q₀ := .initMark
  δ q a w1 w2 :=
    match q with
    | .initMark => .step .initBack .S w1 .R w2 .S
    | .initBack => .step (.sim ⟨0, M.numStates_pos⟩) .S .one .L w2 .S
    | .sim qm =>
        match M.δ qm a w1 w2 with
        | .halt out => .step (.findLeftCheck out) .S w1 .R w2 .S
        | .step q' inDir nw1 d1 nw2 d2 =>
            match d1 with
            | .S => .step (.sim q') inDir nw1 .S nw2 d2
            | .R => .step (.moveR q') inDir nw1 .R nw2 d2
            | .L => .step (.moveL q') inDir nw1 .L nw2 d2
    | .moveR q' => .step (.markR q') .S w1 .R w2 .S
    | .moveL q' => .step (.markR q') .S w1 .L w2 .S
    | .markR q' => .step (.markRBack q') .S w1 .R w2 .S
    | .markRBack q' => .step (.sim q') .S .one .L w2 .S
    | .findLeftCheck out =>
        match w1 with
        | .one => .step (.findLeftStep out) .S w1 .L w2 .S
        | _ => .step (.eraseEven out) .S w1 .R w2 .S
    | .findLeftStep out => .step (.findLeftCheck out) .S w1 .L w2 .S
    | .eraseEven out => .step (.eraseOdd out) .S .blank .R w2 .S
    | .eraseOdd out =>
        match w1 with
        | .one => .step (.eraseEven out) .S .blank .R w2 .S
        | _ => .step (.rewindIn out) .S w1 .S w2 .S
    | .rewindIn out =>
        match a with
        | .leftEnd => .halt out
        | _ => .step (.rewindIn out) .L w1 .S w2 .S

/-- Wrap any `DetTM` `M` so that upon halting it erases Work Tape 1 completely to `.blank`,
rewinds the input head to `0`, and preserves Work Tape 2 verbatim, with linear time and space
overhead (`≤ 14 * T + 20` time and `≤ 2 * S + 4` space). -/
noncomputable def cleanTape1AndRewindInput (M : DetTM) : DetTM :=
  (cleanTape1Typed M).toDetTM

/-- Two-cell stride tape encoding used by `cleanTape1AndRewindInput`:
virtual cell `p ∈ [lo, hi]` has value `t1 p` at `2 * p` and marker `.one` at `2 * p + 1`;
cells outside `[lo, hi]` are `.blank`. -/
def StrideTape (lo hi : ℤ) (t1 phys : ℤ → WorkSym) : Prop :=
  (∀ p : ℤ, lo ≤ p → p ≤ hi → phys (2 * p) = t1 p ∧ phys (2 * p + 1) = .one) ∧
  (∀ p : ℤ, (p < lo ∨ hi < p) → phys (2 * p) = .blank ∧ phys (2 * p + 1) = .blank)

private lemma strideTape_even {lo hi : ℤ} {t1 phys : ℤ → WorkSym}
    (hs : StrideTape lo hi t1 phys) {p : ℤ} (hlo : lo ≤ p) (hhi : p ≤ hi) :
    phys (2 * p) = t1 p := (hs.1 p hlo hhi).1

private lemma strideTape_update_even {lo hi : ℤ} {t1 phys : ℤ → WorkSym}
    (hs : StrideTape lo hi t1 phys) {h : ℤ} (hlo : lo ≤ h) (hhi : h ≤ hi) (nw : WorkSym) :
    StrideTape lo hi (Function.update t1 h nw) (Function.update phys (2 * h) nw) := by
  constructor
  · intro p hp1 hp2
    constructor
    · by_cases hph : p = h
      · subst hph; simp [Function.update]
      · have hne : 2 * p ≠ 2 * h := by omega
        simp [Function.update, hph, hne, (hs.1 p hp1 hp2).1]
    · have hne : 2 * p + 1 ≠ 2 * h := by omega
      simp [Function.update, hne, (hs.1 p hp1 hp2).2]
  · intro p hp
    have hne1 : 2 * p ≠ 2 * h := by omega
    have hne2 : 2 * p + 1 ≠ 2 * h := by omega
    simp [Function.update, hne1, hne2, (hs.2 p hp).1, (hs.2 p hp).2]

private lemma strideTape_extend_right {lo hi : ℤ} {t1 phys : ℤ → WorkSym}
    (hle : lo ≤ hi) (hs : StrideTape lo hi t1 phys) (hbl : t1 (hi + 1) = .blank) :
    StrideTape lo (hi + 1) t1 (Function.update phys (2 * (hi + 1) + 1) .one) := by
  constructor
  · intro p hp1 hp2
    by_cases hpeq : p = hi + 1
    · subst hpeq
      have hne : 2 * (hi + 1) ≠ 2 * (hi + 1) + 1 := by omega
      simp [Function.update, hne, (hs.2 (hi + 1) (Or.inr (by omega))).1, hbl]
    · have hp2' : p ≤ hi := by omega
      have hne1 : 2 * p ≠ 2 * (hi + 1) + 1 := by omega
      have hne2 : 2 * p + 1 ≠ 2 * (hi + 1) + 1 := by omega
      simp [Function.update, hne1, hne2, (hs.1 p hp1 hp2').1, (hs.1 p hp1 hp2').2]
  · intro p hp
    have hne1 : 2 * p ≠ 2 * (hi + 1) + 1 := by omega
    have hne2 : 2 * p + 1 ≠ 2 * (hi + 1) + 1 := by omega
    have hp' : p < lo ∨ hi < p := by omega
    simp [Function.update, hne1, hne2, (hs.2 p hp').1, (hs.2 p hp').2]

private lemma strideTape_extend_left {lo hi : ℤ} {t1 phys : ℤ → WorkSym}
    (hle : lo ≤ hi) (hs : StrideTape lo hi t1 phys) (hbl : t1 (lo - 1) = .blank) :
    StrideTape (lo - 1) hi t1 (Function.update phys (2 * (lo - 1) + 1) .one) := by
  constructor
  · intro p hp1 hp2
    by_cases hpeq : p = lo - 1
    · subst hpeq
      have hne : 2 * (lo - 1) ≠ 2 * (lo - 1) + 1 := by omega
      simp [Function.update, hne, (hs.2 (lo - 1) (Or.inl (by omega))).1, hbl]
    · have hp1' : lo ≤ p := by omega
      have hne1 : 2 * p ≠ 2 * (lo - 1) + 1 := by omega
      have hne2 : 2 * p + 1 ≠ 2 * (lo - 1) + 1 := by omega
      simp [Function.update, hne1, hne2, (hs.1 p hp1' hp2).1, (hs.1 p hp1' hp2).2]
  · intro p hp
    have hne1 : 2 * p ≠ 2 * (lo - 1) + 1 := by omega
    have hne2 : 2 * p + 1 ≠ 2 * (lo - 1) + 1 := by omega
    have hp' : p < lo ∨ hi < p := by omega
    simp [Function.update, hne1, hne2, (hs.2 p hp').1, (hs.2 p hp').2]

private lemma update_self_eq {α : Type*} [DecidableEq α] {β : Type*} (f : α → β) (a : α) :
    Function.update f a (f a) = f := by
  funext x; by_cases hx : x = a <;> simp [Function.update, hx]

lemma cleanTape1AndRewindInput_spec (M : DetTM) (x : List Bool) {t : ℕ}
    (hhalt : (M.run x t).isHalted = true) :
    ∃ t' ≤ 14 * t + 20, ∃ out : Bool, ∃ h1' : ℤ,
      (cleanTape1AndRewindInput M).run x t' =
        .halted out 0 h1' (fun _ => .blank) (M.run x t).h2 (M.run x t).t2 ∧
      (cleanTape1AndRewindInput M).spaceUsed x t' ≤ 2 * M.spaceUsed x t + 4 := by
  -- Take the first halting step `t₀ ≤ t` of `M`.
  obtain ⟨t₀, ht₀_le, ht₀_halt, ht₀_before⟩ := exists_first_halt M x hhalt
  have hrun_eq : M.run x t = M.run x t₀ := M.run_isHalted_mono x ht₀_le ht₀_halt
  have hsp_le : M.spaceUsed x t₀ ≤ M.spaceUsed x t := M.spaceUsed_mono x ht₀_le
  set S : ℕ := M.spaceUsed x t₀
  let T := cleanTape1Typed M
  -- Helper: compute `spaceAt` of a `TConfig`.
  let tspace : TypedTM.TConfig (CleanState M.numStates) → ℕ
    | .running _ _ h1 _ h2 _ => max h1.natAbs h2.natAbs
    | .halted _ _ h1 _ h2 _ => max h1.natAbs h2.natAbs
  -- Phase 1: simulate `k` steps of `M` (`k < t₀` or `k = t₀` if running at `k - 1`).
  have hsim : ∀ k ≤ t₀,
      ∃ s ≤ 2 + 4 * k,
      ∃ lo hi : ℤ, lo ≤ 0 ∧ 0 ≤ hi ∧
        lo.natAbs ≤ M.spaceUsed x k ∧ hi.natAbs ≤ M.spaceUsed x k ∧
        (∀ j ≤ s, tspace (T.run x j) ≤ 2 * M.spaceUsed x k + 3) ∧
        match M.run x k with
        | .running q ih h1 t1 h2 t2 =>
            lo ≤ h1 ∧ h1 ≤ hi ∧
            (∀ p, p < lo ∨ hi < p → t1 p = .blank) ∧
            ∃ phys, StrideTape lo hi t1 phys ∧
              T.run x s = .running (.sim q) ih (2 * h1) phys h2 t2
        | .halted out ih h1 t1 h2 t2 =>
            lo ≤ h1 ∧ h1 ≤ hi ∧
            ∃ phys, StrideTape lo hi t1 phys ∧
              T.run x s = .running (.findLeftCheck out) ih (2 * h1 + 1) phys h2 t2 := by
    intro k hk
    induction k with
    | zero =>
        refine ⟨2, by omega, 0, 0, le_refl 0, le_refl 0, by simp, by simp, ?_, ?_⟩
        · intro j hj
          have h0 : T.run x 0 = .running .initMark 0 0 (fun _ => .blank) 0 (fun _ => .blank) := rfl
          have h1 : T.run x 1 = .running .initBack 0 1 (fun _ => .blank) 0 (fun _ => .blank) := by
            simp [TypedTM.run, TypedTM.runFrom, TypedTM.step, TypedTM.initConfig, T,
              cleanTape1Typed, DetTM.moveInput, DetTM.moveWork]
          have h2 : T.run x 2 = .running (.sim ⟨0, M.numStates_pos⟩) 0 0
              (Function.update (fun _ : ℤ => WorkSym.blank) 1 .one) 0 (fun _ => .blank) := by
            rw [show (2 : ℕ) = 1 + 1 from rfl]; unfold TypedTM.run
            rw [TypedTM.runFrom_add]; change T.runFrom x (T.run x 1) 1 = _; rw [h1]
            simp [TypedTM.runFrom, TypedTM.step, T, cleanTape1Typed, DetTM.moveInput,
              DetTM.moveWork]
          rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
          · simp [h0, tspace]
          · simp [h1, tspace]
          · simp [h2, tspace]
        · dsimp only [DetTM.run, DetTM.runFrom, DetTM.initConfig]
          refine ⟨le_refl 0, le_refl 0, fun _ _ => rfl,
            Function.update (fun _ : ℤ => WorkSym.blank) 1 .one, ?_, ?_⟩
          · constructor
            · intro p hp1 hp2
              have hp : p = 0 := by omega
              subst hp; simp [Function.update]
            · intro p hp
              have hne1 : 2 * p ≠ 1 := by omega
              have hne2 : 2 * p + 1 ≠ 1 := by omega
              simp [Function.update, hne1, hne2]
          · have h1 : T.run x 1 = .running .initBack 0 1 (fun _ => .blank) 0 (fun _ => .blank) := by
              simp [TypedTM.run, TypedTM.runFrom, TypedTM.step, TypedTM.initConfig, T,
                cleanTape1Typed, DetTM.moveInput, DetTM.moveWork]
            rw [show (2 : ℕ) = 1 + 1 from rfl]; unfold TypedTM.run
            rw [TypedTM.runFrom_add]; change T.runFrom x (T.run x 1) 1 = _; rw [h1]
            simp [TypedTM.runFrom, TypedTM.step, T, cleanTape1Typed, DetTM.moveInput,
              DetTM.moveWork]
    | succ k ih_k =>
        have hklt : k < t₀ := Nat.lt_of_succ_le hk
        have hnot := ht₀_before k hklt
        rcases ih_k (Nat.le_of_lt hklt) with ⟨s, hs, lo, hi, hlo0, h0hi, hloS, hhiS, hsp_prev, hmatch⟩
        have hsp_mono : M.spaceUsed x k ≤ M.spaceUsed x (k + 1) := M.spaceUsed_mono x (Nat.le_succ k)
        have hstepM : M.run x (k + 1) = M.step x (M.run x k) := by
          unfold DetTM.run; rw [DetTM.runFrom_add, DetTM.runFrom, DetTM.runFrom]
        cases hc : M.run x k with
        | halted _ _ _ _ _ _ => simp [hc, DetTM.Config.isHalted] at hnot
        | running q ih0 h1 t1 h2 t2 =>
            rw [hc] at hmatch
            rcases hmatch with ⟨hlo_h1, h1_hi, ht1_bl, phys, hstride, hTrun⟩
            have heven : phys (2 * h1) = t1 h1 := strideTape_even hstride hlo_h1 h1_hi
            have hh1_sp : h1.natAbs ≤ M.spaceUsed x k := by
              have h := M.spaceAt_le_spaceUsed x (le_refl k)
              rw [hc] at h; simp [DetTM.Config.spaceAt, DetTM.Config.h1, DetTM.Config.h2] at h
              omega
            have hh2_sp : h2.natAbs ≤ M.spaceUsed x k := by
              have h := M.spaceAt_le_spaceUsed x (le_refl k)
              rw [hc] at h; simp [DetTM.Config.spaceAt, DetTM.Config.h1, DetTM.Config.h2] at h
              omega
            rw [hstepM, hc]; simp only [DetTM.step]
            cases hδ : M.δ q (DetTM.readInput x ih0) (t1 h1) (t2 h2) with
            | halt out =>
                refine ⟨s + 1, by omega, lo, hi, hlo0, h0hi, le_trans hloS hsp_mono,
                  le_trans hhiS hsp_mono, ?_, hlo_h1, h1_hi, phys, hstride, ?_⟩
                · intro j hj
                  by_cases hjs : j ≤ s
                  · exact le_trans (hsp_prev j hjs) (by omega)
                  · have hjeq : j = s + 1 := by omega
                    subst hjeq
                    have hstepT : T.run x (s + 1) = T.step x (T.run x s) := by
                      unfold TypedTM.run; rw [TypedTM.runFrom_add, TypedTM.runFrom, TypedTM.runFrom]
                    rw [hstepT, hTrun]
                    simp only [TypedTM.step, T, cleanTape1Typed, heven, hδ, DetTM.moveWork, tspace]
                    omega
                · have hstepT : T.run x (s + 1) = T.step x (T.run x s) := by
                    unfold TypedTM.run; rw [TypedTM.runFrom_add, TypedTM.runFrom, TypedTM.runFrom]
                  rw [hstepT, hTrun]
                  simp only [TypedTM.step, T, cleanTape1Typed, heven, hδ, DetTM.moveInput,
                    DetTM.moveWork, update_self_eq]
                  rw [← heven, update_self_eq]
            | step q' inDir nw1 d1 nw2 d2 =>
                have hnext_sp : (DetTM.moveWork h1 d1).natAbs ≤ M.spaceUsed x (k + 1) ∧
                    (DetTM.moveWork h2 d2).natAbs ≤ M.spaceUsed x (k + 1) := by
                  have h := M.spaceAt_le_spaceUsed x (le_refl (k + 1))
                  rw [hstepM, hc] at h
                  simp only [DetTM.step, hδ, DetTM.Config.spaceAt, DetTM.Config.h1, DetTM.Config.h2] at h
                  omega
                have hstride1 := strideTape_update_even hstride hlo_h1 h1_hi nw1
                have ht1'_bl : ∀ p, (p < lo ∨ hi < p) → Function.update t1 h1 nw1 p = .blank := by
                  intro p hp
                  have hne : p ≠ h1 := by omega
                  simp [Function.update, hne, ht1_bl p hp]
                cases d1 with
                | S =>
                    refine ⟨s + 1, by omega, lo, hi, hlo0, h0hi, le_trans hloS hsp_mono,
                      le_trans hhiS hsp_mono, ?_, hlo_h1, h1_hi, ht1'_bl,
                      Function.update phys (2 * h1) nw1, hstride1, ?_⟩
                    · intro j hj
                      by_cases hjs : j ≤ s
                      · exact le_trans (hsp_prev j hjs) (by omega)
                      · have hjeq : j = s + 1 := by omega
                        subst hjeq
                        have hstepT : T.run x (s + 1) = T.step x (T.run x s) := by
                          unfold TypedTM.run; rw [TypedTM.runFrom_add, TypedTM.runFrom, TypedTM.runFrom]
                        rw [hstepT, hTrun]
                        simp only [TypedTM.step, T, cleanTape1Typed, heven, hδ, tspace]
                        have hh2' := hnext_sp.2
                        simp only [DetTM.moveWork] at hh2' ⊢
                        omega
                    · have hstepT : T.run x (s + 1) = T.step x (T.run x s) := by
                        unfold TypedTM.run; rw [TypedTM.runFrom_add, TypedTM.runFrom, TypedTM.runFrom]
                      rw [hstepT, hTrun]
                      simp only [TypedTM.step, T, cleanTape1Typed, heven, hδ, DetTM.moveWork]
                | R =>
                    let phys1 := Function.update phys (2 * h1) nw1
                    let phys2 := Function.update phys1 (2 * (h1 + 1) + 1) .one
                    let hi' := max hi (h1 + 1)
                    have hT1 : T.run x (s + 1) = .running (.moveR q')
                        (DetTM.moveInput x.length ih0 inDir) (2 * h1 + 1) phys1
                        (DetTM.moveWork h2 d2) (Function.update t2 h2 nw2) := by
                      unfold TypedTM.run; rw [TypedTM.runFrom_add, TypedTM.runFrom, TypedTM.runFrom]
                      change T.step x (T.run x s) = _; rw [hTrun]
                      simp [TypedTM.step, T, cleanTape1Typed, heven, hδ, DetTM.moveWork, phys1]
                    have hT2 : T.run x (s + 2) = .running (.markR q')
                        (DetTM.moveInput x.length ih0 inDir) (2 * h1 + 2) phys1
                        (DetTM.moveWork h2 d2) (Function.update t2 h2 nw2) := by
                      rw [show s + 2 = (s + 1) + 1 from rfl]; unfold TypedTM.run
                      rw [TypedTM.runFrom_add, TypedTM.runFrom, TypedTM.runFrom]
                      change T.step x (T.run x (s + 1)) = _; rw [hT1]
                      simp [TypedTM.step, T, cleanTape1Typed, DetTM.moveInput, DetTM.moveWork]; omega
                    have hT3 : T.run x (s + 3) = .running (.markRBack q')
                        (DetTM.moveInput x.length ih0 inDir) (2 * (h1 + 1) + 1) phys1
                        (DetTM.moveWork h2 d2) (Function.update t2 h2 nw2) := by
                      rw [show s + 3 = (s + 2) + 1 from rfl]; unfold TypedTM.run
                      rw [TypedTM.runFrom_add, TypedTM.runFrom, TypedTM.runFrom]
                      change T.step x (T.run x (s + 2)) = _; rw [hT2]
                      simp [TypedTM.step, T, cleanTape1Typed, DetTM.moveInput, DetTM.moveWork]; omega
                    have hT4 : T.run x (s + 4) = .running (.sim q')
                        (DetTM.moveInput x.length ih0 inDir) (2 * (h1 + 1)) phys2
                        (DetTM.moveWork h2 d2) (Function.update t2 h2 nw2) := by
                      rw [show s + 4 = (s + 3) + 1 from rfl]; unfold TypedTM.run
                      rw [TypedTM.runFrom_add, TypedTM.runFrom, TypedTM.runFrom]
                      change T.step x (T.run x (s + 3)) = _; rw [hT3]
                      simp [TypedTM.step, T, cleanTape1Typed, DetTM.moveInput, DetTM.moveWork, phys2]
                    have hstr2 : StrideTape lo hi' (Function.update t1 h1 nw1) phys2 := by
                      by_cases hh1_lt : h1 + 1 ≤ hi
                      · have hhi'_eq : hi' = hi := max_eq_left hh1_lt
                        have hone : phys1 (2 * (h1 + 1) + 1) = .one :=
                          (hstride1.1 (h1 + 1) (by omega) hh1_lt).2
                        have hphys2_eq : phys2 = phys1 := by
                          funext p; by_cases hp : p = 2 * (h1 + 1) + 1
                          · subst hp; simp [phys2, hone]
                          · simp [phys2, hp]
                        rw [hhi'_eq, hphys2_eq]; exact hstride1
                      · have hh1_eq : h1 = hi := by omega
                        have hhi'_eq : hi' = hi + 1 := by simp [hi', hh1_eq]
                        rw [hhi'_eq]; subst hh1_eq
                        exact strideTape_extend_right (by omega) hstride1
                          (ht1'_bl (h1 + 1) (Or.inr (by omega)))
                    refine ⟨s + 4, by omega, lo, hi', hlo0, by omega, le_trans hloS hsp_mono, ?_, ?_,
                      by simp [DetTM.moveWork]; omega, by simp [DetTM.moveWork, hi'], ?_,
                      phys2, hstr2, by simpa [DetTM.moveWork] using hT4⟩
                    · simp only [hi']
                      by_cases hh1_lt : h1 + 1 ≤ hi
                      · rw [max_eq_left hh1_lt]; exact le_trans hhiS hsp_mono
                      · rw [max_eq_right (by omega)]
                        simpa [DetTM.moveWork] using hnext_sp.1
                    · intro j hj
                      by_cases hjs : j ≤ s
                      · exact le_trans (hsp_prev j hjs) (by omega)
                      · rcases (show j = s + 1 ∨ j = s + 2 ∨ j = s + 3 ∨ j = s + 4 by omega) with
                          rfl | rfl | rfl | rfl
                        · rw [hT1]; simp only [tspace]; omega
                        · rw [hT2]; simp only [tspace]; omega
                        · rw [hT3]; simp only [tspace]; omega
                        · rw [hT4]; simp only [tspace]; omega
                    · intro p hp
                      exact ht1'_bl p (by simp only [hi'] at hp; omega)
                | L =>
                    let phys1 := Function.update phys (2 * h1) nw1
                    let phys2 := Function.update phys1 (2 * (h1 - 1) + 1) .one
                    let lo' := min lo (h1 - 1)
                    have hT1 : T.run x (s + 1) = .running (.moveL q')
                        (DetTM.moveInput x.length ih0 inDir) (2 * h1 - 1) phys1
                        (DetTM.moveWork h2 d2) (Function.update t2 h2 nw2) := by
                      unfold TypedTM.run; rw [TypedTM.runFrom_add, TypedTM.runFrom, TypedTM.runFrom]
                      change T.step x (T.run x s) = _; rw [hTrun]
                      simp [TypedTM.step, T, cleanTape1Typed, heven, hδ, DetTM.moveWork, phys1]
                    have hT2 : T.run x (s + 2) = .running (.markR q')
                        (DetTM.moveInput x.length ih0 inDir) (2 * (h1 - 1)) phys1
                        (DetTM.moveWork h2 d2) (Function.update t2 h2 nw2) := by
                      rw [show s + 2 = (s + 1) + 1 from rfl]; unfold TypedTM.run
                      rw [TypedTM.runFrom_add, TypedTM.runFrom, TypedTM.runFrom]
                      change T.step x (T.run x (s + 1)) = _; rw [hT1]
                      simp [TypedTM.step, T, cleanTape1Typed, DetTM.moveInput, DetTM.moveWork]; omega
                    have hT3 : T.run x (s + 3) = .running (.markRBack q')
                        (DetTM.moveInput x.length ih0 inDir) (2 * (h1 - 1) + 1) phys1
                        (DetTM.moveWork h2 d2) (Function.update t2 h2 nw2) := by
                      rw [show s + 3 = (s + 2) + 1 from rfl]; unfold TypedTM.run
                      rw [TypedTM.runFrom_add, TypedTM.runFrom, TypedTM.runFrom]
                      change T.step x (T.run x (s + 2)) = _; rw [hT2]
                      simp [TypedTM.step, T, cleanTape1Typed, DetTM.moveInput, DetTM.moveWork]
                    have hT4 : T.run x (s + 4) = .running (.sim q')
                        (DetTM.moveInput x.length ih0 inDir) (2 * (h1 - 1)) phys2
                        (DetTM.moveWork h2 d2) (Function.update t2 h2 nw2) := by
                      rw [show s + 4 = (s + 3) + 1 from rfl]; unfold TypedTM.run
                      rw [TypedTM.runFrom_add, TypedTM.runFrom, TypedTM.runFrom]
                      change T.step x (T.run x (s + 3)) = _; rw [hT3]
                      simp [TypedTM.step, T, cleanTape1Typed, DetTM.moveInput, DetTM.moveWork, phys2]
                    have hstr2 : StrideTape lo' hi (Function.update t1 h1 nw1) phys2 := by
                      by_cases hh1_ge : lo ≤ h1 - 1
                      · have hlo'_eq : lo' = lo := min_eq_left hh1_ge
                        have hone : phys1 (2 * (h1 - 1) + 1) = .one :=
                          (hstride1.1 (h1 - 1) hh1_ge (by omega)).2
                        have hphys2_eq : phys2 = phys1 := by
                          funext p; by_cases hp : p = 2 * (h1 - 1) + 1
                          · subst hp; simp [phys2, hone]
                          · simp [phys2, hp]
                        rw [hlo'_eq, hphys2_eq]; exact hstride1
                      · have hh1_eq : h1 = lo := by omega
                        have hlo'_eq : lo' = lo - 1 := by simp [lo', hh1_eq]
                        rw [hlo'_eq]; subst hh1_eq
                        exact strideTape_extend_left (by omega) hstride1
                          (ht1'_bl (h1 - 1) (Or.inl (by omega)))
                    refine ⟨s + 4, by omega, lo', hi, by omega, h0hi, ?_, le_trans hhiS hsp_mono, ?_,
                      by simp [DetTM.moveWork, lo'], by simp [DetTM.moveWork]; omega, ?_,
                      phys2, hstr2, by simpa [DetTM.moveWork] using hT4⟩
                    · simp only [lo']
                      by_cases hh1_ge : lo ≤ h1 - 1
                      · rw [min_eq_left hh1_ge]; exact le_trans hloS hsp_mono
                      · rw [min_eq_right (by omega)]
                        simpa [DetTM.moveWork] using hnext_sp.1
                    · intro j hj
                      by_cases hjs : j ≤ s
                      · exact le_trans (hsp_prev j hjs) (by omega)
                      · rcases (show j = s + 1 ∨ j = s + 2 ∨ j = s + 3 ∨ j = s + 4 by omega) with
                          rfl | rfl | rfl | rfl
                        · rw [hT1]; simp only [tspace]; omega
                        · rw [hT2]; simp only [tspace]; omega
                        · rw [hT3]; simp only [tspace]; omega
                        · rw [hT4]; simp only [tspace]; omega
                    · intro p hp
                      exact ht1'_bl p (by simp only [lo'] at hp; omega)
  -- Apply Phase 1 at `t₀` where `M` has halted.
  rcases hsim t₀ (le_refl t₀) with ⟨s1, hs1, lo, hi, hlo0, h0hi, hloS, hhiS, hsp1, hmatch⟩
  cases hM_t0 : M.run x t₀ with
  | running _ _ _ _ _ _ => simp [hM_t0, DetTM.Config.isHalted] at ht₀_halt
  | halted out ih0 h10 t10 h20 t20 =>
      rw [hM_t0] at hmatch
      rcases hmatch with ⟨hlo_h1, h1_hi, phys, hstride, hTs1⟩
      have hh20_sp : h20.natAbs ≤ S := by
        have h := M.spaceAt_le_spaceUsed x (le_refl t₀)
        rw [hM_t0] at h; simp [DetTM.Config.spaceAt, DetTM.Config.h1, DetTM.Config.h2] at h; omega
      have hih0_le : ih0 ≤ t₀ := by
        have h := M.inHead_run_le_time x t₀; rw [hM_t0] at h; exact h
      have hih0_bd : ih0 ≤ x.length + 1 := by
        have h := M.inHead_run_le x t₀; rw [hM_t0] at h; exact h
      -- Phase 2: `findLeftCheck` walks from `2 * h10 + 1` down to `2 * (lo - 1) + 1`, then to `2 * lo`.
      have hfindLeft : ∀ (m : ℕ) (p : ℤ), p = lo + (m : ℤ) - 1 → p ≤ hi →
          T.runFrom x (.running (.findLeftCheck out) ih0 (2 * p + 1) phys h20 t20) (2 * m + 1) =
            .running (.eraseEven out) ih0 (2 * lo) phys h20 t20 ∧
          ∀ j ≤ 2 * m + 1,
            tspace (T.runFrom x (.running (.findLeftCheck out) ih0 (2 * p + 1) phys h20 t20) j) ≤
              2 * S + 4 := by
        intro m
        induction m with
        | zero =>
            intro p hp _
            have hp_eq : p = lo - 1 := by omega
            subst hp_eq
            have hbl : phys (2 * (lo - 1) + 1) = .blank := (hstride.2 (lo - 1) (Or.inl (by omega))).2
            have h1 : T.runFrom x (.running (.findLeftCheck out) ih0 (2 * (lo - 1) + 1) phys h20 t20) 1 =
                .running (.eraseEven out) ih0 (2 * lo) phys h20 t20 := by
              simp only [TypedTM.runFrom, TypedTM.step, T, cleanTape1Typed, hbl, DetTM.moveInput,
                DetTM.moveWork, update_self_eq]
              have hup : Function.update phys (2 * (lo - 1) + 1) .blank = phys := by
                rw [← hbl]; exact update_self_eq phys (2 * (lo - 1) + 1)
              rw [hup]
              congr 1; omega
            refine ⟨h1, fun j hj => ?_⟩
            rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
            · simp only [TypedTM.runFrom, tspace]; omega
            · rw [h1]; simp only [tspace]; omega
        | succ m ihm =>
            intro p hp hphi
            have hlo_p : lo ≤ p := by omega
            have hone : phys (2 * p + 1) = .one := (hstride.1 p hlo_p hphi).2
            have hst1 : T.step x (.running (.findLeftCheck out) ih0 (2 * p + 1) phys h20 t20) =
                .running (.findLeftStep out) ih0 (2 * p) phys h20 t20 := by
              simp only [TypedTM.step, T, cleanTape1Typed, hone, DetTM.moveInput, DetTM.moveWork]
              have hup1 : Function.update phys (2 * p + 1) .one = phys := by
                rw [← hone]; exact update_self_eq phys (2 * p + 1)
              rw [hup1, update_self_eq]; congr 1; omega
            have hst2 : T.step x (.running (.findLeftStep out) ih0 (2 * p) phys h20 t20) =
                .running (.findLeftCheck out) ih0 (2 * (p - 1) + 1) phys h20 t20 := by
              simp only [TypedTM.step, T, cleanTape1Typed, DetTM.moveInput, DetTM.moveWork,
                update_self_eq]
              congr 1; omega
            rcases ihm (p - 1) (by omega) (by omega) with ⟨hrest, hsp_rest⟩
            constructor
            · rw [show 2 * (m + 1) + 1 = 2 + (2 * m + 1) by omega, TypedTM.runFrom_add]
              have h2 : T.runFrom x (.running (.findLeftCheck out) ih0 (2 * p + 1) phys h20 t20) 2 =
                  .running (.findLeftCheck out) ih0 (2 * (p - 1) + 1) phys h20 t20 := by
                simp only [TypedTM.runFrom, hst1, hst2]
              rw [h2]; exact hrest
            · intro j hj
              rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | hj2
              · simp only [TypedTM.runFrom, tspace]; omega
              · simp only [TypedTM.runFrom, hst1, tspace]; omega
              · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj2
                rw [TypedTM.runFrom_add]
                have h2 : T.runFrom x (.running (.findLeftCheck out) ih0 (2 * p + 1) phys h20 t20) 2 =
                    .running (.findLeftCheck out) ih0 (2 * (p - 1) + 1) phys h20 t20 := by
                  simp only [TypedTM.runFrom, hst1, hst2]
                rw [h2]; exact hsp_rest r (by omega)
      -- Phase 3: `eraseEven`/`eraseOdd` erases `[lo, hi]` from `2 * lo` up to `2 * (hi + 1) + 1`.
      have herase : ∀ (m : ℕ) (p : ℤ) (cur : ℤ → WorkSym),
          p = hi + 1 - (m : ℤ) → lo ≤ p →
          (∀ q : ℤ, p ≤ q → q ≤ hi → cur (2 * q + 1) = .one) →
          (∀ q : ℤ, (q < p ∨ hi < q) → cur (2 * q) = .blank ∧ cur (2 * q + 1) = .blank) →
          T.runFrom x (.running (.eraseEven out) ih0 (2 * p) cur h20 t20) (2 * m + 2) =
            .running (.rewindIn out) ih0 (2 * (hi + 1) + 1) (fun _ => .blank) h20 t20 ∧
          ∀ j ≤ 2 * m + 2,
            tspace (T.runFrom x (.running (.eraseEven out) ih0 (2 * p) cur h20 t20) j) ≤
              2 * S + 4 := by
        intro m
        induction m with
        | zero =>
            intro p cur hp _ _ hcur_bl
            have hp_eq : p = hi + 1 := by omega
            subst hp_eq
            have hbl_all : cur = fun _ => .blank := by
              funext z
              rcases Int.even_or_odd z with ⟨k, rfl⟩ | ⟨k, rfl⟩
              · rw [show k + k = 2 * k by omega]
                exact (hcur_bl k (by omega)).1
              · exact (hcur_bl k (by omega)).2
            have hst1 : T.step x (.running (.eraseEven out) ih0 (2 * (hi + 1)) cur h20 t20) =
                .running (.eraseOdd out) ih0 (2 * (hi + 1) + 1) (fun _ => .blank) h20 t20 := by
              rw [hbl_all]
              simp [TypedTM.step, T, cleanTape1Typed, DetTM.moveInput, DetTM.moveWork]
            have hst2 : T.step x (.running (.eraseOdd out) ih0 (2 * (hi + 1) + 1)
                (fun _ => .blank) h20 t20) =
                .running (.rewindIn out) ih0 (2 * (hi + 1) + 1) (fun _ => .blank) h20 t20 := by
              simp [TypedTM.step, T, cleanTape1Typed, DetTM.moveInput, DetTM.moveWork]
            refine ⟨by simp [TypedTM.runFrom, hst1, hst2], fun j hj => ?_⟩
            rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
            · simp only [TypedTM.runFrom, tspace]; omega
            · simp only [TypedTM.runFrom, hst1, tspace]; omega
            · simp only [TypedTM.runFrom, hst1, hst2, tspace]; omega
        | succ m ihm =>
            intro p cur hp hlo_p hcur_one hcur_bl
            have hphi : p ≤ hi := by omega
            have hone : cur (2 * p + 1) = .one := hcur_one p (le_refl p) hphi
            let cur1 := Function.update cur (2 * p) .blank
            let cur2 := Function.update cur1 (2 * p + 1) .blank
            have hone1 : cur1 (2 * p + 1) = .one := by
              have hne : 2 * p + 1 ≠ 2 * p := by omega
              simp [cur1, hne, hone]
            have hst1 : T.step x (.running (.eraseEven out) ih0 (2 * p) cur h20 t20) =
                .running (.eraseOdd out) ih0 (2 * p + 1) cur1 h20 t20 := by
              simp [TypedTM.step, T, cleanTape1Typed, DetTM.moveInput, DetTM.moveWork, cur1]
            have hst2 : T.step x (.running (.eraseOdd out) ih0 (2 * p + 1) cur1 h20 t20) =
                .running (.eraseEven out) ih0 (2 * (p + 1)) cur2 h20 t20 := by
              simp only [TypedTM.step, T, cleanTape1Typed, hone1, DetTM.moveInput, DetTM.moveWork,
                update_self_eq]
              congr 1; omega
            have hcur2_one : ∀ q : ℤ, p + 1 ≤ q → q ≤ hi → cur2 (2 * q + 1) = .one := by
              intro q hq1 hq2
              have hne1 : 2 * q + 1 ≠ 2 * p + 1 := by omega
              have hne2 : 2 * q + 1 ≠ 2 * p := by omega
              simp [cur2, cur1, Function.update, hne1, hne2, hcur_one q (by omega) hq2]
            have hcur2_bl : ∀ q : ℤ, (q < p + 1 ∨ hi < q) →
                cur2 (2 * q) = .blank ∧ cur2 (2 * q + 1) = .blank := by
              intro q hq
              by_cases hqp : q = p
              · subst hqp
                have hne : 2 * q ≠ 2 * q + 1 := by omega
                simp [cur2, cur1, Function.update, hne]
              · have hne1 : 2 * q ≠ 2 * p + 1 := by omega
                have hne2 : 2 * q ≠ 2 * p := by omega
                have hne3 : 2 * q + 1 ≠ 2 * p + 1 := by omega
                have hne4 : 2 * q + 1 ≠ 2 * p := by omega
                have hq' : q < p ∨ hi < q := by omega
                simp [cur2, cur1, Function.update, hne1, hne2, hne3, hne4,
                  (hcur_bl q hq').1, (hcur_bl q hq').2]
            rcases ihm (p + 1) cur2 (by omega) (by omega) hcur2_one hcur2_bl with ⟨hrest, hsp_rest⟩
            constructor
            · rw [show 2 * (m + 1) + 2 = 2 + (2 * m + 2) by omega, TypedTM.runFrom_add]
              have h2 : T.runFrom x (.running (.eraseEven out) ih0 (2 * p) cur h20 t20) 2 =
                  .running (.eraseEven out) ih0 (2 * (p + 1)) cur2 h20 t20 := by
                simp only [TypedTM.runFrom, hst1, hst2]
              rw [h2]; exact hrest
            · intro j hj
              rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | hj2
              · simp only [TypedTM.runFrom, tspace]; omega
              · simp only [TypedTM.runFrom, hst1, tspace]; omega
              · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj2
                rw [TypedTM.runFrom_add]
                have h2 : T.runFrom x (.running (.eraseEven out) ih0 (2 * p) cur h20 t20) 2 =
                    .running (.eraseEven out) ih0 (2 * (p + 1)) cur2 h20 t20 := by
                  simp only [TypedTM.runFrom, hst1, hst2]
                rw [h2]; exact hsp_rest r (by omega)
      -- Phase 4: `rewindIn` walks input head from `ih0` down to `0` and halts.
      have hrewind : ∀ (ih : ℕ),
          T.runFrom x (.running (.rewindIn out) ih (2 * (hi + 1) + 1) (fun _ => .blank) h20 t20)
            (ih + 1) =
            .halted out 0 (2 * (hi + 1) + 1) (fun _ => .blank) h20 t20 ∧
          ∀ j ≤ ih + 1,
            tspace (T.runFrom x (.running (.rewindIn out) ih (2 * (hi + 1) + 1)
              (fun _ => .blank) h20 t20) j) ≤ 2 * S + 4 := by
        intro ih
        induction ih with
        | zero =>
            have h1 : T.step x (.running (.rewindIn out) 0 (2 * (hi + 1) + 1)
                (fun _ => .blank) h20 t20) =
                .halted out 0 (2 * (hi + 1) + 1) (fun _ => .blank) h20 t20 := by
              simp [TypedTM.step, T, cleanTape1Typed, DetTM.readInput]
            refine ⟨by simp [TypedTM.runFrom, h1], fun j hj => ?_⟩
            rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
            · simp only [TypedTM.runFrom, tspace]; omega
            · simp only [TypedTM.runFrom, h1, tspace]; omega
        | succ ih ih_ind =>
            have hne : DetTM.readInput x (ih + 1) ≠ .leftEnd := by
              simp only [DetTM.readInput]
              cases x[ih]? with
              | none => decide
              | some b => cases b <;> decide
            have hst : T.step x (.running (.rewindIn out) (ih + 1) (2 * (hi + 1) + 1)
                (fun _ => .blank) h20 t20) =
                .running (.rewindIn out) ih (2 * (hi + 1) + 1) (fun _ => .blank) h20 t20 := by
              simp only [TypedTM.step, T, cleanTape1Typed]
              cases hri : DetTM.readInput x (ih + 1) with
              | leftEnd => exact absurd hri hne
              | bit0 | bit1 | rightEnd =>
                  simp [DetTM.moveInput, DetTM.moveWork]
            rcases ih_ind with ⟨hrest, hsp_rest⟩
            constructor
            · rw [show ih + 1 + 1 = 1 + (ih + 1) by omega, TypedTM.runFrom_add]
              simp only [TypedTM.runFrom, hst]
              exact hrest
            · intro j hj
              cases j with
              | zero => simp only [TypedTM.runFrom, tspace]; omega
              | succ j =>
                  simp only [TypedTM.runFrom, hst]
                  exact hsp_rest j (by omega)
      -- Stitch Phases 1–4 together.
      set m1 : ℕ := (h10 - lo + 1).toNat
      set m2 : ℕ := (hi + 1 - lo).toNat
      have hm1_eq : h10 = lo + (m1 : ℤ) - 1 := by omega
      have hm2_eq : lo = hi + 1 - (m2 : ℤ) := by omega
      have hm1_le : m1 ≤ 2 * S + 1 := by omega
      have hm2_le : m2 ≤ 2 * S + 1 := by omega
      have hS_le_t0 : S ≤ t₀ := M.spaceUsed_le_time x t₀
      rcases hfindLeft m1 h10 hm1_eq h1_hi with ⟨hP2, hsp2⟩
      rcases herase m2 lo phys hm2_eq (le_refl lo)
        (fun q hq1 hq2 => (hstride.1 q hq1 hq2).2) hstride.2 with ⟨hP3, hsp3⟩
      rcases hrewind ih0 with ⟨hP4, hsp4⟩
      set t' : ℕ := s1 + (2 * m1 + 1) + (2 * m2 + 2) + (ih0 + 1)
      have ht'_le : t' ≤ 14 * t + 20 := by omega
      have hT_final : T.run x t' =
          .halted out 0 (2 * (hi + 1) + 1) (fun _ => .blank) h20 t20 := by
        unfold TypedTM.run
        simp only [t']
        rw [TypedTM.runFrom_add T x T.initConfig (s1 + (2 * m1 + 1) + (2 * m2 + 2)) (ih0 + 1),
          TypedTM.runFrom_add T x T.initConfig (s1 + (2 * m1 + 1)) (2 * m2 + 2),
          TypedTM.runFrom_add T x T.initConfig s1 (2 * m1 + 1)]
        change T.runFrom x (T.runFrom x (T.runFrom x (T.run x s1) (2 * m1 + 1)) (2 * m2 + 2))
          (ih0 + 1) = _
        rw [hTs1, hP2, hP3, hP4]
      have hsp_all : ∀ j ≤ t', tspace (T.run x j) ≤ 2 * S + 4 := by
        intro j hj
        by_cases hj1 : j ≤ s1
        · exact le_trans (hsp1 j hj1) (by omega)
        · obtain ⟨r1, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le hj1)
          have hrun1 : T.run x (s1 + r1) = T.runFrom x (T.run x s1) r1 := by
            unfold TypedTM.run; rw [TypedTM.runFrom_add]
          rw [hrun1, hTs1]
          by_cases hr1 : r1 ≤ 2 * m1 + 1
          · exact hsp2 r1 hr1
          · obtain ⟨r2, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le hr1)
            rw [TypedTM.runFrom_add, hP2]
            by_cases hr2 : r2 ≤ 2 * m2 + 2
            · exact hsp3 r2 hr2
            · obtain ⟨r3, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le hr2)
              rw [TypedTM.runFrom_add, hP3]
              exact hsp4 r3 (by omega)
      refine ⟨t', ht'_le, out, 2 * (hi + 1) + 1, ?_, ?_⟩
      · change T.toDetTM.run x t' = _
        rw [TypedTM.toDetTM_run, hT_final, hrun_eq, hM_t0]
        rfl
      · have hsp_det : ∀ m ≤ t', (cleanTape1AndRewindInput M).spaceUsed x m ≤ 2 * S + 4 := by
          intro m hm
          induction m with
          | zero =>
              simp only [DetTM.spaceUsed, DetTM.spaceUsedFrom]
              have h0 := hsp_all 0 (Nat.zero_le _)
              change (T.toDetTM.run x 0).spaceAt ≤ _
              rw [TypedTM.toDetTM_run]
              cases hc0 : T.run x 0 <;> rw [hc0] at h0 <;> exact h0
          | succ m ihm =>
              simp only [DetTM.spaceUsed, DetTM.spaceUsedFrom]
              refine max_le (ihm (Nat.le_of_succ_le hm)) ?_
              have hm' := hsp_all (m + 1) hm
              change (T.toDetTM.run x (m + 1)).spaceAt ≤ _
              rw [TypedTM.toDetTM_run]
              cases hcm : T.run x (m + 1) <;> rw [hcm] at hm' <;> exact hm'
        exact le_trans (hsp_det t' (le_refl t')) (by omega)

/-! ### Section 3: Configuration-Count Halting Lemma & Complexity Inclusion Chain -/

/-- Exact finite configuration space of a 2-work-tape `DetTM` with `Q` states running on input
of length `n` within work space `S`. -/
abbrev BoundedConfig (Q n S : ℕ) : Type :=
  Fin Q × Fin (n + 2) ×
    (Fin (2 * S + 1) × (Fin (2 * S + 1) → WorkSym)) ×
    (Fin (2 * S + 1) × (Fin (2 * S + 1) → WorkSym))

/-- Exact cardinality of `BoundedConfig Q n S`:
`Q * (n + 2) * ((2 * S + 1) * 4 ^ (2 * S + 1)) ^ 2`. -/
theorem card_boundedConfig (Q n S : ℕ) :
    Fintype.card (BoundedConfig Q n S) =
      Q * (n + 2) * ((2 * S + 1) * 4 ^ (2 * S + 1)) ^ 2 := by
  simp only [BoundedConfig, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, card_workSym]
  ring

/-- Exact finite configuration space of a single-work-tape (`Tape2Passive`) `DetTM` with `Q`
states running on input of length `n` within work space `S`. -/
abbrev SingleTapeBoundedConfig (Q n S : ℕ) : Type :=
  Fin Q × Fin (n + 2) × Fin (2 * S + 1) × (Fin (2 * S + 1) → WorkSym)

/-- Exact cardinality of `SingleTapeBoundedConfig Q n S`:
`Q * (n + 2) * (2 * S + 1) * 4 ^ (2 * S + 1)`. -/
theorem card_singleTapeBoundedConfig (Q n S : ℕ) :
    Fintype.card (SingleTapeBoundedConfig Q n S) =
      Q * (n + 2) * (2 * S + 1) * 4 ^ (2 * S + 1) := by
  simp only [SingleTapeBoundedConfig, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
    card_workSym]
  ring

/-- **Configuration-Count Halting Lemma (`space_bounded_halts_or_loops`)**:
Any `DetTM` `M` with `Q = M.numStates` states and work-alphabet size `4` running on input `x` of
length `n` that stays within work space `S` for `B = Q * (n + 2) * ((2 * S + 1) * 4 ^ (2 * S + 1)) ^ 2`
steps without halting repeats a configuration and loops forever (never halts).
Equivalently, if `M` halts on `x` using at most `S` work-tape space, its first halting step is
strictly bounded by `B + 1` (in fact `≤ B`). -/
theorem space_bounded_halts_or_loops (M : DetTM) (x : List Bool) (S : ℕ)
    (hsp : M.spaceUsed x (M.numStates * (x.length + 2) * ((2 * S + 1) * 4 ^ (2 * S + 1)) ^ 2) ≤ S)
    (hnot : (M.run x (M.numStates * (x.length + 2) * ((2 * S + 1) * 4 ^ (2 * S + 1)) ^ 2)).isHalted = false) :
    ∀ t : ℕ, (M.run x t).isHalted = false := by
  set B : ℕ := M.numStates * (x.length + 2) * ((2 * S + 1) * 4 ^ (2 * S + 1)) ^ 2
  have hnot_le : ∀ k ≤ B, (M.run x k).isHalted = false := by
    intro k hk
    by_contra hne
    have ht : (M.run x k).isHalted = true := by cases h : (M.run x k).isHalted <;> simp_all
    have hB := M.run_isHalted_mono x hk ht
    rw [hB] at hnot
    exact Bool.noConfusion (hnot.symm.trans ht)
  -- Snapshot each running configuration `k : Fin (B + 1)` into `BoundedConfig M.numStates x.length S`.
  let snap : Fin (B + 1) → BoundedConfig M.numStates x.length S := fun k =>
    match hc : M.run x k.val with
    | .halted _ _ _ _ _ _ =>
        -- Unreachable since `k.val ≤ B` and `M` has not halted by step `B`.
        False.elim (by have h := hnot_le k.val (Nat.le_of_lt_succ k.isLt); rw [hc] at h; simp [DetTM.Config.isHalted] at h)
    | .running q ih h1 t1 h2 t2 =>
        have hih : ih < x.length + 2 := by
          have h := M.inHead_run_le x k.val; rw [hc] at h; exact Nat.lt_succ_of_le h
        have hsp_k : max h1.natAbs h2.natAbs ≤ S := by
          have h := le_trans (M.spaceAt_le_spaceUsed x (Nat.le_of_lt_succ k.isLt)) hsp
          rw [hc] at h; exact h
        (q, ⟨ih, hih⟩,
          (⟨(h1 + (S : ℤ)).toNat, by omega⟩, fun j => t1 ((j.val : ℤ) - (S : ℤ))),
          (⟨(h2 + (S : ℤ)).toNat, by omega⟩, fun j => t2 ((j.val : ℤ) - (S : ℤ))))
  have hcard : Fintype.card (BoundedConfig M.numStates x.length S) < Fintype.card (Fin (B + 1)) := by
    rw [card_boundedConfig, Fintype.card_fin]; omega
  obtain ⟨k₁, k₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt snap hcard
  -- Order `i < j ≤ B` with `snap i = snap j`.
  obtain ⟨i, j, hij, hjB, hsnap_eq⟩ :
      ∃ (i j : ℕ) (_ : i < j) (_ : j ≤ B), snap ⟨i, by omega⟩ = snap ⟨j, by omega⟩ := by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨k₁.val, k₂.val, hlt, Nat.le_of_lt_succ k₂.isLt, heq⟩
    · exact ⟨k₂.val, k₁.val, hgt, Nat.le_of_lt_succ k₁.isLt, heq.symm⟩
  -- Deduce exact configuration equality `M.run x i = M.run x j`.
  have hcfg_eq : M.run x i = M.run x j := by
    have hni := hnot_le i (by omega)
    have hnj := hnot_le j hjB
    cases hci : M.run x i with
    | halted _ _ _ _ _ _ => rw [hci] at hni; simp [DetTM.Config.isHalted] at hni
    | running qi ihi h1i t1i h2i t2i =>
      cases hcj : M.run x j with
      | halted _ _ _ _ _ _ => rw [hcj] at hnj; simp [DetTM.Config.isHalted] at hnj
      | running qj ihj h1j t1j h2j t2j =>
          have hsp_i : max h1i.natAbs h2i.natAbs ≤ S := by
            have h := le_trans (M.spaceAt_le_spaceUsed x (show i ≤ B by omega)) hsp
            rw [hci] at h; exact h
          have hsp_j : max h1j.natAbs h2j.natAbs ≤ S := by
            have h := le_trans (M.spaceAt_le_spaceUsed x hjB) hsp
            rw [hcj] at h; exact h
          simp only [snap] at hsnap_eq
          split at hsnap_eq
          · simp_all
          · split at hsnap_eq
            · simp_all
            · rename_i qi' ihi' h1i' t1i' h2i' t2i' hci' qj' ihj' h1j' t1j' h2j' t2j' hcj'
              rw [hci] at hci'; injection hci' with hq1 hih1 hh11 ht11 hh21 ht21
              subst hq1 hih1 hh11 ht11 hh21 ht21
              rw [hcj] at hcj'; injection hcj' with hq2 hih2 hh12 ht12 hh22 ht22
              subst hq2 hih2 hh12 ht12 hh22 ht22
              simp only [Prod.mk.injEq, Fin.mk.injEq] at hsnap_eq
              rcases hsnap_eq with ⟨rfl, rfl, ⟨hh1e, ht1e⟩, ⟨hh2e, ht2e⟩⟩
              have hh1 : h1i = h1j := by omega
              have hh2 : h2i = h2j := by omega
              subst hh1 hh2
              congr 1
              · funext p
                by_cases hp : p.natAbs ≤ S
                · have hidx : (p + (S : ℤ)).toNat < 2 * S + 1 := by omega
                  have hfun := congrFun ht1e ⟨(p + (S : ℤ)).toNat, hidx⟩
                  have hp_eq : (((p + (S : ℤ)).toNat : ℤ) - (S : ℤ)) = p := by omega
                  dsimp only at hfun
                  rwa [hp_eq] at hfun
                · have hbl_i := (M.tape_blank_outside_space x i p
                    (lt_of_le_of_lt (le_trans (M.spaceUsed_mono x (by omega)) hsp) (by omega))).1
                  have hbl_j := (M.tape_blank_outside_space x j p
                    (lt_of_le_of_lt (le_trans (M.spaceUsed_mono x hjB) hsp) (by omega))).1
                  rw [hci] at hbl_i; rw [hcj] at hbl_j
                  exact hbl_i.trans hbl_j.symm
              · funext p
                by_cases hp : p.natAbs ≤ S
                · have hidx : (p + (S : ℤ)).toNat < 2 * S + 1 := by omega
                  have hfun := congrFun ht2e ⟨(p + (S : ℤ)).toNat, hidx⟩
                  have hp_eq : (((p + (S : ℤ)).toNat : ℤ) - (S : ℤ)) = p := by omega
                  dsimp only at hfun
                  rwa [hp_eq] at hfun
                · have hbl_i := (M.tape_blank_outside_space x i p
                    (lt_of_le_of_lt (le_trans (M.spaceUsed_mono x (by omega)) hsp) (by omega))).2
                  have hbl_j := (M.tape_blank_outside_space x j p
                    (lt_of_le_of_lt (le_trans (M.spaceUsed_mono x hjB) hsp) (by omega))).2
                  rw [hci] at hbl_i; rw [hcj] at hbl_j
                  exact hbl_i.trans hbl_j.symm
  -- Periodicity: `M.run x (i + m) = M.run x (i + m % (j - i))` for all `m`.
  set d : ℕ := j - i
  have hd : 0 < d := by omega
  have hperiod : ∀ m : ℕ, M.run x (i + m) = M.run x (i + m % d) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ihm =>
        by_cases hm : m < d
        · rw [Nat.mod_eq_of_lt hm]
        · have hge : d ≤ m := Nat.le_of_not_lt hm
          have hstep : M.run x (i + m) = M.run x (i + (m - d)) := by
            have h1 : i + m = j + (m - d) := by omega
            rw [h1]
            unfold DetTM.run
            rw [DetTM.runFrom_add, DetTM.runFrom_add]
            change M.runFrom x (M.run x j) (m - d) = M.runFrom x (M.run x i) (m - d)
            rw [hcfg_eq]
          rw [hstep, ihm (m - d) (by omega)]
          congr 2
          have hmod : m % d = (m - d) % d := by
            conv_lhs => rw [show m = (m - d) + d by omega]
            rw [Nat.add_mod_right]
          exact hmod.symm
  intro t
  by_cases ht : t ≤ B
  · exact hnot_le t ht
  · have hge : i ≤ t := by omega
    rw [show t = i + (t - i) by omega, hperiod (t - i)]
    have hlt : i + (t - i) % d < j := by
      have := Nat.mod_lt (t - i) hd; omega
    exact hnot_le _ (by omega)

/-- Single-work-tape (`Tape2Passive`) exact form of the Configuration-Count Halting Lemma:
exact bound `Q * (n + 2) * (2 * S + 1) * 4 ^ (2 * S + 1)`. -/
theorem space_bounded_halts_or_loops_single_work_tape (M : DetTM) (hP : M.Tape2Passive)
    (x : List Bool) (S : ℕ)
    (hsp : M.spaceUsed x (M.numStates * (x.length + 2) * (2 * S + 1) * 4 ^ (2 * S + 1)) ≤ S)
    (hnot : (M.run x (M.numStates * (x.length + 2) * (2 * S + 1) * 4 ^ (2 * S + 1))).isHalted = false) :
    ∀ t : ℕ, (M.run x t).isHalted = false := by
  set B : ℕ := M.numStates * (x.length + 2) * (2 * S + 1) * 4 ^ (2 * S + 1)
  have hnot_le : ∀ k ≤ B, (M.run x k).isHalted = false := by
    intro k hk
    by_contra hne
    have ht : (M.run x k).isHalted = true := by cases h : (M.run x k).isHalted <;> simp_all
    have hB := M.run_isHalted_mono x hk ht
    rw [hB] at hnot
    exact Bool.noConfusion (hnot.symm.trans ht)
  let snap : Fin (B + 1) → SingleTapeBoundedConfig M.numStates x.length S := fun k =>
    match hc : M.run x k.val with
    | .halted _ _ _ _ _ _ =>
        False.elim (by have h := hnot_le k.val (Nat.le_of_lt_succ k.isLt); rw [hc] at h; simp [DetTM.Config.isHalted] at h)
    | .running q ih h1 t1 _ _ =>
        have hih : ih < x.length + 2 := by
          have h := M.inHead_run_le x k.val; rw [hc] at h; exact Nat.lt_succ_of_le h
        have hsp_k : h1.natAbs ≤ S := by
          have h := le_trans (M.spaceAt_le_spaceUsed x (Nat.le_of_lt_succ k.isLt)) hsp
          rw [hc] at h; simp [DetTM.Config.spaceAt, DetTM.Config.h1, DetTM.Config.h2] at h; omega
        (q, ⟨ih, hih⟩, ⟨(h1 + (S : ℤ)).toNat, by omega⟩, fun j => t1 ((j.val : ℤ) - (S : ℤ)))
  have hcard : Fintype.card (SingleTapeBoundedConfig M.numStates x.length S) <
      Fintype.card (Fin (B + 1)) := by
    rw [card_singleTapeBoundedConfig, Fintype.card_fin]; omega
  obtain ⟨k₁, k₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt snap hcard
  obtain ⟨i, j, hij, hjB, hsnap_eq⟩ :
      ∃ (i j : ℕ) (_ : i < j) (_ : j ≤ B), snap ⟨i, by omega⟩ = snap ⟨j, by omega⟩ := by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨k₁.val, k₂.val, hlt, Nat.le_of_lt_succ k₂.isLt, heq⟩
    · exact ⟨k₂.val, k₁.val, hgt, Nat.le_of_lt_succ k₁.isLt, heq.symm⟩
  have hcfg_eq : M.run x i = M.run x j := by
    have hni := hnot_le i (by omega)
    have hnj := hnot_le j hjB
    have hp2i := DetTM.runFrom_tape2Passive hP x M.initConfig i
    have hp2j := DetTM.runFrom_tape2Passive hP x M.initConfig j
    cases hci : M.run x i with
    | halted _ _ _ _ _ _ => rw [hci] at hni; simp [DetTM.Config.isHalted] at hni
    | running qi ihi h1i t1i h2i t2i =>
      cases hcj : M.run x j with
      | halted _ _ _ _ _ _ => rw [hcj] at hnj; simp [DetTM.Config.isHalted] at hnj
      | running qj ihj h1j t1j h2j t2j =>
          change (M.run x i).h2 = 0 ∧ (M.run x i).t2 = fun _ => .blank at hp2i
          change (M.run x j).h2 = 0 ∧ (M.run x j).t2 = fun _ => .blank at hp2j
          rw [hci] at hp2i; rw [hcj] at hp2j
          rcases hp2i with ⟨rfl, rfl⟩; rcases hp2j with ⟨rfl, rfl⟩
          have hsp_i : h1i.natAbs ≤ S := by
            have h := le_trans (M.spaceAt_le_spaceUsed x (show i ≤ B by omega)) hsp
            rw [hci] at h; simp [DetTM.Config.spaceAt, DetTM.Config.h1] at h; exact h.1
          have hsp_j : h1j.natAbs ≤ S := by
            have h := le_trans (M.spaceAt_le_spaceUsed x hjB) hsp
            rw [hcj] at h; simp [DetTM.Config.spaceAt, DetTM.Config.h1] at h; exact h.1
          simp only [snap] at hsnap_eq
          split at hsnap_eq
          · simp_all
          · split at hsnap_eq
            · simp_all
            · rename_i qi' ihi' h1i' t1i' h2i' t2i' hci' qj' ihj' h1j' t1j' h2j' t2j' hcj'
              rw [hci] at hci'; injection hci' with hq1 hih1 hh11 ht11 hh21 ht21
              subst hq1 hih1 hh11 ht11 hh21 ht21
              rw [hcj] at hcj'; injection hcj' with hq2 hih2 hh12 ht12 hh22 ht22
              subst hq2 hih2 hh12 ht12 hh22 ht22
              simp only [Prod.mk.injEq, Fin.mk.injEq] at hsnap_eq
              rcases hsnap_eq with ⟨rfl, rfl, hh1e, ht1e⟩
              have hh1 : h1i = h1j := by omega
              subst hh1
              congr 1
              funext p
              by_cases hp : p.natAbs ≤ S
              · have hidx : (p + (S : ℤ)).toNat < 2 * S + 1 := by omega
                have hfun := congrFun ht1e ⟨(p + (S : ℤ)).toNat, hidx⟩
                have hp_eq : (((p + (S : ℤ)).toNat : ℤ) - (S : ℤ)) = p := by omega
                dsimp only at hfun
                rwa [hp_eq] at hfun
              · have hbl_i := (M.tape_blank_outside_space x i p
                  (lt_of_le_of_lt (le_trans (M.spaceUsed_mono x (by omega)) hsp) (by omega))).1
                have hbl_j := (M.tape_blank_outside_space x j p
                  (lt_of_le_of_lt (le_trans (M.spaceUsed_mono x hjB) hsp) (by omega))).1
                rw [hci] at hbl_i; rw [hcj] at hbl_j
                exact hbl_i.trans hbl_j.symm
  set d : ℕ := j - i
  have hd : 0 < d := by omega
  have hperiod : ∀ m : ℕ, M.run x (i + m) = M.run x (i + m % d) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ihm =>
        by_cases hm : m < d
        · rw [Nat.mod_eq_of_lt hm]
        · have hge : d ≤ m := Nat.le_of_not_lt hm
          have hstep : M.run x (i + m) = M.run x (i + (m - d)) := by
            have h1 : i + m = j + (m - d) := by omega
            rw [h1]
            unfold DetTM.run
            rw [DetTM.runFrom_add, DetTM.runFrom_add]
            change M.runFrom x (M.run x j) (m - d) = M.runFrom x (M.run x i) (m - d)
            rw [hcfg_eq]
          rw [hstep, ihm (m - d) (by omega)]
          congr 2
          have hmod : m % d = (m - d) % d := by
            conv_lhs => rw [show m = (m - d) + d by omega]
            rw [Nat.add_mod_right]
          exact hmod.symm
  intro t
  by_cases ht : t ≤ B
  · exact hnot_le t ht
  · rw [show t = i + (t - i) by omega, hperiod (t - i)]
    have hlt : i + (t - i) % d < j := by have := Nat.mod_lt (t - i) hd; omega
    exact hnot_le _ (by omega)

/-- Contrapositive form of `space_bounded_halts_or_loops`: if `M` halts at step `t` using space
at most `S`, then `M` already halts within `Q * (n + 2) * ((2 * S + 1) * 4 ^ (2 * S + 1)) ^ 2`
steps. -/
theorem halts_within_config_bound (M : DetTM) (x : List Bool) {t S : ℕ} {out : Bool}
    (hh : M.haltsWithIn x t out) (hsp : M.spaceUsed x t ≤ S) :
    M.haltsWithIn x (M.numStates * (x.length + 2) * ((2 * S + 1) * 4 ^ (2 * S + 1)) ^ 2) out := by
  set B : ℕ := M.numStates * (x.length + 2) * ((2 * S + 1) * 4 ^ (2 * S + 1)) ^ 2
  by_cases hle : t ≤ B
  · exact DetTM.haltsWithIn_mono hh hle
  · have hlt : B < t := Nat.lt_of_not_le hle
    have hspB : M.spaceUsed x B ≤ S := le_trans (M.spaceUsed_mono x (Nat.le_of_lt hlt)) hsp
    cases hB : (M.run x B).isHalted with
    | false =>
        have hnever := space_bounded_halts_or_loops M x S hspB hB t
        cases hrt : M.run x t with
        | running _ _ _ _ _ _ => unfold DetTM.haltsWithIn at hh; rw [hrt] at hh; simp [DetTM.Config.output?] at hh
        | halted _ _ _ _ _ _ => rw [hrt] at hnever; simp [DetTM.Config.isHalted] at hnever
    | true =>
        cases hrB : M.run x B with
        | running _ _ _ _ _ _ => rw [hrB] at hB; simp [DetTM.Config.isHalted] at hB
        | halted oB _ _ _ _ _ =>
            have hmono := DetTM.haltsWithIn_mono (show M.haltsWithIn x B oB by
              unfold DetTM.haltsWithIn; rw [hrB]; rfl) (Nat.le_of_lt hlt)
            have ho : oB = out := DetTM.haltsWith_unique ⟨t, hmono⟩ ⟨t, hh⟩
            subst ho
            unfold DetTM.haltsWithIn; rw [hrB]; rfl

/-- Elementary power-of-2 bound on the configuration count. -/
lemma config_bound_le_pow2 (Q n S : ℕ) :
    Q * (n + 2) * ((2 * S + 1) * 4 ^ (2 * S + 1)) ^ 2 ≤
      2 ^ (Q + Nat.log 2 n + 12 * S + 8) := by
  have hQ : Q ≤ 2 ^ Q := Nat.le_of_lt (Nat.lt_two_pow_self)
  have hn : n + 2 ≤ 2 ^ (Nat.log 2 n + 2) := by
    by_cases h0 : n = 0
    · subst h0; simp
    · have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by omega) n
      have h1 : 1 ≤ 2 ^ (Nat.log 2 n + 1) := Nat.one_le_two_pow
      rw [pow_succ]; omega
  have hS1 : 2 * S + 1 ≤ 2 ^ (2 * S + 1) := Nat.le_of_lt Nat.lt_two_pow_self
  have hS2 : ((2 * S + 1) * 4 ^ (2 * S + 1)) ^ 2 ≤ 2 ^ (12 * S + 6) := by
    have h4 : 4 ^ (2 * S + 1) = 2 ^ (4 * S + 2) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      congr 1; omega
    calc ((2 * S + 1) * 4 ^ (2 * S + 1)) ^ 2
        ≤ (2 ^ (2 * S + 1) * 2 ^ (4 * S + 2)) ^ 2 := by
          rw [h4]; exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hS1) 2
      _ = (2 ^ (6 * S + 3)) ^ 2 := by rw [← pow_add]; congr 2; omega
      _ = 2 ^ (12 * S + 6) := by rw [← pow_mul]; congr 1; omega
  calc Q * (n + 2) * ((2 * S + 1) * 4 ^ (2 * S + 1)) ^ 2
      ≤ 2 ^ Q * 2 ^ (Nat.log 2 n + 2) * 2 ^ (12 * S + 6) := by
        exact Nat.mul_le_mul (Nat.mul_le_mul hQ hn) hS2
    _ = 2 ^ (Q + Nat.log 2 n + 12 * S + 8) := by
        rw [← pow_add, ← pow_add]; congr 1; omega

/-- **`DSPACE s ⊆ DTIME(2^{O(s + log n)})`**: every space-`s(n)` language is decidable in
exponential time `2^{c · (s(n) + log₂ n + 1)}`. -/
theorem dspace_subset_dtime_exp {s : ℕ → ℕ} {L : BinLang} (hL : L ∈ DSPACE s) :
    ∃ c : ℕ, L ∈ DTIME (fun n => 2 ^ (c * (s n + Nat.log 2 n + 1))) := by
  rcases hL with ⟨M, c0, hM⟩
  let C : ℕ := M.numStates + 12 * c0 + 12
  refine ⟨C, M, 1, fun x => ?_⟩
  rcases hM x with ⟨t, out, hrun, hsp, hiff⟩
  have hB := halts_within_config_bound M x hrun hsp
  have hle1 := config_bound_le_pow2 M.numStates x.length (c0 * s x.length + c0)
  have hexp : M.numStates + Nat.log 2 x.length + 12 * (c0 * s x.length + c0) + 8 ≤
      C * (s x.length + Nat.log 2 x.length + 1) := by
    simp only [C]; nlinarith
  have hle2 : 2 ^ (M.numStates + Nat.log 2 x.length + 12 * (c0 * s x.length + c0) + 8) ≤
      1 * 2 ^ (C * (s x.length + Nat.log 2 x.length + 1)) + 1 := by
    have hpow := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hexp
    omega
  exact ⟨out, DetTM.haltsWithIn_mono hB (le_trans hle1 hle2), hiff⟩

/-- `L_TM ⊆ P_TM`. -/
theorem L_subset_P : L_TM ⊆ P_TM := by
  intro L hL
  obtain ⟨c, hDT⟩ := dspace_subset_dtime_exp hL
  refine Set.mem_iUnion.mpr ⟨2 * c, ?_⟩
  refine DTIME_mono ?_ hDT
  refine ⟨2 ^ (2 * c), 1, fun n hn => ?_⟩
  have hlog : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h1 : 2 ^ (c * (Nat.log 2 n + 1 + Nat.log 2 n + 1)) =
      2 ^ (2 * c) * (2 ^ Nat.log 2 n) ^ (2 * c) := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  rw [h1]
  have h2 : (2 ^ Nat.log 2 n) ^ (2 * c) ≤ n ^ (2 * c) := Nat.pow_le_pow_left hlog (2 * c)
  have h3 := Nat.mul_le_mul_left (2 ^ (2 * c)) h2
  exact le_trans h3 (Nat.le_add_right _ _)

/-- `P_TM ⊆ PSPACE_TM`. -/
theorem P_subset_PSPACE : P_TM ⊆ PSPACE_TM := by
  intro L hL
  rcases Set.mem_iUnion.mp hL with ⟨k, hk⟩
  exact Set.mem_iUnion.mpr ⟨k, dtime_subset_dspace _ hk⟩

/-- `PSPACE_TM ⊆ EXP_TM`. -/
theorem PSPACE_subset_EXP : PSPACE_TM ⊆ EXP_TM := by
  intro L hL
  rcases Set.mem_iUnion.mp hL with ⟨k, hk⟩
  obtain ⟨c, hDT⟩ := dspace_subset_dtime_exp hk
  refine Set.mem_iUnion.mpr ⟨k + 2, ?_⟩
  refine DTIME_mono ?_ hDT
  refine ⟨1, 3 * c + 2, fun n hn => ?_⟩
  have hlog : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
  have hnk : 1 ≤ n ^ k := Nat.one_le_pow k n (by omega)
  have hn_le : n ≤ n ^ (k + 1) := by
    rw [pow_succ]; exact Nat.le_mul_of_pos_left n hnk
  have hnk_le : n ^ k ≤ n ^ (k + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
  have h1_le : 1 ≤ n ^ (k + 1) := Nat.one_le_pow (k + 1) n (by omega)
  have hexp : c * (n ^ k + Nat.log 2 n + 1) ≤ n ^ (k + 2) := by
    calc c * (n ^ k + Nat.log 2 n + 1)
        ≤ c * (n ^ (k + 1) + n ^ (k + 1) + n ^ (k + 1)) := by
          exact Nat.mul_le_mul_left c (by omega)
      _ = (3 * c) * n ^ (k + 1) := by ring
      _ ≤ n * n ^ (k + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = n ^ (k + 2) := by rw [pow_succ]; ring
  have hpow := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hexp
  omega

/-- `EXP_TM ⊆ EXPSPACE_TM`. -/
theorem EXP_subset_EXPSPACE : EXP_TM ⊆ EXPSPACE_TM := by
  intro L hL
  rcases Set.mem_iUnion.mp hL with ⟨k, hk⟩
  exact Set.mem_iUnion.mpr ⟨k, dtime_subset_dspace _ hk⟩

/-- Full classical deterministic complexity inclusion chain:
`L_TM ⊆ P_TM ⊆ PSPACE_TM ⊆ EXP_TM ⊆ EXPSPACE_TM`. -/
theorem complexity_chain :
    L_TM ⊆ P_TM ∧ P_TM ⊆ PSPACE_TM ∧ PSPACE_TM ⊆ EXP_TM ∧ EXP_TM ⊆ EXPSPACE_TM :=
  ⟨L_subset_P, P_subset_PSPACE, PSPACE_subset_EXP, EXP_subset_EXPSPACE⟩

/-! ### Section 4: Concrete Time- and Space-Constructible Functions (`n + 1`, `n^m`, `2^n`) -/

lemma readInput_ne_rightEnd {x : List Bool} {i : ℕ} (hi : i < x.length) :
    DetTM.readInput x (i + 1) ≠ .rightEnd := by
  simp only [DetTM.readInput]
  have hget : x[i]? = some x[i] := List.getElem?_eq_getElem hi
  rw [hget]
  cases x[i] <;> decide

lemma readInput_ne_leftEnd_succ (x : List Bool) (i : ℕ) :
    DetTM.readInput x (i + 1) ≠ .leftEnd := by
  simp only [DetTM.readInput]
  cases x[i]? with
  | none => decide
  | some b => cases b <;> decide

lemma readInput_at_end (x : List Bool) :
    DetTM.readInput x (x.length + 1) = .rightEnd := by
  simp [DetTM.readInput]

/-- Concrete `TypedTM` computing `1^{n + 1}` on Work Tape 2 in `n + 2` steps. -/
def linearSuccTyped : TypedTM Bool where
  q₀ := false
  δ q a w1 _ :=
    match q with
    | false => .step true .R w1 .S .one .R
    | true =>
        match a with
        | .rightEnd => .halt true
        | _ => .step true .R w1 .S .one .R

/-- `f(n) = n + 1` is concretely time-constructible. -/
theorem isTimeConstructible_linear_succ : IsTimeConstructible (fun n => n + 1) := by
  refine ⟨linearSuccTyped.toDetTM, 2, fun x => ?_⟩
  let T := linearSuccTyped
  have hloop : ∀ (rem : ℕ) (pos : ℕ) (t2 : ℤ → WorkSym),
      pos + rem = x.length + 1 → 1 ≤ pos →
      (∀ i : ℤ, t2 i = if 0 ≤ i ∧ i < (pos : ℤ) then .one else .blank) →
      ∃ out ih' h1' t1' t2',
        T.runFrom x (.running true pos 0 (fun _ => .blank) (pos : ℤ) t2) (rem + 1) =
          .halted out ih' h1' t1' ((x.length + 1 : ℕ) : ℤ) t2' ∧
        ∀ i : ℤ, t2' i = if 0 ≤ i ∧ i < ((x.length + 1 : ℕ) : ℤ) then .one else .blank := by
    intro rem
    induction rem with
    | zero =>
        intro pos t2 hsum _ ht2
        have hpos : pos = x.length + 1 := by omega
        subst hpos
        refine ⟨true, x.length + 1, 0, fun _ => .blank, t2, ?_, ht2⟩
        simp [TypedTM.runFrom, TypedTM.step, T, linearSuccTyped, readInput_at_end]
    | succ rem ih_rem =>
        intro pos t2 hsum hpos1 ht2
        have hne : DetTM.readInput x pos ≠ .rightEnd := by
          rw [show pos = (pos - 1) + 1 by omega]; exact readInput_ne_rightEnd (by omega)
        let t2' := Function.update t2 (pos : ℤ) .one
        have ht2' : ∀ i : ℤ, t2' i = if 0 ≤ i ∧ i < ((pos + 1 : ℕ) : ℤ) then .one else .blank := by
          intro i
          by_cases hi : i = (pos : ℤ)
          · subst hi; simp [t2']
          · simp only [t2', Function.update, hi, ht2]
            have hiff : (0 ≤ i ∧ i < (pos : ℤ)) ↔ (0 ≤ i ∧ i < ((pos + 1 : ℕ) : ℤ)) := by omega
            simp [hiff]
        have hstep : T.step x (.running true pos 0 (fun _ => .blank) (pos : ℤ) t2) =
            .running true (pos + 1) 0 (fun _ => .blank) ((pos + 1 : ℕ) : ℤ) t2' := by
          simp only [TypedTM.step, T, linearSuccTyped]
          cases hri : DetTM.readInput x pos with
          | rightEnd => exact absurd hri hne
          | leftEnd | bit0 | bit1 =>
              simp only [DetTM.moveInput, DetTM.moveWork]
              have hmin : min (pos + 1) (x.length + 1) = pos + 1 := by omega
              rw [hmin]
              congr 1
              exact update_self_eq _ _
        rcases ih_rem (pos + 1) t2' (by omega) (by omega) ht2' with ⟨out, ih', h1', t1', t2f, hrun, ht2f⟩
        refine ⟨out, ih', h1', t1', t2f, ?_, ht2f⟩
        rw [show rem + 1 + 1 = 1 + (rem + 1) by omega, TypedTM.runFrom_add]
        simp only [TypedTM.runFrom, hstep]
        exact hrun
  have hstep0 : T.step x T.initConfig =
      .running true 1 0 (fun _ => .blank) (1 : ℤ)
        (Function.update (fun _ : ℤ => WorkSym.blank) 0 .one) := by
    simp [TypedTM.step, TypedTM.initConfig, T, linearSuccTyped, DetTM.moveInput, DetTM.moveWork]
  have ht2_init : ∀ i : ℤ,
      Function.update (fun _ : ℤ => WorkSym.blank) 0 .one i =
        if 0 ≤ i ∧ i < (1 : ℤ) then .one else .blank := by
    intro i
    by_cases hi : i = 0
    · subst hi; simp [Function.update]
    · have hneg : ¬ (0 ≤ i ∧ i < (1 : ℤ)) := by omega
      simp [Function.update, hi, hneg]
  rcases hloop x.length 1 (Function.update (fun _ : ℤ => WorkSym.blank) 0 .one)
    (by omega) (le_refl 1) ht2_init with ⟨out, ih', h1', t1', t2f, hrun, ht2f⟩
  have htot : T.run x (x.length + 2) = .halted out ih' h1' t1' ((x.length + 1 : ℕ) : ℤ) t2f := by
    unfold TypedTM.run
    rw [show x.length + 2 = 1 + (x.length + 1) by omega, TypedTM.runFrom_add]
    simp only [TypedTM.runFrom, hstep0]
    exact hrun
  refine ⟨x.length + 2, by dsimp only; omega, ?_, ?_⟩
  · rw [TypedTM.toDetTM_run, htot]; rfl
  · rw [TypedTM.toDetTM_run, htot]; exact ⟨rfl, ht2f⟩

/-- `f(n) = n + 1` is concretely space-constructible. -/
theorem isSpaceConstructible_linear_succ : IsSpaceConstructible (fun n => n + 1) :=
  isTimeConstructible_linear_succ.isSpaceConstructible

/-- Concrete `TypedTM` computing `1^n` on Work Tape 2 in `n + 2` steps. -/
def linearTyped : TypedTM Bool where
  q₀ := false
  δ q a w1 w2 :=
    match q with
    | false => .step true .R w1 .S w2 .S
    | true =>
        match a with
        | .rightEnd => .halt true
        | _ => .step true .R w1 .S .one .R

lemma isTimeConstructible_id : IsTimeConstructible (fun n => n) := by
  refine ⟨linearTyped.toDetTM, 2, fun x => ?_⟩
  let T := linearTyped
  have hloop : ∀ (rem : ℕ) (pos : ℕ) (t2 : ℤ → WorkSym),
      pos + rem = x.length + 1 → 1 ≤ pos →
      (∀ i : ℤ, t2 i = if 0 ≤ i ∧ i < ((pos - 1 : ℕ) : ℤ) then .one else .blank) →
      ∃ out ih' h1' t1' t2',
        T.runFrom x (.running true pos 0 (fun _ => .blank) ((pos - 1 : ℕ) : ℤ) t2) (rem + 1) =
          .halted out ih' h1' t1' (x.length : ℤ) t2' ∧
        ∀ i : ℤ, t2' i = if 0 ≤ i ∧ i < (x.length : ℤ) then .one else .blank := by
    intro rem
    induction rem with
    | zero =>
        intro pos t2 hsum _ ht2
        have hpos : pos = x.length + 1 := by omega
        subst hpos
        refine ⟨true, x.length + 1, 0, fun _ => .blank, t2, ?_, by simpa using ht2⟩
        simp [TypedTM.runFrom, TypedTM.step, T, linearTyped, readInput_at_end]
    | succ rem ih_rem =>
        intro pos t2 hsum hpos1 ht2
        have hne : DetTM.readInput x pos ≠ .rightEnd := by
          rw [show pos = (pos - 1) + 1 by omega]; exact readInput_ne_rightEnd (by omega)
        let t2' := Function.update t2 ((pos - 1 : ℕ) : ℤ) .one
        have ht2' : ∀ i : ℤ, t2' i = if 0 ≤ i ∧ i < (pos : ℤ) then .one else .blank := by
          intro i
          by_cases hi : i = ((pos - 1 : ℕ) : ℤ)
          · subst hi; have hlt' : ((pos - 1 : ℕ) : ℤ) < (pos : ℤ) := by omega
            simp [t2', hlt']
          · simp only [t2', Function.update, hi, ht2]
            have hiff : (0 ≤ i ∧ i < ((pos - 1 : ℕ) : ℤ)) ↔ (0 ≤ i ∧ i < (pos : ℤ)) := by omega
            simp [hiff]
        have hstep : T.step x (.running true pos 0 (fun _ => .blank) ((pos - 1 : ℕ) : ℤ) t2) =
            .running true (pos + 1) 0 (fun _ => .blank) (((pos + 1) - 1 : ℕ) : ℤ) t2' := by
          simp only [TypedTM.step, T, linearTyped]
          cases hri : DetTM.readInput x pos with
          | rightEnd => exact absurd hri hne
          | leftEnd | bit0 | bit1 =>
              simp only [DetTM.moveInput, DetTM.moveWork]
              have hmin : min (pos + 1) (x.length + 1) = pos + 1 := by omega
              rw [hmin]
              congr 1
              · exact update_self_eq _ _
              · omega
        rcases ih_rem (pos + 1) t2' (by omega) (by omega) (by simpa using ht2') with
          ⟨out, ih', h1', t1', t2f, hrun, ht2f⟩
        refine ⟨out, ih', h1', t1', t2f, ?_, ht2f⟩
        rw [show rem + 1 + 1 = 1 + (rem + 1) by omega, TypedTM.runFrom_add]
        simp only [TypedTM.runFrom, hstep]
        exact hrun
  have hstep0 : T.step x T.initConfig =
      .running true 1 0 (fun _ => .blank) 0 (fun _ => .blank) := by
    simp [TypedTM.step, TypedTM.initConfig, T, linearTyped, DetTM.moveInput, DetTM.moveWork]
  rcases hloop x.length 1 (fun _ => .blank) (by omega) (le_refl 1) (by intro i; simp) with
    ⟨out, ih', h1', t1', t2f, hrun, ht2f⟩
  have htot : T.run x (x.length + 2) = .halted out ih' h1' t1' (x.length : ℤ) t2f := by
    unfold TypedTM.run
    rw [show x.length + 2 = 1 + (x.length + 1) by omega, TypedTM.runFrom_add]
    simp only [TypedTM.runFrom, hstep0]
    exact hrun
  refine ⟨x.length + 2, by dsimp only; omega, ?_, ?_⟩
  · rw [TypedTM.toDetTM_run, htot]; rfl
  · rw [TypedTM.toDetTM_run, htot]; exact ⟨rfl, ht2f⟩

/-- State type for the concrete `DetTM` computing `1^{n^(k + 1)}` in `O(n^(k + 1))` steps
for `k ≥ 1`, using a `k`-digit base-`n` unary-block counter on Work Tape 1. -/
inductive PowState (k : ℕ) : Type
  | checkEmpty0
  | checkEmpty1
  | initBlock (j : Fin k)
  | initRewindIn (j : Fin k)
  | rewindT1
  | innerSweep
  | innerRewindIn
  | incScan (j : Fin k)
  | incCheckCarry (j : Fin k)
  | incResetBlock (j : Fin k)
  | incSkipToNext (j : Fin k)
  deriving DecidableEq

/-- Explicit equivalence witnessing `Fintype (PowState k)`. -/
def PowState.equivSum (k : ℕ) :
    PowState k ≃ Fin 5 ⊕ (Fin 6 × Fin k) where
  toFun
    | .checkEmpty0 => .inl 0
    | .checkEmpty1 => .inl 1
    | .rewindT1 => .inl 2
    | .innerSweep => .inl 3
    | .innerRewindIn => .inl 4
    | .initBlock j => .inr (0, j)
    | .initRewindIn j => .inr (1, j)
    | .incScan j => .inr (2, j)
    | .incCheckCarry j => .inr (3, j)
    | .incResetBlock j => .inr (4, j)
    | .incSkipToNext j => .inr (5, j)
  invFun
    | .inl ⟨0, _⟩ => .checkEmpty0
    | .inl ⟨1, _⟩ => .checkEmpty1
    | .inl ⟨2, _⟩ => .rewindT1
    | .inl ⟨3, _⟩ => .innerSweep
    | .inl ⟨4, _⟩ => .innerRewindIn
    | .inr (⟨0, _⟩, j) => .initBlock j
    | .inr (⟨1, _⟩, j) => .initRewindIn j
    | .inr (⟨2, _⟩, j) => .incScan j
    | .inr (⟨3, _⟩, j) => .incCheckCarry j
    | .inr (⟨4, _⟩, j) => .incResetBlock j
    | .inr (⟨5, _⟩, j) => .incSkipToNext j
  left_inv s := by cases s <;> rfl
  right_inv s := by
    rcases s with i | ⟨i, j⟩
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl

instance (k : ℕ) : Fintype (PowState k) :=
  Fintype.ofEquiv _ (PowState.equivSum k).symm

/-- Concrete `TypedTM` computing `1^{n^(k + 1)}` on Work Tape 2 in `O(n^(k + 1))` steps
for any `k ≥ 1`. -/
def powTyped (k : ℕ) (hk : 0 < k) : TypedTM (PowState k) where
  q₀ := .checkEmpty0
  δ q a w1 w2 :=
    match q with
    | .checkEmpty0 => .step .checkEmpty1 .R w1 .S w2 .S
    | .checkEmpty1 =>
        match a with
        | .rightEnd => .halt true
        | _ => .step (.initBlock ⟨0, hk⟩) .S w1 .S w2 .S
    | .initBlock j =>
        match a with
        | .rightEnd => .step (.initRewindIn j) .L .sep .R w2 .S
        | _ => .step (.initBlock j) .R .zero .R w2 .S
    | .initRewindIn j =>
        match a with
        | .leftEnd =>
            if h : j.val + 1 < k then
              .step (.initBlock ⟨j.val + 1, h⟩) .R w1 .S w2 .S
            else
              .step .rewindT1 .R w1 .L w2 .S
        | _ => .step (.initRewindIn j) .L w1 .S w2 .S
    | .rewindT1 =>
        match w1 with
        | .blank => .step .innerSweep .S w1 .R w2 .S
        | _ => .step .rewindT1 .S w1 .L w2 .S
    | .innerSweep =>
        match a with
        | .rightEnd => .step .innerRewindIn .L w1 .S w2 .S
        | _ => .step .innerSweep .R w1 .S .one .R
    | .innerRewindIn =>
        match a with
        | .leftEnd => .step (.incScan ⟨0, hk⟩) .R w1 .S w2 .S
        | _ => .step .innerRewindIn .L w1 .S w2 .S
    | .incScan j =>
        match w1 with
        | .one => .step (.incScan j) .S .one .R w2 .S
        | _ => .step (.incCheckCarry j) .S .one .R w2 .S
    | .incCheckCarry j =>
        match w1 with
        | .sep => .step (.incResetBlock j) .S .sep .L w2 .S
        | _ => .step .rewindT1 .S w1 .L w2 .S
    | .incResetBlock j =>
        match w1 with
        | .one => .step (.incResetBlock j) .S .zero .L w2 .S
        | _ => .step (.incSkipToNext j) .S w1 .R w2 .S
    | .incSkipToNext j =>
        match w1 with
        | .sep =>
            if h : j.val + 1 < k then
              .step (.incScan ⟨j.val + 1, h⟩) .S .sep .R w2 .S
            else
              .halt true
        | _ => .step (.incSkipToNext j) .S w1 .R w2 .S

/-- Canonical Work Tape 1 content encoding a `k`-digit base-`n` counter `d : Fin k → ℕ`:
block `j` at `[j * (n + 1), j * (n + 1) + n]` holds `d j` ones, `n - d j` zeros, and `sep`. -/
def counterCell (k n : ℕ) (d : Fin k → ℕ) (p : ℤ) : WorkSym :=
  if 0 ≤ p ∧ p < ((k * (n + 1) : ℕ) : ℤ) then
    let idx := p.toNat / (n + 1)
    let off := p.toNat % (n + 1)
    if off = n then .sep
    else if h : idx < k then
      if off < d ⟨idx, h⟩ then .one else .zero
    else .blank
  else .blank

/-- Value represented by a `k`-digit base-`n` counter `d`. -/
def counterVal (k n : ℕ) (d : Fin k → ℕ) : ℕ :=
  ∑ j : Fin k, d j * n ^ j.val

private lemma counterVal_lt {k n : ℕ} {d : Fin k → ℕ} (hd : ∀ j, d j < n) :
    counterVal k n d < n ^ k := by
  induction k with
  | zero => simp [counterVal]
  | succ k ih =>
      unfold counterVal
      rw [Fin.sum_univ_castSucc]
      have hrest : ∑ j : Fin k, d j.castSucc * n ^ j.val < n ^ k :=
        ih (fun j => hd j.castSucc)
      have hlast : d (Fin.last k) < n := hd (Fin.last k)
      have hmul : (d (Fin.last k) + 1) * n ^ k ≤ n * n ^ k :=
        Nat.mul_le_mul_right (n ^ k) hlast
      rw [pow_succ']
      simp only [Fin.val_castSucc, Fin.val_last]
      nlinarith

private lemma counterCell_in_block {k n j off : ℕ} {d : Fin k → ℕ} (hj : j < k) (hoff : off < n) :
    counterCell k n d ((j * (n + 1) + off : ℕ) : ℤ) =
      if off < d ⟨j, hj⟩ then .one else .zero := by
  have hlt : j * (n + 1) + off < k * (n + 1) := by
    have : (j + 1) * (n + 1) ≤ k * (n + 1) := Nat.mul_le_mul_right (n + 1) hj
    nlinarith
  have hdiv : ((j * (n + 1) + off : ℕ) : ℤ).toNat / (n + 1) = j := by
    rw [Int.toNat_natCast, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hmod : ((j * (n + 1) + off : ℕ) : ℤ).toNat % (n + 1) = off := by
    rw [Int.toNat_natCast, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  unfold counterCell
  rw [if_pos (by omega)]
  simp only [hdiv, hmod, show off ≠ n by omega, ↓reduceIte, hj, ↓reduceDIte]

private lemma counterCell_sep {k n j : ℕ} {d : Fin k → ℕ} (hj : j < k) :
    counterCell k n d ((j * (n + 1) + n : ℕ) : ℤ) = .sep := by
  have hlt : j * (n + 1) + n < k * (n + 1) := by
    have : (j + 1) * (n + 1) ≤ k * (n + 1) := Nat.mul_le_mul_right (n + 1) hj
    nlinarith
  have hmod : ((j * (n + 1) + n : ℕ) : ℤ).toNat % (n + 1) = n := by
    rw [Int.toNat_natCast, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  unfold counterCell
  rw [if_pos (by omega)]
  dsimp only
  rw [if_pos hmod]

private lemma counterCell_ne_blank {k n : ℕ} {d : Fin k → ℕ} {p : ℤ}
    (hp1 : 0 ≤ p) (hp2 : p < ((k * (n + 1) : ℕ) : ℤ)) :
    counterCell k n d p ≠ .blank := by
  unfold counterCell
  rw [if_pos ⟨hp1, hp2⟩]
  dsimp only
  have hdiv : p.toNat / (n + 1) < k := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
  split_ifs <;> decide

private lemma counterCell_neg {k n : ℕ} {d : Fin k → ℕ} {p : ℤ} (hp : p < 0) :
    counterCell k n d p = .blank := by
  unfold counterCell; rw [if_neg (by omega)]

private lemma counterCell_inc_digit {k n j : ℕ} {d : Fin k → ℕ} (hj : j < k) (hdj : d ⟨j, hj⟩ < n) :
    Function.update (counterCell k n d) ((j * (n + 1) + d ⟨j, hj⟩ : ℕ) : ℤ) .one =
      counterCell k n (Function.update d ⟨j, hj⟩ (d ⟨j, hj⟩ + 1)) := by
  funext p
  by_cases hp : p = ((j * (n + 1) + d ⟨j, hj⟩ : ℕ) : ℤ)
  · subst hp
    rw [Function.update_self, counterCell_in_block hj hdj]
    simp
  · rw [Function.update_of_ne hp]
    unfold counterCell
    dsimp only
    by_cases hbd : 0 ≤ p ∧ p < ((k * (n + 1) : ℕ) : ℤ)
    · rw [if_pos hbd, if_pos hbd]
      by_cases hmod : p.toNat % (n + 1) = n
      · rw [if_pos hmod, if_pos hmod]
      · rw [if_neg hmod, if_neg hmod]
        by_cases hdiv : p.toNat / (n + 1) < k
        · rw [dif_pos hdiv, dif_pos hdiv]
          by_cases heq : (⟨p.toNat / (n + 1), hdiv⟩ : Fin k) = ⟨j, hj⟩
          · have hq : p.toNat / (n + 1) = j := congrArg Fin.val heq
            have hr : p.toNat % (n + 1) ≠ d ⟨j, hj⟩ := by
              intro hreq
              have hdm := Nat.div_add_mod p.toNat (n + 1)
              rw [hq, hreq, Nat.mul_comm (n + 1) j] at hdm
              apply hp; omega
            rw [heq, Function.update_self]
            have hiff : (p.toNat % (n + 1) < d ⟨j, hj⟩) ↔ (p.toNat % (n + 1) < d ⟨j, hj⟩ + 1) := by omega
            rw [if_congr hiff rfl rfl]
          · rw [Function.update_of_ne heq]
        · rw [dif_neg hdiv, dif_neg hdiv]
    · rw [if_neg hbd, if_neg hbd]

private lemma counterCell_reset_digit {k n j : ℕ} {d : Fin k → ℕ} (hj : j < k) :
    (fun p : ℤ => if ((j * (n + 1) : ℕ) : ℤ) ≤ p ∧ p < ((j * (n + 1) + n : ℕ) : ℤ) then .zero
      else counterCell k n d p) =
      counterCell k n (Function.update d ⟨j, hj⟩ 0) := by
  funext p
  by_cases hblk : ((j * (n + 1) : ℕ) : ℤ) ≤ p ∧ p < ((j * (n + 1) + n : ℕ) : ℤ)
  · rw [if_pos hblk]
    set off : ℕ := (p - ((j * (n + 1) : ℕ) : ℤ)).toNat
    have hp_eq : p = ((j * (n + 1) + off : ℕ) : ℤ) := by omega
    rw [hp_eq, counterCell_in_block hj (by omega)]
    simp
  · rw [if_neg hblk]
    unfold counterCell
    dsimp only
    by_cases hbd : 0 ≤ p ∧ p < ((k * (n + 1) : ℕ) : ℤ)
    · rw [if_pos hbd, if_pos hbd]
      by_cases hmod : p.toNat % (n + 1) = n
      · rw [if_pos hmod, if_pos hmod]
      · rw [if_neg hmod, if_neg hmod]
        by_cases hdiv : p.toNat / (n + 1) < k
        · rw [dif_pos hdiv, dif_pos hdiv]
          have hne : (⟨p.toNat / (n + 1), hdiv⟩ : Fin k) ≠ ⟨j, hj⟩ := by
            intro heq
            have hq : p.toNat / (n + 1) = j := congrArg Fin.val heq
            have hdm := Nat.div_add_mod p.toNat (n + 1)
            have hrm : p.toNat % (n + 1) < n + 1 := Nat.mod_lt _ (by omega)
            rw [hq, Nat.mul_comm (n + 1) j] at hdm
            exact hblk ⟨by omega, by omega⟩
          rw [Function.update_of_ne hne]
        · rw [dif_neg hdiv, dif_neg hdiv]
    · rw [if_neg hbd, if_neg hbd]

private lemma powTyped_rewindT1 {k : ℕ} (hk : 0 < k) (x : List Bool) (steps : ℕ) (p : ℤ)
    (t1 t2 : ℤ → WorkSym) (h2 : ℤ) (hp : p = (steps : ℤ) - 1)
    (hne : ∀ z : ℤ, 0 ≤ z → z ≤ p → t1 z ≠ .blank) (hbl : t1 (-1) = .blank) :
    (powTyped k hk).runFrom x (.running .rewindT1 1 p t1 h2 t2) (steps + 1) =
      .running .innerSweep 1 0 t1 h2 t2 := by
  induction steps generalizing p with
  | zero =>
      have hp_eq : p = -1 := by omega
      subst hp_eq
      simp [TypedTM.runFrom, TypedTM.step, powTyped, hbl, DetTM.moveInput, DetTM.moveWork]
  | succ steps ihs =>
      have hnep : t1 p ≠ .blank := hne p (by omega) (le_refl p)
      have hst : (powTyped k hk).step x (.running .rewindT1 1 p t1 h2 t2) =
          .running .rewindT1 1 (p - 1) t1 h2 t2 := by
        simp only [TypedTM.step, powTyped]
        cases hw : t1 p with
        | blank => exact absurd hw hnep
        | zero | one | sep =>
            simp only [DetTM.moveInput, DetTM.moveWork]
            rw [← hw, update_self_eq, update_self_eq]
      rw [show steps + 1 + 1 = 1 + (steps + 1) by omega, TypedTM.runFrom_add]
      simp only [TypedTM.runFrom, hst]
      exact ihs (p - 1) (by omega) (fun z hz1 hz2 => hne z hz1 (by omega))

private lemma powTyped_innerRewindIn {k : ℕ} (hk : 0 < k) (x : List Bool) (pos : ℕ)
    (t1 t2 : ℤ → WorkSym) (h2 : ℤ) :
    (powTyped k hk).runFrom x (.running .innerRewindIn pos 0 t1 h2 t2) (pos + 1) =
      .running (.incScan ⟨0, hk⟩) (min 1 (x.length + 1)) 0 t1 h2 t2 := by
  induction pos with
  | zero =>
      simp [TypedTM.runFrom, TypedTM.step, powTyped, DetTM.readInput, DetTM.moveInput, DetTM.moveWork]
  | succ pos ihp =>
      have hne := readInput_ne_leftEnd_succ x pos
      have hst : (powTyped k hk).step x (.running .innerRewindIn (pos + 1) 0 t1 h2 t2) =
          .running .innerRewindIn pos 0 t1 h2 t2 := by
        simp only [TypedTM.step, powTyped]
        cases hri : DetTM.readInput x (pos + 1) with
        | leftEnd => exact absurd hri hne
        | bit0 | bit1 | rightEnd => simp [DetTM.moveInput, DetTM.moveWork]
      rw [show pos + 1 + 1 = 1 + (pos + 1) by omega, TypedTM.runFrom_add]
      simp only [TypedTM.runFrom, hst]
      exact ihp

private lemma powTyped_innerSweep {k : ℕ} (hk : 0 < k) (x : List Bool) (hn : 1 ≤ x.length)
    (t1 t2 : ℤ → WorkSym) (cur : ℕ)
    (ht2 : ∀ i : ℤ, t2 i = if 0 ≤ i ∧ i < (cur : ℤ) then .one else .blank) :
    ∃ t2',
      (powTyped k hk).runFrom x (.running .innerSweep 1 0 t1 (cur : ℤ) t2) (2 * x.length + 2) =
        .running (.incScan ⟨0, hk⟩) 1 0 t1 ((cur + x.length : ℕ) : ℤ) t2' ∧
      ∀ i : ℤ, t2' i = if 0 ≤ i ∧ i < ((cur + x.length : ℕ) : ℤ) then .one else .blank := by
  have hsweep : ∀ (rem pos : ℕ) (t2c : ℤ → WorkSym) (c : ℕ),
      pos + rem = x.length + 1 → 1 ≤ pos → c + rem = cur + x.length →
      (∀ i : ℤ, t2c i = if 0 ≤ i ∧ i < (c : ℤ) then .one else .blank) →
      ∃ t2',
        (powTyped k hk).runFrom x (.running .innerSweep pos 0 t1 (c : ℤ) t2c) (rem + 1) =
          .running .innerRewindIn x.length 0 t1 ((cur + x.length : ℕ) : ℤ) t2' ∧
        ∀ i : ℤ, t2' i = if 0 ≤ i ∧ i < ((cur + x.length : ℕ) : ℤ) then .one else .blank := by
    intro rem
    induction rem with
    | zero =>
        intro pos t2c c hsum _ hc ht2c
        have hpos : pos = x.length + 1 := by omega
        have hceq : c = cur + x.length := by omega
        subst hpos hceq
        refine ⟨t2c, ?_, ht2c⟩
        simp [TypedTM.runFrom, TypedTM.step, powTyped, readInput_at_end,
          DetTM.moveInput, DetTM.moveWork]
    | succ rem ihr =>
        intro pos t2c c hsum hpos1 hc ht2c
        have hne : DetTM.readInput x pos ≠ .rightEnd := by
          rw [show pos = (pos - 1) + 1 by omega]; exact readInput_ne_rightEnd (by omega)
        let t2c' := Function.update t2c (c : ℤ) .one
        have ht2c' : ∀ i : ℤ, t2c' i = if 0 ≤ i ∧ i < ((c + 1 : ℕ) : ℤ) then .one else .blank := by
          intro i
          by_cases hi : i = (c : ℤ)
          · subst hi; simp [t2c']
          · simp only [t2c', Function.update, hi, ht2c]
            have hiff : (0 ≤ i ∧ i < (c : ℤ)) ↔ (0 ≤ i ∧ i < ((c + 1 : ℕ) : ℤ)) := by omega
            simp [hiff]
        have hst : (powTyped k hk).step x (.running .innerSweep pos 0 t1 (c : ℤ) t2c) =
            .running .innerSweep (pos + 1) 0 t1 ((c + 1 : ℕ) : ℤ) t2c' := by
          simp only [TypedTM.step, powTyped]
          cases hri : DetTM.readInput x pos with
          | rightEnd => exact absurd hri hne
          | leftEnd | bit0 | bit1 =>
              simp only [DetTM.moveInput, DetTM.moveWork]
              have hmin : min (pos + 1) (x.length + 1) = pos + 1 := by omega
              rw [hmin]
              congr 1
              exact update_self_eq _ _
        rcases ihr (pos + 1) t2c' (c + 1) (by omega) (by omega) (by omega) ht2c' with
          ⟨t2', hrun, ht2'⟩
        refine ⟨t2', ?_, ht2'⟩
        rw [show rem + 1 + 1 = 1 + (rem + 1) by omega, TypedTM.runFrom_add]
        simp only [TypedTM.runFrom, hst]
        exact hrun
  rcases hsweep x.length 1 t2 cur (by omega) (le_refl 1) (by omega) ht2 with ⟨t2', hsw, ht2'⟩
  refine ⟨t2', ?_, ht2'⟩
  rw [show 2 * x.length + 2 = (x.length + 1) + (x.length + 1) by omega, TypedTM.runFrom_add, hsw]
  have hmin : min 1 (x.length + 1) = 1 := by omega
  simpa [hmin] using powTyped_innerRewindIn hk x x.length t1 t2' ((cur + x.length : ℕ) : ℤ)

private lemma powTyped_init {k : ℕ} (hk : 0 < k) (x : List Bool) (hn : 1 ≤ x.length) :
    ∃ s ≤ 4 * k * x.length + 4 * k + 4,
      (powTyped k hk).run x s =
        .running .innerSweep 1 0 (counterCell k x.length (fun _ => 0)) 0 (fun _ => .blank) := by
  set n := x.length
  let T := powTyped k hk
  let prefTape : ℕ → ℤ → WorkSym := fun len p =>
    if 0 ≤ p ∧ p < (len : ℤ) then
      if p.toNat % (n + 1) = n then .sep else .zero
    else .blank
  have hblocks : ∀ (j : ℕ), j ≤ k →
      ∃ s ≤ 2 + j * (2 * n + 3),
        if hlt : j < k then
          T.run x s = .running (.initBlock ⟨j, hlt⟩) 1 ((j * (n + 1) : ℕ) : ℤ)
            (prefTape (j * (n + 1))) 0 (fun _ => .blank)
        else
          T.run x s = .running .rewindT1 1 (((k * (n + 1) : ℕ) : ℤ) - 1)
            (prefTape (k * (n + 1))) 0 (fun _ => .blank) := by
    intro j
    induction j with
    | zero =>
        intro _
        have hst1 : T.step x T.initConfig =
            .running .checkEmpty1 1 0 (fun _ => .blank) 0 (fun _ => .blank) := by
          simp [TypedTM.step, TypedTM.initConfig, T, powTyped, DetTM.moveInput, DetTM.moveWork]
        have hne : DetTM.readInput x 1 ≠ .rightEnd := readInput_ne_rightEnd (by omega)
        have hst2 : T.step x (.running .checkEmpty1 1 0 (fun _ => .blank) 0 (fun _ => .blank)) =
            .running (.initBlock ⟨0, hk⟩) 1 0 (fun _ => .blank) 0 (fun _ => .blank) := by
          simp only [TypedTM.step, T, powTyped]
          cases hri : DetTM.readInput x 1 with
          | rightEnd => exact absurd hri hne
          | leftEnd | bit0 | bit1 => simp [DetTM.moveInput, DetTM.moveWork]
        refine ⟨2, by omega, ?_⟩
        rw [dif_pos hk]
        have hpt0 : prefTape 0 = fun _ => .blank := by funext p; simp [prefTape]
        simp [TypedTM.run, TypedTM.runFrom, hst1, hst2, hpt0]
    | succ j ihj =>
        intro hjle
        have hjlt : j < k := by omega
        rcases ihj (by omega) with ⟨s, hs, hrun⟩
        rw [dif_pos hjlt] at hrun
        have hwb : ∀ (rem pos : ℕ), pos + rem = n + 1 → 1 ≤ pos →
            T.runFrom x (.running (.initBlock ⟨j, hjlt⟩) pos
              ((j * (n + 1) + (pos - 1) : ℕ) : ℤ) (prefTape (j * (n + 1) + (pos - 1)))
              0 (fun _ => .blank)) (rem + 1) =
            .running (.initRewindIn ⟨j, hjlt⟩) n (((j + 1) * (n + 1) : ℕ) : ℤ)
              (prefTape ((j + 1) * (n + 1))) 0 (fun _ => .blank) := by
          intro rem
          induction rem with
          | zero =>
              intro pos hsum _
              have hpos : pos = n + 1 := by omega
              subst hpos
              have hup : Function.update (prefTape (j * (n + 1) + n))
                  ((j * (n + 1) + n : ℕ) : ℤ) .sep = prefTape ((j + 1) * (n + 1)) := by
                funext p
                by_cases hp : p = ((j * (n + 1) + n : ℕ) : ℤ)
                · subst hp
                  have hlt' : j * (n + 1) + n < (j + 1) * (n + 1) := by nlinarith
                  have hmod : ((j * (n + 1) + n : ℕ) : ℤ).toNat % (n + 1) = n := by
                    rw [Int.toNat_natCast, Nat.add_comm, Nat.add_mul_mod_self_right,
                      Nat.mod_eq_of_lt (by omega)]
                  rw [Function.update_self]; dsimp only [prefTape]
                  rw [if_pos ⟨by omega, by exact_mod_cast hlt'⟩, if_pos hmod]
                · rw [Function.update_of_ne hp]; dsimp only [prefTape]
                  have hiff : (0 ≤ p ∧ p < ((j * (n + 1) + n : ℕ) : ℤ)) ↔
                      (0 ≤ p ∧ p < (((j + 1) * (n + 1) : ℕ) : ℤ)) := by
                    have hsucc : (j + 1) * (n + 1) = j * (n + 1) + n + 1 := by ring
                    rw [hsucc]; omega
                  rw [if_congr hiff rfl rfl]
              have hrend : DetTM.readInput x (n + 1) = .rightEnd := readInput_at_end x
              rw [Nat.add_sub_cancel]
              simp only [TypedTM.runFrom, TypedTM.step, T, powTyped, hrend,
                DetTM.moveInput, DetTM.moveWork]
              rw [hup]
              congr 1
              · push_cast; ring
              · exact update_self_eq _ _
          | succ rem ihr =>
              intro pos hsum hpos1
              have hne : DetTM.readInput x pos ≠ .rightEnd := by
                rw [show pos = (pos - 1) + 1 by omega]; exact readInput_ne_rightEnd (by omega)
              have hup : Function.update (prefTape (j * (n + 1) + (pos - 1)))
                  ((j * (n + 1) + (pos - 1) : ℕ) : ℤ) .zero =
                  prefTape (j * (n + 1) + ((pos + 1) - 1)) := by
                funext p
                by_cases hp : p = ((j * (n + 1) + (pos - 1) : ℕ) : ℤ)
                · subst hp
                  have hmod : ((j * (n + 1) + (pos - 1) : ℕ) : ℤ).toNat % (n + 1) ≠ n := by
                    rw [Int.toNat_natCast, Nat.add_comm, Nat.add_mul_mod_self_right,
                      Nat.mod_eq_of_lt (by omega)]; omega
                  rw [Function.update_self]; dsimp only [prefTape]
                  rw [if_pos (by omega), if_neg hmod]
                · rw [Function.update_of_ne hp]; dsimp only [prefTape]
                  have hiff : (0 ≤ p ∧ p < ((j * (n + 1) + (pos - 1) : ℕ) : ℤ)) ↔
                      (0 ≤ p ∧ p < ((j * (n + 1) + ((pos + 1) - 1) : ℕ) : ℤ)) := by omega
                  rw [if_congr hiff rfl rfl]
              have hst : T.step x (.running (.initBlock ⟨j, hjlt⟩) pos
                  ((j * (n + 1) + (pos - 1) : ℕ) : ℤ) (prefTape (j * (n + 1) + (pos - 1)))
                  0 (fun _ => .blank)) =
                  .running (.initBlock ⟨j, hjlt⟩) (pos + 1)
                    ((j * (n + 1) + ((pos + 1) - 1) : ℕ) : ℤ)
                    (prefTape (j * (n + 1) + ((pos + 1) - 1))) 0 (fun _ => .blank) := by
                simp only [TypedTM.step, T, powTyped]
                cases hri : DetTM.readInput x pos with
                | rightEnd => exact absurd hri hne
                | leftEnd | bit0 | bit1 =>
                    simp only [DetTM.moveInput, DetTM.moveWork]
                    have hmin : min (pos + 1) (n + 1) = pos + 1 := by omega
                    rw [hmin, hup]
                    congr 1
                    · omega
                    · exact update_self_eq _ _
              rw [show rem + 1 + 1 = 1 + (rem + 1) by omega, TypedTM.runFrom_add]
              simp only [TypedTM.runFrom, hst]
              exact ihr (pos + 1) (by omega) (by omega)
        have hrewIn : ∀ (pos : ℕ),
            T.runFrom x (.running (.initRewindIn ⟨j, hjlt⟩) pos
              (((j + 1) * (n + 1) : ℕ) : ℤ) (prefTape ((j + 1) * (n + 1))) 0 (fun _ => .blank))
              (pos + 1) =
            if hnext : j + 1 < k then
              .running (.initBlock ⟨j + 1, hnext⟩) 1 (((j + 1) * (n + 1) : ℕ) : ℤ)
                (prefTape ((j + 1) * (n + 1))) 0 (fun _ => .blank)
            else
              .running .rewindT1 1 ((((j + 1) * (n + 1) : ℕ) : ℤ) - 1)
                (prefTape ((j + 1) * (n + 1))) 0 (fun _ => .blank) := by
          intro pos
          induction pos with
          | zero =>
              simp only [TypedTM.runFrom, TypedTM.step, T, powTyped, DetTM.readInput]
              split_ifs <;> simp [DetTM.moveInput, DetTM.moveWork]
          | succ pos ihp =>
              have hne := readInput_ne_leftEnd_succ x pos
              have hst : T.step x (.running (.initRewindIn ⟨j, hjlt⟩) (pos + 1)
                  (((j + 1) * (n + 1) : ℕ) : ℤ) (prefTape ((j + 1) * (n + 1))) 0 (fun _ => .blank)) =
                  .running (.initRewindIn ⟨j, hjlt⟩) pos (((j + 1) * (n + 1) : ℕ) : ℤ)
                    (prefTape ((j + 1) * (n + 1))) 0 (fun _ => .blank) := by
                simp only [TypedTM.step, T, powTyped]
                cases hri : DetTM.readInput x (pos + 1) with
                | leftEnd => exact absurd hri hne
                | bit0 | bit1 | rightEnd => simp [DetTM.moveInput, DetTM.moveWork]
              rw [show pos + 1 + 1 = 1 + (pos + 1) by omega, TypedTM.runFrom_add]
              simp only [TypedTM.runFrom, hst]
              exact ihp
        refine ⟨s + (n + 1) + (n + 1), by nlinarith, ?_⟩
        have htot : T.run x (s + (n + 1) + (n + 1)) =
            if hnext : j + 1 < k then
              .running (.initBlock ⟨j + 1, hnext⟩) 1 (((j + 1) * (n + 1) : ℕ) : ℤ)
                (prefTape ((j + 1) * (n + 1))) 0 (fun _ => .blank)
            else
              .running .rewindT1 1 ((((j + 1) * (n + 1) : ℕ) : ℤ) - 1)
                (prefTape ((j + 1) * (n + 1))) 0 (fun _ => .blank) := by
          unfold TypedTM.run
          rw [TypedTM.runFrom_add T x T.initConfig (s + (n + 1)) (n + 1),
            TypedTM.runFrom_add T x T.initConfig s (n + 1)]
          change T.runFrom x (T.runFrom x (T.run x s) (n + 1)) (n + 1) = _
          rw [hrun]
          have hwb0 := hwb n 1 (by omega) (le_refl 1)
          simp only [Nat.sub_self, Nat.add_zero] at hwb0
          rw [hwb0]
          exact hrewIn n
        rw [htot]
        split_ifs with hnext
        · rfl
        · have heq : j + 1 = k := by omega
          rw [heq]
  rcases hblocks k (le_refl k) with ⟨s0, hs0, hrun0⟩
  rw [dif_neg (lt_irrefl k)] at hrun0
  have hpt_eq : prefTape (k * (n + 1)) = counterCell k n (fun _ => 0) := by
    funext p; dsimp only [prefTape]; unfold counterCell; dsimp only
    by_cases hbd : 0 ≤ p ∧ p < ((k * (n + 1) : ℕ) : ℤ)
    · rw [if_pos hbd, if_pos hbd]
      by_cases hmod : p.toNat % (n + 1) = n
      · rw [if_pos hmod, if_pos hmod]
      · rw [if_neg hmod, if_neg hmod]
        have hdiv : p.toNat / (n + 1) < k := by
          rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
        rw [dif_pos hdiv]; simp
    · rw [if_neg hbd, if_neg hbd]
  rw [hpt_eq] at hrun0
  have hrew := powTyped_rewindT1 hk x (k * (n + 1)) (((k * (n + 1) : ℕ) : ℤ) - 1)
    (counterCell k n (fun _ => 0)) (fun _ => .blank) 0 rfl
    (fun z hz1 hz2 => counterCell_ne_blank hz1 (by omega)) (counterCell_neg (by omega))
  refine ⟨s0 + (k * (n + 1) + 1), by nlinarith, ?_⟩
  unfold TypedTM.run
  rw [TypedTM.runFrom_add]
  change T.runFrom x (T.run x s0) (k * (n + 1) + 1) = _
  rw [hrun0]
  exact hrew

private lemma powTyped_inc_from {k : ℕ} (hk : 0 < k) (x : List Bool) (hn : 1 ≤ x.length)
    (t2 : ℤ → WorkSym) (h2 : ℤ) :
    ∀ (rem j : ℕ) (hj : j < k), j + rem = k →
    ∀ (dc : Fin k → ℕ), (∀ i, dc i < x.length) → (∀ i : Fin k, i.val < j → dc i = 0) →
    ∃ s ≤ 4 * k * (x.length + 1) + 4 * rem * (x.length + 1) + 5,
      if counterVal k x.length dc + x.length ^ j < x.length ^ k then
        ∃ d' : Fin k → ℕ, (∀ i, d' i < x.length) ∧
          counterVal k x.length d' = counterVal k x.length dc + x.length ^ j ∧
          (powTyped k hk).runFrom x
            (.running (.incScan ⟨j, hj⟩) 1 ((j * (x.length + 1) : ℕ) : ℤ)
              (counterCell k x.length dc) h2 t2) s =
            .running .innerSweep 1 0 (counterCell k x.length d') h2 t2
      else
        ∃ out ih' h1' t1',
          (powTyped k hk).runFrom x
            (.running (.incScan ⟨j, hj⟩) 1 ((j * (x.length + 1) : ℕ) : ℤ)
              (counterCell k x.length dc) h2 t2) s =
            .halted out ih' h1' t1' h2 t2 := by
  set n := x.length
  let T := powTyped k hk
  intro rem
  induction rem with
  | zero => intro j hj hsum; omega
  | succ rem ih_rem =>
      intro j hj hsum dc hdc hzero
      set dj := dc ⟨j, hj⟩
      have hdj : dj < n := hdc ⟨j, hj⟩
      let tc := counterCell k n dc
      let tc1 := Function.update tc ((j * (n + 1) + dj : ℕ) : ℤ) .one
      -- Step A: `incScan j` scans `dj` ones and flips `zero` at `dj` to `one`.
      have hscan : ∀ (r off : ℕ), off + r = dj →
          T.runFrom x (.running (.incScan ⟨j, hj⟩) 1 ((j * (n + 1) + off : ℕ) : ℤ) tc h2 t2) (r + 1) =
            .running (.incCheckCarry ⟨j, hj⟩) 1 ((j * (n + 1) + dj + 1 : ℕ) : ℤ) tc1 h2 t2 := by
        intro r
        induction r with
        | zero =>
            intro off hoff
            have hoff_eq : off = dj := by omega
            subst hoff_eq
            have h0 : tc ((j * (n + 1) + dj : ℕ) : ℤ) = .zero := by
              rw [show tc _ = _ from counterCell_in_block hj hdj]
              simp [dj]
            simp only [TypedTM.runFrom, TypedTM.step, T, powTyped, h0, DetTM.moveInput, DetTM.moveWork]
            congr 1
            exact update_self_eq _ _
        | succ r ihr =>
            intro off hoff
            have h1 : tc ((j * (n + 1) + off : ℕ) : ℤ) = .one := by
              rw [show tc _ = _ from counterCell_in_block hj (by omega)]
              simp [dj, show off < dj by omega]
            have hst : T.step x (.running (.incScan ⟨j, hj⟩) 1 ((j * (n + 1) + off : ℕ) : ℤ) tc h2 t2) =
                .running (.incScan ⟨j, hj⟩) 1 ((j * (n + 1) + (off + 1) : ℕ) : ℤ) tc h2 t2 := by
              simp only [TypedTM.step, T, powTyped, h1, DetTM.moveInput, DetTM.moveWork]
              have hup : Function.update tc ((j * (n + 1) + off : ℕ) : ℤ) .one = tc := by
                rw [← h1]; exact update_self_eq tc _
              rw [hup]
              congr 1
              exact update_self_eq _ _
            rw [show r + 1 + 1 = 1 + (r + 1) by omega, TypedTM.runFrom_add, TypedTM.runFrom_one, hst]
            exact ihr (off + 1) (by omega)
      have hscan0 : T.runFrom x (.running (.incScan ⟨j, hj⟩) 1 ((j * (n + 1) : ℕ) : ℤ) tc h2 t2) (dj + 1) =
          .running (.incCheckCarry ⟨j, hj⟩) 1 ((j * (n + 1) + dj + 1 : ℕ) : ℤ) tc1 h2 t2 := by
        simpa using hscan dj 0 (by omega)
      by_cases hcarry : dj + 1 < n
      · -- NO CARRY: cell `j * (n + 1) + dj + 1` is `.zero`!
        let d' := Function.update dc ⟨j, hj⟩ (dj + 1)
        have htc1_eq : tc1 = counterCell k n d' := counterCell_inc_digit hj hdj
        have hd' : ∀ i, d' i < n := by
          intro i; by_cases hi : i = ⟨j, hj⟩
          · subst hi; simp [d', hcarry]
          · simp [d', hi, hdc i]
        have hval' : counterVal k n d' = counterVal k n dc + n ^ j := by
          unfold counterVal
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin k)),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin k))]
          have hrest : ∑ i ∈ Finset.univ.erase (⟨j, hj⟩ : Fin k), d' i * n ^ i.val =
              ∑ i ∈ Finset.univ.erase (⟨j, hj⟩ : Fin k), dc i * n ^ i.val :=
            Finset.sum_congr rfl fun i hi => by simp [d', Finset.ne_of_mem_erase hi]
          rw [hrest]; simp only [d', Function.update_self, dj]; ring
        have hcond : counterVal k n dc + n ^ j < n ^ k := by
          rw [← hval']; exact counterVal_lt hd'
        have hzero_next : tc1 ((j * (n + 1) + (dj + 1) : ℕ) : ℤ) = .zero := by
          rw [htc1_eq, counterCell_in_block hj hcarry]; simp [d']
        have hcc : T.step x (.running (.incCheckCarry ⟨j, hj⟩) 1
            ((j * (n + 1) + dj + 1 : ℕ) : ℤ) tc1 h2 t2) =
            .running .rewindT1 1 ((j * (n + 1) + dj : ℕ) : ℤ) tc1 h2 t2 := by
          rw [show j * (n + 1) + dj + 1 = j * (n + 1) + (dj + 1) by omega]
          simp only [TypedTM.step, T, powTyped, hzero_next, DetTM.moveInput, DetTM.moveWork]
          have hup : Function.update tc1 ((j * (n + 1) + (dj + 1) : ℕ) : ℤ) .zero = tc1 := by
            rw [← hzero_next]; exact update_self_eq tc1 _
          rw [hup]
          congr 1
          · omega
          · exact update_self_eq _ _
        have hrew := powTyped_rewindT1 hk x (j * (n + 1) + dj + 1) ((j * (n + 1) + dj : ℕ) : ℤ)
          (counterCell k n d') t2 h2 (by push_cast; ring)
          (fun z hz1 hz2 => counterCell_ne_blank hz1 (by
            have : j * (n + 1) + dj < k * (n + 1) := by
              have h1 : (j + 1) * (n + 1) ≤ k * (n + 1) := Nat.mul_le_mul_right (n + 1) hj
              nlinarith
            omega))
          (counterCell_neg (by omega))
        refine ⟨(dj + 1) + 1 + (j * (n + 1) + dj + 1 + 1), by nlinarith, ?_⟩
        rw [if_pos hcond]
        refine ⟨d', hd', hval', ?_⟩
        rw [TypedTM.runFrom_add T x _ ((dj + 1) + 1) (j * (n + 1) + dj + 1 + 1),
          TypedTM.runFrom_add T x _ (dj + 1) 1, hscan0, TypedTM.runFrom_one, hcc, htc1_eq]
        exact hrew
      · -- CARRY: `dj + 1 = n`, cell `j * (n + 1) + n` is `.sep`!
        have hdj_eq : dj + 1 = n := by omega
        have htc1_eq : tc1 = counterCell k n (Function.update dc ⟨j, hj⟩ n) := by
          have h := counterCell_inc_digit hj hdj
          change tc1 = counterCell k n (Function.update dc ⟨j, hj⟩ (dj + 1)) at h
          rw [hdj_eq] at h
          exact h
        have hsep : tc1 ((j * (n + 1) + n : ℕ) : ℤ) = .sep := by
          rw [htc1_eq]; exact counterCell_sep hj
        have hcc : T.step x (.running (.incCheckCarry ⟨j, hj⟩) 1
            ((j * (n + 1) + dj + 1 : ℕ) : ℤ) tc1 h2 t2) =
            .running (.incResetBlock ⟨j, hj⟩) 1 ((j * (n + 1) + dj : ℕ) : ℤ) tc1 h2 t2 := by
          rw [show j * (n + 1) + dj + 1 = j * (n + 1) + n by omega]
          simp only [TypedTM.step, T, powTyped, hsep, DetTM.moveInput, DetTM.moveWork]
          have hup : Function.update tc1 ((j * (n + 1) + n : ℕ) : ℤ) .sep = tc1 := by
            rw [← hsep]; exact update_self_eq tc1 _
          rw [hup]
          congr 1
          · omega
          · exact update_self_eq _ _
        let dc_next := Function.update dc ⟨j, hj⟩ 0
        let tc_next := counterCell k n dc_next
        -- Reset all `n` cells of block `j` to `.zero`.
        have hreset : ∀ (r : ℕ), r ≤ n →
            let tr : ℤ → WorkSym := fun p =>
              if ((j * (n + 1) + r : ℕ) : ℤ) ≤ p ∧ p < ((j * (n + 1) + n : ℕ) : ℤ) then .zero
              else tc1 p
            T.runFrom x (.running (.incResetBlock ⟨j, hj⟩) 1
              (((j * (n + 1) : ℕ) : ℤ) + (r : ℤ) - 1) tr h2 t2) (r + 1) =
              .running (.incSkipToNext ⟨j, hj⟩) 1 ((j * (n + 1) : ℕ) : ℤ) tc_next h2 t2 := by
          intro r
          induction r with
          | zero =>
              intro _
              dsimp only
              have htr_eq : (fun p : ℤ => if ((j * (n + 1) + 0 : ℕ) : ℤ) ≤ p ∧
                  p < ((j * (n + 1) + n : ℕ) : ℤ) then .zero else tc1 p) = tc_next := by
                rw [htc1_eq]
                have h1 := counterCell_reset_digit (n := n) (d := Function.update dc ⟨j, hj⟩ n) hj
                simpa [tc_next, dc_next] using h1
              rw [htr_eq]
              have hnot_one : tc_next (((j * (n + 1) : ℕ) : ℤ) + (0 : ℕ) - 1) ≠ .one := by
                by_cases hj0 : j = 0
                · subst hj0
                  have hbl : tc_next (-1) = .blank := counterCell_neg (by omega)
                  have hcast : ((0 * (n + 1) : ℕ) : ℤ) + (0 : ℕ) - 1 = -1 := by omega
                  rw [hcast, hbl]; decide
                · have hprev : ((j * (n + 1) : ℕ) : ℤ) + (0 : ℕ) - 1 =
                      (((j - 1) * (n + 1) + n : ℕ) : ℤ) := by
                    have h1 : (j - 1) * (n + 1) + n + 1 = j * (n + 1) := by
                      have : j = (j - 1) + 1 := by omega
                      conv_rhs => rw [this]
                      ring
                    omega
                  rw [hprev, show tc_next _ = .sep from counterCell_sep (by omega)]; decide
              simp only [TypedTM.runFrom, TypedTM.step, T, powTyped]
              cases hw : tc_next (((j * (n + 1) : ℕ) : ℤ) + (0 : ℕ) - 1) with
              | one => exact absurd hw hnot_one
              | blank | zero | sep =>
                  simp only [DetTM.moveInput, DetTM.moveWork]
                  have hup : Function.update tc_next (((j * (n + 1) : ℕ) : ℤ) + (0 : ℕ) - 1)
                      (tc_next (((j * (n + 1) : ℕ) : ℤ) + (0 : ℕ) - 1)) = tc_next :=
                    update_self_eq _ _
                  rw [← hw, hup]
                  congr 1
                  · omega
                  · exact update_self_eq _ _
          | succ r ihr =>
              intro hrle
              dsimp only
              let tr : ℤ → WorkSym := fun p =>
                if ((j * (n + 1) + (r + 1) : ℕ) : ℤ) ≤ p ∧ p < ((j * (n + 1) + n : ℕ) : ℤ) then .zero
                else tc1 p
              have hpos_eq : ((j * (n + 1) : ℕ) : ℤ) + ((r + 1 : ℕ) : ℤ) - 1 =
                  ((j * (n + 1) + r : ℕ) : ℤ) := by push_cast; ring
              have hone_r : tr ((j * (n + 1) + r : ℕ) : ℤ) = .one := by
                simp only [tr, show ¬ (((j * (n + 1) + (r + 1) : ℕ) : ℤ) ≤ ((j * (n + 1) + r : ℕ) : ℤ) ∧
                  ((j * (n + 1) + r : ℕ) : ℤ) < ((j * (n + 1) + n : ℕ) : ℤ)) by omega, ↓reduceIte]
                rw [htc1_eq, counterCell_in_block hj (by omega)]
                simp [show r < n by omega]
              have hup : Function.update tr ((j * (n + 1) + r : ℕ) : ℤ) .zero =
                  fun p : ℤ => if ((j * (n + 1) + r : ℕ) : ℤ) ≤ p ∧ p < ((j * (n + 1) + n : ℕ) : ℤ)
                    then .zero else tc1 p := by
                funext p
                by_cases hp : p = ((j * (n + 1) + r : ℕ) : ℤ)
                · subst hp; rw [Function.update_self, if_pos (by omega)]
                · rw [Function.update_of_ne hp]; dsimp only [tr]
                  have hiff : (((j * (n + 1) + (r + 1) : ℕ) : ℤ) ≤ p ∧ p < ((j * (n + 1) + n : ℕ) : ℤ)) ↔
                      (((j * (n + 1) + r : ℕ) : ℤ) ≤ p ∧ p < ((j * (n + 1) + n : ℕ) : ℤ)) := by omega
                  rw [if_congr hiff rfl rfl]
              have hst : T.step x (.running (.incResetBlock ⟨j, hj⟩) 1
                  (((j * (n + 1) : ℕ) : ℤ) + ((r + 1 : ℕ) : ℤ) - 1) tr h2 t2) =
                  .running (.incResetBlock ⟨j, hj⟩) 1 (((j * (n + 1) : ℕ) : ℤ) + (r : ℤ) - 1)
                    (fun p => if ((j * (n + 1) + r : ℕ) : ℤ) ≤ p ∧ p < ((j * (n + 1) + n : ℕ) : ℤ)
                      then .zero else tc1 p) h2 t2 := by
                rw [hpos_eq]
                simp only [TypedTM.step, T, powTyped, hone_r, DetTM.moveInput, DetTM.moveWork]
                rw [hup]
                congr 1
                exact update_self_eq _ _
              rw [show r + 1 + 1 = 1 + (r + 1) by omega, TypedTM.runFrom_add, TypedTM.runFrom_one, hst]
              exact ihr (by omega)
        have hreset0 : T.runFrom x (.running (.incResetBlock ⟨j, hj⟩) 1
            ((j * (n + 1) + dj : ℕ) : ℤ) tc1 h2 t2) (n + 1) =
            .running (.incSkipToNext ⟨j, hj⟩) 1 ((j * (n + 1) : ℕ) : ℤ) tc_next h2 t2 := by
          have h1 := hreset n (le_refl n)
          dsimp only at h1
          have htr_id : (fun p : ℤ => if ((j * (n + 1) + n : ℕ) : ℤ) ≤ p ∧
              p < ((j * (n + 1) + n : ℕ) : ℤ) then .zero else tc1 p) = tc1 := by
            funext p; rw [if_neg (by omega)]
          rw [htr_id, show ((j * (n + 1) : ℕ) : ℤ) + (n : ℤ) - 1 = ((j * (n + 1) + dj : ℕ) : ℤ) by omega] at h1
          exact h1
        -- Skip `n` zeros in block `j` to `.sep`.
        have hskip : ∀ (r off : ℕ), off + r = n →
            T.runFrom x (.running (.incSkipToNext ⟨j, hj⟩) 1
              ((j * (n + 1) + off : ℕ) : ℤ) tc_next h2 t2) (r + 1) =
            if hnext : j + 1 < k then
              .running (.incScan ⟨j + 1, hnext⟩) 1 (((j + 1) * (n + 1) : ℕ) : ℤ) tc_next h2 t2
            else
              .halted true 1 ((j * (n + 1) + n : ℕ) : ℤ) tc_next h2 t2 := by
          intro r
          induction r with
          | zero =>
              intro off hoff
              have hoff_eq : off = n := by omega
              subst hoff_eq
              have hsep' : tc_next ((j * (n + 1) + n : ℕ) : ℤ) = .sep := counterCell_sep hj
              simp only [TypedTM.runFrom, TypedTM.step, T, powTyped, hsep']
              split_ifs with hnext
              · simp only [DetTM.moveInput, DetTM.moveWork]
                have hup : Function.update tc_next ((j * (n + 1) + n : ℕ) : ℤ) .sep = tc_next := by
                  rw [← hsep']; exact update_self_eq _ _
                rw [hup]
                congr 1
                · push_cast; ring
                · exact update_self_eq _ _
              · rfl
          | succ r ihr =>
              intro off hoff
              have hz : tc_next ((j * (n + 1) + off : ℕ) : ℤ) = .zero := by
                rw [show tc_next _ = _ from counterCell_in_block hj (by omega)]; simp [dc_next]
              have hst : T.step x (.running (.incSkipToNext ⟨j, hj⟩) 1
                  ((j * (n + 1) + off : ℕ) : ℤ) tc_next h2 t2) =
                  .running (.incSkipToNext ⟨j, hj⟩) 1 ((j * (n + 1) + (off + 1) : ℕ) : ℤ)
                    tc_next h2 t2 := by
                simp only [TypedTM.step, T, powTyped, hz, DetTM.moveInput, DetTM.moveWork]
                have hup : Function.update tc_next ((j * (n + 1) + off : ℕ) : ℤ) .zero = tc_next := by
                  rw [← hz]; exact update_self_eq _ _
                rw [hup]
                congr 1
                exact update_self_eq _ _
              rw [show r + 1 + 1 = 1 + (r + 1) by omega, TypedTM.runFrom_add, TypedTM.runFrom_one, hst]
              exact ihr (off + 1) (by omega)
        have hskip0 : T.runFrom x (.running (.incSkipToNext ⟨j, hj⟩) 1
            ((j * (n + 1) : ℕ) : ℤ) tc_next h2 t2) (n + 1) =
            if hnext : j + 1 < k then
              .running (.incScan ⟨j + 1, hnext⟩) 1 (((j + 1) * (n + 1) : ℕ) : ℤ) tc_next h2 t2
            else
              .halted true 1 ((j * (n + 1) + n : ℕ) : ℤ) tc_next h2 t2 := by
          simpa using hskip n 0 (by omega)
        have hprefix : T.runFrom x (.running (.incScan ⟨j, hj⟩) 1 ((j * (n + 1) : ℕ) : ℤ) tc h2 t2)
            ((dj + 1) + 1 + (n + 1) + (n + 1)) =
            if hnext : j + 1 < k then
              .running (.incScan ⟨j + 1, hnext⟩) 1 (((j + 1) * (n + 1) : ℕ) : ℤ) tc_next h2 t2
            else
              .halted true 1 ((j * (n + 1) + n : ℕ) : ℤ) tc_next h2 t2 := by
          rw [TypedTM.runFrom_add T x _ ((dj + 1) + 1 + (n + 1)) (n + 1),
            TypedTM.runFrom_add T x _ ((dj + 1) + 1) (n + 1),
            TypedTM.runFrom_add T x _ (dj + 1) 1, hscan0, TypedTM.runFrom_one, hcc, hreset0, hskip0]
        have hval_rel : counterVal k n dc_next + n ^ (j + 1) = counterVal k n dc + n ^ j := by
          unfold counterVal
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin k)),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin k))]
          have hrest : ∑ i ∈ Finset.univ.erase (⟨j, hj⟩ : Fin k), dc_next i * n ^ i.val =
              ∑ i ∈ Finset.univ.erase (⟨j, hj⟩ : Fin k), dc i * n ^ i.val :=
            Finset.sum_congr rfl fun i hi => by simp [dc_next, Finset.ne_of_mem_erase hi]
          rw [hrest]; simp only [dc_next, Function.update_self, zero_mul, zero_add]
          rw [pow_succ', show n * n ^ j = (dj + 1) * n ^ j by rw [hdj_eq]]; ring
        by_cases hnext : j + 1 < k
        · rw [dif_pos hnext] at hprefix
          have hdc_next : ∀ i, dc_next i < n := by
            intro i; by_cases hi : i = ⟨j, hj⟩
            · subst hi; simp [dc_next]; omega
            · simp [dc_next, hi, hdc i]
          have hzero_next : ∀ i : Fin k, i.val < j + 1 → dc_next i = 0 := by
            intro i hi; by_cases hij : i = ⟨j, hj⟩
            · subst hij; simp [dc_next]
            · have hlt_j : i.val < j := by
                have hne_val : i.val ≠ j := fun h => hij (Fin.ext h)
                omega
              simp [dc_next, hij, hzero i hlt_j]
          rcases ih_rem (j + 1) hnext (by omega) dc_next hdc_next hzero_next with ⟨s_rec, hs_rec, hrec⟩
          rw [hval_rel] at hrec
          refine ⟨((dj + 1) + 1 + (n + 1) + (n + 1)) + s_rec, by nlinarith, ?_⟩
          split_ifs at hrec ⊢
          · rcases hrec with ⟨d', hd', hvd', hrun'⟩
            refine ⟨d', hd', hvd', ?_⟩
            rw [TypedTM.runFrom_add, hprefix]; exact hrun'
          · rcases hrec with ⟨out, ih', h1', t1', hrun'⟩
            refine ⟨out, ih', h1', t1', ?_⟩
            rw [TypedTM.runFrom_add, hprefix]; exact hrun'
        · rw [dif_neg hnext] at hprefix
          have hj_last : j + 1 = k := by omega
          have hcond_false : ¬ (counterVal k n dc + n ^ j < n ^ k) := by
            rw [← hval_rel, hj_last]; omega
          refine ⟨(dj + 1) + 1 + (n + 1) + (n + 1), by nlinarith, ?_⟩
          rw [if_neg hcond_false]
          exact ⟨true, 1, ((j * (n + 1) + n : ℕ) : ℤ), tc_next, hprefix⟩

private lemma powTyped_main_loop {k : ℕ} (hk : 0 < k) (x : List Bool) (hn : 1 ≤ x.length) :
    ∀ (M : ℕ) (d : Fin k → ℕ), (∀ j, d j < x.length) →
    ∀ (t2 : ℤ → WorkSym),
      counterVal k x.length d + M = x.length ^ k → 1 ≤ M →
      (∀ i : ℤ, t2 i = if 0 ≤ i ∧ i < ((counterVal k x.length d * x.length : ℕ) : ℤ) then .one else .blank) →
      ∃ s ≤ M * (2 * x.length + 2 + (8 * k * (x.length + 1) + 5)),
      ∃ out ih' h1' t1' t2',
        (powTyped k hk).runFrom x
          (.running .innerSweep 1 0 (counterCell k x.length d)
            ((counterVal k x.length d * x.length : ℕ) : ℤ) t2) s =
          .halted out ih' h1' t1' ((x.length ^ (k + 1) : ℕ) : ℤ) t2' ∧
        ∀ i : ℤ, t2' i = if 0 ≤ i ∧ i < ((x.length ^ (k + 1) : ℕ) : ℤ) then .one else .blank := by
  let T := powTyped k hk
  intro M
  induction M with
  | zero => intro _ _ _ _ hM; omega
  | succ M ihM =>
      intro d hd t2 hsum _ ht2
      rcases powTyped_innerSweep hk x hn (counterCell k x.length d) t2 (counterVal k x.length d * x.length) ht2 with
        ⟨t2', hsw, ht2'⟩
      rcases powTyped_inc_from hk x hn t2' ((counterVal k x.length d * x.length + x.length : ℕ) : ℤ)
          k 0 hk (by omega) d hd (fun i hi => by omega) with ⟨s_inc, hs_inc, hinc⟩
      simp only [pow_zero, Nat.zero_mul, Nat.cast_zero] at hinc
      by_cases hM0 : M = 0
      · subst hM0
        rw [if_neg (by omega)] at hinc
        rcases hinc with ⟨out, ih', h1', t1', hhalt_inc⟩
        have hpow_eq : counterVal k x.length d * x.length + x.length = x.length ^ (k + 1) := by
          rw [pow_succ, show counterVal k x.length d * x.length + x.length =
            (counterVal k x.length d + 1) * x.length by ring,
            show counterVal k x.length d + 1 = x.length ^ k by omega]
        refine ⟨(2 * x.length + 2) + s_inc, by nlinarith, out, ih', h1', t1', t2', ?_, ?_⟩
        · rw [TypedTM.runFrom_add, hsw, ← hpow_eq]; exact hhalt_inc
        · rwa [← hpow_eq]
      · rw [if_pos (by omega)] at hinc
        rcases hinc with ⟨d', hd', hvd', hrun_inc⟩
        have hmul_eq : counterVal k x.length d * x.length + x.length = counterVal k x.length d' * x.length := by
          rw [hvd']; ring
        rw [hmul_eq] at hsw hrun_inc ht2'
        rcases ihM d' hd' t2' (by omega) (by omega) ht2' with
          ⟨s_rest, hs_rest, out, ih', h1', t1f, t2f, hrun_rest, ht2f⟩
        refine ⟨(2 * x.length + 2) + s_inc + s_rest, by nlinarith, out, ih', h1', t1f, t2f, ?_, ht2f⟩
        rw [TypedTM.runFrom_add, TypedTM.runFrom_add, hsw, hrun_inc]
        exact hrun_rest

/-- Concrete time-constructibility of `n ↦ n ^ m` for every `m ≥ 1`. -/
theorem isTimeConstructible_pow (m : ℕ) (hm : 1 ≤ m) :
    IsTimeConstructible (fun n => n ^ m) := by
  by_cases hm1 : m = 1
  · subst hm1; simpa only [pow_one] using isTimeConstructible_id
  · set k : ℕ := m - 1
    have hk : 0 < k := by omega
    have hm_eq : m = k + 1 := by omega
    rw [hm_eq]
    let T := powTyped k hk
    refine ⟨T.toDetTM, 24 * k + 20, fun x => ?_⟩
    by_cases hn0 : x.length = 0
    · have hst1 : T.step x T.initConfig =
          .running .checkEmpty1 1 0 (fun _ => .blank) 0 (fun _ => .blank) := by
        simp [TypedTM.step, TypedTM.initConfig, T, powTyped, DetTM.moveInput, DetTM.moveWork]
      have hri : DetTM.readInput x 1 = .rightEnd := by
        have := readInput_at_end x; rwa [hn0] at this
      have hst2 : T.step x (.running .checkEmpty1 1 0 (fun _ => .blank) 0 (fun _ => .blank)) =
          .halted true 1 0 (fun _ => .blank) 0 (fun _ => .blank) := by
        simp [TypedTM.step, T, powTyped, hri]
      have htot : T.run x 2 = .halted true 1 0 (fun _ => .blank) 0 (fun _ => .blank) := by
        simp [TypedTM.run, TypedTM.runFrom, hst1, hst2]
      refine ⟨2, by dsimp only; omega, ?_, ?_⟩
      · rw [TypedTM.toDetTM_run, htot]; rfl
      · rw [TypedTM.toDetTM_run, htot]
        have hpow0 : x.length ^ (k + 1) = 0 := by rw [hn0]; exact Nat.zero_pow (by omega)
        simp [HasUnaryOutput, hpow0, TypedTM.TConfig.toDetConfig, DetTM.Config.h2, DetTM.Config.t2]
    · have hn : 1 ≤ x.length := by omega
      rcases powTyped_init hk x hn with ⟨s_init, hs_init, hrun_init⟩
      have hval0 : counterVal k x.length (fun _ => 0) = 0 := by simp [counterVal]
      have hpow_pos : 1 ≤ x.length ^ k := Nat.one_le_pow k x.length (by omega)
      rcases powTyped_main_loop hk x hn (x.length ^ k) (fun _ => 0) (fun _ => by omega)
          (fun _ => .blank) (by rw [hval0, zero_add]) hpow_pos (by intro i; simp [hval0]) with
        ⟨s_main, hs_main, out, ih', h1', t1f, t2f, hrun_main, ht2f⟩
      have htot : T.run x (s_init + s_main) =
          .halted out ih' h1' t1f ((x.length ^ (k + 1) : ℕ) : ℤ) t2f := by
        unfold TypedTM.run
        rw [TypedTM.runFrom_add]
        change T.runFrom x (T.run x s_init) s_main = _
        rw [hrun_init]
        simpa [hval0] using hrun_main
      have htime : s_init + s_main ≤ (24 * k + 20) * x.length ^ (k + 1) + (24 * k + 20) := by
        have hnk : x.length ^ (k + 1) = x.length ^ k * x.length := pow_succ x.length k
        have hn_le : x.length ≤ x.length ^ (k + 1) := by rw [hnk]; exact Nat.le_mul_of_pos_left x.length hpow_pos
        have hnk_le : x.length ^ k ≤ x.length ^ (k + 1) := by rw [hnk]; exact Nat.le_mul_of_pos_right (x.length ^ k) hn
        nlinarith
      refine ⟨s_init + s_main, htime, ?_, ?_⟩
      · rw [TypedTM.toDetTM_run, htot]; rfl
      · rw [TypedTM.toDetTM_run, htot]; exact ⟨rfl, ht2f⟩

/-- State type for the concrete `DetTM` computing `1^{2^n}` in `O(2^n)` steps via an `n`-bit
binary counter on Work Tape 1. -/
inductive ExpState : Type
  | init0
  | initWrite
  | initRewind
  | emit
  | inc
  | rewind
  deriving DecidableEq

/-- Explicit equivalence witnessing `Fintype ExpState`. -/
def ExpState.equivFin : ExpState ≃ Fin 6 where
  toFun
    | .init0 => 0
    | .initWrite => 1
    | .initRewind => 2
    | .emit => 3
    | .inc => 4
    | .rewind => 5
  invFun
    | ⟨0, _⟩ => .init0
    | ⟨1, _⟩ => .initWrite
    | ⟨2, _⟩ => .initRewind
    | ⟨3, _⟩ => .emit
    | ⟨4, _⟩ => .inc
    | ⟨5, _⟩ => .rewind
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype ExpState := Fintype.ofEquiv (Fin 6) ExpState.equivFin.symm

/-- Concrete `TypedTM` computing `1^{2^n}` on Work Tape 2 in `≤ 12 * 2^n + 12` steps. -/
def expTyped : TypedTM ExpState where
  q₀ := .init0
  δ q a w1 w2 :=
    match q with
    | .init0 => .step .initWrite .R w1 .S w2 .S
    | .initWrite =>
        match a with
        | .rightEnd => .step .initRewind .S .sep .L w2 .S
        | _ => .step .initWrite .R .zero .R w2 .S
    | .initRewind =>
        match w1 with
        | .blank => .step .emit .S w1 .R w2 .S
        | _ => .step .initRewind .S w1 .L w2 .S
    | .emit => .step .inc .S w1 .S .one .R
    | .inc =>
        match w1 with
        | .one => .step .inc .S .zero .R w2 .S
        | .zero => .step .rewind .S .one .L w2 .S
        | _ => .halt true
    | .rewind =>
        match w1 with
        | .blank => .step .emit .S w1 .R w2 .S
        | _ => .step .rewind .S w1 .L w2 .S

/-- Number of trailing 1-bits in binary representation of `v`. -/
def trailingOnes (v : ℕ) : ℕ :=
  if v % 2 = 1 then 1 + trailingOnes (v / 2) else 0
termination_by v

/-- Classic amortized binary-counter bound: `∑_{v < 2^n} trailingOnes v < 2^n`. -/
lemma sum_trailingOnes_lt (n : ℕ) :
    ∑ v ∈ Finset.range (2 ^ n), trailingOnes v < 2 ^ n := by
  induction n with
  | zero => rw [pow_zero, Finset.sum_range_one, trailingOnes]; decide
  | succ n ih =>
      rw [pow_succ']
      have hsplit : ∑ v ∈ Finset.range (2 * 2 ^ n), trailingOnes v =
          ∑ u ∈ Finset.range (2 ^ n), (trailingOnes (2 * u) + trailingOnes (2 * u + 1)) := by
        clear ih
        induction (2 ^ n) with
        | zero => simp
        | succ m ihm =>
            rw [show 2 * (m + 1) = (2 * m) + 1 + 1 by omega, Finset.sum_range_succ,
              Finset.sum_range_succ, ihm, Finset.sum_range_succ]
            ring
      rw [hsplit]
      have hterm : ∀ u, trailingOnes (2 * u) + trailingOnes (2 * u + 1) = 1 + trailingOnes u := by
        intro u
        have heven : trailingOnes (2 * u) = 0 := by rw [trailingOnes]; simp
        have hodd : trailingOnes (2 * u + 1) = 1 + trailingOnes u := by
          conv_lhs => rw [trailingOnes]
          have hmod : (2 * u + 1) % 2 = 1 := by omega
          have hdiv : (2 * u + 1) / 2 = u := by omega
          rw [if_pos hmod, hdiv]
        omega
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        mul_one]
      omega

/-- Binary-counter tape invariant for `expTyped` holding value `v < 2^n` in LSB-first order
at cells `0 .. n - 1`, `.sep` at cell `n`, and `.blank` elsewhere. -/
def binCounterCell (n v : ℕ) (p : ℤ) : WorkSym :=
  if p = (n : ℤ) then .sep
  else if 0 ≤ p ∧ p < (n : ℤ) then
    if (v / 2 ^ p.toNat) % 2 = 1 then .one else .zero
  else .blank

private lemma bit_lt_trailingOnes (v b : ℕ) (hb : b < trailingOnes v) :
    (v / 2 ^ b) % 2 = 1 := by
  induction v using Nat.strong_induction_on generalizing b with
  | h v ihv =>
      cases b with
      | zero =>
          simp only [pow_zero, Nat.div_one]
          unfold trailingOnes at hb
          split_ifs at hb with hodd
          · exact hodd
          · omega
      | succ b =>
          unfold trailingOnes at hb
          split_ifs at hb with hodd
          · rw [pow_succ', ← Nat.div_div_eq_div_mul]
            exact ihv (v / 2) (by omega) b (by omega)
          · omega

private lemma bit_at_trailingOnes (v : ℕ) : (v / 2 ^ trailingOnes v) % 2 = 0 := by
  induction v using Nat.strong_induction_on with
  | h v ihv =>
      conv_lhs => unfold trailingOnes
      split_ifs with hodd
      · rw [pow_add, pow_one, ← Nat.div_div_eq_div_mul]
        exact ihv (v / 2) (by omega)
      · simp only [pow_zero, Nat.div_one]; omega

private lemma trailingOnes_le_of_lt_pow2 {n v : ℕ} (hv : v < 2 ^ n) : trailingOnes v ≤ n := by
  by_contra hgt
  have hbitn : (v / 2 ^ n) % 2 = 1 := bit_lt_trailingOnes v n (by omega)
  rw [Nat.div_eq_of_lt hv] at hbitn; simp at hbitn

private lemma trailingOnes_eq_iff {n v : ℕ} (hv : v < 2 ^ n) :
    trailingOnes v = n ↔ v + 1 = 2 ^ n := by
  induction n generalizing v with
  | zero =>
      have hv0 : v = 0 := by omega
      subst hv0; rw [trailingOnes]; simp
  | succ n ihn =>
      rw [pow_succ'] at hv ⊢
      constructor
      · intro htr
        unfold trailingOnes at htr
        split_ifs at htr with hodd
        have := (ihn (v := v / 2) (by omega)).mp (by omega); omega
      · intro heq
        have hodd : v % 2 = 1 := by omega
        have htr' := (ihn (v := v / 2) (by omega)).mpr (by omega)
        rw [trailingOnes, if_pos hodd, htr']; omega

private lemma expTyped_rewind_state (x : List Bool) (isInit : Bool) (steps : ℕ) (p : ℤ)
    (ih : ℕ) (t1 t2 : ℤ → WorkSym) (h2 : ℤ) (hp : p = (steps : ℤ) - 1)
    (hne : ∀ z : ℤ, 0 ≤ z → z ≤ p → t1 z ≠ .blank) (hbl : t1 (-1) = .blank) :
    expTyped.runFrom x (.running (if isInit then .initRewind else .rewind) ih p t1 h2 t2)
      (steps + 1) = .running .emit ih 0 t1 h2 t2 := by
  induction steps generalizing p with
  | zero =>
      have hp_eq : p = -1 := by omega
      subst hp_eq
      cases isInit <;>
        simp [TypedTM.runFrom, TypedTM.step, expTyped, hbl, DetTM.moveInput, DetTM.moveWork]
  | succ steps ihs =>
      have hnep : t1 p ≠ .blank := hne p (by omega) (le_refl p)
      have hst : expTyped.step x (.running (if isInit then .initRewind else .rewind) ih p t1 h2 t2) =
          .running (if isInit then .initRewind else .rewind) ih (p - 1) t1 h2 t2 := by
        cases isInit <;>
          (simp only [TypedTM.step, expTyped, ↓reduceIte, Bool.false_eq_true];
           cases hw : t1 p with
           | blank => exact absurd hw hnep
           | zero | one | sep =>
               simp only [DetTM.moveInput, DetTM.moveWork]
               rw [← hw, update_self_eq, update_self_eq])
      rw [show steps + 1 + 1 = 1 + (steps + 1) by omega, TypedTM.runFrom_add, TypedTM.runFrom_one, hst]
      exact ihs (p - 1) (by omega) (fun z hz1 hz2 => hne z hz1 (by omega))

private lemma expTyped_init (x : List Bool) :
    expTyped.run x (2 * x.length + 3) =
      .running .emit (x.length + 1) 0 (binCounterCell x.length 0) 0 (fun _ => .blank) := by
  set n := x.length
  let prefZ : ℕ → ℤ → WorkSym := fun len p => if 0 ≤ p ∧ p < (len : ℤ) then .zero else .blank
  have hwrite : ∀ (rem pos : ℕ), pos + rem = n + 1 → 1 ≤ pos →
      expTyped.runFrom x (.running .initWrite pos ((pos - 1 : ℕ) : ℤ) (prefZ (pos - 1))
        0 (fun _ => .blank)) (rem + 1) =
        .running .initRewind (n + 1) ((n : ℤ) - 1) (binCounterCell n 0) 0 (fun _ => .blank) := by
    intro rem
    induction rem with
    | zero =>
        intro pos hsum _
        have hpos : pos = n + 1 := by omega
        subst hpos
        have hup : Function.update (prefZ n) (n : ℤ) .sep = binCounterCell n 0 := by
          funext p; by_cases hp : p = (n : ℤ)
          · subst hp; simp [binCounterCell]
          · simp [binCounterCell, prefZ, hp]
        have hrend : DetTM.readInput x (n + 1) = .rightEnd := readInput_at_end x
        rw [Nat.add_sub_cancel]
        simp only [TypedTM.runFrom, TypedTM.step, expTyped, hrend, DetTM.moveInput, DetTM.moveWork, hup]
        congr 1; exact update_self_eq (fun _ : ℤ => WorkSym.blank) 0
    | succ rem ihr =>
        intro pos hsum hpos1
        have hne : DetTM.readInput x pos ≠ .rightEnd := by
          rw [show pos = (pos - 1) + 1 by omega]; exact readInput_ne_rightEnd (by omega)
        have hup : Function.update (prefZ (pos - 1)) ((pos - 1 : ℕ) : ℤ) .zero =
            prefZ ((pos + 1) - 1) := by
          funext p; by_cases hp : p = ((pos - 1 : ℕ) : ℤ)
          · subst hp; rw [Function.update_self]; dsimp only [prefZ]; rw [if_pos (by omega)]
          · rw [Function.update_of_ne hp]; dsimp only [prefZ]
            have hiff : (0 ≤ p ∧ p < ((pos - 1 : ℕ) : ℤ)) ↔ (0 ≤ p ∧ p < (((pos + 1) - 1 : ℕ) : ℤ)) := by
              omega
            rw [if_congr hiff rfl rfl]
        have hst : expTyped.step x (.running .initWrite pos ((pos - 1 : ℕ) : ℤ) (prefZ (pos - 1))
            0 (fun _ => .blank)) =
            .running .initWrite (pos + 1) (((pos + 1) - 1 : ℕ) : ℤ) (prefZ ((pos + 1) - 1))
              0 (fun _ => .blank) := by
          simp only [TypedTM.step, expTyped]
          cases hri : DetTM.readInput x pos with
          | rightEnd => exact absurd hri hne
          | leftEnd | bit0 | bit1 =>
              simp only [DetTM.moveInput, DetTM.moveWork]
              have hmin : min (pos + 1) (n + 1) = pos + 1 := by omega
              rw [hmin, hup]
              congr 1
              · omega
              · exact update_self_eq _ _
        rw [show rem + 1 + 1 = 1 + (rem + 1) by omega, TypedTM.runFrom_add, TypedTM.runFrom_one, hst]
        exact ihr (pos + 1) (by omega) (by omega)
  have hst0 : expTyped.step x expTyped.initConfig =
      .running .initWrite 1 0 (fun _ => .blank) 0 (fun _ => .blank) := by
    simp [TypedTM.step, TypedTM.initConfig, expTyped, DetTM.moveInput, DetTM.moveWork]
  have hpref0 : prefZ 0 = fun _ => .blank := by funext p; simp [prefZ]
  have hwr := hwrite n 1 (by omega) (le_refl 1)
  simp only [Nat.sub_self, Nat.cast_zero, hpref0] at hwr
  have hrew := expTyped_rewind_state x true n ((n : ℤ) - 1) (n + 1) (binCounterCell n 0)
    (fun _ => .blank) 0 rfl
    (fun z hz1 hz2 => by unfold binCounterCell; split_ifs <;> first | decide | omega)
    (by unfold binCounterCell; simp)
  unfold TypedTM.run
  rw [show 2 * n + 3 = 1 + (n + 1) + (n + 1) by omega,
    TypedTM.runFrom_add expTyped x expTyped.initConfig (1 + (n + 1)) (n + 1),
    TypedTM.runFrom_add expTyped x expTyped.initConfig 1 (n + 1),
    TypedTM.runFrom_one, hst0, hwr]
  exact hrew

private lemma expTyped_inc_one (x : List Bool) (ih v : ℕ) (hv : v < 2 ^ x.length)
    (t2 : ℤ → WorkSym) :
    let t2' := Function.update t2 (v : ℤ) .one
    if v + 1 < 2 ^ x.length then
      expTyped.runFrom x (.running .emit ih 0 (binCounterCell x.length v) (v : ℤ) t2)
        (2 * trailingOnes v + 3) =
        .running .emit ih 0 (binCounterCell x.length (v + 1)) ((v + 1 : ℕ) : ℤ) t2'
    else
      ∃ h1' t1',
        expTyped.runFrom x (.running .emit ih 0 (binCounterCell x.length v) (v : ℤ) t2)
          (trailingOnes v + 2) =
          .halted true ih h1' t1' ((v + 1 : ℕ) : ℤ) t2' := by
  set n := x.length
  set K := trailingOnes v
  have hKle : K ≤ n := trailingOnes_le_of_lt_pow2 hv
  dsimp only
  let t2' := Function.update t2 (v : ℤ) .one
  have hemit : expTyped.step x (.running .emit ih 0 (binCounterCell n v) (v : ℤ) t2) =
      .running .inc ih 0 (binCounterCell n v) ((v + 1 : ℕ) : ℤ) t2' := by
    simp [TypedTM.step, expTyped, DetTM.moveInput, DetTM.moveWork, t2']
  let cleared : ℕ → ℤ → WorkSym := fun off p =>
    if 0 ≤ p ∧ p < (off : ℤ) then .zero else binCounterCell n v p
  have hflip : ∀ (r off : ℕ), off + r = K →
      expTyped.runFrom x (.running .inc ih (off : ℤ) (cleared off) ((v + 1 : ℕ) : ℤ) t2') r =
        .running .inc ih (K : ℤ) (cleared K) ((v + 1 : ℕ) : ℤ) t2' := by
    intro r
    induction r with
    | zero =>
        intro off hoff
        have hoff_eq : off = K := by omega
        rw [hoff_eq]; rfl
    | succ r ihr =>
        intro off hoff
        have hone : cleared off (off : ℤ) = .one := by
          dsimp only [cleared]; unfold binCounterCell
          rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
            if_pos (by rw [Int.toNat_natCast]; exact bit_lt_trailingOnes v off (by omega))]
        have hup : Function.update (cleared off) (off : ℤ) .zero = cleared (off + 1) := by
          funext p; by_cases hp : p = (off : ℤ)
          · subst hp; rw [Function.update_self]; dsimp only [cleared]; rw [if_pos (by omega)]
          · rw [Function.update_of_ne hp]; dsimp only [cleared]
            have hiff : (0 ≤ p ∧ p < (off : ℤ)) ↔ (0 ≤ p ∧ p < ((off + 1 : ℕ) : ℤ)) := by omega
            rw [if_congr hiff rfl rfl]
        have hst : expTyped.step x (.running .inc ih (off : ℤ) (cleared off) ((v + 1 : ℕ) : ℤ) t2') =
            .running .inc ih ((off + 1 : ℕ) : ℤ) (cleared (off + 1)) ((v + 1 : ℕ) : ℤ) t2' := by
          simp only [TypedTM.step, expTyped, hone, DetTM.moveInput, DetTM.moveWork, hup]
          congr 1
          exact update_self_eq _ _
        rw [show r + 1 = 1 + r by omega, TypedTM.runFrom_add, TypedTM.runFrom_one, hst]
        exact ihr (off + 1) (by omega)
  have hcl0 : cleared 0 = binCounterCell n v := by funext p; simp [cleared]
  have hflip0 : expTyped.runFrom x (.running .inc ih 0 (binCounterCell n v) ((v + 1 : ℕ) : ℤ) t2') K =
      .running .inc ih (K : ℤ) (cleared K) ((v + 1 : ℕ) : ℤ) t2' := by
    rw [← hcl0]; exact hflip K 0 (by omega)
  split_ifs with hlt
  · have hKlt : K < n := by have := (trailingOnes_eq_iff hv).mp; omega
    have hzeroK : cleared K (K : ℤ) = .zero := by
      dsimp only [cleared]; unfold binCounterCell
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
        if_neg (by rw [Int.toNat_natCast, bit_at_trailingOnes v]; omega)]
    have hbits_inc : ∀ (u b : ℕ),
        ((u + 1) / 2 ^ b) % 2 =
          if b < trailingOnes u then 0
          else if b = trailingOnes u then 1
          else (u / 2 ^ b) % 2 := by
      intro u
      induction u using Nat.strong_induction_on with
      | h u ihu =>
          intro b
          cases b with
          | zero => simp only [pow_zero, Nat.div_one]; unfold trailingOnes; split_ifs <;> omega
          | succ b =>
              by_cases hodd : u % 2 = 1
              · have htr : trailingOnes u = 1 + trailingOnes (u / 2) := by
                  conv_lhs => unfold trailingOnes
                  rw [if_pos hodd]
                rw [htr]
                have hdiv1 : (u + 1) / 2 = u / 2 + 1 := by omega
                rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv1, ihu (u / 2) (by omega) b,
                  ← Nat.div_div_eq_div_mul]
                split_ifs <;> omega
              · have htr : trailingOnes u = 0 := by
                  conv_lhs => unfold trailingOnes
                  rw [if_neg hodd]
                rw [htr]
                have hdiv1 : (u + 1) / 2 = u / 2 := by omega
                rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv1, ← Nat.div_div_eq_div_mul]
                simp
    have hupK : Function.update (cleared K) (K : ℤ) .one = binCounterCell n (v + 1) := by
      funext p
      by_cases hp : p = (K : ℤ)
      · subst hp
        rw [Function.update_self]; unfold binCounterCell
        rw [if_neg (by omega), if_pos (by omega), Int.toNat_natCast, hbits_inc v K]
        simp [K]
      · rw [Function.update_of_ne hp]
        dsimp only [cleared]; unfold binCounterCell
        by_cases hpn : p = (n : ℤ)
        · subst hpn
          rw [if_neg (by omega), if_pos rfl, if_pos rfl]
        · by_cases hbd : 0 ≤ p ∧ p < (n : ℤ)
          · have hbit := hbits_inc v p.toNat
            by_cases hltK : p < (K : ℤ)
            · have hltK_nat : p.toNat < trailingOnes v := by omega
              rw [if_pos ⟨hbd.1, hltK⟩, if_neg hpn, if_pos hbd, hbit, if_pos hltK_nat]
              rfl
            · have hgeK_nat : ¬ (p.toNat < trailingOnes v) := by omega
              have hneK_nat : p.toNat ≠ trailingOnes v := by omega
              rw [if_neg (by omega), if_neg hpn, if_pos hbd, if_neg hpn, if_pos hbd,
                hbit, if_neg hgeK_nat, if_neg hneK_nat]
          · rw [if_neg (by omega), if_neg hpn, if_neg hbd, if_neg hpn, if_neg hbd]
    have hinc_flip : expTyped.step x (.running .inc ih (K : ℤ) (cleared K) ((v + 1 : ℕ) : ℤ) t2') =
        .running .rewind ih ((K : ℤ) - 1) (binCounterCell n (v + 1)) ((v + 1 : ℕ) : ℤ) t2' := by
      simp [TypedTM.step, expTyped, hzeroK, DetTM.moveInput, DetTM.moveWork, hupK]
    have hrew := expTyped_rewind_state x false K ((K : ℤ) - 1) ih (binCounterCell n (v + 1)) t2'
      ((v + 1 : ℕ) : ℤ) rfl
      (fun z hz1 hz2 => by unfold binCounterCell; split_ifs <;> first | decide | omega)
      (by unfold binCounterCell; simp)
    rw [show 2 * K + 3 = 1 + K + 1 + (K + 1) by omega,
      TypedTM.runFrom_add expTyped x _ (1 + K + 1) (K + 1),
      TypedTM.runFrom_add expTyped x _ (1 + K) 1,
      TypedTM.runFrom_add expTyped x _ 1 K]
    simp_rw [TypedTM.runFrom_one]
    rw [hemit, hflip0, hinc_flip]
    exact hrew
  · have hKeq : K = n := (trailingOnes_eq_iff hv).mpr (by omega)
    have hsepK : cleared K (K : ℤ) = .sep := by
      dsimp only [cleared]; unfold binCounterCell; rw [if_neg (by omega), if_pos (by omega)]
    have hhalt_step : expTyped.step x (.running .inc ih (K : ℤ) (cleared K) ((v + 1 : ℕ) : ℤ) t2') =
        .halted true ih (K : ℤ) (cleared K) ((v + 1 : ℕ) : ℤ) t2' := by
      simp [TypedTM.step, expTyped, hsepK]
    refine ⟨(K : ℤ), cleared K, ?_⟩
    rw [show K + 2 = 1 + K + 1 by omega,
      TypedTM.runFrom_add expTyped x _ (1 + K) 1,
      TypedTM.runFrom_add expTyped x _ 1 K]
    simp_rw [TypedTM.runFrom_one]
    rw [hemit, hflip0, hhalt_step]

/-- `f(n) = 2^n` is concretely time-constructible (via an `n`-bit binary counter). -/
theorem isTimeConstructible_exp : IsTimeConstructible (fun n => 2 ^ n) := by
  refine ⟨expTyped.toDetTM, 12, fun x => ?_⟩
  have hrun_all : ∀ (M v : ℕ) (t2 : ℤ → WorkSym),
      v + M = 2 ^ x.length → 1 ≤ M →
      (∀ i : ℤ, t2 i = if 0 ≤ i ∧ i < (v : ℤ) then .one else .blank) →
      ∃ s ≤ ∑ u ∈ Finset.Ico v (2 ^ x.length), (2 * trailingOnes u + 3),
      ∃ h1' t1' t2',
        expTyped.runFrom x (.running .emit (x.length + 1) 0 (binCounterCell x.length v) (v : ℤ) t2) s =
          .halted true (x.length + 1) h1' t1' ((2 ^ x.length : ℕ) : ℤ) t2' ∧
        ∀ i : ℤ, t2' i = if 0 ≤ i ∧ i < ((2 ^ x.length : ℕ) : ℤ) then .one else .blank := by
    intro M
    induction M with
    | zero => intro _ _ _ hM; omega
    | succ M ihM =>
        intro v t2 hsum _ ht2
        have hv : v < 2 ^ x.length := by omega
        have hstep := expTyped_inc_one x (x.length + 1) v hv t2
        dsimp only at hstep
        let t2' := Function.update t2 (v : ℤ) .one
        have ht2' : ∀ i : ℤ, t2' i = if 0 ≤ i ∧ i < ((v + 1 : ℕ) : ℤ) then .one else .blank := by
          intro i; by_cases hi : i = (v : ℤ)
          · subst hi; simp [t2']
          · simp only [t2', Function.update, hi, ht2]
            have hiff : (0 ≤ i ∧ i < (v : ℤ)) ↔ (0 ≤ i ∧ i < ((v + 1 : ℕ) : ℤ)) := by omega
            simp [hiff]
        by_cases hM0 : M = 0
        · subst hM0
          have hv1 : v + 1 = 2 ^ x.length := by omega
          rw [if_neg (by omega)] at hstep
          rcases hstep with ⟨h1', t1', hhalt⟩
          have hIco : Finset.Ico v (2 ^ x.length) = {v} := by
            rw [← hv1]; exact Nat.Ico_succ_singleton v
          refine ⟨trailingOnes v + 2, ?_, h1', t1', t2', ?_, ?_⟩
          · rw [hIco, Finset.sum_singleton]; omega
          · rwa [← hv1]
          · rwa [← hv1]
        · rw [if_pos (by omega)] at hstep
          rcases ihM (v + 1) t2' (by omega) (by omega) ht2' with
            ⟨s_rest, hs_rest, h1', t1f, t2f, hrun_rest, ht2f⟩
          refine ⟨(2 * trailingOnes v + 3) + s_rest, ?_, h1', t1f, t2f, ?_, ht2f⟩
          · have hIco : ∑ u ∈ Finset.Ico v (2 ^ x.length), (2 * trailingOnes u + 3) =
                (2 * trailingOnes v + 3) +
                  ∑ u ∈ Finset.Ico (v + 1) (2 ^ x.length), (2 * trailingOnes u + 3) :=
              Finset.sum_eq_sum_Ico_succ_bot hv (fun u => 2 * trailingOnes u + 3)
            omega
          · rw [TypedTM.runFrom_add, hstep]; exact hrun_rest
  rcases hrun_all (2 ^ x.length) 0 (fun _ => .blank) (by omega) Nat.one_le_two_pow
      (by intro i; simp) with
    ⟨s_main, hs_main, h1', t1f, t2f, hrun_main, ht2f⟩
  have hsum_bd : ∑ u ∈ Finset.Ico 0 (2 ^ x.length), (2 * trailingOnes u + 3) ≤ 5 * 2 ^ x.length := by
    rw [Nat.Ico_zero_eq_range, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_range, smul_eq_mul]
    have htr := sum_trailingOnes_lt x.length
    omega
  have hn_le : x.length ≤ 2 ^ x.length := Nat.le_of_lt Nat.lt_two_pow_self
  have htot : expTyped.run x ((2 * x.length + 3) + s_main) =
      .halted true (x.length + 1) h1' t1f ((2 ^ x.length : ℕ) : ℤ) t2f := by
    unfold TypedTM.run
    rw [TypedTM.runFrom_add]
    change expTyped.runFrom x (expTyped.run x (2 * x.length + 3)) s_main = _
    rw [expTyped_init x]
    exact hrun_main
  refine ⟨(2 * x.length + 3) + s_main, by dsimp only; omega, ?_, ?_⟩
  · rw [TypedTM.toDetTM_run, htot]; rfl
  · rw [TypedTM.toDetTM_run, htot]; exact ⟨rfl, ht2f⟩

/-- `f(n) = 2^n` is concretely space-constructible. -/
theorem isSpaceConstructible_exp : IsSpaceConstructible (fun n => 2 ^ n) :=
  isTimeConstructible_exp.isSpaceConstructible

/-! ### Section 5: Multi-Tape Virtual Machine (`MultiTM`) and Verified Concrete Compiler -/

/-- 5-symbol virtual tape alphabet `{blank, zero, one, sep, bound}`. -/
inductive MSym : Type
  | blank
  | zero
  | one
  | sep
  | bound
  deriving DecidableEq, Repr

/-- Explicit equivalence `MSym ≃ Fin 5`. -/
def MSym.equivFin : MSym ≃ Fin 5 where
  toFun
    | .blank => 0
    | .zero => 1
    | .one => 2
    | .sep => 3
    | .bound => 4
  invFun
    | ⟨0, _⟩ => .blank
    | ⟨1, _⟩ => .zero
    | ⟨2, _⟩ => .one
    | ⟨3, _⟩ => .sep
    | ⟨4, _⟩ => .bound
  left_inv a := by cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype MSym := Fintype.ofEquiv (Fin 5) MSym.equivFin.symm

/-- Single transition action of a `MultiTM Q k` (read-only input + aux Work Tape 2 + `k` virtual
work tapes over `MSym`). -/
inductive MultiAction (Q : Type) (k : ℕ) : Type
  | halt (out : Bool)
  | step (next : Q) (inDir : Dir) (w2 : WorkSym) (d2 : Dir)
      (writes : Fin k → MSym) (dirs : Fin k → Dir)

/-- Concrete deterministic machine with read-only input tape, optional auxiliary Work Tape 2,
and `k` virtual read-write work tapes over `MSym`. -/
structure MultiTM (Q : Type) (k : ℕ) where
  q₀ : Q
  δ : Q → InputSym → WorkSym → (Fin k → MSym) → MultiAction Q k

namespace MultiTM

/-- Configuration of a `MultiTM Q k`. -/
inductive MConfig (Q : Type) (k : ℕ) : Type
  | running (q : Q) (inHead : ℕ) (heads : Fin k → ℤ) (tapes : Fin k → ℤ → MSym)
      (h2 : ℤ) (t2 : ℤ → WorkSym)
  | halted (out : Bool) (inHead : ℕ) (heads : Fin k → ℤ) (tapes : Fin k → ℤ → MSym)
      (h2 : ℤ) (t2 : ℤ → WorkSym)

def MConfig.heads {Q : Type} {k : ℕ} : MConfig Q k → (Fin k → ℤ)
  | .running _ _ h _ _ _ => h
  | .halted _ _ h _ _ _ => h

def MConfig.h2 {Q : Type} {k : ℕ} : MConfig Q k → ℤ
  | .running _ _ _ _ h2 _ => h2
  | .halted _ _ _ _ h2 _ => h2

def MConfig.output? {Q : Type} {k : ℕ} : MConfig Q k → Option Bool
  | .running .. => none
  | .halted out .. => some out

def MConfig.virtSpaceAt {Q : Type} {k : ℕ} (c : MConfig Q k) : ℕ :=
  Finset.univ.sup fun j : Fin k => (c.heads j).natAbs

lemma MConfig.head_natAbs_le_virtSpaceAt {Q : Type} {k : ℕ} (c : MConfig Q k) (j : Fin k) :
    (c.heads j).natAbs ≤ c.virtSpaceAt :=
  Finset.le_sup (f := fun i : Fin k => (c.heads i).natAbs) (Finset.mem_univ j)

def step {Q : Type} {k : ℕ} (M : MultiTM Q k) (x : List Bool) : MConfig Q k → MConfig Q k
  | .halted out ih h ts h2 t2 => .halted out ih h ts h2 t2
  | .running q ih h ts h2 t2 =>
      match M.δ q (DetTM.readInput x ih) (t2 h2) (fun j => ts j (h j)) with
      | .halt out => .halted out ih h ts h2 t2
      | .step q' inDir nw2 d2 writes dirs =>
          .running q' (DetTM.moveInput x.length ih inDir)
            (fun j => DetTM.moveWork (h j) (dirs j))
            (fun j => Function.update (ts j) (h j) (writes j))
            (DetTM.moveWork h2 d2)
            (Function.update t2 h2 nw2)

def runFrom {Q : Type} {k : ℕ} (M : MultiTM Q k) (x : List Bool) :
    MConfig Q k → ℕ → MConfig Q k
  | c, 0 => c
  | c, t + 1 => M.runFrom x (M.step x c) t

lemma runFrom_add {Q : Type} {k : ℕ} (M : MultiTM Q k) (x : List Bool)
    (c : MConfig Q k) (a b : ℕ) :
    M.runFrom x c (a + b) = M.runFrom x (M.runFrom x c a) b := by
  induction a generalizing c with
  | zero => simp [runFrom]
  | succ a ih => rw [Nat.succ_add, runFrom, runFrom]; exact ih (M.step x c)

lemma runFrom_one {Q : Type} {k : ℕ} (M : MultiTM Q k) (x : List Bool) (c : MConfig Q k) :
    M.runFrom x c 1 = M.step x c := rfl

lemma runFrom_halted {Q : Type} {k : ℕ} (M : MultiTM Q k) (x : List Bool)
    (out : Bool) (ih : ℕ) (h : Fin k → ℤ) (ts : Fin k → ℤ → MSym)
    (h2 : ℤ) (t2 : ℤ → WorkSym) (t : ℕ) :
    M.runFrom x (.halted out ih h ts h2 t2) t = .halted out ih h ts h2 t2 := by
  induction t with
  | zero => rfl
  | succ t iht => simpa [runFrom, step] using iht

/-- A `MultiTM` is passive on Work Tape 2 if its transitions never modify Work Tape 2
or move Work Tape 2's head. -/
def MTape2Passive {Q : Type} {k : ℕ} (M : MultiTM Q k) : Prop :=
  ∀ q a w2 syms q' inDir nw2 d2 writes dirs,
    M.δ q a w2 syms = .step q' inDir nw2 d2 writes dirs → nw2 = w2 ∧ d2 = .S

end MultiTM

/-- Width of a single virtual-cell block on physical Work Tape 1 (`1` marker + `4` cells/tape). -/
def blockWidth (k : ℕ) : ℕ := 1 + 4 * k

/-- Encode an `MSym` into 3 non-blank `WorkSym` cells over `{zero, one}`. -/
def encodeMSym : MSym → WorkSym × WorkSym × WorkSym
  | .blank => (.zero, .zero, .zero)
  | .zero => (.zero, .zero, .one)
  | .one => (.zero, .one, .zero)
  | .sep => (.zero, .one, .one)
  | .bound => (.one, .zero, .zero)

/-- Left inverse of `encodeMSym`. -/
def decodeMSym : WorkSym × WorkSym × WorkSym → MSym
  | (.zero, .zero, .zero) => .blank
  | (.zero, .zero, .one) => .zero
  | (.zero, .one, .zero) => .one
  | (.zero, .one, .one) => .sep
  | (.one, .zero, .zero) => .bound
  | _ => .blank

lemma decodeMSym_encodeMSym (s : MSym) : decodeMSym (encodeMSym s) = s := by
  cases s <;> rfl

/-- Contents of one virtual column across `k` tapes: `(isHeadHere, symHere)` for each tape. -/
abbrev BlockData (k : ℕ) := Fin k → Bool × MSym

/-- Encode a `BlockData k` into `blockWidth k` non-blank `WorkSym` cells. -/
def encodeBlock {k : ℕ} (b : BlockData k) (i : Fin (blockWidth k)) : WorkSym :=
  if i.val = 0 then .sep
  else
    let j : ℕ := (i.val - 1) / 4
    let r : ℕ := (i.val - 1) % 4
    if hj : j < k then
      match r with
      | 0 => if (b ⟨j, hj⟩).1 then .one else .zero
      | 1 => (encodeMSym (b ⟨j, hj⟩).2).1
      | 2 => (encodeMSym (b ⟨j, hj⟩).2).2.1
      | _ => (encodeMSym (b ⟨j, hj⟩).2).2.2
    else .sep

/-- Decode `blockWidth k` cells back into a `BlockData k`. -/
def decodeBlock {k : ℕ} (buf : Fin (blockWidth k) → WorkSym) : BlockData k :=
  fun j =>
    (buf ⟨1 + 4 * j.val, by unfold blockWidth; omega⟩ == .one,
     decodeMSym
       (buf ⟨1 + 4 * j.val + 1, by unfold blockWidth; omega⟩,
        buf ⟨1 + 4 * j.val + 2, by unfold blockWidth; omega⟩,
        buf ⟨1 + 4 * j.val + 3, by unfold blockWidth; omega⟩))

lemma encodeBlock_ne_blank {k : ℕ} (b : BlockData k) (i : Fin (blockWidth k)) :
    encodeBlock b i ≠ .blank := by
  unfold encodeBlock
  by_cases hi0 : i.val = 0
  · rw [if_pos hi0]; decide
  · rw [if_neg hi0]; dsimp only
    by_cases hj : (i.val - 1) / 4 < k
    · rw [dif_pos hj]
      rcases b ⟨(i.val - 1) / 4, hj⟩ with ⟨hb, hs⟩
      dsimp only
      generalize (i.val - 1) % 4 = r
      cases r with
      | zero => change (if hb then WorkSym.one else WorkSym.zero) ≠ WorkSym.blank; cases hb <;> decide
      | succ r1 =>
          cases r1 with
          | zero => change (encodeMSym hs).1 ≠ WorkSym.blank; cases hs <;> decide
          | succ r2 =>
              cases r2 with
              | zero => change (encodeMSym hs).2.1 ≠ WorkSym.blank; cases hs <;> decide
              | succ r3 => change (encodeMSym hs).2.2 ≠ WorkSym.blank; cases hs <;> decide
    · rw [dif_neg hj]; decide

lemma decodeBlock_encodeBlock {k : ℕ} (b : BlockData k) :
    decodeBlock (encodeBlock b) = b := by
  funext j
  unfold decodeBlock encodeBlock
  have h0_ne : 1 + 4 * j.val ≠ 0 := by omega
  have h1_ne : 1 + 4 * j.val + 1 ≠ 0 := by omega
  have h2_ne : 1 + 4 * j.val + 2 ≠ 0 := by omega
  have h3_ne : 1 + 4 * j.val + 3 ≠ 0 := by omega
  have hd0 : (1 + 4 * j.val - 1) / 4 = j.val := by omega
  have hr0 : (1 + 4 * j.val - 1) % 4 = 0 := by omega
  have hd1 : (1 + 4 * j.val + 1 - 1) / 4 = j.val := by omega
  have hr1 : (1 + 4 * j.val + 1 - 1) % 4 = 1 := by omega
  have hd2 : (1 + 4 * j.val + 2 - 1) / 4 = j.val := by omega
  have hr2 : (1 + 4 * j.val + 2 - 1) % 4 = 2 := by omega
  have hd3 : (1 + 4 * j.val + 3 - 1) / 4 = j.val := by omega
  have hr3 : (1 + 4 * j.val + 3 - 1) % 4 = 3 := by omega
  simp only [h0_ne, h1_ne, h2_ne, h3_ne, ↓reduceIte, ↓reduceDIte, hd0, hr0, hd1, hr1, hd2, hr2,
    hd3, hr3, j.isLt, Fin.eta]
  cases hbj : b j with
  | mk hb hs =>
      simp only
      cases hb <;> simp [decodeMSym_encodeMSym]

/-- Block-structured Work Tape 1 layout for active virtual interval `[lo, hi]` with column map `B`. -/
def cellAt {k : ℕ} (lo hi : ℤ) (B : ℤ → BlockData k) (p : ℤ) : WorkSym :=
  let W : ℤ := (blockWidth k : ℤ)
  if lo * W ≤ p ∧ p < (hi + 1) * W then
    let c := p / W
    let off := (p % W).toNat
    if hoff : off < blockWidth k then encodeBlock (B c) ⟨off, hoff⟩ else .blank
  else .blank

/-- Canonical column map for virtual heads `heads` and tapes `tapes`. -/
def mkBlocks {k : ℕ} (heads : Fin k → ℤ) (tapes : Fin k → ℤ → MSym) : ℤ → BlockData k :=
  fun c j => (decide (heads j = c), tapes j c)

private lemma cellAt_at {k : ℕ} {lo hi c : ℤ} {B : ℤ → BlockData k}
    (hc1 : lo ≤ c) (hc2 : c ≤ hi) (i : Fin (blockWidth k)) :
    cellAt lo hi B (c * (blockWidth k : ℤ) + (i.val : ℤ)) = encodeBlock (B c) i := by
  let W : ℕ := blockWidth k
  have hWpos : (0 : ℤ) < (W : ℤ) := by dsimp only [W, blockWidth]; omega
  have hbd1 : lo * (W : ℤ) ≤ c * (W : ℤ) + (i.val : ℤ) := by nlinarith [i.isLt]
  have hbd2 : c * (W : ℤ) + (i.val : ℤ) < (hi + 1) * (W : ℤ) := by nlinarith [i.isLt]
  have hdiv : (c * (W : ℤ) + (i.val : ℤ)) / (W : ℤ) = c := by
    rw [Int.add_comm, Int.add_mul_ediv_right _ _ (by omega),
      Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast i.isLt), Int.zero_add]
  have hmod : (c * (W : ℤ) + (i.val : ℤ)) % (W : ℤ) = (i.val : ℤ) := by
    rw [Int.add_comm, Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast i.isLt)]
  dsimp only [cellAt]
  rw [if_pos ⟨hbd1, hbd2⟩, hdiv, hmod, Int.toNat_natCast, dif_pos i.isLt]

private lemma cellAt_ne_blank {k : ℕ} {lo hi p : ℤ} {B : ℤ → BlockData k}
    (hp1 : lo * (blockWidth k : ℤ) ≤ p) (hp2 : p < (hi + 1) * (blockWidth k : ℤ)) :
    cellAt lo hi B p ≠ .blank := by
  set W : ℕ := blockWidth k
  have hWpos : (0 : ℤ) < (W : ℤ) := by unfold W blockWidth; omega
  unfold cellAt
  change (if lo * (W : ℤ) ≤ p ∧ p < (hi + 1) * (W : ℤ) then _ else WorkSym.blank) ≠ WorkSym.blank
  rw [if_pos ⟨hp1, hp2⟩]
  dsimp only
  have hmod_nonneg : 0 ≤ p % (W : ℤ) := Int.emod_nonneg p (by omega)
  have hmod_lt : p % (W : ℤ) < (W : ℤ) := Int.emod_lt_of_pos p hWpos
  have hoff : (p % (W : ℤ)).toNat < W := by omega
  rw [dif_pos hoff]
  exact encodeBlock_ne_blank _ _

private lemma cellAt_blank_left {k : ℕ} {lo hi p : ℤ} {B : ℤ → BlockData k}
    (hp : p < lo * (blockWidth k : ℤ)) : cellAt lo hi B p = .blank := by
  unfold cellAt; dsimp only; rw [if_neg (by omega)]

private lemma cellAt_blank_right {k : ℕ} {lo hi p : ℤ} {B : ℤ → BlockData k}
    (hp : (hi + 1) * (blockWidth k : ℤ) ≤ p) : cellAt lo hi B p = .blank := by
  unfold cellAt; dsimp only; rw [if_neg (by omega)]

private lemma cellAt_update_block {k : ℕ} {lo hi c : ℤ} {B : ℤ → BlockData k}
    (hc1 : lo ≤ c) (hc2 : c ≤ hi) (newB : BlockData k) :
    (fun p : ℤ =>
      if h : c * (blockWidth k : ℤ) ≤ p ∧ p < (c + 1) * (blockWidth k : ℤ) then
        encodeBlock newB ⟨(p - c * (blockWidth k : ℤ)).toNat, by
          have : (c + 1) * (blockWidth k : ℤ) = c * (blockWidth k : ℤ) + (blockWidth k : ℤ) := by ring
          omega⟩
      else cellAt lo hi B p) =
    cellAt lo hi (Function.update B c newB) := by
  set W : ℕ := blockWidth k
  have hWpos : (0 : ℤ) < (W : ℤ) := by unfold W blockWidth; omega
  funext p
  by_cases h : c * (W : ℤ) ≤ p ∧ p < (c + 1) * (W : ℤ)
  · rw [dif_pos h]
    set off : ℕ := (p - c * (W : ℤ)).toNat
    have hmul : (c + 1) * (W : ℤ) = c * (W : ℤ) + (W : ℤ) := by ring
    have hoff : off < W := by omega
    have hp_eq : p = c * (W : ℤ) + (off : ℤ) := by omega
    conv_rhs => rw [hp_eq]
    rw [cellAt_at hc1 hc2 ⟨off, hoff⟩, Function.update_self]
  · rw [dif_neg h]
    unfold cellAt; dsimp only
    by_cases hbd : lo * (W : ℤ) ≤ p ∧ p < (hi + 1) * (W : ℤ)
    · rw [if_pos hbd, if_pos hbd]
      have hne : p / (W : ℤ) ≠ c := by
        intro heq
        have hdm := Int.ediv_mul_add_emod p (W : ℤ)
        have hm1 : 0 ≤ p % (W : ℤ) := Int.emod_nonneg p (by omega)
        have hm2 : p % (W : ℤ) < (W : ℤ) := Int.emod_lt_of_pos p hWpos
        rw [heq] at hdm
        apply h; constructor <;> nlinarith
      rw [Function.update_of_ne hne]
    · rw [if_neg hbd, if_neg hbd]

private lemma cellAt_extend_right {k : ℕ} {lo hi : ℤ} {B : ℤ → BlockData k}
    (hle : lo ≤ hi + 1) (newB : BlockData k) :
    (fun p : ℤ =>
      if h : (hi + 1) * (blockWidth k : ℤ) ≤ p ∧ p < (hi + 2) * (blockWidth k : ℤ) then
        encodeBlock newB ⟨(p - (hi + 1) * (blockWidth k : ℤ)).toNat, by
          have : (hi + 2) * (blockWidth k : ℤ) = (hi + 1) * (blockWidth k : ℤ) + (blockWidth k : ℤ) := by ring
          omega⟩
      else cellAt lo hi B p) =
    cellAt lo (hi + 1) (Function.update B (hi + 1) newB) := by
  set W : ℕ := blockWidth k
  have hWpos : (0 : ℤ) < (W : ℤ) := by unfold W blockWidth; omega
  funext p
  by_cases h : (hi + 1) * (W : ℤ) ≤ p ∧ p < (hi + 2) * (W : ℤ)
  · rw [dif_pos h]
    set off : ℕ := (p - (hi + 1) * (W : ℤ)).toNat
    have hmul : (hi + 2) * (W : ℤ) = (hi + 1) * (W : ℤ) + (W : ℤ) := by ring
    have hoff : off < W := by omega
    have hp_eq : p = (hi + 1) * (W : ℤ) + (off : ℤ) := by omega
    conv_rhs => rw [hp_eq]
    rw [cellAt_at hle (le_refl (hi + 1)) ⟨off, hoff⟩, Function.update_self]
  · rw [dif_neg h]
    unfold cellAt; dsimp only
    by_cases hbd : lo * (W : ℤ) ≤ p ∧ p < (hi + 1) * (W : ℤ)
    · have hbd' : lo * (W : ℤ) ≤ p ∧ p < (hi + 1 + 1) * (W : ℤ) := ⟨hbd.1, by nlinarith⟩
      rw [if_pos hbd, if_pos hbd']
      have hne : p / (W : ℤ) ≠ hi + 1 := by
        intro heq
        have hdm := Int.ediv_mul_add_emod p (W : ℤ)
        have hm1 : 0 ≤ p % (W : ℤ) := Int.emod_nonneg p (by omega)
        rw [heq] at hdm
        nlinarith
      rw [Function.update_of_ne hne]
    · have hbd' : ¬ (lo * (W : ℤ) ≤ p ∧ p < (hi + 1 + 1) * (W : ℤ)) := by
        intro h2
        apply h
        have hge : (hi + 1) * (W : ℤ) ≤ p := by
          by_contra hlt; exact hbd ⟨h2.1, by omega⟩
        exact ⟨hge, by nlinarith⟩
      rw [if_neg hbd, if_neg hbd']

private lemma cellAt_extend_left {k : ℕ} {lo hi : ℤ} {B : ℤ → BlockData k}
    (hle : lo - 1 ≤ hi) (newB : BlockData k) :
    (fun p : ℤ =>
      if h : (lo - 1) * (blockWidth k : ℤ) ≤ p ∧ p < lo * (blockWidth k : ℤ) then
        encodeBlock newB ⟨(p - (lo - 1) * (blockWidth k : ℤ)).toNat, by
          have : lo * (blockWidth k : ℤ) = (lo - 1) * (blockWidth k : ℤ) + (blockWidth k : ℤ) := by ring
          omega⟩
      else cellAt lo hi B p) =
    cellAt (lo - 1) hi (Function.update B (lo - 1) newB) := by
  set W : ℕ := blockWidth k
  have hWpos : (0 : ℤ) < (W : ℤ) := by unfold W blockWidth; omega
  funext p
  by_cases h : (lo - 1) * (W : ℤ) ≤ p ∧ p < lo * (W : ℤ)
  · rw [dif_pos h]
    set off : ℕ := (p - (lo - 1) * (W : ℤ)).toNat
    have hmul : lo * (W : ℤ) = (lo - 1) * (W : ℤ) + (W : ℤ) := by ring
    have hoff : off < W := by omega
    have hp_eq : p = (lo - 1) * (W : ℤ) + (off : ℤ) := by omega
    conv_rhs => rw [hp_eq]
    rw [cellAt_at (le_refl (lo - 1)) hle ⟨off, hoff⟩, Function.update_self]
  · rw [dif_neg h]
    unfold cellAt; dsimp only
    by_cases hbd : lo * (W : ℤ) ≤ p ∧ p < (hi + 1) * (W : ℤ)
    · have hbd' : (lo - 1) * (W : ℤ) ≤ p ∧ p < (hi + 1) * (W : ℤ) := ⟨by nlinarith, hbd.2⟩
      rw [if_pos hbd, if_pos hbd']
      have hne : p / (W : ℤ) ≠ lo - 1 := by
        intro heq
        have hdm := Int.ediv_mul_add_emod p (W : ℤ)
        have hm2 : p % (W : ℤ) < (W : ℤ) := Int.emod_lt_of_pos p hWpos
        rw [heq] at hdm
        nlinarith
      rw [Function.update_of_ne hne]
    · have hbd' : ¬ ((lo - 1) * (W : ℤ) ≤ p ∧ p < (hi + 1) * (W : ℤ)) := by
        intro h2
        apply h
        have hlt : p < lo * (W : ℤ) := by
          by_contra hge; exact hbd ⟨by omega, h2.2⟩
        exact ⟨h2.1, hlt⟩
      rw [if_neg hbd, if_neg hbd']

/-- Finite control state of the verified concrete compiler `compileToTape1`. -/
inductive CompileState (Q : Type) (k : ℕ) : Type
  | initWrite (i : Fin (blockWidth k))
  | initRewind (i : Fin (blockWidth k))
  | p1Check (q : Q) (syms : Fin k → MSym)
  | p1Read (q : Q) (syms : Fin k → MSym) (i : Fin (blockWidth k)) (buf : Fin (blockWidth k) → WorkSym)
  | p1Rewind (q : Q) (writes : Fin k → MSym) (dirs : Fin k → Dir)
  | p2Check (q : Q) (writes : Fin k → MSym) (dirs : Fin k → Dir) (carryR : Fin k → Bool)
  | p2Read (q : Q) (writes : Fin k → MSym) (dirs : Fin k → Dir) (carryR : Fin k → Bool)
      (i : Fin (blockWidth k)) (buf : Fin (blockWidth k) → WorkSym)
  | p2Write (q : Q) (writes : Fin k → MSym) (dirs : Fin k → Dir) (carryR : Fin k → Bool)
      (i : Fin (blockWidth k)) (buf : Fin (blockWidth k) → WorkSym)
  | p2Skip (q : Q) (writes : Fin k → MSym) (dirs : Fin k → Dir) (carryR : Fin k → Bool)
      (i : Fin (blockWidth k))
  | p2Extend (q : Q) (dirs : Fin k → Dir) (buf : Fin (blockWidth k) → WorkSym) (i : Fin (blockWidth k))
  | p3Check (q : Q) (dirs : Fin k → Dir) (carryL : Fin k → Bool)
  | p3Read (q : Q) (dirs : Fin k → Dir) (carryL : Fin k → Bool)
      (i : Fin (blockWidth k)) (buf : Fin (blockWidth k) → WorkSym)
  | p3Write (q : Q) (dirs : Fin k → Dir) (carryL : Fin k → Bool)
      (i : Fin (blockWidth k)) (buf : Fin (blockWidth k) → WorkSym)
  | p3Skip (q : Q) (dirs : Fin k → Dir) (carryL : Fin k → Bool) (i : Fin (blockWidth k))
  | p3Extend (q : Q) (buf : Fin (blockWidth k) → WorkSym) (i : Fin (blockWidth k))
  deriving DecidableEq

/-- Flat injection witnessing `Fintype (CompileState Q k)` whenever `[Fintype Q]`. -/
def CompileState.toTuple {Q : Type} {k : ℕ} :
    CompileState Q k →
      Fin 15 × Option Q × (Fin k → MSym) × (Fin k → Dir) × (Fin k → Bool) ×
        Fin (blockWidth k) × (Fin (blockWidth k) → WorkSym) :=
  let i0 : Fin (blockWidth k) := ⟨0, by unfold blockWidth; omega⟩
  let m0 : Fin k → MSym := fun _ => .blank
  let d0 : Fin k → Dir := fun _ => .S
  let c0 : Fin k → Bool := fun _ => false
  let b0 : Fin (blockWidth k) → WorkSym := fun _ => .blank
  fun
  | .initWrite i => (0, none, m0, d0, c0, i, b0)
  | .initRewind i => (1, none, m0, d0, c0, i, b0)
  | .p1Check q s => (2, some q, s, d0, c0, i0, b0)
  | .p1Read q s i b => (3, some q, s, d0, c0, i, b)
  | .p1Rewind q w d => (4, some q, w, d, c0, i0, b0)
  | .p2Check q w d c => (5, some q, w, d, c, i0, b0)
  | .p2Read q w d c i b => (6, some q, w, d, c, i, b)
  | .p2Write q w d c i b => (7, some q, w, d, c, i, b)
  | .p2Skip q w d c i => (8, some q, w, d, c, i, b0)
  | .p2Extend q d b i => (9, some q, m0, d, c0, i, b)
  | .p3Check q d c => (10, some q, m0, d, c, i0, b0)
  | .p3Read q d c i b => (11, some q, m0, d, c, i, b)
  | .p3Write q d c i b => (12, some q, m0, d, c, i, b)
  | .p3Skip q d c i => (13, some q, m0, d, c, i, b0)
  | .p3Extend q b i => (14, some q, m0, d0, c0, i, b)

lemma CompileState.toTuple_injective {Q : Type} {k : ℕ} :
    Function.Injective (@CompileState.toTuple Q k) := by
  intro a b h
  cases a <;> cases b <;>
    (have htag := congrArg Prod.fst h;
     dsimp only [CompileState.toTuple] at htag;
     first
     | exact absurd htag (by decide)
     | (simp only [CompileState.toTuple, Prod.mk.injEq, Option.some.injEq, true_and, and_true] at h;
        first
        | (subst h; rfl)
        | (rcases h with ⟨rfl, rfl⟩; rfl)
        | (rcases h with ⟨rfl, rfl, rfl⟩; rfl)
        | (rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl)
        | (rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl)
        | (rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl)))

noncomputable instance {Q : Type} [Fintype Q] (k : ℕ) : Fintype (CompileState Q k) :=
  Fintype.ofInjective CompileState.toTuple CompileState.toTuple_injective

/-- Pass-2 block update transformation (handles writes, stays, and right-moving heads). -/
def pass2Update {k : ℕ} (writes : Fin k → MSym) (dirs : Fin k → Dir) (carryR : Fin k → Bool)
    (bd : BlockData k) : BlockData k × (Fin k → Bool) :=
  (fun j =>
    (match dirs j with
     | .R => carryR j
     | .S => (bd j).1
     | .L => (bd j).1,
     if (bd j).1 then writes j else (bd j).2),
   fun j => (bd j).1 && decide (dirs j = .R))

/-- Pass-3 block update transformation (handles left-moving heads). -/
def pass3Update {k : ℕ} (dirs : Fin k → Dir) (carryL : Fin k → Bool)
    (bd : BlockData k) : BlockData k × (Fin k → Bool) :=
  (fun j => (if dirs j = .L then carryL j else (bd j).1, (bd j).2),
   fun j => (bd j).1 && decide (dirs j = .L))

/-- Concrete `TypedTM` implementing the 4-pass block-scanning compiler of `M : MultiTM Q k`
onto physical Work Tape 1 (preserving Work Tape 2 whenever `M` is `MTape2Passive`). -/
def compileTyped {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ} (M : MultiTM Q k) :
    TypedTM (CompileState Q k) where
  q₀ := .initWrite ⟨0, by unfold blockWidth; omega⟩
  δ q a w1 w2 :=
    let W := blockWidth k
    have hW : 0 < W := by unfold W blockWidth; omega
    match q with
    | .initWrite i =>
        let sym := encodeBlock (fun _ : Fin k => (true, MSym.blank)) i
        if h : i.val + 1 < W then
          .step (.initWrite ⟨i.val + 1, h⟩) .S sym .R w2 .S
        else
          .step (.initRewind ⟨W - 1, by omega⟩) .S sym .S w2 .S
    | .initRewind i =>
        if h : 0 < i.val then
          .step (.initRewind ⟨i.val - 1, by omega⟩) .S w1 .L w2 .S
        else
          .step (.p1Check M.q₀ (fun _ => .blank)) .S w1 .S w2 .S
    | .p1Check qm syms =>
        match w1 with
        | .blank =>
            match M.δ qm a w2 syms with
            | .halt out => .halt out
            | .step q' inDir nw2 d2 writes dirs =>
                .step (.p1Rewind q' writes dirs) inDir .blank .L nw2 d2
        | _ =>
            .step (.p1Read qm syms ⟨0, hW⟩ (fun _ => .blank)) .S w1 .S w2 .S
    | .p1Read qm syms i buf =>
        let buf' := Function.update buf i w1
        if h : i.val + 1 < W then
          .step (.p1Read qm syms ⟨i.val + 1, h⟩ buf') .S w1 .R w2 .S
        else
          let bd := decodeBlock buf'
          let syms' := fun j => if (bd j).1 then (bd j).2 else syms j
          .step (.p1Check qm syms') .S w1 .R w2 .S
    | .p1Rewind qm writes dirs =>
        match w1 with
        | .blank => .step (.p2Check qm writes dirs (fun _ => false)) .S .blank .R w2 .S
        | _ => .step (.p1Rewind qm writes dirs) .S w1 .L w2 .S
    | .p2Check qm writes dirs carryR =>
        match w1 with
        | .blank =>
            if ∃ j : Fin k, carryR j = true then
              .step (.p2Extend qm dirs (encodeBlock (fun j => (carryR j, .blank))) ⟨0, hW⟩)
                .S .blank .S w2 .S
            else
              .step (.p3Check qm dirs (fun _ => false)) .S .blank .L w2 .S
        | _ =>
            .step (.p2Read qm writes dirs carryR ⟨0, hW⟩ (fun _ => .blank)) .S w1 .S w2 .S
    | .p2Read qm writes dirs carryR i buf =>
        let buf' := Function.update buf i w1
        if h : i.val + 1 < W then
          .step (.p2Read qm writes dirs carryR ⟨i.val + 1, h⟩ buf') .S w1 .R w2 .S
        else
          let res := pass2Update writes dirs carryR (decodeBlock buf')
          .step (.p2Write qm writes dirs res.2 ⟨W - 1, by omega⟩ (encodeBlock res.1)) .S w1 .S w2 .S
    | .p2Write qm writes dirs carryR i buf =>
        if h : 0 < i.val then
          .step (.p2Write qm writes dirs carryR ⟨i.val - 1, by omega⟩ buf) .S (buf i) .L w2 .S
        else
          .step (.p2Skip qm writes dirs carryR ⟨0, hW⟩) .S (buf i) .S w2 .S
    | .p2Skip qm writes dirs carryR i =>
        if h : i.val + 1 < W then
          .step (.p2Skip qm writes dirs carryR ⟨i.val + 1, h⟩) .S w1 .R w2 .S
        else
          .step (.p2Check qm writes dirs carryR) .S w1 .R w2 .S
    | .p2Extend qm dirs buf i =>
        if h : i.val + 1 < W then
          .step (.p2Extend qm dirs buf ⟨i.val + 1, h⟩) .S (buf i) .R w2 .S
        else
          .step (.p3Check qm dirs (fun _ => false)) .S (buf i) .S w2 .S
    | .p3Check qm dirs carryL =>
        match w1 with
        | .blank =>
            if ∃ j : Fin k, carryL j = true then
              .step (.p3Extend qm (encodeBlock (fun j => (carryL j, .blank))) ⟨W - 1, by omega⟩)
                .S .blank .S w2 .S
            else
              .step (.p1Check qm (fun _ => .blank)) .S .blank .R w2 .S
        | _ =>
            .step (.p3Read qm dirs carryL ⟨W - 1, by omega⟩ (fun _ => .blank)) .S w1 .S w2 .S
    | .p3Read qm dirs carryL i buf =>
        let buf' := Function.update buf i w1
        if h : 0 < i.val then
          .step (.p3Read qm dirs carryL ⟨i.val - 1, by omega⟩ buf') .S w1 .L w2 .S
        else
          let res := pass3Update dirs carryL (decodeBlock buf')
          .step (.p3Write qm dirs res.2 ⟨0, hW⟩ (encodeBlock res.1)) .S w1 .S w2 .S
    | .p3Write qm dirs carryL i buf =>
        if h : i.val + 1 < W then
          .step (.p3Write qm dirs carryL ⟨i.val + 1, h⟩ buf) .S (buf i) .R w2 .S
        else
          .step (.p3Skip qm dirs carryL ⟨W - 1, by omega⟩) .S (buf i) .S w2 .S
    | .p3Skip qm dirs carryL i =>
        if h : 0 < i.val then
          .step (.p3Skip qm dirs carryL ⟨i.val - 1, by omega⟩) .S w1 .L w2 .S
        else
          .step (.p3Check qm dirs carryL) .S w1 .L w2 .S
    | .p3Extend qm buf i =>
        if h : 0 < i.val then
          .step (.p3Extend qm buf ⟨i.val - 1, by omega⟩) .S (buf i) .L w2 .S
        else
          .step (.p1Check qm (fun _ => .blank)) .S (buf i) .S w2 .S

/-- Compile any finite-state `MultiTM Q k` into a concrete `DetTM`. -/
noncomputable def compileToTape1 {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ}
    (M : MultiTM Q k) : DetTM :=
  (compileTyped M).toDetTM

lemma compileToTape1_tape2Passive {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ}
    {M : MultiTM Q k} (hP : M.MTape2Passive) :
    (compileToTape1 M).Tape2Passive := by
  unfold compileToTape1
  apply TypedTM.toDetTM_tape2Passive
  intro q a w1 w2 q' inDir nw1 d1 nw2 d2 hstep
  cases q with
  | initWrite i | initRewind i | p1Read _ _ i _ | p2Read _ _ _ _ i _ | p2Write _ _ _ _ i _
  | p2Skip _ _ _ _ i | p2Extend _ _ _ i | p3Read _ _ _ i _ | p3Write _ _ _ i _
  | p3Skip _ _ _ i | p3Extend _ _ i =>
      dsimp only [compileTyped] at hstep
      split_ifs at hstep <;>
        (injection hstep with _ _ _ _ h5 h6; exact ⟨h5.symm, h6.symm⟩)
  | p1Rewind _ _ _ =>
      dsimp only [compileTyped] at hstep
      cases w1 <;>
        (injection hstep with _ _ _ _ h5 h6; exact ⟨h5.symm, h6.symm⟩)
  | p2Check _ _ _ _ | p3Check _ _ _ =>
      dsimp only [compileTyped] at hstep
      cases w1 with
      | zero | one | sep =>
          injection hstep with _ _ _ _ h5 h6; exact ⟨h5.symm, h6.symm⟩
      | blank =>
          split_ifs at hstep <;>
            (injection hstep with _ _ _ _ h5 h6; exact ⟨h5.symm, h6.symm⟩)
  | p1Check qm syms =>
      dsimp only [compileTyped] at hstep
      cases w1 with
      | zero | one | sep =>
          injection hstep with _ _ _ _ h5 h6; exact ⟨h5.symm, h6.symm⟩
      | blank =>
          cases hδ : M.δ qm a w2 syms with
          | halt out => rw [hδ] at hstep; simp at hstep
          | step qm' inDir' nw2' d2' writes' dirs' =>
              rw [hδ] at hstep
              injection hstep with _ _ _ _ h5 h6
              have ⟨hnw, hd⟩ := hP qm a w2 syms qm' inDir' nw2' d2' writes' dirs' hδ
              exact ⟨h5.symm.trans hnw, h6.symm.trans hd⟩

/-- Head-position projections for `TypedTM.TConfig`. -/
def TypedTM.TConfig.h1 {Q : Type} : TypedTM.TConfig Q → ℤ
  | .running _ _ h1 _ _ _ => h1
  | .halted _ _ h1 _ _ _ => h1

def TypedTM.TConfig.h2 {Q : Type} : TypedTM.TConfig Q → ℤ
  | .running _ _ _ _ h2 _ => h2
  | .halted _ _ _ _ h2 _ => h2

def TypedTM.TConfig.output? {Q : Type} : TypedTM.TConfig Q → Option Bool
  | .running .. => none
  | .halted out .. => some out

lemma TypedTM.toDetTM_spaceUsedFrom_le {Q : Type} [Fintype Q] [DecidableEq Q]
    (T : TypedTM Q) (x : List Bool) (c : TypedTM.TConfig Q) (t H : ℕ)
    (hbd : ∀ m ≤ t, max (T.runFrom x c m).h1.natAbs (T.runFrom x c m).h2.natAbs ≤ H) :
    T.toDetTM.spaceUsedFrom x (c.toDetConfig T.stateEquiv) t ≤ H := by
  have hgen : ∀ m ≤ t, T.toDetTM.spaceUsedFrom x (c.toDetConfig T.stateEquiv) m ≤ H := by
    intro m hm
    induction m with
    | zero =>
        simp only [DetTM.spaceUsedFrom]
        have h0 := hbd 0 (Nat.zero_le t)
        cases c <;> exact h0
    | succ m ihm =>
        simp only [DetTM.spaceUsedFrom]
        refine max_le (ihm (Nat.le_of_succ_le hm)) ?_
        rw [TypedTM.toDetTM_runFrom]
        have hm' := hbd (m + 1) hm
        cases hr : T.runFrom x c (m + 1) with
        | running _ _ _ _ _ _ => rw [hr] at hm'; exact hm'
        | halted _ _ _ _ _ _ => rw [hr] at hm'; exact hm'
  exact hgen t (le_refl t)

-- Helper lemmas for each pass of `compileTyped M`.

private lemma compile_init_spec {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ} (M : MultiTM Q k) (x : List Bool)
    (ih : ℕ) (h2 : ℤ) (t2 : ℤ → WorkSym) :
    let T := compileTyped M
    let W := blockWidth k
    T.runFrom x (.running T.q₀ ih 0 (fun _ => .blank) h2 t2) (2 * W) =
      .running (.p1Check M.q₀ (fun _ => .blank)) ih 0
        (cellAt 0 0 (mkBlocks (fun _ : Fin k => (0 : ℤ)) (fun _ _ => .blank))) h2 t2 ∧
    ∀ m ≤ 2 * W,
      (T.runFrom x (.running T.q₀ ih 0 (fun _ => .blank) h2 t2) m).h1.natAbs ≤ W ∧
      (T.runFrom x (.running T.q₀ ih 0 (fun _ => .blank) h2 t2) m).h2 = h2 := by
  let T := compileTyped M
  let W := blockWidth k
  have hW : 0 < W := by dsimp only [W, blockWidth]; omega
  let b0 : BlockData k := fun _ => (true, .blank)
  let pref : ℕ → ℤ → WorkSym := fun len p =>
    if h : 0 ≤ p ∧ p < (len : ℤ) ∧ p.toNat < W then encodeBlock b0 ⟨p.toNat, h.2.2⟩ else .blank
  have hwr : ∀ (rem i : ℕ) (hi : i < W), i + rem = W →
      T.runFrom x (.running (.initWrite ⟨i, hi⟩) ih (i : ℤ) (pref i) h2 t2) rem =
        .running (.initRewind ⟨W - 1, by omega⟩) ih ((W - 1 : ℕ) : ℤ) (pref W) h2 t2 ∧
      ∀ m ≤ rem,
        (T.runFrom x (.running (.initWrite ⟨i, hi⟩) ih (i : ℤ) (pref i) h2 t2) m).h1.natAbs ≤ W ∧
        (T.runFrom x (.running (.initWrite ⟨i, hi⟩) ih (i : ℤ) (pref i) h2 t2) m).h2 = h2 := by
    intro rem
    induction rem with
    | zero => intro i hi hsum; omega
    | succ rem ihr =>
        intro i hi hsum
        have hup : Function.update (pref i) (i : ℤ) (encodeBlock b0 ⟨i, hi⟩) = pref (i + 1) := by
          funext p; by_cases hp : p = (i : ℤ)
          · subst hp; rw [Function.update_self]; dsimp only [pref]
            rw [dif_pos ⟨by omega, by omega, by omega⟩]
            exact congrArg (encodeBlock b0) (Fin.ext (Int.toNat_natCast i).symm)
          · rw [Function.update_of_ne hp]; dsimp only [pref]
            by_cases h1 : 0 ≤ p ∧ p < (i : ℤ) ∧ p.toNat < W
            · rw [dif_pos h1, dif_pos ⟨h1.1, by omega, h1.2.2⟩]
            · rw [dif_neg h1, dif_neg (by omega)]
        by_cases hlast : i + 1 < W
        · have hst : T.step x (.running (.initWrite ⟨i, hi⟩) ih (i : ℤ) (pref i) h2 t2) =
              .running (.initWrite ⟨i + 1, hlast⟩) ih ((i + 1 : ℕ) : ℤ) (pref (i + 1)) h2 t2 := by
            dsimp only [TypedTM.step, T, compileTyped]
            rw [dif_pos hlast]
            dsimp only [DetTM.moveInput, DetTM.moveWork]
            change TypedTM.TConfig.running _ _ _ (Function.update (pref i) (i : ℤ) (encodeBlock b0 ⟨i, hi⟩)) _ _ = _
            rw [hup]
            congr 1
            exact update_self_eq _ _
          rcases ihr (i + 1) hlast (by omega) with ⟨hrun, hsp⟩
          constructor
          · rw [show rem + 1 = 1 + rem by omega, TypedTM.runFrom_add, TypedTM.runFrom_one, hst]
            exact hrun
          · intro m hm
            cases m with
            | zero => simp [TypedTM.runFrom, TypedTM.TConfig.h1, TypedTM.TConfig.h2]; omega
            | succ m =>
                rw [show m + 1 = 1 + m by omega, TypedTM.runFrom_add, TypedTM.runFrom_one, hst]
                exact hsp m (by omega)
        · have hrem0 : rem = 0 := by omega
          subst hrem0
          have hi_eq : i = W - 1 := by omega
          have hst : T.step x (.running (.initWrite ⟨i, hi⟩) ih (i : ℤ) (pref i) h2 t2) =
              .running (.initRewind ⟨W - 1, by omega⟩) ih ((W - 1 : ℕ) : ℤ) (pref W) h2 t2 := by
            dsimp only [TypedTM.step, T, compileTyped]
            rw [dif_neg hlast]
            dsimp only [DetTM.moveInput, DetTM.moveWork]
            change TypedTM.TConfig.running _ _ _ (Function.update (pref i) (i : ℤ) (encodeBlock b0 ⟨i, hi⟩)) _ _ = _
            rw [hup, show i + 1 = W by omega]
            congr 1
            · omega
            · exact update_self_eq _ _
          constructor
          · rw [TypedTM.runFrom_one]; exact hst
          · intro m hm
            cases m with
            | zero => simp [TypedTM.runFrom, TypedTM.TConfig.h1, TypedTM.TConfig.h2]; omega
            | succ m =>
                have hm0 : m = 0 := by omega
                subst hm0
                rw [TypedTM.runFrom_one, hst]
                simp [TypedTM.TConfig.h1, TypedTM.TConfig.h2]
  have hrew : ∀ (i : ℕ) (hi : i < W),
      T.runFrom x (.running (.initRewind ⟨i, hi⟩) ih (i : ℤ) (pref W) h2 t2) (i + 1) =
        .running (.p1Check M.q₀ (fun _ => .blank)) ih 0 (pref W) h2 t2 ∧
      ∀ m ≤ i + 1,
        (T.runFrom x (.running (.initRewind ⟨i, hi⟩) ih (i : ℤ) (pref W) h2 t2) m).h1.natAbs ≤ W ∧
        (T.runFrom x (.running (.initRewind ⟨i, hi⟩) ih (i : ℤ) (pref W) h2 t2) m).h2 = h2 := by
    intro i
    induction i with
    | zero =>
        intro hi
        have hst : T.step x (.running (.initRewind ⟨0, hi⟩) ih ((0 : ℕ) : ℤ) (pref W) h2 t2) =
            .running (.p1Check M.q₀ (fun _ => .blank)) ih 0 (pref W) h2 t2 := by
          simp [TypedTM.step, T, compileTyped, DetTM.moveInput, DetTM.moveWork]
        constructor
        · rw [TypedTM.runFrom_one]; exact hst
        · intro m hm
          cases m with
          | zero => simp [TypedTM.runFrom, TypedTM.TConfig.h1, TypedTM.TConfig.h2]
          | succ m =>
              have hm0 : m = 0 := by omega
              subst hm0; rw [TypedTM.runFrom_one, hst]
              simp [TypedTM.TConfig.h1, TypedTM.TConfig.h2]
    | succ i ihi =>
        intro hi
        have hst : T.step x (.running (.initRewind ⟨i + 1, hi⟩) ih ((i + 1 : ℕ) : ℤ) (pref W) h2 t2) =
            .running (.initRewind ⟨i, by omega⟩) ih (i : ℤ) (pref W) h2 t2 := by
          dsimp only [TypedTM.step, T, compileTyped]
          rw [dif_pos (Nat.succ_pos i)]
          dsimp only [DetTM.moveInput, DetTM.moveWork]
          congr 1
          · omega
          · exact update_self_eq _ _
          · exact update_self_eq _ _
        rcases ihi (by omega) with ⟨hrun, hsp⟩
        constructor
        · rw [show i + 1 + 1 = 1 + (i + 1) by omega, TypedTM.runFrom_add, TypedTM.runFrom_one, hst]
          exact hrun
        · intro m hm
          cases m with
          | zero => simp [TypedTM.runFrom, TypedTM.TConfig.h1, TypedTM.TConfig.h2]; omega
          | succ m =>
              rw [show m + 1 = 1 + m by omega, TypedTM.runFrom_add, TypedTM.runFrom_one, hst]
              exact hsp m (by omega)
  have hpref0 : pref 0 = fun _ => .blank := by funext p; dsimp only [pref]; rw [dif_neg (by omega)]
  have hprefW : pref W = cellAt 0 0 (mkBlocks (fun _ : Fin k => (0 : ℤ)) (fun _ _ => .blank)) := by
    funext p
    by_cases h : 0 ≤ p ∧ p < (W : ℤ)
    · have hp_eq : p = (0 : ℤ) * (W : ℤ) + (p.toNat : ℤ) := by omega
      have hlt : p.toNat < W := by omega
      dsimp only [pref]; rw [dif_pos ⟨h.1, h.2, hlt⟩]
      conv_rhs => rw [hp_eq]
      rw [cellAt_at (le_refl 0) (le_refl 0) ⟨p.toNat, hlt⟩]
      rfl
    · dsimp only [pref]; rw [dif_neg (by omega)]
      unfold cellAt; dsimp only; rw [if_neg (by omega)]
  rcases hwr W 0 hW (by omega) with ⟨hrun1, hsp1⟩
  rcases hrew (W - 1) (by omega) with ⟨hrun2, hsp2⟩
  simp only [hpref0, Nat.cast_zero] at hrun1 hsp1
  have hW_eq : (W - 1) + 1 = W := by omega
  rw [hW_eq] at hrun2 hsp2
  constructor
  · rw [show 2 * W = W + W by omega, TypedTM.runFrom_add]
    change T.runFrom x (T.runFrom x (.running (.initWrite ⟨0, hW⟩) ih 0 (fun _ => .blank) h2 t2) W) W = _
    rw [hrun1, hrun2, hprefW]
  · intro m hm
    by_cases hmW : m ≤ W
    · exact hsp1 m hmW
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show W ≤ m by omega)
      rw [TypedTM.runFrom_add]
      change (T.runFrom x (T.runFrom x (.running (.initWrite ⟨0, hW⟩) ih 0 (fun _ => .blank) h2 t2) W) r).h1.natAbs ≤ W ∧
        (T.runFrom x (T.runFrom x (.running (.initWrite ⟨0, hW⟩) ih 0 (fun _ => .blank) h2 t2) W) r).h2 = h2
      rw [hrun1]
      exact hsp2 r (by omega)

-- Pass 1 (read single block `c`)
private lemma compile_p1Read_block {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ} (M : MultiTM Q k) (x : List Bool)
    (qm : Q) (syms : Fin k → MSym) (ih : ℕ) (lo hi c : ℤ) (hc1 : lo ≤ c) (hc2 : c ≤ hi)
    (B : ℤ → BlockData k) (h2 : ℤ) (t2 : ℤ → WorkSym) :
    let T := compileTyped M
    let W := blockWidth k
    let syms' : Fin k → MSym := fun j => if (B c j).1 then (B c j).2 else syms j
    T.runFrom x (.running (.p1Read qm syms ⟨0, by unfold blockWidth; omega⟩ (fun _ => .blank))
      ih (c * (W : ℤ)) (cellAt lo hi B) h2 t2) W =
      .running (.p1Check qm syms') ih ((c + 1) * (W : ℤ)) (cellAt lo hi B) h2 t2 ∧
    ∀ m ≤ W,
      let cfg := T.runFrom x (.running (.p1Read qm syms ⟨0, by unfold blockWidth; omega⟩
        (fun _ => .blank)) ih (c * (W : ℤ)) (cellAt lo hi B) h2 t2) m
      c * (W : ℤ) ≤ cfg.h1 ∧ cfg.h1 ≤ (c + 1) * (W : ℤ) ∧ cfg.h2 = h2 := by
  let T := compileTyped M
  let W := blockWidth k
  have hW : 0 < W := by dsimp only [W, blockWidth]; omega
  let t1 := cellAt lo hi B
  have hloop : ∀ (rem i : ℕ) (hi_lt : i < W) (buf : Fin W → WorkSym),
      i + rem = W →
      (∀ idx : Fin W, idx.val < i → buf idx = encodeBlock (B c) idx) →
      T.runFrom x (.running (.p1Read qm syms ⟨i, hi_lt⟩ buf) ih (c * (W : ℤ) + (i : ℤ)) t1 h2 t2) rem =
        .running (.p1Check qm (fun j => if (B c j).1 then (B c j).2 else syms j))
          ih ((c + 1) * (W : ℤ)) t1 h2 t2 ∧
      ∀ m ≤ rem,
        let cfg := T.runFrom x (.running (.p1Read qm syms ⟨i, hi_lt⟩ buf)
          ih (c * (W : ℤ) + (i : ℤ)) t1 h2 t2) m
        c * (W : ℤ) ≤ cfg.h1 ∧ cfg.h1 ≤ (c + 1) * (W : ℤ) ∧ cfg.h2 = h2 := by
    intro rem
    induction rem with
    | zero => intro i _ _ hsum; omega
    | succ rem ihr =>
        intro i hi_lt buf hsum hbuf
        have hi_ltZ : (i : ℤ) < (W : ℤ) := by omega
        have hcell : t1 (c * (W : ℤ) + (i : ℤ)) = encodeBlock (B c) ⟨i, hi_lt⟩ :=
          cellAt_at hc1 hc2 ⟨i, hi_lt⟩
        let buf' := Function.update buf ⟨i, hi_lt⟩ (t1 (c * (W : ℤ) + (i : ℤ)))
        have hbuf' : ∀ idx : Fin W, idx.val < i + 1 → buf' idx = encodeBlock (B c) idx := by
          intro idx hidx
          by_cases heq : idx = ⟨i, hi_lt⟩
          · subst heq; simp [buf', hcell]
          · have hlt : idx.val < i := by have : idx.val ≠ i := fun h => heq (Fin.ext h); omega
            simp [buf', heq, hbuf idx hlt]
        by_cases hnext : i + 1 < W
        · have hst : T.step x (.running (.p1Read qm syms ⟨i, hi_lt⟩ buf) ih (c * (W : ℤ) + (i : ℤ)) t1 h2 t2) =
              .running (.p1Read qm syms ⟨i + 1, hnext⟩ buf') ih (c * (W : ℤ) + ((i + 1 : ℕ) : ℤ)) t1 h2 t2 := by
            dsimp only [TypedTM.step, T, compileTyped]
            rw [dif_pos hnext]
            dsimp only [DetTM.moveInput, DetTM.moveWork]
            congr 1
            · omega
            · exact update_self_eq _ _
            · exact update_self_eq _ _
          rcases ihr (i + 1) hnext buf' (by omega) hbuf' with ⟨hrun, hsp⟩
          constructor
          · rw [show rem + 1 = 1 + rem by omega, TypedTM.runFrom_add, TypedTM.runFrom_one, hst]
            exact hrun
          · intro m hm
            cases m with
            | zero =>
                dsimp only [TypedTM.runFrom, TypedTM.TConfig.h1, TypedTM.TConfig.h2]
                refine ⟨by omega, by nlinarith, rfl⟩
            | succ m =>
                rw [show m + 1 = 1 + m by omega, TypedTM.runFrom_add, TypedTM.runFrom_one, hst]
                exact hsp m (by omega)
        · have hrem0 : rem = 0 := by omega
          subst hrem0
          have hbuf_eq : buf' = encodeBlock (B c) := by
            funext idx; exact hbuf' idx (by omega)
          have hst : T.step x (.running (.p1Read qm syms ⟨i, hi_lt⟩ buf) ih (c * (W : ℤ) + (i : ℤ)) t1 h2 t2) =
              .running (.p1Check qm (fun j => if (B c j).1 then (B c j).2 else syms j))
                ih ((c + 1) * (W : ℤ)) t1 h2 t2 := by
            dsimp only [TypedTM.step, T, compileTyped]
            rw [dif_neg hnext]
            dsimp only [DetTM.moveInput, DetTM.moveWork]
            have hdec : decodeBlock buf' = B c := by rw [hbuf_eq]; exact decodeBlock_encodeBlock (B c)
            change TypedTM.TConfig.running (CompileState.p1Check qm (fun j => if (decodeBlock buf' j).1 then (decodeBlock buf' j).2 else syms j)) _ _ _ _ _ = _
            rw [hdec]
            congr 1
            · have hiW : (i : ℤ) + 1 = (W : ℤ) := by omega
              nlinarith
            · exact update_self_eq _ _
            · exact update_self_eq _ _
          constructor
          · rw [TypedTM.runFrom_one]; exact hst
          · intro m hm
            cases m with
            | zero =>
                dsimp only [TypedTM.runFrom, TypedTM.TConfig.h1, TypedTM.TConfig.h2]
                refine ⟨by omega, by nlinarith, rfl⟩
            | succ m =>
                have hm0 : m = 0 := by omega
                subst hm0; rw [TypedTM.runFrom_one, hst]
                dsimp only [TypedTM.TConfig.h1, TypedTM.TConfig.h2]
                refine ⟨by nlinarith, le_refl _, rfl⟩
  simpa using hloop W 0 hW (fun _ => .blank) (by omega) (fun _ h => by omega)

-- Pass 1 (scan entire active range `[lo, hi]`)
private lemma compile_p1_scan {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ} (M : MultiTM Q k) (x : List Bool)
    (qm : Q) (ih : ℕ) (lo hi : ℤ) (hle : lo ≤ hi)
    (heads : Fin k → ℤ) (tapes : Fin k → ℤ → MSym)
    (hheads : ∀ j, lo ≤ heads j ∧ heads j ≤ hi) (h2 : ℤ) (t2 : ℤ → WorkSym) :
    let T := compileTyped M
    let W := blockWidth k
    let N : ℕ := (hi - lo + 1).toNat
    T.runFrom x (.running (.p1Check qm (fun _ => .blank)) ih (lo * (W : ℤ))
      (cellAt lo hi (mkBlocks heads tapes)) h2 t2) (N * (W + 1)) =
      .running (.p1Check qm (fun j => tapes j (heads j))) ih ((hi + 1) * (W : ℤ))
        (cellAt lo hi (mkBlocks heads tapes)) h2 t2 ∧
    ∀ m ≤ N * (W + 1),
      let cfg := T.runFrom x (.running (.p1Check qm (fun _ => .blank)) ih (lo * (W : ℤ))
        (cellAt lo hi (mkBlocks heads tapes)) h2 t2) m
      lo * (W : ℤ) ≤ cfg.h1 ∧ cfg.h1 ≤ (hi + 1) * (W : ℤ) ∧ cfg.h2 = h2 := by
  let T := compileTyped M
  let W := blockWidth k
  have hW : 0 < W := by dsimp only [W, blockWidth]; omega
  let B := mkBlocks heads tapes
  let t1 := cellAt lo hi B
  have hloop : ∀ (rem : ℕ) (c : ℤ) (syms : Fin k → MSym),
      lo ≤ c → c + (rem : ℤ) = hi + 1 →
      (∀ j, heads j < c → syms j = tapes j (heads j)) →
      T.runFrom x (.running (.p1Check qm syms) ih (c * (W : ℤ)) t1 h2 t2) (rem * (W + 1)) =
        .running (.p1Check qm (fun j => tapes j (heads j))) ih ((hi + 1) * (W : ℤ)) t1 h2 t2 ∧
      ∀ m ≤ rem * (W + 1),
        let cfg := T.runFrom x (.running (.p1Check qm syms) ih (c * (W : ℤ)) t1 h2 t2) m
        lo * (W : ℤ) ≤ cfg.h1 ∧ cfg.h1 ≤ (hi + 1) * (W : ℤ) ∧ cfg.h2 = h2 := by
    intro rem
    induction rem with
    | zero =>
        intro c syms _ hsum hsyms
        have hc : c = hi + 1 := by omega
        subst hc
        have hseq : syms = fun j => tapes j (heads j) := by
          funext j; exact hsyms j (by have := (hheads j).2; omega)
        rw [hseq, Nat.zero_mul]
        exact ⟨rfl, fun m hm => by
          have hm0 : m = 0 := by omega
          subst hm0; dsimp only [TypedTM.runFrom, TypedTM.TConfig.h1, TypedTM.TConfig.h2]
          exact ⟨by nlinarith, le_refl _, rfl⟩⟩
    | succ rem ihr =>
        intro c syms hc1 hsum hsyms
        have hc2 : c ≤ hi := by omega
        have hne : t1 (c * (W : ℤ)) ≠ .blank :=
          cellAt_ne_blank (by nlinarith) (by nlinarith)
        have hst : T.step x (.running (.p1Check qm syms) ih (c * (W : ℤ)) t1 h2 t2) =
            .running (.p1Read qm syms ⟨0, hW⟩ (fun _ => .blank)) ih (c * (W : ℤ)) t1 h2 t2 := by
          simp only [TypedTM.step, T, compileTyped]
          cases hw : t1 (c * (W : ℤ)) with
          | blank => exact absurd hw hne
          | zero | one | sep =>
              simp only [DetTM.moveInput, DetTM.moveWork]
              rw [← hw, update_self_eq, update_self_eq]
        rcases compile_p1Read_block M x qm syms ih lo hi c hc1 hc2 B h2 t2 with ⟨hrb, hsp_rb⟩
        let syms' : Fin k → MSym := fun j => if (B c j).1 then (B c j).2 else syms j
        have hsyms' : ∀ j, heads j < c + 1 → syms' j = tapes j (heads j) := by
          intro j hj
          dsimp only [syms', B, mkBlocks]
          by_cases heq : heads j = c
          · simp [heq]
          · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact hsyms j (by omega)
        rcases ihr (c + 1) syms' (by omega) (by omega) hsyms' with ⟨hrest, hsp_rest⟩
        have hblock : T.runFrom x (.running (.p1Check qm syms) ih (c * (W : ℤ)) t1 h2 t2) (W + 1) =
            .running (.p1Check qm syms') ih ((c + 1) * (W : ℤ)) t1 h2 t2 := by
          rw [show W + 1 = 1 + W by omega, TypedTM.runFrom_add, TypedTM.runFrom_one, hst]
          exact hrb
        constructor
        · rw [show (rem + 1) * (W + 1) = (W + 1) + rem * (W + 1) by ring,
            TypedTM.runFrom_add, hblock]
          exact hrest
        · intro m hm
          by_cases hm1 : m ≤ W + 1
          · cases m with
            | zero =>
                dsimp only [TypedTM.runFrom, TypedTM.TConfig.h1, TypedTM.TConfig.h2]
                exact ⟨by nlinarith, by nlinarith, rfl⟩
            | succ m =>
                rw [show m + 1 = 1 + m by omega, TypedTM.runFrom_add, TypedTM.runFrom_one, hst]
                have ⟨h1a, h1b, h2e⟩ := hsp_rb m (by omega)
                exact ⟨by nlinarith, by nlinarith, h2e⟩
          · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show W + 1 ≤ m by omega)
            rw [TypedTM.runFrom_add, hblock]
            exact hsp_rest r (by nlinarith)
  exact hloop (hi - lo + 1).toNat lo (fun _ => .blank) (le_refl lo) (by omega)
    (fun j hj => by have := (hheads j).1; omega)

-- Pass 1 rewind (from `(hi + 1) * W - 1` back to `lo * W`)
private lemma compile_p1Rewind_spec {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ} (M : MultiTM Q k) (x : List Bool)
    (qm : Q) (writes : Fin k → MSym) (dirs : Fin k → Dir) (ih : ℕ)
    (lo hi : ℤ) (hle : lo ≤ hi) (B : ℤ → BlockData k) (h2 : ℤ) (t2 : ℤ → WorkSym) :
    let T := compileTyped M
    let W := blockWidth k
    let len : ℕ := ((hi - lo + 1).toNat) * W
    T.runFrom x (.running (.p1Rewind qm writes dirs) ih ((hi + 1) * (W : ℤ) - 1)
      (cellAt lo hi B) h2 t2) (len + 1) =
      .running (.p2Check qm writes dirs (fun _ => false)) ih (lo * (W : ℤ))
        (cellAt lo hi B) h2 t2 ∧
    ∀ m ≤ len + 1,
      let cfg := T.runFrom x (.running (.p1Rewind qm writes dirs) ih ((hi + 1) * (W : ℤ) - 1)
        (cellAt lo hi B) h2 t2) m
      lo * (W : ℤ) - 1 ≤ cfg.h1 ∧ cfg.h1 ≤ (hi + 1) * (W : ℤ) ∧ cfg.h2 = h2 := by
  let T := compileTyped M
  let W := blockWidth k
  have hW : 0 < W := by dsimp only [W, blockWidth]; omega
  let t1 := cellAt lo hi B
  have hloop : ∀ (steps : ℕ) (p : ℤ),
      p = lo * (W : ℤ) + (steps : ℤ) - 1 → p ≤ (hi + 1) * (W : ℤ) - 1 →
      T.runFrom x (.running (.p1Rewind qm writes dirs) ih p t1 h2 t2) (steps + 1) =
        .running (.p2Check qm writes dirs (fun _ => false)) ih (lo * (W : ℤ)) t1 h2 t2 ∧
      ∀ m ≤ steps + 1,
        let cfg := T.runFrom x (.running (.p1Rewind qm writes dirs) ih p t1 h2 t2) m
        lo * (W : ℤ) - 1 ≤ cfg.h1 ∧ cfg.h1 ≤ (hi + 1) * (W : ℤ) ∧ cfg.h2 = h2 := by
    intro steps
    induction steps with
    | zero =>
        intro p hp _
        have hpeq : p = lo * (W : ℤ) - 1 := by omega
        subst hpeq
        have hbl : t1 (lo * (W : ℤ) - 1) = .blank := cellAt_blank_left (by nlinarith)
        have hst : T.step x (.running (.p1Rewind qm writes dirs) ih (lo * (W : ℤ) - 1) t1 h2 t2) =
            .running (.p2Check qm writes dirs (fun _ => false)) ih (lo * (W : ℤ)) t1 h2 t2 := by
          simp only [TypedTM.step, T, compileTyped, hbl, DetTM.moveInput, DetTM.moveWork]
          have hup : Function.update t1 (lo * (W : ℤ) - 1) .blank = t1 := by
            rw [← hbl]; exact update_self_eq _ _
          rw [hup]
          congr 1
          · omega
          · exact update_self_eq _ _
        constructor
        · rw [TypedTM.runFrom_one]; exact hst
        · intro m hm
          cases m with
          | zero =>
              dsimp only [TypedTM.runFrom, TypedTM.TConfig.h1, TypedTM.TConfig.h2]
              exact ⟨le_refl _, by nlinarith, rfl⟩
          | succ m =>
              have hm0 : m = 0 := by omega
              subst hm0; rw [TypedTM.runFrom_one, hst]
              dsimp only [TypedTM.TConfig.h1, TypedTM.TConfig.h2]
              exact ⟨by omega, by nlinarith, rfl⟩
    | succ steps ihs =>
        intro p hp hple
        have hne : t1 p ≠ .blank := cellAt_ne_blank (by dsimp only [W] at hp; omega) (by dsimp only [W] at hple; nlinarith)
        have hst : T.step x (.running (.p1Rewind qm writes dirs) ih p t1 h2 t2) =
            .running (.p1Rewind qm writes dirs) ih (p - 1) t1 h2 t2 := by
          simp only [TypedTM.step, T, compileTyped]
          cases hw : t1 p with
          | blank => exact absurd hw hne
          | zero | one | sep =>
              simp only [DetTM.moveInput, DetTM.moveWork]
              rw [← hw, update_self_eq, update_self_eq]
        rcases ihs (p - 1) (by omega) (by omega) with ⟨hrun, hsp⟩
        constructor
        · rw [show steps + 1 + 1 = 1 + (steps + 1) by omega, TypedTM.runFrom_add,
            TypedTM.runFrom_one, hst]
          exact hrun
        · intro m hm
          cases m with
          | zero =>
              dsimp only [TypedTM.runFrom, TypedTM.TConfig.h1, TypedTM.TConfig.h2]
              exact ⟨by omega, by omega, rfl⟩
          | succ m =>
              rw [show m + 1 = 1 + m by omega, TypedTM.runFrom_add, TypedTM.runFrom_one, hst]
              exact hsp m (by omega)
  have hcast : ((hi + 1) * (W : ℤ) - 1) = lo * (W : ℤ) + ((((hi - lo + 1).toNat * W : ℕ) : ℤ)) - 1 := by
    have h1 : ((hi - lo + 1).toNat : ℤ) = hi - lo + 1 := by omega
    push_cast; rw [h1]; ring
  exact hloop ((hi - lo + 1).toNat * W) ((hi + 1) * (W : ℤ) - 1) hcast (le_refl _)

-- Pass 2 single block (`p2Read` + `p2Write` + `p2Skip`, taking `3 * W` steps)
private lemma compile_p2_block {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ} (M : MultiTM Q k) (x : List Bool)
    (qm : Q) (writes : Fin k → MSym) (dirs : Fin k → Dir) (carryR : Fin k → Bool)
    (ih : ℕ) (lo hi c : ℤ) (hc1 : lo ≤ c) (hc2 : c ≤ hi)
    (B : ℤ → BlockData k) (h2 : ℤ) (t2 : ℤ → WorkSym) :
    let T := compileTyped M
    let W := blockWidth k
    let res := pass2Update writes dirs carryR (B c)
    T.runFrom x (.running (.p2Read qm writes dirs carryR ⟨0, by unfold blockWidth; omega⟩
      (fun _ => .blank)) ih (c * (W : ℤ)) (cellAt lo hi B) h2 t2) (3 * W) =
      .running (.p2Check qm writes dirs res.2) ih ((c + 1) * (W : ℤ))
        (cellAt lo hi (Function.update B c res.1)) h2 t2 ∧
    ∀ m ≤ 3 * W,
      let cfg := T.runFrom x (.running (.p2Read qm writes dirs carryR
        ⟨0, by unfold blockWidth; omega⟩ (fun _ => .blank))
        ih (c * (W : ℤ)) (cellAt lo hi B) h2 t2) m
      c * (W : ℤ) ≤ cfg.h1 ∧ cfg.h1 ≤ (c + 1) * (W : ℤ) ∧ cfg.h2 = h2 := by
  let T := compileTyped M
  let W := blockWidth k
  have hW : 0 < W := by dsimp only [W, blockWidth]; omega
  let t1 := cellAt lo hi B
  let res := pass2Update writes dirs carryR (B c)
  let t1' := cellAt lo hi (Function.update B c res.1)
  -- Sub-step A: `p2Read` (W steps)
  have hread : ∀ (rem i : ℕ) (hi_lt : i < W) (buf : Fin W → WorkSym),
      i + rem = W →
      (∀ idx : Fin W, idx.val < i → buf idx = encodeBlock (B c) idx) →
      T.runFrom x (.running (.p2Read qm writes dirs carryR ⟨i, hi_lt⟩ buf)
        ih (c * (W : ℤ) + (i : ℤ)) t1 h2 t2) rem =
        .running (.p2Write qm writes dirs res.2 ⟨W - 1, by omega⟩ (encodeBlock res.1))
          ih (c * (W : ℤ) + ((W - 1 : ℕ) : ℤ)) t1 h2 t2 ∧
      ∀ m ≤ rem,
        let cfg := T.runFrom x (.running (.p2Read qm writes dirs carryR ⟨i, hi_lt⟩ buf)
          ih (c * (W : ℤ) + (i : ℤ)) t1 h2 t2) m
        c * (W : ℤ) ≤ cfg.h1 ∧ cfg.h1 ≤ (c + 1) * (W : ℤ) ∧ cfg.h2 = h2 := by
    intro rem
    induction rem with
    | zero => intro i _ _ hsum; omega
    | succ rem ihr =>
        intro i hi_lt buf hsum hbuf
        have hi_ltZ : (i : ℤ) < (W : ℤ) := by omega
        have hcell : t1 (c * (W : ℤ) + (i : ℤ)) = encodeBlock (B c) ⟨i, hi_lt⟩ :=
          cellAt_at hc1 hc2 ⟨i, hi_lt⟩
        let buf' := Function.update buf ⟨i, hi_lt⟩ (t1 (c * (W : ℤ) + (i : ℤ)))
        have hbuf' : ∀ idx : Fin W, idx.val < i + 1 → buf' idx = encodeBlock (B c) idx := by
          intro idx hidx
          by_cases heq : idx = ⟨i, hi_lt⟩
          · subst heq; simp [buf', hcell]
          · have hlt : idx.val < i := by have : idx.val ≠ i := fun h => heq (Fin.ext h); omega
            simp [buf', heq, hbuf idx hlt]
        by_cases hnext : i + 1 < W
        · have hst : T.step x (.running (.p2Read qm writes dirs carryR ⟨i, hi_lt⟩ buf)
              ih (c * (W : ℤ) + (i : ℤ)) t1 h2 t2) =
              .running (.p2Read qm writes dirs carryR ⟨i + 1, hnext⟩ buf')
                ih (c * (W : ℤ) + ((i + 1 : ℕ) : ℤ)) t1 h2 t2 := by
            dsimp only [TypedTM.step, T, compileTyped]
            rw [dif_pos hnext]
            dsimp only [DetTM.moveInput, DetTM.moveWork]
            congr 1
            · omega
            · exact update_self_eq _ _
            · exact update_self_eq _ _
          rcases ihr (i + 1) hnext buf' (by omega) hbuf' with ⟨hrun, hsp⟩
          constructor
          · rw [show rem + 1 = 1 + rem by omega, TypedTM.runFrom_add, TypedTM.runFrom_one, hst]
            exact hrun
          · intro m hm
            cases m with
            | zero =>
                dsimp only [TypedTM.runFrom, TypedTM.TConfig.h1, TypedTM.TConfig.h2]
                exact ⟨by omega, by nlinarith, rfl⟩
            | succ m =>
                rw [show m + 1 = 1 + m by omega, TypedTM.runFrom_add, TypedTM.runFrom_one, hst]
                exact hsp m (by omega)
        · have hrem0 : rem = 0 := by omega
          subst hrem0
          have hbuf_eq : buf' = encodeBlock (B c) := by funext idx; exact hbuf' idx (by omega)
          have hdec : decodeBlock buf' = B c := by rw [hbuf_eq]; exact decodeBlock_encodeBlock (B c)
          have hst : T.step x (.running (.p2Read qm writes dirs carryR ⟨i, hi_lt⟩ buf)
              ih (c * (W : ℤ) + (i : ℤ)) t1 h2 t2) =
              .running (.p2Write qm writes dirs res.2 ⟨W - 1, by omega⟩ (encodeBlock res.1))
                ih (c * (W : ℤ) + ((W - 1 : ℕ) : ℤ)) t1 h2 t2 := by
            dsimp only [TypedTM.step, T, compileTyped]
            rw [dif_neg hnext]
            dsimp only [DetTM.moveInput, DetTM.moveWork]
            change TypedTM.TConfig.running (CompileState.p2Write qm writes dirs (pass2Update writes dirs carryR (decodeBlock buf')).2
              ⟨W - 1, _⟩ (encodeBlock (pass2Update writes dirs carryR (decodeBlock buf')).1)) _ _ _ _ _ = _
            rw [hdec]
            congr 1
            · omega
            · exact update_self_eq _ _
            · exact update_self_eq _ _
          constructor
          · rw [TypedTM.runFrom_one]; exact hst
          · intro m hm
            cases m with
            | zero =>
                dsimp only [TypedTM.runFrom, TypedTM.TConfig.h1, TypedTM.TConfig.h2]
                exact ⟨by omega, by nlinarith, rfl⟩
            | succ m =>
                have hm0 : m = 0 := by omega
                subst hm0; rw [TypedTM.runFrom_one, hst]
                dsimp only [TypedTM.TConfig.h1, TypedTM.TConfig.h2]
                have hW1 : ((W - 1 : ℕ) : ℤ) ≤ (W : ℤ) := by omega
                exact ⟨by omega, by nlinarith, rfl⟩
  -- Sub-step B: `p2Write` (W steps, writing right-to-left from `W - 1` down to `0`)
  let midTape : ℕ → ℤ → WorkSym := fun j p =>
    if h : c * (W : ℤ) + (j : ℤ) ≤ p ∧ p < (c + 1) * (W : ℤ) then
      encodeBlock res.1 ⟨(p - c * (W : ℤ)).toNat, by
        have hmul : (c + 1) * (W : ℤ) = c * (W : ℤ) + (W : ℤ) := by ring
        omega⟩
    else t1 p
  have hwrite : ∀ (i : ℕ) (hi_lt : i < W),
      T.runFrom x (.running (.p2Write qm writes dirs res.2 ⟨i, hi_lt⟩ (encodeBlock res.1))
        ih (c * (W : ℤ) + (i : ℤ)) (midTape (i + 1)) h2 t2) (i + 1) =
        .running (.p2Skip qm writes dirs res.2 ⟨0, hW⟩) ih (c * (W : ℤ)) t1' h2 t2 ∧
      ∀ m ≤ i + 1,
        let cfg := T.runFrom x (.running (.p2Write qm writes dirs res.2 ⟨i, hi_lt⟩ (encodeBlock res.1))
          ih (c * (W : ℤ) + (i : ℤ)) (midTape (i + 1)) h2 t2) m
        c * (W : ℤ) ≤ cfg.h1 ∧ cfg.h1 ≤ (c + 1) * (W : ℤ) ∧ cfg.h2 = h2 := by
    intro i
    induction i with
    | zero =>
        intro hi_lt
        have hup : Function.update (midTape 1) (c * (W : ℤ)) (encodeBlock res.1 ⟨0, hi_lt⟩) = t1' := by
          rw [show t1' = _ from (cellAt_update_block hc1 hc2 res.1).symm]
          funext p; by_cases hp : p = c * (W : ℤ)
          · subst hp; rw [Function.update_self, dif_pos ⟨le_refl _, by nlinarith⟩]
            exact congrArg (encodeBlock res.1) (Fin.ext (by dsimp only [W]; simp))
          · rw [Function.update_of_ne hp]; dsimp only [midTape]
            by_cases h1 : c * (W : ℤ) ≤ p ∧ p < (c + 1) * (W : ℤ)
            · rw [dif_pos ⟨by omega, h1.2⟩, dif_pos h1]
            · rw [dif_neg (by omega), dif_neg h1]
        have hst : T.step x (.running (.p2Write qm writes dirs res.2 ⟨0, hi_lt⟩ (encodeBlock res.1))
            ih (c * (W : ℤ) + ((0 : ℕ) : ℤ)) (midTape 1) h2 t2) =
            .running (.p2Skip qm writes dirs res.2 ⟨0, hW⟩) ih (c * (W : ℤ)) t1' h2 t2 := by
          dsimp only [TypedTM.step, T, compileTyped]
          rw [dif_neg (lt_irrefl 0)]
          simp only [DetTM.moveInput, DetTM.moveWork, Nat.cast_zero, add_zero, hup]
          congr 1; exact update_self_eq _ _
        constructor
        · rw [TypedTM.runFrom_one]; exact hst
        · intro m hm
          cases m with
          | zero =>
              dsimp only [TypedTM.runFrom, TypedTM.TConfig.h1, TypedTM.TConfig.h2]
              rw [Nat.cast_zero, add_zero]
              exact ⟨by omega, by nlinarith, rfl⟩
          | succ m =>
              have hm0 : m = 0 := by omega
              subst hm0; rw [TypedTM.runFrom_one, hst]
              dsimp only [TypedTM.TConfig.h1, TypedTM.TConfig.h2]
              exact ⟨le_refl _, by nlinarith, rfl⟩
    | succ i ihi =>
        intro hi_lt
        have hi_ltZ : ((i + 1 : ℕ) : ℤ) < (W : ℤ) := by omega
        have hup : Function.update (midTape (i + 2)) (c * (W : ℤ) + ((i + 1 : ℕ) : ℤ))
            (encodeBlock res.1 ⟨i + 1, hi_lt⟩) = midTape (i + 1) := by
          funext p; by_cases hp : p = c * (W : ℤ) + ((i + 1 : ℕ) : ℤ)
          · subst hp; rw [Function.update_self]; dsimp only [midTape]
            rw [dif_pos ⟨le_refl _, by nlinarith⟩]
            exact congrArg (encodeBlock res.1) (Fin.ext (by dsimp only; omega))
          · rw [Function.update_of_ne hp]; dsimp only [midTape]
            by_cases h1 : c * (W : ℤ) + ((i + 2 : ℕ) : ℤ) ≤ p ∧ p < (c + 1) * (W : ℤ)
            · rw [dif_pos h1, dif_pos ⟨by omega, h1.2⟩]
            · rw [dif_neg h1, dif_neg (by omega)]
        have hst : T.step x (.running (.p2Write qm writes dirs res.2 ⟨i + 1, hi_lt⟩ (encodeBlock res.1))
            ih (c * (W : ℤ) + ((i + 1 : ℕ) : ℤ)) (midTape (i + 2)) h2 t2) =
            .running (.p2Write qm writes dirs res.2 ⟨i, by omega⟩ (encodeBlock res.1))
              ih (c * (W : ℤ) + (i : ℤ)) (midTape (i + 1)) h2 t2 := by
          dsimp only [TypedTM.step, T, compileTyped]
          rw [dif_pos (Nat.succ_pos i)]
          dsimp only [DetTM.moveInput, DetTM.moveWork, Nat.add_sub_cancel]
          rw [hup]
          congr 1
          · omega
          · exact update_self_eq _ _
        rcases ihi (by omega) with ⟨hrun, hsp⟩
        constructor
        · change T.runFrom x (T.step x _) (i + 1) = _
          rw [hst]; exact hrun
        · intro m hm
          cases m with
          | zero =>
              dsimp only [TypedTM.runFrom, TypedTM.TConfig.h1, TypedTM.TConfig.h2]
              exact ⟨by omega, by nlinarith, rfl⟩
          | succ m =>
              change c * (W : ℤ) ≤ (T.runFrom x (T.step x _) m).h1 ∧
                (T.runFrom x (T.step x _) m).h1 ≤ (c + 1) * (W : ℤ) ∧
                (T.runFrom x (T.step x _) m).h2 = h2
              rw [hst]; exact hsp m (by omega)
  -- Sub-step C: `p2Skip` (W steps)
  have hskip : ∀ (rem i : ℕ) (hi_lt : i < W), i + rem = W →
      T.runFrom x (.running (.p2Skip qm writes dirs res.2 ⟨i, hi_lt⟩)
        ih (c * (W : ℤ) + (i : ℤ)) t1' h2 t2) rem =
        .running (.p2Check qm writes dirs res.2) ih ((c + 1) * (W : ℤ)) t1' h2 t2 ∧
      ∀ m ≤ rem,
        let cfg := T.runFrom x (.running (.p2Skip qm writes dirs res.2 ⟨i, hi_lt⟩)
          ih (c * (W : ℤ) + (i : ℤ)) t1' h2 t2) m
        c * (W : ℤ) ≤ cfg.h1 ∧ cfg.h1 ≤ (c + 1) * (W : ℤ) ∧ cfg.h2 = h2 := by
    intro rem
    induction rem with
    | zero => intro i _ hsum; omega
    | succ rem ihr =>
        intro i hi_lt hsum
        have hi_ltZ : (i : ℤ) < (W : ℤ) := by omega
        by_cases hnext : i + 1 < W
        · have hst : T.step x (.running (.p2Skip qm writes dirs res.2 ⟨i, hi_lt⟩)
              ih (c * (W : ℤ) + (i : ℤ)) t1' h2 t2) =
              .running (.p2Skip qm writes dirs res.2 ⟨i + 1, hnext⟩)
                ih (c * (W : ℤ) + ((i + 1 : ℕ) : ℤ)) t1' h2 t2 := by
            dsimp only [TypedTM.step, T, compileTyped]
            rw [dif_pos hnext]
            dsimp only [DetTM.moveInput, DetTM.moveWork]
            congr 1
            · omega
            · exact update_self_eq _ _
            · exact update_self_eq _ _
          rcases ihr (i + 1) hnext (by omega) with ⟨hrun, hsp⟩
          constructor
          · rw [show rem + 1 = 1 + rem by omega, TypedTM.runFrom_add, TypedTM.runFrom_one, hst]
            exact hrun
          · intro m hm
            cases m with
            | zero =>
                dsimp only [TypedTM.runFrom, TypedTM.TConfig.h1, TypedTM.TConfig.h2]
                exact ⟨by omega, by nlinarith, rfl⟩
            | succ m =>
                rw [show m + 1 = 1 + m by omega, TypedTM.runFrom_add, TypedTM.runFrom_one, hst]
                exact hsp m (by omega)
        · have hrem0 : rem = 0 := by omega
          subst hrem0
          have hst : T.step x (.running (.p2Skip qm writes dirs res.2 ⟨i, hi_lt⟩)
              ih (c * (W : ℤ) + (i : ℤ)) t1' h2 t2) =
              .running (.p2Check qm writes dirs res.2) ih ((c + 1) * (W : ℤ)) t1' h2 t2 := by
            dsimp only [TypedTM.step, T, compileTyped]
            rw [dif_neg hnext]
            dsimp only [DetTM.moveInput, DetTM.moveWork]
            congr 1
            · have hiW : (i : ℤ) + 1 = (W : ℤ) := by omega
              nlinarith
            · exact update_self_eq _ _
            · exact update_self_eq _ _
          constructor
          · rw [TypedTM.runFrom_one]; exact hst
          · intro m hm
            cases m with
            | zero =>
                dsimp only [TypedTM.runFrom, TypedTM.TConfig.h1, TypedTM.TConfig.h2]
                exact ⟨by omega, by nlinarith, rfl⟩
            | succ m =>
                have hm0 : m = 0 := by omega
                subst hm0; rw [TypedTM.runFrom_one, hst]
                dsimp only [TypedTM.TConfig.h1, TypedTM.TConfig.h2]
                exact ⟨by nlinarith, le_refl _, rfl⟩
  rcases hread W 0 hW (fun _ => .blank) (by omega) (fun _ h => by omega) with ⟨hr1, hsp1⟩
  rcases hwrite (W - 1) (by omega) with ⟨hr2, hsp2⟩
  rcases hskip W 0 hW (by omega) with ⟨hr3, hsp3⟩
  have hmidW : midTape (W - 1 + 1) = t1 := by
    funext p; dsimp only [midTape]
    rw [show W - 1 + 1 = W by omega]
    have hmul : (c + 1) * (W : ℤ) = c * (W : ℤ) + (W : ℤ) := by ring
    rw [dif_neg (by omega)]
  rw [hmidW, show W - 1 + 1 = W by omega] at hr2 hsp2
  simp only [Nat.cast_zero, add_zero] at hr1 hsp1 hr3 hsp3
  constructor
  · rw [show 3 * W = W + W + W by omega, TypedTM.runFrom_add, TypedTM.runFrom_add, hr1, hr2, hr3]
  · intro m hm
    by_cases hm1 : m ≤ W
    · exact hsp1 m hm1
    · by_cases hm2 : m ≤ 2 * W
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show W ≤ m by omega)
        rw [TypedTM.runFrom_add, hr1]
        exact hsp2 r (by omega)
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show 2 * W ≤ m by omega)
        rw [show 2 * W = W + W by omega, TypedTM.runFrom_add, TypedTM.runFrom_add, hr1, hr2]
        exact hsp3 r (by omega)

-- Pass 2 full scan + optional right extension
private lemma compile_p2_full {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ} (M : MultiTM Q k) (x : List Bool)
    (qm : Q) (writes : Fin k → MSym) (dirs : Fin k → Dir) (ih : ℕ)
    (lo hi : ℤ) (hle : lo ≤ hi)
    (heads : Fin k → ℤ) (tapes : Fin k → ℤ → MSym)
    (hheads : ∀ j, lo ≤ heads j ∧ heads j ≤ hi)
    (hblank : ∀ j c, (c < lo ∨ hi < c) → tapes j c = .blank)
    (h2 : ℤ) (t2 : ℤ → WorkSym) :
    let T := compileTyped M
    let W := blockWidth k
    let N : ℕ := (hi - lo + 1).toNat
    let headsMid : Fin k → ℤ := fun j => if dirs j = .R then heads j + 1 else heads j
    let tapes' : Fin k → ℤ → MSym := fun j => Function.update (tapes j) (heads j) (writes j)
    let extR : Bool := decide (∃ j : Fin k, heads j = hi ∧ dirs j = .R)
    let hi' : ℤ := if extR then hi + 1 else hi
    ∃ s ≤ N * (3 * W + 1) + (W + 1),
      T.runFrom x (.running (.p2Check qm writes dirs (fun _ => false)) ih (lo * (W : ℤ))
        (cellAt lo hi (mkBlocks heads tapes)) h2 t2) s =
        .running (.p3Check qm dirs (fun _ => false)) ih ((hi' + 1) * (W : ℤ) - 1)
          (cellAt lo hi' (mkBlocks headsMid tapes')) h2 t2 ∧
      ∀ m ≤ s,
        let cfg := T.runFrom x (.running (.p2Check qm writes dirs (fun _ => false)) ih (lo * (W : ℤ))
          (cellAt lo hi (mkBlocks heads tapes)) h2 t2) m
        lo * (W : ℤ) ≤ cfg.h1 ∧ cfg.h1 ≤ (hi' + 1) * (W : ℤ) ∧ cfg.h2 = h2 := by
  let T := compileTyped M
  let W := blockWidth k
  have hW : 0 < W := by dsimp only [W, blockWidth]; omega
  let headsMid : Fin k → ℤ := fun j => if dirs j = .R then heads j + 1 else heads j
  let tapes' : Fin k → ℤ → MSym := fun j => Function.update (tapes j) (heads j) (writes j)
  let B0 := mkBlocks heads tapes
  let B1 := mkBlocks headsMid tapes'
  let partialB : ℤ → ℤ → BlockData k := fun c p => if p < c then B1 p else B0 p
  let carryAt : ℤ → Fin k → Bool := fun c j => decide (heads j + 1 = c ∧ dirs j = .R)
  have hscan : ∀ (rem : ℕ) (c : ℤ), lo ≤ c → c + (rem : ℤ) = hi + 1 →
      T.runFrom x (.running (.p2Check qm writes dirs (carryAt c)) ih (c * (W : ℤ))
        (cellAt lo hi (partialB c)) h2 t2) (rem * (3 * W + 1)) =
        .running (.p2Check qm writes dirs (carryAt (hi + 1))) ih ((hi + 1) * (W : ℤ))
          (cellAt lo hi (partialB (hi + 1))) h2 t2 ∧
      ∀ m ≤ rem * (3 * W + 1),
        let cfg := T.runFrom x (.running (.p2Check qm writes dirs (carryAt c)) ih (c * (W : ℤ))
          (cellAt lo hi (partialB c)) h2 t2) m
        lo * (W : ℤ) ≤ cfg.h1 ∧ cfg.h1 ≤ (hi + 1) * (W : ℤ) ∧ cfg.h2 = h2 := by
    intro rem
    induction rem with
    | zero =>
        intro c _ hsum
        have hc : c = hi + 1 := by omega
        subst hc
        rw [Nat.zero_mul]
        exact ⟨rfl, fun m hm => by
          have hm0 : m = 0 := by omega
          subst hm0; dsimp only [TypedTM.runFrom, TypedTM.TConfig.h1, TypedTM.TConfig.h2]
          exact ⟨by nlinarith, le_refl _, rfl⟩⟩
    | succ rem ihr =>
        intro c hc1 hsum
        have hc2 : c ≤ hi := by omega
        have hne : cellAt lo hi (partialB c) (c * (W : ℤ)) ≠ .blank :=
          cellAt_ne_blank (by nlinarith) (by nlinarith)
        have hst : T.step x (.running (.p2Check qm writes dirs (carryAt c)) ih (c * (W : ℤ))
            (cellAt lo hi (partialB c)) h2 t2) =
            .running (.p2Read qm writes dirs (carryAt c) ⟨0, hW⟩ (fun _ => .blank))
              ih (c * (W : ℤ)) (cellAt lo hi (partialB c)) h2 t2 := by
          simp only [TypedTM.step, T, compileTyped]
          cases hw : cellAt lo hi (partialB c) (c * (W : ℤ)) with
          | blank => exact absurd hw hne
          | zero | one | sep =>
              simp only [DetTM.moveInput, DetTM.moveWork]
              rw [← hw, update_self_eq, update_self_eq]
        rcases compile_p2_block M x qm writes dirs (carryAt c) ih lo hi c hc1 hc2 (partialB c) h2 t2 with
          ⟨hblk, hsp_blk⟩
        have hres1 : (pass2Update writes dirs (carryAt c) (partialB c c)).1 = B1 c := by
          funext j
          dsimp only [pass2Update, partialB, B0, B1, carryAt, headsMid, tapes']
          rw [if_neg (lt_irrefl c)]
          dsimp only [mkBlocks]
          apply Prod.ext
          · dsimp only
            have hd_eq : dirs j = .L ∨ dirs j = .S ∨ dirs j = .R := by cases dirs j <;> simp
            by_cases hj : heads j = c <;> rcases hd_eq with hd | hd | hd <;> simp [hj, hd]
          · dsimp only
            by_cases hj : heads j = c
            · subst hj; simp
            · rw [Function.update_of_ne (Ne.symm hj)]; simp [hj]
        have hres2 : (pass2Update writes dirs (carryAt c) (partialB c c)).2 = carryAt (c + 1) := by
          funext j
          dsimp only [pass2Update, partialB, B0, carryAt]
          rw [if_neg (lt_irrefl c)]
          dsimp only [mkBlocks]
          by_cases hj : heads j = c <;> by_cases hd : dirs j = .R
          · simp [hj, hd]
          · simp [hj, hd]
          · have hne1 : heads j + 1 ≠ c + 1 := by omega
            simp [hj, hd, hne1]
          · simp [hj, hd]
        have hupdB : Function.update (partialB c) c (B1 c) = partialB (c + 1) := by
          funext p; dsimp only [partialB]
          by_cases hp : p = c
          · subst hp; rw [Function.update_self, if_pos (by omega)]
          · rw [Function.update_of_ne hp]
            have hiff : p < c ↔ p < c + 1 := by omega
            rw [if_congr hiff rfl rfl]
        rw [hres1, hres2, hupdB] at hblk
        have hstep_blk : T.runFrom x (.running (.p2Check qm writes dirs (carryAt c)) ih (c * (W : ℤ))
            (cellAt lo hi (partialB c)) h2 t2) (3 * W + 1) =
            .running (.p2Check qm writes dirs (carryAt (c + 1))) ih ((c + 1) * (W : ℤ))
              (cellAt lo hi (partialB (c + 1))) h2 t2 := by
          rw [show 3 * W + 1 = 1 + 3 * W by omega, TypedTM.runFrom_add, TypedTM.runFrom_one, hst]
          exact hblk
        rcases ihr (c + 1) (by omega) (by omega) with ⟨hrest, hsp_rest⟩
        constructor
        · rw [show (rem + 1) * (3 * W + 1) = (3 * W + 1) + rem * (3 * W + 1) by ring,
            TypedTM.runFrom_add, hstep_blk]
          exact hrest
        · intro m hm
          by_cases hm1 : m ≤ 3 * W + 1
          · cases m with
            | zero =>
                dsimp only [TypedTM.runFrom, TypedTM.TConfig.h1, TypedTM.TConfig.h2]
                exact ⟨by nlinarith, by nlinarith, rfl⟩
            | succ m =>
                rw [show m + 1 = 1 + m by omega, TypedTM.runFrom_add, TypedTM.runFrom_one, hst]
                have ⟨h1a, h1b, h2e⟩ := hsp_blk m (by omega)
                exact ⟨by nlinarith, by nlinarith, h2e⟩
          · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show 3 * W + 1 ≤ m by omega)
            rw [TypedTM.runFrom_add, hstep_blk]
            exact hsp_rest r (by nlinarith)
  have hcarry_lo : carryAt lo = fun _ => false := by
    funext j; dsimp only [carryAt]
    have := (hheads j).1; simp [show ¬ (heads j + 1 = lo ∧ dirs j = .R) by omega]
  have hpart_lo : cellAt lo hi (partialB lo) = cellAt lo hi B0 := by
    funext p; unfold cellAt; dsimp only
    by_cases hbd : lo * (blockWidth k : ℤ) ≤ p ∧ p < (hi + 1) * (blockWidth k : ℤ)
    · rw [if_pos hbd, if_pos hbd]
      have hge : lo ≤ p / (blockWidth k : ℤ) := by
        have := Int.ediv_le_ediv (by dsimp only [W] at hW; omega : (0 : ℤ) < (blockWidth k : ℤ)) hbd.1
        rwa [Int.mul_ediv_cancel _ (by dsimp only [W] at hW; omega)] at this
      dsimp only [partialB]; rw [if_neg (by omega)]
    · rw [if_neg hbd, if_neg hbd]
  have hpart_hi : cellAt lo hi (partialB (hi + 1)) = cellAt lo hi B1 := by
    funext p; unfold cellAt; dsimp only
    by_cases hbd : lo * (blockWidth k : ℤ) ≤ p ∧ p < (hi + 1) * (blockWidth k : ℤ)
    · rw [if_pos hbd, if_pos hbd]
      have hlt : p / (blockWidth k : ℤ) < hi + 1 := by
        have hdm := Int.ediv_mul_add_emod p (blockWidth k : ℤ)
        have hm1 : 0 ≤ p % (blockWidth k : ℤ) := Int.emod_nonneg p (by dsimp only [W] at hW; omega)
        nlinarith
      dsimp only [partialB]; rw [if_pos hlt]
    · rw [if_neg hbd, if_neg hbd]
  rcases hscan (hi - lo + 1).toNat lo (le_refl lo) (by omega) with ⟨hsc, hsp_sc⟩
  rw [hcarry_lo, hpart_lo] at hsc hsp_sc
  rw [hpart_hi] at hsc
  have hbl_end : cellAt lo hi B1 ((hi + 1) * (W : ℤ)) = .blank := cellAt_blank_right (le_refl _)
  have hex_iff : (∃ j : Fin k, carryAt (hi + 1) j = true) ↔
      (∃ j : Fin k, heads j = hi ∧ dirs j = .R) := by
    constructor <;> rintro ⟨j, hj⟩ <;> refine ⟨j, ?_⟩
    · dsimp only [carryAt] at hj; rw [decide_eq_true_eq] at hj; exact ⟨by omega, hj.2⟩
    · dsimp only [carryAt]; rw [decide_eq_true_eq]; exact ⟨by omega, hj.2⟩
  by_cases hext : ∃ j : Fin k, heads j = hi ∧ dirs j = .R
  · have hcond : ∃ j : Fin k, carryAt (hi + 1) j = true := hex_iff.mpr hext
    let newB : BlockData k := fun j => (carryAt (hi + 1) j, .blank)
    have hnewB_eq : newB = B1 (hi + 1) := by
      funext j
      have hj_le := (hheads j).2
      dsimp only [newB, B1, carryAt, headsMid, tapes']
      dsimp only [mkBlocks]
      apply Prod.ext
      · by_cases hd : dirs j = .R
        · simp [hd]
        · simp [hd]; omega
      · have hne : hi + 1 ≠ heads j := by omega
        rw [Function.update_of_ne hne, hblank j (hi + 1) (Or.inr (by omega))]
    have hst_ext : T.step x (.running (.p2Check qm writes dirs (carryAt (hi + 1)))
        ih ((hi + 1) * (W : ℤ)) (cellAt lo hi B1) h2 t2) =
        .running (.p2Extend qm dirs (encodeBlock newB) ⟨0, hW⟩)
          ih ((hi + 1) * (W : ℤ)) (cellAt lo hi B1) h2 t2 := by
      dsimp only [TypedTM.step, T, compileTyped]
      rw [hbl_end, if_pos hcond]
      dsimp only [DetTM.moveInput, DetTM.moveWork]
      have hup : Function.update (cellAt lo hi B1) ((hi + 1) * (W : ℤ)) .blank = cellAt lo hi B1 := by
        rw [← hbl_end]; exact update_self_eq _ _
      rw [hup]
      congr 1; exact update_self_eq _ _
    let extTape : ℕ → ℤ → WorkSym := fun len p =>
      if h : (hi + 1) * (W : ℤ) ≤ p ∧ p < (hi + 1) * (W : ℤ) + (len : ℤ) ∧
          (p - (hi + 1) * (W : ℤ)).toNat < W then
        encodeBlock newB ⟨(p - (hi + 1) * (W : ℤ)).toNat, h.2.2⟩
      else cellAt lo hi B1 p
    have hext_loop : ∀ (rem i : ℕ) (hi_lt : i < W), i + rem = W →
        T.runFrom x (.running (.p2Extend qm dirs (encodeBlock newB) ⟨i, hi_lt⟩)
          ih ((hi + 1) * (W : ℤ) + (i : ℤ)) (extTape i) h2 t2) rem =
          .running (.p3Check qm dirs (fun _ => false))
            ih ((hi + 1 + 1) * (W : ℤ) - 1) (cellAt lo (hi + 1) B1) h2 t2 ∧
        ∀ m ≤ rem,
          let cfg := T.runFrom x (.running (.p2Extend qm dirs (encodeBlock newB) ⟨i, hi_lt⟩)
            ih ((hi + 1) * (W : ℤ) + (i : ℤ)) (extTape i) h2 t2) m
          lo * (W : ℤ) ≤ cfg.h1 ∧ cfg.h1 ≤ (hi + 1 + 1) * (W : ℤ) ∧ cfg.h2 = h2 := by
      intro rem
      induction rem with
      | zero => intro i _ hsum; omega
      | succ rem ihr =>
          intro i hi_lt hsum
          have hi_ltZ : (i : ℤ) < (W : ℤ) := by omega
          have hup : Function.update (extTape i) ((hi + 1) * (W : ℤ) + (i : ℤ))
              (encodeBlock newB ⟨i, hi_lt⟩) = extTape (i + 1) := by
            funext p; by_cases hp : p = (hi + 1) * (W : ℤ) + (i : ℤ)
            · subst hp; rw [Function.update_self]; dsimp only [extTape]
              rw [dif_pos ⟨by omega, by omega, by omega⟩]
              exact congrArg (encodeBlock newB) (Fin.ext (by dsimp only; omega))
            · rw [Function.update_of_ne hp]; dsimp only [extTape]
              by_cases h1 : (hi + 1) * (W : ℤ) ≤ p ∧ p < (hi + 1) * (W : ℤ) + (i : ℤ) ∧
                  (p - (hi + 1) * (W : ℤ)).toNat < W
              · rw [dif_pos h1, dif_pos ⟨h1.1, by omega, h1.2.2⟩]
              · rw [dif_neg h1, dif_neg (by omega)]
          by_cases hnext : i + 1 < W
          · have hst : T.step x (.running (.p2Extend qm dirs (encodeBlock newB) ⟨i, hi_lt⟩)
                ih ((hi + 1) * (W : ℤ) + (i : ℤ)) (extTape i) h2 t2) =
                .running (.p2Extend qm dirs (encodeBlock newB) ⟨i + 1, hnext⟩)
                  ih ((hi + 1) * (W : ℤ) + ((i + 1 : ℕ) : ℤ)) (extTape (i + 1)) h2 t2 := by
              dsimp only [TypedTM.step, T, compileTyped]
              rw [dif_pos hnext]
              dsimp only [DetTM.moveInput, DetTM.moveWork]
              rw [hup]
              congr 1
              · omega
              · exact update_self_eq _ _
            rcases ihr (i + 1) hnext (by omega) with ⟨hrun, hsp⟩
            constructor
            · rw [show rem + 1 = 1 + rem by omega, TypedTM.runFrom_add, TypedTM.runFrom_one, hst]
              exact hrun
            · intro m hm
              cases m with
              | zero =>
                  dsimp only [TypedTM.runFrom, TypedTM.TConfig.h1, TypedTM.TConfig.h2]
                  exact ⟨by nlinarith, by nlinarith, rfl⟩
              | succ m =>
                  rw [show m + 1 = 1 + m by omega, TypedTM.runFrom_add, TypedTM.runFrom_one, hst]
                  exact hsp m (by omega)
          · have hrem0 : rem = 0 := by omega
            subst hrem0
            have hextW : extTape (i + 1) = cellAt lo (hi + 1) B1 := by
              have h1 := cellAt_extend_right (lo := lo) (hi := hi) (B := B1) (by omega) newB
              rw [hnewB_eq, Function.update_eq_self] at h1
              rw [← h1]; funext p; dsimp only [extTape]
              have hiW : i + 1 = W := by omega
              rw [hiW]
              dsimp only [W]
              by_cases h : (hi + 1) * (blockWidth k : ℤ) ≤ p ∧ p < (hi + 2) * (blockWidth k : ℤ)
              · have hmul : (hi + 2) * (blockWidth k : ℤ) = (hi + 1) * (blockWidth k : ℤ) + (blockWidth k : ℤ) := by ring
                rw [dif_pos ⟨h.1, by omega, by omega⟩, dif_pos h, hnewB_eq]
              · rw [dif_neg (by intro h2; exact h ⟨h2.1, by nlinarith⟩), dif_neg h]
            have hst : T.step x (.running (.p2Extend qm dirs (encodeBlock newB) ⟨i, hi_lt⟩)
                ih ((hi + 1) * (W : ℤ) + (i : ℤ)) (extTape i) h2 t2) =
                .running (.p3Check qm dirs (fun _ => false))
                  ih ((hi + 1 + 1) * (W : ℤ) - 1) (cellAt lo (hi + 1) B1) h2 t2 := by
              dsimp only [TypedTM.step, T, compileTyped]
              rw [dif_neg hnext]
              dsimp only [DetTM.moveInput, DetTM.moveWork]
              rw [hup, hextW]
              congr 1
              · have hiW : (i : ℤ) + 1 = (W : ℤ) := by omega
                nlinarith
              · exact update_self_eq _ _
            constructor
            · rw [TypedTM.runFrom_one]; exact hst
            · intro m hm
              cases m with
              | zero =>
                  dsimp only [TypedTM.runFrom, TypedTM.TConfig.h1, TypedTM.TConfig.h2]
                  exact ⟨by nlinarith, by nlinarith, rfl⟩
              | succ m =>
                  have hm0 : m = 0 := by omega
                  subst hm0; rw [TypedTM.runFrom_one, hst]
                  dsimp only [TypedTM.TConfig.h1, TypedTM.TConfig.h2]
                  exact ⟨by nlinarith, by nlinarith, rfl⟩
    have hext0 : extTape 0 = cellAt lo hi B1 := by
      funext p; dsimp only [extTape]; rw [dif_neg (by omega)]
    rcases hext_loop W 0 hW (by omega) with ⟨hr_ext, hsp_ext⟩
    simp only [Nat.cast_zero, add_zero, hext0] at hr_ext hsp_ext
    dsimp only
    rw [decide_eq_true hext, if_pos rfl]
    refine ⟨(hi - lo + 1).toNat * (3 * W + 1) + 1 + W, by dsimp only [W]; omega, ?_, ?_⟩
    · rw [TypedTM.runFrom_add, TypedTM.runFrom_add, hsc, TypedTM.runFrom_one, hst_ext, hr_ext]
    · intro m hm
      by_cases hm1 : m ≤ (hi - lo + 1).toNat * (3 * W + 1)
      · have ⟨h1a, h1b, h2e⟩ := hsp_sc m hm1
        exact ⟨h1a, by nlinarith, h2e⟩
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show (hi - lo + 1).toNat * (3 * W + 1) ≤ m by omega)
        rw [TypedTM.runFrom_add, hsc]
        cases r with
        | zero =>
            dsimp only [TypedTM.runFrom, TypedTM.TConfig.h1, TypedTM.TConfig.h2]
            exact ⟨by nlinarith, by nlinarith, rfl⟩
        | succ r =>
            rw [show r + 1 = 1 + r by omega, TypedTM.runFrom_add, TypedTM.runFrom_one, hst_ext]
            exact hsp_ext r (by omega)
  · have hcond : ¬ (∃ j : Fin k, carryAt (hi + 1) j = true) := fun h => hext (hex_iff.mp h)
    have hst_noext : T.step x (.running (.p2Check qm writes dirs (carryAt (hi + 1)))
        ih ((hi + 1) * (W : ℤ)) (cellAt lo hi B1) h2 t2) =
        .running (.p3Check qm dirs (fun _ => false))
          ih ((hi + 1) * (W : ℤ) - 1) (cellAt lo hi B1) h2 t2 := by
      dsimp only [TypedTM.step, T, compileTyped]
      rw [hbl_end, if_neg hcond]
      dsimp only [DetTM.moveInput, DetTM.moveWork]
      have hup : Function.update (cellAt lo hi B1) ((hi + 1) * (W : ℤ)) .blank = cellAt lo hi B1 := by
        rw [← hbl_end]; exact update_self_eq _ _
      rw [hup]
      congr 1; exact update_self_eq _ _
    dsimp only
    rw [decide_eq_false hext, if_neg (by decide)]
    refine ⟨(hi - lo + 1).toNat * (3 * W + 1) + 1, by dsimp only [W]; omega, ?_, ?_⟩
    · rw [TypedTM.runFrom_add, hsc, TypedTM.runFrom_one, hst_noext]
    · intro m hm
      by_cases hm1 : m ≤ (hi - lo + 1).toNat * (3 * W + 1)
      · exact hsp_sc m hm1
      · have hmeq : m = (hi - lo + 1).toNat * (3 * W + 1) + 1 := by omega
        subst hmeq
        rw [TypedTM.runFrom_add, hsc, TypedTM.runFrom_one, hst_noext]
        dsimp only [TypedTM.TConfig.h1, TypedTM.TConfig.h2]
        exact ⟨by nlinarith, by dsimp only [W]; omega, rfl⟩

-- Pass 3 single block (`p3Read` + `p3Write` + `p3Skip`, taking `3 * W` steps)
private lemma compile_p3_block {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ} (M : MultiTM Q k) (x : List Bool)
    (qm : Q) (dirs : Fin k → Dir) (carryL : Fin k → Bool)
    (ih : ℕ) (lo hi c : ℤ) (hc1 : lo ≤ c) (hc2 : c ≤ hi)
    (B : ℤ → BlockData k) (h2 : ℤ) (t2 : ℤ → WorkSym) :
    let T := compileTyped M
    let W := blockWidth k
    let res := pass3Update dirs carryL (B c)
    T.runFrom x (.running (.p3Read qm dirs carryL ⟨W - 1, by dsimp only [W, blockWidth]; omega⟩
      (fun _ => .blank)) ih (c * (W : ℤ) + ((W - 1 : ℕ) : ℤ)) (cellAt lo hi B) h2 t2) (3 * W) =
      .running (.p3Check qm dirs res.2) ih (c * (W : ℤ) - 1)
        (cellAt lo hi (Function.update B c res.1)) h2 t2 ∧
    ∀ m ≤ 3 * W,
      let cfg := T.runFrom x (.running (.p3Read qm dirs carryL
        ⟨W - 1, by dsimp only [W, blockWidth]; omega⟩ (fun _ => .blank))
        ih (c * (W : ℤ) + ((W - 1 : ℕ) : ℤ)) (cellAt lo hi B) h2 t2) m
      c * (W : ℤ) - 1 ≤ cfg.h1 ∧ cfg.h1 ≤ (c + 1) * (W : ℤ) ∧ cfg.h2 = h2 := by
  let T := compileTyped M
  let W := blockWidth k
  have hW : 0 < W := by dsimp only [W, blockWidth]; omega
  let t1 := cellAt lo hi B
  let res := pass3Update dirs carryL (B c)
  let t1' := cellAt lo hi (Function.update B c res.1)
  -- Sub-step A: `p3Read` (W steps, reading right-to-left from `W - 1` down to `0`)
  have hread : ∀ (i : ℕ) (hi_lt : i < W) (buf : Fin W → WorkSym),
      (∀ idx : Fin W, i < idx.val → buf idx = encodeBlock (B c) idx) →
      T.runFrom x (.running (.p3Read qm dirs carryL ⟨i, hi_lt⟩ buf)
        ih (c * (W : ℤ) + (i : ℤ)) t1 h2 t2) (i + 1) =
        .running (.p3Write qm dirs res.2 ⟨0, hW⟩ (encodeBlock res.1))
          ih (c * (W : ℤ)) t1 h2 t2 ∧
      ∀ m ≤ i + 1,
        let cfg := T.runFrom x (.running (.p3Read qm dirs carryL ⟨i, hi_lt⟩ buf)
          ih (c * (W : ℤ) + (i : ℤ)) t1 h2 t2) m
        c * (W : ℤ) - 1 ≤ cfg.h1 ∧ cfg.h1 ≤ (c + 1) * (W : ℤ) ∧ cfg.h2 = h2 := by
    intro i
    induction i with
    | zero =>
        intro hi_lt buf hbuf
        have hcell : t1 (c * (W : ℤ) + ((0 : ℕ) : ℤ)) = encodeBlock (B c) ⟨0, hi_lt⟩ :=
          cellAt_at hc1 hc2 ⟨0, hi_lt⟩
        let buf' := Function.update buf ⟨0, hi_lt⟩ (t1 (c * (W : ℤ) + ((0 : ℕ) : ℤ)))
        have hbuf_eq : buf' = encodeBlock (B c) := by
          funext idx; by_cases heq : idx = ⟨0, hi_lt⟩
          · subst heq; dsimp only [buf']; rw [Function.update_self, hcell]
          · have hgt : 0 < idx.val := by have : idx.val ≠ 0 := fun h => heq (Fin.ext h); omega
            dsimp only [buf']; rw [Function.update_of_ne heq]; exact hbuf idx hgt
        have hdec : decodeBlock buf' = B c := by rw [hbuf_eq]; exact decodeBlock_encodeBlock (B c)
        have hst : T.step x (.running (.p3Read qm dirs carryL ⟨0, hi_lt⟩ buf)
            ih (c * (W : ℤ) + ((0 : ℕ) : ℤ)) t1 h2 t2) =
            .running (.p3Write qm dirs res.2 ⟨0, hW⟩ (encodeBlock res.1))
              ih (c * (W : ℤ)) t1 h2 t2 := by
          dsimp only [TypedTM.step, T, compileTyped]
          rw [dif_neg (lt_irrefl 0)]
          dsimp only [DetTM.moveInput, DetTM.moveWork]
          change TypedTM.TConfig.running (CompileState.p3Write qm dirs (pass3Update dirs carryL (decodeBlock buf')).2
            ⟨0, hW⟩ (encodeBlock (pass3Update dirs carryL (decodeBlock buf')).1)) _ _ _ _ _ = _
          rw [hdec]
          simp only [Nat.cast_zero, add_zero]
          congr 1
          · exact update_self_eq _ _
          · exact update_self_eq _ _
        constructor
        · rw [TypedTM.runFrom_one]; exact hst
        · intro m hm
          cases m with
          | zero =>
              dsimp only [TypedTM.runFrom, TypedTM.TConfig.h1, TypedTM.TConfig.h2]
              rw [Nat.cast_zero, add_zero]
              exact ⟨by omega, by nlinarith, rfl⟩
          | succ m =>
              have hm0 : m = 0 := by omega
              subst hm0; rw [TypedTM.runFrom_one, hst]
              dsimp only [TypedTM.TConfig.h1, TypedTM.TConfig.h2]
              exact ⟨by omega, by nlinarith, rfl⟩
    | succ i ihi =>
        intro hi_lt buf hbuf
        have hi_ltZ : ((i + 1 : ℕ) : ℤ) < (W : ℤ) := by omega
        have hcell : t1 (c * (W : ℤ) + ((i + 1 : ℕ) : ℤ)) = encodeBlock (B c) ⟨i + 1, hi_lt⟩ :=
          cellAt_at hc1 hc2 ⟨i + 1, hi_lt⟩
        let buf' := Function.update buf ⟨i + 1, hi_lt⟩ (t1 (c * (W : ℤ) + ((i + 1 : ℕ) : ℤ)))
        have hbuf' : ∀ idx : Fin W, i < idx.val → buf' idx = encodeBlock (B c) idx := by
          intro idx hidx
          by_cases heq : idx = ⟨i + 1, hi_lt⟩
          · subst heq; dsimp only [buf']; rw [Function.update_self, hcell]
          · have hgt : i + 1 < idx.val := by have : idx.val ≠ i + 1 := fun h => heq (Fin.ext h); omega
            dsimp only [buf']; rw [Function.update_of_ne heq]; exact hbuf idx hgt
        have hst : T.step x (.running (.p3Read qm dirs carryL ⟨i + 1, hi_lt⟩ buf)
            ih (c * (W : ℤ) + ((i + 1 : ℕ) : ℤ)) t1 h2 t2) =
            .running (.p3Read qm dirs carryL ⟨i, by omega⟩ buf')
              ih (c * (W : ℤ) + (i : ℤ)) t1 h2 t2 := by
          dsimp only [TypedTM.step, T, compileTyped]
          rw [dif_pos (Nat.succ_pos i)]
          dsimp only [DetTM.moveInput, DetTM.moveWork, Nat.add_sub_cancel]
          congr 1
          · omega
          · exact update_self_eq _ _
          · exact update_self_eq _ _
        rcases ihi (by omega) buf' hbuf' with ⟨hrun, hsp⟩
        constructor
        · rw [show i + 1 + 1 = 1 + (i + 1) by omega, TypedTM.runFrom_add, TypedTM.runFrom_one, hst]
          exact hrun
        · intro m hm
          cases m with
          | zero =>
              dsimp only [TypedTM.runFrom, TypedTM.TConfig.h1, TypedTM.TConfig.h2]
              exact ⟨by omega, by nlinarith, rfl⟩
          | succ m =>
              rw [show m + 1 = 1 + m by omega, TypedTM.runFrom_add, TypedTM.runFrom_one, hst]
              exact hsp m (by omega)
  -- Sub-step B: `p3Write` (W steps, writing left-to-right from `0` to `W - 1`)
  let midTape : ℕ → ℤ → WorkSym := fun len p =>
    if h : c * (W : ℤ) ≤ p ∧ p < c * (W : ℤ) + (len : ℤ) ∧ (p - c * (W : ℤ)).toNat < W then
      encodeBlock res.1 ⟨(p - c * (W : ℤ)).toNat, h.2.2⟩
    else t1 p
  have hwrite : ∀ (rem i : ℕ) (hi_lt : i < W), i + rem = W →
      T.runFrom x (.running (.p3Write qm dirs res.2 ⟨i, hi_lt⟩ (encodeBlock res.1))
        ih (c * (W : ℤ) + (i : ℤ)) (midTape i) h2 t2) rem =
        .running (.p3Skip qm dirs res.2 ⟨W - 1, by omega⟩)
          ih (c * (W : ℤ) + ((W - 1 : ℕ) : ℤ)) t1' h2 t2 ∧
      ∀ m ≤ rem,
        let cfg := T.runFrom x (.running (.p3Write qm dirs res.2 ⟨i, hi_lt⟩ (encodeBlock res.1))
          ih (c * (W : ℤ) + (i : ℤ)) (midTape i) h2 t2) m
        c * (W : ℤ) - 1 ≤ cfg.h1 ∧ cfg.h1 ≤ (c + 1) * (W : ℤ) ∧ cfg.h2 = h2 := by
    intro rem
    induction rem with
    | zero => intro i _ hsum; omega
    | succ rem ihr =>
        intro i hi_lt hsum
        have hi_ltZ : (i : ℤ) < (W : ℤ) := by omega
        have hW1Z : ((W - 1 : ℕ) : ℤ) ≤ (W : ℤ) := by omega
        have hup : Function.update (midTape i) (c * (W : ℤ) + (i : ℤ))
            (encodeBlock res.1 ⟨i, hi_lt⟩) = midTape (i + 1) := by
          funext p; by_cases hp : p = c * (W : ℤ) + (i : ℤ)
          · subst hp; rw [Function.update_self]; dsimp only [midTape]
            rw [dif_pos ⟨by omega, by omega, by omega⟩]
            exact congrArg (encodeBlock res.1) (Fin.ext (by dsimp only; omega))
          · rw [Function.update_of_ne hp]; dsimp only [midTape]
            by_cases h1 : c * (W : ℤ) ≤ p ∧ p < c * (W : ℤ) + (i : ℤ) ∧ (p - c * (W : ℤ)).toNat < W
            · rw [dif_pos h1, dif_pos ⟨h1.1, by omega, h1.2.2⟩]
            · rw [dif_neg h1, dif_neg (by omega)]
        by_cases hnext : i + 1 < W
        · have hst : T.step x (.running (.p3Write qm dirs res.2 ⟨i, hi_lt⟩ (encodeBlock res.1))
              ih (c * (W : ℤ) + (i : ℤ)) (midTape i) h2 t2) =
              .running (.p3Write qm dirs res.2 ⟨i + 1, hnext⟩ (encodeBlock res.1))
                ih (c * (W : ℤ) + ((i + 1 : ℕ) : ℤ)) (midTape (i + 1)) h2 t2 := by
            dsimp only [TypedTM.step, T, compileTyped]
            rw [dif_pos hnext]
            dsimp only [DetTM.moveInput, DetTM.moveWork]
            rw [hup]
            congr 1
            · omega
            · exact update_self_eq _ _
          rcases ihr (i + 1) hnext (by omega) with ⟨hrun, hsp⟩
          constructor
          · rw [show rem + 1 = 1 + rem by omega, TypedTM.runFrom_add, TypedTM.runFrom_one, hst]
            exact hrun
          · intro m hm
            cases m with
            | zero =>
                dsimp only [TypedTM.runFrom, TypedTM.TConfig.h1, TypedTM.TConfig.h2]
                exact ⟨by omega, by nlinarith, rfl⟩
            | succ m =>
                rw [show m + 1 = 1 + m by omega, TypedTM.runFrom_add, TypedTM.runFrom_one, hst]
                exact hsp m (by omega)
        · have hrem0 : rem = 0 := by omega
          subst hrem0
          have hmidW : midTape (i + 1) = t1' := by
            rw [show t1' = _ from (cellAt_update_block hc1 hc2 res.1).symm]
            funext p; dsimp only [midTape]
            have hiW : i + 1 = W := by omega
            rw [hiW]
            by_cases h : c * (W : ℤ) ≤ p ∧ p < (c + 1) * (W : ℤ)
            · have hmul : (c + 1) * (W : ℤ) = c * (W : ℤ) + (W : ℤ) := by ring
              rw [dif_pos ⟨h.1, by omega, by omega⟩, dif_pos h]
            · rw [dif_neg (by intro h2; exact h ⟨h2.1, by nlinarith⟩), dif_neg h]
          have hst : T.step x (.running (.p3Write qm dirs res.2 ⟨i, hi_lt⟩ (encodeBlock res.1))
              ih (c * (W : ℤ) + (i : ℤ)) (midTape i) h2 t2) =
              .running (.p3Skip qm dirs res.2 ⟨W - 1, by omega⟩)
                ih (c * (W : ℤ) + ((W - 1 : ℕ) : ℤ)) t1' h2 t2 := by
            dsimp only [TypedTM.step, T, compileTyped]
            rw [dif_neg hnext]
            dsimp only [DetTM.moveInput, DetTM.moveWork]
            rw [hup, hmidW]
            congr 1
            · omega
            · exact update_self_eq _ _
          constructor
          · rw [TypedTM.runFrom_one]; exact hst
          · intro m hm
            cases m with
            | zero =>
                dsimp only [TypedTM.runFrom, TypedTM.TConfig.h1, TypedTM.TConfig.h2]
                exact ⟨by omega, by nlinarith, rfl⟩
            | succ m =>
                have hm0 : m = 0 := by omega
                subst hm0; rw [TypedTM.runFrom_one, hst]
                dsimp only [TypedTM.TConfig.h1, TypedTM.TConfig.h2]
                exact ⟨by omega, by nlinarith, rfl⟩
  -- Sub-step C: `p3Skip` (W steps, moving left from `W - 1` down to `-1`)
  have hskip : ∀ (i : ℕ) (hi_lt : i < W),
      T.runFrom x (.running (.p3Skip qm dirs res.2 ⟨i, hi_lt⟩)
        ih (c * (W : ℤ) + (i : ℤ)) t1' h2 t2) (i + 1) =
        .running (.p3Check qm dirs res.2) ih (c * (W : ℤ) - 1) t1' h2 t2 ∧
      ∀ m ≤ i + 1,
        let cfg := T.runFrom x (.running (.p3Skip qm dirs res.2 ⟨i, hi_lt⟩)
          ih (c * (W : ℤ) + (i : ℤ)) t1' h2 t2) m
        c * (W : ℤ) - 1 ≤ cfg.h1 ∧ cfg.h1 ≤ (c + 1) * (W : ℤ) ∧ cfg.h2 = h2 := by
    intro i
    induction i with
    | zero =>
        intro hi_lt
        have hst : T.step x (.running (.p3Skip qm dirs res.2 ⟨0, hi_lt⟩)
            ih (c * (W : ℤ) + ((0 : ℕ) : ℤ)) t1' h2 t2) =
            .running (.p3Check qm dirs res.2) ih (c * (W : ℤ) - 1) t1' h2 t2 := by
          dsimp only [TypedTM.step, T, compileTyped]
          rw [dif_neg (lt_irrefl 0)]
          dsimp only [DetTM.moveInput, DetTM.moveWork]
          rw [Nat.cast_zero, add_zero]
          congr 1
          · exact update_self_eq _ _
          · exact update_self_eq _ _
        constructor
        · rw [TypedTM.runFrom_one]; exact hst
        · intro m hm
          cases m with
          | zero =>
              dsimp only [TypedTM.runFrom, TypedTM.TConfig.h1, TypedTM.TConfig.h2]
              rw [Nat.cast_zero, add_zero]
              exact ⟨by omega, by nlinarith, rfl⟩
          | succ m =>
              have hm0 : m = 0 := by omega
              subst hm0; rw [TypedTM.runFrom_one, hst]
              dsimp only [TypedTM.TConfig.h1, TypedTM.TConfig.h2]
              exact ⟨le_refl _, by nlinarith, rfl⟩
    | succ i ihi =>
        intro hi_lt
        have hi_ltZ : ((i + 1 : ℕ) : ℤ) < (W : ℤ) := by omega
        have hst : T.step x (.running (.p3Skip qm dirs res.2 ⟨i + 1, hi_lt⟩)
            ih (c * (W : ℤ) + ((i + 1 : ℕ) : ℤ)) t1' h2 t2) =
            .running (.p3Skip qm dirs res.2 ⟨i, by omega⟩) ih (c * (W : ℤ) + (i : ℤ)) t1' h2 t2 := by
          dsimp only [TypedTM.step, T, compileTyped]
          rw [dif_pos (Nat.succ_pos i)]
          dsimp only [DetTM.moveInput, DetTM.moveWork, Nat.add_sub_cancel]
          congr 1
          · omega
          · exact update_self_eq _ _
          · exact update_self_eq _ _
        rcases ihi (by omega) with ⟨hrun, hsp⟩
        constructor
        · rw [show i + 1 + 1 = 1 + (i + 1) by omega, TypedTM.runFrom_add, TypedTM.runFrom_one, hst]
          exact hrun
        · intro m hm
          cases m with
          | zero =>
              dsimp only [TypedTM.runFrom, TypedTM.TConfig.h1, TypedTM.TConfig.h2]
              exact ⟨by omega, by nlinarith, rfl⟩
          | succ m =>
              rw [show m + 1 = 1 + m by omega, TypedTM.runFrom_add, TypedTM.runFrom_one, hst]
              exact hsp m (by omega)
  rcases hread (W - 1) (by omega) (fun _ => .blank) (fun idx h => by omega) with ⟨hr1, hsp1⟩
  rcases hwrite W 0 hW (by omega) with ⟨hr2, hsp2⟩
  rcases hskip (W - 1) (by omega) with ⟨hr3, hsp3⟩
  have hmid0 : midTape 0 = t1 := by funext p; dsimp only [midTape]; rw [dif_neg (by omega)]
  rw [show W - 1 + 1 = W by omega] at hr1 hsp1 hr3 hsp3
  simp only [Nat.cast_zero, add_zero, hmid0] at hr2 hsp2
  constructor
  · rw [show 3 * W = W + W + W by omega, TypedTM.runFrom_add, TypedTM.runFrom_add, hr1, hr2, hr3]
  · intro m hm
    by_cases hm1 : m ≤ W
    · exact hsp1 m hm1
    · by_cases hm2 : m ≤ 2 * W
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show W ≤ m by omega)
        rw [TypedTM.runFrom_add, hr1]
        exact hsp2 r (by omega)
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show 2 * W ≤ m by omega)
        rw [show 2 * W = W + W by omega, TypedTM.runFrom_add, TypedTM.runFrom_add, hr1, hr2]
        exact hsp3 r (by omega)

-- Pass 3 full scan + optional left extension
private lemma compile_p3_full {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ} (M : MultiTM Q k) (x : List Bool)
    (qm : Q) (dirs : Fin k → Dir) (ih : ℕ)
    (lo hi' : ℤ) (hle : lo ≤ hi')
    (heads : Fin k → ℤ) (tapes' : Fin k → ℤ → MSym)
    (hheads : ∀ j, lo ≤ heads j ∧ heads j ≤ hi')
    (_hheadsMid : ∀ j, lo ≤ (if dirs j = .R then heads j + 1 else heads j) ∧
      (if dirs j = .R then heads j + 1 else heads j) ≤ hi')
    (hblank' : ∀ j c, (c < lo ∨ hi' < c) → tapes' j c = .blank)
    (h2 : ℤ) (t2 : ℤ → WorkSym) :
    let T := compileTyped M
    let W := blockWidth k
    let N' : ℕ := (hi' - lo + 1).toNat
    let headsMid : Fin k → ℤ := fun j => if dirs j = .R then heads j + 1 else heads j
    let heads' : Fin k → ℤ := fun j => DetTM.moveWork (heads j) (dirs j)
    let extL : Bool := decide (∃ j : Fin k, heads j = lo ∧ dirs j = .L)
    let lo' : ℤ := if extL then lo - 1 else lo
    ∃ s ≤ N' * (3 * W + 1) + (W + 1),
      T.runFrom x (.running (.p3Check qm dirs (fun _ => false)) ih ((hi' + 1) * (W : ℤ) - 1)
        (cellAt lo hi' (mkBlocks headsMid tapes')) h2 t2) s =
        .running (.p1Check qm (fun _ => .blank)) ih (lo' * (W : ℤ))
          (cellAt lo' hi' (mkBlocks heads' tapes')) h2 t2 ∧
      ∀ m ≤ s,
        let cfg := T.runFrom x (.running (.p3Check qm dirs (fun _ => false)) ih ((hi' + 1) * (W : ℤ) - 1)
          (cellAt lo hi' (mkBlocks headsMid tapes')) h2 t2) m
        lo' * (W : ℤ) - 1 ≤ cfg.h1 ∧ cfg.h1 ≤ (hi' + 1) * (W : ℤ) ∧ cfg.h2 = h2 := by
  let T := compileTyped M
  let W := blockWidth k
  have hW : 0 < W := by dsimp only [W, blockWidth]; omega
  let headsMid : Fin k → ℤ := fun j => if dirs j = .R then heads j + 1 else heads j
  let heads' : Fin k → ℤ := fun j => DetTM.moveWork (heads j) (dirs j)
  let B1 := mkBlocks headsMid tapes'
  let B2 := mkBlocks heads' tapes'
  let partialB : ℤ → ℤ → BlockData k := fun c p => if c < p then B2 p else B1 p
  let carryAt : ℤ → Fin k → Bool := fun c j => decide (heads j - 1 = c ∧ dirs j = .L)
  have hscan : ∀ (rem : ℕ) (c : ℤ), c ≤ hi' → lo + (rem : ℤ) = c + 1 →
      T.runFrom x (.running (.p3Check qm dirs (carryAt c)) ih ((c + 1) * (W : ℤ) - 1)
        (cellAt lo hi' (partialB c)) h2 t2) (rem * (3 * W + 1)) =
        .running (.p3Check qm dirs (carryAt (lo - 1))) ih (lo * (W : ℤ) - 1)
          (cellAt lo hi' (partialB (lo - 1))) h2 t2 ∧
      ∀ m ≤ rem * (3 * W + 1),
        let cfg := T.runFrom x (.running (.p3Check qm dirs (carryAt c)) ih ((c + 1) * (W : ℤ) - 1)
          (cellAt lo hi' (partialB c)) h2 t2) m
        lo * (W : ℤ) - 1 ≤ cfg.h1 ∧ cfg.h1 ≤ (hi' + 1) * (W : ℤ) ∧ cfg.h2 = h2 := by
    intro rem
    induction rem with
    | zero =>
        intro c _ hsum
        have hc : c = lo - 1 := by omega
        subst hc
        have hpos : (lo - 1 + 1) * (W : ℤ) - 1 = lo * (W : ℤ) - 1 := by ring
        rw [hpos, Nat.zero_mul]
        exact ⟨rfl, fun m hm => by
          have hm0 : m = 0 := by omega
          subst hm0; dsimp only [TypedTM.runFrom, TypedTM.TConfig.h1, TypedTM.TConfig.h2]
          exact ⟨le_refl _, by nlinarith, rfl⟩⟩
    | succ rem ihr =>
        intro c hc2 hsum
        have hc1 : lo ≤ c := by omega
        have hpos_eq : (c + 1) * (W : ℤ) - 1 = c * (W : ℤ) + ((W - 1 : ℕ) : ℤ) := by
          have : ((W - 1 : ℕ) : ℤ) = (W : ℤ) - 1 := by omega
          rw [this]; ring
        have hne : cellAt lo hi' (partialB c) ((c + 1) * (W : ℤ) - 1) ≠ .blank :=
          cellAt_ne_blank (by nlinarith) (by nlinarith)
        have hst : T.step x (.running (.p3Check qm dirs (carryAt c)) ih ((c + 1) * (W : ℤ) - 1)
            (cellAt lo hi' (partialB c)) h2 t2) =
            .running (.p3Read qm dirs (carryAt c) ⟨W - 1, by omega⟩ (fun _ => .blank))
              ih (c * (W : ℤ) + ((W - 1 : ℕ) : ℤ)) (cellAt lo hi' (partialB c)) h2 t2 := by
          dsimp only [TypedTM.step, T, compileTyped]
          cases hw : cellAt lo hi' (partialB c) ((c + 1) * (W : ℤ) - 1) with
          | blank => exact absurd hw hne
          | zero | one | sep =>
              dsimp only [DetTM.moveInput, DetTM.moveWork]
              rw [← hw, update_self_eq, update_self_eq, hpos_eq]
        rcases compile_p3_block M x qm dirs (carryAt c) ih lo hi' c hc1 hc2 (partialB c) h2 t2 with
          ⟨hblk, hsp_blk⟩
        have hres1 : (pass3Update dirs (carryAt c) (partialB c c)).1 = B2 c := by
          funext j
          dsimp only [pass3Update, partialB, B1, B2, carryAt, headsMid, heads']
          rw [if_neg (lt_irrefl c)]
          dsimp only [mkBlocks]
          apply Prod.ext
          · dsimp only
            have hd_eq : dirs j = .L ∨ dirs j = .S ∨ dirs j = .R := by cases dirs j <;> simp
            by_cases hj : heads j = c <;> rcases hd_eq with hd | hd | hd <;>
              simp [hj, hd, DetTM.moveWork]
          · rfl
        have hres2 : (pass3Update dirs (carryAt c) (partialB c c)).2 = carryAt (c - 1) := by
          funext j
          dsimp only [pass3Update, partialB, B1, carryAt, headsMid]
          rw [if_neg (lt_irrefl c)]
          dsimp only [mkBlocks]
          have hd_eq : dirs j = .L ∨ dirs j = .S ∨ dirs j = .R := by cases dirs j <;> simp
          by_cases hj : heads j = c <;> rcases hd_eq with hd | hd | hd <;> simp [hj, hd]
        have hupdB : Function.update (partialB c) c (B2 c) = partialB (c - 1) := by
          funext p; dsimp only [partialB]
          by_cases hp : p = c
          · subst hp; rw [Function.update_self, if_pos (by omega)]
          · rw [Function.update_of_ne hp]
            have hiff : c < p ↔ c - 1 < p := by omega
            rw [if_congr hiff rfl rfl]
        rw [hres1, hres2, hupdB] at hblk
        have hpos_next : c * (W : ℤ) - 1 = (c - 1 + 1) * (W : ℤ) - 1 := by ring
        have hstep_blk : T.runFrom x (.running (.p3Check qm dirs (carryAt c)) ih ((c + 1) * (W : ℤ) - 1)
            (cellAt lo hi' (partialB c)) h2 t2) (3 * W + 1) =
            .running (.p3Check qm dirs (carryAt (c - 1))) ih ((c - 1 + 1) * (W : ℤ) - 1)
              (cellAt lo hi' (partialB (c - 1))) h2 t2 := by
          rw [show 3 * W + 1 = 1 + 3 * W by omega, TypedTM.runFrom_add, TypedTM.runFrom_one, hst,
            hblk, hpos_next]
        rcases ihr (c - 1) (by omega) (by omega) with ⟨hrest, hsp_rest⟩
        constructor
        · rw [show (rem + 1) * (3 * W + 1) = (3 * W + 1) + rem * (3 * W + 1) by ring,
            TypedTM.runFrom_add, hstep_blk]
          exact hrest
        · intro m hm
          by_cases hm1 : m ≤ 3 * W + 1
          · cases m with
            | zero =>
                dsimp only [TypedTM.runFrom, TypedTM.TConfig.h1, TypedTM.TConfig.h2]
                exact ⟨by nlinarith, by nlinarith, rfl⟩
            | succ m =>
                rw [show m + 1 = 1 + m by omega, TypedTM.runFrom_add, TypedTM.runFrom_one, hst]
                have ⟨h1a, h1b, h2e⟩ := hsp_blk m (by omega)
                exact ⟨by nlinarith, by nlinarith, h2e⟩
          · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show 3 * W + 1 ≤ m by omega)
            rw [TypedTM.runFrom_add, hstep_blk]
            exact hsp_rest r (by nlinarith)
  have hcarry_hi : carryAt hi' = fun _ => false := by
    funext j; dsimp only [carryAt]
    have := (hheads j).2; simp [show ¬ (heads j - 1 = hi' ∧ dirs j = .L) by omega]
  have hpart_hi : cellAt lo hi' (partialB hi') = cellAt lo hi' B1 := by
    funext p; unfold cellAt; dsimp only
    by_cases hbd : lo * (blockWidth k : ℤ) ≤ p ∧ p < (hi' + 1) * (blockWidth k : ℤ)
    · rw [if_pos hbd, if_pos hbd]
      have hle_div : p / (blockWidth k : ℤ) ≤ hi' := by
        have hdm := Int.ediv_mul_add_emod p (blockWidth k : ℤ)
        have hm1 : 0 ≤ p % (blockWidth k : ℤ) := Int.emod_nonneg p (by dsimp only [W] at hW; omega)
        nlinarith
      dsimp only [partialB]; rw [if_neg (by omega)]
    · rw [if_neg hbd, if_neg hbd]
  have hpart_lo : cellAt lo hi' (partialB (lo - 1)) = cellAt lo hi' B2 := by
    funext p; unfold cellAt; dsimp only
    by_cases hbd : lo * (blockWidth k : ℤ) ≤ p ∧ p < (hi' + 1) * (blockWidth k : ℤ)
    · rw [if_pos hbd, if_pos hbd]
      have hge_div : lo ≤ p / (blockWidth k : ℤ) := by
        have := Int.ediv_le_ediv (by dsimp only [W] at hW; omega : (0 : ℤ) < (blockWidth k : ℤ)) hbd.1
        rwa [Int.mul_ediv_cancel _ (by dsimp only [W] at hW; omega)] at this
      dsimp only [partialB]; rw [if_pos (by omega)]
    · rw [if_neg hbd, if_neg hbd]
  rcases hscan (hi' - lo + 1).toNat hi' (le_refl hi') (by omega) with ⟨hsc, hsp_sc⟩
  rw [hcarry_hi, hpart_hi] at hsc hsp_sc
  rw [hpart_lo] at hsc
  have hbl_end : cellAt lo hi' B2 (lo * (W : ℤ) - 1) = .blank := cellAt_blank_left (by nlinarith)
  have hex_iff : (∃ j : Fin k, carryAt (lo - 1) j = true) ↔
      (∃ j : Fin k, heads j = lo ∧ dirs j = .L) := by
    constructor <;> rintro ⟨j, hj⟩ <;> refine ⟨j, ?_⟩
    · dsimp only [carryAt] at hj; rw [decide_eq_true_eq] at hj; exact ⟨by omega, hj.2⟩
    · dsimp only [carryAt]; rw [decide_eq_true_eq]; exact ⟨by omega, hj.2⟩
  by_cases hext : ∃ j : Fin k, heads j = lo ∧ dirs j = .L
  · have hcond : ∃ j : Fin k, carryAt (lo - 1) j = true := hex_iff.mpr hext
    let newB : BlockData k := fun j => (carryAt (lo - 1) j, .blank)
    have hnewB_eq : newB = B2 (lo - 1) := by
      funext j
      have hj_ge := (hheads j).1
      dsimp only [newB, B2, carryAt, heads']
      dsimp only [mkBlocks]
      apply Prod.ext
      · dsimp only
        have hd_eq : dirs j = .L ∨ dirs j = .S ∨ dirs j = .R := by cases dirs j <;> simp
        rcases hd_eq with hd | hd | hd
        · simp [hd, DetTM.moveWork]
        · simp [hd, DetTM.moveWork, show heads j ≠ lo - 1 by omega]
        · simp [hd, DetTM.moveWork, show heads j + 1 ≠ lo - 1 by omega]
      · exact (hblank' j (lo - 1) (Or.inl (by omega))).symm
    have hst_ext : T.step x (.running (.p3Check qm dirs (carryAt (lo - 1)))
        ih (lo * (W : ℤ) - 1) (cellAt lo hi' B2) h2 t2) =
        .running (.p3Extend qm (encodeBlock newB) ⟨W - 1, by omega⟩)
          ih (lo * (W : ℤ) - 1) (cellAt lo hi' B2) h2 t2 := by
      dsimp only [TypedTM.step, T, compileTyped]
      rw [hbl_end, if_pos hcond]
      dsimp only [DetTM.moveInput, DetTM.moveWork]
      have hup : Function.update (cellAt lo hi' B2) (lo * (W : ℤ) - 1) .blank = cellAt lo hi' B2 := by
        rw [← hbl_end]; exact update_self_eq _ _
      rw [hup]
      congr 1; exact update_self_eq _ _
    let extTape : ℕ → ℤ → WorkSym := fun j p =>
      if h : (lo - 1) * (W : ℤ) + (j : ℤ) ≤ p ∧ p < lo * (W : ℤ) then
        encodeBlock newB ⟨(p - (lo - 1) * (W : ℤ)).toNat, by
          have hmul : lo * (W : ℤ) = (lo - 1) * (W : ℤ) + (W : ℤ) := by ring
          omega⟩
      else cellAt lo hi' B2 p
    have hext_loop : ∀ (i : ℕ) (hi_lt : i < W),
        T.runFrom x (.running (.p3Extend qm (encodeBlock newB) ⟨i, hi_lt⟩)
          ih ((lo - 1) * (W : ℤ) + (i : ℤ)) (extTape (i + 1)) h2 t2) (i + 1) =
          .running (.p1Check qm (fun _ => .blank))
            ih ((lo - 1) * (W : ℤ)) (cellAt (lo - 1) hi' B2) h2 t2 ∧
        ∀ m ≤ i + 1,
          let cfg := T.runFrom x (.running (.p3Extend qm (encodeBlock newB) ⟨i, hi_lt⟩)
            ih ((lo - 1) * (W : ℤ) + (i : ℤ)) (extTape (i + 1)) h2 t2) m
          (lo - 1) * (W : ℤ) - 1 ≤ cfg.h1 ∧ cfg.h1 ≤ (hi' + 1) * (W : ℤ) ∧ cfg.h2 = h2 := by
      intro i
      induction i with
      | zero =>
          intro hi_lt
          have hup : Function.update (extTape 1) ((lo - 1) * (W : ℤ)) (encodeBlock newB ⟨0, hi_lt⟩) =
              cellAt (lo - 1) hi' B2 := by
            have h1 := cellAt_extend_left (lo := lo) (hi := hi') (B := B2) (by omega) newB
            rw [hnewB_eq, Function.update_eq_self] at h1
            rw [← h1]; funext p; by_cases hp : p = (lo - 1) * (W : ℤ)
            · subst hp; dsimp only [W]; rw [Function.update_self, dif_pos ⟨le_refl _, by dsimp only [W] at hW; nlinarith⟩, hnewB_eq]
              exact congrArg (encodeBlock (B2 (lo - 1))) (Fin.ext (by simp))
            · rw [Function.update_of_ne hp]; dsimp only [extTape, W]
              by_cases h : (lo - 1) * (blockWidth k : ℤ) ≤ p ∧ p < lo * (blockWidth k : ℤ)
              · rw [dif_pos ⟨by dsimp only [W] at hp; omega, h.2⟩, dif_pos h, hnewB_eq]
              · rw [dif_neg (by omega), dif_neg h]
          have hst : T.step x (.running (.p3Extend qm (encodeBlock newB) ⟨0, hi_lt⟩)
              ih ((lo - 1) * (W : ℤ) + ((0 : ℕ) : ℤ)) (extTape 1) h2 t2) =
              .running (.p1Check qm (fun _ => .blank))
                ih ((lo - 1) * (W : ℤ)) (cellAt (lo - 1) hi' B2) h2 t2 := by
            dsimp only [TypedTM.step, T, compileTyped]
            rw [dif_neg (lt_irrefl 0)]
            dsimp only [DetTM.moveInput, DetTM.moveWork]
            rw [Nat.cast_zero, add_zero, hup]
            congr 1; exact update_self_eq _ _
          constructor
          · rw [TypedTM.runFrom_one]; exact hst
          · intro m hm
            cases m with
            | zero =>
                dsimp only [TypedTM.runFrom, TypedTM.TConfig.h1, TypedTM.TConfig.h2]
                rw [Nat.cast_zero, add_zero]
                exact ⟨by omega, by nlinarith, rfl⟩
            | succ m =>
                have hm0 : m = 0 := by omega
                subst hm0; rw [TypedTM.runFrom_one, hst]
                dsimp only [TypedTM.TConfig.h1, TypedTM.TConfig.h2]
                exact ⟨by omega, by nlinarith, rfl⟩
      | succ i ihi =>
          intro hi_lt
          have hi_ltZ : ((i + 1 : ℕ) : ℤ) < (W : ℤ) := by omega
          have hup : Function.update (extTape (i + 2)) ((lo - 1) * (W : ℤ) + ((i + 1 : ℕ) : ℤ))
              (encodeBlock newB ⟨i + 1, hi_lt⟩) = extTape (i + 1) := by
            funext p; by_cases hp : p = (lo - 1) * (W : ℤ) + ((i + 1 : ℕ) : ℤ)
            · subst hp; rw [Function.update_self]; dsimp only [extTape]
              rw [dif_pos ⟨le_refl _, by nlinarith⟩]
              exact congrArg (encodeBlock newB) (Fin.ext (by dsimp only; omega))
            · rw [Function.update_of_ne hp]; dsimp only [extTape]
              by_cases h1 : (lo - 1) * (W : ℤ) + ((i + 2 : ℕ) : ℤ) ≤ p ∧ p < lo * (W : ℤ)
              · rw [dif_pos h1, dif_pos ⟨by omega, h1.2⟩]
              · rw [dif_neg h1, dif_neg (by omega)]
          have hst : T.step x (.running (.p3Extend qm (encodeBlock newB) ⟨i + 1, hi_lt⟩)
              ih ((lo - 1) * (W : ℤ) + ((i + 1 : ℕ) : ℤ)) (extTape (i + 2)) h2 t2) =
              .running (.p3Extend qm (encodeBlock newB) ⟨i, by omega⟩)
                ih ((lo - 1) * (W : ℤ) + (i : ℤ)) (extTape (i + 1)) h2 t2 := by
            dsimp only [TypedTM.step, T, compileTyped]
            rw [dif_pos (Nat.succ_pos i)]
            dsimp only [DetTM.moveInput, DetTM.moveWork, Nat.add_sub_cancel]
            rw [hup]
            congr 1
            · omega
            · exact update_self_eq _ _
          rcases ihi (by omega) with ⟨hrun, hsp⟩
          constructor
          · change T.runFrom x (T.step x _) (i + 1) = _
            rw [hst]; exact hrun
          · intro m hm
            cases m with
            | zero =>
                dsimp only [TypedTM.runFrom, TypedTM.TConfig.h1, TypedTM.TConfig.h2]
                exact ⟨by omega, by nlinarith, rfl⟩
            | succ m =>
                change (lo - 1) * (W : ℤ) - 1 ≤ (T.runFrom x (T.step x _) m).h1 ∧
                  (T.runFrom x (T.step x _) m).h1 ≤ (hi' + 1) * (W : ℤ) ∧
                  (T.runFrom x (T.step x _) m).h2 = h2
                rw [hst]; exact hsp m (by omega)
    have hextW : extTape (W - 1 + 1) = cellAt lo hi' B2 := by
      funext p; dsimp only [extTape]
      rw [show W - 1 + 1 = W by omega]
      have hmul : lo * (W : ℤ) = (lo - 1) * (W : ℤ) + (W : ℤ) := by ring
      rw [dif_neg (by omega)]
    have hpos_W1 : (lo - 1) * (W : ℤ) + ((W - 1 : ℕ) : ℤ) = lo * (W : ℤ) - 1 := by
      have : ((W - 1 : ℕ) : ℤ) = (W : ℤ) - 1 := by omega
      rw [this]; ring
    rcases hext_loop (W - 1) (by omega) with ⟨hr_ext, hsp_ext⟩
    rw [hextW, hpos_W1, show W - 1 + 1 = W by omega] at hr_ext hsp_ext
    dsimp only
    rw [decide_eq_true hext, if_pos rfl]
    refine ⟨(hi' - lo + 1).toNat * (3 * W + 1) + 1 + W, by dsimp only [W]; omega, ?_, ?_⟩
    · rw [TypedTM.runFrom_add, TypedTM.runFrom_add, hsc, TypedTM.runFrom_one, hst_ext, hr_ext]
    · intro m hm
      by_cases hm1 : m ≤ (hi' - lo + 1).toNat * (3 * W + 1)
      · have ⟨h1a, h1b, h2e⟩ := hsp_sc m hm1
        exact ⟨by nlinarith, h1b, h2e⟩
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show (hi' - lo + 1).toNat * (3 * W + 1) ≤ m by omega)
        rw [TypedTM.runFrom_add, hsc]
        cases r with
        | zero =>
            dsimp only [TypedTM.runFrom, TypedTM.TConfig.h1, TypedTM.TConfig.h2]
            exact ⟨by nlinarith, by nlinarith, rfl⟩
        | succ r =>
            rw [show r + 1 = 1 + r by omega, TypedTM.runFrom_add, TypedTM.runFrom_one, hst_ext]
            exact hsp_ext r (by omega)
  · have hcond : ¬ (∃ j : Fin k, carryAt (lo - 1) j = true) := fun h => hext (hex_iff.mp h)
    have hst_noext : T.step x (.running (.p3Check qm dirs (carryAt (lo - 1)))
        ih (lo * (W : ℤ) - 1) (cellAt lo hi' B2) h2 t2) =
        .running (.p1Check qm (fun _ => .blank)) ih (lo * (W : ℤ)) (cellAt lo hi' B2) h2 t2 := by
      dsimp only [TypedTM.step, T, compileTyped]
      rw [hbl_end, if_neg hcond]
      dsimp only [DetTM.moveInput, DetTM.moveWork]
      have hup : Function.update (cellAt lo hi' B2) (lo * (W : ℤ) - 1) .blank = cellAt lo hi' B2 := by
        rw [← hbl_end]; exact update_self_eq _ _
      rw [hup]
      congr 1
      · omega
      · exact update_self_eq _ _
    dsimp only
    rw [decide_eq_false hext, if_neg (by decide)]
    refine ⟨(hi' - lo + 1).toNat * (3 * W + 1) + 1, by dsimp only [W]; omega, ?_, ?_⟩
    · rw [TypedTM.runFrom_add, hsc, TypedTM.runFrom_one, hst_noext]
    · intro m hm
      by_cases hm1 : m ≤ (hi' - lo + 1).toNat * (3 * W + 1)
      · exact hsp_sc m hm1
      · have hmeq : m = (hi' - lo + 1).toNat * (3 * W + 1) + 1 := by omega
        subst hmeq
        rw [TypedTM.runFrom_add, hsc, TypedTM.runFrom_one, hst_noext]
        dsimp only [TypedTM.TConfig.h1, TypedTM.TConfig.h2]
        exact ⟨by dsimp only [W]; omega, by nlinarith, rfl⟩

/-- Single simulated step of `compileTyped M`. -/
private lemma compile_one_step {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ} (M : MultiTM Q k) (x : List Bool)
    (qm : Q) (ih : ℕ) (lo hi : ℤ) (hle : lo ≤ hi)
    (heads : Fin k → ℤ) (tapes : Fin k → ℤ → MSym)
    (hheads : ∀ j, lo ≤ heads j ∧ heads j ≤ hi)
    (hblank : ∀ j c, (c < lo ∨ hi < c) → tapes j c = .blank)
    (h2 : ℤ) (t2 : ℤ → WorkSym) :
    let T := compileTyped M
    let W := blockWidth k
    let N : ℕ := (hi - lo + 1).toNat
    match M.step x (.running qm ih heads tapes h2 t2) with
    | .halted out ih' _ _ h2' t2' =>
        ∃ s ≤ N * (W + 1) + 1,
          ∃ h1' t1',
            T.runFrom x (.running (.p1Check qm (fun _ => .blank)) ih (lo * (W : ℤ))
              (cellAt lo hi (mkBlocks heads tapes)) h2 t2) s =
              .halted out ih' h1' t1' h2' t2' ∧
          ∀ m ≤ s,
            let cfg := T.runFrom x (.running (.p1Check qm (fun _ => .blank)) ih (lo * (W : ℤ))
              (cellAt lo hi (mkBlocks heads tapes)) h2 t2) m
            lo * (W : ℤ) ≤ cfg.h1 ∧ cfg.h1 ≤ (hi + 1) * (W : ℤ) ∧ cfg.h2 = h2
    | .running q' ih' heads' tapes' h2' t2' =>
        ∃ lo' hi' : ℤ,
          lo' ≤ hi' ∧
          (∀ j, lo' ≤ heads' j ∧ heads' j ≤ hi') ∧
          (∀ j c, (c < lo' ∨ hi' < c) → tapes' j c = .blank) ∧
          (∀ S : ℕ, (∀ j, (heads j).natAbs ≤ S ∧ (heads' j).natAbs ≤ S) →
            (-(S : ℤ) ≤ lo ∧ hi ≤ (S : ℤ)) → (-(S : ℤ) ≤ lo' ∧ hi' ≤ (S : ℤ))) ∧
          ∃ s ≤ (8 * W + 4) * (N + 2),
            T.runFrom x (.running (.p1Check qm (fun _ => .blank)) ih (lo * (W : ℤ))
              (cellAt lo hi (mkBlocks heads tapes)) h2 t2) s =
              .running (.p1Check q' (fun _ => .blank)) ih' (lo' * (W : ℤ))
                (cellAt lo' hi' (mkBlocks heads' tapes')) h2' t2' ∧
            ∀ m ≤ s,
              let cfg := T.runFrom x (.running (.p1Check qm (fun _ => .blank)) ih (lo * (W : ℤ))
                (cellAt lo hi (mkBlocks heads tapes)) h2 t2) m
              lo' * (W : ℤ) - 1 ≤ cfg.h1 ∧ cfg.h1 ≤ (hi' + 1) * (W : ℤ) ∧
                (cfg.h2 = h2 ∨ cfg.h2 = h2') := by
  let T := compileTyped M
  let W := blockWidth k
  have hW : 0 < W := by dsimp only [W, blockWidth]; omega
  let N : ℕ := (hi - lo + 1).toNat
  rcases compile_p1_scan M x qm ih lo hi hle heads tapes hheads h2 t2 with ⟨hp1, hsp_p1⟩
  have hbl_p1 : cellAt lo hi (mkBlocks heads tapes) ((hi + 1) * (W : ℤ)) = .blank :=
    cellAt_blank_right (le_refl _)
  simp only [MultiTM.step]
  cases hδ : M.δ qm (DetTM.readInput x ih) (t2 h2) (fun j => tapes j (heads j)) with
  | halt out =>
      have hst : T.step x (.running (.p1Check qm (fun j => tapes j (heads j)))
          ih ((hi + 1) * (W : ℤ)) (cellAt lo hi (mkBlocks heads tapes)) h2 t2) =
          .halted out ih ((hi + 1) * (W : ℤ)) (cellAt lo hi (mkBlocks heads tapes)) h2 t2 := by
        simp [TypedTM.step, T, compileTyped, hbl_p1, hδ]
      refine ⟨N * (W + 1) + 1, le_refl _, (hi + 1) * (W : ℤ), cellAt lo hi (mkBlocks heads tapes), ?_, ?_⟩
      · rw [TypedTM.runFrom_add, hp1, TypedTM.runFrom_one, hst]
      · intro m hm
        by_cases hm1 : m ≤ N * (W + 1)
        · exact hsp_p1 m hm1
        · have hmeq : m = N * (W + 1) + 1 := by omega
          subst hmeq; rw [TypedTM.runFrom_add, hp1, TypedTM.runFrom_one, hst]
          dsimp only [TypedTM.TConfig.h1, TypedTM.TConfig.h2]
          exact ⟨by nlinarith, le_refl _, rfl⟩
  | step q' inDir nw2 d2 writes dirs =>
      let ih' := DetTM.moveInput x.length ih inDir
      let h2' := DetTM.moveWork h2 d2
      let t2' := Function.update t2 h2 nw2
      let heads' : Fin k → ℤ := fun j => DetTM.moveWork (heads j) (dirs j)
      let tapes' : Fin k → ℤ → MSym := fun j => Function.update (tapes j) (heads j) (writes j)
      have hst_dec : T.step x (.running (.p1Check qm (fun j => tapes j (heads j)))
          ih ((hi + 1) * (W : ℤ)) (cellAt lo hi (mkBlocks heads tapes)) h2 t2) =
          .running (.p1Rewind q' writes dirs) ih' ((hi + 1) * (W : ℤ) - 1)
            (cellAt lo hi (mkBlocks heads tapes)) h2' t2' := by
        dsimp only [TypedTM.step, T, compileTyped]
        rw [hbl_p1, hδ]
        dsimp only [ih', h2', t2', DetTM.moveWork]
        have hup : Function.update (cellAt lo hi (mkBlocks heads tapes)) ((hi + 1) * (W : ℤ)) .blank =
            cellAt lo hi (mkBlocks heads tapes) := by
          rw [← hbl_p1]; exact update_self_eq _ _
        rw [hup]
      rcases compile_p1Rewind_spec M x q' writes dirs ih' lo hi hle (mkBlocks heads tapes) h2' t2' with
        ⟨hrew, hsp_rew⟩
      rcases compile_p2_full M x q' writes dirs ih' lo hi hle heads tapes hheads hblank h2' t2' with
        ⟨s2, hs2, hp2, hsp_p2⟩
      set extR : Bool := decide (∃ j : Fin k, heads j = hi ∧ dirs j = .R)
      set hi' : ℤ := if extR then hi + 1 else hi
      have hhi_le : hi ≤ hi' := by dsimp only [hi']; split_ifs <;> omega
      have hheads_hi' : ∀ j, lo ≤ heads j ∧ heads j ≤ hi' := fun j => ⟨(hheads j).1, by have := (hheads j).2; omega⟩
      have hheadsMid : ∀ j, lo ≤ (if dirs j = .R then heads j + 1 else heads j) ∧
          (if dirs j = .R then heads j + 1 else heads j) ≤ hi' := by
        intro j; have ⟨h1, h2j⟩ := hheads j
        by_cases hd : dirs j = .R
        · rw [if_pos hd]; constructor; · omega
          by_cases heq : heads j = hi
          · have hext : extR = true := by simp [extR]; exact ⟨j, heq, hd⟩
            simp [hi', hext]; omega
          · omega
        · rw [if_neg hd]; exact ⟨h1, by omega⟩
      have hblank' : ∀ j c, (c < lo ∨ hi' < c) → tapes' j c = .blank := by
        intro j c hc
        have hne : c ≠ heads j := by have ⟨h1, h2j⟩ := hheads j; omega
        rw [show tapes' j c = Function.update (tapes j) (heads j) (writes j) c from rfl,
          Function.update_of_ne hne]
        exact hblank j c (by rcases hc with h | h <;> omega)
      rcases compile_p3_full M x q' dirs ih' lo hi' (by omega) heads tapes' hheads_hi' hheadsMid
          hblank' h2' t2' with ⟨s3, hs3, hp3, hsp_p3⟩
      set extL : Bool := decide (∃ j : Fin k, heads j = lo ∧ dirs j = .L)
      set lo' : ℤ := if extL then lo - 1 else lo
      have hlo_le : lo' ≤ lo := by dsimp only [lo']; split_ifs <;> omega
      have hheads'_bd : ∀ j, lo' ≤ heads' j ∧ heads' j ≤ hi' := by
        intro j; have ⟨h1, h2j⟩ := hheads j
        cases hd : dirs j with
        | L =>
            dsimp only [heads']; rw [hd]; dsimp only [DetTM.moveWork]
            constructor
            · by_cases heq : heads j = lo
              · have hext : extL = true := by simp [extL]; exact ⟨j, heq, hd⟩
                simp [lo', hext]; omega
              · omega
            · omega
        | S => dsimp only [heads']; rw [hd]; dsimp only [DetTM.moveWork]; omega
        | R =>
            have hm := hheadsMid j; rw [if_pos hd] at hm
            dsimp only [heads']; rw [hd]; dsimp only [DetTM.moveWork]; omega
      have hblank'' : ∀ j c, (c < lo' ∨ hi' < c) → tapes' j c = .blank := by
        intro j c hc; exact hblank' j c (by rcases hc with h | h <;> omega)
      have hS_pres : ∀ S : ℕ, (∀ j, (heads j).natAbs ≤ S ∧ (heads' j).natAbs ≤ S) →
          (-(S : ℤ) ≤ lo ∧ hi ≤ (S : ℤ)) → (-(S : ℤ) ≤ lo' ∧ hi' ≤ (S : ℤ)) := by
        intro S hS ⟨hloS, hhiS⟩
        constructor
        · dsimp only [lo']; split_ifs with hL
          · rcases (decide_eq_true_eq.mp hL) with ⟨j, hjlo, hdj⟩
            have hj' := (hS j).2
            dsimp only [heads'] at hj'; rw [hdj, DetTM.moveWork, hjlo] at hj'; omega
          · exact hloS
        · dsimp only [hi']; split_ifs with hR
          · rcases (decide_eq_true_eq.mp hR) with ⟨j, hjhi, hdj⟩
            have hj' := (hS j).2
            dsimp only [heads'] at hj'; rw [hdj, DetTM.moveWork, hjhi] at hj'; omega
          · exact hhiS
      have hN'_le : (hi' - lo + 1).toNat ≤ N + 1 := by
        dsimp only [hi', N]; split_ifs <;> omega
      let sA := N * (W + 1)
      let sB := sA + 1
      let sC := sB + (N * W + 1)
      let sD := sC + s2
      let s_tot := sD + s3
      have hs_tot : s_tot ≤ (8 * W + 4) * (N + 2) := by
        dsimp only [s_tot, sD, sC, sB, sA, W, N]
        have hs3' : s3 ≤ ((hi - lo + 1).toNat + 1) * (3 * blockWidth k + 1) + (blockWidth k + 1) := by
          have hmul := Nat.mul_le_mul_right (3 * blockWidth k + 1) hN'_le
          dsimp only [N] at hmul; omega
        nlinarith
      have hstep1 : T.runFrom x (.running (.p1Check qm (fun _ => .blank)) ih (lo * (W : ℤ))
          (cellAt lo hi (mkBlocks heads tapes)) h2 t2) sB =
          .running (.p1Rewind q' writes dirs) ih' ((hi + 1) * (W : ℤ) - 1)
            (cellAt lo hi (mkBlocks heads tapes)) h2' t2' := by
        dsimp only [sB, sA, W, N]
        rw [TypedTM.runFrom_add, hp1, TypedTM.runFrom_one, hst_dec]
      have hstep2 : T.runFrom x (.running (.p1Check qm (fun _ => .blank)) ih (lo * (W : ℤ))
          (cellAt lo hi (mkBlocks heads tapes)) h2 t2) sC =
          .running (.p2Check q' writes dirs (fun _ => false)) ih' (lo * (W : ℤ))
            (cellAt lo hi (mkBlocks heads tapes)) h2' t2' := by
        dsimp only [sC]
        rw [TypedTM.runFrom_add, hstep1]
        exact hrew
      have hstep3 : T.runFrom x (.running (.p1Check qm (fun _ => .blank)) ih (lo * (W : ℤ))
          (cellAt lo hi (mkBlocks heads tapes)) h2 t2) sD =
          .running (.p3Check q' dirs (fun _ => false)) ih' ((hi' + 1) * (W : ℤ) - 1)
            (cellAt lo hi' (mkBlocks (fun j => if dirs j = .R then heads j + 1 else heads j) tapes'))
            h2' t2' := by
        dsimp only [sD]
        rw [TypedTM.runFrom_add, hstep2]
        exact hp2
      refine ⟨lo', hi', by omega, hheads'_bd, hblank'', hS_pres, s_tot, hs_tot, ?_, ?_⟩
      · dsimp only [s_tot]
        rw [TypedTM.runFrom_add, hstep3]
        exact hp3
      · intro m hm
        by_cases h1 : m ≤ sA
        · have ⟨ha, hb, hc⟩ := hsp_p1 m h1
          exact ⟨by nlinarith, by nlinarith, Or.inl hc⟩
        · by_cases h2c : m ≤ sB
          · have hmeq : m = sB := by omega
            subst hmeq; rw [hstep1]
            dsimp only [TypedTM.TConfig.h1, TypedTM.TConfig.h2]
            exact ⟨by dsimp only [W]; nlinarith, by dsimp only [W]; nlinarith, Or.inr rfl⟩
          · by_cases h3 : m ≤ sC
            · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show sB ≤ m by omega)
              rw [TypedTM.runFrom_add, hstep1]
              have ⟨ha, hb, hc⟩ := hsp_rew r (by dsimp only [sC, sB, sA, W, N] at h3; omega)
              exact ⟨by nlinarith, by nlinarith, Or.inr hc⟩
            · by_cases h4 : m ≤ sD
              · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show sC ≤ m by omega)
                rw [TypedTM.runFrom_add, hstep2]
                have ⟨ha, hb, hc⟩ := hsp_p2 r (by dsimp only [sD, sC, sB, sA, W, N] at h4; omega)
                exact ⟨by nlinarith, hb, Or.inr hc⟩
              · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show sD ≤ m by omega)
                rw [TypedTM.runFrom_add, hstep3]
                have ⟨ha, hb, hc⟩ := hsp_p3 r (by dsimp only [s_tot, sD, sC, sB, sA, W, N] at hm; omega)
                exact ⟨ha, hb, Or.inr hc⟩

/-- Main verified simulation theorem for `compileToTape1`:
If `M : MultiTM Q k` halts in `T` steps with output `out` starting from `(ih₀, h2₀, t2₀)` and
blank virtual tapes, staying within virtual space `S` and Work Tape 2 space `S₂`, then
`compileToTape1 M` starting from `(ih₀, h1₀ = 0, t1₀ = blank, h2₀, t2₀)` halts with the exact
same output `out` within `≤ (16 * blockWidth k + 8) * (T + 1) * (S + 2)` physical steps and
physical space `≤ max (blockWidth k * (S + 1) + 1) S₂`. -/
theorem compileToTape1_sim {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ}
    (M : MultiTM Q k) (x : List Bool) (ih₀ : ℕ) (h2₀ : ℤ) (t2₀ : ℤ → WorkSym)
    {T S S₂ : ℕ} {out : Bool}
    (hhalt : (M.runFrom x (.running M.q₀ ih₀ (fun _ => 0) (fun _ _ => .blank) h2₀ t2₀) T).output? =
      some out)
    (hS : ∀ t ≤ T, (M.runFrom x (.running M.q₀ ih₀ (fun _ => 0) (fun _ _ => .blank) h2₀ t2₀) t).virtSpaceAt ≤ S)
    (hS₂ : ∀ t ≤ T, (M.runFrom x (.running M.q₀ ih₀ (fun _ => 0) (fun _ _ => .blank) h2₀ t2₀) t).h2.natAbs ≤ S₂) :
    ∃ s ≤ (16 * blockWidth k + 8) * (T + 1) * (S + 2),
      ((compileToTape1 M).runFrom x
        (.running ⟨0, (compileToTape1 M).numStates_pos⟩ ih₀ 0 (fun _ => .blank) h2₀ t2₀) s).output? =
        some out ∧
      (compileToTape1 M).spaceUsedFrom x
        (.running ⟨0, (compileToTape1 M).numStates_pos⟩ ih₀ 0 (fun _ => .blank) h2₀ t2₀) s ≤
        max (blockWidth k * (S + 1) + 1) S₂ := by
  let CT := compileTyped M
  let W := blockWidth k
  have hW : 0 < W := by dsimp only [W, blockWidth]; omega
  have hmulti : ∀ (rem : ℕ) (qm : Q) (ih : ℕ) (lo hi : ℤ) (heads : Fin k → ℤ)
      (tapes : Fin k → ℤ → MSym) (h2 : ℤ) (t2 : ℤ → WorkSym),
      lo ≤ hi → -(S : ℤ) ≤ lo → hi ≤ (S : ℤ) →
      (∀ j, lo ≤ heads j ∧ heads j ≤ hi) →
      (∀ j c, (c < lo ∨ hi < c) → tapes j c = .blank) →
      (M.runFrom x (.running qm ih heads tapes h2 t2) rem).output? = some out →
      (∀ t ≤ rem, (M.runFrom x (.running qm ih heads tapes h2 t2) t).virtSpaceAt ≤ S) →
      (∀ t ≤ rem, (M.runFrom x (.running qm ih heads tapes h2 t2) t).h2.natAbs ≤ S₂) →
      ∃ s ≤ rem * ((8 * W + 4) * (2 * S + 3)),
        (CT.runFrom x (.running (.p1Check qm (fun _ => .blank)) ih (lo * (W : ℤ))
          (cellAt lo hi (mkBlocks heads tapes)) h2 t2) s).output? = some out ∧
        ∀ m ≤ s,
          max (CT.runFrom x (.running (.p1Check qm (fun _ => .blank)) ih (lo * (W : ℤ))
            (cellAt lo hi (mkBlocks heads tapes)) h2 t2) m).h1.natAbs
            (CT.runFrom x (.running (.p1Check qm (fun _ => .blank)) ih (lo * (W : ℤ))
              (cellAt lo hi (mkBlocks heads tapes)) h2 t2) m).h2.natAbs ≤
            max (W * (S + 1) + 1) S₂ := by
    intro rem
    induction rem with
    | zero =>
        intro qm ih lo hi heads tapes h2 t2 _ _ _ _ _ hh _ _
        simp [MultiTM.runFrom, MultiTM.MConfig.output?] at hh
    | succ rem ihr =>
        intro qm ih lo hi heads tapes h2 t2 hle hloS hhiS hheads hblank hh hSm hS2m
        have hN_le : (hi - lo + 1).toNat ≤ 2 * S + 1 := by omega
        have hstep := compile_one_step M x qm ih lo hi hle heads tapes hheads hblank h2 t2
        dsimp only at hstep
        have hh2_0 : h2.natAbs ≤ S₂ := hS2m 0 (Nat.zero_le _)
        have hheads_0 : ∀ j, (heads j).natAbs ≤ S := fun j =>
          le_trans (MultiTM.MConfig.head_natAbs_le_virtSpaceAt (.running qm ih heads tapes h2 t2) j)
            (hSm 0 (Nat.zero_le _))
        cases hms : M.step x (.running qm ih heads tapes h2 t2) with
        | halted o' ih' h' ts' h2' t2' =>
            rw [hms] at hstep
            have ho : o' = out := by
              rw [MultiTM.runFrom, hms, MultiTM.runFrom_halted] at hh
              exact Option.some.inj hh
            subst ho
            rcases hstep with ⟨s1, hs1, h1', t1', hrun1, hsp1⟩
            have hs1_bd : s1 ≤ (rem + 1) * ((8 * W + 4) * (2 * S + 3)) := by
              have hle1 : (hi - lo + 1).toNat * (W + 1) + 1 ≤ (8 * W + 4) * (2 * S + 3) := by nlinarith
              nlinarith
            refine ⟨s1, hs1_bd, ?_, ?_⟩
            · rw [hrun1]; rfl
            · intro m hm
              have ⟨ha, hb, hc⟩ := hsp1 m hm
              have hh1 : (CT.runFrom x (.running (.p1Check qm (fun _ => .blank)) ih (lo * (W : ℤ))
                  (cellAt lo hi (mkBlocks heads tapes)) h2 t2) m).h1.natAbs ≤ W * (S + 1) + 1 := by
                dsimp only [CT, W]
                have h1 : -((blockWidth k * (S + 1) + 1 : ℕ) : ℤ) ≤
                    ((compileTyped M).runFrom x (.running (.p1Check qm (fun _ => .blank)) ih (lo * (blockWidth k : ℤ))
                      (cellAt lo hi (mkBlocks heads tapes)) h2 t2) m).h1 := by
                  push_cast; nlinarith
                have h2b : ((compileTyped M).runFrom x (.running (.p1Check qm (fun _ => .blank)) ih (lo * (blockWidth k : ℤ))
                      (cellAt lo hi (mkBlocks heads tapes)) h2 t2) m).h1 ≤
                    ((blockWidth k * (S + 1) + 1 : ℕ) : ℤ) := by
                  push_cast; nlinarith
                omega
              rw [hc]
              exact max_le_max hh1 hh2_0
        | running q' ih' heads' tapes' h2' t2' =>
            rw [hms] at hstep
            rcases hstep with ⟨lo', hi', hle', hheads', hblank', hSpres, s1, hs1, hrun1, hsp1⟩
            have hh' : (M.runFrom x (.running q' ih' heads' tapes' h2' t2') rem).output? = some out := by
              rw [MultiTM.runFrom, hms] at hh; exact hh
            have hSm' : ∀ t ≤ rem, (M.runFrom x (.running q' ih' heads' tapes' h2' t2') t).virtSpaceAt ≤ S := by
              intro t ht; have := hSm (t + 1) (by omega); rw [MultiTM.runFrom, hms] at this; exact this
            have hS2m' : ∀ t ≤ rem, (M.runFrom x (.running q' ih' heads' tapes' h2' t2') t).h2.natAbs ≤ S₂ := by
              intro t ht; have := hS2m (t + 1) (by omega); rw [MultiTM.runFrom, hms] at this; exact this
            have hheads_1 : ∀ j, (heads' j).natAbs ≤ S := fun j =>
              le_trans (MultiTM.MConfig.head_natAbs_le_virtSpaceAt (.running q' ih' heads' tapes' h2' t2') j)
                (hSm' 0 (Nat.zero_le _))
            have ⟨hloS', hhiS'⟩ := hSpres S (fun j => ⟨hheads_0 j, hheads_1 j⟩) ⟨hloS, hhiS⟩
            have hh2_1 : h2'.natAbs ≤ S₂ := hS2m' 0 (Nat.zero_le _)
            rcases ihr q' ih' lo' hi' heads' tapes' h2' t2' hle' hloS' hhiS' hheads' hblank'
                hh' hSm' hS2m' with ⟨s_rest, hs_rest, hrun_rest, hsp_rest⟩
            have hs1_le : s1 ≤ (8 * W + 4) * (2 * S + 3) := by dsimp only [W]; nlinarith
            refine ⟨s1 + s_rest, by nlinarith, ?_, ?_⟩
            · rw [TypedTM.runFrom_add, hrun1]; exact hrun_rest
            · intro m hm
              by_cases hm1 : m ≤ s1
              · have ⟨ha, hb, hc⟩ := hsp1 m hm1
                have hh1 : (CT.runFrom x (.running (.p1Check qm (fun _ => .blank)) ih (lo * (W : ℤ))
                    (cellAt lo hi (mkBlocks heads tapes)) h2 t2) m).h1.natAbs ≤ W * (S + 1) + 1 := by
                  dsimp only [CT, W]
                  have h1 : -((blockWidth k * (S + 1) + 1 : ℕ) : ℤ) ≤
                      ((compileTyped M).runFrom x (.running (.p1Check qm (fun _ => .blank)) ih (lo * (blockWidth k : ℤ))
                        (cellAt lo hi (mkBlocks heads tapes)) h2 t2) m).h1 := by
                    push_cast; nlinarith
                  have h2b : ((compileTyped M).runFrom x (.running (.p1Check qm (fun _ => .blank)) ih (lo * (blockWidth k : ℤ))
                        (cellAt lo hi (mkBlocks heads tapes)) h2 t2) m).h1 ≤
                      ((blockWidth k * (S + 1) + 1 : ℕ) : ℤ) := by
                    push_cast; nlinarith
                  omega
                have hh2m : (CT.runFrom x (.running (.p1Check qm (fun _ => .blank)) ih (lo * (W : ℤ))
                    (cellAt lo hi (mkBlocks heads tapes)) h2 t2) m).h2.natAbs ≤ S₂ := by
                  rcases hc with h | h <;> rw [h]
                  · exact hh2_0
                  · exact hh2_1
                exact max_le_max hh1 hh2m
              · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show s1 ≤ m by omega)
                rw [TypedTM.runFrom_add, hrun1]
                exact hsp_rest r (by omega)
  rcases compile_init_spec M x ih₀ h2₀ t2₀ with ⟨hinit, hsp_init⟩
  rcases hmulti T M.q₀ ih₀ 0 0 (fun _ => 0) (fun _ _ => .blank) h2₀ t2₀
      (le_refl 0) (by omega) (by omega) (fun _ => ⟨le_refl 0, le_refl 0⟩)
      (fun _ _ _ => rfl) hhalt hS hS₂ with ⟨s_main, hs_main, hrun_main, hsp_main⟩
  rw [Int.zero_mul] at hrun_main hsp_main
  have hh2_0 : h2₀.natAbs ≤ S₂ := hS₂ 0 (Nat.zero_le _)
  have hst_bd : 2 * W + s_main ≤ (16 * W + 8) * (T + 1) * (S + 2) := by
    have h1 : (8 * W + 4) * (2 * S + 3) ≤ (16 * W + 8) * (S + 2) := by nlinarith
    have h2 : T * ((8 * W + 4) * (2 * S + 3)) ≤ T * ((16 * W + 8) * (S + 2)) :=
      Nat.mul_le_mul_left T h1
    nlinarith
  refine ⟨2 * W + s_main, hst_bd, ?_, ?_⟩
  · unfold compileToTape1
    rw [TypedTM.toDetTM_runFrom_init]
    have htot : (CT.runFrom x (.running CT.q₀ ih₀ 0 (fun _ => .blank) h2₀ t2₀) (2 * W + s_main)).output? =
        some out := by
      rw [TypedTM.runFrom_add, hinit]; exact hrun_main
    cases hr : CT.runFrom x (.running CT.q₀ ih₀ 0 (fun _ => .blank) h2₀ t2₀) (2 * W + s_main) with
    | running _ _ _ _ _ _ => rw [hr] at htot; simp [TypedTM.TConfig.output?] at htot
    | halted o _ _ _ _ _ => rw [hr] at htot; exact htot
  · unfold compileToTape1
    have hinit_cfg :
        DetTM.Config.running (Q := CT.toDetTM.numStates) ⟨0, CT.toDetTM.numStates_pos⟩
          ih₀ 0 (fun _ => .blank) h2₀ t2₀ =
        (TypedTM.TConfig.running CT.q₀ ih₀ 0 (fun _ => .blank) h2₀ t2₀).toDetConfig CT.stateEquiv := by
      simp only [TypedTM.TConfig.toDetConfig, TypedTM.stateEquiv_q₀]; rfl
    rw [hinit_cfg]
    apply TypedTM.toDetTM_spaceUsedFrom_le CT x _ (2 * W + s_main) (max (W * (S + 1) + 1) S₂)
    intro m hm
    by_cases hm1 : m ≤ 2 * W
    · have ⟨h1a, h2a⟩ := hsp_init m hm1
      rw [h2a]
      exact max_le_max (by nlinarith) hh2_0
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show 2 * W ≤ m by omega)
      rw [TypedTM.runFrom_add, hinit]
      exact hsp_main r (by omega)

/-! ## Section 6: Concrete Bitstring Encoding (`encodeTM`, `padTM`) and Table-Lookup Lemmas -/

/-- Embed `WorkSym` into the 5-symbol virtual alphabet `MSym`. -/
def workToMSym : WorkSym → MSym
  | .blank => .blank
  | .zero  => .zero
  | .one   => .one
  | .sep   => .sep

/-- Partial inverse of `workToMSym` (returns `none` on `.bound`). -/
def msymToWork? : MSym → Option WorkSym
  | .blank => some .blank
  | .zero  => some .zero
  | .one   => some .one
  | .sep   => some .sep
  | .bound => none

@[simp] lemma msymToWork?_workToMSym (w : WorkSym) : msymToWork? (workToMSym w) = some w := by
  cases w <;> rfl

/-- Encode a head direction `Dir` as two `{.zero, .one}` virtual symbols. -/
def dirToMSyms : Dir → List MSym
  | .L => [.zero, .zero]
  | .S => [.zero, .one]
  | .R => [.one, .zero]

/-- Decode two `{.zero, .one}` virtual symbols into a head direction `Dir`. -/
def msymsToDir? : MSym → MSym → Option Dir
  | .zero, .zero => some .L
  | .zero, .one  => some .S
  | .one,  .zero => some .R
  | _,     _     => none

/-- Encode a `WorkSym` as two `{.zero, .one}` virtual symbols. -/
def workToMSyms : WorkSym → List MSym
  | .blank => [.zero, .zero]
  | .zero  => [.zero, .one]
  | .one   => [.one, .zero]
  | .sep   => [.one, .one]

/-- Decode two `{.zero, .one}` virtual symbols into a `WorkSym`. -/
def msymsToWork? : MSym → MSym → Option WorkSym
  | .zero, .zero => some .blank
  | .zero, .one  => some .zero
  | .one,  .zero => some .one
  | .one,  .one  => some .sep
  | _,     _     => none

/-- Canonical index in `Fin 64` for a read triple `(a, w1, w2)`. -/
def entryIdx (a : InputSym) (w1 w2 : WorkSym) : Fin 64 :=
  ⟨16 * (InputSym.equivFin a).val + 4 * (WorkSym.equivFin w1).val + (WorkSym.equivFin w2).val, by
    have ha := (InputSym.equivFin a).isLt
    have h1 := (WorkSym.equivFin w1).isLt
    have h2 := (WorkSym.equivFin w2).isLt
    omega⟩

/-- Inverse of `entryIdx`. -/
def idxToTriple (idx : Fin 64) : InputSym × WorkSym × WorkSym :=
  (InputSym.equivFin.symm ⟨idx.val / 16, by omega⟩,
   WorkSym.equivFin.symm ⟨(idx.val % 16) / 4, by omega⟩,
   WorkSym.equivFin.symm ⟨idx.val % 4, by omega⟩)

lemma idxToTriple_entryIdx (a : InputSym) (w1 w2 : WorkSym) :
    idxToTriple (entryIdx a w1 w2) = (a, w1, w2) := by
  unfold idxToTriple entryIdx
  have ha := (InputSym.equivFin a).isLt
  have h1 := (WorkSym.equivFin w1).isLt
  have h2 := (WorkSym.equivFin w2).isLt
  have hq1 : (16 * (InputSym.equivFin a).val + 4 * (WorkSym.equivFin w1).val +
      (WorkSym.equivFin w2).val) / 16 = (InputSym.equivFin a).val := by omega
  have hq2 : ((16 * (InputSym.equivFin a).val + 4 * (WorkSym.equivFin w1).val +
      (WorkSym.equivFin w2).val) % 16) / 4 = (WorkSym.equivFin w1).val := by omega
  have hq3 : (16 * (InputSym.equivFin a).val + 4 * (WorkSym.equivFin w1).val +
      (WorkSym.equivFin w2).val) % 4 = (WorkSym.equivFin w2).val := by omega
  have hf1 : (⟨(16 * (InputSym.equivFin a).val + 4 * (WorkSym.equivFin w1).val +
      (WorkSym.equivFin w2).val) / 16, by omega⟩ : Fin 4) = InputSym.equivFin a := Fin.ext hq1
  have hf2 : (⟨((16 * (InputSym.equivFin a).val + 4 * (WorkSym.equivFin w1).val +
      (WorkSym.equivFin w2).val) % 16) / 4, by omega⟩ : Fin 4) = WorkSym.equivFin w1 := Fin.ext hq2
  have hf3 : (⟨(16 * (InputSym.equivFin a).val + 4 * (WorkSym.equivFin w1).val +
      (WorkSym.equivFin w2).val) % 4, by omega⟩ : Fin 4) = WorkSym.equivFin w2 := Fin.ext hq3
  simp only [hf1, hf2, hf3, Equiv.symm_apply_apply]

/-- Encode a single `Action Q` as a `.sep`-terminated list of `{.zero, .one, .sep}` symbols. -/
def encodeAction {Q : ℕ} : Action Q → List MSym
  | .halt out => [.zero, if out then .one else .zero, .sep]
  | .step q' inDir nw1 d1 nw2 d2 =>
      [.one] ++ dirToMSyms inDir ++ workToMSyms nw1 ++ dirToMSyms d1 ++
      workToMSyms nw2 ++ dirToMSyms d2 ++ List.replicate q'.val .one ++ [.sep]

/-- Encode all 64 transitions for state `q` of `M`. -/
def encodeStateRow (M : DetTM) (q : Fin M.numStates) : List MSym :=
  (List.finRange 64).flatMap fun idx =>
    let (a, w1, w2) := idxToTriple idx
    encodeAction (M.δ q a w1 w2)

/-- Full concrete transition table of `M` over `{.zero, .one, .sep}`. -/
def encodeTable (M : DetTM) : List MSym :=
  (List.finRange M.numStates).flatMap (encodeStateRow M)

/-- Encode a table symbol `{.sep, .zero, .one}` into a 2-bit pair (`00` is reserved as delimiter). -/
def msymToBits : MSym → List Bool
  | .sep   => [false, true]
  | .zero  => [true, false]
  | .one   => [true, true]
  | _      => [false, false]

/-- Concrete prefix-free bitstring encoding of a `DetTM`, terminated by `00`. -/
def encodeTM (M : DetTM) : List Bool :=
  (encodeTable M).flatMap msymToBits ++ [false, false]

/-- Arbitrarily padded bitstring encoding of a `DetTM`: every `DetTM` has infinitely many
sufficiently long encodings `padTM M padLen` of length `(encodeTM M).length + padLen`. -/
def padTM (M : DetTM) (padLen : ℕ) : List Bool :=
  encodeTM M ++ List.replicate padLen true

lemma padTM_length (M : DetTM) (padLen : ℕ) :
    (padTM M padLen).length = (encodeTM M).length + padLen := by
  simp [padTM]

lemma flatMap_msymToBits_length (L : List MSym) :
    (L.flatMap msymToBits).length = 2 * L.length := by
  induction L with
  | nil => rfl
  | cons s tl ih =>
      have hs : (msymToBits s).length = 2 := by cases s <;> rfl
      simp [List.flatMap_cons, hs, ih]; omega

lemma encodeTM_length (M : DetTM) :
    (encodeTM M).length = 2 * (encodeTable M).length + 2 := by
  unfold encodeTM
  rw [List.length_append, flatMap_msymToBits_length]
  rfl

lemma encodeAction_valid {Q : ℕ} (act : Action Q) :
    ∀ s ∈ encodeAction act, s = .zero ∨ s = .one ∨ s = .sep := by
  cases act with
  | halt out =>
      intro s hs
      cases out <;> simp only [encodeAction, List.mem_cons, List.not_mem_nil, or_false] at hs <;>
        rcases hs with rfl | rfl | rfl <;> simp
  | step q' inDir nw1 d1 nw2 d2 =>
      intro s hs
      simp only [encodeAction, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_replicate] at hs
      have hdir : ∀ d : Dir, ∀ x ∈ dirToMSyms d, x = .zero ∨ x = .one ∨ x = .sep := by
        intro d x hx; cases d <;> simp only [dirToMSyms, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
          rcases hx with rfl | rfl <;> simp
      have hwrk : ∀ w : WorkSym, ∀ x ∈ workToMSyms w, x = .zero ∨ x = .one ∨ x = .sep := by
        intro w x hx; cases w <;> simp only [workToMSyms, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
          rcases hx with rfl | rfl <;> simp
      rcases hs with ((((((rfl | h1) | h2) | h3) | h4) | h5) | ⟨_, rfl⟩) | rfl
      · exact Or.inr (Or.inl rfl)
      · exact hdir inDir s h1
      · exact hwrk nw1 s h2
      · exact hdir d1 s h3
      · exact hwrk nw2 s h4
      · exact hdir d2 s h5
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)

lemma encodeTable_valid (M : DetTM) :
    ∀ s ∈ encodeTable M, s = .zero ∨ s = .one ∨ s = .sep := by
  intro s hs
  simp only [encodeTable, encodeStateRow, List.mem_flatMap] at hs
  rcases hs with ⟨q, _, idx, _, hact⟩
  exact encodeAction_valid _ s hact

lemma encodeAction_count_sep {Q : ℕ} (act : Action Q) :
    (encodeAction act).count .sep = 1 := by
  cases act with
  | halt out => dsimp only [encodeAction]; cases out <;> decide
  | step q' inDir nw1 d1 nw2 d2 =>
      have hd : ∀ d : Dir, (dirToMSyms d).count .sep = 0 := by intro d; cases d <;> decide
      have hw : ∀ w : WorkSym, (workToMSyms w).count .sep = 0 := by intro w; cases w <;> decide
      have hrep : (List.replicate q'.val MSym.one).count .sep = 0 := by
        rw [List.count_eq_zero]; intro h
        have := (List.mem_replicate.mp h).2; exact absurd this (by decide)
      simp only [encodeAction, List.count_append, hd, hw, hrep]
      decide

lemma encodeAction_length_pos {Q : ℕ} (act : Action Q) :
    3 ≤ (encodeAction act).length := by
  cases act with
  | halt out => dsimp only [encodeAction]; cases out <;> decide
  | step q' inDir nw1 d1 nw2 d2 =>
      have hd : ∀ d : Dir, (dirToMSyms d).length = 2 := by intro d; cases d <;> rfl
      have hw : ∀ w : WorkSym, (workToMSyms w).length = 2 := by intro w; cases w <;> rfl
      simp [encodeAction, hd, hw]

private lemma list_count_flatMap {α β : Type} [BEq β] (L : List α) (f : α → List β) (b : β) :
    (L.flatMap f).count b = (L.map fun a => (f a).count b).sum := by
  induction L with
  | nil => simp
  | cons a tl ih => simp [List.flatMap_cons, List.count_append, ih]

private lemma list_sum_map_const {α : Type} (L : List α) (c : ℕ) :
    (L.map fun _ => c).sum = L.length * c := by
  induction L with
  | nil => simp
  | cons _ tl ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

lemma encodeStateRow_count_sep (M : DetTM) (q : Fin M.numStates) :
    (encodeStateRow M q).count .sep = 64 := by
  unfold encodeStateRow
  rw [list_count_flatMap]
  have h1 : ((List.finRange 64).map fun idx =>
      (encodeAction (M.δ q (idxToTriple idx).1 (idxToTriple idx).2.1 (idxToTriple idx).2.2)).count .sep) =
      (List.finRange 64).map (fun _ => 1) := by
    apply List.map_congr_left
    intro idx _; exact encodeAction_count_sep _
  rw [h1, list_sum_map_const, List.length_finRange]

lemma encodeStateRow_length_ge (M : DetTM) (q : Fin M.numStates) :
    64 ≤ (encodeStateRow M q).length := by
  have h := List.count_le_length (a := MSym.sep) (l := encodeStateRow M q)
  rw [encodeStateRow_count_sep] at h
  exact h

lemma encodeTable_length_ge_states (M : DetTM) :
    M.numStates ≤ (encodeTable M).length := by
  have hcnt : (encodeTable M).count .sep = M.numStates * 64 := by
    unfold encodeTable
    rw [list_count_flatMap]
    have h1 : ((List.finRange M.numStates).map fun q => (encodeStateRow M q).count .sep) =
        (List.finRange M.numStates).map (fun _ => 64) := by
      apply List.map_congr_left
      intro q _; exact encodeStateRow_count_sep M q
    rw [h1, list_sum_map_const, List.length_finRange]
  have hle := List.count_le_length (a := MSym.sep) (l := encodeTable M)
  omega

private lemma finRange_split {n : ℕ} (i : Fin n) :
    List.finRange n = (List.finRange n).take i.val ++ [i] ++ (List.finRange n).drop (i.val + 1) := by
  have hlen : (List.finRange n).length = n := List.length_finRange
  have hget : (List.finRange n)[i.val]'(by omega) = i := by simp
  conv_lhs => rw [← List.take_append_drop i.val (List.finRange n)]
  have hdrop : (List.finRange n).drop i.val =
      (List.finRange n)[i.val]'(by omega) :: (List.finRange n).drop (i.val + 1) :=
    List.drop_eq_getElem_cons (by omega)
  rw [hdrop, hget]
  simp [List.append_assoc]

/-- Key table-lookup decomposition lemma: for any `(q, a, w1, w2)`, `encodeTable M` decomposes as
`pre ++ encodeAction (M.δ q a w1 w2) ++ suf` where `pre` contains exact `.sep` count
`64 * q.val + (entryIdx a w1 w2).val`. -/
lemma encodeTable_split (M : DetTM) (q : Fin M.numStates) (a : InputSym) (w1 w2 : WorkSym) :
    ∃ pre suf : List MSym,
      encodeTable M = pre ++ encodeAction (M.δ q a w1 w2) ++ suf ∧
      pre.count .sep = 64 * q.val + (entryIdx a w1 w2).val := by
  let idx := entryIdx a w1 w2
  let preStates := ((List.finRange M.numStates).take q.val).flatMap (encodeStateRow M)
  let sufStates := ((List.finRange M.numStates).drop (q.val + 1)).flatMap (encodeStateRow M)
  let rowFn : Fin 64 → List MSym := fun j =>
    let (a', w1', w2') := idxToTriple j
    encodeAction (M.δ q a' w1' w2')
  let preRow := ((List.finRange 64).take idx.val).flatMap rowFn
  let sufRow := ((List.finRange 64).drop (idx.val + 1)).flatMap rowFn
  have htab : encodeTable M = preStates ++ encodeStateRow M q ++ sufStates := by
    unfold encodeTable
    conv_lhs => rw [finRange_split q]
    simp [preStates, sufStates, List.flatMap_append, List.append_assoc]
  have hrow : encodeStateRow M q = preRow ++ encodeAction (M.δ q a w1 w2) ++ sufRow := by
    change (List.finRange 64).flatMap rowFn = _
    conv_lhs => rw [finRange_split idx]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc, preRow, sufRow]
    have hme : rowFn idx = encodeAction (M.δ q a w1 w2) := by
      dsimp only [rowFn, idx]; rw [idxToTriple_entryIdx]
    rw [hme]
  refine ⟨preStates ++ preRow, sufRow ++ sufStates, ?_, ?_⟩
  · rw [htab, hrow]; simp [List.append_assoc]
  · rw [List.count_append]
    have hc1 : preStates.count .sep = 64 * q.val := by
      dsimp only [preStates]
      rw [list_count_flatMap]
      have hm : (((List.finRange M.numStates).take q.val).map fun r => (encodeStateRow M r).count .sep) =
          ((List.finRange M.numStates).take q.val).map (fun _ => 64) := by
        apply List.map_congr_left; intro r _; exact encodeStateRow_count_sep M r
      rw [hm, list_sum_map_const, List.length_take, List.length_finRange,
        Nat.min_eq_left (Nat.le_of_lt q.isLt)]
      ring
    have hc2 : preRow.count .sep = idx.val := by
      dsimp only [preRow]
      rw [list_count_flatMap]
      have hm : (((List.finRange 64).take idx.val).map fun j => (rowFn j).count .sep) =
          ((List.finRange 64).take idx.val).map (fun _ => 1) := by
        apply List.map_congr_left; intro j _; exact encodeAction_count_sep _
      rw [hm, list_sum_map_const, List.length_take, List.length_finRange,
        Nat.min_eq_left (Nat.le_of_lt idx.isLt)]
      ring
    rw [hc1, hc2]

private lemma flatMap_msymToBits_getElem (L : List MSym) (i : ℕ) (hi : i < L.length) :
    (L.flatMap msymToBits)[2 * i]'(by rw [flatMap_msymToBits_length]; omega) =
      (msymToBits (L[i]'hi))[0]'(by cases L[i] <;> decide) ∧
    (L.flatMap msymToBits)[2 * i + 1]'(by rw [flatMap_msymToBits_length]; omega) =
      (msymToBits (L[i]'hi))[1]'(by cases L[i] <;> decide) := by
  induction L generalizing i with
  | nil => simp at hi
  | cons s tl ih =>
      cases i with
      | zero =>
          cases s <;> simp [List.flatMap_cons, msymToBits]
      | succ i =>
          have hi' : i < tl.length := by simp at hi; omega
          have hpair := ih i hi'
          cases s <;>
            simpa [List.flatMap_cons, msymToBits, show 2 * (i + 1) = 2 * i + 2 by omega] using hpair

/-- Convert a Boolean bit to the corresponding `InputSym`. -/
def boolToInputSym : Bool → InputSym
  | false => .bit0
  | true  => .bit1

private lemma readInput_succ_eq {x : List Bool} {i : ℕ} (hi : i < x.length) :
    DetTM.readInput x (i + 1) = boolToInputSym (x[i]'hi) := by
  simp only [DetTM.readInput, List.getElem?_eq_getElem hi]
  cases x[i] <;> rfl

/-- Reading the `i`-th encoded table symbol pair from `padTM M padLen`. -/
lemma padTM_readInput_pair (M : DetTM) (padLen : ℕ) (i : ℕ) (hi : i < (encodeTable M).length) :
    let s := (encodeTable M)[i]'hi
    DetTM.readInput (padTM M padLen) (2 * i + 1) =
      boolToInputSym ((msymToBits s)[0]'(by cases s <;> decide)) ∧
    DetTM.readInput (padTM M padLen) (2 * i + 2) =
      boolToInputSym ((msymToBits s)[1]'(by cases s <;> decide)) := by
  have hflat_len : ((encodeTable M).flatMap msymToBits).length = 2 * (encodeTable M).length :=
    flatMap_msymToBits_length _
  have hpad_len : (padTM M padLen).length = 2 * (encodeTable M).length + 2 + padLen := by
    rw [padTM_length, encodeTM_length]
  have h1lt : 2 * i < (padTM M padLen).length := by omega
  have h2lt : 2 * i + 1 < (padTM M padLen).length := by omega
  have hget := flatMap_msymToBits_getElem (encodeTable M) i hi
  constructor
  · rw [readInput_succ_eq h1lt]
    apply congrArg boolToInputSym
    have h1 : (padTM M padLen)[2 * i]'h1lt =
        ((encodeTable M).flatMap msymToBits)[2 * i]'(by rw [hflat_len]; omega) := by
      have hsub1 : (padTM M padLen)[2 * i]'h1lt = (encodeTM M)[2 * i]'(by rw [encodeTM_length]; omega) := by
        simp only [padTM]; rw [List.getElem_append_left (by rw [encodeTM_length]; omega)]
      rw [hsub1]
      simp only [encodeTM]
      rw [List.getElem_append_left (by rw [hflat_len]; omega)]
    rw [h1, hget.1]
  · rw [show 2 * i + 2 = (2 * i + 1) + 1 by omega, readInput_succ_eq h2lt]
    apply congrArg boolToInputSym
    have h2 : (padTM M padLen)[2 * i + 1]'h2lt =
        ((encodeTable M).flatMap msymToBits)[2 * i + 1]'(by rw [hflat_len]; omega) := by
      have hsub1 : (padTM M padLen)[2 * i + 1]'h2lt = (encodeTM M)[2 * i + 1]'(by rw [encodeTM_length]; omega) := by
        simp only [padTM]; rw [List.getElem_append_left (by rw [encodeTM_length]; omega)]
      rw [hsub1]
      simp only [encodeTM]
      rw [List.getElem_append_left (by rw [hflat_len]; omega)]
    rw [h2, hget.2]

/-- Reading the `00` delimiter right after the encoded table in `padTM M padLen`. -/
lemma padTM_readInput_delim (M : DetTM) (padLen : ℕ) :
    DetTM.readInput (padTM M padLen) (2 * (encodeTable M).length + 1) = .bit0 ∧
    DetTM.readInput (padTM M padLen) (2 * (encodeTable M).length + 2) = .bit0 := by
  have hflat_len : ((encodeTable M).flatMap msymToBits).length = 2 * (encodeTable M).length :=
    flatMap_msymToBits_length _
  have hpad_len : (padTM M padLen).length = 2 * (encodeTable M).length + 2 + padLen := by
    rw [padTM_length, encodeTM_length]
  have h1lt : 2 * (encodeTable M).length < (padTM M padLen).length := by omega
  have h2lt : 2 * (encodeTable M).length + 1 < (padTM M padLen).length := by omega
  constructor
  · rw [readInput_succ_eq h1lt]
    have h1 : (padTM M padLen)[2 * (encodeTable M).length]'h1lt = false := by
      have hsub1 : (padTM M padLen)[2 * (encodeTable M).length]'h1lt =
          (encodeTM M)[2 * (encodeTable M).length]'(by rw [encodeTM_length]; omega) := by
        simp only [padTM]; rw [List.getElem_append_left (by rw [encodeTM_length]; omega)]
      rw [hsub1]
      simp only [encodeTM]
      rw [List.getElem_append_right (by rw [hflat_len])]
      simp [hflat_len]
    rw [h1]; rfl
  · rw [show 2 * (encodeTable M).length + 2 = (2 * (encodeTable M).length + 1) + 1 by omega,
      readInput_succ_eq h2lt]
    have h2 : (padTM M padLen)[2 * (encodeTable M).length + 1]'h2lt = false := by
      have hsub1 : (padTM M padLen)[2 * (encodeTable M).length + 1]'h2lt =
          (encodeTM M)[2 * (encodeTable M).length + 1]'(by rw [encodeTM_length]; omega) := by
        simp only [padTM]; rw [List.getElem_append_left (by rw [encodeTM_length]; omega)]
      rw [hsub1]
      simp only [encodeTM]
      rw [List.getElem_append_right (by rw [hflat_len]; omega)]
      simp [hflat_len]
    rw [h2]; rfl

/-! ## Section 7: Concrete Universal Simulator (`univMulti`) and Concrete Time Hierarchy Theorem -/

/-- Explicit 5-element vector constructor for our 5-virtual-tape universal simulator. -/
def vec5 {α : Type} (a b c d e : α) : Fin 5 → α
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d
  | ⟨4, _⟩ => e

@[simp] lemma vec5_0 {α : Type} (a b c d e : α) : vec5 a b c d e 0 = a := rfl
@[simp] lemma vec5_1 {α : Type} (a b c d e : α) : vec5 a b c d e 1 = b := rfl
@[simp] lemma vec5_2 {α : Type} (a b c d e : α) : vec5 a b c d e 2 = c := rfl
@[simp] lemma vec5_3 {α : Type} (a b c d e : α) : vec5 a b c d e 3 = d := rfl
@[simp] lemma vec5_4 {α : Type} (a b c d e : α) : vec5 a b c d e 4 = e := rfl

private lemma vec5_moveWork (h0 h1 h2 h3 h4 : ℤ) (d0 d1 d2 d3 d4 : Dir) :
    (fun j : Fin 5 => DetTM.moveWork (vec5 h0 h1 h2 h3 h4 j) (vec5 d0 d1 d2 d3 d4 j)) =
    vec5 (DetTM.moveWork h0 d0) (DetTM.moveWork h1 d1) (DetTM.moveWork h2 d2)
         (DetTM.moveWork h3 d3) (DetTM.moveWork h4 d4) := by
  funext j; fin_cases j <;> rfl

private lemma vec5_update (t0 t1 t2 t3 t4 : ℤ → MSym) (h0 h1 h2 h3 h4 : ℤ)
    (w0 w1 w2 w3 w4 : MSym) :
    (fun j : Fin 5 => Function.update (vec5 t0 t1 t2 t3 t4 j) (vec5 h0 h1 h2 h3 h4 j)
      (vec5 w0 w1 w2 w3 w4 j)) =
    vec5 (Function.update t0 h0 w0) (Function.update t1 h1 w1) (Function.update t2 h2 w2)
         (Function.update t3 h3 w3) (Function.update t4 h4 w4) := by
  funext j; fin_cases j <;> rfl

private lemma update_of_eq {α β : Type} [DecidableEq α] {f : α → β} {a : α} {b : β}
    (h : f a = b) : Function.update f a b = f := by
  rw [← h, update_self_eq]

private lemma vec5_eq {α : Type} {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : α}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) (h4 : a4 = b4) :
    vec5 a0 a1 a2 a3 a4 = vec5 b0 b1 b2 b3 b4 := by
  subst h0 h1 h2 h3 h4; rfl

private lemma MultiTM.step_vec5 {Q : Type} (M : MultiTM Q 5) (x : List Bool)
    (q q' : Q) (ih : ℕ) (h0 h1 h2 h3 h4 : ℤ) (t0 t1 t2 t3 t4 : ℤ → MSym)
    (hw2 : ℤ) (tw2 : ℤ → WorkSym)
    (inDir d2 : Dir) (nw2 : WorkSym) (w0 w1 w2 w3 w4 : MSym) (d0 d1 d2' d3 d4 : Dir)
    (hδ : M.δ q (DetTM.readInput x ih) (tw2 hw2)
        (vec5 (t0 h0) (t1 h1) (t2 h2) (t3 h3) (t4 h4)) =
      .step q' inDir nw2 d2 (vec5 w0 w1 w2 w3 w4) (vec5 d0 d1 d2' d3 d4)) :
    M.step x (.running q ih (vec5 h0 h1 h2 h3 h4) (vec5 t0 t1 t2 t3 t4) hw2 tw2) =
      .running q' (DetTM.moveInput x.length ih inDir)
        (vec5 (DetTM.moveWork h0 d0) (DetTM.moveWork h1 d1) (DetTM.moveWork h2 d2')
              (DetTM.moveWork h3 d3) (DetTM.moveWork h4 d4))
        (vec5 (Function.update t0 h0 w0) (Function.update t1 h1 w1) (Function.update t2 h2 w2)
              (Function.update t3 h3 w3) (Function.update t4 h4 w4))
        (DetTM.moveWork hw2 d2) (Function.update tw2 hw2 nw2) := by
  dsimp only [MultiTM.step]
  have hread : (fun j : Fin 5 => vec5 t0 t1 t2 t3 t4 j (vec5 h0 h1 h2 h3 h4 j)) =
      vec5 (t0 h0) (t1 h1) (t2 h2) (t3 h3) (t4 h4) := by
    funext j; fin_cases j <;> rfl
  rw [hread, hδ]; dsimp only; rw [vec5_moveWork, vec5_update]

private lemma virtSpaceAt_vec5 {Q : Type} (q : Q) (ih : ℕ) (h0 h1 h2 h3 h4 : ℤ)
    (ts : Fin 5 → ℤ → MSym) (hw2 : ℤ) (tw2 : ℤ → WorkSym) (S : ℕ)
    (h0S : h0.natAbs ≤ S) (h1S : h1.natAbs ≤ S) (h2S : h2.natAbs ≤ S)
    (h3S : h3.natAbs ≤ S) (h4S : h4.natAbs ≤ S) :
    (MultiTM.MConfig.running q ih (vec5 h0 h1 h2 h3 h4) ts hw2 tw2).virtSpaceAt ≤ S := by
  unfold MultiTM.MConfig.virtSpaceAt
  rw [Finset.sup_le_iff]
  intro j _; fin_cases j <;> assumption

/-- Finite control-state type of the concrete 5-tape universal simulator `univMulti`. -/
inductive UnivState : Type
  | init0
  | unbMarkNeg
  | initMarkNeg
  | initLoop (r : Fin 15)
  | initTail (r : Fin 8)
  | initMarkPos
  | initRew034
  | initNeg12A
  | initNeg12B
  | initMarkNeg12
  | initBack12
  | loadStepIn
  | loadBit0
  | loadBit1 (b0 : Bool)
  | rewindLoad
  | cntInc
  | cntRewind
  | simStart
  | skipStateCheck (idx : Fin 64)
  | skipStateScan (idx : Fin 64) (rem : Fin 64)
  | skipIdx (rem : Fin 64)
  | readTag
  | readHaltOut
  | readInDir0
  | readInDir1 (b0 : Bool)
  | readW1_0
  | readW1_1 (b0 : Bool)
  | readD1_0
  | readD1_1 (b0 : Bool)
  | readW2_0
  | readW2_1 (b0 : Bool)
  | readD2_0
  | readD2_1 (b0 : Bool)
  | rewindQForCopy
  | copyQ
  | eraseQ
  | rewindAll
  deriving DecidableEq

/-- Flat injection `UnivState → Fin 37 × Fin 64 × Fin 64` for an instant `Fintype` instance. -/
def UnivState.toTuple : UnivState → Fin 37 × Fin 64 × Fin 64
  | .init0               => (0,  0, 0)
  | .unbMarkNeg          => (1,  0, 0)
  | .initMarkNeg         => (2,  0, 0)
  | .initLoop r          => (3,  ⟨r.val, by omega⟩, 0)
  | .initTail r          => (4,  ⟨r.val, by omega⟩, 0)
  | .initMarkPos         => (5,  0, 0)
  | .initRew034          => (6,  0, 0)
  | .initNeg12A          => (7,  0, 0)
  | .initNeg12B          => (8,  0, 0)
  | .initMarkNeg12       => (9,  0, 0)
  | .initBack12          => (10, 0, 0)
  | .loadStepIn          => (11, 0, 0)
  | .loadBit0            => (12, 0, 0)
  | .loadBit1 b          => (13, if b then 1 else 0, 0)
  | .rewindLoad          => (14, 0, 0)
  | .cntInc              => (15, 0, 0)
  | .cntRewind           => (16, 0, 0)
  | .simStart            => (17, 0, 0)
  | .skipStateCheck i    => (18, i, 0)
  | .skipStateScan i r   => (19, i, r)
  | .skipIdx r           => (20, r, 0)
  | .readTag             => (21, 0, 0)
  | .readHaltOut         => (22, 0, 0)
  | .readInDir0          => (23, 0, 0)
  | .readInDir1 b        => (24, if b then 1 else 0, 0)
  | .readW1_0            => (25, 0, 0)
  | .readW1_1 b          => (26, if b then 1 else 0, 0)
  | .readD1_0            => (27, 0, 0)
  | .readD1_1 b          => (28, if b then 1 else 0, 0)
  | .readW2_0            => (29, 0, 0)
  | .readW2_1 b          => (30, if b then 1 else 0, 0)
  | .readD2_0            => (31, 0, 0)
  | .readD2_1 b          => (32, if b then 1 else 0, 0)
  | .rewindQForCopy      => (33, 0, 0)
  | .copyQ               => (34, 0, 0)
  | .eraseQ              => (35, 0, 0)
  | .rewindAll           => (36, 0, 0)

lemma UnivState.toTuple_injective : Function.Injective UnivState.toTuple := by
  intro a b h
  cases a <;> cases b <;>
    first
    | rfl
    | (have htag := congrArg Prod.fst h; dsimp only [UnivState.toTuple] at htag;
       exact absurd htag (by decide))
    | (have h1 := congrArg (fun p => p.2.1.val) h; dsimp only [UnivState.toTuple] at h1;
       congr; exact Fin.ext h1; done)
    | (have h1 := congrArg (fun p => p.2.1) h; dsimp only [UnivState.toTuple] at h1;
       cases ‹Bool› <;> cases ‹Bool› <;> first | rfl | exact absurd h1 (by decide))
    | (have h1 := congrArg (fun p => p.2.1) h; have h2 := congrArg (fun p => p.2.2) h;
       dsimp only [UnivState.toTuple] at h1 h2; subst h1 h2; rfl)

noncomputable instance : Fintype UnivState :=
  Fintype.ofInjective UnivState.toTuple UnivState.toTuple_injective

/-- Concrete 5-virtual-tape universal Turing machine simulator (`bounded = false` for the Time
Hierarchy Theorem, where Work Tape 2 is kept completely passive for external clocking and `M`'s
output is returned directly; `bounded = true` for the Space Hierarchy Theorem, where Work Tape 2's
unary budget `1^B` sets hard `.bound` sentinels and a `(15 * B + 8)`-bit step counter on Tape 4,
guaranteeing halting on every input and flipping `M`'s output). -/
def univMulti (bounded : Bool) : MultiTM UnivState 5 where
  q₀ := .init0
  δ := fun q a w2 syms =>
    let s0 := syms 0
    let s1 := syms 1
    let s2 := syms 2
    let s3 := syms 3
    let s4 := syms 4
    let idW := vec5 s0 s1 s2 s3 s4
    let stayD := vec5 Dir.S Dir.S Dir.S Dir.S Dir.S
    match q with
    | .init0 =>
        if bounded then
          .step .initMarkNeg .S w2 .S idW (vec5 .L .S .S .L .L)
        else
          .step .unbMarkNeg .S w2 .S idW (vec5 .L .S .S .L .S)
    | .unbMarkNeg =>
        .step .loadStepIn .S w2 .S (vec5 .bound s1 s2 .bound s4) (vec5 .R .S .S .R .S)
    | .initMarkNeg =>
        .step (.initLoop ⟨0, by omega⟩) .S w2 (if bounded then .L else .S)
          (vec5 .bound s1 s2 .bound .bound) (vec5 .R .S .S .R .R)
    | .initLoop r =>
        if r.val = 0 then
          if w2 = .one then
            .step (.initLoop ⟨1, by omega⟩) .S w2 .S
              (vec5 s0 s1 s2 s3 .zero) (vec5 .S .S .S .S .R)
          else
            .step (.initTail ⟨0, by omega⟩) .S w2 .S idW (vec5 .R .R .R .R .S)
        else if hr : r.val + 1 < 15 then
          .step (.initLoop ⟨r.val + 1, hr⟩) .S w2 .S
            (vec5 s0 s1 s2 s3 .zero) (vec5 .S .S .S .S .R)
        else
          .step (.initLoop ⟨0, by omega⟩) .S w2 (if bounded then .L else .S)
            (vec5 s0 s1 s2 s3 .zero) (vec5 .R .R .R .R .R)
    | .initTail r =>
        if hr : r.val + 1 < 8 then
          .step (.initTail ⟨r.val + 1, hr⟩) .S w2 .S
            (vec5 s0 s1 s2 s3 .zero) (vec5 .S .S .S .S .R)
        else
          .step .initMarkPos .S w2 .S
            (vec5 s0 s1 s2 s3 .zero) (vec5 .S .S .S .S .R)
    | .initMarkPos =>
        .step .initRew034 .S w2 (if bounded then .R else .S)
          (vec5 .bound .bound .bound .bound .bound) (vec5 .L .L .L .L .L)
    | .initRew034 =>
        if s0 = .bound ∧ s3 = .bound ∧ s4 = .bound then
          .step .initNeg12A .S w2 .S idW (vec5 .R .S .S .R .R)
        else
          .step .initRew034 .S w2 .S idW
            (vec5 (if s0 = .bound then .S else .L) .S .S
                  (if s3 = .bound then .S else .L)
                  (if s4 = .bound then .S else .L))
    | .initNeg12A =>
        if w2 = .one then
          .step .initNeg12B .S w2 .S idW (vec5 .S .L .L .S .S)
        else
          .step .initMarkNeg12 .S w2 .S idW (vec5 .S .L .L .S .S)
    | .initNeg12B =>
        .step .initNeg12A .S w2 (if bounded then .R else .S) idW (vec5 .S .L .L .S .S)
    | .initMarkNeg12 =>
        .step .initBack12 .S w2 (if bounded then .L else .S)
          (vec5 s0 .bound .bound s3 s4) (vec5 .S .R .R .S .S)
    | .initBack12 =>
        if w2 = .one then
          .step .initBack12 .S w2 (if bounded then .L else .S) idW (vec5 .S .R .R .S .S)
        else
          .step .loadStepIn .S w2 .S idW stayD
    | .loadStepIn =>
        .step .loadBit0 .R w2 .S idW stayD
    | .loadBit0 =>
        match a with
        | .bit0 => .step (.loadBit1 false) .R w2 .S idW stayD
        | .bit1 => .step (.loadBit1 true)  .R w2 .S idW stayD
        | _     => .halt false
    | .loadBit1 b0 =>
        match b0, a with
        | false, .bit0 =>
            if s0 = .bound then .halt false
            else .step .rewindLoad .S w2 .S idW stayD
        | false, .bit1 =>
            if s0 = .bound then .halt false
            else .step .loadBit0 .R w2 .S (vec5 .sep s1 s2 s3 s4) (vec5 .R .S .S .S .S)
        | true,  .bit0 =>
            if s0 = .bound then .halt false
            else .step .loadBit0 .R w2 .S (vec5 .zero s1 s2 s3 s4) (vec5 .R .S .S .S .S)
        | true,  .bit1 =>
            if s0 = .bound then .halt false
            else .step .loadBit0 .R w2 .S (vec5 .one s1 s2 s3 s4) (vec5 .R .S .S .S .S)
        | _, _ => .halt false
    | .rewindLoad =>
        if a = .leftEnd ∧ s0 = .bound then
          .step (if bounded then .cntInc else .simStart) .S w2 .S idW (vec5 .R .S .S .S .S)
        else
          .step .rewindLoad (if a = .leftEnd then .S else .L) w2 .S idW
            (vec5 (if s0 = .bound then .S else .L) .S .S .S .S)
    | .cntInc =>
        match s4 with
        | .one  => .step .cntInc    .S w2 .S (vec5 s0 s1 s2 s3 .zero) (vec5 .S .S .S .S .R)
        | .zero => .step .cntRewind .S w2 .S (vec5 s0 s1 s2 s3 .one)  (vec5 .S .S .S .S .L)
        | _     => .halt false
    | .cntRewind =>
        if s4 = .bound then
          .step .simStart .S w2 .S idW (vec5 .S .S .S .S .R)
        else
          .step .cntRewind .S w2 .S idW (vec5 .S .S .S .S .L)
    | .simStart =>
        match msymToWork? s1, msymToWork? s2 with
        | some ws1, some ws2 =>
            .step (.skipStateCheck (entryIdx a ws1 ws2)) .S w2 .S idW stayD
        | _, _ => .halt false
    | .skipStateCheck idx =>
        match s3 with
        | .one   => .step (.skipStateScan idx ⟨63, by omega⟩) .S w2 .S idW (vec5 .S .S .S .R .S)
        | .blank => .step (.skipIdx idx) .S w2 .S idW stayD
        | _      => .halt false
    | .skipStateScan idx rem =>
        match s0 with
        | .blank | .bound => .halt false
        | .sep =>
            if rem.val = 0 then
              .step (.skipStateCheck idx) .S w2 .S idW (vec5 .R .S .S .S .S)
            else
              .step (.skipStateScan idx ⟨rem.val - 1, by omega⟩) .S w2 .S idW (vec5 .R .S .S .S .S)
        | _ => .step (.skipStateScan idx rem) .S w2 .S idW (vec5 .R .S .S .S .S)
    | .skipIdx rem =>
        if rem.val = 0 then
          .step .readTag .S w2 .S idW stayD
        else
          match s0 with
          | .blank | .bound => .halt false
          | .sep => .step (.skipIdx ⟨rem.val - 1, by omega⟩) .S w2 .S idW (vec5 .R .S .S .S .S)
          | _    => .step (.skipIdx rem) .S w2 .S idW (vec5 .R .S .S .S .S)
    | .readTag =>
        match s0 with
        | .zero => .step .readHaltOut .S w2 .S idW (vec5 .R .S .S .S .S)
        | .one  => .step .readInDir0  .S w2 .S idW (vec5 .R .S .S .S .S)
        | _     => .halt false
    | .readHaltOut =>
        match s0 with
        | .zero => .halt (if bounded then true else false)
        | .one  => .halt (if bounded then false else true)
        | _     => .halt false
    | .readInDir0 =>
        match s0 with
        | .zero => .step (.readInDir1 false) .S w2 .S idW (vec5 .R .S .S .S .S)
        | .one  => .step (.readInDir1 true)  .S w2 .S idW (vec5 .R .S .S .S .S)
        | _     => .halt false
    | .readInDir1 b0 =>
        match b0, s0 with
        | false, .zero => .step .readW1_0 .L w2 .S idW (vec5 .R .S .S .S .S)
        | false, .one  => .step .readW1_0 .S w2 .S idW (vec5 .R .S .S .S .S)
        | true,  .zero => .step .readW1_0 .R w2 .S idW (vec5 .R .S .S .S .S)
        | _,     _     => .halt false
    | .readW1_0 =>
        match s0 with
        | .zero => .step (.readW1_1 false) .S w2 .S idW (vec5 .R .S .S .S .S)
        | .one  => .step (.readW1_1 true)  .S w2 .S idW (vec5 .R .S .S .S .S)
        | _     => .halt false
    | .readW1_1 b0 =>
        match b0, s0 with
        | false, .zero => .step .readD1_0 .S w2 .S (vec5 s0 .blank s2 s3 s4) (vec5 .R .S .S .S .S)
        | false, .one  => .step .readD1_0 .S w2 .S (vec5 s0 .zero  s2 s3 s4) (vec5 .R .S .S .S .S)
        | true,  .zero => .step .readD1_0 .S w2 .S (vec5 s0 .one   s2 s3 s4) (vec5 .R .S .S .S .S)
        | true,  .one  => .step .readD1_0 .S w2 .S (vec5 s0 .sep   s2 s3 s4) (vec5 .R .S .S .S .S)
        | _,     _     => .halt false
    | .readD1_0 =>
        match s0 with
        | .zero => .step (.readD1_1 false) .S w2 .S idW (vec5 .R .S .S .S .S)
        | .one  => .step (.readD1_1 true)  .S w2 .S idW (vec5 .R .S .S .S .S)
        | _     => .halt false
    | .readD1_1 b0 =>
        match b0, s0 with
        | false, .zero => .step .readW2_0 .S w2 .S idW (vec5 .R .L .S .S .S)
        | false, .one  => .step .readW2_0 .S w2 .S idW (vec5 .R .S .S .S .S)
        | true,  .zero => .step .readW2_0 .S w2 .S idW (vec5 .R .R .S .S .S)
        | _,     _     => .halt false
    | .readW2_0 =>
        match s0 with
        | .zero => .step (.readW2_1 false) .S w2 .S idW (vec5 .R .S .S .S .S)
        | .one  => .step (.readW2_1 true)  .S w2 .S idW (vec5 .R .S .S .S .S)
        | _     => .halt false
    | .readW2_1 b0 =>
        match b0, s0 with
        | false, .zero => .step .readD2_0 .S w2 .S (vec5 s0 s1 .blank s3 s4) (vec5 .R .S .S .S .S)
        | false, .one  => .step .readD2_0 .S w2 .S (vec5 s0 s1 .zero  s3 s4) (vec5 .R .S .S .S .S)
        | true,  .zero => .step .readD2_0 .S w2 .S (vec5 s0 s1 .one   s3 s4) (vec5 .R .S .S .S .S)
        | true,  .one  => .step .readD2_0 .S w2 .S (vec5 s0 s1 .sep   s3 s4) (vec5 .R .S .S .S .S)
        | _,     _     => .halt false
    | .readD2_0 =>
        match s0 with
        | .zero => .step (.readD2_1 false) .S w2 .S idW (vec5 .R .S .S .S .S)
        | .one  => .step (.readD2_1 true)  .S w2 .S idW (vec5 .R .S .S .S .S)
        | _     => .halt false
    | .readD2_1 b0 =>
        match b0, s0 with
        | false, .zero => .step .rewindQForCopy .S w2 .S idW (vec5 .R .S .L .S .S)
        | false, .one  => .step .rewindQForCopy .S w2 .S idW (vec5 .R .S .S .S .S)
        | true,  .zero => .step .rewindQForCopy .S w2 .S idW (vec5 .R .S .R .S .S)
        | _,     _     => .halt false
    | .rewindQForCopy =>
        if s3 = .bound then
          .step .copyQ .S w2 .S idW (vec5 .S .S .S .R .S)
        else
          .step .rewindQForCopy .S w2 .S idW (vec5 .S .S .S .L .S)
    | .copyQ =>
        match s0 with
        | .one =>
            if s3 = .bound then .halt false
            else .step .copyQ .S w2 .S (vec5 s0 s1 s2 .one s4) (vec5 .R .S .S .R .S)
        | .sep => .step .eraseQ .S w2 .S idW stayD
        | _    => .halt false
    | .eraseQ =>
        match s3 with
        | .one   => .step .eraseQ .S w2 .S (vec5 s0 s1 s2 .blank s4) (vec5 .S .S .S .R .S)
        | .blank => .step .rewindAll .S w2 .S idW stayD
        | _      => .halt false
    | .rewindAll =>
        if s0 = .bound ∧ s3 = .bound then
          .step (if bounded then .cntInc else .simStart) .S w2 .S idW (vec5 .R .S .S .R .S)
        else
          .step .rewindAll .S w2 .S idW
            (vec5 (if s0 = .bound then .S else .L) .S .S
                  (if s3 = .bound then .S else .L) .S)

lemma univMulti_false_tape2Passive : (univMulti false).MTape2Passive := by
  intro q a w2 syms q' inDir nw2 d2 writes dirs hstep
  cases q with
  | init0 | unbMarkNeg | initMarkNeg | initMarkPos | initNeg12B | initMarkNeg12 | loadStepIn =>
      dsimp only [univMulti] at hstep; cases hstep; exact ⟨rfl, rfl⟩
  | initLoop r | initTail r | initRew034 | initNeg12A | initBack12 | rewindLoad | cntRewind
  | rewindQForCopy | rewindAll =>
      dsimp only [univMulti] at hstep; try simp only [Bool.false_eq_true, ↓reduceIte] at hstep
      split_ifs at hstep <;> (cases hstep; exact ⟨rfl, rfl⟩)
  | loadBit0 =>
      dsimp only [univMulti] at hstep
      cases a <;> cases hstep
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
  | loadBit1 b0 =>
      dsimp only [univMulti] at hstep
      cases b0 <;> cases a <;>
        first | cases hstep |
          (split_ifs at hstep; all_goals cases hstep; exact ⟨rfl, rfl⟩)
  | cntInc =>
      dsimp only [univMulti] at hstep
      cases h : syms 4 <;> rw [h] at hstep <;> (cases hstep <;> exact ⟨rfl, rfl⟩)
  | skipStateCheck _ | eraseQ =>
      dsimp only [univMulti] at hstep
      cases h : syms 3 <;> rw [h] at hstep <;> (cases hstep <;> exact ⟨rfl, rfl⟩)
  | readTag | readHaltOut | readInDir0 | readW1_0 | readD1_0 | readW2_0 | readD2_0 =>
      dsimp only [univMulti] at hstep
      cases h : syms 0 <;> rw [h] at hstep <;> (cases hstep <;> exact ⟨rfl, rfl⟩)
  | simStart =>
      dsimp only [univMulti] at hstep
      cases h1 : msymToWork? (syms 1) <;> cases h2 : msymToWork? (syms 2) <;>
        rw [h1, h2] at hstep <;> (cases hstep <;> exact ⟨rfl, rfl⟩)
  | skipStateScan _ _ =>
      dsimp only [univMulti] at hstep
      cases h : syms 0 <;> rw [h] at hstep <;>
        first | (cases hstep <;> exact ⟨rfl, rfl⟩) |
          (split_ifs at hstep <;> (cases hstep; exact ⟨rfl, rfl⟩))
  | skipIdx _ =>
      dsimp only [univMulti] at hstep
      split_ifs at hstep
      · cases hstep; exact ⟨rfl, rfl⟩
      · cases h : syms 0 <;> rw [h] at hstep <;> (cases hstep <;> exact ⟨rfl, rfl⟩)
  | readInDir1 b0 | readW1_1 b0 | readD1_1 b0 | readW2_1 b0 | readD2_1 b0 =>
      dsimp only [univMulti] at hstep
      cases b0 <;> cases h : syms 0 <;> rw [h] at hstep <;> (cases hstep <;> exact ⟨rfl, rfl⟩)
  | copyQ =>
      dsimp only [univMulti] at hstep
      cases h : syms 0 <;> rw [h] at hstep <;>
        first | (cases hstep <;> exact ⟨rfl, rfl⟩) |
          (split_ifs at hstep; all_goals cases hstep; exact ⟨rfl, rfl⟩)

/-- Canonical Virtual Tape 0 layout holding a list `L` of table symbols, with `.bound` at `-1`
and (when `optB = some B`) `.bound` at `B + 1`. -/
def tableTape (L : List MSym) (optB : Option ℕ) (p : ℤ) : MSym :=
  if p = -1 then .bound
  else if h : 0 ≤ p ∧ p.toNat < L.length then L[p.toNat]'h.2
  else match optB with
    | some B => if p = (B : ℤ) + 1 then .bound else .blank
    | none => .blank

/-- Canonical Virtual Tape 3 layout holding unary state `1^q`, with `.bound` at `-1` and
(when `optB = some B`) `.bound` at `B + 1`. -/
def stateTape (q : ℕ) (optB : Option ℕ) (p : ℤ) : MSym :=
  if p = -1 then .bound
  else if 0 ≤ p ∧ p < (q : ℤ) then .one
  else match optB with
    | some B => if p = (B : ℤ) + 1 then .bound else .blank
    | none => .blank

/-- Canonical Virtual Tape 1/2 layout holding simulated `WorkSym` tape `t`, with `.bound` at
`±(B + 1)` when `optB = some B`. -/
def simWorkTape (t : ℤ → WorkSym) (optB : Option ℕ) (p : ℤ) : MSym :=
  match optB with
  | some B => if p = -((B : ℤ) + 1) ∨ p = (B : ℤ) + 1 then .bound else workToMSym (t p)
  | none => workToMSym (t p)

/-- Predicate stating that `optB` is compatible with a size `N` (`none` or `some B` with `N ≤ B`). -/
def boundCompat (optB : Option ℕ) (N : ℕ) : Prop :=
  match optB with
  | none => True
  | some B => N ≤ B

private lemma tableTape_neg1 (L : List MSym) (optB : Option ℕ) :
    tableTape L optB (-1) = .bound := by
  simp [tableTape]

private lemma tableTape_at {L : List MSym} {optB : Option ℕ} {i : ℕ} (hi : i < L.length) :
    tableTape L optB (i : ℤ) = L[i]'hi := by
  unfold tableTape
  rw [if_neg (by omega), dif_pos ⟨by omega, by simpa using hi⟩]
  simp

private lemma tableTape_at_len {L : List MSym} {optB : Option ℕ} (hB : boundCompat optB L.length) :
    tableTape L optB (L.length : ℤ) = .blank := by
  unfold tableTape
  rw [if_neg (by omega), dif_neg (by omega)]
  cases optB with
  | none => rfl
  | some B =>
      dsimp only [boundCompat] at hB ⊢
      rw [if_neg (by omega)]

private lemma stateTape_neg1 (q : ℕ) (optB : Option ℕ) :
    stateTape q optB (-1) = .bound := by
  simp [stateTape]

private lemma stateTape_lt {q : ℕ} {optB : Option ℕ} {i : ℕ} (hi : i < q) :
    stateTape q optB (i : ℤ) = .one := by
  unfold stateTape
  rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩]

private lemma stateTape_eq {q : ℕ} {optB : Option ℕ} (hB : boundCompat optB q) :
    stateTape q optB (q : ℤ) = .blank := by
  unfold stateTape
  rw [if_neg (by omega), if_neg (by omega)]
  cases optB with
  | none => rfl
  | some B =>
      dsimp only [boundCompat] at hB ⊢
      rw [if_neg (by omega)]

private lemma simWorkTape_at {t : ℤ → WorkSym} {optB : Option ℕ} {h : ℤ}
    (hB : boundCompat optB h.natAbs) :
    simWorkTape t optB h = workToMSym (t h) := by
  unfold simWorkTape
  cases optB with
  | none => rfl
  | some B =>
      dsimp only [boundCompat] at hB ⊢
      rw [if_neg (by omega)]

private lemma simWorkTape_update {t : ℤ → WorkSym} {optB : Option ℕ} {h : ℤ} (w : WorkSym)
    (hB : boundCompat optB h.natAbs) :
    Function.update (simWorkTape t optB) h (workToMSym w) =
      simWorkTape (Function.update t h w) optB := by
  funext p; by_cases hp : p = h
  · subst hp; rw [Function.update_self, simWorkTape_at hB, Function.update_self]
  · rw [Function.update_of_ne hp]; unfold simWorkTape
    cases optB with
    | none => rw [Function.update_of_ne hp]
    | some B =>
        dsimp only
        by_cases hbd : p = -((B : ℤ) + 1) ∨ p = (B : ℤ) + 1
        · rw [if_pos hbd, if_pos hbd]
        · rw [if_neg hbd, if_neg hbd, Function.update_of_ne hp]

/-- Shared table-loading + rewind lemma for `univMulti bounded` on `x = padTM M padLen`.
Starting at `.loadStepIn` with `ih = 0`, all virtual heads at `0`, Tape 0 = `tableTape [] optB`,
and `boundCompat optB (encodeTable M).length`, `univMulti bounded` reaches
`if bounded then .cntInc else .simStart` in `≤ 4 * (encodeTable M).length + 7` steps with
Tape 0 = `tableTape (encodeTable M) optB`, `ih = 0`, all virtual heads at `0`, and virtual space
bounded by `(encodeTable M).length + 1` (while leaving Tapes 1–4 and Work Tape 2 untouched). -/
private lemma univ_load_spec (bounded : Bool) (M : DetTM) (padLen : ℕ) (optB : Option ℕ)
    (hB : boundCompat optB (encodeTable M).length)
    (t1 t2 t3 t4 : ℤ → MSym) (hw2 : ℤ) (tw2 : ℤ → WorkSym) :
    let U := univMulti bounded
    let x := padTM M padLen
    let L := encodeTable M
    ∃ s ≤ 4 * L.length + 7,
      U.runFrom x (.running .loadStepIn 0 (vec5 0 0 0 0 0)
        (vec5 (tableTape [] optB) t1 t2 t3 t4) hw2 tw2) s =
        .running (if bounded then .cntInc else .simStart) 0 (vec5 0 0 0 0 0)
          (vec5 (tableTape L optB) t1 t2 t3 t4) hw2 tw2 ∧
      ∀ m ≤ s,
        let cfg := U.runFrom x (.running .loadStepIn 0 (vec5 0 0 0 0 0)
          (vec5 (tableTape [] optB) t1 t2 t3 t4) hw2 tw2) m
        cfg.virtSpaceAt ≤ L.length + 1 ∧ cfg.h2 = hw2 := by
  dsimp only
  let U := univMulti bounded
  let x := padTM M padLen
  let L := encodeTable M
  change ∃ s ≤ 4 * L.length + 7,
    U.runFrom x (.running .loadStepIn 0 (vec5 0 0 0 0 0)
      (vec5 (tableTape [] optB) t1 t2 t3 t4) hw2 tw2) s =
      .running (if bounded then .cntInc else .simStart) 0 (vec5 0 0 0 0 0)
        (vec5 (tableTape L optB) t1 t2 t3 t4) hw2 tw2 ∧
    ∀ m ≤ s,
      let cfg := U.runFrom x (.running .loadStepIn 0 (vec5 0 0 0 0 0)
        (vec5 (tableTape [] optB) t1 t2 t3 t4) hw2 tw2) m
      cfg.virtSpaceAt ≤ L.length + 1 ∧ cfg.h2 = hw2
  have hxlen : x.length = 2 * L.length + 2 + padLen := by
    dsimp only [x, L]; rw [padTM_length, encodeTM_length]
  -- Step 0: `.loadStepIn` -> `.loadBit0` with `ih = 1`.
  have hst0 : U.step x (.running .loadStepIn 0 (vec5 0 0 0 0 0)
      (vec5 (tableTape [] optB) t1 t2 t3 t4) hw2 tw2) =
      .running .loadBit0 1 (vec5 0 0 0 0 0)
        (vec5 (tableTape [] optB) t1 t2 t3 t4) hw2 tw2 := by
    rw [MultiTM.step_vec5 (hδ := by dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4])]
    simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, Nat.min_eq_left (by omega : 0 + 1 ≤ x.length + 1)]
  -- Loop: read `k` symbols of `L` onto Tape 0 in `2 * k` steps.
  have hload : ∀ k ≤ L.length,
      U.runFrom x (.running .loadBit0 1 (vec5 0 0 0 0 0)
        (vec5 (tableTape [] optB) t1 t2 t3 t4) hw2 tw2) (2 * k) =
        .running .loadBit0 (2 * k + 1) (vec5 (k : ℤ) 0 0 0 0)
          (vec5 (tableTape (L.take k) optB) t1 t2 t3 t4) hw2 tw2 ∧
      ∀ m ≤ 2 * k,
        let cfg := U.runFrom x (.running .loadBit0 1 (vec5 0 0 0 0 0)
          (vec5 (tableTape [] optB) t1 t2 t3 t4) hw2 tw2) m
        cfg.virtSpaceAt ≤ L.length + 1 ∧ cfg.h2 = hw2 := by
    intro k
    induction k with
    | zero =>
        intro _
        refine ⟨by simp [MultiTM.runFrom], fun m hm => ?_⟩
        have hm0 : m = 0 := by omega
        subst hm0
        exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega), rfl⟩
    | succ k ihk =>
        intro hk
        rcases ihk (by omega) with ⟨hrk, hspk⟩
        have hklt : k < L.length := by omega
        have hpair := padTM_readInput_pair M padLen k hklt
        dsimp only at hpair
        have hval : L[k]'hklt = .zero ∨ L[k]'hklt = .one ∨ L[k]'hklt = .sep :=
          encodeTable_valid M (L[k]'hklt) (List.getElem_mem hklt)
        have ht0_k : tableTape (L.take k) optB (k : ℤ) = .blank := by
          have htake_len : (L.take k).length = k := by simp [Nat.min_eq_left (by omega : k ≤ L.length)]
          have hBk : boundCompat optB (L.take k).length := by
            rw [htake_len]; cases optB with | none => trivial | some B => dsimp only [boundCompat, L] at hB hk ⊢; omega
          have := tableTape_at_len (L := L.take k) (optB := optB) hBk
          rwa [htake_len] at this
        have hup_take : Function.update (tableTape (L.take k) optB) (k : ℤ) (L[k]'hklt) =
            tableTape (L.take (k + 1)) optB := by
          funext p; by_cases hp : p = (k : ℤ)
          · subst hp; rw [Function.update_self]
            have hlt1 : k < (L.take (k + 1)).length := by simp [Nat.min_eq_left (by omega : k + 1 ≤ L.length)]
            rw [tableTape_at hlt1]; simp
          · rw [Function.update_of_ne hp]; unfold tableTape
            by_cases hm : p = -1
            · rw [if_pos hm, if_pos hm]
            · rw [if_neg hm, if_neg hm]
              have hlen1 : (L.take k).length = k := by simp [Nat.min_eq_left (by omega : k ≤ L.length)]
              have hlen2 : (L.take (k + 1)).length = k + 1 := by simp [Nat.min_eq_left (by omega : k + 1 ≤ L.length)]
              by_cases h1 : 0 ≤ p ∧ p.toNat < (L.take k).length
              · rw [dif_pos h1, dif_pos ⟨h1.1, by omega⟩]; simp
              · rw [dif_neg h1, dif_neg (by omega)]
        have h2step : U.runFrom x (.running .loadBit0 (2 * k + 1) (vec5 (k : ℤ) 0 0 0 0)
            (vec5 (tableTape (L.take k) optB) t1 t2 t3 t4) hw2 tw2) 2 =
            .running .loadBit0 (2 * (k + 1) + 1) (vec5 ((k + 1 : ℕ) : ℤ) 0 0 0 0)
              (vec5 (tableTape (L.take (k + 1)) optB) t1 t2 t3 t4) hw2 tw2 ∧
            ∀ m ≤ 2,
              let cfg := U.runFrom x (.running .loadBit0 (2 * k + 1) (vec5 (k : ℤ) 0 0 0 0)
                (vec5 (tableTape (L.take k) optB) t1 t2 t3 t4) hw2 tw2) m
              cfg.virtSpaceAt ≤ L.length + 1 ∧ cfg.h2 = hw2 := by
          have hm1 : DetTM.moveInput x.length (2 * k + 1) .R = 2 * k + 2 := by
            simp [DetTM.moveInput]; omega
          have hm2 : DetTM.moveInput x.length (2 * k + 2) .R = 2 * (k + 1) + 1 := by
            simp [DetTM.moveInput]; omega
          have hpair_x : DetTM.readInput x (2 * k + 1) =
              boolToInputSym ((msymToBits (L[k]'hklt))[0]'(by cases L[k]'hklt <;> decide)) ∧
              DetTM.readInput x (2 * k + 2) =
              boolToInputSym ((msymToBits (L[k]'hklt))[1]'(by cases L[k]'hklt <;> decide)) := hpair
          generalize hsym_eq : L[k]'hklt = sym at hpair_x hval hup_take
          let b0 : Bool := if sym = .sep then false else true
          rcases hval with rfl | rfl | rfl <;> (
            simp only [msymToBits, boolToInputSym, List.getElem_cons_zero, List.getElem_cons_succ] at hpair_x
            have hs1 : U.step x (.running .loadBit0 (2 * k + 1) (vec5 (k : ℤ) 0 0 0 0)
                (vec5 (tableTape (L.take k) optB) t1 t2 t3 t4) hw2 tw2) =
                .running (.loadBit1 b0) (2 * k + 2)
                  (vec5 (k : ℤ) 0 0 0 0) (vec5 (tableTape (L.take k) optB) t1 t2 t3 t4) hw2 tw2 := by
              rw [MultiTM.step_vec5 (hδ := by
                dsimp only [U, univMulti, b0, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
                simp only [hpair_x.1]; rfl)]
              simp only [DetTM.moveWork, update_self_eq, hm1, b0]; rfl
            have hs2 : U.step x (.running (.loadBit1 b0) (2 * k + 2)
                (vec5 (k : ℤ) 0 0 0 0) (vec5 (tableTape (L.take k) optB) t1 t2 t3 t4) hw2 tw2) =
                .running .loadBit0 (2 * (k + 1) + 1) (vec5 ((k + 1 : ℕ) : ℤ) 0 0 0 0)
                  (vec5 (tableTape (L.take (k + 1)) optB) t1 t2 t3 t4) hw2 tw2 := by
              rw [MultiTM.step_vec5 (hδ := by
                dsimp only [U, univMulti, b0, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
                simp only [hpair_x.2, ht0_k]; rfl)]
              simp only [DetTM.moveWork, update_self_eq, hm2, hup_take]
              congr 1
            constructor
            · change U.step x (U.step x _) = _; rw [hs1, hs2]
            · intro m hm
              cases m with
              | zero =>
                  exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega), rfl⟩
              | succ m =>
                  cases m with
                  | zero =>
                      rw [MultiTM.runFrom_one, hs1]
                      exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega), rfl⟩
                  | succ m =>
                      have hm0 : m = 0 := by omega
                      subst hm0
                      change (U.step x (U.step x _)).virtSpaceAt ≤ L.length + 1 ∧ (U.step x (U.step x _)).h2 = hw2
                      rw [hs1, hs2]
                      exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega), rfl⟩)
        constructor
        · rw [show 2 * (k + 1) = 2 * k + 2 by omega, MultiTM.runFrom_add, hrk]
          exact h2step.1
        · intro m hm
          by_cases hm1 : m ≤ 2 * k
          · exact hspk m hm1
          · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show 2 * k ≤ m by omega)
            rw [MultiTM.runFrom_add, hrk]
            exact h2step.2 r (by omega)
  rcases hload L.length (le_refl _) with ⟨hr_load, hsp_load⟩
  rw [List.take_length] at hr_load
  -- Delimiter `00`: 2 steps from `.loadBit0` at `2*L.length + 1` to `.rewindLoad` at `2*L.length + 2`.
  have hdel : DetTM.readInput x (2 * L.length + 1) = .bit0 ∧
      DetTM.readInput x (2 * L.length + 2) = .bit0 := padTM_readInput_delim M padLen
  have ht0_end : tableTape L optB (L.length : ℤ) = .blank := tableTape_at_len hB
  have hdel1 : U.step x (.running .loadBit0 (2 * L.length + 1) (vec5 (L.length : ℤ) 0 0 0 0)
      (vec5 (tableTape L optB) t1 t2 t3 t4) hw2 tw2) =
      .running (.loadBit1 false) (2 * L.length + 2) (vec5 (L.length : ℤ) 0 0 0 0)
        (vec5 (tableTape L optB) t1 t2 t3 t4) hw2 tw2 := by
    rw [MultiTM.step_vec5 (hδ := by
      dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hdel.1]; rfl)]
    have hm1 : DetTM.moveInput x.length (2 * L.length + 1) .R = 2 * L.length + 2 := by
      simp [DetTM.moveInput]; omega
    simp only [DetTM.moveWork, update_self_eq, hm1]
  have hdel2 : U.step x (.running (.loadBit1 false) (2 * L.length + 2) (vec5 (L.length : ℤ) 0 0 0 0)
      (vec5 (tableTape L optB) t1 t2 t3 t4) hw2 tw2) =
      .running .rewindLoad (2 * L.length + 2) (vec5 (L.length : ℤ) 0 0 0 0)
        (vec5 (tableTape L optB) t1 t2 t3 t4) hw2 tw2 := by
    rw [MultiTM.step_vec5 (hδ := by
      dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hdel.2, ht0_end]; rfl)]
    simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq ht0_end]
  -- Rewind loop: from `(ih, h0)` to `(0, -1)` in `max ih (h0 + 1).toNat` steps.
  have hnot_bound : ∀ p : ℤ, 0 ≤ p → p ≤ (L.length : ℤ) → tableTape L optB p ≠ .bound := by
    intro p hp1 hp2
    by_cases hlt : p.toNat < L.length
    · have hpeq : p = (p.toNat : ℤ) := by omega
      rw [hpeq, tableTape_at hlt]
      rcases encodeTable_valid M (L[p.toNat]'hlt) (List.getElem_mem hlt) with h | h | h <;>
        rw [h] <;> decide
    · have hpeq : p = (L.length : ℤ) := by omega
      rw [hpeq, tableTape_at_len hB]; decide
  have hrew : ∀ (steps : ℕ) (ih : ℕ) (h0 : ℤ),
      -1 ≤ h0 → h0 ≤ (L.length : ℤ) → steps = max ih (h0 + 1).toNat →
      U.runFrom x (.running .rewindLoad ih (vec5 h0 0 0 0 0)
        (vec5 (tableTape L optB) t1 t2 t3 t4) hw2 tw2) steps =
        .running .rewindLoad 0 (vec5 (-1) 0 0 0 0)
          (vec5 (tableTape L optB) t1 t2 t3 t4) hw2 tw2 ∧
      ∀ m ≤ steps,
        let cfg := U.runFrom x (.running .rewindLoad ih (vec5 h0 0 0 0 0)
          (vec5 (tableTape L optB) t1 t2 t3 t4) hw2 tw2) m
        cfg.virtSpaceAt ≤ L.length + 1 ∧ cfg.h2 = hw2 := by
    intro steps
    induction steps with
    | zero =>
        intro ih h0 h0ge h0le hmax
        have hih0 : ih = 0 := by omega
        have hh0 : h0 = -1 := by omega
        subst hih0 hh0
        refine ⟨rfl, fun m hm => ?_⟩
        have hm0 : m = 0 := by omega
        subst hm0
        exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega), rfl⟩
    | succ steps ihs =>
        intro ih h0 h0ge h0le hmax
        have hnotboth : ¬ (DetTM.readInput x ih = .leftEnd ∧ tableTape L optB h0 = .bound) := by
          intro ⟨ha, hb⟩
          have hih0 : ih = 0 := by
            cases ih with
            | zero => rfl
            | succ i => exact absurd ha (readInput_ne_leftEnd_succ x i)
          have hh0 : h0 = -1 := by
            by_contra hne
            exact hnot_bound h0 (by omega) h0le hb
          omega
        let ih' : ℕ := if ih = 0 then 0 else ih - 1
        let h0' : ℤ := if h0 = -1 then -1 else h0 - 1
        have ha_iff : (DetTM.readInput x ih = .leftEnd) ↔ ih = 0 := by
          cases ih with
          | zero => simp [DetTM.readInput]
          | succ i => simp [readInput_ne_leftEnd_succ x i]
        have hb_iff : (tableTape L optB h0 = .bound) ↔ h0 = -1 := by
          constructor
          · intro hb; by_contra hne; exact hnot_bound h0 (by omega) h0le hb
          · intro heq; rw [heq, tableTape_neg1]
        have hst : U.step x (.running .rewindLoad ih (vec5 h0 0 0 0 0)
            (vec5 (tableTape L optB) t1 t2 t3 t4) hw2 tw2) =
            .running .rewindLoad ih' (vec5 h0' 0 0 0 0)
              (vec5 (tableTape L optB) t1 t2 t3 t4) hw2 tw2 := by
          rw [MultiTM.step_vec5 (hδ := by
            dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hnotboth, ↓reduceIte]; rfl)]
          simp only [DetTM.moveWork, update_self_eq]
          congr 1
          · by_cases h1 : ih = 0 <;> (simp only [ha_iff]; simp [h1, ih', DetTM.moveInput])
          · apply vec5_eq _ rfl rfl rfl rfl
            by_cases h2 : h0 = -1 <;> (simp only [hb_iff]; simp [h2, h0'])
        rcases ihs ih' h0' (by dsimp only [h0']; split_ifs <;> omega)
            (by dsimp only [h0']; split_ifs <;> omega)
            (by dsimp only [ih', h0']; split_ifs <;> omega) with ⟨hrun, hsp⟩
        constructor
        · change U.runFrom x (U.step x _) steps = _
          rw [hst]; exact hrun
        · intro m hm
          cases m with
          | zero =>
              exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega), rfl⟩
          | succ m =>
              change (U.runFrom x (U.step x _) m).virtSpaceAt ≤ L.length + 1 ∧
                (U.runFrom x (U.step x _) m).h2 = hw2
              rw [hst]; exact hsp m (by omega)
  have hrew_fin : U.step x (.running .rewindLoad 0 (vec5 (-1) 0 0 0 0)
      (vec5 (tableTape L optB) t1 t2 t3 t4) hw2 tw2) =
      .running (if bounded then .cntInc else .simStart) 0 (vec5 0 0 0 0 0)
        (vec5 (tableTape L optB) t1 t2 t3 t4) hw2 tw2 := by
    rw [MultiTM.step_vec5 (hδ := by
      dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [tableTape_neg1, DetTM.readInput, and_self, ↓reduceIte]; rfl)]
    simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq (tableTape_neg1 L optB)]
    congr 1
  rcases hrew (2 * L.length + 2) (2 * L.length + 2) (L.length : ℤ)
      (by omega) (le_refl _) (by omega) with ⟨hr_rew, hsp_rew⟩
  let s1 := 1 + 2 * L.length
  let s2 := s1 + 1
  let s3 := s2 + 1
  let s4 := s3 + (2 * L.length + 2)
  let s_tot := s4 + 1
  have h1 : U.runFrom x (.running .loadStepIn 0 (vec5 0 0 0 0 0)
      (vec5 (tableTape [] optB) t1 t2 t3 t4) hw2 tw2) s1 =
      .running .loadBit0 (2 * L.length + 1) (vec5 (L.length : ℤ) 0 0 0 0)
        (vec5 (tableTape L optB) t1 t2 t3 t4) hw2 tw2 := by
    dsimp only [s1]; rw [MultiTM.runFrom_add, MultiTM.runFrom_one, hst0]; exact hr_load
  have h2 : U.runFrom x (.running .loadStepIn 0 (vec5 0 0 0 0 0)
      (vec5 (tableTape [] optB) t1 t2 t3 t4) hw2 tw2) s2 =
      .running (.loadBit1 false) (2 * L.length + 2) (vec5 (L.length : ℤ) 0 0 0 0)
        (vec5 (tableTape L optB) t1 t2 t3 t4) hw2 tw2 := by
    dsimp only [s2]; rw [MultiTM.runFrom_add, h1, MultiTM.runFrom_one, hdel1]
  have h3 : U.runFrom x (.running .loadStepIn 0 (vec5 0 0 0 0 0)
      (vec5 (tableTape [] optB) t1 t2 t3 t4) hw2 tw2) s3 =
      .running .rewindLoad (2 * L.length + 2) (vec5 (L.length : ℤ) 0 0 0 0)
        (vec5 (tableTape L optB) t1 t2 t3 t4) hw2 tw2 := by
    dsimp only [s3]; rw [MultiTM.runFrom_add, h2, MultiTM.runFrom_one, hdel2]
  have h4 : U.runFrom x (.running .loadStepIn 0 (vec5 0 0 0 0 0)
      (vec5 (tableTape [] optB) t1 t2 t3 t4) hw2 tw2) s4 =
      .running .rewindLoad 0 (vec5 (-1) 0 0 0 0)
        (vec5 (tableTape L optB) t1 t2 t3 t4) hw2 tw2 := by
    dsimp only [s4]; rw [MultiTM.runFrom_add, h3]; exact hr_rew
  refine ⟨s_tot, by dsimp only [s_tot, s4, s3, s2, s1]; omega, ?_, ?_⟩
  · dsimp only [s_tot]; rw [MultiTM.runFrom_add, h4, MultiTM.runFrom_one, hrew_fin]
  · intro m hm
    by_cases hm0 : m = 0
    · subst hm0
      exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega), rfl⟩
    · by_cases hm1 : m ≤ s1
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m by omega)
        rw [MultiTM.runFrom_add, MultiTM.runFrom_one, hst0]
        exact hsp_load r (by dsimp only [s1] at hm1; omega)
      · by_cases hm2 : m ≤ s2
        · have hmeq : m = s2 := by dsimp only [s2] at hm2 ⊢; omega
          subst hmeq; rw [h2]
          exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega), rfl⟩
        · by_cases hm3 : m ≤ s3
          · have hmeq : m = s3 := by dsimp only [s3] at hm3 ⊢; omega
            subst hmeq; rw [h3]
            exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega), rfl⟩
          · by_cases hm4 : m ≤ s4
            · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show s3 ≤ m by omega)
              rw [MultiTM.runFrom_add, h3]
              exact hsp_rew r (by dsimp only [s4] at hm4; omega)
            · have hmeq : m = s_tot := by dsimp only [s_tot] at hm ⊢; omega
              subst hmeq; rw [show s_tot = s4 + 1 from rfl, MultiTM.runFrom_add, h4,
                MultiTM.runFrom_one, hrew_fin]
              exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega), rfl⟩

/-! ### Shared Single-Step Table-Lookup & Execution Lemmas for `univMulti` -/

private lemma list_getLast?_some_of_append {α : Type} {a b : List α} {x : α}
    (hb : b.getLast? = some x) : (a ++ b).getLast? = some x := by
  cases b with
  | nil => simp at hb
  | cons y tl =>
      rw [List.getLast?_append_of_ne_nil a (List.cons_ne_nil y tl)]
      exact hb

private lemma encodeAction_getLast? {Q : ℕ} (act : Action Q) :
    (encodeAction act).getLast? = some .sep := by
  cases act with
  | halt out => dsimp only [encodeAction]; cases out <;> rfl
  | step q' inDir nw1 d1 nw2 d2 =>
      unfold encodeAction
      exact list_getLast?_some_of_append (b := [MSym.sep]) rfl

private lemma encodeStateRow_getLast? (M : DetTM) (q : Fin M.numStates) :
    (encodeStateRow M q).getLast? = some .sep := by
  unfold encodeStateRow
  have h63 : List.finRange 64 = (List.finRange 64).take 63 ++ [⟨63, by omega⟩] := by
    have h := finRange_split (⟨63, by omega⟩ : Fin 64)
    have hdrop : (List.finRange 64).drop 64 = [] := by simp
    simpa [hdrop] using h
  rw [h63, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact list_getLast?_some_of_append (encodeAction_getLast? _)

-- Scan a `.sep`-terminated segment of `L` with `.count .sep = rem.val + 1` in `skipStateScan`.
private lemma univ_skipStateScan_seg (bounded : Bool) (M : DetTM) (x : List Bool) (optB : Option ℕ)
    (idx : Fin 64) (ih : ℕ) (h1 h2 h3 h4 : ℤ) (t1 t2 t3 t4 : ℤ → MSym)
    (hw2 : ℤ) (tw2 : ℤ → WorkSym) (S : ℕ)
    (hL_S : (encodeTable M).length ≤ S) (h1S : h1.natAbs ≤ S) (h2S : h2.natAbs ≤ S)
    (h3S : h3.natAbs ≤ S) (h4S : h4.natAbs ≤ S) :
    ∀ (seg A B : List MSym) (rem : Fin 64),
      encodeTable M = A ++ seg ++ B →
      seg.count .sep = rem.val + 1 →
      seg.getLast? = some .sep →
      (univMulti bounded).runFrom x (.running (.skipStateScan idx rem) ih
        (vec5 (A.length : ℤ) h1 h2 h3 h4)
        (vec5 (tableTape (encodeTable M) optB) t1 t2 t3 t4) hw2 tw2) seg.length =
        .running (.skipStateCheck idx) ih (vec5 ((A.length + seg.length : ℕ) : ℤ) h1 h2 h3 h4)
          (vec5 (tableTape (encodeTable M) optB) t1 t2 t3 t4) hw2 tw2 ∧
      ∀ m ≤ seg.length,
        let cfg := (univMulti bounded).runFrom x (.running (.skipStateScan idx rem) ih
          (vec5 (A.length : ℤ) h1 h2 h3 h4)
          (vec5 (tableTape (encodeTable M) optB) t1 t2 t3 t4) hw2 tw2) m
        cfg.virtSpaceAt ≤ S ∧ cfg.h2 = hw2 := by
  intro seg
  induction seg with
  | nil => intro A B rem _ hcnt _; simp at hcnt
  | cons s tl iht =>
      intro A B rem hEq hcnt hlast
      have hlen : (encodeTable M).length = A.length + (tl.length + 1) + B.length := by
        rw [hEq]; simp; omega
      have hAl : A.length < (encodeTable M).length := by omega
      have hs_eq : (encodeTable M)[A.length]'hAl = s := by
        have h1 : (A ++ (s :: tl) ++ B)[A.length]'(by rw [← hEq]; exact hAl) = s := by
          rw [List.getElem_append_left (by simp), List.getElem_append_right (le_refl _)]; simp
        simp only [hEq]; exact h1
      have ht0 : tableTape (encodeTable M) optB (A.length : ℤ) = s := by
        rw [tableTape_at hAl, hs_eq]
      have hs_val : s = .zero ∨ s = .one ∨ s = .sep :=
        encodeTable_valid M s (by rw [← hs_eq]; exact List.getElem_mem hAl)
      have hEq' : encodeTable M = (A ++ [s]) ++ tl ++ B := by
        rw [hEq]; simp [List.append_assoc]
      have hA1 : (A ++ [s]).length = A.length + 1 := by simp
      by_cases hs_sep : s = .sep
      · subst hs_sep
        by_cases hrem0 : rem.val = 0
        · have htl_cnt : tl.count .sep = 0 := by simp at hcnt; omega
          have htl_nil : tl = [] := by
            cases tl with
            | nil => rfl
            | cons y tl' =>
                have hmem : MSym.sep ∈ (y :: tl') := by
                  have hl : (y :: tl').getLast? = some .sep := by simpa using hlast
                  exact List.mem_of_getLast? hl
                have hpos : 0 < (y :: tl').count .sep := List.count_pos_iff.mpr hmem
                omega
          subst htl_nil
          have hst : (univMulti bounded).step x (.running (.skipStateScan idx rem) ih
              (vec5 (A.length : ℤ) h1 h2 h3 h4)
              (vec5 (tableTape (encodeTable M) optB) t1 t2 t3 t4) hw2 tw2) =
              .running (.skipStateCheck idx) ih (vec5 ((A.length + 1 : ℕ) : ℤ) h1 h2 h3 h4)
                (vec5 (tableTape (encodeTable M) optB) t1 t2 t3 t4) hw2 tw2 := by
            rw [MultiTM.step_vec5 (hδ := by
              dsimp only [univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [ht0, hrem0, ↓reduceIte]; rfl)]
            simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq ht0]
            congr 1
          constructor
          · rw [List.length_singleton, MultiTM.runFrom_one]; exact hst
          · intro m hm
            cases m with
            | zero =>
                exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) h1S h2S h3S h4S, rfl⟩
            | succ m =>
                have hm0 : m = 0 := by simp at hm; omega
                subst hm0; rw [MultiTM.runFrom_one, hst]
                exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) h1S h2S h3S h4S, rfl⟩
        · have htl_cnt : tl.count .sep = (rem.val - 1) + 1 := by simp at hcnt; omega
          have htl_ne : tl ≠ [] := by intro h; rw [h] at htl_cnt; simp at htl_cnt
          have htl_last : tl.getLast? = some .sep := by
            cases tl with
            | nil => exact absurd rfl htl_ne
            | cons y tl' => simpa using hlast
          have hst : (univMulti bounded).step x (.running (.skipStateScan idx rem) ih
              (vec5 (A.length : ℤ) h1 h2 h3 h4)
              (vec5 (tableTape (encodeTable M) optB) t1 t2 t3 t4) hw2 tw2) =
              .running (.skipStateScan idx ⟨rem.val - 1, by omega⟩) ih
                (vec5 ((A.length + 1 : ℕ) : ℤ) h1 h2 h3 h4)
                (vec5 (tableTape (encodeTable M) optB) t1 t2 t3 t4) hw2 tw2 := by
            rw [MultiTM.step_vec5 (hδ := by
              dsimp only [univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [ht0, hrem0, ↓reduceIte]; rfl)]
            simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq ht0]
            congr 1
          rcases iht (A ++ [.sep]) B ⟨rem.val - 1, by omega⟩ hEq' htl_cnt htl_last with ⟨hr, hsp⟩
          rw [hA1] at hr hsp
          constructor
          · change (univMulti bounded).runFrom x ((univMulti bounded).step x _) tl.length = _
            rw [hst, hr]
            congr 1; funext j; fin_cases j <;> simp [vec5]; omega
          · intro m hm
            cases m with
            | zero =>
                exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) h1S h2S h3S h4S, rfl⟩
            | succ m =>
                change ((univMulti bounded).runFrom x ((univMulti bounded).step x _) m).virtSpaceAt ≤ S ∧
                  ((univMulti bounded).runFrom x ((univMulti bounded).step x _) m).h2 = hw2
                rw [hst]; exact hsp m (by simp at hm; omega)
      · have htl_cnt : tl.count .sep = rem.val + 1 := by
          rw [List.count_cons] at hcnt; simp [hs_sep] at hcnt; exact hcnt
        have htl_ne : tl ≠ [] := by intro h; rw [h] at htl_cnt; simp at htl_cnt
        have htl_last : tl.getLast? = some .sep := by
          cases tl with
          | nil => exact absurd rfl htl_ne
          | cons y tl' => simpa using hlast
        have hst : (univMulti bounded).step x (.running (.skipStateScan idx rem) ih
            (vec5 (A.length : ℤ) h1 h2 h3 h4)
            (vec5 (tableTape (encodeTable M) optB) t1 t2 t3 t4) hw2 tw2) =
            .running (.skipStateScan idx rem) ih (vec5 ((A.length + 1 : ℕ) : ℤ) h1 h2 h3 h4)
              (vec5 (tableTape (encodeTable M) optB) t1 t2 t3 t4) hw2 tw2 := by
          rcases hs_val with rfl | rfl | rfl
          · rw [MultiTM.step_vec5 (hδ := by
              dsimp only [univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [ht0]; rfl)]
            simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq ht0]
            congr 1
          · rw [MultiTM.step_vec5 (hδ := by
              dsimp only [univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [ht0]; rfl)]
            simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq ht0]
            congr 1
          · exact absurd rfl hs_sep
        rcases iht (A ++ [s]) B rem hEq' htl_cnt htl_last with ⟨hr, hsp⟩
        rw [hA1] at hr hsp
        constructor
        · change (univMulti bounded).runFrom x ((univMulti bounded).step x _) tl.length = _
          rw [hst, hr]
          congr 1; funext j; fin_cases j <;> simp [vec5]; omega
        · intro m hm
          cases m with
          | zero =>
              exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) h1S h2S h3S h4S, rfl⟩
          | succ m =>
              change ((univMulti bounded).runFrom x ((univMulti bounded).step x _) m).virtSpaceAt ≤ S ∧
                ((univMulti bounded).runFrom x ((univMulti bounded).step x _) m).h2 = hw2
              rw [hst]; exact hsp m (by simp at hm; omega)

-- Scan a `.sep`-terminated (or empty) segment of `L` with `.count .sep = rem.val` in `skipIdx`.
private lemma univ_skipIdx_seg (bounded : Bool) (M : DetTM) (x : List Bool) (optB : Option ℕ)
    (ih : ℕ) (h1 h2 h3 h4 : ℤ) (t1 t2 t3 t4 : ℤ → MSym)
    (hw2 : ℤ) (tw2 : ℤ → WorkSym) (S : ℕ)
    (hL_S : (encodeTable M).length ≤ S) (h1S : h1.natAbs ≤ S) (h2S : h2.natAbs ≤ S)
    (h3S : h3.natAbs ≤ S) (h4S : h4.natAbs ≤ S) :
    ∀ (seg A B : List MSym) (rem : Fin 64),
      encodeTable M = A ++ seg ++ B →
      seg.count .sep = rem.val →
      (seg = [] ∨ seg.getLast? = some .sep) →
      (univMulti bounded).runFrom x (.running (.skipIdx rem) ih
        (vec5 (A.length : ℤ) h1 h2 h3 h4)
        (vec5 (tableTape (encodeTable M) optB) t1 t2 t3 t4) hw2 tw2) (seg.length + 1) =
        .running .readTag ih (vec5 ((A.length + seg.length : ℕ) : ℤ) h1 h2 h3 h4)
          (vec5 (tableTape (encodeTable M) optB) t1 t2 t3 t4) hw2 tw2 ∧
      ∀ m ≤ seg.length + 1,
        let cfg := (univMulti bounded).runFrom x (.running (.skipIdx rem) ih
          (vec5 (A.length : ℤ) h1 h2 h3 h4)
          (vec5 (tableTape (encodeTable M) optB) t1 t2 t3 t4) hw2 tw2) m
        cfg.virtSpaceAt ≤ S ∧ cfg.h2 = hw2 := by
  intro seg
  induction seg with
  | nil =>
      intro A B rem hEq hcnt _
      have hlen : (encodeTable M).length = A.length + B.length := by rw [hEq]; simp
      have hrem0 : rem.val = 0 := by simp at hcnt; omega
      have hst : (univMulti bounded).step x (.running (.skipIdx rem) ih
          (vec5 (A.length : ℤ) h1 h2 h3 h4)
          (vec5 (tableTape (encodeTable M) optB) t1 t2 t3 t4) hw2 tw2) =
          .running .readTag ih (vec5 (A.length : ℤ) h1 h2 h3 h4)
            (vec5 (tableTape (encodeTable M) optB) t1 t2 t3 t4) hw2 tw2 := by
        rw [MultiTM.step_vec5 (hδ := by
          dsimp only [univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hrem0, ↓reduceIte]; rfl)]
        simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq]
      constructor
      · simp only [List.length_nil, Nat.zero_add, Nat.add_zero, MultiTM.runFrom_one]; exact hst
      · intro m hm
        cases m with
        | zero => exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) h1S h2S h3S h4S, rfl⟩
        | succ m =>
            have hm0 : m = 0 := by simp at hm; omega
            subst hm0; rw [MultiTM.runFrom_one, hst]
            exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) h1S h2S h3S h4S, rfl⟩
  | cons s tl iht =>
      intro A B rem hEq hcnt hlast
      have hlast' : (s :: tl).getLast? = some .sep := by
        rcases hlast with h | h
        · simp at h
        · exact h
      have hrem_pos : rem.val ≠ 0 := by
        have hmem : MSym.sep ∈ (s :: tl) := List.mem_of_getLast? hlast'
        have hpos : 0 < (s :: tl).count .sep := List.count_pos_iff.mpr hmem
        omega
      have hlen : (encodeTable M).length = A.length + (tl.length + 1) + B.length := by
        rw [hEq]; simp; omega
      have hAl : A.length < (encodeTable M).length := by omega
      have hs_eq : (encodeTable M)[A.length]'hAl = s := by
        have h1 : (A ++ (s :: tl) ++ B)[A.length]'(by rw [← hEq]; exact hAl) = s := by
          rw [List.getElem_append_left (by simp), List.getElem_append_right (le_refl _)]; simp
        simp only [hEq]; exact h1
      have ht0 : tableTape (encodeTable M) optB (A.length : ℤ) = s := by
        rw [tableTape_at hAl, hs_eq]
      have hs_val : s = .zero ∨ s = .one ∨ s = .sep :=
        encodeTable_valid M s (by rw [← hs_eq]; exact List.getElem_mem hAl)
      have hEq' : encodeTable M = (A ++ [s]) ++ tl ++ B := by
        rw [hEq]; simp [List.append_assoc]
      have hA1 : (A ++ [s]).length = A.length + 1 := by simp
      have htl_last : tl = [] ∨ tl.getLast? = some .sep := by
        cases tl with
        | nil => exact Or.inl rfl
        | cons y tl' => exact Or.inr (by simpa using hlast')
      by_cases hs_sep : s = .sep
      · subst hs_sep
        have htl_cnt : tl.count .sep = rem.val - 1 := by simp at hcnt; omega
        have hst : (univMulti bounded).step x (.running (.skipIdx rem) ih
            (vec5 (A.length : ℤ) h1 h2 h3 h4)
            (vec5 (tableTape (encodeTable M) optB) t1 t2 t3 t4) hw2 tw2) =
            .running (.skipIdx ⟨rem.val - 1, by omega⟩) ih
              (vec5 ((A.length + 1 : ℕ) : ℤ) h1 h2 h3 h4)
              (vec5 (tableTape (encodeTable M) optB) t1 t2 t3 t4) hw2 tw2 := by
          rw [MultiTM.step_vec5 (hδ := by
            dsimp only [univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hrem_pos, ↓reduceIte, ht0]; rfl)]
          simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq ht0]
          congr 1
        rcases iht (A ++ [.sep]) B ⟨rem.val - 1, by omega⟩ hEq' htl_cnt htl_last with ⟨hr, hsp⟩
        rw [hA1] at hr hsp
        constructor
        · change (univMulti bounded).runFrom x ((univMulti bounded).step x _) (tl.length + 1) = _
          rw [hst, hr]
          congr 1; funext j; fin_cases j <;> simp [vec5]; omega
        · intro m hm
          cases m with
          | zero => exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) h1S h2S h3S h4S, rfl⟩
          | succ m =>
              change ((univMulti bounded).runFrom x ((univMulti bounded).step x _) m).virtSpaceAt ≤ S ∧
                ((univMulti bounded).runFrom x ((univMulti bounded).step x _) m).h2 = hw2
              rw [hst]; exact hsp m (by simp at hm; omega)
      · have htl_cnt : tl.count .sep = rem.val := by
          rw [List.count_cons] at hcnt; simp [hs_sep] at hcnt; exact hcnt
        have hst : (univMulti bounded).step x (.running (.skipIdx rem) ih
            (vec5 (A.length : ℤ) h1 h2 h3 h4)
            (vec5 (tableTape (encodeTable M) optB) t1 t2 t3 t4) hw2 tw2) =
            .running (.skipIdx rem) ih (vec5 ((A.length + 1 : ℕ) : ℤ) h1 h2 h3 h4)
              (vec5 (tableTape (encodeTable M) optB) t1 t2 t3 t4) hw2 tw2 := by
          rcases hs_val with rfl | rfl | rfl
          · rw [MultiTM.step_vec5 (hδ := by
              dsimp only [univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hrem_pos, ↓reduceIte, ht0]; rfl)]
            simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq ht0]
            congr 1
          · rw [MultiTM.step_vec5 (hδ := by
              dsimp only [univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hrem_pos, ↓reduceIte, ht0]; rfl)]
            simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq ht0]
            congr 1
          · exact absurd rfl hs_sep
        rcases iht (A ++ [s]) B rem hEq' htl_cnt htl_last with ⟨hr, hsp⟩
        rw [hA1] at hr hsp
        constructor
        · change (univMulti bounded).runFrom x ((univMulti bounded).step x _) (tl.length + 1) = _
          rw [hst, hr]
          congr 1; funext j; fin_cases j <;> simp [vec5]; omega
        · intro m hm
          cases m with
          | zero => exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) h1S h2S h3S h4S, rfl⟩
          | succ m =>
              change ((univMulti bounded).runFrom x ((univMulti bounded).step x _) m).virtSpaceAt ≤ S ∧
                ((univMulti bounded).runFrom x ((univMulti bounded).step x _) m).h2 = hw2
              rw [hst]; exact hsp m (by simp at hm; omega)

-- Full lookup from `.simStart` to `.readTag` positioned at `encodeAction (M.δ q a w1 w2)`.
private lemma univ_lookup_spec (bounded : Bool) (M : DetTM) (x : List Bool) (optB : Option ℕ)
    (q : Fin M.numStates) (ih : ℕ) (h1 h2 h4 : ℤ)
    (t1 t2 : ℤ → WorkSym) (t4 : ℤ → MSym) (hw2 : ℤ) (tw2 : ℤ → WorkSym) (S : ℕ)
    (hB_L : boundCompat optB (encodeTable M).length)
    (hB_1 : boundCompat optB h1.natAbs) (hB_2 : boundCompat optB h2.natAbs)
    (hL_S : (encodeTable M).length ≤ S) (h1S : h1.natAbs ≤ S) (h2S : h2.natAbs ≤ S)
    (h4S : h4.natAbs ≤ S) :
    let U := univMulti bounded
    let L := encodeTable M
    let act := M.δ q (DetTM.readInput x ih) (t1 h1) (t2 h2)
    ∃ pre suf : List MSym,
      L = pre ++ encodeAction act ++ suf ∧
      ∃ s ≤ 2 * L.length + 4,
        U.runFrom x (.running .simStart ih (vec5 0 h1 h2 0 h4)
          (vec5 (tableTape L optB) (simWorkTape t1 optB) (simWorkTape t2 optB)
            (stateTape q.val optB) t4) hw2 tw2) s =
          .running .readTag ih (vec5 (pre.length : ℤ) h1 h2 (q.val : ℤ) h4)
            (vec5 (tableTape L optB) (simWorkTape t1 optB) (simWorkTape t2 optB)
              (stateTape q.val optB) t4) hw2 tw2 ∧
        ∀ m ≤ s,
          let cfg := U.runFrom x (.running .simStart ih (vec5 0 h1 h2 0 h4)
            (vec5 (tableTape L optB) (simWorkTape t1 optB) (simWorkTape t2 optB)
              (stateTape q.val optB) t4) hw2 tw2) m
          cfg.virtSpaceAt ≤ S ∧ cfg.h2 = hw2 := by
  dsimp only
  let U := univMulti bounded
  let L := encodeTable M
  let a := DetTM.readInput x ih
  let idx := entryIdx a (t1 h1) (t2 h2)
  let T0 := tableTape L optB
  let T1 := simWorkTape t1 optB
  let T2 := simWorkTape t2 optB
  let T3 := stateTape q.val optB
  change ∃ pre suf : List MSym,
    L = pre ++ encodeAction (M.δ q a (t1 h1) (t2 h2)) ++ suf ∧
    ∃ s ≤ 2 * L.length + 4,
      U.runFrom x (.running .simStart ih (vec5 0 h1 h2 0 h4) (vec5 T0 T1 T2 T3 t4) hw2 tw2) s =
        .running .readTag ih (vec5 (pre.length : ℤ) h1 h2 (q.val : ℤ) h4)
          (vec5 T0 T1 T2 T3 t4) hw2 tw2 ∧
      ∀ m ≤ s,
        let cfg := U.runFrom x (.running .simStart ih (vec5 0 h1 h2 0 h4)
          (vec5 T0 T1 T2 T3 t4) hw2 tw2) m
        cfg.virtSpaceAt ≤ S ∧ cfg.h2 = hw2
  have hQ_le_L : M.numStates ≤ L.length := encodeTable_length_ge_states M
  have hq_le_L : q.val ≤ L.length := by have := q.isLt; omega
  have hL_S' : L.length ≤ S := hL_S
  have hB_q : boundCompat optB q.val := by
    cases optB with | none => trivial | some B => dsimp only [boundCompat, L] at hB_L hq_le_L ⊢; omega
  -- Step 1: `.simStart` -> `.skipStateCheck idx`
  have hst0 : U.step x (.running .simStart ih (vec5 0 h1 h2 0 h4) (vec5 T0 T1 T2 T3 t4) hw2 tw2) =
      .running (.skipStateCheck idx) ih (vec5 0 h1 h2 0 h4) (vec5 T0 T1 T2 T3 t4) hw2 tw2 := by
    have h1r : T1 h1 = workToMSym (t1 h1) := simWorkTape_at hB_1
    have h2r : T2 h2 = workToMSym (t2 h2) := simWorkTape_at hB_2
    rw [MultiTM.step_vec5 (hδ := by
      dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
      simp only [h1r, h2r, msymToWork?_workToMSym]; rfl)]
    simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq h1r, update_of_eq h2r]
    rfl
  -- Phase A: loop `r` from `0` to `q.val` skipping `r` state rows.
  let prefStates : ℕ → List MSym := fun r =>
    ((List.finRange M.numStates).take r).flatMap (encodeStateRow M)
  have hrows : ∀ r ≤ q.val,
      ∃ s ≤ (prefStates r).length + r,
        U.runFrom x (.running (.skipStateCheck idx) ih (vec5 0 h1 h2 0 h4)
          (vec5 T0 T1 T2 T3 t4) hw2 tw2) s =
          .running (.skipStateCheck idx) ih (vec5 ((prefStates r).length : ℤ) h1 h2 (r : ℤ) h4)
            (vec5 T0 T1 T2 T3 t4) hw2 tw2 ∧
        ∀ m ≤ s,
          let cfg := U.runFrom x (.running (.skipStateCheck idx) ih (vec5 0 h1 h2 0 h4)
            (vec5 T0 T1 T2 T3 t4) hw2 tw2) m
          cfg.virtSpaceAt ≤ S ∧ cfg.h2 = hw2 := by
    intro r
    induction r with
    | zero =>
        intro _
        refine ⟨0, Nat.zero_le _, rfl, fun m hm => ?_⟩
        have hm0 : m = 0 := by omega
        subst hm0
        exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) h1S h2S (by omega) h4S, rfl⟩
    | succ r ihr =>
        intro hr
        rcases ihr (by omega) with ⟨sr, hsr, hrun_r, hsp_r⟩
        have hr_lt : r < M.numStates := by have := q.isLt; omega
        let rf : Fin M.numStates := ⟨r, hr_lt⟩
        have htake_succ : (List.finRange M.numStates).take (r + 1) =
            (List.finRange M.numStates).take r ++ [rf] := by
          have hlen : (List.finRange M.numStates).length = M.numStates := List.length_finRange
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
          simp [rf]
        have hpref_succ : prefStates (r + 1) = prefStates r ++ encodeStateRow M rf := by
          dsimp only [prefStates]; rw [htake_succ, List.flatMap_append]; simp
        have hL_split : L = prefStates r ++ encodeStateRow M rf ++
            ((List.finRange M.numStates).drop (r + 1)).flatMap (encodeStateRow M) := by
          dsimp only [L, encodeTable, prefStates]
          conv_lhs => rw [finRange_split rf]
          simp [rf, List.flatMap_append, List.append_assoc]
        have hpref_le : (prefStates r).length ≤ L.length := by
          have := congrArg List.length hL_split; simp at this; omega
        have ht3_r : T3 (r : ℤ) = .one := stateTape_lt (by omega)
        have hstep_chk : U.step x (.running (.skipStateCheck idx) ih
            (vec5 ((prefStates r).length : ℤ) h1 h2 (r : ℤ) h4)
            (vec5 T0 T1 T2 T3 t4) hw2 tw2) =
            .running (.skipStateScan idx ⟨63, by omega⟩) ih
              (vec5 ((prefStates r).length : ℤ) h1 h2 ((r + 1 : ℕ) : ℤ) h4)
              (vec5 T0 T1 T2 T3 t4) hw2 tw2 := by
          rw [MultiTM.step_vec5 (hδ := by
            dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [ht3_r]; rfl)]
          simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq ht3_r]
          congr 1
        rcases univ_skipStateScan_seg bounded M x optB idx ih h1 h2 ((r + 1 : ℕ) : ℤ) h4
            T1 T2 T3 t4 hw2 tw2 S hL_S h1S h2S (by omega) h4S
            (encodeStateRow M rf) (prefStates r)
            (((List.finRange M.numStates).drop (r + 1)).flatMap (encodeStateRow M))
            ⟨63, by omega⟩ hL_split (encodeStateRow_count_sep M rf)
            (encodeStateRow_getLast? M rf) with ⟨hscan, hsp_scan⟩
        have hlen_succ : (prefStates (r + 1)).length = (prefStates r).length + (encodeStateRow M rf).length := by
          rw [hpref_succ, List.length_append]
        refine ⟨sr + 1 + (encodeStateRow M rf).length, by omega, ?_, ?_⟩
        · rw [MultiTM.runFrom_add, MultiTM.runFrom_add, hrun_r, MultiTM.runFrom_one, hstep_chk, hscan, hlen_succ]
        · intro m hm
          by_cases hm1 : m ≤ sr
          · exact hsp_r m hm1
          · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show sr ≤ m by omega)
            rw [MultiTM.runFrom_add, hrun_r]
            cases d with
            | zero =>
                exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) h1S h2S (by omega) h4S, rfl⟩
            | succ d =>
                change (U.runFrom x (U.step x _) d).virtSpaceAt ≤ S ∧ (U.runFrom x (U.step x _) d).h2 = hw2
                rw [hstep_chk]; exact hsp_scan d (by omega)
  rcases hrows q.val (le_refl _) with ⟨sA, hsA, hrunA, hspA⟩
  -- Phase B: `.skipStateCheck idx` sees `.blank` on T3 at `q.val` -> `.skipIdx idx`, then scans `preRow`.
  let rowFn : Fin 64 → List MSym := fun j =>
    let (a', w1', w2') := idxToTriple j
    encodeAction (M.δ q a' w1' w2')
  let preRow := ((List.finRange 64).take idx.val).flatMap rowFn
  let sufRow := ((List.finRange 64).drop (idx.val + 1)).flatMap rowFn
  let sufStates := ((List.finRange M.numStates).drop (q.val + 1)).flatMap (encodeStateRow M)
  have hL_full : L = prefStates q.val ++ preRow ++ encodeAction (M.δ q a (t1 h1) (t2 h2)) ++ (sufRow ++ sufStates) := by
    have htab : L = prefStates q.val ++ encodeStateRow M q ++ sufStates := by
      dsimp only [L, encodeTable, prefStates, sufStates]
      conv_lhs => rw [finRange_split q]
      simp [List.flatMap_append, List.append_assoc]
    have hrow : encodeStateRow M q = preRow ++ encodeAction (M.δ q a (t1 h1) (t2 h2)) ++ sufRow := by
      change (List.finRange 64).flatMap rowFn = _
      conv_lhs => rw [finRange_split idx]
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.append_assoc, preRow, sufRow]
      have hme : rowFn idx = encodeAction (M.δ q a (t1 h1) (t2 h2)) := by
        dsimp only [rowFn, idx]; rw [idxToTriple_entryIdx]
      rw [hme]
    rw [htab, hrow]; simp [List.append_assoc]
  have hL_row_split : L = prefStates q.val ++ preRow ++ (encodeAction (M.δ q a (t1 h1) (t2 h2)) ++ (sufRow ++ sufStates)) := by
    rw [hL_full]; simp [List.append_assoc]
  have hpre_le : (prefStates q.val).length + preRow.length ≤ L.length := by
    have := congrArg List.length hL_row_split; simp at this; omega
  have hpreRow_cnt : preRow.count .sep = idx.val := by
    dsimp only [preRow]
    rw [list_count_flatMap]
    have hm : (((List.finRange 64).take idx.val).map fun j => (rowFn j).count .sep) =
        ((List.finRange 64).take idx.val).map (fun _ => 1) := by
      apply List.map_congr_left; intro j _; exact encodeAction_count_sep _
    rw [hm, list_sum_map_const, List.length_take, List.length_finRange,
      Nat.min_eq_left (Nat.le_of_lt idx.isLt)]
    ring
  have hpreRow_last : preRow = [] ∨ preRow.getLast? = some .sep := by
    cases hidx : idx.val with
    | zero => exact Or.inl (by simp [preRow, hidx])
    | succ m =>
        right
        have hm_lt : m < 64 := by have := idx.isLt; omega
        have htake : (List.finRange 64).take (m + 1) = (List.finRange 64).take m ++ [⟨m, hm_lt⟩] := by
          have hlen : (List.finRange 64).length = 64 := List.length_finRange
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; simp
        dsimp only [preRow]; rw [hidx, htake, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        exact list_getLast?_some_of_append (encodeAction_getLast? _)
  have ht3_q : T3 (q.val : ℤ) = .blank := stateTape_eq hB_q
  have hstep_to_idx : U.step x (.running (.skipStateCheck idx) ih
      (vec5 ((prefStates q.val).length : ℤ) h1 h2 (q.val : ℤ) h4)
      (vec5 T0 T1 T2 T3 t4) hw2 tw2) =
      .running (.skipIdx idx) ih (vec5 ((prefStates q.val).length : ℤ) h1 h2 (q.val : ℤ) h4)
        (vec5 T0 T1 T2 T3 t4) hw2 tw2 := by
    rw [MultiTM.step_vec5 (hδ := by
      dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [ht3_q]; rfl)]
    simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq ht3_q]
  rcases univ_skipIdx_seg bounded M x optB ih h1 h2 (q.val : ℤ) h4 T1 T2 T3 t4 hw2 tw2 S
      hL_S h1S h2S (by omega) h4S preRow (prefStates q.val)
      (encodeAction (M.δ q a (t1 h1) (t2 h2)) ++ (sufRow ++ sufStates)) idx
      hL_row_split hpreRow_cnt hpreRow_last with ⟨hscanB, hspB⟩
  refine ⟨prefStates q.val ++ preRow, sufRow ++ sufStates, hL_full,
    1 + sA + 1 + (preRow.length + 1), by omega, ?_, ?_⟩
  · rw [MultiTM.runFrom_add _ _ _ (1 + sA + 1) (preRow.length + 1),
      MultiTM.runFrom_add _ _ _ (1 + sA) 1,
      MultiTM.runFrom_add _ _ _ 1 sA]
    have h1s : U.runFrom x (.running .simStart ih (vec5 0 h1 h2 0 h4) (vec5 T0 T1 T2 T3 t4) hw2 tw2) 1 =
        .running (.skipStateCheck idx) ih (vec5 0 h1 h2 0 h4) (vec5 T0 T1 T2 T3 t4) hw2 tw2 := by
      rw [MultiTM.runFrom_one]; exact hst0
    rw [h1s, hrunA, MultiTM.runFrom_one, hstep_to_idx, hscanB, List.length_append]
  · intro m hm
    cases m with
    | zero => exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) h1S h2S (by omega) h4S, rfl⟩
    | succ m =>
        change (U.runFrom x (U.step x _) m).virtSpaceAt ≤ S ∧ (U.runFrom x (U.step x _) m).h2 = hw2
        rw [hst0]
        by_cases hm1 : m ≤ sA
        · exact hspA m hm1
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show sA ≤ m by omega)
          rw [MultiTM.runFrom_add, hrunA]
          cases d with
          | zero => exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) h1S h2S (by omega) h4S, rfl⟩
          | succ d =>
              change (U.runFrom x (U.step x _) d).virtSpaceAt ≤ S ∧ (U.runFrom x (U.step x _) d).h2 = hw2
              rw [hstep_to_idx]; exact hspB d (by omega)

-- Shared single-step simulation theorem for `univMulti bounded` starting at `.simStart`.
private lemma univ_sim_one_step (bounded : Bool) (M : DetTM) (x : List Bool) (optB : Option ℕ)
    (q : Fin M.numStates) (ih : ℕ) (h1 h2 h4 : ℤ)
    (t1 t2 : ℤ → WorkSym) (t4 : ℤ → MSym) (hw2 : ℤ) (tw2 : ℤ → WorkSym) (S : ℕ)
    (hB_L : boundCompat optB (encodeTable M).length)
    (hB_1 : boundCompat optB h1.natAbs) (hB_2 : boundCompat optB h2.natAbs)
    (hL_S : (encodeTable M).length + 1 ≤ S) (h1S : h1.natAbs ≤ S) (h2S : h2.natAbs ≤ S)
    (h4S : h4.natAbs ≤ S) :
    let U := univMulti bounded
    let L := encodeTable M
    match M.step x (.running q ih h1 t1 h2 t2) with
    | .halted out _ _ _ _ _ =>
        ∃ s ≤ 2 * L.length + 6,
          (U.runFrom x (.running .simStart ih (vec5 0 h1 h2 0 h4)
            (vec5 (tableTape L optB) (simWorkTape t1 optB) (simWorkTape t2 optB)
              (stateTape q.val optB) t4) hw2 tw2) s).output? =
            some (if bounded then !out else out) ∧
          ∀ m ≤ s,
            let cfg := U.runFrom x (.running .simStart ih (vec5 0 h1 h2 0 h4)
              (vec5 (tableTape L optB) (simWorkTape t1 optB) (simWorkTape t2 optB)
                (stateTape q.val optB) t4) hw2 tw2) m
            cfg.virtSpaceAt ≤ S ∧ cfg.h2 = hw2
    | .running q' ih' h1' t1' h2' t2' =>
        h1'.natAbs ≤ S → h2'.natAbs ≤ S →
        ∃ s ≤ 6 * L.length + 25,
          U.runFrom x (.running .simStart ih (vec5 0 h1 h2 0 h4)
            (vec5 (tableTape L optB) (simWorkTape t1 optB) (simWorkTape t2 optB)
              (stateTape q.val optB) t4) hw2 tw2) s =
            .running (if bounded then .cntInc else .simStart) ih' (vec5 0 h1' h2' 0 h4)
              (vec5 (tableTape L optB) (simWorkTape t1' optB) (simWorkTape t2' optB)
                (stateTape q'.val optB) t4) hw2 tw2 ∧
          ∀ m ≤ s,
            let cfg := U.runFrom x (.running .simStart ih (vec5 0 h1 h2 0 h4)
              (vec5 (tableTape L optB) (simWorkTape t1 optB) (simWorkTape t2 optB)
                (stateTape q.val optB) t4) hw2 tw2) m
            cfg.virtSpaceAt ≤ S ∧ cfg.h2 = hw2 := by
  dsimp only
  let U := univMulti bounded
  let L := encodeTable M
  let T0 := tableTape L optB
  let T1 := simWorkTape t1 optB
  let T2 := simWorkTape t2 optB
  let T3 := stateTape q.val optB
  have hL_S' : L.length + 1 ≤ S := hL_S
  have hQ_le_L : M.numStates ≤ L.length := encodeTable_length_ge_states M
  have hq_le_L : q.val ≤ L.length := by have := q.isLt; omega
  rcases univ_lookup_spec bounded M x optB q ih h1 h2 h4 t1 t2 t4 hw2 tw2 S
      hB_L hB_1 hB_2 (by omega) h1S h2S h4S with ⟨pre, suf, hL_eq, s_lk, hs_lk, hrun_lk, hsp_lk⟩
  have hL_eq' : L = pre ++ encodeAction (M.δ q (DetTM.readInput x ih) (t1 h1) (t2 h2)) ++ suf := hL_eq
  dsimp only [DetTM.step]
  cases hδ : M.δ q (DetTM.readInput x ih) (t1 h1) (t2 h2) with
  | halt out =>
      rw [hδ] at hL_eq'
      have hlen : L.length = pre.length + 3 + suf.length := by
        rw [hL_eq']; simp [encodeAction]; omega
      have h0 : T0 (pre.length : ℤ) = .zero := by
        dsimp only [T0]
        rw [tableTape_at (by omega : pre.length < L.length)]
        have hget : (pre ++ encodeAction (Action.halt (Q := M.numStates) out) ++ suf)[pre.length]'(by
            rw [← hL_eq']; omega) = .zero := by
          rw [List.getElem_append_left (by simp [encodeAction]), List.getElem_append_right (le_refl _)]
          simp [encodeAction]
        simp only [hL_eq']; exact hget
      have h1_sym : T0 ((pre.length + 1 : ℕ) : ℤ) = if out then .one else .zero := by
        dsimp only [T0]
        rw [tableTape_at (by omega : pre.length + 1 < L.length)]
        have hget : (pre ++ encodeAction (Action.halt (Q := M.numStates) out) ++ suf)[pre.length + 1]'(by
            rw [← hL_eq']; omega) = if out then .one else .zero := by
          rw [List.getElem_append_left (by simp [encodeAction]), List.getElem_append_right (by omega)]
          simp [encodeAction]
        simp only [hL_eq']; exact hget
      have hst1 : U.step x (.running .readTag ih (vec5 (pre.length : ℤ) h1 h2 (q.val : ℤ) h4)
          (vec5 T0 T1 T2 T3 t4) hw2 tw2) =
          .running .readHaltOut ih (vec5 ((pre.length + 1 : ℕ) : ℤ) h1 h2 (q.val : ℤ) h4)
            (vec5 T0 T1 T2 T3 t4) hw2 tw2 := by
        rw [MultiTM.step_vec5 (hδ := by
          dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [h0]; rfl)]
        simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq h0]
        congr 1
      have hst2 : (U.step x (.running .readHaltOut ih (vec5 ((pre.length + 1 : ℕ) : ℤ) h1 h2 (q.val : ℤ) h4)
          (vec5 T0 T1 T2 T3 t4) hw2 tw2)) =
          .halted (if bounded then !out else out) ih (vec5 ((pre.length + 1 : ℕ) : ℤ) h1 h2 (q.val : ℤ) h4)
            (vec5 T0 T1 T2 T3 t4) hw2 tw2 := by
        dsimp only [MultiTM.step, U, univMulti]
        simp only [vec5_0, h1_sym]
        cases out <;> cases bounded <;> rfl
      refine ⟨s_lk + 2, by omega, ?_, ?_⟩
      · change (U.runFrom x (.running .simStart ih (vec5 0 h1 h2 0 h4) (vec5 T0 T1 T2 T3 t4) hw2 tw2)
            (s_lk + 2)).output? = some (if bounded then !out else out)
        rw [show s_lk + 2 = (s_lk + 1) + 1 by omega,
          MultiTM.runFrom_add _ _ _ (s_lk + 1) 1,
          MultiTM.runFrom_add _ _ _ s_lk 1]
        change (U.step x (U.step x (U.runFrom x _ s_lk))).output? = _
        rw [hrun_lk, hst1, hst2]; rfl
      · intro m hm
        change let cfg := U.runFrom x (.running .simStart ih (vec5 0 h1 h2 0 h4) (vec5 T0 T1 T2 T3 t4) hw2 tw2) m
          cfg.virtSpaceAt ≤ S ∧ cfg.h2 = hw2
        by_cases hm1 : m ≤ s_lk
        · exact hsp_lk m hm1
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show s_lk ≤ m by omega)
          rw [MultiTM.runFrom_add, hrun_lk]
          cases d with
          | zero => exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) h1S h2S (by omega) h4S, rfl⟩
          | succ d =>
              cases d with
              | zero =>
                  rw [MultiTM.runFrom_one, hst1]
                  exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) h1S h2S (by omega) h4S, rfl⟩
              | succ d =>
                  have hd0 : d = 0 := by omega
                  subst hd0
                  change (U.step x (U.step x _)).virtSpaceAt ≤ S ∧ (U.step x (U.step x _)).h2 = hw2
                  rw [hst1, hst2]
                  refine ⟨?_, rfl⟩
                  unfold MultiTM.MConfig.virtSpaceAt
                  rw [Finset.sup_le_iff]
                  intro j _
                  fin_cases j <;> dsimp only [MultiTM.MConfig.heads, vec5] <;>
                    first | exact h1S | exact h2S | exact h4S | omega
  | step q' inDir nw1 d1 nw2 d2 =>
      intro h1'S h2'S
      rw [hδ] at hL_eq'
      have hq'_le_L : q'.val ≤ L.length := by have := q'.isLt; omega
      have hB_q' : boundCompat optB q'.val := by
        cases optB with | none => trivial | some B => dsimp only [boundCompat, L] at hB_L hq'_le_L ⊢; omega
      have hd_len : ∀ d : Dir, (dirToMSyms d).length = 2 := by intro d; cases d <;> rfl
      have hw_len : ∀ w : WorkSym, (workToMSyms w).length = 2 := by intro w; cases w <;> rfl
      have hact_len : (encodeAction (Action.step q' inDir nw1 d1 nw2 d2)).length = 12 + q'.val := by
        simp [encodeAction, hd_len, hw_len]; omega
      have hlen : L.length = pre.length + 12 + q'.val + suf.length := by
        rw [hL_eq']; simp [hact_len]; omega
      let p0 := pre.length
      -- Helper to read cell `p0 + off` of `T0`.
      have hcell_action : ∀ (off : ℕ) (hoff : off < (encodeAction (Action.step q' inDir nw1 d1 nw2 d2)).length),
          T0 ((p0 + off : ℕ) : ℤ) = (encodeAction (Action.step q' inDir nw1 d1 nw2 d2))[off]'hoff := by
        intro off hoff
        have hlt : p0 + off < L.length := by rw [hL_eq']; simp [p0]; omega
        dsimp only [T0]
        rw [tableTape_at hlt]
        have hget : (pre ++ encodeAction (Action.step q' inDir nw1 d1 nw2 d2) ++ suf)[p0 + off]'(by
            rw [← hL_eq']; exact hlt) = (encodeAction (Action.step q' inDir nw1 d1 nw2 d2))[off]'hoff := by
          rw [List.getElem_append_left (by simp [p0]; omega),
            List.getElem_append_right (by omega : pre.length ≤ p0 + off)]
          simp [p0]
        simp only [hL_eq']; exact hget
      let ih' := DetTM.moveInput x.length ih inDir
      let h1' := DetTM.moveWork h1 d1
      let t1' := Function.update t1 h1 nw1
      let h2' := DetTM.moveWork h2 d2
      let t2' := Function.update t2 h2 nw2
      let T1' := simWorkTape t1' optB
      let T2' := simWorkTape t2' optB
      -- 11-step fixed header execution: `readTag` .. `readD2_1` -> `rewindQForCopy` at `p0 + 11`.
      have h_tag : U.step x (.running .readTag ih (vec5 (p0 : ℤ) h1 h2 (q.val : ℤ) h4)
          (vec5 T0 T1 T2 T3 t4) hw2 tw2) =
          .running .readInDir0 ih (vec5 ((p0 + 1 : ℕ) : ℤ) h1 h2 (q.val : ℤ) h4)
            (vec5 T0 T1 T2 T3 t4) hw2 tw2 := by
        have hc := hcell_action 0 (by rw [hact_len]; omega)
        simp only [Nat.add_zero, encodeAction, List.cons_append, List.nil_append, List.getElem_cons_zero] at hc
        rw [MultiTM.step_vec5 (hδ := by
          dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hc]; rfl)]
        simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hc]
        congr 1
      have h_inDir : U.runFrom x (.running .readInDir0 ih (vec5 ((p0 + 1 : ℕ) : ℤ) h1 h2 (q.val : ℤ) h4)
          (vec5 T0 T1 T2 T3 t4) hw2 tw2) 2 =
          .running .readW1_0 ih' (vec5 ((p0 + 3 : ℕ) : ℤ) h1 h2 (q.val : ℤ) h4)
            (vec5 T0 T1 T2 T3 t4) hw2 tw2 ∧
          ∀ m ≤ 2, let cfg := U.runFrom x (.running .readInDir0 ih (vec5 ((p0 + 1 : ℕ) : ℤ) h1 h2 (q.val : ℤ) h4)
            (vec5 T0 T1 T2 T3 t4) hw2 tw2) m; cfg.virtSpaceAt ≤ S ∧ cfg.h2 = hw2 := by
        have hc1 := hcell_action 1 (by rw [hact_len]; omega)
        have hc2 := hcell_action 2 (by rw [hact_len]; omega)
        have hdrop1 : (encodeAction (Action.step q' inDir nw1 d1 nw2 d2)).drop 1 =
            dirToMSyms inDir ++ workToMSyms nw1 ++ dirToMSyms d1 ++ workToMSyms nw2 ++
              dirToMSyms d2 ++ List.replicate q'.val .one ++ [.sep] := by
          simp [encodeAction]
        have hc1' : T0 ((p0 + 1 : ℕ) : ℤ) = (dirToMSyms inDir)[0]'(by rw [hd_len]; omega) := by
          rw [hc1]
          have h1 : ((encodeAction (Action.step q' inDir nw1 d1 nw2 d2)).drop 1)[0]'(by rw [List.length_drop, hact_len]; omega) =
              (encodeAction (Action.step q' inDir nw1 d1 nw2 d2))[1 + 0]'(by rw [hact_len]; omega) := List.getElem_drop
          rw [← h1]; simp only [hdrop1, List.append_assoc]; rw [List.getElem_append_left (by rw [hd_len]; omega)]
        have hc2' : T0 ((p0 + 2 : ℕ) : ℤ) = (dirToMSyms inDir)[1]'(by rw [hd_len]; omega) := by
          rw [hc2]
          have h1 : ((encodeAction (Action.step q' inDir nw1 d1 nw2 d2)).drop 1)[1]'(by rw [List.length_drop, hact_len]; omega) =
              (encodeAction (Action.step q' inDir nw1 d1 nw2 d2))[1 + 1]'(by rw [hact_len]; omega) := List.getElem_drop
          rw [← h1]; simp only [hdrop1, List.append_assoc]; rw [List.getElem_append_left (by rw [hd_len]; omega)]
        cases inDir <;> (
          simp only [dirToMSyms, List.getElem_cons_succ, List.getElem_cons_zero] at hc1' hc2'
          have hst1 : U.step x (.running .readInDir0 ih (vec5 ((p0 + 1 : ℕ) : ℤ) h1 h2 (q.val : ℤ) h4)
              (vec5 T0 T1 T2 T3 t4) hw2 tw2) =
              .running (.readInDir1 (if T0 ((p0 + 1 : ℕ) : ℤ) = .one then true else false)) ih
                (vec5 ((p0 + 2 : ℕ) : ℤ) h1 h2 (q.val : ℤ) h4) (vec5 T0 T1 T2 T3 t4) hw2 tw2 := by
            rw [MultiTM.step_vec5 (hδ := by
              dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hc1']; rfl)]
            simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hc1', hc1']
            congr 1
          have hst2 : U.step x (.running (.readInDir1 (if T0 ((p0 + 1 : ℕ) : ℤ) = .one then true else false)) ih
              (vec5 ((p0 + 2 : ℕ) : ℤ) h1 h2 (q.val : ℤ) h4) (vec5 T0 T1 T2 T3 t4) hw2 tw2) =
              .running .readW1_0 ih' (vec5 ((p0 + 3 : ℕ) : ℤ) h1 h2 (q.val : ℤ) h4)
                (vec5 T0 T1 T2 T3 t4) hw2 tw2 := by
            rw [MultiTM.step_vec5 (hδ := by
              dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hc1', hc2']; rfl)]
            simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hc2', ih']
            congr 1
          have h2eq : U.runFrom x (.running .readInDir0 ih (vec5 ((p0 + 1 : ℕ) : ℤ) h1 h2 (q.val : ℤ) h4)
              (vec5 T0 T1 T2 T3 t4) hw2 tw2) 2 =
              .running .readW1_0 ih' (vec5 ((p0 + 3 : ℕ) : ℤ) h1 h2 (q.val : ℤ) h4)
                (vec5 T0 T1 T2 T3 t4) hw2 tw2 := by
            change U.step x (U.step x _) = _; rw [hst1, hst2]
          refine ⟨h2eq, fun m hm => ?_⟩
          cases m with
          | zero => exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) h1S h2S (by omega) h4S, rfl⟩
          | succ m =>
              cases m with
              | zero =>
                  rw [MultiTM.runFrom_one, hst1]
                  exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) h1S h2S (by omega) h4S, rfl⟩
              | succ m =>
                  have hm0 : m = 0 := by omega
                  subst hm0; rw [h2eq]
                  exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) h1S h2S (by omega) h4S, rfl⟩)
      have h_w1 : U.runFrom x (.running .readW1_0 ih' (vec5 ((p0 + 3 : ℕ) : ℤ) h1 h2 (q.val : ℤ) h4)
          (vec5 T0 T1 T2 T3 t4) hw2 tw2) 2 =
          .running .readD1_0 ih' (vec5 ((p0 + 5 : ℕ) : ℤ) h1 h2 (q.val : ℤ) h4)
            (vec5 T0 T1' T2 T3 t4) hw2 tw2 ∧
          ∀ m ≤ 2, let cfg := U.runFrom x (.running .readW1_0 ih' (vec5 ((p0 + 3 : ℕ) : ℤ) h1 h2 (q.val : ℤ) h4)
            (vec5 T0 T1 T2 T3 t4) hw2 tw2) m; cfg.virtSpaceAt ≤ S ∧ cfg.h2 = hw2 := by
        have hc1 := hcell_action 3 (by rw [hact_len]; omega)
        have hc2 := hcell_action 4 (by rw [hact_len]; omega)
        have hupd : Function.update T1 h1 (workToMSym nw1) = T1' := simWorkTape_update nw1 hB_1
        have hdrop3 : (encodeAction (Action.step q' inDir nw1 d1 nw2 d2)).drop 3 =
            workToMSyms nw1 ++ dirToMSyms d1 ++ workToMSyms nw2 ++ dirToMSyms d2 ++
              List.replicate q'.val MSym.one ++ [MSym.sep] := by
          have h : (([MSym.one] ++ dirToMSyms inDir) ++
              (workToMSyms nw1 ++ dirToMSyms d1 ++ workToMSyms nw2 ++ dirToMSyms d2 ++
                List.replicate q'.val MSym.one ++ [MSym.sep])).drop 3 =
              workToMSyms nw1 ++ dirToMSyms d1 ++ workToMSyms nw2 ++ dirToMSyms d2 ++
                List.replicate q'.val MSym.one ++ [MSym.sep] :=
            List.drop_left' (by simp [hd_len])
          simpa [encodeAction, List.append_assoc] using h
        have hc1' : T0 ((p0 + 3 : ℕ) : ℤ) = (workToMSyms nw1)[0]'(by rw [hw_len]; omega) := by
          rw [hc1]
          have h1 : ((encodeAction (Action.step q' inDir nw1 d1 nw2 d2)).drop 3)[0]'(by rw [List.length_drop, hact_len]; omega) =
              (encodeAction (Action.step q' inDir nw1 d1 nw2 d2))[3 + 0]'(by rw [hact_len]; omega) := List.getElem_drop
          rw [← h1]; simp only [hdrop3, List.append_assoc]; rw [List.getElem_append_left (by rw [hw_len]; omega)]
        have hc2' : T0 ((p0 + 4 : ℕ) : ℤ) = (workToMSyms nw1)[1]'(by rw [hw_len]; omega) := by
          rw [hc2]
          have h1 : ((encodeAction (Action.step q' inDir nw1 d1 nw2 d2)).drop 3)[1]'(by rw [List.length_drop, hact_len]; omega) =
              (encodeAction (Action.step q' inDir nw1 d1 nw2 d2))[3 + 1]'(by rw [hact_len]; omega) := List.getElem_drop
          rw [← h1]; simp only [hdrop3, List.append_assoc]; rw [List.getElem_append_left (by rw [hw_len]; omega)]
        cases nw1 <;> (
          simp only [workToMSyms, List.getElem_cons_succ, List.getElem_cons_zero] at hc1' hc2'
          have hst1 : U.step x (.running .readW1_0 ih' (vec5 ((p0 + 3 : ℕ) : ℤ) h1 h2 (q.val : ℤ) h4)
              (vec5 T0 T1 T2 T3 t4) hw2 tw2) =
              .running (.readW1_1 (if T0 ((p0 + 3 : ℕ) : ℤ) = .one then true else false)) ih'
                (vec5 ((p0 + 4 : ℕ) : ℤ) h1 h2 (q.val : ℤ) h4) (vec5 T0 T1 T2 T3 t4) hw2 tw2 := by
            rw [MultiTM.step_vec5 (hδ := by
              dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hc1']; rfl)]
            simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hc1', hc1']
            congr 1
          have hst2 : U.step x (.running (.readW1_1 (if T0 ((p0 + 3 : ℕ) : ℤ) = .one then true else false)) ih'
              (vec5 ((p0 + 4 : ℕ) : ℤ) h1 h2 (q.val : ℤ) h4) (vec5 T0 T1 T2 T3 t4) hw2 tw2) =
              .running .readD1_0 ih' (vec5 ((p0 + 5 : ℕ) : ℤ) h1 h2 (q.val : ℤ) h4)
                (vec5 T0 T1' T2 T3 t4) hw2 tw2 := by
            rw [MultiTM.step_vec5 (hδ := by
              dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hc1', hc2']; rfl)]
            simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hc2']
            dsimp only [workToMSym] at hupd; rw [hupd]
            congr 1
          have h2eq : U.runFrom x (.running .readW1_0 ih' (vec5 ((p0 + 3 : ℕ) : ℤ) h1 h2 (q.val : ℤ) h4)
              (vec5 T0 T1 T2 T3 t4) hw2 tw2) 2 =
              .running .readD1_0 ih' (vec5 ((p0 + 5 : ℕ) : ℤ) h1 h2 (q.val : ℤ) h4)
                (vec5 T0 T1' T2 T3 t4) hw2 tw2 := by
            change U.step x (U.step x _) = _; rw [hst1, hst2]
          refine ⟨h2eq, fun m hm => ?_⟩
          cases m with
          | zero => exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) h1S h2S (by omega) h4S, rfl⟩
          | succ m =>
              cases m with
              | zero =>
                  rw [MultiTM.runFrom_one, hst1]
                  exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) h1S h2S (by omega) h4S, rfl⟩
              | succ m =>
                  have hm0 : m = 0 := by omega
                  subst hm0; rw [h2eq]
                  exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) h1S h2S (by omega) h4S, rfl⟩)
      have h_d1 : U.runFrom x (.running .readD1_0 ih' (vec5 ((p0 + 5 : ℕ) : ℤ) h1 h2 (q.val : ℤ) h4)
          (vec5 T0 T1' T2 T3 t4) hw2 tw2) 2 =
          .running .readW2_0 ih' (vec5 ((p0 + 7 : ℕ) : ℤ) h1' h2 (q.val : ℤ) h4)
            (vec5 T0 T1' T2 T3 t4) hw2 tw2 ∧
          ∀ m ≤ 2, let cfg := U.runFrom x (.running .readD1_0 ih' (vec5 ((p0 + 5 : ℕ) : ℤ) h1 h2 (q.val : ℤ) h4)
            (vec5 T0 T1' T2 T3 t4) hw2 tw2) m; cfg.virtSpaceAt ≤ S ∧ cfg.h2 = hw2 := by
        have hc1 := hcell_action 5 (by rw [hact_len]; omega)
        have hc2 := hcell_action 6 (by rw [hact_len]; omega)
        have hdrop5 : (encodeAction (Action.step q' inDir nw1 d1 nw2 d2)).drop 5 =
            dirToMSyms d1 ++ workToMSyms nw2 ++ dirToMSyms d2 ++ List.replicate q'.val MSym.one ++ [MSym.sep] := by
          have h : (([MSym.one] ++ dirToMSyms inDir ++ workToMSyms nw1) ++
              (dirToMSyms d1 ++ workToMSyms nw2 ++ dirToMSyms d2 ++ List.replicate q'.val MSym.one ++ [MSym.sep])).drop 5 =
              dirToMSyms d1 ++ workToMSyms nw2 ++ dirToMSyms d2 ++ List.replicate q'.val MSym.one ++ [MSym.sep] :=
            List.drop_left' (by simp [hd_len, hw_len])
          simpa [encodeAction, List.append_assoc] using h
        have hc1' : T0 ((p0 + 5 : ℕ) : ℤ) = (dirToMSyms d1)[0]'(by rw [hd_len]; omega) := by
          rw [hc1]
          have h1 : ((encodeAction (Action.step q' inDir nw1 d1 nw2 d2)).drop 5)[0]'(by rw [List.length_drop, hact_len]; omega) =
              (encodeAction (Action.step q' inDir nw1 d1 nw2 d2))[5 + 0]'(by rw [hact_len]; omega) := List.getElem_drop
          rw [← h1]; simp only [hdrop5, List.append_assoc]; rw [List.getElem_append_left (by rw [hd_len]; omega)]
        have hc2' : T0 ((p0 + 6 : ℕ) : ℤ) = (dirToMSyms d1)[1]'(by rw [hd_len]; omega) := by
          rw [hc2]
          have h1 : ((encodeAction (Action.step q' inDir nw1 d1 nw2 d2)).drop 5)[1]'(by rw [List.length_drop, hact_len]; omega) =
              (encodeAction (Action.step q' inDir nw1 d1 nw2 d2))[5 + 1]'(by rw [hact_len]; omega) := List.getElem_drop
          rw [← h1]; simp only [hdrop5, List.append_assoc]; rw [List.getElem_append_left (by rw [hd_len]; omega)]
        cases d1 <;> (
          simp only [dirToMSyms, List.getElem_cons_succ, List.getElem_cons_zero] at hc1' hc2'
          have hst1 : U.step x (.running .readD1_0 ih' (vec5 ((p0 + 5 : ℕ) : ℤ) h1 h2 (q.val : ℤ) h4)
              (vec5 T0 T1' T2 T3 t4) hw2 tw2) =
              .running (.readD1_1 (if T0 ((p0 + 5 : ℕ) : ℤ) = .one then true else false)) ih'
                (vec5 ((p0 + 6 : ℕ) : ℤ) h1 h2 (q.val : ℤ) h4) (vec5 T0 T1' T2 T3 t4) hw2 tw2 := by
            rw [MultiTM.step_vec5 (hδ := by
              dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hc1']; rfl)]
            simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hc1', hc1']
            congr 1
          have hst2 : U.step x (.running (.readD1_1 (if T0 ((p0 + 5 : ℕ) : ℤ) = .one then true else false)) ih'
              (vec5 ((p0 + 6 : ℕ) : ℤ) h1 h2 (q.val : ℤ) h4) (vec5 T0 T1' T2 T3 t4) hw2 tw2) =
              .running .readW2_0 ih' (vec5 ((p0 + 7 : ℕ) : ℤ) h1' h2 (q.val : ℤ) h4)
                (vec5 T0 T1' T2 T3 t4) hw2 tw2 := by
            rw [MultiTM.step_vec5 (hδ := by
              dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hc1', hc2']; rfl)]
            simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hc2', h1']
            congr 1
          have h2eq : U.runFrom x (.running .readD1_0 ih' (vec5 ((p0 + 5 : ℕ) : ℤ) h1 h2 (q.val : ℤ) h4)
              (vec5 T0 T1' T2 T3 t4) hw2 tw2) 2 =
              .running .readW2_0 ih' (vec5 ((p0 + 7 : ℕ) : ℤ) h1' h2 (q.val : ℤ) h4)
                (vec5 T0 T1' T2 T3 t4) hw2 tw2 := by
            change U.step x (U.step x _) = _; rw [hst1, hst2]
          refine ⟨h2eq, fun m hm => ?_⟩
          cases m with
          | zero => exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) h1S h2S (by omega) h4S, rfl⟩
          | succ m =>
              cases m with
              | zero =>
                  rw [MultiTM.runFrom_one, hst1]
                  exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) h1S h2S (by omega) h4S, rfl⟩
              | succ m =>
                  have hm0 : m = 0 := by omega
                  subst hm0; rw [h2eq]
                  exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) h1'S h2S (by omega) h4S, rfl⟩)
      have h_w2 : U.runFrom x (.running .readW2_0 ih' (vec5 ((p0 + 7 : ℕ) : ℤ) h1' h2 (q.val : ℤ) h4)
          (vec5 T0 T1' T2 T3 t4) hw2 tw2) 2 =
          .running .readD2_0 ih' (vec5 ((p0 + 9 : ℕ) : ℤ) h1' h2 (q.val : ℤ) h4)
            (vec5 T0 T1' T2' T3 t4) hw2 tw2 ∧
          ∀ m ≤ 2, let cfg := U.runFrom x (.running .readW2_0 ih' (vec5 ((p0 + 7 : ℕ) : ℤ) h1' h2 (q.val : ℤ) h4)
            (vec5 T0 T1' T2 T3 t4) hw2 tw2) m; cfg.virtSpaceAt ≤ S ∧ cfg.h2 = hw2 := by
        have hc1 := hcell_action 7 (by rw [hact_len]; omega)
        have hc2 := hcell_action 8 (by rw [hact_len]; omega)
        have hupd : Function.update T2 h2 (workToMSym nw2) = T2' := simWorkTape_update nw2 hB_2
        have haction_drop : (encodeAction (Action.step q' inDir nw1 d1 nw2 d2)).drop 7 =
            workToMSyms nw2 ++ dirToMSyms d2 ++ List.replicate q'.val MSym.one ++ [MSym.sep] := by
          have h : (([MSym.one] ++ dirToMSyms inDir ++ workToMSyms nw1 ++ dirToMSyms d1) ++
              (workToMSyms nw2 ++ dirToMSyms d2 ++ List.replicate q'.val MSym.one ++ [MSym.sep])).drop 7 =
              workToMSyms nw2 ++ dirToMSyms d2 ++ List.replicate q'.val MSym.one ++ [MSym.sep] :=
            List.drop_left' (by simp [hd_len, hw_len])
          simpa [encodeAction, List.append_assoc] using h
        have hc1' : T0 ((p0 + 7 : ℕ) : ℤ) = (workToMSyms nw2)[0]'(by rw [hw_len]; omega) := by
          rw [hc1]
          have h1 : ((encodeAction (Action.step q' inDir nw1 d1 nw2 d2)).drop 7)[0]'(by rw [List.length_drop, hact_len]; omega) =
              (encodeAction (Action.step q' inDir nw1 d1 nw2 d2))[7 + 0]'(by rw [hact_len]; omega) := List.getElem_drop
          rw [← h1]; simp only [haction_drop, List.append_assoc]; rw [List.getElem_append_left (by rw [hw_len]; omega)]
        have hc2' : T0 ((p0 + 8 : ℕ) : ℤ) = (workToMSyms nw2)[1]'(by rw [hw_len]; omega) := by
          rw [hc2]
          have h1 : ((encodeAction (Action.step q' inDir nw1 d1 nw2 d2)).drop 7)[1]'(by rw [List.length_drop, hact_len]; omega) =
              (encodeAction (Action.step q' inDir nw1 d1 nw2 d2))[7 + 1]'(by rw [hact_len]; omega) := List.getElem_drop
          rw [← h1]; simp only [haction_drop, List.append_assoc]; rw [List.getElem_append_left (by rw [hw_len]; omega)]
        cases nw2 <;> (
          simp only [workToMSyms, List.getElem_cons_succ, List.getElem_cons_zero] at hc1' hc2'
          have hst1 : U.step x (.running .readW2_0 ih' (vec5 ((p0 + 7 : ℕ) : ℤ) h1' h2 (q.val : ℤ) h4)
              (vec5 T0 T1' T2 T3 t4) hw2 tw2) =
              .running (.readW2_1 (if T0 ((p0 + 7 : ℕ) : ℤ) = .one then true else false)) ih'
                (vec5 ((p0 + 8 : ℕ) : ℤ) h1' h2 (q.val : ℤ) h4) (vec5 T0 T1' T2 T3 t4) hw2 tw2 := by
            rw [MultiTM.step_vec5 (hδ := by
              dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hc1']; rfl)]
            simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hc1', hc1']
            congr 1
          have hst2 : U.step x (.running (.readW2_1 (if T0 ((p0 + 7 : ℕ) : ℤ) = .one then true else false)) ih'
              (vec5 ((p0 + 8 : ℕ) : ℤ) h1' h2 (q.val : ℤ) h4) (vec5 T0 T1' T2 T3 t4) hw2 tw2) =
              .running .readD2_0 ih' (vec5 ((p0 + 9 : ℕ) : ℤ) h1' h2 (q.val : ℤ) h4)
                (vec5 T0 T1' T2' T3 t4) hw2 tw2 := by
            rw [MultiTM.step_vec5 (hδ := by
              dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hc1', hc2']; rfl)]
            simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hc2']
            dsimp only [workToMSym] at hupd; rw [hupd]
            congr 1
          have h2eq : U.runFrom x (.running .readW2_0 ih' (vec5 ((p0 + 7 : ℕ) : ℤ) h1' h2 (q.val : ℤ) h4)
              (vec5 T0 T1' T2 T3 t4) hw2 tw2) 2 =
              .running .readD2_0 ih' (vec5 ((p0 + 9 : ℕ) : ℤ) h1' h2 (q.val : ℤ) h4)
                (vec5 T0 T1' T2' T3 t4) hw2 tw2 := by
            change U.step x (U.step x _) = _; rw [hst1, hst2]
          refine ⟨h2eq, fun m hm => ?_⟩
          cases m with
          | zero => exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) h1'S h2S (by omega) h4S, rfl⟩
          | succ m =>
              cases m with
              | zero =>
                  rw [MultiTM.runFrom_one, hst1]
                  exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) h1'S h2S (by omega) h4S, rfl⟩
              | succ m =>
                  have hm0 : m = 0 := by omega
                  subst hm0; rw [h2eq]
                  exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) h1'S h2S (by omega) h4S, rfl⟩)
      have h_d2 : U.runFrom x (.running .readD2_0 ih' (vec5 ((p0 + 9 : ℕ) : ℤ) h1' h2 (q.val : ℤ) h4)
          (vec5 T0 T1' T2' T3 t4) hw2 tw2) 2 =
          .running .rewindQForCopy ih' (vec5 ((p0 + 11 : ℕ) : ℤ) h1' h2' (q.val : ℤ) h4)
            (vec5 T0 T1' T2' T3 t4) hw2 tw2 ∧
          ∀ m ≤ 2, let cfg := U.runFrom x (.running .readD2_0 ih' (vec5 ((p0 + 9 : ℕ) : ℤ) h1' h2 (q.val : ℤ) h4)
            (vec5 T0 T1' T2' T3 t4) hw2 tw2) m; cfg.virtSpaceAt ≤ S ∧ cfg.h2 = hw2 := by
        have hc1 := hcell_action 9 (by rw [hact_len]; omega)
        have hc2 := hcell_action 10 (by rw [hact_len]; omega)
        have haction_drop : (encodeAction (Action.step q' inDir nw1 d1 nw2 d2)).drop 9 =
            dirToMSyms d2 ++ List.replicate q'.val MSym.one ++ [MSym.sep] := by
          have h : (([MSym.one] ++ dirToMSyms inDir ++ workToMSyms nw1 ++ dirToMSyms d1 ++ workToMSyms nw2) ++
              (dirToMSyms d2 ++ List.replicate q'.val MSym.one ++ [MSym.sep])).drop 9 =
              dirToMSyms d2 ++ List.replicate q'.val MSym.one ++ [MSym.sep] :=
            List.drop_left' (by simp [hd_len, hw_len])
          simpa [encodeAction, List.append_assoc] using h
        have hc1' : T0 ((p0 + 9 : ℕ) : ℤ) = (dirToMSyms d2)[0]'(by rw [hd_len]; omega) := by
          rw [hc1]
          have h1 : ((encodeAction (Action.step q' inDir nw1 d1 nw2 d2)).drop 9)[0]'(by rw [List.length_drop, hact_len]; omega) =
              (encodeAction (Action.step q' inDir nw1 d1 nw2 d2))[9 + 0]'(by rw [hact_len]; omega) := List.getElem_drop
          rw [← h1]; simp only [haction_drop, List.append_assoc]; rw [List.getElem_append_left (by rw [hd_len]; omega)]
        have hc2' : T0 ((p0 + 10 : ℕ) : ℤ) = (dirToMSyms d2)[1]'(by rw [hd_len]; omega) := by
          rw [hc2]
          have h1 : ((encodeAction (Action.step q' inDir nw1 d1 nw2 d2)).drop 9)[1]'(by rw [List.length_drop, hact_len]; omega) =
              (encodeAction (Action.step q' inDir nw1 d1 nw2 d2))[9 + 1]'(by rw [hact_len]; omega) := List.getElem_drop
          rw [← h1]; simp only [haction_drop, List.append_assoc]; rw [List.getElem_append_left (by rw [hd_len]; omega)]
        cases d2 <;> (
          simp only [dirToMSyms, List.getElem_cons_succ, List.getElem_cons_zero] at hc1' hc2'
          have hst1 : U.step x (.running .readD2_0 ih' (vec5 ((p0 + 9 : ℕ) : ℤ) h1' h2 (q.val : ℤ) h4)
              (vec5 T0 T1' T2' T3 t4) hw2 tw2) =
              .running (.readD2_1 (if T0 ((p0 + 9 : ℕ) : ℤ) = .one then true else false)) ih'
                (vec5 ((p0 + 10 : ℕ) : ℤ) h1' h2 (q.val : ℤ) h4) (vec5 T0 T1' T2' T3 t4) hw2 tw2 := by
            rw [MultiTM.step_vec5 (hδ := by
              dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hc1']; rfl)]
            simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hc1', hc1']
            congr 1
          have hst2 : U.step x (.running (.readD2_1 (if T0 ((p0 + 9 : ℕ) : ℤ) = .one then true else false)) ih'
              (vec5 ((p0 + 10 : ℕ) : ℤ) h1' h2 (q.val : ℤ) h4) (vec5 T0 T1' T2' T3 t4) hw2 tw2) =
              .running .rewindQForCopy ih' (vec5 ((p0 + 11 : ℕ) : ℤ) h1' h2' (q.val : ℤ) h4)
                (vec5 T0 T1' T2' T3 t4) hw2 tw2 := by
            rw [MultiTM.step_vec5 (hδ := by
              dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hc1', hc2']; rfl)]
            simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hc2', h2']
            congr 1
          have h2eq : U.runFrom x (.running .readD2_0 ih' (vec5 ((p0 + 9 : ℕ) : ℤ) h1' h2 (q.val : ℤ) h4)
              (vec5 T0 T1' T2' T3 t4) hw2 tw2) 2 =
              .running .rewindQForCopy ih' (vec5 ((p0 + 11 : ℕ) : ℤ) h1' h2' (q.val : ℤ) h4)
                (vec5 T0 T1' T2' T3 t4) hw2 tw2 := by
            change U.step x (U.step x _) = _; rw [hst1, hst2]
          refine ⟨h2eq, fun m hm => ?_⟩
          cases m with
          | zero => exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) h1'S h2S (by omega) h4S, rfl⟩
          | succ m =>
              cases m with
              | zero =>
                  rw [MultiTM.runFrom_one, hst1]
                  exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) h1'S h2S (by omega) h4S, rfl⟩
              | succ m =>
                  have hm0 : m = 0 := by omega
                  subst hm0; rw [h2eq]
                  exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) h1'S h2'S (by omega) h4S, rfl⟩)
      -- Rewind Tape 3 from `q.val` to `-1` and step to `0` (`q.val + 2` steps).
      have hB_q : boundCompat optB q.val := by
        cases optB with | none => trivial | some B => dsimp only [boundCompat, L] at hB_L hq_le_L ⊢; omega
      have hrewQ : ∀ (k : ℕ), k ≤ q.val →
          U.runFrom x (.running .rewindQForCopy ih' (vec5 ((p0 + 11 : ℕ) : ℤ) h1' h2' (k : ℤ) h4)
            (vec5 T0 T1' T2' T3 t4) hw2 tw2) (k + 2) =
            .running .copyQ ih' (vec5 ((p0 + 11 : ℕ) : ℤ) h1' h2' 0 h4)
              (vec5 T0 T1' T2' T3 t4) hw2 tw2 ∧
          ∀ m ≤ k + 2,
            let cfg := U.runFrom x (.running .rewindQForCopy ih' (vec5 ((p0 + 11 : ℕ) : ℤ) h1' h2' (k : ℤ) h4)
              (vec5 T0 T1' T2' T3 t4) hw2 tw2) m
            cfg.virtSpaceAt ≤ S ∧ cfg.h2 = hw2 := by
        intro k
        induction k with
        | zero =>
            intro _
            have hne0 : T3 0 ≠ .bound := by
              by_cases hq0 : 0 < q.val
              · dsimp only [T3]; rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, stateTape_lt hq0]; decide
              · have hqe : q.val = 0 := by omega
                dsimp only [T3]; rw [hqe, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, stateTape_eq (by rw [← hqe]; exact hB_q)]
                decide
            have hs1 : U.step x (.running .rewindQForCopy ih' (vec5 ((p0 + 11 : ℕ) : ℤ) h1' h2' 0 h4)
                (vec5 T0 T1' T2' T3 t4) hw2 tw2) =
                .running .rewindQForCopy ih' (vec5 ((p0 + 11 : ℕ) : ℤ) h1' h2' (-1) h4)
                  (vec5 T0 T1' T2' T3 t4) hw2 tw2 := by
              rw [MultiTM.step_vec5 (hδ := by
                dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hne0, ↓reduceIte]; rfl)]
              simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq]
              congr 1
            have hs2 : U.step x (.running .rewindQForCopy ih' (vec5 ((p0 + 11 : ℕ) : ℤ) h1' h2' (-1) h4)
                (vec5 T0 T1' T2' T3 t4) hw2 tw2) =
                .running .copyQ ih' (vec5 ((p0 + 11 : ℕ) : ℤ) h1' h2' 0 h4)
                  (vec5 T0 T1' T2' T3 t4) hw2 tw2 := by
              have h3neg : T3 (-1) = .bound := stateTape_neg1 q.val optB
              rw [MultiTM.step_vec5 (hδ := by
                dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [h3neg, ↓reduceIte]; rfl)]
              simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq h3neg]
              congr 1
            constructor
            · simp only [Nat.cast_zero]
              change U.step x (U.step x _) = _; rw [hs1, hs2]
            · intro m hm
              simp only [Nat.cast_zero]
              cases m with
              | zero => exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) h1'S h2'S (by omega) h4S, rfl⟩
              | succ m =>
                  cases m with
                  | zero => rw [MultiTM.runFrom_one, hs1]
                            exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) h1'S h2'S (by omega) h4S, rfl⟩
                  | succ m =>
                      have hm0 : m = 0 := by omega
                      subst hm0; change (U.step x (U.step x _)).virtSpaceAt ≤ S ∧ (U.step x (U.step x _)).h2 = hw2
                      rw [hs1, hs2]
                      exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) h1'S h2'S (by omega) h4S, rfl⟩
        | succ k ihk =>
            intro hk
            have hne : T3 ((k + 1 : ℕ) : ℤ) ≠ .bound := by
              by_cases hlt : k + 1 < q.val
              · dsimp only [T3]; rw [stateTape_lt hlt]; decide
              · have heq : k + 1 = q.val := by omega
                dsimp only [T3]; rw [heq, stateTape_eq hB_q]; decide
            have hst : U.step x (.running .rewindQForCopy ih' (vec5 ((p0 + 11 : ℕ) : ℤ) h1' h2' ((k + 1 : ℕ) : ℤ) h4)
                (vec5 T0 T1' T2' T3 t4) hw2 tw2) =
                .running .rewindQForCopy ih' (vec5 ((p0 + 11 : ℕ) : ℤ) h1' h2' (k : ℤ) h4)
                  (vec5 T0 T1' T2' T3 t4) hw2 tw2 := by
              rw [MultiTM.step_vec5 (hδ := by
                dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hne, ↓reduceIte]; rfl)]
              simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq]
              congr 1; exact vec5_eq rfl rfl rfl (by omega) rfl
            rcases ihk (by omega) with ⟨hr, hsp⟩
            constructor
            · change U.runFrom x (U.step x _) (k + 2) = _; rw [hst]; exact hr
            · intro m hm
              cases m with
              | zero => exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) h1'S h2'S (by omega) h4S, rfl⟩
              | succ m =>
                  change (U.runFrom x (U.step x _) m).virtSpaceAt ≤ S ∧ (U.runFrom x (U.step x _) m).h2 = hw2
                  rw [hst]; exact hsp m (by omega)
      -- Copy `q'.val` ones from Tape 0 to Tape 3 (`q'.val + 1` steps -> `.eraseQ`).
      have haction_q' : (encodeAction (Action.step q' inDir nw1 d1 nw2 d2)).drop 11 =
          List.replicate q'.val MSym.one ++ [MSym.sep] := by
        have h : (([MSym.one] ++ dirToMSyms inDir ++ workToMSyms nw1 ++ dirToMSyms d1 ++
            workToMSyms nw2 ++ dirToMSyms d2) ++ (List.replicate q'.val MSym.one ++ [MSym.sep])).drop 11 =
            List.replicate q'.val MSym.one ++ [MSym.sep] :=
          List.drop_left' (by simp [hd_len, hw_len])
        simpa [encodeAction, List.append_assoc] using h
      have hT0_q1 : ∀ i < q'.val, T0 ((p0 + 11 + i : ℕ) : ℤ) = .one := by
        intro i hi
        rw [show p0 + 11 + i = p0 + (11 + i) by omega, hcell_action (11 + i) (by rw [hact_len]; omega)]
        have h1 : ((encodeAction (Action.step q' inDir nw1 d1 nw2 d2)).drop 11)[i]'(by rw [List.length_drop, hact_len]; omega) =
            (encodeAction (Action.step q' inDir nw1 d1 nw2 d2))[11 + i]'(by rw [hact_len]; omega) := List.getElem_drop
        rw [← h1]; simp only [haction_q']
        rw [List.getElem_append_left (by rw [List.length_replicate]; exact hi), List.getElem_replicate]
      have hT0_sep : T0 ((p0 + 11 + q'.val : ℕ) : ℤ) = .sep := by
        rw [show p0 + 11 + q'.val = p0 + (11 + q'.val) by omega, hcell_action (11 + q'.val) (by rw [hact_len]; omega)]
        have h1 : ((encodeAction (Action.step q' inDir nw1 d1 nw2 d2)).drop 11)[q'.val]'(by rw [List.length_drop, hact_len]; omega) =
            (encodeAction (Action.step q' inDir nw1 d1 nw2 d2))[11 + q'.val]'(by rw [hact_len]; omega) := List.getElem_drop
        rw [← h1]; simp [haction_q']
      have hcopy : ∀ (k : ℕ), k ≤ q'.val →
          U.runFrom x (.running .copyQ ih' (vec5 ((p0 + 11 : ℕ) : ℤ) h1' h2' 0 h4)
            (vec5 T0 T1' T2' T3 t4) hw2 tw2) k =
            .running .copyQ ih' (vec5 ((p0 + 11 + k : ℕ) : ℤ) h1' h2' (k : ℤ) h4)
              (vec5 T0 T1' T2' (stateTape (max q.val k) optB) t4) hw2 tw2 ∧
          ∀ m ≤ k,
            let cfg := U.runFrom x (.running .copyQ ih' (vec5 ((p0 + 11 : ℕ) : ℤ) h1' h2' 0 h4)
              (vec5 T0 T1' T2' T3 t4) hw2 tw2) m
            cfg.virtSpaceAt ≤ S ∧ cfg.h2 = hw2 := by
        intro k
        induction k with
        | zero =>
            intro _
            refine ⟨by simp [MultiTM.runFrom, T3], fun m hm => ?_⟩
            have hm0 : m = 0 := by omega
            subst hm0
            exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) h1'S h2'S (by omega) h4S, rfl⟩
        | succ k ihk =>
            intro hk
            rcases ihk (by omega) with ⟨hrk, hspk⟩
            have hne3 : stateTape (max q.val k) optB (k : ℤ) ≠ .bound := by
              unfold stateTape; rw [if_neg (by omega)]
              by_cases h1 : 0 ≤ (k : ℤ) ∧ (k : ℤ) < ((max q.val k : ℕ) : ℤ)
              · rw [if_pos h1]; decide
              · rw [if_neg h1]
                cases optB with
                | none => dsimp only; decide
                | some B =>
                    dsimp only [boundCompat] at hB_q' ⊢
                    rw [if_neg (by omega)]; decide
            have hupd3 : Function.update (stateTape (max q.val k) optB) (k : ℤ) .one =
                stateTape (max q.val (k + 1)) optB := by
              funext p; by_cases hp : p = (k : ℤ)
              · subst hp; rw [Function.update_self, stateTape_lt (by omega)]
              · rw [Function.update_of_ne hp]; unfold stateTape
                by_cases hm : p = -1
                · rw [if_pos hm, if_pos hm]
                · rw [if_neg hm, if_neg hm]
                  have hiff : (0 ≤ p ∧ p < ((max q.val k : ℕ) : ℤ)) ↔ (0 ≤ p ∧ p < ((max q.val (k + 1) : ℕ) : ℤ)) := by
                    by_cases hlt : k < q.val <;> omega
                  rw [if_congr hiff rfl rfl]
            have hst : U.step x (.running .copyQ ih' (vec5 ((p0 + 11 + k : ℕ) : ℤ) h1' h2' (k : ℤ) h4)
                (vec5 T0 T1' T2' (stateTape (max q.val k) optB) t4) hw2 tw2) =
                .running .copyQ ih' (vec5 ((p0 + 11 + (k + 1) : ℕ) : ℤ) h1' h2' ((k + 1 : ℕ) : ℤ) h4)
                  (vec5 T0 T1' T2' (stateTape (max q.val (k + 1)) optB) t4) hw2 tw2 := by
              have hq1k := hT0_q1 k (by omega)
              rw [MultiTM.step_vec5 (hδ := by
                dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hq1k, hne3, ↓reduceIte]; rfl)]
              simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hq1k, hupd3]
              congr 1
            constructor
            · rw [show k + 1 = k + 1 from rfl, MultiTM.runFrom_add, hrk, MultiTM.runFrom_one, hst]
            · intro m hm
              by_cases hm1 : m ≤ k
              · exact hspk m hm1
              · have hmeq : m = k + 1 := by omega
                subst hmeq; rw [MultiTM.runFrom_add, hrk, MultiTM.runFrom_one, hst]
                exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) h1'S h2'S (by omega) h4S, rfl⟩
      have hcopy_end : U.step x (.running .copyQ ih' (vec5 ((p0 + 11 + q'.val : ℕ) : ℤ) h1' h2' (q'.val : ℤ) h4)
          (vec5 T0 T1' T2' (stateTape (max q.val q'.val) optB) t4) hw2 tw2) =
          .running .eraseQ ih' (vec5 ((p0 + 11 + q'.val : ℕ) : ℤ) h1' h2' (q'.val : ℤ) h4)
            (vec5 T0 T1' T2' (stateTape (max q.val q'.val) optB) t4) hw2 tw2 := by
        rw [MultiTM.step_vec5 (hδ := by
          dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hT0_sep]; rfl)]
        simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hT0_sep]
      -- Erase leftover `.one`s on Tape 3 from `q'.val` to `max q.val q'.val` (`max q.val q'.val - q'.val + 1` steps).
      let eraseTape : ℕ → ℤ → MSym := fun j p =>
        if (q'.val : ℤ) ≤ p ∧ p < (j : ℤ) then .blank else stateTape (max q.val q'.val) optB p
      have herase : ∀ (rem j : ℕ), q'.val ≤ j → j + rem = max q.val q'.val →
          U.runFrom x (.running .eraseQ ih' (vec5 ((p0 + 11 + q'.val : ℕ) : ℤ) h1' h2' (j : ℤ) h4)
            (vec5 T0 T1' T2' (eraseTape j) t4) hw2 tw2) (rem + 1) =
            .running .rewindAll ih' (vec5 ((p0 + 11 + q'.val : ℕ) : ℤ) h1' h2' ((max q.val q'.val : ℕ) : ℤ) h4)
              (vec5 T0 T1' T2' (stateTape q'.val optB) t4) hw2 tw2 ∧
          ∀ m ≤ rem + 1,
            let cfg := U.runFrom x (.running .eraseQ ih' (vec5 ((p0 + 11 + q'.val : ℕ) : ℤ) h1' h2' (j : ℤ) h4)
              (vec5 T0 T1' T2' (eraseTape j) t4) hw2 tw2) m
            cfg.virtSpaceAt ≤ S ∧ cfg.h2 = hw2 := by
        intro rem
        induction rem with
        | zero =>
            intro j hj hsum
            have hjeq : j = max q.val q'.val := by omega
            subst hjeq
            have hT3_fin : eraseTape (max q.val q'.val) = stateTape q'.val optB := by
              funext p; dsimp only [eraseTape]; unfold stateTape
              by_cases hm : p = -1
              · rw [if_neg (by omega), if_pos hm, if_pos hm]
              · rw [if_neg hm, if_neg hm]
                by_cases h1 : (q'.val : ℤ) ≤ p ∧ p < ((max q.val q'.val : ℕ) : ℤ)
                · rw [if_pos h1, if_neg (by omega)]
                  cases optB with
                  | none => rfl
                  | some B =>
                      dsimp only [boundCompat] at hB_q hB_q' ⊢
                      rw [if_neg (by omega)]
                · rw [if_neg h1]
                  have hiff : (0 ≤ p ∧ p < ((max q.val q'.val : ℕ) : ℤ)) ↔ (0 ≤ p ∧ p < (q'.val : ℤ)) := by omega
                  rw [if_congr hiff rfl rfl]
            have hB_max : boundCompat optB (max q.val q'.val) := by
              cases optB with | none => trivial | some B => dsimp only [boundCompat] at hB_q hB_q' ⊢; omega
            have hbl : eraseTape (max q.val q'.val) ((max q.val q'.val : ℕ) : ℤ) = .blank := by
              dsimp only [eraseTape]; rw [if_neg (by omega), stateTape_eq hB_max]
            have hst : U.step x (.running .eraseQ ih' (vec5 ((p0 + 11 + q'.val : ℕ) : ℤ) h1' h2' ((max q.val q'.val : ℕ) : ℤ) h4)
                (vec5 T0 T1' T2' (eraseTape (max q.val q'.val)) t4) hw2 tw2) =
                .running .rewindAll ih' (vec5 ((p0 + 11 + q'.val : ℕ) : ℤ) h1' h2' ((max q.val q'.val : ℕ) : ℤ) h4)
                  (vec5 T0 T1' T2' (stateTape q'.val optB) t4) hw2 tw2 := by
              rw [MultiTM.step_vec5 (hδ := by
                dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hbl]; rfl)]
              simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq]
              rw [update_of_eq hbl, hT3_fin]
            constructor
            · rw [Nat.zero_add, MultiTM.runFrom_one]; exact hst
            · intro m hm
              cases m with
              | zero => exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) h1'S h2'S (by omega) h4S, rfl⟩
              | succ m =>
                  have hm0 : m = 0 := by omega
                  subst hm0; rw [MultiTM.runFrom_one, hst]
                  exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) h1'S h2'S (by omega) h4S, rfl⟩
        | succ rem ihr =>
            intro j hj hsum
            have hone : eraseTape j (j : ℤ) = .one := by
              dsimp only [eraseTape]; rw [if_neg (by omega), stateTape_lt (by omega)]
            have hupd : Function.update (eraseTape j) (j : ℤ) .blank = eraseTape (j + 1) := by
              funext p; by_cases hp : p = (j : ℤ)
              · subst hp; rw [Function.update_self]; dsimp only [eraseTape]; rw [if_pos (by omega)]
              · rw [Function.update_of_ne hp]; dsimp only [eraseTape]
                have hiff : ((q'.val : ℤ) ≤ p ∧ p < (j : ℤ)) ↔ ((q'.val : ℤ) ≤ p ∧ p < ((j + 1 : ℕ) : ℤ)) := by omega
                rw [if_congr hiff rfl rfl]
            have hst : U.step x (.running .eraseQ ih' (vec5 ((p0 + 11 + q'.val : ℕ) : ℤ) h1' h2' (j : ℤ) h4)
                (vec5 T0 T1' T2' (eraseTape j) t4) hw2 tw2) =
                .running .eraseQ ih' (vec5 ((p0 + 11 + q'.val : ℕ) : ℤ) h1' h2' ((j + 1 : ℕ) : ℤ) h4)
                  (vec5 T0 T1' T2' (eraseTape (j + 1)) t4) hw2 tw2 := by
              rw [MultiTM.step_vec5 (hδ := by
                dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hone]; rfl)]
              simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, hupd]
              congr 1
            rcases ihr (j + 1) (by omega) (by omega) with ⟨hr, hsp⟩
            constructor
            · change U.runFrom x (U.step x _) (rem + 1) = _; rw [hst]; exact hr
            · intro m hm
              cases m with
              | zero => exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) h1'S h2'S (by omega) h4S, rfl⟩
              | succ m =>
                  change (U.runFrom x (U.step x _) m).virtSpaceAt ≤ S ∧ (U.runFrom x (U.step x _) m).h2 = hw2
                  rw [hst]; exact hsp m (by omega)
      -- Rewind Tape 0 and Tape 3 simultaneously back to `-1` and step both to `0`.
      have hnb0 : ∀ p : ℤ, 0 ≤ p → p ≤ (L.length : ℤ) → T0 p ≠ .bound := by
        intro p hp1 hp2
        dsimp only [T0]
        by_cases hlt : p.toNat < L.length
        · have hpeq : p = (p.toNat : ℤ) := by omega
          rw [hpeq, tableTape_at hlt]
          rcases encodeTable_valid M (L[p.toNat]'hlt) (List.getElem_mem hlt) with h | h | h <;> rw [h] <;> decide
        · have hpeq : p = (L.length : ℤ) := by omega
          rw [hpeq, tableTape_at_len hB_L]; decide
      have hnb3 : ∀ p : ℤ, 0 ≤ p → p ≤ (L.length : ℤ) → stateTape q'.val optB p ≠ .bound := by
        intro p hp1 hp2
        unfold stateTape; rw [if_neg (by omega)]
        by_cases h1 : 0 ≤ p ∧ p < (q'.val : ℤ)
        · rw [if_pos h1]; decide
        · rw [if_neg h1]
          cases optB with
          | none => dsimp only; decide
          | some B =>
              dsimp only [boundCompat, L] at hB_L hp2 ⊢
              rw [if_neg (by omega)]; decide
      have hrewAll : ∀ (steps : ℕ) (a0 a3 : ℤ),
          -1 ≤ a0 → a0 ≤ (L.length : ℤ) → -1 ≤ a3 → a3 ≤ (L.length : ℤ) →
          steps = max (a0 + 1).toNat (a3 + 1).toNat →
          U.runFrom x (.running .rewindAll ih' (vec5 a0 h1' h2' a3 h4)
            (vec5 T0 T1' T2' (stateTape q'.val optB) t4) hw2 tw2) (steps + 1) =
            .running (if bounded then .cntInc else .simStart) ih' (vec5 0 h1' h2' 0 h4)
              (vec5 T0 T1' T2' (stateTape q'.val optB) t4) hw2 tw2 ∧
          ∀ m ≤ steps + 1,
            let cfg := U.runFrom x (.running .rewindAll ih' (vec5 a0 h1' h2' a3 h4)
              (vec5 T0 T1' T2' (stateTape q'.val optB) t4) hw2 tw2) m
            cfg.virtSpaceAt ≤ S ∧ cfg.h2 = hw2 := by
        intro steps
        induction steps with
        | zero =>
            intro a0 a3 ha0 ha0' ha3 ha3' hmax
            have h0eq : a0 = -1 := by omega
            have h3eq : a3 = -1 := by omega
            subst h0eq h3eq
            have hst : U.step x (.running .rewindAll ih' (vec5 (-1) h1' h2' (-1) h4)
                (vec5 T0 T1' T2' (stateTape q'.val optB) t4) hw2 tw2) =
                .running (if bounded then .cntInc else .simStart) ih' (vec5 0 h1' h2' 0 h4)
                  (vec5 T0 T1' T2' (stateTape q'.val optB) t4) hw2 tw2 := by
              have h0neg : T0 (-1) = .bound := tableTape_neg1 L optB
              have h3neg : stateTape q'.val optB (-1) = .bound := stateTape_neg1 q'.val optB
              rw [MultiTM.step_vec5 (hδ := by
                dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [h0neg, h3neg, and_self, ↓reduceIte]; rfl)]
              simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq h0neg, update_of_eq h3neg]
              congr 1
            constructor
            · rw [Nat.zero_add, MultiTM.runFrom_one]; exact hst
            · intro m hm
              cases m with
              | zero => exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) h1'S h2'S (by omega) h4S, rfl⟩
              | succ m =>
                  have hm0 : m = 0 := by omega
                  subst hm0; rw [MultiTM.runFrom_one, hst]
                  exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) h1'S h2'S (by omega) h4S, rfl⟩
        | succ steps ihs =>
            intro a0 a3 ha0 ha0' ha3 ha3' hmax
            have hb0_iff : T0 a0 = .bound ↔ a0 = -1 :=
              ⟨fun h => by by_contra hne; exact hnb0 a0 (by omega) ha0' h, fun h => by dsimp only [T0]; rw [h, tableTape_neg1]⟩
            have hb3_iff : stateTape q'.val optB a3 = .bound ↔ a3 = -1 :=
              ⟨fun h => by by_contra hne; exact hnb3 a3 (by omega) ha3' h, fun h => by rw [h, stateTape_neg1]⟩
            have hnotboth : ¬ (T0 a0 = .bound ∧ stateTape q'.val optB a3 = .bound) := by
              intro ⟨h1, h2⟩; rw [hb0_iff] at h1; rw [hb3_iff] at h2; omega
            let a0' : ℤ := if a0 = -1 then -1 else a0 - 1
            let a3' : ℤ := if a3 = -1 then -1 else a3 - 1
            have hst : U.step x (.running .rewindAll ih' (vec5 a0 h1' h2' a3 h4)
                (vec5 T0 T1' T2' (stateTape q'.val optB) t4) hw2 tw2) =
                .running .rewindAll ih' (vec5 a0' h1' h2' a3' h4)
                  (vec5 T0 T1' T2' (stateTape q'.val optB) t4) hw2 tw2 := by
              rw [MultiTM.step_vec5 (hδ := by
                dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hnotboth, ↓reduceIte]; rfl)]
              simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq]
              congr 1; apply vec5_eq _ rfl rfl _ rfl
              · by_cases h1 : a0 = -1 <;> (simp only [hb0_iff]; simp [h1, a0'])
              · by_cases h3 : a3 = -1 <;> (simp only [hb3_iff]; simp [h3, a3'])
            rcases ihs a0' a3' (by dsimp only [a0']; split_ifs <;> omega)
                (by dsimp only [a0']; split_ifs <;> omega)
                (by dsimp only [a3']; split_ifs <;> omega)
                (by dsimp only [a3']; split_ifs <;> omega)
                (by dsimp only [a0', a3']; split_ifs <;> omega) with ⟨hr, hsp⟩
            constructor
            · change U.runFrom x (U.step x _) (steps + 1) = _; rw [hst]; exact hr
            · intro m hm
              cases m with
              | zero => exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) h1'S h2'S (by omega) h4S, rfl⟩
              | succ m =>
                  change (U.runFrom x (U.step x _) m).virtSpaceAt ≤ S ∧ (U.runFrom x (U.step x _) m).h2 = hw2
                  rw [hst]; exact hsp m (by omega)
      -- Chain all sub-phases together cleanly!
      rcases hrewQ q.val (le_refl _) with ⟨hr_rewQ, hsp_rewQ⟩
      rcases hcopy q'.val (le_refl _) with ⟨hr_copy, hsp_copy⟩
      have her0 : eraseTape q'.val = stateTape (max q.val q'.val) optB := by
        funext p; dsimp only [eraseTape]; rw [if_neg (by omega)]
      rcases herase (max q.val q'.val - q'.val) q'.val (le_refl _) (by omega) with ⟨hr_er, hsp_er⟩
      rw [her0] at hr_er hsp_er
      let rewSteps := max (p0 + 11 + q'.val + 1) (max q.val q'.val + 1)
      rcases hrewAll rewSteps ((p0 + 11 + q'.val : ℕ) : ℤ) ((max q.val q'.val : ℕ) : ℤ)
          (by omega) (by omega) (by omega) (by omega) (by dsimp only [rewSteps]; omega) with ⟨hr_rewAll, hsp_rewAll⟩
      let c1 := s_lk + 1
      let c2 := c1 + 2
      let c3 := c2 + 2
      let c4 := c3 + 2
      let c5 := c4 + 2
      let c6 := c5 + 2
      let c7 := c6 + (q.val + 2)
      let c8 := c7 + q'.val
      let c9 := c8 + 1
      let c10 := c9 + (max q.val q'.val - q'.val + 1)
      let c_tot := c10 + (rewSteps + 1)
      have hC1 : U.runFrom x (.running .simStart ih (vec5 0 h1 h2 0 h4) (vec5 T0 T1 T2 T3 t4) hw2 tw2) c1 =
          .running .readInDir0 ih (vec5 ((p0 + 1 : ℕ) : ℤ) h1 h2 (q.val : ℤ) h4) (vec5 T0 T1 T2 T3 t4) hw2 tw2 := by
        dsimp only [c1]; rw [MultiTM.runFrom_add, hrun_lk, MultiTM.runFrom_one, h_tag]
      have hC2 : U.runFrom x (.running .simStart ih (vec5 0 h1 h2 0 h4) (vec5 T0 T1 T2 T3 t4) hw2 tw2) c2 =
          .running .readW1_0 ih' (vec5 ((p0 + 3 : ℕ) : ℤ) h1 h2 (q.val : ℤ) h4) (vec5 T0 T1 T2 T3 t4) hw2 tw2 := by
        dsimp only [c2]; rw [MultiTM.runFrom_add, hC1]; exact h_inDir.1
      have hC3 : U.runFrom x (.running .simStart ih (vec5 0 h1 h2 0 h4) (vec5 T0 T1 T2 T3 t4) hw2 tw2) c3 =
          .running .readD1_0 ih' (vec5 ((p0 + 5 : ℕ) : ℤ) h1 h2 (q.val : ℤ) h4) (vec5 T0 T1' T2 T3 t4) hw2 tw2 := by
        dsimp only [c3]; rw [MultiTM.runFrom_add, hC2]; exact h_w1.1
      have hC4 : U.runFrom x (.running .simStart ih (vec5 0 h1 h2 0 h4) (vec5 T0 T1 T2 T3 t4) hw2 tw2) c4 =
          .running .readW2_0 ih' (vec5 ((p0 + 7 : ℕ) : ℤ) h1' h2 (q.val : ℤ) h4) (vec5 T0 T1' T2 T3 t4) hw2 tw2 := by
        dsimp only [c4]; rw [MultiTM.runFrom_add, hC3]; exact h_d1.1
      have hC5 : U.runFrom x (.running .simStart ih (vec5 0 h1 h2 0 h4) (vec5 T0 T1 T2 T3 t4) hw2 tw2) c5 =
          .running .readD2_0 ih' (vec5 ((p0 + 9 : ℕ) : ℤ) h1' h2 (q.val : ℤ) h4) (vec5 T0 T1' T2' T3 t4) hw2 tw2 := by
        dsimp only [c5]; rw [MultiTM.runFrom_add, hC4]; exact h_w2.1
      have hC6 : U.runFrom x (.running .simStart ih (vec5 0 h1 h2 0 h4) (vec5 T0 T1 T2 T3 t4) hw2 tw2) c6 =
          .running .rewindQForCopy ih' (vec5 ((p0 + 11 : ℕ) : ℤ) h1' h2' (q.val : ℤ) h4) (vec5 T0 T1' T2' T3 t4) hw2 tw2 := by
        dsimp only [c6]; rw [MultiTM.runFrom_add, hC5]; exact h_d2.1
      have hC7 : U.runFrom x (.running .simStart ih (vec5 0 h1 h2 0 h4) (vec5 T0 T1 T2 T3 t4) hw2 tw2) c7 =
          .running .copyQ ih' (vec5 ((p0 + 11 : ℕ) : ℤ) h1' h2' 0 h4) (vec5 T0 T1' T2' T3 t4) hw2 tw2 := by
        dsimp only [c7]; rw [MultiTM.runFrom_add, hC6]; exact hr_rewQ
      have hC8 : U.runFrom x (.running .simStart ih (vec5 0 h1 h2 0 h4) (vec5 T0 T1 T2 T3 t4) hw2 tw2) c8 =
          .running .copyQ ih' (vec5 ((p0 + 11 + q'.val : ℕ) : ℤ) h1' h2' (q'.val : ℤ) h4)
            (vec5 T0 T1' T2' (stateTape (max q.val q'.val) optB) t4) hw2 tw2 := by
        dsimp only [c8]; rw [MultiTM.runFrom_add, hC7]; exact hr_copy
      have hC9 : U.runFrom x (.running .simStart ih (vec5 0 h1 h2 0 h4) (vec5 T0 T1 T2 T3 t4) hw2 tw2) c9 =
          .running .eraseQ ih' (vec5 ((p0 + 11 + q'.val : ℕ) : ℤ) h1' h2' (q'.val : ℤ) h4)
            (vec5 T0 T1' T2' (stateTape (max q.val q'.val) optB) t4) hw2 tw2 := by
        dsimp only [c9]; rw [MultiTM.runFrom_add, hC8, MultiTM.runFrom_one, hcopy_end]
      have hC10 : U.runFrom x (.running .simStart ih (vec5 0 h1 h2 0 h4) (vec5 T0 T1 T2 T3 t4) hw2 tw2) c10 =
          .running .rewindAll ih' (vec5 ((p0 + 11 + q'.val : ℕ) : ℤ) h1' h2' ((max q.val q'.val : ℕ) : ℤ) h4)
            (vec5 T0 T1' T2' (stateTape q'.val optB) t4) hw2 tw2 := by
        dsimp only [c10]; rw [MultiTM.runFrom_add, hC9]; exact hr_er
      refine ⟨c_tot, by dsimp only [c_tot, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, rewSteps, p0, L] at hs_lk hlen hq_le_L hq'_le_L ⊢; omega, ?_, ?_⟩
      · change U.runFrom x (.running .simStart ih (vec5 0 h1 h2 0 h4) (vec5 T0 T1 T2 T3 t4) hw2 tw2) c_tot =
          .running (if bounded then .cntInc else .simStart) ih' (vec5 0 h1' h2' 0 h4)
            (vec5 T0 T1' T2' (stateTape q'.val optB) t4) hw2 tw2
        dsimp only [c_tot]; rw [MultiTM.runFrom_add, hC10]; exact hr_rewAll
      · intro m hm
        change let cfg := U.runFrom x (.running .simStart ih (vec5 0 h1 h2 0 h4) (vec5 T0 T1 T2 T3 t4) hw2 tw2) m
          cfg.virtSpaceAt ≤ S ∧ cfg.h2 = hw2
        by_cases hA : m ≤ s_lk
        · exact hsp_lk m hA
        · by_cases hB1 : m ≤ c1
          · have heq : m = c1 := by dsimp only [c1] at hB1 ⊢; omega
            subst heq; rw [hC1]; exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) h1S h2S (by omega) h4S, rfl⟩
          · by_cases hB2 : m ≤ c2
            · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show c1 ≤ m by omega)
              rw [MultiTM.runFrom_add, hC1]; exact h_inDir.2 r (by dsimp only [c2] at hB2; omega)
            · by_cases hB3 : m ≤ c3
              · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show c2 ≤ m by omega)
                rw [MultiTM.runFrom_add, hC2]; exact h_w1.2 r (by dsimp only [c3] at hB3; omega)
              · by_cases hB4 : m ≤ c4
                · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show c3 ≤ m by omega)
                  rw [MultiTM.runFrom_add, hC3]; exact h_d1.2 r (by dsimp only [c4] at hB4; omega)
                · by_cases hB5 : m ≤ c5
                  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show c4 ≤ m by omega)
                    rw [MultiTM.runFrom_add, hC4]; exact h_w2.2 r (by dsimp only [c5] at hB5; omega)
                  · by_cases hB6 : m ≤ c6
                    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show c5 ≤ m by omega)
                      rw [MultiTM.runFrom_add, hC5]; exact h_d2.2 r (by dsimp only [c6] at hB6; omega)
                    · by_cases hB7 : m ≤ c7
                      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show c6 ≤ m by omega)
                        rw [MultiTM.runFrom_add, hC6]; exact hsp_rewQ r (by dsimp only [c7] at hB7; omega)
                      · by_cases hB8 : m ≤ c8
                        · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show c7 ≤ m by omega)
                          rw [MultiTM.runFrom_add, hC7]; exact hsp_copy r (by dsimp only [c8] at hB8; omega)
                        · by_cases hB9 : m ≤ c9
                          · have heq : m = c9 := by dsimp only [c9] at hB9 ⊢; omega
                            subst heq; rw [hC9]; exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) h1'S h2'S (by omega) h4S, rfl⟩
                          · by_cases hB10 : m ≤ c10
                            · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show c9 ≤ m by omega)
                              rw [MultiTM.runFrom_add, hC9]; exact hsp_er r (by dsimp only [c10] at hB10; omega)
                            · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show c10 ≤ m by omega)
                              rw [MultiTM.runFrom_add, hC10]; exact hsp_rewAll r (by dsimp only [c_tot] at hm; omega)

/-! ### Unbounded Universal Simulator (`univMulti false`) & Concrete Time Hierarchy Theorem -/

/-- Unbounded universal simulation theorem: if `M` halts on `x = padTM M padLen` within `T` steps
returning `out`, then `univMulti false` halts on `x` returning `out` within
`≤ (6 * (encodeTable M).length + 25) * (T + 1) + 4 * (encodeTable M).length + 10` virtual steps
and virtual space `≤ (encodeTable M).length + T + 2` (completely independent of `padLen`!). -/
theorem univMulti_false_sim (M : DetTM) (padLen T : ℕ) (out : Bool)
    (hhalt : M.haltsWithIn (padTM M padLen) T out) :
    let U := univMulti false
    let x := padTM M padLen
    let L := encodeTable M
    ∃ s ≤ (6 * L.length + 25) * (T + 1) + 4 * L.length + 10,
      (U.runFrom x (.running U.q₀ 0 (fun _ => 0) (fun _ _ => .blank) 0 (fun _ => .blank)) s).output? =
        some out ∧
      ∀ m ≤ s,
        (U.runFrom x (.running U.q₀ 0 (fun _ => 0) (fun _ _ => .blank) 0 (fun _ => .blank)) m).virtSpaceAt ≤
          L.length + T + 2 ∧
        (U.runFrom x (.running U.q₀ 0 (fun _ => 0) (fun _ _ => .blank) 0 (fun _ => .blank)) m).h2 = 0 := by
  dsimp only
  let U := univMulti false
  let x := padTM M padLen
  let L := encodeTable M
  let S := L.length + T + 2
  change ∃ s ≤ (6 * L.length + 25) * (T + 1) + 4 * L.length + 10,
    (U.runFrom x (.running U.q₀ 0 (fun _ => 0) (fun _ _ => .blank) 0 (fun _ => .blank)) s).output? =
      some out ∧
    ∀ m ≤ s,
      (U.runFrom x (.running U.q₀ 0 (fun _ => 0) (fun _ _ => .blank) 0 (fun _ => .blank)) m).virtSpaceAt ≤
        S ∧
      (U.runFrom x (.running U.q₀ 0 (fun _ => 0) (fun _ _ => .blank) 0 (fun _ => .blank)) m).h2 = 0
  -- First 2 steps: `.init0` -> `.unbMarkNeg` -> `.loadStepIn` setting `.bound` at `-1` on T0, T3.
  have hvec0 : (fun _ : Fin 5 => (0 : ℤ)) = vec5 0 0 0 0 0 := by funext j; fin_cases j <;> rfl
  have hbl5 : (fun (_ : Fin 5) (_ : ℤ) => MSym.blank) =
      vec5 (fun _ => .blank) (fun _ => .blank) (fun _ => .blank) (fun _ => .blank) (fun _ => .blank) := by
    funext j p; fin_cases j <;> rfl
  have hup_bl : Function.update (fun _ : ℤ => MSym.blank) 0 .blank = (fun _ => .blank) :=
    update_of_eq rfl
  have hup_wbl : Function.update (fun _ : ℤ => WorkSym.blank) 0 .blank = (fun _ => .blank) :=
    update_of_eq rfl
  have hup0 : Function.update (fun _ : ℤ => MSym.blank) (-1) .bound = tableTape [] none := by
    funext p; by_cases hp : p = -1 <;> simp [Function.update, tableTape, hp]
  have hup3 : Function.update (fun _ : ℤ => MSym.blank) (-1) .bound = stateTape 0 none := by
    funext p; by_cases hp : p = -1 <;> simp [Function.update, stateTape, hp]
  have hinit1 : U.step x (.running .init0 0 (vec5 0 0 0 0 0)
      (vec5 (fun _ => .blank) (fun _ => .blank) (fun _ => .blank) (fun _ => .blank) (fun _ => .blank))
      0 (fun _ => .blank)) =
      .running .unbMarkNeg 0 (vec5 (-1) 0 0 (-1) 0)
        (vec5 (fun _ => .blank) (fun _ => .blank) (fun _ => .blank) (fun _ => .blank) (fun _ => .blank))
        0 (fun _ => .blank) := by
    rw [MultiTM.step_vec5 (hδ := by
      dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
      simp only [Bool.false_eq_true, ↓reduceIte]; rfl)]
    simp only [DetTM.moveInput, DetTM.moveWork, hup_bl, hup_wbl]
    congr 1
  have hinit2 : U.step x (.running .unbMarkNeg 0 (vec5 (-1) 0 0 (-1) 0)
      (vec5 (fun _ => .blank) (fun _ => .blank) (fun _ => .blank) (fun _ => .blank) (fun _ => .blank))
      0 (fun _ => .blank)) =
      .running .loadStepIn 0 (vec5 0 0 0 0 0)
        (vec5 (tableTape [] none) (simWorkTape (fun _ => .blank) none)
          (simWorkTape (fun _ => .blank) none) (stateTape 0 none) (fun _ => .blank))
        0 (fun _ => .blank) := by
    rw [MultiTM.step_vec5 (hδ := by dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4])]
    simp only [DetTM.moveInput, DetTM.moveWork, hup_bl, hup_wbl]
    congr 1; exact vec5_eq hup0 rfl rfl hup3 rfl
  -- Load phase
  rcases univ_load_spec false M padLen none trivial
      (simWorkTape (fun _ => .blank) none) (simWorkTape (fun _ => .blank) none)
      (stateTape 0 none) (fun _ => .blank) 0 (fun _ => .blank) with ⟨s_ld, hs_ld, hr_ld, hsp_ld⟩
  simp only [Bool.false_eq_true, ↓reduceIte] at hr_ld
  -- Main simulation induction over remaining steps `rem` of `M`.
  have hloop : ∀ (rem : ℕ) (q : Fin M.numStates) (ih : ℕ) (h1 h2 : ℤ) (t1 t2 : ℤ → WorkSym),
      h1.natAbs + rem ≤ T → h2.natAbs + rem ≤ T →
      (M.runFrom x (.running q ih h1 t1 h2 t2) rem).output? = some out →
      ∃ s ≤ rem * (6 * L.length + 25),
        (U.runFrom x (.running .simStart ih (vec5 0 h1 h2 0 0)
          (vec5 (tableTape L none) (simWorkTape t1 none) (simWorkTape t2 none)
            (stateTape q.val none) (fun _ => .blank)) 0 (fun _ => .blank)) s).output? = some out ∧
        ∀ m ≤ s,
          let cfg := U.runFrom x (.running .simStart ih (vec5 0 h1 h2 0 0)
            (vec5 (tableTape L none) (simWorkTape t1 none) (simWorkTape t2 none)
              (stateTape q.val none) (fun _ => .blank)) 0 (fun _ => .blank)) m
          cfg.virtSpaceAt ≤ S ∧ cfg.h2 = 0 := by
    intro rem
    induction rem with
    | zero =>
        intro q ih h1 h2 t1 t2 _ _ hh
        simp [DetTM.runFrom, DetTM.Config.output?] at hh
    | succ rem ihr =>
        intro q ih h1 h2 t1 t2 hh1 hh2 hh
        have hstep := univ_sim_one_step false M x none q ih h1 h2 0 t1 t2 (fun _ => .blank)
          0 (fun _ => .blank) S trivial trivial trivial (by dsimp only [S, L]; omega)
          (by dsimp only [S]; omega) (by dsimp only [S]; omega) (by dsimp only [S]; omega)
        simp only [Bool.false_eq_true, ↓reduceIte] at hstep
        cases hms : M.step x (.running q ih h1 t1 h2 t2) with
        | halted o' ih' h1' t1' h2' t2' =>
            rw [hms] at hstep
            have ho : o' = out := by
              rw [DetTM.runFrom, hms, DetTM.runFrom_halted] at hh
              exact Option.some.inj hh
            subst ho
            rcases hstep with ⟨s1, hs1, hout1, hsp1⟩
            refine ⟨s1, by nlinarith, hout1, hsp1⟩
        | running q' ih' h1' t1' h2' t2' =>
            rw [hms] at hstep
            have hh1' : h1'.natAbs ≤ h1.natAbs + 1 := by
              dsimp only [DetTM.step] at hms
              cases hδ : M.δ q (DetTM.readInput x ih) (t1 h1) (t2 h2) with
              | halt _ => rw [hδ] at hms; simp at hms
              | step _ _ _ d1 _ _ =>
                  rw [hδ] at hms; injection hms with _ _ hh1eq
                  rw [← hh1eq]; exact DetTM.moveWork_natAbs_le h1 d1
            have hh2' : h2'.natAbs ≤ h2.natAbs + 1 := by
              dsimp only [DetTM.step] at hms
              cases hδ : M.δ q (DetTM.readInput x ih) (t1 h1) (t2 h2) with
              | halt _ => rw [hδ] at hms; simp at hms
              | step _ _ _ _ _ d2 =>
                  rw [hδ] at hms; injection hms with _ _ _ _ hh2eq
                  rw [← hh2eq]; exact DetTM.moveWork_natAbs_le h2 d2
            rcases hstep (by dsimp only [S]; omega) (by dsimp only [S]; omega) with
              ⟨s1, hs1, hrun1, hsp1⟩
            have hh' : (M.runFrom x (.running q' ih' h1' t1' h2' t2') rem).output? = some out := by
              rw [DetTM.runFrom, hms] at hh; exact hh
            rcases ihr q' ih' h1' h2' t1' t2' (by omega) (by omega) hh' with ⟨s2, hs2, hrun2, hsp2⟩
            refine ⟨s1 + s2, by nlinarith, ?_, ?_⟩
            · rw [MultiTM.runFrom_add, hrun1]; exact hrun2
            · intro m hm
              by_cases hm1 : m ≤ s1
              · exact hsp1 m hm1
              · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show s1 ≤ m by omega)
                rw [MultiTM.runFrom_add, hrun1]; exact hsp2 r (by omega)
  rcases hloop T ⟨0, M.numStates_pos⟩ 0 0 0 (fun _ => .blank) (fun _ => .blank)
      (by omega) (by omega) hhalt with ⟨s_sim, hs_sim, hr_sim, hsp_sim⟩
  have h2s : U.runFrom x (.running .init0 0 (vec5 0 0 0 0 0)
      (vec5 (fun _ => .blank) (fun _ => .blank) (fun _ => .blank) (fun _ => .blank) (fun _ => .blank))
      0 (fun _ => .blank)) 2 =
      .running .loadStepIn 0 (vec5 0 0 0 0 0)
        (vec5 (tableTape [] none) (simWorkTape (fun _ => .blank) none)
          (simWorkTape (fun _ => .blank) none) (stateTape 0 none) (fun _ => .blank))
        0 (fun _ => .blank) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, MultiTM.runFrom_add, MultiTM.runFrom_one,
      MultiTM.runFrom_one, hinit1, hinit2]
  have hq0 : U.q₀ = .init0 := rfl
  refine ⟨2 + s_ld + s_sim, by nlinarith, ?_, ?_⟩
  · rw [hq0, hvec0, hbl5, MultiTM.runFrom_add, MultiTM.runFrom_add, h2s, hr_ld]
    exact hr_sim
  · intro m hm
    rw [hq0, hvec0, hbl5]
    cases m with
    | zero => exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by dsimp only [S]; omega) (by dsimp only [S]; omega)
        (by dsimp only [S]; omega) (by dsimp only [S]; omega) (by dsimp only [S]; omega), rfl⟩
    | succ m =>
        cases m with
        | zero =>
            rw [MultiTM.runFrom_one, hinit1]
            exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by dsimp only [S]; omega) (by dsimp only [S]; omega)
              (by dsimp only [S]; omega) (by dsimp only [S]; omega) (by dsimp only [S]; omega), rfl⟩
        | succ m =>
            rw [show m + 1 + 1 = 2 + m by omega, MultiTM.runFrom_add, h2s]
            by_cases hm1 : m ≤ s_ld
            · have ⟨h1a, h2a⟩ := hsp_ld m hm1
              exact ⟨by dsimp only [U, x, L, S] at h1a ⊢; omega, h2a⟩
            · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show s_ld ≤ m by omega)
              rw [MultiTM.runFrom_add, hr_ld]
              exact hsp_sim r (by omega)

/-- Concrete compiled universal time-bounded simulator (`DetTM`), passive on Work Tape 2. -/
noncomputable def univTimeDetTM : DetTM :=
  compileToTape1 (univMulti false)

lemma univTimeDetTM_tape2Passive : univTimeDetTM.Tape2Passive :=
  compileToTape1_tape2Passive univMulti_false_tape2Passive

/-- Concrete time-hierarchy diagonalizer machine built from a time-constructibility machine `C`
computing `1^{t₂(n)}` on Work Tape 2: runs `cleanTape1AndRewindInput C`, then clocks
`univTimeDetTM` for `t₂(n)` steps and flips its answer if it halts in time. -/
noncomputable def timeDiagTM (C : DetTM) : DetTM :=
  seqCompose (cleanTape1AndRewindInput C) (clockWithTape2 univTimeDetTM)

/-- **Concrete Deterministic Time Hierarchy Theorem (Hartmanis–Stearns 1965)**:
For any time-constructible `t₂ : ℕ → ℕ` and any `t₁ : ℕ → ℕ` such that for every constant `c`,
eventually `c * (t₁ n + n + 1)^2 < t₂ n`, there exists a concrete language `L` decided by an
explicit `DetTM` in `DTIME t₂` that is NOT in `DTIME t₁` — hence `DTIME t₁ ⊂ DTIME t₂`. -/
theorem concrete_time_hierarchy {t₁ t₂ : ℕ → ℕ}
    (ht₂ : IsTimeConstructible t₂)
    (hgap : ∀ c : ℕ, ∃ N : ℕ, ∀ n ≥ N, c * (t₁ n + n + 1) ^ 2 < t₂ n) :
    DTIME t₁ ⊂ DTIME t₂ := by
  -- First show `DTIME t₁ ⊆ DTIME t₂` (from `hgap 1`, `t₁ n ≤ t₂ n` eventually).
  have hsub : DTIME t₁ ⊆ DTIME t₂ := by
    obtain ⟨N, hN⟩ := hgap 1
    apply DTIME_mono
    refine ⟨1, N, fun n hn => ?_⟩
    have hlt := hN n hn
    have hle : t₁ n ≤ (t₁ n + n + 1) ^ 2 := by nlinarith
    omega
  -- Construct the concrete diagonalizer `D := timeDiagTM C` from `ht₂`.
  rcases ht₂ with ⟨C, c₀, hC⟩
  let D : DetTM := timeDiagTM C
  -- Helper: on any input `x`, `D` halts within `(14 * c₀ + 1) * t₂ x.length + (14 * c₀ + 22)` steps.
  have hD_halts : ∀ x : List Bool,
      ∃ t ≤ (14 * c₀ + 1) * t₂ x.length + (14 * c₀ + 22), (D.run x t).isHalted = true := by
    intro x
    rcases hC x with ⟨t_C, ht_C, hC_halt, hC_unary⟩
    rcases cleanTape1AndRewindInput_spec C x hC_halt with ⟨t_cl, ht_cl, out_cl, h1_cl, hrun_cl, _⟩
    obtain ⟨t₀, ht₀_le, ht₀_halt, ht₀_before⟩ := exists_first_halt (cleanTape1AndRewindInput C) x
      (by rw [hrun_cl]; rfl)
    have hrun_eq : (cleanTape1AndRewindInput C).run x t₀ =
        .halted out_cl 0 h1_cl (fun _ => .blank) (C.run x t_C).h2 (C.run x t_C).t2 := by
      rw [← hrun_cl]; exact ((cleanTape1AndRewindInput C).run_isHalted_mono x ht₀_le ht₀_halt).symm
    rcases hC_unary with ⟨hh2_eq, ht2_eq⟩
    rw [hh2_eq] at hrun_eq
    have hclk := clockWithTape2_halts_in (U := univTimeDetTM) x
      (ih0 := 0) (h10 := h1_cl) (t10 := fun _ => .blank) (B := t₂ x.length)
      (t20 := (C.run x t_C).t2) ht2_eq
    cases hcout : (clockWithTape2 univTimeDetTM).runFrom x
        (.running ⟨0, (clockWithTape2 univTimeDetTM).numStates_pos⟩ 0 h1_cl (fun _ => .blank)
          (t₂ x.length : ℤ) (C.run x t_C).t2) (t₂ x.length + 2) with
    | running _ _ _ _ _ _ => rw [hcout] at hclk; simp [DetTM.Config.isHalted] at hclk
    | halted o_clk _ _ _ _ _ =>
        have hcomp := seqCompose_spec (cleanTape1AndRewindInput C) (clockWithTape2 univTimeDetTM) x
          hrun_eq ht₀_before (by rw [hcout]; rfl)
        refine ⟨t₀ + (t₂ x.length + 2), by nlinarith, ?_⟩
        have hho : (D.run x (t₀ + (t₂ x.length + 2))).output? = some o_clk := hcomp.1
        cases hr : D.run x (t₀ + (t₂ x.length + 2)) with
        | running _ _ _ _ _ _ => rw [hr] at hho; simp [DetTM.Config.output?] at hho
        | halted _ _ _ _ _ _ => rfl
  -- Define the concrete diagonal language `L_D` decided by `D`.
  let L_D : BinLang := fun x => D.haltsWith x true
  have hL_in : L_D ∈ DTIME t₂ := by
    refine ⟨D, 14 * c₀ + 22, fun x => ?_⟩
    rcases hD_halts x with ⟨t, ht, hthalt⟩
    have hmono := D.run_isHalted_mono x (show t ≤ (14 * c₀ + 22) * t₂ x.length + (14 * c₀ + 22) by nlinarith) hthalt
    cases hr : D.run x ((14 * c₀ + 22) * t₂ x.length + (14 * c₀ + 22)) with
    | running _ _ _ _ _ _ =>
        rw [hr] at hmono
        have hbad := congrArg DetTM.Config.isHalted hmono
        rw [hthalt] at hbad; simp [DetTM.Config.isHalted] at hbad
    | halted out _ _ _ _ _ =>
        refine ⟨out, ?_, ?_⟩
        · unfold DetTM.haltsWithIn; rw [hr]; rfl
        · constructor
          · intro hout; subst hout; exact ⟨_, by unfold DetTM.haltsWithIn; rw [hr]; rfl⟩
          · intro hx
            exact DetTM.haltsWith_unique ⟨_, by unfold DetTM.haltsWithIn; rw [hr]; rfl⟩ hx
  -- Prove `L_D ∉ DTIME t₁` by diagonalizing on a sufficiently padded encoding of any purported decider `M`.
  have hL_not : L_D ∉ DTIME t₁ := by
    rintro ⟨M, cM, hM⟩
    let Llen := (encodeTable M).length
    let W := blockWidth 5
    -- Constant upper bound `K` so that for any `padLen`, the compiled simulator finishes in `< K * (t₁ n + n + 1)^2` steps!
    let K : ℕ := (16 * W + 8) * ((6 * Llen + 25) * (cM + 2) + 4 * Llen + 12) * (Llen + cM + 5) + 1
    obtain ⟨N, hN⟩ := hgap K
    let padLen := N
    let x := padTM M padLen
    have hx_ge : N ≤ x.length := by
      dsimp only [x, padLen]; rw [padTM_length]; omega
    have hgap_x : K * (t₁ x.length + x.length + 1) ^ 2 < t₂ x.length := hN x.length hx_ge
    -- `M` decides `L_D` on `x` in `T := cM * t₁ x.length + cM` steps with output `outM`.
    let T := cM * t₁ x.length + cM
    rcases hM x with ⟨outM, hM_halts, hM_iff⟩
    -- Simulate `M` on `x` with `univMulti false`, then compile to `univTimeDetTM`.
    rcases univMulti_false_sim M padLen T outM hM_halts with ⟨sv, hsv, hv_out, hv_sp⟩
    rcases compileToTape1_sim (univMulti false) x 0 0 (fun _ => .blank)
        (T := sv) (S := Llen + T + 2) (S₂ := 0) hv_out
        (fun t ht => (hv_sp t ht).1)
        (fun t ht => by rw [(hv_sp t ht).2]; simp) with ⟨sp, hsp, hp_out, _⟩
    -- Bound `sp < t₂ x.length`!
    have hsp_lt : sp < t₂ x.length := by
      have h1 : sv + 1 ≤ ((6 * Llen + 25) * (cM + 2) + 4 * Llen + 12) * (t₁ x.length + x.length + 1) := by
        have hT1 : T + 1 ≤ (cM + 2) * (t₁ x.length + x.length + 1) := by dsimp only [T]; nlinarith
        have hA : (6 * Llen + 25) * (T + 1) ≤ (6 * Llen + 25) * ((cM + 2) * (t₁ x.length + x.length + 1)) :=
          Nat.mul_le_mul_left _ hT1
        have hB : 4 * Llen + 11 ≤ (4 * Llen + 12) * (t₁ x.length + x.length + 1) := by nlinarith
        have hring : ((6 * Llen + 25) * (cM + 2) + 4 * Llen + 12) * (t₁ x.length + x.length + 1) =
            (6 * Llen + 25) * ((cM + 2) * (t₁ x.length + x.length + 1)) +
              (4 * Llen + 12) * (t₁ x.length + x.length + 1) := by ring
        dsimp only [Llen] at hA hB hring ⊢
        omega
      have h2 : Llen + T + 2 + 2 ≤ (Llen + cM + 5) * (t₁ x.length + x.length + 1) := by
        dsimp only [T]; nlinarith
      have hprod : (16 * W + 8) * (sv + 1) * (Llen + T + 2 + 2) ≤
          ((16 * W + 8) * ((6 * Llen + 25) * (cM + 2) + 4 * Llen + 12) * (Llen + cM + 5)) *
          (t₁ x.length + x.length + 1) ^ 2 := by
        have ha := Nat.mul_le_mul_left (16 * W + 8) h1
        have hb := Nat.mul_le_mul ha h2
        have hring : (16 * W + 8) * (((6 * Llen + 25) * (cM + 2) + 4 * Llen + 12) * (t₁ x.length + x.length + 1)) *
            ((Llen + cM + 5) * (t₁ x.length + x.length + 1)) =
            ((16 * W + 8) * ((6 * Llen + 25) * (cM + 2) + 4 * Llen + 12) * (Llen + cM + 5)) *
            (t₁ x.length + x.length + 1) ^ 2 := by ring
        omega
      have hsp_le : sp ≤ (16 * W + 8) * (sv + 1) * (Llen + T + 2 + 2) := hsp
      have hpos : 0 < (t₁ x.length + x.length + 1) ^ 2 := by nlinarith
      dsimp only [K] at hgap_x
      nlinarith
    -- Run `D` on `x` and show `D` outputs `!outM` using `DetTM.runFrom_shiftTape1` + `clockWithTape2_flips_on_halt`!
    rcases hC x with ⟨t_C, _, hC_halt, hC_unary⟩
    rcases cleanTape1AndRewindInput_spec C x hC_halt with ⟨t_cl, _, out_cl, h1_cl, hrun_cl, _⟩
    obtain ⟨t₀, ht₀_le, ht₀_halt, ht₀_before⟩ := exists_first_halt (cleanTape1AndRewindInput C) x
      (by rw [hrun_cl]; rfl)
    have hrun_eq : (cleanTape1AndRewindInput C).run x t₀ =
        .halted out_cl 0 h1_cl (fun _ => .blank) (C.run x t_C).h2 (C.run x t_C).t2 := by
      rw [← hrun_cl]; exact ((cleanTape1AndRewindInput C).run_isHalted_mono x ht₀_le ht₀_halt).symm
    rcases hC_unary with ⟨hh2_eq, ht2_eq⟩
    rw [hh2_eq] at hrun_eq
    -- Shift Tape 1 of `univTimeDetTM` by `h1_cl`!
    have hp_out' :
        (univTimeDetTM.runFrom x
          (.running ⟨0, univTimeDetTM.numStates_pos⟩ 0 0 (fun _ => .blank) 0 (fun _ => .blank)) sp).output? =
          some outM := hp_out
    have hp_out_shifted :
        (univTimeDetTM.runFrom x
          (.running ⟨0, univTimeDetTM.numStates_pos⟩ 0 h1_cl (fun _ => .blank) 0 (fun _ => .blank)) sp).output? =
          some outM := by
      have hsh := univTimeDetTM.runFrom_shiftTape1 x h1_cl
        (.running ⟨0, univTimeDetTM.numStates_pos⟩ 0 0 (fun _ => .blank) 0 (fun _ => .blank)) sp
      have hstart : (DetTM.Config.running ⟨0, univTimeDetTM.numStates_pos⟩ 0 0 (fun _ => .blank)
          0 (fun _ => .blank)).shiftTape1 h1_cl =
          .running ⟨0, univTimeDetTM.numStates_pos⟩ 0 h1_cl (fun _ => .blank) 0 (fun _ => .blank) := by
        simp [DetTM.Config.shiftTape1]
      rw [hstart] at hsh
      rw [hsh]
      cases hr : univTimeDetTM.runFrom x
          (.running ⟨0, univTimeDetTM.numStates_pos⟩ 0 0 (fun _ => .blank) 0 (fun _ => .blank)) sp with
      | running _ _ _ _ _ _ => rw [hr] at hp_out'; simp [DetTM.Config.output?] at hp_out'
      | halted o _ _ _ _ _ => rw [hr] at hp_out'; simpa [DetTM.Config.shiftTape1, DetTM.Config.output?] using hp_out'
    have hflip := clockWithTape2_flips_on_halt univTimeDetTM_tape2Passive x ht2_eq hsp_lt hp_out_shifted
    have hD_out := (seqCompose_spec (cleanTape1AndRewindInput C) (clockWithTape2 univTimeDetTM) x
      hrun_eq ht₀_before hflip).1
    have hD_hw : D.haltsWith x (!outM) := ⟨t₀ + (t₂ x.length + 2), hD_out⟩
    -- Contradiction: `outM = true ↔ x ∈ L_D`, yet `D.haltsWith x (!outM)`!
    cases outM with
    | false =>
        have hmem : L_D x := hD_hw
        have hfalse := hM_iff.mpr hmem
        simp at hfalse
    | true =>
        have hmem : L_D x := hM_iff.mp rfl
        have heq := DetTM.haltsWith_unique hmem hD_hw
        simp at heq
  exact ⟨hsub, fun hrev => hL_not (hrev hL_in)⟩

/-- **Concrete Polynomial Time Hierarchy Separation**:
For every `k ≥ 1`, `DTIME (n^k) ⊂ DTIME (n^(2k + 2))`. -/
theorem dtime_poly_strict_separation (k : ℕ) (hk : 1 ≤ k) :
    DTIME (fun n => n ^ k) ⊂ DTIME (fun n => n ^ (2 * k + 2)) := by
  apply concrete_time_hierarchy (isTimeConstructible_pow (2 * k + 2) (by omega))
  intro c
  refine ⟨9 * c + 2, fun n hn => ?_⟩
  have h1 : n ^ k + n + 1 ≤ 3 * n ^ k := by
    have hnk : n ≤ n ^ k := Nat.le_self_pow (by omega) n
    have h1n : 1 ≤ n ^ k := Nat.one_le_pow k n (by omega)
    omega
  have hsq : (n ^ k + n + 1) ^ 2 ≤ 9 * n ^ (2 * k) := by
    have hle := Nat.pow_le_pow_left h1 2
    have hr : (3 * n ^ k) ^ 2 = 9 * n ^ (2 * k) := by
      rw [mul_pow, ← pow_mul]; ring
    omega
  have hpow : n ^ (2 * k + 2) = n ^ 2 * n ^ (2 * k) := by
    rw [pow_add]; ring
  have hpos : 0 < n ^ (2 * k) := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
  have hlt : 9 * c < n ^ 2 := by nlinarith
  have hmul : 9 * c * n ^ (2 * k) < n ^ 2 * n ^ (2 * k) := Nat.mul_lt_mul_of_pos_right hlt hpos
  have hcmul : c * (n ^ k + n + 1) ^ 2 ≤ c * (9 * n ^ (2 * k)) := Nat.mul_le_mul_left c hsq
  have hring : c * (9 * n ^ (2 * k)) = 9 * c * n ^ (2 * k) := by ring
  omega

private lemma linear4_le_pow2 (m : ℕ) (hm : 10 ≤ m) : 4 * m + 4 ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ m ihm =>
      by_cases h10 : 10 ≤ m
      · have := ihm h10; rw [pow_succ]; omega
      · have hm9 : m = 9 := by omega
        subst hm9; decide

private lemma poly_le_pow2_div4 (k : ℕ) : ∃ N : ℕ, ∀ n ≥ N, n ^ k ≤ 2 ^ (n / 4) := by
  have hstep : ∀ a : ℕ, ∃ R0 : ℕ, ∀ r ≥ R0, (4 * r + 4) ^ a ≤ 2 ^ r := by
    intro a
    induction a with
    | zero => exact ⟨0, fun r _ => by simp only [pow_zero]; exact Nat.one_le_pow r 2 (by omega)⟩
    | succ a iha =>
        rcases iha with ⟨R0, hR0⟩
        refine ⟨max (2 * R0) (4 * a + 40), fun r hr => ?_⟩
        have hr2 : r / 2 ≥ R0 := by omega
        have h1 : (4 * (r / 2) + 4) ^ a ≤ 2 ^ (r / 2) := hR0 (r / 2) hr2
        have h2 : (4 * r + 4) ^ a ≤ 2 ^ (a + r / 2) := by
          have hbase : 4 * r + 4 ≤ 2 * (4 * (r / 2) + 4) := by omega
          calc (4 * r + 4) ^ a ≤ (2 * (4 * (r / 2) + 4)) ^ a := Nat.pow_le_pow_left hbase a
            _ = 2 ^ a * (4 * (r / 2) + 4) ^ a := mul_pow _ _ _
            _ ≤ 2 ^ a * 2 ^ (r / 2) := Nat.mul_le_mul_left _ h1
            _ = 2 ^ (a + r / 2) := (pow_add 2 a (r / 2)).symm
        have h3 : 4 * r + 4 ≤ 2 ^ (r / 4 + 2) := by
          have hlin := linear4_le_pow2 (r / 4) (by omega)
          have h4 : 2 ^ (r / 4 + 2) = 4 * 2 ^ (r / 4) := by rw [pow_add]; ring
          omega
        calc (4 * r + 4) ^ (a + 1)
            = (4 * r + 4) ^ a * (4 * r + 4) := pow_succ _ _
          _ ≤ 2 ^ (a + r / 2) * 2 ^ (r / 4 + 2) := Nat.mul_le_mul h2 h3
          _ = 2 ^ (a + r / 2 + (r / 4 + 2)) := (pow_add 2 _ _).symm
          _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
  rcases hstep k with ⟨R0, hR0⟩
  refine ⟨4 * R0, fun n hn => ?_⟩
  calc n ^ k ≤ (4 * (n / 4) + 4) ^ k := Nat.pow_le_pow_left (by omega) k
    _ ≤ 2 ^ (n / 4) := hR0 (n / 4) (by omega)

/-- **Concrete Strict Separation `P ⊂ EXP`** over `DetTM`! -/
theorem P_strict_subset_EXP : P_TM ⊂ EXP_TM := by
  constructor
  · exact P_subset_PSPACE.trans PSPACE_subset_EXP
  · intro hrev
    have hsep : DTIME (fun n => 2 ^ (n / 4)) ⊂ DTIME (fun n => 2 ^ n) := by
      apply concrete_time_hierarchy isTimeConstructible_exp
      intro c
      refine ⟨8 * (c + 10), fun n hn => ?_⟩
      have hn_le : n + 1 ≤ 2 ^ (n / 4) := by
        have := linear4_le_pow2 (n / 4) (by omega)
        omega
      have hsq : (2 ^ (n / 4) + n + 1) ^ 2 ≤ 4 * 2 ^ (2 * (n / 4)) := by
        have h1 : 2 ^ (n / 4) + n + 1 ≤ 2 * 2 ^ (n / 4) := by omega
        have h2 := Nat.pow_le_pow_left h1 2
        have hr : (2 * 2 ^ (n / 4)) ^ 2 = 4 * 2 ^ (2 * (n / 4)) := by
          rw [mul_pow, ← pow_mul]; ring
        omega
      have h4c : 4 * c < 2 ^ (n - 2 * (n / 4)) := by
        have hge : 4 * c + 1 ≤ n - 2 * (n / 4) := by omega
        have hlt1 : 4 * c < 2 ^ (4 * c + 1) := lt_trans (by omega) Nat.lt_two_pow_self
        exact lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by omega) hge)
      have hpow_split : 2 ^ n = 2 ^ (n - 2 * (n / 4)) * 2 ^ (2 * (n / 4)) := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have hpos : 0 < 2 ^ (2 * (n / 4)) := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
      have hmul := Nat.mul_lt_mul_of_pos_right h4c hpos
      have hcmul := Nat.mul_le_mul_left c hsq
      have hring : c * (4 * 2 ^ (2 * (n / 4))) = 4 * c * 2 ^ (2 * (n / 4)) := by ring
      omega
    have hP_in : P_TM ⊆ DTIME (fun n => 2 ^ (n / 4)) := by
      intro L hL
      rw [P_TM, Set.mem_iUnion] at hL
      rcases hL with ⟨k, hLk⟩
      rcases poly_le_pow2_div4 k with ⟨N0, hN0⟩
      apply DTIME_mono _ hLk
      refine ⟨1, N0, fun n hn => ?_⟩
      have := hN0 n hn
      omega
    have hEXP_in : DTIME (fun n => 2 ^ n) ⊆ EXP_TM := by
      intro L hL
      rw [EXP_TM, Set.mem_iUnion]
      exact ⟨1, by simpa using hL⟩
    exact hsep.2 (fun L hL => hP_in (hrev (hEXP_in hL)))

/-! ## Section 8: Concrete Space-Bounded Universal Simulator & Deterministic Space Hierarchy Theorem -/

/-- Shifting Tape 1 by `δ` increases `spaceUsedFrom` by at most `δ.natAbs`. -/
lemma DetTM.spaceUsedFrom_shiftTape1 (M : DetTM) (x : List Bool) (δ : ℤ)
    (c : DetTM.Config M.numStates) (t : ℕ) :
    M.spaceUsedFrom x (c.shiftTape1 δ) t ≤ M.spaceUsedFrom x c t + δ.natAbs := by
  induction t with
  | zero =>
      simp only [DetTM.spaceUsedFrom, DetTM.Config.spaceAt]
      cases c <;> simp only [DetTM.Config.shiftTape1, DetTM.Config.h1, DetTM.Config.h2] <;> omega
  | succ t iht =>
      simp only [DetTM.spaceUsedFrom]
      rw [M.runFrom_shiftTape1 x δ c (t + 1)]
      have hstep : ((M.runFrom x c (t + 1)).shiftTape1 δ).spaceAt ≤
          (M.runFrom x c (t + 1)).spaceAt + δ.natAbs := by
        cases M.runFrom x c (t + 1) <;>
          simp only [DetTM.Config.shiftTape1, DetTM.Config.spaceAt, DetTM.Config.h1, DetTM.Config.h2] <;> omega
      omega

/-- Canonical Virtual Tape 4 layout holding a `(15 * B + 8)`-bit little-endian binary step counter
with value `v`, bounded by `.bound` sentinels at `-1` and `15 * B + 8`. -/
def counterTape (B v : ℕ) (p : ℤ) : MSym :=
  if p = -1 ∨ p = ((15 * B + 8 : ℕ) : ℤ) then .bound
  else if 0 ≤ p ∧ p < ((15 * B + 8 : ℕ) : ℤ) then
    if v.testBit p.toNat then .one else .zero
  else .blank

private lemma counterTape_neg1 (B v : ℕ) : counterTape B v (-1) = .bound := by
  simp [counterTape]

private lemma counterTape_end (B v : ℕ) : counterTape B v ((15 * B + 8 : ℕ) : ℤ) = .bound := by
  simp [counterTape]

private lemma counterTape_at {B v i : ℕ} (hi : i < 15 * B + 8) :
    counterTape B v (i : ℤ) = if v.testBit i then .one else .zero := by
  unfold counterTape
  rw [if_neg (by omega), if_pos (by omega)]
  simp

private lemma counterTape_ne_bound {B v : ℕ} {p : ℤ} (h1 : 0 ≤ p)
    (h2 : p < ((15 * B + 8 : ℕ) : ℤ)) : counterTape B v p ≠ .bound := by
  unfold counterTape
  rw [if_neg (by omega), if_pos ⟨h1, h2⟩]
  split_ifs <;> decide

/-- Structural sentinel invariant for Tapes 0..3 during `univMulti true` execution with budget `B`. -/
private structure BoundedTapes (B : ℕ) (t0 t1 t2 t3 : ℤ → MSym) : Prop where
  t0_neg : t0 (-1) = .bound
  t0_pos : t0 ((B + 1 : ℕ) : ℤ) = .bound
  t0_mid : ∀ p : ℤ, 0 ≤ p → p ≤ (B : ℤ) → t0 p ≠ .bound
  t1_neg : t1 (-((B + 1 : ℕ) : ℤ)) = .bound
  t1_pos : t1 ((B + 1 : ℕ) : ℤ) = .bound
  t1_mid : ∀ p : ℤ, -(B : ℤ) ≤ p → p ≤ (B : ℤ) → t1 p ≠ .bound
  t2_neg : t2 (-((B + 1 : ℕ) : ℤ)) = .bound
  t2_pos : t2 ((B + 1 : ℕ) : ℤ) = .bound
  t2_mid : ∀ p : ℤ, -(B : ℤ) ≤ p → p ≤ (B : ℤ) → t2 p ≠ .bound
  t3_neg : t3 (-1) = .bound
  t3_pos : t3 ((B + 1 : ℕ) : ℤ) = .bound
  t3_mid : ∀ p : ℤ, 0 ≤ p → p ≤ (B : ℤ) → t3 p ≠ .bound

private lemma boundedTapes_init (B : ℕ) :
    BoundedTapes B (tableTape [] (some B)) (simWorkTape (fun _ => .blank) (some B))
      (simWorkTape (fun _ => .blank) (some B)) (stateTape 0 (some B)) where
  t0_neg := tableTape_neg1 [] (some B)
  t0_pos := by unfold tableTape; rw [if_neg (by omega), dif_neg (by simp)]; dsimp only; rw [if_pos (by omega)]
  t0_mid p h1 h2 := by
    unfold tableTape; rw [if_neg (by omega), dif_neg (by simp)]; dsimp only; rw [if_neg (by omega)]; decide
  t1_neg := by unfold simWorkTape; dsimp only; rw [if_pos (by omega)]
  t1_pos := by unfold simWorkTape; dsimp only; rw [if_pos (by omega)]
  t1_mid p h1 h2 := by unfold simWorkTape; dsimp only; rw [if_neg (by omega)]; decide
  t2_neg := by unfold simWorkTape; dsimp only; rw [if_pos (by omega)]
  t2_pos := by unfold simWorkTape; dsimp only; rw [if_pos (by omega)]
  t2_mid p h1 h2 := by unfold simWorkTape; dsimp only; rw [if_neg (by omega)]; decide
  t3_neg := stateTape_neg1 0 (some B)
  t3_pos := by unfold stateTape; rw [if_neg (by omega), if_neg (by omega)]; dsimp only; rw [if_pos (by omega)]
  t3_mid p h1 h2 := by
    unfold stateTape; rw [if_neg (by omega), if_neg (by omega)]; dsimp only; rw [if_neg (by omega)]; decide

private lemma BoundedTapes.update_t0 {B : ℕ} {t0 t1 t2 t3 : ℤ → MSym} (h : BoundedTapes B t0 t1 t2 t3)
    {p : ℤ} (h1 : 0 ≤ p) (h2 : p ≤ (B : ℤ)) {s : MSym} (hs : s ≠ .bound) :
    BoundedTapes B (Function.update t0 p s) t1 t2 t3 :=
  { h with
    t0_neg := by rw [Function.update_of_ne (by omega)]; exact h.t0_neg
    t0_pos := by rw [Function.update_of_ne (by omega)]; exact h.t0_pos
    t0_mid := fun q hq1 hq2 => by
      by_cases hqp : q = p
      · subst hqp; rw [Function.update_self]; exact hs
      · rw [Function.update_of_ne hqp]; exact h.t0_mid q hq1 hq2 }

private lemma BoundedTapes.update_t1 {B : ℕ} {t0 t1 t2 t3 : ℤ → MSym} (h : BoundedTapes B t0 t1 t2 t3)
    {p : ℤ} (h1 : -(B : ℤ) ≤ p) (h2 : p ≤ (B : ℤ)) {s : MSym} (hs : s ≠ .bound) :
    BoundedTapes B t0 (Function.update t1 p s) t2 t3 :=
  { h with
    t1_neg := by rw [Function.update_of_ne (by omega)]; exact h.t1_neg
    t1_pos := by rw [Function.update_of_ne (by omega)]; exact h.t1_pos
    t1_mid := fun q hq1 hq2 => by
      by_cases hqp : q = p
      · subst hqp; rw [Function.update_self]; exact hs
      · rw [Function.update_of_ne hqp]; exact h.t1_mid q hq1 hq2 }

private lemma BoundedTapes.update_t2 {B : ℕ} {t0 t1 t2 t3 : ℤ → MSym} (h : BoundedTapes B t0 t1 t2 t3)
    {p : ℤ} (h1 : -(B : ℤ) ≤ p) (h2 : p ≤ (B : ℤ)) {s : MSym} (hs : s ≠ .bound) :
    BoundedTapes B t0 t1 (Function.update t2 p s) t3 :=
  { h with
    t2_neg := by rw [Function.update_of_ne (by omega)]; exact h.t2_neg
    t2_pos := by rw [Function.update_of_ne (by omega)]; exact h.t2_pos
    t2_mid := fun q hq1 hq2 => by
      by_cases hqp : q = p
      · subst hqp; rw [Function.update_self]; exact hs
      · rw [Function.update_of_ne hqp]; exact h.t2_mid q hq1 hq2 }

private lemma BoundedTapes.update_t3 {B : ℕ} {t0 t1 t2 t3 : ℤ → MSym} (h : BoundedTapes B t0 t1 t2 t3)
    {p : ℤ} (h1 : 0 ≤ p) (h2 : p ≤ (B : ℤ)) {s : MSym} (hs : s ≠ .bound) :
    BoundedTapes B t0 t1 t2 (Function.update t3 p s) :=
  { h with
    t3_neg := by rw [Function.update_of_ne (by omega)]; exact h.t3_neg
    t3_pos := by rw [Function.update_of_ne (by omega)]; exact h.t3_pos
    t3_mid := fun q hq1 hq2 => by
      by_cases hqp : q = p
      · subst hqp; rw [Function.update_self]; exact hs
      · rw [Function.update_of_ne hqp]; exact h.t3_mid q hq1 hq2 }

/-- Initialization phase of `univMulti true`: reads the unary budget `1^B` on Work Tape 2 (`1 ≤ B`),
places `.bound` sentinels at `-1` and `B + 1` on Tapes 0 & 3, at `-(B + 1)` and `B + 1` on Tapes 1 & 2,
and initializes Tape 4 to the `(15 * B + 8)`-bit zero counter `counterTape B 0`, staying within
virtual space `15 * B + 8` and Work Tape 2 displacement `B`. -/
private lemma univMulti_true_init_spec (x : List Bool) (B : ℕ) (hB1 : 1 ≤ B)
    (tw2 : ℤ → WorkSym)
    (htw2 : ∀ i : ℤ, tw2 i = if 0 ≤ i ∧ i < (B : ℤ) then .one else .blank) :
    let U := univMulti true
    ∃ s : ℕ,
      U.runFrom x (.running U.q₀ 0 (fun _ => 0) (fun _ _ => .blank) (B : ℤ) tw2) s =
        .running .loadStepIn 0 (vec5 0 0 0 0 0)
          (vec5 (tableTape [] (some B)) (simWorkTape (fun _ => .blank) (some B))
            (simWorkTape (fun _ => .blank) (some B)) (stateTape 0 (some B)) (counterTape B 0))
          (-1) tw2 ∧
      ∀ m ≤ s,
        let cfg := U.runFrom x (.running U.q₀ 0 (fun _ => 0) (fun _ _ => .blank) (B : ℤ) tw2) m
        cfg.virtSpaceAt ≤ 15 * B + 8 ∧ cfg.h2.natAbs ≤ B := by
  dsimp only
  let U := univMulti true
  let S := 15 * B + 8
  let negBound : ℤ → MSym := fun p => if p = -1 then .bound else .blank
  let cntPre : ℕ → ℤ → MSym := fun m p =>
    if p = -1 then .bound else if 0 ≤ p ∧ p < (m : ℤ) then .zero else .blank
  let halfSim : ℤ → MSym := fun p => if p = ((B + 1 : ℕ) : ℤ) then .bound else .blank
  have hvec0 : (fun _ : Fin 5 => (0 : ℤ)) = vec5 0 0 0 0 0 := by funext j; fin_cases j <;> rfl
  have hbl5 : (fun (_ : Fin 5) (_ : ℤ) => MSym.blank) =
      vec5 (fun _ => .blank) (fun _ => .blank) (fun _ => .blank) (fun _ => .blank) (fun _ => .blank) := by
    funext j p; fin_cases j <;> rfl
  have hup_neg : Function.update (fun _ : ℤ => MSym.blank) (-1) .bound = negBound := by
    funext p; by_cases hp : p = -1 <;> simp [Function.update, negBound, hp]
  have hcntPre0 : cntPre 0 = negBound := by
    funext p; dsimp only [cntPre, negBound]
    by_cases hp : p = -1
    · rw [if_pos hp, if_pos hp]
    · rw [if_neg hp, if_neg hp, if_neg (by omega)]
  have hcntPre_upd : ∀ m : ℕ, Function.update (cntPre m) (m : ℤ) .zero = cntPre (m + 1) := by
    intro m; funext p; by_cases hp : p = (m : ℤ)
    · subst hp; rw [Function.update_self]; dsimp only [cntPre]; rw [if_neg (by omega), if_pos (by omega)]
    · rw [Function.update_of_ne hp]; dsimp only [cntPre]
      by_cases hm : p = -1
      · rw [if_pos hm, if_pos hm]
      · rw [if_neg hm, if_neg hm]
        have hiff : (0 ≤ p ∧ p < (m : ℤ)) ↔ (0 ≤ p ∧ p < ((m + 1 : ℕ) : ℤ)) := by omega
        rw [if_congr hiff rfl rfl]
  -- Phase 1: 2 steps `.init0` -> `.initMarkNeg` -> `.initLoop 0`.
  have hp1_1 : U.step x (.running .init0 0 (vec5 0 0 0 0 0)
      (vec5 (fun _ => .blank) (fun _ => .blank) (fun _ => .blank) (fun _ => .blank) (fun _ => .blank))
      (B : ℤ) tw2) =
      .running .initMarkNeg 0 (vec5 (-1) 0 0 (-1) (-1))
        (vec5 (fun _ => .blank) (fun _ => .blank) (fun _ => .blank) (fun _ => .blank) (fun _ => .blank))
        (B : ℤ) tw2 := by
    rw [MultiTM.step_vec5 (hδ := by
      dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [↓reduceIte]; rfl)]
    simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq]
    congr 1
  have hp1_2 : U.step x (.running .initMarkNeg 0 (vec5 (-1) 0 0 (-1) (-1))
      (vec5 (fun _ => .blank) (fun _ => .blank) (fun _ => .blank) (fun _ => .blank) (fun _ => .blank))
      (B : ℤ) tw2) =
      .running (.initLoop ⟨0, by omega⟩) 0 (vec5 0 0 0 0 0)
        (vec5 negBound (fun _ => .blank) (fun _ => .blank) negBound (cntPre 0))
        ((B : ℤ) - 1) tw2 := by
    rw [MultiTM.step_vec5 (hδ := by
      dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4])]
    simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq]
    rw [hcntPre0]
    congr 1; exact vec5_eq hup_neg rfl rfl hup_neg hup_neg
  -- Phase 2: `.initLoop` writes `15 * B` zeros on Tape 4 and moves Tapes 0..3 to `B + 1`.
  have hinner : ∀ (k : ℕ), k < B →
      U.runFrom x (.running (.initLoop ⟨0, by omega⟩) 0
        (vec5 (k : ℤ) (k : ℤ) (k : ℤ) (k : ℤ) ((15 * k : ℕ) : ℤ))
        (vec5 negBound (fun _ => .blank) (fun _ => .blank) negBound (cntPre (15 * k)))
        ((B : ℤ) - 1 - (k : ℤ)) tw2) 15 =
        .running (.initLoop ⟨0, by omega⟩) 0
          (vec5 ((k + 1 : ℕ) : ℤ) ((k + 1 : ℕ) : ℤ) ((k + 1 : ℕ) : ℤ) ((k + 1 : ℕ) : ℤ) ((15 * (k + 1) : ℕ) : ℤ))
          (vec5 negBound (fun _ => .blank) (fun _ => .blank) negBound (cntPre (15 * (k + 1))))
          ((B : ℤ) - 1 - ((k + 1 : ℕ) : ℤ)) tw2 ∧
      ∀ m ≤ 15,
        let cfg := U.runFrom x (.running (.initLoop ⟨0, by omega⟩) 0
          (vec5 (k : ℤ) (k : ℤ) (k : ℤ) (k : ℤ) ((15 * k : ℕ) : ℤ))
          (vec5 negBound (fun _ => .blank) (fun _ => .blank) negBound (cntPre (15 * k)))
          ((B : ℤ) - 1 - (k : ℤ)) tw2) m
        cfg.virtSpaceAt ≤ S ∧ cfg.h2.natAbs ≤ B := by
    intro k hk
    have hw_one : tw2 ((B : ℤ) - 1 - (k : ℤ)) = .one := by rw [htw2, if_pos (by omega)]
    have hst0 : U.step x (.running (.initLoop ⟨0, by omega⟩) 0
        (vec5 (k : ℤ) (k : ℤ) (k : ℤ) (k : ℤ) ((15 * k : ℕ) : ℤ))
        (vec5 negBound (fun _ => .blank) (fun _ => .blank) negBound (cntPre (15 * k)))
        ((B : ℤ) - 1 - (k : ℤ)) tw2) =
        .running (.initLoop ⟨1, by omega⟩) 0
          (vec5 (k : ℤ) (k : ℤ) (k : ℤ) (k : ℤ) ((15 * k + 1 : ℕ) : ℤ))
          (vec5 negBound (fun _ => .blank) (fun _ => .blank) negBound (cntPre (15 * k + 1)))
          ((B : ℤ) - 1 - (k : ℤ)) tw2 := by
      rw [MultiTM.step_vec5 (hδ := by
        dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
        simp only [hw_one, ↓reduceIte]; rfl)]
      simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hw_one, hcntPre_upd]
      congr 1
    have hmid : ∀ (j : ℕ) (hj : j ≤ 13),
        U.runFrom x (.running (.initLoop ⟨1, by omega⟩) 0
          (vec5 (k : ℤ) (k : ℤ) (k : ℤ) (k : ℤ) ((15 * k + 1 : ℕ) : ℤ))
          (vec5 negBound (fun _ => .blank) (fun _ => .blank) negBound (cntPre (15 * k + 1)))
          ((B : ℤ) - 1 - (k : ℤ)) tw2) j =
          .running (.initLoop ⟨1 + j, by omega⟩) 0
            (vec5 (k : ℤ) (k : ℤ) (k : ℤ) (k : ℤ) ((15 * k + 1 + j : ℕ) : ℤ))
            (vec5 negBound (fun _ => .blank) (fun _ => .blank) negBound (cntPre (15 * k + 1 + j)))
            ((B : ℤ) - 1 - (k : ℤ)) tw2 ∧
        ∀ m ≤ j,
          let cfg := U.runFrom x (.running (.initLoop ⟨1, by omega⟩) 0
            (vec5 (k : ℤ) (k : ℤ) (k : ℤ) (k : ℤ) ((15 * k + 1 : ℕ) : ℤ))
            (vec5 negBound (fun _ => .blank) (fun _ => .blank) negBound (cntPre (15 * k + 1)))
            ((B : ℤ) - 1 - (k : ℤ)) tw2) m
          cfg.virtSpaceAt ≤ S ∧ cfg.h2.natAbs ≤ B := by
      intro j
      induction j with
      | zero =>
          intro _
          refine ⟨rfl, fun m hm => ?_⟩
          have hm0 : m = 0 := by omega
          subst hm0
          exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega),
            by dsimp only [MultiTM.runFrom, MultiTM.MConfig.h2]; omega⟩
      | succ j ihj =>
          intro hj
          rcases ihj (by omega) with ⟨hrj, hspj⟩
          have hne0 : (1 + j : ℕ) ≠ 0 := by omega
          have hlt15 : (1 + j : ℕ) + 1 < 15 := by omega
          have hstj : U.step x (.running (.initLoop ⟨1 + j, by omega⟩) 0
              (vec5 (k : ℤ) (k : ℤ) (k : ℤ) (k : ℤ) ((15 * k + 1 + j : ℕ) : ℤ))
              (vec5 negBound (fun _ => .blank) (fun _ => .blank) negBound (cntPre (15 * k + 1 + j)))
              ((B : ℤ) - 1 - (k : ℤ)) tw2) =
              .running (.initLoop ⟨1 + (j + 1), by omega⟩) 0
                (vec5 (k : ℤ) (k : ℤ) (k : ℤ) (k : ℤ) ((15 * k + 1 + (j + 1) : ℕ) : ℤ))
                (vec5 negBound (fun _ => .blank) (fun _ => .blank) negBound (cntPre (15 * k + 1 + (j + 1))))
                ((B : ℤ) - 1 - (k : ℤ)) tw2 := by
            rw [MultiTM.step_vec5 (hδ := by
              dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
              simp only [hne0, hlt15, ↓reduceIte]; rfl)]
            simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, hcntPre_upd]
            congr 1
          constructor
          · rw [MultiTM.runFrom_add, hrj, MultiTM.runFrom_one, hstj]
          · intro m hm
            by_cases hm1 : m ≤ j
            · exact hspj m hm1
            · have hmeq : m = j + 1 := by omega
              subst hmeq; rw [MultiTM.runFrom_add, hrj, MultiTM.runFrom_one, hstj]
              exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega),
                by dsimp only [MultiTM.MConfig.h2]; omega⟩
    have hst14 : U.step x (.running (.initLoop ⟨14, by omega⟩) 0
        (vec5 (k : ℤ) (k : ℤ) (k : ℤ) (k : ℤ) ((15 * k + 14 : ℕ) : ℤ))
        (vec5 negBound (fun _ => .blank) (fun _ => .blank) negBound (cntPre (15 * k + 14)))
        ((B : ℤ) - 1 - (k : ℤ)) tw2) =
        .running (.initLoop ⟨0, by omega⟩) 0
          (vec5 ((k + 1 : ℕ) : ℤ) ((k + 1 : ℕ) : ℤ) ((k + 1 : ℕ) : ℤ) ((k + 1 : ℕ) : ℤ) ((15 * (k + 1) : ℕ) : ℤ))
          (vec5 negBound (fun _ => .blank) (fun _ => .blank) negBound (cntPre (15 * (k + 1))))
          ((B : ℤ) - 1 - ((k + 1 : ℕ) : ℤ)) tw2 := by
      rw [MultiTM.step_vec5 (hδ := by
        dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
        simp only [↓reduceIte]; rfl)]
      simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, hcntPre_upd]
      have h15eq : 15 * k + 14 + 1 = 15 * (k + 1) := by omega
      rw [h15eq]
      congr 1; omega
    rcases hmid 13 (le_refl _) with ⟨hrm, hspm⟩
    have hrun15 : ∀ c, U.runFrom x c 15 = U.step x (U.runFrom x (U.step x c) 13) := fun c => by
      rw [show (15 : ℕ) = 1 + 13 + 1 from rfl, MultiTM.runFrom_add, MultiTM.runFrom_add,
        MultiTM.runFrom_one, MultiTM.runFrom_one]
    have hrun_succ : ∀ c m, U.runFrom x c (m + 1) = U.runFrom x (U.step x c) m := fun _ _ => rfl
    constructor
    · rw [hrun15, hst0, hrm, hst14]
    · intro m hm
      cases m with
      | zero =>
          exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega),
            by dsimp only [MultiTM.runFrom, MultiTM.MConfig.h2]; omega⟩
      | succ m =>
          by_cases hm1 : m ≤ 13
          · rw [hrun_succ, hst0]; exact hspm m hm1
          · have hmeq : m = 14 := by omega
            subst hmeq
            rw [show (14 + 1 : ℕ) = 15 from rfl, hrun15, hst0, hrm, hst14]
            exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega),
              by dsimp only [MultiTM.MConfig.h2]; omega⟩
  have hloop : ∀ (k : ℕ), k ≤ B →
      U.runFrom x (.running (.initLoop ⟨0, by omega⟩) 0 (vec5 0 0 0 0 0)
        (vec5 negBound (fun _ => .blank) (fun _ => .blank) negBound (cntPre 0))
        ((B : ℤ) - 1) tw2) (15 * k) =
        .running (.initLoop ⟨0, by omega⟩) 0
          (vec5 (k : ℤ) (k : ℤ) (k : ℤ) (k : ℤ) ((15 * k : ℕ) : ℤ))
          (vec5 negBound (fun _ => .blank) (fun _ => .blank) negBound (cntPre (15 * k)))
          ((B : ℤ) - 1 - (k : ℤ)) tw2 ∧
      ∀ m ≤ 15 * k,
        let cfg := U.runFrom x (.running (.initLoop ⟨0, by omega⟩) 0 (vec5 0 0 0 0 0)
          (vec5 negBound (fun _ => .blank) (fun _ => .blank) negBound (cntPre 0))
          ((B : ℤ) - 1) tw2) m
        cfg.virtSpaceAt ≤ S ∧ cfg.h2.natAbs ≤ B := by
    intro k
    induction k with
    | zero =>
        intro _
        refine ⟨by simp [MultiTM.runFrom], fun m hm => ?_⟩
        have hm0 : m = 0 := by omega
        subst hm0
        exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega),
          by dsimp only [MultiTM.runFrom, MultiTM.MConfig.h2]; omega⟩
    | succ k ihk =>
        intro hk
        rcases ihk (by omega) with ⟨hrk, hspk⟩
        rcases hinner k (by omega) with ⟨hri, hspi⟩
        constructor
        · rw [show 15 * (k + 1) = 15 * k + 15 by omega, MultiTM.runFrom_add, hrk]; exact hri
        · intro m hm
          by_cases hm1 : m ≤ 15 * k
          · exact hspk m hm1
          · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show 15 * k ≤ m by omega)
            rw [MultiTM.runFrom_add, hrk]; exact hspi r (by omega)
  have hloop_exit : U.step x (.running (.initLoop ⟨0, by omega⟩) 0
      (vec5 (B : ℤ) (B : ℤ) (B : ℤ) (B : ℤ) ((15 * B : ℕ) : ℤ))
      (vec5 negBound (fun _ => .blank) (fun _ => .blank) negBound (cntPre (15 * B)))
      (-1) tw2) =
      .running (.initTail ⟨0, by omega⟩) 0
        (vec5 ((B + 1 : ℕ) : ℤ) ((B + 1 : ℕ) : ℤ) ((B + 1 : ℕ) : ℤ) ((B + 1 : ℕ) : ℤ) ((15 * B : ℕ) : ℤ))
        (vec5 negBound (fun _ => .blank) (fun _ => .blank) negBound (cntPre (15 * B)))
        (-1) tw2 := by
    have hw_bl : tw2 (-1) = .blank := by rw [htw2, if_neg (by omega)]
    rw [MultiTM.step_vec5 (hδ := by
      dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
      simp only [hw_bl, ↓reduceIte]; rfl)]
    simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hw_bl]
    congr 1
  -- Phase 3: `.initTail` writes 8 zeros at `15 * B .. 15 * B + 7` on Tape 4 -> `.initMarkPos`.
  have htail_mid : ∀ (j : ℕ) (hj : j ≤ 7),
      U.runFrom x (.running (.initTail ⟨0, by omega⟩) 0
        (vec5 ((B + 1 : ℕ) : ℤ) ((B + 1 : ℕ) : ℤ) ((B + 1 : ℕ) : ℤ) ((B + 1 : ℕ) : ℤ) ((15 * B : ℕ) : ℤ))
        (vec5 negBound (fun _ => .blank) (fun _ => .blank) negBound (cntPre (15 * B)))
        (-1) tw2) j =
        .running (.initTail ⟨j, by omega⟩) 0
          (vec5 ((B + 1 : ℕ) : ℤ) ((B + 1 : ℕ) : ℤ) ((B + 1 : ℕ) : ℤ) ((B + 1 : ℕ) : ℤ) ((15 * B + j : ℕ) : ℤ))
          (vec5 negBound (fun _ => .blank) (fun _ => .blank) negBound (cntPre (15 * B + j)))
          (-1) tw2 ∧
      ∀ m ≤ j,
        let cfg := U.runFrom x (.running (.initTail ⟨0, by omega⟩) 0
          (vec5 ((B + 1 : ℕ) : ℤ) ((B + 1 : ℕ) : ℤ) ((B + 1 : ℕ) : ℤ) ((B + 1 : ℕ) : ℤ) ((15 * B : ℕ) : ℤ))
          (vec5 negBound (fun _ => .blank) (fun _ => .blank) negBound (cntPre (15 * B)))
          (-1) tw2) m
        cfg.virtSpaceAt ≤ S ∧ cfg.h2.natAbs ≤ B := by
    intro j
    induction j with
    | zero =>
        intro _
        refine ⟨rfl, fun m hm => ?_⟩
        have hm0 : m = 0 := by omega
        subst hm0
        exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega),
          by dsimp only [MultiTM.runFrom, MultiTM.MConfig.h2]; omega⟩
    | succ j ihj =>
        intro hj
        rcases ihj (by omega) with ⟨hrj, hspj⟩
        have hlt8 : j + 1 < 8 := by omega
        have hstj : U.step x (.running (.initTail ⟨j, by omega⟩) 0
            (vec5 ((B + 1 : ℕ) : ℤ) ((B + 1 : ℕ) : ℤ) ((B + 1 : ℕ) : ℤ) ((B + 1 : ℕ) : ℤ) ((15 * B + j : ℕ) : ℤ))
            (vec5 negBound (fun _ => .blank) (fun _ => .blank) negBound (cntPre (15 * B + j)))
            (-1) tw2) =
            .running (.initTail ⟨j + 1, by omega⟩) 0
              (vec5 ((B + 1 : ℕ) : ℤ) ((B + 1 : ℕ) : ℤ) ((B + 1 : ℕ) : ℤ) ((B + 1 : ℕ) : ℤ) ((15 * B + (j + 1) : ℕ) : ℤ))
              (vec5 negBound (fun _ => .blank) (fun _ => .blank) negBound (cntPre (15 * B + (j + 1))))
              (-1) tw2 := by
          rw [MultiTM.step_vec5 (hδ := by
            dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
            simp only [hlt8]; rfl)]
          simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, hcntPre_upd]
          congr 1
        constructor
        · rw [MultiTM.runFrom_add, hrj, MultiTM.runFrom_one, hstj]
        · intro m hm
          by_cases hm1 : m ≤ j
          · exact hspj m hm1
          · have hmeq : m = j + 1 := by omega
            subst hmeq; rw [MultiTM.runFrom_add, hrj, MultiTM.runFrom_one, hstj]
            exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega),
              by dsimp only [MultiTM.MConfig.h2]; omega⟩
  have htail_end : U.step x (.running (.initTail ⟨7, by omega⟩) 0
      (vec5 ((B + 1 : ℕ) : ℤ) ((B + 1 : ℕ) : ℤ) ((B + 1 : ℕ) : ℤ) ((B + 1 : ℕ) : ℤ) ((15 * B + 7 : ℕ) : ℤ))
      (vec5 negBound (fun _ => .blank) (fun _ => .blank) negBound (cntPre (15 * B + 7)))
      (-1) tw2) =
      .running .initMarkPos 0
        (vec5 ((B + 1 : ℕ) : ℤ) ((B + 1 : ℕ) : ℤ) ((B + 1 : ℕ) : ℤ) ((B + 1 : ℕ) : ℤ) ((15 * B + 8 : ℕ) : ℤ))
        (vec5 negBound (fun _ => .blank) (fun _ => .blank) negBound (cntPre (15 * B + 8)))
        (-1) tw2 := by
    rw [MultiTM.step_vec5 (hδ := by
      dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; rfl)]
    simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, hcntPre_upd]
    congr 1
  -- Phase 4: `.initMarkPos` writes `.bound` at `B + 1` (Tapes 0..3) and `15 * B + 8` (Tape 4) -> `.initRew034`.
  have hup_t0 : Function.update negBound ((B + 1 : ℕ) : ℤ) .bound = tableTape [] (some B) := by
    funext p; by_cases hp : p = ((B + 1 : ℕ) : ℤ)
    · subst hp; rw [Function.update_self]
      unfold tableTape; rw [if_neg (by omega), dif_neg (by simp)]; dsimp only; rw [if_pos (by omega)]
    · rw [Function.update_of_ne hp]; dsimp only [negBound]; unfold tableTape
      by_cases hm : p = -1
      · rw [if_pos hm, if_pos hm]
      · rw [if_neg hm, if_neg hm, dif_neg (by simp)]; dsimp only; rw [if_neg (by omega)]
  have hup_t3 : Function.update negBound ((B + 1 : ℕ) : ℤ) .bound = stateTape 0 (some B) := by
    funext p; by_cases hp : p = ((B + 1 : ℕ) : ℤ)
    · subst hp; rw [Function.update_self]
      unfold stateTape; rw [if_neg (by omega), if_neg (by omega)]; dsimp only; rw [if_pos (by omega)]
    · rw [Function.update_of_ne hp]; dsimp only [negBound]; unfold stateTape
      by_cases hm : p = -1
      · rw [if_pos hm, if_pos hm]
      · rw [if_neg hm, if_neg hm, if_neg (by omega)]; dsimp only; rw [if_neg (by omega)]
  have hup_t12 : Function.update (fun _ : ℤ => MSym.blank) ((B + 1 : ℕ) : ℤ) .bound = halfSim := by
    funext p; by_cases hp : p = ((B + 1 : ℕ) : ℤ) <;> simp [Function.update, halfSim, hp]
  have hup_t4 : Function.update (cntPre (15 * B + 8)) ((15 * B + 8 : ℕ) : ℤ) .bound = counterTape B 0 := by
    funext p; by_cases hp : p = ((15 * B + 8 : ℕ) : ℤ)
    · subst hp; rw [Function.update_self, counterTape_end]
    · rw [Function.update_of_ne hp]; dsimp only [cntPre]; unfold counterTape
      by_cases hm : p = -1
      · rw [if_pos hm, if_pos (Or.inl hm)]
      · rw [if_neg hm, if_neg (not_or.mpr ⟨hm, hp⟩)]
        by_cases hmid : 0 ≤ p ∧ p < ((15 * B + 8 : ℕ) : ℤ)
        · rw [if_pos hmid, if_pos hmid]; simp
        · rw [if_neg hmid, if_neg hmid]
  have hmarkPos : U.step x (.running .initMarkPos 0
      (vec5 ((B + 1 : ℕ) : ℤ) ((B + 1 : ℕ) : ℤ) ((B + 1 : ℕ) : ℤ) ((B + 1 : ℕ) : ℤ) ((15 * B + 8 : ℕ) : ℤ))
      (vec5 negBound (fun _ => .blank) (fun _ => .blank) negBound (cntPre (15 * B + 8)))
      (-1) tw2) =
      .running .initRew034 0
        (vec5 (B : ℤ) (B : ℤ) (B : ℤ) (B : ℤ) ((15 * B + 7 : ℕ) : ℤ))
        (vec5 (tableTape [] (some B)) halfSim halfSim (stateTape 0 (some B)) (counterTape B 0))
        0 tw2 := by
    rw [MultiTM.step_vec5 (hδ := by
      dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4])]
    simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq]
    congr 1
    · exact vec5_eq (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact vec5_eq hup_t0 hup_t12 hup_t12 hup_t3 hup_t4
  -- Phase 5: `.initRew034` rewinds Tapes 0, 3, 4 to `-1` and steps to `0` -> `.initNeg12A`.
  have hBT_init := boundedTapes_init B
  have hrew034 : ∀ (steps : ℕ) (a0 a3 a4 : ℤ),
      -1 ≤ a0 → a0 ≤ (B : ℤ) → -1 ≤ a3 → a3 ≤ (B : ℤ) → -1 ≤ a4 → a4 ≤ ((15 * B + 7 : ℕ) : ℤ) →
      steps = max (a0 + 1).toNat (max (a3 + 1).toNat (a4 + 1).toNat) →
      U.runFrom x (.running .initRew034 0 (vec5 a0 (B : ℤ) (B : ℤ) a3 a4)
        (vec5 (tableTape [] (some B)) halfSim halfSim (stateTape 0 (some B)) (counterTape B 0)) 0 tw2) (steps + 1) =
        .running .initNeg12A 0 (vec5 0 (B : ℤ) (B : ℤ) 0 0)
          (vec5 (tableTape [] (some B)) halfSim halfSim (stateTape 0 (some B)) (counterTape B 0)) 0 tw2 ∧
      ∀ m ≤ steps + 1,
        let cfg := U.runFrom x (.running .initRew034 0 (vec5 a0 (B : ℤ) (B : ℤ) a3 a4)
          (vec5 (tableTape [] (some B)) halfSim halfSim (stateTape 0 (some B)) (counterTape B 0)) 0 tw2) m
        cfg.virtSpaceAt ≤ S ∧ cfg.h2.natAbs ≤ B := by
    intro steps
    induction steps with
    | zero =>
        intro a0 a3 a4 ha0 ha0' ha3 ha3' ha4 ha4' hmax
        have h0eq : a0 = -1 := by omega
        have h3eq : a3 = -1 := by omega
        have h4eq : a4 = -1 := by omega
        subst h0eq h3eq h4eq
        have hst : U.step x (.running .initRew034 0 (vec5 (-1) (B : ℤ) (B : ℤ) (-1) (-1))
            (vec5 (tableTape [] (some B)) halfSim halfSim (stateTape 0 (some B)) (counterTape B 0)) 0 tw2) =
            .running .initNeg12A 0 (vec5 0 (B : ℤ) (B : ℤ) 0 0)
              (vec5 (tableTape [] (some B)) halfSim halfSim (stateTape 0 (some B)) (counterTape B 0)) 0 tw2 := by
          have hb0 := tableTape_neg1 [] (some B)
          have hb3 := stateTape_neg1 0 (some B)
          have hb4 := counterTape_neg1 B 0
          rw [MultiTM.step_vec5 (hδ := by
            dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
            simp only [hb0, hb3, hb4, and_self, ↓reduceIte]; rfl)]
          simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hb0, update_of_eq hb3, update_of_eq hb4]
          congr 1
        constructor
        · rw [Nat.zero_add, MultiTM.runFrom_one]; exact hst
        · intro m hm
          cases m with
          | zero =>
              exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega),
                by dsimp only [MultiTM.runFrom, MultiTM.MConfig.h2]; omega⟩
          | succ m =>
              have hm0 : m = 0 := by omega
              subst hm0; rw [MultiTM.runFrom_one, hst]
              exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega),
                by dsimp only [MultiTM.MConfig.h2]; omega⟩
    | succ steps ihs =>
        intro a0 a3 a4 ha0 ha0' ha3 ha3' ha4 ha4' hmax
        have hb0_iff : tableTape [] (some B) a0 = .bound ↔ a0 = -1 :=
          ⟨fun h => by by_contra hne; exact hBT_init.t0_mid a0 (by omega) ha0' h, fun h => by rw [h, tableTape_neg1]⟩
        have hb3_iff : stateTape 0 (some B) a3 = .bound ↔ a3 = -1 :=
          ⟨fun h => by by_contra hne; exact hBT_init.t3_mid a3 (by omega) ha3' h, fun h => by rw [h, stateTape_neg1]⟩
        have hb4_iff : counterTape B 0 a4 = .bound ↔ a4 = -1 :=
          ⟨fun h => by by_contra hne; exact counterTape_ne_bound (by omega) (by omega) h, fun h => by rw [h, counterTape_neg1]⟩
        have hnotall : ¬ (tableTape [] (some B) a0 = .bound ∧ stateTape 0 (some B) a3 = .bound ∧
            counterTape B 0 a4 = .bound) := by
          intro ⟨h1, h2, h3⟩; rw [hb0_iff] at h1; rw [hb3_iff] at h2; rw [hb4_iff] at h3; omega
        let a0' : ℤ := if a0 = -1 then -1 else a0 - 1
        let a3' : ℤ := if a3 = -1 then -1 else a3 - 1
        let a4' : ℤ := if a4 = -1 then -1 else a4 - 1
        have hst : U.step x (.running .initRew034 0 (vec5 a0 (B : ℤ) (B : ℤ) a3 a4)
            (vec5 (tableTape [] (some B)) halfSim halfSim (stateTape 0 (some B)) (counterTape B 0)) 0 tw2) =
            .running .initRew034 0 (vec5 a0' (B : ℤ) (B : ℤ) a3' a4')
              (vec5 (tableTape [] (some B)) halfSim halfSim (stateTape 0 (some B)) (counterTape B 0)) 0 tw2 := by
          rw [MultiTM.step_vec5 (hδ := by
            dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hnotall, ↓reduceIte]; rfl)]
          simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq]
          congr 1; apply vec5_eq _ rfl rfl _ _
          · by_cases h1 : a0 = -1 <;> (simp only [hb0_iff]; simp [h1, a0'])
          · by_cases h3 : a3 = -1 <;> (simp only [hb3_iff]; simp [h3, a3'])
          · by_cases h4 : a4 = -1 <;> (simp only [hb4_iff]; simp [h4, a4'])
        rcases ihs a0' a3' a4' (by dsimp only [a0']; split_ifs <;> omega) (by dsimp only [a0']; split_ifs <;> omega)
            (by dsimp only [a3']; split_ifs <;> omega) (by dsimp only [a3']; split_ifs <;> omega)
            (by dsimp only [a4']; split_ifs <;> omega) (by dsimp only [a4']; split_ifs <;> omega)
            (by dsimp only [a0', a3', a4']; split_ifs <;> omega) with ⟨hr, hsp⟩
        constructor
        · change U.runFrom x (U.step x _) (steps + 1) = _; rw [hst]; exact hr
        · intro m hm
          cases m with
          | zero =>
              exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega),
                by dsimp only [MultiTM.runFrom, MultiTM.MConfig.h2]; omega⟩
          | succ m =>
              change (U.runFrom x (U.step x _) m).virtSpaceAt ≤ S ∧ (U.runFrom x (U.step x _) m).h2.natAbs ≤ B
              rw [hst]; exact hsp m (by omega)
  -- Phase 6: `.initNeg12A`/`.initNeg12B` moves Tapes 1 & 2 from `B` to `-(B + 1)` while moving `hw2` from `0` to `B`.
  have hneg12 : ∀ (k : ℕ), k ≤ B →
      U.runFrom x (.running .initNeg12A 0 (vec5 0 (B : ℤ) (B : ℤ) 0 0)
        (vec5 (tableTape [] (some B)) halfSim halfSim (stateTape 0 (some B)) (counterTape B 0)) 0 tw2) (2 * k) =
        .running .initNeg12A 0 (vec5 0 ((B : ℤ) - 2 * (k : ℤ)) ((B : ℤ) - 2 * (k : ℤ)) 0 0)
          (vec5 (tableTape [] (some B)) halfSim halfSim (stateTape 0 (some B)) (counterTape B 0)) (k : ℤ) tw2 ∧
      ∀ m ≤ 2 * k,
        let cfg := U.runFrom x (.running .initNeg12A 0 (vec5 0 (B : ℤ) (B : ℤ) 0 0)
          (vec5 (tableTape [] (some B)) halfSim halfSim (stateTape 0 (some B)) (counterTape B 0)) 0 tw2) m
        cfg.virtSpaceAt ≤ S ∧ cfg.h2.natAbs ≤ B := by
    intro k
    induction k with
    | zero =>
        intro _
        refine ⟨by simp [MultiTM.runFrom], fun m hm => ?_⟩
        have hm0 : m = 0 := by omega
        subst hm0
        exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega),
          by dsimp only [MultiTM.runFrom, MultiTM.MConfig.h2]; omega⟩
    | succ k ihk =>
        intro hk
        rcases ihk (by omega) with ⟨hrk, hspk⟩
        have hw1 : tw2 (k : ℤ) = .one := by rw [htw2, if_pos (by omega)]
        have hs1 : U.step x (.running .initNeg12A 0 (vec5 0 ((B : ℤ) - 2 * (k : ℤ)) ((B : ℤ) - 2 * (k : ℤ)) 0 0)
            (vec5 (tableTape [] (some B)) halfSim halfSim (stateTape 0 (some B)) (counterTape B 0)) (k : ℤ) tw2) =
            .running .initNeg12B 0 (vec5 0 ((B : ℤ) - 2 * (k : ℤ) - 1) ((B : ℤ) - 2 * (k : ℤ) - 1) 0 0)
              (vec5 (tableTape [] (some B)) halfSim halfSim (stateTape 0 (some B)) (counterTape B 0)) (k : ℤ) tw2 := by
          rw [MultiTM.step_vec5 (hδ := by
            dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hw1, ↓reduceIte]; rfl)]
          simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hw1]
        have hs2 : U.step x (.running .initNeg12B 0 (vec5 0 ((B : ℤ) - 2 * (k : ℤ) - 1) ((B : ℤ) - 2 * (k : ℤ) - 1) 0 0)
            (vec5 (tableTape [] (some B)) halfSim halfSim (stateTape 0 (some B)) (counterTape B 0)) (k : ℤ) tw2) =
            .running .initNeg12A 0 (vec5 0 ((B : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) ((B : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) 0 0)
              (vec5 (tableTape [] (some B)) halfSim halfSim (stateTape 0 (some B)) (counterTape B 0)) ((k + 1 : ℕ) : ℤ) tw2 := by
          rw [MultiTM.step_vec5 (hδ := by
            dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4])]
          simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq]
          congr 1; exact vec5_eq rfl (by omega) (by omega) rfl rfl
        constructor
        · rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, MultiTM.runFrom_add _ _ _ (2 * k + 1) 1,
            MultiTM.runFrom_add _ _ _ (2 * k) 1, MultiTM.runFrom_one, MultiTM.runFrom_one, hrk, hs1, hs2]
        · intro m hm
          by_cases hm1 : m ≤ 2 * k
          · exact hspk m hm1
          · by_cases hm2 : m = 2 * k + 1
            · subst hm2; rw [MultiTM.runFrom_add, hrk, MultiTM.runFrom_one, hs1]
              exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega),
                by dsimp only [MultiTM.MConfig.h2]; omega⟩
            · have hmeq : m = 2 * k + 1 + 1 := by omega
              subst hmeq
              rw [MultiTM.runFrom_add _ _ _ (2 * k + 1) 1, MultiTM.runFrom_add _ _ _ (2 * k) 1,
                MultiTM.runFrom_one, MultiTM.runFrom_one, hrk, hs1, hs2]
              exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega),
                by dsimp only [MultiTM.MConfig.h2]; omega⟩
  have hneg12_end : U.step x (.running .initNeg12A 0 (vec5 0 (-(B : ℤ)) (-(B : ℤ)) 0 0)
      (vec5 (tableTape [] (some B)) halfSim halfSim (stateTape 0 (some B)) (counterTape B 0)) (B : ℤ) tw2) =
      .running .initMarkNeg12 0 (vec5 0 (-((B + 1 : ℕ) : ℤ)) (-((B + 1 : ℕ) : ℤ)) 0 0)
        (vec5 (tableTape [] (some B)) halfSim halfSim (stateTape 0 (some B)) (counterTape B 0)) (B : ℤ) tw2 := by
    have hw_bl : tw2 (B : ℤ) = .blank := by rw [htw2, if_neg (by omega)]
    rw [MultiTM.step_vec5 (hδ := by
      dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hw_bl]; rfl)]
    simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hw_bl]
    congr 1; exact vec5_eq rfl (by omega) (by omega) rfl rfl
  -- Phase 7: `.initMarkNeg12` writes `.bound` at `-(B + 1)` on Tapes 1 & 2 -> `.initBack12`.
  have hup_sim : Function.update halfSim (-((B + 1 : ℕ) : ℤ)) .bound = simWorkTape (fun _ => .blank) (some B) := by
    funext p; by_cases hp : p = -((B + 1 : ℕ) : ℤ)
    · subst hp; rw [Function.update_self]; unfold simWorkTape; dsimp only; rw [if_pos (by omega)]
    · rw [Function.update_of_ne hp]; dsimp only [halfSim]; unfold simWorkTape; dsimp only
      by_cases hp2 : p = ((B + 1 : ℕ) : ℤ)
      · rw [if_pos hp2, if_pos (by omega)]
      · rw [if_neg hp2, if_neg (by omega)]; rfl
  have hmarkNeg12 : U.step x (.running .initMarkNeg12 0 (vec5 0 (-((B + 1 : ℕ) : ℤ)) (-((B + 1 : ℕ) : ℤ)) 0 0)
      (vec5 (tableTape [] (some B)) halfSim halfSim (stateTape 0 (some B)) (counterTape B 0)) (B : ℤ) tw2) =
      .running .initBack12 0 (vec5 0 (-(B : ℤ)) (-(B : ℤ)) 0 0)
        (vec5 (tableTape [] (some B)) (simWorkTape (fun _ => .blank) (some B))
          (simWorkTape (fun _ => .blank) (some B)) (stateTape 0 (some B)) (counterTape B 0))
        ((B : ℤ) - 1) tw2 := by
    rw [MultiTM.step_vec5 (hδ := by
      dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4])]
    simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, hup_sim]
    congr 1; exact vec5_eq rfl (by omega) (by omega) rfl rfl
  -- Phase 8: `.initBack12` moves Tapes 1 & 2 from `-B` back to `0` while `hw2` moves from `B - 1` to `-1` -> `.loadStepIn`.
  have hback12 : ∀ (k : ℕ), k ≤ B →
      U.runFrom x (.running .initBack12 0 (vec5 0 (-(B : ℤ)) (-(B : ℤ)) 0 0)
        (vec5 (tableTape [] (some B)) (simWorkTape (fun _ => .blank) (some B))
          (simWorkTape (fun _ => .blank) (some B)) (stateTape 0 (some B)) (counterTape B 0))
        ((B : ℤ) - 1) tw2) k =
        .running .initBack12 0 (vec5 0 (-(B : ℤ) + (k : ℤ)) (-(B : ℤ) + (k : ℤ)) 0 0)
          (vec5 (tableTape [] (some B)) (simWorkTape (fun _ => .blank) (some B))
            (simWorkTape (fun _ => .blank) (some B)) (stateTape 0 (some B)) (counterTape B 0))
          ((B : ℤ) - 1 - (k : ℤ)) tw2 ∧
      ∀ m ≤ k,
        let cfg := U.runFrom x (.running .initBack12 0 (vec5 0 (-(B : ℤ)) (-(B : ℤ)) 0 0)
          (vec5 (tableTape [] (some B)) (simWorkTape (fun _ => .blank) (some B))
            (simWorkTape (fun _ => .blank) (some B)) (stateTape 0 (some B)) (counterTape B 0))
          ((B : ℤ) - 1) tw2) m
        cfg.virtSpaceAt ≤ S ∧ cfg.h2.natAbs ≤ B := by
    intro k
    induction k with
    | zero =>
        intro _
        refine ⟨by simp [MultiTM.runFrom], fun m hm => ?_⟩
        have hm0 : m = 0 := by omega
        subst hm0
        exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega),
          by dsimp only [MultiTM.runFrom, MultiTM.MConfig.h2]; omega⟩
    | succ k ihk =>
        intro hk
        rcases ihk (by omega) with ⟨hrk, hspk⟩
        have hw1 : tw2 ((B : ℤ) - 1 - (k : ℤ)) = .one := by rw [htw2, if_pos (by omega)]
        have hst : U.step x (.running .initBack12 0 (vec5 0 (-(B : ℤ) + (k : ℤ)) (-(B : ℤ) + (k : ℤ)) 0 0)
            (vec5 (tableTape [] (some B)) (simWorkTape (fun _ => .blank) (some B))
              (simWorkTape (fun _ => .blank) (some B)) (stateTape 0 (some B)) (counterTape B 0))
            ((B : ℤ) - 1 - (k : ℤ)) tw2) =
            .running .initBack12 0 (vec5 0 (-(B : ℤ) + ((k + 1 : ℕ) : ℤ)) (-(B : ℤ) + ((k + 1 : ℕ) : ℤ)) 0 0)
              (vec5 (tableTape [] (some B)) (simWorkTape (fun _ => .blank) (some B))
                (simWorkTape (fun _ => .blank) (some B)) (stateTape 0 (some B)) (counterTape B 0))
              ((B : ℤ) - 1 - ((k + 1 : ℕ) : ℤ)) tw2 := by
          rw [MultiTM.step_vec5 (hδ := by
            dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hw1, ↓reduceIte]; rfl)]
          simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hw1]
          congr 1
          · exact vec5_eq rfl (by omega) (by omega) rfl rfl
          · omega
        constructor
        · rw [MultiTM.runFrom_add, hrk, MultiTM.runFrom_one, hst]
        · intro m hm
          by_cases hm1 : m ≤ k
          · exact hspk m hm1
          · have hmeq : m = k + 1 := by omega
            subst hmeq; rw [MultiTM.runFrom_add, hrk, MultiTM.runFrom_one, hst]
            exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega),
              by dsimp only [MultiTM.MConfig.h2]; omega⟩
  have hback12_end : U.step x (.running .initBack12 0 (vec5 0 0 0 0 0)
      (vec5 (tableTape [] (some B)) (simWorkTape (fun _ => .blank) (some B))
        (simWorkTape (fun _ => .blank) (some B)) (stateTape 0 (some B)) (counterTape B 0))
      (-1) tw2) =
      .running .loadStepIn 0 (vec5 0 0 0 0 0)
        (vec5 (tableTape [] (some B)) (simWorkTape (fun _ => .blank) (some B))
          (simWorkTape (fun _ => .blank) (some B)) (stateTape 0 (some B)) (counterTape B 0))
        (-1) tw2 := by
    have hw_bl : tw2 (-1) = .blank := by rw [htw2, if_neg (by omega)]
    rw [MultiTM.step_vec5 (hδ := by
      dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hw_bl, ↓reduceIte]; rfl)]
    simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hw_bl]
  -- Stitch all 8 phases together cleanly!
  rcases hloop B (le_refl _) with ⟨hr_loop, hsp_loop⟩
  have hBneg1 : (B : ℤ) - 1 - (B : ℤ) = -1 := by omega
  rw [hBneg1] at hr_loop
  rcases htail_mid 7 (le_refl _) with ⟨hr_tail, hsp_tail⟩
  rcases hrew034 (15 * B + 8) (B : ℤ) (B : ℤ) ((15 * B + 7 : ℕ) : ℤ)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) with ⟨hr_rew, hsp_rew⟩
  rcases hneg12 B (le_refl _) with ⟨hr_neg, hsp_neg⟩
  have hBneg : (B : ℤ) - 2 * (B : ℤ) = -(B : ℤ) := by omega
  rw [hBneg] at hr_neg
  rcases hback12 B (le_refl _) with ⟨hr_back, hsp_back⟩
  have hBzero : -(B : ℤ) + (B : ℤ) = 0 := by omega
  rw [hBzero, hBneg1] at hr_back
  let c0 : MultiTM.MConfig UnivState 5 := .running .init0 0 (vec5 0 0 0 0 0)
    (vec5 (fun _ => .blank) (fun _ => .blank) (fun _ => .blank) (fun _ => .blank) (fun _ => .blank)) (B : ℤ) tw2
  let t1 := 2
  let t2 := t1 + 15 * B
  let t3 := t2 + 1
  let t4 := t3 + 7
  let t5 := t4 + 1
  let t6 := t5 + 1
  let t7 := t6 + (15 * B + 8 + 1)
  let t8 := t7 + 2 * B
  let t9 := t8 + 1
  let t10 := t9 + 1
  let t11 := t10 + B
  let t_tot := t11 + 1
  have hR1 : U.runFrom x c0 t1 = .running (.initLoop ⟨0, by omega⟩) 0 (vec5 0 0 0 0 0)
      (vec5 negBound (fun _ => .blank) (fun _ => .blank) negBound (cntPre 0)) ((B : ℤ) - 1) tw2 := by
    dsimp only [t1]; rw [show (2 : ℕ) = 1 + 1 from rfl, MultiTM.runFrom_add, MultiTM.runFrom_one,
      MultiTM.runFrom_one, hp1_1, hp1_2]
  have hR2 : U.runFrom x c0 t2 = .running (.initLoop ⟨0, by omega⟩) 0
      (vec5 (B : ℤ) (B : ℤ) (B : ℤ) (B : ℤ) ((15 * B : ℕ) : ℤ))
      (vec5 negBound (fun _ => .blank) (fun _ => .blank) negBound (cntPre (15 * B))) (-1) tw2 := by
    dsimp only [t2]; rw [MultiTM.runFrom_add, hR1]; exact hr_loop
  have hR3 : U.runFrom x c0 t3 = .running (.initTail ⟨0, by omega⟩) 0
      (vec5 ((B + 1 : ℕ) : ℤ) ((B + 1 : ℕ) : ℤ) ((B + 1 : ℕ) : ℤ) ((B + 1 : ℕ) : ℤ) ((15 * B : ℕ) : ℤ))
      (vec5 negBound (fun _ => .blank) (fun _ => .blank) negBound (cntPre (15 * B))) (-1) tw2 := by
    dsimp only [t3]; rw [MultiTM.runFrom_add, hR2, MultiTM.runFrom_one, hloop_exit]
  have hR4 : U.runFrom x c0 t4 = .running (.initTail ⟨7, by omega⟩) 0
      (vec5 ((B + 1 : ℕ) : ℤ) ((B + 1 : ℕ) : ℤ) ((B + 1 : ℕ) : ℤ) ((B + 1 : ℕ) : ℤ) ((15 * B + 7 : ℕ) : ℤ))
      (vec5 negBound (fun _ => .blank) (fun _ => .blank) negBound (cntPre (15 * B + 7))) (-1) tw2 := by
    dsimp only [t4]; rw [MultiTM.runFrom_add, hR3]; exact hr_tail
  have hR5 : U.runFrom x c0 t5 = .running .initMarkPos 0
      (vec5 ((B + 1 : ℕ) : ℤ) ((B + 1 : ℕ) : ℤ) ((B + 1 : ℕ) : ℤ) ((B + 1 : ℕ) : ℤ) ((15 * B + 8 : ℕ) : ℤ))
      (vec5 negBound (fun _ => .blank) (fun _ => .blank) negBound (cntPre (15 * B + 8))) (-1) tw2 := by
    dsimp only [t5]; rw [MultiTM.runFrom_add, hR4, MultiTM.runFrom_one, htail_end]
  have hR6 : U.runFrom x c0 t6 = .running .initRew034 0
      (vec5 (B : ℤ) (B : ℤ) (B : ℤ) (B : ℤ) ((15 * B + 7 : ℕ) : ℤ))
      (vec5 (tableTape [] (some B)) halfSim halfSim (stateTape 0 (some B)) (counterTape B 0)) 0 tw2 := by
    dsimp only [t6]; rw [MultiTM.runFrom_add, hR5, MultiTM.runFrom_one, hmarkPos]
  have hR7 : U.runFrom x c0 t7 = .running .initNeg12A 0 (vec5 0 (B : ℤ) (B : ℤ) 0 0)
      (vec5 (tableTape [] (some B)) halfSim halfSim (stateTape 0 (some B)) (counterTape B 0)) 0 tw2 := by
    dsimp only [t7]; rw [MultiTM.runFrom_add, hR6]; exact hr_rew
  have hR8 : U.runFrom x c0 t8 = .running .initNeg12A 0 (vec5 0 (-(B : ℤ)) (-(B : ℤ)) 0 0)
      (vec5 (tableTape [] (some B)) halfSim halfSim (stateTape 0 (some B)) (counterTape B 0)) (B : ℤ) tw2 := by
    dsimp only [t8]; rw [MultiTM.runFrom_add, hR7]; exact hr_neg
  have hR9 : U.runFrom x c0 t9 = .running .initMarkNeg12 0
      (vec5 0 (-((B + 1 : ℕ) : ℤ)) (-((B + 1 : ℕ) : ℤ)) 0 0)
      (vec5 (tableTape [] (some B)) halfSim halfSim (stateTape 0 (some B)) (counterTape B 0)) (B : ℤ) tw2 := by
    dsimp only [t9]; rw [MultiTM.runFrom_add, hR8, MultiTM.runFrom_one, hneg12_end]
  have hR10 : U.runFrom x c0 t10 = .running .initBack12 0 (vec5 0 (-(B : ℤ)) (-(B : ℤ)) 0 0)
      (vec5 (tableTape [] (some B)) (simWorkTape (fun _ => .blank) (some B))
        (simWorkTape (fun _ => .blank) (some B)) (stateTape 0 (some B)) (counterTape B 0))
      ((B : ℤ) - 1) tw2 := by
    dsimp only [t10]; rw [MultiTM.runFrom_add, hR9, MultiTM.runFrom_one, hmarkNeg12]
  have hR11 : U.runFrom x c0 t11 = .running .initBack12 0 (vec5 0 0 0 0 0)
      (vec5 (tableTape [] (some B)) (simWorkTape (fun _ => .blank) (some B))
        (simWorkTape (fun _ => .blank) (some B)) (stateTape 0 (some B)) (counterTape B 0)) (-1) tw2 := by
    dsimp only [t11]; rw [MultiTM.runFrom_add, hR10]; exact hr_back
  have hq0 : U.q₀ = .init0 := rfl
  refine ⟨t_tot, ?_, ?_⟩
  · rw [hq0, hvec0, hbl5]
    change U.runFrom x c0 t_tot = _
    dsimp only [t_tot]; rw [MultiTM.runFrom_add, hR11, MultiTM.runFrom_one, hback12_end]
  · intro m hm
    rw [hq0, hvec0, hbl5]
    change (U.runFrom x c0 m).virtSpaceAt ≤ S ∧ (U.runFrom x c0 m).h2.natAbs ≤ B
    by_cases h0 : m = 0
    · subst h0
      exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega),
        by dsimp only [c0, MultiTM.runFrom, MultiTM.MConfig.h2]; omega⟩
    · by_cases h1 : m = 1
      · subst h1; rw [MultiTM.runFrom_one, hp1_1]
        exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega),
          by dsimp only [MultiTM.MConfig.h2]; omega⟩
      · by_cases h2 : m ≤ t2
        · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show t1 ≤ m by dsimp only [t1]; omega)
          rw [MultiTM.runFrom_add, hR1]; exact hsp_loop r (by dsimp only [t2] at h2; omega)
        · by_cases h3 : m ≤ t3
          · have heq : m = t3 := by dsimp only [t3] at h3 ⊢; omega
            subst heq; rw [hR3]
            exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega),
              by dsimp only [MultiTM.MConfig.h2]; omega⟩
          · by_cases h4 : m ≤ t4
            · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show t3 ≤ m by omega)
              rw [MultiTM.runFrom_add, hR3]; exact hsp_tail r (by dsimp only [t4] at h4; omega)
            · by_cases h5 : m ≤ t5
              · have heq : m = t5 := by dsimp only [t5] at h5 ⊢; omega
                subst heq; rw [hR5]
                exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega),
                  by dsimp only [MultiTM.MConfig.h2]; omega⟩
              · by_cases h6 : m ≤ t6
                · have heq : m = t6 := by dsimp only [t6] at h6 ⊢; omega
                  subst heq; rw [hR6]
                  exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega),
                    by dsimp only [MultiTM.MConfig.h2]; omega⟩
                · by_cases h7 : m ≤ t7
                  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show t6 ≤ m by omega)
                    rw [MultiTM.runFrom_add, hR6]; exact hsp_rew r (by dsimp only [t7] at h7; omega)
                  · by_cases h8 : m ≤ t8
                    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show t7 ≤ m by omega)
                      rw [MultiTM.runFrom_add, hR7]; exact hsp_neg r (by dsimp only [t8] at h8; omega)
                    · by_cases h9 : m ≤ t9
                      · have heq : m = t9 := by dsimp only [t9] at h9 ⊢; omega
                        subst heq; rw [hR9]
                        exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega),
                          by dsimp only [MultiTM.MConfig.h2]; omega⟩
                      · by_cases h10 : m ≤ t10
                        · have heq : m = t10 := by dsimp only [t10] at h10 ⊢; omega
                          subst heq; rw [hR10]
                          exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega),
                            by dsimp only [MultiTM.MConfig.h2]; omega⟩
                        · by_cases h11 : m ≤ t11
                          · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show t10 ≤ m by omega)
                            rw [MultiTM.runFrom_add, hR10]; exact hsp_back r (by dsimp only [t11] at h11; omega)
                          · have heq : m = t_tot := by dsimp only [t_tot] at hm ⊢; omega
                            subst heq; dsimp only [t_tot]; rw [MultiTM.runFrom_add, hR11, MultiTM.runFrom_one, hback12_end]
                            exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega),
                              by dsimp only [MultiTM.MConfig.h2]; omega⟩

-- Elementary binary carry lemmas for the `(15 * B + 8)`-bit counter on Tape 4.
private lemma exists_first_zero_bit : ∀ (W v : ℕ), v + 1 < 2 ^ W →
    ∃ k < W, (∀ i < k, v.testBit i = true) ∧ v.testBit k = false := by
  intro W
  induction W with
  | zero => intro v hv; simp at hv
  | succ W ihW =>
      intro v hv
      by_cases h0 : v % 2 = 0
      · refine ⟨0, Nat.succ_pos W, fun i hi => by omega, ?_⟩
        simp [Nat.testBit_zero, h0]
      · have hmod : v % 2 = 1 := by omega
        have hlt : v / 2 + 1 < 2 ^ W := by rw [pow_succ] at hv; omega
        rcases ihW (v / 2) hlt with ⟨k', hk', hall, hk0⟩
        refine ⟨k' + 1, by omega, ?_, ?_⟩
        · intro i hi
          cases i with
          | zero => simp [Nat.testBit_zero, hmod]
          | succ i => rw [Nat.testBit_succ]; exact hall i (by omega)
        · rw [Nat.testBit_succ]; exact hk0

private lemma testBit_succ_of_first_zero : ∀ (k v : ℕ),
    (∀ i < k, v.testBit i = true) → v.testBit k = false →
    ∀ i : ℕ, (v + 1).testBit i = if i < k then false else if i = k then true else v.testBit i := by
  intro k
  induction k with
  | zero =>
      intro v _ h0 i
      have hmod : v % 2 = 0 := by simp [Nat.testBit_zero] at h0; omega
      cases i with
      | zero => simp [Nat.testBit_zero]; omega
      | succ i =>
          simp only [Nat.not_lt_zero, ↓reduceIte, Nat.succ_ne_zero, Nat.testBit_succ]
          have hdiv : (v + 1) / 2 = v / 2 := by omega
          rw [hdiv]
  | succ k ihk =>
      intro v hall hk0 i
      have h0 : v.testBit 0 = true := hall 0 (Nat.succ_pos k)
      have hmod : v % 2 = 1 := by simp [Nat.testBit_zero] at h0; omega
      have hdiv : (v + 1) / 2 = v / 2 + 1 := by omega
      cases i with
      | zero => simp [Nat.testBit_zero]; omega
      | succ i =>
          rw [Nat.testBit_succ, hdiv]
          have hall' : ∀ j < k, (v / 2).testBit j = true := fun j hj => by
            have := hall (j + 1) (by omega); rwa [Nat.testBit_succ] at this
          have hk0' : (v / 2).testBit k = false := by rwa [Nat.testBit_succ] at hk0
          rw [ihk (v / 2) hall' hk0' i]
          by_cases h1 : i < k
          · simp [h1]
          · by_cases h2 : i = k
            · subst h2; simp
            · simp only [h1, h2, ↓reduceIte, show ¬ (i + 1 < k + 1) by omega, show i + 1 ≠ k + 1 by omega]
              rw [Nat.testBit_succ]

private lemma testBit_two_pow_sub_one : ∀ (W i : ℕ), i < W → (2 ^ W - 1).testBit i = true := by
  intro W
  induction W with
  | zero => intro i hi; omega
  | succ W ihW =>
      intro i hi
      have hpos : 1 ≤ 2 ^ W := Nat.one_le_pow W 2 (by omega)
      cases i with
      | zero =>
          simp only [Nat.testBit_zero, decide_eq_true_eq]
          rw [pow_succ]; omega
      | succ i =>
          rw [Nat.testBit_succ]
          have hdiv : (2 ^ (W + 1) - 1) / 2 = 2 ^ W - 1 := by rw [pow_succ]; omega
          rw [hdiv]
          exact ihW i (by omega)

/-- Counter increment (no overflow): when `v + 1 < 2 ^ (15 * B + 8)`, `.cntInc` increments Tape 4
from `counterTape B v` to `counterTape B (v + 1)` and returns to `.simStart` with `h4 = 0`,
leaving all other tapes, heads, and Work Tape 2 untouched. -/
private lemma univMulti_true_cntInc_ok (x : List Bool) (B v : ℕ) (hv : v + 1 < 2 ^ (15 * B + 8))
    (ih : ℕ) (h0 h1 h2 h3 : ℤ) (t0 t1 t2 t3 : ℤ → MSym) (hw2 : ℤ) (tw2 : ℤ → WorkSym)
    (h0S : h0.natAbs ≤ 15 * B + 8) (h1S : h1.natAbs ≤ 15 * B + 8)
    (h2S : h2.natAbs ≤ 15 * B + 8) (h3S : h3.natAbs ≤ 15 * B + 8) :
    let U := univMulti true
    ∃ s : ℕ,
      U.runFrom x (.running .cntInc ih (vec5 h0 h1 h2 h3 0)
        (vec5 t0 t1 t2 t3 (counterTape B v)) hw2 tw2) s =
        .running .simStart ih (vec5 h0 h1 h2 h3 0)
          (vec5 t0 t1 t2 t3 (counterTape B (v + 1))) hw2 tw2 ∧
      ∀ m ≤ s,
        let cfg := U.runFrom x (.running .cntInc ih (vec5 h0 h1 h2 h3 0)
          (vec5 t0 t1 t2 t3 (counterTape B v)) hw2 tw2) m
        cfg.virtSpaceAt ≤ 15 * B + 8 ∧ cfg.h2 = hw2 := by
  dsimp only
  let U := univMulti true
  let W := 15 * B + 8
  rcases exists_first_zero_bit W v hv with ⟨k, hkW, hall, hk0⟩
  let clearTape : ℕ → ℤ → MSym := fun j p =>
    if 0 ≤ p ∧ p < (j : ℤ) then .zero else counterTape B v p
  have hclear0 : clearTape 0 = counterTape B v := by
    funext p; dsimp only [clearTape]; rw [if_neg (by omega)]
  have hcarry : ∀ j ≤ k,
      U.runFrom x (.running .cntInc ih (vec5 h0 h1 h2 h3 0)
        (vec5 t0 t1 t2 t3 (counterTape B v)) hw2 tw2) j =
        .running .cntInc ih (vec5 h0 h1 h2 h3 (j : ℤ))
          (vec5 t0 t1 t2 t3 (clearTape j)) hw2 tw2 ∧
      ∀ m ≤ j,
        let cfg := U.runFrom x (.running .cntInc ih (vec5 h0 h1 h2 h3 0)
          (vec5 t0 t1 t2 t3 (counterTape B v)) hw2 tw2) m
        cfg.virtSpaceAt ≤ W ∧ cfg.h2 = hw2 := by
    intro j
    induction j with
    | zero =>
        intro _
        refine ⟨by simp [MultiTM.runFrom, hclear0], fun m hm => ?_⟩
        have hm0 : m = 0 := by omega
        subst hm0
        exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ h0S h1S h2S h3S (by omega), rfl⟩
    | succ j ihj =>
        intro hj
        rcases ihj (by omega) with ⟨hrj, hspj⟩
        have hone : clearTape j (j : ℤ) = .one := by
          dsimp only [clearTape]; rw [if_neg (by omega), counterTape_at (by omega), hall j (by omega)]; rfl
        have hupd : Function.update (clearTape j) (j : ℤ) .zero = clearTape (j + 1) := by
          funext p; by_cases hp : p = (j : ℤ)
          · subst hp; rw [Function.update_self]; dsimp only [clearTape]; rw [if_pos (by omega)]
          · rw [Function.update_of_ne hp]; dsimp only [clearTape]
            have hiff : (0 ≤ p ∧ p < (j : ℤ)) ↔ (0 ≤ p ∧ p < ((j + 1 : ℕ) : ℤ)) := by omega
            rw [if_congr hiff rfl rfl]
        have hst : U.step x (.running .cntInc ih (vec5 h0 h1 h2 h3 (j : ℤ))
            (vec5 t0 t1 t2 t3 (clearTape j)) hw2 tw2) =
            .running .cntInc ih (vec5 h0 h1 h2 h3 ((j + 1 : ℕ) : ℤ))
              (vec5 t0 t1 t2 t3 (clearTape (j + 1))) hw2 tw2 := by
          rw [MultiTM.step_vec5 (hδ := by
            dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hone]; rfl)]
          simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, hupd]
          congr 1
        constructor
        · rw [MultiTM.runFrom_add, hrj, MultiTM.runFrom_one, hst]
        · intro m hm
          by_cases hm1 : m ≤ j
          · exact hspj m hm1
          · have hmeq : m = j + 1 := by omega
            subst hmeq; rw [MultiTM.runFrom_add, hrj, MultiTM.runFrom_one, hst]
            exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ h0S h1S h2S h3S (by omega), rfl⟩
  -- Flip bit `k` from `.zero` to `.one` -> `counterTape B (v + 1)` and enter `.cntRewind` at `k - 1`.
  have hzero_k : clearTape k (k : ℤ) = .zero := by
    dsimp only [clearTape]; rw [if_neg (by omega), counterTape_at hkW, hk0]; rfl
  have hupd_fin : Function.update (clearTape k) (k : ℤ) .one = counterTape B (v + 1) := by
    funext p
    have hkW' : k < 15 * B + 8 := hkW
    have hbit := testBit_succ_of_first_zero k v hall hk0
    by_cases hp : p = (k : ℤ)
    · subst hp; rw [Function.update_self, counterTape_at hkW', hbit k]; simp
    · rw [Function.update_of_ne hp]; dsimp only [clearTape]
      by_cases hlt : 0 ≤ p ∧ p < (k : ℤ)
      · rw [if_pos hlt]
        have hp_lt : p.toNat < k := by omega
        have hp_W : p.toNat < 15 * B + 8 := by omega
        have hp_eq : p = (p.toNat : ℤ) := by omega
        rw [hp_eq, counterTape_at hp_W, hbit p.toNat, if_pos hp_lt]; rfl
      · rw [if_neg hlt]; unfold counterTape
        by_cases hb : p = -1 ∨ p = ((15 * B + 8 : ℕ) : ℤ)
        · rw [if_pos hb, if_pos hb]
        · rw [if_neg hb, if_neg hb]
          by_cases hmid : 0 ≤ p ∧ p < ((15 * B + 8 : ℕ) : ℤ)
          · have h1 : ¬ p.toNat < k := by omega
            have h2 : p.toNat ≠ k := by omega
            rw [if_pos hmid, if_pos hmid, hbit p.toNat, if_neg h1, if_neg h2]
          · rw [if_neg hmid, if_neg hmid]
  have hflip : U.step x (.running .cntInc ih (vec5 h0 h1 h2 h3 (k : ℤ))
      (vec5 t0 t1 t2 t3 (clearTape k)) hw2 tw2) =
      .running .cntRewind ih (vec5 h0 h1 h2 h3 ((k : ℤ) - 1))
        (vec5 t0 t1 t2 t3 (counterTape B (v + 1))) hw2 tw2 := by
    rw [MultiTM.step_vec5 (hδ := by
      dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hzero_k]; rfl)]
    simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, hupd_fin]
  -- Rewind Tape 4 from `k - 1` down to `-1` and step Right to `0` -> `.simStart`.
  have hrew : ∀ (j : ℕ), j ≤ k →
      U.runFrom x (.running .cntRewind ih (vec5 h0 h1 h2 h3 ((j : ℤ) - 1))
        (vec5 t0 t1 t2 t3 (counterTape B (v + 1))) hw2 tw2) (j + 1) =
        .running .simStart ih (vec5 h0 h1 h2 h3 0)
          (vec5 t0 t1 t2 t3 (counterTape B (v + 1))) hw2 tw2 ∧
      ∀ m ≤ j + 1,
        let cfg := U.runFrom x (.running .cntRewind ih (vec5 h0 h1 h2 h3 ((j : ℤ) - 1))
          (vec5 t0 t1 t2 t3 (counterTape B (v + 1))) hw2 tw2) m
        cfg.virtSpaceAt ≤ W ∧ cfg.h2 = hw2 := by
    intro j
    induction j with
    | zero =>
        intro _
        have hst : U.step x (.running .cntRewind ih (vec5 h0 h1 h2 h3 (-1))
            (vec5 t0 t1 t2 t3 (counterTape B (v + 1))) hw2 tw2) =
            .running .simStart ih (vec5 h0 h1 h2 h3 0)
              (vec5 t0 t1 t2 t3 (counterTape B (v + 1))) hw2 tw2 := by
          have hb := counterTape_neg1 B (v + 1)
          rw [MultiTM.step_vec5 (hδ := by
            dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hb, ↓reduceIte]; rfl)]
          simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hb]
          congr 1
        constructor
        · simp only [Nat.cast_zero, Int.zero_sub, Nat.zero_add, MultiTM.runFrom_one]; exact hst
        · intro m hm
          simp only [Nat.cast_zero, Int.zero_sub]
          cases m with
          | zero => exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ h0S h1S h2S h3S (by omega), rfl⟩
          | succ m =>
              have hm0 : m = 0 := by omega
              subst hm0; rw [MultiTM.runFrom_one, hst]
              exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ h0S h1S h2S h3S (by omega), rfl⟩
    | succ j ihj =>
        intro hj
        have hne : counterTape B (v + 1) (((j + 1 : ℕ) : ℤ) - 1) ≠ .bound :=
          counterTape_ne_bound (by omega) (by omega)
        have hst : U.step x (.running .cntRewind ih (vec5 h0 h1 h2 h3 (((j + 1 : ℕ) : ℤ) - 1))
            (vec5 t0 t1 t2 t3 (counterTape B (v + 1))) hw2 tw2) =
            .running .cntRewind ih (vec5 h0 h1 h2 h3 ((j : ℤ) - 1))
              (vec5 t0 t1 t2 t3 (counterTape B (v + 1))) hw2 tw2 := by
          rw [MultiTM.step_vec5 (hδ := by
            dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hne, ↓reduceIte]; rfl)]
          simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq]
          congr 1; exact vec5_eq rfl rfl rfl rfl (by omega)
        rcases ihj (by omega) with ⟨hr, hsp⟩
        constructor
        · change U.runFrom x (U.step x _) (j + 1) = _; rw [hst]; exact hr
        · intro m hm
          cases m with
          | zero => exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ h0S h1S h2S h3S (by omega), rfl⟩
          | succ m =>
              change (U.runFrom x (U.step x _) m).virtSpaceAt ≤ W ∧ (U.runFrom x (U.step x _) m).h2 = hw2
              rw [hst]; exact hsp m (by omega)
  rcases hcarry k (le_refl _) with ⟨hr_c, hsp_c⟩
  rcases hrew k (le_refl _) with ⟨hr_r, hsp_r⟩
  have h1 : U.runFrom x (.running .cntInc ih (vec5 h0 h1 h2 h3 0)
      (vec5 t0 t1 t2 t3 (counterTape B v)) hw2 tw2) (k + 1) =
      .running .cntRewind ih (vec5 h0 h1 h2 h3 ((k : ℤ) - 1))
        (vec5 t0 t1 t2 t3 (counterTape B (v + 1))) hw2 tw2 := by
    rw [MultiTM.runFrom_add, hr_c, MultiTM.runFrom_one, hflip]
  refine ⟨k + 1 + (k + 1), ?_, ?_⟩
  · rw [MultiTM.runFrom_add, h1]; exact hr_r
  · intro m hm
    by_cases hm1 : m ≤ k
    · exact hsp_c m hm1
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ m by omega)
      rw [MultiTM.runFrom_add, hr_c]
      cases r with
      | zero => exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ h0S h1S h2S h3S (by omega), rfl⟩
      | succ r =>
          change (U.runFrom x (U.step x _) r).virtSpaceAt ≤ W ∧ (U.runFrom x (U.step x _) r).h2 = hw2
          rw [hflip]; exact hsp_r r (by omega)

/-- Counter overflow: when `v = 2 ^ (15 * B + 8) - 1`, `.cntInc` scans all `15 * B + 8` ones,
hits `.bound` at `15 * B + 8`, and halts returning `false` within virtual space `15 * B + 8`. -/
private lemma univMulti_true_cntInc_overflow (x : List Bool) (B : ℕ)
    (ih : ℕ) (h0 h1 h2 h3 : ℤ) (t0 t1 t2 t3 : ℤ → MSym) (hw2 : ℤ) (tw2 : ℤ → WorkSym)
    (h0S : h0.natAbs ≤ 15 * B + 8) (h1S : h1.natAbs ≤ 15 * B + 8)
    (h2S : h2.natAbs ≤ 15 * B + 8) (h3S : h3.natAbs ≤ 15 * B + 8) :
    let U := univMulti true
    let v := 2 ^ (15 * B + 8) - 1
    ∃ s : ℕ,
      (U.runFrom x (.running .cntInc ih (vec5 h0 h1 h2 h3 0)
        (vec5 t0 t1 t2 t3 (counterTape B v)) hw2 tw2) s).output? = some false ∧
      ∀ m ≤ s,
        let cfg := U.runFrom x (.running .cntInc ih (vec5 h0 h1 h2 h3 0)
          (vec5 t0 t1 t2 t3 (counterTape B v)) hw2 tw2) m
        cfg.virtSpaceAt ≤ 15 * B + 8 ∧ cfg.h2 = hw2 := by
  dsimp only
  let U := univMulti true
  let W := 15 * B + 8
  let v := 2 ^ W - 1
  let clearTape : ℕ → ℤ → MSym := fun j p =>
    if 0 ≤ p ∧ p < (j : ℤ) then .zero else counterTape B v p
  have hclear0 : clearTape 0 = counterTape B v := by
    funext p; dsimp only [clearTape]; rw [if_neg (by omega)]
  have hscan : ∀ j ≤ W,
      U.runFrom x (.running .cntInc ih (vec5 h0 h1 h2 h3 0)
        (vec5 t0 t1 t2 t3 (counterTape B v)) hw2 tw2) j =
        .running .cntInc ih (vec5 h0 h1 h2 h3 (j : ℤ))
          (vec5 t0 t1 t2 t3 (clearTape j)) hw2 tw2 ∧
      ∀ m ≤ j,
        let cfg := U.runFrom x (.running .cntInc ih (vec5 h0 h1 h2 h3 0)
          (vec5 t0 t1 t2 t3 (counterTape B v)) hw2 tw2) m
        cfg.virtSpaceAt ≤ W ∧ cfg.h2 = hw2 := by
    intro j
    induction j with
    | zero =>
        intro _
        refine ⟨by simp [MultiTM.runFrom, hclear0], fun m hm => ?_⟩
        have hm0 : m = 0 := by omega
        subst hm0
        exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ h0S h1S h2S h3S (by omega), rfl⟩
    | succ j ihj =>
        intro hj
        rcases ihj (by omega) with ⟨hrj, hspj⟩
        have hone : clearTape j (j : ℤ) = .one := by
          dsimp only [clearTape]
          rw [if_neg (by omega), counterTape_at (by omega), testBit_two_pow_sub_one W j (by omega)]; rfl
        have hupd : Function.update (clearTape j) (j : ℤ) .zero = clearTape (j + 1) := by
          funext p; by_cases hp : p = (j : ℤ)
          · subst hp; rw [Function.update_self]; dsimp only [clearTape]; rw [if_pos (by omega)]
          · rw [Function.update_of_ne hp]; dsimp only [clearTape]
            have hiff : (0 ≤ p ∧ p < (j : ℤ)) ↔ (0 ≤ p ∧ p < ((j + 1 : ℕ) : ℤ)) := by omega
            rw [if_congr hiff rfl rfl]
        have hst : U.step x (.running .cntInc ih (vec5 h0 h1 h2 h3 (j : ℤ))
            (vec5 t0 t1 t2 t3 (clearTape j)) hw2 tw2) =
            .running .cntInc ih (vec5 h0 h1 h2 h3 ((j + 1 : ℕ) : ℤ))
              (vec5 t0 t1 t2 t3 (clearTape (j + 1))) hw2 tw2 := by
          rw [MultiTM.step_vec5 (hδ := by
            dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hone]; rfl)]
          simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, hupd]
          congr 1
        constructor
        · rw [MultiTM.runFrom_add, hrj, MultiTM.runFrom_one, hst]
        · intro m hm
          by_cases hm1 : m ≤ j
          · exact hspj m hm1
          · have hmeq : m = j + 1 := by omega
            subst hmeq; rw [MultiTM.runFrom_add, hrj, MultiTM.runFrom_one, hst]
            exact ⟨virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ h0S h1S h2S h3S (by omega), rfl⟩
  have hbd : clearTape W (W : ℤ) = .bound := by
    dsimp only [clearTape]; rw [if_neg (by omega), counterTape_end]
  have hhalt : U.step x (.running .cntInc ih (vec5 h0 h1 h2 h3 (W : ℤ))
      (vec5 t0 t1 t2 t3 (clearTape W)) hw2 tw2) =
      .halted false ih (vec5 h0 h1 h2 h3 (W : ℤ)) (vec5 t0 t1 t2 t3 (clearTape W)) hw2 tw2 := by
    dsimp only [MultiTM.step, U, univMulti]
    simp only [vec5_4, hbd]
  rcases hscan W (le_refl _) with ⟨hr_s, hsp_s⟩
  refine ⟨W + 1, ?_, ?_⟩
  · rw [MultiTM.runFrom_add, hr_s, MultiTM.runFrom_one, hhalt]; rfl
  · intro m hm
    by_cases hm1 : m ≤ W
    · exact hsp_s m hm1
    · have hmeq : m = W + 1 := by omega
      subst hmeq; rw [MultiTM.runFrom_add, hr_s, MultiTM.runFrom_one, hhalt]
      refine ⟨?_, rfl⟩
      unfold MultiTM.MConfig.virtSpaceAt
      rw [Finset.sup_le_iff]
      intro j _
      fin_cases j <;> dsimp only [MultiTM.MConfig.heads, vec5] <;>
        first | exact h0S | exact h1S | exact h2S | exact h3S | omega

/-! ### Universal Halting on All Inputs & Exact Simulation/Flip for `univMulti true` -/

private def HaltsWithinSpace (x : List Bool) (B : ℕ) (hw2 : ℤ)
    (c : MultiTM.MConfig UnivState 5) : Prop :=
  ∃ (s : ℕ) (out : Bool),
    ((univMulti true).runFrom x c s).output? = some out ∧
    ∀ m ≤ s, ((univMulti true).runFrom x c m).virtSpaceAt ≤ 15 * B + 8 ∧
      ((univMulti true).runFrom x c m).h2 = hw2

private lemma haltsWithinSpace_of_halted {x : List Bool} {B : ℕ} {hw2 : ℤ} {out : Bool}
    {ih : ℕ} {h0 h1 h2 h3 h4 : ℤ} {ts : Fin 5 → ℤ → MSym} {tw2 : ℤ → WorkSym}
    (h0S : h0.natAbs ≤ 15 * B + 8) (h1S : h1.natAbs ≤ 15 * B + 8)
    (h2S : h2.natAbs ≤ 15 * B + 8) (h3S : h3.natAbs ≤ 15 * B + 8)
    (h4S : h4.natAbs ≤ 15 * B + 8) :
    HaltsWithinSpace x B hw2 (.halted out ih (vec5 h0 h1 h2 h3 h4) ts hw2 tw2) := by
  refine ⟨0, out, rfl, fun m hm => ?_⟩
  have hm0 : m = 0 := by omega
  subst hm0
  refine ⟨?_, rfl⟩
  unfold MultiTM.MConfig.virtSpaceAt
  rw [Finset.sup_le_iff]
  intro j _
  fin_cases j <;> dsimp only [MultiTM.MConfig.heads, vec5] <;> assumption

private lemma haltsWithinSpace_of_step {x : List Bool} {B : ℕ} {hw2 : ℤ}
    {c : MultiTM.MConfig UnivState 5}
    (hsp : c.virtSpaceAt ≤ 15 * B + 8) (hh2 : c.h2 = hw2)
    (hnext : HaltsWithinSpace x B hw2 ((univMulti true).step x c)) :
    HaltsWithinSpace x B hw2 c := by
  rcases hnext with ⟨s, out, hout, hms⟩
  refine ⟨s + 1, out, hout, fun m hm => ?_⟩
  cases m with
  | zero => exact ⟨hsp, hh2⟩
  | succ m => exact hms m (by omega)

private lemma haltsWithinSpace_of_run {x : List Bool} {B : ℕ} {hw2 : ℤ}
    {c : MultiTM.MConfig UnivState 5} {s₁ : ℕ}
    (hsp : ∀ m ≤ s₁, ((univMulti true).runFrom x c m).virtSpaceAt ≤ 15 * B + 8 ∧
      ((univMulti true).runFrom x c m).h2 = hw2)
    (hnext : HaltsWithinSpace x B hw2 ((univMulti true).runFrom x c s₁)) :
    HaltsWithinSpace x B hw2 c := by
  rcases hnext with ⟨s₂, out, hout, hsp₂⟩
  refine ⟨s₁ + s₂, out, ?_, fun m hm => ?_⟩
  · rw [MultiTM.runFrom_add]; exact hout
  · by_cases hm1 : m ≤ s₁
    · exact hsp m hm1
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show s₁ ≤ m by omega)
      rw [MultiTM.runFrom_add]; exact hsp₂ r (by omega)

/-- Tail stages of one simulation round of `univMulti true` (`.readTag` through `.rewindAll`):
if halting from `.cntInc` holds for all successor tape states, then `.readTag` halts within
virtual space `15 * B + 8`. -/
private lemma univMulti_true_readTag_halts (x : List Bool) (B : ℕ)
    (t0 t4 : ℤ → MSym) (hw2 : ℤ) (tw2 : ℤ → WorkSym)
    (hNext : ∀ (ih' : ℕ) (h1' h2' : ℤ) (t1' t2' t3' : ℤ → MSym),
      -((B + 1 : ℕ) : ℤ) ≤ h1' → h1' ≤ ((B + 1 : ℕ) : ℤ) →
      -((B + 1 : ℕ) : ℤ) ≤ h2' → h2' ≤ ((B + 1 : ℕ) : ℤ) →
      BoundedTapes B t0 t1' t2' t3' →
      HaltsWithinSpace x B hw2 (.running .cntInc ih' (vec5 0 h1' h2' 0 0) (vec5 t0 t1' t2' t3' t4) hw2 tw2)) :
    ∀ (ih : ℕ) (h0 h1 h2 h3 : ℤ) (t1 t2 t3 : ℤ → MSym),
      0 ≤ h0 → h0 ≤ ((B + 1 : ℕ) : ℤ) → 0 ≤ h3 → h3 ≤ (B : ℤ) →
      -(B : ℤ) ≤ h1 → h1 ≤ (B : ℤ) → -(B : ℤ) ≤ h2 → h2 ≤ (B : ℤ) →
      BoundedTapes B t0 t1 t2 t3 →
      HaltsWithinSpace x B hw2 (.running .readTag ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) := by
  let U := univMulti true
  -- Stage 7: `.rewindAll` with `-1 ≤ h0 ≤ B`, `-1 ≤ h3 ≤ B` -> `.cntInc`.
  have hRewAll : ∀ (steps : ℕ) (ih : ℕ) (h0 h1 h2 h3 : ℤ) (t1 t2 t3 : ℤ → MSym),
      -1 ≤ h0 → h0 ≤ (B : ℤ) → -1 ≤ h3 → h3 ≤ (B : ℤ) →
      -((B + 1 : ℕ) : ℤ) ≤ h1 → h1 ≤ ((B + 1 : ℕ) : ℤ) →
      -((B + 1 : ℕ) : ℤ) ≤ h2 → h2 ≤ ((B + 1 : ℕ) : ℤ) →
      BoundedTapes B t0 t1 t2 t3 →
      steps = max (h0 + 1).toNat (h3 + 1).toNat →
      HaltsWithinSpace x B hw2 (.running .rewindAll ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) := by
    intro steps
    induction steps with
    | zero =>
        intro ih h0 h1 h2 h3 t1 t2 t3 ha0 ha0' ha3 ha3' hh1 hh1' hh2 hh2' hBT hmax
        have h0eq : h0 = -1 := by omega
        have h3eq : h3 = -1 := by omega
        subst h0eq h3eq
        apply haltsWithinSpace_of_step
          (virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)) rfl
        have hb0 := hBT.t0_neg
        have hb3 := hBT.t3_neg
        have hst : U.step x (.running .rewindAll ih (vec5 (-1) h1 h2 (-1) 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) =
            .running .cntInc ih (vec5 0 h1 h2 0 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2 := by
          rw [MultiTM.step_vec5 (hδ := by
            dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
            simp only [hb0, hb3, and_self, ↓reduceIte]; rfl)]
          simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hb0, update_of_eq hb3]
          congr 1
        rw [show (univMulti true).step x _ = _ from hst]
        exact hNext ih h1 h2 t1 t2 t3 hh1 hh1' hh2 hh2' hBT
    | succ steps ihs =>
        intro ih h0 h1 h2 h3 t1 t2 t3 ha0 ha0' ha3 ha3' hh1 hh1' hh2 hh2' hBT hmax
        apply haltsWithinSpace_of_step
          (virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)) rfl
        have hb0_iff : t0 h0 = .bound ↔ h0 = -1 :=
          ⟨fun h => by by_contra hne; exact hBT.t0_mid h0 (by omega) ha0' h, fun h => by rw [h, hBT.t0_neg]⟩
        have hb3_iff : t3 h3 = .bound ↔ h3 = -1 :=
          ⟨fun h => by by_contra hne; exact hBT.t3_mid h3 (by omega) ha3' h, fun h => by rw [h, hBT.t3_neg]⟩
        have hnotboth : ¬ (t0 h0 = .bound ∧ t3 h3 = .bound) := by
          intro ⟨h1b, h2b⟩; rw [hb0_iff] at h1b; rw [hb3_iff] at h2b; omega
        let h0' : ℤ := if h0 = -1 then -1 else h0 - 1
        let h3' : ℤ := if h3 = -1 then -1 else h3 - 1
        have hst : U.step x (.running .rewindAll ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) =
            .running .rewindAll ih (vec5 h0' h1 h2 h3' 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2 := by
          rw [MultiTM.step_vec5 (hδ := by
            dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hnotboth, ↓reduceIte]; rfl)]
          simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq]
          congr 1; apply vec5_eq _ rfl rfl _ rfl
          · by_cases h1c : h0 = -1 <;> (simp only [hb0_iff]; simp [h1c, h0'])
          · by_cases h3c : h3 = -1 <;> (simp only [hb3_iff]; simp [h3c, h3'])
        rw [show (univMulti true).step x _ = _ from hst]
        exact ihs ih h0' h1 h2 h3' t1 t2 t3 (by dsimp only [h0']; split_ifs <;> omega)
          (by dsimp only [h0']; split_ifs <;> omega) (by dsimp only [h3']; split_ifs <;> omega)
          (by dsimp only [h3']; split_ifs <;> omega) hh1 hh1' hh2 hh2' hBT
          (by dsimp only [h0', h3']; split_ifs <;> omega)
  -- Stage 6: `.eraseQ` with `0 ≤ h0 ≤ B`, `0 ≤ h3 ≤ B + 1`.
  have hEraseQ : ∀ (rem : ℕ) (ih : ℕ) (h0 h1 h2 h3 : ℤ) (t1 t2 t3 : ℤ → MSym),
      0 ≤ h0 → h0 ≤ (B : ℤ) → 0 ≤ h3 → h3 ≤ ((B + 1 : ℕ) : ℤ) →
      -((B + 1 : ℕ) : ℤ) ≤ h1 → h1 ≤ ((B + 1 : ℕ) : ℤ) →
      -((B + 1 : ℕ) : ℤ) ≤ h2 → h2 ≤ ((B + 1 : ℕ) : ℤ) →
      BoundedTapes B t0 t1 t2 t3 →
      rem = (((B + 1 : ℕ) : ℤ) - h3).toNat →
      HaltsWithinSpace x B hw2 (.running .eraseQ ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) := by
    intro rem
    induction rem with
    | zero =>
        intro ih h0 h1 h2 h3 t1 t2 t3 ha0 ha0' ha3 ha3' hh1 hh1' hh2 hh2' hBT hrem
        have h3eq : h3 = ((B + 1 : ℕ) : ℤ) := by omega
        subst h3eq
        apply haltsWithinSpace_of_step
          (virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)) rfl
        have hst : U.step x (.running .eraseQ ih (vec5 h0 h1 h2 ((B + 1 : ℕ) : ℤ) 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) =
            .halted false ih (vec5 h0 h1 h2 ((B + 1 : ℕ) : ℤ) 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2 := by
          dsimp only [MultiTM.step, U, univMulti]; simp only [vec5_3, hBT.t3_pos]
        rw [show (univMulti true).step x _ = _ from hst]
        exact haltsWithinSpace_of_halted (by omega) (by omega) (by omega) (by omega) (by omega)
    | succ rem ihr =>
        intro ih h0 h1 h2 h3 t1 t2 t3 ha0 ha0' ha3 ha3' hh1 hh1' hh2 hh2' hBT hrem
        have h3leB : h3 ≤ (B : ℤ) := by omega
        apply haltsWithinSpace_of_step
          (virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)) rfl
        cases hs3 : t3 h3 with
        | one =>
            have hst : U.step x (.running .eraseQ ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) =
                .running .eraseQ ih (vec5 h0 h1 h2 (h3 + 1) 0)
                  (vec5 t0 t1 t2 (Function.update t3 h3 .blank) t4) hw2 tw2 := by
              rw [MultiTM.step_vec5 (hδ := by
                dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hs3]; rfl)]
              simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq]
            rw [show (univMulti true).step x _ = _ from hst]
            exact ihr ih h0 h1 h2 (h3 + 1) t1 t2 (Function.update t3 h3 .blank) ha0 ha0'
              (by omega) (by omega) hh1 hh1' hh2 hh2' (hBT.update_t3 ha3 h3leB (by decide)) (by omega)
        | blank =>
            have hst : U.step x (.running .eraseQ ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) =
                .running .rewindAll ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2 := by
              rw [MultiTM.step_vec5 (hδ := by
                dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hs3]; rfl)]
              simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hs3]
            rw [show (univMulti true).step x _ = _ from hst]
            exact hRewAll (max (h0 + 1).toNat (h3 + 1).toNat) ih h0 h1 h2 h3 t1 t2 t3
              (by omega) ha0' (by omega) h3leB hh1 hh1' hh2 hh2' hBT rfl
        | zero | sep | bound =>
            have hst : U.step x (.running .eraseQ ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) =
                .halted false ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2 := by
              dsimp only [MultiTM.step, U, univMulti]; simp only [vec5_3, hs3]
            rw [show (univMulti true).step x _ = _ from hst]
            exact haltsWithinSpace_of_halted (by omega) (by omega) (by omega) (by omega) (by omega)
  -- Stage 5: `.copyQ` with `0 ≤ h0 ≤ B + 1`, `0 ≤ h3 ≤ B + 1`.
  have hCopyQ : ∀ (rem : ℕ) (ih : ℕ) (h0 h1 h2 h3 : ℤ) (t1 t2 t3 : ℤ → MSym),
      0 ≤ h0 → h0 ≤ ((B + 1 : ℕ) : ℤ) → 0 ≤ h3 → h3 ≤ ((B + 1 : ℕ) : ℤ) →
      -((B + 1 : ℕ) : ℤ) ≤ h1 → h1 ≤ ((B + 1 : ℕ) : ℤ) →
      -((B + 1 : ℕ) : ℤ) ≤ h2 → h2 ≤ ((B + 1 : ℕ) : ℤ) →
      BoundedTapes B t0 t1 t2 t3 →
      rem = (((B + 1 : ℕ) : ℤ) - h0).toNat →
      HaltsWithinSpace x B hw2 (.running .copyQ ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) := by
    intro rem
    induction rem with
    | zero =>
        intro ih h0 h1 h2 h3 t1 t2 t3 ha0 ha0' ha3 ha3' hh1 hh1' hh2 hh2' hBT hrem
        have h0eq : h0 = ((B + 1 : ℕ) : ℤ) := by omega
        subst h0eq
        apply haltsWithinSpace_of_step
          (virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)) rfl
        have hst : U.step x (.running .copyQ ih (vec5 ((B + 1 : ℕ) : ℤ) h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) =
            .halted false ih (vec5 ((B + 1 : ℕ) : ℤ) h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2 := by
          dsimp only [MultiTM.step, U, univMulti]; simp only [vec5_0, hBT.t0_pos]
        rw [show (univMulti true).step x _ = _ from hst]
        exact haltsWithinSpace_of_halted (by omega) (by omega) (by omega) (by omega) (by omega)
    | succ rem ihr =>
        intro ih h0 h1 h2 h3 t1 t2 t3 ha0 ha0' ha3 ha3' hh1 hh1' hh2 hh2' hBT hrem
        have h0leB : h0 ≤ (B : ℤ) := by omega
        apply haltsWithinSpace_of_step
          (virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)) rfl
        cases hs0 : t0 h0 with
        | one =>
            by_cases hb3 : t3 h3 = .bound
            · have hst : U.step x (.running .copyQ ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) =
                  .halted false ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2 := by
                dsimp only [MultiTM.step, U, univMulti]; simp only [vec5_0, vec5_3, hs0, hb3, ↓reduceIte]
              rw [show (univMulti true).step x _ = _ from hst]
              exact haltsWithinSpace_of_halted (by omega) (by omega) (by omega) (by omega) (by omega)
            · have h3leB : h3 ≤ (B : ℤ) := by
                by_contra hgt; have heq : h3 = ((B + 1 : ℕ) : ℤ) := by omega
                rw [heq] at hb3; exact hb3 hBT.t3_pos
              have hst : U.step x (.running .copyQ ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) =
                  .running .copyQ ih (vec5 (h0 + 1) h1 h2 (h3 + 1) 0)
                    (vec5 t0 t1 t2 (Function.update t3 h3 .one) t4) hw2 tw2 := by
                rw [MultiTM.step_vec5 (hδ := by
                  dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hs0, hb3, ↓reduceIte]; rfl)]
                simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hs0]
              rw [show (univMulti true).step x _ = _ from hst]
              exact ihr ih (h0 + 1) h1 h2 (h3 + 1) t1 t2 (Function.update t3 h3 .one)
                (by omega) (by omega) (by omega) (by omega) hh1 hh1' hh2 hh2'
                (hBT.update_t3 ha3 h3leB (by decide)) (by omega)
        | sep =>
            have hst : U.step x (.running .copyQ ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) =
                .running .eraseQ ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2 := by
              rw [MultiTM.step_vec5 (hδ := by
                dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hs0]; rfl)]
              simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hs0]
            rw [show (univMulti true).step x _ = _ from hst]
            exact hEraseQ (((B + 1 : ℕ) : ℤ) - h3).toNat ih h0 h1 h2 h3 t1 t2 t3
              ha0 h0leB ha3 ha3' hh1 hh1' hh2 hh2' hBT rfl
        | blank | zero | bound =>
            have hst : U.step x (.running .copyQ ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) =
                .halted false ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2 := by
              dsimp only [MultiTM.step, U, univMulti]; simp only [vec5_0, hs0]
            rw [show (univMulti true).step x _ = _ from hst]
            exact haltsWithinSpace_of_halted (by omega) (by omega) (by omega) (by omega) (by omega)
  -- Stage 4: `.rewindQForCopy` with `0 ≤ h0 ≤ B + 1`, `-1 ≤ h3 ≤ B`.
  have hRewQ : ∀ (rem : ℕ) (ih : ℕ) (h0 h1 h2 h3 : ℤ) (t1 t2 t3 : ℤ → MSym),
      0 ≤ h0 → h0 ≤ ((B + 1 : ℕ) : ℤ) → -1 ≤ h3 → h3 ≤ (B : ℤ) →
      -((B + 1 : ℕ) : ℤ) ≤ h1 → h1 ≤ ((B + 1 : ℕ) : ℤ) →
      -((B + 1 : ℕ) : ℤ) ≤ h2 → h2 ≤ ((B + 1 : ℕ) : ℤ) →
      BoundedTapes B t0 t1 t2 t3 →
      rem = (h3 + 1).toNat →
      HaltsWithinSpace x B hw2 (.running .rewindQForCopy ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) := by
    intro rem
    induction rem with
    | zero =>
        intro ih h0 h1 h2 h3 t1 t2 t3 ha0 ha0' ha3 ha3' hh1 hh1' hh2 hh2' hBT hrem
        have h3eq : h3 = -1 := by omega
        subst h3eq
        apply haltsWithinSpace_of_step
          (virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)) rfl
        have hb3 := hBT.t3_neg
        have hst : U.step x (.running .rewindQForCopy ih (vec5 h0 h1 h2 (-1) 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) =
            .running .copyQ ih (vec5 h0 h1 h2 0 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2 := by
          rw [MultiTM.step_vec5 (hδ := by
            dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hb3, ↓reduceIte]; rfl)]
          simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hb3]
          congr 1
        rw [show (univMulti true).step x _ = _ from hst]
        exact hCopyQ (((B + 1 : ℕ) : ℤ) - h0).toNat ih h0 h1 h2 0 t1 t2 t3 ha0 ha0'
          (by omega) (by omega) hh1 hh1' hh2 hh2' hBT rfl
    | succ rem ihr =>
        intro ih h0 h1 h2 h3 t1 t2 t3 ha0 ha0' ha3 ha3' hh1 hh1' hh2 hh2' hBT hrem
        apply haltsWithinSpace_of_step
          (virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)) rfl
        have hne : t3 h3 ≠ .bound := hBT.t3_mid h3 (by omega) ha3'
        have hst : U.step x (.running .rewindQForCopy ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) =
            .running .rewindQForCopy ih (vec5 h0 h1 h2 (h3 - 1) 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2 := by
          rw [MultiTM.step_vec5 (hδ := by
            dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hne, ↓reduceIte]; rfl)]
          simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq]
        rw [show (univMulti true).step x _ = _ from hst]
        exact ihr ih h0 h1 h2 (h3 - 1) t1 t2 t3 ha0 ha0' (by omega) (by omega) hh1 hh1' hh2 hh2' hBT (by omega)
  -- Helper: any single-step read on Tape 0 from `h0 ∈ [0, B + 1]` that halts on `.bound` automatically has `h0 ≤ B` on non-halting symbols!
  have h0_le_of_ne_bound : ∀ {h0 : ℤ} {t1 t2 t3 : ℤ → MSym},
      h0 ≤ ((B + 1 : ℕ) : ℤ) → BoundedTapes B t0 t1 t2 t3 → t0 h0 ≠ .bound → h0 ≤ (B : ℤ) := by
    intro h0 t1 t2 t3 hle hBT hne
    by_contra hgt; have heq : h0 = ((B + 1 : ℕ) : ℤ) := by omega
    rw [heq] at hne; exact hne hBT.t0_pos
  -- Stage 3: straight-line header `.readTag` -> ... -> `.readD2_1` -> `.rewindQForCopy` (working backwards!).
  have hReadD2_1 : ∀ (b0 : Bool) (ih : ℕ) (h0 h1 h2 h3 : ℤ) (t1 t2 t3 : ℤ → MSym),
      0 ≤ h0 → h0 ≤ ((B + 1 : ℕ) : ℤ) → 0 ≤ h3 → h3 ≤ (B : ℤ) →
      -((B + 1 : ℕ) : ℤ) ≤ h1 → h1 ≤ ((B + 1 : ℕ) : ℤ) → -(B : ℤ) ≤ h2 → h2 ≤ (B : ℤ) →
      BoundedTapes B t0 t1 t2 t3 →
      HaltsWithinSpace x B hw2 (.running (.readD2_1 b0) ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) := by
    intro b0 ih h0 h1 h2 h3 t1 t2 t3 ha0 ha0' ha3 ha3' hh1 hh1' hh2 hh2' hBT
    apply haltsWithinSpace_of_step
      (virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)) rfl
    cases b0 with
    | false =>
        cases hs0 : t0 h0 with
        | zero | one =>
            have h0B : h0 ≤ (B : ℤ) := h0_le_of_ne_bound ha0' hBT (by rw [hs0]; decide)
            rw [MultiTM.step_vec5 (hδ := by
              dsimp only [univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hs0]; rfl)]
            simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hs0]
            exact hRewQ (h3 + 1).toNat ih (h0 + 1) h1 _ h3 t1 t2 t3 (by omega) (by omega)
              (by omega) ha3' hh1 hh1' (by omega) (by omega) hBT rfl
        | blank | sep | bound =>
            rw [show (univMulti true).step x (.running (.readD2_1 false) ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) =
                .halted false ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2 by
              dsimp only [MultiTM.step, univMulti]; simp only [vec5_0, hs0]]
            exact haltsWithinSpace_of_halted (by omega) (by omega) (by omega) (by omega) (by omega)
    | true =>
        cases hs0 : t0 h0 with
        | zero =>
            have h0B : h0 ≤ (B : ℤ) := h0_le_of_ne_bound ha0' hBT (by rw [hs0]; decide)
            rw [MultiTM.step_vec5 (hδ := by
              dsimp only [univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hs0]; rfl)]
            simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hs0]
            exact hRewQ (h3 + 1).toNat ih (h0 + 1) h1 _ h3 t1 t2 t3 (by omega) (by omega)
              (by omega) ha3' hh1 hh1' (by omega) (by omega) hBT rfl
        | one | blank | sep | bound =>
            rw [show (univMulti true).step x (.running (.readD2_1 true) ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) =
                .halted false ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2 by
              dsimp only [MultiTM.step, univMulti]; simp only [vec5_0, hs0]]
            exact haltsWithinSpace_of_halted (by omega) (by omega) (by omega) (by omega) (by omega)
  have hReadD2_0 : ∀ (ih : ℕ) (h0 h1 h2 h3 : ℤ) (t1 t2 t3 : ℤ → MSym),
      0 ≤ h0 → h0 ≤ ((B + 1 : ℕ) : ℤ) → 0 ≤ h3 → h3 ≤ (B : ℤ) →
      -((B + 1 : ℕ) : ℤ) ≤ h1 → h1 ≤ ((B + 1 : ℕ) : ℤ) → -(B : ℤ) ≤ h2 → h2 ≤ (B : ℤ) →
      BoundedTapes B t0 t1 t2 t3 →
      HaltsWithinSpace x B hw2 (.running .readD2_0 ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) := by
    intro ih h0 h1 h2 h3 t1 t2 t3 ha0 ha0' ha3 ha3' hh1 hh1' hh2 hh2' hBT
    apply haltsWithinSpace_of_step
      (virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)) rfl
    cases hs0 : t0 h0 with
    | zero | one =>
        have h0B : h0 ≤ (B : ℤ) := h0_le_of_ne_bound ha0' hBT (by rw [hs0]; decide)
        rw [MultiTM.step_vec5 (hδ := by
          dsimp only [univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hs0]; rfl)]
        simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hs0]
        exact hReadD2_1 _ ih (h0 + 1) h1 h2 h3 t1 t2 t3 (by omega) (by omega) ha3 ha3' hh1 hh1' hh2 hh2' hBT
    | blank | sep | bound =>
        rw [show (univMulti true).step x (.running .readD2_0 ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) =
            .halted false ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2 by
          dsimp only [MultiTM.step, univMulti]; simp only [vec5_0, hs0]]
        exact haltsWithinSpace_of_halted (by omega) (by omega) (by omega) (by omega) (by omega)
  have hReadW2_1 : ∀ (b0 : Bool) (ih : ℕ) (h0 h1 h2 h3 : ℤ) (t1 t2 t3 : ℤ → MSym),
      0 ≤ h0 → h0 ≤ ((B + 1 : ℕ) : ℤ) → 0 ≤ h3 → h3 ≤ (B : ℤ) →
      -((B + 1 : ℕ) : ℤ) ≤ h1 → h1 ≤ ((B + 1 : ℕ) : ℤ) → -(B : ℤ) ≤ h2 → h2 ≤ (B : ℤ) →
      BoundedTapes B t0 t1 t2 t3 →
      HaltsWithinSpace x B hw2 (.running (.readW2_1 b0) ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) := by
    intro b0 ih h0 h1 h2 h3 t1 t2 t3 ha0 ha0' ha3 ha3' hh1 hh1' hh2 hh2' hBT
    apply haltsWithinSpace_of_step
      (virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)) rfl
    cases b0 <;> cases hs0 : t0 h0 with
    | zero | one =>
        have h0B : h0 ≤ (B : ℤ) := h0_le_of_ne_bound ha0' hBT (by rw [hs0]; decide)
        rw [MultiTM.step_vec5 (hδ := by
          dsimp only [univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hs0]; rfl)]
        simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hs0]
        exact hReadD2_0 ih (h0 + 1) h1 h2 h3 t1 (Function.update t2 h2 _) t3
          (by omega) (by omega) ha3 ha3' hh1 hh1' hh2 hh2' (hBT.update_t2 hh2 hh2' (by decide))
    | blank | sep | bound =>
        rw [show (univMulti true).step x (.running (.readW2_1 _) ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) =
            .halted false ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2 by
          dsimp only [MultiTM.step, univMulti]; simp only [vec5_0, hs0]]
        exact haltsWithinSpace_of_halted (by omega) (by omega) (by omega) (by omega) (by omega)
  have hReadW2_0 : ∀ (ih : ℕ) (h0 h1 h2 h3 : ℤ) (t1 t2 t3 : ℤ → MSym),
      0 ≤ h0 → h0 ≤ ((B + 1 : ℕ) : ℤ) → 0 ≤ h3 → h3 ≤ (B : ℤ) →
      -((B + 1 : ℕ) : ℤ) ≤ h1 → h1 ≤ ((B + 1 : ℕ) : ℤ) → -(B : ℤ) ≤ h2 → h2 ≤ (B : ℤ) →
      BoundedTapes B t0 t1 t2 t3 →
      HaltsWithinSpace x B hw2 (.running .readW2_0 ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) := by
    intro ih h0 h1 h2 h3 t1 t2 t3 ha0 ha0' ha3 ha3' hh1 hh1' hh2 hh2' hBT
    apply haltsWithinSpace_of_step
      (virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)) rfl
    cases hs0 : t0 h0 with
    | zero | one =>
        have h0B : h0 ≤ (B : ℤ) := h0_le_of_ne_bound ha0' hBT (by rw [hs0]; decide)
        rw [MultiTM.step_vec5 (hδ := by
          dsimp only [univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hs0]; rfl)]
        simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hs0]
        exact hReadW2_1 _ ih (h0 + 1) h1 h2 h3 t1 t2 t3 (by omega) (by omega) ha3 ha3' hh1 hh1' hh2 hh2' hBT
    | blank | sep | bound =>
        rw [show (univMulti true).step x (.running .readW2_0 ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) =
            .halted false ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2 by
          dsimp only [MultiTM.step, univMulti]; simp only [vec5_0, hs0]]
        exact haltsWithinSpace_of_halted (by omega) (by omega) (by omega) (by omega) (by omega)
  have hReadD1_1 : ∀ (b0 : Bool) (ih : ℕ) (h0 h1 h2 h3 : ℤ) (t1 t2 t3 : ℤ → MSym),
      0 ≤ h0 → h0 ≤ ((B + 1 : ℕ) : ℤ) → 0 ≤ h3 → h3 ≤ (B : ℤ) →
      -(B : ℤ) ≤ h1 → h1 ≤ (B : ℤ) → -(B : ℤ) ≤ h2 → h2 ≤ (B : ℤ) →
      BoundedTapes B t0 t1 t2 t3 →
      HaltsWithinSpace x B hw2 (.running (.readD1_1 b0) ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) := by
    intro b0 ih h0 h1 h2 h3 t1 t2 t3 ha0 ha0' ha3 ha3' hh1 hh1' hh2 hh2' hBT
    apply haltsWithinSpace_of_step
      (virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)) rfl
    cases b0 with
    | false =>
        cases hs0 : t0 h0 with
        | zero | one =>
            have h0B : h0 ≤ (B : ℤ) := h0_le_of_ne_bound ha0' hBT (by rw [hs0]; decide)
            rw [MultiTM.step_vec5 (hδ := by
              dsimp only [univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hs0]; rfl)]
            simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hs0]
            exact hReadW2_0 ih (h0 + 1) _ h2 h3 t1 t2 t3 (by omega) (by omega) ha3 ha3' (by omega) (by omega) hh2 hh2' hBT
        | blank | sep | bound =>
            rw [show (univMulti true).step x (.running (.readD1_1 false) ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) =
                .halted false ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2 by
              dsimp only [MultiTM.step, univMulti]; simp only [vec5_0, hs0]]
            exact haltsWithinSpace_of_halted (by omega) (by omega) (by omega) (by omega) (by omega)
    | true =>
        cases hs0 : t0 h0 with
        | zero =>
            have h0B : h0 ≤ (B : ℤ) := h0_le_of_ne_bound ha0' hBT (by rw [hs0]; decide)
            rw [MultiTM.step_vec5 (hδ := by
              dsimp only [univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hs0]; rfl)]
            simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hs0]
            exact hReadW2_0 ih (h0 + 1) _ h2 h3 t1 t2 t3 (by omega) (by omega) ha3 ha3' (by omega) (by omega) hh2 hh2' hBT
        | one | blank | sep | bound =>
            rw [show (univMulti true).step x (.running (.readD1_1 true) ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) =
                .halted false ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2 by
              dsimp only [MultiTM.step, univMulti]; simp only [vec5_0, hs0]]
            exact haltsWithinSpace_of_halted (by omega) (by omega) (by omega) (by omega) (by omega)
  have hReadD1_0 : ∀ (ih : ℕ) (h0 h1 h2 h3 : ℤ) (t1 t2 t3 : ℤ → MSym),
      0 ≤ h0 → h0 ≤ ((B + 1 : ℕ) : ℤ) → 0 ≤ h3 → h3 ≤ (B : ℤ) →
      -(B : ℤ) ≤ h1 → h1 ≤ (B : ℤ) → -(B : ℤ) ≤ h2 → h2 ≤ (B : ℤ) →
      BoundedTapes B t0 t1 t2 t3 →
      HaltsWithinSpace x B hw2 (.running .readD1_0 ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) := by
    intro ih h0 h1 h2 h3 t1 t2 t3 ha0 ha0' ha3 ha3' hh1 hh1' hh2 hh2' hBT
    apply haltsWithinSpace_of_step
      (virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)) rfl
    cases hs0 : t0 h0 with
    | zero | one =>
        have h0B : h0 ≤ (B : ℤ) := h0_le_of_ne_bound ha0' hBT (by rw [hs0]; decide)
        rw [MultiTM.step_vec5 (hδ := by
          dsimp only [univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hs0]; rfl)]
        simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hs0]
        exact hReadD1_1 _ ih (h0 + 1) h1 h2 h3 t1 t2 t3 (by omega) (by omega) ha3 ha3' hh1 hh1' hh2 hh2' hBT
    | blank | sep | bound =>
        rw [show (univMulti true).step x (.running .readD1_0 ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) =
            .halted false ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2 by
          dsimp only [MultiTM.step, univMulti]; simp only [vec5_0, hs0]]
        exact haltsWithinSpace_of_halted (by omega) (by omega) (by omega) (by omega) (by omega)
  have hReadW1_1 : ∀ (b0 : Bool) (ih : ℕ) (h0 h1 h2 h3 : ℤ) (t1 t2 t3 : ℤ → MSym),
      0 ≤ h0 → h0 ≤ ((B + 1 : ℕ) : ℤ) → 0 ≤ h3 → h3 ≤ (B : ℤ) →
      -(B : ℤ) ≤ h1 → h1 ≤ (B : ℤ) → -(B : ℤ) ≤ h2 → h2 ≤ (B : ℤ) →
      BoundedTapes B t0 t1 t2 t3 →
      HaltsWithinSpace x B hw2 (.running (.readW1_1 b0) ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) := by
    intro b0 ih h0 h1 h2 h3 t1 t2 t3 ha0 ha0' ha3 ha3' hh1 hh1' hh2 hh2' hBT
    apply haltsWithinSpace_of_step
      (virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)) rfl
    cases b0 <;> cases hs0 : t0 h0 with
    | zero | one =>
        have h0B : h0 ≤ (B : ℤ) := h0_le_of_ne_bound ha0' hBT (by rw [hs0]; decide)
        rw [MultiTM.step_vec5 (hδ := by
          dsimp only [univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hs0]; rfl)]
        simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hs0]
        exact hReadD1_0 ih (h0 + 1) h1 h2 h3 (Function.update t1 h1 _) t2 t3
          (by omega) (by omega) ha3 ha3' hh1 hh1' hh2 hh2' (hBT.update_t1 hh1 hh1' (by decide))
    | blank | sep | bound =>
        rw [show (univMulti true).step x (.running (.readW1_1 _) ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) =
            .halted false ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2 by
          dsimp only [MultiTM.step, univMulti]; simp only [vec5_0, hs0]]
        exact haltsWithinSpace_of_halted (by omega) (by omega) (by omega) (by omega) (by omega)
  have hReadW1_0 : ∀ (ih : ℕ) (h0 h1 h2 h3 : ℤ) (t1 t2 t3 : ℤ → MSym),
      0 ≤ h0 → h0 ≤ ((B + 1 : ℕ) : ℤ) → 0 ≤ h3 → h3 ≤ (B : ℤ) →
      -(B : ℤ) ≤ h1 → h1 ≤ (B : ℤ) → -(B : ℤ) ≤ h2 → h2 ≤ (B : ℤ) →
      BoundedTapes B t0 t1 t2 t3 →
      HaltsWithinSpace x B hw2 (.running .readW1_0 ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) := by
    intro ih h0 h1 h2 h3 t1 t2 t3 ha0 ha0' ha3 ha3' hh1 hh1' hh2 hh2' hBT
    apply haltsWithinSpace_of_step
      (virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)) rfl
    cases hs0 : t0 h0 with
    | zero | one =>
        have h0B : h0 ≤ (B : ℤ) := h0_le_of_ne_bound ha0' hBT (by rw [hs0]; decide)
        rw [MultiTM.step_vec5 (hδ := by
          dsimp only [univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hs0]; rfl)]
        simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hs0]
        exact hReadW1_1 _ ih (h0 + 1) h1 h2 h3 t1 t2 t3 (by omega) (by omega) ha3 ha3' hh1 hh1' hh2 hh2' hBT
    | blank | sep | bound =>
        rw [show (univMulti true).step x (.running .readW1_0 ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) =
            .halted false ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2 by
          dsimp only [MultiTM.step, univMulti]; simp only [vec5_0, hs0]]
        exact haltsWithinSpace_of_halted (by omega) (by omega) (by omega) (by omega) (by omega)
  have hReadInDir1 : ∀ (b0 : Bool) (ih : ℕ) (h0 h1 h2 h3 : ℤ) (t1 t2 t3 : ℤ → MSym),
      0 ≤ h0 → h0 ≤ ((B + 1 : ℕ) : ℤ) → 0 ≤ h3 → h3 ≤ (B : ℤ) →
      -(B : ℤ) ≤ h1 → h1 ≤ (B : ℤ) → -(B : ℤ) ≤ h2 → h2 ≤ (B : ℤ) →
      BoundedTapes B t0 t1 t2 t3 →
      HaltsWithinSpace x B hw2 (.running (.readInDir1 b0) ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) := by
    intro b0 ih h0 h1 h2 h3 t1 t2 t3 ha0 ha0' ha3 ha3' hh1 hh1' hh2 hh2' hBT
    apply haltsWithinSpace_of_step
      (virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)) rfl
    cases b0 with
    | false =>
        cases hs0 : t0 h0 with
        | zero | one =>
            have h0B : h0 ≤ (B : ℤ) := h0_le_of_ne_bound ha0' hBT (by rw [hs0]; decide)
            rw [MultiTM.step_vec5 (hδ := by
              dsimp only [univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hs0]; rfl)]
            simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hs0]
            exact hReadW1_0 _ (h0 + 1) h1 h2 h3 t1 t2 t3 (by omega) (by omega) ha3 ha3' hh1 hh1' hh2 hh2' hBT
        | blank | sep | bound =>
            rw [show (univMulti true).step x (.running (.readInDir1 false) ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) =
                .halted false ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2 by
              dsimp only [MultiTM.step, univMulti]; simp only [vec5_0, hs0]]
            exact haltsWithinSpace_of_halted (by omega) (by omega) (by omega) (by omega) (by omega)
    | true =>
        cases hs0 : t0 h0 with
        | zero =>
            have h0B : h0 ≤ (B : ℤ) := h0_le_of_ne_bound ha0' hBT (by rw [hs0]; decide)
            rw [MultiTM.step_vec5 (hδ := by
              dsimp only [univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hs0]; rfl)]
            simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hs0]
            exact hReadW1_0 _ (h0 + 1) h1 h2 h3 t1 t2 t3 (by omega) (by omega) ha3 ha3' hh1 hh1' hh2 hh2' hBT
        | one | blank | sep | bound =>
            rw [show (univMulti true).step x (.running (.readInDir1 true) ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) =
                .halted false ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2 by
              dsimp only [MultiTM.step, univMulti]; simp only [vec5_0, hs0]]
            exact haltsWithinSpace_of_halted (by omega) (by omega) (by omega) (by omega) (by omega)
  have hReadInDir0 : ∀ (ih : ℕ) (h0 h1 h2 h3 : ℤ) (t1 t2 t3 : ℤ → MSym),
      0 ≤ h0 → h0 ≤ ((B + 1 : ℕ) : ℤ) → 0 ≤ h3 → h3 ≤ (B : ℤ) →
      -(B : ℤ) ≤ h1 → h1 ≤ (B : ℤ) → -(B : ℤ) ≤ h2 → h2 ≤ (B : ℤ) →
      BoundedTapes B t0 t1 t2 t3 →
      HaltsWithinSpace x B hw2 (.running .readInDir0 ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) := by
    intro ih h0 h1 h2 h3 t1 t2 t3 ha0 ha0' ha3 ha3' hh1 hh1' hh2 hh2' hBT
    apply haltsWithinSpace_of_step
      (virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)) rfl
    cases hs0 : t0 h0 with
    | zero | one =>
        have h0B : h0 ≤ (B : ℤ) := h0_le_of_ne_bound ha0' hBT (by rw [hs0]; decide)
        rw [MultiTM.step_vec5 (hδ := by
          dsimp only [univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hs0]; rfl)]
        simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hs0]
        exact hReadInDir1 _ ih (h0 + 1) h1 h2 h3 t1 t2 t3 (by omega) (by omega) ha3 ha3' hh1 hh1' hh2 hh2' hBT
    | blank | sep | bound =>
        rw [show (univMulti true).step x (.running .readInDir0 ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) =
            .halted false ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2 by
          dsimp only [MultiTM.step, univMulti]; simp only [vec5_0, hs0]]
        exact haltsWithinSpace_of_halted (by omega) (by omega) (by omega) (by omega) (by omega)
  have hReadTag : ∀ (ih : ℕ) (h0 h1 h2 h3 : ℤ) (t1 t2 t3 : ℤ → MSym),
      0 ≤ h0 → h0 ≤ ((B + 1 : ℕ) : ℤ) → 0 ≤ h3 → h3 ≤ (B : ℤ) →
      -(B : ℤ) ≤ h1 → h1 ≤ (B : ℤ) → -(B : ℤ) ≤ h2 → h2 ≤ (B : ℤ) →
      BoundedTapes B t0 t1 t2 t3 →
      HaltsWithinSpace x B hw2 (.running .readTag ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) := by
    intro ih h0 h1 h2 h3 t1 t2 t3 ha0 ha0' ha3 ha3' hh1 hh1' hh2 hh2' hBT
    apply haltsWithinSpace_of_step
      (virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)) rfl
    cases hs0 : t0 h0 with
    | zero =>
        have h0B : h0 ≤ (B : ℤ) := h0_le_of_ne_bound ha0' hBT (by rw [hs0]; decide)
        rw [MultiTM.step_vec5 (hδ := by
          dsimp only [univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hs0]; rfl)]
        simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hs0]
        apply haltsWithinSpace_of_step
          (virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)) rfl
        cases hs1 : t0 (h0 + 1) <;> (
          rw [show (univMulti true).step x (.running .readHaltOut ih (vec5 (h0 + 1) h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) =
              .halted _ ih (vec5 (h0 + 1) h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2 by
            dsimp only [MultiTM.step, univMulti]; simp only [vec5_0, hs1]; all_goals rfl]
          exact haltsWithinSpace_of_halted (by omega) (by omega) (by omega) (by omega) (by omega))
    | one =>
        have h0B : h0 ≤ (B : ℤ) := h0_le_of_ne_bound ha0' hBT (by rw [hs0]; decide)
        rw [MultiTM.step_vec5 (hδ := by
          dsimp only [univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hs0]; rfl)]
        simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hs0]
        exact hReadInDir0 ih (h0 + 1) h1 h2 h3 t1 t2 t3 (by omega) (by omega) ha3 ha3' hh1 hh1' hh2 hh2' hBT
    | blank | sep | bound =>
        rw [show (univMulti true).step x (.running .readTag ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) =
            .halted false ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2 by
          dsimp only [MultiTM.step, univMulti]; simp only [vec5_0, hs0]]
        exact haltsWithinSpace_of_halted (by omega) (by omega) (by omega) (by omega) (by omega)
  exact hReadTag

/-- One complete simulation round of `univMulti true` starting from `.simStart` on arbitrary
sentinel-bounded tapes `BoundedTapes B t0 t1 t2 t3`: if halting from `.cntInc` holds for all
successor tape states, then `.simStart` halts within virtual space `15 * B + 8`. -/
private lemma univMulti_true_simRound_halts (x : List Bool) (B : ℕ)
    (t0 t4 : ℤ → MSym) (hw2 : ℤ) (tw2 : ℤ → WorkSym)
    (hNext : ∀ (ih' : ℕ) (h1' h2' : ℤ) (t1' t2' t3' : ℤ → MSym),
      -((B + 1 : ℕ) : ℤ) ≤ h1' → h1' ≤ ((B + 1 : ℕ) : ℤ) →
      -((B + 1 : ℕ) : ℤ) ≤ h2' → h2' ≤ ((B + 1 : ℕ) : ℤ) →
      BoundedTapes B t0 t1' t2' t3' →
      HaltsWithinSpace x B hw2 (.running .cntInc ih' (vec5 0 h1' h2' 0 0) (vec5 t0 t1' t2' t3' t4) hw2 tw2)) :
    ∀ (ih : ℕ) (h1 h2 : ℤ) (t1 t2 t3 : ℤ → MSym),
      -((B + 1 : ℕ) : ℤ) ≤ h1 → h1 ≤ ((B + 1 : ℕ) : ℤ) →
      -((B + 1 : ℕ) : ℤ) ≤ h2 → h2 ≤ ((B + 1 : ℕ) : ℤ) →
      BoundedTapes B t0 t1 t2 t3 →
      HaltsWithinSpace x B hw2 (.running .simStart ih (vec5 0 h1 h2 0 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) := by
  have hReadTag := univMulti_true_readTag_halts x B t0 t4 hw2 tw2 hNext
  have h0_le_of_ne_bound : ∀ {h0 : ℤ} {t1 t2 t3 : ℤ → MSym},
      h0 ≤ ((B + 1 : ℕ) : ℤ) → BoundedTapes B t0 t1 t2 t3 → t0 h0 ≠ .bound → h0 ≤ (B : ℤ) := by
    intro h0 t1 t2 t3 hle hBT hne
    by_contra hgt; have heq : h0 = ((B + 1 : ℕ) : ℤ) := by omega
    rw [heq] at hne; exact hne hBT.t0_pos
  -- Stage 2: `.skipIdx` with `0 ≤ h0 ≤ B + 1`, `0 ≤ h3 ≤ B`.
  have hSkipIdx : ∀ (remM : ℕ) (rem : Fin 64) (ih : ℕ) (h0 h1 h2 h3 : ℤ) (t1 t2 t3 : ℤ → MSym),
      0 ≤ h0 → h0 ≤ ((B + 1 : ℕ) : ℤ) → 0 ≤ h3 → h3 ≤ (B : ℤ) →
      -(B : ℤ) ≤ h1 → h1 ≤ (B : ℤ) → -(B : ℤ) ≤ h2 → h2 ≤ (B : ℤ) →
      BoundedTapes B t0 t1 t2 t3 →
      remM = (((B + 1 : ℕ) : ℤ) - h0).toNat →
      HaltsWithinSpace x B hw2 (.running (.skipIdx rem) ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) := by
    intro remM
    induction remM with
    | zero =>
        intro rem ih h0 h1 h2 h3 t1 t2 t3 ha0 ha0' ha3 ha3' hh1 hh1' hh2 hh2' hBT hrem
        have h0eq : h0 = ((B + 1 : ℕ) : ℤ) := by omega
        subst h0eq
        apply haltsWithinSpace_of_step
          (virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)) rfl
        by_cases hr0 : rem.val = 0
        · rw [MultiTM.step_vec5 (hδ := by
            dsimp only [univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hr0, ↓reduceIte]; rfl)]
          simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq]
          exact hReadTag ih ((B + 1 : ℕ) : ℤ) h1 h2 h3 t1 t2 t3 (by omega) (le_refl _) ha3 ha3' hh1 hh1' hh2 hh2' hBT
        · rw [show (univMulti true).step x (.running (.skipIdx rem) ih (vec5 ((B + 1 : ℕ) : ℤ) h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) =
              .halted false ih (vec5 ((B + 1 : ℕ) : ℤ) h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2 by
            dsimp only [MultiTM.step, univMulti]; simp only [vec5_0, hr0, ↓reduceIte, hBT.t0_pos]]
          exact haltsWithinSpace_of_halted (by omega) (by omega) (by omega) (by omega) (by omega)
    | succ remM ihr =>
        intro rem ih h0 h1 h2 h3 t1 t2 t3 ha0 ha0' ha3 ha3' hh1 hh1' hh2 hh2' hBT hrem
        apply haltsWithinSpace_of_step
          (virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)) rfl
        by_cases hr0 : rem.val = 0
        · rw [MultiTM.step_vec5 (hδ := by
            dsimp only [univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hr0, ↓reduceIte]; rfl)]
          simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq]
          exact hReadTag ih h0 h1 h2 h3 t1 t2 t3 ha0 ha0' ha3 ha3' hh1 hh1' hh2 hh2' hBT
        · cases hs0 : t0 h0 with
          | blank | bound =>
              rw [show (univMulti true).step x (.running (.skipIdx rem) ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) =
                  .halted false ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2 by
                dsimp only [MultiTM.step, univMulti]; simp only [vec5_0, hr0, ↓reduceIte, hs0]]
              exact haltsWithinSpace_of_halted (by omega) (by omega) (by omega) (by omega) (by omega)
          | zero | one | sep =>
              rw [MultiTM.step_vec5 (hδ := by
                dsimp only [univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hr0, ↓reduceIte, hs0]; rfl)]
              simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hs0]
              exact ihr _ ih (h0 + 1) h1 h2 h3 t1 t2 t3 (by omega) (by omega) ha3 ha3' hh1 hh1' hh2 hh2' hBT (by omega)
  -- Stage 1: mutual induction for `.skipStateCheck` and `.skipStateScan` on measure `(B + 1 - h0) + (B + 1 - h3)`.
  have hSkipState : ∀ (meas : ℕ) (idx : Fin 64) (ih : ℕ) (h0 h1 h2 h3 : ℤ) (t1 t2 t3 : ℤ → MSym),
      0 ≤ h0 → h0 ≤ ((B + 1 : ℕ) : ℤ) → 0 ≤ h3 → h3 ≤ ((B + 1 : ℕ) : ℤ) →
      -(B : ℤ) ≤ h1 → h1 ≤ (B : ℤ) → -(B : ℤ) ≤ h2 → h2 ≤ (B : ℤ) →
      BoundedTapes B t0 t1 t2 t3 →
      meas = (((B + 1 : ℕ) : ℤ) - h0).toNat + (((B + 1 : ℕ) : ℤ) - h3).toNat →
      HaltsWithinSpace x B hw2 (.running (.skipStateCheck idx) ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) ∧
      ∀ (rem : Fin 64),
        HaltsWithinSpace x B hw2 (.running (.skipStateScan idx rem) ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) := by
    intro meas
    induction meas with
    | zero =>
        intro idx ih h0 h1 h2 h3 t1 t2 t3 ha0 ha0' ha3 ha3' hh1 hh1' hh2 hh2' hBT hmeas
        have h0eq : h0 = ((B + 1 : ℕ) : ℤ) := by omega
        have h3eq : h3 = ((B + 1 : ℕ) : ℤ) := by omega
        subst h0eq h3eq
        constructor
        · apply haltsWithinSpace_of_step
            (virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)) rfl
          rw [show (univMulti true).step x (.running (.skipStateCheck idx) ih (vec5 ((B + 1 : ℕ) : ℤ) h1 h2 ((B + 1 : ℕ) : ℤ) 0)
              (vec5 t0 t1 t2 t3 t4) hw2 tw2) =
              .halted false ih (vec5 ((B + 1 : ℕ) : ℤ) h1 h2 ((B + 1 : ℕ) : ℤ) 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2 by
            dsimp only [MultiTM.step, univMulti]; simp only [vec5_3, hBT.t3_pos]]
          exact haltsWithinSpace_of_halted (by omega) (by omega) (by omega) (by omega) (by omega)
        · intro rem
          apply haltsWithinSpace_of_step
            (virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)) rfl
          rw [show (univMulti true).step x (.running (.skipStateScan idx rem) ih (vec5 ((B + 1 : ℕ) : ℤ) h1 h2 ((B + 1 : ℕ) : ℤ) 0)
              (vec5 t0 t1 t2 t3 t4) hw2 tw2) =
              .halted false ih (vec5 ((B + 1 : ℕ) : ℤ) h1 h2 ((B + 1 : ℕ) : ℤ) 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2 by
            dsimp only [MultiTM.step, univMulti]; simp only [vec5_0, hBT.t0_pos]]
          exact haltsWithinSpace_of_halted (by omega) (by omega) (by omega) (by omega) (by omega)
    | succ meas ihm =>
        intro idx ih h0 h1 h2 h3 t1 t2 t3 ha0 ha0' ha3 ha3' hh1 hh1' hh2 hh2' hBT hmeas
        constructor
        · apply haltsWithinSpace_of_step
            (virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)) rfl
          cases hs3 : t3 h3 with
          | one =>
              have h3leB : h3 ≤ (B : ℤ) := by
                by_contra hgt; have heq : h3 = ((B + 1 : ℕ) : ℤ) := by omega
                rw [heq, hBT.t3_pos] at hs3; cases hs3
              rw [MultiTM.step_vec5 (hδ := by
                dsimp only [univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hs3]; rfl)]
              simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hs3]
              exact (ihm idx ih h0 h1 h2 (h3 + 1) t1 t2 t3 ha0 ha0' (by omega) (by omega) hh1 hh1' hh2 hh2' hBT (by omega)).2 _
          | blank =>
              have h3leB : h3 ≤ (B : ℤ) := by
                by_contra hgt; have heq : h3 = ((B + 1 : ℕ) : ℤ) := by omega
                rw [heq, hBT.t3_pos] at hs3; cases hs3
              rw [MultiTM.step_vec5 (hδ := by
                dsimp only [univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hs3]; rfl)]
              simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hs3]
              exact hSkipIdx (((B + 1 : ℕ) : ℤ) - h0).toNat idx ih h0 h1 h2 h3 t1 t2 t3 ha0 ha0' ha3 h3leB hh1 hh1' hh2 hh2' hBT rfl
          | zero | sep | bound =>
              rw [show (univMulti true).step x (.running (.skipStateCheck idx) ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) =
                  .halted false ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2 by
                dsimp only [MultiTM.step, univMulti]; simp only [vec5_3, hs3]]
              exact haltsWithinSpace_of_halted (by omega) (by omega) (by omega) (by omega) (by omega)
        · intro rem
          apply haltsWithinSpace_of_step
            (virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)) rfl
          cases hs0 : t0 h0 with
          | blank | bound =>
              rw [show (univMulti true).step x (.running (.skipStateScan idx rem) ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) =
                  .halted false ih (vec5 h0 h1 h2 h3 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2 by
                dsimp only [MultiTM.step, univMulti]; simp only [vec5_0, hs0]]
              exact haltsWithinSpace_of_halted (by omega) (by omega) (by omega) (by omega) (by omega)
          | zero | one =>
              have h0B : h0 ≤ (B : ℤ) := h0_le_of_ne_bound ha0' hBT (by rw [hs0]; decide)
              rw [MultiTM.step_vec5 (hδ := by
                dsimp only [univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hs0]; rfl)]
              simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hs0]
              exact (ihm idx ih (h0 + 1) h1 h2 h3 t1 t2 t3 (by omega) (by omega) ha3 ha3' hh1 hh1' hh2 hh2' hBT (by omega)).2 rem
          | sep =>
              have h0B : h0 ≤ (B : ℤ) := h0_le_of_ne_bound ha0' hBT (by rw [hs0]; decide)
              by_cases hr0 : rem.val = 0
              · rw [MultiTM.step_vec5 (hδ := by
                  dsimp only [univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hs0, hr0, ↓reduceIte]; rfl)]
                simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hs0]
                exact (ihm idx ih (h0 + 1) h1 h2 h3 t1 t2 t3 (by omega) (by omega) ha3 ha3' hh1 hh1' hh2 hh2' hBT (by omega)).1
              · rw [MultiTM.step_vec5 (hδ := by
                  dsimp only [univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hs0, hr0, ↓reduceIte]; rfl)]
                simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hs0]
                exact (ihm idx ih (h0 + 1) h1 h2 h3 t1 t2 t3 (by omega) (by omega) ha3 ha3' hh1 hh1' hh2 hh2' hBT (by omega)).2 _
  -- Stage 0: `.simStart` checks `t1 h1` and `t2 h2` for `.bound`.
  intro ih h1 h2 t1 t2 t3 hh1 hh1' hh2 hh2' hBT
  apply haltsWithinSpace_of_step
    (virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)) rfl
  cases hm1 : msymToWork? (t1 h1) with
  | none =>
      rw [show (univMulti true).step x (.running .simStart ih (vec5 0 h1 h2 0 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) =
          .halted false ih (vec5 0 h1 h2 0 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2 by
        dsimp only [MultiTM.step, univMulti]; simp only [vec5_1, hm1]]
      exact haltsWithinSpace_of_halted (by omega) (by omega) (by omega) (by omega) (by omega)
  | some ws1 =>
      cases hm2 : msymToWork? (t2 h2) with
      | none =>
          rw [show (univMulti true).step x (.running .simStart ih (vec5 0 h1 h2 0 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2) =
              .halted false ih (vec5 0 h1 h2 0 0) (vec5 t0 t1 t2 t3 t4) hw2 tw2 by
            dsimp only [MultiTM.step, univMulti]; simp only [vec5_1, vec5_2, hm1, hm2]]
          exact haltsWithinSpace_of_halted (by omega) (by omega) (by omega) (by omega) (by omega)
      | some ws2 =>
          have h1ne : t1 h1 ≠ .bound := by intro hb; rw [hb] at hm1; simp [msymToWork?] at hm1
          have h2ne : t2 h2 ≠ .bound := by intro hb; rw [hb] at hm2; simp [msymToWork?] at hm2
          have h1B : -(B : ℤ) ≤ h1 ∧ h1 ≤ (B : ℤ) := by
            constructor
            · by_contra hlt; have heq : h1 = -((B + 1 : ℕ) : ℤ) := by omega
              rw [heq] at h1ne; exact h1ne hBT.t1_neg
            · by_contra hgt; have heq : h1 = ((B + 1 : ℕ) : ℤ) := by omega
              rw [heq] at h1ne; exact h1ne hBT.t1_pos
          have h2B : -(B : ℤ) ≤ h2 ∧ h2 ≤ (B : ℤ) := by
            constructor
            · by_contra hlt; have heq : h2 = -((B + 1 : ℕ) : ℤ) := by omega
              rw [heq] at h2ne; exact h2ne hBT.t2_neg
            · by_contra hgt; have heq : h2 = ((B + 1 : ℕ) : ℤ) := by omega
              rw [heq] at h2ne; exact h2ne hBT.t2_pos
          rw [MultiTM.step_vec5 (hδ := by
            dsimp only [univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hm1, hm2]; rfl)]
          simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq]
          exact (hSkipState ((((B + 1 : ℕ) : ℤ) - 0).toNat + (((B + 1 : ℕ) : ℤ) - 0).toNat) _ ih 0 h1 h2 0 t1 t2 t3
            (le_refl _) (by omega) (le_refl _) (by omega) h1B.1 h1B.2 h2B.1 h2B.2 hBT rfl).1

/-- Starting from `.cntInc` with any counter value `v < 2 ^ (15 * B + 8)` and sentinel-bounded
tapes, `univMulti true` always halts within virtual space `15 * B + 8`. -/
private lemma univMulti_true_from_cntInc_halts (x : List Bool) (B : ℕ)
    (t0 : ℤ → MSym) (hw2 : ℤ) (tw2 : ℤ → WorkSym) :
    ∀ (rem v : ℕ) (ih : ℕ) (h1 h2 : ℤ) (t1 t2 t3 : ℤ → MSym),
      v + rem = 2 ^ (15 * B + 8) - 1 →
      -((B + 1 : ℕ) : ℤ) ≤ h1 → h1 ≤ ((B + 1 : ℕ) : ℤ) →
      -((B + 1 : ℕ) : ℤ) ≤ h2 → h2 ≤ ((B + 1 : ℕ) : ℤ) →
      BoundedTapes B t0 t1 t2 t3 →
      HaltsWithinSpace x B hw2 (.running .cntInc ih (vec5 0 h1 h2 0 0)
        (vec5 t0 t1 t2 t3 (counterTape B v)) hw2 tw2) := by
  intro rem
  induction rem with
  | zero =>
      intro v ih h1 h2 t1 t2 t3 hv hh1 hh1' hh2 hh2' _
      have hveq : v = 2 ^ (15 * B + 8) - 1 := by omega
      subst hveq
      rcases univMulti_true_cntInc_overflow x B ih 0 h1 h2 0 t0 t1 t2 t3 hw2 tw2
        (by omega) (by omega) (by omega) (by omega) with ⟨s, hout, hsp⟩
      exact ⟨s, false, hout, hsp⟩
  | succ rem ihr =>
      intro v ih h1 h2 t1 t2 t3 hv hh1 hh1' hh2 hh2' hBT
      have hpos : 1 ≤ 2 ^ (15 * B + 8) := Nat.one_le_pow _ 2 (by omega)
      have hvlt : v + 1 < 2 ^ (15 * B + 8) := by omega
      rcases univMulti_true_cntInc_ok x B v hvlt ih 0 h1 h2 0 t0 t1 t2 t3 hw2 tw2
        (by omega) (by omega) (by omega) (by omega) with ⟨s, hrun, hsp⟩
      apply haltsWithinSpace_of_run hsp
      rw [hrun]
      exact univMulti_true_simRound_halts x B t0 (counterTape B (v + 1)) hw2 tw2
        (fun ih' h1' h2' t1' t2' t3' h1a h1b h2a h2b hBT' =>
          ihr (v + 1) ih' h1' h2' t1' t2' t3' (by omega) h1a h1b h2a h2b hBT')
        ih h1 h2 t1 t2 t3 hh1 hh1' hh2 hh2' hBT

/-- **Universal Halting Theorem for `univMulti true`**: on ANY input `x : List Bool` and any unary
budget `1^B` on Work Tape 2 (`1 ≤ B`), `univMulti true` is guaranteed to halt in finite steps
while staying within virtual space `15 * B + 8` and Work Tape 2 displacement `B`. -/
theorem univMulti_true_halts_all (x : List Bool) (B : ℕ) (hB1 : 1 ≤ B)
    (tw2 : ℤ → WorkSym)
    (htw2 : ∀ i : ℤ, tw2 i = if 0 ≤ i ∧ i < (B : ℤ) then .one else .blank) :
    let U := univMulti true
    ∃ (s : ℕ) (out : Bool),
      (U.runFrom x (.running U.q₀ 0 (fun _ => 0) (fun _ _ => .blank) (B : ℤ) tw2) s).output? = some out ∧
      ∀ m ≤ s,
        let cfg := U.runFrom x (.running U.q₀ 0 (fun _ => 0) (fun _ _ => .blank) (B : ℤ) tw2) m
        cfg.virtSpaceAt ≤ 15 * B + 8 ∧ cfg.h2.natAbs ≤ B := by
  dsimp only
  let U := univMulti true
  rcases univMulti_true_init_spec x B hB1 tw2 htw2 with ⟨s_init, hr_init, hsp_init⟩
  -- Prove halting from `.rewindLoad` with `-1 ≤ h0 ≤ B` -> `.cntInc`.
  have hRewLoad : ∀ (steps : ℕ) (ih : ℕ) (h0 : ℤ) (t0 t1 t2 t3 : ℤ → MSym),
      -1 ≤ h0 → h0 ≤ (B : ℤ) → BoundedTapes B t0 t1 t2 t3 →
      steps = max ih (h0 + 1).toNat →
      HaltsWithinSpace x B (-1) (.running .rewindLoad ih (vec5 h0 0 0 0 0)
        (vec5 t0 t1 t2 t3 (counterTape B 0)) (-1) tw2) := by
    intro steps
    induction steps with
    | zero =>
        intro ih h0 t0 t1 t2 t3 ha0 ha0' hBT hmax
        have hih0 : ih = 0 := by omega
        have hh0 : h0 = -1 := by omega
        subst hih0 hh0
        apply haltsWithinSpace_of_step
          (virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)) rfl
        have hb0 := hBT.t0_neg
        have hst : U.step x (.running .rewindLoad 0 (vec5 (-1) 0 0 0 0)
            (vec5 t0 t1 t2 t3 (counterTape B 0)) (-1) tw2) =
            .running .cntInc 0 (vec5 0 0 0 0 0) (vec5 t0 t1 t2 t3 (counterTape B 0)) (-1) tw2 := by
          rw [MultiTM.step_vec5 (hδ := by
            dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
            simp only [DetTM.readInput, hb0, and_self, ↓reduceIte]; rfl)]
          simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq, update_of_eq hb0]
          congr 1
        rw [show (univMulti true).step x _ = _ from hst]
        exact univMulti_true_from_cntInc_halts x B t0 (-1) tw2 (2 ^ (15 * B + 8) - 1) 0 0 0 0 t1 t2 t3
          (by omega) (by omega) (by omega) (by omega) (by omega) hBT
    | succ steps ihs =>
        intro ih h0 t0 t1 t2 t3 ha0 ha0' hBT hmax
        apply haltsWithinSpace_of_step
          (virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)) rfl
        have ha_iff : DetTM.readInput x ih = .leftEnd ↔ ih = 0 := by
          cases ih with
          | zero => simp [DetTM.readInput]
          | succ i => simp [readInput_ne_leftEnd_succ x i]
        have hb_iff : t0 h0 = .bound ↔ h0 = -1 :=
          ⟨fun h => by by_contra hne; exact hBT.t0_mid h0 (by omega) ha0' h, fun h => by rw [h, hBT.t0_neg]⟩
        have hnotboth : ¬ (DetTM.readInput x ih = .leftEnd ∧ t0 h0 = .bound) := by
          intro ⟨h1, h2⟩; rw [ha_iff] at h1; rw [hb_iff] at h2; omega
        let ih' : ℕ := if ih = 0 then 0 else ih - 1
        let h0' : ℤ := if h0 = -1 then -1 else h0 - 1
        have hst : U.step x (.running .rewindLoad ih (vec5 h0 0 0 0 0)
            (vec5 t0 t1 t2 t3 (counterTape B 0)) (-1) tw2) =
            .running .rewindLoad ih' (vec5 h0' 0 0 0 0)
              (vec5 t0 t1 t2 t3 (counterTape B 0)) (-1) tw2 := by
          rw [MultiTM.step_vec5 (hδ := by
            dsimp only [U, univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [hnotboth, ↓reduceIte]; rfl)]
          simp only [DetTM.moveWork, update_self_eq]
          congr 1
          · by_cases h1 : ih = 0 <;> (simp only [ha_iff]; simp [h1, ih', DetTM.moveInput])
          · apply vec5_eq _ rfl rfl rfl rfl
            by_cases h2 : h0 = -1 <;> (simp only [hb_iff]; simp [h2, h0'])
        rw [show (univMulti true).step x _ = _ from hst]
        exact ihs ih' h0' t0 t1 t2 t3 (by dsimp only [h0']; split_ifs <;> omega)
          (by dsimp only [h0']; split_ifs <;> omega) hBT (by dsimp only [ih', h0']; split_ifs <;> omega)
  -- Prove halting from `.loadBit0` and `.loadBit1` by induction on `rem = x.length + 1 - ih`.
  have hLoadLoop : ∀ (rem ih : ℕ) (h0 : ℤ) (t0 t1 t2 t3 : ℤ → MSym),
      1 ≤ ih → ih ≤ x.length + 1 → 0 ≤ h0 → h0 ≤ ((B + 1 : ℕ) : ℤ) →
      BoundedTapes B t0 t1 t2 t3 → rem = x.length + 1 - ih →
      HaltsWithinSpace x B (-1) (.running .loadBit0 ih (vec5 h0 0 0 0 0)
        (vec5 t0 t1 t2 t3 (counterTape B 0)) (-1) tw2) ∧
      ∀ b0 : Bool, HaltsWithinSpace x B (-1) (.running (.loadBit1 b0) ih (vec5 h0 0 0 0 0)
        (vec5 t0 t1 t2 t3 (counterTape B 0)) (-1) tw2) := by
    intro rem
    induction rem with
    | zero =>
        intro ih h0 t0 t1 t2 t3 hih1 hih2 ha0 ha0' _ hrem
        have hih_eq : ih = x.length + 1 := by omega
        subst hih_eq
        have hrend : DetTM.readInput x (x.length + 1) = .rightEnd := readInput_at_end x
        constructor
        · apply haltsWithinSpace_of_step
            (virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)) rfl
          have hst : U.step x (.running .loadBit0 (x.length + 1) (vec5 h0 0 0 0 0)
              (vec5 t0 t1 t2 t3 (counterTape B 0)) (-1) tw2) =
              .halted false (x.length + 1) (vec5 h0 0 0 0 0) (vec5 t0 t1 t2 t3 (counterTape B 0)) (-1) tw2 := by
            dsimp only [MultiTM.step, U, univMulti]; simp only [hrend]
          rw [show (univMulti true).step x _ = _ from hst]
          exact haltsWithinSpace_of_halted (by omega) (by omega) (by omega) (by omega) (by omega)
        · intro b0
          apply haltsWithinSpace_of_step
            (virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)) rfl
          have hst : U.step x (.running (.loadBit1 b0) (x.length + 1) (vec5 h0 0 0 0 0)
              (vec5 t0 t1 t2 t3 (counterTape B 0)) (-1) tw2) =
              .halted false (x.length + 1) (vec5 h0 0 0 0 0) (vec5 t0 t1 t2 t3 (counterTape B 0)) (-1) tw2 := by
            dsimp only [MultiTM.step, U, univMulti]; cases b0 <;> simp only [hrend]
          rw [show (univMulti true).step x _ = _ from hst]
          exact haltsWithinSpace_of_halted (by omega) (by omega) (by omega) (by omega) (by omega)
    | succ rem ihr =>
        intro ih h0 t0 t1 t2 t3 hih1 hih2 ha0 ha0' hBT hrem
        have hmv : DetTM.moveInput x.length ih .R = ih + 1 := by simp [DetTM.moveInput]; omega
        constructor
        · apply haltsWithinSpace_of_step
            (virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)) rfl
          cases ha : DetTM.readInput x ih with
          | bit0 | bit1 =>
              rw [MultiTM.step_vec5 (hδ := by
                dsimp only [univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [ha]; rfl)]
              simp only [DetTM.moveWork, update_self_eq, hmv]
              exact (ihr (ih + 1) h0 t0 t1 t2 t3 (by omega) (by omega) ha0 ha0' hBT (by omega)).2 _
          | leftEnd | rightEnd =>
              rw [show (univMulti true).step x (.running .loadBit0 ih (vec5 h0 0 0 0 0)
                  (vec5 t0 t1 t2 t3 (counterTape B 0)) (-1) tw2) =
                  .halted false ih (vec5 h0 0 0 0 0) (vec5 t0 t1 t2 t3 (counterTape B 0)) (-1) tw2 by
                dsimp only [MultiTM.step, univMulti]; simp only [ha]]
              exact haltsWithinSpace_of_halted (by omega) (by omega) (by omega) (by omega) (by omega)
        · intro b0
          apply haltsWithinSpace_of_step
            (virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)) rfl
          cases b0 <;> cases ha : DetTM.readInput x ih with
          | leftEnd | rightEnd =>
              rw [show (univMulti true).step x (.running (.loadBit1 _) ih (vec5 h0 0 0 0 0)
                  (vec5 t0 t1 t2 t3 (counterTape B 0)) (-1) tw2) =
                  .halted false ih (vec5 h0 0 0 0 0) (vec5 t0 t1 t2 t3 (counterTape B 0)) (-1) tw2 by
                dsimp only [MultiTM.step, univMulti]; simp only [ha]]
              exact haltsWithinSpace_of_halted (by omega) (by omega) (by omega) (by omega) (by omega)
          | bit0 | bit1 =>
              by_cases hb0 : t0 h0 = .bound
              · rw [show (univMulti true).step x (.running (.loadBit1 _) ih (vec5 h0 0 0 0 0)
                    (vec5 t0 t1 t2 t3 (counterTape B 0)) (-1) tw2) =
                    .halted false ih (vec5 h0 0 0 0 0) (vec5 t0 t1 t2 t3 (counterTape B 0)) (-1) tw2 by
                  dsimp only [MultiTM.step, univMulti]; simp only [vec5_0, ha, hb0, ↓reduceIte]]
                exact haltsWithinSpace_of_halted (by omega) (by omega) (by omega) (by omega) (by omega)
              · have h0leB : h0 ≤ (B : ℤ) := by
                  by_contra hgt; have heq : h0 = ((B + 1 : ℕ) : ℤ) := by omega
                  rw [heq] at hb0; exact hb0 hBT.t0_pos
                rw [MultiTM.step_vec5 (hδ := by
                  dsimp only [univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; simp only [ha, hb0, ↓reduceIte]; rfl)]
                first
                | (simp only [DetTM.moveInput, DetTM.moveWork, update_self_eq]
                   exact hRewLoad (max ih (h0 + 1).toNat) ih h0 t0 t1 t2 t3 (by omega) h0leB hBT rfl)
                | (simp only [DetTM.moveWork, update_self_eq, hmv]
                   exact (ihr (ih + 1) (h0 + 1) (Function.update t0 h0 _) t1 t2 t3
                     (by omega) (by omega) (by omega) (by omega) (hBT.update_t0 ha0 h0leB (by decide)) (by omega)).1)
  -- Stitch `init` -> `.loadStepIn` -> `.loadBit0` -> halting!
  have hFromLoad : HaltsWithinSpace x B (-1) (.running .loadStepIn 0 (vec5 0 0 0 0 0)
      (vec5 (tableTape [] (some B)) (simWorkTape (fun _ => .blank) (some B))
        (simWorkTape (fun _ => .blank) (some B)) (stateTape 0 (some B)) (counterTape B 0)) (-1) tw2) := by
    apply haltsWithinSpace_of_step
      (virtSpaceAt_vec5 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)) rfl
    have hmv0 : DetTM.moveInput x.length 0 .R = 1 := by simp [DetTM.moveInput]
    rw [MultiTM.step_vec5 (hδ := by
      dsimp only [univMulti, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4])]
    simp only [DetTM.moveWork, update_self_eq, hmv0]
    exact (hLoadLoop x.length 1 0 _ _ _ _ (le_refl 1) (by omega) (le_refl 0) (by omega)
      (boundedTapes_init B) (by omega)).1
  rcases hFromLoad with ⟨s_rest, out, hr_rest, hsp_rest⟩
  refine ⟨s_init + s_rest, out, ?_, fun m hm => ?_⟩
  · rw [MultiTM.runFrom_add, hr_init]; exact hr_rest
  · by_cases hm1 : m ≤ s_init
    · exact hsp_init m hm1
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show s_init ≤ m by omega)
      rw [MultiTM.runFrom_add, hr_init]
      have ⟨h1, h2⟩ := hsp_rest r (by omega)
      exact ⟨h1, by rw [h2]; omega⟩

/-- **Exact Space-Bounded Simulation & Flip Theorem for `univMulti true`**:
If `M` halts on `x = padTM M padLen` with output `out` using space `≤ B`, where `1 ≤ B`,
`(encodeTable M).length ≤ B`, and `Nat.log 2 x.length + 1 ≤ B`, then `univMulti true` with
Work Tape 2 initialized to `1^B` halts on `x` returning `!out` while keeping virtual space
`≤ 15 * B + 8` and Work Tape 2 displacement `≤ B`. -/
theorem univMulti_true_flips_valid (M : DetTM) (padLen B tM : ℕ) (out : Bool)
    (hB1 : 1 ≤ B) (hBL : (encodeTable M).length ≤ B)
    (hBlog : Nat.log 2 (padTM M padLen).length + 1 ≤ B)
    (hhalt : M.haltsWithIn (padTM M padLen) tM out)
    (hspM : M.spaceUsed (padTM M padLen) tM ≤ B)
    (tw2 : ℤ → WorkSym)
    (htw2 : ∀ i : ℤ, tw2 i = if 0 ≤ i ∧ i < (B : ℤ) then .one else .blank) :
    let U := univMulti true
    let x := padTM M padLen
    ∃ s : ℕ,
      (U.runFrom x (.running U.q₀ 0 (fun _ => 0) (fun _ _ => .blank) (B : ℤ) tw2) s).output? = some (!out) ∧
      ∀ m ≤ s,
        let cfg := U.runFrom x (.running U.q₀ 0 (fun _ => 0) (fun _ _ => .blank) (B : ℤ) tw2) m
        cfg.virtSpaceAt ≤ 15 * B + 8 ∧ cfg.h2.natAbs ≤ B := by
  dsimp only
  let U := univMulti true
  let x := padTM M padLen
  let L := encodeTable M
  let S := 15 * B + 8
  -- Step 1: Compress `M`'s halting time using the Configuration-Count Halting Lemma!
  let B_cfg := M.numStates * (x.length + 2) * ((2 * B + 1) * 4 ^ (2 * B + 1)) ^ 2
  let t₀ := min tM B_cfg
  have ht₀_le_cfg : t₀ ≤ B_cfg := Nat.min_le_right tM B_cfg
  have ht₀_halt : M.haltsWithIn x t₀ out := by
    by_cases hle : tM ≤ B_cfg
    · dsimp only [t₀]; rw [Nat.min_eq_left hle]; exact hhalt
    · dsimp only [t₀]; rw [Nat.min_eq_right (le_of_not_ge hle)]
      exact halts_within_config_bound M x hhalt hspM
  have ht₀_sp : M.spaceUsed x t₀ ≤ B := le_trans (M.spaceUsed_mono x (Nat.min_le_left _ _)) hspM
  have hQ_le_B : M.numStates ≤ B := le_trans (encodeTable_length_ge_states M) hBL
  have ht₀_pow : t₀ ≤ 2 ^ (14 * B + 7) := by
    have hcb := config_bound_le_pow2 M.numStates x.length B
    have hle_exp : M.numStates + Nat.log 2 x.length + 12 * B + 8 ≤ 14 * B + 7 := by
      dsimp only [x]; omega
    exact le_trans ht₀_le_cfg (le_trans hcb (Nat.pow_le_pow_right (by omega) hle_exp))
  have ht₀_cnt : t₀ + 1 < 2 ^ S := by
    have hpow2 : 2 ^ (14 * B + 7) * 2 ≤ 2 ^ S := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by dsimp only [S]; omega)
    have hge2 : 2 ≤ 2 ^ (14 * B + 7) :=
      le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  -- Step 2: Init & load phases.
  rcases univMulti_true_init_spec x B hB1 tw2 htw2 with ⟨s_init, hr_init, hsp_init⟩
  rcases univ_load_spec true M padLen (some B) hBL
      (simWorkTape (fun _ => .blank) (some B)) (simWorkTape (fun _ => .blank) (some B))
      (stateTape 0 (some B)) (counterTape B 0) (-1) tw2 with ⟨s_ld, _, hr_ld, hsp_ld⟩
  simp only [↓reduceIte] at hr_ld
  have hsp_of_forall : ∀ (n : ℕ) (c : DetTM.Config M.numStates),
      (∀ k ≤ n, (M.runFrom x c k).spaceAt ≤ B) → M.spaceUsedFrom x c n ≤ B := by
    intro n
    induction n with
    | zero => intro c hle; exact hle 0 (le_refl 0)
    | succ n ihn =>
        intro c hle
        simp only [DetTM.spaceUsedFrom]
        exact max_le (ihn c (fun k hk => hle k (by omega))) (hle (n + 1) (le_refl _))
  -- Step 3: Simulation induction from `.cntInc` with counter `v` and remaining steps `rem`.
  have hsim : ∀ (rem v : ℕ) (q : Fin M.numStates) (ih : ℕ) (h1 h2 : ℤ) (t1 t2 : ℤ → WorkSym),
      v + rem ≤ t₀ →
      (M.runFrom x (.running q ih h1 t1 h2 t2) rem).output? = some out →
      M.spaceUsedFrom x (.running q ih h1 t1 h2 t2) rem ≤ B →
      ∃ s : ℕ,
        (U.runFrom x (.running .cntInc ih (vec5 0 h1 h2 0 0)
          (vec5 (tableTape L (some B)) (simWorkTape t1 (some B)) (simWorkTape t2 (some B))
            (stateTape q.val (some B)) (counterTape B v)) (-1) tw2) s).output? = some (!out) ∧
        ∀ m ≤ s,
          let cfg := U.runFrom x (.running .cntInc ih (vec5 0 h1 h2 0 0)
            (vec5 (tableTape L (some B)) (simWorkTape t1 (some B)) (simWorkTape t2 (some B))
              (stateTape q.val (some B)) (counterTape B v)) (-1) tw2) m
          cfg.virtSpaceAt ≤ S ∧ cfg.h2 = -1 := by
    intro rem
    induction rem with
    | zero =>
        intro v q ih h1 h2 t1 t2 _ hh _
        simp [DetTM.runFrom, DetTM.Config.output?] at hh
    | succ rem ihr =>
        intro v q ih h1 h2 t1 t2 hvr hh hsp
        have h0_sp := M.spaceAt_le_spaceUsedFrom x (.running q ih h1 t1 h2 t2) (Nat.zero_le (rem + 1))
        have hh1_le : h1.natAbs ≤ B := by
          have : max h1.natAbs h2.natAbs ≤ B := le_trans h0_sp hsp; omega
        have hh2_le : h2.natAbs ≤ B := by
          have : max h1.natAbs h2.natAbs ≤ B := le_trans h0_sp hsp; omega
        -- Increment counter `v -> v + 1` (guaranteed no overflow since `v + 1 ≤ t₀ < 2^S`).
        rcases univMulti_true_cntInc_ok x B v (by dsimp only [S] at ht₀_cnt; omega) ih 0 h1 h2 0
            (tableTape L (some B)) (simWorkTape t1 (some B)) (simWorkTape t2 (some B))
            (stateTape q.val (some B)) (-1) tw2 (by omega) (by omega) (by omega) (by omega) with
            ⟨s_cnt, hr_cnt, hsp_cnt⟩
        -- Simulate one step of `M` via `univ_sim_one_step true`.
        have hstep := univ_sim_one_step true M x (some B) q ih h1 h2 0 t1 t2 (counterTape B (v + 1))
          (-1) tw2 S hBL hh1_le hh2_le (by dsimp only [S, L]; omega) (by dsimp only [S]; omega)
          (by dsimp only [S]; omega) (by dsimp only [S]; omega)
        cases hms : M.step x (.running q ih h1 t1 h2 t2) with
        | halted o' ih' h1' t1' h2' t2' =>
            rw [hms] at hstep
            simp only [↓reduceIte] at hstep
            have ho : o' = out := by
              rw [DetTM.runFrom, hms, DetTM.runFrom_halted] at hh
              exact Option.some.inj hh
            subst ho
            rcases hstep with ⟨s1, _, hout1, hsp1⟩
            refine ⟨s_cnt + s1, ?_, fun m hm => ?_⟩
            · rw [MultiTM.runFrom_add, hr_cnt]; exact hout1
            · by_cases hm1 : m ≤ s_cnt
              · exact hsp_cnt m hm1
              · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show s_cnt ≤ m by omega)
                rw [MultiTM.runFrom_add, hr_cnt]; exact hsp1 r (by omega)
        | running q' ih' h1' t1' h2' t2' =>
            rw [hms] at hstep
            simp only [↓reduceIte] at hstep
            have h1_sp := M.spaceAt_le_spaceUsedFrom x (.running q ih h1 t1 h2 t2) (show 1 ≤ rem + 1 by omega)
            rw [DetTM.runFrom, hms, DetTM.runFrom] at h1_sp
            have hh1'_le : h1'.natAbs ≤ B := by
              have : max h1'.natAbs h2'.natAbs ≤ B := le_trans h1_sp hsp; omega
            have hh2'_le : h2'.natAbs ≤ B := by
              have : max h1'.natAbs h2'.natAbs ≤ B := le_trans h1_sp hsp; omega
            rcases hstep (by dsimp only [S]; omega) (by dsimp only [S]; omega) with ⟨s1, _, hrun1, hsp1⟩
            have hh' : (M.runFrom x (.running q' ih' h1' t1' h2' t2') rem).output? = some out := by
              rw [DetTM.runFrom, hms] at hh; exact hh
            have hsp' : M.spaceUsedFrom x (.running q' ih' h1' t1' h2' t2') rem ≤ B := by
              apply hsp_of_forall rem
              intro k hk
              have := M.spaceAt_le_spaceUsedFrom x (.running q ih h1 t1 h2 t2) (show k + 1 ≤ rem + 1 by omega)
              rw [DetTM.runFrom, hms] at this
              exact le_trans this hsp
            rcases ihr (v + 1) q' ih' h1' h2' t1' t2' (by omega) hh' hsp' with ⟨s2, hr2, hsp2⟩
            refine ⟨s_cnt + s1 + s2, ?_, fun m hm => ?_⟩
            · rw [MultiTM.runFrom_add, MultiTM.runFrom_add, hr_cnt, hrun1]; exact hr2
            · by_cases hm1 : m ≤ s_cnt
              · exact hsp_cnt m hm1
              · obtain ⟨r1, rfl⟩ := Nat.exists_eq_add_of_le (show s_cnt ≤ m by omega)
                rw [MultiTM.runFrom_add, hr_cnt]
                by_cases hm2 : r1 ≤ s1
                · exact hsp1 r1 hm2
                · obtain ⟨r2, rfl⟩ := Nat.exists_eq_add_of_le (show s1 ≤ r1 by omega)
                  rw [MultiTM.runFrom_add, hrun1]; exact hsp2 r2 (by omega)
  rcases hsim t₀ 0 ⟨0, M.numStates_pos⟩ 0 0 0 (fun _ => .blank) (fun _ => .blank)
      (by omega) ht₀_halt ht₀_sp with ⟨s_sim, hr_sim, hsp_sim⟩
  refine ⟨s_init + s_ld + s_sim, ?_, fun m hm => ?_⟩
  · rw [MultiTM.runFrom_add, MultiTM.runFrom_add, hr_init, hr_ld]; exact hr_sim
  · by_cases hm1 : m ≤ s_init
    · exact hsp_init m hm1
    · obtain ⟨r1, rfl⟩ := Nat.exists_eq_add_of_le (show s_init ≤ m by omega)
      rw [MultiTM.runFrom_add, hr_init]
      by_cases hm2 : r1 ≤ s_ld
      · have ⟨ha, hb⟩ := hsp_ld r1 hm2
        exact ⟨by dsimp only [S, L] at *; omega, by rw [hb]; omega⟩
      · obtain ⟨r2, rfl⟩ := Nat.exists_eq_add_of_le (show s_ld ≤ r1 by omega)
        rw [MultiTM.runFrom_add, hr_ld]
        have ⟨ha, hb⟩ := hsp_sim r2 (by omega)
        exact ⟨ha, by rw [hb]; omega⟩

/-- Concrete compiled universal space-bounded simulator (`DetTM`): reads budget `1^B` on Work Tape 2,
simulates the encoded machine in `O(B)` space with a `(15 * B + 8)`-bit step counter guaranteeing
halting on every input, and flips the simulated machine's answer when it halts within space `B`. -/
noncomputable def univSpaceDetTM : DetTM :=
  compileToTape1 (univMulti true)

/-- Concrete space-hierarchy diagonalizer machine built from a space-constructibility machine `C`
computing `1^{s₂(n)}` on Work Tape 2: runs `cleanTape1AndRewindInput C`, then runs `univSpaceDetTM`. -/
noncomputable def spaceDiagTM (C : DetTM) : DetTM :=
  seqCompose (cleanTape1AndRewindInput C) univSpaceDetTM

/-- **Concrete Deterministic Space Hierarchy Theorem (Stearns–Hartmanis–Lewis 1965)**:
For any space-constructible `s₂ : ℕ → ℕ` with `s₂ n ≥ Nat.log 2 n + 1` and any `s₁ : ℕ → ℕ`
with `s₁ = o(s₂)` (`∀ c, ∃ N, ∀ n ≥ N, c * (s₁ n + 1) < s₂ n`), there exists a concrete language
`L` decided by an explicit `DetTM` in `DSPACE s₂` that is NOT in `DSPACE s₁` —
hence `DSPACE s₁ ⊂ DSPACE s₂`. -/
theorem concrete_space_hierarchy {s₁ s₂ : ℕ → ℕ}
    (hs₂ : IsSpaceConstructible s₂)
    (hlog : ∀ n, Nat.log 2 n + 1 ≤ s₂ n)
    (hgap : ∀ c : ℕ, ∃ N : ℕ, ∀ n ≥ N, c * (s₁ n + 1) < s₂ n) :
    DSPACE s₁ ⊂ DSPACE s₂ := by
  -- First show `DSPACE s₁ ⊆ DSPACE s₂`.
  have hsub : DSPACE s₁ ⊆ DSPACE s₂ := by
    obtain ⟨N, hN⟩ := hgap 1
    apply DSPACE_mono
    refine ⟨1, N, fun n hn => ?_⟩
    have := hN n hn; omega
  -- Construct the concrete diagonalizer `D := spaceDiagTM C` from `hs₂`.
  rcases hs₂ with ⟨C, c₀, hC⟩
  let D : DetTM := spaceDiagTM C
  let W := blockWidth 5
  let cD : ℕ := 15 * W + 2 * c₀ + 10 * W + 2 * c₀ + 6
  -- Helper: on every input `x`, `D` halts in finite steps using space `≤ cD * s₂ x.length + cD`.
  have hD_halts : ∀ x : List Bool,
      ∃ (t : ℕ) (out : Bool), D.haltsWithIn x t out ∧ D.spaceUsed x t ≤ cD * s₂ x.length + cD := by
    intro x
    have hB1 : 1 ≤ s₂ x.length := le_trans (Nat.succ_le_succ (Nat.zero_le _)) (hlog x.length)
    rcases hC x with ⟨t_C, hC_halt, hC_sp, hC_unary⟩
    rcases cleanTape1AndRewindInput_spec C x hC_halt with ⟨t_cl, _, out_cl, h1_cl, hrun_cl, hsp_cl⟩
    obtain ⟨t₀, ht₀_le, ht₀_halt, ht₀_before⟩ := exists_first_halt (cleanTape1AndRewindInput C) x
      (by rw [hrun_cl]; rfl)
    have hrun_eq : (cleanTape1AndRewindInput C).run x t₀ =
        .halted out_cl 0 h1_cl (fun _ => .blank) (C.run x t_C).h2 (C.run x t_C).t2 := by
      rw [← hrun_cl]; exact ((cleanTape1AndRewindInput C).run_isHalted_mono x ht₀_le ht₀_halt).symm
    have hsp_t0 : (cleanTape1AndRewindInput C).spaceUsed x t₀ ≤ 2 * (c₀ * s₂ x.length + c₀) + 4 :=
      le_trans ((cleanTape1AndRewindInput C).spaceUsed_mono x ht₀_le) (le_trans hsp_cl (by omega))
    have hh1_cl_bd : h1_cl.natAbs ≤ 2 * (c₀ * s₂ x.length + c₀) + 4 := by
      have h := (cleanTape1AndRewindInput C).spaceAt_le_spaceUsed x (le_refl t₀)
      rw [hrun_eq] at h
      simp only [DetTM.Config.spaceAt, DetTM.Config.h1, DetTM.Config.h2] at h
      exact le_trans (le_max_left _ _) (le_trans h hsp_t0)
    rcases hC_unary with ⟨hh2_eq, ht2_eq⟩
    rw [hh2_eq] at hrun_eq
    -- `univMulti true` halts on `x` with budget `s₂ x.length`.
    rcases univMulti_true_halts_all x (s₂ x.length) hB1 (C.run x t_C).t2 ht2_eq with
      ⟨sv, out_u, hv_out, hv_sp⟩
    rcases compileToTape1_sim (univMulti true) x 0 (s₂ x.length : ℤ) (C.run x t_C).t2
        (T := sv) (S := 15 * s₂ x.length + 8) (S₂ := s₂ x.length) hv_out
        (fun m hm => (hv_sp m hm).1) (fun m hm => (hv_sp m hm).2) with
        ⟨sp, _, hp_out, hp_sp⟩
    have hp_out' :
        (univSpaceDetTM.runFrom x
          (.running ⟨0, univSpaceDetTM.numStates_pos⟩ 0 0 (fun _ => .blank)
            (s₂ x.length : ℤ) (C.run x t_C).t2) sp).output? = some out_u := hp_out
    have hp_out_sh :
        (univSpaceDetTM.runFrom x
          (.running ⟨0, univSpaceDetTM.numStates_pos⟩ 0 h1_cl (fun _ => .blank)
            (s₂ x.length : ℤ) (C.run x t_C).t2) sp).output? = some out_u := by
      have hsh := univSpaceDetTM.runFrom_shiftTape1 x h1_cl
        (.running ⟨0, univSpaceDetTM.numStates_pos⟩ 0 0 (fun _ => .blank)
          (s₂ x.length : ℤ) (C.run x t_C).t2) sp
      have hst : (DetTM.Config.running ⟨0, univSpaceDetTM.numStates_pos⟩ 0 0 (fun _ => .blank)
          (s₂ x.length : ℤ) (C.run x t_C).t2).shiftTape1 h1_cl =
          .running ⟨0, univSpaceDetTM.numStates_pos⟩ 0 h1_cl (fun _ => .blank)
            (s₂ x.length : ℤ) (C.run x t_C).t2 := by simp [DetTM.Config.shiftTape1]
      rw [hst] at hsh; rw [hsh]
      cases hr : univSpaceDetTM.runFrom x
          (.running ⟨0, univSpaceDetTM.numStates_pos⟩ 0 0 (fun _ => .blank)
            (s₂ x.length : ℤ) (C.run x t_C).t2) sp with
      | running _ _ _ _ _ _ => rw [hr] at hp_out'; simp [DetTM.Config.output?] at hp_out'
      | halted _ _ _ _ _ _ => rw [hr] at hp_out'; simpa [DetTM.Config.shiftTape1, DetTM.Config.output?] using hp_out'
    have hp_sp_sh :
        univSpaceDetTM.spaceUsedFrom x
          (.running ⟨0, univSpaceDetTM.numStates_pos⟩ 0 h1_cl (fun _ => .blank)
            (s₂ x.length : ℤ) (C.run x t_C).t2) sp ≤
        max (W * (15 * s₂ x.length + 8 + 1) + 1) (s₂ x.length) + h1_cl.natAbs := by
      have hsh := univSpaceDetTM.spaceUsedFrom_shiftTape1 x h1_cl
        (.running ⟨0, univSpaceDetTM.numStates_pos⟩ 0 0 (fun _ => .blank)
          (s₂ x.length : ℤ) (C.run x t_C).t2) sp
      have hst : (DetTM.Config.running ⟨0, univSpaceDetTM.numStates_pos⟩ 0 0 (fun _ => .blank)
          (s₂ x.length : ℤ) (C.run x t_C).t2).shiftTape1 h1_cl =
          .running ⟨0, univSpaceDetTM.numStates_pos⟩ 0 h1_cl (fun _ => .blank)
            (s₂ x.length : ℤ) (C.run x t_C).t2 := by simp [DetTM.Config.shiftTape1]
      rw [hst] at hsh
      exact le_trans hsh (Nat.add_le_add_right hp_sp _)
    have hcomp := seqCompose_spec (cleanTape1AndRewindInput C) univSpaceDetTM x
      hrun_eq ht₀_before hp_out_sh
    refine ⟨t₀ + sp, out_u, hcomp.1, le_trans hcomp.2 ?_⟩
    have hW1 : 1 ≤ W := by dsimp only [W, blockWidth]; omega
    have hmax_le : max (W * (15 * s₂ x.length + 8 + 1) + 1) (s₂ x.length) ≤
        15 * W * s₂ x.length + 10 * W := by
      apply max_le
      · nlinarith
      · nlinarith
    have hsp_tot : max (cleanTape1AndRewindInput C |>.spaceUsed x t₀)
        (univSpaceDetTM.spaceUsedFrom x
          (.running ⟨0, univSpaceDetTM.numStates_pos⟩ 0 h1_cl (fun _ => .blank)
            (s₂ x.length : ℤ) (C.run x t_C).t2) sp) ≤ cD * s₂ x.length + cD := by
      apply max_le
      · dsimp only [cD]; nlinarith
      · exact le_trans hp_sp_sh (by dsimp only [cD]; nlinarith)
    exact hsp_tot
  -- Define the concrete diagonal language `L_D` decided by `D` in `DSPACE s₂`.
  let L_D : BinLang := fun x => D.haltsWith x true
  have hL_in : L_D ∈ DSPACE s₂ := by
    refine ⟨D, cD, fun x => ?_⟩
    rcases hD_halts x with ⟨t, out, hhalt, hsp⟩
    refine ⟨t, out, hhalt, hsp, ?_⟩
    constructor
    · intro hout; subst hout; exact ⟨t, hhalt⟩
    · intro hx; exact DetTM.haltsWith_unique ⟨t, hhalt⟩ hx
  -- Prove `L_D ∉ DSPACE s₁` by diagonalizing on a sufficiently padded encoding of any purported decider `M`.
  have hL_not : L_D ∉ DSPACE s₁ := by
    rintro ⟨M, cM, hM⟩
    let Llen := (encodeTable M).length
    let K : ℕ := Llen + cM + 1
    obtain ⟨N, hN⟩ := hgap K
    let x := padTM M N
    have hx_ge : N ≤ x.length := by dsimp only [x]; rw [padTM_length]; omega
    have hgap_x : K * (s₁ x.length + 1) < s₂ x.length := hN x.length hx_ge
    have hB1 : 1 ≤ s₂ x.length := le_trans (Nat.succ_le_succ (Nat.zero_le _)) (hlog x.length)
    have hBL : Llen ≤ s₂ x.length := by dsimp only [K] at hgap_x; nlinarith
    have hBcM : cM * s₁ x.length + cM ≤ s₂ x.length := by dsimp only [K] at hgap_x; nlinarith
    rcases hM x with ⟨tM, outM, hM_halt, hM_sp, hM_iff⟩
    rcases hC x with ⟨t_C, hC_halt, _, hC_unary⟩
    rcases cleanTape1AndRewindInput_spec C x hC_halt with ⟨t_cl, _, out_cl, h1_cl, hrun_cl, _⟩
    obtain ⟨t₀, ht₀_le, ht₀_halt, ht₀_before⟩ := exists_first_halt (cleanTape1AndRewindInput C) x
      (by rw [hrun_cl]; rfl)
    have hrun_eq : (cleanTape1AndRewindInput C).run x t₀ =
        .halted out_cl 0 h1_cl (fun _ => .blank) (C.run x t_C).h2 (C.run x t_C).t2 := by
      rw [← hrun_cl]; exact ((cleanTape1AndRewindInput C).run_isHalted_mono x ht₀_le ht₀_halt).symm
    rcases hC_unary with ⟨hh2_eq, ht2_eq⟩
    rw [hh2_eq] at hrun_eq
    rcases univMulti_true_flips_valid M N (s₂ x.length) tM outM hB1 hBL (hlog x.length)
        hM_halt (le_trans hM_sp hBcM) (C.run x t_C).t2 ht2_eq with ⟨sv, hv_out, hv_sp⟩
    rcases compileToTape1_sim (univMulti true) x 0 (s₂ x.length : ℤ) (C.run x t_C).t2
        (T := sv) (S := 15 * s₂ x.length + 8) (S₂ := s₂ x.length) hv_out
        (fun m hm => (hv_sp m hm).1) (fun m hm => (hv_sp m hm).2) with ⟨sp, _, hp_out, _⟩
    have hp_out' :
        (univSpaceDetTM.runFrom x
          (.running ⟨0, univSpaceDetTM.numStates_pos⟩ 0 0 (fun _ => .blank)
            (s₂ x.length : ℤ) (C.run x t_C).t2) sp).output? = some (!outM) := hp_out
    have hp_out_sh :
        (univSpaceDetTM.runFrom x
          (.running ⟨0, univSpaceDetTM.numStates_pos⟩ 0 h1_cl (fun _ => .blank)
            (s₂ x.length : ℤ) (C.run x t_C).t2) sp).output? = some (!outM) := by
      have hsh := univSpaceDetTM.runFrom_shiftTape1 x h1_cl
        (.running ⟨0, univSpaceDetTM.numStates_pos⟩ 0 0 (fun _ => .blank)
          (s₂ x.length : ℤ) (C.run x t_C).t2) sp
      have hst : (DetTM.Config.running ⟨0, univSpaceDetTM.numStates_pos⟩ 0 0 (fun _ => .blank)
          (s₂ x.length : ℤ) (C.run x t_C).t2).shiftTape1 h1_cl =
          .running ⟨0, univSpaceDetTM.numStates_pos⟩ 0 h1_cl (fun _ => .blank)
            (s₂ x.length : ℤ) (C.run x t_C).t2 := by simp [DetTM.Config.shiftTape1]
      rw [hst] at hsh; rw [hsh]
      cases hr : univSpaceDetTM.runFrom x
          (.running ⟨0, univSpaceDetTM.numStates_pos⟩ 0 0 (fun _ => .blank)
            (s₂ x.length : ℤ) (C.run x t_C).t2) sp with
      | running _ _ _ _ _ _ => rw [hr] at hp_out'; simp [DetTM.Config.output?] at hp_out'
      | halted _ _ _ _ _ _ => rw [hr] at hp_out'; simpa [DetTM.Config.shiftTape1, DetTM.Config.output?] using hp_out'
    have hD_out := (seqCompose_spec (cleanTape1AndRewindInput C) univSpaceDetTM x
      hrun_eq ht₀_before hp_out_sh).1
    have hD_hw : D.haltsWith x (!outM) := ⟨t₀ + sp, hD_out⟩
    cases outM with
    | false =>
        have hmem : L_D x := hD_hw
        have hfalse := hM_iff.mpr hmem
        simp at hfalse
    | true =>
        have hmem : L_D x := hM_iff.mp rfl
        have heq := DetTM.haltsWith_unique hmem hD_hw
        simp at heq
  exact ⟨hsub, fun hrev => hL_not (hrev hL_in)⟩

/-- **Concrete Strict Separation `L ⊂ PSPACE`** over `DetTM`! -/
theorem L_strict_subset_PSPACE : L_TM ⊂ PSPACE_TM := by
  constructor
  · exact L_subset_P.trans P_subset_PSPACE
  · intro hrev
    have hsep : DSPACE (fun n => Nat.log 2 n + 1) ⊂ DSPACE (fun n => n + 1) := by
      apply concrete_space_hierarchy isSpaceConstructible_linear_succ
      · intro n; exact Nat.add_le_add_right (Nat.log_le_self 2 n) 1
      · intro c
        rcases poly_le_pow2_div4 2 with ⟨N₂, hN₂⟩
        let k := max N₂ (2 * c + 4)
        refine ⟨2 ^ k, fun n hn => ?_⟩
        set m := Nat.log 2 n
        have hmk : k ≤ m := by
          rw [← Nat.log_pow (by omega : 1 < 2) k]
          exact Nat.log_mono_right hn
        have hm2 : m ^ 2 ≤ 2 ^ m :=
          le_trans (hN₂ m (le_trans (le_max_left _ _) hmk))
            (Nat.pow_le_pow_right (by omega) (Nat.div_le_self m 4))
        have h2mn : 2 ^ m ≤ n := Nat.pow_log_le_self 2 (by
          have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega); omega)
        have hcm : c * (m + 1 + 1) < m ^ 2 := by
          have : 2 * c + 4 ≤ m := le_trans (le_max_right _ _) hmk
          nlinarith
        omega
    have hPSPACE_sub : DSPACE (fun n => n + 1) ⊆ PSPACE_TM := by
      intro L hL
      rw [PSPACE_TM, Set.mem_iUnion]
      refine ⟨1, DSPACE_mono ⟨1, 0, fun n _ => by simp⟩ hL⟩
    exact hsep.2 (fun L hL => hrev (hPSPACE_sub hL))

/-- **Concrete Strict Separation `PSPACE ⊂ EXPSPACE`** over `DetTM`! -/
theorem PSPACE_strict_subset_EXPSPACE : PSPACE_TM ⊂ EXPSPACE_TM := by
  constructor
  · exact PSPACE_subset_EXP.trans EXP_subset_EXPSPACE
  · intro hrev
    have hsep : DSPACE (fun n => 2 ^ (n / 4)) ⊂ DSPACE (fun n => 2 ^ n) := by
      apply concrete_space_hierarchy isSpaceConstructible_exp
      · intro n
        exact le_trans (Nat.add_le_add_right (Nat.log_le_self 2 n) 1) Nat.lt_two_pow_self
      · intro c
        refine ⟨4 * (c + 2), fun n hn => ?_⟩
        have hge : 2 * c + 1 ≤ n - n / 4 := by omega
        have hlt1 : 2 * c < 2 ^ (2 * c + 1) := lt_trans (by omega) Nat.lt_two_pow_self
        have h2c : 2 * c < 2 ^ (n - n / 4) := lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by omega) hge)
        have hpow_split : 2 ^ n = 2 ^ (n - n / 4) * 2 ^ (n / 4) := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        have hpos : 0 < 2 ^ (n / 4) := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
        have hmul := Nat.mul_lt_mul_of_pos_right h2c hpos
        have hle1 : 2 ^ (n / 4) + 1 ≤ 2 * 2 ^ (n / 4) := by omega
        have hcmul := Nat.mul_le_mul_left c hle1
        have hring : c * (2 * 2 ^ (n / 4)) = 2 * c * 2 ^ (n / 4) := by ring
        omega
    have hPSPACE_in : PSPACE_TM ⊆ DSPACE (fun n => 2 ^ (n / 4)) := by
      intro L hL
      rw [PSPACE_TM, Set.mem_iUnion] at hL
      rcases hL with ⟨k, hLk⟩
      rcases poly_le_pow2_div4 k with ⟨N0, hN0⟩
      apply DSPACE_mono _ hLk
      refine ⟨1, N0, fun n hn => ?_⟩
      have := hN0 n hn; omega
    have hEXPSPACE_in : DSPACE (fun n => 2 ^ n) ⊆ EXPSPACE_TM := by
      intro L hL
      rw [EXPSPACE_TM, Set.mem_iUnion]
      exact ⟨1, by simpa using hL⟩
    exact hsep.2 (fun L hL => hPSPACE_in (hrev (hEXPSPACE_in hL)))

end ComplexityTheory
