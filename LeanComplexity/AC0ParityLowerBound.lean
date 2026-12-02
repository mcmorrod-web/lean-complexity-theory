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

public import LeanComplexity.SwitchingLemma
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Nodup
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iterated Håstad (1986) Depth-`d` `AC⁰` Lower Bound for PARITY and `AC⁰ ⊊ NC¹`

This module formalizes Håstad's (1986) landmark exponential lower bound for constant-depth
unbounded fan-in circuits (`AC⁰`) computing the `n`-bit parity function, and deduces the
unconditional circuit class separation `AC⁰ ⊊ NC¹`, building directly on the verified
Håstad–Razborov Switching Lemma in `LeanComplexity.SwitchingLemma`.

## Main Results

1. **Unbounded Fan-In Constant-Depth Circuits (`AC0Circuit n`) & Parity Under Restrictions**:
   - Concrete DAG model `AC0Circuit n` with unbounded fan-in `OR`/`AND` gates, arbitrary skip
     connections, literals/constants, `size`, `depth`, `DepthAtMost`, `eval`, and `restrict`.
   - `parityOn`, `parityOnFlipped`, restriction composition `composeRestriction`, and
     `parity_liftAssign`: restricting `parity n` to `m` free variables yields `parity m` or
     `!parity m`.
   - `parity_flipped_dnf_width_ge`: for `m ≥ 1`, any `w`-DNF computing `parity m` or `!parity m`
     satisfies `m ≤ w`.

2. **Decision Tree Pruning & Clean `t`-DNF Conversion**:
   - `DecisionTree.prune`, `DecisionTree.negate`, `DecisionTree.mapVars`, and `DecisionTree.toDNFOn`.
   - `CollapsedAt C ρ k t`: all gates of `C` at level `≤ k` collapse under `ρ` to depth-`≤ t`
     decision trees.

3. **Single-Layer Depth Collapse (`exists_good_restriction_layer_collapse`)**:
   - Union bound via `SwitchingLemma.switching_lemma_nat` over all gates in layer `k + 1`
     (width `1` at the bottom layer `k = 0`, width `t` for layers `k ≥ 1`), collapsing layer
     `k + 1` to depth-`< t` decision trees while preserving `CollapsedAt` for lower layers.

4. **Iterated Håstad Depth Induction (`hastad_iterated_collapse`)**:
   - Genuine induction on depth composing `k` successive restrictions to leave
     `iteratedStars n t k = n / (32 * (32 * t) ^ (k - 1))` free variables (for `k ≥ 1`) with all
     gates of level `≤ k` collapsed to depth-`≤ t` decision trees.

5. **Headline Quantitative & Asymptotic Lower Bounds**:
   - `hastad_ac0_parity_lower_bound_nat`: for all `d ≥ 2`, `t ≥ 1`, and `(32 * (t + 1))^(d - 1) ≤ n`,
     every depth-`d` `AC0Circuit n` computing `parity n` has `size ≥ 2 ^ t`.
   - `hastad_ac0_parity_lower_bound`: for all `d ≥ 2` and `n ≥ 128 ^ (d - 1)`,
     every depth-`d` `AC0Circuit n` computing `parity n` satisfies
     `(2 : ℝ) ^ ((n : ℝ) ^ (1 / ((d - 1 : ℕ) : ℝ)) / 64) ≤ (C.size : ℝ)`.
   - `parity_not_in_AC0_eventually` and `parity_not_in_AC0`: `parityFamily ∉ AC0`.

6. **Explicit `NC¹` Binary XOR Tree & `AC⁰ ⊊ NC¹`**:
   - `NC1Circuit n` (bounded fan-in `≤ 2` circuits) and complexity class `NC1`.
   - `parityNC1Circuit n`: balanced binary XOR tree computing `parity n` with exact depth
     `Nat.clog 2 n` and linear size `≤ 2 * n + 1`, giving `parity_mem_NC1`.
   - `AC0_subset_NC1`: compiling deduplicated unbounded fan-in gates into balanced binary trees.
   - `AC0_strict_subset_NC1`: unconditional strict separation `AC0 ⊂ NC1`.

*References:*
- J. Håstad, *Almost optimal lower bounds for small depth circuits*, STOC 1986, 6–20.
- M. Furst, J. B. Saxe, and M. Sipser, *Parity, circuits, and the polynomial-time hierarchy*,
  Math. Systems Theory 17 (1984), 13–27.
- A. A. Razborov, *Bounded arithmetic and lower bounds in Boolean complexity*, 1995.
- S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Springer, 2012, Chapter 11.
-/

@[expose] public section

namespace ComplexityTheory.AC0ParityLowerBound

open ComplexityTheory

/-! ## Section 1: Unbounded Fan-In Constant-Depth Circuits and Parity Under Restrictions -/

/-- Boolean gate operation for unbounded fan-in circuits. -/
inductive GateOp where
  | orGate
  | andGate
  deriving DecidableEq, Repr

/-- An input wire to a gate in an `n`-variable circuit with `numGates` gates:
either a Boolean constant, an input literal, or the output of another gate. -/
inductive InputWire (n numGates : ℕ) where
  | const (b : Bool)
  | lit (ℓ : Literal n)
  | gate (g : Fin numGates)
  deriving DecidableEq, Repr

/-- A general unbounded fan-in acyclic Boolean circuit (DAG) on `n` input variables.
Every gate `g` has a positive level `level g ≥ 1`, and every gate input `h` feeding into `g`
has strictly smaller level `level h < level g`. -/
structure AC0Circuit (n : ℕ) where
  numGates : ℕ
  op : Fin numGates → GateOp
  level : Fin numGates → ℕ
  level_pos : ∀ g, 1 ≤ level g
  inputs : Fin numGates → List (InputWire n numGates)
  acyclic : ∀ g w, w ∈ inputs g → match w with
    | .gate h => level h < level g
    | _ => True
  output : InputWire n numGates

namespace AC0Circuit

/-- The size of an `AC0Circuit` is its total number of gates. -/
def size {n : ℕ} (C : AC0Circuit n) : ℕ :=
  C.numGates

/-- A circuit has depth at most `d` if every gate has level `≤ d`. -/
def DepthAtMost {n : ℕ} (C : AC0Circuit n) (d : ℕ) : Prop :=
  ∀ g : Fin C.numGates, C.level g ≤ d

/-- The depth of an `AC0Circuit`: maximum level over all gates (or `0` if there are no gates). -/
def depth {n : ℕ} (C : AC0Circuit n) : ℕ :=
  Finset.univ.sup C.level

lemma depth_le_iff {n : ℕ} (C : AC0Circuit n) (d : ℕ) :
    C.depth ≤ d ↔ C.DepthAtMost d := by
  simp [depth, DepthAtMost, Finset.sup_le_iff]

lemma depthAtMost_mono {n : ℕ} {C : AC0Circuit n} {d₁ d₂ : ℕ}
    (h : C.DepthAtMost d₁) (hle : d₁ ≤ d₂) : C.DepthAtMost d₂ :=
  fun g => le_trans (h g) hle

/-- Evaluate gate `g` of `C` on input `x`, terminating by well-founded recursion on `C.level g`. -/
def evalGate {n : ℕ} (C : AC0Circuit n) (x : Fin n → Bool) (g : Fin C.numGates) : Bool :=
  let vals := (C.inputs g).attach.map fun ⟨w, hw⟩ =>
    match w with
    | .const b => b
    | .lit ℓ => ℓ.eval x
    | .gate h =>
      have _h : C.level h < C.level g := C.acyclic g (.gate h) hw
      C.evalGate x h
  match C.op g with
  | .orGate => vals.any id
  | .andGate => vals.all id
termination_by C.level g

/-- Evaluate an input wire of `C` on input `x`. -/
def evalWire {n : ℕ} (C : AC0Circuit n) (x : Fin n → Bool) :
    InputWire n C.numGates → Bool
  | .const b => b
  | .lit ℓ => ℓ.eval x
  | .gate h => C.evalGate x h

/-- Evaluate the output of circuit `C` on input `x`. -/
def eval {n : ℕ} (C : AC0Circuit n) (x : Fin n → Bool) : Bool :=
  C.evalWire x C.output

/-- Circuit `C` computes Boolean function `f` if `C.eval x = f x` for all `x`. -/
def Computes {n : ℕ} (C : AC0Circuit n) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x, C.eval x = f x

/-- Unfolding equation for `evalGate` in terms of `evalWire`. -/
theorem evalGate_eq {n : ℕ} (C : AC0Circuit n) (x : Fin n → Bool) (g : Fin C.numGates) :
    C.evalGate x g = match C.op g with
      | .orGate => (C.inputs g).any (C.evalWire x)
      | .andGate => (C.inputs g).all (C.evalWire x) := by
  conv_lhs => unfold evalGate
  have hmap :
      ((C.inputs g).attach.map fun ⟨w, hw⟩ =>
        match w with
        | .const b => b
        | .lit ℓ => ℓ.eval x
        | .gate h => C.evalGate x h) =
      (C.inputs g).map (C.evalWire x) := by
    trans ((C.inputs g).attach.map (fun p => C.evalWire x p.1))
    · congr 1
      funext ⟨w, _⟩
      cases w <;> rfl
    · exact List.attach_map_val
  rw [hmap]
  cases C.op g with
  | orGate => simp [List.any_map]
  | andGate => simp [List.all_map]

/-- Apply a restriction `ρ` to an input wire, simplifying fixed literals to constants. -/
def restrictWire {n numGates : ℕ} (ρ : Restriction n) :
    InputWire n numGates → InputWire n numGates
  | .const b => .const b
  | .lit ℓ =>
    match ρ ℓ.var with
    | none => .lit ℓ
    | some b => .const (b == ℓ.pos)
  | .gate h => .gate h

/-- Apply a restriction `ρ` to an `AC0Circuit`, preserving gate count and level structure. -/
def restrict {n : ℕ} (C : AC0Circuit n) (ρ : Restriction n) : AC0Circuit n where
  numGates := C.numGates
  op := C.op
  level := C.level
  level_pos := C.level_pos
  inputs g := (C.inputs g).map (restrictWire ρ)
  acyclic := by
    intro g w hw
    rcases List.mem_map.mp hw with ⟨w', hw', rfl⟩
    cases w' with
    | const _ => trivial
    | lit ℓ =>
      dsimp only [restrictWire]
      cases ρ ℓ.var <;> trivial
    | gate h => exact C.acyclic g (.gate h) hw'
  output := restrictWire ρ C.output

@[simp]
lemma size_restrict {n : ℕ} (C : AC0Circuit n) (ρ : Restriction n) :
    (C.restrict ρ).size = C.size := rfl

lemma depthAtMost_restrict {n : ℕ} {C : AC0Circuit n} {d : ℕ} (h : C.DepthAtMost d)
    (ρ : Restriction n) : (C.restrict ρ).DepthAtMost d := h

lemma evalGate_restrict {n : ℕ} (C : AC0Circuit n) (ρ : Restriction n) (x : Fin n → Bool) :
    ∀ g : Fin C.numGates, (C.restrict ρ).evalGate x g = C.evalGate (ρ.extend x) g := by
  intro g
  suffices h : ∀ k (g : Fin C.numGates), C.level g ≤ k →
      (C.restrict ρ).evalGate x g = C.evalGate (ρ.extend x) g from
    h (C.level g) g le_rfl
  intro k
  induction k with
  | zero =>
    intro g hg
    have := C.level_pos g
    omega
  | succ k ih =>
    intro g hg
    rw [evalGate_eq (C.restrict ρ) x g, evalGate_eq C (ρ.extend x) g]
    let f : InputWire n C.numGates → Bool := fun w => (C.restrict ρ).evalWire x w
    have hwire : ∀ w ∈ C.inputs g, f (restrictWire ρ w) = C.evalWire (ρ.extend x) w := by
      intro w hw
      cases w with
      | const b => rfl
      | lit ℓ =>
        dsimp only [f, restrictWire]
        cases hρ : ρ ℓ.var with
        | none => simp [evalWire, Literal.eval, Restriction.extend, hρ]
        | some b => simp [evalWire, Literal.eval, Restriction.extend, hρ]
      | gate h =>
        have hlt : C.level h < C.level g := C.acyclic g (.gate h) hw
        exact ih h (by omega)
    have hchange :
        (match (C.restrict ρ).op g with
          | .orGate => ((C.restrict ρ).inputs g).any ((C.restrict ρ).evalWire x)
          | .andGate => ((C.restrict ρ).inputs g).all ((C.restrict ρ).evalWire x)) =
        (match C.op g with
          | .orGate => ((C.inputs g).map (restrictWire ρ)).any f
          | .andGate => ((C.inputs g).map (restrictWire ρ)).all f) := rfl
    refine hchange.trans ?_
    cases C.op g with
    | orGate =>
      rw [List.any_map]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, Function.comp_def]
      exact exists_congr fun w => and_congr_right fun hw => by rw [hwire w hw]
    | andGate =>
      rw [List.all_map]
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, Function.comp_def]
      exact forall_congr' fun w => imp_congr_right fun hw => by rw [hwire w hw]

theorem eval_restrict {n : ℕ} (C : AC0Circuit n) (ρ : Restriction n) (x : Fin n → Bool) :
    (C.restrict ρ).eval x = C.eval (ρ.extend x) := by
  simp only [eval]
  change (C.restrict ρ).evalWire x (restrictWire ρ C.output) = C.evalWire (ρ.extend x) C.output
  cases C.output with
  | const b => rfl
  | lit ℓ =>
    dsimp only [restrictWire]
    cases hρ : ρ ℓ.var with
    | none => simp [evalWire, Literal.eval, Restriction.extend, hρ]
    | some b => simp [evalWire, Literal.eval, Restriction.extend, hρ]
  | gate g => exact evalGate_restrict C ρ x g

end AC0Circuit

/-! ### Parity on a Subset and Under Restrictions -/

/-- Parity of the coordinates in a subset `S ⊆ Fin n`. -/
def parityOn {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : Bool :=
  (S.filter (fun i => x i = true)).card % 2 == 1

/-- Parity of `S` optionally flipped by a Boolean constant `b`: `xor b (parityOn S x)`. -/
def parityOnFlipped {n : ℕ} (S : Finset (Fin n)) (b : Bool) (x : Fin n → Bool) : Bool :=
  xor b (parityOn S x)

@[simp]
lemma parityOn_univ {n : ℕ} (x : Fin n → Bool) :
    parityOn Finset.univ x = parity n x := rfl

lemma parityOn_empty {n : ℕ} (x : Fin n → Bool) :
    parityOn (∅ : Finset (Fin n)) x = false := by
  simp [parityOn]

lemma parityOn_singleton {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    parityOn {i} x = x i := by
  cases hx : x i <;> simp [parityOn, Finset.filter_singleton, hx]

lemma parityOn_union_disjoint {n : ℕ} {S₁ S₂ : Finset (Fin n)} (hdisj : Disjoint S₁ S₂)
    (x : Fin n → Bool) :
    parityOn (S₁ ∪ S₂) x = xor (parityOn S₁ x) (parityOn S₂ x) := by
  simp only [parityOn, Finset.filter_union]
  have hdisj' : Disjoint (S₁.filter (fun i => x i = true)) (S₂.filter (fun i => x i = true)) :=
    Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj
  rw [Finset.card_union_of_disjoint hdisj']
  set a := (S₁.filter (fun i => x i = true)).card
  set b := (S₂.filter (fun i => x i = true)).card
  have ha := Nat.mod_two_eq_zero_or_one a
  have hb := Nat.mod_two_eq_zero_or_one b
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    simp [Nat.add_mod, ha, hb]

/-- The set of coordinates fixed to `true` by a restriction `ρ`. -/
def fixedTrue {n : ℕ} (ρ : Restriction n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => ρ i = some true)

/-- The parity of the number of coordinates fixed to `true` by `ρ`. -/
def fixedParity {n : ℕ} (ρ : Restriction n) : Bool :=
  (fixedTrue ρ).card % 2 == 1

/-- Restricting `parity n` by any restriction `ρ` yields `parityOn ρ.stars` or its negation. -/
theorem parity_extend_eq_parityOnFlipped {n : ℕ} (ρ : Restriction n) (x : Fin n → Bool) :
    parity n (ρ.extend x) = parityOnFlipped ρ.stars (fixedParity ρ) x := by
  simp only [parity, parityOnFlipped, parityOn, fixedParity, fixedTrue]
  have hsplit :
      Finset.univ.filter (fun i => ρ.extend x i = true) =
        Finset.univ.filter (fun i => ρ i = some true) ∪
          ρ.stars.filter (fun i => x i = true) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Restriction.mem_stars_iff]
    cases hρ : ρ i with
    | none => simp [Restriction.extend, hρ]
    | some b => cases b <;> simp [Restriction.extend, hρ]
  have hdisj : Disjoint (Finset.univ.filter (fun i => ρ i = some true))
      (ρ.stars.filter (fun i => x i = true)) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    have h1' : ρ i = some true := (Finset.mem_filter.mp h1).2
    have h2' : ρ i = none := Restriction.mem_stars_iff.mp (Finset.mem_filter.mp h2).1
    rw [h1'] at h2'
    cases h2'
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  set a := (Finset.univ.filter (fun i => ρ i = some true)).card
  set b := (ρ.stars.filter (fun i => x i = true)).card
  have ha := Nat.mod_two_eq_zero_or_one a
  have hb := Nat.mod_two_eq_zero_or_one b
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    simp [Nat.add_mod, ha, hb]

/-! ### Re-indexing Free Variables and Composing Restrictions -/

/-- The trivial empty restriction leaving all `n` variables free. -/
def idRestriction (n : ℕ) : Restriction n :=
  fun _ => none

@[simp]
lemma idRestriction_stars (n : ℕ) : (idRestriction n).stars = Finset.univ := by
  ext i
  simp [idRestriction]

@[simp]
lemma idRestriction_starCount (n : ℕ) : (idRestriction n).starCount = n := by
  simp [Restriction.starCount]

@[simp]
lemma idRestriction_extend {n : ℕ} (x : Fin n → Bool) :
    (idRestriction n).extend x = x := by
  funext i
  simp [Restriction.extend, idRestriction]

/-- Lift an assignment `y : Fin m → Bool` on the `m` free variables of `ρ` (indexed by
`e : Fin m ≃ ρ.stars`) to a total assignment on `Fin n`, matching `ρ` on fixed variables. -/
def liftAssign {n m : ℕ} (ρ : Restriction n) (e : Fin m ≃ ρ.stars)
    (y : Fin m → Bool) : Fin n → Bool :=
  fun i => if h : i ∈ ρ.stars then y (e.symm ⟨i, h⟩) else (ρ i).getD false

lemma liftAssign_star {n m : ℕ} (ρ : Restriction n) (e : Fin m ≃ ρ.stars)
    (y : Fin m → Bool) (j : Fin m) :
    liftAssign ρ e y (e j).val = y j := by
  simp [liftAssign, (e j).property]

lemma extend_liftAssign {n m : ℕ} (ρ : Restriction n) (e : Fin m ≃ ρ.stars)
    (y : Fin m → Bool) :
    ρ.extend (liftAssign ρ e y) = liftAssign ρ e y := by
  funext i
  by_cases h : i ∈ ρ.stars
  · have hnone : ρ i = none := Restriction.mem_stars_iff.mp h
    simp [Restriction.extend, liftAssign, h, hnone]
  · cases hρ : ρ i with
    | none => exact absurd (Restriction.mem_stars_iff.mpr hρ) h
    | some b => simp [Restriction.extend, liftAssign, h, hρ]

lemma extend_eq_liftAssign {n m : ℕ} (ρ : Restriction n) (e : Fin m ≃ ρ.stars)
    (x : Fin n → Bool) :
    ρ.extend x = liftAssign ρ e (fun j => x (e j).val) := by
  funext i
  by_cases h : i ∈ ρ.stars
  · have hnone : ρ i = none := Restriction.mem_stars_iff.mp h
    simp [Restriction.extend, liftAssign, h, hnone]
  · cases hρ : ρ i with
    | none => exact absurd (Restriction.mem_stars_iff.mpr hρ) h
    | some b => simp [Restriction.extend, liftAssign, h, hρ]

lemma extend_of_extends {n : ℕ} {ρ' ρ : Restriction n} (hext : ρ'.Extends ρ)
    (x : Fin n → Bool) :
    ρ.extend (ρ'.extend x) = ρ'.extend x := by
  funext i
  cases hρ : ρ i with
  | none => simp [Restriction.extend, hρ]
  | some b =>
    have hρ' := hext i b hρ
    simp [Restriction.extend, hρ, hρ']

/-- Compose a restriction `ρ : Restriction n` with a restriction `σ : Restriction m` on the `m`
free variables of `ρ` (indexed by `e : Fin m ≃ ρ.stars`). -/
def composeRestriction {n m : ℕ} (ρ : Restriction n) (e : Fin m ≃ ρ.stars)
    (σ : Restriction m) : Restriction n :=
  fun i => if h : i ∈ ρ.stars then σ (e.symm ⟨i, h⟩) else ρ i

lemma composeRestriction_extends {n m : ℕ} (ρ : Restriction n) (e : Fin m ≃ ρ.stars)
    (σ : Restriction m) : (composeRestriction ρ e σ).Extends ρ := by
  intro i b hi
  have hnot : i ∉ ρ.stars := by
    rw [Restriction.mem_stars_iff, hi]
    simp
  simp [composeRestriction, hnot, hi]

lemma composeRestriction_stars {n m : ℕ} (ρ : Restriction n) (e : Fin m ≃ ρ.stars)
    (σ : Restriction m) :
    (composeRestriction ρ e σ).stars = σ.stars.image (fun j => (e j).val) := by
  ext i
  simp only [Restriction.mem_stars_iff, Finset.mem_image]
  constructor
  · intro hi
    by_cases hstar : i ∈ ρ.stars
    · simp only [composeRestriction, hstar, ↓reduceDIte] at hi
      exact ⟨e.symm ⟨i, hstar⟩, hi, by simp⟩
    · simp only [composeRestriction, hstar, ↓reduceDIte] at hi
      exact absurd (Restriction.mem_stars_iff.mpr hi) hstar
  · rintro ⟨j, hj, rfl⟩
    simp [composeRestriction, (e j).property, hj]

lemma composeRestriction_starCount {n m : ℕ} (ρ : Restriction n) (e : Fin m ≃ ρ.stars)
    (σ : Restriction m) :
    (composeRestriction ρ e σ).starCount = σ.starCount := by
  rw [Restriction.starCount, composeRestriction_stars, Finset.card_image_of_injective]
  · rfl
  · intro j₁ j₂ h
    exact e.injective (Subtype.ext h)

lemma composeRestriction_extend_eq_liftAssign {n m : ℕ} (ρ : Restriction n) (e : Fin m ≃ ρ.stars)
    (σ : Restriction m) (x : Fin n → Bool) :
    (composeRestriction ρ e σ).extend x =
      liftAssign ρ e (σ.extend (fun j => x (e j).val)) := by
  funext i
  by_cases h : i ∈ ρ.stars
  · simp [Restriction.extend, composeRestriction, liftAssign, h]
  · cases hρ : ρ i with
    | none => exact absurd (Restriction.mem_stars_iff.mpr hρ) h
    | some b => simp [Restriction.extend, composeRestriction, liftAssign, h, hρ]

/-- Under `liftAssign ρ e`, `parity n` restricts to `parity m` or `!parity m` on the `m` free
variables. -/
theorem parity_liftAssign {n m : ℕ} (ρ : Restriction n) (e : Fin m ≃ ρ.stars)
    (y : Fin m → Bool) :
    parity n (liftAssign ρ e y) = xor (fixedParity ρ) (parity m y) := by
  rw [← extend_liftAssign ρ e y, parity_extend_eq_parityOnFlipped]
  simp only [parityOnFlipped]
  congr 1
  simp only [parityOn, parity]
  congr 2
  refine Finset.card_bij (fun i hi => e.symm ⟨i, (Finset.mem_filter.mp hi).1⟩) ?_ ?_ ?_
  · intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hstar, hval⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa [liftAssign, hstar] using hval
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 := (Finset.mem_filter.mp hi₁).1
    have h2 := (Finset.mem_filter.mp hi₂).1
    have hsub := e.symm.injective heq
    exact congrArg Subtype.val hsub
  · intro j hj
    have hyj : y j = true := (Finset.mem_filter.mp hj).2
    refine ⟨(e j).val, ?_, by simp⟩
    rw [Finset.mem_filter]
    exact ⟨(e j).property, by simpa [liftAssign_star] using hyj⟩

/-! ### Width Lower Bound for DNFs Computing Parity or Negated Parity -/

/-- For `m ≥ 1`, any `w`-DNF computing `parity m` or `!parity m` must have width `w ≥ m`. -/
theorem parity_flipped_dnf_width_ge {m : ℕ} (hm : 1 ≤ m) {b : Bool} {F : DNF m}
    (hF : ∀ x, F.eval x = xor b (parity m x)) {w : ℕ} (hw : F.IsWidth w) :
    m ≤ w := by
  have hsatF : ∃ x : Fin m → Bool, F.eval x = true := by
    cases b with
    | false =>
      let i0 : Fin m := ⟨0, hm⟩
      refine ⟨fun i => i == i0, ?_⟩
      rw [hF]
      have hfilt : Finset.univ.filter (fun i : Fin m => i = i0) = {i0} := by
        ext i
        simp
      simp [parity, hfilt]
    | true =>
      refine ⟨fun _ => false, ?_⟩
      rw [hF]
      simp [parity]
  rcases hsatF with ⟨x, hx⟩
  rcases List.any_eq_true.mp hx with ⟨T, hT, hxT⟩
  have hmem : ∀ i : Fin m, i ∈ T.map Literal.var := by
    intro i
    by_contra hnot
    let x' := Function.update x i (!x i)
    have hTeq : T.eval x' = T.eval x := by
      have haux : ∀ L : Term m, i ∉ L.map Literal.var → L.eval x' = L.eval x := by
        intro L hL
        induction L with
        | nil => rfl
        | cons ℓ rest ih =>
          simp only [List.map_cons, List.mem_cons, not_or] at hL
          have hℓ : ℓ.eval x' = ℓ.eval x := by
            simp [Literal.eval, x', Ne.symm hL.1]
          simp only [Term.eval, List.all_cons, hℓ]
          congr 1
          exact ih hL.2
      exact haux T hnot
    have hFx' : F.eval x' = true := List.any_eq_true.mpr ⟨T, hT, by rw [hTeq, hxT]⟩
    have h1 : xor b (parity m x) = true := (hF x).symm.trans hx
    have h2 : xor b (parity m x') = true := (hF x').symm.trans hFx'
    rw [parity_flip_coord] at h2
    cases b <;> cases hpx : parity m x <;> simp [hpx] at h1 h2
  have hsub : (Finset.univ : Finset (Fin m)) ⊆ (T.map Literal.var).toFinset := by
    intro i _
    exact List.mem_toFinset.mpr (hmem i)
  calc
    m = (Finset.univ : Finset (Fin m)).card := by simp
    _ ≤ (T.map Literal.var).toFinset.card := Finset.card_le_card hsub
    _ ≤ (T.map Literal.var).length := List.toFinset_card_le _
    _ = T.length := List.length_map _
    _ ≤ w := (hw T hT).1

/-! ## Section 2: Decision Tree Operations, Clean `t`-DNF Conversion, and Collapse Invariant -/

/-- Negate all leaf outputs of a decision tree. -/
def dtNegate {n : ℕ} : DecisionTree n → DecisionTree n
  | .leaf b => .leaf (!b)
  | .branch v t0 t1 => .branch v (dtNegate t0) (dtNegate t1)

@[simp]
lemma dtNegate_depth {n : ℕ} : ∀ T : DecisionTree n, (dtNegate T).depth = T.depth
  | .leaf _ => rfl
  | .branch _ t0 t1 => by simp [dtNegate, DecisionTree.depth, dtNegate_depth t0, dtNegate_depth t1]

@[simp]
lemma dtNegate_eval {n : ℕ} : ∀ (T : DecisionTree n) (x : Fin n → Bool),
    (dtNegate T).eval x = !T.eval x
  | .leaf _, _ => rfl
  | .branch v t0 t1, x => by
    simp only [dtNegate, DecisionTree.eval]
    cases x v <;> simp [dtNegate_eval]

/-- Rename variables of a decision tree along `f : Fin m → Fin n`. -/
def dtMapVars {m n : ℕ} (f : Fin m → Fin n) : DecisionTree m → DecisionTree n
  | .leaf b => .leaf b
  | .branch j t0 t1 => .branch (f j) (dtMapVars f t0) (dtMapVars f t1)

@[simp]
lemma dtMapVars_depth {m n : ℕ} (f : Fin m → Fin n) :
    ∀ T : DecisionTree m, (dtMapVars f T).depth = T.depth
  | .leaf _ => rfl
  | .branch _ t0 t1 => by
    simp [dtMapVars, DecisionTree.depth, dtMapVars_depth f t0, dtMapVars_depth f t1]

@[simp]
lemma dtMapVars_eval {m n : ℕ} (f : Fin m → Fin n) :
    ∀ (T : DecisionTree m) (x : Fin n → Bool),
      (dtMapVars f T).eval x = T.eval (fun j => x (f j))
  | .leaf _, _ => rfl
  | .branch j t0 t1, x => by
    simp only [dtMapVars, DecisionTree.eval]
    by_cases h : x (f j) = true <;> simp [h, dtMapVars_eval]

/-- Prune a decision tree under a restriction `ρ`, bypassing variables fixed by `ρ` and
eliminating repeated variable queries along every root-to-leaf path. -/
def dtPrune {n : ℕ} : DecisionTree n → Restriction n → DecisionTree n
  | .leaf b, _ => .leaf b
  | .branch v t0 t1, ρ =>
    match ρ v with
    | some false => dtPrune t0 ρ
    | some true => dtPrune t1 ρ
    | none => .branch v (dtPrune t0 (ρ.set v false)) (dtPrune t1 (ρ.set v true))

lemma dtPrune_depth_le {n : ℕ} :
    ∀ (T : DecisionTree n) (ρ : Restriction n), (dtPrune T ρ).depth ≤ T.depth
  | .leaf _, _ => le_rfl
  | .branch v t0 t1, ρ => by
    simp only [dtPrune]
    cases hρ : ρ v with
    | some b =>
      cases b with
      | false =>
        have ih := dtPrune_depth_le t0 ρ
        simp only [DecisionTree.depth]
        omega
      | true =>
        have ih := dtPrune_depth_le t1 ρ
        simp only [DecisionTree.depth]
        omega
    | none =>
      have ih0 := dtPrune_depth_le t0 (ρ.set v false)
      have ih1 := dtPrune_depth_le t1 (ρ.set v true)
      simp only [DecisionTree.depth]
      omega

lemma dtPrune_eval {n : ℕ} :
    ∀ (T : DecisionTree n) (ρ : Restriction n) (x : Fin n → Bool),
      (dtPrune T ρ).eval x = T.eval (ρ.extend x)
  | .leaf _, _, _ => rfl
  | .branch v t0 t1, ρ, x => by
    simp only [dtPrune]
    cases hρ : ρ v with
    | some b =>
      cases b with
      | false =>
        rw [dtPrune_eval t0 ρ x]
        simp [DecisionTree.eval, Restriction.extend, hρ]
      | true =>
        rw [dtPrune_eval t1 ρ x]
        simp [DecisionTree.eval, Restriction.extend, hρ]
    | none =>
      simp only [DecisionTree.eval, Restriction.extend, hρ, Option.getD_none]
      cases hx : x v with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [dtPrune_eval t0 (ρ.set v false) x, Restriction.extend_set_eq_of_eq hρ hx]
      | true =>
        simp only [↓reduceIte]
        rw [dtPrune_eval t1 (ρ.set v true) x, Restriction.extend_set_eq_of_eq hρ hx]

/-- Predicate asserting that every branch variable in `T` is unset under `ρ` and never repeated
along any root-to-leaf path. -/
def DTNoDupUnder {n : ℕ} : Restriction n → DecisionTree n → Prop
  | _, .leaf _ => True
  | ρ, .branch v t0 t1 =>
    ρ v = none ∧ DTNoDupUnder (ρ.set v false) t0 ∧ DTNoDupUnder (ρ.set v true) t1

lemma dtPrune_noDupUnder {n : ℕ} :
    ∀ (T : DecisionTree n) (ρ : Restriction n), DTNoDupUnder ρ (dtPrune T ρ)
  | .leaf _, _ => trivial
  | .branch v t0 t1, ρ => by
    simp only [dtPrune]
    cases hρ : ρ v with
    | some b =>
      cases b with
      | false => exact dtPrune_noDupUnder t0 ρ
      | true => exact dtPrune_noDupUnder t1 ρ
    | none =>
      exact ⟨hρ, dtPrune_noDupUnder t0 (ρ.set v false), dtPrune_noDupUnder t1 (ρ.set v true)⟩

/-- Convert a pruned decision tree `T` (with `DTNoDupUnder ρ T`, where `ρ.Extends ρ₀`) into a
clean DNF on `Fin m` via `e : Fin m ≃ ρ₀.stars`. -/
def dtToDNFOn {n m : ℕ} (ρ₀ : Restriction n) (e : Fin m ≃ ρ₀.stars) :
    (ρ : Restriction n) → ρ.Extends ρ₀ → (T : DecisionTree n) → DTNoDupUnder ρ T → DNF m
  | _, _, .leaf false, _ => []
  | _, _, .leaf true, _ => [[]]
  | ρ, hext, .branch v t0 t1, ⟨hv, h0, h1⟩ =>
    have hv₀ : v ∈ ρ₀.stars := by
      rw [Restriction.mem_stars_iff]
      cases h : ρ₀ v with
      | none => rfl
      | some b =>
        have h' := hext v b h
        rw [hv] at h'
        cases h'
    let j : Fin m := e.symm ⟨v, hv₀⟩
    let d0 := dtToDNFOn ρ₀ e (ρ.set v false)
      ((Restriction.set_extends_of_none hv false).trans hext) t0 h0
    let d1 := dtToDNFOn ρ₀ e (ρ.set v true)
      ((Restriction.set_extends_of_none hv true).trans hext) t1 h1
    d0.map (⟨j, false⟩ :: ·) ++ d1.map (⟨j, true⟩ :: ·)

/-- Every term produced by `dtToDNFOn` has length `≤ T.depth`, no duplicate variables, and only
queries variables unset under `ρ`. -/
lemma dtToDNFOn_spec {n m : ℕ} (ρ₀ : Restriction n) (e : Fin m ≃ ρ₀.stars) :
    ∀ (ρ : Restriction n) (hext : ρ.Extends ρ₀) (T : DecisionTree n) (hnd : DTNoDupUnder ρ T)
      (C : Term m), C ∈ dtToDNFOn ρ₀ e ρ hext T hnd →
        C.length ≤ T.depth ∧ C.NodupVars ∧ ∀ ℓ ∈ C, ρ (e ℓ.var).val = none
  | _, _, .leaf false, _, _, hC => by simp [dtToDNFOn] at hC
  | _, _, .leaf true, _, C, hC => by
    simp only [dtToDNFOn, List.mem_singleton] at hC
    subst hC
    exact ⟨le_rfl, by simp [Term.NodupVars], by simp⟩
  | ρ, hext, .branch v t0 t1, ⟨hv, h0, h1⟩, C, hC => by
    have hv₀ : v ∈ ρ₀.stars := by
      rw [Restriction.mem_stars_iff]
      cases h : ρ₀ v with
      | none => rfl
      | some b =>
        have h' := hext v b h
        rw [hv] at h'
        cases h'
    simp only [dtToDNFOn, List.mem_append, List.mem_map] at hC
    rcases hC with ⟨C', hC', rfl⟩ | ⟨C', hC', rfl⟩
    · have ih := dtToDNFOn_spec ρ₀ e (ρ.set v false)
        ((Restriction.set_extends_of_none hv false).trans hext) t0 h0 C' hC'
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.length_cons, DecisionTree.depth]
        omega
      · simp only [Term.NodupVars, List.map_cons, List.nodup_cons]
        refine ⟨?_, ih.2.1⟩
        intro hmem
        rcases List.mem_map.mp hmem with ⟨ℓ, hℓ, hvar⟩
        have hnone := ih.2.2 ℓ hℓ
        have heval : (e ℓ.var).val = v := by
          rw [hvar]
          simp
        rw [heval, Restriction.set_same] at hnone
        cases hnone
      · intro ℓ hℓ
        rcases List.mem_cons.mp hℓ with rfl | hℓ'
        · simpa using hv
        · have hnone := ih.2.2 ℓ hℓ'
          by_cases heq : (e ℓ.var).val = v
          · rw [heq, Restriction.set_same] at hnone
            cases hnone
          · rwa [Restriction.set_of_ne ρ heq false] at hnone
    · have ih := dtToDNFOn_spec ρ₀ e (ρ.set v true)
        ((Restriction.set_extends_of_none hv true).trans hext) t1 h1 C' hC'
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.length_cons, DecisionTree.depth]
        omega
      · simp only [Term.NodupVars, List.map_cons, List.nodup_cons]
        refine ⟨?_, ih.2.1⟩
        intro hmem
        rcases List.mem_map.mp hmem with ⟨ℓ, hℓ, hvar⟩
        have hnone := ih.2.2 ℓ hℓ
        have heval : (e ℓ.var).val = v := by
          rw [hvar]
          simp
        rw [heval, Restriction.set_same] at hnone
        cases hnone
      · intro ℓ hℓ
        rcases List.mem_cons.mp hℓ with rfl | hℓ'
        · simpa using hv
        · have hnone := ih.2.2 ℓ hℓ'
          by_cases heq : (e ℓ.var).val = v
          · rw [heq, Restriction.set_same] at hnone
            cases hnone
          · rwa [Restriction.set_of_ne ρ heq true] at hnone

lemma dnf_eval_append {m : ℕ} (F₁ F₂ : DNF m) (y : Fin m → Bool) :
    (F₁ ++ F₂).eval y = (F₁.eval y || F₂.eval y) := by
  simp [DNF.eval, List.any_append]

lemma dnf_isWidth_append {m w : ℕ} {F₁ F₂ : DNF m} (h₁ : F₁.IsWidth w) (h₂ : F₂.IsWidth w) :
    (F₁ ++ F₂).IsWidth w := by
  intro T hT
  rcases List.mem_append.mp hT with h | h
  · exact h₁ T h
  · exact h₂ T h

lemma dnf_eval_map_cons {m : ℕ} (F : DNF m) (ℓ : Literal m) (y : Fin m → Bool) :
    DNF.eval (F.map (ℓ :: ·)) y = (ℓ.eval y && F.eval y) := by
  induction F with
  | nil => simp [DNF.eval]
  | cons T rest ih =>
    simp only [List.map_cons, DNF.eval, List.any_cons, Term.eval, List.all_cons] at ih ⊢
    cases hℓ : ℓ.eval y <;> simp [hℓ, ih]

lemma dtToDNFOn_eval_aux {n m : ℕ} (ρ₀ : Restriction n) (e : Fin m ≃ ρ₀.stars) :
    ∀ (ρ : Restriction n) (hext : ρ.Extends ρ₀) (T : DecisionTree n) (hnd : DTNoDupUnder ρ T)
      (x : Fin n → Bool) (y : Fin m → Bool),
      (∀ i b, ρ i = some b → x i = b) →
      (∀ j, y j = x (e j).val) →
      (dtToDNFOn ρ₀ e ρ hext T hnd).eval y = T.eval x
  | _, _, .leaf false, _, _, _, _, _ => by simp [dtToDNFOn, DNF.eval, DecisionTree.eval]
  | _, _, .leaf true, _, _, _, _, _ => by simp [dtToDNFOn, DNF.eval, Term.eval, DecisionTree.eval]
  | ρ, hext, .branch v t0 t1, ⟨hv, h0, h1⟩, x, y, hagree, hy => by
    have hv₀ : v ∈ ρ₀.stars := by
      rw [Restriction.mem_stars_iff]
      cases h : ρ₀ v with
      | none => rfl
      | some b =>
        have h' := hext v b h
        rw [hv] at h'
        cases h'
    let j : Fin m := e.symm ⟨v, hv₀⟩
    have hyj : y (e.symm ⟨v, hv₀⟩) = x v := by
      simpa [j] using hy j
    simp only [dtToDNFOn, dnf_eval_append, dnf_eval_map_cons, Literal.eval, DecisionTree.eval]
    cases hxv : x v with
    | false =>
      have hagree0 : ∀ i b, (ρ.set v false) i = some b → x i = b := by
        intro i b hi
        by_cases hiv : i = v
        · subst hiv
          rw [Restriction.set_same] at hi
          cases hi
          exact hxv
        · rw [Restriction.set_of_ne ρ hiv false] at hi
          exact hagree i b hi
      have ih0 := dtToDNFOn_eval_aux ρ₀ e (ρ.set v false)
        ((Restriction.set_extends_of_none hv false).trans hext) t0 h0 x y hagree0 hy
      simp [hyj, hxv, ih0]
    | true =>
      have hagree1 : ∀ i b, (ρ.set v true) i = some b → x i = b := by
        intro i b hi
        by_cases hiv : i = v
        · subst hiv
          rw [Restriction.set_same] at hi
          cases hi
          exact hxv
        · rw [Restriction.set_of_ne ρ hiv true] at hi
          exact hagree i b hi
      have ih1 := dtToDNFOn_eval_aux ρ₀ e (ρ.set v true)
        ((Restriction.set_extends_of_none hv true).trans hext) t1 h1 x y hagree1 hy
      simp [hyj, hxv, ih1]

/-- Any decision tree `T : DecisionTree n` of depth `≤ t` yields a clean `t`-DNF on `Fin m`
computing `y ↦ T.eval (liftAssign ρ e y)`. -/
lemma exists_dnf_of_decisionTree {n m t : ℕ} (ρ : Restriction n) (e : Fin m ≃ ρ.stars)
    (T : DecisionTree n) (hdepth : T.depth ≤ t) :
    ∃ F : DNF m, F.IsWidth t ∧ ∀ y, F.eval y = T.eval (liftAssign ρ e y) := by
  let T' := dtPrune T ρ
  have hnd : DTNoDupUnder ρ T' := dtPrune_noDupUnder T ρ
  refine ⟨dtToDNFOn ρ e ρ (Restriction.Extends.refl ρ) T' hnd, ?_, ?_⟩
  · intro C hC
    have hspec := dtToDNFOn_spec ρ e ρ (Restriction.Extends.refl ρ) T' hnd C hC
    exact ⟨le_trans hspec.1 (le_trans (dtPrune_depth_le T ρ) hdepth), hspec.2.1⟩
  · intro y
    have hagree : ∀ i b, ρ i = some b → liftAssign ρ e y i = b := by
      intro i b hi
      have hnot : i ∉ ρ.stars := by rw [Restriction.mem_stars_iff, hi]; simp
      simp [liftAssign, hnot, hi]
    have hy : ∀ j, y j = liftAssign ρ e y (e j).val := fun j => (liftAssign_star ρ e y j).symm
    rw [dtToDNFOn_eval_aux ρ e ρ (Restriction.Extends.refl ρ) T' hnd
      (liftAssign ρ e y) y hagree hy, dtPrune_eval, extend_liftAssign]

/-! ### Layer-Collapse Invariant -/

/-- `CollapsedAt C ρ k t` asserts that under restriction `ρ`, every gate `g` of `C` at level
`≤ k` is computed by a decision tree of depth `≤ t`. -/
def CollapsedAt {n : ℕ} (C : AC0Circuit n) (ρ : Restriction n) (k t : ℕ) : Prop :=
  ∀ g : Fin C.numGates, C.level g ≤ k →
    ∃ T : DecisionTree n, T.depth ≤ t ∧ ∀ x, T.eval x = C.evalGate (ρ.extend x) g

/-- Base case (`k = 0`): vacuously satisfied since every gate has `level g ≥ 1`. -/
lemma collapsedAt_zero {n : ℕ} (C : AC0Circuit n) (ρ : Restriction n) (t : ℕ) :
    CollapsedAt C ρ 0 t := by
  intro g hg
  have := C.level_pos g
  omega

/-- Extending a restriction preserves `CollapsedAt` (via decision tree pruning). -/
lemma collapsedAt_of_extends {n : ℕ} {C : AC0Circuit n} {ρ ρ' : Restriction n} {k t : ℕ}
    (hcol : CollapsedAt C ρ k t) (hext : ρ'.Extends ρ) :
    CollapsedAt C ρ' k t := by
  intro g hg
  rcases hcol g hg with ⟨T, hdepth, heval⟩
  refine ⟨dtPrune T ρ', le_trans (dtPrune_depth_le T ρ') hdepth, ?_⟩
  intro x
  rw [dtPrune_eval, heval, extend_of_extends hext]

/-- Width bound for converting a single input wire into a clean DNF on `Fin m` (possibly negated). -/
private lemma wire_to_dnf {n m k t w : ℕ} {C : AC0Circuit n} {ρ : Restriction n}
    (e : Fin m ≃ ρ.stars) (hcol : CollapsedAt C ρ k t)
    (hw1 : 1 ≤ w) (hwt : k = 0 ∨ t ≤ w) (neg : Bool)
    (wire : InputWire n C.numGates)
    (hlevel : match wire with | .gate h => C.level h ≤ k | _ => True) :
    ∃ F : DNF m, F.IsWidth w ∧
      ∀ y, F.eval y = xor neg (C.evalWire (liftAssign ρ e y) wire) := by
  cases wire with
  | const b =>
    cases h : xor neg b with
    | false =>
      exact ⟨[], (by intro T hT; cases hT), fun y => by simp [DNF.eval, AC0Circuit.evalWire, h]⟩
    | true =>
      refine ⟨[[]], ?_, fun y => by simp [DNF.eval, Term.eval, AC0Circuit.evalWire, h]⟩
      intro T hT
      simp only [List.mem_singleton] at hT
      subst hT
      exact ⟨Nat.zero_le w, by simp [Term.NodupVars]⟩
  | lit ℓ =>
    let pos' : Bool := if neg then !ℓ.pos else ℓ.pos
    have hxor : ∀ b : Bool, (b == pos') = xor neg (b == ℓ.pos) := by
      intro b
      dsimp only [pos']
      cases neg <;> cases b <;> cases ℓ.pos <;> rfl
    by_cases hstar : ℓ.var ∈ ρ.stars
    · let j : Fin m := e.symm ⟨ℓ.var, hstar⟩
      refine ⟨[[⟨j, pos'⟩]], ?_, ?_⟩
      · intro T hT
        simp only [List.mem_singleton] at hT
        subst hT
        exact ⟨by simpa using hw1, by simp [Term.NodupVars]⟩
      · intro y
        simp only [DNF.eval, Term.eval, Literal.eval, List.any_cons, List.any_nil, Bool.or_false,
          List.all_cons, List.all_nil, Bool.and_true, AC0Circuit.evalWire]
        rw [hxor]
        simp [liftAssign, hstar, j]
    · let val : Bool := (ρ ℓ.var).getD false
      cases h : xor neg (val == ℓ.pos) with
      | false =>
        exact ⟨[], (by intro T hT; cases hT), fun y => by
          simp [DNF.eval, AC0Circuit.evalWire, Literal.eval, liftAssign, hstar, val, h]⟩
      | true =>
        refine ⟨[[]], ?_, fun y => by
          simp [DNF.eval, Term.eval, AC0Circuit.evalWire, Literal.eval, liftAssign, hstar, val, h]⟩
        intro T hT
        simp only [List.mem_singleton] at hT
        subst hT
        exact ⟨Nat.zero_le w, by simp [Term.NodupVars]⟩
  | gate h =>
    have hk_ne : k ≠ 0 := by
      have hpos := C.level_pos h
      omega
    have htw : t ≤ w := hwt.resolve_left hk_ne
    rcases hcol h hlevel with ⟨T, hdepth, heval⟩
    let T' : DecisionTree n := if neg then dtNegate T else T
    have hdepth' : T'.depth ≤ w := by
      cases neg with
      | false => exact le_trans hdepth htw
      | true => simpa [T'] using le_trans hdepth htw
    rcases exists_dnf_of_decisionTree ρ e T' hdepth' with ⟨F, hFw, hFeval⟩
    refine ⟨F, hFw, ?_⟩
    intro y
    rw [hFeval]
    have hev : T.eval (liftAssign ρ e y) = C.evalGate (liftAssign ρ e y) h := by
      rw [heval, extend_liftAssign]
    cases neg with
    | false => simpa [T', AC0Circuit.evalWire] using hev
    | true => simpa [T', AC0Circuit.evalWire] using congrArg (!·) hev

/-- Convert a list of input wires (disjunction of wires or negated wires) into a single clean
`w`-DNF on `Fin m`. -/
private lemma wires_to_dnf {n m k t w : ℕ} {C : AC0Circuit n} {ρ : Restriction n}
    (e : Fin m ≃ ρ.stars) (hcol : CollapsedAt C ρ k t)
    (hw1 : 1 ≤ w) (hwt : k = 0 ∨ t ≤ w) (neg : Bool) :
    ∀ (L : List (InputWire n C.numGates)),
      (∀ wire ∈ L, match wire with | .gate h => C.level h ≤ k | _ => True) →
      ∃ F : DNF m, F.IsWidth w ∧
        ∀ y, F.eval y = L.any (fun wire => xor neg (C.evalWire (liftAssign ρ e y) wire))
  | [], _ =>
    ⟨[], (by intro T hT; cases hT), fun _ => by simp [DNF.eval]⟩
  | wire :: rest, hL => by
    have h1 := wire_to_dnf e hcol hw1 hwt neg wire (hL wire (List.mem_cons_self ..))
    have h2 := wires_to_dnf e hcol hw1 hwt neg rest
      (fun w' hw' => hL w' (List.mem_cons_of_mem _ hw'))
    rcases h1 with ⟨F₁, hF₁w, hF₁e⟩
    rcases h2 with ⟨F₂, hF₂w, hF₂e⟩
    refine ⟨F₁ ++ F₂, dnf_isWidth_append hF₁w hF₂w, fun y => ?_⟩
    rw [dnf_eval_append, hF₁e, hF₂e, List.any_cons]

/-- Given `CollapsedAt C ρ k t`, any gate `g` of level `≤ k + 1` (or its negation if `andGate`)
is computed on the `m` free variables of `ρ` by a clean `w`-DNF, where `w = 1` for `k = 0` and
`w = t` for `k ≥ 1`. -/
lemma gate_to_dnf_of_collapsedAt {n m k t w : ℕ} {C : AC0Circuit n} {ρ : Restriction n}
    (e : Fin m ≃ ρ.stars) (hcol : CollapsedAt C ρ k t)
    (hw1 : 1 ≤ w) (hwt : k = 0 ∨ t ≤ w)
    (g : Fin C.numGates) (hg : C.level g ≤ k + 1) :
    ∃ F : DNF m, F.IsWidth w ∧
      ∀ y, F.eval y =
        match C.op g with
        | .orGate => C.evalGate (liftAssign ρ e y) g
        | .andGate => !C.evalGate (liftAssign ρ e y) g := by
  have hL : ∀ wire ∈ C.inputs g, match wire with | .gate h => C.level h ≤ k | _ => True := by
    intro wire hwire
    cases wire with
    | const _ => trivial
    | lit _ => trivial
    | gate h =>
      have hlt := C.acyclic g (.gate h) hwire
      omega
  cases hop : C.op g with
  | orGate =>
    rcases wires_to_dnf e hcol hw1 hwt false (C.inputs g) hL with ⟨F, hFw, hFe⟩
    refine ⟨F, hFw, fun y => ?_⟩
    rw [hFe, AC0Circuit.evalGate_eq, hop]
    simp
  | andGate =>
    rcases wires_to_dnf e hcol hw1 hwt true (C.inputs g) hL with ⟨F, hFw, hFe⟩
    refine ⟨F, hFw, fun y => ?_⟩
    rw [hFe, AC0Circuit.evalGate_eq, hop]
    simp only [Bool.true_xor]
    induction C.inputs g with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.any_cons, List.all_cons, Bool.not_and, ih]

/-- Given `CollapsedAt C ρ (d - 1) t` and `C.DepthAtMost d` (`1 ≤ d`, `1 ≤ t`), the output of
`C` (or its negation) on the `m` free variables of `ρ` is computed by a clean `t`-DNF. -/
lemma output_to_dnf_of_collapsedAt {n m d t : ℕ} {C : AC0Circuit n} {ρ : Restriction n}
    (e : Fin m ≃ ρ.stars) (hd : 1 ≤ d) (ht : 1 ≤ t)
    (hdepth : C.DepthAtMost d) (hcol : CollapsedAt C ρ (d - 1) t) :
    ∃ (flip : Bool) (F : DNF m), F.IsWidth t ∧
      ∀ y, F.eval y = xor flip (C.eval (liftAssign ρ e y)) := by
  cases hout : C.output with
  | const b =>
    rcases wire_to_dnf e hcol ht (Or.inr le_rfl) false (.const b) trivial with ⟨F, hFw, hFe⟩
    refine ⟨false, F, hFw, fun y => ?_⟩
    simpa [AC0Circuit.eval, hout] using hFe y
  | lit ℓ =>
    rcases wire_to_dnf e hcol ht (Or.inr le_rfl) false (.lit ℓ) trivial with ⟨F, hFw, hFe⟩
    refine ⟨false, F, hFw, fun y => ?_⟩
    simpa [AC0Circuit.eval, hout] using hFe y
  | gate g =>
    have hg : C.level g ≤ (d - 1) + 1 := by
      have := hdepth g
      omega
    rcases gate_to_dnf_of_collapsedAt e hcol ht (Or.inr le_rfl) g hg with ⟨F, hFw, hFe⟩
    cases hop : C.op g with
    | orGate =>
      refine ⟨false, F, hFw, fun y => ?_⟩
      simpa [AC0Circuit.eval, AC0Circuit.evalWire, hout, hop] using hFe y
    | andGate =>
      refine ⟨true, F, hFw, fun y => ?_⟩
      simpa [AC0Circuit.eval, AC0Circuit.evalWire, hout, hop] using hFe y

/-! ## Section 3: Single-Layer Depth Collapse via Håstad's Switching Lemma -/

/-- Pure `ℕ` arithmetic helper for the union bound: if `2 * a ≤ b`, `0 < b`, and `M < 2 ^ t`,
then `M * a ^ t < b ^ t`. -/
private lemma mul_pow_lt_pow_of_two_mul_le {a b M t : ℕ}
    (h2a : 2 * a ≤ b) (hb : 0 < b) (hM : M < 2 ^ t) :
    M * a ^ t < b ^ t := by
  by_cases ha : a = 0
  · subst ha
    cases t with
    | zero =>
      simp only [pow_zero] at hM ⊢
      omega
    | succ t' =>
      simp only [zero_pow (Nat.succ_ne_zero t'), mul_zero]
      exact pow_pos hb _
  · have hapos : 0 < a ^ t := pow_pos (Nat.pos_of_ne_zero ha) t
    calc
      M * a ^ t < 2 ^ t * a ^ t := Nat.mul_lt_mul_of_pos_right hM hapos
      _ = (2 * a) ^ t := (mul_pow 2 a t).symm
      _ ≤ b ^ t := Nat.pow_le_pow_left h2a t

/-- **Switching Lemma Union Bound**: Given a finite family of clean `w`-DNFs on `m` variables
with `|I| < 2 ^ t` and restriction target `m'` satisfying `2 * m' ≤ m` and `32 * w * m' ≤ m`,
there exists a restriction `σ` with `m'` stars such that EVERY `F i` (`i ∈ I`) collapses to a
canonical decision tree of depth `< t` (hence `≤ t`). -/
theorem exists_good_restriction_family {α : Type*} [DecidableEq α] {m w m' t : ℕ}
    (I : Finset α) (F : α → DNF m) (hF : ∀ i ∈ I, (F i).IsWidth w)
    (h2m : 2 * m' ≤ m) (h32 : 32 * w * m' ≤ m) (hcard : I.card < 2 ^ t) :
    ∃ σ : Restriction m, σ.starCount = m' ∧
      ∀ i ∈ I, (canonicalDT (F i) σ).depth < t := by
  classical
  have hm'le : m' ≤ m := by omega
  let R := restrictionsWithStars m m'
  let B := I.biUnion (fun i => badRestrictions (F i) m' t)
  have hBsub : B ⊆ R := by
    intro σ hσ
    rcases Finset.mem_biUnion.mp hσ with ⟨i, _, hi⟩
    exact (Finset.mem_filter.mp hi).1
  have hDpos : 0 < m - m' + 1 := Nat.succ_pos _
  have hDpow_pos : 0 < (m - m' + 1) ^ t := pow_pos hDpos t
  have hRpos : 0 < R.card := by
    rw [card_restrictionsWithStars]
    exact Nat.mul_pos (Nat.choose_pos hm'le) (by positivity)
  have h16 : 2 * (8 * w * m') = 16 * w * m' := by ring
  have h32' : 32 * w * m' = 2 * (16 * w * m') := by ring
  have h2a : 2 * (8 * w * m') ≤ m - m' + 1 := by omega
  have hBmul : B.card * (m - m' + 1) ^ t ≤
      I.card * (R.card * (8 * w * m') ^ t) := by
    calc
      B.card * (m - m' + 1) ^ t
          ≤ (∑ i ∈ I, (badRestrictions (F i) m' t).card) * (m - m' + 1) ^ t :=
            Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ i ∈ I, (badRestrictions (F i) m' t).card * (m - m' + 1) ^ t :=
            Finset.sum_mul _ _ _
      _ ≤ ∑ _i ∈ I, R.card * (8 * w * m') ^ t := by
            refine Finset.sum_le_sum fun i hi => ?_
            exact switching_lemma_nat (hF i hi) hm'le t
      _ = I.card * (R.card * (8 * w * m') ^ t) := by
            rw [Finset.sum_const, smul_eq_mul]
  have hstrict : B.card * (m - m' + 1) ^ t < R.card * (m - m' + 1) ^ t := by
    calc
      B.card * (m - m' + 1) ^ t
          ≤ I.card * (R.card * (8 * w * m') ^ t) := hBmul
      _ = R.card * (I.card * (8 * w * m') ^ t) := by ring
      _ < R.card * (m - m' + 1) ^ t :=
            Nat.mul_lt_mul_of_pos_left (mul_pow_lt_pow_of_two_mul_le h2a hDpos hcard) hRpos
  have hBlt : B.card < R.card :=
    Nat.lt_of_mul_lt_mul_right hstrict
  have hne : (R \ B).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : R ⊆ B := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    omega
  rcases hne with ⟨σ, hσ⟩
  rw [Finset.mem_sdiff] at hσ
  have hstar : σ.starCount = m' := (Finset.mem_filter.mp hσ.1).2
  refine ⟨σ, hstar, ?_⟩
  intro i hi
  by_contra hge
  push Not at hge
  have hmemBad : σ ∈ badRestrictions (F i) m' t :=
    Finset.mem_filter.mpr ⟨hσ.1, hge⟩
  exact hσ.2 (Finset.mem_biUnion.mpr ⟨i, hi, hmemBad⟩)

/-- **Single-Layer Depth Collapse**: Given an `AC0Circuit n` with `C.size < 2 ^ t` (`1 ≤ t`)
whose gates at level `≤ k` have already collapsed under `ρ` (`ρ.starCount = m`), there exists
an extending restriction `ρ'` with `ρ'.starCount = m'` such that all gates at level `≤ k + 1`
collapse to depth-`≤ t` decision trees, provided `2 * m' ≤ m` and `32 * w * m' ≤ m`
(where `w = 1` if `k = 0` and `w = t` if `k ≥ 1`). -/
theorem exists_good_restriction_layer_collapse {n k t m m' : ℕ}
    {C : AC0Circuit n} {ρ : Restriction n}
    (ht : 1 ≤ t) (hsize : C.size < 2 ^ t)
    (hstar : ρ.starCount = m) (hcol : CollapsedAt C ρ k t)
    (h2m : 2 * m' ≤ m)
    (h32 : 32 * (if k = 0 then 1 else t) * m' ≤ m) :
    ∃ ρ' : Restriction n, ρ'.Extends ρ ∧ ρ'.starCount = m' ∧ CollapsedAt C ρ' (k + 1) t := by
  classical
  have hcardStars : Fintype.card ρ.stars = m := by
    rw [Fintype.card_coe]
    exact hstar
  let e : Fin m ≃ ρ.stars := (Fintype.equivFinOfCardEq hcardStars).symm
  let w : ℕ := if k = 0 then 1 else t
  have hw1 : 1 ≤ w := by
    dsimp only [w]
    split_ifs <;> omega
  have hwt : k = 0 ∨ t ≤ w := by
    by_cases hk : k = 0
    · exact Or.inl hk
    · exact Or.inr (by simp [w, hk])
  let layer : Finset (Fin C.numGates) := Finset.univ.filter (fun g => C.level g = k + 1)
  have hlayerCard : layer.card < 2 ^ t := by
    calc
      layer.card ≤ (Finset.univ : Finset (Fin C.numGates)).card :=
        Finset.card_le_univ layer
      _ = C.size := by simp [AC0Circuit.size]
      _ < 2 ^ t := hsize
  have hDNF : ∀ g ∈ layer, ∃ F : DNF m, F.IsWidth w ∧
      ∀ y, F.eval y =
        match C.op g with
        | .orGate => C.evalGate (liftAssign ρ e y) g
        | .andGate => !C.evalGate (liftAssign ρ e y) g := by
    intro g hg
    have hlev : C.level g = k + 1 := (Finset.mem_filter.mp hg).2
    exact gate_to_dnf_of_collapsedAt e hcol hw1 hwt g (by omega)
  let Ffam : Fin C.numGates → DNF m := fun g =>
    if h : g ∈ layer then (hDNF g h).choose else []
  have hFfamWidth : ∀ g ∈ layer, (Ffam g).IsWidth w := by
    intro g hg
    simp only [Ffam, hg, ↓reduceDIte]
    exact (hDNF g hg).choose_spec.1
  have hFfamEval : ∀ g (hg : g ∈ layer) y,
      (Ffam g).eval y =
        match C.op g with
        | .orGate => C.evalGate (liftAssign ρ e y) g
        | .andGate => !C.evalGate (liftAssign ρ e y) g := by
    intro g hg y
    simp only [Ffam, hg, ↓reduceDIte]
    exact (hDNF g hg).choose_spec.2 y
  rcases exists_good_restriction_family layer Ffam hFfamWidth h2m h32 hlayerCard with
    ⟨σ, hσstar, hσgood⟩
  let ρ' := composeRestriction ρ e σ
  have hext : ρ'.Extends ρ := composeRestriction_extends ρ e σ
  have hstar' : ρ'.starCount = m' := by
    rw [composeRestriction_starCount, hσstar]
  refine ⟨ρ', hext, hstar', ?_⟩
  intro g hg
  by_cases hle : C.level g ≤ k
  · exact collapsedAt_of_extends hcol hext g hle
  · have hglayer : g ∈ layer := by
      simp only [layer, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hdepthLt : (canonicalDT (Ffam g) σ).depth < t := hσgood g hglayer
    let T0 : DecisionTree n := dtMapVars (fun j => (e j).val) (canonicalDT (Ffam g) σ)
    have hT0eval : ∀ x, T0.eval x = (Ffam g).eval (σ.extend (fun j => x (e j).val)) := by
      intro x
      simp only [T0, dtMapVars_eval, canonicalDT_correct]
    cases hop : C.op g with
    | orGate =>
      refine ⟨T0, ?_, ?_⟩
      · simp only [T0, dtMapVars_depth]
        omega
      · intro x
        rw [hT0eval x, hFfamEval g hglayer, hop, ← composeRestriction_extend_eq_liftAssign]
    | andGate =>
      refine ⟨dtNegate T0, ?_, ?_⟩
      · simp only [dtNegate_depth, T0, dtMapVars_depth]
        omega
      · intro x
        rw [dtNegate_eval, hT0eval x, hFfamEval g hglayer, hop, Bool.not_not,
          ← composeRestriction_extend_eq_liftAssign]

/-! ## Section 4: Full Iterated Håstad Depth Induction -/

/-- Exact number of free variables remaining after `k` Håstad switching steps starting from `n`
variables with width/depth threshold `t`:
- `0` steps: `n`
- `1` step (width `1`): `n / 32`
- `k + 1` steps (`k` width-`t` steps after the initial width-`1` step): `n / (32 * (32 * t) ^ k)`. -/
def iteratedStars (n t : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => n / (32 * (32 * t) ^ k)

lemma iteratedStars_succ_succ (n t k : ℕ) :
    iteratedStars n t (k + 2) = iteratedStars n t (k + 1) / (32 * t) := by
  simp only [iteratedStars]
  rw [Nat.div_div_eq_div_mul]
  congr 1
  rw [pow_succ]
  ring

/-- **Full Iterated Håstad Depth Collapse**: For any `k : ℕ`, `t ≥ 1`, and any `AC0Circuit n`
of size `< 2 ^ t`, composing `k` successive restrictions yields a single restriction `ρ` with
`ρ.starCount = iteratedStars n t k` under which every gate of `C` at level `≤ k` collapses to
a decision tree of depth `≤ t`. -/
theorem hastad_iterated_collapse {n t : ℕ} (ht : 1 ≤ t) {C : AC0Circuit n}
    (hsize : C.size < 2 ^ t) :
    ∀ k : ℕ, ∃ ρ : Restriction n,
      ρ.starCount = iteratedStars n t k ∧ CollapsedAt C ρ k t
  | 0 =>
    ⟨idRestriction n, idRestriction_starCount n, collapsedAt_zero C (idRestriction n) t⟩
  | k + 1 => by
    rcases hastad_iterated_collapse ht hsize k with ⟨ρ, hstar, hcol⟩
    cases k with
    | zero =>
      have h2m : 2 * iteratedStars n t 1 ≤ iteratedStars n t 0 := by
        simp only [iteratedStars, pow_zero, mul_one]
        omega
      have h32 : 32 * (if (0 : ℕ) = 0 then 1 else t) * iteratedStars n t 1 ≤
          iteratedStars n t 0 := by
        simp only [↓reduceIte, mul_one, iteratedStars, pow_zero]
        omega
      rcases exists_good_restriction_layer_collapse ht hsize hstar hcol h2m h32 with
        ⟨ρ', _, hstar', hcol'⟩
      exact ⟨ρ', hstar', hcol'⟩
    | succ k' =>
      have hstep : iteratedStars n t (k' + 2) = iteratedStars n t (k' + 1) / (32 * t) :=
        iteratedStars_succ_succ n t k'
      have h32 : 32 * (if k' + 1 = 0 then 1 else t) * iteratedStars n t (k' + 2) ≤
          iteratedStars n t (k' + 1) := by
        simp only [Nat.succ_ne_zero, ↓reduceIte, hstep]
        exact Nat.mul_div_le (iteratedStars n t (k' + 1)) (32 * t)
      have h2m : 2 * iteratedStars n t (k' + 2) ≤ iteratedStars n t (k' + 1) := by
        have hle : 2 ≤ 32 * t := by omega
        calc
          2 * iteratedStars n t (k' + 2)
              ≤ (32 * t) * iteratedStars n t (k' + 2) := Nat.mul_le_mul_right _ hle
          _ ≤ iteratedStars n t (k' + 1) := by
              simpa [Nat.succ_ne_zero] using h32
      rcases exists_good_restriction_layer_collapse ht hsize hstar hcol h2m h32 with
        ⟨ρ', _, hstar', hcol'⟩
      exact ⟨ρ', hstar', hcol'⟩

/-! ## Section 5: Headline Quantitative & Asymptotic `AC⁰` Parity Lower Bounds -/

/-- **Håstad's Depth-`d` `AC⁰` Parity Lower Bound (Exact `ℕ` Form)**:
For every depth `d ≥ 2`, threshold `t ≥ 1`, and input size `n ≥ (32 * (t + 1)) ^ (d - 1)`,
every depth-`d` unbounded fan-in circuit computing `parity n` has size at least `2 ^ t`. -/
theorem hastad_ac0_parity_lower_bound_nat {d n t : ℕ} (hd : 2 ≤ d) (ht : 1 ≤ t)
    (hn : (32 * (t + 1)) ^ (d - 1) ≤ n)
    (C : AC0Circuit n) (hdepth : C.DepthAtMost d) (hcomp : C.Computes (parity n)) :
    2 ^ t ≤ C.size := by
  by_contra hlt
  push Not at hlt
  rcases hastad_iterated_collapse ht hlt (d - 1) with ⟨ρ, hstar, hcol⟩
  set m := iteratedStars n t (d - 1)
  have hm_eq : m = n / (32 * (32 * t) ^ (d - 2)) := by
    have hd1 : d - 1 = (d - 2) + 1 := by omega
    simp only [m, hd1, iteratedStars]
  have hdenom_pos : 0 < 32 * (32 * t) ^ (d - 2) := by positivity
  have hmul_le : (t + 1) * (32 * (32 * t) ^ (d - 2)) ≤ n := by
    have hpow_le : (32 * t) ^ (d - 2) ≤ (32 * (t + 1)) ^ (d - 2) :=
      Nat.pow_le_pow_left (by omega) (d - 2)
    have hexp : d - 1 = (d - 2) + 1 := by omega
    calc
      (t + 1) * (32 * (32 * t) ^ (d - 2))
          = (32 * (t + 1)) * (32 * t) ^ (d - 2) := by ring
      _ ≤ (32 * (t + 1)) * (32 * (t + 1)) ^ (d - 2) := Nat.mul_le_mul_left _ hpow_le
      _ = (32 * (t + 1)) ^ ((d - 2) + 1) := by rw [pow_succ']
      _ = (32 * (t + 1)) ^ (d - 1) := by rw [← hexp]
      _ ≤ n := hn
  have htm : t + 1 ≤ m := by
    rw [hm_eq, Nat.le_div_iff_mul_le hdenom_pos]
    exact hmul_le
  have hm1 : 1 ≤ m := by omega
  have hcardStars : Fintype.card ρ.stars = m := by
    rw [Fintype.card_coe]
    exact hstar
  let e : Fin m ≃ ρ.stars := (Fintype.equivFinOfCardEq hcardStars).symm
  rcases output_to_dnf_of_collapsedAt e (by omega : 1 ≤ d) ht hdepth hcol with
    ⟨flip, F, hFw, hFe⟩
  have hFpar : ∀ y : Fin m → Bool, F.eval y = xor (xor flip (fixedParity ρ)) (parity m y) := by
    intro y
    rw [hFe y, hcomp (liftAssign ρ e y), parity_liftAssign ρ e y]
    cases flip <;> cases fixedParity ρ <;> cases parity m y <;> rfl
  have hm_le_t : m ≤ t := parity_flipped_dnf_width_ge hm1 hFpar hFw
  omega

/-- **Håstad's (1986) Depth-`d` `AC⁰` Parity Lower Bound (Real Exponential Form)**:
For every depth `d ≥ 2` and every `n ≥ 128 ^ (d - 1)`, every depth-`d` unbounded fan-in Boolean
circuit computing `parity n` has size at least `2 ^ (n ^ (1 / (d - 1)) / 64)`. -/
theorem hastad_ac0_parity_lower_bound {d n : ℕ} (hd : 2 ≤ d)
    (hn : 128 ^ (d - 1) ≤ n)
    (C : AC0Circuit n) (hdepth : C.DepthAtMost d) (hcomp : C.Computes (parity n)) :
    (2 : ℝ) ^ ((n : ℝ) ^ (1 / ((d - 1 : ℕ) : ℝ)) / 64) ≤ (C.size : ℝ) := by
  set r : ℕ := d - 1
  have hr_pos : 0 < r := by omega
  have hr_real_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
  have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt hr_real_pos
  set x : ℝ := (n : ℝ) ^ (1 / (r : ℝ))
  have hx_ge : (128 : ℝ) ≤ x := by
    have hn_real : ((128 : ℝ) ^ r) ≤ (n : ℝ) := by exact_mod_cast hn
    have h128_eq : (128 : ℝ) = ((128 : ℝ) ^ r) ^ (1 / (r : ℝ)) := by
      rw [← Real.rpow_natCast (128 : ℝ) r, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 128),
        mul_one_div_cancel hr_ne, Real.rpow_one]
    rw [h128_eq]
    exact Real.rpow_le_rpow (by positivity) hn_real (by positivity)
  have hx_nn : (0 : ℝ) ≤ x := by linarith
  set q : ℕ := ⌊x / 32⌋₊
  have hq_ge : 4 ≤ q := by
    rw [Nat.le_floor_iff (by positivity)]
    norm_num
    linarith
  set t : ℕ := q - 1
  have ht1 : 1 ≤ t := by omega
  have ht1_eq : t + 1 = q := by omega
  have hq_le : (q : ℝ) ≤ x / 32 := Nat.floor_le (by positivity)
  have h32_le : ((32 * (t + 1) : ℕ) : ℝ) ≤ x := by
    rw [ht1_eq]
    push_cast
    linarith
  have hpow_le_real : (((32 * (t + 1)) ^ r : ℕ) : ℝ) ≤ (n : ℝ) := by
    have h1 : (((32 * (t + 1)) ^ r : ℕ) : ℝ) = ((32 * (t + 1) : ℕ) : ℝ) ^ r := by
      push_cast; rfl
    rw [h1]
    have hx_pow : x ^ r = (n : ℝ) := by
      dsimp only [x]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n),
        one_div_mul_cancel hr_ne, Real.rpow_one]
    rw [← hx_pow]
    exact pow_le_pow_left₀ (by positivity) h32_le r
  have hpow_le : (32 * (t + 1)) ^ (d - 1) ≤ n := by exact_mod_cast hpow_le_real
  have hnat : 2 ^ t ≤ C.size :=
    hastad_ac0_parity_lower_bound_nat hd ht1 hpow_le C hdepth hcomp
  have hlt_floor : x / 32 < (q : ℝ) + 1 := Nat.lt_floor_add_one (x / 32)
  have ht_real_ge : x / 64 ≤ (t : ℝ) := by
    have hq_cast : (q : ℝ) = (t : ℝ) + 1 := by exact_mod_cast ht1_eq.symm
    linarith
  calc
    (2 : ℝ) ^ (x / 64) ≤ (2 : ℝ) ^ (t : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ht_real_ge
    _ = ((2 ^ t : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast
    _ ≤ (C.size : ℝ) := by exact_mod_cast hnat

/-! ### Asymptotic Non-Membership `PARITY ∉ AC⁰` -/

/-- Pure `ℕ` exponential-beats-polynomial lemma: for all `A e : ℕ`, there exists `T` such that
`A * (t + 2) ^ e < 2 ^ t` for all `t ≥ T`. -/
private lemma exists_poly_lt_two_pow (A e : ℕ) :
    ∃ T : ℕ, ∀ t ≥ T, A * (t + 2) ^ e < 2 ^ t := by
  let B : ℕ := A * (2 * (e + 3)) ^ e + 1
  refine ⟨(e + 1) * B, fun t ht => ?_⟩
  let q : ℕ := t / (e + 1)
  have hqB : B ≤ q := by
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos e)]
    simpa [mul_comm] using ht
  have hq1 : 1 ≤ q := le_trans (Nat.succ_le_succ (Nat.zero_le _)) hqB
  have hmul_le : (e + 1) * q ≤ t := Nat.mul_div_le t (e + 1)
  have ht_lt : t < (e + 1) * (q + 1) := by
    have hdiv := Nat.div_add_mod t (e + 1)
    have hmod : t % (e + 1) < e + 1 := Nat.mod_lt t (Nat.succ_pos e)
    have hexp : (e + 1) * (q + 1) = (e + 1) * q + (e + 1) := by ring
    dsimp only [q] at hexp ⊢
    omega
  have ht2_le : t + 2 ≤ 2 * (e + 3) * q := by
    have h1 : (e + 2) ≤ (e + 2) * q := Nat.le_mul_of_pos_right _ hq1
    have h2 : (e + 1) * (q + 1) + 1 = (e + 1) * q + (e + 2) := by ring
    have h3 : (e + 1) * q + (e + 2) * q = (2 * e + 3) * q := by ring
    have h4 : (2 * e + 3) * q ≤ 2 * (e + 3) * q := by
      have : 2 * e + 3 ≤ 2 * (e + 3) := by omega
      exact Nat.mul_le_mul_right q this
    omega
  have hq_lt_pow : q < 2 ^ q := Nat.lt_two_pow_self
  have hA_lt : A * (2 * (e + 3)) ^ e < 2 ^ q := by
    have : A * (2 * (e + 3)) ^ e < B := Nat.lt_succ_self _
    omega
  have hpow_pos : 0 < (2 ^ q) ^ e := by positivity
  calc
    A * (t + 2) ^ e
        ≤ A * (2 * (e + 3) * q) ^ e :=
          Nat.mul_le_mul_left A (Nat.pow_le_pow_left ht2_le e)
    _ = (A * (2 * (e + 3)) ^ e) * q ^ e := by rw [mul_pow]; ring
    _ ≤ (A * (2 * (e + 3)) ^ e) * (2 ^ q) ^ e :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_of_lt hq_lt_pow) e)
    _ < (2 ^ q) * (2 ^ q) ^ e := Nat.mul_lt_mul_of_pos_right hA_lt hpow_pos
    _ = (2 ^ q) ^ (e + 1) := by rw [pow_succ']
    _ = 2 ^ (q * (e + 1)) := (pow_mul 2 q (e + 1)).symm
    _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide : 0 < 2) (by rwa [mul_comm])

/-- For every constant depth `d` and polynomial degree `k`, for all sufficiently large `n`,
no depth-`d` `AC0Circuit n` of size `≤ n ^ k + k` computes `parity n`. -/
theorem parity_not_in_AC0_eventually (d k : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ C : AC0Circuit n,
      C.DepthAtMost d → C.size ≤ n ^ k + k → ¬ C.Computes (parity n) := by
  let d' : ℕ := max d 2
  have hd' : 2 ≤ d' := le_max_right d 2
  let m : ℕ := d' - 1
  have hm : 1 ≤ m := by omega
  rcases exists_poly_lt_two_pow (32 ^ (m * k) + k) (m * k) with ⟨T0, hT0⟩
  let T : ℕ := max T0 1
  refine ⟨(32 * (T + 2)) ^ m, fun n hn C hdepth hsize hcomp => ?_⟩
  have hdepth' : C.DepthAtMost d' := AC0Circuit.depthAtMost_mono hdepth (le_max_left d 2)
  have hex : ∃ s : ℕ, n < (32 * (s + 2)) ^ m := by
    refine ⟨n, ?_⟩
    have h1 : n < 32 * (n + 2) := by omega
    calc
      n < 32 * (n + 2) := h1
      _ = (32 * (n + 2)) ^ 1 := (pow_one _).symm
      _ ≤ (32 * (n + 2)) ^ m := Nat.pow_le_pow_right (by omega) hm
  classical
  let t : ℕ := Nat.find hex
  have ht_spec : n < (32 * (t + 2)) ^ m := Nat.find_spec hex
  have ht_ge_T : T ≤ t := by
    by_contra hlt
    push Not at hlt
    have hle : t + 2 ≤ T + 2 := by omega
    have hpow : (32 * (t + 2)) ^ m ≤ (32 * (T + 2)) ^ m :=
      Nat.pow_le_pow_left (by omega) m
    omega
  have ht1 : 1 ≤ t := le_trans (le_max_right T0 1) ht_ge_T
  have ht_min : (32 * (t + 1)) ^ m ≤ n := by
    have hlt_t : t - 1 < t := by omega
    have hnot := Nat.find_min hex hlt_t
    push Not at hnot
    have heq : t - 1 + 2 = t + 1 := by omega
    rwa [heq] at hnot
  have hlb : 2 ^ t ≤ C.size :=
    hastad_ac0_parity_lower_bound_nat hd' ht1 ht_min C hdepth' hcomp
  have hpoly : n ^ k + k < 2 ^ t := by
    have h1 : n ^ k ≤ ((32 * (t + 2)) ^ m) ^ k :=
      Nat.pow_le_pow_left (le_of_lt ht_spec) k
    have h2 : ((32 * (t + 2)) ^ m) ^ k = 32 ^ (m * k) * (t + 2) ^ (m * k) := by
      rw [← pow_mul, mul_pow]
    have h3 : 1 ≤ (t + 2) ^ (m * k) := Nat.one_le_pow _ _ (by omega)
    have h4 : k ≤ k * (t + 2) ^ (m * k) := Nat.le_mul_of_pos_right k h3
    calc
      n ^ k + k ≤ 32 ^ (m * k) * (t + 2) ^ (m * k) + k * (t + 2) ^ (m * k) := by
        rw [← h2]; exact Nat.add_le_add h1 h4
      _ = (32 ^ (m * k) + k) * (t + 2) ^ (m * k) := by ring
      _ < 2 ^ t := hT0 t (le_trans (le_max_left T0 1) ht_ge_T)
  omega

/-- Filter form of `parity_not_in_AC0_eventually`: for all sufficiently large `n` (`Filter.atTop`),
no depth-`d` `AC0Circuit n` of size `≤ n ^ k + k` computes `parity n`. -/
theorem parity_not_in_AC0_atTop (d k : ℕ) :
    ∀ᶠ n in Filter.atTop, ∀ C : AC0Circuit n,
      C.DepthAtMost d → C.size ≤ n ^ k + k → ¬ C.Computes (parity n) := by
  rw [Filter.eventually_atTop]
  exact parity_not_in_AC0_eventually d k

/-! ## Section 6: Complexity Classes `AC⁰` and `NC¹`, Binary XOR Tree, and `AC⁰ ⊊ NC¹` -/

/-- A family of Boolean functions `f n : (Fin n → Bool) → Bool`, one for each input length `n`. -/
abbrev BoolFamily := (n : ℕ) → (Fin n → Bool) → Bool

/-- The PARITY Boolean function family. -/
def parityFamily : BoolFamily :=
  fun n => parity n

/-- Non-uniform `AC⁰`: Boolean function families computable by constant-depth, polynomial-size
unbounded fan-in circuits. -/
def AC0 : Set BoolFamily :=
  { f | ∃ d k : ℕ, ∀ n : ℕ, ∃ C : AC0Circuit n,
      C.DepthAtMost d ∧ C.size ≤ n ^ k + k ∧ C.Computes (f n) }

/-- **Headline Theorem**: `PARITY ∉ AC⁰`. -/
theorem parity_not_in_AC0 : parityFamily ∉ AC0 := by
  rintro ⟨d, k, h⟩
  rcases parity_not_in_AC0_eventually d k with ⟨N, hN⟩
  rcases h N with ⟨C, hdepth, hsize, hcomp⟩
  exact hN N le_rfl C hdepth hsize hcomp

/-- Concrete bounded fan-in (`≤ 2`) Boolean circuits over the binary basis
`{const, var, not, and, or, xor}` for defining `NC¹`. -/
inductive NC1Circuit (n : ℕ) where
  | const (b : Bool)
  | var (i : Fin n)
  | not (c : NC1Circuit n)
  | and (c₁ c₂ : NC1Circuit n)
  | or (c₁ c₂ : NC1Circuit n)
  | xor (c₁ c₂ : NC1Circuit n)
  deriving DecidableEq, Repr

namespace NC1Circuit

/-- Evaluate a bounded fan-in circuit on `x : Fin n → Bool`. -/
def eval {n : ℕ} : NC1Circuit n → (Fin n → Bool) → Bool
  | .const b, _ => b
  | .var i, x => x i
  | .not c, x => !c.eval x
  | .and c₁ c₂, x => c₁.eval x && c₂.eval x
  | .or c₁ c₂, x => c₁.eval x || c₂.eval x
  | .xor c₁ c₂, x => Bool.xor (c₁.eval x) (c₂.eval x)

/-- Depth (longest root-to-leaf path of gates) of a bounded fan-in circuit. -/
def depth {n : ℕ} : NC1Circuit n → ℕ
  | .const _ => 0
  | .var _ => 0
  | .not c => 1 + c.depth
  | .and c₁ c₂ => 1 + max c₁.depth c₂.depth
  | .or c₁ c₂ => 1 + max c₁.depth c₂.depth
  | .xor c₁ c₂ => 1 + max c₁.depth c₂.depth

/-- Size (total number of nodes) of a bounded fan-in circuit. -/
def size {n : ℕ} : NC1Circuit n → ℕ
  | .const _ => 1
  | .var _ => 1
  | .not c => 1 + c.size
  | .and c₁ c₂ => 1 + c₁.size + c₂.size
  | .or c₁ c₂ => 1 + c₁.size + c₂.size
  | .xor c₁ c₂ => 1 + c₁.size + c₂.size

/-- Circuit `C` computes `f` if `C.eval x = f x` for all `x`. -/
def Computes {n : ℕ} (C : NC1Circuit n) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x, C.eval x = f x

/-- Any fan-in-2 circuit of depth `D` satisfies `C.size + 1 ≤ 2 ^ (C.depth + 1)`. -/
lemma size_add_one_le_two_pow_depth_succ {n : ℕ} :
    ∀ C : NC1Circuit n, C.size + 1 ≤ 2 ^ (C.depth + 1)
  | .const _ => by simp [size, depth]
  | .var _ => by simp [size, depth]
  | .not c => by
    have ih := size_add_one_le_two_pow_depth_succ c
    simp only [size, depth]
    have hpow : 2 ^ (1 + c.depth + 1) = 2 * 2 ^ (c.depth + 1) := by
      rw [show 1 + c.depth + 1 = (c.depth + 1) + 1 by omega, pow_succ, mul_comm]
    omega
  | .and c₁ c₂ => by
    have ih1 := size_add_one_le_two_pow_depth_succ c₁
    have ih2 := size_add_one_le_two_pow_depth_succ c₂
    have h1 : 2 ^ (c₁.depth + 1) ≤ 2 ^ (max c₁.depth c₂.depth + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ (c₂.depth + 1) ≤ 2 ^ (max c₁.depth c₂.depth + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    simp only [size, depth]
    have hpow : 2 ^ (1 + max c₁.depth c₂.depth + 1) = 2 * 2 ^ (max c₁.depth c₂.depth + 1) := by
      rw [show 1 + max c₁.depth c₂.depth + 1 = (max c₁.depth c₂.depth + 1) + 1 by omega,
        pow_succ, mul_comm]
    omega
  | .or c₁ c₂ => by
    have ih1 := size_add_one_le_two_pow_depth_succ c₁
    have ih2 := size_add_one_le_two_pow_depth_succ c₂
    have h1 : 2 ^ (c₁.depth + 1) ≤ 2 ^ (max c₁.depth c₂.depth + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ (c₂.depth + 1) ≤ 2 ^ (max c₁.depth c₂.depth + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    simp only [size, depth]
    have hpow : 2 ^ (1 + max c₁.depth c₂.depth + 1) = 2 * 2 ^ (max c₁.depth c₂.depth + 1) := by
      rw [show 1 + max c₁.depth c₂.depth + 1 = (max c₁.depth c₂.depth + 1) + 1 by omega,
        pow_succ, mul_comm]
    omega
  | .xor c₁ c₂ => by
    have ih1 := size_add_one_le_two_pow_depth_succ c₁
    have ih2 := size_add_one_le_two_pow_depth_succ c₂
    have h1 : 2 ^ (c₁.depth + 1) ≤ 2 ^ (max c₁.depth c₂.depth + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ (c₂.depth + 1) ≤ 2 ^ (max c₁.depth c₂.depth + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    simp only [size, depth]
    have hpow : 2 ^ (1 + max c₁.depth c₂.depth + 1) = 2 * 2 ^ (max c₁.depth c₂.depth + 1) := by
      rw [show 1 + max c₁.depth c₂.depth + 1 = (max c₁.depth c₂.depth + 1) + 1 by omega,
        pow_succ, mul_comm]
    omega

/-- Any fan-in-2 circuit of depth `D` has size at most `2 ^ (D + 1)`. -/
lemma size_le_two_pow_depth_succ {n : ℕ} (C : NC1Circuit n) :
    C.size ≤ 2 ^ (C.depth + 1) := by
  have := size_add_one_le_two_pow_depth_succ C
  omega

end NC1Circuit

/-- Non-uniform `NC¹`: Boolean function families computable by `O(log n)`-depth, polynomial-size
bounded fan-in (`≤ 2`) circuits. -/
def NC1 : Set BoolFamily :=
  { f | ∃ c k : ℕ, ∀ n : ℕ, ∃ C : NC1Circuit n,
      C.depth ≤ c * Nat.clog 2 (n + 2) + c ∧ C.size ≤ n ^ k + k ∧ C.Computes (f n) }

/-! ### Explicit Balanced Binary XOR Tree for PARITY (`PARITY ∈ NC¹`) -/

/-- Helper: for `len ≥ 2`, `Nat.clog 2 ((len + 1) / 2) + 1 ≤ Nat.clog 2 len`. -/
private lemma clog_half_succ_le {len : ℕ} (hlen : 2 ≤ len) :
    Nat.clog 2 ((len + 1) / 2) + 1 ≤ Nat.clog 2 len := by
  have hpos : 1 ≤ Nat.clog 2 len := by
    have hne : Nat.clog 2 len ≠ 0 := by
      intro h0
      have hle := Nat.le_pow_clog (by decide : 1 < 2) len
      rw [h0, pow_zero] at hle
      omega
    omega
  have hle : Nat.clog 2 ((len + 1) / 2) ≤ Nat.clog 2 len - 1 := by
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    have hlen_pow : len ≤ 2 ^ Nat.clog 2 len := Nat.le_pow_clog (by decide : 1 < 2) len
    have h2 : 2 ^ Nat.clog 2 len = 2 * 2 ^ (Nat.clog 2 len - 1) := by
      conv_lhs => rw [show Nat.clog 2 len = (Nat.clog 2 len - 1) + 1 by omega]
      rw [pow_succ, mul_comm]
    omega
  omega

/-- Balanced binary XOR tree computing the parity of the contiguous slice `[lo, lo + len)`
of `Fin n`. -/
def parityTreeSlice {n : ℕ} (lo : ℕ) : (len : ℕ) → lo + len ≤ n → NC1Circuit n
  | 0, _ => .const false
  | 1, h => .var ⟨lo, by omega⟩
  | len + 2, h =>
    let total := len + 2
    let half := total / 2
    have _h1 : half < total := by omega
    have _h2 : total - half < total := by omega
    .xor (parityTreeSlice lo half (by omega))
      (parityTreeSlice (lo + half) (total - half) (by omega))
termination_by len => len

/-- Explicit balanced binary XOR tree computing `parity n`. -/
def parityNC1Circuit (n : ℕ) : NC1Circuit n :=
  parityTreeSlice 0 n (by omega)

/-- The slice of `Fin n` with indices in `[lo, lo + len)`. -/
private def finSlice (n lo len : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => lo ≤ i.val ∧ i.val < lo + len)

private lemma parityTreeSlice_eval {n : ℕ} :
    ∀ (len lo : ℕ) (h : lo + len ≤ n) (x : Fin n → Bool),
      (parityTreeSlice (n := n) lo len h).eval x = parityOn (finSlice n lo len) x := by
  intro len
  induction len using Nat.strong_induction_on with
  | h len ih =>
    intro lo h x
    match len with
    | 0 =>
      have hemp : finSlice n lo 0 = ∅ := by
        ext i; simp [finSlice]
      simp [parityTreeSlice, NC1Circuit.eval, hemp, parityOn_empty]
    | 1 =>
      have hsing : finSlice n lo 1 = {⟨lo, by omega⟩} := by
        ext i
        simp only [finSlice, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]
        omega
      simp [parityTreeSlice, NC1Circuit.eval, hsing, parityOn_singleton]
    | k + 2 =>
      let total := k + 2
      let half := total / 2
      have h1 : half < total := by omega
      have h2 : total - half < total := by omega
      unfold parityTreeSlice
      simp only [NC1Circuit.eval]
      rw [ih half h1 lo (by omega) x, ih (total - half) h2 (lo + half) (by omega) x]
      have hunion : finSlice n lo total = finSlice n lo half ∪ finSlice n (lo + half) (total - half) := by
        ext i
        simp only [finSlice, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have hdisj : Disjoint (finSlice n lo half) (finSlice n (lo + half) (total - half)) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [finSlice, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
        omega
      rw [hunion, parityOn_union_disjoint hdisj]

private lemma parityTreeSlice_depth {n : ℕ} :
    ∀ (len lo : ℕ) (h : lo + len ≤ n),
      (parityTreeSlice (n := n) lo len h).depth ≤ Nat.clog 2 len := by
  intro len
  induction len using Nat.strong_induction_on with
  | h len ih =>
    intro lo h
    match len with
    | 0 => simp [parityTreeSlice, NC1Circuit.depth]
    | 1 => simp [parityTreeSlice, NC1Circuit.depth]
    | k + 2 =>
      have h1 : (k + 2) / 2 < k + 2 := by omega
      have h2 : (k + 2) - (k + 2) / 2 < k + 2 := by omega
      unfold parityTreeSlice
      simp only [NC1Circuit.depth]
      have d1 := ih ((k + 2) / 2) h1 lo (by omega)
      have d2 := ih ((k + 2) - (k + 2) / 2) h2 (lo + (k + 2) / 2) (by omega)
      have hc1 : Nat.clog 2 ((k + 2) / 2) ≤ Nat.clog 2 ((k + 2 + 1) / 2) :=
        Nat.clog_mono_right 2 (by omega)
      have hc2 : Nat.clog 2 ((k + 2) - (k + 2) / 2) ≤ Nat.clog 2 ((k + 2 + 1) / 2) :=
        Nat.clog_mono_right 2 (by omega)
      have hstep := clog_half_succ_le (show 2 ≤ k + 2 by omega)
      omega

private lemma parityTreeSlice_size_exact {n : ℕ} :
    ∀ (len lo : ℕ) (h : lo + len ≤ n),
      (parityTreeSlice (n := n) lo len h).size = if len = 0 then 1 else 2 * len - 1 := by
  intro len
  induction len using Nat.strong_induction_on with
  | h len ih =>
    intro lo h
    match len with
    | 0 => simp [parityTreeSlice, NC1Circuit.size]
    | 1 => simp [parityTreeSlice, NC1Circuit.size]
    | k + 2 =>
      let total := k + 2
      let half := total / 2
      have h1 : half < total := by omega
      have h2 : total - half < total := by omega
      have hhalf_ne : half ≠ 0 := by omega
      have hrem_ne : total - half ≠ 0 := by omega
      unfold parityTreeSlice
      simp only [NC1Circuit.size]
      rw [ih half h1 lo (by omega), ih (total - half) h2 (lo + half) (by omega)]
      simp only [hhalf_ne, hrem_ne, ↓reduceIte, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero,
        and_false]
      omega

private lemma parityTreeSlice_size {n : ℕ} (len lo : ℕ) (h : lo + len ≤ n) :
    (parityTreeSlice (n := n) lo len h).size ≤ 2 * len + 1 := by
  rw [parityTreeSlice_size_exact]
  split_ifs <;> omega

/-- The explicit balanced binary XOR tree `parityNC1Circuit n` computes `parity n`. -/
theorem parityNC1Circuit_computes (n : ℕ) :
    (parityNC1Circuit n).Computes (parity n) := by
  intro x
  rw [parityNC1Circuit, parityTreeSlice_eval]
  have huniv : finSlice n 0 n = Finset.univ := by
    ext i
    simp [finSlice]
  rw [huniv, parityOn_univ]

/-- The balanced binary XOR tree for `parity n` has depth `≤ Nat.clog 2 n` (`⌈log₂ n⌉`). -/
theorem parityNC1Circuit_depth (n : ℕ) :
    (parityNC1Circuit n).depth ≤ Nat.clog 2 n :=
  parityTreeSlice_depth n 0 (by omega)

/-- The balanced binary XOR tree for `parity n` has linear size `≤ 2 * n + 1`. -/
theorem parityNC1Circuit_size (n : ℕ) :
    (parityNC1Circuit n).size ≤ 2 * n + 1 :=
  parityTreeSlice_size n 0 (by omega)

/-- **Headline Upper Bound**: `PARITY ∈ NC¹`. -/
theorem parity_mem_NC1 : parityFamily ∈ NC1 := by
  refine ⟨1, 3, fun n => ⟨parityNC1Circuit n, ?_, ?_, parityNC1Circuit_computes n⟩⟩
  · have hd := parityNC1Circuit_depth n
    have hm : Nat.clog 2 n ≤ Nat.clog 2 (n + 2) := Nat.clog_mono_right 2 (by omega)
    omega
  · have hs := parityNC1Circuit_size n
    have hcube : 2 * n + 1 ≤ n ^ 3 + 3 := by
      cases n with
      | zero => decide
      | succ m =>
        cases m with
        | zero => decide
        | succ m' =>
          have hpow : (m' + 2) ^ 3 = (m' + 2) * (m' + 2) * (m' + 2) := by ring
          nlinarith
    omega

/-! ### Inclusion `AC⁰ ⊆ NC¹` and Unconditional Separation `AC⁰ ⊊ NC¹` -/

/-- Combine a list of `NC1Circuit`s using a balanced binary tree of `op` (`or` or `and`),
achieving depth `≤ max_elem_depth + Nat.clog 2 L.length`. -/
def balancedCombine {n : ℕ} (op : GateOp) : List (NC1Circuit n) → NC1Circuit n
  | [] => match op with | .orGate => .const false | .andGate => .const true
  | [c] => c
  | c₁ :: c₂ :: rest =>
    let L := c₁ :: c₂ :: rest
    let half := L.length / 2
    have _h1 : (L.take half).length < L.length := by simp [L, half]; omega
    have _h2 : (L.drop half).length < L.length := by simp [L, half]; omega
    let left := balancedCombine op (L.take half)
    let right := balancedCombine op (L.drop half)
    match op with
    | .orGate => .or left right
    | .andGate => .and left right
termination_by L => L.length

private lemma balancedCombine_eval {n : ℕ} (op : GateOp) :
    ∀ (L : List (NC1Circuit n)) (x : Fin n → Bool),
      (balancedCombine op L).eval x =
        match op with
        | .orGate => L.any (fun c => c.eval x)
        | .andGate => L.all (fun c => c.eval x) := by
  intro L
  induction hlen : L.length using Nat.strong_induction_on generalizing L with
  | h k ih =>
    intro x
    match L with
    | [] =>
      cases op <;> simp [balancedCombine, NC1Circuit.eval]
    | [c] =>
      cases op <;> simp [balancedCombine]
    | c₁ :: c₂ :: rest =>
      let L' := c₁ :: c₂ :: rest
      let half := L'.length / 2
      have h1 : (L'.take half).length < k := by simp [L', half, ← hlen]; omega
      have h2 : (L'.drop half).length < k := by simp [L', half, ← hlen]; omega
      have hsplit : L'.take half ++ L'.drop half = L' := List.take_append_drop half L'
      unfold balancedCombine
      have ih1 := ih _ h1 (L'.take half) rfl x
      have ih2 := ih _ h2 (L'.drop half) rfl x
      cases op with
      | orGate =>
        simp only [NC1Circuit.eval]
        rw [ih1, ih2, ← List.any_append, hsplit]
      | andGate =>
        simp only [NC1Circuit.eval]
        rw [ih1, ih2, ← List.all_append, hsplit]

private lemma balancedCombine_depth {n : ℕ} (op : GateOp) :
    ∀ (L : List (NC1Circuit n)) (D : ℕ),
      (∀ c ∈ L, c.depth ≤ D) →
      (balancedCombine op L).depth ≤ D + Nat.clog 2 L.length := by
  intro L
  induction hlen : L.length using Nat.strong_induction_on generalizing L with
  | h k ih =>
    intro D hD
    match L with
    | [] =>
      cases op <;> simp [balancedCombine, NC1Circuit.depth]
    | [c] =>
      have hc := hD c (List.mem_cons_self ..)
      simp only [balancedCombine]
      omega
    | c₁ :: c₂ :: rest =>
      subst hlen
      have h1 : ((c₁ :: c₂ :: rest).take ((c₁ :: c₂ :: rest).length / 2)).length <
          (c₁ :: c₂ :: rest).length := by simp; omega
      have h2 : ((c₁ :: c₂ :: rest).drop ((c₁ :: c₂ :: rest).length / 2)).length <
          (c₁ :: c₂ :: rest).length := by simp; omega
      have hD1 : ∀ c ∈ (c₁ :: c₂ :: rest).take ((c₁ :: c₂ :: rest).length / 2), c.depth ≤ D :=
        fun c hc => hD c (List.mem_of_mem_take hc)
      have hD2 : ∀ c ∈ (c₁ :: c₂ :: rest).drop ((c₁ :: c₂ :: rest).length / 2), c.depth ≤ D :=
        fun c hc => hD c (List.mem_of_mem_drop hc)
      have ih1 := ih _ h1 _ rfl D hD1
      have ih2 := ih _ h2 _ rfl D hD2
      have hlen1 : ((c₁ :: c₂ :: rest).take ((c₁ :: c₂ :: rest).length / 2)).length ≤
          ((c₁ :: c₂ :: rest).length + 1) / 2 := by
        simp only [List.length_take]; omega
      have hlen2 : ((c₁ :: c₂ :: rest).drop ((c₁ :: c₂ :: rest).length / 2)).length ≤
          ((c₁ :: c₂ :: rest).length + 1) / 2 := by
        simp only [List.length_drop]; omega
      have hc1 := Nat.clog_mono_right 2 hlen1
      have hc2 := Nat.clog_mono_right 2 hlen2
      have hstep := clog_half_succ_le (show 2 ≤ (c₁ :: c₂ :: rest).length by simp)
      unfold balancedCombine
      cases op <;> simp only [NC1Circuit.depth] <;> omega

/-- Every `InputWire n numGates` belongs to a finite type of cardinality `2 + 2 * n + numGates`. -/
private def inputWireEquiv (n numGates : ℕ) :
    InputWire n numGates ≃ Bool ⊕ (Fin n × Bool) ⊕ Fin numGates where
  toFun
    | .const b => Sum.inl b
    | .lit ℓ => Sum.inr (Sum.inl (ℓ.var, ℓ.pos))
    | .gate g => Sum.inr (Sum.inr g)
  invFun
    | Sum.inl b => .const b
    | Sum.inr (Sum.inl (v, p)) => .lit ⟨v, p⟩
    | Sum.inr (Sum.inr g) => .gate g
  left_inv w := by cases w <;> rfl
  right_inv s := by
    rcases s with b | ⟨⟨v, p⟩ | g⟩ <;> rfl

private instance (n numGates : ℕ) : Fintype (InputWire n numGates) :=
  Fintype.ofEquiv _ (inputWireEquiv n numGates).symm

private lemma card_inputWire (n numGates : ℕ) :
    Fintype.card (InputWire n numGates) = 2 + 2 * n + numGates := by
  rw [Fintype.card_congr (inputWireEquiv n numGates), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
  ring

/-- Compile an `AC0Circuit` gate into a bounded fan-in `NC1Circuit` by deduplicating its inputs
and combining them with a balanced binary tree. -/
def compileAC0Gate {n : ℕ} (C : AC0Circuit n) (g : Fin C.numGates) : NC1Circuit n :=
  let dedupInputs := (C.inputs g).dedup
  let children : List (NC1Circuit n) := dedupInputs.attach.map fun ⟨w, hw⟩ =>
    match w with
    | .const b => .const b
    | .lit ℓ => if ℓ.pos then .var ℓ.var else .not (.var ℓ.var)
    | .gate h =>
      have hw' : InputWire.gate h ∈ C.inputs g := (List.mem_dedup).mp hw
      have _hlt : C.level h < C.level g := C.acyclic g (.gate h) hw'
      compileAC0Gate C h
  balancedCombine (C.op g) children
termination_by C.level g

/-- Compile an `AC0Circuit` wire into an `NC1Circuit`. -/
def compileAC0Wire {n : ℕ} (C : AC0Circuit n) : InputWire n C.numGates → NC1Circuit n
  | .const b => .const b
  | .lit ℓ => if ℓ.pos then .var ℓ.var else .not (.var ℓ.var)
  | .gate h => compileAC0Gate C h

/-- Compile an entire `AC0Circuit` into an equivalent `NC1Circuit`. -/
def compileAC0 {n : ℕ} (C : AC0Circuit n) : NC1Circuit n :=
  compileAC0Wire C C.output

private lemma compileAC0Gate_eq {n : ℕ} (C : AC0Circuit n) (g : Fin C.numGates) :
    compileAC0Gate C g =
      balancedCombine (C.op g) ((C.inputs g).dedup.map (compileAC0Wire C)) := by
  conv_lhs => unfold compileAC0Gate
  dsimp only
  congr 1
  trans ((C.inputs g).dedup.attach.map (fun p => compileAC0Wire C p.1))
  · congr 1
    funext ⟨w, _⟩
    cases w <;> rfl
  · exact List.attach_map_val

private lemma compileAC0Gate_eval {n : ℕ} (C : AC0Circuit n) (x : Fin n → Bool) :
    ∀ g : Fin C.numGates, (compileAC0Gate C g).eval x = C.evalGate x g := by
  intro g
  suffices h : ∀ k (g : Fin C.numGates), C.level g ≤ k →
      (compileAC0Gate C g).eval x = C.evalGate x g from h (C.level g) g le_rfl
  intro k
  induction k with
  | zero =>
    intro g hg
    have := C.level_pos g
    omega
  | succ k ih =>
    intro g hg
    rw [compileAC0Gate_eq, balancedCombine_eval, AC0Circuit.evalGate_eq]
    have hwire : ∀ w ∈ C.inputs g, (compileAC0Wire C w).eval x = C.evalWire x w := by
      intro w hw
      cases w with
      | const b => rfl
      | lit ℓ =>
        cases hpos : ℓ.pos <;> cases hx : x ℓ.var <;>
          simp [compileAC0Wire, NC1Circuit.eval, AC0Circuit.evalWire, Literal.eval, hpos, hx]
      | gate h =>
        have hlt := C.acyclic g (.gate h) hw
        exact ih h (by omega)
    cases C.op g with
    | orGate =>
      rw [List.any_map]
      simp only [Function.comp_def]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true]
      constructor
      · rintro ⟨w, hw, hwev⟩
        have hw' : w ∈ C.inputs g := List.mem_dedup.mp hw
        exact ⟨w, hw', by rwa [← hwire w hw']⟩
      · rintro ⟨w, hw, hwev⟩
        exact ⟨w, List.mem_dedup.mpr hw, by rwa [hwire w hw]⟩
    | andGate =>
      rw [List.all_map]
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, Function.comp_def]
      constructor
      · intro hall w hw
        rw [← hwire w hw]
        exact hall w (List.mem_dedup.mpr hw)
      · intro hall w hw
        have hw' : w ∈ C.inputs g := List.mem_dedup.mp hw
        rw [hwire w hw']
        exact hall w hw'

theorem compileAC0_eval {n : ℕ} (C : AC0Circuit n) (x : Fin n → Bool) :
    (compileAC0 C).eval x = C.eval x := by
  simp only [compileAC0, AC0Circuit.eval]
  cases h : C.output with
  | const b => rfl
  | lit ℓ =>
    cases hpos : ℓ.pos <;> cases hx : x ℓ.var <;>
      simp [compileAC0Wire, NC1Circuit.eval, AC0Circuit.evalWire, Literal.eval, hpos, hx]
  | gate g => exact compileAC0Gate_eval C x g

private lemma compileAC0Gate_depth {n : ℕ} (C : AC0Circuit n) :
    ∀ g : Fin C.numGates,
      (compileAC0Gate C g).depth ≤
        1 + C.level g * Nat.clog 2 (2 + 2 * n + C.size) := by
  intro g
  suffices h : ∀ k (g : Fin C.numGates), C.level g ≤ k →
      (compileAC0Gate C g).depth ≤
        1 + k * Nat.clog 2 (2 + 2 * n + C.size) from h (C.level g) g le_rfl
  intro k
  induction k with
  | zero =>
    intro g hg
    have := C.level_pos g
    omega
  | succ k ih =>
    intro g hg
    rw [compileAC0Gate_eq]
    have hchild : ∀ c ∈ (C.inputs g).dedup.map (compileAC0Wire C),
        c.depth ≤ 1 + k * Nat.clog 2 (2 + 2 * n + C.size) := by
      intro c hc
      rcases List.mem_map.mp hc with ⟨w, hw, rfl⟩
      have hw' : w ∈ C.inputs g := List.mem_dedup.mp hw
      cases w with
      | const _ => simp [compileAC0Wire, NC1Circuit.depth]
      | lit ℓ =>
        cases hpos : ℓ.pos <;> simp [compileAC0Wire, hpos, NC1Circuit.depth]
      | gate h =>
        have hlt := C.acyclic g (.gate h) hw'
        exact ih h (by omega)
    have hcomb := balancedCombine_depth (C.op g) _ (1 + k * Nat.clog 2 (2 + 2 * n + C.size)) hchild
    have hlen : ((C.inputs g).dedup.map (compileAC0Wire C)).length ≤ 2 + 2 * n + C.size := by
      rw [List.length_map]
      calc
        (C.inputs g).dedup.length
            = (C.inputs g).dedup.toFinset.card :=
              (List.toFinset_card_of_nodup (List.nodup_dedup _)).symm
        _ ≤ Fintype.card (InputWire n C.numGates) := Finset.card_le_univ _
        _ = 2 + 2 * n + C.size := card_inputWire n C.numGates
    have hclog := Nat.clog_mono_right 2 hlen
    calc
      (balancedCombine (C.op g) ((C.inputs g).dedup.map (compileAC0Wire C))).depth
          ≤ 1 + k * Nat.clog 2 (2 + 2 * n + C.size) +
              Nat.clog 2 ((C.inputs g).dedup.map (compileAC0Wire C)).length := hcomb
      _ ≤ 1 + k * Nat.clog 2 (2 + 2 * n + C.size) +
            Nat.clog 2 (2 + 2 * n + C.size) := Nat.add_le_add_left hclog _
      _ = 1 + (k + 1) * Nat.clog 2 (2 + 2 * n + C.size) := by ring

theorem compileAC0_depth {n d : ℕ} (C : AC0Circuit n) (hdepth : C.DepthAtMost d) :
    (compileAC0 C).depth ≤ 1 + d * Nat.clog 2 (2 + 2 * n + C.size) := by
  simp only [compileAC0]
  cases h : C.output with
  | const _ => simp [compileAC0Wire, NC1Circuit.depth]
  | lit ℓ => cases hpos : ℓ.pos <;> simp [compileAC0Wire, hpos, NC1Circuit.depth]
  | gate g =>
    simp only [compileAC0Wire]
    have h1 := compileAC0Gate_depth C g
    have h2 : C.level g * Nat.clog 2 (2 + 2 * n + C.size) ≤
        d * Nat.clog 2 (2 + 2 * n + C.size) :=
      Nat.mul_le_mul_right _ (hdepth g)
    omega

/-- Helper: for `m ≥ 2`, `2 ^ Nat.clog 2 m ≤ 2 * m`. -/
private lemma two_pow_clog_le_two_mul {m : ℕ} (hm : 2 ≤ m) :
    2 ^ Nat.clog 2 m ≤ 2 * m := by
  have hpos : 1 ≤ Nat.clog 2 m := by
    by_contra hlt
    have h0 : Nat.clog 2 m = 0 := by omega
    have hle := Nat.le_pow_clog (by decide : 1 < 2) m
    rw [h0, pow_zero] at hle
    omega
  have hlt : 2 ^ (Nat.clog 2 m - 1) < m := by
    by_contra hge
    push Not at hge
    have hc := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hge
    omega
  have hpow : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
    conv_lhs => rw [show Nat.clog 2 m = (Nat.clog 2 m - 1) + 1 by omega]
    rw [pow_succ, mul_comm]
  omega

/-- **Inclusion `AC⁰ ⊆ NC¹`**: Every constant-depth polynomial-size unbounded fan-in circuit family
is simulated by an `O(log n)`-depth polynomial-size bounded fan-in circuit family. -/
theorem AC0_subset_NC1 : AC0 ⊆ NC1 := by
  intro f ⟨d, k, hf⟩
  let A : ℕ := k + 4
  let c : ℕ := d * (k + 1) + d * Nat.clog 2 A + 2
  let K : ℕ := max (4 * c + 1) (2 ^ (2 * c + 1) * 3 ^ c)
  refine ⟨c, K, fun n => ?_⟩
  rcases hf n with ⟨C, hdepth, hsize, hcomp⟩
  have hdepthBound : (compileAC0 C).depth ≤ c * Nat.clog 2 (n + 2) + c := by
    have hd := compileAC0_depth C hdepth
    have hbound : 2 + 2 * n + C.size ≤ A * (n + 2) ^ (k + 1) := by
      have h1 : n ^ k ≤ (n + 2) ^ (k + 1) := by
        calc
          n ^ k ≤ (n + 2) ^ k := Nat.pow_le_pow_left (by omega) k
          _ ≤ (n + 2) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : n + 2 ≤ (n + 2) ^ (k + 1) := by
        calc
          n + 2 = (n + 2) ^ 1 := (pow_one _).symm
          _ ≤ (n + 2) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : 1 ≤ (n + 2) ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
      have h4 : k ≤ k * (n + 2) ^ (k + 1) := Nat.le_mul_of_pos_right k h3
      have h5 : 2 + 2 * n ≤ 2 * (n + 2) := by omega
      have h6 : 2 * (n + 2) ≤ 2 * (n + 2) ^ (k + 1) := Nat.mul_le_mul_left 2 h2
      have h7 : A * (n + 2) ^ (k + 1) = (k + 4) * (n + 2) ^ (k + 1) := rfl
      linarith
    have hclog_le : Nat.clog 2 (2 + 2 * n + C.size) ≤
        (k + 1) * Nat.clog 2 (n + 2) + Nat.clog 2 A := by
      rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
      have hA : A ≤ 2 ^ Nat.clog 2 A := Nat.le_pow_clog (by decide : 1 < 2) A
      have hn2 : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
      calc
        2 + 2 * n + C.size ≤ A * (n + 2) ^ (k + 1) := hbound
        _ ≤ 2 ^ Nat.clog 2 A * (2 ^ Nat.clog 2 (n + 2)) ^ (k + 1) :=
            Nat.mul_le_mul hA (Nat.pow_le_pow_left hn2 (k + 1))
        _ = 2 ^ ((k + 1) * Nat.clog 2 (n + 2) + Nat.clog 2 A) := by
            rw [← pow_mul, mul_comm (Nat.clog 2 (n + 2)) (k + 1), pow_add, mul_comm]
    have hmul := Nat.mul_le_mul_left d hclog_le
    have h1 : d * (k + 1) ≤ c := by dsimp only [c]; omega
    have h2 : 1 + d * Nat.clog 2 A ≤ c := by dsimp only [c]; omega
    calc
      (compileAC0 C).depth
          ≤ 1 + d * Nat.clog 2 (2 + 2 * n + C.size) := hd
      _ ≤ 1 + d * ((k + 1) * Nat.clog 2 (n + 2) + Nat.clog 2 A) := Nat.add_le_add_left hmul 1
      _ = d * (k + 1) * Nat.clog 2 (n + 2) + (1 + d * Nat.clog 2 A) := by ring
      _ ≤ c * Nat.clog 2 (n + 2) + c :=
            Nat.add_le_add (Nat.mul_le_mul_right _ h1) h2
  refine ⟨compileAC0 C, hdepthBound, ?_, fun x => (compileAC0_eval C x).trans (hcomp x)⟩
  have hclog2 : 2 ^ Nat.clog 2 (n + 2) ≤ 2 * (n + 2) := two_pow_clog_le_two_mul (by omega)
  have hsize1 : (compileAC0 C).size ≤ 2 ^ (2 * c + 1) * (n + 2) ^ c := by
    calc
      (compileAC0 C).size
          ≤ 2 ^ ((compileAC0 C).depth + 1) := NC1Circuit.size_le_two_pow_depth_succ _
      _ ≤ 2 ^ (c * Nat.clog 2 (n + 2) + c + 1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
      _ = 2 ^ (c + 1) * (2 ^ Nat.clog 2 (n + 2)) ^ c := by
          rw [show c * Nat.clog 2 (n + 2) + c + 1 = (c + 1) + Nat.clog 2 (n + 2) * c by ring,
            pow_add, pow_mul]
      _ ≤ 2 ^ (c + 1) * (2 * (n + 2)) ^ c :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hclog2 c)
      _ = 2 ^ (2 * c + 1) * (n + 2) ^ c := by
          rw [mul_pow, ← mul_assoc, ← pow_add, show c + 1 + c = 2 * c + 1 by ring]
  by_cases hn2 : n < 2
  · have hle3 : n + 2 ≤ 3 := by omega
    have hK : 2 ^ (2 * c + 1) * 3 ^ c ≤ K := le_max_right _ _
    calc
      (compileAC0 C).size ≤ 2 ^ (2 * c + 1) * (n + 2) ^ c := hsize1
      _ ≤ 2 ^ (2 * c + 1) * 3 ^ c := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle3 c)
      _ ≤ K := hK
      _ ≤ n ^ K + K := Nat.le_add_left _ _
  · have hn_ge2 : 2 ≤ n := by omega
    have hle2n : n + 2 ≤ 2 * n := by omega
    have hpow2 : 2 ^ (3 * c + 1) ≤ n ^ (3 * c + 1) := Nat.pow_le_pow_left hn_ge2 (3 * c + 1)
    have hK : 4 * c + 1 ≤ K := le_max_left _ _
    calc
      (compileAC0 C).size ≤ 2 ^ (2 * c + 1) * (n + 2) ^ c := hsize1
      _ ≤ 2 ^ (2 * c + 1) * (2 * n) ^ c := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle2n c)
      _ = 2 ^ (3 * c + 1) * n ^ c := by
          rw [mul_pow, ← mul_assoc, ← pow_add, show 2 * c + 1 + c = 3 * c + 1 by ring]
      _ ≤ n ^ (3 * c + 1) * n ^ c := Nat.mul_le_mul_right _ hpow2
      _ = n ^ (4 * c + 1) := by rw [← pow_add, show 3 * c + 1 + c = 4 * c + 1 by ring]
      _ ≤ n ^ K := Nat.pow_le_pow_right (by omega) hK
      _ ≤ n ^ K + K := Nat.le_add_right _ _

/-- **Headline Separation Theorem (`AC⁰ ⊊ NC¹`)**: `AC⁰` is a strict subset of `NC¹`, witnessed
explicitly by `parityFamily ∈ NC1 ∧ parityFamily ∉ AC0`. -/
theorem AC0_strict_subset_NC1 : AC0 ⊂ NC1 :=
  Set.ssubset_iff_subset_ne.mpr
    ⟨AC0_subset_NC1, fun heq => parity_not_in_AC0 (heq ▸ parity_mem_NC1)⟩

end ComplexityTheory.AC0ParityLowerBound
