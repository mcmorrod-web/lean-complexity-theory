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

public import LeanComplexity.NaturalProofs
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hardness Magnification and the CHOPRS Locality Barrier

This file formalizes the 4th modern P-vs-NP complexity barrier — **Hardness Magnification**
(Oliveira–Santhanam 2018) and the **CHOPRS Locality Barrier**
(Chen–Hirahara–Oliveira–Pich–Rajgopal–Santhanam, ITCS 2020 / JACM 2022) — upgrading the
library from the 3-Barrier Trinity (Relativization, Natural Proofs, Algebrization) to the
complete 4-Barrier Tetrad.

## Main Results

1. **Local Oracle Circuits** (`LocalOracleGate`, `LocalOracleCircuit`, `InLocalOracleSize`,
   `standard_embeds_localOracle`, closure under `not`, `and`, `or`, `majority`, `andFin`,
   `compose`, and oracle compilation `compile_localOracle_to_SLCircuit`):
   Concrete DAG circuits on `N` Boolean inputs over `{const, var, not, and, or}` augmented
   with arbitrary Boolean oracle gates of fan-in at most `t` (`[t, s]`-local oracle circuits).
2. **Gap-MCSP & Approximate Circuit Complexity** (`PromiseProblem`, `HasSmallCircuit`,
   `ApproxHard`, `GapMCSP`, `gapMCSP_disjoint`):
   Promise problem separating `n`-variable truth tables computable by size-`≤ s` circuits from
   truth tables that disagree with every size-`≤ S` circuit on at least an `ε`-fraction of inputs.
3. **Oliveira–Santhanam Anti-Checking Lemma & Unconditional Local-Oracle Upper Bound**
   (`consistentOracle`, `anti_checking_single_sample`, `anti_checking_multi_sample`,
   `localOracleFanInBound`, `gap_mcsp_has_local_oracle_circuit`, `gap_mcsp_linear_local_oracle`,
   `gap_mcsp_explicit_local_oracle`):
   Every `GapMCSP n s S ε` instance on `N = 2^n`-bit truth tables is solved with zero error on
   all `2^N` truth tables by a `[t, 2N]`-local oracle circuit with `t = O((s log(n+s) + log(n+s)) / ε)`.
4. **Hardness Magnification & Anti-Naturalization** (`hardness_magnification_from_small_local_oracle`,
   `hardness_magnification_from_gap_mcsp`, `hardness_magnification_mcsp`,
   `asymptotic_hardness_magnification`, `card_hammingBall_le`, `approxHard_density_ge`,
   `useful_large_solves_gap_mcsp_on_large_fraction`, `magnification_rules_out_natural_proofs`,
   `prf_implies_gap_mcsp_hard`):
   A slightly superlinear circuit lower bound `N * (S_o + 1)` for `GapMCSP` magnifies to a
   `> S_o` circuit lower bound for a `t`-bit consistency predicate; moreover, such lower bounds
   rule out constructive natural proofs distinguishing small circuits from approximately hard
   functions.
5. **The CHOPRS Locality Barrier** (`localOracleCountBound`, `exists_function_not_in_localOracleSize`,
   `effectiveInputs`, `sensitivity_localOracle_lower_bound`, `localOracle_has_decisionTree`,
   `localOracle_restriction_shrinkage`, `IsLocalOracleRobust`, `HighSensitivityTechnique`,
   `choprs_locality_barrier`, `locality_barrier_theorem`):
   Concrete lower-bound methods (sensitivity, decision-tree depth, random-restriction shrinkage)
   extend to `[t, s]`-local oracle circuits; yet NO `[t, 4N]`-local-oracle-robust lower-bound
   technique can ever prove a `≥ 4N` circuit lower bound for `GapMCSP n s S ε`.

*References:*
- I. C. Oliveira and R. Santhanam, *Hardness Magnification for Natural Problems*,
  FOCS 2018, 65–76.
- L. Chen, S. Hirahara, I. C. Oliveira, J. Pich, N. Rajgopal, and R. Santhanam,
  *Beyond Natural Proofs: Hardness Magnification and Locality*,
  ITCS 2020 (LIPIcs 151, 70:1–70:48); J. ACM 69 (2022), no. 4, 25:1–25:49.
-/

@[expose] public section

namespace ComplexityTheory.LocalityBarrier

open ComplexityTheory

/-! ### Helper Lemma on `Finset` Partition Counting -/

private lemma card_filter_add_card_filter_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have h1 : ∀ x ∈ s, (if p x then 1 else 0) + (if ¬ p x then 1 else 0) = 1 := by
    intro x _
    by_cases hp : p x <;> simp [hp]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]

/-! ## Section 1: Local Oracle Circuits (`[t, s]`-Oracle Circuits) -/

/-- A single gate of a `[t, s]`-local oracle circuit on `N` Boolean input bits with `w`
currently available wires: standard fan-in-2 Boolean gates (`const`, `var`, `not`, `and`, `or`)
plus arbitrary Boolean oracle gates of fan-in `k ≤ t`. -/
inductive LocalOracleGate (N t w : ℕ) where
  | const (b : Bool) : LocalOracleGate N t w
  | var (i : Fin N) : LocalOracleGate N t w
  | not (a : Fin w) : LocalOracleGate N t w
  | and (a b : Fin w) : LocalOracleGate N t w
  | or (a b : Fin w) : LocalOracleGate N t w
  | oracle (k : Fin (t + 1)) (O : (Fin k.val → Bool) → Bool)
      (wires : Fin k.val → Fin w) : LocalOracleGate N t w

/-- Construct a full fan-in-`t` oracle gate from `O : (Fin t → Bool) → Bool` and `wires`. -/
def LocalOracleGate.oracleT {N t w : ℕ} (O : (Fin t → Bool) → Bool)
    (wires : Fin t → Fin w) : LocalOracleGate N t w :=
  .oracle ⟨t, Nat.lt_succ_self t⟩ O wires

/-- Cast the wire-count index of a `LocalOracleGate` along a propositional equality `w₁ = w₂`. -/
def LocalOracleGate.castWires {N t w₁ w₂ : ℕ} (h : w₁ = w₂) (g : LocalOracleGate N t w₁) :
    LocalOracleGate N t w₂ :=
  h ▸ g

/-- The oracle fan-in of a single gate (`0` for standard gates, `k` for an oracle gate). -/
def LocalOracleGate.fanIn {N t w : ℕ} : LocalOracleGate N t w → ℕ
  | .const _ => 0
  | .var _ => 0
  | .not _ => 0
  | .and _ _ => 0
  | .or _ _ => 0
  | .oracle k _ _ => k.val

theorem LocalOracleGate.fanIn_le {N t w : ℕ} (g : LocalOracleGate N t w) : g.fanIn ≤ t := by
  cases g with
  | oracle k _ _ => exact Nat.le_of_lt_succ k.isLt
  | _ => exact Nat.zero_le t

/-- Indicator (`true` iff the gate is an oracle gate). -/
def LocalOracleGate.isOracle {N t w : ℕ} : LocalOracleGate N t w → Bool
  | .oracle _ _ _ => true
  | _ => false

theorem LocalOracleGate.isOracle_castWires {N t w₁ w₂ : ℕ} (h : w₁ = w₂)
    (g : LocalOracleGate N t w₁) :
    (g.castWires h).isOracle = g.isOracle := by
  subst h
  rfl

/-- Evaluate a single local oracle gate given the input `x : Fin N → Bool` and the values of
the `w` previously available wires. -/
def LocalOracleGate.eval {N t w : ℕ} (x : Fin N → Bool) (wires : Fin w → Bool) :
    LocalOracleGate N t w → Bool
  | .const b => b
  | .var i => x i
  | .not a => !wires a
  | .and a b => wires a && wires b
  | .or a b => wires a || wires b
  | .oracle _ O ws => O (fun u => wires (ws u))

theorem LocalOracleGate.castWires_rfl {N t w : ℕ} (g : LocalOracleGate N t w) :
    g.castWires rfl = g := rfl

/-- Weaken the oracle fan-in upper bound of a single gate from `t₁` to `t₂ ≥ t₁`. -/
def LocalOracleGate.weakenFanIn {N t₁ t₂ w : ℕ} (ht : t₁ ≤ t₂) :
    LocalOracleGate N t₁ w → LocalOracleGate N t₂ w
  | .const b => .const b
  | .var i => .var i
  | .not a => .not a
  | .and a b => .and a b
  | .or a b => .or a b
  | .oracle k O ws => .oracle ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.add_le_add_right ht 1)⟩ O ws

theorem LocalOracleGate.eval_weakenFanIn {N t₁ t₂ w : ℕ} (ht : t₁ ≤ t₂)
    (x : Fin N → Bool) (wires : Fin w → Bool) (g : LocalOracleGate N t₁ w) :
    (g.weakenFanIn ht).eval x wires = g.eval x wires := by
  cases g <;> rfl

/-- Embed a standard straight-line gate `SLGate w` into `LocalOracleGate N 0 w`. -/
def slGateToLocalOracle {N w : ℕ} : SLGate w → LocalOracleGate N 0 w
  | .const b => .const b
  | .not a => .not a
  | .and a b => .and a b
  | .or a b => .or a b

theorem eval_slGateToLocalOracle {N w : ℕ} (x : Fin N → Bool) (wires : Fin w → Bool)
    (g : SLGate w) :
    (slGateToLocalOracle (N := N) g).eval x wires = g.eval wires := by
  cases g <;> rfl

/-- A concrete DAG circuit on `N` Boolean inputs with `size` gates and oracle gates of
fan-in at most `t`. Wires `0, ..., N - 1` carry the `N` input bits; gate `j : Fin size`
produces wire `N + j` from wires `0, ..., N + j - 1`; `output` selects the output wire. -/
structure LocalOracleCircuit (N t : ℕ) where
  /-- Total number of gates (standard + oracle). -/
  size : ℕ
  /-- The sequence of gates in topological order. -/
  gates : ∀ j : Fin size, LocalOracleGate N t (N + j.val)
  /-- The designated output wire. -/
  output : Fin (N + size)

/-- Evaluate the first `N + m` wires of a local oracle gate sequence on input `x`. -/
def evalLocalWires {N t k : ℕ}
    (gates : ∀ j : Fin k, LocalOracleGate N t (N + j.val))
    (x : Fin N → Bool) : (m : ℕ) → (hm : m ≤ k) → Fin (N + m) → Bool
  | 0, _, i => x (i.cast (Nat.add_zero N))
  | m + 1, hm, i =>
    if h : i.val < N + m then
      evalLocalWires gates x m (Nat.le_of_succ_le hm) ⟨i.val, h⟩
    else
      (gates ⟨m, hm⟩).eval x (evalLocalWires gates x m (Nat.le_of_succ_le hm))

/-- Evaluate a local oracle circuit on an `N`-bit input `x : Fin N → Bool`. -/
def LocalOracleCircuit.eval {N t : ℕ} (C : LocalOracleCircuit N t) (x : Fin N → Bool) : Bool :=
  evalLocalWires C.gates x C.size le_rfl C.output

/-- Maximum oracle fan-in occurring in `C`. -/
def LocalOracleCircuit.oracleFanIn {N t : ℕ} (C : LocalOracleCircuit N t) : ℕ :=
  Finset.univ.sup (fun j : Fin C.size => (C.gates j).fanIn)

theorem LocalOracleCircuit.oracleFanIn_le {N t : ℕ} (C : LocalOracleCircuit N t) :
    C.oracleFanIn ≤ t := by
  unfold LocalOracleCircuit.oracleFanIn
  exact Finset.sup_le (fun j _ => (C.gates j).fanIn_le)

/-- Number of oracle gates in `C`. -/
def LocalOracleCircuit.oracleCount {N t : ℕ} (C : LocalOracleCircuit N t) : ℕ :=
  (Finset.univ.filter (fun j : Fin C.size => (C.gates j).isOracle = true)).card

theorem LocalOracleCircuit.oracleCount_le_size {N t : ℕ} (C : LocalOracleCircuit N t) :
    C.oracleCount ≤ C.size := by
  unfold LocalOracleCircuit.oracleCount
  calc
    (Finset.univ.filter (fun j : Fin C.size => (C.gates j).isOracle = true)).card
      ≤ (Finset.univ : Finset (Fin C.size)).card := Finset.card_filter_le _ _
    _ = C.size := Fintype.card_fin C.size

/-- A Boolean function `F : (Fin N → Bool) → Bool` has a `[t, s]`-local oracle circuit. -/
def HasLocalOracleSize (N t s : ℕ) (F : (Fin N → Bool) → Bool) : Prop :=
  ∃ C : LocalOracleCircuit N t, C.size ≤ s ∧ C.eval = F

/-- **CHOPRS Definition 1 (`[t, s]`-Local Oracle Circuits)**:
A family of Boolean functions `F` belongs to `InLocalOracleSize t s` iff for every input
length `N`, `F N` is computed by a local oracle circuit of oracle fan-in `≤ t N` and size
`≤ s N`. -/
def InLocalOracleSize (t s : ℕ → ℕ) (F : ∀ N, (Fin N → Bool) → Bool) : Prop :=
  ∀ N, HasLocalOracleSize N (t N) (s N) (F N)

/-! ### Wire-Stability Helpers for Local Oracle Circuits -/

lemma evalLocalWires_prefix {N t k₁ k₂ : ℕ}
    (g₁ : ∀ j : Fin k₁, LocalOracleGate N t (N + j.val))
    (g₂ : ∀ j : Fin k₂, LocalOracleGate N t (N + j.val))
    (x : Fin N → Bool) :
    ∀ (m : ℕ) (hm₁ : m ≤ k₁) (hm₂ : m ≤ k₂),
      (∀ (j : ℕ) (hj : j < m),
        g₁ ⟨j, Nat.lt_of_lt_of_le hj hm₁⟩ = g₂ ⟨j, Nat.lt_of_lt_of_le hj hm₂⟩) →
      evalLocalWires g₁ x m hm₁ = evalLocalWires g₂ x m hm₂
  | 0, _, _, _ => by
    funext i
    rfl
  | m + 1, hm₁, hm₂, hAgree => by
    have ih := evalLocalWires_prefix g₁ g₂ x m (Nat.le_of_succ_le hm₁) (Nat.le_of_succ_le hm₂)
      (fun j hj => hAgree j (Nat.lt_succ_of_lt hj))
    funext i
    simp only [evalLocalWires]
    split_ifs with h
    · exact congrFun ih ⟨i.val, h⟩
    · have hg : g₁ ⟨m, hm₁⟩ = g₂ ⟨m, hm₂⟩ := hAgree m (Nat.lt_succ_self m)
      rw [hg, ih]

lemma evalLocalWires_stable {N t k : ℕ}
    (gates : ∀ j : Fin k, LocalOracleGate N t (N + j.val))
    (x : Fin N → Bool) :
    ∀ {m₁ m₂ : ℕ} (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ k)
      (i : Fin (N + m₂)) (hi : i.val < N + m₁),
      evalLocalWires gates x m₂ hm₂ i =
        evalLocalWires gates x m₁ (le_trans hm₁₂ hm₂) ⟨i.val, hi⟩
  | m₁, 0, hm₁₂, hm₂, i, hi => by
    have hm0 : m₁ = 0 := Nat.eq_zero_of_le_zero hm₁₂
    subst hm0
    rfl
  | m₁, m₂ + 1, hm₁₂, hm₂, i, hi => by
    by_cases hEq : m₁ = m₂ + 1
    · subst hEq
      rfl
    · have hlt : m₁ ≤ m₂ := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hm₁₂ hEq)
      have hi' : i.val < N + m₂ := Nat.lt_of_lt_of_le hi (Nat.add_le_add_left hlt N)
      simp only [evalLocalWires, hi', ↓reduceDIte]
      exact evalLocalWires_stable gates x hlt (Nat.le_of_succ_le hm₂) ⟨i.val, hi'⟩ hi

lemma evalLocalWires_last {N t k : ℕ}
    (gates : ∀ j : Fin k, LocalOracleGate N t (N + j.val))
    (x : Fin N → Bool) (m : ℕ) (hm : m + 1 ≤ k) :
    evalLocalWires gates x (m + 1) hm ⟨N + m, Nat.lt_succ_self (N + m)⟩ =
      (gates ⟨m, hm⟩).eval x (evalLocalWires gates x m (Nat.le_of_succ_le hm)) := by
  simp [evalLocalWires]

lemma evalLocalWires_input {N t k : ℕ}
    (gates : ∀ j : Fin k, LocalOracleGate N t (N + j.val))
    (x : Fin N → Bool) (m : ℕ) (hm : m ≤ k) (i : Fin N) :
    evalLocalWires gates x m hm ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right N m)⟩ =
      x i := by
  have h := evalLocalWires_stable gates x (Nat.zero_le m) hm
    ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right N m)⟩
    (by simp [i.isLt])
  rw [h]
  rfl

/-! ### Embedding Standard Circuits & Weakening Oracle Fan-In -/

/-- Weaken the fan-in bound of a local oracle circuit from `t₁` to `t₂ ≥ t₁`. -/
def LocalOracleCircuit.weakenFanIn {N t₁ t₂ : ℕ} (ht : t₁ ≤ t₂)
    (C : LocalOracleCircuit N t₁) : LocalOracleCircuit N t₂ where
  size := C.size
  gates j := (C.gates j).weakenFanIn ht
  output := C.output

private lemma evalLocalWires_weakenFanIn {N t₁ t₂ k : ℕ} (ht : t₁ ≤ t₂)
    (gates : ∀ j : Fin k, LocalOracleGate N t₁ (N + j.val))
    (x : Fin N → Bool) :
    ∀ (m : ℕ) (hm : m ≤ k),
      evalLocalWires (fun j => (gates j).weakenFanIn ht) x m hm =
        evalLocalWires gates x m hm
  | 0, _ => by
    funext i
    rfl
  | m + 1, hm => by
    have ih := evalLocalWires_weakenFanIn ht gates x m (Nat.le_of_succ_le hm)
    funext i
    simp only [evalLocalWires]
    split_ifs with h
    · exact congrFun ih ⟨i.val, h⟩
    · rw [ih, LocalOracleGate.eval_weakenFanIn]

theorem LocalOracleCircuit.eval_weakenFanIn {N t₁ t₂ : ℕ} (ht : t₁ ≤ t₂)
    (C : LocalOracleCircuit N t₁) :
    (C.weakenFanIn ht).eval = C.eval := by
  funext x
  exact congrFun (evalLocalWires_weakenFanIn ht C.gates x C.size le_rfl) C.output

theorem HasLocalOracleSize.mono {N t₁ t₂ s₁ s₂ : ℕ} {F : (Fin N → Bool) → Bool}
    (h : HasLocalOracleSize N t₁ s₁ F) (ht : t₁ ≤ t₂) (hs : s₁ ≤ s₂) :
    HasLocalOracleSize N t₂ s₂ F := by
  rcases h with ⟨C, hSize, hEval⟩
  exact ⟨C.weakenFanIn ht, le_trans hSize hs, by rw [C.eval_weakenFanIn ht, hEval]⟩

/-- Embed a standard straight-line Boolean circuit `SLCircuit N` into `LocalOracleCircuit N 0`
with the exact same size and semantics. -/
def slCircuitToLocalOracle {N : ℕ} (c : SLCircuit N) : LocalOracleCircuit N 0 where
  size := c.size
  gates j := slGateToLocalOracle (c.body.gates j)
  output := c.body.output

private lemma evalLocalWires_slCircuitToLocalOracle {N k : ℕ}
    (gates : ∀ j : Fin k, SLGate (N + j.val)) (x : Fin N → Bool) :
    ∀ (m : ℕ) (hm : m ≤ k),
      evalLocalWires (fun j => slGateToLocalOracle (N := N) (gates j)) x m hm =
        evalSLWires gates x m hm
  | 0, _ => by
    funext i
    rfl
  | m + 1, hm => by
    have ih := evalLocalWires_slCircuitToLocalOracle gates x m (Nat.le_of_succ_le hm)
    funext i
    simp only [evalLocalWires, evalSLWires]
    split_ifs with h
    · exact congrFun ih ⟨i.val, h⟩
    · rw [ih, eval_slGateToLocalOracle]

/-- **Standard circuits embed into `[0, s]`-local oracle circuits** with identical size and
evaluation. -/
theorem standard_embeds_localOracle {N : ℕ} (c : SLCircuit N) :
    (slCircuitToLocalOracle c).size = c.size ∧
    (slCircuitToLocalOracle c).oracleFanIn = 0 ∧
    (slCircuitToLocalOracle c).eval = c.eval := by
  refine ⟨rfl, Nat.eq_zero_of_le_zero (slCircuitToLocalOracle c).oracleFanIn_le, ?_⟩
  funext x
  exact congrFun (evalLocalWires_slCircuitToLocalOracle c.body.gates x c.size le_rfl) c.body.output

theorem hasCircuitSize_implies_hasLocalOracleSize {N t s : ℕ} {F : (Fin N → Bool) → Bool}
    (h : HasCircuitSize N s F) : HasLocalOracleSize N t s F := by
  rcases h with ⟨c, hSize, hEval⟩
  have ⟨hSz, _, hEv⟩ := standard_embeds_localOracle c
  exact HasLocalOracleSize.mono
    ⟨slCircuitToLocalOracle c, by rw [hSz]; exact hSize, by rw [hEv]; exact hEval⟩
    (Nat.zero_le t) le_rfl

/-! ### Closure Properties of Local Oracle Circuits -/

/-- Append a single gate onto a bare gate sequence. -/
def snocLocalGates {N t s : ℕ}
    (gates : ∀ j : Fin s, LocalOracleGate N t (N + j.val))
    (g : LocalOracleGate N t (N + s)) :
    ∀ j : Fin (s + 1), LocalOracleGate N t (N + j.val) :=
  fun j =>
    if h : j.val < s then
      gates ⟨j.val, h⟩
    else
      g.castWires (by omega)

private lemma evalLocalWires_snocLocalGates_prefix {N t s : ℕ}
    (gates : ∀ j : Fin s, LocalOracleGate N t (N + j.val))
    (g : LocalOracleGate N t (N + s)) (x : Fin N → Bool) :
    evalLocalWires (snocLocalGates gates g) x s (Nat.le_succ s) =
      evalLocalWires gates x s le_rfl := by
  apply evalLocalWires_prefix
  intro j hj
  simp [snocLocalGates, hj]

private lemma evalLocalWires_snocLocalGates_last {N t s : ℕ}
    (gates : ∀ j : Fin s, LocalOracleGate N t (N + j.val))
    (g : LocalOracleGate N t (N + s)) (x : Fin N → Bool) :
    evalLocalWires (snocLocalGates gates g) x (s + 1) le_rfl ⟨N + s, Nat.lt_succ_self (N + s)⟩ =
      g.eval x (evalLocalWires gates x s le_rfl) := by
  rw [evalLocalWires_last]
  have hGate : snocLocalGates gates g ⟨s, Nat.lt_succ_self s⟩ = g := by
    simp [snocLocalGates, LocalOracleGate.castWires_rfl]
  rw [hGate, evalLocalWires_snocLocalGates_prefix]

/-- Append one gate `g` to a local oracle circuit and make the new gate its output. -/
def LocalOracleCircuit.snoc {N t : ℕ} (C : LocalOracleCircuit N t)
    (g : LocalOracleGate N t (N + C.size)) : LocalOracleCircuit N t where
  size := C.size + 1
  gates := snocLocalGates C.gates g
  output := ⟨N + C.size, Nat.lt_succ_self (N + C.size)⟩

theorem LocalOracleCircuit.eval_snoc {N t : ℕ} (C : LocalOracleCircuit N t)
    (g : LocalOracleGate N t (N + C.size)) (x : Fin N → Bool) :
    (C.snoc g).eval x = g.eval x (evalLocalWires C.gates x C.size le_rfl) :=
  evalLocalWires_snocLocalGates_last C.gates g x

theorem LocalOracleCircuit.oracleCount_snoc_nonOracle {N t : ℕ} (C : LocalOracleCircuit N t)
    (g : LocalOracleGate N t (N + C.size)) (hg : g.isOracle = false) :
    (C.snoc g).oracleCount = C.oracleCount := by
  unfold LocalOracleCircuit.oracleCount
  change (Finset.univ.filter (fun j : Fin (C.size + 1) =>
    (snocLocalGates C.gates g j).isOracle = true)).card = _
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  have hLast : (snocLocalGates C.gates g (Fin.last C.size)).isOracle = false := by
    simp [snocLocalGates, Fin.last, LocalOracleGate.castWires_rfl, hg]
  simp only [hLast, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp [snocLocalGates, j.isLt]

/-- Helper: remap a wire index `u : Fin (M + p)` into `Fin (N + (s₁ + p))` via an input map
`φ : Fin M → Fin (N + s₁)`. -/
def remapWire {N M s₁ p : ℕ} (φ : Fin M → Fin (N + s₁)) (u : Fin (M + p)) :
    Fin (N + (s₁ + p)) :=
  if h : u.val < M then
    ⟨(φ ⟨u.val, h⟩).val, Nat.lt_of_lt_of_le (φ ⟨u.val, h⟩).isLt (by omega)⟩
  else
    ⟨N + s₁ + (u.val - M), by omega⟩

/-- Remap a single `LocalOracleGate M t (M + p)` into `LocalOracleGate N t (N + (s₁ + p))`
using an input wire map `φ : Fin M → Fin (N + s₁)`. -/
def LocalOracleGate.remap {N M t s₁ p : ℕ} (φ : Fin M → Fin (N + s₁)) :
    LocalOracleGate M t (M + p) → LocalOracleGate N t (N + (s₁ + p))
  | .const b => .const b
  | .var i =>
    let w : Fin (N + (s₁ + p)) := ⟨(φ i).val, Nat.lt_of_lt_of_le (φ i).isLt (by omega)⟩
    .or w w
  | .not a => .not (remapWire φ a)
  | .and a b => .and (remapWire φ a) (remapWire φ b)
  | .or a b => .or (remapWire φ a) (remapWire φ b)
  | .oracle k O ws => .oracle k O (fun u => remapWire φ (ws u))

theorem LocalOracleGate.isOracle_remap {N M t s₁ p : ℕ} (φ : Fin M → Fin (N + s₁))
    (g : LocalOracleGate M t (M + p)) :
    (g.remap φ).isOracle = g.isOracle := by
  cases g <;> rfl

/-- Append a circuit `C₂ : LocalOracleCircuit M t` onto a bare gate sequence `g₁` of length `s₁`,
routing `C₂`'s `M` inputs from wires `φ : Fin M → Fin (N + s₁)`. -/
def appendDAG {N M t : ℕ} (s₁ : ℕ)
    (g₁ : ∀ j : Fin s₁, LocalOracleGate N t (N + j.val))
    (C₂ : LocalOracleCircuit M t) (φ : Fin M → Fin (N + s₁)) :
    ∀ j : Fin (s₁ + C₂.size), LocalOracleGate N t (N + j.val) :=
  fun j =>
    if h : j.val < s₁ then
      g₁ ⟨j.val, h⟩
    else
      ((C₂.gates ⟨j.val - s₁, by omega⟩).remap φ).castWires (by dsimp only; omega)

private lemma evalLocalWires_appendDAG_left {N M t s₁ : ℕ}
    (g₁ : ∀ j : Fin s₁, LocalOracleGate N t (N + j.val))
    (C₂ : LocalOracleCircuit M t) (φ : Fin M → Fin (N + s₁)) (x : Fin N → Bool) :
    evalLocalWires (appendDAG s₁ g₁ C₂ φ) x s₁ (Nat.le_add_right _ _) =
      evalLocalWires g₁ x s₁ le_rfl := by
  apply evalLocalWires_prefix
  intro j hj
  simp [appendDAG, hj]

private lemma castWires_remap_congr {N M t s₁ p q : ℕ}
    (C₂ : LocalOracleCircuit M t) (φ : Fin M → Fin (N + s₁))
    (hp : p < C₂.size) (hq : q < C₂.size) (heq : q = p) (hw : N + (s₁ + q) = N + (s₁ + p)) :
    ((C₂.gates ⟨q, hq⟩).remap φ).castWires hw = (C₂.gates ⟨p, hp⟩).remap φ := by
  subst heq
  rfl

private lemma appendDAG_natAdd {N M t s₁ : ℕ}
    (g₁ : ∀ j : Fin s₁, LocalOracleGate N t (N + j.val))
    (C₂ : LocalOracleCircuit M t) (φ : Fin M → Fin (N + s₁))
    (p : ℕ) (hp : p < C₂.size) :
    appendDAG s₁ g₁ C₂ φ ⟨s₁ + p, Nat.add_lt_add_left hp s₁⟩ =
      (C₂.gates ⟨p, hp⟩).remap φ := by
  have hNot : ¬ (s₁ + p < s₁) := by omega
  simp only [appendDAG, hNot, ↓reduceDIte]
  exact castWires_remap_congr C₂ φ hp _ (Nat.add_sub_cancel_left s₁ p) _

private lemma evalLocalWires_appendDAG_right {N M t s₁ : ℕ}
    (g₁ : ∀ j : Fin s₁, LocalOracleGate N t (N + j.val))
    (C₂ : LocalOracleCircuit M t) (φ : Fin M → Fin (N + s₁)) (x : Fin N → Bool) :
    ∀ (p : ℕ) (hp : p ≤ C₂.size) (u : Fin (M + p)),
      evalLocalWires (appendDAG s₁ g₁ C₂ φ) x (s₁ + p)
          (Nat.add_le_add_left hp s₁) (remapWire φ u) =
        evalLocalWires C₂.gates (fun i => evalLocalWires g₁ x s₁ le_rfl (φ i)) p hp u
  | 0, hp, u => by
    have hu : u.val < M := by simp
    have hMap : remapWire φ u =
        ⟨(φ ⟨u.val, hu⟩).val, Nat.lt_of_lt_of_le (φ ⟨u.val, hu⟩).isLt (by omega)⟩ := by
      simp [remapWire, hu]
    rw [hMap]
    change evalLocalWires (appendDAG s₁ g₁ C₂ φ) x s₁ (Nat.le_add_right s₁ C₂.size)
      ⟨(φ ⟨u.val, hu⟩).val, (φ ⟨u.val, hu⟩).isLt⟩ = _
    rw [evalLocalWires_appendDAG_left]
    rfl
  | p + 1, hp, u => by
    have ih := evalLocalWires_appendDAG_right g₁ C₂ φ x p (Nat.le_of_succ_le hp)
    by_cases hu : u.val < M + p
    · have hLt : (remapWire φ u).val < N + (s₁ + p) := by
        unfold remapWire
        split_ifs with hM
        · exact Nat.lt_of_lt_of_le (φ ⟨u.val, hM⟩).isLt (by omega)
        · dsimp only; omega
      have hStab :
          evalLocalWires (appendDAG s₁ g₁ C₂ φ) x (s₁ + (p + 1))
            (Nat.add_le_add_left hp s₁) (remapWire φ u) =
          evalLocalWires (appendDAG s₁ g₁ C₂ φ) x (s₁ + p)
            (Nat.add_le_add_left (Nat.le_of_succ_le hp) s₁) ⟨(remapWire φ u).val, hLt⟩ :=
        evalLocalWires_stable (appendDAG s₁ g₁ C₂ φ) x (Nat.le_succ (s₁ + p))
          (Nat.add_le_add_left hp s₁) (remapWire φ u) hLt
      rw [hStab]
      have hMapEq : (⟨(remapWire φ u).val, hLt⟩ : Fin (N + (s₁ + p))) =
          remapWire φ ⟨u.val, hu⟩ := by
        ext
        simp only [remapWire]
        split_ifs <;> rfl
      rw [hMapEq, ih ⟨u.val, hu⟩]
      simp [evalLocalWires, hu]
    · have hNotM : ¬ u.val < M := by omega
      have hMap : remapWire φ u = ⟨N + (s₁ + p), by omega⟩ := by
        ext
        simp [remapWire, hNotM]
        omega
      rw [hMap]
      have hLast := evalLocalWires_last (appendDAG s₁ g₁ C₂ φ) x (s₁ + p)
        (Nat.add_le_add_left hp s₁)
      change evalLocalWires (appendDAG s₁ g₁ C₂ φ) x ((s₁ + p) + 1)
          (Nat.add_le_add_left hp s₁) ⟨N + (s₁ + p), Nat.lt_succ_self _⟩ = _
      rw [hLast, appendDAG_natAdd g₁ C₂ φ p hp]
      simp only [evalLocalWires, hu, ↓reduceDIte]
      cases hg : C₂.gates ⟨p, hp⟩ with
      | const b => rfl
      | var i =>
        simp only [LocalOracleGate.remap, LocalOracleGate.eval, Bool.or_self]
        rw [evalLocalWires_stable (appendDAG s₁ g₁ C₂ φ) x (Nat.le_add_right s₁ p)
          (Nat.le_of_succ_le (Nat.add_le_add_left hp s₁)) _ (φ i).isLt]
        rw [evalLocalWires_appendDAG_left]
      | not a => simp only [LocalOracleGate.remap, LocalOracleGate.eval, ih a]
      | and a b => simp only [LocalOracleGate.remap, LocalOracleGate.eval, ih a, ih b]
      | or a b => simp only [LocalOracleGate.remap, LocalOracleGate.eval, ih a, ih b]
      | oracle k O ws =>
        simp only [LocalOracleGate.remap, LocalOracleGate.eval]
        congr 1
        funext v
        exact ih (ws v)

/-- Append a circuit `C₂ : LocalOracleCircuit M t` onto an existing circuit
`C₁ : LocalOracleCircuit N t`, routing `C₂`'s `M` inputs from wires `φ : Fin M → Fin (N + C₁.size)`
of `C₁`. -/
def LocalOracleCircuit.appendRemapped {N M t : ℕ}
    (C₁ : LocalOracleCircuit N t) (C₂ : LocalOracleCircuit M t)
    (φ : Fin M → Fin (N + C₁.size)) : LocalOracleCircuit N t where
  size := C₁.size + C₂.size
  gates := appendDAG C₁.size C₁.gates C₂ φ
  output := remapWire φ C₂.output

private lemma evalLocalWires_snoc_old {N t : ℕ} (C : LocalOracleCircuit N t)
    (g : LocalOracleGate N t (N + C.size)) (x : Fin N → Bool)
    (i : Fin (N + (C.size + 1))) (hi : i.val < N + C.size) :
    evalLocalWires (C.snoc g).gates x (C.size + 1) le_rfl i =
      evalLocalWires C.gates x C.size le_rfl ⟨i.val, hi⟩ := by
  change evalLocalWires (snocLocalGates C.gates g) x (C.size + 1) le_rfl i = _
  rw [evalLocalWires_stable (snocLocalGates C.gates g) x (Nat.le_succ C.size) le_rfl i hi]
  exact congrFun (evalLocalWires_snocLocalGates_prefix C.gates g x) ⟨i.val, hi⟩

private lemma evalLocalWires_appendRemapped_old {N M t : ℕ}
    (C₁ : LocalOracleCircuit N t) (C₂ : LocalOracleCircuit M t)
    (φ : Fin M → Fin (N + C₁.size)) (x : Fin N → Bool)
    (i : Fin (N + (C₁.size + C₂.size))) (hi : i.val < N + C₁.size) :
    evalLocalWires (C₁.appendRemapped C₂ φ).gates x (C₁.size + C₂.size) le_rfl i =
      evalLocalWires C₁.gates x C₁.size le_rfl ⟨i.val, hi⟩ := by
  change evalLocalWires (appendDAG C₁.size C₁.gates C₂ φ) x (C₁.size + C₂.size) le_rfl i = _
  rw [evalLocalWires_stable (appendDAG C₁.size C₁.gates C₂ φ) x (Nat.le_add_right _ _) le_rfl i hi]
  exact congrFun (evalLocalWires_appendDAG_left C₁.gates C₂ φ x) ⟨i.val, hi⟩

theorem LocalOracleCircuit.eval_appendRemapped {N M t : ℕ}
    (C₁ : LocalOracleCircuit N t) (C₂ : LocalOracleCircuit M t)
    (φ : Fin M → Fin (N + C₁.size)) (x : Fin N → Bool) :
    (C₁.appendRemapped C₂ φ).eval x =
      C₂.eval (fun i => evalLocalWires C₁.gates x C₁.size le_rfl (φ i)) :=
  evalLocalWires_appendDAG_right C₁.gates C₂ φ x C₂.size le_rfl C₂.output

theorem LocalOracleCircuit.oracleCount_appendRemapped {N M t : ℕ}
    (C₁ : LocalOracleCircuit N t) (C₂ : LocalOracleCircuit M t)
    (φ : Fin M → Fin (N + C₁.size)) :
    (C₁.appendRemapped C₂ φ).oracleCount = C₁.oracleCount + C₂.oracleCount := by
  unfold LocalOracleCircuit.oracleCount
  change (Finset.univ.filter (fun j : Fin (C₁.size + C₂.size) =>
    (appendDAG C₁.size C₁.gates C₂ φ j).isOracle = true)).card = _
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [appendDAG, Fin.castAdd, j.isLt]
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    have hOr : (appendDAG C₁.size C₁.gates C₂ φ (Fin.natAdd C₁.size j)).isOracle =
        (C₂.gates j).isOracle := by
      change (appendDAG C₁.size C₁.gates C₂ φ ⟨C₁.size + j.val, Nat.add_lt_add_left j.isLt _⟩).isOracle = _
      rw [appendDAG_natAdd C₁.gates C₂ φ j.val j.isLt, LocalOracleGate.isOracle_remap]
    simp [hOr]

/-- Constant local oracle circuit (size 1, 0 oracle gates). -/
def LocalOracleCircuit.const (N t : ℕ) (b : Bool) : LocalOracleCircuit N t where
  size := 1
  gates _ := .const b
  output := ⟨N, Nat.lt_succ_self N⟩

theorem LocalOracleCircuit.eval_const (N t : ℕ) (b : Bool) (x : Fin N → Bool) :
    (LocalOracleCircuit.const N t b).eval x = b := by
  simp [LocalOracleCircuit.eval, LocalOracleCircuit.const, evalLocalWires, LocalOracleGate.eval]

theorem LocalOracleCircuit.oracleCount_const (N t : ℕ) (b : Bool) :
    (LocalOracleCircuit.const N t b).oracleCount = 0 := by
  simp [LocalOracleCircuit.oracleCount, LocalOracleCircuit.const, LocalOracleGate.isOracle]

/-- Negation closure for `LocalOracleCircuit` (`size = C.size + 1`). -/
def LocalOracleCircuit.not {N t : ℕ} (C : LocalOracleCircuit N t) : LocalOracleCircuit N t :=
  C.snoc (.not C.output)

theorem LocalOracleCircuit.eval_not {N t : ℕ} (C : LocalOracleCircuit N t) (x : Fin N → Bool) :
    C.not.eval x = !C.eval x := by
  unfold LocalOracleCircuit.not
  rw [LocalOracleCircuit.eval_snoc]
  rfl

theorem HasLocalOracleSize.not {N t s : ℕ} {F : (Fin N → Bool) → Bool}
    (h : HasLocalOracleSize N t s F) :
    HasLocalOracleSize N t (s + 1) (fun x => !F x) := by
  rcases h with ⟨C, hSize, hEval⟩
  refine ⟨C.not, by simp [LocalOracleCircuit.not, LocalOracleCircuit.snoc]; omega, ?_⟩
  funext x
  rw [C.eval_not, hEval]

/-- Input-identity wire map `Fin N → Fin (N + s)` pointing to the original input wires. -/
def inputWireMap (N s : ℕ) : Fin N → Fin (N + s) :=
  fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right N s)⟩

/-- Conjunction closure for `LocalOracleCircuit` (`size = C₁.size + C₂.size + 1`). -/
def LocalOracleCircuit.and {N t : ℕ} (C₁ C₂ : LocalOracleCircuit N t) : LocalOracleCircuit N t :=
  let combined := C₁.appendRemapped C₂ (inputWireMap N C₁.size)
  let w₁ : Fin (N + (C₁.size + C₂.size)) :=
    ⟨C₁.output.val, Nat.lt_of_lt_of_le C₁.output.isLt (by omega)⟩
  let w₂ : Fin (N + (C₁.size + C₂.size)) := combined.output
  combined.snoc (.and w₁ w₂)

theorem LocalOracleCircuit.size_and {N t : ℕ} (C₁ C₂ : LocalOracleCircuit N t) :
    (C₁.and C₂).size = C₁.size + C₂.size + 1 := rfl

theorem LocalOracleCircuit.oracleCount_and {N t : ℕ} (C₁ C₂ : LocalOracleCircuit N t) :
    (C₁.and C₂).oracleCount = C₁.oracleCount + C₂.oracleCount := by
  unfold LocalOracleCircuit.and
  rw [LocalOracleCircuit.oracleCount_snoc_nonOracle _ _ rfl]
  exact LocalOracleCircuit.oracleCount_appendRemapped C₁ C₂ (inputWireMap N C₁.size)

theorem LocalOracleCircuit.eval_and {N t : ℕ} (C₁ C₂ : LocalOracleCircuit N t) (x : Fin N → Bool) :
    (C₁.and C₂).eval x = (C₁.eval x && C₂.eval x) := by
  unfold LocalOracleCircuit.and
  rw [LocalOracleCircuit.eval_snoc]
  simp only [LocalOracleGate.eval]
  have h1 :
      evalLocalWires (C₁.appendRemapped C₂ (inputWireMap N C₁.size)).gates x
        (C₁.appendRemapped C₂ (inputWireMap N C₁.size)).size le_rfl
        ⟨C₁.output.val, Nat.lt_of_lt_of_le C₁.output.isLt
          (Nat.add_le_add_left (Nat.le_add_right C₁.size C₂.size) N)⟩ = C₁.eval x := by
    exact evalLocalWires_appendRemapped_old C₁ C₂ (inputWireMap N C₁.size) x _ C₁.output.isLt
  have h2 :
      evalLocalWires (C₁.appendRemapped C₂ (inputWireMap N C₁.size)).gates x
        (C₁.appendRemapped C₂ (inputWireMap N C₁.size)).size le_rfl
        (C₁.appendRemapped C₂ (inputWireMap N C₁.size)).output = C₂.eval x := by
    change (C₁.appendRemapped C₂ (inputWireMap N C₁.size)).eval x = C₂.eval x
    rw [LocalOracleCircuit.eval_appendRemapped]
    congr 1
    funext i
    exact evalLocalWires_input C₁.gates x C₁.size le_rfl i
  exact congrArg₂ (· && ·) h1 h2

theorem HasLocalOracleSize.and {N t s₁ s₂ : ℕ} {F₁ F₂ : (Fin N → Bool) → Bool}
    (h₁ : HasLocalOracleSize N t s₁ F₁) (h₂ : HasLocalOracleSize N t s₂ F₂) :
    HasLocalOracleSize N t (s₁ + s₂ + 1) (fun x => F₁ x && F₂ x) := by
  rcases h₁ with ⟨C₁, hs₁, he₁⟩
  rcases h₂ with ⟨C₂, hs₂, he₂⟩
  refine ⟨C₁.and C₂, by rw [LocalOracleCircuit.size_and]; omega, ?_⟩
  funext x
  rw [LocalOracleCircuit.eval_and, he₁, he₂]

/-- Disjunction closure for `LocalOracleCircuit` (`size = C₁.size + C₂.size + 1`). -/
def LocalOracleCircuit.or {N t : ℕ} (C₁ C₂ : LocalOracleCircuit N t) : LocalOracleCircuit N t :=
  let combined := C₁.appendRemapped C₂ (inputWireMap N C₁.size)
  let w₁ : Fin (N + (C₁.size + C₂.size)) :=
    ⟨C₁.output.val, Nat.lt_of_lt_of_le C₁.output.isLt (by omega)⟩
  let w₂ : Fin (N + (C₁.size + C₂.size)) := combined.output
  combined.snoc (.or w₁ w₂)

theorem LocalOracleCircuit.size_or {N t : ℕ} (C₁ C₂ : LocalOracleCircuit N t) :
    (C₁.or C₂).size = C₁.size + C₂.size + 1 := rfl

theorem LocalOracleCircuit.eval_or {N t : ℕ} (C₁ C₂ : LocalOracleCircuit N t) (x : Fin N → Bool) :
    (C₁.or C₂).eval x = (C₁.eval x || C₂.eval x) := by
  unfold LocalOracleCircuit.or
  rw [LocalOracleCircuit.eval_snoc]
  simp only [LocalOracleGate.eval]
  have h1 :
      evalLocalWires (C₁.appendRemapped C₂ (inputWireMap N C₁.size)).gates x
        (C₁.appendRemapped C₂ (inputWireMap N C₁.size)).size le_rfl
        ⟨C₁.output.val, Nat.lt_of_lt_of_le C₁.output.isLt
          (Nat.add_le_add_left (Nat.le_add_right C₁.size C₂.size) N)⟩ = C₁.eval x := by
    exact evalLocalWires_appendRemapped_old C₁ C₂ (inputWireMap N C₁.size) x _ C₁.output.isLt
  have h2 :
      evalLocalWires (C₁.appendRemapped C₂ (inputWireMap N C₁.size)).gates x
        (C₁.appendRemapped C₂ (inputWireMap N C₁.size)).size le_rfl
        (C₁.appendRemapped C₂ (inputWireMap N C₁.size)).output = C₂.eval x := by
    change (C₁.appendRemapped C₂ (inputWireMap N C₁.size)).eval x = C₂.eval x
    rw [LocalOracleCircuit.eval_appendRemapped]
    congr 1
    funext i
    exact evalLocalWires_input C₁.gates x C₁.size le_rfl i
  exact congrArg₂ (· || ·) h1 h2

theorem HasLocalOracleSize.or {N t s₁ s₂ : ℕ} {F₁ F₂ : (Fin N → Bool) → Bool}
    (h₁ : HasLocalOracleSize N t s₁ F₁) (h₂ : HasLocalOracleSize N t s₂ F₂) :
    HasLocalOracleSize N t (s₁ + s₂ + 1) (fun x => F₁ x || F₂ x) := by
  rcases h₁ with ⟨C₁, hs₁, he₁⟩
  rcases h₂ with ⟨C₂, hs₂, he₂⟩
  refine ⟨C₁.or C₂, by rw [LocalOracleCircuit.size_or]; omega, ?_⟩
  funext x
  rw [LocalOracleCircuit.eval_or, he₁, he₂]

/-- Boolean 3-way majority function. -/
def boolMaj3 (a b c : Bool) : Bool :=
  (a && b) || ((a || b) && c)

/-- 3-way majority closure for `LocalOracleCircuit` (`size = C₁.size + C₂.size + C₃.size + 4`). -/
def LocalOracleCircuit.majority {N t : ℕ} (C₁ C₂ C₃ : LocalOracleCircuit N t) :
    LocalOracleCircuit N t :=
  let c12 := C₁.appendRemapped C₂ (inputWireMap N C₁.size)
  let c123 := c12.appendRemapped C₃ (inputWireMap N c12.size)
  let s := c123.size
  let w₁ : Fin (N + s) := ⟨C₁.output.val, Nat.lt_of_lt_of_le C₁.output.isLt (by
    simp only [s, c123, c12, LocalOracleCircuit.appendRemapped]; omega)⟩
  let w₂ : Fin (N + s) := ⟨c12.output.val, Nat.lt_of_lt_of_le c12.output.isLt (by
    simp only [s, c123, LocalOracleCircuit.appendRemapped]; omega)⟩
  let w₃ : Fin (N + s) := c123.output
  let g1 := c123.snoc (.and w₁ w₂)
  let g2 := g1.snoc (.or ⟨w₁.val, Nat.lt_succ_of_lt w₁.isLt⟩ ⟨w₂.val, Nat.lt_succ_of_lt w₂.isLt⟩)
  let g3 := g2.snoc (.and ⟨N + (s + 1), Nat.lt_succ_self _⟩
    ⟨w₃.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt w₃.isLt)⟩)
  g3.snoc (.or ⟨N + s, by simp only [g3, g2, g1, LocalOracleCircuit.snoc]; omega⟩
    ⟨N + (s + 2), Nat.lt_succ_self _⟩)

theorem LocalOracleCircuit.size_majority {N t : ℕ} (C₁ C₂ C₃ : LocalOracleCircuit N t) :
    (C₁.majority C₂ C₃).size = C₁.size + C₂.size + C₃.size + 4 := by
  simp [LocalOracleCircuit.majority, LocalOracleCircuit.snoc, LocalOracleCircuit.appendRemapped]

theorem LocalOracleCircuit.eval_majority {N t : ℕ} (C₁ C₂ C₃ : LocalOracleCircuit N t)
    (x : Fin N → Bool) :
    (C₁.majority C₂ C₃).eval x = boolMaj3 (C₁.eval x) (C₂.eval x) (C₃.eval x) := by
  unfold LocalOracleCircuit.majority
  set c12 := C₁.appendRemapped C₂ (inputWireMap N C₁.size)
  set c123 := c12.appendRemapped C₃ (inputWireMap N c12.size)
  set s := c123.size
  set w₁ : Fin (N + s) := ⟨C₁.output.val, Nat.lt_of_lt_of_le C₁.output.isLt (by
    simp only [s, c123, c12, LocalOracleCircuit.appendRemapped]; omega)⟩
  set w₂ : Fin (N + s) := ⟨c12.output.val, Nat.lt_of_lt_of_le c12.output.isLt (by
    simp only [s, c123, LocalOracleCircuit.appendRemapped]; omega)⟩
  set w₃ : Fin (N + s) := c123.output
  set g1 := c123.snoc (.and w₁ w₂)
  set g2 := g1.snoc (.or ⟨w₁.val, Nat.lt_succ_of_lt w₁.isLt⟩ ⟨w₂.val, Nat.lt_succ_of_lt w₂.isLt⟩)
  set g3 := g2.snoc (.and ⟨N + (s + 1), Nat.lt_succ_self _⟩
    ⟨w₃.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt w₃.isLt)⟩)
  have hw1 : evalLocalWires c123.gates x c123.size le_rfl w₁ = C₁.eval x := by
    have h1 := evalLocalWires_appendRemapped_old c12 C₃ (inputWireMap N c12.size) x w₁
      (Nat.lt_of_lt_of_le C₁.output.isLt (Nat.add_le_add_left (Nat.le_add_right _ _) N))
    have h2 := evalLocalWires_appendRemapped_old C₁ C₂ (inputWireMap N C₁.size) x
      ⟨C₁.output.val, Nat.lt_of_lt_of_le C₁.output.isLt (Nat.add_le_add_left (Nat.le_add_right _ _) N)⟩
      C₁.output.isLt
    exact h1.trans h2
  have hw2 : evalLocalWires c123.gates x c123.size le_rfl w₂ = C₂.eval x := by
    have h1 := evalLocalWires_appendRemapped_old c12 C₃ (inputWireMap N c12.size) x w₂ c12.output.isLt
    refine h1.trans ?_
    change c12.eval x = C₂.eval x
    rw [LocalOracleCircuit.eval_appendRemapped]
    congr 1
    funext i
    exact evalLocalWires_input C₁.gates x C₁.size le_rfl i
  have hw3 : evalLocalWires c123.gates x c123.size le_rfl w₃ = C₃.eval x := by
    change c123.eval x = C₃.eval x
    rw [LocalOracleCircuit.eval_appendRemapped]
    congr 1
    funext i
    exact evalLocalWires_input c12.gates x c12.size le_rfl i
  have hg1 : evalLocalWires g1.gates x g1.size le_rfl ⟨N + s, Nat.lt_succ_self _⟩ =
      (C₁.eval x && C₂.eval x) := by
    change g1.eval x = _
    rw [LocalOracleCircuit.eval_snoc]
    simp [LocalOracleGate.eval, hw1, hw2]
  have hg2 : evalLocalWires g2.gates x g2.size le_rfl ⟨N + (s + 1), Nat.lt_succ_self _⟩ =
      (C₁.eval x || C₂.eval x) := by
    change g2.eval x = _
    rw [LocalOracleCircuit.eval_snoc]
    simp only [LocalOracleGate.eval]
    have ha : evalLocalWires g1.gates x g1.size le_rfl ⟨w₁.val, Nat.lt_succ_of_lt w₁.isLt⟩ =
        C₁.eval x := (evalLocalWires_snoc_old c123 (.and w₁ w₂) x _ w₁.isLt).trans hw1
    have hb : evalLocalWires g1.gates x g1.size le_rfl ⟨w₂.val, Nat.lt_succ_of_lt w₂.isLt⟩ =
        C₂.eval x := (evalLocalWires_snoc_old c123 (.and w₁ w₂) x _ w₂.isLt).trans hw2
    rw [ha, hb]
  have hg3 : evalLocalWires g3.gates x g3.size le_rfl ⟨N + (s + 2), Nat.lt_succ_self _⟩ =
      ((C₁.eval x || C₂.eval x) && C₃.eval x) := by
    change g3.eval x = _
    rw [LocalOracleCircuit.eval_snoc]
    simp only [LocalOracleGate.eval]
    have hc : evalLocalWires g2.gates x g2.size le_rfl
        ⟨w₃.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt w₃.isLt)⟩ = C₃.eval x := by
      have h1 := evalLocalWires_snoc_old g1
        (.or ⟨w₁.val, Nat.lt_succ_of_lt w₁.isLt⟩ ⟨w₂.val, Nat.lt_succ_of_lt w₂.isLt⟩) x
        ⟨w₃.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt w₃.isLt)⟩ (Nat.lt_succ_of_lt w₃.isLt)
      have h2 := evalLocalWires_snoc_old c123 (.and w₁ w₂) x
        ⟨w₃.val, Nat.lt_succ_of_lt w₃.isLt⟩ w₃.isLt
      exact h1.trans (h2.trans hw3)
    rw [hg2, hc]
  rw [LocalOracleCircuit.eval_snoc]
  simp only [LocalOracleGate.eval]
  have hLeft : evalLocalWires g3.gates x g3.size le_rfl
      ⟨N + s, by simp only [g3, g2, g1, LocalOracleCircuit.snoc]; omega⟩ =
      (C₁.eval x && C₂.eval x) := by
    have h1 := evalLocalWires_snoc_old g2
      (.and ⟨N + (s + 1), Nat.lt_succ_self _⟩
        ⟨w₃.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt w₃.isLt)⟩) x
      ⟨N + s, by simp only [g2, g1, LocalOracleCircuit.snoc]; omega⟩
      (by simp only [g2, g1, LocalOracleCircuit.snoc]; omega)
    have h2 := evalLocalWires_snoc_old g1
      (.or ⟨w₁.val, Nat.lt_succ_of_lt w₁.isLt⟩ ⟨w₂.val, Nat.lt_succ_of_lt w₂.isLt⟩) x
      ⟨N + s, by simp only [g1, LocalOracleCircuit.snoc]; omega⟩
      (Nat.lt_succ_self (N + s))
    exact h1.trans (h2.trans hg1)
  rw [hLeft, hg3]
  rfl

theorem HasLocalOracleSize.majority {N t s₁ s₂ s₃ : ℕ} {F₁ F₂ F₃ : (Fin N → Bool) → Bool}
    (h₁ : HasLocalOracleSize N t s₁ F₁)
    (h₂ : HasLocalOracleSize N t s₂ F₂)
    (h₃ : HasLocalOracleSize N t s₃ F₃) :
    HasLocalOracleSize N t (s₁ + s₂ + s₃ + 4) (fun x => boolMaj3 (F₁ x) (F₂ x) (F₃ x)) := by
  rcases h₁ with ⟨C₁, hs₁, he₁⟩
  rcases h₂ with ⟨C₂, hs₂, he₂⟩
  rcases h₃ with ⟨C₃, hs₃, he₃⟩
  refine ⟨C₁.majority C₂ C₃, by rw [LocalOracleCircuit.size_majority]; omega, ?_⟩
  funext x
  rw [LocalOracleCircuit.eval_majority, he₁, he₂, he₃]

/-- `r`-way conjunction of local oracle circuits on `N` inputs. -/
def LocalOracleCircuit.andFin {N t : ℕ} :
    (r : ℕ) → (Fin r → LocalOracleCircuit N t) → LocalOracleCircuit N t
  | 0, _ => LocalOracleCircuit.const N t true
  | 1, cs => cs 0
  | r + 2, cs => (LocalOracleCircuit.andFin (r + 1) (fun j => cs j.castSucc)).and
      (cs (Fin.last (r + 1)))

theorem LocalOracleCircuit.eval_andFin {N t : ℕ} :
    ∀ (r : ℕ) (cs : Fin r → LocalOracleCircuit N t) (x : Fin N → Bool),
      (LocalOracleCircuit.andFin r cs).eval x = true ↔ ∀ j : Fin r, (cs j).eval x = true
  | 0, _, _ => by
    simp [LocalOracleCircuit.andFin, LocalOracleCircuit.eval_const]
  | 1, cs, x => by
    simp only [LocalOracleCircuit.andFin]
    constructor
    · intro h j
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      exact h
    · intro h
      exact h 0
  | r + 2, cs, x => by
    simp only [LocalOracleCircuit.andFin, LocalOracleCircuit.eval_and, Bool.and_eq_true]
    rw [LocalOracleCircuit.eval_andFin (r + 1) (fun j => cs j.castSucc) x]
    constructor
    · rintro ⟨hInit, hLast⟩ j
      refine Fin.lastCases hLast (fun i => hInit i) j
    · intro h
      exact ⟨fun i => h i.castSucc, h (Fin.last (r + 1))⟩

theorem LocalOracleCircuit.size_andFin_of_unit {N t : ℕ} :
    ∀ (r : ℕ), 1 ≤ r → ∀ (cs : Fin r → LocalOracleCircuit N t),
      (∀ j, (cs j).size = 1) →
      (LocalOracleCircuit.andFin r cs).size = 2 * r - 1
  | 0, hr, _, _ => by omega
  | 1, _, cs, h1 => by
    simp [LocalOracleCircuit.andFin, h1 0]
  | r + 2, _, cs, h1 => by
    simp only [LocalOracleCircuit.andFin, LocalOracleCircuit.size_and]
    rw [LocalOracleCircuit.size_andFin_of_unit (r + 1) (by omega) (fun j => cs j.castSucc)
      (fun j => h1 j.castSucc), h1 (Fin.last (r + 1))]
    omega

theorem LocalOracleCircuit.oracleCount_andFin {N t : ℕ} :
    ∀ (r : ℕ) (cs : Fin r → LocalOracleCircuit N t),
      (LocalOracleCircuit.andFin r cs).oracleCount = ∑ j : Fin r, (cs j).oracleCount
  | 0, _ => by
    simp [LocalOracleCircuit.andFin, LocalOracleCircuit.oracleCount_const]
  | 1, cs => by
    simp only [LocalOracleCircuit.andFin, Fin.sum_univ_one]
  | r + 2, cs => by
    simp only [LocalOracleCircuit.andFin, LocalOracleCircuit.oracleCount_and]
    rw [LocalOracleCircuit.oracleCount_andFin (r + 1) (fun j => cs j.castSucc)]
    exact (Fin.sum_univ_castSucc (fun j => (cs j).oracleCount)).symm

/-! ### Circuit Composition (`LocalOracleCircuit.compose`) -/

/-- Auxiliary multi-output local oracle DAG used to bundle `M` inner circuits for composition. -/
structure MultiOutDAG (N t M : ℕ) where
  size : ℕ
  gates : ∀ j : Fin size, LocalOracleGate N t (N + j.val)
  outs : Fin M → Fin (N + size)

/-- Sequentially bundle `M` local oracle circuits on `N` inputs into a single multi-output DAG. -/
def bundleDAGs {N t : ℕ} :
    (M : ℕ) → (Fin M → LocalOracleCircuit N t) → MultiOutDAG N t M
  | 0, _ => ⟨0, fun j => Fin.elim0 j, fun i => Fin.elim0 i⟩
  | M + 1, inners =>
    let prev := bundleDAGs M (fun i => inners i.castSucc)
    let cLast := inners (Fin.last M)
    { size := prev.size + cLast.size
      gates := appendDAG prev.size prev.gates cLast (inputWireMap N prev.size)
      outs := Fin.lastCases (remapWire (inputWireMap N prev.size) cLast.output) (fun i =>
        ⟨(prev.outs i).val, Nat.lt_of_lt_of_le (prev.outs i).isLt (by omega)⟩) }

lemma bundleDAGs_size {N t : ℕ} :
    ∀ (M : ℕ) (inners : Fin M → LocalOracleCircuit N t),
      (bundleDAGs M inners).size = ∑ i : Fin M, (inners i).size
  | 0, _ => rfl
  | M + 1, inners => by
    simp only [bundleDAGs, Fin.sum_univ_castSucc]
    rw [bundleDAGs_size M (fun i => inners i.castSucc)]

lemma bundleDAGs_eval {N t : ℕ} :
    ∀ (M : ℕ) (inners : Fin M → LocalOracleCircuit N t) (x : Fin N → Bool) (i : Fin M),
      evalLocalWires (bundleDAGs M inners).gates x (bundleDAGs M inners).size le_rfl
        ((bundleDAGs M inners).outs i) = (inners i).eval x
  | 0, _, _, i => Fin.elim0 i
  | M + 1, inners, x, i => by
    refine Fin.lastCases ?_ ?_ i
    · simp only [bundleDAGs, Fin.lastCases_last]
      rw [evalLocalWires_appendDAG_right _ _ _ _ _ le_rfl]
      unfold LocalOracleCircuit.eval
      congr 1
      funext u
      exact evalLocalWires_input _ x _ le_rfl u
    · intro j
      simp only [bundleDAGs, Fin.lastCases_castSucc]
      rw [evalLocalWires_stable _ _ (Nat.le_add_right _ _) le_rfl _
        ((bundleDAGs M (fun k => inners k.castSucc)).outs j).isLt]
      rw [evalLocalWires_appendDAG_left]
      exact bundleDAGs_eval M (fun k => inners k.castSucc) x j

/-- **Composition of Local Oracle Circuits**: given `outer : LocalOracleCircuit M t` and
`M` inner circuits `inners : Fin M → LocalOracleCircuit N t`, construct a
`LocalOracleCircuit N t` of size `(∑ i, (inners i).size) + outer.size` computing
`x ↦ outer.eval (fun i => (inners i).eval x)`. -/
def LocalOracleCircuit.compose {N M t : ℕ}
    (outer : LocalOracleCircuit M t) (inners : Fin M → LocalOracleCircuit N t) :
    LocalOracleCircuit N t :=
  let b := bundleDAGs M inners
  { size := b.size + outer.size
    gates := appendDAG b.size b.gates outer b.outs
    output := remapWire b.outs outer.output }

theorem LocalOracleCircuit.size_compose {N M t : ℕ}
    (outer : LocalOracleCircuit M t) (inners : Fin M → LocalOracleCircuit N t) :
    (outer.compose inners).size = (∑ i : Fin M, (inners i).size) + outer.size := by
  simp [LocalOracleCircuit.compose, bundleDAGs_size]

theorem LocalOracleCircuit.eval_compose {N M t : ℕ}
    (outer : LocalOracleCircuit M t) (inners : Fin M → LocalOracleCircuit N t)
    (x : Fin N → Bool) :
    (outer.compose inners).eval x = outer.eval (fun i => (inners i).eval x) := by
  unfold LocalOracleCircuit.compose LocalOracleCircuit.eval
  dsimp only
  rw [evalLocalWires_appendDAG_right _ _ _ _ _ le_rfl]
  congr 1
  funext i
  exact bundleDAGs_eval M inners x i

theorem HasLocalOracleSize.compose {N M t sOut : ℕ} {sIn : Fin M → ℕ}
    {FOut : (Fin M → Bool) → Bool} {FIn : Fin M → (Fin N → Bool) → Bool}
    (hOut : HasLocalOracleSize M t sOut FOut)
    (hIn : ∀ i, HasLocalOracleSize N t (sIn i) (FIn i)) :
    HasLocalOracleSize N t ((∑ i : Fin M, sIn i) + sOut) (fun x => FOut (fun i => FIn i x)) := by
  rcases hOut with ⟨COut, hsOut, heOut⟩
  choose CIn hsIn heIn using hIn
  refine ⟨COut.compose CIn, ?_, ?_⟩
  · rw [LocalOracleCircuit.size_compose]
    exact Nat.add_le_add (Finset.sum_le_sum (fun i _ => hsIn i)) hsOut
  · funext x
    rw [LocalOracleCircuit.eval_compose, heOut]
    congr 1
    funext i
    rw [heIn i]

/-! ### Oracle Instantiation: Compiling Local Oracle Circuits into Standard `SLCircuit`s -/

/-- Cast the wire-count index of an `SLGate` along `w₁ = w₂`. -/
def slGateCastWires {w₁ w₂ : ℕ} (h : w₁ = w₂) (g : SLGate w₁) : SLGate w₂ :=
  h ▸ g

/-- Remap a standard `SLGate (k + p)` into `SLGate (N + (s₁ + p))` via an input map `φ`. -/
def slGateRemap {N k s₁ p : ℕ} (φ : Fin k → Fin (N + s₁)) :
    SLGate (k + p) → SLGate (N + (s₁ + p))
  | .const b => .const b
  | .not a => .not (remapWire φ a)
  | .and a b => .and (remapWire φ a) (remapWire φ b)
  | .or a b => .or (remapWire φ a) (remapWire φ b)

private lemma evalSLWires_prefix {N k₁ k₂ : ℕ}
    (g₁ : ∀ j : Fin k₁, SLGate (N + j.val))
    (g₂ : ∀ j : Fin k₂, SLGate (N + j.val))
    (x : Fin N → Bool) :
    ∀ (m : ℕ) (hm₁ : m ≤ k₁) (hm₂ : m ≤ k₂),
      (∀ (j : ℕ) (hj : j < m),
        g₁ ⟨j, Nat.lt_of_lt_of_le hj hm₁⟩ = g₂ ⟨j, Nat.lt_of_lt_of_le hj hm₂⟩) →
      evalSLWires g₁ x m hm₁ = evalSLWires g₂ x m hm₂
  | 0, _, _, _ => by funext i; rfl
  | m + 1, hm₁, hm₂, hAgree => by
    have ih := evalSLWires_prefix g₁ g₂ x m (Nat.le_of_succ_le hm₁) (Nat.le_of_succ_le hm₂)
      (fun j hj => hAgree j (Nat.lt_succ_of_lt hj))
    funext i
    simp only [evalSLWires]
    split_ifs with h
    · exact congrFun ih ⟨i.val, h⟩
    · rw [hAgree m (Nat.lt_succ_self m), ih]

private lemma evalSLWires_stable {N k : ℕ}
    (gates : ∀ j : Fin k, SLGate (N + j.val))
    (x : Fin N → Bool) :
    ∀ {m₁ m₂ : ℕ} (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ k)
      (i : Fin (N + m₂)) (hi : i.val < N + m₁),
      evalSLWires gates x m₂ hm₂ i =
        evalSLWires gates x m₁ (le_trans hm₁₂ hm₂) ⟨i.val, hi⟩
  | m₁, 0, hm₁₂, hm₂, i, hi => by
    have hm0 : m₁ = 0 := Nat.eq_zero_of_le_zero hm₁₂
    subst hm0; rfl
  | m₁, m₂ + 1, hm₁₂, hm₂, i, hi => by
    by_cases hEq : m₁ = m₂ + 1
    · subst hEq; rfl
    · have hlt : m₁ ≤ m₂ := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hm₁₂ hEq)
      have hi' : i.val < N + m₂ := Nat.lt_of_lt_of_le hi (Nat.add_le_add_left hlt N)
      simp only [evalSLWires, hi', ↓reduceDIte]
      exact evalSLWires_stable gates x hlt (Nat.le_of_succ_le hm₂) ⟨i.val, hi'⟩ hi

private lemma evalSLWires_last {N k : ℕ}
    (gates : ∀ j : Fin k, SLGate (N + j.val)) (x : Fin N → Bool) (m : ℕ) (hm : m + 1 ≤ k) :
    evalSLWires gates x (m + 1) hm ⟨N + m, Nat.lt_succ_self (N + m)⟩ =
      (gates ⟨m, hm⟩).eval (evalSLWires gates x m (Nat.le_of_succ_le hm)) := by
  simp [evalSLWires]

private lemma evalSLWires_input {N k : ℕ}
    (gates : ∀ j : Fin k, SLGate (N + j.val)) (x : Fin N → Bool) (m : ℕ) (hm : m ≤ k)
    (i : Fin N) :
    evalSLWires gates x m hm ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right N m)⟩ = x i := by
  rw [evalSLWires_stable gates x (Nat.zero_le m) hm _ (by simp [i.isLt])]
  rfl

private def appendSLDAG {N k s₁ s₂ : ℕ}
    (g₁ : ∀ j : Fin s₁, SLGate (N + j.val))
    (g₂ : ∀ j : Fin s₂, SLGate (k + j.val))
    (φ : Fin k → Fin (N + s₁)) :
    ∀ j : Fin (s₁ + s₂), SLGate (N + j.val) :=
  fun j =>
    if h : j.val < s₁ then
      g₁ ⟨j.val, h⟩
    else
      slGateCastWires (by dsimp only; omega) (slGateRemap φ (g₂ ⟨j.val - s₁, by omega⟩))

private lemma evalSLWires_appendSLDAG_left {N k s₁ s₂ : ℕ}
    (g₁ : ∀ j : Fin s₁, SLGate (N + j.val))
    (g₂ : ∀ j : Fin s₂, SLGate (k + j.val))
    (φ : Fin k → Fin (N + s₁)) (x : Fin N → Bool) :
    evalSLWires (appendSLDAG g₁ g₂ φ) x s₁ (Nat.le_add_right _ _) =
      evalSLWires g₁ x s₁ le_rfl := by
  apply evalSLWires_prefix
  intro j hj
  simp [appendSLDAG, hj]

private lemma castWires_slRemap_congr {N k s₁ s₂ p q : ℕ}
    (g₂ : ∀ j : Fin s₂, SLGate (k + j.val)) (φ : Fin k → Fin (N + s₁))
    (hp : p < s₂) (hq : q < s₂) (heq : q = p) (hw : N + (s₁ + q) = N + (s₁ + p)) :
    slGateCastWires hw (slGateRemap φ (g₂ ⟨q, hq⟩)) = slGateRemap φ (g₂ ⟨p, hp⟩) := by
  subst heq
  rfl

private lemma appendSLDAG_natAdd {N k s₁ s₂ : ℕ}
    (g₁ : ∀ j : Fin s₁, SLGate (N + j.val))
    (g₂ : ∀ j : Fin s₂, SLGate (k + j.val))
    (φ : Fin k → Fin (N + s₁)) (p : ℕ) (hp : p < s₂) :
    appendSLDAG g₁ g₂ φ ⟨s₁ + p, Nat.add_lt_add_left hp s₁⟩ =
      slGateRemap φ (g₂ ⟨p, hp⟩) := by
  have hNot : ¬ (s₁ + p < s₁) := by omega
  simp only [appendSLDAG, hNot, ↓reduceDIte]
  exact castWires_slRemap_congr g₂ φ hp _ (Nat.add_sub_cancel_left s₁ p) _

private lemma evalSLWires_appendSLDAG_right {N k s₁ s₂ : ℕ}
    (g₁ : ∀ j : Fin s₁, SLGate (N + j.val))
    (g₂ : ∀ j : Fin s₂, SLGate (k + j.val))
    (φ : Fin k → Fin (N + s₁)) (x : Fin N → Bool) :
    ∀ (p : ℕ) (hp : p ≤ s₂) (u : Fin (k + p)),
      evalSLWires (appendSLDAG g₁ g₂ φ) x (s₁ + p)
          (Nat.add_le_add_left hp s₁) (remapWire φ u) =
        evalSLWires g₂ (fun i => evalSLWires g₁ x s₁ le_rfl (φ i)) p hp u
  | 0, hp, u => by
    have hu : u.val < k := by simp
    have hMap : remapWire φ u =
        ⟨(φ ⟨u.val, hu⟩).val, Nat.lt_of_lt_of_le (φ ⟨u.val, hu⟩).isLt (by omega)⟩ := by
      simp [remapWire, hu]
    rw [hMap]
    change evalSLWires (appendSLDAG g₁ g₂ φ) x s₁ (Nat.le_add_right s₁ s₂)
      ⟨(φ ⟨u.val, hu⟩).val, (φ ⟨u.val, hu⟩).isLt⟩ = _
    rw [evalSLWires_appendSLDAG_left]
    rfl
  | p + 1, hp, u => by
    have ih := evalSLWires_appendSLDAG_right g₁ g₂ φ x p (Nat.le_of_succ_le hp)
    by_cases hu : u.val < k + p
    · have hLt : (remapWire φ u).val < N + (s₁ + p) := by
        unfold remapWire
        split_ifs with hM
        · exact Nat.lt_of_lt_of_le (φ ⟨u.val, hM⟩).isLt (by omega)
        · dsimp only; omega
      have hStab :
          evalSLWires (appendSLDAG g₁ g₂ φ) x (s₁ + (p + 1))
            (Nat.add_le_add_left hp s₁) (remapWire φ u) =
          evalSLWires (appendSLDAG g₁ g₂ φ) x (s₁ + p)
            (Nat.add_le_add_left (Nat.le_of_succ_le hp) s₁) ⟨(remapWire φ u).val, hLt⟩ :=
        evalSLWires_stable (appendSLDAG g₁ g₂ φ) x (Nat.le_succ (s₁ + p))
          (Nat.add_le_add_left hp s₁) (remapWire φ u) hLt
      rw [hStab]
      have hMapEq : (⟨(remapWire φ u).val, hLt⟩ : Fin (N + (s₁ + p))) =
          remapWire φ ⟨u.val, hu⟩ := by
        ext
        simp only [remapWire]
        split_ifs <;> rfl
      rw [hMapEq, ih ⟨u.val, hu⟩]
      simp [evalSLWires, hu]
    · have hNotM : ¬ u.val < k := by omega
      have hMap : remapWire φ u = ⟨N + (s₁ + p), by omega⟩ := by
        ext
        simp [remapWire, hNotM]
        omega
      rw [hMap]
      have hLast := evalSLWires_last (appendSLDAG g₁ g₂ φ) x (s₁ + p)
        (Nat.add_le_add_left hp s₁)
      change evalSLWires (appendSLDAG g₁ g₂ φ) x ((s₁ + p) + 1)
          (Nat.add_le_add_left hp s₁) ⟨N + (s₁ + p), Nat.lt_succ_self _⟩ = _
      rw [hLast, appendSLDAG_natAdd g₁ g₂ φ p hp]
      simp only [evalSLWires, hu, ↓reduceDIte]
      cases hg : g₂ ⟨p, hp⟩ with
      | const b => rfl
      | not a => simp only [slGateRemap, SLGate.eval, ih a]
      | and a b => simp only [slGateRemap, SLGate.eval, ih a, ih b]
      | or a b => simp only [slGateRemap, SLGate.eval, ih a, ih b]

/-- Append one standard `SLGate` onto an existing `SLGate` sequence. -/
def snocSLDAG {N s : ℕ} (g : ∀ j : Fin s, SLGate (N + j.val))
    (gate : SLGate (N + s)) : ∀ j : Fin (s + 1), SLGate (N + j.val) :=
  fun j =>
    if h : j.val < s then
      g ⟨j.val, h⟩
    else
      slGateCastWires (by omega) gate

private lemma evalSLWires_snocSLDAG_prefix {N s : ℕ}
    (g : ∀ j : Fin s, SLGate (N + j.val)) (gate : SLGate (N + s)) (x : Fin N → Bool) :
    evalSLWires (snocSLDAG g gate) x s (Nat.le_succ s) = evalSLWires g x s le_rfl := by
  apply evalSLWires_prefix
  intro j hj
  simp [snocSLDAG, hj]

private lemma evalSLWires_snocSLDAG_last {N s : ℕ}
    (g : ∀ j : Fin s, SLGate (N + j.val)) (gate : SLGate (N + s)) (x : Fin N → Bool) :
    evalSLWires (snocSLDAG g gate) x (s + 1) le_rfl ⟨N + s, Nat.lt_succ_self _⟩ =
      gate.eval (evalSLWires g x s le_rfl) := by
  rw [evalSLWires_last]
  have hG : snocSLDAG g gate ⟨s, Nat.lt_succ_self s⟩ = gate := by
    simp [snocSLDAG, slGateCastWires]
  rw [hG, evalSLWires_snocSLDAG_prefix]

/-- Gate-level predicate asserting that if a gate is an oracle gate, its Boolean function
is computable by a standard straight-line circuit of size at most `S_o`. -/
def LocalOracleGate.OracleComputableIn {N t w : ℕ} (S_o : ℕ) : LocalOracleGate N t w → Prop
  | .oracle k O _ => HasCircuitSize k.val S_o O
  | _ => True

theorem LocalOracleGate.oracleComputableIn_castWires {N t w₁ w₂ S_o : ℕ}
    (h : w₁ = w₂) (g : LocalOracleGate N t w₁) :
    (g.castWires h).OracleComputableIn S_o ↔ g.OracleComputableIn S_o := by
  subst h
  rfl

theorem LocalOracleGate.oracleComputableIn_remap {N M t s₁ p S_o : ℕ}
    (φ : Fin M → Fin (N + s₁)) (g : LocalOracleGate M t (M + p)) :
    (g.remap φ).OracleComputableIn S_o ↔ g.OracleComputableIn S_o := by
  cases g <;> rfl

/-- Predicate asserting that every oracle gate appearing in a local oracle circuit `C`
is computable by a standard straight-line Boolean circuit of size at most `S_o`. -/
def OraclesComputableIn {N t : ℕ} (C : LocalOracleCircuit N t) (S_o : ℕ) : Prop :=
  ∀ j : Fin C.size, (C.gates j).OracleComputableIn S_o

theorem OraclesComputableIn.snoc_nonOracle {N t S_o : ℕ} {C : LocalOracleCircuit N t}
    (hC : OraclesComputableIn C S_o) (g : LocalOracleGate N t (N + C.size))
    (hg : g.isOracle = false) :
    OraclesComputableIn (C.snoc g) S_o := by
  intro j
  by_cases hlt : j.val < C.size
  · have hG : (C.snoc g).gates j = C.gates ⟨j.val, hlt⟩ := by
      simp [LocalOracleCircuit.snoc, snocLocalGates, hlt]
    rw [hG]
    exact hC ⟨j.val, hlt⟩
  · have hjLt : j.val < C.size + 1 := j.isLt
    have hEqVal : j.val = C.size := by omega
    have hEq : j = ⟨C.size, Nat.lt_succ_self C.size⟩ := Fin.ext hEqVal
    subst hEq
    have hG : (C.snoc g).gates ⟨C.size, Nat.lt_succ_self C.size⟩ = g := by
      simp [LocalOracleCircuit.snoc, snocLocalGates, LocalOracleGate.castWires_rfl]
    rw [hG]
    cases g with
    | oracle _ _ _ => simp [LocalOracleGate.isOracle] at hg
    | _ => trivial

theorem OraclesComputableIn.appendRemapped {N M t S_o : ℕ}
    {C₁ : LocalOracleCircuit N t} {C₂ : LocalOracleCircuit M t}
    (h₁ : OraclesComputableIn C₁ S_o) (h₂ : OraclesComputableIn C₂ S_o)
    (φ : Fin M → Fin (N + C₁.size)) :
    OraclesComputableIn (C₁.appendRemapped C₂ φ) S_o := by
  intro j
  by_cases hlt : j.val < C₁.size
  · have hG : (C₁.appendRemapped C₂ φ).gates j = C₁.gates ⟨j.val, hlt⟩ := by
      simp [LocalOracleCircuit.appendRemapped, appendDAG, hlt]
    rw [hG]
    exact h₁ ⟨j.val, hlt⟩
  · have hjLt : j.val < C₁.size + C₂.size := j.isLt
    have hSub : j.val - C₁.size < C₂.size := by omega
    have hW : N + (C₁.size + (j.val - C₁.size)) = N + j.val := by omega
    have hG : (C₁.appendRemapped C₂ φ).gates j =
        ((C₂.gates ⟨j.val - C₁.size, hSub⟩).remap φ).castWires hW := by
      simp [LocalOracleCircuit.appendRemapped, appendDAG, hlt]
    rw [hG, LocalOracleGate.oracleComputableIn_castWires,
      LocalOracleGate.oracleComputableIn_remap]
    exact h₂ ⟨j.val - C₁.size, hSub⟩

theorem OraclesComputableIn.and {N t S_o : ℕ} {C₁ C₂ : LocalOracleCircuit N t}
    (h₁ : OraclesComputableIn C₁ S_o) (h₂ : OraclesComputableIn C₂ S_o) :
    OraclesComputableIn (C₁.and C₂) S_o :=
  (h₁.appendRemapped h₂ (inputWireMap N C₁.size)).snoc_nonOracle _ rfl

theorem OraclesComputableIn.andFin {N t S_o : ℕ} :
    ∀ (r : ℕ) (cs : Fin r → LocalOracleCircuit N t),
      (∀ j, OraclesComputableIn (cs j) S_o) →
      OraclesComputableIn (LocalOracleCircuit.andFin r cs) S_o
  | 0, _, _ => fun _ => trivial
  | 1, _, h => h 0
  | r + 2, cs, h =>
    (OraclesComputableIn.andFin (r + 1) (fun j => cs j.castSucc) (fun j => h j.castSucc)).and
      (h (Fin.last (r + 1)))

private lemma compile_localWires_ind {N t k S_o : ℕ}
    (gates : ∀ j : Fin k, LocalOracleGate N t (N + j.val))
    (hComp : ∀ j : Fin k, (gates j).OracleComputableIn S_o) :
    ∀ (m : ℕ) (hm : m ≤ k),
      ∃ (L : ℕ) (slGates : ∀ j : Fin L, SLGate (N + j.val))
        (φ : Fin (N + m) → Fin (N + L)),
        L ≤ (Finset.univ.filter (fun j : Fin m =>
              (gates ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩).isOracle = false)).card +
            (Finset.univ.filter (fun j : Fin m =>
              (gates ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩).isOracle = true)).card * S_o ∧
        ∀ (x : Fin N → Bool) (u : Fin (N + m)),
          evalSLWires slGates x L le_rfl (φ u) = evalLocalWires gates x m hm u
  | 0, _ => by
    refine ⟨0, fun j => Fin.elim0 j, id, Nat.zero_le _, ?_⟩
    intro x u
    rfl
  | m + 1, hm => by
    rcases compile_localWires_ind gates hComp m (Nat.le_of_succ_le hm) with
      ⟨L, slGates, φ, hSize, hEval⟩
    set nF := (Finset.univ.filter (fun j : Fin m =>
      (gates ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hm)⟩).isOracle = false)).card
    set nT := (Finset.univ.filter (fun j : Fin m =>
      (gates ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hm)⟩).isOracle = true)).card
    have hSplitFalse :
        (Finset.univ.filter (fun j : Fin (m + 1) =>
          (gates ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩).isOracle = false)).card =
        nF + if (gates ⟨m, hm⟩).isOracle = false then 1 else 0 := by
      rw [Finset.card_filter, Fin.sum_univ_castSucc, ← Finset.card_filter]
      rfl
    have hSplitTrue :
        (Finset.univ.filter (fun j : Fin (m + 1) =>
          (gates ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩).isOracle = true)).card =
        nT + if (gates ⟨m, hm⟩).isOracle = true then 1 else 0 := by
      rw [Finset.card_filter, Fin.sum_univ_castSucc, ← Finset.card_filter]
      rfl
    cases hGm : gates ⟨m, hm⟩ with
    | const b =>
      refine ⟨L + 1, snocSLDAG slGates (.const b),
        fun u => if h : u.val < N + m then
          ⟨(φ ⟨u.val, h⟩).val, Nat.lt_succ_of_lt (φ ⟨u.val, h⟩).isLt⟩
        else ⟨N + L, Nat.lt_succ_self _⟩, ?_, ?_⟩
      · rw [hSplitFalse, hSplitTrue, hGm]
        have hf : (LocalOracleGate.const (N := N) (t := t) (w := N + m) b).isOracle = false := rfl
        rw [hf]
        simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero]
        omega
      · intro x u
        simp only [evalLocalWires]
        split_ifs with h
        · rw [evalSLWires_stable _ _ (Nat.le_succ L) le_rfl _ (φ ⟨u.val, h⟩).isLt,
            evalSLWires_snocSLDAG_prefix, hEval x ⟨u.val, h⟩]
        · rw [evalSLWires_snocSLDAG_last, hGm]
          rfl
    | var i =>
      refine ⟨L, slGates,
        fun u => if h : u.val < N + m then φ ⟨u.val, h⟩
          else ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right N L)⟩, ?_, ?_⟩
      · rw [hSplitFalse, hSplitTrue, hGm]
        have hf : (LocalOracleGate.var (N := N) (t := t) (w := N + m) i).isOracle = false := rfl
        rw [hf]
        simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero]
        omega
      · intro x u
        simp only [evalLocalWires]
        split_ifs with h
        · exact hEval x ⟨u.val, h⟩
        · rw [evalSLWires_input, hGm]
          rfl
    | not a =>
      refine ⟨L + 1, snocSLDAG slGates (.not (φ a)),
        fun u => if h : u.val < N + m then
          ⟨(φ ⟨u.val, h⟩).val, Nat.lt_succ_of_lt (φ ⟨u.val, h⟩).isLt⟩
        else ⟨N + L, Nat.lt_succ_self _⟩, ?_, ?_⟩
      · rw [hSplitFalse, hSplitTrue, hGm]
        have hf : (LocalOracleGate.not (N := N) (t := t) (w := N + m) a).isOracle = false := rfl
        rw [hf]
        simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero]
        omega
      · intro x u
        simp only [evalLocalWires]
        split_ifs with h
        · rw [evalSLWires_stable _ _ (Nat.le_succ L) le_rfl _ (φ ⟨u.val, h⟩).isLt,
            evalSLWires_snocSLDAG_prefix, hEval x ⟨u.val, h⟩]
        · rw [evalSLWires_snocSLDAG_last, hGm]
          simp only [SLGate.eval, LocalOracleGate.eval, hEval x a]
    | and a b =>
      refine ⟨L + 1, snocSLDAG slGates (.and (φ a) (φ b)),
        fun u => if h : u.val < N + m then
          ⟨(φ ⟨u.val, h⟩).val, Nat.lt_succ_of_lt (φ ⟨u.val, h⟩).isLt⟩
        else ⟨N + L, Nat.lt_succ_self _⟩, ?_, ?_⟩
      · rw [hSplitFalse, hSplitTrue, hGm]
        have hf : (LocalOracleGate.and (N := N) (t := t) (w := N + m) a b).isOracle = false := rfl
        rw [hf]
        simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero]
        omega
      · intro x u
        simp only [evalLocalWires]
        split_ifs with h
        · rw [evalSLWires_stable _ _ (Nat.le_succ L) le_rfl _ (φ ⟨u.val, h⟩).isLt,
            evalSLWires_snocSLDAG_prefix, hEval x ⟨u.val, h⟩]
        · rw [evalSLWires_snocSLDAG_last, hGm]
          simp only [SLGate.eval, LocalOracleGate.eval, hEval x a, hEval x b]
    | or a b =>
      refine ⟨L + 1, snocSLDAG slGates (.or (φ a) (φ b)),
        fun u => if h : u.val < N + m then
          ⟨(φ ⟨u.val, h⟩).val, Nat.lt_succ_of_lt (φ ⟨u.val, h⟩).isLt⟩
        else ⟨N + L, Nat.lt_succ_self _⟩, ?_, ?_⟩
      · rw [hSplitFalse, hSplitTrue, hGm]
        have hf : (LocalOracleGate.or (N := N) (t := t) (w := N + m) a b).isOracle = false := rfl
        rw [hf]
        simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero]
        omega
      · intro x u
        simp only [evalLocalWires]
        split_ifs with h
        · rw [evalSLWires_stable _ _ (Nat.le_succ L) le_rfl _ (φ ⟨u.val, h⟩).isLt,
            evalSLWires_snocSLDAG_prefix, hEval x ⟨u.val, h⟩]
        · rw [evalSLWires_snocSLDAG_last, hGm]
          simp only [SLGate.eval, LocalOracleGate.eval, hEval x a, hEval x b]
    | oracle r O ws =>
      have hOr : HasCircuitSize r.val S_o O := by
        have h := hComp ⟨m, hm⟩
        simpa [hGm, LocalOracleGate.OracleComputableIn] using h
      rcases hOr with ⟨sub, hSubSz, hSubEv⟩
      let ψ : Fin r.val → Fin (N + L) := fun v => φ (ws v)
      refine ⟨L + sub.size, appendSLDAG slGates sub.body.gates ψ,
        fun u => if h : u.val < N + m then
          ⟨(φ ⟨u.val, h⟩).val, Nat.lt_of_lt_of_le (φ ⟨u.val, h⟩).isLt (by omega)⟩
        else remapWire ψ sub.body.output, ?_, ?_⟩
      · rw [hSplitFalse, hSplitTrue, hGm]
        have ht : (LocalOracleGate.oracle (N := N) (t := t) (w := N + m) r O ws).isOracle =
            true := rfl
        rw [ht]
        simp only [Bool.true_eq_false, ↓reduceIte, Nat.add_zero]
        nlinarith
      · intro x u
        simp only [evalLocalWires]
        split_ifs with h
        · rw [evalSLWires_stable _ _ (Nat.le_add_right L sub.size) le_rfl _ (φ ⟨u.val, h⟩).isLt,
            evalSLWires_appendSLDAG_left, hEval x ⟨u.val, h⟩]
        · rw [evalSLWires_appendSLDAG_right, hGm]
          simp only [LocalOracleGate.eval]
          change sub.eval (fun v => evalSLWires slGates x L le_rfl (φ (ws v))) = _
          rw [hSubEv]
          congr 1
          funext v
          exact hEval x (ws v)

/-- **Oracle Instantiation / Compilation Theorem**:
If every oracle gate in a local oracle circuit `C : LocalOracleCircuit N t` is computable by a
standard straight-line Boolean circuit of size at most `S_o`, then `C.eval` is computable by a
standard straight-line Boolean circuit of size at most
`(C.size - C.oracleCount) + C.oracleCount * S_o`. -/
theorem compile_localOracle_to_SLCircuit {N t S_o : ℕ}
    (C : LocalOracleCircuit N t) (hComp : OraclesComputableIn C S_o) :
    HasCircuitSize N ((C.size - C.oracleCount) + C.oracleCount * S_o) C.eval := by
  rcases compile_localWires_ind (S_o := S_o) C.gates (fun j => hComp j) C.size le_rfl with
    ⟨L, slGates, φ, hSize, hEval⟩
  have hNonOr :
      (Finset.univ.filter (fun j : Fin C.size => (C.gates j).isOracle = false)).card =
        C.size - C.oracleCount := by
    have hPart := card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin C.size)))
      (p := fun j => (C.gates j).isOracle = true)
    have hEq : Finset.univ.filter (fun j : Fin C.size => ¬ (C.gates j).isOracle = true) =
        Finset.univ.filter (fun j : Fin C.size => (C.gates j).isOracle = false) := by
      ext j
      simp
    rw [hEq, Finset.card_univ, Fintype.card_fin] at hPart
    unfold LocalOracleCircuit.oracleCount
    omega
  rw [hNonOr] at hSize
  refine ⟨⟨L, ⟨slGates, φ C.output⟩⟩, hSize, ?_⟩
  funext x
  exact hEval x C.output

/-! ## Section 2: Promise Problems & Gap-MCSP on Truth Tables -/

/-- Alias for `HasCircuitSize`: `f : TruthTable n` is computed by a size-`≤ s` straight-line
Boolean circuit. -/
abbrev HasSmallCircuit (n s : ℕ) (f : TruthTable n) : Prop :=
  HasCircuitSize n s f

/-- Number of inputs `x : Fin n → Bool` on which `f` and `g` disagree. -/
def disagreeCard {n : ℕ} (f g : TruthTable n) : ℕ :=
  (Finset.univ.filter (fun x : Fin n → Bool => f x ≠ g x)).card

/-- Number of inputs `x : Fin n → Bool` on which `f` and `g` agree. -/
def agreeCard {n : ℕ} (f g : TruthTable n) : ℕ :=
  (Finset.univ.filter (fun x : Fin n → Bool => f x = g x)).card

theorem agreeCard_add_disagreeCard {n : ℕ} (f g : TruthTable n) :
    agreeCard f g + disagreeCard f g = 2 ^ n := by
  unfold agreeCard disagreeCard
  have h := card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n → Bool))) (p := fun x => f x = g x)
  simpa [Fintype.card_bool, Fintype.card_fin] using h

theorem disagreeCard_self {n : ℕ} (f : TruthTable n) : disagreeCard f f = 0 := by
  simp [disagreeCard]

theorem disagreeCard_le {n : ℕ} (f g : TruthTable n) : disagreeCard f g ≤ 2 ^ n := by
  have := agreeCard_add_disagreeCard f g
  omega

/-- Fraction of inputs in `{0, 1}^n` on which `f` and `g` disagree. -/
def disagreeFrac {n : ℕ} (f g : TruthTable n) : ℚ :=
  (disagreeCard f g : ℚ) / (2 ^ n : ℚ)

theorem disagreeFrac_self {n : ℕ} (f : TruthTable n) : disagreeFrac f f = 0 := by
  simp [disagreeFrac, disagreeCard_self]

theorem disagreeFrac_nonneg {n : ℕ} (f g : TruthTable n) : 0 ≤ disagreeFrac f g := by
  unfold disagreeFrac
  positivity

theorem disagreeFrac_le_one {n : ℕ} (f g : TruthTable n) : disagreeFrac f g ≤ 1 := by
  unfold disagreeFrac
  rw [div_le_one (by positivity : (0 : ℚ) < (2 ^ n : ℚ))]
  exact_mod_cast disagreeCard_le f g

theorem agreeFrac_eq_one_sub_disagreeFrac {n : ℕ} (f g : TruthTable n) :
    (agreeCard f g : ℚ) / (2 ^ n : ℚ) = 1 - disagreeFrac f g := by
  unfold disagreeFrac
  have hPos : (2 ^ n : ℚ) ≠ 0 := by positivity
  have hSum : (agreeCard f g : ℚ) + (disagreeCard f g : ℚ) = (2 ^ n : ℚ) := by
    exact_mod_cast agreeCard_add_disagreeCard f g
  have hSub : (agreeCard f g : ℚ) = (2 ^ n : ℚ) - (disagreeCard f g : ℚ) := by linarith
  rw [hSub, sub_div, div_self hPos]

/-- **Approximate Circuit Hardness**: every straight-line Boolean circuit of size at most `S`
disagrees with `f : TruthTable n` on at least an `ε`-fraction of inputs `{0, 1}^n`. -/
def ApproxHard (n S : ℕ) (ε : ℚ) (f : TruthTable n) : Prop :=
  ∀ c : SLCircuit n, c.size ≤ S → ε ≤ disagreeFrac f c.eval

theorem approxHard_iff_card {n S : ℕ} {ε : ℚ} {f : TruthTable n} :
    ApproxHard n S ε f ↔
      ∀ c : SLCircuit n, c.size ≤ S → ε * (2 ^ n : ℚ) ≤ (disagreeCard f c.eval : ℚ) := by
  unfold ApproxHard disagreeFrac
  have hPos : (0 : ℚ) < (2 ^ n : ℚ) := by positivity
  constructor <;> intro h c hc
  · exact (le_div_iff₀ hPos).mp (h c hc)
  · exact (le_div_iff₀ hPos).mpr (h c hc)

theorem ApproxHard.mono {n S₁ S₂ : ℕ} {ε₁ ε₂ : ℚ} {f : TruthTable n}
    (h : ApproxHard n S₂ ε₂ f) (hS : S₁ ≤ S₂) (hε : ε₁ ≤ ε₂) :
    ApproxHard n S₁ ε₁ f :=
  fun c hc => le_trans hε (h c (le_trans hc hS))

/-- A general promise problem on instances of type `α`, specified by `yes` and `no` sets. -/
structure PromiseProblem (α : Type*) where
  yes : α → Prop
  no : α → Prop

/-- A promise problem is well-formed (disjoint) when no instance is both `yes` and `no`. -/
def PromiseProblem.Disjoint {α : Type*} (prob : PromiseProblem α) : Prop :=
  ∀ x, ¬ (prob.yes x ∧ prob.no x)

/-- A Boolean decider `A : α → Bool` solves a promise problem `prob` if it outputs `true` on every
`yes` instance and `false` on every `no` instance. -/
def PromiseProblem.SolvedBy {α : Type*} (prob : PromiseProblem α) (A : α → Bool) : Prop :=
  (∀ x, prob.yes x → A x = true) ∧ (∀ x, prob.no x → A x = false)

/-- **Gap-MCSP (`GapMCSP n s S ε`)**: the promise problem on `n`-variable truth tables where
`YES` instances have circuits of size `≤ s` and `NO` instances are `(S, ε)`-approximately hard. -/
def GapMCSP (n s S : ℕ) (ε : ℚ) : PromiseProblem (TruthTable n) where
  yes := HasSmallCircuit n s
  no := ApproxHard n S ε

/-- `GapMCSP` viewed on `2^n`-bit input vectors via `truthTableInputEquiv`. -/
noncomputable def GapMCSP_bits (n s S : ℕ) (ε : ℚ) : PromiseProblem (Fin (2 ^ n) → Bool) where
  yes v := HasSmallCircuit n s (fun x => v (truthTableInputEquiv n x))
  no v := ApproxHard n S ε (fun x => v (truthTableInputEquiv n x))

theorem gapMCSP_solvedBy_iff_bits {n s S : ℕ} {ε : ℚ} (A : (Fin (2 ^ n) → Bool) → Bool) :
    (GapMCSP n s S ε).SolvedBy (fun f => A (truthTableToBits f)) ↔
      (GapMCSP_bits n s S ε).SolvedBy A := by
  constructor
  · rintro ⟨hY, hN⟩
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · have hEq : truthTableToBits (fun x => v (truthTableInputEquiv n x)) = v := by
        funext i
        simp [truthTableToBits]
      simpa [hEq] using hY (fun x => v (truthTableInputEquiv n x)) hv
    · have hEq : truthTableToBits (fun x => v (truthTableInputEquiv n x)) = v := by
        funext i
        simp [truthTableToBits]
      simpa [hEq] using hN (fun x => v (truthTableInputEquiv n x)) hv
  · rintro ⟨hY, hN⟩
    refine ⟨fun f hf => hY (truthTableToBits f) ?_, fun f hf => hN (truthTableToBits f) ?_⟩
    · have hEq : (fun x => truthTableToBits f (truthTableInputEquiv n x)) = f := by
        funext x
        simp [truthTableToBits]
      simp only [GapMCSP_bits, hEq]
      exact hf
    · have hEq : (fun x => truthTableToBits f (truthTableInputEquiv n x)) = f := by
        funext x
        simp [truthTableToBits]
      simp only [GapMCSP_bits, hEq]
      exact hf

/-- `GapMCSP n s S ε` has disjoint `YES` and `NO` sets whenever `s ≤ S` and `0 < ε`. -/
theorem gapMCSP_disjoint {n s S : ℕ} {ε : ℚ} (hs : s ≤ S) (hε : 0 < ε) :
    (GapMCSP n s S ε).Disjoint := by
  rintro f ⟨⟨c, hcSz, hcEv⟩, hHard⟩
  have h1 : ε ≤ disagreeFrac f c.eval := hHard c (le_trans hcSz hs)
  rw [hcEv, disagreeFrac_self] at h1
  linarith

/-! ## Section 3: Oliveira–Santhanam Anti-Checking Lemma & Local-Oracle Upper Bound -/

/-- The `t`-bit consistency oracle for a fixed sample `I : Fin t → (Fin n → Bool)`:
returns `true` iff there exists a straight-line circuit of size `s` agreeing with `vals`
on every sampled input `I u`. -/
def consistentOracle (n s t : ℕ) (I : Fin t → (Fin n → Bool)) (vals : Fin t → Bool) : Bool :=
  decide (∃ c : SLCircuitOfSize n s, ∀ u : Fin t, c.eval (I u) = vals u)

/-- **YES Soundness**: if `f` has a circuit of size `≤ s`, then `f` restricted to ANY sample `I`
is accepted by `consistentOracle n s t I`. -/
theorem consistentOracle_of_hasCircuitSize {n s t : ℕ} {f : TruthTable n}
    (hf : HasCircuitSize n s f) (I : Fin t → (Fin n → Bool)) :
    consistentOracle n s t I (fun u => f (I u)) = true := by
  rcases (hasCircuitSize_iff_exists_ofSize n s f).mp hf with ⟨c, hc⟩
  simp only [consistentOracle, decide_eq_true_eq]
  exact ⟨c, fun u => congrFun hc (I u)⟩

/-- Exact count of `t`-samples on which two truth tables `f` and `g` agree everywhere. -/
theorem card_samples_agree {n t : ℕ} (f g : TruthTable n) :
    (Finset.univ.filter (fun I : Fin t → (Fin n → Bool) =>
      ∀ u : Fin t, g (I u) = f (I u))).card = (agreeCard f g) ^ t := by
  let A : Finset (Fin n → Bool) := Finset.univ.filter (fun x => g x = f x)
  have hEq :
      Finset.univ.filter (fun I : Fin t → (Fin n → Bool) => ∀ u : Fin t, g (I u) = f (I u)) =
        Fintype.piFinset (fun _ : Fin t => A) := by
    ext I
    simp [A, Fintype.mem_piFinset]
  rw [hEq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hA : A.card = agreeCard f g := by
    unfold agreeCard
    congr 1
    ext x
    simp [A, eq_comm]
  rw [hA]

/-- **Oliveira–Santhanam Single-Sample Anti-Checking Lemma**:
If `f : TruthTable n` is `(S, ε)`-approximately hard (with `s ≤ S` and `ε ≤ 1`), then a
uniformly random `t`-sample `I : Fin t → (Fin n → Bool)` fools `consistentOracle n s t I`
with probability at most `circuitCountBound n s * (1 - ε) ^ t`. -/
theorem anti_checking_single_sample {n s S t : ℕ} {ε : ℚ} {f : TruthTable n}
    (hHard : ApproxHard n S ε f) (hs : s ≤ S) (_hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    finProb (fun I : Fin t → (Fin n → Bool) => consistentOracle n s t I (fun u => f (I u))) ≤
      (circuitCountBound n s : ℚ) * (1 - ε) ^ t := by
  let bad := Finset.univ.filter (fun I : Fin t → (Fin n → Bool) =>
    consistentOracle n s t I (fun u => f (I u)) = true)
  have hSub : bad ⊆ Finset.univ.biUnion (fun c : SLCircuitOfSize n s =>
      Finset.univ.filter (fun I : Fin t → (Fin n → Bool) => ∀ u : Fin t, c.eval (I u) = f (I u))) := by
    intro I hI
    simp only [bad, consistentOracle, Finset.mem_filter, Finset.mem_univ, true_and,
      decide_eq_true_eq] at hI
    rcases hI with ⟨c, hc⟩
    exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, by simp [hc]⟩
  have hCard : bad.card ≤ ∑ c : SLCircuitOfSize n s, (agreeCard f c.eval) ^ t := by
    calc
      bad.card
        ≤ (Finset.univ.biUnion (fun c : SLCircuitOfSize n s =>
            Finset.univ.filter (fun I : Fin t → (Fin n → Bool) =>
              ∀ u : Fin t, c.eval (I u) = f (I u)))).card := Finset.card_le_card hSub
      _ ≤ ∑ c : SLCircuitOfSize n s,
            (Finset.univ.filter (fun I : Fin t → (Fin n → Bool) =>
              ∀ u : Fin t, c.eval (I u) = f (I u))).card := Finset.card_biUnion_le
      _ = ∑ c : SLCircuitOfSize n s, (agreeCard f c.eval) ^ t := by
            refine Finset.sum_congr rfl (fun c _ => card_samples_agree f c.eval)
  have hDom : (Fintype.card (Fin t → (Fin n → Bool)) : ℚ) = ((2 ^ n : ℚ) ^ t) := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have hDomPos : (0 : ℚ) < (2 ^ n : ℚ) ^ t := by positivity
  unfold finProb
  rw [hDom]
  calc
    (bad.card : ℚ) / (2 ^ n : ℚ) ^ t
      ≤ ((∑ c : SLCircuitOfSize n s, (agreeCard f c.eval) ^ t : ℕ) : ℚ) / (2 ^ n : ℚ) ^ t := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hDomPos)
        exact_mod_cast hCard
    _ = ∑ c : SLCircuitOfSize n s, ((agreeCard f c.eval : ℚ) / (2 ^ n : ℚ)) ^ t := by
        push_cast
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [div_pow]
    _ ≤ ∑ _c : SLCircuitOfSize n s, (1 - ε) ^ t := by
        refine Finset.sum_le_sum (fun c _ => ?_)
        have hDis : ε ≤ disagreeFrac f c.eval := hHard ⟨s, c⟩ hs
        have hAg : (agreeCard f c.eval : ℚ) / (2 ^ n : ℚ) ≤ 1 - ε := by
          rw [agreeFrac_eq_one_sub_disagreeFrac]
          linarith
        exact pow_le_pow_left₀ (by positivity) hAg t
    _ = (Fintype.card (SLCircuitOfSize n s) : ℚ) * (1 - ε) ^ t := by
        simp [Finset.sum_const, Finset.card_univ]
    _ ≤ (circuitCountBound n s : ℚ) * (1 - ε) ^ t := by
        have hPowNonneg : 0 ≤ (1 - ε) ^ t := pow_nonneg (by linarith) t
        have hBoundQ : (Fintype.card (SLCircuitOfSize n s) : ℚ) ≤ (circuitCountBound n s : ℚ) := by
          exact_mod_cast card_slCircuitOfSize_le n s
        exact mul_le_mul_of_nonneg_right hBoundQ hPowNonneg

/-- Exact product probability for `r` independent samples all failing on a predicate `P`. -/
theorem finProb_forall_pi {α : Type*} [Fintype α] [Nonempty α] (r : ℕ) (P : α → Bool) :
    finProb (fun xs : Fin r → α => decide (∀ j : Fin r, P (xs j) = true)) = (finProb P) ^ r := by
  let A : Finset α := Finset.univ.filter (fun x => P x = true)
  have hEq :
      Finset.univ.filter (fun xs : Fin r → α => decide (∀ j : Fin r, P (xs j) = true) = true) =
        Fintype.piFinset (fun _ : Fin r => A) := by
    ext xs
    simp [A, Fintype.mem_piFinset]
  unfold finProb
  rw [hEq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hCard : Fintype.card (Fin r → α) = (Fintype.card α) ^ r := by
    simp [Fintype.card_pi, Fintype.card_fin]
  rw [hCard]
  push_cast
  rw [div_pow]

/-- **Multi-Sample Anti-Checking Amplification**:
For `r` independent `t`-samples, the probability that ALL `r` samples fool `consistentOracle`
on a fixed `(S, ε)`-approximately hard function `f` is at most
`(circuitCountBound n s * (1 - ε) ^ t) ^ r`. -/
theorem anti_checking_multi_sample {n s S t r : ℕ} {ε : ℚ} {f : TruthTable n}
    (hHard : ApproxHard n S ε f) (hs : s ≤ S) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    finProb (fun Is : Fin r → (Fin t → (Fin n → Bool)) =>
      decide (∀ j : Fin r, consistentOracle n s t (Is j) (fun u => f (Is j u)) = true)) ≤
      ((circuitCountBound n s : ℚ) * (1 - ε) ^ t) ^ r := by
  rw [finProb_forall_pi r (fun I => consistentOracle n s t I (fun u => f (I u)))]
  exact pow_le_pow_left₀ (finProb_nonneg _) (anti_checking_single_sample hHard hs hε0 hε1) r

/-- **Probabilistic Method / Exact Finite Union Bound over ALL `2^(2^n)` Truth Tables**:
Whenever `2^(2^n) * (circuitCountBound n s * (1 - ε)^t)^r < 1`, there exists a fixed family of
`r` samples `Is : Fin r → (Fin t → (Fin n → Bool))` that refutes EVERY `(S, ε)`-approximately
hard truth table `f : TruthTable n` with zero error. -/
theorem exists_exact_sample_family {n s S t r : ℕ} {ε : ℚ}
    (hs : s ≤ S) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hSmall : (2 ^ (2 ^ n) : ℚ) * ((circuitCountBound n s : ℚ) * (1 - ε) ^ t) ^ r < 1) :
    ∃ Is : Fin r → (Fin t → (Fin n → Bool)),
      ∀ f : TruthTable n, ApproxHard n S ε f →
        ∃ j : Fin r, consistentOracle n s t (Is j) (fun u => f (Is j u)) = false := by
  classical
  let badAny : (Fin r → (Fin t → (Fin n → Bool))) → Bool := fun Is =>
    decide (∃ f : TruthTable n, ApproxHard n S ε f ∧
      ∀ j : Fin r, consistentOracle n s t (Is j) (fun u => f (Is j u)) = true)
  have hProbLt : finProb badAny < 1 := by
    let S_hard : Finset (TruthTable n) := Finset.univ.filter (fun f => ApproxHard n S ε f)
    have hSub : Finset.univ.filter (fun Is => badAny Is = true) ⊆
        S_hard.biUnion (fun f => Finset.univ.filter (fun Is : Fin r → (Fin t → (Fin n → Bool)) =>
          decide (∀ j : Fin r, consistentOracle n s t (Is j) (fun u => f (Is j u)) = true) = true)) := by
      intro Is hIs
      simp only [badAny, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hIs
      rcases hIs with ⟨f, hfHard, hfAll⟩
      exact Finset.mem_biUnion.mpr ⟨f, by simp [S_hard, hfHard], by simp [hfAll]⟩
    have hDomPos : (0 : ℚ) < (Fintype.card (Fin r → (Fin t → (Fin n → Bool))) : ℚ) := by
      positivity
    have hSum : finProb badAny ≤
        ∑ f ∈ S_hard, finProb (fun Is : Fin r → (Fin t → (Fin n → Bool)) =>
          decide (∀ j : Fin r, consistentOracle n s t (Is j) (fun u => f (Is j u)) = true)) := by
      unfold finProb
      rw [← Finset.sum_div]
      apply div_le_div_of_nonneg_right _ (le_of_lt hDomPos)
      have hCard : (Finset.univ.filter (fun Is => badAny Is = true)).card ≤
          ∑ f ∈ S_hard, (Finset.univ.filter (fun Is : Fin r → (Fin t → (Fin n → Bool)) =>
            decide (∀ j : Fin r, consistentOracle n s t (Is j) (fun u => f (Is j u)) = true) =
              true)).card :=
        le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
      exact_mod_cast hCard
    have hBound :
        ∑ f ∈ S_hard, finProb (fun Is : Fin r → (Fin t → (Fin n → Bool)) =>
          decide (∀ j : Fin r, consistentOracle n s t (Is j) (fun u => f (Is j u)) = true)) ≤
        (2 ^ (2 ^ n) : ℚ) * ((circuitCountBound n s : ℚ) * (1 - ε) ^ t) ^ r := by
      calc
        ∑ f ∈ S_hard, finProb (fun Is : Fin r → (Fin t → (Fin n → Bool)) =>
            decide (∀ j : Fin r, consistentOracle n s t (Is j) (fun u => f (Is j u)) = true))
          ≤ ∑ _f ∈ S_hard, ((circuitCountBound n s : ℚ) * (1 - ε) ^ t) ^ r := by
            refine Finset.sum_le_sum (fun f hf => ?_)
            have hfHard : ApproxHard n S ε f := (Finset.mem_filter.mp hf).2
            exact anti_checking_multi_sample hfHard hs hε0 hε1
        _ = (S_hard.card : ℚ) * ((circuitCountBound n s : ℚ) * (1 - ε) ^ t) ^ r := by
            simp [Finset.sum_const]
        _ ≤ (2 ^ (2 ^ n) : ℚ) * ((circuitCountBound n s : ℚ) * (1 - ε) ^ t) ^ r := by
            have hNonneg : 0 ≤ ((circuitCountBound n s : ℚ) * (1 - ε) ^ t) ^ r :=
              pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)) _
            have hCardTT : S_hard.card ≤ 2 ^ (2 ^ n) := by
              calc
                S_hard.card ≤ (Finset.univ : Finset (TruthTable n)).card :=
                  Finset.card_filter_le _ _
                _ = 2 ^ (2 ^ n) := card_truthTable n
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCardTT) hNonneg
    linarith
  by_contra hAllBad
  push Not at hAllBad
  have hOne : finProb badAny = 1 := by
    rw [← finProb_const_true (α := Fin r → (Fin t → (Fin n → Bool)))]
    apply finProb_congr
    intro Is
    rcases hAllBad Is with ⟨f, hfHard, hfAll⟩
    simp only [badAny, decide_eq_true_eq]
    refine ⟨f, hfHard, fun j => ?_⟩
    cases hVal : consistentOracle n s t (Is j) (fun u => f (Is j u))
    · exact absurd hVal (hfAll j)
    · rfl
  linarith

/-! ### Explicit Constructive Fan-In Bound `t = O((s log(n+s) + log(n+s)) / ε)` -/

private lemma bernoulli_rat {ε : ℚ} (hε : 0 ≤ ε) :
    ∀ k : ℕ, 1 + (k : ℚ) * ε ≤ (1 + ε) ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := bernoulli_rat hε k
    have hStep : (1 + (k : ℚ) * ε) * (1 + ε) ≤ (1 + ε) ^ k * (1 + ε) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hNonneg : 0 ≤ (k : ℚ) * ε * ε := by positivity
    push_cast
    rw [pow_succ]
    linarith

/-- Explicit local-oracle fan-in parameter `t = ⌈1/ε⌉ * (⌊log₂(4 * circuitCountBound n s)⌋ + 1)`,
which is `O((s log(n + s) + log(n + s)) / ε)`. -/
def localOracleFanInBound (n s : ℕ) (ε : ℚ) : ℕ :=
  Nat.ceil (1 / ε) * (Nat.log 2 (4 * circuitCountBound n s) + 1)

/-- The explicit fan-in `t = localOracleFanInBound n s ε` achieves single-sample anti-checking
error at most `1 / 4`. -/
theorem localOracleFanInBound_spec {n s : ℕ} {ε : ℚ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (circuitCountBound n s : ℚ) * (1 - ε) ^ (localOracleFanInBound n s ε) ≤ 1 / 4 := by
  by_cases hC0 : circuitCountBound n s = 0
  · simp [hC0]
  · set k := Nat.ceil (1 / ε)
    set B := Nat.log 2 (4 * circuitCountBound n s) + 1
    have hk : 1 / ε ≤ (k : ℚ) := Nat.le_ceil (1 / ε)
    have hkε : 1 ≤ (k : ℚ) * ε := by
      have := mul_le_mul_of_nonneg_right hk (le_of_lt hε0)
      rwa [div_mul_cancel₀ 1 (ne_of_gt hε0)] at this
    have hBern : (2 : ℚ) ≤ (1 + ε) ^ k := by
      have := bernoulli_rat (le_of_lt hε0) k
      linarith
    have hOneSub : 1 - ε ≤ (1 + ε)⁻¹ := by
      have hPos : (0 : ℚ) < 1 + ε := by linarith
      rw [inv_eq_one_div, le_div_iff₀ hPos]
      nlinarith
    have hPowK : (1 - ε) ^ k ≤ 1 / 2 := by
      calc
        (1 - ε) ^ k ≤ ((1 + ε)⁻¹) ^ k := pow_le_pow_left₀ (by linarith) hOneSub k
        _ = ((1 + ε) ^ k)⁻¹ := by rw [inv_pow]
        _ ≤ (2 : ℚ)⁻¹ := inv_anti₀ (by norm_num) hBern
        _ = 1 / 2 := by norm_num
    have hPowB : (1 - ε) ^ (k * B) ≤ 1 / (2 ^ B : ℚ) := by
      rw [pow_mul]
      calc
        ((1 - ε) ^ k) ^ B ≤ (1 / 2 : ℚ) ^ B :=
          pow_le_pow_left₀ (pow_nonneg (by linarith) k) hPowK B
        _ = 1 / (2 ^ B : ℚ) := by rw [one_div_pow]
    have hLogNat : 4 * circuitCountBound n s < 2 ^ B :=
      Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (4 * circuitCountBound n s)
    have hLogQ : (4 : ℚ) * (circuitCountBound n s : ℚ) ≤ (2 ^ B : ℚ) := by
      exact_mod_cast le_of_lt hLogNat
    have h2BPos : (0 : ℚ) < (2 ^ B : ℚ) := by positivity
    unfold localOracleFanInBound
    calc
      (circuitCountBound n s : ℚ) * (1 - ε) ^ (k * B)
        ≤ (circuitCountBound n s : ℚ) * (1 / (2 ^ B : ℚ)) :=
          mul_le_mul_of_nonneg_left hPowB (Nat.cast_nonneg _)
      _ = (circuitCountBound n s : ℚ) / (2 ^ B : ℚ) := by ring
      _ ≤ 1 / 4 := by
          rw [div_le_div_iff₀ h2BPos (by norm_num : (0 : ℚ) < 4)]
          linarith

/-! ### Unconditional `[t, O(N)]`-Local Oracle Circuit Upper Bound for Gap-MCSP -/

/-- A single-gate local oracle circuit on `2 ^ n` truth-table bits querying the `t` sampled
coordinates `I : Fin t → (Fin n → Bool)` via `consistentOracle n s t I`. -/
noncomputable def sampleOracleCircuit (n s t : ℕ) (I : Fin t → (Fin n → Bool)) :
    LocalOracleCircuit (2 ^ n) t where
  size := 1
  gates _ := LocalOracleGate.oracleT (consistentOracle n s t I)
    (fun u => ⟨(truthTableInputEquiv n (I u)).val,
      Nat.lt_of_lt_of_le (truthTableInputEquiv n (I u)).isLt (Nat.le_add_right _ _)⟩)
  output := ⟨2 ^ n, Nat.lt_succ_self (2 ^ n)⟩

theorem sampleOracleCircuit_size (n s t : ℕ) (I : Fin t → (Fin n → Bool)) :
    (sampleOracleCircuit n s t I).size = 1 := rfl

theorem sampleOracleCircuit_oracleCount (n s t : ℕ) (I : Fin t → (Fin n → Bool)) :
    (sampleOracleCircuit n s t I).oracleCount = 1 := by
  change (Finset.univ.filter (fun _ : Fin 1 => true = true)).card = 1
  simp

theorem sampleOracleCircuit_eval (n s t : ℕ) (I : Fin t → (Fin n → Bool)) (f : TruthTable n) :
    (sampleOracleCircuit n s t I).eval (truthTableToBits f) =
      consistentOracle n s t I (fun u => f (I u)) := by
  unfold LocalOracleCircuit.eval sampleOracleCircuit
  simp only [evalLocalWires, Nat.add_zero, lt_self_iff_false, ↓reduceDIte,
    LocalOracleGate.oracleT, LocalOracleGate.eval]
  congr 1
  funext u
  simp [truthTableToBits]

theorem sampleOracleCircuit_oraclesComputableIn {n s t S_o : ℕ} {I : Fin t → (Fin n → Bool)}
    (h : HasCircuitSize t S_o (consistentOracle n s t I)) :
    OraclesComputableIn (sampleOracleCircuit n s t I) S_o := by
  intro j
  exact h

/-- **Unconditional Local-Oracle Upper Bound for Gap-MCSP (General `r`-Sample Form)**:
Whenever `s ≤ S`, `0 ≤ ε ≤ 1`, `1 ≤ r`, and `2^(2^n) * (circuitCountBound n s * (1 - ε)^t)^r < 1`,
there exists a concrete `[t, 2*r - 1]`-local oracle circuit `C` (with `r` oracle gates, each
computing `consistentOracle n s t (Is j)`) solving `GapMCSP n s S ε` with **zero error** on
all `2^(2^n)` truth tables. -/
theorem gap_mcsp_has_local_oracle_circuit {n s S t r : ℕ} {ε : ℚ}
    (hs : s ≤ S) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hr : 1 ≤ r)
    (hSmall : (2 ^ (2 ^ n) : ℚ) * ((circuitCountBound n s : ℚ) * (1 - ε) ^ t) ^ r < 1) :
    ∃ (Is : Fin r → (Fin t → (Fin n → Bool))) (C : LocalOracleCircuit (2 ^ n) t),
      C.size = 2 * r - 1 ∧
      C.oracleCount = r ∧
      (∀ S_o, (∀ j : Fin r, HasCircuitSize t S_o (consistentOracle n s t (Is j))) →
        OraclesComputableIn C S_o) ∧
      (GapMCSP n s S ε).SolvedBy (fun f => C.eval (truthTableToBits f)) := by
  rcases exists_exact_sample_family hs hε0 hε1 hSmall with ⟨Is, hRefute⟩
  let cs : Fin r → LocalOracleCircuit (2 ^ n) t := fun j => sampleOracleCircuit n s t (Is j)
  let C : LocalOracleCircuit (2 ^ n) t := LocalOracleCircuit.andFin r cs
  refine ⟨Is, C, ?_, ?_, ?_, ?_, ?_⟩
  · exact LocalOracleCircuit.size_andFin_of_unit r hr cs (fun _ => rfl)
  · rw [LocalOracleCircuit.oracleCount_andFin]
    simp [cs, sampleOracleCircuit_oracleCount]
  · intro S_o hAll
    exact OraclesComputableIn.andFin r cs (fun j => sampleOracleCircuit_oraclesComputableIn (hAll j))
  · intro f hfYes
    rw [LocalOracleCircuit.eval_andFin]
    intro j
    rw [sampleOracleCircuit_eval]
    exact consistentOracle_of_hasCircuitSize hfYes (Is j)
  · intro f hfNo
    rcases hRefute f hfNo with ⟨j, hj⟩
    cases hEv : C.eval (truthTableToBits f)
    · exact hEv
    · exfalso
      have hAll := (LocalOracleCircuit.eval_andFin r cs (truthTableToBits f)).mp hEv
      have hjTrue := hAll j
      rw [sampleOracleCircuit_eval] at hjTrue
      rw [hj] at hjTrue
      exact Bool.false_ne_true hjTrue

/-- **Linear-Size `[t, 2N]`-Local Oracle Upper Bound for Gap-MCSP (CHOPRS Proposition / Theorem 1)**:
Whenever `(circuitCountBound n s : ℚ) * (1 - ε)^t ≤ 1 / 4` (with `s ≤ S`, `0 ≤ ε ≤ 1`),
`GapMCSP n s S ε` on `N = 2^n`-bit truth tables is solved with zero error by a
`[t, 2 * 2^n - 1]`-local oracle circuit with `2^n` oracle gates. -/
theorem gap_mcsp_linear_local_oracle {n s S t : ℕ} {ε : ℚ}
    (hs : s ≤ S) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hQuarter : (circuitCountBound n s : ℚ) * (1 - ε) ^ t ≤ 1 / 4) :
    ∃ (Is : Fin (2 ^ n) → (Fin t → (Fin n → Bool))) (C : LocalOracleCircuit (2 ^ n) t),
      C.size = 2 * 2 ^ n - 1 ∧
      C.oracleCount = 2 ^ n ∧
      (∀ S_o, (∀ j : Fin (2 ^ n), HasCircuitSize t S_o (consistentOracle n s t (Is j))) →
        OraclesComputableIn C S_o) ∧
      (GapMCSP n s S ε).SolvedBy (fun f => C.eval (truthTableToBits f)) := by
  have hPowGe : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hSmall : (2 ^ (2 ^ n) : ℚ) * ((circuitCountBound n s : ℚ) * (1 - ε) ^ t) ^ (2 ^ n) < 1 := by
    have hNonneg : 0 ≤ (circuitCountBound n s : ℚ) * (1 - ε) ^ t :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
    calc
      (2 ^ (2 ^ n) : ℚ) * ((circuitCountBound n s : ℚ) * (1 - ε) ^ t) ^ (2 ^ n)
        ≤ (2 ^ (2 ^ n) : ℚ) * (1 / 4 : ℚ) ^ (2 ^ n) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hNonneg hQuarter (2 ^ n)) (by positivity)
      _ = (2 * (1 / 4 : ℚ)) ^ (2 ^ n) := by rw [mul_pow]
      _ = (1 / 2 : ℚ) ^ (2 ^ n) := by norm_num
      _ ≤ (1 / 2 : ℚ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hPowGe
      _ < 1 := by norm_num
  exact gap_mcsp_has_local_oracle_circuit hs hε0 hε1 hPowGe hSmall

/-- **Unconditional Explicit Local-Oracle Upper Bound for Gap-MCSP**:
For ANY `n, s, S, ε` with `s ≤ S` and `0 < ε ≤ 1`, setting `t = localOracleFanInBound n s ε`,
`GapMCSP n s S ε` is solved with zero error on ALL `2^(2^n)` truth tables by a
`[t, 2 * 2^n]`-local oracle circuit (hence also a `[t, 4 * 2^n]`-local oracle circuit). -/
theorem gap_mcsp_explicit_local_oracle {n s S : ℕ} {ε : ℚ}
    (hs : s ≤ S) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (Is : Fin (2 ^ n) → (Fin (localOracleFanInBound n s ε) → (Fin n → Bool)))
      (C : LocalOracleCircuit (2 ^ n) (localOracleFanInBound n s ε)),
      C.size ≤ 2 * 2 ^ n ∧
      C.oracleCount = 2 ^ n ∧
      (∀ S_o, (∀ j : Fin (2 ^ n),
          HasCircuitSize (localOracleFanInBound n s ε) S_o
            (consistentOracle n s (localOracleFanInBound n s ε) (Is j))) →
        OraclesComputableIn C S_o) ∧
      (GapMCSP n s S ε).SolvedBy (fun f => C.eval (truthTableToBits f)) := by
  rcases gap_mcsp_linear_local_oracle hs (le_of_lt hε0) hε1
      (localOracleFanInBound_spec hε0 hε1) with ⟨Is, C, hSz, hOr, hComp, hSol⟩
  exact ⟨Is, C, by omega, hOr, hComp, hSol⟩

/-! ## Section 4: Hardness Magnification (Oliveira–Santhanam 2018) & Anti-Naturalization -/

/-- A promise problem `prob` on `N`-bit inputs has a standard straight-line Boolean circuit
solver of size at most `S`. -/
def PromiseHasCircuitSize (N S : ℕ) (prob : PromiseProblem (Fin N → Bool)) : Prop :=
  ∃ c : SLCircuit N, c.size ≤ S ∧ prob.SolvedBy c.eval

/-- A truth-table promise problem `prob` on `TruthTable n` has a standard `SLCircuit (2 ^ n)`
solver of size at most `S`. -/
def TruthTablePromiseHasCircuitSize (n S : ℕ) (prob : PromiseProblem (TruthTable n)) : Prop :=
  ∃ c : SLCircuit (2 ^ n), c.size ≤ S ∧ prob.SolvedBy (fun f => c.eval (truthTableToBits f))

/-- **General Hardness Magnification from Small Local-Oracle Circuits**:
If a promise problem `prob` is solved by a local oracle circuit `C : LocalOracleCircuit N t`,
yet NO standard straight-line Boolean circuit of size `≤ (C.size - C.oracleCount) + C.oracleCount * S_o`
solves `prob`, then some oracle gate of `C` cannot be computed by any standard circuit of size `≤ S_o`. -/
theorem hardness_magnification_from_small_local_oracle {N t S_o : ℕ}
    {prob : PromiseProblem (Fin N → Bool)} (C : LocalOracleCircuit N t)
    (hSol : prob.SolvedBy C.eval)
    (hHard : ¬ PromiseHasCircuitSize N ((C.size - C.oracleCount) + C.oracleCount * S_o) prob) :
    ¬ OraclesComputableIn C S_o := by
  intro hComp
  rcases compile_localOracle_to_SLCircuit C hComp with ⟨c, hcSz, hcEv⟩
  exact hHard ⟨c, hcSz, by rwa [hcEv]⟩

/-- **Oliveira–Santhanam Hardness Magnification for Gap-MCSP (Parametric Form)**:
Assume `s ≤ S`, `0 ≤ ε ≤ 1`, and `(circuitCountBound n s : ℚ) * (1 - ε)^t ≤ 1 / 4`.
If `GapMCSP n s S ε` on `N = 2^n`-bit truth tables cannot be solved by any standard Boolean
circuit of size `≤ 2^n * (S_o + 1)` (only a factor `S_o + 1` above linear in `N`!), then there
exists a `t`-sample `I : Fin t → (Fin n → Bool)` such that the `t`-bit consistency predicate
`consistentOracle n s t I` requires standard circuit size strictly greater than `S_o`. -/
theorem hardness_magnification_from_gap_mcsp {n s S t S_o : ℕ} {ε : ℚ}
    (hs : s ≤ S) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hQuarter : (circuitCountBound n s : ℚ) * (1 - ε) ^ t ≤ 1 / 4)
    (hNoSmall : ¬ TruthTablePromiseHasCircuitSize n (2 ^ n * (S_o + 1)) (GapMCSP n s S ε)) :
    ∃ I : Fin t → (Fin n → Bool), ¬ HasCircuitSize t S_o (consistentOracle n s t I) := by
  rcases gap_mcsp_linear_local_oracle hs hε0 hε1 hQuarter with
    ⟨Is, C, hSz, hOr, hComp, hSol⟩
  by_contra hAll
  push Not at hAll
  have hOrComp : OraclesComputableIn C S_o := hComp S_o (fun j => hAll (Is j))
  rcases compile_localOracle_to_SLCircuit C hOrComp with ⟨c, hcSz, hcEv⟩
  have hBound : (C.size - C.oracleCount) + C.oracleCount * S_o ≤ 2 ^ n * (S_o + 1) := by
    rw [hSz, hOr]
    have hPos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hSub : 2 * 2 ^ n - 1 - 2 ^ n ≤ 2 ^ n := by omega
    calc
      2 * 2 ^ n - 1 - 2 ^ n + 2 ^ n * S_o
        ≤ 2 ^ n + 2 ^ n * S_o := Nat.add_le_add_right hSub _
      _ = 2 ^ n * (S_o + 1) := by ring
  refine hNoSmall ⟨c, le_trans hcSz hBound, ?_⟩
  have hFun : (fun f => c.eval (truthTableToBits f)) = (fun f => C.eval (truthTableToBits f)) := by
    funext f
    exact congrFun hcEv (truthTableToBits f)
  rwa [hFun]

/-- **Oliveira–Santhanam Hardness Magnification Theorem (`hardness_magnification_mcsp`)**:
Unconditional explicit-parameter form with `t = localOracleFanInBound n s ε`:
a slightly superlinear `> 2^n * (S_o + 1)` standard circuit lower bound for `GapMCSP n s S ε`
magnifies to a `> S_o` circuit lower bound on `t`-bit inputs for `consistentOracle n s t I`. -/
theorem hardness_magnification_mcsp {n s S S_o : ℕ} {ε : ℚ}
    (hs : s ≤ S) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hNoSmall : ¬ TruthTablePromiseHasCircuitSize n (2 ^ n * (S_o + 1)) (GapMCSP n s S ε)) :
    ∃ I : Fin (localOracleFanInBound n s ε) → (Fin n → Bool),
      ¬ HasCircuitSize (localOracleFanInBound n s ε) S_o
        (consistentOracle n s (localOracleFanInBound n s ε) I) :=
  hardness_magnification_from_gap_mcsp hs (le_of_lt hε0) hε1
    (localOracleFanInBound_spec hε0 hε1) hNoSmall

/-- **Asymptotic / Infinitely-Often Hardness Magnification**:
If `GapMCSP n (s n) (S n) (ε n)` requires circuit size `> 2^n * (S_o n + 1)` for infinitely
many `n`, then for infinitely many `n` there exists a sample `I` of size
`t = localOracleFanInBound n (s n) (ε n)` whose `t`-bit consistency oracle requires standard
circuit size strictly greater than `S_o n`. -/
theorem asymptotic_hardness_magnification
    {s S S_o : ℕ → ℕ} {ε : ℕ → ℚ}
    (hParam : ∀ n, s n ≤ S n ∧ 0 < ε n ∧ ε n ≤ 1)
    (hIO : ∀ N₀, ∃ n ≥ N₀,
      ¬ TruthTablePromiseHasCircuitSize n (2 ^ n * (S_o n + 1)) (GapMCSP n (s n) (S n) (ε n))) :
    ∀ N₀, ∃ n ≥ N₀, ∃ I : Fin (localOracleFanInBound n (s n) (ε n)) → (Fin n → Bool),
      ¬ HasCircuitSize (localOracleFanInBound n (s n) (ε n)) (S_o n)
        (consistentOracle n (s n) (localOracleFanInBound n (s n) (ε n)) I) := by
  intro N₀
  rcases hIO N₀ with ⟨n, hn, hHard⟩
  rcases hParam n with ⟨hs, hε0, hε1⟩
  exact ⟨n, hn, hardness_magnification_mcsp hs hε0 hε1 hHard⟩

/-! ### Shannon Largeness for Approximate Circuit Hardness (Chernoff Hamming Ball Bound) -/

private lemma sum_powerset_pow_card {α : Type*} [DecidableEq α] (p : ℚ) :
    ∀ s : Finset α, ∑ A ∈ s.powerset, p ^ A.card = (1 + p) ^ s.card := by
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hDisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro A hA₁ hA₂
      rcases Finset.mem_image.mp hA₂ with ⟨B, _, rfl⟩
      have haIn : a ∈ insert a B := Finset.mem_insert_self a B
      have hSub : insert a B ⊆ s := Finset.mem_powerset.mp hA₁
      exact ha (hSub haIn)
    have hInj : Set.InjOn (insert a) (s.powerset : Set (Finset α)) := by
      intro A hA B hB hEq
      have haA : a ∉ A := fun h => ha (Finset.mem_powerset.mp hA h)
      have haB : a ∉ B := fun h => ha (Finset.mem_powerset.mp hB h)
      have hErase := congrArg (fun t => t.erase a) hEq
      simpa [Finset.erase_insert haA, Finset.erase_insert haB] using hErase
    rw [Finset.powerset_insert, Finset.sum_union hDisj, Finset.sum_image hInj,
      Finset.card_insert_of_notMem ha, pow_succ]
    have hImg : ∑ A ∈ s.powerset, p ^ (insert a A).card =
        (∑ A ∈ s.powerset, p ^ A.card) * p := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun A hA => ?_)
      have haA : a ∉ A := fun h => ha (Finset.mem_powerset.mp hA h)
      rw [Finset.card_insert_of_notMem haA, pow_succ]
    rw [hImg, ih]
    ring

/-- The Hamming ball of radius `m` around a truth table `g : TruthTable n`. -/
def hammingBall (n m : ℕ) (g : TruthTable n) : Finset (TruthTable n) :=
  Finset.univ.filter (fun f : TruthTable n => disagreeCard f g ≤ m)

/-- **Elementary Chernoff Hamming Ball Bound**:
For any `g : TruthTable n` and radius `m`, at most `(3/2)^(2^n) * 2^m` truth tables lie within
Hamming distance `≤ m` of `g`. -/
theorem card_hammingBall_le (n m : ℕ) (g : TruthTable n) :
    ((hammingBall n m g).card : ℚ) ≤ (3 / 2 : ℚ) ^ (2 ^ n) * (2 : ℚ) ^ m := by
  let diffSets : Finset (Finset (Fin n → Bool)) :=
    Finset.univ.filter (fun A : Finset (Fin n → Bool) => A.card ≤ m)
  have hBij : (hammingBall n m g).card = diffSets.card := by
    refine Finset.card_bij
      (fun f _ => Finset.univ.filter (fun x : Fin n → Bool => f x ≠ g x)) ?_ ?_ ?_
    · intro f hf
      simp only [hammingBall, diffSets, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      exact hf
    · intro f₁ _ f₂ _ hEq
      funext x
      have hMem : x ∈ Finset.univ.filter (fun y : Fin n → Bool => f₁ y ≠ g y) ↔
          x ∈ Finset.univ.filter (fun y : Fin n → Bool => f₂ y ≠ g y) := by rw [hEq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hMem
      cases h1 : f₁ x <;> cases h2 : f₂ x <;> cases hg : g x <;> simp_all
    · intro A hA
      simp only [diffSets, Finset.mem_filter, Finset.mem_univ, true_and] at hA
      let f : TruthTable n := fun x => if x ∈ A then !g x else g x
      have hFilter : Finset.univ.filter (fun x : Fin n → Bool => f x ≠ g x) = A := by
        ext x
        simp only [f, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hx : x ∈ A
        · simp [hx]
        · simp [hx]
      refine ⟨f, ?_, hFilter⟩
      simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and]
      unfold disagreeCard
      rw [hFilter]
      exact hA
  rw [hBij]
  have hWeighted : (1 / 2 : ℚ) ^ m * (diffSets.card : ℚ) ≤ (3 / 2 : ℚ) ^ (2 ^ n) := by
    calc
      (1 / 2 : ℚ) ^ m * (diffSets.card : ℚ)
        = ∑ _A ∈ diffSets, (1 / 2 : ℚ) ^ m := by
          simp [Finset.sum_const, mul_comm]
      _ ≤ ∑ A ∈ diffSets, (1 / 2 : ℚ) ^ A.card := by
          refine Finset.sum_le_sum (fun A hA => ?_)
          have hLe : A.card ≤ m := (Finset.mem_filter.mp hA).2
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hLe
      _ ≤ ∑ A ∈ (Finset.univ : Finset (Fin n → Bool)).powerset, (1 / 2 : ℚ) ^ A.card := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun A _ => by simp) (fun _ _ _ => by positivity)
      _ = (1 + 1 / 2 : ℚ) ^ (Finset.univ : Finset (Fin n → Bool)).card :=
          sum_powerset_pow_card (1 / 2 : ℚ) Finset.univ
      _ = (3 / 2 : ℚ) ^ (2 ^ n) := by
          have hC : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
            simp [Fintype.card_bool, Fintype.card_fin]
          rw [hC]
          norm_num
  have hMul : (2 : ℚ) ^ m * ((1 / 2 : ℚ) ^ m * (diffSets.card : ℚ)) = (diffSets.card : ℚ) := by
    rw [← mul_assoc, ← mul_pow]
    norm_num
  calc
    (diffSets.card : ℚ)
      = (2 : ℚ) ^ m * ((1 / 2 : ℚ) ^ m * (diffSets.card : ℚ)) := hMul.symm
    _ ≤ (2 : ℚ) ^ m * (3 / 2 : ℚ) ^ (2 ^ n) :=
        mul_le_mul_of_nonneg_left hWeighted (by positivity)
    _ = (3 / 2 : ℚ) ^ (2 ^ n) * (2 : ℚ) ^ m := mul_comm _ _

/-- Boolean indicator for `(S, ε)`-approximate circuit hardness on `TruthTable n`. -/
noncomputable def isApproxHard (n S : ℕ) (ε : ℚ) (f : TruthTable n) : Bool :=
  @decide (ApproxHard n S ε f) (Classical.dec _)

/-- **Shannon Largeness of Approximate Circuit Hardness**:
For any `m : ℕ` bounding `disagreeCard` below `ε * 2^n` (i.e. `∀ k, (k : ℚ) / 2^n < ε → k ≤ m`),
the density of `(S, ε)`-approximately hard truth tables is at least
`1 - circuitCountBound n S * (3/2)^(2^n) * 2^m / 2^(2^n)`. -/
theorem approxHard_density_ge {n S m : ℕ} {ε : ℚ}
    (hm : ∀ k : ℕ, (k : ℚ) / (2 ^ n : ℚ) < ε → k ≤ m) :
    1 - (circuitCountBound n S : ℚ) * ((3 / 2 : ℚ) ^ (2 ^ n) * (2 : ℚ) ^ m) /
        (2 ^ (2 ^ n) : ℚ) ≤ finProb (isApproxHard n S ε) := by
  classical
  have hNot : finProb (isApproxHard n S ε) = 1 - finProb (fun f => !isApproxHard n S ε f) := by
    have h := finProb_not (isApproxHard n S ε)
    linarith
  rw [hNot]
  have hEasySub :
      Finset.univ.filter (fun f : TruthTable n => (!isApproxHard n S ε f) = true) ⊆
        Finset.univ.biUnion (fun c : SLCircuitOfSize n S => hammingBall n m c.eval) := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true'] at hf
    have hNotHard : ¬ ApproxHard n S ε f := by
      unfold isApproxHard at hf
      exact of_decide_eq_false hf
    unfold ApproxHard at hNotHard
    push Not at hNotHard
    rcases hNotHard with ⟨c, hcSz, hDisLt⟩
    let cPad : SLCircuitOfSize n S := c.body.pad hcSz
    have hEval : cPad.eval = c.eval := c.body.eval_pad hcSz
    refine Finset.mem_biUnion.mpr ⟨cPad, Finset.mem_univ cPad, ?_⟩
    simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and, hEval]
    exact hm (disagreeCard f c.eval) hDisLt
  have hEasyCard :
      ((Finset.univ.filter (fun f : TruthTable n => (!isApproxHard n S ε f) = true)).card : ℚ) ≤
        (circuitCountBound n S : ℚ) * ((3 / 2 : ℚ) ^ (2 ^ n) * (2 : ℚ) ^ m) := by
    have hNat :
        (Finset.univ.filter (fun f : TruthTable n => (!isApproxHard n S ε f) = true)).card ≤
          ∑ c : SLCircuitOfSize n S, (hammingBall n m c.eval).card :=
      le_trans (Finset.card_le_card hEasySub) Finset.card_biUnion_le
    calc
      ((Finset.univ.filter (fun f : TruthTable n => (!isApproxHard n S ε f) = true)).card : ℚ)
        ≤ ((∑ c : SLCircuitOfSize n S, (hammingBall n m c.eval).card : ℕ) : ℚ) := by
          exact_mod_cast hNat
      _ = ∑ c : SLCircuitOfSize n S, ((hammingBall n m c.eval).card : ℚ) := by push_cast; rfl
      _ ≤ ∑ _c : SLCircuitOfSize n S, ((3 / 2 : ℚ) ^ (2 ^ n) * (2 : ℚ) ^ m) :=
          Finset.sum_le_sum (fun c _ => card_hammingBall_le n m c.eval)
      _ = (Fintype.card (SLCircuitOfSize n S) : ℚ) * ((3 / 2 : ℚ) ^ (2 ^ n) * (2 : ℚ) ^ m) := by
          simp [Finset.sum_const, Finset.card_univ]
      _ ≤ (circuitCountBound n S : ℚ) * ((3 / 2 : ℚ) ^ (2 ^ n) * (2 : ℚ) ^ m) := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_slCircuitOfSize_le n S)
            (by positivity)
  have hEasyProb :
      finProb (fun f : TruthTable n => !isApproxHard n S ε f) ≤
        (circuitCountBound n S : ℚ) * ((3 / 2 : ℚ) ^ (2 ^ n) * (2 : ℚ) ^ m) /
          (2 ^ (2 ^ n) : ℚ) := by
    unfold finProb
    rw [card_truthTable n]
    have hPos : (0 : ℚ) < (2 ^ (2 ^ n) : ℚ) := by positivity
    push_cast
    exact div_le_div_of_nonneg_right hEasyCard (le_of_lt hPos)
  linarith

/-! ### Anti-Naturalization & Connection to Razborov–Rudich Natural Proofs -/

/-- Negate a straight-line Boolean circuit `SLCircuit N` by appending one `NOT` gate. -/
def slCircuitNot {N : ℕ} (c : SLCircuit N) : SLCircuit N where
  size := c.size + 1
  body := ⟨snocSLDAG c.body.gates (.not c.body.output), ⟨N + c.size, Nat.lt_succ_self _⟩⟩

theorem slCircuitNot_eval {N : ℕ} (c : SLCircuit N) (x : Fin N → Bool) :
    (slCircuitNot c).eval x = !c.eval x := by
  unfold slCircuitNot SLCircuit.eval SLCircuitOfSize.eval
  exact evalSLWires_snocSLDAG_last c.body.gates (.not c.body.output) x

/-- **Useful + Large Properties Partially Solve Gap-MCSP**:
If a combinatorial property `P : TruthTable n → Bool` is useful against `HasSmallCircuit n s`
and `δ`-large (as in `NaturalProofs.lean`), then `!P` accepts EVERY `YES` instance of
`GapMCSP n s S ε` with zero error, rejects at least a `δ`-fraction of all truth tables,
and rejects at least a `δ - (1 - finProb (isApproxHard n S ε))` fraction of `NO` instances. -/
theorem useful_large_solves_gap_mcsp_on_large_fraction {n s S : ℕ} {ε δ : ℚ}
    {P : TruthTable n → Bool}
    (hUseful : IsUseful P (HasSmallCircuit n s))
    (hLarge : IsLarge P δ) :
    (∀ f : TruthTable n, (GapMCSP n s S ε).yes f → (!P f) = true) ∧
    (δ ≤ finProb (fun f : TruthTable n => P f)) ∧
    (δ - (1 - finProb (isApproxHard n S ε)) ≤
      finProb (fun f : TruthTable n => isApproxHard n S ε f && P f)) := by
  refine ⟨fun f hf => by simp [hUseful f hf], hLarge, ?_⟩
  have hSub :
      Finset.univ.filter (fun f : TruthTable n => P f = true) ⊆
        Finset.univ.filter (fun f : TruthTable n => (isApproxHard n S ε f && P f) = true) ∪
        Finset.univ.filter (fun f : TruthTable n => (!isApproxHard n S ε f) = true) := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hf ⊢
    cases hA : isApproxHard n S ε f
    · right; simp
    · left; simp [hf]
  have hCard :
      (Finset.univ.filter (fun f : TruthTable n => P f = true)).card ≤
        (Finset.univ.filter (fun f : TruthTable n => (isApproxHard n S ε f && P f) = true)).card +
        (Finset.univ.filter (fun f : TruthTable n => (!isApproxHard n S ε f) = true)).card :=
    le_trans (Finset.card_le_card hSub) (Finset.card_union_le _ _)
  have hProb :
      finProb P ≤ finProb (fun f => isApproxHard n S ε f && P f) +
        finProb (fun f => !isApproxHard n S ε f) := by
    unfold finProb
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hCard
  have hNot : finProb (fun f => !isApproxHard n S ε f) = 1 - finProb (isApproxHard n S ε) :=
    finProb_not (isApproxHard n S ε)
  unfold IsLarge at hLarge
  linarith

/-- **Anti-Naturalization Theorem (`magnification_rules_out_natural_proofs`)**:
If `GapMCSP n s S ε` cannot be solved by any standard straight-line Boolean circuit of size
`≤ T + 1` (the exact hypothesis needed to trigger Hardness Magnification!), then NO
`circuitDistinguishers n T`-constructive natural proof (or even any `T`-constructive property)
can distinguish `HasSmallCircuit n s` from `ApproxHard n S ε`. -/
theorem magnification_rules_out_natural_proofs {n s S T : ℕ} {ε : ℚ}
    (hNoSmall : ¬ TruthTablePromiseHasCircuitSize n (T + 1) (GapMCSP n s S ε)) :
    ¬ ∃ P : TruthTable n → Bool,
      IsUseful P (HasSmallCircuit n s) ∧
      (∀ f : TruthTable n, ApproxHard n S ε f → P f = true) ∧
      IsConstructive P (circuitDistinguishers n T) := by
  rintro ⟨P, hUseful, hHardAcc, ⟨c, hcSz, hcEv⟩⟩
  refine hNoSmall ⟨slCircuitNot c, by simp [slCircuitNot]; omega, ?_, ?_⟩
  · intro f hfYes
    dsimp only
    rw [slCircuitNot_eval, ← hcEv f, hUseful f hfYes]
    rfl
  · intro f hfNo
    dsimp only
    rw [slCircuitNot_eval, ← hcEv f, hHardAcc f hfNo]
    rfl

/-- **PRF Security Implies Gap-MCSP Circuit Lower Bound (Razborov–Rudich Connection)**:
If `HasCircuitSize n s` contains a PRF family secure against `circuitDistinguishers n (T + 1)`
with advantage `< δ`, and `ApproxHard n S ε` has density `≥ δ`, then NO standard circuit of
size `≤ T` can solve `GapMCSP n s S ε`. -/
theorem prf_implies_gap_mcsp_hard
    {n s S T : ℕ} {K : Type*} [Fintype K] [Nonempty K] {ε δ : ℚ}
    (prf : PRFFamily n K)
    (hIn : prf.InClass (HasCircuitSize n s))
    (hSec : IsPRFSecure prf (circuitDistinguishers n (T + 1)) δ)
    (hDense : δ ≤ finProb (isApproxHard n S ε)) :
    ¬ TruthTablePromiseHasCircuitSize n T (GapMCSP n s S ε) := by
  rintro ⟨c, hcSz, hYes, hNo⟩
  let C : TruthTable n → Bool := fun f => !c.eval (truthTableToBits f)
  have hUseful : IsUseful C (HasCircuitSize n s) := by
    intro f hf
    simp [C, hYes f hf]
  have hLarge : IsLarge C δ := by
    unfold IsLarge
    refine le_trans hDense (finProb_mono (fun f hf => ?_))
    have hHard : ApproxHard n S ε f := by
      simpa [isApproxHard] using hf
    simp [C, hNo f hHard]
  have hCons : IsConstructive C (circuitDistinguishers n (T + 1)) := by
    refine ⟨slCircuitNot c, by simp [slCircuitNot]; omega, fun f => ?_⟩
    exact (slCircuitNot_eval c (truthTableToBits f)).symm
  exact razborov_rudich_circuits prf hIn hSec ⟨C, hUseful, hLarge, hCons⟩

/-! ## Section 5: Local-Oracle Circuit Counting, Concrete Robustness & The CHOPRS Locality Barrier -/

/-! ### Part 5A: Counting Bound & Non-Vacuity of `[t, s]`-Local Oracle Circuits -/

/-- Exact-size local oracle circuit on `N` inputs with oracle fan-in `≤ t` and exactly `s` gates. -/
structure LocalOracleCircuitOfSize (N t s : ℕ) where
  gates : ∀ j : Fin s, LocalOracleGate N t (N + j.val)
  output : Fin (N + s)

/-- Evaluate an exact-size local oracle circuit. -/
def LocalOracleCircuitOfSize.eval {N t s : ℕ} (C : LocalOracleCircuitOfSize N t s)
    (x : Fin N → Bool) : Bool :=
  evalLocalWires C.gates x s le_rfl C.output

/-- Pad an exact-size local oracle circuit from `k` gates to `s ≥ k` gates with dummy constants. -/
def LocalOracleCircuitOfSize.pad {N t k s : ℕ} (C : LocalOracleCircuitOfSize N t k) (hk : k ≤ s) :
    LocalOracleCircuitOfSize N t s where
  gates j := if h : j.val < k then C.gates ⟨j.val, h⟩ else .const false
  output := ⟨C.output.val, Nat.lt_of_lt_of_le C.output.isLt (Nat.add_le_add_left hk N)⟩

theorem LocalOracleCircuitOfSize.eval_pad {N t k s : ℕ} (C : LocalOracleCircuitOfSize N t k)
    (hk : k ≤ s) : (C.pad hk).eval = C.eval := by
  funext x
  unfold LocalOracleCircuitOfSize.eval
  rw [evalLocalWires_stable (C.pad hk).gates x hk le_rfl (C.pad hk).output C.output.isLt]
  have hPref : evalLocalWires (C.pad hk).gates x k hk = evalLocalWires C.gates x k le_rfl := by
    apply evalLocalWires_prefix
    intro j hj
    simp [LocalOracleCircuitOfSize.pad, hj]
  exact congrFun hPref C.output

theorem hasLocalOracleSize_iff_exists_ofSize (N t s : ℕ) (F : (Fin N → Bool) → Bool) :
    HasLocalOracleSize N t s F ↔ ∃ C : LocalOracleCircuitOfSize N t s, C.eval = F := by
  constructor
  · rintro ⟨C, hSz, hEv⟩
    let C' : LocalOracleCircuitOfSize N t C.size := ⟨C.gates, C.output⟩
    refine ⟨C'.pad hSz, ?_⟩
    rw [C'.eval_pad hSz]
    exact hEv
  · rintro ⟨C, hEv⟩
    exact ⟨⟨s, C.gates, C.output⟩, le_rfl, hEv⟩

/-- Explicit equivalence exhibiting `LocalOracleGate N t w` as a finite type. -/
def localOracleGateEquiv (N t w : ℕ) :
    LocalOracleGate N t w ≃
      ((Bool ⊕ Fin N) ⊕ (Fin w ⊕ (Fin w × Fin w ⊕ Fin w × Fin w))) ⊕
      (Σ k : Fin (t + 1), ((Fin k.val → Bool) → Bool) × (Fin k.val → Fin w)) where
  toFun
    | .const b => Sum.inl (Sum.inl (Sum.inl b))
    | .var i => Sum.inl (Sum.inl (Sum.inr i))
    | .not a => Sum.inl (Sum.inr (Sum.inl a))
    | .and a b => Sum.inl (Sum.inr (Sum.inr (Sum.inl (a, b))))
    | .or a b => Sum.inl (Sum.inr (Sum.inr (Sum.inr (a, b))))
    | .oracle k O ws => Sum.inr ⟨k, (O, ws)⟩
  invFun
    | Sum.inl (Sum.inl (Sum.inl b)) => .const b
    | Sum.inl (Sum.inl (Sum.inr i)) => .var i
    | Sum.inl (Sum.inr (Sum.inl a)) => .not a
    | Sum.inl (Sum.inr (Sum.inr (Sum.inl (a, b)))) => .and a b
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (a, b)))) => .or a b
    | Sum.inr ⟨k, (O, ws)⟩ => .oracle k O ws
  left_inv g := by cases g <;> rfl
  right_inv x := by
    rcases x with ((b | i) | (a | (⟨a, b⟩ | ⟨a, b⟩))) | ⟨k, O, ws⟩ <;> rfl

noncomputable instance instFintypeLocalOracleGate (N t w : ℕ) : Fintype (LocalOracleGate N t w) :=
  Fintype.ofEquiv _ (localOracleGateEquiv N t w).symm

/-- Explicit equivalence exhibiting `LocalOracleCircuitOfSize N t s` as a finite type. -/
def localOracleCircuitOfSizeEquiv (N t s : ℕ) :
    LocalOracleCircuitOfSize N t s ≃
      (∀ j : Fin s, LocalOracleGate N t (N + j.val)) × Fin (N + s) where
  toFun C := (C.gates, C.output)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instFintypeLocalOracleCircuitOfSize (N t s : ℕ) :
    Fintype (LocalOracleCircuitOfSize N t s) :=
  Fintype.ofEquiv _ (localOracleCircuitOfSizeEquiv N t s).symm

/-- Upper bound on the number of `LocalOracleGate N t w` choices. -/
def localOracleGateBound (N t w : ℕ) : ℕ :=
  2 + N + w + 2 * w ^ 2 + (t + 1) * 2 ^ (2 ^ t) * (w + 1) ^ t

/-- Upper bound on the number of `N`-bit Boolean functions computable by `[t, s]`-local oracle
circuits. -/
def localOracleCountBound (N t s : ℕ) : ℕ :=
  (localOracleGateBound N t (N + s)) ^ s * (N + s)

theorem card_localOracleGate_le (N t w : ℕ) :
    Fintype.card (LocalOracleGate N t w) ≤ localOracleGateBound N t w := by
  unfold localOracleGateBound
  rw [Fintype.card_congr (localOracleGateEquiv N t w)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_sigma, Fintype.card_pi]
  have hStd : 2 + N + (w + (w * w + w * w)) = 2 + N + w + 2 * w ^ 2 := by ring
  rw [hStd]
  apply Nat.add_le_add_left
  calc
    ∑ k : Fin (t + 1), (∏ _ : Fin k.val → Bool, 2) * (∏ _ : Fin k.val, w)
      = ∑ k : Fin (t + 1), 2 ^ (2 ^ k.val) * w ^ k.val := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        simp [Finset.prod_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin]
    _ ≤ ∑ _k : Fin (t + 1), 2 ^ (2 ^ t) * (w + 1) ^ t := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        have hk : k.val ≤ t := Nat.le_of_lt_succ k.isLt
        have h1 : 2 ^ (2 ^ k.val) ≤ 2 ^ (2 ^ t) :=
          Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) hk)
        have h2 : w ^ k.val ≤ (w + 1) ^ t := by
          calc
            w ^ k.val ≤ (w + 1) ^ k.val := Nat.pow_le_pow_left (Nat.le_succ w) k.val
            _ ≤ (w + 1) ^ t := Nat.pow_le_pow_right (Nat.succ_pos w) hk
        exact Nat.mul_le_mul h1 h2
    _ = (t + 1) * (2 ^ (2 ^ t) * (w + 1) ^ t) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    _ = (t + 1) * 2 ^ (2 ^ t) * (w + 1) ^ t := by ring

theorem localOracleGateBound_mono {N t w₁ w₂ : ℕ} (h : w₁ ≤ w₂) :
    localOracleGateBound N t w₁ ≤ localOracleGateBound N t w₂ := by
  unfold localOracleGateBound
  have h1 : w₁ ^ 2 ≤ w₂ ^ 2 := Nat.pow_le_pow_left h 2
  have h2 : (w₁ + 1) ^ t ≤ (w₂ + 1) ^ t := Nat.pow_le_pow_left (Nat.add_le_add_right h 1) t
  have h3 : (t + 1) * 2 ^ (2 ^ t) * (w₁ + 1) ^ t ≤ (t + 1) * 2 ^ (2 ^ t) * (w₂ + 1) ^ t :=
    Nat.mul_le_mul_left _ h2
  omega

theorem card_localOracleCircuitOfSize_le (N t s : ℕ) :
    Fintype.card (LocalOracleCircuitOfSize N t s) ≤ localOracleCountBound N t s := by
  unfold localOracleCountBound
  rw [Fintype.card_congr (localOracleCircuitOfSizeEquiv N t s)]
  rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin]
  apply Nat.mul_le_mul_right
  calc
    ∏ j : Fin s, Fintype.card (LocalOracleGate N t (N + j.val))
      ≤ ∏ _j : Fin s, localOracleGateBound N t (N + s) := by
        refine Finset.prod_le_prod' (fun j _ => ?_)
        exact le_trans (card_localOracleGate_le N t (N + j.val))
          (localOracleGateBound_mono (by omega))
    _ = (localOracleGateBound N t (N + s)) ^ s := by
        simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Non-Vacuity of the Locality Barrier (Shannon Counting for Local Oracle Circuits)**:
Whenever `localOracleCountBound N t s < 2 ^ (2 ^ N)`, there exists an `N`-bit Boolean function
that CANNOT be computed by any `[t, s]`-local oracle circuit. -/
theorem exists_function_not_in_localOracleSize {N t s : ℕ}
    (h : localOracleCountBound N t s < 2 ^ (2 ^ N)) :
    ∃ F : (Fin N → Bool) → Bool, ¬ HasLocalOracleSize N t s F := by
  classical
  have hCardEasy :
      (Finset.univ.filter (fun F : (Fin N → Bool) → Bool => HasLocalOracleSize N t s F)).card ≤
        localOracleCountBound N t s := by
    have hSub :
        Finset.univ.filter (fun F : (Fin N → Bool) → Bool => HasLocalOracleSize N t s F) ⊆
          Finset.univ.image (LocalOracleCircuitOfSize.eval (N := N) (t := t) (s := s)) := by
      intro F hF
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF
      rcases (hasLocalOracleSize_iff_exists_ofSize N t s F).mp hF with ⟨C, rfl⟩
      exact Finset.mem_image_of_mem _ (Finset.mem_univ C)
    calc
      (Finset.univ.filter (fun F : (Fin N → Bool) → Bool => HasLocalOracleSize N t s F)).card
        ≤ (Finset.univ.image (LocalOracleCircuitOfSize.eval (N := N) (t := t) (s := s))).card :=
          Finset.card_le_card hSub
      _ ≤ (Finset.univ : Finset (LocalOracleCircuitOfSize N t s)).card := Finset.card_image_le
      _ = Fintype.card (LocalOracleCircuitOfSize N t s) := Finset.card_univ
      _ ≤ localOracleCountBound N t s := card_localOracleCircuitOfSize_le N t s
  have hLtAll :
      (Finset.univ.filter (fun F : (Fin N → Bool) → Bool => HasLocalOracleSize N t s F)).card <
        (Finset.univ : Finset ((Fin N → Bool) → Bool)).card := by
    rw [Finset.card_univ]
    have hTT : Fintype.card ((Fin N → Bool) → Bool) = 2 ^ (2 ^ N) := by
      simp [Fintype.card_bool, Fintype.card_fin]
    rw [hTT]
    exact lt_of_le_of_lt hCardEasy h
  by_contra hAll
  push Not at hAll
  have hEqUniv :
      Finset.univ.filter (fun F : (Fin N → Bool) → Bool => HasLocalOracleSize N t s F) =
        Finset.univ := by
    ext F
    simp [hAll F]
  rw [hEqUniv] at hLtAll
  exact lt_irrefl _ hLtAll

/-! ### Part 5B: Concrete Local-Oracle Robustness (Sensitivity, Decision Trees & Restrictions) -/

/-- Input coordinate (if any) referenced directly by a wire index `a : Fin w`. -/
def wireInput {N w : ℕ} (a : Fin w) : Finset (Fin N) :=
  if h : a.val < N then {⟨a.val, h⟩} else ∅

theorem card_wireInput_le {N w : ℕ} (a : Fin w) : (wireInput (N := N) a).card ≤ 1 := by
  unfold wireInput
  split_ifs <;> simp

/-- Input coordinates directly read by a single `LocalOracleGate N t w`. -/
def LocalOracleGate.directInputs {N t w : ℕ} : LocalOracleGate N t w → Finset (Fin N)
  | .const _ => ∅
  | .var i => {i}
  | .not a => wireInput a
  | .and a b => wireInput a ∪ wireInput b
  | .or a b => wireInput a ∪ wireInput b
  | .oracle _ _ ws => Finset.univ.biUnion (fun u => wireInput (ws u))

theorem LocalOracleGate.card_directInputs_le {N t w : ℕ} (g : LocalOracleGate N t w) :
    g.directInputs.card ≤ max 2 t := by
  cases g with
  | const _ => simp [LocalOracleGate.directInputs]
  | var _ => simp [LocalOracleGate.directInputs]
  | not a =>
    have h := card_wireInput_le (N := N) a
    dsimp only [LocalOracleGate.directInputs]
    omega
  | and a b =>
    dsimp only [LocalOracleGate.directInputs]
    have h1 := card_wireInput_le (N := N) a
    have h2 := card_wireInput_le (N := N) b
    have hU := Finset.card_union_le (wireInput (N := N) a) (wireInput (N := N) b)
    omega
  | or a b =>
    dsimp only [LocalOracleGate.directInputs]
    have h1 := card_wireInput_le (N := N) a
    have h2 := card_wireInput_le (N := N) b
    have hU := Finset.card_union_le (wireInput (N := N) a) (wireInput (N := N) b)
    omega
  | oracle k _ ws =>
    unfold LocalOracleGate.directInputs
    have hk : k.val ≤ t := Nat.le_of_lt_succ k.isLt
    calc
      (Finset.univ.biUnion (fun u : Fin k.val => wireInput (N := N) (ws u))).card
        ≤ ∑ u : Fin k.val, (wireInput (N := N) (ws u)).card := Finset.card_biUnion_le
      _ ≤ ∑ _u : Fin k.val, 1 := Finset.sum_le_sum (fun u _ => card_wireInput_le (ws u))
      _ = k.val := by simp
      _ ≤ max 2 t := le_trans hk (le_max_right 2 t)

/-- The set of all input variables `Fin N` referenced anywhere in a `LocalOracleCircuit N t`. -/
def effectiveInputs {N t : ℕ} (C : LocalOracleCircuit N t) : Finset (Fin N) :=
  (Finset.univ.biUnion (fun j : Fin C.size => (C.gates j).directInputs)) ∪ wireInput C.output

/-- **Junta Size Bound for Local Oracle Circuits**:
A `[t, s]`-local oracle circuit references at most `s * max 2 t + 1` input bits. -/
theorem card_effectiveInputs_le {N t : ℕ} (C : LocalOracleCircuit N t) :
    (effectiveInputs C).card ≤ C.size * max 2 t + 1 := by
  unfold effectiveInputs
  have hGates :
      (Finset.univ.biUnion (fun j : Fin C.size => (C.gates j).directInputs)).card ≤
        C.size * max 2 t := by
    calc
      (Finset.univ.biUnion (fun j : Fin C.size => (C.gates j).directInputs)).card
        ≤ ∑ j : Fin C.size, (C.gates j).directInputs.card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin C.size, max 2 t :=
          Finset.sum_le_sum (fun j _ => (C.gates j).card_directInputs_le)
      _ = C.size * max 2 t := by simp
  have hOut := card_wireInput_le (N := N) C.output
  have hU := Finset.card_union_le
    (Finset.univ.biUnion (fun j : Fin C.size => (C.gates j).directInputs)) (wireInput C.output)
  omega

private lemma evalLocalWires_depends_on_effectiveInputs {N t : ℕ} (C : LocalOracleCircuit N t)
    {x y : Fin N → Bool} (hxy : ∀ i ∈ effectiveInputs C, x i = y i) :
    ∀ (m : ℕ) (hm : m ≤ C.size) (u : Fin (N + m)),
      (∀ hu : u.val < N, ⟨u.val, hu⟩ ∈ effectiveInputs C) →
      evalLocalWires C.gates x m hm u = evalLocalWires C.gates y m hm u
  | 0, _, u, huMem => by
    have hu : u.val < N := by simp
    exact hxy ⟨u.val, hu⟩ (huMem hu)
  | m + 1, hm, u, huMem => by
    have ih := evalLocalWires_depends_on_effectiveInputs C hxy m (Nat.le_of_succ_le hm)
    simp only [evalLocalWires]
    split_ifs with hlt
    · exact ih ⟨u.val, hlt⟩ (fun hu => huMem hu)
    · have hSub : (C.gates ⟨m, hm⟩).directInputs ⊆ effectiveInputs C := by
        intro i hi
        unfold effectiveInputs
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨⟨m, hm⟩, Finset.mem_univ _, hi⟩)
      have hWire : ∀ (a : Fin (N + m)), wireInput (N := N) a ⊆ (C.gates ⟨m, hm⟩).directInputs →
          evalLocalWires C.gates x m (Nat.le_of_succ_le hm) a =
            evalLocalWires C.gates y m (Nat.le_of_succ_le hm) a := by
        intro a haSub
        refine ih a (fun ha => hSub (haSub ?_))
        simp [wireInput, ha]
      cases hGm : C.gates ⟨m, hm⟩ with
      | const b => rfl
      | var i =>
        simp only [LocalOracleGate.eval]
        apply hxy i
        apply hSub
        simp [hGm, LocalOracleGate.directInputs]
      | not a =>
        simp only [LocalOracleGate.eval]
        congr 1
        exact hWire a (by simp [hGm, LocalOracleGate.directInputs])
      | and a b =>
        simp only [LocalOracleGate.eval]
        have ha := hWire a (by
          intro i hi; rw [hGm]; exact Finset.mem_union_left _ hi)
        have hb := hWire b (by
          intro i hi; rw [hGm]; exact Finset.mem_union_right _ hi)
        rw [ha, hb]
      | or a b =>
        simp only [LocalOracleGate.eval]
        have ha := hWire a (by
          intro i hi; rw [hGm]; exact Finset.mem_union_left _ hi)
        have hb := hWire b (by
          intro i hi; rw [hGm]; exact Finset.mem_union_right _ hi)
        rw [ha, hb]
      | oracle k O ws =>
        simp only [LocalOracleGate.eval]
        congr 1
        funext v
        exact hWire (ws v) (by
          intro i hi
          rw [hGm]
          exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, hi⟩)

/-- **Input-Dependency (Junta) Theorem**: `C.eval` depends ONLY on `effectiveInputs C`. -/
theorem localOracle_depends_on_effectiveInputs {N t : ℕ} (C : LocalOracleCircuit N t)
    {x y : Fin N → Bool} (hxy : ∀ i ∈ effectiveInputs C, x i = y i) :
    C.eval x = C.eval y := by
  refine evalLocalWires_depends_on_effectiveInputs C hxy C.size le_rfl C.output (fun hu => ?_)
  unfold effectiveInputs
  exact Finset.mem_union_right _ (by simp [wireInput, hu])

/-- Flip coordinate `i` of a Boolean vector `x : Fin N → Bool`. -/
def flipBit {N : ℕ} (x : Fin N → Bool) (i : Fin N) : Fin N → Bool :=
  Function.update x i (!x i)

/-- Sensitivity of a total Boolean function `F` at input `x`. -/
def sensitivity {N : ℕ} (F : (Fin N → Bool) → Bool) (x : Fin N → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin N => F (flipBit x i) ≠ F x)).card

/-- Sensitivity of a promise problem `prob` at input `x`: number of coordinates whose flip
switches between `prob.yes` and `prob.no`. -/
noncomputable def promiseSensitivity {N : ℕ} (prob : PromiseProblem (Fin N → Bool))
    (x : Fin N → Bool) : ℕ :=
  letI := Classical.decPred (fun i : Fin N =>
    (prob.yes x ∧ prob.no (flipBit x i)) ∨ (prob.no x ∧ prob.yes (flipBit x i)))
  (Finset.univ.filter (fun i : Fin N =>
    (prob.yes x ∧ prob.no (flipBit x i)) ∨ (prob.no x ∧ prob.yes (flipBit x i)))).card

/-- **Sensitivity Lower Bound Extends to Local Oracle Circuits (factor `max 2 t` loss)**:
Every `[t, s]`-local oracle circuit has sensitivity at most `s * max 2 t + 1` at every input. -/
theorem sensitivity_localOracle_lower_bound {N t : ℕ} (C : LocalOracleCircuit N t)
    (x : Fin N → Bool) :
    sensitivity C.eval x ≤ C.size * max 2 t + 1 := by
  have hSub :
      Finset.univ.filter (fun i : Fin N => C.eval (flipBit x i) ≠ C.eval x) ⊆
        effectiveInputs C := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_contra hNotMem
    apply hi
    apply localOracle_depends_on_effectiveInputs C
    intro j hj
    have hne : j ≠ i := fun hEq => hNotMem (hEq ▸ hj)
    simp [flipBit, hne]
  exact le_trans (Finset.card_le_card hSub) (card_effectiveInputs_le C)

/-- **Promise Sensitivity Lower Bound Extends to Local Oracle Circuits**:
If `C : LocalOracleCircuit N t` solves `prob`, then `promiseSensitivity prob x ≤ C.size * max 2 t + 1`. -/
theorem promiseSensitivity_localOracle_lower_bound {N t : ℕ}
    {prob : PromiseProblem (Fin N → Bool)} (C : LocalOracleCircuit N t)
    (hSol : prob.SolvedBy C.eval) (x : Fin N → Bool) :
    promiseSensitivity prob x ≤ C.size * max 2 t + 1 := by
  classical
  have hLe : promiseSensitivity prob x ≤ sensitivity C.eval x := by
    unfold promiseSensitivity sensitivity
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases hi with ⟨hYx, hNfx⟩ | ⟨hNx, hYfx⟩
    · rw [hSol.1 x hYx, hSol.2 (flipBit x i) hNfx]
      decide
    · rw [hSol.2 x hNx, hSol.1 (flipBit x i) hYfx]
      decide
  exact le_trans hLe (sensitivity_localOracle_lower_bound C x)

/-! ### Decision Trees & Random-Restriction Shrinkage for Local Oracle Circuits -/

/-- Concrete Boolean decision tree on `N` input variables. -/
inductive DecisionTree (N : ℕ) where
  | leaf (b : Bool) : DecisionTree N
  | branch (i : Fin N) (lo hi : DecisionTree N) : DecisionTree N

/-- Depth (worst-case query complexity) of a decision tree. -/
def DecisionTree.depth {N : ℕ} : DecisionTree N → ℕ
  | .leaf _ => 0
  | .branch _ lo hi => max lo.depth hi.depth + 1

/-- Evaluate a decision tree on `x : Fin N → Bool`. -/
def DecisionTree.eval {N : ℕ} : DecisionTree N → (Fin N → Bool) → Bool
  | .leaf b, _ => b
  | .branch i lo hi, x => if x i then hi.eval x else lo.eval x

/-- Any Boolean function depending only on a `Finset (Fin N)` of size `d` is computed by a
`DecisionTree N` of depth at most `d`. -/
theorem junta_has_decisionTree {N : ℕ} :
    ∀ (S : Finset (Fin N)) (F : (Fin N → Bool) → Bool),
      (∀ x y : Fin N → Bool, (∀ i ∈ S, x i = y i) → F x = F y) →
      ∃ T : DecisionTree N, T.depth ≤ S.card ∧ T.eval = F := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro F hDep
    refine ⟨.leaf (F (fun _ => false)), le_rfl, ?_⟩
    funext x
    exact (hDep x (fun _ => false) (fun _ h => absurd h (Finset.notMem_empty _))).symm
  | @insert a S ha ih =>
    intro F hDep
    let F₀ : (Fin N → Bool) → Bool := fun x => F (Function.update x a false)
    let F₁ : (Fin N → Bool) → Bool := fun x => F (Function.update x a true)
    have hDep₀ : ∀ x y, (∀ i ∈ S, x i = y i) → F₀ x = F₀ y := by
      intro x y hxy
      apply hDep
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hiS
      · simp
      · have hne : i ≠ a := fun h => ha (h ▸ hiS)
        simp [hne, hxy i hiS]
    have hDep₁ : ∀ x y, (∀ i ∈ S, x i = y i) → F₁ x = F₁ y := by
      intro x y hxy
      apply hDep
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hiS
      · simp
      · have hne : i ≠ a := fun h => ha (h ▸ hiS)
        simp [hne, hxy i hiS]
    rcases ih F₀ hDep₀ with ⟨T₀, hD₀, hE₀⟩
    rcases ih F₁ hDep₁ with ⟨T₁, hD₁, hE₁⟩
    refine ⟨.branch a T₀ T₁, ?_, ?_⟩
    · simp only [DecisionTree.depth, Finset.card_insert_of_notMem ha]
      omega
    · funext x
      simp only [DecisionTree.eval, hE₀, hE₁, F₀, F₁]
      cases hx : x a
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hUp : Function.update x a false = x := by
          rw [← hx]; exact Function.update_eq_self a x
        rw [hUp]
      · simp only [↓reduceIte]
        have hUp : Function.update x a true = x := by
          rw [← hx]; exact Function.update_eq_self a x
        rw [hUp]

/-- **Decision-Tree Depth Bound for Local Oracle Circuits**:
Every `C : LocalOracleCircuit N t` is computed by a decision tree of depth at most
`C.size * max 2 t + 1`. -/
theorem localOracle_has_decisionTree {N t : ℕ} (C : LocalOracleCircuit N t) :
    ∃ T : DecisionTree N, T.depth ≤ C.size * max 2 t + 1 ∧ T.eval = C.eval := by
  rcases junta_has_decisionTree (effectiveInputs C) C.eval
      (fun _ _ h => localOracle_depends_on_effectiveInputs C h) with ⟨T, hD, hE⟩
  exact ⟨T, le_trans hD (card_effectiveInputs_le C), hE⟩

/-- A restriction on `N` Boolean variables (`none` = alive/free, `some b` = fixed to `b`). -/
abbrev Restriction (N : ℕ) := Fin N → Option Bool

/-- Apply a restriction `ρ` to an input assignment `x`. -/
def applyRestriction {N : ℕ} (ρ : Restriction N) (x : Fin N → Bool) : Fin N → Bool :=
  fun i => (ρ i).getD (x i)

/-- Restrict a Boolean function `F` by `ρ`. -/
def restrictFn {N : ℕ} (ρ : Restriction N) (F : (Fin N → Bool) → Bool) : (Fin N → Bool) → Bool :=
  fun x => F (applyRestriction ρ x)

/-- Convert a keep-mask `r : Fin N → Fin q` (`r i = 0` means keep variable `i` alive,
otherwise fix to `false`) into a `Restriction N`. -/
def maskToRestriction {N q : ℕ} (hq : 0 < q) (r : Fin N → Fin q) : Restriction N :=
  fun i => if r i = ⟨0, hq⟩ then none else some false

/-- Exact average cardinality of `S ∩ r⁻¹(0)` over all `q^N` keep-masks `r : Fin N → Fin q`. -/
theorem avg_filter_zero_card {N q : ℕ} (hq : 0 < q) (S : Finset (Fin N)) :
    ((∑ r : Fin N → Fin q, (S.filter (fun i => r i = ⟨0, hq⟩)).card : ℕ) : ℚ) /
      (q ^ N : ℚ) = (S.card : ℚ) / (q : ℚ) := by
  have hSwap :
      ∑ r : Fin N → Fin q, (S.filter (fun i => r i = ⟨0, hq⟩)).card =
        ∑ i ∈ S, (Finset.univ.filter (fun r : Fin N → Fin q => r i = ⟨0, hq⟩)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hEach : ∀ i : Fin N,
      q * (Finset.univ.filter (fun r : Fin N → Fin q => r i = ⟨0, hq⟩)).card = q ^ N := by
    intro i
    let e : (Fin q × { r : Fin N → Fin q // r i = ⟨0, hq⟩ }) ≃ (Fin N → Fin q) :=
      { toFun := fun p => Function.update p.2.1 i p.1
        invFun := fun r => (r i, ⟨Function.update r i ⟨0, hq⟩, by simp⟩)
        left_inv := by
          rintro ⟨a, ⟨r, hr⟩⟩
          refine Prod.ext (by simp) (Subtype.ext ?_)
          funext j
          by_cases hji : j = i
          · subst hji; simp [hr]
          · simp [hji]
        right_inv := by
          intro r
          funext j
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji] }
    have hCard := Fintype.card_congr e
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype, Fintype.card_pi] at hCard
    simpa [Finset.prod_const, Fintype.card_fin] using hCard
  have hTotalNat :
      q * ∑ r : Fin N → Fin q, (S.filter (fun i => r i = ⟨0, hq⟩)).card = S.card * q ^ N := by
    rw [hSwap, Finset.mul_sum]
    calc
      ∑ i ∈ S, q * (Finset.univ.filter (fun r : Fin N → Fin q => r i = ⟨0, hq⟩)).card
        = ∑ _i ∈ S, q ^ N := Finset.sum_congr rfl (fun i _ => hEach i)
      _ = S.card * q ^ N := by simp [Finset.sum_const]
  have hTotalQ :
      (q : ℚ) * ((∑ r : Fin N → Fin q, (S.filter (fun i => r i = ⟨0, hq⟩)).card : ℕ) : ℚ) =
        (S.card : ℚ) * (q ^ N : ℚ) := by
    exact_mod_cast hTotalNat
  have hqPos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq
  have hqNPos : (0 : ℚ) < (q ^ N : ℚ) := by positivity
  rw [div_eq_div_iff (ne_of_gt hqNPos) (ne_of_gt hqPos)]
  linarith

/-- **Random-Restriction Decision-Tree Shrinkage for Local Oracle Circuits**:
For ANY `C : LocalOracleCircuit N t` and keep-probability `p = 1 / q` (`q > 0`):
1. Under every keep-mask `r : Fin N → Fin q`, the restricted function
   `restrictFn (maskToRestriction hq r) C.eval` is computed by a decision tree of depth at most
   `((effectiveInputs C).filter (fun i => r i = 0)).card`; and
2. The exact average of this decision-tree depth bound over all `q^N` masks `r : Fin N → Fin q`
   shrinks by a factor `1 / q` to at most `(C.size * max 2 t + 1) / q`. -/
theorem localOracle_restriction_shrinkage {N t q : ℕ} (hq : 0 < q)
    (C : LocalOracleCircuit N t) :
    (∀ r : Fin N → Fin q,
      ∃ T : DecisionTree N,
        T.depth ≤ ((effectiveInputs C).filter (fun i => r i = ⟨0, hq⟩)).card ∧
        T.eval = restrictFn (maskToRestriction hq r) C.eval) ∧
    (((∑ r : Fin N → Fin q,
        ((effectiveInputs C).filter (fun i => r i = ⟨0, hq⟩)).card : ℕ) : ℚ) /
      (q ^ N : ℚ) ≤ (C.size * max 2 t + 1 : ℚ) / (q : ℚ)) := by
  constructor
  · intro r
    refine junta_has_decisionTree ((effectiveInputs C).filter (fun i => r i = ⟨0, hq⟩))
      (restrictFn (maskToRestriction hq r) C.eval) ?_
    intro x y hxy
    unfold restrictFn
    apply localOracle_depends_on_effectiveInputs C
    intro i hi
    unfold applyRestriction maskToRestriction
    by_cases hr : r i = ⟨0, hq⟩
    · simp only [hr, ↓reduceIte, Option.getD_none]
      exact hxy i (Finset.mem_filter.mpr ⟨hi, hr⟩)
    · simp [hr]
  · rw [avg_filter_zero_card hq (effectiveInputs C)]
    have hqPos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq
    apply div_le_div_of_nonneg_right _ (le_of_lt hqPos)
    exact_mod_cast card_effectiveInputs_le C

/-! ### Part 5C: The CHOPRS Locality Barrier (`choprs_locality_barrier`) -/

/-- A lower-bound proof technique `τ` on `N`-bit promise problems is **sound for standard
circuits of size `s`** if `τ prob` implies no `SLCircuit N` of size `≤ s` solves `prob`. -/
def IsSoundForStandard {N : ℕ} (τ : PromiseProblem (Fin N → Bool) → Prop) (s : ℕ) : Prop :=
  ∀ prob, τ prob → ¬ PromiseHasCircuitSize N s prob

/-- **Local-Oracle-Robust (Localizing) Lower-Bound Proof Technique**:
A lower-bound criterion `τ` on `N`-bit promise problems is **`[t, s]`-local-oracle robust**
iff whenever `τ prob` holds, NO `[t, s]`-local oracle circuit solves `prob`. -/
def IsLocalOracleRobust {N : ℕ} (τ : PromiseProblem (Fin N → Bool) → Prop) (t s : ℕ) : Prop :=
  ∀ prob, τ prob → ¬ ∃ C : LocalOracleCircuit N t, C.size ≤ s ∧ prob.SolvedBy C.eval

/-- Every `[t, s]`-local-oracle-robust technique is automatically sound for standard size-`s`
Boolean circuits. -/
theorem IsLocalOracleRobust.sound_for_standard {N t s : ℕ}
    {τ : PromiseProblem (Fin N → Bool) → Prop} (h : IsLocalOracleRobust τ t s) :
    IsSoundForStandard τ s := by
  intro prob hτ ⟨c, hcSz, hcSol⟩
  have ⟨hSz, _, hEv⟩ := standard_embeds_localOracle c
  let C : LocalOracleCircuit N t := (slCircuitToLocalOracle c).weakenFanIn (Nat.zero_le t)
  refine h prob hτ ⟨C, ?_, ?_⟩
  · change (slCircuitToLocalOracle c).size ≤ s
    rw [hSz]
    exact hcSz
  · have hCev : C.eval = c.eval := by
      rw [LocalOracleCircuit.eval_weakenFanIn, hEv]
    rwa [hCev]

theorem IsLocalOracleRobust.anti_mono {N t₁ t₂ s₁ s₂ : ℕ}
    {τ : PromiseProblem (Fin N → Bool) → Prop}
    (h : IsLocalOracleRobust τ t₂ s₂) (ht : t₁ ≤ t₂) (hs : s₁ ≤ s₂) :
    IsLocalOracleRobust τ t₁ s₁ := by
  intro prob hτ ⟨C, hSz, hSol⟩
  refine h prob hτ ⟨C.weakenFanIn ht, le_trans hSz hs, ?_⟩
  rwa [C.eval_weakenFanIn ht]

/-- **Concrete Local-Oracle-Robust Lower-Bound Technique (`HighSensitivityTechnique`)**:
Asserts that `prob` has an input with promise sensitivity strictly exceeding `s * max 2 t + 1`. -/
def HighSensitivityTechnique (N t s : ℕ) (prob : PromiseProblem (Fin N → Bool)) : Prop :=
  ∃ x : Fin N → Bool, s * max 2 t + 1 < promiseSensitivity prob x

theorem highSensitivityTechnique_isLocalOracleRobust (N t s : ℕ) :
    IsLocalOracleRobust (HighSensitivityTechnique N t s) t s := by
  rintro prob ⟨x, hx⟩ ⟨C, hSz, hSol⟩
  have hLe := promiseSensitivity_localOracle_lower_bound C hSol x
  have hMul : C.size * max 2 t ≤ s * max 2 t := Nat.mul_le_mul_right _ hSz
  omega

/-- The `N`-variable Parity function. -/
def parityFn (N : ℕ) (x : Fin N → Bool) : Bool :=
  decide ((Finset.univ.filter (fun i : Fin N => x i = true)).card % 2 = 1)

/-- Parity expressed as a total promise problem on `Fin N → Bool`. -/
def parityPromise (N : ℕ) : PromiseProblem (Fin N → Bool) where
  yes x := parityFn N x = true
  no x := parityFn N x = false

theorem parityFn_flipBit_ne (N : ℕ) (x : Fin N → Bool) (i : Fin N) :
    parityFn N (flipBit x i) ≠ parityFn N x := by
  let Sx := Finset.univ.filter (fun j : Fin N => x j = true)
  let Sy := Finset.univ.filter (fun j : Fin N => flipBit x i j = true)
  have hDiff : Sy.card + 1 = Sx.card ∨ Sx.card + 1 = Sy.card := by
    cases hxi : x i
    · right
      have hiNot : i ∉ Sx := by simp [Sx, hxi]
      have hEq : Sy = insert i Sx := by
        ext j
        simp only [Sy, Sx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hji : j = i
        · subst hji; simp [flipBit, hxi]
        · simp [flipBit, hji]
      rw [hEq, Finset.card_insert_of_notMem hiNot]
    · left
      have hiIn : i ∈ Sx := by simp [Sx, hxi]
      have hEq : Sy = Sx.erase i := by
        ext j
        simp only [Sy, Sx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hji : j = i
        · subst hji; simp [flipBit, hxi]
        · simp [flipBit, hji]
      rw [hEq, Finset.card_erase_add_one hiIn]
  unfold parityFn
  intro hEq
  have hIff : (Sy.card % 2 = 1) ↔ (Sx.card % 2 = 1) := by
    simpa [Sy, Sx] using congrArg (· = true) hEq
  rcases hDiff with h1 | h2 <;> omega

/-- `HighSensitivityTechnique` genuinely proves an `Ω(N / max 2 t)` local-oracle (and `Ω(N)`
standard) lower bound for Parity. -/
theorem highSensitivityTechnique_proves_parity {N t s : ℕ} (h : s * max 2 t + 1 < N) :
    HighSensitivityTechnique N t s (parityPromise N) := by
  refine ⟨fun _ => false, ?_⟩
  have hSens : promiseSensitivity (parityPromise N) (fun _ => false) = N := by
    unfold promiseSensitivity
    have hAll : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        ((parityPromise N).yes (fun _ => false) ∧
          (parityPromise N).no (flipBit (fun _ => false) i)) ∨
        ((parityPromise N).no (fun _ => false) ∧
          (parityPromise N).yes (flipBit (fun _ => false) i)) := by
      intro i _
      have hNe := parityFn_flipBit_ne N (fun _ => false) i
      simp only [parityPromise]
      cases h0 : parityFn N (fun _ => false) <;> cases h1 : parityFn N (flipBit (fun _ => false) i)
      · exact absurd (h1.trans h0.symm) hNe
      · right; exact ⟨rfl, rfl⟩
      · left; exact ⟨rfl, rfl⟩
      · exact absurd (h1.trans h0.symm) hNe
    rw [@Finset.filter_true_of_mem (Fin N) _ (Classical.decPred _) Finset.univ hAll,
      Finset.card_univ, Fintype.card_fin]
  omega

/-- **The CHOPRS Locality Barrier Theorem (`choprs_locality_barrier`)**:
For ANY parameters `n, s, S, t, ε` with `s ≤ S`, `0 ≤ ε ≤ 1`, and
`(circuitCountBound n s : ℚ) * (1 - ε)^t ≤ 1 / 4`, NO lower-bound proof technique `τ` that
remains valid against `[t, 4 * 2^n]`-local oracle circuits (or even `[t, 2 * 2^n]`-local
oracle circuits) can EVER prove a circuit lower bound for `GapMCSP_bits n s S ε`! -/
theorem choprs_locality_barrier {n s S t : ℕ} {ε : ℚ}
    (hs : s ≤ S) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hQuarter : (circuitCountBound n s : ℚ) * (1 - ε) ^ t ≤ 1 / 4)
    {τ : PromiseProblem (Fin (2 ^ n) → Bool) → Prop}
    (hRobust : IsLocalOracleRobust τ t (4 * 2 ^ n)) :
    ¬ τ (GapMCSP_bits n s S ε) := by
  intro hτ
  rcases gap_mcsp_linear_local_oracle hs hε0 hε1 hQuarter with ⟨_, C, hSz, _, _, hSol⟩
  have hSolBits : (GapMCSP_bits n s S ε).SolvedBy C.eval :=
    (gapMCSP_solvedBy_iff_bits C.eval).mp hSol
  exact hRobust (GapMCSP_bits n s S ε) hτ ⟨C, by omega, hSolBits⟩

/-- Explicit-`t` specialization of the CHOPRS Locality Barrier with
`t = localOracleFanInBound n s ε = O((s log(n+s) + log(n+s)) / ε)`. -/
theorem choprs_locality_barrier_explicit {n s S : ℕ} {ε : ℚ}
    (hs : s ≤ S) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {τ : PromiseProblem (Fin (2 ^ n) → Bool) → Prop}
    (hRobust : IsLocalOracleRobust τ (localOracleFanInBound n s ε) (4 * 2 ^ n)) :
    ¬ τ (GapMCSP_bits n s S ε) :=
  choprs_locality_barrier hs (le_of_lt hε0) hε1 (localOracleFanInBound_spec hε0 hε1) hRobust

/-- **The Grand Unified CHOPRS Locality Barrier & Hardness Magnification Dilemma
(`locality_barrier_theorem`)**:
For ANY `n, s, S, S_o : ℕ` and `ε : ℚ` with `s ≤ S` and `0 < ε ≤ 1`, letting `N := 2^n` and
`t := localOracleFanInBound n s ε = O((s log(n+s) + log(n+s)) / ε)`:
1. **(Unconditional `[t, 4N]`-Local Oracle Upper Bound)**: `GapMCSP_bits n s S ε` is solved
   with zero error on ALL `2^N` truth tables by a `[t, 4N]`-local oracle circuit;
2. **(Oliveira–Santhanam Hardness Magnification)**: Any slightly superlinear `> N * (S_o + 1)`
   standard circuit lower bound for `GapMCSP n s S ε` magnifies to a `> S_o` standard circuit
   lower bound for a `t`-bit consistency oracle `consistentOracle n s t I`;
3. **(CHOPRS Locality Barrier)**: NO `[t, 4N]`-local-oracle-robust lower-bound proof technique
   `τ` can EVER apply to `GapMCSP_bits n s S ε` — every proof triggering Hardness Magnification
   must be inherently non-localizing! -/
theorem locality_barrier_theorem {n s S S_o : ℕ} {ε : ℚ}
    (hs : s ≤ S) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (∃ C : LocalOracleCircuit (2 ^ n) (localOracleFanInBound n s ε),
      C.size ≤ 4 * 2 ^ n ∧ (GapMCSP_bits n s S ε).SolvedBy C.eval) ∧
    (¬ TruthTablePromiseHasCircuitSize n (2 ^ n * (S_o + 1)) (GapMCSP n s S ε) →
      ∃ I : Fin (localOracleFanInBound n s ε) → (Fin n → Bool),
        ¬ HasCircuitSize (localOracleFanInBound n s ε) S_o
          (consistentOracle n s (localOracleFanInBound n s ε) I)) ∧
    (∀ τ : PromiseProblem (Fin (2 ^ n) → Bool) → Prop,
      IsLocalOracleRobust τ (localOracleFanInBound n s ε) (4 * 2 ^ n) →
      ¬ τ (GapMCSP_bits n s S ε)) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases gap_mcsp_explicit_local_oracle hs hε0 hε1 with ⟨_, C, hSz, _, _, hSol⟩
    exact ⟨C, by omega, (gapMCSP_solvedBy_iff_bits C.eval).mp hSol⟩
  · exact hardness_magnification_mcsp hs hε0 hε1
  · intro τ hRobust
    exact choprs_locality_barrier_explicit hs hε0 hε1 hRobust

end ComplexityTheory.LocalityBarrier
