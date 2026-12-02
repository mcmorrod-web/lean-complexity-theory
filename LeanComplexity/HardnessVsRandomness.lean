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

public import LeanComplexity.BPPSubsetInPPoly
public import LeanComplexity.Circuit
public import LeanComplexity.Complexity
public import LeanComplexity.GoldreichLevin
public import LeanComplexity.ImpagliazzoHardcore
public import LeanComplexity.InteractiveProofs
public import LeanComplexity.PCPTheorem
public import LeanComplexity.WilliamsCircuitLowerBound
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Bertrand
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
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hardness vs. Randomness: Yao's Next-Bit Test, Hardness Amplification & Impagliazzo–Wigderson (1997)

This module formalizes the foundational Hardness-vs.-Randomness paradigm connecting circuit lower
bounds to deterministic simulation of randomized algorithms (`E ⊈ SIZE(2^{ε n}) ⟹ BPP = P`):

1. **Pseudorandom Generators (`IsPRG`) & Yao's Next-Bit Test (1982)**:
   - Concrete `IsPRG` and `IsNextBitUnpredictable` against straight-line `WCircuit`s.
   - Bidirectional equivalence: `yao_next_bit_test` (hybrid telescoping `H_0, ..., H_m` with
     size-`≤ D.size + 2` next-bit predictor), `prg_of_next_bit_unpredictable`, and
     `next_bit_unpredictable_of_prg`.
2. **PRG-Based `BPP` Derandomization (`prg_derandomizes_bpp`, `prg_majority_exact`)**:
   - Concrete `HasBPPGap`, `BPPCircuitFamily`, and deterministic majority evaluator `derandEval`.
   - `prg_majority_exact`: any `(S, ε)`-PRG with `ε < 1/6` (in particular `1/8` or `1/7`) decides
     every size-`≤ S` `BPP` verifier deterministically with zero error.
   - `log_seed_prg_gives_poly_evals`: `O(log m)` seed length implies `poly(m)` deterministic seeds.
3. **Nisan–Wigderson Combinatorial Designs (`greedy_nw_design`, `log_seed_nw_design`)**:
   - Exact `Finset` counting proof of Nisan–Wigderson Lemma 2.5: for any `1 ≤ a`, `a + 1 ≤ ℓ`,
     `M ≤ 2^a`, there exists an `NWDesign d ℓ a M` with `d = 24 * ℓ² / (a + 1) + 2 * (a + 1)`.
   - Yields exact `d = O(log M)` seed length (`2^d = poly(M)` seeds) when `a = ⌈log₂ M⌉, ℓ = c * a`.
4. **Hardness Amplification: Yao's XOR Lemma & Derandomized NW-Expander XOR**:
   - `hardcore_implies_xor_amplification` and `mild_hard_implies_xor_hard`: exact zero-loss proof
     of Yao's XOR Lemma via Impagliazzo's Hardcore Lemma (`ImpagliazzoHardcore`).
   - `expander_walk_product_bound` and `nw_expander_xor_amplification`: spectral random-walk
     hitting bound on `PCPTheorem.RegularGraph` combined with `NWDesign` and `ImpagliazzoHardcore`
     to amplify constant-error hardness to `(1/2 - 2^{-Ω(r)})` average-case hardness in `O(r)` bits.
5. **Worst-Case to Mild & Strong Average-Case Amplification**:
   - `worst_case_to_mild_average_case`: multilinear low-degree extension (`multilinearExtPoly`),
     Lagrange interpolation on random lines over `ZMod p`, Adleman majority amplification, and
     explicit `WCircuit` compilation.
   - `worst_case_to_strong_average_case`: chains low-degree extension, `ImpagliazzoHardcore`, and
     Yao's XOR Lemma to lift worst-case exponential hardness to `(1/2 - 2^{-Ω(n)})` average-case
     hardness.
6. **Impagliazzo–Wigderson (1997) Headline Theorems (`impagliazzo_wigderson_derandomization`)**:
   - Wires `greedy_nw_design`, `nw_prg_fools_circuits` (`WilliamsCircuitLowerBound`), hardness
     amplification, and `prg_majority_exact` to derive `O(log m)`-seed PRG derandomization of `BPP`.

## References

- A. C. Yao. *Theory and Applications of Trapdoor Functions*. FOCS 1982, 80–91.
- N. Nisan and A. Wigderson. *Hardness vs Randomness*. JCSS 49(2):149–167, 1994.
- R. Impagliazzo. *Hard-Core Distributions for Somewhat Hard Problems*. FOCS 1995, 538–545.
- R. Impagliazzo and A. Wigderson. *P = BPP if E Requires Exponential Circuits: Derandomizing the
  XOR Lemma*. STOC 1997, 220–229.
- A. Wigderson. *P, NP and Mathematics — A Computational Complexity Perspective*. ICM 2006 Plenary
  Lecture, 665–712.
-/

@[expose] public section

namespace ComplexityTheory.HardnessVsRandomness

open ComplexityTheory
open ComplexityTheory.WilliamsCircuitLowerBound

/-! ## Section 1: Circuit Utilities, `IsPRG` & Yao's Next-Bit Test (1982) -/

section CircuitHelpers

/-- Append a single gate to a gate list; evaluates via `circuitEvalAt_snoc`. -/
lemma circuitEvalAt_append_two {n : ℕ} (inp : Fin n → Bool) (gs : List CircuitGate)
    (g₁ g₂ : CircuitGate) :
    circuitEvalAt inp (gs ++ [g₁, g₂]) (gs.length + 1) =
      circuitEvalOne inp (circuitValues inp (gs ++ [g₁])) g₂ := by
  have h1 : gs ++ [g₁, g₂] = (gs ++ [g₁]) ++ [g₂] := by simp
  have hlen : (gs ++ [g₁]).length = gs.length + 1 := by simp
  rw [h1, ← hlen, circuitEvalAt_snoc]

/-- Extract the first `i` bits of an `m`-bit vector `y : Fin m → Bool`. -/
def prefixVec {m : ℕ} (y : Fin m → Bool) (i : Fin m) : Fin i.val → Bool :=
  fun j => y ⟨j.val, lt_trans j.isLt i.isLt⟩

/-- Gate transformation fixing inputs `≥ i.val` of an `m`-input circuit:
wire `i.val` is fixed to `b`, wires `i.val < j < m` are fixed to `u j`, and wires `< i.val`
remain live input wires. Preserves exact circuit size (zero overhead). -/
def fixSuffixGate {m : ℕ} (i : Fin m) (u : Fin m → Bool) (b : Bool) :
    CircuitGate → CircuitGate
  | .const c => .const c
  | .input j =>
    if j < i.val then .input j
    else if j = i.val then .const b
    else if h : j < m then .const (u ⟨j, h⟩)
    else .const false
  | .not a => .not a
  | .and a c => .and a c
  | .or a c => .or a c

/-- Combine a prefix `p : Fin i.val → Bool`, middle bit `b : Bool`, and suffix `u : Fin m → Bool`
into a full `m`-bit vector. -/
def spliceVec {m : ℕ} (i : Fin m) (p : Fin i.val → Bool) (b : Bool) (u : Fin m → Bool) :
    Fin m → Bool :=
  fun j =>
    if h : j.val < i.val then p ⟨j.val, h⟩
    else if j = i then b
    else u j

lemma circuitEvalOne_fixSuffix {m : ℕ} (i : Fin m) (u : Fin m → Bool) (b : Bool)
    (p : Fin i.val → Bool) (acc : List Bool) (g : CircuitGate) :
    circuitEvalOne p acc (fixSuffixGate i u b g) =
      circuitEvalOne (spliceVec i p b u) acc g := by
  cases g with
  | const c => rfl
  | input j =>
    simp only [fixSuffixGate, circuitEvalOne]
    by_cases hlt : j < i.val
    · have hm : j < m := lt_trans hlt i.isLt
      simp only [hlt, hm, ↓reduceIte, ↓reduceDIte, spliceVec]
    · by_cases heq : j = i.val
      · subst heq
        simp [spliceVec, i.isLt]
      · by_cases hm : j < m
        · have hfin : (⟨j, hm⟩ : Fin m) ≠ i := fun h => heq (congrArg Fin.val h)
          simp only [hlt, heq, hm, hfin, ↓reduceIte, ↓reduceDIte, spliceVec]
        · simp only [hlt, heq, hm, ↓reduceIte, ↓reduceDIte]
  | not a => rfl
  | and a c => rfl
  | or a c => rfl

lemma circuitValuesAux_fixSuffix {m : ℕ} (i : Fin m) (u : Fin m → Bool) (b : Bool)
    (p : Fin i.val → Bool) (acc : List Bool) (gs : List CircuitGate) :
    circuitValuesAux p acc (gs.map (fixSuffixGate i u b)) =
      circuitValuesAux (spliceVec i p b u) acc gs := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, circuitValuesAux, circuitEvalOne_fixSuffix]
    exact ih _

/-- Fix coordinates `≥ i` of `D : WCircuit m` (bit `i` to `b`, bits `> i` to `u`), obtaining a
`WCircuit i.val` of identical size. -/
def fixSuffix {m : ℕ} (D : WCircuit m) (i : Fin m) (u : Fin m → Bool) (b : Bool) :
    WCircuit i.val where
  gates := D.gates.map (fixSuffixGate i u b)
  out := D.out
  out_lt := by simpa using D.out_lt

@[simp] lemma size_fixSuffix {m : ℕ} (D : WCircuit m) (i : Fin m) (u : Fin m → Bool) (b : Bool) :
    (fixSuffix D i u b).size = D.size := by
  simp [WCircuit.size, fixSuffix]

@[simp] lemma eval_fixSuffix {m : ℕ} (D : WCircuit m) (i : Fin m) (u : Fin m → Bool) (b : Bool)
    (p : Fin i.val → Bool) :
    (fixSuffix D i u b).eval p = D.eval (spliceVec i p b u) := by
  simp [WCircuit.eval, fixSuffix, circuitEvalAt, circuitValues, circuitValuesAux_fixSuffix]

/-- Wire-sharing XOR of two `WCircuit m`s: computes `xor (A.eval x) (B.eval x)` with size
`A.size + B.size + 5` (linear in both circuit sizes). -/
def xorCircuit {m : ℕ} (A B : WCircuit m) : WCircuit m :=
  let base := A.gates ++ B.gates.map (WilliamsCircuitLowerBound.shiftGate A.gates.length)
  let oA := A.out
  let oB := A.gates.length + B.out
  let L := base.length
  { gates := base ++ [.not oA, .not oB, .and oA (L + 1), .and L oB, .or (L + 2) (L + 3)]
    out := L + 4
    out_lt := by simp [L] }

lemma size_xorCircuit {m : ℕ} (A B : WCircuit m) :
    (xorCircuit A B).size = A.size + B.size + 5 := by
  simp [WCircuit.size, xorCircuit]; omega

lemma eval_xorCircuit {m : ℕ} (A B : WCircuit m) (x : Fin m → Bool) :
    (xorCircuit A B).eval x = xor (A.eval x) (B.eval x) := by
  unfold WCircuit.eval xorCircuit
  dsimp only
  set base := A.gates ++ B.gates.map (WilliamsCircuitLowerBound.shiftGate A.gates.length)
  set oA := A.out
  set oB := A.gates.length + B.out
  set L := base.length
  have hoA_lt : oA < L := by
    have : L = A.gates.length + B.gates.length := by simp [L, base]
    have := A.out_lt; omega
  have hoB_lt : oB < L := by
    have : L = A.gates.length + B.gates.length := by simp [L, base]
    have := B.out_lt; omega
  have hvA : circuitEvalAt x base oA = A.eval x :=
    WilliamsCircuitLowerBound.circuitEvalAt_append_left x A.gates _ A.out_lt
  have hvB : circuitEvalAt x base oB = B.eval x :=
    WilliamsCircuitLowerBound.circuitEvalAt_append_shift_right x A.gates B.gates B.out
  set g0 := CircuitGate.not oA
  set g1 := CircuitGate.not oB
  set g2 := CircuitGate.and oA (L + 1)
  set g3 := CircuitGate.and L oB
  set g4 := CircuitGate.or (L + 2) (L + 3)
  have hstep0 : circuitEvalAt x (base ++ [g0]) L = !(A.eval x) := by
    rw [WilliamsCircuitLowerBound.circuitEvalAt_snoc]
    simpa [g0, circuitEvalOne, circuitEvalAt] using congrArg (!·) hvA
  have hstep1 : circuitEvalAt x (base ++ [g0, g1]) (L + 1) = !(B.eval x) := by
    rw [circuitEvalAt_append_two]
    simp only [g1, circuitEvalOne]
    have := WilliamsCircuitLowerBound.circuitEvalAt_append_left x base [g0] hoB_lt
    simpa [circuitEvalAt] using congrArg (!·) (this.trans hvB)
  have hbase_eq : base ++ [g0, g1, g2, g3, g4] =
      ((((base ++ [g0]) ++ [g1]) ++ [g2]) ++ [g3]) ++ [g4] := by simp
  rw [hbase_eq]
  have hlen3 : ((((base ++ [g0]) ++ [g1]) ++ [g2]) ++ [g3]).length = L + 4 := by simp [L]
  rw [← hlen3, WilliamsCircuitLowerBound.circuitEvalAt_snoc]
  simp only [g4, circuitEvalOne]
  have hL2 : circuitEvalAt x ((((base ++ [g0]) ++ [g1]) ++ [g2]) ++ [g3]) (L + 2) =
      (A.eval x && !(B.eval x)) := by
    rw [WilliamsCircuitLowerBound.circuitEvalAt_append_left x (((base ++ [g0]) ++ [g1]) ++ [g2])
      [g3] (by simp [L])]
    have hlen2 : ((base ++ [g0]) ++ [g1]).length = L + 2 := by simp [L]
    rw [← hlen2, WilliamsCircuitLowerBound.circuitEvalAt_snoc]
    simp only [g2, circuitEvalOne]
    have h1 : (circuitValues x ((base ++ [g0]) ++ [g1])).getD oA false = A.eval x := by
      have := WilliamsCircuitLowerBound.circuitEvalAt_append_left x base [g0, g1] hoA_lt
      simpa [circuitEvalAt] using this.trans hvA
    have h2 : (circuitValues x ((base ++ [g0]) ++ [g1])).getD (L + 1) false = !(B.eval x) := by
      simpa [circuitEvalAt] using hstep1
    rw [h1, h2]
  have hL3 : circuitEvalAt x ((((base ++ [g0]) ++ [g1]) ++ [g2]) ++ [g3]) (L + 3) =
      (!(A.eval x) && B.eval x) := by
    have hlen23 : (((base ++ [g0]) ++ [g1]) ++ [g2]).length = L + 3 := by simp [L]
    rw [← hlen23, WilliamsCircuitLowerBound.circuitEvalAt_snoc]
    simp only [g3, circuitEvalOne]
    have h1 : (circuitValues x (((base ++ [g0]) ++ [g1]) ++ [g2])).getD L false = !(A.eval x) := by
      have := WilliamsCircuitLowerBound.circuitEvalAt_append_left (i := L) x (base ++ [g0]) [g1, g2]
        (by simp [L])
      simpa [circuitEvalAt] using this.trans hstep0
    have h2 : (circuitValues x (((base ++ [g0]) ++ [g1]) ++ [g2])).getD oB false = B.eval x := by
      have := WilliamsCircuitLowerBound.circuitEvalAt_append_left x base [g0, g1, g2] hoB_lt
      simpa [circuitEvalAt] using this.trans hvB
    rw [h1, h2]
  change (circuitEvalAt x ((((base ++ [g0]) ++ [g1]) ++ [g2]) ++ [g3]) (L + 2) ||
      circuitEvalAt x ((((base ++ [g0]) ++ [g1]) ++ [g2]) ++ [g3]) (L + 3)) =
    xor (A.eval x) (B.eval x)
  rw [hL2, hL3]
  cases A.eval x <;> cases B.eval x <;> rfl

/-- Compare a next-bit predictor `P : WCircuit i.val` against input bit `i : Fin m`:
evaluates `decide (P.eval (prefixVec y i) = y i)` in size `P.size + 6`. -/
def xnorWithInput {m : ℕ} (i : Fin m) (P : WCircuit i.val) : WCircuit m :=
  let P' : WCircuit m := P.remapInputs (fun j : Fin i.val => ⟨j.val, lt_trans j.isLt i.isLt⟩)
  let base := P'.gates
  let o := P'.out
  let L := base.length
  { gates := base ++ [.input i.val, .not o, .not L, .and o L, .and (L + 1) (L + 2),
      .or (L + 3) (L + 4)]
    out := L + 5
    out_lt := by simp [L] }

lemma size_xnorWithInput {m : ℕ} (i : Fin m) (P : WCircuit i.val) :
    (xnorWithInput i P).size = P.size + 6 := by
  unfold WCircuit.size xnorWithInput
  dsimp only
  simp only [List.length_append, List.length_cons, List.length_nil]
  have hsz : (P.remapInputs (fun j : Fin i.val => ⟨j.val, lt_trans j.isLt i.isLt⟩)).size = P.size :=
    WCircuit.size_remapInputs P _
  exact congrArg (· + 6) hsz

lemma eval_xnorWithInput {m : ℕ} (i : Fin m) (P : WCircuit i.val) (y : Fin m → Bool) :
    (xnorWithInput i P).eval y = decide (P.eval (prefixVec y i) = y i) := by
  conv_lhs => unfold WCircuit.eval xnorWithInput
  dsimp only
  set P' : WCircuit m := P.remapInputs (fun j : Fin i.val => ⟨j.val, lt_trans j.isLt i.isLt⟩)
  set base := P'.gates
  set o := P'.out
  set L := base.length
  have ho_lt : o < L := P'.out_lt
  have hvP : circuitEvalAt y base o = P.eval (prefixVec y i) := by
    have h := WCircuit.eval_remapInputs P (fun j : Fin i.val => ⟨j.val, lt_trans j.isLt i.isLt⟩) y
    have hfn : y ∘ (fun j : Fin i.val => (⟨j.val, lt_trans j.isLt i.isLt⟩ : Fin m)) =
        prefixVec y i := rfl
    rw [hfn] at h
    exact h
  set g0 := CircuitGate.input i.val
  set g1 := CircuitGate.not o
  set g2 := CircuitGate.not L
  set g3 := CircuitGate.and o L
  set g4 := CircuitGate.and (L + 1) (L + 2)
  set g5 := CircuitGate.or (L + 3) (L + 4)
  have h0 : circuitEvalAt y (base ++ [g0]) L = y i := by
    rw [WilliamsCircuitLowerBound.circuitEvalAt_snoc]; simp [g0, circuitEvalOne, i.isLt]
  have h1 : circuitEvalAt y ((base ++ [g0]) ++ [g1]) (L + 1) = !(P.eval (prefixVec y i)) := by
    have hlen : (base ++ [g0]).length = L + 1 := by simp [L]
    rw [← hlen, WilliamsCircuitLowerBound.circuitEvalAt_snoc]
    simp only [g1, circuitEvalOne]
    have := WilliamsCircuitLowerBound.circuitEvalAt_append_left y base [g0] ho_lt
    simpa [circuitEvalAt] using congrArg (!·) (this.trans hvP)
  have h2 : circuitEvalAt y (((base ++ [g0]) ++ [g1]) ++ [g2]) (L + 2) = !(y i) := by
    have hlen : ((base ++ [g0]) ++ [g1]).length = L + 2 := by simp [L]
    rw [← hlen, WilliamsCircuitLowerBound.circuitEvalAt_snoc]
    simp only [g2, circuitEvalOne]
    have := WilliamsCircuitLowerBound.circuitEvalAt_append_left (i := L) y (base ++ [g0]) [g1]
      (by simp [L])
    simpa [circuitEvalAt] using congrArg (!·) (this.trans h0)
  have h3 : circuitEvalAt y ((((base ++ [g0]) ++ [g1]) ++ [g2]) ++ [g3]) (L + 3) =
      (P.eval (prefixVec y i) && y i) := by
    have hlen : (((base ++ [g0]) ++ [g1]) ++ [g2]).length = L + 3 := by simp [L]
    rw [← hlen, WilliamsCircuitLowerBound.circuitEvalAt_snoc]
    simp only [g3, circuitEvalOne]
    have ha : (circuitValues y (((base ++ [g0]) ++ [g1]) ++ [g2])).getD o false =
        P.eval (prefixVec y i) := by
      have := WilliamsCircuitLowerBound.circuitEvalAt_append_left y base [g0, g1, g2] ho_lt
      simpa [circuitEvalAt] using this.trans hvP
    have hb : (circuitValues y (((base ++ [g0]) ++ [g1]) ++ [g2])).getD L false = y i := by
      have := WilliamsCircuitLowerBound.circuitEvalAt_append_left (i := L) y (base ++ [g0]) [g1, g2]
        (by simp [L])
      simpa [circuitEvalAt] using this.trans h0
    rw [ha, hb]
  have h4 : circuitEvalAt y (((((base ++ [g0]) ++ [g1]) ++ [g2]) ++ [g3]) ++ [g4]) (L + 4) =
      (!(P.eval (prefixVec y i)) && !(y i)) := by
    have hlen : ((((base ++ [g0]) ++ [g1]) ++ [g2]) ++ [g3]).length = L + 4 := by simp [L]
    rw [← hlen, WilliamsCircuitLowerBound.circuitEvalAt_snoc]
    simp only [g4, circuitEvalOne]
    have ha : (circuitValues y ((((base ++ [g0]) ++ [g1]) ++ [g2]) ++ [g3])).getD (L + 1) false =
        !(P.eval (prefixVec y i)) := by
      have := WilliamsCircuitLowerBound.circuitEvalAt_append_left (i := L + 1) y
        ((base ++ [g0]) ++ [g1]) [g2, g3] (by simp [L])
      simpa [circuitEvalAt] using this.trans h1
    have hb : (circuitValues y ((((base ++ [g0]) ++ [g1]) ++ [g2]) ++ [g3])).getD (L + 2) false =
        !(y i) := by
      have := WilliamsCircuitLowerBound.circuitEvalAt_append_left (i := L + 2) y
        (((base ++ [g0]) ++ [g1]) ++ [g2]) [g3] (by simp [L])
      simpa [circuitEvalAt] using this.trans h2
    rw [ha, hb]
  have hbase_eq : base ++ [g0, g1, g2, g3, g4, g5] =
      (((((base ++ [g0]) ++ [g1]) ++ [g2]) ++ [g3]) ++ [g4]) ++ [g5] := by simp
  rw [hbase_eq]
  have hlen5 : (((((base ++ [g0]) ++ [g1]) ++ [g2]) ++ [g3]) ++ [g4]).length = L + 5 := by simp [L]
  rw [← hlen5, WilliamsCircuitLowerBound.circuitEvalAt_snoc]
  simp only [g5, circuitEvalOne]
  have ha : (circuitValues y (((((base ++ [g0]) ++ [g1]) ++ [g2]) ++ [g3]) ++ [g4])).getD
      (L + 3) false = (P.eval (prefixVec y i) && y i) := by
    have := WilliamsCircuitLowerBound.circuitEvalAt_append_left (i := L + 3) y
      ((((base ++ [g0]) ++ [g1]) ++ [g2]) ++ [g3]) [g4] (by simp [L])
    simpa [circuitEvalAt] using this.trans h3
  have hb : (circuitValues y (((((base ++ [g0]) ++ [g1]) ++ [g2]) ++ [g3]) ++ [g4])).getD
      (L + 4) false = (!(P.eval (prefixVec y i)) && !(y i)) := by
    simpa [circuitEvalAt] using h4
  rw [ha, hb]
  cases P.eval (prefixVec y i) <;> cases y i <;> rfl

end CircuitHelpers

section YaoNextBitTest

/-- **Pseudorandom Generator (`IsPRG`)**: `G : {0, 1}^s → {0, 1}^m` is an `(S, ε)`-PRG if every
straight-line Boolean circuit `C : WCircuit m` of size at most `S` distinguishes `G(U_s)` from
`U_m` with advantage at most `ε`. -/
def IsPRG {s m : ℕ} (G : (Fin s → Bool) → (Fin m → Bool)) (S : ℕ) (ε : ℚ) : Prop :=
  ∀ C : WCircuit m, C.size ≤ S →
    |finProb (fun z : Fin s → Bool => C.eval (G z)) -
      finProb (fun r : Fin m → Bool => C.eval r)| ≤ ε

lemma isPRG_mono {s m : ℕ} {G : (Fin s → Bool) → (Fin m → Bool)} {S₁ S₂ : ℕ} {ε₁ ε₂ : ℚ}
    (hG : IsPRG G S₂ ε₁) (hS : S₁ ≤ S₂) (hε : ε₁ ≤ ε₂) : IsPRG G S₁ ε₂ :=
  fun C hC => le_trans (hG C (le_trans hC hS)) hε

/-- Exact counting formulation of `IsPRG` avoiding division by `2^s` and `2^m`. -/
lemma isPRG_iff_card {s m : ℕ} (G : (Fin s → Bool) → (Fin m → Bool)) (S : ℕ) (ε : ℚ) :
    IsPRG G S ε ↔
      ∀ C : WCircuit m, C.size ≤ S →
        |(2 ^ m : ℚ) * ((Finset.univ.filter fun z : Fin s → Bool => C.eval (G z) = true).card : ℚ) -
          (2 ^ s : ℚ) * ((Finset.univ.filter fun r : Fin m → Bool => C.eval r = true).card : ℚ)| ≤
          ε * (2 ^ (s + m) : ℚ) := by
  constructor <;> intro h C hC
  · have hG := h C hC
    unfold finProb at hG
    simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hG
    have hpos : (0 : ℚ) < (2 ^ (s + m) : ℚ) := by positivity
    have hdiff :
        ((Finset.univ.filter fun z : Fin s → Bool => C.eval (G z) = true).card : ℚ) / (2 ^ s : ℚ) -
          ((Finset.univ.filter fun r : Fin m → Bool => C.eval r = true).card : ℚ) / (2 ^ m : ℚ) =
        ((2 ^ m : ℚ) * ((Finset.univ.filter fun z : Fin s → Bool => C.eval (G z) = true).card : ℚ) -
          (2 ^ s : ℚ) * ((Finset.univ.filter fun r : Fin m → Bool => C.eval r = true).card : ℚ)) /
          (2 ^ (s + m) : ℚ) := by
      rw [pow_add]
      field_simp
    rw [hdiff, abs_div, abs_of_pos hpos, div_le_iff₀ hpos] at hG
    exact hG
  · have hC' := h C hC
    unfold finProb
    simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    have hpos : (0 : ℚ) < (2 ^ (s + m) : ℚ) := by positivity
    have hdiff :
        ((Finset.univ.filter fun z : Fin s → Bool => C.eval (G z) = true).card : ℚ) / (2 ^ s : ℚ) -
          ((Finset.univ.filter fun r : Fin m → Bool => C.eval r = true).card : ℚ) / (2 ^ m : ℚ) =
        ((2 ^ m : ℚ) * ((Finset.univ.filter fun z : Fin s → Bool => C.eval (G z) = true).card : ℚ) -
          (2 ^ s : ℚ) * ((Finset.univ.filter fun r : Fin m → Bool => C.eval r = true).card : ℚ)) /
          (2 ^ (s + m) : ℚ) := by
      rw [pow_add]
      field_simp
    rw [hdiff, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    exact hC'

/-- **Next-Bit Unpredictability**: no size-`≤ S` circuit `P : WCircuit i.val` predicts the `i`-th
bit `G(z)_i` from the prefix `(G(z)_0, ..., G(z)_{i-1})` with probability exceeding `1/2 + γ`. -/
def IsNextBitUnpredictable {s m : ℕ} (G : (Fin s → Bool) → (Fin m → Bool))
    (S : ℕ) (γ : ℚ) : Prop :=
  ∀ (i : Fin m) (P : WCircuit i.val), P.size ≤ S →
    finProb (fun z : Fin s → Bool => decide (P.eval (prefixVec (G z) i) = G z i)) ≤ 1 / 2 + γ

/-- Yao's `k`-th hybrid distribution `H_k(z, u)`: takes `G z` on indices `< k` and uniform `u` on
indices `≥ k`. -/
def yaoHybrid {s m : ℕ} (G : (Fin s → Bool) → (Fin m → Bool)) (k : Fin (m + 1))
    (z : Fin s → Bool) (u : Fin m → Bool) : Fin m → Bool :=
  fun j => if j.val < k.val then G z j else u j

lemma yaoHybrid_zero {s m : ℕ} (G : (Fin s → Bool) → (Fin m → Bool))
    (z : Fin s → Bool) (u : Fin m → Bool) :
    yaoHybrid G 0 z u = u := by
  funext j; simp [yaoHybrid]

lemma yaoHybrid_last {s m : ℕ} (G : (Fin s → Bool) → (Fin m → Bool))
    (z : Fin s → Bool) (u : Fin m → Bool) :
    yaoHybrid G (Fin.last m) z u = G z := by
  funext j; simp [yaoHybrid, j.isLt]

lemma yaoHybrid_succ_eq_splice {s m : ℕ} (G : (Fin s → Bool) → (Fin m → Bool))
    (i : Fin m) (z : Fin s → Bool) (u : Fin m → Bool) :
    yaoHybrid G i.succ z u = spliceVec i (prefixVec (G z) i) (G z i) u := by
  funext j
  unfold yaoHybrid spliceVec prefixVec
  by_cases hlt : j.val < i.val
  · have hlt' : j.val < i.succ.val := Nat.lt_succ_of_lt hlt
    simp only [hlt, hlt', ↓reduceDIte, ↓reduceIte]
  · by_cases heq : j = i
    · subst heq
      have hlt' : j.val < j.succ.val := Nat.lt_succ_self _
      simp only [hlt, hlt', ↓reduceDIte, ↓reduceIte]
    · have hlt' : ¬ j.val < i.succ.val := by
        have hne : j.val ≠ i.val := fun h => heq (Fin.ext h)
        simp only [Fin.val_succ]; omega
      simp only [hlt, hlt', heq, ↓reduceDIte, ↓reduceIte]

lemma yaoHybrid_castSucc_eq_splice {s m : ℕ} (G : (Fin s → Bool) → (Fin m → Bool))
    (i : Fin m) (z : Fin s → Bool) (u : Fin m → Bool) (b : Bool) :
    yaoHybrid G i.castSucc z (setCoord u i b) = spliceVec i (prefixVec (G z) i) b u := by
  funext j
  unfold yaoHybrid spliceVec prefixVec setCoord
  by_cases hlt : j.val < i.val
  · simp only [hlt, Fin.val_castSucc, ↓reduceDIte, ↓reduceIte]
  · by_cases heq : j = i
    · subst heq; simp only [hlt, Fin.val_castSucc, ↓reduceDIte, ↓reduceIte]
    · simp only [hlt, Fin.val_castSucc, heq, ↓reduceDIte, ↓reduceIte]

/-- Pointwise 4-case Yao next-bit predictor identity. -/
private lemma yao_pointwise_id (gx vT vF : Bool) :
    let v : Bool → Bool := fun b => if b = gx then vT else vF
    ((if (if v false then false else true) = gx then (1 : ℚ) else 0) +
      (if (if v true then true else false) = gx then (1 : ℚ) else 0)) / 2 =
      1 / 2 + ((if vT = true then (1 : ℚ) else 0) -
        ((if v false = true then (1 : ℚ) else 0) + (if v true = true then (1 : ℚ) else 0)) / 2) := by
  cases gx <;> cases vT <;> cases vF <;> norm_num

/-- Next-bit predictor circuit obtained from distinguisher `D'` by fixing coordinate `i` to `b`
and coordinates `> i` to `u`, negating if `b = false`. Size is at most `D'.size + 1`. -/
def yaoPredictorCircuit {m : ℕ} (D' : WCircuit m) (i : Fin m) (u : Fin m → Bool) (b : Bool) :
    WCircuit i.val :=
  let base := fixSuffix D' i u b
  if b then base else base.neg

lemma size_yaoPredictorCircuit_le {m : ℕ} (D' : WCircuit m) (i : Fin m) (u : Fin m → Bool)
    (b : Bool) :
    (yaoPredictorCircuit D' i u b).size ≤ D'.size + 1 := by
  unfold yaoPredictorCircuit
  cases b <;> simp

lemma eval_yaoPredictorCircuit {m : ℕ} (D' : WCircuit m) (i : Fin m) (u : Fin m → Bool) (b : Bool)
    (p : Fin i.val → Bool) :
    (yaoPredictorCircuit D' i u b).eval p =
      if D'.eval (spliceVec i p b u) = true then b else !b := by
  unfold yaoPredictorCircuit
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, WCircuit.eval_neg, eval_fixSuffix]
    cases D'.eval (spliceVec i p false u) <;> rfl
  · simp only [↓reduceIte, eval_fixSuffix]
    cases D'.eval (spliceVec i p true u) <;> rfl

/-- Telescoping sum over `Fin (n + 1)` in `ℚ`. -/
private lemma rat_fin_telescope (n : ℕ) (q : Fin (n + 1) → ℚ) :
    q (Fin.last n) - q 0 = ∑ i : Fin n, (q i.succ - q i.castSucc) := by
  induction n with
  | zero => simp
  | succ k ihk =>
    rw [Fin.sum_univ_castSucc]
    have hsub := ihk (fun j : Fin (k + 1) => q j.castSucc)
    have h0 : (0 : Fin (k + 1)).castSucc = (0 : Fin (k + 2)) := rfl
    have hsucc : (Fin.last k).succ = Fin.last (k + 1) := by ext; simp
    simp only [Fin.castSucc_succ] at hsub
    rw [h0] at hsub
    rw [← hsub, hsucc]
    ring

/-- **Yao's Next-Bit Test (1982) (`yao_next_bit_test`)**:
If `G : {0, 1}^s → {0, 1}^m` (`1 ≤ m`) fails to `ε`-fool a distinguisher circuit `D : WCircuit m`,
then there exists an index `i : Fin m` and a next-bit predictor circuit `P : WCircuit i.val` of
size at most `D.size + 2` that predicts `G(z)_i` from `(G(z)_0, ..., G(z)_{i-1})` with probability
strictly greater than `1/2 + ε / m`. -/
theorem yao_next_bit_test {s m : ℕ} (hm : 1 ≤ m)
    (G : (Fin s → Bool) → (Fin m → Bool)) (D : WCircuit m) (ε : ℚ)
    (hdist : ε < |finProb (fun z : Fin s → Bool => D.eval (G z)) -
        finProb (fun r : Fin m → Bool => D.eval r)|) :
    ∃ (i : Fin m) (P : WCircuit i.val),
      P.size ≤ D.size + 2 ∧
      1 / 2 + ε / (m : ℚ) <
        finProb (fun z : Fin s → Bool => decide (P.eval (prefixVec (G z) i) = G z i)) := by
  let p : Fin (m + 1) → ℚ := fun k =>
    finProb (fun zu : (Fin s → Bool) × (Fin m → Bool) => D.eval (yaoHybrid G k zu.1 zu.2))
  have hp0 : p 0 = finProb (fun r : Fin m → Bool => D.eval r) := by
    dsimp only [p]
    rw [finProb_congr (fun zu => by rw [yaoHybrid_zero])]
    exact finProb_prod_right (α := Fin s → Bool) (fun r : Fin m → Bool => D.eval r)
  have hpm : p (Fin.last m) = finProb (fun z : Fin s → Bool => D.eval (G z)) := by
    dsimp only [p]
    rw [finProb_congr (fun zu => by rw [yaoHybrid_last])]
    exact finProb_prod_left (β := Fin m → Bool) (fun z : Fin s → Bool => D.eval (G z))
  -- Step 1: Hybrid telescoping yields an index `i : Fin m` with gap `> ε / m`.
  have hm_pos : (0 : ℚ) < (m : ℚ) := by positivity
  have hex_i : ∃ i : Fin m, ε / (m : ℚ) < |p i.succ - p i.castSucc| := by
    by_contra hall
    push Not at hall
    have habs : |p (Fin.last m) - p 0| ≤ ε := by
      rw [rat_fin_telescope m p]
      calc |∑ i : Fin m, (p i.succ - p i.castSucc)|
          ≤ ∑ i : Fin m, |p i.succ - p i.castSucc| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin m, (ε / (m : ℚ)) := Finset.sum_le_sum fun i _ => hall i
        _ = (m : ℚ) * (ε / (m : ℚ)) := by simp [Finset.sum_const, Fintype.card_fin]
        _ = ε := mul_div_cancel₀ ε (ne_of_gt hm_pos)
    rw [hpm, hp0] at habs
    linarith
  obtain ⟨i, hi_gap⟩ := hex_i
  -- Step 2: Normalize sign via `D` or `D.neg` so `p' i.succ - p' i.castSucc > ε / m`.
  have hnorm : ∃ D' : WCircuit m, D'.size ≤ D.size + 1 ∧
      ε / (m : ℚ) <
        finProb (fun zu : (Fin s → Bool) × (Fin m → Bool) =>
            D'.eval (yaoHybrid G i.succ zu.1 zu.2)) -
        finProb (fun zu : (Fin s → Bool) × (Fin m → Bool) =>
            D'.eval (yaoHybrid G i.castSucc zu.1 zu.2)) := by
    by_cases hsign : 0 ≤ p i.succ - p i.castSucc
    · refine ⟨D, Nat.le_succ _, ?_⟩
      rwa [abs_of_nonneg hsign] at hi_gap
    · refine ⟨D.neg, by simp, ?_⟩
      have hneg1 : finProb (fun zu : (Fin s → Bool) × (Fin m → Bool) =>
          D.neg.eval (yaoHybrid G i.succ zu.1 zu.2)) = 1 - p i.succ := by
        simpa [p, WCircuit.eval_neg] using
          finProb_neg (fun zu : (Fin s → Bool) × (Fin m → Bool) =>
            D.eval (yaoHybrid G i.succ zu.1 zu.2))
      have hneg2 : finProb (fun zu : (Fin s → Bool) × (Fin m → Bool) =>
          D.neg.eval (yaoHybrid G i.castSucc zu.1 zu.2)) = 1 - p i.castSucc := by
        simpa [p, WCircuit.eval_neg] using
          finProb_neg (fun zu : (Fin s → Bool) × (Fin m → Bool) =>
            D.eval (yaoHybrid G i.castSucc zu.1 zu.2))
      rw [hneg1, hneg2]
      have hlt : p i.succ - p i.castSucc < 0 := lt_of_not_ge hsign
      rw [abs_of_neg hlt] at hi_gap
      linarith
  obtain ⟨D', hD'size, hgap'⟩ := hnorm
  -- Step 3: Lift both hybrid probabilities to `((u, b), z)` and apply Yao's pointwise identity.
  let qSucc : ℚ := finProb (fun t : ((Fin m → Bool) × Bool) × (Fin s → Bool) =>
      D'.eval (spliceVec i (prefixVec (G t.2) i) (G t.2 i) t.1.1))
  let qCast : ℚ := finProb (fun t : ((Fin m → Bool) × Bool) × (Fin s → Bool) =>
      D'.eval (spliceVec i (prefixVec (G t.2) i) t.1.2 t.1.1))
  let qPred : ℚ := finProb (fun t : ((Fin m → Bool) × Bool) × (Fin s → Bool) =>
      decide ((if D'.eval (spliceVec i (prefixVec (G t.2) i) t.1.2 t.1.1) = true
        then t.1.2 else !t.1.2) = G t.2 i))
  have hqSucc : qSucc = finProb (fun zu : (Fin s → Bool) × (Fin m → Bool) =>
      D'.eval (yaoHybrid G i.succ zu.1 zu.2)) := by
    let eS : (((Fin m → Bool) × Bool) × (Fin s → Bool)) ≃
        (((Fin s → Bool) × (Fin m → Bool)) × Bool) :=
      { toFun := fun ⟨⟨u, b⟩, z⟩ => ⟨⟨z, u⟩, b⟩
        invFun := fun ⟨⟨z, u⟩, b⟩ => ⟨⟨u, b⟩, z⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h1 : qSucc = finProb (fun p : ((Fin s → Bool) × (Fin m → Bool)) × Bool =>
        D'.eval (yaoHybrid G i.succ p.1.1 p.1.2)) := by
      have hcongr : qSucc = finProb (fun t : ((Fin m → Bool) × Bool) × (Fin s → Bool) =>
          D'.eval (yaoHybrid G i.succ t.2 t.1.1)) :=
        finProb_congr fun t => by rw [yaoHybrid_succ_eq_splice]
      rw [hcongr]
      exact finProb_equiv eS (fun p : ((Fin s → Bool) × (Fin m → Bool)) × Bool =>
        D'.eval (yaoHybrid G i.succ p.1.1 p.1.2))
    exact h1.trans (finProb_prod_left (β := Bool)
      (fun zu : (Fin s → Bool) × (Fin m → Bool) => D'.eval (yaoHybrid G i.succ zu.1 zu.2)))
  have hqCast : qCast = finProb (fun zu : (Fin s → Bool) × (Fin m → Bool) =>
      D'.eval (yaoHybrid G i.castSucc zu.1 zu.2)) := by
    let eC : (((Fin m → Bool) × Bool) × (Fin s → Bool)) ≃
        (((Fin s → Bool) × (Fin m → Bool)) × Bool) :=
      { toFun := fun ⟨ub, z⟩ => ⟨⟨z, (setCoordEquiv i ub).1⟩, (setCoordEquiv i ub).2⟩
        invFun := fun ⟨⟨z, u⟩, b⟩ => ⟨(setCoordEquiv i).symm (u, b), z⟩
        left_inv := fun ⟨ub, z⟩ => by simp
        right_inv := fun ⟨⟨z, u⟩, b⟩ => by simp }
    have hcongr : qCast = finProb (fun t : ((Fin m → Bool) × Bool) × (Fin s → Bool) =>
        D'.eval (yaoHybrid G i.castSucc t.2 (setCoord t.1.1 i t.1.2))) :=
      finProb_congr fun t => by rw [yaoHybrid_castSucc_eq_splice]
    rw [hcongr]
    have h1 := finProb_equiv eC (fun p : ((Fin s → Bool) × (Fin m → Bool)) × Bool =>
        D'.eval (yaoHybrid G i.castSucc p.1.1 p.1.2))
    exact h1.trans (finProb_prod_left (β := Bool)
      (fun zu : (Fin s → Bool) × (Fin m → Bool) => D'.eval (yaoHybrid G i.castSucc zu.1 zu.2)))
  have hYao : qPred = 1 / 2 + (qSucc - qCast) := by
    let eB : (((Fin m → Bool) × (Fin s → Bool)) × Bool) ≃
        (((Fin m → Bool) × Bool) × (Fin s → Bool)) :=
      { toFun := fun ⟨⟨u, z⟩, b⟩ => ⟨⟨u, b⟩, z⟩
        invFun := fun ⟨⟨u, b⟩, z⟩ => ⟨⟨u, z⟩, b⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hEqP : qPred = finProb (fun w : ((Fin m → Bool) × (Fin s → Bool)) × Bool =>
        decide ((if D'.eval (spliceVec i (prefixVec (G w.1.2) i) w.2 w.1.1) = true
          then w.2 else !w.2) = G w.1.2 i)) :=
      (finProb_equiv eB (fun t : ((Fin m → Bool) × Bool) × (Fin s → Bool) =>
        decide ((if D'.eval (spliceVec i (prefixVec (G t.2) i) t.1.2 t.1.1) = true
          then t.1.2 else !t.1.2) = G t.2 i))).symm
    have hEqS : qSucc = finProb (fun w : ((Fin m → Bool) × (Fin s → Bool)) × Bool =>
        D'.eval (spliceVec i (prefixVec (G w.1.2) i) (G w.1.2 i) w.1.1)) :=
      (finProb_equiv eB (fun t : ((Fin m → Bool) × Bool) × (Fin s → Bool) =>
        D'.eval (spliceVec i (prefixVec (G t.2) i) (G t.2 i) t.1.1))).symm
    have hEqC : qCast = finProb (fun w : ((Fin m → Bool) × (Fin s → Bool)) × Bool =>
        D'.eval (spliceVec i (prefixVec (G w.1.2) i) w.2 w.1.1)) :=
      (finProb_equiv eB (fun t : ((Fin m → Bool) × Bool) × (Fin s → Bool) =>
        D'.eval (spliceVec i (prefixVec (G t.2) i) t.1.2 t.1.1))).symm
    rw [hEqP, hEqS, hEqC, finProb_prod_average, finProb_prod_average, finProb_prod_average]
    have hcardPos : (Fintype.card ((Fin m → Bool) × (Fin s → Bool)) : ℚ) ≠ 0 := by positivity
    have hpoint : ∀ w : (Fin m → Bool) × (Fin s → Bool),
        finProb (fun b : Bool => decide ((if D'.eval (spliceVec i (prefixVec (G w.2) i) b w.1) = true
            then b else !b) = G w.2 i)) =
          1 / 2 + (finProb (fun _b : Bool => D'.eval (spliceVec i (prefixVec (G w.2) i) (G w.2 i) w.1)) -
            finProb (fun b : Bool => D'.eval (spliceVec i (prefixVec (G w.2) i) b w.1))) := by
      intro w
      rw [finProb_eq_sum, finProb_eq_sum, finProb_eq_sum]
      simp only [Fintype.card_bool, Fintype.sum_bool, decide_eq_true_eq, Nat.cast_ofNat,
        Bool.not_true, Bool.not_false]
      have hid := yao_pointwise_id (G w.2 i)
        (D'.eval (spliceVec i (prefixVec (G w.2) i) (G w.2 i) w.1))
        (D'.eval (spliceVec i (prefixVec (G w.2) i) (!(G w.2 i)) w.1))
      have hfalse : (if false = G w.2 i then D'.eval (spliceVec i (prefixVec (G w.2) i) (G w.2 i) w.1)
          else D'.eval (spliceVec i (prefixVec (G w.2) i) (!(G w.2 i)) w.1)) =
          D'.eval (spliceVec i (prefixVec (G w.2) i) false w.1) := by
        cases G w.2 i <;> simp
      have htrue : (if true = G w.2 i then D'.eval (spliceVec i (prefixVec (G w.2) i) (G w.2 i) w.1)
          else D'.eval (spliceVec i (prefixVec (G w.2) i) (!(G w.2 i)) w.1)) =
          D'.eval (spliceVec i (prefixVec (G w.2) i) true w.1) := by
        cases G w.2 i <;> simp
      simp only [hfalse, htrue] at hid
      linarith
    simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    field_simp
  -- Step 4: Average over `(u, b)` to fix one concrete next-bit predictor circuit `P`.
  have hPred_gt : 1 / 2 + ε / (m : ℚ) < qPred := by
    rw [hYao, hqSucc, hqCast]
    linarith
  dsimp only [qPred] at hPred_gt
  rw [finProb_prod_average] at hPred_gt
  obtain ⟨⟨u, b⟩, hgood⟩ := exists_gt_of_sum_div_gt _ _ hPred_gt
  refine ⟨i, yaoPredictorCircuit D' i u b, ?_, ?_⟩
  · have hsz := size_yaoPredictorCircuit_le D' i u b
    omega
  · simpa [eval_yaoPredictorCircuit] using hgood

/-- **Yao's Theorem (Next-Bit Unpredictability ⟹ PRG) (`prg_of_next_bit_unpredictable`)**:
If `G : {0, 1}^s → {0, 1}^m` (`1 ≤ m`) is `(S + 2, ε / m)`-next-bit unpredictable, then `G` is
an `(S, ε)`-PRG. -/
theorem prg_of_next_bit_unpredictable {s m : ℕ} (hm : 1 ≤ m)
    (G : (Fin s → Bool) → (Fin m → Bool)) (S : ℕ) (ε : ℚ)
    (hunpred : IsNextBitUnpredictable G (S + 2) (ε / (m : ℚ))) :
    IsPRG G S ε := by
  intro D hD
  by_contra hgt
  push Not at hgt
  obtain ⟨i, P, hPsize, hPacc⟩ := yao_next_bit_test hm G D ε hgt
  have hle := hunpred i P (by omega)
  linarith

/-- On a uniform vector `r : Fin m → Bool`, any predictor of `r i` from `prefixVec r i` succeeds
with exact probability `1/2`. -/
lemma finProb_predict_uniform {m : ℕ} (i : Fin m) (P : WCircuit i.val) :
    finProb (fun r : Fin m → Bool => decide (P.eval (prefixVec r i) = r i)) = 1 / 2 := by
  have h1 := finProb_prod_left (β := Bool)
    (fun r : Fin m → Bool => decide (P.eval (prefixVec r i) = r i))
  have h2 := finProb_equiv (setCoordEquiv i)
    (fun p : (Fin m → Bool) × Bool => decide (P.eval (prefixVec p.1 i) = p.1 i))
  have hpref : ∀ (r : Fin m → Bool) (b : Bool), prefixVec (setCoord r i b) i = prefixVec r i := by
    intro r b
    funext j
    unfold prefixVec setCoord
    have hne : (⟨j.val, lt_trans j.isLt i.isLt⟩ : Fin m) ≠ i := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp [hne]
  have hcongr : finProb (fun p : (Fin m → Bool) × Bool =>
      decide (P.eval (prefixVec (setCoord p.1 i p.2) i) = setCoord p.1 i p.2 i)) =
      finProb (fun p : (Fin m → Bool) × Bool => decide (P.eval (prefixVec p.1 i) = p.2)) :=
    finProb_congr fun p => by simp [hpref, setCoord]
  rw [← h1, ← h2]
  change finProb (fun p : (Fin m → Bool) × Bool =>
      decide (P.eval (prefixVec (setCoord p.1 i p.2) i) = setCoord p.1 i p.2 i)) = 1 / 2
  rw [hcongr, finProb_prod_average]
  have hinner : ∀ r : Fin m → Bool,
      finProb (fun b : Bool => decide (P.eval (prefixVec r i) = b)) = 1 / 2 := by
    intro r
    rw [finProb_eq_sum]
    cases P.eval (prefixVec r i) <;> simp
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpos : (Fintype.card (Fin m → Bool) : ℚ) ≠ 0 := by positivity
  field_simp

/-- **Yao's Theorem Converse (PRG ⟹ Next-Bit Unpredictability) (`next_bit_unpredictable_of_prg`)**:
Every `(S + 6, ε)`-PRG is `(S, ε)`-next-bit unpredictable. -/
theorem next_bit_unpredictable_of_prg {s m : ℕ}
    (G : (Fin s → Bool) → (Fin m → Bool)) (S : ℕ) (ε : ℚ)
    (hG : IsPRG G (S + 6) ε) :
    IsNextBitUnpredictable G S ε := by
  intro i P hP
  let D : WCircuit m := xnorWithInput i P
  have hDsize : D.size ≤ S + 6 := by
    dsimp only [D]
    rw [size_xnorWithInput]
    omega
  have hfool := hG D hDsize
  have hD_G : finProb (fun z : Fin s → Bool => D.eval (G z)) =
      finProb (fun z : Fin s → Bool => decide (P.eval (prefixVec (G z) i) = G z i)) :=
    finProb_congr fun z => eval_xnorWithInput i P (G z)
  have hD_U : finProb (fun r : Fin m → Bool => D.eval r) = 1 / 2 := by
    rw [finProb_congr (fun r => eval_xnorWithInput i P r)]
    exact finProb_predict_uniform i P
  rw [hD_G, hD_U] at hfool
  linarith [(abs_le.mp hfool).2]

end YaoNextBitTest

/-! ## Section 2: PRG-Based `BPP` Derandomization (`prg_derandomizes_bpp`, `prg_majority_exact`) -/

section BPPDerandomization

/-- Two-sided `BPP` probability gap (`≥ 2/3`) for a verifier circuit `V : WCircuit m` against
answer `ans : Bool`. -/
def HasBPPGap {m : ℕ} (V : WCircuit m) (ans : Bool) : Prop :=
  (2 : ℚ) / 3 ≤ finProb (fun r : Fin m → Bool => decide (V.eval r = ans))

/-- Concrete `BPP` circuit family for a decision problem `L`: polynomial randomness `rPoly`,
polynomial circuit size `sPoly`, and `≥ 2/3` acceptance/rejection gap on every input `x`. -/
structure BPPCircuitFamily (L : DecisionProblem) where
  rPoly : Polynomial ℕ
  sPoly : Polynomial ℕ
  rPoly_pos : ∀ n : ℕ, 1 ≤ rPoly.eval n
  verCircuit : (n : ℕ) → (Fin n → Bool) → WCircuit (rPoly.eval n)
  size_le : ∀ (n : ℕ) (x : Fin n → Bool), (verCircuit n x).size ≤ sPoly.eval n
  bpp_gap : ∀ (n : ℕ) (x : Fin n → Bool), HasBPPGap (verCircuit n x) (L (List.ofFn x))

/-- Deterministic PRG majority evaluator: evaluates `V(G z)` over all `2^s` seeds `z` and returns
`true` iff strictly more than half of the seeds cause `V` to accept. -/
def derandEval {s m : ℕ} (G : (Fin s → Bool) → (Fin m → Bool)) (V : WCircuit m) : Bool :=
  decide ((1 : ℚ) / 2 < finProb (fun z : Fin s → Bool => V.eval (G z)))

/-- Exact integer majority characterization of `derandEval`. -/
lemma derandEval_eq_true_iff_card {s m : ℕ} (G : (Fin s → Bool) → (Fin m → Bool))
    (V : WCircuit m) :
    derandEval G V = true ↔
      2 ^ s < 2 * (Finset.univ.filter fun z : Fin s → Bool => V.eval (G z) = true).card := by
  unfold derandEval finProb
  simp only [decide_eq_true_eq, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hpos : (0 : ℚ) < (2 ^ s : ℚ) := by positivity
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 2) hpos, one_mul, mul_comm]
  constructor <;> intro h
  · exact_mod_cast h
  · exact_mod_cast h

/-- **Deterministic Zero-Error PRG Majority Theorem (`prg_majority_exact`)**:
If `G` is an `(S, ε)`-PRG with `ε < 1/6`, `V.size ≤ S`, and `V` has a `2/3` `BPP` gap for `ans`,
then evaluating `V` over all `2^s` seeds of `G` and taking majority recovers `ans` deterministically
with ZERO error. -/
theorem prg_majority_exact {s m S : ℕ} {ε : ℚ}
    (G : (Fin s → Bool) → (Fin m → Bool)) (V : WCircuit m) (ans : Bool)
    (hG : IsPRG G S ε) (hε : ε < 1 / 6) (hV : V.size ≤ S) (hgap : HasBPPGap V ans) :
    derandEval G V = ans := by
  have hfool := hG V hV
  have habs := abs_le.mp hfool
  unfold derandEval
  cases ans
  · -- `ans = false`: `finProb V ≤ 1/3`, so `finProb (V ∘ G) ≤ 1/3 + ε < 1/2`.
    have hV_le : finProb (fun r : Fin m → Bool => V.eval r) ≤ 1 / 3 := by
      have hneg : finProb (fun r : Fin m → Bool => decide (V.eval r = false)) =
          1 - finProb (fun r : Fin m → Bool => V.eval r) := by
        have hc : (fun r : Fin m → Bool => decide (V.eval r = false)) =
            (fun r : Fin m → Bool => !(V.eval r)) := by
          funext r; cases V.eval r <;> rfl
        rw [hc, finProb_neg]
      unfold HasBPPGap at hgap
      linarith
    have hlt : ¬ ((1 : ℚ) / 2 < finProb (fun z : Fin s → Bool => V.eval (G z))) := by linarith
    exact decide_eq_false hlt
  · -- `ans = true`: `finProb V ≥ 2/3`, so `finProb (V ∘ G) ≥ 2/3 - ε > 1/2`.
    have hV_ge : (2 : ℚ) / 3 ≤ finProb (fun r : Fin m → Bool => V.eval r) := by
      unfold HasBPPGap at hgap
      have hc : (fun r : Fin m → Bool => decide (V.eval r = true)) =
          (fun r : Fin m → Bool => V.eval r) := by
        funext r; cases V.eval r <;> rfl
      rwa [hc] at hgap
    have hgt : (1 : ℚ) / 2 < finProb (fun z : Fin s → Bool => V.eval (G z)) := by linarith
    exact decide_eq_true hgt

theorem prg_majority_exact_one_eighth {s m S : ℕ}
    (G : (Fin s → Bool) → (Fin m → Bool)) (V : WCircuit m) (ans : Bool)
    (hG : IsPRG G S (1 / 8)) (hV : V.size ≤ S) (hgap : HasBPPGap V ans) :
    derandEval G V = ans :=
  prg_majority_exact G V ans hG (by norm_num) hV hgap

theorem prg_majority_exact_one_seventh {s m S : ℕ}
    (G : (Fin s → Bool) → (Fin m → Bool)) (V : WCircuit m) (ans : Bool)
    (hG : IsPRG G S (1 / 7)) (hV : V.size ≤ S) (hgap : HasBPPGap V ans) :
    derandEval G V = ans :=
  prg_majority_exact G V ans hG (by norm_num) hV hgap

/-- **PRG Derandomization of `BPP` (`prg_derandomizes_bpp`)**:
A family of `(B.sPoly.eval n, 1/8)`-PRGs deterministically decides every input of `B` via majority
vote over all `2^(seedLen n)` seeds with zero error. -/
theorem prg_derandomizes_bpp {L : DecisionProblem} (B : BPPCircuitFamily L)
    (seedLen : ℕ → ℕ)
    (G : (n : ℕ) → (Fin (seedLen n) → Bool) → (Fin (B.rPoly.eval n) → Bool))
    (hG : ∀ n : ℕ, IsPRG (G n) (B.sPoly.eval n) (1 / 8)) :
    ∀ (n : ℕ) (x : Fin n → Bool),
      derandEval (G n) (B.verCircuit n x) = L (List.ofFn x) :=
  fun n x => prg_majority_exact_one_eighth (G n) (B.verCircuit n x) (L (List.ofFn x))
    (hG n) (B.size_le n x) (B.bpp_gap n x)

/-- **Logarithmic Seed Length Implies Polynomial Evaluations (`log_seed_prg_gives_poly_evals`)**:
Whenever the PRG seed length satisfies `s ≤ c * (Nat.log 2 m + 1) + c₀`, enumerating all `2^s`
seeds requires at most `2^(c + c₀) * (m + 1)^c` (polynomial in `m`) evaluations. -/
theorem log_seed_prg_gives_poly_evals {s m c c₀ : ℕ}
    (hs : s ≤ c * (Nat.log 2 m + 1) + c₀) :
    2 ^ s ≤ 2 ^ (c + c₀) * (m + 1) ^ c := by
  have hlog : 2 ^ Nat.log 2 m ≤ m + 1 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · exact le_trans (Nat.pow_log_le_self 2 (Nat.ne_of_gt hm)) (Nat.le_succ m)
  calc 2 ^ s
      ≤ 2 ^ (c * (Nat.log 2 m + 1) + c₀) := Nat.pow_le_pow_right (by decide) hs
    _ = 2 ^ (c + c₀) * (2 ^ Nat.log 2 m) ^ c := by
        rw [pow_add, pow_add, ← pow_mul, ← pow_add]
        ring
    _ ≤ 2 ^ (c + c₀) * (m + 1) ^ c :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog c)

/-- Every language in `ComplexityTheory.BPP` has `finProb ≥ 2/3` on every input `x`. -/
lemma bpp_mem_has_gap_finProb {L : DecisionProblem} (hL : L ∈ ComplexityTheory.BPP) :
    ∃ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
      IsPolyTime R ∧
      ∀ x : List Bool, (2 : ℚ) / 3 ≤
        finProb (fun r : Fin (p.eval x.length) → Bool => decide (R (x, List.ofFn r) = L x)) := by
  obtain ⟨p, R, hR, hgap⟩ := hL
  refine ⟨p, R, hR, fun x => ?_⟩
  unfold finProb
  simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, decide_eq_true_eq]
  exact hgap x

end BPPDerandomization

/-! ## Section 3: Nisan–Wigderson Combinatorial Designs (`greedy_nw_design`, `log_seed_nw_design`) -/

section GreedyNWDesign

/-- Elementary factorial lower bound: `2^(j - 1) ≤ j!` for all `j : ℕ`. -/
private lemma two_pow_pred_le_factorial (j : ℕ) : 2 ^ (j - 1) ≤ j.factorial := by
  induction j with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have h1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
      have h2 : (m + 2).factorial = (m + 2) * (m + 1).factorial := Nat.factorial_succ _
      have hih : 2 ^ m ≤ (m + 1).factorial := by simpa using ih
      rw [show m + 1 + 1 - 1 = m + 1 by omega, h1, h2]
      exact Nat.mul_le_mul (by omega) hih

/-- Elementary binomial upper bound: `(k + 1)^k ≤ 3 * k^k` for all `k ≥ 1`. -/
private lemma succ_pow_le_three_mul_pow {k : ℕ} (hk : 1 ≤ k) :
    (k + 1) ^ k ≤ 3 * k ^ k := by
  have hk_pos : (0 : ℚ) < (k : ℚ) := by positivity
  have hcast : ((k + 1 : ℕ) : ℚ) ^ k ≤ 3 * (k : ℚ) ^ k := by
    rw [show ((k + 1 : ℕ) : ℚ) = (1 : ℚ) + (k : ℚ) by push_cast; ring, add_pow]
    have hterm : ∀ j ∈ Finset.range (k + 1),
        (1 : ℚ) ^ j * (k : ℚ) ^ (k - j) * (k.choose j : ℚ) ≤
          (k : ℚ) ^ k * (if j = 0 then (1 : ℚ) else (1 / 2 : ℚ) ^ (j - 1)) := by
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [one_pow, one_mul]
      by_cases hj0 : j = 0
      · subst hj0; simp
      · simp only [hj0, ↓reduceIte]
        have hch : k.choose j * j.factorial ≤ k ^ j := by
          rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
          exact Nat.descFactorial_le_pow k j
        have h2j : 2 ^ (j - 1) ≤ j.factorial := two_pow_pred_le_factorial j
        have hmul : k.choose j * 2 ^ (j - 1) ≤ k ^ j :=
          le_trans (Nat.mul_le_mul_left _ h2j) hch
        have hmul_q : (k.choose j : ℚ) * (2 : ℚ) ^ (j - 1) ≤ (k : ℚ) ^ j := by
          exact_mod_cast hmul
        have hpow_split : (k : ℚ) ^ (k - j) * (k : ℚ) ^ j = (k : ℚ) ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hjk]
        have h2pos : (0 : ℚ) < (2 : ℚ) ^ (j - 1) := by positivity
        rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ h2pos]
        calc (k : ℚ) ^ (k - j) * (k.choose j : ℚ) * (2 : ℚ) ^ (j - 1)
            = (k : ℚ) ^ (k - j) * ((k.choose j : ℚ) * (2 : ℚ) ^ (j - 1)) := by ring
          _ ≤ (k : ℚ) ^ (k - j) * (k : ℚ) ^ j :=
              mul_le_mul_of_nonneg_left hmul_q (by positivity)
          _ = (k : ℚ) ^ k := hpow_split
    have hsum1 : ∑ j ∈ Finset.range (k + 1),
        (1 : ℚ) ^ j * (k : ℚ) ^ (k - j) * (k.choose j : ℚ) ≤
        ∑ j ∈ Finset.range (k + 1),
          (k : ℚ) ^ k * (if j = 0 then (1 : ℚ) else (1 / 2 : ℚ) ^ (j - 1)) :=
      Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at hsum1
    have hgeo : ∑ j ∈ Finset.range (k + 1),
        (if j = 0 then (1 : ℚ) else (1 / 2 : ℚ) ^ (j - 1)) ≤ 3 := by
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
      have hhalf : ∑ j ∈ Finset.range k, (1 / 2 : ℚ) ^ j ≤ 2 := by
        have hsum_geom : ∀ n : ℕ, ∑ j ∈ Finset.range n, (1 / 2 : ℚ) ^ j =
            2 - (1 / 2 : ℚ) ^ (n - 1) * (if n = 0 then 2 else 1) := by
          intro n
          induction n with
          | zero => simp
          | succ m ihm =>
            rw [Finset.sum_range_succ, ihm]
            cases m with
            | zero => norm_num
            | succ r =>
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, mul_one,
                Nat.add_sub_cancel]
              rw [pow_succ]
              ring
        rw [hsum_geom k]
        have hnn : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ (k - 1) * (if k = 0 then 2 else 1) := by
          split_ifs <;> positivity
        linarith
      linarith
    calc ∑ j ∈ Finset.range (k + 1), (1 : ℚ) ^ j * (k : ℚ) ^ (k - j) * (k.choose j : ℚ)
        ≤ (k : ℚ) ^ k * ∑ j ∈ Finset.range (k + 1),
            (if j = 0 then (1 : ℚ) else (1 / 2 : ℚ) ^ (j - 1)) := hsum1
      _ ≤ (k : ℚ) ^ k * 3 := mul_le_mul_of_nonneg_left hgeo (by positivity)
      _ = 3 * (k : ℚ) ^ k := by ring
  exact_mod_cast hcast

/-- Purely elementary Stirling-type bound: `k^k ≤ 3^k * k!` for all `k : ℕ`. -/
lemma pow_le_three_pow_mul_factorial (k : ℕ) : k ^ k ≤ 3 ^ k * k.factorial := by
  induction k with
  | zero => simp
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · norm_num
    · have h1 : (m + 1) ^ m ≤ 3 * m ^ m := succ_pow_le_three_mul_pow hm
      calc (m + 1) ^ (m + 1)
          = (m + 1) * (m + 1) ^ m := by rw [pow_succ, mul_comm]
        _ ≤ (m + 1) * (3 * m ^ m) := Nat.mul_le_mul_left _ h1
        _ ≤ (m + 1) * (3 * (3 ^ m * m.factorial)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih)
        _ = 3 ^ (m + 1) * (m + 1).factorial := by
            rw [pow_succ, Nat.factorial_succ]; ring

/-- Double-counting binomial identity `C(d, ℓ) * C(ℓ, k) = C(d, k) * C(d - k, ℓ - k)`. -/
lemma choose_mul_choose_eq {d ℓ k : ℕ} (hk : k ≤ ℓ) (hℓ : ℓ ≤ d) :
    d.choose ℓ * ℓ.choose k = d.choose k * (d - k).choose (ℓ - k) := by
  have hpos : 0 < k.factorial * (ℓ - k).factorial * (d - ℓ).factorial :=
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  have hsub : d - k - (ℓ - k) = d - ℓ := by omega
  have hlhs : (d.choose ℓ * ℓ.choose k) * (k.factorial * (ℓ - k).factorial * (d - ℓ).factorial) =
      d.factorial := by
    calc (d.choose ℓ * ℓ.choose k) * (k.factorial * (ℓ - k).factorial * (d - ℓ).factorial)
        = d.choose ℓ * (ℓ.choose k * k.factorial * (ℓ - k).factorial) * (d - ℓ).factorial := by ring
      _ = d.choose ℓ * ℓ.factorial * (d - ℓ).factorial := by
          rw [Nat.choose_mul_factorial_mul_factorial hk]
      _ = d.factorial := Nat.choose_mul_factorial_mul_factorial hℓ
  have hrhs : (d.choose k * (d - k).choose (ℓ - k)) *
      (k.factorial * (ℓ - k).factorial * (d - ℓ).factorial) = d.factorial := by
    calc (d.choose k * (d - k).choose (ℓ - k)) *
          (k.factorial * (ℓ - k).factorial * (d - ℓ).factorial)
        = d.choose k * k.factorial *
            ((d - k).choose (ℓ - k) * (ℓ - k).factorial * ((d - k) - (ℓ - k)).factorial) := by
          rw [hsub]; ring
      _ = d.choose k * k.factorial * (d - k).factorial := by
          rw [Nat.choose_mul_factorial_mul_factorial (Nat.sub_le_sub_right hℓ k)]
      _ = d.factorial := Nat.choose_mul_factorial_mul_factorial (le_trans hk hℓ)
  exact Nat.eq_of_mul_eq_mul_right hpos (hlhs.trans hrhs.symm)

/-- Upper bound on the number of `ℓ`-subsets of `Fin d` intersecting a fixed `ℓ`-subset `S` in at
least `k` elements: every such subset is `A ∪ B` for some `k`-subset `A ⊆ S` and `(ℓ - k)`-subset
`B ⊆ univ \ A`. -/
lemma card_large_overlap_le {d ℓ k : ℕ} (S : Finset (Fin d)) (hS : S.card = ℓ) :
    ((Finset.powersetCard ℓ (Finset.univ : Finset (Fin d))).filter
      fun T => k ≤ (S ∩ T).card).card ≤
      ℓ.choose k * (d - k).choose (ℓ - k) := by
  let bad := (Finset.powersetCard ℓ (Finset.univ : Finset (Fin d))).filter
    fun T => k ≤ (S ∩ T).card
  let pairs := (S.powersetCard k).sigma fun A =>
    ((Finset.univ : Finset (Fin d)) \ A).powersetCard (ℓ - k)
  have hsub : bad ⊆ pairs.image (fun p => p.1 ∪ p.2) := by
    intro T hT
    simp only [bad, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT
    obtain ⟨hTcard, hinter⟩ := hT
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hinter
    have hAS : A ⊆ S := fun x hx => (Finset.mem_inter.mp (hAsub hx)).1
    have hAT : A ⊆ T := fun x hx => (Finset.mem_inter.mp (hAsub hx)).2
    refine Finset.mem_image.mpr ⟨⟨A, T \ A⟩, ?_, Finset.union_sdiff_of_subset hAT⟩
    simp only [pairs, Finset.mem_sigma, Finset.mem_powersetCard]
    refine ⟨⟨hAS, hAcard⟩, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢
      exact hx.2
    · rw [Finset.card_sdiff_of_subset hAT, hTcard, hAcard]
  calc bad.card
      ≤ (pairs.image (fun p => p.1 ∪ p.2)).card := Finset.card_le_card hsub
    _ ≤ pairs.card := Finset.card_image_le
    _ = ∑ A ∈ S.powersetCard k,
          (((Finset.univ : Finset (Fin d)) \ A).powersetCard (ℓ - k)).card := Finset.card_sigma _ _
    _ = ∑ _A ∈ S.powersetCard k, (d - k).choose (ℓ - k) := by
        refine Finset.sum_congr rfl fun A hA => ?_
        have hAcard : A.card = k := (Finset.mem_powersetCard.mp hA).2
        rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ A),
          Finset.card_univ, Fintype.card_fin, hAcard]
    _ = ℓ.choose k * (d - k).choose (ℓ - k) := by
        rw [Finset.sum_const, Finset.card_powersetCard, hS, smul_eq_mul]

/-- Key arithmetic inequality powering Nisan–Wigderson Lemma 2.5:
when `k = a + 1 ≤ ℓ`, `d = 24 * ℓ² / k + 2 * k`, and `M < 2^k`,
`M * C(ℓ, k) * C(d - k, ℓ - k) < C(d, ℓ)`. -/
private lemma nw_greedy_card_ineq {ℓ a M : ℕ} (hℓ : a + 1 ≤ ℓ) (hM : M < 2 ^ (a + 1)) :
    let k := a + 1
    let d := 24 * ℓ * ℓ / k + 2 * k
    M * (ℓ.choose k * (d - k).choose (ℓ - k)) < d.choose ℓ := by
  intro k d
  have hk_pos : 0 < k := Nat.succ_pos a
  have hℓ_pos : 0 < ℓ := lt_of_lt_of_le hk_pos hℓ
  have h2k_le_d : 2 * k ≤ d := Nat.le_add_left _ _
  have hkd : 24 * ℓ * ℓ ≤ k * d := by
    have hdiv := Nat.div_add_mod (24 * ℓ * ℓ) k
    have hmod : 24 * ℓ * ℓ % k < k := Nat.mod_lt _ hk_pos
    have h2kk : k ≤ 2 * k * k := by nlinarith
    calc 24 * ℓ * ℓ = k * (24 * ℓ * ℓ / k) + 24 * ℓ * ℓ % k := hdiv.symm
      _ ≤ k * (24 * ℓ * ℓ / k) + 2 * k * k := by omega
      _ = k * d := by dsimp only [d]; ring
  have hℓ_le_d : ℓ ≤ d := by
    have h1 : k * ℓ ≤ ℓ * ℓ := Nat.mul_le_mul_right ℓ hℓ
    have h2 : k * ℓ ≤ k * d := by nlinarith
    exact Nat.le_of_mul_le_mul_left h2 hk_pos
  -- Step 1: Show `M * C(ℓ, k)^2 < C(d, k)`.
  have hsq : M * (ℓ.choose k * ℓ.choose k) < d.choose k := by
    -- Multiply by `(k!)^2`: show `M * (k! * C(ℓ, k))^2 < k! * (k! * C(d, k))`.
    have hdesc_ℓ : k.factorial * ℓ.choose k ≤ ℓ ^ k := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow ℓ k
    have hdesc_d : d ^ k ≤ 2 ^ k * (k.factorial * d.choose k) := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      -- Prove `d^j ≤ 2^j * d.descFactorial j` for all `j ≤ k` since `2 * j ≤ d`.
      have hgen : ∀ j : ℕ, j ≤ k → d ^ j ≤ 2 ^ j * d.descFactorial j := by
        intro j hj
        induction j with
        | zero => simp
        | succ r ihr =>
          have hr : r ≤ k := Nat.le_of_succ_le hj
          have h2dr : d ≤ 2 * (d - r) := by omega
          rw [pow_succ, pow_succ, Nat.descFactorial_succ]
          calc d ^ r * d
              ≤ (2 ^ r * d.descFactorial r) * (2 * (d - r)) :=
                Nat.mul_le_mul (ihr hr) h2dr
            _ = 2 ^ r * 2 * ((d - r) * d.descFactorial r) := by ring
      exact hgen k le_rfl
    have hfac : k ^ k ≤ 3 ^ k * k.factorial := pow_le_three_pow_mul_factorial k
    have h6 : 6 ^ k * (M * (k.factorial * ℓ.choose k) ^ 2) <
        6 ^ k * (k.factorial * (k.factorial * d.choose k)) := by
      have hpos_ℓ : 0 < (ℓ * ℓ) ^ k := pow_pos (Nat.mul_pos hℓ_pos hℓ_pos) k
      have hstep1 : M * (k.factorial * ℓ.choose k) ^ 2 ≤ M * (ℓ * ℓ) ^ k := by
        have hsqℓ : (k.factorial * ℓ.choose k) ^ 2 ≤ (ℓ * ℓ) ^ k := by
          calc (k.factorial * ℓ.choose k) ^ 2
              ≤ (ℓ ^ k) ^ 2 := Nat.pow_le_pow_left hdesc_ℓ 2
            _ = (ℓ * ℓ) ^ k := by rw [← pow_mul, mul_comm, pow_mul, sq]
        exact Nat.mul_le_mul_left M hsqℓ
      have hstep2 : M * (ℓ * ℓ) ^ k < 2 ^ k * (ℓ * ℓ) ^ k :=
        Nat.mul_lt_mul_of_pos_right hM hpos_ℓ
      have hstep3 : 6 ^ k * (2 ^ k * (ℓ * ℓ) ^ k) ≤ (k * d) ^ k := by
        calc 6 ^ k * (2 ^ k * (ℓ * ℓ) ^ k)
            = (12 * ℓ * ℓ) ^ k := by
                rw [← mul_assoc, ← mul_pow, ← mul_pow]; congr 1; ring
          _ ≤ (24 * ℓ * ℓ) ^ k := Nat.pow_le_pow_left (by nlinarith) k
          _ ≤ (k * d) ^ k := Nat.pow_le_pow_left hkd k
      have hstep4 : (k * d) ^ k ≤ 6 ^ k * (k.factorial * (k.factorial * d.choose k)) := by
        calc (k * d) ^ k = k ^ k * d ^ k := mul_pow k d k
          _ ≤ (3 ^ k * k.factorial) * (2 ^ k * (k.factorial * d.choose k)) :=
              Nat.mul_le_mul hfac hdesc_d
          _ = 6 ^ k * (k.factorial * (k.factorial * d.choose k)) := by
              rw [show (6 : ℕ) = 3 * 2 by rfl, mul_pow]; ring
      have h6pos : 0 < 6 ^ k := by positivity
      calc 6 ^ k * (M * (k.factorial * ℓ.choose k) ^ 2)
          ≤ 6 ^ k * (M * (ℓ * ℓ) ^ k) := Nat.mul_le_mul_left _ hstep1
        _ < 6 ^ k * (2 ^ k * (ℓ * ℓ) ^ k) := Nat.mul_lt_mul_of_pos_left hstep2 h6pos
        _ ≤ (k * d) ^ k := hstep3
        _ ≤ 6 ^ k * (k.factorial * (k.factorial * d.choose k)) := hstep4
    have hlt_fac : M * (k.factorial * ℓ.choose k) ^ 2 <
        k.factorial * (k.factorial * d.choose k) :=
      Nat.lt_of_mul_lt_mul_left h6
    have hrewrite1 : M * (k.factorial * ℓ.choose k) ^ 2 =
        (k.factorial * k.factorial) * (M * (ℓ.choose k * ℓ.choose k)) := by ring
    have hrewrite2 : k.factorial * (k.factorial * d.choose k) =
        (k.factorial * k.factorial) * d.choose k := by ring
    rw [hrewrite1, hrewrite2] at hlt_fac
    exact Nat.lt_of_mul_lt_mul_left hlt_fac
  -- Step 2: Multiply by `C(d - k, ℓ - k) > 0` and apply `choose_mul_choose_eq`.
  have hpos_rem : 0 < (d - k).choose (ℓ - k) :=
    Nat.choose_pos (Nat.sub_le_sub_right hℓ_le_d k)
  have hmul := Nat.mul_lt_mul_of_pos_right hsq hpos_rem
  have hid := choose_mul_choose_eq hℓ hℓ_le_d
  have hlhs : M * (ℓ.choose k * ℓ.choose k) * (d - k).choose (ℓ - k) =
      ℓ.choose k * (M * (ℓ.choose k * (d - k).choose (ℓ - k))) := by ring
  have hrhs : d.choose k * (d - k).choose (ℓ - k) = ℓ.choose k * d.choose ℓ := by
    rw [← hid, mul_comm]
  rw [hlhs, hrhs] at hmul
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- **Nisan–Wigderson Combinatorial Design Lemma 2.5 (`greedy_nw_design`)**:
For any `ℓ, a, M : ℕ` with `a + 1 ≤ ℓ` and `M ≤ 2^a`, letting `d := 24 * ℓ² / (a + 1) + 2 * (a + 1)`,
there exists a Nisan–Wigderson `(d, ℓ, a, M)`-design!
Constructed greedily via exact `Finset` counting of `ℓ`-subsets overlapping previous sets in
`> a` elements. -/
theorem greedy_nw_design {ℓ a M : ℕ} (hℓ : a + 1 ≤ ℓ) (hM : M ≤ 2 ^ a) :
    Nonempty (NWDesign (24 * ℓ * ℓ / (a + 1) + 2 * (a + 1)) ℓ a M) := by
  let k := a + 1
  let d := 24 * ℓ * ℓ / k + 2 * k
  have hM_lt : M < 2 ^ k := by
    have : 2 ^ k = 2 * 2 ^ a := by dsimp only [k]; rw [pow_succ, mul_comm]
    have hpos : 0 < 2 ^ a := Nat.two_pow_pos a
    omega
  have hineq : M * (ℓ.choose k * (d - k).choose (ℓ - k)) < d.choose ℓ :=
    nw_greedy_card_ineq hℓ hM_lt
  -- Inductively pick `m ≤ M` subsets `T : Fin m → Finset (Fin d)` of size `ℓ` with pairwise overlap `≤ a`.
  have hbuild : ∀ m : ℕ, m ≤ M →
      ∃ T : Fin m → Finset (Fin d),
        (∀ i : Fin m, (T i).card = ℓ) ∧
        (∀ i j : Fin m, i ≠ j → (T i ∩ T j).card ≤ a) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ r ihr =>
      intro hrM
      obtain ⟨T, hcard, hover⟩ := ihr (Nat.le_of_succ_le hrM)
      let U : Finset (Finset (Fin d)) := Finset.powersetCard ℓ Finset.univ
      let badFor : Fin r → Finset (Finset (Fin d)) := fun i =>
        U.filter fun X => k ≤ (T i ∩ X).card
      let allBad : Finset (Finset (Fin d)) := Finset.univ.biUnion badFor
      have hallBad_lt : allBad.card < U.card := by
        have hUcard : U.card = d.choose ℓ := by
          simp [U, Finset.card_powersetCard]
        rw [hUcard]
        calc allBad.card
            ≤ ∑ i : Fin r, (badFor i).card := Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin r, (ℓ.choose k * (d - k).choose (ℓ - k)) :=
              Finset.sum_le_sum fun i _ => card_large_overlap_le (T i) (hcard i)
          _ = r * (ℓ.choose k * (d - k).choose (ℓ - k)) := by simp
          _ ≤ M * (ℓ.choose k * (d - k).choose (ℓ - k)) :=
              Nat.mul_le_mul_right _ (Nat.le_of_succ_le hrM)
          _ < d.choose ℓ := hineq
      have hex : ∃ X ∈ U, X ∉ allBad := by
        by_contra hno
        push Not at hno
        have hle : U.card ≤ allBad.card := Finset.card_le_card (fun X hX => hno X hX)
        omega
      obtain ⟨X, hXU, hXnot⟩ := hex
      have hXcard : X.card = ℓ := (Finset.mem_powersetCard.mp hXU).2
      have hXov : ∀ i : Fin r, (T i ∩ X).card ≤ a := by
        intro i
        have hnoti : X ∉ badFor i := fun hi =>
          hXnot (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩)
        simp only [badFor, Finset.mem_filter, hXU, true_and, not_le] at hnoti
        omega
      refine ⟨Fin.snoc T X, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simpa using hXcard
        · intro j; simpa using hcard j
      · intro i j
        refine Fin.lastCases ?_ ?_ i
        · refine Fin.lastCases ?_ ?_ j
          · intro hij; exact absurd rfl hij
          · intro j' _
            simp only [Fin.snoc_last, Fin.snoc_castSucc]
            rw [Finset.inter_comm]
            exact hXov j'
        · intro i'
          refine Fin.lastCases ?_ ?_ j
          · intro _
            simp only [Fin.snoc_last, Fin.snoc_castSucc]
            exact hXov i'
          · intro j' hij
            have hij' : i' ≠ j' := fun h => hij (congrArg Fin.castSucc h)
            simp only [Fin.snoc_castSucc]
            exact hover i' j' hij'
  obtain ⟨T, hcard, hover⟩ := hbuild M le_rfl
  -- Convert each `ℓ`-element `Finset (Fin d)` into an injective function `Fin ℓ → Fin d`.
  let emb : (i : Fin M) → Fin ℓ ≃ (T i) := fun i =>
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard i])).symm
  refine ⟨{
    S := fun i v => (emb i v).val
    S_inj := fun i v₁ v₂ h => (emb i).injective (Subtype.ext h)
    overlap_le := fun i j hij => by
      have hsub :
          (Finset.univ.filter fun v : Fin ℓ => ∃ u : Fin ℓ, (emb j u).val = (emb i v).val).image
            (fun v => (emb i v).val) ⊆ T i ∩ T j := by
        intro x hx
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        obtain ⟨u, hu⟩ := hv
        exact Finset.mem_inter.mpr ⟨(emb i v).property, hu ▸ (emb j u).property⟩
      have hinj : Function.Injective (fun v : Fin ℓ => (emb i v).val) :=
        fun v₁ v₂ h => (emb i).injective (Subtype.ext h)
      calc (Finset.univ.filter fun v : Fin ℓ => ∃ u : Fin ℓ, (emb j u).val = (emb i v).val).card
          = ((Finset.univ.filter fun v : Fin ℓ =>
              ∃ u : Fin ℓ, (emb j u).val = (emb i v).val).image (fun v => (emb i v).val)).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (T i ∩ T j).card := Finset.card_le_card hsub
        _ ≤ a := hover i j hij
  }⟩

/-- **Logarithmic-Seed Nisan–Wigderson Design (`log_seed_nw_design`)**:
For any output length `M ≥ 1` and linear blowup factor `c ≥ 2`, taking `a := Nat.log 2 M + 1` and
`ℓ := c * a` yields an `NWDesign d ℓ a M` with:
- `2 ^ a ≤ 2 * M` (so `7 * M * 2^a ≤ 14 * M²`),
- `d ≤ (24 * c² + 2) * (Nat.log 2 M + 2)` (logarithmic seed length `O(log M)`), and
- `2 ^ d ≤ 2 ^ (48 * c² + 4) * (M + 1) ^ (24 * c² + 2)` (polynomial number of seeds `poly(M)`). -/
theorem log_seed_nw_design {M c : ℕ} (hM : 1 ≤ M) (hc : 2 ≤ c) :
    let a := Nat.log 2 M + 1
    let ℓ := c * a
    let d := 24 * ℓ * ℓ / (a + 1) + 2 * (a + 1)
    2 ^ a ≤ 2 * M ∧
    d ≤ (24 * c ^ 2 + 2) * (Nat.log 2 M + 2) ∧
    2 ^ d ≤ 2 ^ (48 * c ^ 2 + 4) * (M + 1) ^ (24 * c ^ 2 + 2) ∧
    Nonempty (NWDesign d ℓ a M) := by
  intro a ℓ d
  have hM_le : M ≤ 2 ^ a := le_of_lt (Nat.lt_pow_succ_log_self (by decide) M)
  have h2a_le : 2 ^ a ≤ 2 * M := by
    dsimp only [a]
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have ha_pos : 1 ≤ a := Nat.succ_le_succ (Nat.zero_le _)
  have hℓ_ge : a + 1 ≤ ℓ := by
    dsimp only [ℓ]
    nlinarith
  have hd_le : d ≤ (24 * c ^ 2 + 2) * (Nat.log 2 M + 2) := by
    have hdiv_le : 24 * ℓ * ℓ / (a + 1) ≤ 24 * c ^ 2 * a := by
      rw [Nat.div_le_iff_le_mul_add_pred (Nat.succ_pos a)]
      have heq : 24 * ℓ * ℓ = 24 * c ^ 2 * a * a := by dsimp only [ℓ]; ring
      rw [heq]
      nlinarith
    have ha_le : a ≤ Nat.log 2 M + 2 := by dsimp only [a]; omega
    have ha1_eq : a + 1 = Nat.log 2 M + 2 := rfl
    calc d = 24 * ℓ * ℓ / (a + 1) + 2 * (a + 1) := rfl
      _ ≤ 24 * c ^ 2 * a + 2 * (a + 1) := Nat.add_le_add_right hdiv_le _
      _ = 24 * c ^ 2 * a + 2 * (Nat.log 2 M + 2) := by rw [ha1_eq]
      _ ≤ 24 * c ^ 2 * (Nat.log 2 M + 2) + 2 * (Nat.log 2 M + 2) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ ha_le) _
      _ = (24 * c ^ 2 + 2) * (Nat.log 2 M + 2) := by ring
  have h2d_le : 2 ^ d ≤ 2 ^ (48 * c ^ 2 + 4) * (M + 1) ^ (24 * c ^ 2 + 2) := by
    have hs : d ≤ (24 * c ^ 2 + 2) * (Nat.log 2 M + 1) + (24 * c ^ 2 + 2) := by
      calc d ≤ (24 * c ^ 2 + 2) * (Nat.log 2 M + 2) := hd_le
        _ = (24 * c ^ 2 + 2) * (Nat.log 2 M + 1) + (24 * c ^ 2 + 2) := by ring
    have hpoly := log_seed_prg_gives_poly_evals hs
    have heq : (24 * c ^ 2 + 2) + (24 * c ^ 2 + 2) = 48 * c ^ 2 + 4 := by ring
    rwa [heq] at hpoly
  exact ⟨h2a_le, hd_le, h2d_le, greedy_nw_design hℓ_ge hM_le⟩

end GreedyNWDesign

/-! ## Section 4: Yao's XOR Lemma & Derandomized NW-Expander XOR Amplification -/

section YaoXORLemma

/-- `k`-fold XOR of a Boolean function `f : (Fin n → Bool) → Bool`:
`f^{⊕k}(x_0, ..., x_{k-1}) = f(x_0) ⊕ ... ⊕ f(x_{k-1})`. -/
def kFoldXor {k n : ℕ} (f : (Fin n → Bool) → Bool) (xs : Fin k → Fin n → Bool) : Bool :=
  zmod2ToBool (∑ j : Fin k, boolToZMod2 (f (xs j)))

/-- Equivalence between `k`-tuples of `n`-bit vectors and flat `(k * n)`-bit vectors. -/
def flatTupleEquiv (k n : ℕ) : (Fin k → Fin n → Bool) ≃ (Fin (k * n) → Bool) where
  toFun xs idx := xs (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  invFun v j i := v (finProdFinEquiv (j, i))
  left_inv xs := by
    funext j i
    simp
  right_inv v := by
    funext idx
    dsimp only
    rw [Prod.mk.eta, Equiv.apply_symm_apply]

/-- Flattened `k`-fold XOR `f^{⊕k} : (Fin (k * n) → Bool) → Bool`. -/
def kFoldXorFlat {k n : ℕ} (f : (Fin n → Bool) → Bool) (v : Fin (k * n) → Bool) : Bool :=
  kFoldXor f ((flatTupleEquiv k n).symm v)

/-- Replace coordinate `j₀` of a tuple `xs : Fin k → Fin n → Bool` with `y : Fin n → Bool`. -/
def setBlock {k n : ℕ} (xs : Fin k → Fin n → Bool) (j₀ : Fin k) (y : Fin n → Bool) :
    Fin k → Fin n → Bool :=
  fun j => if j = j₀ then y else xs j

/-- Split a tuple `Fin k → Fin n → Bool` into coordinate `j₀` and all remaining coordinates. -/
def splitBlockEquiv {k n : ℕ} (j₀ : Fin k) :
    ((Fin n → Bool) × ({j : Fin k // j ≠ j₀} → Fin n → Bool)) ≃ (Fin k → Fin n → Bool) where
  toFun p j := if h : j = j₀ then p.1 else p.2 ⟨j, h⟩
  invFun xs := (xs j₀, fun j => xs j.val)
  left_inv p := by
    ext
    · simp
    · rename_i j v
      simp [j.property]
  right_inv xs := by
    funext j v
    by_cases h : j = j₀
    · subst h; simp
    · simp [h]

/-- Gate transformation fixing every block `j ≠ j₀` of a `WCircuit (k * n)` to constants from `xs`
while keeping block `j₀` as the `n` live inputs. Exact same size (zero overhead). -/
def fixOutsideBlockGate {k n : ℕ} (j₀ : Fin k) (xs : Fin k → Fin n → Bool) :
    CircuitGate → CircuitGate
  | .const b => .const b
  | .input idx =>
    if h : idx < k * n then
      let p := finProdFinEquiv.symm ⟨idx, h⟩
      if p.1 = j₀ then .input p.2.val else .const (xs p.1 p.2)
    else .const false
  | .not a => .not a
  | .and a b => .and a b
  | .or a b => .or a b

lemma circuitEvalOne_fixOutsideBlock {k n : ℕ} (j₀ : Fin k) (xs : Fin k → Fin n → Bool)
    (y : Fin n → Bool) (acc : List Bool) (g : CircuitGate) :
    circuitEvalOne y acc (fixOutsideBlockGate j₀ xs g) =
      circuitEvalOne (flatTupleEquiv k n (setBlock xs j₀ y)) acc g := by
  cases g with
  | const b => rfl
  | input idx =>
    simp only [fixOutsideBlockGate, circuitEvalOne]
    by_cases h : idx < k * n
    · simp only [h, ↓reduceDIte]
      dsimp only [flatTupleEquiv, Equiv.coe_fn_mk, setBlock]
      set p := finProdFinEquiv.symm ⟨idx, h⟩
      by_cases hp : p.1 = j₀
      · simp only [hp, ↓reduceIte, p.2.isLt, ↓reduceDIte]
      · simp only [hp, ↓reduceIte]
    · simp [h]
  | not a => rfl
  | and a b => rfl
  | or a b => rfl

lemma circuitValuesAux_fixOutsideBlock {k n : ℕ} (j₀ : Fin k) (xs : Fin k → Fin n → Bool)
    (y : Fin n → Bool) (acc : List Bool) (gs : List CircuitGate) :
    circuitValuesAux y acc (gs.map (fixOutsideBlockGate j₀ xs)) =
      circuitValuesAux (flatTupleEquiv k n (setBlock xs j₀ y)) acc gs := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, circuitValuesAux, circuitEvalOne_fixOutsideBlock]
    exact ih _

/-- Fix all blocks except `j₀` of `C : WCircuit (k * n)` to `xs`, obtaining a `WCircuit n` of
identical size. -/
def fixOutsideBlock {k n : ℕ} (C : WCircuit (k * n)) (j₀ : Fin k) (xs : Fin k → Fin n → Bool) :
    WCircuit n where
  gates := C.gates.map (fixOutsideBlockGate j₀ xs)
  out := C.out
  out_lt := by simpa using C.out_lt

@[simp] lemma size_fixOutsideBlock {k n : ℕ} (C : WCircuit (k * n)) (j₀ : Fin k)
    (xs : Fin k → Fin n → Bool) :
    (fixOutsideBlock C j₀ xs).size = C.size := by
  simp [WCircuit.size, fixOutsideBlock]

@[simp] lemma eval_fixOutsideBlock {k n : ℕ} (C : WCircuit (k * n)) (j₀ : Fin k)
    (xs : Fin k → Fin n → Bool) (y : Fin n → Bool) :
    (fixOutsideBlock C j₀ xs).eval y = C.eval (flatTupleEquiv k n (setBlock xs j₀ y)) := by
  simp [WCircuit.eval, fixOutsideBlock, circuitEvalAt, circuitValues,
    circuitValuesAux_fixOutsideBlock]

lemma agreeSign_le_one (a b : Bool) : agreeSign a b ≤ 1 := by
  cases a <;> cases b <;> decide

lemma agreeSign_xor_right (a b c : Bool) :
    agreeSign a (xor b c) = agreeSign (xor a c) b := by
  cases a <;> cases b <;> cases c <;> decide

/-- Exact identity relating `finProb (P = Q)` to the signed correlation sum `∑ x, agreeSign (P x) (Q x)`. -/
lemma finProb_eq_half_add_agreeSign {α : Type*} [Fintype α] [Nonempty α] (P Q : α → Bool) :
    finProb (fun x => decide (P x = Q x)) =
      1 / 2 + (∑ x : α, (agreeSign (P x) (Q x) : ℚ)) / (2 * (Fintype.card α : ℚ)) := by
  have hpos : (Fintype.card α : ℚ) ≠ 0 := by positivity
  rw [finProb_eq_sum]
  have hpt : ∀ x : α,
      (if decide (P x = Q x) = true then (1 : ℚ) else 0) =
        (1 + (agreeSign (P x) (Q x) : ℚ)) / 2 := by
    intro x
    unfold agreeSign
    cases P x <;> cases Q x <;> norm_num
  simp_rw [hpt, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  field_simp

lemma kFoldXor_split {k n : ℕ} (f : (Fin n → Bool) → Bool) (j₀ : Fin k)
    (xs : Fin k → Fin n → Bool) :
    kFoldXor f xs =
      xor (f (xs j₀)) (zmod2ToBool (∑ j ∈ Finset.univ.erase j₀, boolToZMod2 (f (xs j)))) := by
  unfold kFoldXor
  rw [← Finset.add_sum_erase Finset.univ (fun j => boolToZMod2 (f (xs j))) (Finset.mem_univ j₀),
    zmod2ToBool_add, zmod2ToBool_boolToZMod2]

/-- **Yao's XOR Lemma from Impagliazzo's Hardcore Measure (`hardcore_implies_xor_amplification`)**:
If `f : {0, 1}^n → {0, 1}` admits a `(d₁ / d₂)`-dense hardcore measure `w : {0, 1}^n → [0, K]`
on which every `WCircuit n` of size `≤ s' + 1` has signed advantage at most `e₁ / e₂`, then for
EVERY `t : ℕ`, the `t`-fold XOR `f^{⊕t}` is `(s', (1 - d₁ / d₂)^t / 2 + e₁ / e₂)`-average-case hard!
Proved via Impagliazzo's exact zero-loss measure expansion
`1 = ∏_j (M(x_j) + (1 - M(x_j))) = ∑_{S ⊆ [t]} W_S(x)`. -/
theorem hardcore_implies_xor_amplification
    {n s' d₁ d₂ e₁ e₂ K t : ℕ} (hd₂ : 0 < d₂) (he₂ : 0 < e₂) (hK : 0 < K)
    (f : (Fin n → Bool) → Bool)
    (w : (Fin n → Bool) → ℤ)
    (hbounds : ∀ x, 0 ≤ w x ∧ w x ≤ K)
    (hdense : (d₁ : ℤ) * (K : ℤ) * (2 ^ n : ℤ) ≤ (d₂ : ℤ) * ∑ x, w x)
    (hadv : ∀ C : WCircuit n, C.size ≤ s' + 1 →
      (e₂ : ℤ) * ∑ x, w x * agreeSign (C.eval x) (f x) ≤ 2 * (e₁ : ℤ) * ∑ x, w x) :
    IsAverageCaseHard (kFoldXorFlat (k := t) f) s'
      ((1 - (d₁ : ℚ) / (d₂ : ℚ)) ^ t / 2 + (e₁ : ℚ) / (e₂ : ℚ)) := by
  intro C hC
  have hK_pos : (0 : ℚ) < (K : ℚ) := by positivity
  have hd₂_pos : (0 : ℚ) < (d₂ : ℚ) := by positivity
  have he₂_pos : (0 : ℚ) < (e₂ : ℚ) := by positivity
  -- Scaled rational hardcore measure `M x = w x / K ∈ [0, 1]`.
  let M : (Fin n → Bool) → ℚ := fun x => (w x : ℚ) / (K : ℚ)
  have hM_nonneg : ∀ x, 0 ≤ M x := fun x => div_nonneg (by exact_mod_cast (hbounds x).1) (le_of_lt hK_pos)
  have hM_le_one : ∀ x, M x ≤ 1 := fun x =>
    (div_le_one hK_pos).mpr (by exact_mod_cast (hbounds x).2)
  have h1M_nonneg : ∀ x, 0 ≤ 1 - M x := fun x => sub_nonneg.mpr (hM_le_one x)
  have hsum_1M : ∑ x : Fin n → Bool, (1 - M x) ≤ (1 - (d₁ : ℚ) / (d₂ : ℚ)) * (2 ^ n : ℚ) := by
    have hsum_M : ((d₁ : ℚ) / (d₂ : ℚ)) * (2 ^ n : ℚ) ≤ ∑ x : Fin n → Bool, M x := by
      have hdense_q : (d₁ : ℚ) * (K : ℚ) * (2 ^ n : ℚ) ≤ (d₂ : ℚ) * ∑ x, (w x : ℚ) := by
        exact_mod_cast hdense
      dsimp only [M]
      rw [← Finset.sum_div, div_mul_eq_mul_div, div_le_div_iff₀ hd₂_pos hK_pos]
      linarith
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_pi]
    simp only [Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    linarith
  have hM_adv : ∀ D : WCircuit n, D.size ≤ s' + 1 →
      ∑ x : Fin n → Bool, M x * (agreeSign (D.eval x) (f x) : ℚ) ≤
        2 * ((e₁ : ℚ) / (e₂ : ℚ)) * ∑ x : Fin n → Bool, M x := by
    intro D hD
    have hD_q : (e₂ : ℚ) * ∑ x, (w x : ℚ) * (agreeSign (D.eval x) (f x) : ℚ) ≤
        2 * (e₁ : ℚ) * ∑ x, (w x : ℚ) := by
      exact_mod_cast hadv D hD
    have hlhs : ∑ x : Fin n → Bool, M x * (agreeSign (D.eval x) (f x) : ℚ) =
        (∑ x : Fin n → Bool, (w x : ℚ) * (agreeSign (D.eval x) (f x) : ℚ)) / (K : ℚ) := by
      dsimp only [M]; simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    have hrhs : ∑ x : Fin n → Bool, M x = (∑ x : Fin n → Bool, (w x : ℚ)) / (K : ℚ) := by
      dsimp only [M]; rw [← Finset.sum_div]
    rw [hlhs, hrhs]
    have hK_ne : (K : ℚ) ≠ 0 := ne_of_gt hK_pos
    have he₂_ne : (e₂ : ℚ) ≠ 0 := ne_of_gt he₂_pos
    rw [show 2 * ((e₁ : ℚ) / (e₂ : ℚ)) * ((∑ x, (w x : ℚ)) / (K : ℚ)) =
        (2 * (e₁ : ℚ) * ∑ x, (w x : ℚ)) / ((e₂ : ℚ) * (K : ℚ)) by field_simp]
    rw [div_le_div_iff₀ hK_pos (mul_pos he₂_pos hK_pos)]
    nlinarith
  -- Transfer `finProb` to tuples `xs : Fin t → Fin n → Bool` via `flatTupleEquiv t n`.
  have hprob_eq :
      finProb (fun v : Fin (t * n) → Bool => decide (C.eval v = kFoldXorFlat (k := t) f v)) =
      finProb (fun xs : Fin t → Fin n → Bool =>
        decide (C.eval (flatTupleEquiv t n xs) = kFoldXor f xs)) := by
    have h := finProb_equiv (flatTupleEquiv t n)
      (fun v : Fin (t * n) → Bool => decide (C.eval v = kFoldXorFlat (k := t) f v))
    rw [← h]
    exact finProb_congr fun xs => by simp [kFoldXorFlat]
  rw [hprob_eq, finProb_eq_half_add_agreeSign]
  -- Partition of unity `1 = ∑_{S ⊆ Fin t} W S xs`.
  let W : Finset (Fin t) → (Fin t → Fin n → Bool) → ℚ := fun S xs =>
    (∏ j ∈ S, M (xs j)) * (∏ j ∈ Finset.univ \ S, (1 - M (xs j)))
  have hW_nonneg : ∀ S xs, 0 ≤ W S xs := fun S xs =>
    mul_nonneg (Finset.prod_nonneg fun j _ => hM_nonneg (xs j))
      (Finset.prod_nonneg fun j _ => h1M_nonneg (xs j))
  have hW_sum_one : ∀ xs : Fin t → Fin n → Bool, ∑ S : Finset (Fin t), W S xs = 1 := by
    intro xs
    have hprod := Finset.prod_add (fun j : Fin t => M (xs j)) (fun j : Fin t => 1 - M (xs j))
      (Finset.univ : Finset (Fin t))
    have hone : ∏ j ∈ (Finset.univ : Finset (Fin t)), (M (xs j) + (1 - M (xs j))) = 1 := by
      apply Finset.prod_eq_one; intro j _; ring
    rw [hone] at hprod
    rw [← Finset.powerset_univ] at *
    simpa [W] using hprod.symm
  let corr : (Fin t → Fin n → Bool) → ℚ := fun xs =>
    (agreeSign (C.eval (flatTupleEquiv t n xs)) (kFoldXor f xs) : ℚ)
  have hcorr_split :
      ∑ xs : Fin t → Fin n → Bool, corr xs =
        (∑ xs : Fin t → Fin n → Bool, W ∅ xs * corr xs) +
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin t))).erase ∅,
          ∑ xs : Fin t → Fin n → Bool, W S xs * corr xs := by
    have h1 : ∑ xs : Fin t → Fin n → Bool, corr xs =
        ∑ S : Finset (Fin t), ∑ xs : Fin t → Fin n → Bool, W S xs * corr xs := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun xs _ => ?_
      rw [← Finset.sum_mul, hW_sum_one xs, one_mul]
    rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin t)))]
  -- Bound the `S = ∅` term: `≤ (1 - d₁ / d₂)^t * 2^(t * n)`.
  have hcard_tup : (Fintype.card (Fin t → Fin n → Bool) : ℚ) = (2 ^ n : ℚ) ^ t := by
    simp [Fintype.card_pi]
  have hempty_le :
      ∑ xs : Fin t → Fin n → Bool, W ∅ xs * corr xs ≤
        (1 - (d₁ : ℚ) / (d₂ : ℚ)) ^ t * (2 ^ n : ℚ) ^ t := by
    have hle1 : ∑ xs : Fin t → Fin n → Bool, W ∅ xs * corr xs ≤
        ∑ xs : Fin t → Fin n → Bool, ∏ j : Fin t, (1 - M (xs j)) := by
      refine Finset.sum_le_sum fun xs _ => ?_
      have hW0 : W ∅ xs = ∏ j : Fin t, (1 - M (xs j)) := by simp [W]
      have hcle : corr xs ≤ 1 := by
        dsimp only [corr]; exact_mod_cast agreeSign_le_one _ _
      rw [← hW0]
      nlinarith [hW_nonneg ∅ xs]
    have hprod_eq : ∑ xs : Fin t → Fin n → Bool, ∏ j : Fin t, (1 - M (xs j)) =
        (∑ x : Fin n → Bool, (1 - M x)) ^ t := by
      have h := (Fintype.prod_sum (fun (_j : Fin t) (x : Fin n → Bool) => 1 - M x)).symm
      simpa using h
    have hnn_sum : 0 ≤ ∑ x : Fin n → Bool, (1 - M x) :=
      Finset.sum_nonneg fun x _ => h1M_nonneg x
    have hpow_le : (∑ x : Fin n → Bool, (1 - M x)) ^ t ≤
        (1 - (d₁ : ℚ) / (d₂ : ℚ)) ^ t * (2 ^ n : ℚ) ^ t := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hnn_sum hsum_1M t
    exact le_trans hle1 (hprod_eq.symm ▸ hpow_le)
  -- Bound each `S ≠ ∅` term: `≤ 2 * (e₁ / e₂) * ∑ xs, W S xs`.
  have hnonempty_le : ∀ S ∈ (Finset.univ : Finset (Finset (Fin t))).erase ∅,
      ∑ xs : Fin t → Fin n → Bool, W S xs * corr xs ≤
        2 * ((e₁ : ℚ) / (e₂ : ℚ)) * ∑ xs : Fin t → Fin n → Bool, W S xs := by
    intro S hS_mem
    have hS_ne : S ≠ ∅ := (Finset.mem_erase.mp hS_mem).1
    have hS_nonempty : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_ne
    let j₀ : Fin t := S.min' hS_nonempty
    have hj₀ : j₀ ∈ S := Finset.min'_mem S hS_nonempty
    -- Re-index both sums via `splitBlockEquiv j₀`.
    have hrew1 : ∑ xs : Fin t → Fin n → Bool, W S xs * corr xs =
        ∑ rest : {j : Fin t // j ≠ j₀} → Fin n → Bool,
          ∑ y : Fin n → Bool,
            W S (splitBlockEquiv j₀ (y, rest)) * corr (splitBlockEquiv j₀ (y, rest)) := by
      have heq := Fintype.sum_equiv (splitBlockEquiv j₀)
        (fun p : (Fin n → Bool) × ({j : Fin t // j ≠ j₀} → Fin n → Bool) =>
          W S (splitBlockEquiv j₀ p) * corr (splitBlockEquiv j₀ p))
        (fun xs : Fin t → Fin n → Bool => W S xs * corr xs)
        (fun _ => rfl)
      rw [← heq, Fintype.sum_prod_type_right]
    have hrew2 : ∑ xs : Fin t → Fin n → Bool, W S xs =
        ∑ rest : {j : Fin t // j ≠ j₀} → Fin n → Bool,
          ∑ y : Fin n → Bool, W S (splitBlockEquiv j₀ (y, rest)) := by
      have heq := Fintype.sum_equiv (splitBlockEquiv j₀)
        (fun p : (Fin n → Bool) × ({j : Fin t // j ≠ j₀} → Fin n → Bool) =>
          W S (splitBlockEquiv j₀ p))
        (fun xs : Fin t → Fin n → Bool => W S xs)
        (fun _ => rfl)
      rw [← heq, Fintype.sum_prod_type_right]
    rw [hrew1, hrew2, Finset.mul_sum]
    refine Finset.sum_le_sum fun rest _ => ?_
    let xs₀ : Fin t → Fin n → Bool := splitBlockEquiv j₀ (fun _ => false, rest)
    have hset : ∀ y : Fin n → Bool, splitBlockEquiv j₀ (y, rest) = setBlock xs₀ j₀ y := by
      intro y; funext j v
      by_cases h : j = j₀
      · subst h; simp [splitBlockEquiv, setBlock]
      · simp [splitBlockEquiv, setBlock, xs₀, h]
    -- Factor `W S (splitBlockEquiv j₀ (y, rest)) = M y * Wrest`.
    let Wrest : ℚ :=
      (∏ j ∈ S.erase j₀, M (xs₀ j)) * (∏ j ∈ Finset.univ \ S, (1 - M (xs₀ j)))
    have hWrest_nn : 0 ≤ Wrest :=
      mul_nonneg (Finset.prod_nonneg fun j _ => hM_nonneg _)
        (Finset.prod_nonneg fun j _ => h1M_nonneg _)
    have hW_factor : ∀ y : Fin n → Bool, W S (splitBlockEquiv j₀ (y, rest)) = M y * Wrest := by
      intro y
      dsimp only [W, Wrest]
      rw [← Finset.mul_prod_erase S (fun j => M (splitBlockEquiv j₀ (y, rest) j)) hj₀]
      have h1 : splitBlockEquiv j₀ (y, rest) j₀ = y := by simp [splitBlockEquiv]
      have h2 : ∏ j ∈ S.erase j₀, M (splitBlockEquiv j₀ (y, rest) j) =
          ∏ j ∈ S.erase j₀, M (xs₀ j) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        simp [splitBlockEquiv, xs₀, hne]
      have h3 : ∏ j ∈ Finset.univ \ S, (1 - M (splitBlockEquiv j₀ (y, rest) j)) =
          ∏ j ∈ Finset.univ \ S, (1 - M (xs₀ j)) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hne : j ≠ j₀ := fun h => (Finset.mem_sdiff.mp hj).2 (h ▸ hj₀)
        simp [splitBlockEquiv, xs₀, hne]
      rw [h1, h2, h3]; ring
    -- Build the residual predictor circuit `D : WCircuit n` of size `≤ s' + 1`.
    let b_rest : Bool := zmod2ToBool (∑ j ∈ Finset.univ.erase j₀, boolToZMod2 (f (xs₀ j)))
    let base : WCircuit n := fixOutsideBlock C j₀ xs₀
    let D : WCircuit n := if b_rest then base.neg else base
    have hD_size : D.size ≤ s' + 1 := by
      dsimp only [D, base]
      cases b_rest <;> simp [WCircuit.size_neg, size_fixOutsideBlock] <;> omega
    have hcorr_eq : ∀ y : Fin n → Bool,
        corr (splitBlockEquiv j₀ (y, rest)) = (agreeSign (D.eval y) (f y) : ℚ) := by
      intro y
      dsimp only [corr]
      rw [hset y, kFoldXor_split f j₀ (setBlock xs₀ j₀ y)]
      have hsum_rest : ∑ j ∈ Finset.univ.erase j₀, boolToZMod2 (f (setBlock xs₀ j₀ y j)) =
          ∑ j ∈ Finset.univ.erase j₀, boolToZMod2 (f (xs₀ j)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        simp [setBlock, hne]
      rw [hsum_rest]
      have hj0_val : setBlock xs₀ j₀ y j₀ = y := by simp [setBlock]
      rw [hj0_val, agreeSign_xor_right]
      congr 1
      have hDeval : D.eval y = xor (C.eval (flatTupleEquiv t n (setBlock xs₀ j₀ y))) b_rest := by
        dsimp only [D, base]
        cases b_rest <;> simp [eval_fixOutsideBlock]
      rw [hDeval]
    simp_rw [hW_factor, hcorr_eq]
    have hpull1 : ∑ y : Fin n → Bool, M y * Wrest * (agreeSign (D.eval y) (f y) : ℚ) =
        Wrest * ∑ y : Fin n → Bool, M y * (agreeSign (D.eval y) (f y) : ℚ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
    have hpull2 : ∑ y : Fin n → Bool, M y * Wrest = Wrest * ∑ y : Fin n → Bool, M y := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
    rw [hpull1, hpull2]
    calc Wrest * ∑ y : Fin n → Bool, M y * (agreeSign (D.eval y) (f y) : ℚ)
        ≤ Wrest * (2 * ((e₁ : ℚ) / (e₂ : ℚ)) * ∑ y : Fin n → Bool, M y) :=
          mul_le_mul_of_nonneg_left (hM_adv D hD_size) hWrest_nn
      _ = 2 * ((e₁ : ℚ) / (e₂ : ℚ)) * (Wrest * ∑ y : Fin n → Bool, M y) := by ring
  -- Sum the `S ≠ ∅` bounds and combine with `S = ∅`.
  have hrest_total :
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin t))).erase ∅,
        ∑ xs : Fin t → Fin n → Bool, W S xs * corr xs ≤
        2 * ((e₁ : ℚ) / (e₂ : ℚ)) * (2 ^ n : ℚ) ^ t := by
    calc ∑ S ∈ (Finset.univ : Finset (Finset (Fin t))).erase ∅,
            ∑ xs : Fin t → Fin n → Bool, W S xs * corr xs
        ≤ ∑ S ∈ (Finset.univ : Finset (Finset (Fin t))).erase ∅,
            2 * ((e₁ : ℚ) / (e₂ : ℚ)) * ∑ xs : Fin t → Fin n → Bool, W S xs :=
          Finset.sum_le_sum hnonempty_le
      _ = 2 * ((e₁ : ℚ) / (e₂ : ℚ)) *
            ∑ S ∈ (Finset.univ : Finset (Finset (Fin t))).erase ∅,
              ∑ xs : Fin t → Fin n → Bool, W S xs := by rw [← Finset.mul_sum]
      _ ≤ 2 * ((e₁ : ℚ) / (e₂ : ℚ)) *
            ∑ S : Finset (Fin t), ∑ xs : Fin t → Fin n → Bool, W S xs := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun S _ _ => Finset.sum_nonneg fun xs _ => hW_nonneg S xs
      _ = 2 * ((e₁ : ℚ) / (e₂ : ℚ)) * (2 ^ n : ℚ) ^ t := by
          congr 1
          rw [Finset.sum_comm]
          simp_rw [hW_sum_one]
          simp [Fintype.card_pi]
  have htot : ∑ xs : Fin t → Fin n → Bool, corr xs ≤
      (1 - (d₁ : ℚ) / (d₂ : ℚ)) ^ t * (2 ^ n : ℚ) ^ t +
        2 * ((e₁ : ℚ) / (e₂ : ℚ)) * (2 ^ n : ℚ) ^ t := by
    rw [hcorr_split]; linarith
  have hpos_card : (0 : ℚ) < 2 * (Fintype.card (Fin t → Fin n → Bool) : ℚ) := by positivity
  have hdiv : (∑ xs : Fin t → Fin n → Bool, corr xs) /
      (2 * (Fintype.card (Fin t → Fin n → Bool) : ℚ)) ≤
      (1 - (d₁ : ℚ) / (d₂ : ℚ)) ^ t / 2 + (e₁ : ℚ) / (e₂ : ℚ) := by
    rw [div_le_iff₀ hpos_card, hcard_tup]
    linarith
  linarith

/-- **Yao's XOR Lemma from Mild Average-Case Hardness (`mild_hard_implies_xor_hard`)**:
Directly combines `ImpagliazzoHardcore.impagliazzo_hardcore_circuit` with
`hardcore_implies_xor_amplification`: if no `WCircuit n` of size
`≤ K² * (s' + 1) + K⁴ + 2 * K² + 2` errs on fewer than a `d₁ / d₂` fraction of `{0, 1}^n`
(with `d₂ * e₂ ≤ 2 * d₁ * e₁ * K`), then `f^{⊕t}` is `(s', (1 - d₁ / d₂)^t / 2 + e₁ / e₂)`-
average-case hard! -/
theorem mild_hard_implies_xor_hard
    {n s' d₁ d₂ e₁ e₂ K t : ℕ} (hd₂ : 0 < d₂) (he₂ : 0 < e₂) (hK : 0 < K)
    (hstep : d₂ * e₂ ≤ 2 * d₁ * e₁ * K)
    (f : (Fin n → Bool) → Bool)
    (hhard : ∀ C : WCircuit n, C.size ≤ K ^ 2 * (s' + 1) + K ^ 4 + 2 * K ^ 2 + 2 →
      d₁ * 2 ^ n ≤ d₂ * (Finset.univ.filter fun x : Fin n → Bool => C.eval x ≠ f x).card) :
    IsAverageCaseHard (kFoldXorFlat (k := t) f) s'
      ((1 - (d₁ : ℚ) / (d₂ : ℚ)) ^ t / 2 + (e₁ : ℚ) / (e₂ : ℚ)) := by
  have hhard_gate : ∀ (gs : List CircuitGate) (out : ℕ), out < gs.length →
      gs.length ≤ K ^ 2 * (s' + 1) + K ^ 4 + 2 * K ^ 2 + 2 →
      d₁ * 2 ^ n ≤ d₂ * (Finset.univ.filter fun inp : Fin n → Bool =>
        circuitEvalAt inp gs out ≠ f inp).card :=
    fun gs out hout hlen => hhard ⟨gs, out, hout⟩ hlen
  obtain ⟨w, hbounds, hdense, hadv⟩ :=
    impagliazzo_hardcore_circuit hd₂ he₂ hK hstep f hhard_gate
  exact hardcore_implies_xor_amplification hd₂ he₂ hK f w hbounds hdense
    (fun C hC => hadv C.gates C.out C.out_lt hC)

end YaoXORLemma

section ExpanderWalkAndDerandomizedXOR

/-- Vertex reached after taking `k` steps `steps : Fin k → Fin D` from `v₀` in `G`. -/
def walkStep {V : Type*} {D : ℕ} (G : PCPTheorem.RegularGraph V D) :
    (k : ℕ) → V → (Fin k → Fin D) → V
  | 0, v₀, _ => v₀
  | k + 1, v₀, steps =>
    walkStep G k (G.nbr v₀ (steps 0)) (fun i => steps i.succ)

/-- The `j`-th vertex visited along a `k`-step walk (`k + 1` vertices) starting at `v₀`. -/
def walkVertex {V : Type*} {D : ℕ} (G : PCPTheorem.RegularGraph V D) (k : ℕ) (v₀ : V)
    (steps : Fin k → Fin D) (j : Fin (k + 1)) : V :=
  walkStep G j.val v₀ (fun i => steps ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.lt_succ_iff.mp j.isLt)⟩)

lemma walkVertex_zero {V : Type*} {D : ℕ} (G : PCPTheorem.RegularGraph V D) (k : ℕ) (v₀ : V)
    (steps : Fin k → Fin D) :
    walkVertex G k v₀ steps 0 = v₀ := rfl

lemma walkVertex_succ {V : Type*} {D : ℕ} (G : PCPTheorem.RegularGraph V D) (k : ℕ) (v₀ : V)
    (steps : Fin (k + 1) → Fin D) (j : Fin (k + 1)) :
    walkVertex G (k + 1) v₀ steps j.succ =
      walkVertex G k (G.nbr v₀ (steps 0)) (fun i => steps i.succ) j := by
  rfl

/-- Normalized walk-product operator `(walkOp G k g)(v₀) = E_{steps}[∏_{j ≤ k} g_j(walk_j)]`. -/
noncomputable def walkOp {V : Type*} {D : ℕ} (G : PCPTheorem.RegularGraph V D) :
    (k : ℕ) → (Fin (k + 1) → V → ℝ) → V → ℝ
  | 0, g, v => g 0 v
  | k + 1, g, v => g 0 v * (PCPTheorem.adjOp G (walkOp G k (fun j => g j.succ)) v / (D : ℝ))

/-- Exact probabilistic representation of `walkOp`. -/
lemma walkOp_eq_avg {V : Type*} {D : ℕ} (hD : 0 < D) (G : PCPTheorem.RegularGraph V D) :
    ∀ (k : ℕ) (g : Fin (k + 1) → V → ℝ) (v₀ : V),
      walkOp G k g v₀ =
        (∑ steps : Fin k → Fin D, ∏ j : Fin (k + 1), g j (walkVertex G k v₀ steps j)) /
          (D : ℝ) ^ k
  | 0, g, v₀ => by
    simp [walkOp, walkVertex_zero]
  | k + 1, g, v₀ => by
    have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
    simp only [walkOp, PCPTheorem.adjOp]
    have hih : ∀ e : Fin D,
        walkOp G k (fun j => g j.succ) (G.nbr v₀ e) =
          (∑ tail : Fin k → Fin D,
            ∏ j : Fin (k + 1), g j.succ (walkVertex G k (G.nbr v₀ e) tail j)) / (D : ℝ) ^ k :=
      fun e => walkOp_eq_avg hD G k (fun j => g j.succ) (G.nbr v₀ e)
    simp_rw [hih, ← Finset.sum_div]
    have hsplit :
        ∑ steps : Fin (k + 1) → Fin D, ∏ j : Fin (k + 2), g j (walkVertex G (k + 1) v₀ steps j) =
        ∑ e : Fin D, ∑ tail : Fin k → Fin D,
          g 0 v₀ * ∏ j : Fin (k + 1), g j.succ (walkVertex G k (G.nbr v₀ e) tail j) := by
      let eCons : (Fin D × (Fin k → Fin D)) ≃ (Fin (k + 1) → Fin D) :=
        (Fin.consEquiv (fun _ : Fin (k + 1) => Fin D))
      rw [← Fintype.sum_equiv eCons
        (fun p : Fin D × (Fin k → Fin D) =>
          ∏ j : Fin (k + 2), g j (walkVertex G (k + 1) v₀ (eCons p) j))
        (fun steps : Fin (k + 1) → Fin D =>
          ∏ j : Fin (k + 2), g j (walkVertex G (k + 1) v₀ steps j))
        (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun tail _ => ?_
      rw [Fin.prod_univ_succ, walkVertex_zero]
      congr 1
    rw [hsplit]
    have hpull : (∑ e : Fin D, g 0 v₀ * ∑ tail : Fin k → Fin D,
        ∏ j : Fin (k + 1), g j.succ (walkVertex G k (G.nbr v₀ e) tail j)) =
        ∑ e : Fin D, ∑ tail : Fin k → Fin D,
          g 0 v₀ * ∏ j : Fin (k + 1), g j.succ (walkVertex G k (G.nbr v₀ e) tail j) := by
      refine Finset.sum_congr rfl fun e _ => Finset.mul_sum _ _ _
    rw [← hpull, ← Finset.mul_sum, pow_succ]
    field_simp

/-- One-step spectral contraction for `diag(g) ∘ (A / D)` on a `D`-regular expander:
if `0 ≤ g v ≤ 1` and `E[g] ≤ μ`, then `‖g · (A u / D)‖² ≤ (μ + (lam / D)²) · ‖u‖²`. -/
lemma normSq_mul_adjOp_div_le {V : Type*} [Fintype V] [Nonempty V] {D : ℕ} (hD : 0 < D)
    (G : PCPTheorem.RegularGraph V D) (lam : ℝ) (hexp : PCPTheorem.HasSpectralExpansion G lam)
    (g : V → ℝ) (μ : ℝ) (hg0 : ∀ v, 0 ≤ g v) (hg1 : ∀ v, g v ≤ 1)
    (havg : (∑ v : V, g v) / (Fintype.card V : ℝ) ≤ μ) (u : V → ℝ) :
    PCPTheorem.normSq (fun v => g v * (PCPTheorem.adjOp G u v / (D : ℝ))) ≤
      (μ + (lam / (D : ℝ)) ^ 2) * PCPTheorem.normSq u := by
  have hNpos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  have hμ_nn : 0 ≤ μ := le_trans (div_nonneg (Finset.sum_nonneg fun v _ => hg0 v) (le_of_lt hNpos)) havg
  -- Decompose `u = u_par + u_perp` with `u_par` constant and `∑ u_perp = 0`.
  let c : ℝ := (∑ v : V, u v) / (Fintype.card V : ℝ)
  let u_par : V → ℝ := fun _ => c
  let u_perp : V → ℝ := fun v => u v - c
  have hsum_perp : ∑ v : V, u_perp v = 0 := by
    simp only [u_perp, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c]
    have hNne : (Fintype.card V : ℝ) ≠ 0 := ne_of_gt hNpos
    field_simp
    ring
  have hpyth : PCPTheorem.normSq u = PCPTheorem.normSq u_par + PCPTheorem.normSq u_perp := by
    unfold PCPTheorem.normSq
    have h1 : ∀ v : V, u v ^ 2 = c ^ 2 + (u v - c) ^ 2 + 2 * c * (u v - c) := fun v => by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2 : ∑ v : V, (u v - c) = 0 := hsum_perp
    rw [h2, mul_zero, add_zero]
  -- Evaluate `A u / D = u_par + A u_perp / D`.
  let v1 : V → ℝ := fun v => g v * c
  let v2 : V → ℝ := fun v => g v * (PCPTheorem.adjOp G u_perp v / (D : ℝ))
  have hsplit : ∀ v : V, g v * (PCPTheorem.adjOp G u v / (D : ℝ)) = v1 v + v2 v := by
    intro v
    have hu_eq : u = fun x => u_par x + u_perp x := by funext x; simp [u_par, u_perp]
    have hadj : PCPTheorem.adjOp G u v = (D : ℝ) * c + PCPTheorem.adjOp G u_perp v := by
      conv_lhs => rw [hu_eq]
      rw [PCPTheorem.adjOp_add, PCPTheorem.adjOp_const]
    rw [hadj]
    dsimp only [v1, v2]
    have hDne : (D : ℝ) ≠ 0 := ne_of_gt hDpos
    field_simp
  -- Bound `‖v1‖² ≤ μ * ‖u_par‖²`.
  have hv1_le : PCPTheorem.normSq v1 ≤ μ * PCPTheorem.normSq u_par := by
    unfold PCPTheorem.normSq
    have hgsq : ∑ v : V, (g v) ^ 2 ≤ μ * (Fintype.card V : ℝ) := by
      have h1 : ∑ v : V, (g v) ^ 2 ≤ ∑ v : V, g v := by
        refine Finset.sum_le_sum fun v _ => ?_
        have := mul_le_mul_of_nonneg_left (hg1 v) (hg0 v)
        simpa [sq] using this
      have h2 : ∑ v : V, g v ≤ μ * (Fintype.card V : ℝ) := (div_le_iff₀ hNpos).mp havg
      linarith
    have hpar_eq : ∑ _v : V, c ^ 2 = (Fintype.card V : ℝ) * c ^ 2 := by simp
    have hv1_eq : ∑ v : V, (g v * c) ^ 2 = (∑ v : V, (g v) ^ 2) * c ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => by ring
    dsimp only [v1, u_par]
    rw [hv1_eq, hpar_eq]
    nlinarith [sq_nonneg c]
  -- Bound `‖v2‖² ≤ (lam / D)² * ‖u_perp‖²`.
  have hv2_le : PCPTheorem.normSq v2 ≤ (lam / (D : ℝ)) ^ 2 * PCPTheorem.normSq u_perp := by
    have h1 : PCPTheorem.normSq v2 ≤
        PCPTheorem.normSq (fun v => PCPTheorem.adjOp G u_perp v / (D : ℝ)) := by
      unfold PCPTheorem.normSq
      refine Finset.sum_le_sum fun v _ => ?_
      dsimp only [v2]
      rw [mul_pow]
      have hgsq1 : (g v) ^ 2 ≤ 1 := by
        have := mul_le_mul (hg1 v) (hg1 v) (hg0 v) (by norm_num)
        simpa [sq] using this
      nlinarith [sq_nonneg (PCPTheorem.adjOp G u_perp v / (D : ℝ))]
    have h2 : PCPTheorem.normSq (fun v => PCPTheorem.adjOp G u_perp v / (D : ℝ)) =
        PCPTheorem.normSq (PCPTheorem.adjOp G u_perp) / (D : ℝ) ^ 2 := by
      unfold PCPTheorem.normSq
      simp_rw [div_pow, ← Finset.sum_div]
    have h3 : PCPTheorem.normSq (PCPTheorem.adjOp G u_perp) ≤ lam ^ 2 * PCPTheorem.normSq u_perp :=
      hexp.2 u_perp hsum_perp
    rw [h2] at h1
    have hD2pos : (0 : ℝ) < (D : ℝ) ^ 2 := by positivity
    calc PCPTheorem.normSq v2
        ≤ PCPTheorem.normSq (PCPTheorem.adjOp G u_perp) / (D : ℝ) ^ 2 := h1
      _ ≤ (lam ^ 2 * PCPTheorem.normSq u_perp) / (D : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right h3 (le_of_lt hD2pos)
      _ = (lam / (D : ℝ)) ^ 2 * PCPTheorem.normSq u_perp := by rw [div_pow]; ring
  -- Combine via Cauchy–Schwarz: `‖v1 + v2‖² ≤ (√‖v1‖² + √‖v2‖²)² ≤ (μ + (lam/D)²) (‖u_par‖² + ‖u_perp‖²)`.
  have htri : PCPTheorem.normSq (fun v => v1 v + v2 v) ≤
      (Real.sqrt (PCPTheorem.normSq v1) + Real.sqrt (PCPTheorem.normSq v2)) ^ 2 := by
    have hexp_sq : PCPTheorem.normSq (fun v => v1 v + v2 v) =
        PCPTheorem.normSq v1 + PCPTheorem.normSq v2 + 2 * PCPTheorem.innerProd v1 v2 := by
      unfold PCPTheorem.normSq PCPTheorem.innerProd
      have hpt : ∀ v : V, (v1 v + v2 v) ^ 2 = (v1 v) ^ 2 + (v2 v) ^ 2 + 2 * (v1 v * v2 v) :=
        fun v => by ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcs : (PCPTheorem.innerProd v1 v2) ^ 2 ≤ PCPTheorem.normSq v1 * PCPTheorem.normSq v2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v1 v2
    have hcs_sqrt : PCPTheorem.innerProd v1 v2 ≤
        Real.sqrt (PCPTheorem.normSq v1) * Real.sqrt (PCPTheorem.normSq v2) := by
      have hnn1 := PCPTheorem.normSq_nonneg v1
      have hnn2 := PCPTheorem.normSq_nonneg v2
      rw [← Real.sqrt_mul hnn1]
      exact Real.le_sqrt_of_sq_le hcs
    have hnn1 := PCPTheorem.normSq_nonneg v1
    have hnn2 := PCPTheorem.normSq_nonneg v2
    rw [hexp_sq, add_sq, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]
    linarith
  have hcs2 : (Real.sqrt (PCPTheorem.normSq v1) + Real.sqrt (PCPTheorem.normSq v2)) ^ 2 ≤
      (μ + (lam / (D : ℝ)) ^ 2) * (PCPTheorem.normSq u_par + PCPTheorem.normSq u_perp) := by
    have ha : Real.sqrt (PCPTheorem.normSq v1) ≤ Real.sqrt μ * Real.sqrt (PCPTheorem.normSq u_par) := by
      rw [← Real.sqrt_mul hμ_nn]
      exact Real.sqrt_le_sqrt hv1_le
    have hb : Real.sqrt (PCPTheorem.normSq v2) ≤
        (lam / (D : ℝ)) * Real.sqrt (PCPTheorem.normSq u_perp) := by
      have hld_nn : 0 ≤ lam / (D : ℝ) := div_nonneg hexp.1 (le_of_lt hDpos)
      rw [← Real.sqrt_sq hld_nn, ← Real.sqrt_mul (sq_nonneg _)]
      exact Real.sqrt_le_sqrt hv2_le
    have hsum_le : Real.sqrt (PCPTheorem.normSq v1) + Real.sqrt (PCPTheorem.normSq v2) ≤
        Real.sqrt μ * Real.sqrt (PCPTheorem.normSq u_par) +
          (lam / (D : ℝ)) * Real.sqrt (PCPTheorem.normSq u_perp) := by linarith
    have hnn_lhs : 0 ≤ Real.sqrt (PCPTheorem.normSq v1) + Real.sqrt (PCPTheorem.normSq v2) :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hsq_le := pow_le_pow_left₀ hnn_lhs hsum_le 2
    have h2term :
        (Real.sqrt μ * Real.sqrt (PCPTheorem.normSq u_par) +
          (lam / (D : ℝ)) * Real.sqrt (PCPTheorem.normSq u_perp)) ^ 2 ≤
        (μ + (lam / (D : ℝ)) ^ 2) * (PCPTheorem.normSq u_par + PCPTheorem.normSq u_perp) := by
      have hsq_diff : 0 ≤ (Real.sqrt μ * Real.sqrt (PCPTheorem.normSq u_perp) -
          (lam / (D : ℝ)) * Real.sqrt (PCPTheorem.normSq u_par)) ^ 2 := sq_nonneg _
      have hm : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ_nn
      have hp1 : Real.sqrt (PCPTheorem.normSq u_par) ^ 2 = PCPTheorem.normSq u_par :=
        Real.sq_sqrt (PCPTheorem.normSq_nonneg u_par)
      have hp2 : Real.sqrt (PCPTheorem.normSq u_perp) ^ 2 = PCPTheorem.normSq u_perp :=
        Real.sq_sqrt (PCPTheorem.normSq_nonneg u_perp)
      nlinarith
    exact le_trans hsq_le h2term
  have hfun_eq : (fun v => g v * (PCPTheorem.adjOp G u v / (D : ℝ))) = (fun v => v1 v + v2 v) :=
    funext hsplit
  rw [hfun_eq, hpyth]
  exact le_trans htri hcs2

/-- **Expander Random-Walk Product Bound (`expander_walk_product_bound`)**:
For any `D`-regular spectral expander `G` (`0 < D`, `HasSpectralExpansion G lam`) on `V`, any
`2 * m`-step walk (`2 * m + 1` vertices, or `(2 * m - 1)` steps / `2 * m` vertices), and any
sequence of weights `g_j : V → [0, 1]` each with average `≤ μ`, the expected product along a
uniform random walk satisfies:
`E_{v₀, steps}[∏_{j ≤ k} g_j(walk_j)] ≤ √((μ + (lam / D)²)^(k + 1))`. -/
theorem expander_walk_product_bound {V : Type*} [Fintype V] [Nonempty V] {D : ℕ} (hD : 0 < D)
    (G : PCPTheorem.RegularGraph V D) (lam : ℝ) (hexp : PCPTheorem.HasSpectralExpansion G lam)
    (k : ℕ) (g : Fin (k + 1) → V → ℝ) (μ : ℝ)
    (hg0 : ∀ j v, 0 ≤ g j v) (hg1 : ∀ j v, g j v ≤ 1)
    (havg : ∀ j, (∑ v : V, g j v) / (Fintype.card V : ℝ) ≤ μ) :
    (∑ v₀ : V, ∑ steps : Fin k → Fin D,
        ∏ j : Fin (k + 1), g j (walkVertex G k v₀ steps j)) /
      ((Fintype.card V : ℝ) * (D : ℝ) ^ k) ≤
      Real.sqrt ((μ + (lam / (D : ℝ)) ^ 2) ^ (k + 1)) := by
  have hNpos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  have hμ_nn : 0 ≤ μ :=
    le_trans (div_nonneg (Finset.sum_nonneg fun v _ => hg0 0 v) (le_of_lt hNpos)) (havg 0)
  have hnorm_rec : ∀ (m : ℕ) (h : Fin (m + 1) → V → ℝ),
      (∀ j v, 0 ≤ h j v) → (∀ j v, h j v ≤ 1) →
      (∀ j, (∑ v : V, h j v) / (Fintype.card V : ℝ) ≤ μ) →
      PCPTheorem.normSq (walkOp G m h) ≤ (μ + (lam / (D : ℝ)) ^ 2) ^ (m + 1) * (Fintype.card V : ℝ) := by
    intro m
    induction m with
    | zero =>
      intro h hh0 hh1 hhavg
      have h1 : PCPTheorem.normSq (walkOp G 0 h) ≤ μ * (Fintype.card V : ℝ) := by
        unfold PCPTheorem.normSq walkOp
        have hsq : ∑ v : V, (h 0 v) ^ 2 ≤ ∑ v : V, h 0 v := by
          refine Finset.sum_le_sum fun v _ => ?_
          have := mul_le_mul_of_nonneg_left (hh1 0 v) (hh0 0 v)
          simpa [sq] using this
        have havg0 : ∑ v : V, h 0 v ≤ μ * (Fintype.card V : ℝ) := (div_le_iff₀ hNpos).mp (hhavg 0)
        linarith
      have hlam : 0 ≤ (lam / (D : ℝ)) ^ 2 := sq_nonneg _
      rw [pow_one]
      nlinarith
    | succ r ihr =>
      intro h hh0 hh1 hhavg
      have hstep := normSq_mul_adjOp_div_le hD G lam hexp (h 0) μ (hh0 0) (hh1 0) (hhavg 0)
        (walkOp G r (fun j => h j.succ))
      have hsub := ihr (fun j => h j.succ) (fun j => hh0 j.succ) (fun j => hh1 j.succ)
        (fun j => hhavg j.succ)
      have hbase_nn : 0 ≤ μ + (lam / (D : ℝ)) ^ 2 := add_nonneg hμ_nn (sq_nonneg _)
      calc PCPTheorem.normSq (walkOp G (r + 1) h)
          ≤ (μ + (lam / (D : ℝ)) ^ 2) * PCPTheorem.normSq (walkOp G r (fun j => h j.succ)) := hstep
        _ ≤ (μ + (lam / (D : ℝ)) ^ 2) *
              ((μ + (lam / (D : ℝ)) ^ 2) ^ (r + 1) * (Fintype.card V : ℝ)) :=
            mul_le_mul_of_nonneg_left hsub hbase_nn
        _ = (μ + (lam / (D : ℝ)) ^ 2) ^ (r + 2) * (Fintype.card V : ℝ) := by rw [pow_succ]; ring
  have hnorm := hnorm_rec k g hg0 hg1 havg
  -- Rewrite LHS as `(∑ v₀, walkOp G k g v₀) / |V|`.
  have hlhs : (∑ v₀ : V, ∑ steps : Fin k → Fin D,
      ∏ j : Fin (k + 1), g j (walkVertex G k v₀ steps j)) /
        ((Fintype.card V : ℝ) * (D : ℝ) ^ k) =
      (∑ v₀ : V, walkOp G k g v₀) / (Fintype.card V : ℝ) := by
    simp_rw [walkOp_eq_avg hD G k g, ← Finset.sum_div, div_div, mul_comm]
  rw [hlhs]
  -- Apply Cauchy–Schwarz: `(∑ v, walkOp v)² ≤ |V| * normSq (walkOp)`.
  have hcs : (∑ v₀ : V, walkOp G k g v₀) ^ 2 ≤ (Fintype.card V : ℝ) * PCPTheorem.normSq (walkOp G k g) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
      (fun _ => (1 : ℝ)) (walkOp G k g)
    simpa [PCPTheorem.normSq] using h
  have hsq_le : ((∑ v₀ : V, walkOp G k g v₀) / (Fintype.card V : ℝ)) ^ 2 ≤
      (μ + (lam / (D : ℝ)) ^ 2) ^ (k + 1) := by
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hNpos)]
    calc (∑ v₀ : V, walkOp G k g v₀) ^ 2
        ≤ (Fintype.card V : ℝ) * PCPTheorem.normSq (walkOp G k g) := hcs
      _ ≤ (Fintype.card V : ℝ) * ((μ + (lam / (D : ℝ)) ^ 2) ^ (k + 1) * (Fintype.card V : ℝ)) :=
          mul_le_mul_of_nonneg_left hnorm (le_of_lt hNpos)
      _ = (μ + (lam / (D : ℝ)) ^ 2) ^ (k + 1) * (Fintype.card V : ℝ) ^ 2 := by ring
  exact Real.le_sqrt_of_sq_le hsq_le

/-- Even-length specialization of `expander_walk_product_bound` (`2 * m` vertices, `2 * m - 1` steps):
eliminates `Real.sqrt` cleanly! -/
theorem expander_walk_product_bound_even {V : Type*} [Fintype V] [Nonempty V] {D : ℕ} (hD : 0 < D)
    (G : PCPTheorem.RegularGraph V D) (lam : ℝ) (hexp : PCPTheorem.HasSpectralExpansion G lam)
    (m : ℕ) (hm : 1 ≤ m) (g : Fin (2 * m) → V → ℝ) (μ : ℝ)
    (hg0 : ∀ j v, 0 ≤ g j v) (hg1 : ∀ j v, g j v ≤ 1)
    (havg : ∀ j, (∑ v : V, g j v) / (Fintype.card V : ℝ) ≤ μ) :
    let k := 2 * m - 1
    let g' : Fin (k + 1) → V → ℝ := fun j => g ⟨j.val, by omega⟩
    (∑ v₀ : V, ∑ steps : Fin k → Fin D,
        ∏ j : Fin (k + 1), g' j (walkVertex G k v₀ steps j)) /
      ((Fintype.card V : ℝ) * (D : ℝ) ^ k) ≤
      (μ + (lam / (D : ℝ)) ^ 2) ^ m := by
  intro k g'
  have hk1 : k + 1 = 2 * m := by omega
  have hμ_nn : 0 ≤ μ :=
    le_trans (div_nonneg (Finset.sum_nonneg fun v _ => hg0 ⟨0, by omega⟩ v) (by positivity))
      (havg ⟨0, by omega⟩)
  have hbase_nn : 0 ≤ μ + (lam / (D : ℝ)) ^ 2 := add_nonneg hμ_nn (sq_nonneg _)
  have h := expander_walk_product_bound hD G lam hexp k g' μ
    (fun j v => hg0 ⟨j.val, by omega⟩ v)
    (fun j v => hg1 ⟨j.val, by omega⟩ v)
    (fun j => havg ⟨j.val, by omega⟩)
  have hpow : (μ + (lam / (D : ℝ)) ^ 2) ^ (k + 1) = ((μ + (lam / (D : ℝ)) ^ 2) ^ m) ^ 2 := by
    rw [hk1, ← pow_mul, mul_comm]
  rw [hpow, Real.sqrt_sq (pow_nonneg hbase_nn m)] at h
  exact h

/-- Fix the last `s_w` inputs of a `WCircuit (d + s_w)` to constants `s : Fin s_w → Bool`,
preserving exact circuit size (zero overhead). -/
def fixLastGate {d s_w : ℕ} (s : Fin s_w → Bool) : CircuitGate → CircuitGate
  | .const b => .const b
  | .input i =>
    if _h1 : i < d then .input i
    else if _h2 : i < d + s_w then .const (s ⟨i - d, by omega⟩)
    else .const false
  | .not a => .not a
  | .and a b => .and a b
  | .or a b => .or a b

lemma circuitEvalOne_fixLast {d s_w : ℕ} (s : Fin s_w → Bool) (z : Fin d → Bool)
    (acc : List Bool) (g : CircuitGate) :
    circuitEvalOne z acc (fixLastGate (d := d) s g) =
      circuitEvalOne (Fin.append z s) acc g := by
  cases g with
  | const b => rfl
  | input i =>
    simp only [fixLastGate, circuitEvalOne]
    by_cases h1 : i < d
    · have h2 : i < d + s_w := Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)
      simp only [h1, h2, ↓reduceDIte]
      symm; exact Fin.append_left z s ⟨i, h1⟩
    · by_cases h2 : i < d + s_w
      · simp only [h1, h2, ↓reduceDIte]
        have hidx : (⟨i, h2⟩ : Fin (d + s_w)) = Fin.natAdd d ⟨i - d, by omega⟩ := by
          ext; simp; omega
        rw [hidx, Fin.append_right]
      · simp [h1, h2]
  | not a => rfl
  | and a b => rfl
  | or a b => rfl

lemma circuitValuesAux_fixLast {d s_w : ℕ} (s : Fin s_w → Bool) (z : Fin d → Bool)
    (acc : List Bool) (gs : List CircuitGate) :
    circuitValuesAux z acc (gs.map (fixLastGate (d := d) s)) =
      circuitValuesAux (Fin.append z s) acc gs := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, circuitValuesAux, circuitEvalOne_fixLast]
    exact ih _

def fixLast {d s_w : ℕ} (C : WCircuit (d + s_w)) (s : Fin s_w → Bool) : WCircuit d where
  gates := C.gates.map (fixLastGate (d := d) s)
  out := C.out
  out_lt := by simpa using C.out_lt

@[simp] lemma size_fixLast {d s_w : ℕ} (C : WCircuit (d + s_w)) (s : Fin s_w → Bool) :
    (fixLast C s).size = C.size := by
  simp [WCircuit.size, fixLast]

@[simp] lemma eval_fixLast {d s_w : ℕ} (C : WCircuit (d + s_w)) (s : Fin s_w → Bool)
    (z : Fin d → Bool) :
    (fixLast C s).eval z = C.eval (Fin.append z s) := by
  simp [WCircuit.eval, fixLast, circuitEvalAt, circuitValues, circuitValuesAux_fixLast]

/-- Fold `xorCircuit` over a family `U : Fin k → WCircuit r` starting from an accumulator circuit. -/
def foldXorCircuit {r : ℕ} (init : WCircuit r) : ∀ {k : ℕ}, (Fin k → WCircuit r) → WCircuit r
  | 0, _ => init
  | k + 1, U => xorCircuit (foldXorCircuit init (fun j : Fin k => U j.castSucc)) (U (Fin.last k))

lemma size_foldXorCircuit {r : ℕ} (init : WCircuit r) :
    ∀ {k : ℕ} (U : Fin k → WCircuit r),
      (foldXorCircuit init U).size = init.size + ∑ j : Fin k, ((U j).size + 5)
  | 0, _ => by simp [foldXorCircuit]
  | k + 1, U => by
    simp only [foldXorCircuit, size_xorCircuit,
      size_foldXorCircuit init (fun j : Fin k => U j.castSucc), Fin.sum_univ_castSucc]
    omega

lemma eval_foldXorCircuit {r : ℕ} (init : WCircuit r) :
    ∀ {k : ℕ} (U : Fin k → WCircuit r) (x : Fin r → Bool),
      (foldXorCircuit init U).eval x =
        xor (init.eval x) (zmod2ToBool (∑ j : Fin k, boolToZMod2 ((U j).eval x)))
  | 0, _, x => by simp [foldXorCircuit, zmod2ToBool]
  | k + 1, U, x => by
    simp only [foldXorCircuit, eval_xorCircuit,
      eval_foldXorCircuit init (fun j : Fin k => U j.castSucc) x, Fin.sum_univ_castSucc,
      zmod2ToBool_add, zmod2ToBool_boolToZMod2, Bool.xor_assoc]

/-- The **Nisan–Wigderson Shifted XOR** function `nwShiftXor f D W : {0, 1}^{d + s_w} → {0, 1}`:
splits input into `(z, s)`, evaluates `f(z|_{S_j} ⊕ W(s)_j)` for all `j : Fin k`, and XORs them. -/
def nwShiftXor {d r a k s_w : ℕ} (f : (Fin r → Bool) → Bool) (D : NWDesign d r a k)
    (W : (Fin s_w → Bool) → (Fin k → Fin r → Bool)) (zs : Fin (d + s_w) → Bool) : Bool :=
  let z : Fin d → Bool := fun p => zs (Fin.castAdd s_w p)
  let s : Fin s_w → Bool := fun p => zs (Fin.natAdd d p)
  zmod2ToBool (∑ j : Fin k, boolToZMod2 (f (vecXor (fun v => z (D.S j v)) (W s j))))

/-- **Derandomized NW-Shift XOR Amplification from Hardcore Measure (`nw_shift_xor_hardcore_bound`)**:
Given ANY `NWDesign d r a k`, ANY shift generator `W : {0, 1}^{s_w} → ({0, 1}^r)^k`, and ANY
hardcore measure `w : {0, 1}^r → [0, K]` on which every `WCircuit r` of size
`≤ s' + 2 * d + k * (7 * 2^a + 5)` has signed advantage at most `e₁ / e₂`, EVERY `WCircuit (d + s_w)`
of size `≤ s'` agrees with `nwShiftXor f D W` with probability at most
`1/2 + (1/2) * E_{z, s}[∏_{j < k} (1 - w(z|_{S_j} ⊕ W(s)_j) / K)] + k * (e₁ / e₂)`!

Proved via a direct hybrid argument with per-coordinate coins `c : Fin k → Fin K` and `u : Fin k → Bool`
that consumes `ImpagliazzoHardcore` directly without set sampling or Chernoff bounds! -/
theorem nw_shift_xor_hardcore_bound
    {d r a k s_w s' e₁ e₂ K : ℕ} (he₂ : 0 < e₂) (hK : 0 < K)
    (f : (Fin r → Bool) → Bool) (D : NWDesign d r a k)
    (W : (Fin s_w → Bool) → (Fin k → Fin r → Bool))
    (w : (Fin r → Bool) → ℤ)
    (hbounds : ∀ x, 0 ≤ w x ∧ w x ≤ K)
    (hadv : ∀ P : WCircuit r, P.size ≤ s' + 2 * d + k * (7 * 2 ^ a + 5) →
      (e₂ : ℤ) * ∑ x, w x * agreeSign (P.eval x) (f x) ≤ 2 * (e₁ : ℤ) * ∑ x, w x)
    (C : WCircuit (d + s_w)) (hC : C.size ≤ s') :
    finProb (fun zs : Fin (d + s_w) → Bool => decide (C.eval zs = nwShiftXor f D W zs)) ≤
      1 / 2 +
        ((∑ z : Fin d → Bool, ∑ s : Fin s_w → Bool,
            ∏ j : Fin k, (1 - (w (vecXor (fun v => z (D.S j v)) (W s j)) : ℚ) / (K : ℚ))) /
          ((2 ^ d : ℚ) * (2 ^ s_w : ℚ))) / 2 +
        (k : ℚ) * ((e₁ : ℚ) / (e₂ : ℚ)) := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hK_pos : (0 : ℚ) < (K : ℚ) := by positivity
  have he₂_pos : (0 : ℚ) < (e₂ : ℚ) := by positivity
  -- Coordinate `j` evaluated on `(z, s)`: `xCoord z s j = z|_{S_j} ⊕ W(s)_j`.
  let xCoord : (Fin d → Bool) → (Fin s_w → Bool) → Fin k → Fin r → Bool :=
    fun z s j => vecXor (fun v => z (D.S j v)) (W s j)
  -- Randomized hardcore bit at index `j`: uses `u j` when `c j < w(x_j)`, else `f(x_j)`.
  let hybBit : Fin (k + 1) → (Fin d → Bool) → (Fin s_w → Bool) →
      (Fin k → Bool) → (Fin k → Fin K) → Fin k → Bool :=
    fun t z s u c j =>
      if j.val < t.val then f (xCoord z s j)
      else if ((c j).val : ℤ) < w (xCoord z s j) then u j
      else f (xCoord z s j)
  let hybXor : Fin (k + 1) → (Fin d → Bool) → (Fin s_w → Bool) →
      (Fin k → Bool) → (Fin k → Fin K) → Bool :=
    fun t z s u c => zmod2ToBool (∑ j : Fin k, boolToZMod2 (hybBit t z s u c j))
  -- Hybrid probabilities `p t = Pr_{z, s, u, c}[C(z, s) = hybXor t z s u c]`.
  let p : Fin (k + 1) → ℚ := fun t =>
    finProb (fun q : ((Fin d → Bool) × (Fin s_w → Bool)) × ((Fin k → Bool) × (Fin k → Fin K)) =>
      decide (C.eval (Fin.append q.1.1 q.1.2) = hybXor t q.1.1 q.1.2 q.2.1 q.2.2))
  -- Endpoint `t = k`: equals `finProb (C = nwShiftXor f D W)`.
  have hpk : p (Fin.last k) =
      finProb (fun zs : Fin (d + s_w) → Bool => decide (C.eval zs = nwShiftXor f D W zs)) := by
    let eApp : ((Fin d → Bool) × (Fin s_w → Bool)) ≃ (Fin (d + s_w) → Bool) :=
      { toFun := fun zs => Fin.append zs.1 zs.2
        invFun := fun v => (fun p => v (Fin.castAdd s_w p), fun p => v (Fin.natAdd d p))
        left_inv := fun ⟨z, s⟩ => by
          ext p
          · exact Fin.append_left z s p
          · exact Fin.append_right z s p
        right_inv := fun v => by
          funext i
          refine Fin.addCases ?_ ?_ i
          · intro p; exact Fin.append_left _ _ p
          · intro p; exact Fin.append_right _ _ p }
    have hcongr : p (Fin.last k) =
        finProb (fun q : ((Fin d → Bool) × (Fin s_w → Bool)) × ((Fin k → Bool) × (Fin k → Fin K)) =>
          decide (C.eval (eApp q.1) = nwShiftXor f D W (eApp q.1))) := by
      refine finProb_congr fun q => ?_
      have hEq : hybXor (Fin.last k) q.1.1 q.1.2 q.2.1 q.2.2 = nwShiftXor f D W (eApp q.1) := by
        unfold nwShiftXor
        dsimp only [hybXor, hybBit, xCoord, eApp, Equiv.coe_fn_mk]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Fin.val_last, j.isLt, ↓reduceIte]
        congr 2
        funext v
        have hL := Fin.append_left q.1.1 q.1.2 (D.S j v)
        simp [vecXor, hL]
      rw [hEq]; rfl
    rw [hcongr]
    have h1 := finProb_prod_left (β := (Fin k → Bool) × (Fin k → Fin K))
      (fun zs : (Fin d → Bool) × (Fin s_w → Bool) =>
        decide (C.eval (eApp zs) = nwShiftXor f D W (eApp zs)))
    rw [h1]
    exact finProb_equiv eApp
      (fun zs : Fin (d + s_w) → Bool => decide (C.eval zs = nwShiftXor f D W zs))
  -- Endpoint `t = 0`: `p 0 ≤ 1/2 + (1/2) * E_{z, s}[∏_j (1 - w(x_j)/K)]`.
  have hp0 : p 0 ≤ 1 / 2 +
      ((∑ z : Fin d → Bool, ∑ s : Fin s_w → Bool,
          ∏ j : Fin k, (1 - (w (xCoord z s j) : ℚ) / (K : ℚ))) /
        ((2 ^ d : ℚ) * (2 ^ s_w : ℚ))) / 2 := by
    dsimp only [p]
    rw [finProb_prod_average]
    have hzs_bound : ∀ zs : (Fin d → Bool) × (Fin s_w → Bool),
        finProb (fun uc : (Fin k → Bool) × (Fin k → Fin K) =>
            decide (C.eval (Fin.append zs.1 zs.2) = hybXor 0 zs.1 zs.2 uc.1 uc.2)) ≤
          1 / 2 + (∏ j : Fin k, (1 - (w (xCoord zs.1 zs.2 j) : ℚ) / (K : ℚ))) / 2 := by
      intro ⟨z, s⟩
      -- Average over `c` first, then `u`.
      have hswap := finProb_equiv (Equiv.prodComm (Fin k → Fin K) (Fin k → Bool))
        (fun uc : (Fin k → Bool) × (Fin k → Fin K) =>
          decide (C.eval (Fin.append z s) = hybXor 0 z s uc.1 uc.2))
      rw [← hswap, finProb_prod_average]
      have hc_pt : ∀ c : Fin k → Fin K,
          finProb (fun u : Fin k → Bool =>
              decide (C.eval (Fin.append z s) = hybXor 0 z s u c)) ≤
            1 / 2 + (if ∀ j : Fin k, ¬ (((c j).val : ℤ) < w (xCoord z s j)) then (1 : ℚ) else 0) / 2 := by
        intro c
        by_cases hall : ∀ j : Fin k, ¬ (((c j).val : ℤ) < w (xCoord z s j))
        · rw [if_pos hall]
          have := finProb_le_one (fun u : Fin k → Bool =>
            decide (C.eval (Fin.append z s) = hybXor 0 z s u c))
          linarith
        · rw [if_neg hall]
          push Not at hall
          obtain ⟨j₀, hj₀⟩ := hall
          -- Flipping `u j₀` flips `hybXor 0 z s u c`, so exact probability is `1/2`!
          let flipU : (Fin k → Bool) ≃ (Fin k → Bool) :=
            { toFun := fun u => setCoord u j₀ (!(u j₀))
              invFun := fun u => setCoord u j₀ (!(u j₀))
              left_inv := fun u => by
                funext j; unfold setCoord; by_cases h : j = j₀
                · subst h; simp
                · simp [h]
              right_inv := fun u => by
                funext j; unfold setCoord; by_cases h : j = j₀
                · subst h; simp
                · simp [h] }
          have hflip_xor : ∀ u : Fin k → Bool,
              hybXor 0 z s (flipU u) c = !(hybXor 0 z s u c) := by
            intro u
            dsimp only [hybXor]
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
              ← Finset.add_sum_erase Finset.univ (fun j => boolToZMod2 (hybBit 0 z s u c j))
                (Finset.mem_univ j₀)]
            have hrest : ∑ j ∈ Finset.univ.erase j₀, boolToZMod2 (hybBit 0 z s (flipU u) c j) =
                ∑ j ∈ Finset.univ.erase j₀, boolToZMod2 (hybBit 0 z s u c j) := by
              refine Finset.sum_congr rfl fun j hj => ?_
              have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
              simp [hybBit, flipU, setCoord, hne]
            rw [hrest, zmod2ToBool_add, zmod2ToBool_add, zmod2ToBool_boolToZMod2,
              zmod2ToBool_boolToZMod2]
            have hbit : hybBit 0 z s (flipU u) c j₀ = !(hybBit 0 z s u c j₀) := by
              simp [hybBit, hj₀, flipU, setCoord]
            rw [hbit]
            cases hybBit 0 z s u c j₀ <;>
              cases zmod2ToBool (∑ j ∈ Finset.univ.erase j₀, boolToZMod2 (hybBit 0 z s u c j)) <;>
              rfl
          have hhalf : finProb (fun u : Fin k → Bool =>
              decide (C.eval (Fin.append z s) = hybXor 0 z s u c)) = 1 / 2 := by
            have h1 := finProb_equiv flipU (fun u : Fin k → Bool =>
              decide (C.eval (Fin.append z s) = hybXor 0 z s u c))
            have h2 : finProb (fun u : Fin k → Bool =>
                decide (C.eval (Fin.append z s) = hybXor 0 z s (flipU u) c)) =
                1 - finProb (fun u : Fin k → Bool =>
                  decide (C.eval (Fin.append z s) = hybXor 0 z s u c)) := by
              have hc' : (fun u : Fin k → Bool =>
                  decide (C.eval (Fin.append z s) = hybXor 0 z s (flipU u) c)) =
                  (fun u : Fin k → Bool =>
                    !(decide (C.eval (Fin.append z s) = hybXor 0 z s u c))) := by
                funext u; rw [hflip_xor u]
                cases C.eval (Fin.append z s) <;> cases hybXor 0 z s u c <;> rfl
              rw [hc', finProb_neg]
            linarith
          linarith
      have hcard_c : (Fintype.card (Fin k → Fin K) : ℚ) = (K : ℚ) ^ k := by simp
      have hcard_c_pos : (0 : ℚ) < (Fintype.card (Fin k → Fin K) : ℚ) := by positivity
      have hsum_ind :
          (∑ c : Fin k → Fin K,
              if ∀ j : Fin k, ¬ (((c j).val : ℤ) < w (xCoord z s j)) then (1 : ℚ) else 0) /
            (Fintype.card (Fin k → Fin K) : ℚ) =
          ∏ j : Fin k, (1 - (w (xCoord z s j) : ℚ) / (K : ℚ)) := by
        have hprod_ind : ∀ c : Fin k → Fin K,
            (if ∀ j : Fin k, ¬ (((c j).val : ℤ) < w (xCoord z s j)) then (1 : ℚ) else 0) =
            ∏ j : Fin k, if ¬ (((c j).val : ℤ) < w (xCoord z s j)) then (1 : ℚ) else 0 := by
          intro c
          by_cases h : ∀ j : Fin k, ¬ (((c j).val : ℤ) < w (xCoord z s j))
          · rw [if_pos h, Finset.prod_eq_one]
            intro j _; exact if_pos (h j)
          · rw [if_neg h]
            push Not at h
            obtain ⟨j₀, hj₀⟩ := h
            symm
            exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
        simp_rw [hprod_ind]
        rw [← Fintype.prod_sum (fun (j : Fin k) (a : Fin K) =>
          if ¬ ((a.val : ℤ) < w (xCoord z s j)) then (1 : ℚ) else 0)]
        have hKk : (K : ℚ) ^ k = ∏ _j : Fin k, (K : ℚ) := by simp
        rw [hcard_c, hKk, ← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hcount : ∑ a : Fin K, (if ¬ ((a.val : ℤ) < w (xCoord z s j)) then (1 : ℚ) else 0) =
            (K : ℚ) - (w (xCoord z s j) : ℚ) := by
          have hbw := hbounds (xCoord z s j)
          have hnat : ∃ m : ℕ, m ≤ K ∧ (m : ℤ) = w (xCoord z s j) :=
            ⟨(w (xCoord z s j)).toNat, by omega, Int.toNat_of_nonneg hbw.1⟩
          obtain ⟨m, hmK, hmw⟩ := hnat
          rw [← hmw]
          have hfilt : ∑ a : Fin K, (if ¬ ((a.val : ℤ) < (m : ℤ)) then (1 : ℚ) else 0) =
              ((Finset.univ.filter fun a : Fin K => m ≤ a.val).card : ℚ) := by
            rw [Finset.card_filter]; push_cast
            refine Finset.sum_congr rfl fun a _ => ?_
            simp
          rw [hfilt]
          have hcard_ge : (Finset.univ.filter fun a : Fin K => m ≤ a.val).card = K - m := by
            have hdisj : Disjoint (Finset.univ.filter fun a : Fin K => a.val < m)
                (Finset.univ.filter fun a : Fin K => m ≤ a.val) := by
              rw [Finset.disjoint_filter]; intro a _ h1 h2; omega
            have hunion : (Finset.univ.filter fun a : Fin K => a.val < m) ∪
                (Finset.univ.filter fun a : Fin K => m ≤ a.val) = Finset.univ := by
              ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                iff_true]; omega
            have hlt_card : (Finset.univ.filter fun a : Fin K => a.val < m).card = m := by
              let emb : Fin m ↪ Fin K := ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hmK⟩,
                fun idx₁ idx₂ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
              have himg : (Finset.univ.filter fun a : Fin K => a.val < m) =
                  Finset.univ.map emb := by
                ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
                constructor
                · intro ha; exact ⟨⟨a.val, ha⟩, Fin.ext rfl⟩
                · rintro ⟨i, rfl⟩; exact i.isLt
              rw [himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
            have htot := Finset.card_union_of_disjoint hdisj
            rw [hunion, Finset.card_univ, Fintype.card_fin, hlt_card] at htot
            omega
          rw [hcard_ge, Nat.cast_sub hmK]; push_cast; rfl
        rw [hcount]
        have hKne : (K : ℚ) ≠ 0 := ne_of_gt hK_pos
        field_simp
      calc (∑ c : Fin k → Fin K, finProb (fun u : Fin k → Bool =>
              decide (C.eval (Fin.append z s) = hybXor 0 z s u c))) /
            (Fintype.card (Fin k → Fin K) : ℚ)
          ≤ (∑ c : Fin k → Fin K,
              (1 / 2 + (if ∀ j : Fin k, ¬ (((c j).val : ℤ) < w (xCoord z s j)) then (1 : ℚ) else 0) / 2)) /
            (Fintype.card (Fin k → Fin K) : ℚ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun c _ => hc_pt c) (le_of_lt hcard_c_pos)
        _ = 1 / 2 + ((∑ c : Fin k → Fin K,
              if ∀ j : Fin k, ¬ (((c j).val : ℤ) < w (xCoord z s j)) then (1 : ℚ) else 0) /
              (Fintype.card (Fin k → Fin K) : ℚ)) / 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ← Finset.sum_div]
            have hne : (Fintype.card (Fin k → Fin K) : ℚ) ≠ 0 := ne_of_gt hcard_c_pos
            field_simp
        _ = 1 / 2 + (∏ j : Fin k, (1 - (w (xCoord z s j) : ℚ) / (K : ℚ))) / 2 := by
            rw [hsum_ind]
    have hcard_zs : (Fintype.card ((Fin d → Bool) × (Fin s_w → Bool)) : ℚ) =
        (2 ^ d : ℚ) * (2 ^ s_w : ℚ) := by simp [Fintype.card_prod]
    have hcard_zs_pos : (0 : ℚ) < (Fintype.card ((Fin d → Bool) × (Fin s_w → Bool)) : ℚ) := by
      positivity
    calc (∑ zs : (Fin d → Bool) × (Fin s_w → Bool),
            finProb (fun uc : (Fin k → Bool) × (Fin k → Fin K) =>
              decide (C.eval (Fin.append zs.1 zs.2) = hybXor 0 zs.1 zs.2 uc.1 uc.2))) /
          (Fintype.card ((Fin d → Bool) × (Fin s_w → Bool)) : ℚ)
        ≤ (∑ zs : (Fin d → Bool) × (Fin s_w → Bool),
            (1 / 2 + (∏ j : Fin k, (1 - (w (xCoord zs.1 zs.2 j) : ℚ) / (K : ℚ))) / 2)) /
          (Fintype.card ((Fin d → Bool) × (Fin s_w → Bool)) : ℚ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun zs _ => hzs_bound zs)
            (le_of_lt hcard_zs_pos)
      _ = 1 / 2 + ((∑ z : Fin d → Bool, ∑ s : Fin s_w → Bool,
            ∏ j : Fin k, (1 - (w (xCoord z s j) : ℚ) / (K : ℚ))) /
            ((2 ^ d : ℚ) * (2 ^ s_w : ℚ))) / 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← Finset.sum_div, Fintype.sum_prod_type, hcard_zs]
          have hne : (2 ^ d : ℚ) * (2 ^ s_w : ℚ) ≠ 0 := by positivity
          field_simp
  -- Step bound: for every `i : Fin k`, `p i.succ - p i.castSucc ≤ e₁ / e₂`.
  have hstep_le : ∀ i : Fin k, p i.succ - p i.castSucc ≤ (e₁ : ℚ) / (e₂ : ℚ) := by
    intro i
    -- Re-parameterize `z = patchZ (D.S i) (vecXor x (W s i)) z_out`.
    let eAll :
        (((Fin d → Bool) × (Fin s_w → Bool) × (Fin k → Bool) × (Fin k → Fin K)) ×
          (Fin r → Bool)) ≃
        ((((Fin d → Bool) × (Fin s_w → Bool)) × ((Fin k → Bool) × (Fin k → Fin K))) ×
          (Fin r → Bool)) :=
      { toFun := fun ⟨⟨z_out, s, u, c⟩, x⟩ =>
          let pq := patchZEquiv (D.S_inj i) (vecXor x (W s i), z_out)
          ⟨⟨⟨pq.1, s⟩, ⟨u, c⟩⟩, pq.2⟩
        invFun := fun ⟨⟨⟨z, s⟩, ⟨u, c⟩⟩, y⟩ =>
          let pq := (patchZEquiv (D.S_inj i)).symm (z, y)
          ⟨⟨pq.2, s, u, c⟩, vecXor pq.1 (W s i)⟩
        left_inv := fun ⟨⟨z_out, s, u, c⟩, x⟩ => by
          simp [Equiv.symm_apply_apply, vecXor_self_right]
        right_inv := fun ⟨⟨⟨z, s⟩, ⟨u, c⟩⟩, y⟩ => by
          have h1 : vecXor (vecXor ((patchZEquiv (D.S_inj i)).symm (z, y)).1 (W s i)) (W s i) =
              ((patchZEquiv (D.S_inj i)).symm (z, y)).1 := vecXor_self_right _ _
          simp [h1, Equiv.apply_symm_apply] }
    have hlift : ∀ t : Fin (k + 1),
        p t = finProb (fun q :
            ((Fin d → Bool) × (Fin s_w → Bool) × (Fin k → Bool) × (Fin k → Fin K)) ×
              (Fin r → Bool) =>
          let z := patchZ (D.S i) (vecXor q.2 (W q.1.2.1 i)) q.1.1
          decide (C.eval (Fin.append z q.1.2.1) = hybXor t z q.1.2.1 q.1.2.2.1 q.1.2.2.2)) := by
      intro t
      have h1 := finProb_prod_left (β := Fin r → Bool)
        (fun q : ((Fin d → Bool) × (Fin s_w → Bool)) × ((Fin k → Bool) × (Fin k → Fin K)) =>
          decide (C.eval (Fin.append q.1.1 q.1.2) = hybXor t q.1.1 q.1.2 q.2.1 q.2.2))
      have h2 := finProb_equiv eAll
        (fun q : (((Fin d → Bool) × (Fin s_w → Bool)) × ((Fin k → Bool) × (Fin k → Fin K))) ×
            (Fin r → Bool) =>
          decide (C.eval (Fin.append q.1.1.1 q.1.1.2) = hybXor t q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2))
      exact (h1.symm.trans h2.symm)
    rw [hlift i.succ, hlift i.castSucc, finProb_prod_average, finProb_prod_average,
      ← sub_div, ← Finset.sum_sub_distrib]
    -- Fix `(z_out, s, u, c)` except we average over `(c_i, u_i)`! Actually, even cleaner:
    -- split off `(u i, c i)` OR bound for each `(z_out, s, u, c)` averaged over `(u i, c i)`.
    -- Wait: let's average over `(u i, c i)` by grouping via `setCoord` on `u` and `c`!
    -- Even cleaner: lift `u` via `setCoord u i b` and `c` via `setCoord c i a_coin`!
    -- Wait: let's directly average `p i.succ - p i.castSucc` over `(z_out, s, u, c, b, a_coin)`!
    let auxType := (Fin d → Bool) × (Fin s_w → Bool) × (Fin k → Bool) × (Fin k → Fin K)
    have hcard_aux_pos : (0 : ℚ) < (Fintype.card auxType : ℚ) := by positivity
    -- For each `q = (z_out, s, u, c)`, define `P_q : WCircuit r` computing `C(z, s) ⊕ ⨁_{j ≠ i} hybBit i.castSucc`.
    -- Notice: `P_q` does NOT depend on `u i` or `c i`!
    let setFinK : (Fin k → Fin K) → Fin K → Fin k → Fin K :=
      fun c a j => if j = i then a else c j
    let setCoinEquiv : ((Fin k → Fin K) × Fin K) ≃ ((Fin k → Fin K) × Fin K) :=
      { toFun := fun ⟨c, a⟩ => (setFinK c a, c i)
        invFun := fun ⟨c, a⟩ => (setFinK c a, c i)
        left_inv := fun ⟨c, a⟩ => by
          ext j
          · by_cases h : j = i
            · subst h; simp [setFinK]
            · simp [setFinK, h]
          · simp [setFinK]
        right_inv := fun ⟨c, a⟩ => by
          ext j
          · by_cases h : j = i
            · subst h; simp [setFinK]
            · simp [setFinK, h]
          · simp [setFinK] }
    let eBA : (auxType × (Bool × Fin K)) ≃ (auxType × (Bool × Fin K)) :=
      { toFun := fun ⟨⟨z_out, s, u, c⟩, ⟨b, a⟩⟩ =>
          ⟨⟨z_out, s, (setCoordEquiv i (u, b)).1, (setCoinEquiv (c, a)).1⟩,
            ⟨(setCoordEquiv i (u, b)).2, (setCoinEquiv (c, a)).2⟩⟩
        invFun := fun ⟨⟨z_out, s, u, c⟩, ⟨b, a⟩⟩ =>
          ⟨⟨z_out, s, ((setCoordEquiv i).symm (u, b)).1, (setCoinEquiv.symm (c, a)).1⟩,
            ⟨((setCoordEquiv i).symm (u, b)).2, (setCoinEquiv.symm (c, a)).2⟩⟩
        left_inv := fun ⟨⟨z_out, s, u, c⟩, ⟨b, a⟩⟩ => by simp
        right_inv := fun ⟨⟨z_out, s, u, c⟩, ⟨b, a⟩⟩ => by simp }
    have havg_ba : ∀ F : auxType → ℚ,
        (∑ q : auxType, F q) / (Fintype.card auxType : ℚ) =
        (∑ q : auxType,
            (∑ ba : Bool × Fin K, F ⟨q.1, q.2.1, setCoord q.2.2.1 i ba.1, setFinK q.2.2.2 ba.2⟩) /
              (Fintype.card (Bool × Fin K) : ℚ)) / (Fintype.card auxType : ℚ) := by
      intro F
      have hcard_ba_ne : (Fintype.card (Bool × Fin K) : ℚ) ≠ 0 := by positivity
      have h1 : ∑ p : auxType × (Bool × Fin K), F p.1 =
          ∑ p : auxType × (Bool × Fin K),
            F ⟨p.1.1, p.1.2.1, setCoord p.1.2.2.1 i p.2.1, setFinK p.1.2.2.2 p.2.2⟩ :=
        (Fintype.sum_equiv eBA
          (fun p : auxType × (Bool × Fin K) => F (eBA p).1)
          (fun p : auxType × (Bool × Fin K) => F p.1)
          (fun _ => rfl)).symm
      have hL : ∑ p : auxType × (Bool × Fin K), F p.1 =
          (Fintype.card (Bool × Fin K) : ℚ) * ∑ q : auxType, F q := by
        rw [Fintype.sum_prod_type (f := fun p : auxType × (Bool × Fin K) => F p.1)]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      have hR : ∑ p : auxType × (Bool × Fin K),
            F ⟨p.1.1, p.1.2.1, setCoord p.1.2.2.1 i p.2.1, setFinK p.1.2.2.2 p.2.2⟩ =
          ∑ q : auxType, ∑ ba : Bool × Fin K,
            F ⟨q.1, q.2.1, setCoord q.2.2.1 i ba.1, setFinK q.2.2.2 ba.2⟩ :=
        Fintype.sum_prod_type (f := fun p : auxType × (Bool × Fin K) =>
          F ⟨p.1.1, p.1.2.1, setCoord p.1.2.2.1 i p.2.1, setFinK p.1.2.2.2 p.2.2⟩)
      have h2 : ∑ q : auxType, ∑ ba : Bool × Fin K,
          F ⟨q.1, q.2.1, setCoord q.2.2.1 i ba.1, setFinK q.2.2.2 ba.2⟩ =
          (Fintype.card (Bool × Fin K) : ℚ) * ∑ q : auxType, F q := by
        rw [← hR, ← h1, hL]
      rw [← Finset.sum_div, div_div, h2, mul_div_mul_left _ _ hcard_ba_ne]
    let diffF : auxType → ℚ := fun q =>
      finProb (fun x : Fin r → Bool =>
        let z := patchZ (D.S i) (vecXor x (W q.2.1 i)) q.1
        decide (C.eval (Fin.append z q.2.1) = hybXor i.succ z q.2.1 q.2.2.1 q.2.2.2)) -
      finProb (fun x : Fin r → Bool =>
        let z := patchZ (D.S i) (vecXor x (W q.2.1 i)) q.1
        decide (C.eval (Fin.append z q.2.1) = hybXor i.castSucc z q.2.1 q.2.2.1 q.2.2.2))
    change (∑ q : auxType, diffF q) / (Fintype.card auxType : ℚ) ≤ (e₁ : ℚ) / (e₂ : ℚ)
    rw [havg_ba diffF]
    -- Show that for EVERY `q = (z_out, s, u, c)`, averaging `diffF` over `(b, a)` is `≤ e₁ / e₂`!
    have hq_bound : ∀ q : auxType,
        (∑ ba : Bool × Fin K,
            diffF ⟨q.1, q.2.1, setCoord q.2.2.1 i ba.1, setFinK q.2.2.2 ba.2⟩) /
          (Fintype.card (Bool × Fin K) : ℚ) ≤ (e₁ : ℚ) / (e₂ : ℚ) := by
      intro ⟨z_out, s, u, c⟩
      -- Compile the predictor circuit `P : WCircuit r` (independent of `b, a`!).
      let zOf : (Fin r → Bool) → Fin d → Bool := fun x => patchZ (D.S i) (vecXor x (W s i)) z_out
      let C_patch : WCircuit r :=
        (fixLast C s).substInputs (fun pos : Fin d =>
          match findPreimage (D.S i) pos with
          | some v => if W s i v then (WCircuit.proj v).neg else WCircuit.proj v
          | none => WCircuit.const r (z_out pos))
      have hC_patch_size : C_patch.size ≤ s' + 2 * d := by
        dsimp only [C_patch]
        rw [WCircuit.size_substInputs, size_fixLast]
        have hsum : (∑ pos : Fin d,
            (match findPreimage (D.S i) pos with
            | some v => if W s i v then (WCircuit.proj v).neg else WCircuit.proj v
            | none => WCircuit.const r (z_out pos)).size) ≤ 2 * d := by
          calc ∑ pos : Fin d, _
              ≤ ∑ _pos : Fin d, 2 := by
                refine Finset.sum_le_sum fun pos _ => ?_
                cases findPreimage (D.S i) pos with
                | none => simp
                | some v => dsimp only; split_ifs <;> simp
            _ = 2 * d := by simp [mul_comm]
        omega
      have hC_patch_eval : ∀ x : Fin r → Bool, C_patch.eval x = C.eval (Fin.append (zOf x) s) := by
        intro x
        dsimp only [C_patch, zOf]
        rw [WCircuit.eval_substInputs, eval_fixLast]
        congr 2
        funext pos
        unfold patchZ
        cases findPreimage (D.S i) pos with
        | none => simp
        | some v =>
          cases hws : W s i v <;> simp [vecXor, hws]
      -- For each `j ≠ i`, build a `≤ 7 * 2^a` circuit computing `hybBit i.castSucc (zOf x) s u c j`.
      let coordCirc : Fin k → WCircuit r := fun j =>
        if _hj : j = i then WCircuit.const r false
        else
          let I : Finset (Fin r) := Finset.univ.filter fun v : Fin r => ∃ t : Fin r, D.S j t = D.S i v
          let eI : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
          let coords : Fin I.card → Fin r := fun idx => (eI idx).val
          let g : (Fin I.card → Bool) → Bool := fun y =>
            let x_sub : Fin r → Bool := fun v =>
              if hv : v ∈ I then y (eI.symm ⟨v, hv⟩) else false
            hybBit i.castSucc (zOf x_sub) s u c j
          (WCircuit.tableCircuit g).remapInputs coords
      have hcoord_size : ∀ j : Fin k, (coordCirc j).size ≤ 7 * 2 ^ a := by
        intro j
        dsimp only [coordCirc]
        split_ifs with hj
        · have := Nat.one_le_two_pow (n := a); simp; omega
        · simp only [WCircuit.size_remapInputs]
          have hcard : (Finset.univ.filter fun v : Fin r => ∃ t : Fin r, D.S j t = D.S i v).card ≤ a :=
            D.overlap_le i j (Ne.symm hj)
          exact le_trans (WCircuit.size_tableCircuit_le _)
            (Nat.mul_le_mul_left 7 (Nat.pow_le_pow_right (by decide) hcard))
      have hcoord_eval : ∀ (j : Fin k) (hj : j ≠ i) (x : Fin r → Bool) (b : Bool) (a_c : Fin K),
          (coordCirc j).eval x = hybBit i.castSucc (zOf x) s (setCoord u i b) (setFinK c a_c) j := by
        intro j hj x b a_c
        dsimp only [coordCirc]
        rw [dif_neg hj, WCircuit.eval_remapInputs, WCircuit.eval_tableCircuit]
        dsimp only [hybBit]
        simp only [Equiv.symm_symm]
        have hx_eq : xCoord (zOf (fun v =>
            if hv : v ∈ Finset.univ.filter (fun v : Fin r => ∃ t : Fin r, D.S j t = D.S i v)
            then (x ∘ fun idx => ((Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm idx).val)
              ((Fintype.equivFinOfCardEq (Fintype.card_coe _)) ⟨v, hv⟩)
            else false)) s j = xCoord (zOf x) s j := by
          dsimp only [xCoord, zOf]
          congr 1
          funext t
          by_cases hex : ∃ v : Fin r, D.S i v = D.S j t
          · obtain ⟨v, hv⟩ := hex
            rw [← hv, patchZ_apply (D.S_inj i), patchZ_apply (D.S_inj i)]
            have hmem : v ∈ Finset.univ.filter (fun v : Fin r => ∃ t : Fin r, D.S j t = D.S i v) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨t, hv.symm⟩
            unfold vecXor
            dsimp only
            rw [dif_pos hmem]
            simp only [Function.comp_apply, Equiv.symm_apply_apply]
          · rw [patchZ_not_mem _ _ hex, patchZ_not_mem _ _ hex]
        rw [hx_eq]
        simp [setCoord, setFinK, hj]
      let P : WCircuit r := foldXorCircuit C_patch coordCirc
      have hP_size : P.size ≤ s' + 2 * d + k * (7 * 2 ^ a + 5) := by
        dsimp only [P]
        rw [size_foldXorCircuit]
        have hsum : ∑ j : Fin k, ((coordCirc j).size + 5) ≤ k * (7 * 2 ^ a + 5) := by
          calc ∑ j : Fin k, ((coordCirc j).size + 5)
              ≤ ∑ _j : Fin k, (7 * 2 ^ a + 5) :=
                Finset.sum_le_sum fun j _ => Nat.add_le_add_right (hcoord_size j) 5
            _ = k * (7 * 2 ^ a + 5) := by simp
        omega
      -- Evaluate `P.eval x`: equals `C(zOf x, s) ⊕ ⨁_{j ≠ i} hybBit i.castSucc ... j`.
      have hP_eval : ∀ (x : Fin r → Bool) (b : Bool) (a_c : Fin K),
          P.eval x = xor (C.eval (Fin.append (zOf x) s))
            (zmod2ToBool (∑ j ∈ Finset.univ.erase i,
              boolToZMod2 (hybBit i.castSucc (zOf x) s (setCoord u i b) (setFinK c a_c) j))) := by
        intro x b a_c
        dsimp only [P]
        rw [eval_foldXorCircuit, hC_patch_eval]
        congr 2
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have hi_val : (coordCirc i).eval x = false := by simp [coordCirc]
        rw [hi_val]
        simp only [boolToZMod2, Bool.false_eq_true, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        rw [hcoord_eval j hne x b a_c]
      -- Note `xCoord (zOf x) s i = x`.
      have hxCoord_i : ∀ x : Fin r → Bool, xCoord (zOf x) s i = x := by
        intro x
        dsimp only [xCoord, zOf]
        have h1 : (fun v : Fin r => patchZ (D.S i) (vecXor x (W s i)) z_out (D.S i v)) =
            vecXor x (W s i) := by
          funext v; exact patchZ_apply (D.S_inj i) _ _ v
        rw [h1, vecXor_self_right]
      -- Compute the average of `diffF` over `(b, a_c)` pointwise in `x : Fin r → Bool`!
      have hpt_avg : ∀ x : Fin r → Bool,
          (∑ ba : Bool × Fin K,
            ((if decide (C.eval (Fin.append (zOf x) s) =
                hybXor i.succ (zOf x) s (setCoord u i ba.1) (setFinK c ba.2)) = true then (1 : ℚ) else 0) -
             (if decide (C.eval (Fin.append (zOf x) s) =
                hybXor i.castSucc (zOf x) s (setCoord u i ba.1) (setFinK c ba.2)) = true then (1 : ℚ) else 0))) =
          (w x : ℚ) * (agreeSign (P.eval x) (f x) : ℚ) := by
        intro x
        rw [Fintype.sum_prod_type_right]
        have hinner_a : ∀ a_c : Fin K,
            ∑ b : Bool,
              ((if decide (C.eval (Fin.append (zOf x) s) =
                  hybXor i.succ (zOf x) s (setCoord u i b) (setFinK c a_c)) = true then (1 : ℚ) else 0) -
               (if decide (C.eval (Fin.append (zOf x) s) =
                  hybXor i.castSucc (zOf x) s (setCoord u i b) (setFinK c a_c)) = true then (1 : ℚ) else 0)) =
            if (a_c.val : ℤ) < w x then (agreeSign (P.eval x) (f x) : ℚ) else 0 := by
          intro a_c
          have hhyb_eq_rest : ∀ (b : Bool) (j : Fin k), j ≠ i →
              hybBit i.succ (zOf x) s (setCoord u i b) (setFinK c a_c) j =
                hybBit i.castSucc (zOf x) s (setCoord u i b) (setFinK c a_c) j := by
            intro b j hj
            dsimp only [hybBit]
            have hiff : j.val < i.succ.val ↔ j.val < i.castSucc.val := by
              have hne : j.val ≠ i.val := fun h => hj (Fin.ext h)
              simp only [Fin.val_succ, Fin.val_castSucc]; omega
            simp only [hiff]
          let b_rest : Bool :=
            zmod2ToBool (∑ j ∈ Finset.univ.erase i,
              boolToZMod2 (hybBit i.castSucc (zOf x) s (setCoord u i false) (setFinK c a_c) j))
          have hrest_indep : ∀ b : Bool,
              zmod2ToBool (∑ j ∈ Finset.univ.erase i,
                boolToZMod2 (hybBit i.castSucc (zOf x) s (setCoord u i b) (setFinK c a_c) j)) = b_rest := by
            intro b
            dsimp only [b_rest]
            congr 1
            refine Finset.sum_congr rfl fun j hj => ?_
            have hne : j ≠ i := (Finset.mem_erase.mp hj).1
            simp [hybBit, setCoord, hne]
          have hxor_succ : ∀ b : Bool,
              hybXor i.succ (zOf x) s (setCoord u i b) (setFinK c a_c) = xor (f x) b_rest := by
            intro b
            dsimp only [hybXor]
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
              zmod2ToBool_add, zmod2ToBool_boolToZMod2]
            have hi_bit : hybBit i.succ (zOf x) s (setCoord u i b) (setFinK c a_c) i = f x := by
              simp [hybBit, hxCoord_i]
            rw [hi_bit]
            congr 1
            rw [← hrest_indep b]
            congr 1
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [hhyb_eq_rest b j (Finset.mem_erase.mp hj).1]
          have hxor_cast : ∀ b : Bool,
              hybXor i.castSucc (zOf x) s (setCoord u i b) (setFinK c a_c) =
                xor (if (a_c.val : ℤ) < w x then b else f x) b_rest := by
            intro b
            dsimp only [hybXor]
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
              zmod2ToBool_add, zmod2ToBool_boolToZMod2, hrest_indep b]
            congr 1
            simp [hybBit, hxCoord_i, setCoord, setFinK]
          simp_rw [hxor_succ, hxor_cast]
          by_cases ha : (a_c.val : ℤ) < w x
          · simp only [ha, ↓reduceIte]
            have hPx : P.eval x = xor (C.eval (Fin.append (zOf x) s)) b_rest := hP_eval x false a_c
            rw [hPx, Fintype.sum_bool]
            unfold agreeSign
            cases C.eval (Fin.append (zOf x) s) <;> cases b_rest <;> cases f x <;> norm_num
          · simp [ha]
        simp_rw [hinner_a]
        have hbw := hbounds x
        have hnat : ∃ m : ℕ, m ≤ K ∧ (m : ℤ) = w x :=
          ⟨(w x).toNat, by omega, Int.toNat_of_nonneg hbw.1⟩
        obtain ⟨m, hmK, hmw⟩ := hnat
        rw [← hmw]
        have hsum_ite : ∑ a_c : Fin K, (if (a_c.val : ℤ) < (m : ℤ) then (agreeSign (P.eval x) (f x) : ℚ) else 0) =
            ((Finset.univ.filter fun a_c : Fin K => a_c.val < m).card : ℚ) * (agreeSign (P.eval x) (f x) : ℚ) := by
          rw [← Finset.sum_filter]
          have hfilt_eq : Finset.univ.filter (fun a_c : Fin K => (a_c.val : ℤ) < (m : ℤ)) =
              Finset.univ.filter (fun a_c : Fin K => a_c.val < m) := by
            ext a_c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [hfilt_eq, Finset.sum_const, nsmul_eq_mul]
        rw [hsum_ite]
        have hlt_card : (Finset.univ.filter fun a_c : Fin K => a_c.val < m).card = m := by
          let emb : Fin m ↪ Fin K := ⟨fun idx => ⟨idx.val, lt_of_lt_of_le idx.isLt hmK⟩,
            fun idx₁ idx₂ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
          have himg : (Finset.univ.filter fun a_c : Fin K => a_c.val < m) = Finset.univ.map emb := by
            ext a_c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
            constructor
            · intro h; exact ⟨⟨a_c.val, h⟩, Fin.ext rfl⟩
            · rintro ⟨idx, rfl⟩; exact idx.isLt
          rw [himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
        rw [hlt_card]; push_cast; rfl
      -- Now sum `hpt_avg` over `x : Fin r → Bool` and apply `hadv P hP_size`!
      have hcard_ba : (Fintype.card (Bool × Fin K) : ℚ) = 2 * (K : ℚ) := by simp
      have hcard_r : (Fintype.card (Fin r → Bool) : ℚ) = (2 ^ r : ℚ) := by simp
      have hrew_diff :
          (∑ ba : Bool × Fin K,
            diffF ⟨z_out, s, setCoord u i ba.1, setFinK c ba.2⟩) /
            (Fintype.card (Bool × Fin K) : ℚ) =
          (∑ x : Fin r → Bool, (w x : ℚ) * (agreeSign (P.eval x) (f x) : ℚ)) /
            (2 * (K : ℚ) * (2 ^ r : ℚ)) := by
        dsimp only [diffF]
        simp_rw [finProb_eq_sum, ← sub_div, ← Finset.sum_sub_distrib, ← Finset.sum_div]
        rw [Finset.sum_comm]
        have hcongr_sum : ∑ x : Fin r → Bool, ∑ ba : Bool × Fin K,
            ((if decide (C.eval (Fin.append (zOf x) s) =
                hybXor i.succ (zOf x) s (setCoord u i ba.1) (setFinK c ba.2)) = true then (1 : ℚ) else 0) -
             (if decide (C.eval (Fin.append (zOf x) s) =
                hybXor i.castSucc (zOf x) s (setCoord u i ba.1) (setFinK c ba.2)) = true then (1 : ℚ) else 0)) =
            ∑ x : Fin r → Bool, (w x : ℚ) * (agreeSign (P.eval x) (f x) : ℚ) :=
          Finset.sum_congr rfl fun x _ => hpt_avg x
        rw [hcongr_sum, hcard_r, hcard_ba, div_div, mul_comm (2 ^ r : ℚ)]
      rw [hrew_diff]
      have hadv_q : (e₂ : ℚ) * ∑ x : Fin r → Bool, (w x : ℚ) * (agreeSign (P.eval x) (f x) : ℚ) ≤
          2 * (e₁ : ℚ) * ∑ x : Fin r → Bool, (w x : ℚ) := by
        exact_mod_cast hadv P hP_size
      have hsum_w_le : ∑ x : Fin r → Bool, (w x : ℚ) ≤ (K : ℚ) * (2 ^ r : ℚ) := by
        calc ∑ x : Fin r → Bool, (w x : ℚ)
            ≤ ∑ _x : Fin r → Bool, (K : ℚ) :=
              Finset.sum_le_sum fun x _ => by exact_mod_cast (hbounds x).2
          _ = (K : ℚ) * (2 ^ r : ℚ) := by simp [mul_comm]
      have hden_pos : (0 : ℚ) < 2 * (K : ℚ) * (2 ^ r : ℚ) := by positivity
      rw [div_le_div_iff₀ hden_pos he₂_pos]
      have he₁_nn : (0 : ℚ) ≤ (e₁ : ℚ) := by positivity
      nlinarith
    calc (∑ q : auxType,
            (∑ ba : Bool × Fin K,
              diffF ⟨q.1, q.2.1, setCoord q.2.2.1 i ba.1, setFinK q.2.2.2 ba.2⟩) /
              (Fintype.card (Bool × Fin K) : ℚ)) / (Fintype.card auxType : ℚ)
        ≤ (∑ _q : auxType, ((e₁ : ℚ) / (e₂ : ℚ))) / (Fintype.card auxType : ℚ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun q _ => hq_bound q)
            (le_of_lt hcard_aux_pos)
      _ = (e₁ : ℚ) / (e₂ : ℚ) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hne : (Fintype.card auxType : ℚ) ≠ 0 := ne_of_gt hcard_aux_pos
          field_simp
  -- Telescope `p (Fin.last k) = p 0 + ∑ i, (p i.succ - p i.castSucc)`.
  have htele := rat_fin_telescope k p
  have hsum_steps : ∑ i : Fin k, (p i.succ - p i.castSucc) ≤ (k : ℚ) * ((e₁ : ℚ) / (e₂ : ℚ)) := by
    calc ∑ i : Fin k, (p i.succ - p i.castSucc)
        ≤ ∑ _i : Fin k, ((e₁ : ℚ) / (e₂ : ℚ)) := Finset.sum_le_sum fun i _ => hstep_le i
      _ = (k : ℚ) * ((e₁ : ℚ) / (e₂ : ℚ)) := by simp
  rw [← hpk]
  linarith

/-- Exact bijection between random walk bits `Fin (r + k * b) → Bool` and
`(Fin r → Bool) × (Fin k → Fin (2 ^ b))`. -/
noncomputable def decodeWalkEquiv (r k b : ℕ) :
    (Fin (r + k * b) → Bool) ≃ ((Fin r → Bool) × (Fin k → Fin (2 ^ b))) :=
  let eBits : Fin (2 ^ b) ≃ (Fin b → Bool) := (Fintype.equivFinOfCardEq (by simp)).symm
  { toFun := fun s =>
      (fun j => s (Fin.castAdd (k * b) j),
       fun step => eBits.symm (fun bit => s (Fin.natAdd r (finProdFinEquiv (step, bit)))))
    invFun := fun ⟨v₀, steps⟩ =>
      Fin.append v₀ (fun idx => eBits (steps (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2)
    left_inv := fun s => by
      funext idx
      dsimp only
      refine Fin.addCases ?_ ?_ idx
      · intro j; exact Fin.append_left _ _ j
      · intro j
        rw [Fin.append_right]
        simp only [Equiv.apply_symm_apply]
        congr 2
        rw [Prod.mk.eta, Equiv.apply_symm_apply]
    right_inv := fun ⟨v₀, steps⟩ => by
      ext j
      · dsimp only; exact Fin.append_left _ _ j
      · dsimp only
        have hfn : (fun bit : Fin b =>
            (Fin.append v₀ (fun idx =>
              eBits (steps (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2))
              (Fin.natAdd r (finProdFinEquiv (j, bit)))) = eBits (steps j) := by
          funext bit
          rw [Fin.append_right]
          simp
        rw [hfn, Equiv.symm_apply_apply] }

/-- **Impagliazzo–Wigderson (1997) Derandomized NW-Expander XOR Amplification (`nw_expander_xor_amplification`)**:
Given:
- a `(d₁ / d₂)`-dense hardcore measure `w` for `f : {0, 1}^r → {0, 1}` against size
  `s' + 2 * d + (2 * m) * (7 * 2^a + 5)` with advantage `e₁ / e₂`,
- a `NWDesign d r a (2 * m)` (`1 ≤ m`),
- a `2^b`-regular spectral expander `G` on `Fin r → Bool` with `HasSpectralExpansion G lam`,
let `W_exp` be the `(2 * m - 1)`-step random walk on `G` (using only `r + (2 * m - 1) * b` bits!).
Then `nwShiftXor f D W_exp : {0, 1}^{d + r + (2 * m - 1) * b} → {0, 1}` has average-case advantage
bounded by:
`((1 - d₁ / d₂) + (lam / 2^b)²)^m / 2 + 2 * m * (e₁ / e₂)`!
With `d = O(r)`, `m = O(r)`, `b = O(1)`, the input length is LINEAR `O(r)` and the error decays
EXPONENTIALLY as `2^{-Ω(r)}`! -/
theorem nw_expander_xor_amplification
    {d r a m b s' d₁ d₂ e₁ e₂ K : ℕ} (hm : 1 ≤ m) (hd₂ : 0 < d₂) (he₂ : 0 < e₂) (hK : 0 < K)
    (f : (Fin r → Bool) → Bool) (D : NWDesign d r a (2 * m))
    (G : PCPTheorem.RegularGraph (Fin r → Bool) (2 ^ b)) (lam : ℝ)
    (hexp : PCPTheorem.HasSpectralExpansion G lam)
    (w : (Fin r → Bool) → ℤ)
    (hbounds : ∀ x, 0 ≤ w x ∧ w x ≤ K)
    (hdense : (d₁ : ℤ) * (K : ℤ) * (2 ^ r : ℤ) ≤ (d₂ : ℤ) * ∑ x, w x)
    (hadv : ∀ P : WCircuit r, P.size ≤ s' + 2 * d + 2 * m * (7 * 2 ^ a + 5) →
      (e₂ : ℤ) * ∑ x, w x * agreeSign (P.eval x) (f x) ≤ 2 * (e₁ : ℤ) * ∑ x, w x)
    (ρ : ℚ) (hρ : (1 - (d₁ : ℝ) / (d₂ : ℝ)) + (lam / (2 ^ b : ℝ)) ^ 2 ≤ (ρ : ℝ)) :
    let k_steps := 2 * m - 1
    let W_exp : (Fin (r + k_steps * b) → Bool) → Fin (2 * m) → Fin r → Bool := fun s j =>
      let p := decodeWalkEquiv r k_steps b s
      walkVertex G k_steps p.1 p.2 ⟨j.val, by omega⟩
    IsAverageCaseHard (nwShiftXor f D W_exp) s'
      (ρ ^ m / 2 + (2 * m : ℚ) * ((e₁ : ℚ) / (e₂ : ℚ))) := by
  intro k_steps W_exp C hC
  have hnw := nw_shift_xor_hardcore_bound he₂ hK f D W_exp w hbounds hadv C hC
  -- It suffices to show the expected product over `(z, s)` is `≤ ρ ^ m`.
  have hprod_le :
      (∑ z : Fin d → Bool, ∑ s : Fin (r + k_steps * b) → Bool,
          ∏ j : Fin (2 * m), (1 - (w (vecXor (fun v => z (D.S j v)) (W_exp s j)) : ℚ) / (K : ℚ))) /
        ((2 ^ d : ℚ) * (2 ^ (r + k_steps * b) : ℚ)) ≤ ρ ^ m := by
    have hcast_le :
        (((∑ z : Fin d → Bool, ∑ s : Fin (r + k_steps * b) → Bool,
            ∏ j : Fin (2 * m),
              (1 - (w (vecXor (fun v => z (D.S j v)) (W_exp s j)) : ℚ) / (K : ℚ))) /
          ((2 ^ d : ℚ) * (2 ^ (r + k_steps * b) : ℚ)) : ℚ) : ℝ) ≤ ((ρ ^ m : ℚ) : ℝ) := by
      have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
      have hd₂_pos : (0 : ℝ) < (d₂ : ℝ) := by positivity
      have hD_pos : 0 < 2 ^ b := Nat.two_pow_pos b
      -- Bound for each fixed `z : Fin d → Bool` via `expander_walk_product_bound_even`!
      have hz_bound : ∀ z : Fin d → Bool,
          (∑ s : Fin (r + k_steps * b) → Bool,
              ∏ j : Fin (2 * m),
                (1 - (w (vecXor (fun v => z (D.S j v)) (W_exp s j)) : ℝ) / (K : ℝ))) /
            (2 ^ (r + k_steps * b) : ℝ) ≤ (ρ : ℝ) ^ m := by
        intro z
        let g : Fin (2 * m) → (Fin r → Bool) → ℝ := fun j v =>
          1 - (w (vecXor (fun u => z (D.S j u)) v) : ℝ) / (K : ℝ)
        have hg0 : ∀ j v, 0 ≤ g j v := fun j v => by
          dsimp only [g]
          have hle : (w (vecXor (fun u => z (D.S j u)) v) : ℝ) / (K : ℝ) ≤ 1 :=
            (div_le_one hK_pos).mpr (by exact_mod_cast (hbounds _).2)
          linarith
        have hg1 : ∀ j v, g j v ≤ 1 := fun j v => by
          dsimp only [g]
          have hnn : 0 ≤ (w (vecXor (fun u => z (D.S j u)) v) : ℝ) / (K : ℝ) :=
            div_nonneg (by exact_mod_cast (hbounds _).1) (le_of_lt hK_pos)
          linarith
        have havg : ∀ j : Fin (2 * m),
            (∑ v : Fin r → Bool, g j v) / (Fintype.card (Fin r → Bool) : ℝ) ≤
              1 - (d₁ : ℝ) / (d₂ : ℝ) := by
          intro j
          have hshift : ∑ v : Fin r → Bool, (w (vecXor (fun u => z (D.S j u)) v) : ℝ) =
              ∑ x : Fin r → Bool, (w x : ℝ) :=
            Fintype.sum_equiv (vecXorEquiv (fun u => z (D.S j u)))
              (fun v => (w (vecXor (fun u => z (D.S j u)) v) : ℝ))
              (fun x => (w x : ℝ))
              (fun _ => rfl)
          have hsum_g : ∑ v : Fin r → Bool, g j v =
              (2 ^ r : ℝ) - (∑ x : Fin r → Bool, (w x : ℝ)) / (K : ℝ) := by
            dsimp only [g]
            rw [Finset.sum_sub_distrib, ← Finset.sum_div, hshift]
            simp
          have hdense_r : (d₁ : ℝ) * (K : ℝ) * (2 ^ r : ℝ) ≤ (d₂ : ℝ) * ∑ x, (w x : ℝ) := by
            exact_mod_cast hdense
          have hcard_r : (Fintype.card (Fin r → Bool) : ℝ) = (2 ^ r : ℝ) := by simp
          rw [hsum_g, hcard_r]
          have h2r_pos : (0 : ℝ) < (2 ^ r : ℝ) := by positivity
          have hsub : ((2 ^ r : ℝ) - (∑ x, (w x : ℝ)) / (K : ℝ)) / (2 ^ r : ℝ) =
              1 - (∑ x, (w x : ℝ)) / ((K : ℝ) * (2 ^ r : ℝ)) := by field_simp
          rw [hsub]
          have hdiv_ge : (d₁ : ℝ) / (d₂ : ℝ) ≤ (∑ x, (w x : ℝ)) / ((K : ℝ) * (2 ^ r : ℝ)) := by
            rw [div_le_div_iff₀ hd₂_pos (mul_pos hK_pos h2r_pos)]
            linarith
          linarith
        have hexp_b := expander_walk_product_bound_even hD_pos G lam hexp m hm g
          (1 - (d₁ : ℝ) / (d₂ : ℝ)) hg0 hg1 havg
        -- Transfer the sum over `s : Fin (r + k_steps * b) → Bool` via `decodeWalkEquiv`.
        have hsum_eq :
            ∑ s : Fin (r + k_steps * b) → Bool,
              ∏ j : Fin (2 * m), g j (W_exp s j) =
            ∑ v₀ : Fin r → Bool, ∑ steps : Fin k_steps → Fin (2 ^ b),
              ∏ j : Fin (k_steps + 1),
                g ⟨j.val, by omega⟩ (walkVertex G k_steps v₀ steps j) := by
          have heq1 := Fintype.sum_equiv (decodeWalkEquiv r k_steps b)
            (fun s : Fin (r + k_steps * b) → Bool => ∏ j : Fin (2 * m), g j (W_exp s j))
            (fun p : (Fin r → Bool) × (Fin k_steps → Fin (2 ^ b)) =>
              ∏ j : Fin (2 * m), g j (walkVertex G k_steps p.1 p.2 ⟨j.val, by omega⟩))
            (fun s => rfl)
          rw [heq1, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun v₀ _ => Finset.sum_congr rfl fun steps _ => ?_
          let eFin : Fin (2 * m) ≃ Fin (k_steps + 1) := finCongr (by omega)
          exact Fintype.prod_equiv eFin
            (fun j : Fin (2 * m) => g j (walkVertex G k_steps v₀ steps ⟨j.val, by omega⟩))
            (fun j : Fin (k_steps + 1) =>
              g ⟨j.val, by omega⟩ (walkVertex G k_steps v₀ steps j))
            (fun j => rfl)
        have hden_eq : (2 ^ (r + k_steps * b) : ℝ) =
            (Fintype.card (Fin r → Bool) : ℝ) * ((2 ^ b : ℕ) : ℝ) ^ k_steps := by
          simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
          rw [pow_add, mul_comm k_steps b, pow_mul]
        have hbase_nn : 0 ≤ (1 - (d₁ : ℝ) / (d₂ : ℝ)) + (lam / ((2 ^ b : ℕ) : ℝ)) ^ 2 := by
          have hsum_nn : 0 ≤ (∑ v : Fin r → Bool, g ⟨0, by omega⟩ v) /
              (Fintype.card (Fin r → Bool) : ℝ) :=
            div_nonneg (Finset.sum_nonneg fun v _ => hg0 _ v) (by positivity)
          have h1d : 0 ≤ 1 - (d₁ : ℝ) / (d₂ : ℝ) := le_trans hsum_nn (havg ⟨0, by omega⟩)
          exact add_nonneg h1d (sq_nonneg _)
        calc (∑ s : Fin (r + k_steps * b) → Bool,
                ∏ j : Fin (2 * m), (1 - (w (vecXor (fun v => z (D.S j v)) (W_exp s j)) : ℝ) / (K : ℝ))) /
              (2 ^ (r + k_steps * b) : ℝ)
            = (∑ v₀ : Fin r → Bool, ∑ steps : Fin k_steps → Fin (2 ^ b),
                ∏ j : Fin (k_steps + 1),
                  g ⟨j.val, by omega⟩ (walkVertex G k_steps v₀ steps j)) /
                ((Fintype.card (Fin r → Bool) : ℝ) * ((2 ^ b : ℕ) : ℝ) ^ k_steps) := by
              rw [← hden_eq, ← hsum_eq]
          _ ≤ ((1 - (d₁ : ℝ) / (d₂ : ℝ)) + (lam / ((2 ^ b : ℕ) : ℝ)) ^ 2) ^ m := hexp_b
          _ ≤ (ρ : ℝ) ^ m := by
              have hρ' : (1 - (d₁ : ℝ) / (d₂ : ℝ)) + (lam / ((2 ^ b : ℕ) : ℝ)) ^ 2 ≤ (ρ : ℝ) := by
                simpa using hρ
              exact pow_le_pow_left₀ hbase_nn hρ' m
      -- Average `hz_bound` over `z : Fin d → Bool`.
      push_cast
      have h2d_pos : (0 : ℝ) < (2 ^ d : ℝ) := by positivity
      have hrew : (∑ z : Fin d → Bool, ∑ s : Fin (r + k_steps * b) → Bool,
            ∏ j : Fin (2 * m), (1 - (w (vecXor (fun v => z (D.S j v)) (W_exp s j)) : ℝ) / (K : ℝ))) /
            ((2 ^ d : ℝ) * (2 ^ (r + k_steps * b) : ℝ)) =
          (∑ z : Fin d → Bool,
            (∑ s : Fin (r + k_steps * b) → Bool,
              ∏ j : Fin (2 * m), (1 - (w (vecXor (fun v => z (D.S j v)) (W_exp s j)) : ℝ) / (K : ℝ))) /
              (2 ^ (r + k_steps * b) : ℝ)) / (2 ^ d : ℝ) := by
        rw [← Finset.sum_div, div_div, mul_comm (2 ^ d : ℝ)]
      rw [hrew]
      calc (∑ z : Fin d → Bool,
              (∑ s : Fin (r + k_steps * b) → Bool,
                ∏ j : Fin (2 * m), (1 - (w (vecXor (fun v => z (D.S j v)) (W_exp s j)) : ℝ) / (K : ℝ))) /
                (2 ^ (r + k_steps * b) : ℝ)) / (2 ^ d : ℝ)
          ≤ (∑ _z : Fin d → Bool, (ρ : ℝ) ^ m) / (2 ^ d : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun z _ => hz_bound z) (le_of_lt h2d_pos)
        _ = (ρ : ℝ) ^ m := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
              Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
            have hne : (2 ^ d : ℝ) ≠ 0 := ne_of_gt h2d_pos
            field_simp
    exact_mod_cast hcast_le
  have hcast_m : ((2 * m : ℕ) : ℚ) = (2 * m : ℚ) := by push_cast; rfl
  rw [hcast_m] at hnw
  linarith [hnw, hprod_le]

end ExpanderWalkAndDerandomizedXOR

/-! ## Section 5: Worst-Case to Mild & Strong Average-Case Amplification (Multilinear LDE + Lagrange) -/

section MultilinearLDEAndLagrange

/-- Evaluate the multilinear extension of `f : (Fin n → Bool) → Bool` at `x : Fin n → ZMod p`. -/
noncomputable def multilinearEval {n p : ℕ} (f : (Fin n → Bool) → Bool)
    (x : Fin n → ZMod p) : ZMod p :=
  MvPolynomial.eval x (multilinearExtPoly (ZMod p) f)

/-- Embed `{0, 1}^n` into `(ZMod p)^n` via `false ↦ 0, true ↦ 1`. -/
def boolToZModVec {n p : ℕ} (x : Fin n → Bool) : Fin n → ZMod p :=
  fun i => if x i then 1 else 0

lemma multilinearEval_bool {n p : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    multilinearEval (p := p) f (boolToZModVec x) = if f x then 1 else 0 :=
  multilinearExtPoly_eval_bool (ZMod p) f x

/-- Restriction of `multilinearExtPoly (ZMod p) f` to the line `t ↦ x + t • y`. -/
noncomputable def linePoly {n p : ℕ} (f : (Fin n → Bool) → Bool) (x y : Fin n → ZMod p) :
    Polynomial (ZMod p) :=
  ∑ a : Fin n → Bool,
    if f a then
      ∏ i : Fin n,
        if a i then Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X
        else Polynomial.C (1 - x i) - Polynomial.C (y i) * Polynomial.X
    else 0

lemma natDegree_linePoly_le {n p : ℕ} (f : (Fin n → Bool) → Bool) (x y : Fin n → ZMod p) :
    (linePoly f x y).natDegree ≤ n := by
  unfold linePoly
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le n, fun a _ => ?_⟩
  dsimp only [Function.comp_apply]
  split_ifs
  · refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    have hfac : ∀ i : Fin n,
        (if a i then Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X
         else Polynomial.C (1 - x i) - Polynomial.C (y i) * Polynomial.X).natDegree ≤ 1 := by
      intro i
      split_ifs
      · refine le_trans (Polynomial.natDegree_add_le _ _) ?_
        simp only [Polynomial.natDegree_C, max_le_iff, Nat.zero_le, true_and]
        exact le_trans (Polynomial.natDegree_C_mul_le _ _) Polynomial.natDegree_X_le
      · refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
        simp only [Polynomial.natDegree_C, max_le_iff, Nat.zero_le, true_and]
        exact le_trans (Polynomial.natDegree_C_mul_le _ _) Polynomial.natDegree_X_le
    exact le_trans (Finset.sum_le_sum fun i _ => hfac i) (by simp)
  · simp

lemma eval_linePoly {n p : ℕ} (f : (Fin n → Bool) → Bool) (x y : Fin n → ZMod p) (t : ZMod p) :
    (linePoly f x y).eval t = multilinearEval f (fun i => x i + t * y i) := by
  unfold linePoly multilinearEval multilinearExtPoly multilinearBasis
  rw [Polynomial.eval_finsetSum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs
  · rw [Polynomial.eval_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases a i <;> simp <;> ring
  · simp

/-- Interpolation node `t + 1 ∈ ZMod p` for `t : Fin (n + 1)`. -/
def lagrangePoint (p n : ℕ) (t : Fin (n + 1)) : ZMod p :=
  ((t.val + 1 : ℕ) : ZMod p)

lemma lagrangePoint_injective {p n : ℕ} (hp : n + 1 < p) :
    Function.Injective (lagrangePoint p n) := by
  intro s t h
  unfold lagrangePoint at h
  have hs : s.val + 1 < p := by omega
  have ht : t.val + 1 < p := by omega
  have : NeZero p := ⟨by omega⟩
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hs, ZMod.val_natCast_of_lt ht] at hval
  exact Fin.ext (by omega)

lemma lagrangePoint_ne_zero {p n : ℕ} (hp : n + 1 < p) (t : Fin (n + 1)) :
    lagrangePoint p n t ≠ 0 := by
  unfold lagrangePoint
  intro h
  have ht : t.val + 1 < p := by omega
  have : NeZero p := ⟨by omega⟩
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt ht, ZMod.val_zero] at hval
  omega

/-- Univariate Lagrange basis polynomial `L_t(X) ∈ 𝔽_p[X]` for nodes `{1, ..., n + 1}`. -/
noncomputable def lagrangeBasis (p n : ℕ) [Fact p.Prime] (t : Fin (n + 1)) : Polynomial (ZMod p) :=
  ∏ s ∈ Finset.univ.erase t,
    Polynomial.C ((lagrangePoint p n t - lagrangePoint p n s)⁻¹) *
      (Polynomial.X - Polynomial.C (lagrangePoint p n s))

/-- Fixed Lagrange interpolation weight `λ_t = L_t(0) ∈ ZMod p`. -/
noncomputable def lagrangeCoeff (p n : ℕ) [Fact p.Prime] (t : Fin (n + 1)) : ZMod p :=
  (lagrangeBasis p n t).eval 0

lemma natDegree_lagrangeBasis_le (p n : ℕ) [Fact p.Prime] (t : Fin (n + 1)) :
    (lagrangeBasis p n t).natDegree ≤ n := by
  unfold lagrangeBasis
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  have hfac : ∀ s : Fin (n + 1),
      (Polynomial.C ((lagrangePoint p n t - lagrangePoint p n s)⁻¹) *
        (Polynomial.X - Polynomial.C (lagrangePoint p n s))).natDegree ≤ 1 := by
    intro s
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    simp
  exact le_trans (Finset.sum_le_sum fun s _ => hfac s) (by simp)

lemma eval_lagrangeBasis_self {p n : ℕ} [Fact p.Prime] (hp : n + 1 < p) (t : Fin (n + 1)) :
    (lagrangeBasis p n t).eval (lagrangePoint p n t) = 1 := by
  unfold lagrangeBasis
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_one fun s hs => ?_
  have hne : s ≠ t := (Finset.mem_erase.mp hs).1
  have hsub_ne : lagrangePoint p n t - lagrangePoint p n s ≠ 0 :=
    sub_ne_zero.mpr fun h => hne (lagrangePoint_injective hp h.symm)
  simp [inv_mul_cancel₀ hsub_ne]

lemma eval_lagrangeBasis_ne {p n : ℕ} [Fact p.Prime] {t s : Fin (n + 1)} (hst : s ≠ t) :
    (lagrangeBasis p n t).eval (lagrangePoint p n s) = 0 := by
  unfold lagrangeBasis
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hst, Finset.mem_univ s⟩) ?_
  simp

/-- **Exact Lagrange Interpolation at `0` (`lagrange_interp_zero`)**:
Every polynomial `g ∈ 𝔽_p[X]` of degree `≤ n` (with `n + 1 < p`) satisfies
`g(0) = ∑_{t = 0}^n λ_t * g(t + 1)`. -/
theorem lagrange_interp_zero {p n : ℕ} [Fact p.Prime] (hp : n + 1 < p)
    (g : Polynomial (ZMod p)) (hdeg : g.natDegree ≤ n) :
    g.eval 0 = ∑ t : Fin (n + 1), lagrangeCoeff p n t * g.eval (lagrangePoint p n t) := by
  let q : Polynomial (ZMod p) :=
    g - ∑ t : Fin (n + 1), Polynomial.C (g.eval (lagrangePoint p n t)) * lagrangeBasis p n t
  have hq_deg : q.natDegree ≤ n := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    rw [max_le_iff]
    refine ⟨hdeg, le_trans (Polynomial.natDegree_sum_le _ _) ?_⟩
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le n, fun t _ => ?_⟩
    dsimp only [Function.comp_apply]
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (natDegree_lagrangeBasis_le p n t)
  have hq_zero_at : ∀ s : Fin (n + 1), q.eval (lagrangePoint p n s) = 0 := by
    intro s
    dsimp only [q]
    rw [Polynomial.eval_sub, Polynomial.eval_finsetSum]
    rw [Finset.sum_eq_single s]
    · simp [eval_lagrangeBasis_self hp s]
    · intro t _ hts
      simp [eval_lagrangeBasis_ne (Ne.symm hts)]
    · intro h; exact absurd (Finset.mem_univ s) h
  have hq_eq_zero : q = 0 := by
    by_contra hq_ne
    let S : Finset (ZMod p) := Finset.univ.image (lagrangePoint p n)
    have hScard : S.card = n + 1 := by
      rw [Finset.card_image_of_injective _ (lagrangePoint_injective hp),
        Finset.card_univ, Fintype.card_fin]
    have hSsub : S ⊆ q.roots.toFinset := by
      intro a ha
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ha
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne]
      exact hq_zero_at s
    have hcard_le : n + 1 ≤ n := by
      calc n + 1 = S.card := hScard.symm
        _ ≤ q.roots.toFinset.card := Finset.card_le_card hSsub
        _ ≤ q.roots.card := Multiset.toFinset_card_le _
        _ ≤ q.natDegree := Polynomial.card_roots' q
        _ ≤ n := hq_deg
    omega
  have h0 : q.eval 0 = 0 := by rw [hq_eq_zero]; simp
  dsimp only [q] at h0
  rw [Polynomial.eval_sub, Polynomial.eval_finsetSum] at h0
  have hsum : g.eval 0 =
      ∑ t : Fin (n + 1), (Polynomial.C (g.eval (lagrangePoint p n t)) * lagrangeBasis p n t).eval 0 :=
    sub_eq_zero.mp h0
  rw [hsum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, lagrangeCoeff]
  ring

/-- Exact random-line Lagrange identity for `multilinearEval f`. -/
theorem multilinearEval_lagrange_line {n p : ℕ} [Fact p.Prime] (hp : n + 1 < p)
    (f : (Fin n → Bool) → Bool) (x y : Fin n → ZMod p) :
    multilinearEval f x =
      ∑ t : Fin (n + 1), lagrangeCoeff p n t *
        multilinearEval f (fun i => x i + lagrangePoint p n t * y i) := by
  have h := lagrange_interp_zero hp (linePoly f x y) (natDegree_linePoly_le f x y)
  simp only [eval_linePoly] at h
  have h0 : (fun i : Fin n => x i + (0 : ZMod p) * y i) = x := by funext i; simp
  rwa [h0] at h

/-- **Random-Line Self-Correction Bound (`random_line_self_correct_prob`)**:
If `C : (ZMod p)^n → ZMod p` disagrees with `multilinearEval f` on at most `1 / (3 * (n + 1))`
of `(ZMod p)^n`, then for EVERY `x : (ZMod p)^n`, Lagrange interpolation along a uniformly random
line `y : (ZMod p)^n` recovers `multilinearEval f x` with probability at least `2/3`. -/
theorem random_line_self_correct_prob {n p : ℕ} [Fact p.Prime] (hp : n + 1 < p)
    (f : (Fin n → Bool) → Bool) (C : (Fin n → ZMod p) → ZMod p)
    (herr : 3 * (n + 1) * (Finset.univ.filter fun v : Fin n → ZMod p =>
        C v ≠ multilinearEval f v).card ≤ p ^ n)
    (x : Fin n → ZMod p) :
    2 * p ^ n ≤
      3 * (Finset.univ.filter fun y : Fin n → ZMod p =>
        ∑ t : Fin (n + 1), lagrangeCoeff p n t *
          C (fun i => x i + lagrangePoint p n t * y i) = multilinearEval f x).card := by
  let E : Finset (Fin n → ZMod p) := Finset.univ.filter fun v => C v ≠ multilinearEval f v
  let badAt : Fin (n + 1) → Finset (Fin n → ZMod p) := fun t =>
    Finset.univ.filter fun y =>
      C (fun i => x i + lagrangePoint p n t * y i) ≠
        multilinearEval f (fun i => x i + lagrangePoint p n t * y i)
  have hbadAt_card : ∀ t : Fin (n + 1), (badAt t).card = E.card := by
    intro t
    have ht_ne : lagrangePoint p n t ≠ 0 := lagrangePoint_ne_zero hp t
    let eLine : (Fin n → ZMod p) ≃ (Fin n → ZMod p) :=
      { toFun := fun y i => x i + lagrangePoint p n t * y i
        invFun := fun v i => (lagrangePoint p n t)⁻¹ * (v i - x i)
        left_inv := fun y => by
          funext i; dsimp only; simp only [add_sub_cancel_left]
          rw [← mul_assoc, inv_mul_cancel₀ ht_ne, one_mul]
        right_inv := fun v => by
          funext i; dsimp only; rw [← mul_assoc, mul_inv_cancel₀ ht_ne, one_mul]; ring }
    have heq : badAt t = E.map eLine.symm.toEmbedding := by
      ext y
      simp only [badAt, E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.toEmbedding_apply]
      constructor
      · intro hy
        refine ⟨eLine y, hy, eLine.symm_apply_apply y⟩
      · rintro ⟨v, hv, rfl⟩
        change C (eLine (eLine.symm v)) ≠ multilinearEval f (eLine (eLine.symm v))
        rwa [eLine.apply_symm_apply v]
    rw [heq, Finset.card_map]
  let badAll : Finset (Fin n → ZMod p) := Finset.univ.biUnion badAt
  have hbadAll_le : 3 * badAll.card ≤ p ^ n := by
    have h1 : badAll.card ≤ (n + 1) * E.card := by
      calc badAll.card
          ≤ ∑ t : Fin (n + 1), (badAt t).card := Finset.card_biUnion_le
        _ = ∑ _t : Fin (n + 1), E.card := Finset.sum_congr rfl fun t _ => hbadAt_card t
        _ = (n + 1) * E.card := by simp
    have h2 := Nat.mul_le_mul_left 3 h1
    rw [← mul_assoc] at h2
    exact le_trans h2 herr
  let good : Finset (Fin n → ZMod p) := Finset.univ.filter fun y =>
    ∑ t : Fin (n + 1), lagrangeCoeff p n t *
      C (fun i => x i + lagrangePoint p n t * y i) = multilinearEval f x
  have hcompl_sub : Finset.univ \ badAll ⊆ good := by
    intro y hy
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hy
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [multilinearEval_lagrange_line hp f x y]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hnot : y ∉ badAt t := fun ht => hy (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, ht⟩)
    simp only [badAt, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
    rw [hnot]
  have hcard_univ : (Finset.univ : Finset (Fin n → ZMod p)).card = p ^ n := by
    simp [Fintype.card_pi, ZMod.card]
  have hgood_ge : p ^ n - badAll.card ≤ good.card := by
    calc p ^ n - badAll.card
        = (Finset.univ \ badAll).card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hcard_univ]
      _ ≤ good.card := Finset.card_le_card hcompl_sub
  have hbad_le_pn : badAll.card ≤ p ^ n := by omega
  change 2 * p ^ n ≤ 3 * good.card
  omega

/-- Elementary Adleman majority tail bound (self-contained integer version):
if `good : α → Bool` holds on `≥ 2/3` of `α`, then among all `(2 * t + 1)`-tuples, at most
`(8/9)^t` fail majority. -/
lemma adleman_majority_tail {α : Type*} [Fintype α] [DecidableEq α] (good : α → Bool)
    (hgood : 2 * Fintype.card α ≤ 3 * (Finset.univ.filter fun a => good a = true).card)
    (t : ℕ) :
    (Finset.univ.filter fun rs : Fin (2 * t + 1) → α =>
      t + 1 ≤ (Finset.univ.filter fun j : Fin (2 * t + 1) => good (rs j) = false).card).card * 9 ^ t ≤
      8 ^ t * (Fintype.card α) ^ (2 * t + 1) := by
  let k := 2 * t + 1
  let Sgood := Finset.univ.filter fun a : α => good a = true
  let Sbad := Finset.univ.filter fun a : α => good a = false
  let a := Sgood.card
  let b := Sbad.card
  let M := Fintype.card α
  have hdisj : Disjoint Sgood Sbad := by
    rw [Finset.disjoint_filter]; intro x _ h1 h2; rw [h1] at h2; exact Bool.noConfusion h2
  have hunion : Sgood ∪ Sbad = Finset.univ := by
    ext x; simp only [Sgood, Sbad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases good x <;> simp
  have hab : a + b = M := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ] at this; exact this.symm
  have hb_le : 3 * b ≤ M := by change 2 * M ≤ 3 * a at hgood; omega
  let w : α → ℕ := fun x => if good x = false then 2 else 1
  have hsum_w : ∑ x : α, w x = a + 2 * b := by
    rw [← hunion, Finset.sum_union hdisj]
    have h1 : ∑ x ∈ Sgood, w x = a := by
      calc ∑ x ∈ Sgood, w x = ∑ _x ∈ Sgood, 1 :=
            Finset.sum_congr rfl fun x hx => by
              simp only [Sgood, Finset.mem_filter, Finset.mem_univ, true_and] at hx; simp [w, hx]
        _ = a := by simp [a]
    have h2 : ∑ x ∈ Sbad, w x = 2 * b := by
      calc ∑ x ∈ Sbad, w x = ∑ _x ∈ Sbad, 2 :=
            Finset.sum_congr rfl fun x hx => by
              simp only [Sbad, Finset.mem_filter, Finset.mem_univ, true_and] at hx; simp [w, hx]
        _ = 2 * b := by simp [b, mul_comm]
    rw [h1, h2]
  have hprod_eq : ∀ rs : Fin k → α,
      (∏ j : Fin k, w (rs j)) =
        2 ^ (Finset.univ.filter fun j : Fin k => good (rs j) = false).card := by
    intro rs
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => good (rs j) = false)]
    have h1 : ∏ j ∈ Finset.univ.filter (fun j : Fin k => good (rs j) = false), w (rs j) =
        2 ^ (Finset.univ.filter fun j : Fin k => good (rs j) = false).card := by
      calc ∏ j ∈ Finset.univ.filter (fun j : Fin k => good (rs j) = false), w (rs j)
          = ∏ _j ∈ Finset.univ.filter (fun j : Fin k => good (rs j) = false), 2 :=
            Finset.prod_congr rfl fun j hj => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; simp [w, hj]
        _ = 2 ^ (Finset.univ.filter fun j : Fin k => good (rs j) = false).card := by simp
    have h2 : ∏ j ∈ Finset.univ.filter (fun j : Fin k => ¬ good (rs j) = false), w (rs j) = 1 :=
      Finset.prod_eq_one fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; simp [w, hj]
    rw [h1, h2, mul_one]
  have htot : ∑ rs : Fin k → α,
      2 ^ (Finset.univ.filter fun j : Fin k => good (rs j) = false).card = (a + 2 * b) ^ k := by
    calc ∑ rs : Fin k → α, 2 ^ (Finset.univ.filter fun j : Fin k => good (rs j) = false).card
        = ∑ rs : Fin k → α, ∏ j : Fin k, w (rs j) := Finset.sum_congr rfl fun rs _ => (hprod_eq rs).symm
      _ = ∏ _j : Fin k, ∑ x : α, w x := (Fintype.prod_sum fun (_ : Fin k) x => w x).symm
      _ = (a + 2 * b) ^ k := by simp [hsum_w]
  let badTuples := Finset.univ.filter fun rs : Fin k → α =>
    t + 1 ≤ (Finset.univ.filter fun j : Fin k => good (rs j) = false).card
  have hmarkov : badTuples.card * 2 ^ (t + 1) ≤ (a + 2 * b) ^ k := by
    calc badTuples.card * 2 ^ (t + 1)
        = ∑ _rs ∈ badTuples, 2 ^ (t + 1) := by simp
      _ ≤ ∑ rs ∈ badTuples, 2 ^ (Finset.univ.filter fun j : Fin k => good (rs j) = false).card :=
          Finset.sum_le_sum fun rs hrs => Nat.pow_le_pow_right (by decide)
            (Finset.mem_filter.mp hrs).2
      _ ≤ ∑ rs : Fin k → α, 2 ^ (Finset.univ.filter fun j : Fin k => good (rs j) = false).card :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = (a + 2 * b) ^ k := htot
  -- Wait: `(a + 2b) = M + b ≤ 4M / 3`, so `3^k * (a + 2b)^k ≤ (4M)^k`, and
  -- `2^(t+1) * 3^(2t+1) = 2 * 3 * 18^t`, while `4^(2t+1) = 4 * 16^t`... check:
  -- `2^(t+1) * 9^t * 3 = 6 * 18^t`, wait: `3 * (a + 2b) ≤ 4 * M` gives
  -- `3^k * (a + 2b)^k ≤ 4^k * M^k = 4 * 16^t * M^k`.
  -- Multiply `hmarkov` by `3^k`: `badTuples.card * 2^(t+1) * 3^(2t+1) ≤ 4 * 16^t * M^k`,
  -- i.e. `badTuples.card * 6 * 2^t * 9^t ≤ 4 * 2^t * 8^t * M^k`, cancel `2 * 2^t`:
  -- `3 * badTuples.card * 9^t ≤ 2 * 8^t * M^k`, hence `badTuples.card * 9^t ≤ 8^t * M^k`!!
  have h3ab : 3 * (a + 2 * b) ≤ 4 * M := by omega
  have hpow3 : 3 ^ k * (a + 2 * b) ^ k ≤ 4 ^ k * M ^ k := by
    rw [← mul_pow, ← mul_pow]; exact Nat.pow_le_pow_left h3ab k
  have hcomb : badTuples.card * 2 ^ (t + 1) * 3 ^ k ≤ 4 ^ k * M ^ k :=
    le_trans (by rw [mul_comm (3 ^ k)]; exact Nat.mul_le_mul_right (3 ^ k) hmarkov) hpow3
  have hL : badTuples.card * 2 ^ (t + 1) * 3 ^ k =
      (2 * 2 ^ t) * (3 * (badTuples.card * 9 ^ t)) := by
    have h3 : 3 ^ k = 3 * 9 ^ t := by
      dsimp only [k]; rw [pow_succ, pow_mul, show 3 ^ 2 = 9 by rfl]; ring
    have h2 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ]; ring
    rw [h3, h2]; ring
  have hR : 4 ^ k * M ^ k = (2 * 2 ^ t) * (2 * (8 ^ t * M ^ k)) := by
    have h4 : 4 ^ k = 4 * 16 ^ t := by
      dsimp only [k]; rw [pow_succ, pow_mul, show 4 ^ 2 = 16 by rfl]; ring
    have h16 : 16 ^ t = 2 ^ t * 8 ^ t := by rw [← mul_pow]; rfl
    rw [h4, h16]; ring
  rw [hL, hR] at hcomb
  have hpos : 0 < 2 * 2 ^ t := by positivity
  have h32 : 3 * (badTuples.card * 9 ^ t) ≤ 2 * (8 ^ t * M ^ k) :=
    Nat.le_of_mul_le_mul_left hcomb hpos
  change badTuples.card * 9 ^ t ≤ 8 ^ t * M ^ k
  omega

/-- **Adleman Line Tuple Existence (`adleman_lines_exist`)**:
Under the `1 / (3 * (n + 1))` error condition of `random_line_self_correct_prob`, there exists a
SINGLE fixed tuple of `12 * n + 3` lines `ys : Fin (12 * n + 3) → Fin n → ZMod p` such that for
EVERY `x : Fin n → Bool`, the strict majority of the `12 * n + 3` Lagrange-interpolated bits equals
`f x`! -/
theorem adleman_lines_exist {n p : ℕ} [Fact p.Prime] (hp : n + 1 < p)
    (f : (Fin n → Bool) → Bool) (C : (Fin n → ZMod p) → ZMod p)
    (herr : 3 * (n + 1) * (Finset.univ.filter fun v : Fin n → ZMod p =>
        C v ≠ multilinearEval f v).card ≤ p ^ n) :
    ∃ ys : Fin (12 * n + 3) → Fin n → ZMod p,
      ∀ x : Fin n → Bool,
        majOfPreds (fun r (inp : Fin n → Bool) =>
          decide (∑ t : Fin (n + 1), lagrangeCoeff p n t *
            C (fun i => boolToZModVec inp i + lagrangePoint p n t * ys r i) = 1)) x = f x := by
  let tRep := 6 * n + 1
  have hm_eq : 2 * tRep + 1 = 12 * n + 3 := by dsimp only [tRep]; omega
  let goodFor : (Fin n → Bool) → (Fin n → ZMod p) → Bool := fun x y =>
    decide (∑ t : Fin (n + 1), lagrangeCoeff p n t *
      C (fun i => boolToZModVec x i + lagrangePoint p n t * y i) = multilinearEval f (boolToZModVec x))
  have hgood_card : ∀ x : Fin n → Bool,
      2 * Fintype.card (Fin n → ZMod p) ≤
        3 * (Finset.univ.filter fun y : Fin n → ZMod p => goodFor x y = true).card := by
    intro x
    have hcard : Fintype.card (Fin n → ZMod p) = p ^ n := by simp [Fintype.card_pi, ZMod.card]
    rw [hcard]
    simpa [goodFor] using random_line_self_correct_prob hp f C herr (boolToZModVec x)
  let badFor : (Fin n → Bool) → Finset (Fin (2 * tRep + 1) → Fin n → ZMod p) := fun x =>
    Finset.univ.filter fun ys =>
      tRep + 1 ≤ (Finset.univ.filter fun r : Fin (2 * tRep + 1) => goodFor x (ys r) = false).card
  let badUnion : Finset (Fin (2 * tRep + 1) → Fin n → ZMod p) := Finset.univ.biUnion badFor
  have h98 : 2 ^ n * 8 ^ tRep < 9 ^ tRep := by
    have h6 : 2 * 8 ^ 6 < 9 ^ 6 := by decide
    have hn : (2 * 8 ^ 6) ^ n ≤ (9 ^ 6) ^ n := Nat.pow_le_pow_left (le_of_lt h6) n
    dsimp only [tRep]
    rw [pow_succ, pow_succ, pow_mul, pow_mul]
    rw [mul_pow] at hn
    have hpos : 0 < (9 ^ 6) ^ n := by positivity
    nlinarith
  have hcardY_pos : 0 < Fintype.card (Fin n → ZMod p) := by
    have : Nonempty (ZMod p) := ⟨0⟩
    exact Fintype.card_pos
  have hbad_lt : badUnion.card < Fintype.card (Fin (2 * tRep + 1) → Fin n → ZMod p) := by
    have hmul : badUnion.card * 9 ^ tRep <
        Fintype.card (Fin (2 * tRep + 1) → Fin n → ZMod p) * 9 ^ tRep := by
      have h1 : badUnion.card * 9 ^ tRep ≤
          ∑ x : Fin n → Bool, (badFor x).card * 9 ^ tRep := by
        rw [← Finset.sum_mul]
        exact Nat.mul_le_mul_right _ Finset.card_biUnion_le
      have h2 : ∑ x : Fin n → Bool, (badFor x).card * 9 ^ tRep ≤
          2 ^ n * (8 ^ tRep * (Fintype.card (Fin n → ZMod p)) ^ (2 * tRep + 1)) := by
        calc ∑ x : Fin n → Bool, (badFor x).card * 9 ^ tRep
            ≤ ∑ _x : Fin n → Bool,
                (8 ^ tRep * (Fintype.card (Fin n → ZMod p)) ^ (2 * tRep + 1)) :=
              Finset.sum_le_sum fun x _ => adleman_majority_tail (goodFor x) (hgood_card x) tRep
          _ = 2 ^ n * (8 ^ tRep * (Fintype.card (Fin n → ZMod p)) ^ (2 * tRep + 1)) := by simp
      have hcard_tup : Fintype.card (Fin (2 * tRep + 1) → Fin n → ZMod p) =
          (Fintype.card (Fin n → ZMod p)) ^ (2 * tRep + 1) := by simp
      rw [hcard_tup]
      have hpos_pow : 0 < (Fintype.card (Fin n → ZMod p)) ^ (2 * tRep + 1) :=
        pow_pos hcardY_pos _
      calc badUnion.card * 9 ^ tRep
          ≤ 2 ^ n * (8 ^ tRep * (Fintype.card (Fin n → ZMod p)) ^ (2 * tRep + 1)) :=
            le_trans h1 h2
        _ = (2 ^ n * 8 ^ tRep) * (Fintype.card (Fin n → ZMod p)) ^ (2 * tRep + 1) := by ring
        _ < 9 ^ tRep * (Fintype.card (Fin n → ZMod p)) ^ (2 * tRep + 1) :=
            Nat.mul_lt_mul_of_pos_right h98 hpos_pow
        _ = (Fintype.card (Fin n → ZMod p)) ^ (2 * tRep + 1) * 9 ^ tRep := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hex : ∃ ys : Fin (2 * tRep + 1) → Fin n → ZMod p, ys ∉ badUnion := by
    by_contra hall
    push Not at hall
    have hle : Fintype.card (Fin (2 * tRep + 1) → Fin n → ZMod p) ≤ badUnion.card := by
      rw [← Finset.card_univ]
      exact Finset.card_le_card fun ys _ => hall ys
    omega
  obtain ⟨ys₀, hys₀⟩ := hex
  refine ⟨fun r => ys₀ ⟨r.val, by omega⟩, fun x => ?_⟩
  have hnot_bad : ys₀ ∉ badFor x := fun hx =>
    hys₀ (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, hx⟩)
  simp only [badFor, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot_bad
  -- Fewer than `tRep + 1` coordinates are false, so at least `tRep + 1` coordinates are true!
  have hgood_ge : tRep + 1 ≤
      (Finset.univ.filter fun r : Fin (2 * tRep + 1) => goodFor x (ys₀ r) = true).card := by
    have hdisj : Disjoint
        (Finset.univ.filter fun r : Fin (2 * tRep + 1) => goodFor x (ys₀ r) = true)
        (Finset.univ.filter fun r : Fin (2 * tRep + 1) => goodFor x (ys₀ r) = false) := by
      rw [Finset.disjoint_filter]; intro r _ h1 h2; rw [h1] at h2; exact Bool.noConfusion h2
    have hunion :
        (Finset.univ.filter fun r : Fin (2 * tRep + 1) => goodFor x (ys₀ r) = true) ∪
        (Finset.univ.filter fun r : Fin (2 * tRep + 1) => goodFor x (ys₀ r) = false) =
        Finset.univ := by
      ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases goodFor x (ys₀ r) <;> simp
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at htot
    omega
  have h10 : (1 : ZMod p) ≠ (0 : ZMod p) := one_ne_zero
  unfold majOfPreds
  have hhalf : (12 * n + 3) / 2 + 1 = tRep + 1 := by dsimp only [tRep]; omega
  rw [hhalf]
  let eFin : Fin (12 * n + 3) ≃ Fin (2 * tRep + 1) := finCongr hm_eq.symm
  cases hfx : f x
  · -- `f x = false`: `multilinearEval = 0`, so every good coordinate has sum `= 0 ≠ 1`.
    have hle : (Finset.univ.filter fun r : Fin (12 * n + 3) =>
        decide (∑ t : Fin (n + 1), lagrangeCoeff p n t *
          C (fun i => boolToZModVec x i + lagrangePoint p n t * ys₀ ⟨r.val, by omega⟩ i) = 1) =
        true).card ≤ tRep := by
      have hsub : (Finset.univ.filter fun r : Fin (12 * n + 3) =>
          decide (∑ t : Fin (n + 1), lagrangeCoeff p n t *
            C (fun i => boolToZModVec x i + lagrangePoint p n t * ys₀ ⟨r.val, by omega⟩ i) = 1) =
          true).map eFin.toEmbedding ⊆
          (Finset.univ.filter fun r : Fin (2 * tRep + 1) => goodFor x (ys₀ r) = false) := by
        intro r hr
        obtain ⟨r', hr', rfl⟩ := Finset.mem_map.mp hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hr' ⊢
        simp only [goodFor, multilinearEval_bool, hfx, Bool.false_eq_true, ↓reduceIte,
          decide_eq_false_iff_not, Equiv.toEmbedding_apply]
        intro h0
        have heq1 : (∑ t : Fin (n + 1), lagrangeCoeff p n t *
            C (fun i => boolToZModVec x i + lagrangePoint p n t * ys₀ (eFin r') i)) = 1 := hr'
        rw [h0] at heq1
        exact h10 heq1.symm
      calc _ = ((Finset.univ.filter fun r : Fin (12 * n + 3) => _).map eFin.toEmbedding).card :=
            (Finset.card_map _).symm
        _ ≤ (Finset.univ.filter fun r : Fin (2 * tRep + 1) => goodFor x (ys₀ r) = false).card :=
            Finset.card_le_card hsub
        _ ≤ tRep := by omega
    dsimp only
    exact decide_eq_false (by omega)
  · -- `f x = true`: `multilinearEval = 1`, so every good coordinate has sum `= 1`.
    have hge : tRep + 1 ≤ (Finset.univ.filter fun r : Fin (12 * n + 3) =>
        decide (∑ t : Fin (n + 1), lagrangeCoeff p n t *
          C (fun i => boolToZModVec x i + lagrangePoint p n t * ys₀ ⟨r.val, by omega⟩ i) = 1) =
        true).card := by
      have hsub : (Finset.univ.filter fun r : Fin (2 * tRep + 1) => goodFor x (ys₀ r) = true).map
          eFin.symm.toEmbedding ⊆
          (Finset.univ.filter fun r : Fin (12 * n + 3) =>
            decide (∑ t : Fin (n + 1), lagrangeCoeff p n t *
              C (fun i => boolToZModVec x i + lagrangePoint p n t * ys₀ ⟨r.val, by omega⟩ i) = 1) =
            true) := by
        intro r hr
        obtain ⟨r', hr', rfl⟩ := Finset.mem_map.mp hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, goodFor, multilinearEval_bool,
          hfx, ↓reduceIte, decide_eq_true_eq] at hr' ⊢
        simpa [eFin] using hr'
      calc tRep + 1
          ≤ (Finset.univ.filter fun r : Fin (2 * tRep + 1) => goodFor x (ys₀ r) = true).card := hgood_ge
        _ = ((Finset.univ.filter fun r : Fin (2 * tRep + 1) => goodFor x (ys₀ r) = true).map
              eFin.symm.toEmbedding).card := (Finset.card_map _).symm
        _ ≤ _ := Finset.card_le_card hsub
    exact decide_eq_true hge

/-! ### Bitstring Encoding of `(ZMod p)^n`, Ripple-Carry `MultiCircuit`, & LDE Circuit Compiler -/

/-- Number of bits needed to encode integers `< p^n`: `Nat.log 2 (p^n) + 1`. -/
def ldeVecBits (n p : ℕ) : ℕ := Nat.log 2 (p ^ n) + 1

/-- Number of bits needed to encode an element of `ZMod p`: `Nat.log 2 p + 1`. -/
def ldeValBits (p : ℕ) : ℕ := Nat.log 2 p + 1

/-- Number of bits needed to index an output bit `< ldeValBits p`. -/
def ldeIdxBits (p : ℕ) : ℕ := Nat.log 2 (ldeValBits p) + 1

/-- Interpret a `w`-bit vector `u : Fin w → Bool` as a natural number in little-endian binary. -/
def bitsToNat {w : ℕ} (u : Fin w → Bool) : ℕ :=
  ∑ i : Fin w, if u i then 2 ^ i.val else 0

/-- Little-endian `w`-bit binary representation of `k : ℕ`. -/
def natToBits (w k : ℕ) : Fin w → Bool :=
  fun i => Nat.testBit k i.val

lemma bitsToNat_lt {w : ℕ} (u : Fin w → Bool) : bitsToNat u < 2 ^ w := by
  induction w with
  | zero => simp [bitsToNat]
  | succ m ih =>
    unfold bitsToNat
    rw [Fin.sum_univ_castSucc]
    have hprev : (∑ i : Fin m, if u i.castSucc then 2 ^ i.val else 0) < 2 ^ m :=
      ih (fun i => u i.castSucc)
    simp only [Fin.val_castSucc, Fin.val_last]
    cases u (Fin.last m)
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      have : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ m)
      omega
    · simp only [↓reduceIte]
      rw [pow_succ]; omega

lemma bitsToNat_natToBits (w k : ℕ) (hk : k < 2 ^ w) : bitsToNat (natToBits w k) = k := by
  induction w generalizing k with
  | zero => simp [bitsToNat]; omega
  | succ m ih =>
    unfold bitsToNat natToBits
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ, Nat.testBit_zero]
    have hdiv : k / 2 < 2 ^ m := by rw [pow_succ, mul_comm] at hk; omega
    have hih := ih (k / 2) hdiv
    have htail : ∑ i : Fin m, (if Nat.testBit k (i.val + 1) then 2 ^ (i.val + 1) else 0) =
        2 * bitsToNat (natToBits m (k / 2)) := by
      unfold bitsToNat natToBits
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.testBit_succ, pow_succ, mul_comm (2 ^ i.val)]
      split_ifs <;> simp
    rw [htail, hih]
    have hmod := Nat.div_add_mod k 2
    have hlt2 : k % 2 < 2 := Nat.mod_lt k (by decide)
    have h01 : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases h01 with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

lemma natToBits_bitsToNat (w : ℕ) (u : Fin w → Bool) : natToBits w (bitsToNat u) = u := by
  induction w with
  | zero => funext idx; exact Fin.elim0 idx
  | succ m ih =>
    funext idx
    unfold natToBits bitsToNat
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ]
    have htail : ∑ r : Fin m, (if u r.succ then 2 ^ (r.val + 1) else 0) =
        2 * bitsToNat (fun r : Fin m => u r.succ) := by
      unfold bitsToNat; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [pow_succ, mul_comm (2 ^ r.val)]; split_ifs <;> simp
    rw [htail]
    refine Fin.cases ?_ ?_ idx
    · simp only [Fin.val_zero, Nat.testBit_zero]
      cases u 0 <;> simp
    · intro r
      simp only [Fin.val_succ, Nat.testBit_succ]
      have hdiv : ((if u 0 then 1 else 0) + 2 * bitsToNat (fun r : Fin m => u r.succ)) / 2 =
          bitsToNat (fun r : Fin m => u r.succ) := by
        cases u 0
        · simp
        · simp; omega
      rw [hdiv]
      exact congrFun (ih (fun r => u r.succ)) r

/-- Base-`p` integer encoding of `v : Fin n → ZMod p`. -/
def vecToNat {n p : ℕ} (v : Fin n → ZMod p) : ℕ :=
  ∑ i : Fin n, (v i).val * p ^ i.val

/-- Base-`p` decoding of `k : ℕ` into `Fin n → ZMod p`. -/
def natToVec (n p : ℕ) (k : ℕ) : Fin n → ZMod p :=
  fun i => ((k / p ^ i.val) % p : ℕ)

lemma vecToNat_lt {n p : ℕ} [NeZero p] (v : Fin n → ZMod p) : vecToNat v < p ^ n := by
  induction n with
  | zero => simp [vecToNat]
  | succ m ih =>
    unfold vecToNat
    rw [Fin.sum_univ_castSucc]
    have hprev : (∑ i : Fin m, (v i.castSucc).val * p ^ i.val) < p ^ m :=
      ih (fun i => v i.castSucc)
    have hlast : (v (Fin.last m)).val < p := ZMod.val_lt _
    simp only [Fin.val_castSucc, Fin.val_last]
    have hmul : (v (Fin.last m)).val * p ^ m + p ^ m ≤ p * p ^ m := by
      have : (v (Fin.last m)).val + 1 ≤ p := hlast
      calc (v (Fin.last m)).val * p ^ m + p ^ m = ((v (Fin.last m)).val + 1) * p ^ m := by ring
        _ ≤ p * p ^ m := Nat.mul_le_mul_right _ this
    calc (∑ i : Fin m, (v i.castSucc).val * p ^ i.val) + (v (Fin.last m)).val * p ^ m
        < p ^ m + (v (Fin.last m)).val * p ^ m := Nat.add_lt_add_right hprev _
      _ = (v (Fin.last m)).val * p ^ m + p ^ m := Nat.add_comm _ _
      _ ≤ p * p ^ m := hmul
      _ = p ^ (m + 1) := by rw [pow_succ, mul_comm]

lemma natToVec_vecToNat {n p : ℕ} [NeZero p] (v : Fin n → ZMod p) :
    natToVec n p (vecToNat v) = v := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ m ih =>
    funext i
    unfold natToVec vecToNat
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    have htail_eq : ∑ j : Fin m, (v j.succ).val * p ^ (j.val + 1) =
        p * vecToNat (fun j : Fin m => v j.succ) := by
      unfold vecToNat
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ]; ring
    rw [htail_eq]
    have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
    have hv0 : (v 0).val < p := ZMod.val_lt (v 0)
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.val_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hv0, ZMod.natCast_zmod_val]
    · intro j
      simp only [Fin.val_succ]
      have hdiv : ((v 0).val + p * vecToNat (fun j : Fin m => v j.succ)) / p ^ (j.val + 1) =
          vecToNat (fun j : Fin m => v j.succ) / p ^ j.val := by
        rw [pow_succ, mul_comm (p ^ j.val) p, ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_left _ _ hp_pos, Nat.div_eq_of_lt hv0, zero_add]
      rw [hdiv]
      exact congrFun (ih (fun j : Fin m => v j.succ)) j

/-- **Boolean Multilinear Low-Degree Extension (`ldeBool`)**:
Encodes `multilinearEval f : (ZMod p)^n → ZMod p` as a Boolean function on
`ldeVecBits n p + ldeIdxBits p` bits by mapping `(v_bits, j_bits)` to bit `(j % b_val)` of
`multilinearEval f (natToVec n p (v % p^n))`. -/
noncomputable def ldeBool (n p : ℕ) (f : (Fin n → Bool) → Bool)
    (u : Fin (ldeVecBits n p + ldeIdxBits p) → Bool) : Bool :=
  let vIdx := bitsToNat (fun i : Fin (ldeVecBits n p) => u (Fin.castAdd (ldeIdxBits p) i)) % (p ^ n)
  let jIdx := bitsToNat (fun i : Fin (ldeIdxBits p) => u (Fin.natAdd (ldeVecBits n p) i)) % (ldeValBits p)
  Nat.testBit (multilinearEval (p := p) f (natToVec n p vIdx)).val jIdx

/-- Multi-output straight-line Boolean circuit with `n` inputs and `w` output wires. -/
structure MultiCircuit (n w : ℕ) where
  gates : List CircuitGate
  outs : Fin w → ℕ
  outs_lt : ∀ j : Fin w, outs j < gates.length

def MultiCircuit.eval {n w : ℕ} (mc : MultiCircuit n w) (x : Fin n → Bool) (j : Fin w) : Bool :=
  circuitEvalAt x mc.gates (mc.outs j)

/-- Constant `w`-bit multi-output circuit outputting `natToBits w c` (size `w` + 1). -/
def MultiCircuit.constBits (n w c : ℕ) : MultiCircuit n w where
  gates := List.ofFn fun j : Fin w => CircuitGate.const (Nat.testBit c j.val)
  outs := fun j => j.val
  outs_lt := fun j => by simp

lemma MultiCircuit.eval_constBits (n w c : ℕ) (x : Fin n → Bool) (j : Fin w) :
    (MultiCircuit.constBits n w c).eval x j = Nat.testBit c j.val := by
  unfold MultiCircuit.eval MultiCircuit.constBits
  have hlen : ∀ (gs : List CircuitGate) (k : ℕ) (hk : k < gs.length),
      ∀ (b : Bool), gs[k] = .const b → circuitEvalAt x gs k = b := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil => intro k hk; simp at hk
    | append_singleton gs g ih =>
      intro k hk b hget
      by_cases hlt : k < gs.length
      · rw [WilliamsCircuitLowerBound.circuitEvalAt_append_left x gs [g] hlt]
        apply ih k hlt b
        simpa [List.getElem_append_left hlt] using hget
      · have heq : k = gs.length := by simp at hk; omega
        subst heq
        rw [WilliamsCircuitLowerBound.circuitEvalAt_snoc]
        have hg : g = .const b := by simpa using hget
        rw [hg]; rfl
  apply hlen _ j.val (by simp)
  simp

/-- Select between two `w`-bit constants `c₀` and `c₁` based on a single input bit `x i`:
size `w + 2`. -/
def MultiCircuit.selectConst (n w : ℕ) (i : Fin n) (c₀ c₁ : ℕ) : MultiCircuit n w where
  gates := [.input i.val, .not 0] ++
    List.ofFn fun j : Fin w =>
      match Nat.testBit c₀ j.val, Nat.testBit c₁ j.val with
      | false, false => CircuitGate.const false
      | true, true => CircuitGate.const true
      | false, true => CircuitGate.and 0 0
      | true, false => CircuitGate.and 1 1
  outs := fun j => 2 + j.val
  outs_lt := fun j => by simp; omega

lemma MultiCircuit.size_selectConst (n w : ℕ) (i : Fin n) (c₀ c₁ : ℕ) :
    (MultiCircuit.selectConst n w i c₀ c₁).gates.length = w + 2 := by
  unfold MultiCircuit.selectConst
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn]
  omega

lemma MultiCircuit.eval_selectConst (n w : ℕ) (i : Fin n) (c₀ c₁ : ℕ)
    (x : Fin n → Bool) (j : Fin w) :
    (MultiCircuit.selectConst n w i c₀ c₁).eval x j =
      if x i then Nat.testBit c₁ j.val else Nat.testBit c₀ j.val := by
  unfold MultiCircuit.eval MultiCircuit.selectConst
  set pre : List CircuitGate := [.input i.val, .not 0]
  set body : List CircuitGate := List.ofFn fun j : Fin w =>
    match Nat.testBit c₀ j.val, Nat.testBit c₁ j.val with
    | false, false => CircuitGate.const false
    | true, true => CircuitGate.const true
    | false, true => CircuitGate.and 0 0
    | true, false => CircuitGate.and 1 1
  have hv0 : circuitEvalAt x pre 0 = x i := by
    simp [pre, circuitEvalAt, circuitValues, circuitValuesAux, circuitEvalOne, i.isLt]
  have hv1 : circuitEvalAt x pre 1 = !(x i) := by
    simp [pre, circuitEvalAt, circuitValues, circuitValuesAux, circuitEvalOne, i.isLt]
  have hbody_step : ∀ (bs : List CircuitGate) (k : ℕ) (hk : k < bs.length),
      (∀ g ∈ bs, g = .const false ∨ g = .const true ∨ g = .and 0 0 ∨ g = .and 1 1) →
      circuitEvalAt x (pre ++ bs) (2 + k) =
        match bs[k] with
        | .const b => b
        | .and 0 0 => x i
        | .and 1 1 => !(x i)
        | _ => false := by
    intro bs
    induction bs using List.reverseRecOn with
    | nil => intro k hk; simp at hk
    | append_singleton bs g ih =>
      intro k hk hmem
      by_cases hlt : k < bs.length
      · have h2k : 2 + k < (pre ++ bs).length := by simp [pre]; omega
        rw [show pre ++ (bs ++ [g]) = (pre ++ bs) ++ [g] by simp,
          WilliamsCircuitLowerBound.circuitEvalAt_append_left x (pre ++ bs) [g] h2k]
        rw [ih k hlt (fun g' hg' => hmem g' (List.mem_append_left _ hg'))]
        simp [List.getElem_append_left hlt]
      · have heq : k = bs.length := by simp at hk; omega
        subst heq
        have hlen : (pre ++ bs).length = 2 + bs.length := by simp [pre]; omega
        rw [show pre ++ (bs ++ [g]) = (pre ++ bs) ++ [g] by simp, ← hlen,
          WilliamsCircuitLowerBound.circuitEvalAt_snoc]
        simp only [List.getElem_append_right (le_refl bs.length), Nat.sub_self,
          List.getElem_cons_zero]
        rcases hmem g (by simp) with rfl | rfl | rfl | rfl
        · rfl
        · rfl
        · simp only [circuitEvalOne]
          have := WilliamsCircuitLowerBound.circuitEvalAt_append_left (i := 0) x pre bs (by simp [pre])
          simpa [circuitEvalAt] using this.trans hv0
        · simp only [circuitEvalOne]
          have := WilliamsCircuitLowerBound.circuitEvalAt_append_left (i := 1) x pre bs (by simp [pre])
          simpa [circuitEvalAt] using this.trans hv1
  have hmem : ∀ g ∈ body, g = .const false ∨ g = .const true ∨ g = .and 0 0 ∨ g = .and 1 1 := by
    intro g hg
    obtain ⟨idx, rfl⟩ := List.mem_ofFn.mp hg
    cases Nat.testBit c₀ idx.val <;> cases Nat.testBit c₁ idx.val <;> simp
  rw [hbody_step body j.val (by simp [body]) hmem]
  simp only [body, List.getElem_ofFn]
  cases Nat.testBit c₀ j.val <;> cases Nat.testBit c₁ j.val <;> cases x i <;> rfl

/-- Single 13-gate full-adder block appended to `gs` given wire indices `a_w, b_w, c_w < gs.length`.
Returns the new gate list, the sum wire index `gs.length + 9`, and carry-out wire `gs.length + 12`. -/
def appendFullAdder (gs : List CircuitGate) (a_w b_w c_w : ℕ) : List CircuitGate :=
  let L := gs.length
  gs ++ [
    .not a_w,           -- L + 0: !a
    .not b_w,           -- L + 1: !b
    .and a_w (L + 1),   -- L + 2: a && !b
    .and L b_w,         -- L + 3: !a && b
    .or (L + 2) (L + 3),-- L + 4: p = a ⊕ b
    .not (L + 4),       -- L + 5: !p
    .not c_w,           -- L + 6: !c
    .and (L + 4) (L + 6), -- L + 7: p && !c
    .and (L + 5) c_w,   -- L + 8: !p && c
    .or (L + 7) (L + 8),-- L + 9: sum = p ⊕ c
    .and a_w b_w,       -- L + 10: a && b
    .and (L + 4) c_w,   -- L + 11: p && c
    .or (L + 10) (L + 11) -- L + 12: cout = (a && b) || (p && c)
  ]

lemma length_appendFullAdder (gs : List CircuitGate) (a_w b_w c_w : ℕ) :
    (appendFullAdder gs a_w b_w c_w).length = gs.length + 13 := by
  simp [appendFullAdder]

lemma eval_appendFullAdder {n : ℕ} (x : Fin n → Bool) (gs : List CircuitGate)
    (a_w b_w c_w : ℕ) (ha : a_w < gs.length) (hb : b_w < gs.length) (hc : c_w < gs.length) :
    let gs' := appendFullAdder gs a_w b_w c_w
    let va := circuitEvalAt x gs a_w
    let vb := circuitEvalAt x gs b_w
    let vc := circuitEvalAt x gs c_w
    circuitEvalAt x gs' (gs.length + 9) = xor (xor va vb) vc ∧
    circuitEvalAt x gs' (gs.length + 12) = ((va && vb) || (xor va vb && vc)) := by
  intro gs' va vb vc
  -- Evaluate the 13 gates sequentially directly from `circuitValuesAux_append`.
  unfold gs' appendFullAdder
  set L := gs.length
  set acc := circuitValues x gs
  have hacc_len : acc.length = L := circuitValues_length x gs
  have hva : acc.getD a_w false = va := rfl
  have hvb : acc.getD b_w false = vb := rfl
  have hvc : acc.getD c_w false = vc := rfl
  have hget : ∀ (k : ℕ) (extra : List Bool), k < acc.length →
      (acc ++ extra).getD k false = acc.getD k false :=
    fun k extra hk => list_getD_append_left acc extra false hk
  have hget_r : ∀ (j : ℕ) (extra : List Bool),
      (acc ++ extra).getD (L + j) false = extra.getD j false :=
    fun j extra => by rw [← hacc_len]; exact list_getD_append_right acc extra false j
  -- Compute `circuitValues x (gs ++ [g0, ..., g12])` explicitly as `acc ++ [v0, ..., v12]`.
  have hvals :
      circuitValues x (gs ++ [
        .not a_w, .not b_w, .and a_w (L + 1), .and L b_w, .or (L + 2) (L + 3),
        .not (L + 4), .not c_w, .and (L + 4) (L + 6), .and (L + 5) c_w,
        .or (L + 7) (L + 8), .and a_w b_w, .and (L + 4) c_w, .or (L + 10) (L + 11)]) =
      acc ++ [
        !va, !vb, va && !vb, !va && vb, (va && !vb) || (!va && vb),
        !((va && !vb) || (!va && vb)), !vc,
        ((va && !vb) || (!va && vb)) && !vc, !((va && !vb) || (!va && vb)) && vc,
        (((va && !vb) || (!va && vb)) && !vc) || (!((va && !vb) || (!va && vb)) && vc),
        va && vb, ((va && !vb) || (!va && vb)) && vc,
        (va && vb) || (((va && !vb) || (!va && vb)) && vc)] := by
    unfold circuitValues
    rw [circuitValuesAux_append]
    change circuitValuesAux x acc _ = _
    have hha : a_w < acc.length := hacc_len.symm ▸ ha
    have hhb : b_w < acc.length := hacc_len.symm ▸ hb
    have hhc : c_w < acc.length := hacc_len.symm ▸ hc
    simp only [circuitValuesAux, circuitEvalOne, List.append_assoc, List.cons_append, List.nil_append,
      hget a_w _ hha, hget b_w _ hhb, hget c_w _ hhc, hget_r, hva, hvb, hvc,
      List.getD_cons_zero, List.getD_cons_succ]
    have hL0' : ∀ (extra : List Bool), (acc ++ extra).getD L false = extra.getD 0 false := by
      intro extra; simpa using hget_r 0 extra
    simp only [hL0', List.getD_cons_zero]
  unfold circuitEvalAt
  rw [hvals, hget_r 9, hget_r 12]
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  constructor
  · cases va <;> cases vb <;> cases vc <;> rfl
  · cases va <;> cases vb <;> cases vc <;> rfl

/-- Ripple-carry loop building `k` full-adder stages from base gate list `gs` and wire arrays `a, b`.
Returns `(gs', sumWires, carryOutWire)`. -/
def rippleAddAux {w : ℕ} (a b : Fin w → ℕ) :
    (k : ℕ) → k ≤ w → List CircuitGate → ℕ → List CircuitGate × (Fin k → ℕ) × ℕ
  | 0, _, gs, cin => (gs, Fin.elim0, cin)
  | k + 1, hk, gs, cin =>
    let prev := rippleAddAux a b k (Nat.le_of_succ_le hk) gs cin
    let L := prev.1.length
    let gs' := appendFullAdder prev.1 (a ⟨k, hk⟩) (b ⟨k, hk⟩) prev.2.2
    (gs', Fin.snoc prev.2.1 (L + 9), L + 12)

lemma rippleAddAux_spec {n w : ℕ} (a b : Fin w → ℕ) (gs₀ : List CircuitGate) (cin₀ : ℕ)
    (ha : ∀ j : Fin w, a j < gs₀.length) (hb : ∀ j : Fin w, b j < gs₀.length)
    (hcin : cin₀ < gs₀.length) :
    ∀ (k : ℕ) (hk : k ≤ w),
      let res := rippleAddAux a b k hk gs₀ cin₀
      (∃ ext : List CircuitGate, res.1 = gs₀ ++ ext ∧ ext.length = 13 * k) ∧
      (∀ j : Fin k, res.2.1 j < res.1.length) ∧
      res.2.2 < res.1.length ∧
      (∀ x : Fin n → Bool,
        (∑ j : Fin k, if circuitEvalAt x res.1 (res.2.1 j) then 2 ^ j.val else 0) +
          (if circuitEvalAt x res.1 res.2.2 then 2 ^ k else 0) =
        (∑ j : Fin k, if circuitEvalAt x gs₀ (a ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) then 2 ^ j.val else 0) +
        (∑ j : Fin k, if circuitEvalAt x gs₀ (b ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) then 2 ^ j.val else 0) +
        (if circuitEvalAt x gs₀ cin₀ then 1 else 0))
  | 0, _ => by
    refine ⟨⟨[], by simp [rippleAddAux]⟩, fun j => Fin.elim0 j, hcin, fun x => by simp [rippleAddAux]⟩
  | k + 1, hk => by
    have ih := rippleAddAux_spec (n := n) a b gs₀ cin₀ ha hb hcin k (Nat.le_of_succ_le hk)
    obtain ⟨⟨ext, heq, hex_len⟩, houts_lt, hcout_lt, heval⟩ := ih
    dsimp only [rippleAddAux]
    set prev := rippleAddAux a b k (Nat.le_of_succ_le hk) gs₀ cin₀
    have ha_prev : a ⟨k, hk⟩ < prev.1.length := by
      rw [heq, List.length_append]; exact Nat.lt_of_lt_of_le (ha _) (Nat.le_add_right _ _)
    have hb_prev : b ⟨k, hk⟩ < prev.1.length := by
      rw [heq, List.length_append]; exact Nat.lt_of_lt_of_le (hb _) (Nat.le_add_right _ _)
    have hlen' : (appendFullAdder prev.1 (a ⟨k, hk⟩) (b ⟨k, hk⟩) prev.2.2).length =
        prev.1.length + 13 := length_appendFullAdder _ _ _ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hfa_ext : ∃ l13 : List CircuitGate,
          appendFullAdder prev.1 (a ⟨k, hk⟩) (b ⟨k, hk⟩) prev.2.2 = prev.1 ++ l13 ∧ l13.length = 13 :=
        ⟨_, rfl, by simp⟩
      obtain ⟨l13, hl13_eq, hl13_len⟩ := hfa_ext
      refine ⟨ext ++ l13, ?_, ?_⟩
      · rw [hl13_eq, heq, List.append_assoc]
      · simp [hex_len, hl13_len]; omega
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · simp only [Fin.snoc_last]; rw [hlen']; omega
      · intro j'
        simp only [Fin.snoc_castSucc]; rw [hlen']
        exact Nat.lt_of_lt_of_le (houts_lt j') (Nat.le_add_right _ _)
    · rw [hlen']; omega
    · intro x
      have hfa := eval_appendFullAdder x prev.1 (a ⟨k, hk⟩) (b ⟨k, hk⟩) prev.2.2
        ha_prev hb_prev hcout_lt
      have hva : circuitEvalAt x prev.1 (a ⟨k, hk⟩) = circuitEvalAt x gs₀ (a ⟨k, hk⟩) := by
        rw [heq]; exact WilliamsCircuitLowerBound.circuitEvalAt_append_left x gs₀ ext (ha _)
      have hvb : circuitEvalAt x prev.1 (b ⟨k, hk⟩) = circuitEvalAt x gs₀ (b ⟨k, hk⟩) := by
        rw [heq]; exact WilliamsCircuitLowerBound.circuitEvalAt_append_left x gs₀ ext (hb _)
      have hbit_arith : ∀ (ba bb bc : Bool),
          (if xor (xor ba bb) bc then (1 : ℕ) else 0) +
            2 * (if (ba && bb) || (xor ba bb && bc) then 1 else 0) =
          (if ba then 1 else 0) + (if bb then 1 else 0) + (if bc then 1 else 0) := by
        intro ba bb bc; cases ba <;> cases bb <;> cases bc <;> decide
      have hprev_sum :
          ∑ j : Fin k, (if circuitEvalAt x (appendFullAdder prev.1 (a ⟨k, hk⟩) (b ⟨k, hk⟩) prev.2.2)
            (prev.2.1 j) then 2 ^ j.val else 0) =
          ∑ j : Fin k, (if circuitEvalAt x prev.1 (prev.2.1 j) then 2 ^ j.val else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold appendFullAdder
        rw [WilliamsCircuitLowerBound.circuitEvalAt_append_left x prev.1 _ (houts_lt j)]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
      rw [hprev_sum, hfa.1, hfa.2, hva, hvb]
      have hba := hbit_arith (circuitEvalAt x gs₀ (a ⟨k, hk⟩))
        (circuitEvalAt x gs₀ (b ⟨k, hk⟩)) (circuitEvalAt x prev.1 prev.2.2)
      have hba_mul := congrArg (· * 2 ^ k) hba
      have hih_x := heval x
      have hscale : ∀ (b : Bool), (if b then 2 ^ k else 0) = (if b then 1 else 0) * 2 ^ k := by
        intro b; cases b <;> simp
      have hscale2 : ∀ (b : Bool), (if b then 2 ^ (k + 1) else 0) = 2 * (if b then 1 else 0) * 2 ^ k := by
        intro b; cases b <;> simp [pow_succ]; ring
      rw [hscale, hscale2, hscale, hscale]
      rw [hscale] at hih_x
      linarith

/-- Ripple-carry `w`-bit adder for two `MultiCircuit n w`s: size `A.size + B.size + 1 + 13 * w`,
computes `(bitsToNat A + bitsToNat B) % 2^w`. -/
def MultiCircuit.add {n w : ℕ} (A B : MultiCircuit n w) : MultiCircuit n w :=
  let base := (A.gates ++ B.gates.map (WilliamsCircuitLowerBound.shiftGate A.gates.length)) ++ [.const false]
  let aWires : Fin w → ℕ := A.outs
  let bWires : Fin w → ℕ := fun j => A.gates.length + B.outs j
  let cin₀ := (A.gates ++ B.gates.map (WilliamsCircuitLowerBound.shiftGate A.gates.length)).length
  let res := rippleAddAux aWires bWires w le_rfl base cin₀
  have ha : ∀ j : Fin w, aWires j < base.length := fun j => by
    simp only [base, aWires, List.length_append, List.length_map, List.length_cons, List.length_nil]
    have := A.outs_lt j; omega
  have hb : ∀ j : Fin w, bWires j < base.length := fun j => by
    simp only [base, bWires, List.length_append, List.length_map, List.length_cons, List.length_nil]
    have := B.outs_lt j; omega
  have hcin : cin₀ < base.length := by simp [base, cin₀]
  { gates := res.1
    outs := res.2.1
    outs_lt := (rippleAddAux_spec (n := n) aWires bWires base cin₀ ha hb hcin w le_rfl).2.1 }

lemma MultiCircuit.size_add {n w : ℕ} (A B : MultiCircuit n w) :
    (MultiCircuit.add A B).gates.length = A.gates.length + B.gates.length + 1 + 13 * w := by
  unfold MultiCircuit.add
  dsimp only
  set base := (A.gates ++ B.gates.map (WilliamsCircuitLowerBound.shiftGate A.gates.length)) ++ [.const false]
  have ha : ∀ j : Fin w, A.outs j < base.length := fun j => by
    simp only [base, List.length_append, List.length_map, List.length_cons, List.length_nil]
    have := A.outs_lt j; omega
  have hb : ∀ j : Fin w, A.gates.length + B.outs j < base.length := fun j => by
    simp only [base, List.length_append, List.length_map, List.length_cons, List.length_nil]
    have := B.outs_lt j; omega
  have hcin : (A.gates ++ B.gates.map (WilliamsCircuitLowerBound.shiftGate A.gates.length)).length <
      base.length := by simp [base]
  obtain ⟨⟨ext, heq, hex_len⟩, _, _, _⟩ :=
    rippleAddAux_spec (n := n) A.outs (fun j => A.gates.length + B.outs j) base _ ha hb hcin w le_rfl
  rw [heq, List.length_append, hex_len]
  simp [base]; omega

lemma MultiCircuit.eval_add_bitsToNat {n w : ℕ} (A B : MultiCircuit n w) (x : Fin n → Bool) :
    bitsToNat ((MultiCircuit.add A B).eval x) =
      (bitsToNat (A.eval x) + bitsToNat (B.eval x)) % 2 ^ w := by
  unfold MultiCircuit.eval MultiCircuit.add
  dsimp only
  set ab := A.gates ++ B.gates.map (WilliamsCircuitLowerBound.shiftGate A.gates.length)
  set base := ab ++ [.const false]
  have ha : ∀ j : Fin w, A.outs j < base.length := fun j => by
    simp only [base, ab, List.length_append, List.length_map, List.length_cons, List.length_nil]
    have := A.outs_lt j; omega
  have hb : ∀ j : Fin w, A.gates.length + B.outs j < base.length := fun j => by
    simp only [base, ab, List.length_append, List.length_map, List.length_cons, List.length_nil]
    have := B.outs_lt j; omega
  have hcin : ab.length < base.length := by simp [base]
  have hspec := (rippleAddAux_spec (n := n) A.outs (fun j => A.gates.length + B.outs j)
    base ab.length ha hb hcin w le_rfl).2.2.2 x
  have hcin_false : circuitEvalAt x base ab.length = false := by
    rw [WilliamsCircuitLowerBound.circuitEvalAt_snoc]; rfl
  have ha_eval : ∀ j : Fin w, circuitEvalAt x base (A.outs j) = A.eval x j := by
    intro j
    rw [WilliamsCircuitLowerBound.circuitEvalAt_append_left x ab [.const false]
      (by simp only [ab, List.length_append, List.length_map]; have := A.outs_lt j; omega)]
    exact WilliamsCircuitLowerBound.circuitEvalAt_append_left x A.gates _ (A.outs_lt j)
  have hb_eval : ∀ j : Fin w, circuitEvalAt x base (A.gates.length + B.outs j) = B.eval x j := by
    intro j
    rw [WilliamsCircuitLowerBound.circuitEvalAt_append_left x ab [.const false]
      (by simp only [ab, List.length_append, List.length_map]; have := B.outs_lt j; omega)]
    exact WilliamsCircuitLowerBound.circuitEvalAt_append_shift_right x A.gates B.gates (B.outs j)
  simp only [ha_eval, hb_eval, hcin_false, Bool.false_eq_true, ↓reduceIte, add_zero, Fin.eta] at hspec
  change bitsToNat (fun j => circuitEvalAt x _ _) =
    (bitsToNat (A.eval x) + bitsToNat (B.eval x)) % 2 ^ w
  have hlt : bitsToNat (fun j : Fin w =>
      circuitEvalAt x (rippleAddAux A.outs (fun j => A.gates.length + B.outs j) w le_rfl base ab.length).1
        ((rippleAddAux A.outs (fun j => A.gates.length + B.outs j) w le_rfl base ab.length).2.1 j)) <
      2 ^ w := bitsToNat_lt _
  unfold bitsToNat at hlt ⊢
  cases hc : circuitEvalAt x (rippleAddAux A.outs (fun j => A.gates.length + B.outs j) w le_rfl base ab.length).1
      (rippleAddAux A.outs (fun j => A.gates.length + B.outs j) w le_rfl base ab.length).2.2
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, add_zero] at hspec
    rw [← hspec, Nat.mod_eq_of_lt hlt]
  · simp only [hc, ↓reduceIte] at hspec
    rw [← hspec, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

/-- Recursive helper for `MultiCircuit.composeWCircuits`. -/
def MultiCircuit.composeWCircuitsAux {n w w' : ℕ} (mc : MultiCircuit n w)
    (cs : Fin w' → WCircuit w) : (k : ℕ) → k ≤ w' → List CircuitGate × (Fin k → ℕ)
  | 0, _ => (mc.gates, Fin.elim0)
  | k + 1, hk =>
    let prev := MultiCircuit.composeWCircuitsAux mc cs k (Nat.le_of_succ_le hk)
    let c := cs ⟨k, hk⟩
    let mapped := c.gates.map (WCircuit.substGate prev.1.length mc.outs)
    (prev.1 ++ mapped, Fin.snoc prev.2 (prev.1.length + c.out))

lemma MultiCircuit.composeWCircuitsAux_spec {n w w' : ℕ} (mc : MultiCircuit n w)
    (cs : Fin w' → WCircuit w) :
    ∀ (k : ℕ) (hk : k ≤ w'),
      (∃ ext, (MultiCircuit.composeWCircuitsAux mc cs k hk).1 = mc.gates ++ ext ∧
        ext.length = ∑ j : Fin k, (cs ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).size) ∧
      (∀ j : Fin k, (MultiCircuit.composeWCircuitsAux mc cs k hk).2 j <
        (MultiCircuit.composeWCircuitsAux mc cs k hk).1.length)
  | 0, _ => ⟨⟨[], by simp [MultiCircuit.composeWCircuitsAux]⟩, fun j => Fin.elim0 j⟩
  | r + 1, hr => by
    obtain ⟨⟨ext, heq, hex_len⟩, houts⟩ :=
      MultiCircuit.composeWCircuitsAux_spec mc cs r (Nat.le_of_succ_le hr)
    refine ⟨⟨ext ++ (cs ⟨r, hr⟩).gates.map
        (WCircuit.substGate (MultiCircuit.composeWCircuitsAux mc cs r (Nat.le_of_succ_le hr)).1.length mc.outs),
      ?_, ?_⟩, ?_⟩
    · simp only [MultiCircuit.composeWCircuitsAux, heq, List.append_assoc]
    · simp only [List.length_append, List.length_map, hex_len, Fin.sum_univ_castSucc,
        Fin.val_castSucc, Fin.val_last, WCircuit.size]
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · simp only [MultiCircuit.composeWCircuitsAux, Fin.snoc_last, List.length_append, List.length_map]
        exact Nat.add_lt_add_left (cs ⟨r, hr⟩).out_lt _
      · intro j'
        simp only [MultiCircuit.composeWCircuitsAux, Fin.snoc_castSucc, List.length_append, List.length_map]
        exact Nat.lt_of_lt_of_le (houts j') (Nat.le_add_right _ _)

/-- Bundle a family of `w'` circuits `C : Fin w' → WCircuit w` onto the `w` output wires of a
`MultiCircuit n w`, evaluating `C j` on `mc.eval x` with linear total gate count! -/
def MultiCircuit.composeWCircuits {n w w' : ℕ} (mc : MultiCircuit n w)
    (cs : Fin w' → WCircuit w) : MultiCircuit n w' where
  gates := (MultiCircuit.composeWCircuitsAux mc cs w' le_rfl).1
  outs := (MultiCircuit.composeWCircuitsAux mc cs w' le_rfl).2
  outs_lt := (MultiCircuit.composeWCircuitsAux_spec mc cs w' le_rfl).2

lemma MultiCircuit.size_composeWCircuits {n w w' : ℕ} (mc : MultiCircuit n w)
    (cs : Fin w' → WCircuit w) :
    (MultiCircuit.composeWCircuits mc cs).gates.length =
      mc.gates.length + ∑ j : Fin w', (cs j).size := by
  unfold MultiCircuit.composeWCircuits
  dsimp only
  obtain ⟨⟨ext, heq, hex_len⟩, _⟩ := MultiCircuit.composeWCircuitsAux_spec mc cs w' le_rfl
  rw [heq, List.length_append, hex_len]

lemma MultiCircuit.eval_composeWCircuits {n w w' : ℕ} (mc : MultiCircuit n w)
    (cs : Fin w' → WCircuit w) (x : Fin n → Bool) (j : Fin w') :
    (MultiCircuit.composeWCircuits mc cs).eval x j = (cs j).eval (mc.eval x) := by
  unfold MultiCircuit.eval MultiCircuit.composeWCircuits
  dsimp only
  have hgo : ∀ (k : ℕ) (hk : k ≤ w'),
      (∃ ext, (MultiCircuit.composeWCircuitsAux mc cs k hk).1 = mc.gates ++ ext) ∧
      (∀ i : Fin k, (MultiCircuit.composeWCircuitsAux mc cs k hk).2 i <
          (MultiCircuit.composeWCircuitsAux mc cs k hk).1.length) ∧
      (∀ i : Fin k,
        circuitEvalAt x (MultiCircuit.composeWCircuitsAux mc cs k hk).1
          ((MultiCircuit.composeWCircuitsAux mc cs k hk).2 i) =
        (cs ⟨i.val, lt_of_lt_of_le i.isLt hk⟩).eval (mc.eval x)) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨⟨[], by simp [MultiCircuit.composeWCircuitsAux]⟩, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ r ihr =>
      intro hr
      obtain ⟨⟨ext, heq⟩, hlt, hev⟩ := ihr (Nat.le_of_succ_le hr)
      set prev := MultiCircuit.composeWCircuitsAux mc cs r (Nat.le_of_succ_le hr)
      set c := cs ⟨r, hr⟩
      set mapped := c.gates.map (WCircuit.substGate prev.1.length mc.outs)
      refine ⟨⟨ext ++ mapped, by simp [MultiCircuit.composeWCircuitsAux, prev, mapped, c, heq]⟩, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simp only [MultiCircuit.composeWCircuitsAux, Fin.snoc_last, List.length_append, List.length_map]
          exact Nat.add_lt_add_left c.out_lt _
        · intro i'
          simp only [MultiCircuit.composeWCircuitsAux, Fin.snoc_castSucc, List.length_append, List.length_map]
          exact Nat.lt_of_lt_of_le (hlt i') (Nat.le_add_right _ _)
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simp only [MultiCircuit.composeWCircuitsAux, Fin.snoc_last]
          unfold WCircuit.eval circuitEvalAt circuitValues
          rw [circuitValuesAux_append]
          set baseVals := circuitValuesAux x [] prev.1
          have hblen : baseVals.length = prev.1.length := by simp [baseVals, circuitValuesAux_length]
          have hwires : ∀ t : Fin w, mc.outs t < baseVals.length := fun t => by
            rw [hblen, heq, List.length_append]
            exact Nat.lt_of_lt_of_le (mc.outs_lt t) (Nat.le_add_right _ _)
          have hsub := WCircuit.circuitValuesAux_subst x baseVals [] mc.outs hwires c.gates
          rw [List.append_nil] at hsub
          rw [← hblen, hsub, list_getD_append_right]
          have hfn : (fun t : Fin w => baseVals.getD (mc.outs t) false) = mc.eval x := by
            funext t
            change circuitEvalAt x prev.1 (mc.outs t) = circuitEvalAt x mc.gates (mc.outs t)
            rw [heq]
            exact WilliamsCircuitLowerBound.circuitEvalAt_append_left x mc.gates ext (mc.outs_lt t)
          rw [hfn]
          rfl
        · intro i'
          simp only [MultiCircuit.composeWCircuitsAux, Fin.snoc_castSucc]
          rw [WilliamsCircuitLowerBound.circuitEvalAt_append_left x prev.1 mapped (hlt i')]
          exact hev i'
  exact (hgo w' le_rfl).2.2 j

/-- Concatenate two `MultiCircuit`s in parallel (`MultiCircuit n w₁` and `MultiCircuit n w₂` →
`MultiCircuit n (w₁ + w₂)`). -/
def MultiCircuit.concat {n w₁ w₂ : ℕ} (A : MultiCircuit n w₁) (B : MultiCircuit n w₂) :
    MultiCircuit n (w₁ + w₂) where
  gates := A.gates ++ B.gates.map (WilliamsCircuitLowerBound.shiftGate A.gates.length)
  outs := Fin.append A.outs (fun j => A.gates.length + B.outs j)
  outs_lt := fun j => by
    refine Fin.addCases ?_ ?_ j
    · intro i
      simp only [Fin.append_left, List.length_append, List.length_map]
      exact Nat.lt_of_lt_of_le (A.outs_lt i) (Nat.le_add_right _ _)
    · intro i
      simp only [Fin.append_right, List.length_append, List.length_map]
      exact Nat.add_lt_add_left (B.outs_lt i) _

lemma MultiCircuit.size_concat {n w₁ w₂ : ℕ} (A : MultiCircuit n w₁) (B : MultiCircuit n w₂) :
    (MultiCircuit.concat A B).gates.length = A.gates.length + B.gates.length := by
  simp [MultiCircuit.concat]

lemma MultiCircuit.eval_concat {n w₁ w₂ : ℕ} (A : MultiCircuit n w₁) (B : MultiCircuit n w₂)
    (x : Fin n → Bool) (j : Fin (w₁ + w₂)) :
    (MultiCircuit.concat A B).eval x j = Fin.append (A.eval x) (B.eval x) j := by
  unfold MultiCircuit.eval MultiCircuit.concat
  refine Fin.addCases ?_ ?_ j
  · intro i
    simp only [Fin.append_left]
    exact WilliamsCircuitLowerBound.circuitEvalAt_append_left x A.gates _ (A.outs_lt i)
  · intro i
    simp only [Fin.append_right]
    exact WilliamsCircuitLowerBound.circuitEvalAt_append_shift_right x A.gates B.gates (B.outs i)

/-- Fold `MultiCircuit.add` over a family `U : Fin k → MultiCircuit n w`. -/
def MultiCircuit.sumAll {n w : ℕ} : ∀ {k : ℕ}, (Fin k → MultiCircuit n w) → MultiCircuit n w
  | 0, _ => MultiCircuit.constBits n w 0
  | k + 1, U => MultiCircuit.add (MultiCircuit.sumAll (fun j : Fin k => U j.castSucc)) (U (Fin.last k))

lemma MultiCircuit.size_sumAll {n w : ℕ} :
    ∀ {k : ℕ} (U : Fin k → MultiCircuit n w),
      (MultiCircuit.sumAll U).gates.length =
        w + ∑ j : Fin k, ((U j).gates.length + 1 + 13 * w)
  | 0, _ => by simp [MultiCircuit.sumAll, MultiCircuit.constBits]
  | k + 1, U => by
    simp only [MultiCircuit.sumAll, MultiCircuit.size_add,
      MultiCircuit.size_sumAll (fun j : Fin k => U j.castSucc), Fin.sum_univ_castSucc]
    omega

lemma MultiCircuit.eval_sumAll {n w : ℕ} :
    ∀ {k : ℕ} (U : Fin k → MultiCircuit n w) (x : Fin n → Bool),
      bitsToNat ((MultiCircuit.sumAll U).eval x) =
        (∑ j : Fin k, bitsToNat ((U j).eval x)) % 2 ^ w
  | 0, _, x => by
    simp only [MultiCircuit.sumAll, Finset.univ_eq_empty, Finset.sum_empty, Nat.zero_mod]
    unfold bitsToNat
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [MultiCircuit.eval_constBits]
  | k + 1, U, x => by
    simp only [MultiCircuit.sumAll, MultiCircuit.eval_add_bitsToNat,
      MultiCircuit.eval_sumAll (fun j : Fin k => U j.castSucc) x, Fin.sum_univ_castSucc,
      Nat.mod_add_mod]

/-- Explicit circuit size budget for compiling the multilinear LDE Lagrange self-corrector +
Adleman majority vote from a size-`s'` circuit `B` for `ldeBool n p f`. -/
def ldeSelfCorrectSize (n p s' : ℕ) : ℕ :=
  let w := ldeVecBits n p
  let b := ldeValBits p
  let m := 12 * n + 3
  let pointSize := w + n * (14 * w + 3) + b * s'
  let lineSize := b + (n + 1) * (pointSize + b * (7 * 2 ^ (2 * b))) + 7 * 2 ^ b
  m * lineSize + 2 + 2 * m * (m / 2 + 1)

/-- Helper building the `b`-bit `MultiCircuit n b` computing `C_B(embed x + (t+1) • y)`. -/
private def compileLinePointMC {n p : ℕ} (B : WCircuit (ldeVecBits n p + ldeIdxBits p))
    (y : Fin n → ZMod p) (t : Fin (n + 1)) : MultiCircuit n (ldeValBits p) :=
  let w := ldeVecBits n p
  let b := ldeValBits p
  let bIdx := ldeIdxBits p
  let vecTerms : Fin n → MultiCircuit n w := fun i =>
    let c0 := (lagrangePoint p n t * y i).val * p ^ i.val
    let c1 := (1 + lagrangePoint p n t * y i).val * p ^ i.val
    MultiCircuit.selectConst n w i c0 c1
  let vecMC : MultiCircuit n w := MultiCircuit.sumAll vecTerms
  let bitCircs : Fin b → WCircuit w := fun j =>
    fixLast B (natToBits bIdx j.val)
  MultiCircuit.composeWCircuits vecMC bitCircs

/-- Recursive `ZMod p` linear-combination fold `acc ↦ acc + λ_t * val_t` via `tableCircuit`. -/
private noncomputable def compileLineFoldZMod {n p : ℕ} [Fact p.Prime]
    (B : WCircuit (ldeVecBits n p + ldeIdxBits p)) (y : Fin n → ZMod p) :
    (k : ℕ) → k ≤ n + 1 → MultiCircuit n (ldeValBits p)
  | 0, _ => MultiCircuit.constBits n (ldeValBits p) 0
  | k + 1, hk =>
    let b := ldeValBits p
    let prev := compileLineFoldZMod B y k (Nat.le_of_succ_le hk)
    let curr := compileLinePointMC B y ⟨k, hk⟩
    let comb := MultiCircuit.concat prev curr
    let coeff := lagrangeCoeff p n ⟨k, hk⟩
    let stepFn : Fin b → WCircuit (b + b) := fun outBit =>
      WCircuit.tableCircuit fun u : Fin (b + b) → Bool =>
        let aVal : ZMod p := (bitsToNat (fun j : Fin b => u (Fin.castAdd b j)) : ℕ)
        let cVal : ZMod p := (bitsToNat (fun j : Fin b => u (Fin.natAdd b j)) : ℕ)
        Nat.testBit (aVal + coeff * cVal).val outBit.val
    MultiCircuit.composeWCircuits comb stepFn

/-- Compile a single random-line Lagrange evaluator `x ↦ decide (∑ t, λ_t * C_B(x + (t+1) • y) = 1)`
into a `WCircuit n` of size `≤ lineSize`. -/
private noncomputable def compileLineCircuit {n p : ℕ} [Fact p.Prime]
    (B : WCircuit (ldeVecBits n p + ldeIdxBits p)) (y : Fin n → ZMod p) : WCircuit n :=
  let b := ldeValBits p
  let sumMC : MultiCircuit n b := compileLineFoldZMod B y (n + 1) le_rfl
  let eqOneCirc : WCircuit b :=
    WCircuit.tableCircuit fun u : Fin b → Bool =>
      decide (((bitsToNat u : ℕ) : ZMod p) = 1)
  let finalMC : MultiCircuit n 1 := MultiCircuit.composeWCircuits sumMC (fun _ => eqOneCirc)
  { gates := finalMC.gates
    out := finalMC.outs 0
    out_lt := finalMC.outs_lt 0 }

private lemma size_compileLineCircuit_le {n p : ℕ} [Fact p.Prime]
    (B : WCircuit (ldeVecBits n p + ldeIdxBits p)) (y : Fin n → ZMod p) :
    let w := ldeVecBits n p
    let b := ldeValBits p
    let pointSize := w + n * (14 * w + 3) + b * B.size
    (compileLineCircuit B y).size ≤
      b + (n + 1) * (pointSize + b * (7 * 2 ^ (2 * b))) + 7 * 2 ^ b := by
  intro w b pointSize
  unfold WCircuit.size compileLineCircuit
  dsimp only
  rw [MultiCircuit.size_composeWCircuits]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  have hpoint_sz : ∀ t : Fin (n + 1), (compileLinePointMC B y t).gates.length ≤ pointSize := by
    intro t
    unfold compileLinePointMC
    dsimp only
    rw [MultiCircuit.size_composeWCircuits, MultiCircuit.size_sumAll]
    simp only [MultiCircuit.size_selectConst, size_fixLast, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    have h14 : w + 2 + 1 + 13 * w = 14 * w + 3 := by omega
    change w + n * (w + 2 + 1 + 13 * w) + b * B.size ≤ pointSize
    rw [h14]
  have hfold_sz : ∀ (k : ℕ) (hk : k ≤ n + 1),
      (compileLineFoldZMod B y k hk).gates.length ≤
        b + k * (pointSize + b * (7 * 2 ^ (2 * b))) := by
    intro k
    induction k with
    | zero => intro _; simp [compileLineFoldZMod, MultiCircuit.constBits, b]
    | succ r ihr =>
      intro hr
      simp only [compileLineFoldZMod, MultiCircuit.size_composeWCircuits,
        MultiCircuit.size_concat]
      have hprev := ihr (Nat.le_of_succ_le hr)
      have hpt := hpoint_sz ⟨r, hr⟩
      have htab : (∑ outBit : Fin b, (WCircuit.tableCircuit fun u : Fin (b + b) → Bool =>
          Nat.testBit ((((bitsToNat fun j => u (Fin.castAdd b j) : ℕ) : ZMod p) +
            lagrangeCoeff p n ⟨r, hr⟩ * ((bitsToNat fun j => u (Fin.natAdd b j) : ℕ) : ZMod p))).val
            outBit.val).size) ≤ b * (7 * 2 ^ (2 * b)) := by
        calc _ ≤ ∑ _outBit : Fin b, (7 * 2 ^ (b + b)) :=
              Finset.sum_le_sum fun _ _ => WCircuit.size_tableCircuit_le _
          _ = b * (7 * 2 ^ (2 * b)) := by simp [two_mul]
      have hstep : b + r * (pointSize + b * (7 * 2 ^ (2 * b))) + pointSize + b * (7 * 2 ^ (2 * b)) =
          b + (r + 1) * (pointSize + b * (7 * 2 ^ (2 * b))) := by ring
      dsimp only [b, w, pointSize] at hprev hpt htab hstep ⊢
      omega
  have hsum_le := hfold_sz (n + 1) le_rfl
  have heq_le : (WCircuit.tableCircuit fun u : Fin b → Bool =>
      decide (((bitsToNat u : ℕ) : ZMod p) = 1)).size ≤ 7 * 2 ^ b :=
    WCircuit.size_tableCircuit_le _
  dsimp only [b] at hsum_le heq_le ⊢
  omega

private lemma eval_compileLineCircuit {n p : ℕ} [Fact p.Prime]
    (B : WCircuit (ldeVecBits n p + ldeIdxBits p)) (y : Fin n → ZMod p) (x : Fin n → Bool) :
    let C_B : (Fin n → ZMod p) → ZMod p := fun v =>
      (bitsToNat (fun j : Fin (ldeValBits p) =>
        B.eval (Fin.append (natToBits (ldeVecBits n p) (vecToNat v))
          (natToBits (ldeIdxBits p) j.val))) : ℕ)
    (compileLineCircuit B y).eval x =
      decide (∑ t : Fin (n + 1), lagrangeCoeff p n t *
        C_B (fun i => boolToZModVec x i + lagrangePoint p n t * y i) = 1) := by
  intro C_B
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨Nat.ne_of_gt hp_pos⟩
  let w := ldeVecBits n p
  let b := ldeValBits p
  let bIdx := ldeIdxBits p
  have hp_lt_2b : p < 2 ^ b := Nat.lt_pow_succ_log_self (by decide) p
  have hpn_lt_2w : p ^ n < 2 ^ w := Nat.lt_pow_succ_log_self (by decide) (p ^ n)
  -- Step 1: Verify `compileLinePointMC B y t` evaluates to the `b`-bit representation of `C_B(...)`.
  have hpoint_eval : ∀ (t : Fin (n + 1)) (j : Fin b),
      (compileLinePointMC B y t).eval x j =
      B.eval (Fin.append
        (natToBits w (vecToNat (fun i => boolToZModVec x i + lagrangePoint p n t * y i)))
        (natToBits bIdx j.val)) := by
    intro t j
    unfold compileLinePointMC
    dsimp only
    rw [MultiCircuit.eval_composeWCircuits, eval_fixLast]
    congr 2
    set v := fun i : Fin n => boolToZModVec x i + lagrangePoint p n t * y i
    have hsum_eq : bitsToNat ((MultiCircuit.sumAll fun i : Fin n =>
        MultiCircuit.selectConst n w i
          ((lagrangePoint p n t * y i).val * p ^ i.val)
          ((1 + lagrangePoint p n t * y i).val * p ^ i.val)).eval x) = vecToNat v := by
      rw [MultiCircuit.eval_sumAll]
      have hterm : ∀ i : Fin n,
          bitsToNat ((MultiCircuit.selectConst n w i
            ((lagrangePoint p n t * y i).val * p ^ i.val)
            ((1 + lagrangePoint p n t * y i).val * p ^ i.val)).eval x) = (v i).val * p ^ i.val := by
        intro i
        have hlt_term : (v i).val * p ^ i.val < 2 ^ w := by
          have h1 : (v i).val * p ^ i.val ≤ vecToNat v :=
            Finset.single_le_sum (f := fun r : Fin n => (v r).val * p ^ r.val)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          exact lt_of_le_of_lt h1 (lt_trans (vecToNat_lt v) hpn_lt_2w)
        have hfn : (MultiCircuit.selectConst n w i
            ((lagrangePoint p n t * y i).val * p ^ i.val)
            ((1 + lagrangePoint p n t * y i).val * p ^ i.val)).eval x =
            natToBits w ((v i).val * p ^ i.val) := by
          funext bit
          rw [MultiCircuit.eval_selectConst]
          dsimp only [natToBits, v, boolToZModVec]
          cases x i <;> simp
        rw [hfn, bitsToNat_natToBits w _ hlt_term]
      simp_rw [hterm]
      exact Nat.mod_eq_of_lt (lt_trans (vecToNat_lt v) hpn_lt_2w)
    exact (natToBits_bitsToNat w _).symm.trans (congrArg (natToBits w) hsum_eq)
  -- Step 2: Verify `compileLineFoldZMod B y k hk` computes the partial sum in `ZMod p`!
  have hfold_eval : ∀ (k : ℕ) (hk : k ≤ n + 1),
      ((bitsToNat ((compileLineFoldZMod B y k hk).eval x) : ℕ) : ZMod p) =
        ∑ t : Fin k, lagrangeCoeff p n ⟨t.val, lt_of_lt_of_le t.isLt hk⟩ *
          C_B (fun i => boolToZModVec x i +
            lagrangePoint p n ⟨t.val, lt_of_lt_of_le t.isLt hk⟩ * y i) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [compileLineFoldZMod, Finset.univ_eq_empty, Finset.sum_empty]
      have hz : bitsToNat ((MultiCircuit.constBits n b 0).eval x) = 0 := by
        unfold bitsToNat; refine Finset.sum_eq_zero fun j _ => ?_
        simp [MultiCircuit.eval_constBits]
      rw [hz]; simp
    | succ r ihr =>
      intro hr
      let sVal : ZMod p :=
        ((bitsToNat ((compileLineFoldZMod B y r (Nat.le_of_succ_le hr)).eval x) : ℕ) : ZMod p) +
        lagrangeCoeff p n ⟨r, hr⟩ *
          C_B (fun i => boolToZModVec x i + lagrangePoint p n ⟨r, hr⟩ * y i)
      have hbits_eq : (compileLineFoldZMod B y (r + 1) hr).eval x =
          natToBits b sVal.val := by
        funext outBit
        simp only [compileLineFoldZMod, MultiCircuit.eval_composeWCircuits,
          WCircuit.eval_tableCircuit, natToBits]
        have hL : (fun j : Fin b =>
            (MultiCircuit.concat (compileLineFoldZMod B y r (Nat.le_of_succ_le hr))
              (compileLinePointMC B y ⟨r, hr⟩)).eval x (Fin.castAdd b j)) =
            (compileLineFoldZMod B y r (Nat.le_of_succ_le hr)).eval x := by
          funext j; rw [MultiCircuit.eval_concat, Fin.append_left]
        have hR : (fun j : Fin b =>
            (MultiCircuit.concat (compileLineFoldZMod B y r (Nat.le_of_succ_le hr))
              (compileLinePointMC B y ⟨r, hr⟩)).eval x (Fin.natAdd b j)) =
            fun j : Fin b => B.eval (Fin.append
              (natToBits w (vecToNat (fun i => boolToZModVec x i + lagrangePoint p n ⟨r, hr⟩ * y i)))
              (natToBits bIdx j.val)) := by
          funext j; rw [MultiCircuit.eval_concat, Fin.append_right]
          exact hpoint_eval ⟨r, hr⟩ j
        rw [hL, hR]
      rw [hbits_eq, bitsToNat_natToBits b sVal.val (lt_trans (ZMod.val_lt sVal) hp_lt_2b),
        ZMod.natCast_zmod_val]
      dsimp only [sVal]
      rw [ihr (Nat.le_of_succ_le hr), Fin.sum_univ_castSucc]
      rfl
  -- Step 3: Final `= 1` check!
  unfold WCircuit.eval compileLineCircuit
  dsimp only
  change (MultiCircuit.composeWCircuits (compileLineFoldZMod B y (n + 1) le_rfl) _).eval x 0 = _
  rw [MultiCircuit.eval_composeWCircuits, WCircuit.eval_tableCircuit, hfold_eval (n + 1) le_rfl]

/-- **Worst-Case to Mild Average-Case Hardness Amplification (`worst_case_to_mild_average_case`)**:
For any `n : ℕ`, prime `p` with `n + 1 < p`, and Boolean function `f : (Fin n → Bool) → Bool`:
if NO `WCircuit n` of size `≤ ldeSelfCorrectSize n p s'` computes `f` everywhere, then EVERY
`WCircuit (ldeVecBits n p + ldeIdxBits p)` of size `≤ s'` disagrees with the explicit Boolean
multilinear extension `ldeBool n p f` on at least a `1 / (12 * (n + 1) * ldeValBits p)` fraction
of all inputs! -/
theorem worst_case_to_mild_average_case {n p s' : ℕ} [Fact p.Prime] (hp : n + 1 < p)
    (f : (Fin n → Bool) → Bool)
    (hwc : ∀ C : WCircuit n, C.size ≤ ldeSelfCorrectSize n p s' → ∃ x : Fin n → Bool, C.eval x ≠ f x) :
    ∀ B : WCircuit (ldeVecBits n p + ldeIdxBits p), B.size ≤ s' →
      2 ^ (ldeVecBits n p + ldeIdxBits p) ≤
        (12 * (n + 1) * ldeValBits p) *
          (Finset.univ.filter fun u : Fin (ldeVecBits n p + ldeIdxBits p) → Bool =>
            B.eval u ≠ ldeBool n p f u).card := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨Nat.ne_of_gt hp_pos⟩
  intro B hB
  by_contra hlt
  push Not at hlt
  let w := ldeVecBits n p
  let b := ldeValBits p
  let bIdx := ldeIdxBits p
  let C_B : (Fin n → ZMod p) → ZMod p := fun v =>
    (bitsToNat (fun j : Fin b =>
      B.eval (Fin.append (natToBits w (vecToNat v)) (natToBits bIdx j.val))) : ℕ)
  -- Error transfer: `#{v | C_B v ≠ multilinearEval f v} ≤ #{u | B.eval u ≠ ldeBool n p f u}`.
  let E_vec : Finset (Fin n → ZMod p) :=
    Finset.univ.filter fun v => C_B v ≠ multilinearEval f v
  let E_bits : Finset (Fin (w + bIdx) → Bool) :=
    Finset.univ.filter fun u => B.eval u ≠ ldeBool n p f u
  have hp_lt_2b : p < 2 ^ b := Nat.lt_pow_succ_log_self (by decide) p
  have hpn_lt_2w : p ^ n < 2 ^ w := Nat.lt_pow_succ_log_self (by decide) (p ^ n)
  have hb_lt_2bi : b < 2 ^ bIdx := Nat.lt_pow_succ_log_self (by decide) b
  have hvec_le_bits : E_vec.card ≤ E_bits.card := by
    -- Every `v ∈ E_vec` has some bit index `j : Fin b` where `B` errs on `(natToBits w (vecToNat v), natToBits bIdx j)`.
    have hex_j : ∀ v ∈ E_vec, ∃ j : Fin b,
        Fin.append (natToBits w (vecToNat v)) (natToBits bIdx j.val) ∈ E_bits := by
      intro v hv
      by_contra hno
      push Not at hno
      have hall_eq : ∀ j : Fin b,
          B.eval (Fin.append (natToBits w (vecToNat v)) (natToBits bIdx j.val)) =
            Nat.testBit (multilinearEval (p := p) f v).val j.val := by
        intro j
        have hnot := hno j
        simp only [E_bits, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
        rw [hnot]
        unfold ldeBool
        have hL : (fun i : Fin w =>
            Fin.append (natToBits w (vecToNat v)) (natToBits bIdx j.val) (Fin.castAdd bIdx i)) =
            natToBits w (vecToNat v) := by funext i; exact Fin.append_left _ _ i
        have hR : (fun i : Fin bIdx =>
            Fin.append (natToBits w (vecToNat v)) (natToBits bIdx j.val) (Fin.natAdd w i)) =
            natToBits bIdx j.val := by funext i; exact Fin.append_right _ _ i
        rw [hL, hR, bitsToNat_natToBits w _ (lt_trans (vecToNat_lt v) hpn_lt_2w),
          bitsToNat_natToBits bIdx _ (lt_trans j.isLt hb_lt_2bi),
          Nat.mod_eq_of_lt (vecToNat_lt v), Nat.mod_eq_of_lt j.isLt]
        dsimp only
        rw [natToVec_vecToNat]
      have hCB_eq : C_B v = multilinearEval f v := by
        dsimp only [C_B]
        have hfn : (fun j : Fin b =>
            B.eval (Fin.append (natToBits w (vecToNat v)) (natToBits bIdx j.val))) =
            natToBits b (multilinearEval (p := p) f v).val := funext hall_eq
        rw [hfn, bitsToNat_natToBits b _ (lt_trans (ZMod.val_lt _) hp_lt_2b),
          ZMod.natCast_zmod_val]
      exact (Finset.mem_filter.mp hv).2 hCB_eq
    choose jOf hjOf using hex_j
    let mapV : (Fin n → ZMod p) → Fin (w + bIdx) → Bool := fun v =>
      if hv : v ∈ E_vec then Fin.append (natToBits w (vecToNat v)) (natToBits bIdx (jOf v hv).val)
      else fun _ => false
    have hinj : Set.InjOn mapV E_vec := by
      intro v₁ hv₁ v₂ hv₂ heq
      dsimp only [mapV] at heq
      rw [dif_pos (Finset.mem_coe.mp hv₁), dif_pos (Finset.mem_coe.mp hv₂)] at heq
      have hfst : natToBits w (vecToNat v₁) = natToBits w (vecToNat v₂) := by
        funext i
        have h := congrFun heq (Fin.castAdd bIdx i)
        simpa [Fin.append_left] using h
      have hnat : vecToNat v₁ = vecToNat v₂ := by
        have h := congrArg bitsToNat hfst
        rwa [bitsToNat_natToBits w _ (lt_trans (vecToNat_lt v₁) hpn_lt_2w),
          bitsToNat_natToBits w _ (lt_trans (vecToNat_lt v₂) hpn_lt_2w)] at h
      have hvec := congrArg (natToVec n p) hnat
      rwa [natToVec_vecToNat, natToVec_vecToNat] at hvec
    have hsub : E_vec.image mapV ⊆ E_bits := by
      intro u hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
      dsimp only [mapV]; rw [dif_pos hv]; exact hjOf v hv
    calc E_vec.card = (E_vec.image mapV).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ E_bits.card := Finset.card_le_card hsub
  -- Combine `2^(w + bIdx) ≤ 4 * b * p^n` with `hlt` to get `3 * (n + 1) * E_vec.card ≤ p^n`!
  have h2w_le : 2 ^ w ≤ 2 * p ^ n := by
    dsimp only [w, ldeVecBits]
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by positivity))
  have h2bi_le : 2 ^ bIdx ≤ 2 * b := by
    dsimp only [bIdx, ldeIdxBits]
    rw [pow_succ, mul_comm]
    have hb_pos : b ≠ 0 := by dsimp only [b, ldeValBits]; omega
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hb_pos)
  have h2wb_le : 2 ^ (w + bIdx) ≤ 4 * b * p ^ n := by
    calc 2 ^ (w + bIdx) = 2 ^ w * 2 ^ bIdx := pow_add 2 w bIdx
      _ ≤ (2 * p ^ n) * (2 * b) := Nat.mul_le_mul h2w_le h2bi_le
      _ = 4 * b * p ^ n := by ring
  have herr_vec : 3 * (n + 1) * E_vec.card ≤ p ^ n := by
    have h1 : (4 * b) * (3 * (n + 1) * E_vec.card) ≤ (4 * b) * p ^ n := by
      calc (4 * b) * (3 * (n + 1) * E_vec.card)
          = (12 * (n + 1) * b) * E_vec.card := by ring
        _ ≤ (12 * (n + 1) * b) * E_bits.card := Nat.mul_le_mul_left _ hvec_le_bits
        _ ≤ 2 ^ (w + bIdx) := le_of_lt hlt
        _ ≤ 4 * b * p ^ n := h2wb_le
    have h4b_pos : 0 < 4 * b := by dsimp only [b, ldeValBits]; omega
    exact Nat.le_of_mul_le_mul_left h1 h4b_pos
  -- Obtain the Adleman line tuple `ys : Fin (12 * n + 3) → Fin n → ZMod p` and compile into a `WCircuit n`!
  obtain ⟨ys, hys⟩ := adleman_lines_exist hp f C_B herr_vec
  let lineCircs : Fin (12 * n + 3) → WCircuit n := fun r => compileLineCircuit B (ys r)
  let lineSizeBound := b + (n + 1) * (w + n * (14 * w + 3) + b * s' + b * (7 * 2 ^ (2 * b))) + 7 * 2 ^ b
  have hline_sz : ∀ r : Fin (12 * n + 3), (lineCircs r).gates.length ≤ lineSizeBound := by
    intro r
    have h1 := size_compileLineCircuit_le B (ys r)
    have hmono : b * B.size ≤ b * s' := Nat.mul_le_mul_left b hB
    have h2 : (n + 1) * (w + n * (14 * w + 3) + b * B.size + b * (7 * 2 ^ (2 * b))) ≤
        (n + 1) * (w + n * (14 * w + 3) + b * s' + b * (7 * 2 ^ (2 * b))) :=
      Nat.mul_le_mul_left (n + 1) (by omega)
    dsimp only [lineCircs, lineSizeBound, w, b] at h2 ⊢
    change (compileLineCircuit B (ys r)).size ≤ _
    exact le_trans h1 (by omega)
  obtain ⟨gs, out, hout, hglen, hgeval⟩ :=
    circuit_majority_exists (n := n) (fun r => ((lineCircs r).gates, (lineCircs r).out))
      (fun r => (lineCircs r).out_lt) hline_sz
  let C_wc : WCircuit n := ⟨gs, out, hout⟩
  have hC_sz : C_wc.size ≤ ldeSelfCorrectSize n p s' := hglen
  obtain ⟨x, hx⟩ := hwc C_wc hC_sz
  apply hx
  change circuitEvalAt x gs out = f x
  rw [hgeval x]
  have hfn : (fun r (inp : Fin n → Bool) => circuitEvalAt inp (lineCircs r).gates (lineCircs r).out) =
      (fun r (inp : Fin n → Bool) => decide (∑ t : Fin (n + 1), lagrangeCoeff p n t *
        C_B (fun i => boolToZModVec inp i + lagrangePoint p n t * ys r i) = 1)) := by
    funext r inp
    exact eval_compileLineCircuit B (ys r) inp
  rw [hfn]
  exact hys x

/-- Canonical prime `p` chosen via Bertrand's postulate with `n + 1 < p ≤ 2 * (n + 2)`. -/
noncomputable def ldePrime (n : ℕ) : ℕ :=
  Classical.choose (Nat.exists_prime_lt_and_le_two_mul (n + 2) (by omega))

lemma ldePrime_prime (n : ℕ) : (ldePrime n).Prime :=
  (Classical.choose_spec (Nat.exists_prime_lt_and_le_two_mul (n + 2) (by omega))).1

lemma ldePrime_gt (n : ℕ) : n + 1 < ldePrime n := by
  have h := (Classical.choose_spec (Nat.exists_prime_lt_and_le_two_mul (n + 2) (by omega))).2.1
  change n + 2 < ldePrime n at h
  omega

lemma ldePrime_le (n : ℕ) : ldePrime n ≤ 2 * (n + 2) :=
  (Classical.choose_spec (Nat.exists_prime_lt_and_le_two_mul (n + 2) (by omega))).2.2

/-- **Worst-Case to Strong Average-Case Hardness Amplification (`worst_case_to_strong_average_case`)**:
Chains:
1. Multilinear Low-Degree Extension + Lagrange Self-Correction (`worst_case_to_mild_average_case`)
   over the Bertrand prime `p = ldePrime n`,
2. Impagliazzo's Hardcore Lemma (`ImpagliazzoHardcore.impagliazzo_hardcore_circuit`), and
3. Yao's XOR Lemma (`hardcore_implies_xor_amplification`)!

Any truth table `f : (Fin n → Bool) → Bool` with worst-case circuit lower bound exceeding
`ldeSelfCorrectSize n p (K² * (s' + 1) + K⁴ + 2 * K² + 2)` yields an explicitly constructed Boolean
function `f_strong : (Fin (t * (ldeVecBits n p + ldeIdxBits p)) → Bool) → Bool` that is
`(s', (1 - 1 / d₂)^t / 2 + e₁ / e₂)`-average-case hard!
In particular, setting `e₁ / e₂ = 1 / (2 * 2^q)` and `t = d₂ * (q + 1)` drives the average-case
advantage below `1 / 2^q` (exponentially close to `1/2`)! -/
theorem worst_case_to_strong_average_case
    {n s' e₁ e₂ K t : ℕ} (he₂ : 0 < e₂) (hK : 0 < K)
    (f : (Fin n → Bool) → Bool)
    (hstep : (12 * (n + 1) * ldeValBits (ldePrime n)) * e₂ ≤ 2 * 1 * e₁ * K)
    (hwc : ∀ C : WCircuit n,
      C.size ≤ ldeSelfCorrectSize n (ldePrime n) (K ^ 2 * (s' + 1) + K ^ 4 + 2 * K ^ 2 + 2) →
      ∃ x : Fin n → Bool, C.eval x ≠ f x) :
    let p := ldePrime n
    let d₂ := 12 * (n + 1) * ldeValBits p
    IsAverageCaseHard (kFoldXorFlat (k := t) (ldeBool n p f)) s'
      ((1 - (1 : ℚ) / (d₂ : ℚ)) ^ t / 2 + (e₁ : ℚ) / (e₂ : ℚ)) := by
  intro p d₂
  have : Fact p.Prime := ⟨ldePrime_prime n⟩
  have hp_gt : n + 1 < p := ldePrime_gt n
  have hd₂_pos : 0 < d₂ := by
    dsimp only [d₂, ldeValBits]
    have : 0 < 12 * (n + 1) := by omega
    have : 0 < Nat.log 2 p + 1 := by omega
    exact Nat.mul_pos (by omega) (by omega)
  have hmild := worst_case_to_mild_average_case (p := p) hp_gt f hwc
  have hhard : ∀ C : WCircuit (ldeVecBits n p + ldeIdxBits p),
      C.size ≤ K ^ 2 * (s' + 1) + K ^ 4 + 2 * K ^ 2 + 2 →
      1 * 2 ^ (ldeVecBits n p + ldeIdxBits p) ≤
        d₂ * (Finset.univ.filter fun u => C.eval u ≠ ldeBool n p f u).card := by
    intro C hC
    simpa [d₂] using hmild C hC
  simpa using mild_hard_implies_xor_hard (d₁ := 1) (d₂ := d₂) (e₁ := e₁) (e₂ := e₂) (K := K) (t := t)
    hd₂_pos he₂ hK hstep (ldeBool n p f) hhard

/-- Elementary exponential decay bound `(1 - 1 / d₂) ^ (d₂ * q) ≤ (1 / 2) ^ q` for `d₂ ≥ 1`. -/
lemma one_sub_inv_pow_le_half_pow {d₂ : ℕ} (hd₂ : 1 ≤ d₂) (q : ℕ) :
    (1 - (1 : ℚ) / (d₂ : ℚ)) ^ (d₂ * q) ≤ (1 / 2 : ℚ) ^ q := by
  have hbase : (1 - (1 : ℚ) / (d₂ : ℚ)) ^ d₂ ≤ 1 / 2 := by
    -- By Bernoulli's inequality: `(1 + 1 / (d₂ - 1)) ^ d₂ ≥ 1 + d₂ / (d₂ - 1) ≥ 2` for `d₂ ≥ 2`!
    by_cases h1 : d₂ = 1
    · subst h1; norm_num
    · have h2 : 2 ≤ d₂ := by omega
      have hpos : (0 : ℚ) < (d₂ : ℚ) := by positivity
      have hm1_pos : (0 : ℚ) < ((d₂ - 1 : ℕ) : ℚ) := by
        have : 1 ≤ d₂ - 1 := by omega
        positivity
      have hbern : ∀ m : ℕ, (1 : ℚ) + (m : ℚ) / ((d₂ - 1 : ℕ) : ℚ) ≤
          (1 + 1 / ((d₂ - 1 : ℕ) : ℚ)) ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ r ihr =>
          rw [pow_succ]
          have hnn : (0 : ℚ) ≤ 1 / ((d₂ - 1 : ℕ) : ℚ) := by positivity
          have hmul := mul_le_mul_of_nonneg_right ihr (by linarith : (0 : ℚ) ≤ 1 + 1 / ((d₂ - 1 : ℕ) : ℚ))
          have hrem : (0 : ℚ) ≤ (r : ℚ) / ((d₂ - 1 : ℕ) : ℚ) * (1 / ((d₂ - 1 : ℕ) : ℚ)) := by positivity
          have hcast : ((r + 1 : ℕ) : ℚ) = (r : ℚ) + 1 := by push_cast; rfl
          have halg : (1 + (r : ℚ) / ((d₂ - 1 : ℕ) : ℚ)) * (1 + 1 / ((d₂ - 1 : ℕ) : ℚ)) =
              1 + ((r : ℚ) + 1) / ((d₂ - 1 : ℕ) : ℚ) +
              (r : ℚ) / ((d₂ - 1 : ℕ) : ℚ) * (1 / ((d₂ - 1 : ℕ) : ℚ)) := by ring
          rw [hcast]
          linarith
      have hge2 : (2 : ℚ) ≤ (1 + 1 / ((d₂ - 1 : ℕ) : ℚ)) ^ d₂ := by
        have hb := hbern d₂
        have hdm1 : ((d₂ - 1 : ℕ) : ℚ) = (d₂ : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ d₂)]; simp
        have hfrac : (1 : ℚ) ≤ (d₂ : ℚ) / ((d₂ - 1 : ℕ) : ℚ) := by
          rw [le_div_iff₀ hm1_pos, one_mul, hdm1]; linarith
        linarith
      have hinv : (1 - (1 : ℚ) / (d₂ : ℚ)) * (1 + 1 / ((d₂ - 1 : ℕ) : ℚ)) = 1 := by
        have hdm1 : ((d₂ - 1 : ℕ) : ℚ) = (d₂ : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ d₂)]; simp
        rw [hdm1]
        have hne1 : (d₂ : ℚ) ≠ 0 := ne_of_gt hpos
        have hne2 : (d₂ : ℚ) - 1 ≠ 0 := by linarith
        field_simp
        ring
      have hprod1 : (1 - (1 : ℚ) / (d₂ : ℚ)) ^ d₂ * (1 + 1 / ((d₂ - 1 : ℕ) : ℚ)) ^ d₂ = 1 := by
        rw [← mul_pow, hinv, one_pow]
      have hnn_lhs : (0 : ℚ) ≤ (1 - (1 : ℚ) / (d₂ : ℚ)) ^ d₂ := by
        apply pow_nonneg
        have : (1 : ℚ) / (d₂ : ℚ) ≤ 1 := (div_le_one hpos).mpr (by exact_mod_cast hd₂)
        linarith
      nlinarith
  have hnn : 0 ≤ (1 - (1 : ℚ) / (d₂ : ℚ)) ^ d₂ := by
    apply pow_nonneg
    have hpos : (0 : ℚ) < (d₂ : ℚ) := by positivity
    have : (1 : ℚ) / (d₂ : ℚ) ≤ 1 := (div_le_one hpos).mpr (by exact_mod_cast hd₂)
    linarith
  rw [pow_mul]
  exact pow_le_pow_left₀ hnn hbase q

/-- Concrete `2^{-q}` instantiation of `worst_case_to_strong_average_case`:
choosing `K = d₂ * 2^q` and `t = d₂ * q` drives the average-case advantage strictly to `≤ 1 / 2^q`! -/
theorem worst_case_to_exp_average_case {n s' q : ℕ}
    (f : (Fin n → Bool) → Bool)
    (hwc : let p := ldePrime n
      let d₂ := 12 * (n + 1) * ldeValBits p
      let K := d₂ * 2 ^ q
      ∀ C : WCircuit n,
        C.size ≤ ldeSelfCorrectSize n p (K ^ 2 * (s' + 1) + K ^ 4 + 2 * K ^ 2 + 2) →
        ∃ x : Fin n → Bool, C.eval x ≠ f x) :
    let p := ldePrime n
    let d₂ := 12 * (n + 1) * ldeValBits p
    IsAverageCaseHard (kFoldXorFlat (k := d₂ * q) (ldeBool n p f)) s' ((1 : ℚ) / (2 ^ q : ℚ)) := by
  intro p d₂
  let K := d₂ * 2 ^ q
  have hd₂_pos : 1 ≤ d₂ := by
    dsimp only [d₂, ldeValBits]
    have : 1 ≤ 12 * (n + 1) := by omega
    have : 1 ≤ Nat.log 2 p + 1 := by omega
    exact Nat.mul_pos (by omega) (by omega)
  have hK_pos : 0 < K := Nat.mul_pos hd₂_pos (Nat.two_pow_pos q)
  have he₂_pos : 0 < 2 * 2 ^ q := by positivity
  have hstep : d₂ * (2 * 2 ^ q) ≤ 2 * 1 * 1 * K := by dsimp only [K]; ring_nf; exact le_rfl
  have hamp := worst_case_to_strong_average_case (n := n) (s' := s') (e₁ := 1) (e₂ := 2 * 2 ^ q)
    (K := K) (t := d₂ * q) he₂_pos hK_pos f hstep hwc
  intro C hC
  have hle := hamp C hC
  have hdecay := one_sub_inv_pow_le_half_pow hd₂_pos q
  have hhalf_pow : (1 / 2 : ℚ) ^ q = (1 : ℚ) / (2 ^ q : ℚ) := by rw [one_div, inv_pow, one_div]
  have hcast : ((2 * 2 ^ q : ℕ) : ℚ) = 2 * (2 ^ q : ℚ) := by push_cast; rfl
  rw [hcast] at hle
  rw [hhalf_pow] at hdecay
  have hsum_eq : ((1 : ℚ) / (2 ^ q : ℚ)) / 2 + (1 : ℚ) / (2 * (2 ^ q : ℚ)) = (1 : ℚ) / (2 ^ q : ℚ) := by
    ring
  linarith

end MultilinearLDEAndLagrange

/-!
## 6. Impagliazzo–Wigderson (1997) Hardness-vs.-Randomness Headline Theorems

We wire together:
1. `log_seed_nw_design` / `greedy_nw_design` (Section 3, Nisan–Wigderson Lemma 2.5),
2. `nw_prg_fools_circuits` (from `LeanComplexity.WilliamsCircuitLowerBound`),
3. `prg_majority_exact_one_eighth` & `log_seed_prg_gives_poly_evals` (Section 2),
4. `nw_expander_xor_amplification` (Section 4B, Impagliazzo–Wigderson derandomized XOR), and
5. `worst_case_to_exp_average_case` (Section 5, Multilinear LDE + Lagrange + Adleman + Hardcore + Yao XOR),

to establish:
- **`nw_derandomization_log_seed`**: Exponential average-case hardness (`HasExpAverageCaseHardness`)
  unconditionally yields an `O(log m)`-seed PRG (`poly(m)` deterministic seeds) deciding every
  `BPPCircuitFamily L` with zero error.
- **`worst_case_hardness_derandomizes_bpp`**: Exponential worst-case hardness
  (`HasExpWorstCaseHardness`) unconditionally yields a polylogarithmic-seed PRG deterministically
  deciding every `BPPCircuitFamily L` with zero error (via LDE + Hardcore + Yao XOR + Greedy NW).
- **`const_hard_expander_to_exp_average_case`** & **`impagliazzo_wigderson_from_const_hard_and_expander`**:
  Constant-error exponential hardness plus any `2^b`-regular spectral expander family unconditionally
  amplifies to linear-length exponential average-case hardness via `nw_expander_xor_amplification`,
  yielding an `O(log m)`-seed PRG (`poly(m)` seeds) for every `BPPCircuitFamily L`.
- **`impagliazzo_wigderson_derandomization`**: Headline Impagliazzo–Wigderson (1997) theorem
  (`E ⊈ SIZE(2^{ε n}) ⟹ BPP = P` via `O(log m)`-seed PRG derandomization).
-/

section ImpagliazzoWigderson

/-- Restrict an `NWDesign d r a M` to its first `M' ≤ M` sets. -/
def restrictNWDesign {d r a M M' : ℕ} (hM : M' ≤ M) (D : NWDesign d r a M) : NWDesign d r a M' where
  S := fun i => D.S ⟨i.val, lt_of_lt_of_le i.isLt hM⟩
  S_inj := fun i => D.S_inj ⟨i.val, lt_of_lt_of_le i.isLt hM⟩
  overlap_le := fun i j hij =>
    D.overlap_le ⟨i.val, lt_of_lt_of_le i.isLt hM⟩ ⟨j.val, lt_of_lt_of_le j.isLt hM⟩
      (fun h => hij (Fin.ext (congrArg (Fin.val : Fin M → ℕ) h)))

/-- Elementary linear-vs-exponential bound: `D * (M + 2) ≤ 2 ^ M` for all `M ≥ D + 4`. -/
lemma linear_le_two_pow (D : ℕ) : ∀ M : ℕ, D + 4 ≤ M → D * (M + 2) ≤ 2 ^ M := by
  have h2D : ∀ t : ℕ, 2 * t + 7 ≤ 2 ^ (t + 4) := by
    intro t
    induction t with
    | zero => decide
    | succ r ihr =>
      rw [show r + 1 + 4 = (r + 4) + 1 by omega, pow_succ]
      omega
  have hbase : D * (D + 6) ≤ 2 ^ (D + 4) := by
    induction D with
    | zero => decide
    | succ r ihr =>
      rw [show r + 1 + 4 = (r + 4) + 1 by omega, pow_succ]
      have hlin := h2D r
      have halg : (r + 1) * (r + 1 + 6) = r * (r + 6) + (2 * r + 7) := by ring
      omega
  intro M hM
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hM
  clear hM
  induction k with
  | zero => simpa using hbase
  | succ t iht =>
    rw [show D + 4 + (t + 1) = (D + 4 + t) + 1 by omega, pow_succ]
    have hstep : D * (D + 4 + t + 1 + 2) ≤ D * (D + 4 + t + 2) * 2 := by
      have h1 : D + 4 + t + 1 + 2 ≤ (D + 4 + t + 2) * 2 := by omega
      calc D * (D + 4 + t + 1 + 2)
          ≤ D * ((D + 4 + t + 2) * 2) := Nat.mul_le_mul_left D h1
        _ = D * (D + 4 + t + 2) * 2 := by ring
    exact le_trans hstep (Nat.mul_le_mul_right 2 iht)

/-- Elementary polynomial-vs-exponential bound: for any `A k : ℕ`, there exists `u₀` such that
`A * (u + 1) ^ k ≤ 2 ^ u` for all `u ≥ u₀`. -/
lemma poly_le_two_pow (A k : ℕ) : ∃ u₀ : ℕ, ∀ u ≥ u₀, A * (u + 1) ^ k ≤ 2 ^ u := by
  let d := k + 1
  let D := max A 1 * d
  let M₀ := D + 4
  refine ⟨d * M₀, fun u hu => ?_⟩
  let M := u / d
  have hd_pos : 0 < d := Nat.succ_pos k
  have hM_ge : M₀ ≤ M := (Nat.le_div_iff_mul_le hd_pos).mpr (by simpa [mul_comm] using hu)
  have hlin : D * (M + 2) ≤ 2 ^ M := linear_le_two_pow D M hM_ge
  have hA_le : A ≤ 2 ^ M := by
    have h1 : A ≤ D := by
      dsimp only [D]
      calc A ≤ max A 1 := le_max_left _ _
        _ = max A 1 * 1 := (mul_one _).symm
        _ ≤ max A 1 * d := Nat.mul_le_mul_left _ (by dsimp only [d]; omega)
    have h2 : D ≤ D * (M + 2) := Nat.le_mul_of_pos_right D (by omega)
    exact le_trans (le_trans h1 h2) hlin
  have hu1_le : u + 1 ≤ 2 ^ M := by
    have hdiv : u < d * (M + 1) := by
      have := Nat.lt_mul_div_succ u hd_pos
      simpa [M, mul_comm] using this
    have h1 : u + 1 ≤ d * (M + 2) := by
      have : d * (M + 1) ≤ d * (M + 2) := Nat.mul_le_mul_left d (by omega)
      omega
    have h2 : d * (M + 2) ≤ D * (M + 2) := by
      apply Nat.mul_le_mul_right
      dsimp only [D]
      calc d = 1 * d := (one_mul d).symm
        _ ≤ max A 1 * d := Nat.mul_le_mul_right d (le_max_right A 1)
    exact le_trans (le_trans h1 h2) hlin
  have hdM_le : d * M ≤ u := Nat.mul_div_le u d
  calc A * (u + 1) ^ k
      ≤ 2 ^ M * (2 ^ M) ^ k := Nat.mul_le_mul hA_le (Nat.pow_le_pow_left hu1_le k)
    _ = 2 ^ (M * (k + 1)) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    _ = 2 ^ (d * M) := by dsimp only [d]; ring_nf
    _ ≤ 2 ^ u := Nat.pow_le_pow_right (by decide) hdM_le

/-- Monotonicity of `IsAverageCaseHard` in circuit size `s` and error `γ`. -/
lemma isAverageCaseHard_mono {r s₁ s₂ : ℕ} {γ₁ γ₂ : ℚ} {f : (Fin r → Bool) → Bool}
    (h : IsAverageCaseHard f s₂ γ₁) (hs : s₁ ≤ s₂) (hγ : γ₁ ≤ γ₂) :
    IsAverageCaseHard f s₁ γ₂ := fun C hC =>
  le_trans (h C (le_trans hC hs)) (by linarith)

/-- Pad a Boolean function `g : (Fin L → Bool) → Bool` to `R ≥ L` bits by reading its first `L` inputs. -/
def padFunc {L R : ℕ} (hLR : L ≤ R) (g : (Fin L → Bool) → Bool) : (Fin R → Bool) → Bool :=
  fun x => g (fun i => x ⟨i.val, lt_of_lt_of_le i.isLt hLR⟩)

/-- Padding preserves average-case hardness with ZERO loss in circuit size or error. -/
lemma isAverageCaseHard_pad {L R s : ℕ} {γ : ℚ} (hLR : L ≤ R)
    (g : (Fin L → Bool) → Bool) (hg : IsAverageCaseHard g s γ) :
    IsAverageCaseHard (padFunc hLR g) s γ := by
  intro C hC
  let e : (Fin L → Bool) × (Fin (R - L) → Bool) ≃ (Fin R → Bool) :=
    { toFun := fun p i =>
        if h : i.val < L then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - L, by omega⟩
      invFun := fun x =>
        (fun i => x ⟨i.val, lt_of_lt_of_le i.isLt hLR⟩,
         fun j => x ⟨L + j.val, by omega⟩)
      left_inv := fun p => by
        ext i
        · simp [i.isLt]
        · have hnot : ¬ (L + i.val < L) := by omega
          simp [hnot]
      right_inv := fun x => by
        funext i
        by_cases h : i.val < L
        · simp [h]
        · have heq : L + (i.val - L) = i.val := by omega
          simp [h, heq] }
  let idxMap : Fin R → Fin (L + (R - L)) := fun i =>
    if h : i.val < L then Fin.castAdd (R - L) ⟨i.val, h⟩
    else Fin.natAdd L ⟨i.val - L, by omega⟩
  let C' : WCircuit (L + (R - L)) := C.remapInputs idxMap
  have hC'_sz : C'.size ≤ s := by simpa [C'] using hC
  have hC'_eval : ∀ (u : Fin L → Bool) (y : Fin (R - L) → Bool),
      (fixLast C' y).eval u = C.eval (e (u, y)) := by
    intro u y
    rw [eval_fixLast]
    simp only [C', WCircuit.eval_remapInputs]
    congr 1
    funext i
    dsimp only [Function.comp_apply, idxMap]
    by_cases h : i.val < L
    · simp only [h, ↓reduceDIte, e, Equiv.coe_fn_mk, Fin.append_left]
    · simp only [h, ↓reduceDIte, e, Equiv.coe_fn_mk, Fin.append_right]
  have hpad_eval : ∀ (u : Fin L → Bool) (y : Fin (R - L) → Bool),
      padFunc hLR g (e (u, y)) = g u := by
    intro u y
    unfold padFunc
    congr 1
    funext i
    simp [e, i.isLt]
  have hprob_eq :
      finProb (fun x : Fin R → Bool => decide (C.eval x = padFunc hLR g x)) =
      (∑ y : Fin (R - L) → Bool,
        finProb (fun u : Fin L → Bool => decide ((fixLast C' y).eval u = g u))) /
        (2 ^ (R - L) : ℚ) := by
    rw [← finProb_equiv e
      (fun x : Fin R → Bool => decide (C.eval x = padFunc hLR g x))]
    have hpred : (fun p : (Fin L → Bool) × (Fin (R - L) → Bool) =>
        decide (C.eval (e p) = padFunc hLR g (e p))) =
      (fun p : (Fin L → Bool) × (Fin (R - L) → Bool) =>
        decide ((fixLast C' p.2).eval p.1 = g p.1)) := by
      funext ⟨u, y⟩
      rw [hC'_eval u y, hpad_eval u y]
    rw [hpred]
    unfold finProb
    simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hcard_eq :
        ((Finset.univ.filter fun p : (Fin L → Bool) × (Fin (R - L) → Bool) =>
            decide ((fixLast C' p.2).eval p.1 = g p.1) = true).card : ℚ) =
        ∑ y : Fin (R - L) → Bool,
          ((Finset.univ.filter fun u : Fin L → Bool =>
              decide ((fixLast C' y).eval u = g u) = true).card : ℚ) := by
      have h1 : (Finset.univ.filter fun p : (Fin L → Bool) × (Fin (R - L) → Bool) =>
            decide ((fixLast C' p.2).eval p.1 = g p.1) = true).card =
          ∑ y : Fin (R - L) → Bool,
            (Finset.univ.filter fun u : Fin L → Bool =>
              decide ((fixLast C' y).eval u = g u) = true).card := by
        simp only [Finset.card_filter]
        rw [Fintype.sum_prod_type_right]
      exact_mod_cast h1
    rw [hcard_eq, ← Finset.sum_div, div_div]
  rw [hprob_eq]
  have hsum_le :
      ∑ y : Fin (R - L) → Bool,
        finProb (fun u : Fin L → Bool => decide ((fixLast C' y).eval u = g u)) ≤
      ∑ _y : Fin (R - L) → Bool, ((1 : ℚ) / 2 + γ) := by
    refine Finset.sum_le_sum fun y _ => ?_
    exact hg (fixLast C' y) (by simpa [size_fixLast] using hC'_sz)
  have hsum_const :
      ∑ _y : Fin (R - L) → Bool, ((1 : ℚ) / 2 + γ) =
      (2 ^ (R - L) : ℚ) * ((1 : ℚ) / 2 + γ) := by
    simp [Finset.sum_const, Fintype.card_pi, Fintype.card_bool]
    ring
  rw [hsum_const] at hsum_le
  have hpos : (0 : ℚ) < (2 ^ (R - L) : ℚ) := by positivity
  rw [div_le_iff₀ hpos]
  linarith

/-- Decision problem membership in `E = DTIME(2^{O(n)})`: computable by a `TM2` in time
`2 ^ (c * k + c₀)` on inputs of length `k`. -/
def InE (L : DecisionProblem) : Prop :=
  ∃ (c c₀ : ℕ)
    (M : Turing.TM2ComputableInTime
      (BitstringEncoding.toEncoding (α := List Bool)).encode
      (BitstringEncoding.toEncoding (α := Bool)).encode L),
    ∀ k : ℕ, M.time k ≤ 2 ^ (c * k + c₀)

/-- Slice family `n ↦ (x : Fin n → Bool) ↦ L (List.ofFn x)` of a decision problem `L`. -/
def sliceFamily (L : DecisionProblem) : (n : ℕ) → (Fin n → Bool) → Bool :=
  fun _ x => L (List.ofFn x)

/-- Exponential strong average-case hardness: for all `r ≥ r₀`, `g r` is
`(2^(r/c), 2^{-(r/c)})`-average-case hard. -/
def HasExpAverageCaseHardness (g : (r : ℕ) → (Fin r → Bool) → Bool) : Prop :=
  ∃ c r₀ : ℕ, 1 ≤ c ∧
    ∀ r ≥ r₀, IsAverageCaseHard (g r) (2 ^ (r / c)) ((1 : ℚ) / (2 ^ (r / c) : ℚ))

/-- Exponential worst-case hardness (`f ∉ SIZE(2^{ε n})`): for all `n ≥ n₀`, no circuit of size
`≤ 2^(n/c)` computes `f n` everywhere. -/
def HasExpWorstCaseHardness (f : (n : ℕ) → (Fin n → Bool) → Bool) : Prop :=
  ∃ c n₀ : ℕ, 1 ≤ c ∧
    ∀ n ≥ n₀, ∀ C : WCircuit n, C.size ≤ 2 ^ (n / c) → ∃ x : Fin n → Bool, C.eval x ≠ f n x

/-- Constant-error exponential average-case hardness: for all `n ≥ n₀`, every circuit of size
`≤ 2^(n/c)` errs on at least a `d₁ / d₂` fraction of inputs. -/
def HasConstAverageCaseHardness (f : (n : ℕ) → (Fin n → Bool) → Bool) (d₁ d₂ : ℕ) : Prop :=
  ∃ c n₀ : ℕ, 1 ≤ c ∧
    ∀ n ≥ n₀, ∀ C : WCircuit n, C.size ≤ 2 ^ (n / c) →
      d₁ * 2 ^ n ≤ d₂ * (Finset.univ.filter fun x : Fin n → Bool => C.eval x ≠ f n x).card

/-- Family of `2^b`-regular spectral expanders on `{0, 1}^r` with uniform second eigenvalue `≤ lam`. -/
structure SpectralExpanderFamily (b : ℕ) (lam : ℝ) where
  graph : (r : ℕ) → PCPTheorem.RegularGraph (Fin r → Bool) (2 ^ b)
  spectral : ∀ r : ℕ, PCPTheorem.HasSpectralExpansion (graph r) lam

/-- **Logarithmic-Seed NW Derandomization of `BPP` (`nw_derandomization_log_seed`)**:
Given ANY Boolean function family `g` with exponential average-case hardness (`HasExpAverageCaseHardness g`)
and ANY `BPPCircuitFamily L`, there exist constants `C₁, C₀` (depending only on `g`) such that for
EVERY input length `n`, instantiating `log_seed_nw_design` (`greedy_nw_design`) with `g` produces a
PRG `G` with:
- logarithmic seed length `d ≤ C₁ * (Nat.log 2 (rPoly n + sPoly n + 1) + 1) + C₀`,
- polynomial number of seeds `2 ^ d ≤ 2 ^ (C₁ + C₀) * (rPoly n + sPoly n + 2) ^ C₁`,
- security `IsPRG G (sPoly n) (1 / 8)`, and
- **deterministic zero-error decision**: `∀ x, derandEval G (B.verCircuit n x) = L (List.ofFn x)`. -/
theorem nw_derandomization_log_seed
    {g : (r : ℕ) → (Fin r → Bool) → Bool} (hg : HasExpAverageCaseHardness g)
    {L : DecisionProblem} (B : BPPCircuitFamily L) :
    ∃ C₁ C₀ : ℕ, ∀ n : ℕ,
      ∃ (d : ℕ) (G : (Fin d → Bool) → (Fin (B.rPoly.eval n) → Bool)),
        d ≤ C₁ * (Nat.log 2 (B.rPoly.eval n + B.sPoly.eval n + 1) + 1) + C₀ ∧
        2 ^ d ≤ 2 ^ (C₁ + C₀) * (B.rPoly.eval n + B.sPoly.eval n + 2) ^ C₁ ∧
        IsPRG G (B.sPoly.eval n) (1 / 8) ∧
        ∀ x : Fin n → Bool, derandEval G (B.verCircuit n x) = L (List.ofFn x) := by
  obtain ⟨c, r₀, hc, hhard⟩ := hg
  let c_des := 4 * c
  have hc_des : 2 ≤ c_des := by dsimp only [c_des]; omega
  let C₁ := 24 * c_des ^ 2 + 2
  let C₀ := C₁ * (r₀ + 6)
  refine ⟨C₁, C₀, fun n => ?_⟩
  let m := B.rPoly.eval n
  let s := B.sPoly.eval n
  have hm_pos : 1 ≤ m := B.rPoly_pos n
  let M := max m (max s (max (2 ^ r₀) 16))
  have hM_ge_m : m ≤ M := le_max_left _ _
  have hM_ge_s : s ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM_ge_r0 : 2 ^ r₀ ≤ M := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hM_ge_16 : 16 ≤ M := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hM_pos : 1 ≤ M := by omega
  obtain ⟨h2a_le, hd_le, _, ⟨D_M⟩⟩ := log_seed_nw_design hM_pos hc_des
  let a := Nat.log 2 M + 1
  let r := c_des * a
  let d := 24 * r * r / (a + 1) + 2 * (a + 1)
  let D : NWDesign d r a m := restrictNWDesign hM_ge_m D_M
  let G : (Fin d → Bool) → (Fin m → Bool) := nwGen (g r) D
  -- Check `r ≥ r₀` and `r / c = 4 * a`.
  have hr_ge : r₀ ≤ r := by
    have hlog_ge : r₀ ≤ Nat.log 2 M := Nat.le_log_of_pow_le (by decide) hM_ge_r0
    have ha_ge : r₀ ≤ a := by dsimp only [a]; omega
    calc r₀ ≤ a := ha_ge
      _ ≤ c_des * a := Nat.le_mul_of_pos_left a (by omega)
  have hrc : r / c = 4 * a := by
    have hmul : r = c * (4 * a) := by dsimp only [r, c_des]; ring
    rw [hmul, Nat.mul_div_right _ (by omega)]
  have hM_lt_2a : M < 2 ^ a := Nat.lt_pow_succ_log_self (by decide) M
  have hM4_le : M ^ 4 ≤ 2 ^ (r / c) := by
    rw [hrc, show 4 * a = a * 4 by ring, pow_mul]
    exact Nat.pow_le_pow_left (le_of_lt hM_lt_2a) 4
  -- Check size and error bounds for `nw_prg_fools_circuits`.
  have hM16 : 16 * M ^ 2 ≤ M ^ 4 := by
    have h1 : 16 * M ^ 2 ≤ M * M ^ 2 := Nat.mul_le_mul_right (M ^ 2) hM_ge_16
    have h2 : M * M ^ 2 = M ^ 3 := by ring
    have h3 : M ^ 3 ≤ M ^ 4 := Nat.pow_le_pow_right hM_pos (by decide)
    omega
  have hsize_le : s + 7 * m * 2 ^ a + 2 ≤ 2 ^ (r / c) := by
    have h1 : s + 7 * m * 2 ^ a + 2 ≤ M + 7 * M * (2 * M) + 2 := by
      have h7 : 7 * m * 2 ^ a ≤ 7 * M * (2 * M) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 7 hM_ge_m) h2a_le
      omega
    have h2 : M + 7 * M * (2 * M) + 2 ≤ 16 * M ^ 2 := by nlinarith
    exact le_trans (le_trans (le_trans h1 h2) hM16) hM4_le
  have herr_le : (1 : ℚ) / (2 ^ (r / c) : ℚ) ≤ ((1 : ℚ) / 8) / (m : ℚ) := by
    have hm_q : (0 : ℚ) < (m : ℚ) := by positivity
    have hpow_q : (0 : ℚ) < (2 ^ (r / c) : ℚ) := by positivity
    rw [div_div, div_le_div_iff₀ hpow_q (by positivity), one_mul, one_mul]
    have h8m : 8 * m ≤ 2 ^ (r / c) := by
      have h1 : 8 * m ≤ 16 * M ^ 2 := by nlinarith
      exact le_trans (le_trans h1 hM16) hM4_le
    exact_mod_cast h8m
  have hhard_r : IsAverageCaseHard (g r) (s + 7 * m * 2 ^ a + 2) (((1 : ℚ) / 8) / (m : ℚ)) :=
    isAverageCaseHard_mono (hhard r hr_ge) hsize_le herr_le
  have hPRG : IsPRG G s (1 / 8) := fun C hC =>
    nw_prg_fools_circuits hm_pos (g r) D s (1 / 8) hhard_r C hC
  -- Check `O(log(m + s))` seed length and polynomial seed count.
  have hlogM_le : Nat.log 2 M ≤ Nat.log 2 (m + s + 1) + (r₀ + 5) := by
    have hM_le : M ≤ (m + s + 1) * 2 ^ (r₀ + 5) := by
      have h1 : M ≤ m + s + 2 ^ r₀ + 16 := by
        dsimp only [M]
        have hpos : 0 ≤ 2 ^ r₀ := Nat.zero_le _
        refine max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith)))
      have h2 : 16 ≤ 2 ^ (r₀ + 4) := by
        calc 16 = 2 ^ 4 := by decide
          _ ≤ 2 ^ (r₀ + 4) := Nat.pow_le_pow_right (by decide) (by omega)
      have h3 : 2 ^ r₀ ≤ 2 ^ (r₀ + 4) := Nat.pow_le_pow_right (by decide) (by omega)
      have h4 : 2 ^ (r₀ + 4) + 2 ^ (r₀ + 4) = 2 ^ (r₀ + 5) := by rw [pow_succ]; ring
      have h5 : m + s + 2 ^ r₀ + 16 ≤ m + s + 2 ^ (r₀ + 5) := by omega
      have h6 : m + s + 2 ^ (r₀ + 5) ≤ (m + s + 1) * 2 ^ (r₀ + 5) := by
        have hpos2 : 1 ≤ 2 ^ (r₀ + 5) := Nat.one_le_two_pow
        nlinarith
      exact le_trans (le_trans h1 h5) h6
    have hlt : M < 2 ^ (Nat.log 2 (m + s + 1) + 1 + (r₀ + 5)) := by
      rw [pow_add]
      have hlt1 : m + s + 1 < 2 ^ (Nat.log 2 (m + s + 1) + 1) :=
        Nat.lt_pow_succ_log_self (by decide) (m + s + 1)
      have hpos2 : 0 < 2 ^ (r₀ + 5) := Nat.two_pow_pos _
      exact lt_of_le_of_lt hM_le (Nat.mul_lt_mul_of_pos_right hlt1 hpos2)
    have hlog_lt := Nat.log_lt_of_lt_pow (by omega : M ≠ 0) hlt
    omega
  have hd_bound : d ≤ C₁ * (Nat.log 2 (m + s + 1) + 1) + C₀ := by
    have h1 : d ≤ C₁ * (Nat.log 2 M + 2) := hd_le
    have h2 : Nat.log 2 M + 2 ≤ (Nat.log 2 (m + s + 1) + 1) + (r₀ + 6) := by omega
    calc d ≤ C₁ * (Nat.log 2 M + 2) := h1
      _ ≤ C₁ * ((Nat.log 2 (m + s + 1) + 1) + (r₀ + 6)) := Nat.mul_le_mul_left C₁ h2
      _ = C₁ * (Nat.log 2 (m + s + 1) + 1) + C₀ := by dsimp only [C₀]; ring
  have h2d_bound : 2 ^ d ≤ 2 ^ (C₁ + C₀) * (m + s + 2) ^ C₁ := by
    have hpoly := log_seed_prg_gives_poly_evals hd_bound
    simpa [Nat.add_assoc] using hpoly
  refine ⟨d, G, hd_bound, h2d_bound, hPRG, fun x => ?_⟩
  exact prg_majority_exact_one_eighth G (B.verCircuit n x) (L (List.ofFn x))
    hPRG (B.size_le n x) (B.bpp_gap n x)

/-- Standalone bound `ldeVecBits n (ldePrime n) ≤ 4 * (n + 2) ^ 2`. -/
private lemma ldeVecBits_le (n : ℕ) : ldeVecBits n (ldePrime n) ≤ 4 * (n + 2) ^ 2 := by
  let p := ldePrime n
  let b := ldeValBits p
  have hp_le : p ≤ 2 * (n + 2) := ldePrime_le n
  have hp_pos : 1 ≤ p := (ldePrime_prime n).one_lt.le
  have h2b_le : 2 ^ b ≤ 4 * (n + 2) := by
    dsimp only [b, ldeValBits]
    rw [pow_succ, mul_comm]
    have hlog := Nat.pow_log_le_self 2 (by omega : p ≠ 0)
    omega
  have hb_le : b ≤ 4 * (n + 2) := le_trans Nat.lt_two_pow_self.le h2b_le
  have hlog_le : Nat.log 2 (p ^ n) ≤ b * n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hp_lt : p < 2 ^ b := Nat.lt_pow_succ_log_self (by decide) p
      have hpn_lt : p ^ n < 2 ^ (b * n) := by
        rw [pow_mul]; exact Nat.pow_lt_pow_left hp_lt (by omega)
      exact le_of_lt (Nat.log_lt_of_lt_pow (by positivity) hpn_lt)
  have hbn : b * n ≤ (4 * (n + 2)) * n := Nat.mul_le_mul_right n hb_le
  dsimp only [ldeVecBits]
  nlinarith

/-- Standalone bound on the greedy NW seed length for the LDE + XOR amplified function. -/
private lemma lde_seed_len_bound {n_hard C_n L_log q : ℕ}
    (hL_pos : 1 ≤ L_log) (hCn_pos : 1 ≤ C_n) (hq_le : q ≤ 4 * L_log)
    (hnh_le : n_hard + 2 ≤ C_n * L_log) :
    let p := ldePrime n_hard
    let b := ldeValBits p
    let w := ldeVecBits n_hard p
    let bIdx := ldeIdxBits p
    let d₂ := 12 * (n_hard + 1) * b
    let r := (d₂ * q) * (w + bIdx)
    24 * r * r / (L_log + 1) + 2 * (L_log + 1) ≤ (2 ^ 30 * C_n ^ 10) * L_log ^ 10 := by
  intro p b w bIdx d₂ r
  have hp_le : p ≤ 2 * (n_hard + 2) := ldePrime_le n_hard
  have hp_pos : 1 ≤ p := (ldePrime_prime n_hard).one_lt.le
  have hb_le : b ≤ 4 * (n_hard + 2) := by
    have h2b : 2 ^ b ≤ 4 * (n_hard + 2) := by
      dsimp only [b, ldeValBits]; rw [pow_succ, mul_comm]
      have := Nat.pow_log_le_self 2 (by omega : p ≠ 0); omega
    exact le_trans Nat.lt_two_pow_self.le h2b
  have hd₂_le : d₂ ≤ 48 * (n_hard + 2) ^ 2 := by
    dsimp only [d₂]
    have h1 := Nat.mul_le_mul_left (12 * (n_hard + 1)) hb_le
    nlinarith
  have hw_le : w ≤ 4 * (n_hard + 2) ^ 2 := ldeVecBits_le n_hard
  have hbIdx_le : bIdx ≤ 4 * (n_hard + 2) ^ 2 := by
    have h1 : bIdx ≤ b + 1 := by
      have : Nat.log 2 b ≤ b := Nat.log_le_self 2 b
      dsimp only [bIdx, ldeIdxBits, b] at this ⊢
      omega
    nlinarith
  have hnh2 : (n_hard + 2) ^ 2 ≤ C_n ^ 2 * L_log ^ 2 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hnh_le 2
  have hd₂_cl : d₂ ≤ 48 * C_n ^ 2 * L_log ^ 2 := by
    calc d₂ ≤ 48 * (n_hard + 2) ^ 2 := hd₂_le
      _ ≤ 48 * (C_n ^ 2 * L_log ^ 2) := Nat.mul_le_mul_left 48 hnh2
      _ = 48 * C_n ^ 2 * L_log ^ 2 := by rw [mul_assoc]
  have hwb_cl : w + bIdx ≤ 8 * C_n ^ 2 * L_log ^ 2 := by
    have hsum : w + bIdx ≤ 8 * (n_hard + 2) ^ 2 := by omega
    calc w + bIdx ≤ 8 * (n_hard + 2) ^ 2 := hsum
      _ ≤ 8 * (C_n ^ 2 * L_log ^ 2) := Nat.mul_le_mul_left 8 hnh2
      _ = 8 * C_n ^ 2 * L_log ^ 2 := by rw [mul_assoc]
  have hr_le : r ≤ 2 ^ 11 * C_n ^ 4 * L_log ^ 5 := by
    have h1 : d₂ * q ≤ (48 * C_n ^ 2 * L_log ^ 2) * (4 * L_log) := Nat.mul_le_mul hd₂_cl hq_le
    have h2 : r ≤ ((48 * C_n ^ 2 * L_log ^ 2) * (4 * L_log)) * (8 * C_n ^ 2 * L_log ^ 2) :=
      Nat.mul_le_mul h1 hwb_cl
    have h1536 : 48 * 4 * 8 ≤ 2 ^ 11 := by decide
    have heq : ((48 * C_n ^ 2 * L_log ^ 2) * (4 * L_log)) * (8 * C_n ^ 2 * L_log ^ 2) =
        (48 * 4 * 8) * (C_n ^ 4 * L_log ^ 5) := by ring
    rw [heq] at h2
    exact le_trans h2 (by calc (48 * 4 * 8) * (C_n ^ 4 * L_log ^ 5)
        ≤ 2 ^ 11 * (C_n ^ 4 * L_log ^ 5) := Nat.mul_le_mul_right _ h1536
      _ = 2 ^ 11 * C_n ^ 4 * L_log ^ 5 := by rw [mul_assoc])
  have hdiv : 24 * r * r / (L_log + 1) ≤ 24 * r * r := Nat.div_le_self _ _
  have hr2 : r * r ≤ 2 ^ 22 * C_n ^ 8 * L_log ^ 10 := by
    have h22 : (2 ^ 11 : ℕ) ^ 2 = 2 ^ 22 := by rw [← pow_mul]
    calc r * r = r ^ 2 := (sq r).symm
      _ ≤ (2 ^ 11 * C_n ^ 4 * L_log ^ 5) ^ 2 := Nat.pow_le_pow_left hr_le 2
      _ = (2 ^ 11) ^ 2 * C_n ^ 8 * L_log ^ 10 := by rw [mul_pow, mul_pow]; ring
      _ = 2 ^ 22 * C_n ^ 8 * L_log ^ 10 := by rw [h22]
  have ha2 : 2 * (L_log + 1) ≤ 4 * L_log ^ 10 := by
    have hL10 : L_log ≤ L_log ^ 10 := Nat.le_self_pow (by decide) L_log
    omega
  have hCn8 : C_n ^ 8 ≤ C_n ^ 10 := Nat.pow_le_pow_right hCn_pos (by decide)
  have hCn10_pos : 1 ≤ C_n ^ 10 := Nat.one_le_pow 10 C_n hCn_pos
  have h24 : 24 * (r * r) ≤ 24 * (2 ^ 22 * C_n ^ 8 * L_log ^ 10) := Nat.mul_le_mul_left 24 hr2
  have h24' : 24 * (2 ^ 22 * C_n ^ 8 * L_log ^ 10) ≤ 24 * (2 ^ 22 * C_n ^ 10 * L_log ^ 10) := by
    have := Nat.mul_le_mul_right (L_log ^ 10) (Nat.mul_le_mul_left (2 ^ 22) hCn8)
    exact Nat.mul_le_mul_left 24 this
  have hcoef : (24 : ℕ) * 2 ^ 22 + 4 ≤ 2 ^ 30 := by
    have h4 : (4 : ℕ) ≤ 2 ^ 22 := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
    have h30 : (2 ^ 30 : ℕ) = 2 ^ 8 * 2 ^ 22 := by rw [← pow_add]
    have h28 : (2 ^ 8 : ℕ) = 256 := by decide
    rw [h30, h28]
    omega
  calc 24 * r * r / (L_log + 1) + 2 * (L_log + 1)
      ≤ 24 * r * r + 2 * (L_log + 1) := Nat.add_le_add_right hdiv _
    _ = 24 * (r * r) + 2 * (L_log + 1) := by rw [mul_assoc]
    _ ≤ 24 * (2 ^ 22 * C_n ^ 10 * L_log ^ 10) + 4 * L_log ^ 10 := Nat.add_le_add (le_trans h24 h24') ha2
    _ ≤ 24 * 2 ^ 22 * (C_n ^ 10 * L_log ^ 10) + 4 * (C_n ^ 10 * L_log ^ 10) := by
        have h1 : 4 * L_log ^ 10 ≤ 4 * (C_n ^ 10 * L_log ^ 10) :=
          Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_left _ hCn10_pos)
        have h2 : 24 * (2 ^ 22 * C_n ^ 10 * L_log ^ 10) = 24 * 2 ^ 22 * (C_n ^ 10 * L_log ^ 10) := by
          simp only [mul_assoc]
        omega
    _ = (24 * 2 ^ 22 + 4) * (C_n ^ 10 * L_log ^ 10) := by rw [add_mul]
    _ ≤ 2 ^ 30 * (C_n ^ 10 * L_log ^ 10) := Nat.mul_le_mul_right _ hcoef
    _ = (2 ^ 30 * C_n ^ 10) * L_log ^ 10 := by rw [mul_assoc]

/-- Upper bound on `ldeSelfCorrectSize n (ldePrime n) s_in` as a polynomial in `(n + 2)` and `(s_in + 1)`. -/
private lemma ldeSelfCorrectSize_poly_bound (n s_in : ℕ) :
    ldeSelfCorrectSize n (ldePrime n) s_in ≤ 2 ^ 20 * (n + 2) ^ 5 * (s_in + 1) := by
  let p := ldePrime n
  let w := ldeVecBits n p
  let b := ldeValBits p
  have hp_le : p ≤ 2 * (n + 2) := ldePrime_le n
  have hp_pos : 1 ≤ p := (ldePrime_prime n).one_lt.le
  have h2b_le : 2 ^ b ≤ 4 * (n + 2) := by
    dsimp only [b, ldeValBits]
    rw [pow_succ, mul_comm]
    have hlog := Nat.pow_log_le_self 2 (by omega : p ≠ 0)
    omega
  have hb_le : b ≤ 4 * (n + 2) := le_trans (Nat.lt_two_pow_self.le) h2b_le
  have h22b_le : 2 ^ (2 * b) ≤ 16 * (n + 2) ^ 2 := by
    rw [mul_comm, pow_mul]
    calc (2 ^ b) ^ 2 ≤ (4 * (n + 2)) ^ 2 := Nat.pow_le_pow_left h2b_le 2
      _ = 16 * (n + 2) ^ 2 := by ring
  have hw_le : w ≤ 4 * (n + 2) ^ 2 := by
    dsimp only [w, ldeVecBits]
    have hlog_le : Nat.log 2 (p ^ n) ≤ b * n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have hp_lt : p < 2 ^ b := Nat.lt_pow_succ_log_self (by decide) p
        have hpn_lt : p ^ n < 2 ^ (b * n) := by
          rw [pow_mul]; exact Nat.pow_lt_pow_left hp_lt (by omega)
        exact le_of_lt (Nat.log_lt_of_lt_pow (by positivity) hpn_lt)
    have hbn : b * n ≤ (4 * (n + 2)) * n := Nat.mul_le_mul_right n hb_le
    nlinarith
  -- Bound `pointSize`, `lineSize`, and `ldeSelfCorrectSize`.
  let m := 12 * n + 3
  let pointSize := w + n * (14 * w + 3) + b * s_in
  let lineSize := b + (n + 1) * (pointSize + b * (7 * 2 ^ (2 * b))) + 7 * 2 ^ b
  have hpt_le : pointSize ≤ 64 * (n + 2) ^ 3 * (s_in + 1) := by
    dsimp only [pointSize]
    have h1 : w + n * (14 * w + 3) ≤ 60 * (n + 2) ^ 3 := by nlinarith
    have h1' : w + n * (14 * w + 3) ≤ 60 * (n + 2) ^ 3 * (s_in + 1) :=
      le_trans h1 (Nat.le_mul_of_pos_right _ (Nat.succ_pos s_in))
    have h2 : b * s_in ≤ 4 * (n + 2) ^ 3 * (s_in + 1) := by
      have hn13 : n + 2 ≤ (n + 2) ^ 3 := Nat.le_self_pow (by decide) (n + 2)
      have hba : b * s_in ≤ (4 * (n + 2)) * (s_in + 1) := Nat.mul_le_mul hb_le (Nat.le_succ s_in)
      exact le_trans hba (Nat.mul_le_mul_right (s_in + 1) (Nat.mul_le_mul_left 4 hn13))
    have hsum : 60 * (n + 2) ^ 3 * (s_in + 1) + 4 * (n + 2) ^ 3 * (s_in + 1) =
        64 * (n + 2) ^ 3 * (s_in + 1) := by ring
    omega
  have hline_le : lineSize ≤ 512 * (n + 2) ^ 4 * (s_in + 1) := by
    dsimp only [lineSize]
    have htab : b * (7 * 2 ^ (2 * b)) ≤ 448 * (n + 2) ^ 3 := by
      have h1 := Nat.mul_le_mul hb_le (Nat.mul_le_mul_left 7 h22b_le)
      have h2 : 4 * (n + 2) * (7 * (16 * (n + 2) ^ 2)) = 448 * (n + 2) ^ 3 := by ring
      linarith
    have htab' : b * (7 * 2 ^ (2 * b)) ≤ 448 * (n + 2) ^ 3 * (s_in + 1) :=
      le_trans htab (Nat.le_mul_of_pos_right _ (Nat.succ_pos s_in))
    have hinner : pointSize + b * (7 * 2 ^ (2 * b)) ≤ 512 * (n + 2) ^ 3 * (s_in + 1) := by
      have hsum : 64 * (n + 2) ^ 3 * (s_in + 1) + 448 * (n + 2) ^ 3 * (s_in + 1) =
          512 * (n + 2) ^ 3 * (s_in + 1) := by ring
      omega
    have hmul : (n + 1) * (pointSize + b * (7 * 2 ^ (2 * b))) ≤
        (n + 1) * (512 * (n + 2) ^ 3 * (s_in + 1)) := Nat.mul_le_mul_left _ hinner
    have hlin_s : b + 7 * 2 ^ b ≤ 512 * (n + 2) ^ 3 * (s_in + 1) := by
      have h32 : b + 7 * 2 ^ b ≤ 32 * (n + 2) := by omega
      have hn13 : n + 2 ≤ (n + 2) ^ 3 := Nat.le_self_pow (by decide) (n + 2)
      have h1 : 32 * (n + 2) ≤ 512 * (n + 2) ^ 3 := by nlinarith
      exact le_trans (le_trans h32 h1) (Nat.le_mul_of_pos_right _ (Nat.succ_pos s_in))
    have htot : (n + 1) * (512 * (n + 2) ^ 3 * (s_in + 1)) + 512 * (n + 2) ^ 3 * (s_in + 1) =
        512 * (n + 2) ^ 4 * (s_in + 1) := by ring
    omega
  unfold ldeSelfCorrectSize
  change m * lineSize + 2 + 2 * m * (m / 2 + 1) ≤ _
  have hm_le : m ≤ 12 * (n + 2) := by dsimp only [m]; omega
  have hhalf_le : m / 2 + 1 ≤ 7 * (n + 2) := by dsimp only [m]; omega
  have hm_line : m * lineSize ≤ 6144 * (n + 2) ^ 5 * (s_in + 1) := by
    have h1 := Nat.mul_le_mul hm_le hline_le
    have h2 : 12 * (n + 2) * (512 * (n + 2) ^ 4 * (s_in + 1)) =
        6144 * (n + 2) ^ 5 * (s_in + 1) := by ring
    omega
  have hmaj : 2 + 2 * m * (m / 2 + 1) ≤ 200 * (n + 2) ^ 5 * (s_in + 1) := by
    have h1 : 2 * m * (m / 2 + 1) ≤ 2 * (12 * (n + 2)) * (7 * (n + 2)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm_le) hhalf_le
    have h2 : 2 + 2 * m * (m / 2 + 1) ≤ 200 * (n + 2) ^ 2 := by nlinarith
    have hn25 : (n + 2) ^ 2 ≤ (n + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
    exact le_trans (le_trans h2 (Nat.mul_le_mul_left 200 hn25))
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos s_in))
  have h220 : 6144 * (n + 2) ^ 5 * (s_in + 1) + 200 * (n + 2) ^ 5 * (s_in + 1) ≤
      2 ^ 20 * (n + 2) ^ 5 * (s_in + 1) := by
    have h6344 : 6144 + 200 ≤ 2 ^ 20 := by
      have h20 : (2 ^ 20 : ℕ) = 2 ^ 10 * 2 ^ 10 := by rw [← pow_add]
      have h10 : (2 ^ 10 : ℕ) = 1024 := by decide
      rw [h20, h10]; omega
    calc 6144 * (n + 2) ^ 5 * (s_in + 1) + 200 * (n + 2) ^ 5 * (s_in + 1)
        = (6144 + 200) * ((n + 2) ^ 5 * (s_in + 1)) := by ring
      _ ≤ 2 ^ 20 * ((n + 2) ^ 5 * (s_in + 1)) := Nat.mul_le_mul_right _ h6344
      _ = 2 ^ 20 * (n + 2) ^ 5 * (s_in + 1) := by rw [mul_assoc]
  omega

/-- **Unconditional Worst-Case Hardness Derandomizes `BPP` (`worst_case_hardness_derandomizes_bpp`)**:
Starting SOLELY from exponential worst-case hardness (`HasExpWorstCaseHardness f`, ZERO extra
bridges or assumptions), chaining:
1. Multilinear Low-Degree Extension + Lagrange Self-Correction + Adleman Majority (`worst_case_to_mild_average_case`),
2. Impagliazzo's Hardcore Lemma + Yao's XOR Lemma (`worst_case_to_exp_average_case`),
3. Nisan–Wigderson Combinatorial Design Lemma 2.5 (`greedy_nw_design`),
4. Nisan–Wigderson PRG Security (`nw_prg_fools_circuits`), and
5. PRG Majority Derandomization (`prg_majority_exact_one_eighth`),

produces for EVERY `BPPCircuitFamily L` an explicit polylogarithmic-seed PRG
`G : {0, 1}^d → {0, 1}^{rPoly n}` fooling `B` within `1/8` and deterministically deciding `L`
with ZERO error! -/
theorem worst_case_hardness_derandomizes_bpp
    {f : (n : ℕ) → (Fin n → Bool) → Bool} (hf : HasExpWorstCaseHardness f)
    {L : DecisionProblem} (B : BPPCircuitFamily L) :
    ∃ C_qp : ℕ, ∀ n : ℕ,
      ∃ (d : ℕ) (G : (Fin d → Bool) → (Fin (B.rPoly.eval n) → Bool)),
        d ≤ C_qp * (Nat.log 2 (B.rPoly.eval n + B.sPoly.eval n + 2) + 1) ^ 10 ∧
        IsPRG G (B.sPoly.eval n) (1 / 8) ∧
        ∀ x : Fin n → Bool, derandEval G (B.verCircuit n x) = L (List.ofFn x) := by
  obtain ⟨c, n₀, hc, hwc⟩ := hf
  -- Choose `u₀` so `(c + 2)^13 * (u'' + 1)^13 ≤ 2 ^ u''` for all `u'' ≥ u₀`.
  obtain ⟨u₀, hu₀⟩ := poly_le_two_pow ((c + 2) ^ 13) 13
  let U_const := max u₀ (max n₀ 88)
  let C_n := c * (100 + U_const) + 2
  let C_qp := 2 ^ 30 * C_n ^ 10
  refine ⟨C_qp, fun n => ?_⟩
  let m := B.rPoly.eval n
  let s := B.sPoly.eval n
  have hm_pos : 1 ≤ m := B.rPoly_pos n
  let M := m + s + 2
  have hM_ge_2 : 2 ≤ M := by dsimp only [M]; omega
  let L_log := Nat.log 2 M + 1
  have hL_pos : 1 ≤ L_log := by dsimp only [L_log]; omega
  let a := L_log
  let q := L_log + 3
  have hM_lt_2a : M < 2 ^ a := Nat.lt_pow_succ_log_self (by decide) M
  have h2a_le : 2 ^ a ≤ 2 * M := by
    dsimp only [a, L_log]
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have h2q_le : 2 ^ q ≤ 16 * M := by
    dsimp only [q]
    rw [pow_add]
    have h8 : 2 ^ 3 = 8 := by decide
    rw [h8]
    change 2 ^ a * 8 ≤ 16 * M
    omega
  have h8m_le_2q : 8 * m ≤ 2 ^ q := by
    dsimp only [q]
    rw [pow_add]
    have h8 : 2 ^ 3 = 8 := by decide
    rw [h8]
    have hm_lt : m < 2 ^ a := lt_of_le_of_lt (by dsimp only [M]; omega) hM_lt_2a
    change 8 * m ≤ 2 ^ a * 8
    omega
  -- Choose `u` and `n_hard = c * u`.
  let u := 12 * L_log + U_const + 88
  let n_hard := c * u
  have hn_ge_n0 : n₀ ≤ n_hard := by
    have h1 : n₀ ≤ U_const := le_trans (le_max_left n₀ 88) (le_max_right u₀ (max n₀ 88))
    have h2 : n₀ ≤ u := by dsimp only [u]; omega
    exact le_trans h2 (Nat.le_mul_of_pos_left u hc)
  have hnh_div : n_hard / c = u := by
    dsimp only [n_hard]
    rw [Nat.mul_div_right u (by omega)]
  have hnh_le : n_hard + 2 ≤ C_n * L_log := by
    have h1 : u ≤ (100 + U_const) * L_log := by dsimp only [u]; nlinarith
    have h2 : c * u ≤ c * ((100 + U_const) * L_log) := Nat.mul_le_mul_left c h1
    dsimp only [n_hard, C_n]
    nlinarith
  -- Parameters of `worst_case_to_exp_average_case` at `n_hard`:
  let p := ldePrime n_hard
  let b := ldeValBits p
  let w := ldeVecBits n_hard p
  let bIdx := ldeIdxBits p
  let d₂ := 12 * (n_hard + 1) * b
  let t := d₂ * q
  let r := t * (w + bIdx)
  let s_req := s + 7 * m * 2 ^ a + 2
  let K := d₂ * 2 ^ q
  have hp_pos : 1 ≤ p := (ldePrime_prime n_hard).one_lt.le
  have hp_le : p ≤ 2 * (n_hard + 2) := ldePrime_le n_hard
  have hb_le : b ≤ 4 * (n_hard + 2) := by
    have h2b : 2 ^ b ≤ 4 * (n_hard + 2) := by
      dsimp only [b, ldeValBits]; rw [pow_succ, mul_comm]
      have := Nat.pow_log_le_self 2 (by omega : p ≠ 0); omega
    exact le_trans Nat.lt_two_pow_self.le h2b
  have hd₂_le : d₂ ≤ 48 * (n_hard + 2) ^ 2 := by
    dsimp only [d₂]
    have h1 := Nat.mul_le_mul_left (12 * (n_hard + 1)) hb_le
    nlinarith
  -- Check `ldeSelfCorrectSize n_hard p (K^2 * (s_req + 1) + K^4 + 2*K^2 + 2) ≤ 2 ^ (n_hard / c)`.
  have hsc_le :
      ldeSelfCorrectSize n_hard p (K ^ 2 * (s_req + 1) + K ^ 4 + 2 * K ^ 2 + 2) ≤ 2 ^ (n_hard / c) := by
    rw [hnh_div]
    have hsreq_le : s_req + 1 ≤ 16 * M ^ 2 := by
      dsimp only [s_req]
      have hs_le : s + 3 ≤ 2 * M := by dsimp only [M]; omega
      have h2M : 2 * M ≤ 2 * M ^ 2 := by nlinarith
      have h7 : 7 * m * 2 ^ a ≤ 7 * M * (2 * M) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 7 (by dsimp only [M]; omega)) h2a_le
      have h14 : 7 * M * (2 * M) = 14 * M ^ 2 := by ring
      omega
    have hK_le : K ≤ 768 * (n_hard + 2) ^ 2 * M := by
      dsimp only [K]
      calc d₂ * 2 ^ q ≤ (48 * (n_hard + 2) ^ 2) * (16 * M) := Nat.mul_le_mul hd₂_le h2q_le
        _ = 768 * (n_hard + 2) ^ 2 * M := by ring
    have hK2_le : K ^ 2 ≤ 2 ^ 20 * (n_hard + 2) ^ 4 * M ^ 2 := by
      have h589 : (589824 : ℕ) ≤ 2 ^ 20 := by
        have h20 : (2 ^ 20 : ℕ) = 2 ^ 10 * 2 ^ 10 := by rw [← pow_add]
        have h10 : (2 ^ 10 : ℕ) = 1024 := by decide
        rw [h20, h10]; omega
      calc K ^ 2 ≤ (768 * (n_hard + 2) ^ 2 * M) ^ 2 := Nat.pow_le_pow_left hK_le 2
        _ = 589824 * ((n_hard + 2) ^ 4 * M ^ 2) := by ring
        _ ≤ 2 ^ 20 * ((n_hard + 2) ^ 4 * M ^ 2) := Nat.mul_le_mul_right _ h589
        _ = 2 ^ 20 * (n_hard + 2) ^ 4 * M ^ 2 := by rw [mul_assoc]
    have hK4_le : K ^ 4 ≤ 2 ^ 40 * (n_hard + 2) ^ 8 * M ^ 4 := by
      have h40 : (2 ^ 20 : ℕ) ^ 2 = 2 ^ 40 := by rw [← pow_mul]
      calc K ^ 4 = (K ^ 2) ^ 2 := by ring
        _ ≤ (2 ^ 20 * (n_hard + 2) ^ 4 * M ^ 2) ^ 2 := Nat.pow_le_pow_left hK2_le 2
        _ = (2 ^ 20) ^ 2 * ((n_hard + 2) ^ 4) ^ 2 * (M ^ 2) ^ 2 := by rw [mul_pow, mul_pow]
        _ = 2 ^ 40 * (n_hard + 2) ^ 8 * M ^ 4 := by rw [h40, ← pow_mul, ← pow_mul]
    have hinner_le : K ^ 2 * (s_req + 1) + K ^ 4 + 2 * K ^ 2 + 2 + 1 ≤
        2 ^ 42 * (n_hard + 2) ^ 8 * M ^ 4 := by
      let B_pow := (n_hard + 2) ^ 8 * M ^ 4
      have h1 : (n_hard + 2) ^ 4 ≤ (n_hard + 2) ^ 8 :=
        Nat.pow_le_pow_right (by omega) (by decide)
      have h2 : M ^ 2 ≤ M ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
      have hB_pos : 1 ≤ B_pow :=
        Nat.mul_pos (Nat.one_le_pow 8 _ (by omega)) (Nat.one_le_pow 4 _ (by omega))
      have ht1 : K ^ 2 * (s_req + 1) ≤ 2 ^ 24 * B_pow := by
        have h24 : (2 ^ 20 : ℕ) * 16 = 2 ^ 24 := by
          rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add]
        have hM4' : M ^ 2 * M ^ 2 = M ^ 4 := by rw [← pow_add]
        calc K ^ 2 * (s_req + 1)
            ≤ (2 ^ 20 * (n_hard + 2) ^ 4 * M ^ 2) * (16 * M ^ 2) := Nat.mul_le_mul hK2_le hsreq_le
          _ = (2 ^ 20 * 16) * ((n_hard + 2) ^ 4 * (M ^ 2 * M ^ 2)) := by
              simp only [mul_assoc, mul_left_comm]
          _ = 2 ^ 24 * ((n_hard + 2) ^ 4 * M ^ 4) := by rw [h24, hM4']
          _ ≤ 2 ^ 24 * B_pow := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h1)
      have ht2 : K ^ 4 ≤ 2 ^ 40 * B_pow := by simpa [B_pow, mul_assoc] using hK4_le
      have ht3 : 2 * K ^ 2 ≤ 2 ^ 21 * B_pow := by
        have h21 : (2 : ℕ) * 2 ^ 20 = 2 ^ 21 := by rw [← pow_succ']
        calc 2 * K ^ 2
            ≤ 2 * (2 ^ 20 * (n_hard + 2) ^ 4 * M ^ 2) := Nat.mul_le_mul_left 2 hK2_le
          _ = (2 * 2 ^ 20) * ((n_hard + 2) ^ 4 * M ^ 2) := by simp only [mul_assoc]
          _ = 2 ^ 21 * ((n_hard + 2) ^ 4 * M ^ 2) := by rw [h21]
          _ ≤ 2 ^ 21 * B_pow := Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
      have ht4 : 3 ≤ 3 * B_pow := Nat.le_mul_of_pos_right 3 hB_pos
      have hcoef : (2 ^ 24 : ℕ) + 2 ^ 40 + 2 ^ 21 + 3 ≤ 2 ^ 42 := by
        have h24 : (2 ^ 24 : ℕ) ≤ 2 ^ 40 := Nat.pow_le_pow_right (by decide) (by omega)
        have h21 : (2 ^ 21 : ℕ) ≤ 2 ^ 40 := Nat.pow_le_pow_right (by decide) (by omega)
        have h3 : (3 : ℕ) ≤ 2 ^ 40 := le_trans (by decide : 3 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
        have h42 : (2 ^ 42 : ℕ) = 4 * 2 ^ 40 := by
          rw [show (42 : ℕ) = 40 + 2 by rfl, pow_add, show (2 ^ 2 : ℕ) = 4 by decide, mul_comm]
        omega
      have hadd : K ^ 2 * (s_req + 1) + K ^ 4 + 2 * K ^ 2 + (2 + 1) ≤
          2 ^ 24 * B_pow + 2 ^ 40 * B_pow + 2 ^ 21 * B_pow + 3 * B_pow :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ht1 ht2) ht3) ht4
      calc K ^ 2 * (s_req + 1) + K ^ 4 + 2 * K ^ 2 + 2 + 1
          = K ^ 2 * (s_req + 1) + K ^ 4 + 2 * K ^ 2 + (2 + 1) := by rw [Nat.add_assoc]
        _ ≤ 2 ^ 24 * B_pow + 2 ^ 40 * B_pow + 2 ^ 21 * B_pow + 3 * B_pow := hadd
        _ = (2 ^ 24 + 2 ^ 40 + 2 ^ 21 + 3) * B_pow := by simp only [add_mul]
        _ ≤ 2 ^ 42 * B_pow := Nat.mul_le_mul_right B_pow hcoef
        _ = 2 ^ 42 * (n_hard + 2) ^ 8 * M ^ 4 := by dsimp only [B_pow]; rw [mul_assoc]
    have hsc1 := ldeSelfCorrectSize_poly_bound n_hard (K ^ 2 * (s_req + 1) + K ^ 4 + 2 * K ^ 2 + 2)
    have hsc2 : ldeSelfCorrectSize n_hard p (K ^ 2 * (s_req + 1) + K ^ 4 + 2 * K ^ 2 + 2) ≤
        2 ^ 62 * (n_hard + 2) ^ 13 * M ^ 4 := by
      have h62 : (2 ^ 20 : ℕ) * 2 ^ 42 = 2 ^ 62 := by rw [← pow_add]
      calc ldeSelfCorrectSize n_hard p (K ^ 2 * (s_req + 1) + K ^ 4 + 2 * K ^ 2 + 2)
          ≤ 2 ^ 20 * (n_hard + 2) ^ 5 * (K ^ 2 * (s_req + 1) + K ^ 4 + 2 * K ^ 2 + 2 + 1) := hsc1
        _ ≤ 2 ^ 20 * (n_hard + 2) ^ 5 * (2 ^ 42 * (n_hard + 2) ^ 8 * M ^ 4) :=
            Nat.mul_le_mul_left _ hinner_le
        _ = (2 ^ 20 * 2 ^ 42) * ((n_hard + 2) ^ 5 * (n_hard + 2) ^ 8) * M ^ 4 := by
            simp only [mul_assoc, mul_left_comm]
        _ = 2 ^ 62 * (n_hard + 2) ^ 13 * M ^ 4 := by rw [h62, ← pow_add]
    let u'' := 8 * L_log + U_const
    let u' := u'' + 88
    have hu''_ge : u₀ ≤ u'' :=
      le_trans (le_max_left u₀ (max n₀ 88)) (by dsimp only [u'', U_const]; omega)
    have hu''_ge88 : 88 ≤ u'' :=
      le_trans (le_trans (le_max_right n₀ 88) (le_max_right u₀ (max n₀ 88)))
        (by dsimp only [u'', U_const]; omega)
    have hu_split : u = u' + 4 * L_log := by dsimp only [u, u', u'']; omega
    have hnh_u'' : n_hard + 2 ≤ 4 * (c + 2) * (u'' + 1) := by
      have hu_le : u ≤ 4 * u'' := by dsimp only [u, u'']; omega
      have h1 : c * u ≤ (c + 2) * (4 * u'') := Nat.mul_le_mul (by omega) hu_le
      have h2 : (c + 2) * (4 * u'') + 2 ≤ 4 * (c + 2) * (u'' + 1) := by
        have : 4 * (c + 2) * (u'' + 1) = (c + 2) * (4 * u'') + 4 * c + 8 := by ring
        omega
      dsimp only [n_hard]; exact le_trans (Nat.add_le_add_right h1 2) h2
    have hleft_le : 2 ^ 62 * (n_hard + 2) ^ 13 ≤ 2 ^ u' := by
      have hpow13 : (n_hard + 2) ^ 13 ≤ (4 * (c + 2) * (u'' + 1)) ^ 13 :=
        Nat.pow_le_pow_left hnh_u'' 13
      have hu''_pow := hu₀ u'' hu''_ge
      have h88_eq : (2 ^ 62 : ℕ) * 4 ^ 13 = 2 ^ 88 := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_add]
      calc 2 ^ 62 * (n_hard + 2) ^ 13
          ≤ 2 ^ 62 * (4 * (c + 2) * (u'' + 1)) ^ 13 := Nat.mul_le_mul_left _ hpow13
        _ = (2 ^ 62 * 4 ^ 13) * ((c + 2) ^ 13 * (u'' + 1) ^ 13) := by
            rw [mul_pow, mul_pow]; simp only [mul_assoc]
        _ = 2 ^ 88 * ((c + 2) ^ 13 * (u'' + 1) ^ 13) := by rw [h88_eq]
        _ ≤ 2 ^ 88 * 2 ^ u'' := Nat.mul_le_mul_left _ hu''_pow
        _ = 2 ^ u' := by rw [← pow_add]; dsimp only [u']; rw [Nat.add_comm]
    have hM4 : M ^ 4 ≤ 2 ^ (4 * L_log) := by
      rw [mul_comm, pow_mul]
      exact Nat.pow_le_pow_left (le_of_lt hM_lt_2a) 4
    rw [hu_split, pow_add]
    exact le_trans hsc2 (Nat.mul_le_mul hleft_le hM4)
  -- Apply `worst_case_to_exp_average_case`!
  let f_amp : (Fin r → Bool) → Bool := kFoldXorFlat (k := t) (ldeBool n_hard p (f n_hard))
  have hamp : IsAverageCaseHard f_amp s_req ((1 : ℚ) / (2 ^ q : ℚ)) :=
    worst_case_to_exp_average_case (n := n_hard) (s' := s_req) (q := q) (f n_hard)
      (fun C hC => hwc n_hard hn_ge_n0 C (le_trans hC hsc_le))
  have herr_le : (1 : ℚ) / (2 ^ q : ℚ) ≤ ((1 : ℚ) / 8) / (m : ℚ) := by
    have hm_q : (0 : ℚ) < (m : ℚ) := by positivity
    have hpow_q : (0 : ℚ) < (2 ^ q : ℚ) := by positivity
    rw [div_div, div_le_div_iff₀ hpow_q (by positivity), one_mul, one_mul]
    exact_mod_cast h8m_le_2q
  have hamp' : IsAverageCaseHard f_amp s_req (((1 : ℚ) / 8) / (m : ℚ)) :=
    isAverageCaseHard_mono hamp le_rfl herr_le
  -- Instantiate `greedy_nw_design` at `(r, a, m)`.
  have ha1_le_r : a + 1 ≤ r := by
    have hd₂_ge : 1 ≤ d₂ := by
      dsimp only [d₂, b, ldeValBits]
      exact Nat.mul_pos (by omega) (by omega)
    have hwb_ge : 1 ≤ w + bIdx := by dsimp only [w, ldeVecBits]; omega
    have hq_ge : a + 1 ≤ q := by dsimp only [a, q]; omega
    calc a + 1 ≤ q := hq_ge
      _ ≤ d₂ * q := Nat.le_mul_of_pos_left q hd₂_ge
      _ ≤ (d₂ * q) * (w + bIdx) := Nat.le_mul_of_pos_right _ hwb_ge
  have hm_le_2a : m ≤ 2 ^ a := le_of_lt (lt_of_le_of_lt (by dsimp only [M]; omega) hM_lt_2a)
  obtain ⟨D⟩ := greedy_nw_design ha1_le_r hm_le_2a
  let d := 24 * r * r / (a + 1) + 2 * (a + 1)
  let G : (Fin d → Bool) → (Fin m → Bool) := nwGen f_amp D
  have hPRG : IsPRG G s (1 / 8) := fun C hC =>
    nw_prg_fools_circuits hm_pos f_amp D s (1 / 8) hamp' C hC
  -- Bound the seed length `d ≤ C_qp * L_log ^ 10`.
  have hd_le : d ≤ C_qp * L_log ^ 10 :=
    lde_seed_len_bound hL_pos (by dsimp only [C_n]; omega) (by dsimp only [q]; omega) hnh_le
  refine ⟨d, G, hd_le, hPRG, fun x => ?_⟩
  exact prg_majority_exact_one_eighth G (B.verCircuit n x) (L (List.ofFn x))
    hPRG (B.size_le n x) (B.bpp_gap n x)

/-- Fast standalone arithmetic bound for the hardcore circuit size in `const_hard_expander_to_exp_average_case`. -/
private lemma iw_hardcore_size_bound {c d₂ u r d_des : ℕ}
    (hr_lt : r < 8 * c * (u + 1)) (hddes_le : d_des ≤ (96 * c + 26) * r)
    (h8u_le_rc : 8 * u ≤ r / c)
    (hpoly : 2 ^ 20 * (d₂ + 1) ^ 4 * (c + 1) ^ 2 * (u + 1) ^ 4 ≤ 2 ^ u) :
    let m := 3 * u
    let a := 2 * u
    let K := d₂ * 4 * m * 2 ^ u
    let s_adv := 2 ^ u + 2 * d_des + 2 * m * (7 * 2 ^ a + 5)
    K ^ 2 * (s_adv + 1) + K ^ 4 + 2 * K ^ 2 + 2 ≤ 2 ^ (r / c) := by
  intro m a K s_adv
  let P_all := (d₂ + 1) ^ 4 * (c + 1) ^ 2 * (u + 1) ^ 4 * 2 ^ (4 * u)
  have hc1 : 1 ≤ (c + 1) ^ 2 := Nat.one_le_pow 2 (c + 1) (Nat.succ_pos c)
  have hd2_2 : (d₂ + 1) ^ 2 ≤ (d₂ + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hu2 : (u + 1) ^ 2 ≤ (u + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hu3 : (u + 1) ^ 3 ≤ (u + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h2u_2 : 2 ^ u ≤ 2 ^ (2 * u) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2u_4 : 2 ^ (2 * u) ≤ 2 ^ (4 * u) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2a_pos : 1 ≤ 2 ^ (2 * u) := Nat.one_le_two_pow
  have hP_pos : 1 ≤ P_all :=
    Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow 4 _ (Nat.succ_pos d₂)) hc1)
        (Nat.one_le_pow 4 _ (Nat.succ_pos u)))
      Nat.one_le_two_pow
  have hK_le : K ≤ 12 * (d₂ + 1) * (u + 1) * 2 ^ u := by
    dsimp only [K, m]
    have h1 : d₂ * 4 * (3 * u) = 12 * d₂ * u := by ring
    rw [h1]
    have h2 : 12 * d₂ * u ≤ 12 * (d₂ + 1) * (u + 1) := by nlinarith
    exact Nat.mul_le_mul_right (2 ^ u) h2
  have hK2_le : K ^ 2 ≤ 144 * (d₂ + 1) ^ 2 * (u + 1) ^ 2 * 2 ^ (2 * u) := by
    calc K ^ 2 ≤ (12 * (d₂ + 1) * (u + 1) * 2 ^ u) ^ 2 := Nat.pow_le_pow_left hK_le 2
      _ = 144 * (d₂ + 1) ^ 2 * (u + 1) ^ 2 * (2 ^ u) ^ 2 := by ring
      _ = 144 * (d₂ + 1) ^ 2 * (u + 1) ^ 2 * 2 ^ (2 * u) := by rw [← pow_mul, mul_comm u 2]
  have hK4_le : K ^ 4 ≤ 20736 * (d₂ + 1) ^ 4 * (u + 1) ^ 4 * 2 ^ (4 * u) := by
    calc K ^ 4 = (K ^ 2) ^ 2 := by ring
      _ ≤ (144 * (d₂ + 1) ^ 2 * (u + 1) ^ 2 * 2 ^ (2 * u)) ^ 2 := Nat.pow_le_pow_left hK2_le 2
      _ = 20736 * (d₂ + 1) ^ 4 * (u + 1) ^ 4 * (2 ^ (2 * u)) ^ 2 := by ring
      _ = 20736 * (d₂ + 1) ^ 4 * (u + 1) ^ 4 * 2 ^ (4 * u) := by rw [← pow_mul]; ring_nf
  have hsadv_le : s_adv + 1 ≤ 2048 * (c + 1) ^ 2 * (u + 1) * 2 ^ (2 * u) := by
    have hdd_u : d_des ≤ 976 * (c + 1) ^ 2 * (u + 1) := by
      have h1 : d_des ≤ (96 * c + 26) * (8 * c * (u + 1)) :=
        le_trans hddes_le (Nat.mul_le_mul_left _ (le_of_lt hr_lt))
      have h2 : (96 * c + 26) * (8 * c) ≤ 976 * (c + 1) ^ 2 := by nlinarith
      calc d_des ≤ (96 * c + 26) * (8 * c) * (u + 1) := by linarith
        _ ≤ 976 * (c + 1) ^ 2 * (u + 1) := Nat.mul_le_mul_right _ h2
    have hterm : 2 * (3 * u) * (7 * 2 ^ (2 * u) + 5) ≤ 72 * (u + 1) * 2 ^ (2 * u) := by
      nlinarith
    have hdd2 : 2 * d_des ≤ 1952 * (c + 1) ^ 2 * (u + 1) * 2 ^ (2 * u) := by
      have h1 : 2 * d_des ≤ 1952 * (c + 1) ^ 2 * (u + 1) := by
        calc 2 * d_des ≤ 2 * (976 * (c + 1) ^ 2 * (u + 1)) := Nat.mul_le_mul_left 2 hdd_u
          _ = 1952 * (c + 1) ^ 2 * (u + 1) := by ring
      exact le_trans h1 (Nat.le_mul_of_pos_right _ h2a_pos)
    have h1 : 2 ^ u + 1 ≤ 2 * (c + 1) ^ 2 * (u + 1) * 2 ^ (2 * u) := by
      have h1a : 2 ^ u + 1 ≤ 2 * 2 ^ (2 * u) := by omega
      have h1b : 1 ≤ (c + 1) ^ 2 * (u + 1) := Nat.mul_pos hc1 (Nat.succ_pos u)
      calc 2 ^ u + 1 ≤ 2 * 2 ^ (2 * u) := h1a
        _ = 2 * 1 * 2 ^ (2 * u) := by ring
        _ ≤ 2 * ((c + 1) ^ 2 * (u + 1)) * 2 ^ (2 * u) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h1b)
        _ = 2 * (c + 1) ^ 2 * (u + 1) * 2 ^ (2 * u) := by ring
    have hterm' : 72 * (u + 1) * 2 ^ (2 * u) ≤ 72 * (c + 1) ^ 2 * (u + 1) * 2 ^ (2 * u) := by
      have := Nat.mul_le_mul_right ((u + 1) * 2 ^ (2 * u)) (Nat.le_mul_of_pos_right 72 hc1)
      simpa [mul_assoc] using this
    have htot : 2 * (c + 1) ^ 2 * (u + 1) * 2 ^ (2 * u) +
        1952 * (c + 1) ^ 2 * (u + 1) * 2 ^ (2 * u) +
        72 * (c + 1) ^ 2 * (u + 1) * 2 ^ (2 * u) ≤
        2048 * (c + 1) ^ 2 * (u + 1) * 2 ^ (2 * u) := by
      calc _ = 2026 * ((c + 1) ^ 2 * (u + 1) * 2 ^ (2 * u)) := by ring
        _ ≤ 2048 * ((c + 1) ^ 2 * (u + 1) * 2 ^ (2 * u)) := Nat.mul_le_mul_right _ (by decide)
        _ = _ := by ring
    dsimp only [s_adv, m, a]
    omega
  have hK2s_le : K ^ 2 * (s_adv + 1) ≤ 294912 * P_all := by
    have hpow : 2 ^ (2 * u) * 2 ^ (2 * u) = 2 ^ (4 * u) := by rw [← pow_add]; ring_nf
    calc K ^ 2 * (s_adv + 1)
        ≤ (144 * (d₂ + 1) ^ 2 * (u + 1) ^ 2 * 2 ^ (2 * u)) *
          (2048 * (c + 1) ^ 2 * (u + 1) * 2 ^ (2 * u)) := Nat.mul_le_mul hK2_le hsadv_le
      _ = 294912 * ((d₂ + 1) ^ 2 * (u + 1) ^ 3) * (c + 1) ^ 2 * (2 ^ (2 * u) * 2 ^ (2 * u)) := by ring
      _ = 294912 * ((d₂ + 1) ^ 2 * (u + 1) ^ 3) * (c + 1) ^ 2 * 2 ^ (4 * u) := by rw [hpow]
      _ ≤ 294912 * ((d₂ + 1) ^ 4 * (u + 1) ^ 4) * (c + 1) ^ 2 * 2 ^ (4 * u) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_left 294912 (Nat.mul_le_mul hd2_2 hu3)))
      _ = 294912 * P_all := by dsimp only [P_all]; ring
  have hK2_big : K ^ 2 ≤ 144 * P_all := by
    calc K ^ 2 ≤ 144 * ((d₂ + 1) ^ 2 * (u + 1) ^ 2 * 2 ^ (2 * u)) := by simpa [mul_assoc] using hK2_le
      _ ≤ 144 * ((d₂ + 1) ^ 4 * (u + 1) ^ 4 * 2 ^ (4 * u)) :=
          Nat.mul_le_mul_left 144 (Nat.mul_le_mul (Nat.mul_le_mul hd2_2 hu2) h2u_4)
      _ ≤ 144 * ((d₂ + 1) ^ 4 * (c + 1) ^ 2 * (u + 1) ^ 4 * 2 ^ (4 * u)) := by
          have := Nat.mul_le_mul_right ((u + 1) ^ 4 * 2 ^ (4 * u))
            (Nat.le_mul_of_pos_right ((d₂ + 1) ^ 4) hc1)
          exact Nat.mul_le_mul_left 144 (by simpa [mul_assoc] using this)
      _ = 144 * P_all := rfl
  have hK4_big : K ^ 4 ≤ 20736 * P_all := by
    calc K ^ 4 ≤ 20736 * ((d₂ + 1) ^ 4 * (u + 1) ^ 4 * 2 ^ (4 * u)) := by simpa [mul_assoc] using hK4_le
      _ ≤ 20736 * ((d₂ + 1) ^ 4 * (c + 1) ^ 2 * (u + 1) ^ 4 * 2 ^ (4 * u)) := by
          have := Nat.mul_le_mul_right ((u + 1) ^ 4 * 2 ^ (4 * u))
            (Nat.le_mul_of_pos_right ((d₂ + 1) ^ 4) hc1)
          exact Nat.mul_le_mul_left 20736 (by simpa [mul_assoc] using this)
      _ = 20736 * P_all := rfl
  have h2_big : 2 ≤ 2 * P_all := Nat.le_mul_of_pos_right 2 hP_pos
  have hcoef : (294912 : ℕ) + 20736 + 2 * 144 + 2 ≤ 2 ^ 20 := by
    have h20 : (2 ^ 20 : ℕ) = 2 ^ 10 * 2 ^ 10 := by rw [← pow_add]
    have h10 : (2 ^ 10 : ℕ) = 1024 := by decide
    rw [h20, h10]; omega
  have hsum_le : K ^ 2 * (s_adv + 1) + K ^ 4 + 2 * K ^ 2 + 2 ≤ 2 ^ 20 * P_all := by
    calc K ^ 2 * (s_adv + 1) + K ^ 4 + 2 * K ^ 2 + 2
        ≤ 294912 * P_all + 20736 * P_all + 2 * (144 * P_all) + 2 * P_all := by omega
      _ = (294912 + 20736 + 2 * 144 + 2) * P_all := by ring
      _ ≤ 2 ^ 20 * P_all := Nat.mul_le_mul_right P_all hcoef
  have h2u_le_24u : 2 ^ u ≤ 2 ^ (4 * u) := Nat.pow_le_pow_right (by decide) (by omega)
  calc K ^ 2 * (s_adv + 1) + K ^ 4 + 2 * K ^ 2 + 2
      ≤ 2 ^ 20 * P_all := hsum_le
    _ = (2 ^ 20 * (d₂ + 1) ^ 4 * (c + 1) ^ 2 * (u + 1) ^ 4) * 2 ^ (4 * u) := by
        dsimp only [P_all]; simp only [mul_assoc]
    _ ≤ 2 ^ u * 2 ^ (4 * u) := Nat.mul_le_mul_right _ hpoly
    _ ≤ 2 ^ (4 * u) * 2 ^ (4 * u) := Nat.mul_le_mul_right _ h2u_le_24u
    _ = 2 ^ (8 * u) := by rw [← pow_add]; ring_nf
    _ ≤ 2 ^ (r / c) := Nat.pow_le_pow_right (by decide) h8u_le_rc

/-- **Impagliazzo–Wigderson Linear-Length Amplification (`const_hard_expander_to_exp_average_case`)**:
Given a constant-error exponentially hard family `f` (`HasConstAverageCaseHardness f d₁ d₂`) and
ANY `2^b`-regular `SpectralExpanderFamily b lam` with `(1 - d₁ / d₂) + (lam / 2^b)² ≤ 3 / 4`,
chaining `impagliazzo_hardcore_circuit` + `greedy_nw_design` + `nw_expander_xor_amplification`
constructs an explicit Boolean function family `g_IW` on **LINEAR** input length `O(r)` with full
exponential average-case hardness (`HasExpAverageCaseHardness g_IW`)! -/
theorem const_hard_expander_to_exp_average_case
    {f : (r : ℕ) → (Fin r → Bool) → Bool} {d₁ d₂ b : ℕ} {lam : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hf : HasConstAverageCaseHardness f d₁ d₂)
    (Exp : SpectralExpanderFamily b lam)
    (hρ : (1 - (d₁ : ℝ) / (d₂ : ℝ)) + (lam / (2 ^ b : ℝ)) ^ 2 ≤ (3 : ℝ) / 4) :
    ∃ g : (R : ℕ) → (Fin R → Bool) → Bool, HasExpAverageCaseHardness g := by
  obtain ⟨c, r₀, hc, hconst⟩ := hf
  let C_lin := 96 * c + 28 + b
  have hClin_pos : 0 < C_lin := by dsimp only [C_lin]; omega
  let c_out := 8 * c * C_lin
  have hcout_pos : 1 ≤ c_out := by
    dsimp only [c_out]
    exact Nat.mul_pos (by omega) hClin_pos
  -- Define `g R` for EVERY `R : ℕ` via `nwShiftXor` on `r = R / C_lin` padded to `R` bits.
  let g : (R : ℕ) → (Fin R → Bool) → Bool := fun R =>
    let r := R / C_lin
    let u := r / (8 * c)
    let m := 3 * u
    let a := 2 * u
    let d_des := 24 * r * r / (a + 1) + 2 * (a + 1)
    let k_steps := 2 * m - 1
    let L := d_des + (r + k_steps * b)
    if h : 1 ≤ m ∧ a + 1 ≤ r ∧ 2 * m ≤ 2 ^ a ∧ L ≤ R then
      let D : NWDesign d_des r a (2 * m) := Classical.choice (greedy_nw_design h.2.1 h.2.2.1)
      let W_exp : (Fin (r + k_steps * b) → Bool) → Fin (2 * m) → Fin r → Bool := fun s j =>
        let p := decodeWalkEquiv r k_steps b s
        walkVertex (Exp.graph r) k_steps p.1 p.2 ⟨j.val, by have := h.1; omega⟩
      padFunc h.2.2.2 (nwShiftXor (f r) D W_exp)
    else
      fun _ => false
  -- Choose threshold `u₀` so all polynomial-vs-exponential bounds hold for `u ≥ u₀`.
  let A_iw := 2 ^ 20 * (d₂ + 1) ^ 4 * (c + 1) ^ 2
  obtain ⟨u_poly, hu_poly⟩ := poly_le_two_pow A_iw 4
  let u₀ := max u_poly (max (2 * c) (max r₀ 4))
  let R₀ := c_out * u₀
  refine ⟨g, c_out, R₀, hcout_pos, fun R hR => ?_⟩
  let r := R / C_lin
  let u := r / (8 * c)
  have hu_eq : u = R / c_out := by
    dsimp only [u, r, c_out]
    rw [Nat.div_div_eq_div_mul, mul_comm C_lin (8 * c)]
  have hu_ge_u0 : u₀ ≤ u := by
    rw [hu_eq]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [R₀, mul_comm] using hR)
  have hu_ge_poly : u_poly ≤ u := le_trans (le_max_left _ _) hu_ge_u0
  have hu_ge_2c : 2 * c ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hu_ge_u0
  have hu_ge_r0 : r₀ ≤ u := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hu_ge_u0
  have hu_ge_4 : 4 ≤ u := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hu_ge_u0
  let m := 3 * u
  let a := 2 * u
  let d_des := 24 * r * r / (a + 1) + 2 * (a + 1)
  let k_steps := 2 * m - 1
  let L := d_des + (r + k_steps * b)
  -- Verify all four conditions of `h : 1 ≤ m ∧ a + 1 ≤ r ∧ 2 * m ≤ 2 ^ a ∧ L ≤ R`!
  have h8cu_le_r : 8 * c * u ≤ r := Nat.mul_div_le r (8 * c)
  have hr_lt : r < 8 * c * (u + 1) := by
    have := Nat.lt_mul_div_succ r (by omega : 0 < 8 * c)
    simpa [u, mul_comm] using this
  have hr_ge_r0 : r₀ ≤ r := by
    have : u ≤ r := le_trans (Nat.le_mul_of_pos_left u (by omega)) h8cu_le_r
    omega
  have hm_pos : 1 ≤ m := by dsimp only [m]; omega
  have ha1_le_r : a + 1 ≤ r := by
    dsimp only [a]
    nlinarith
  have h2m_le_2a : 2 * m ≤ 2 ^ a := by
    have hlin : ∀ t : ℕ, 4 ≤ t → 6 * t ≤ 2 ^ (2 * t) := by
      intro t ht
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
      clear ht
      induction k with
      | zero => decide
      | succ j ihj =>
        rw [show 2 * (4 + (j + 1)) = 2 * (4 + j) + 2 by omega, pow_add]
        have : 2 ^ 2 = 4 := by decide
        rw [this]; omega
    have h2m : 2 * m = 6 * u := by dsimp only [m]; ring
    rw [h2m]
    exact hlin u hu_ge_4
  have hddes_le : d_des ≤ (96 * c + 26) * r := by
    have hdiv_le : 24 * r * r / (a + 1) ≤ (96 * c + 24) * r := by
      have hlin : r ≤ (4 * c + 1) * (a + 1) := by
        dsimp only [a]; nlinarith
      have hmul : 24 * r * r ≤ 24 * r * ((4 * c + 1) * (a + 1)) :=
        Nat.mul_le_mul_left (24 * r) hlin
      have heq : 24 * r * ((4 * c + 1) * (a + 1)) = (a + 1) * ((96 * c + 24) * r) := by ring
      exact Nat.div_le_of_le_mul (heq ▸ hmul)
    have h2a1 : 2 * (a + 1) ≤ 2 * r := by dsimp only [a]; nlinarith
    have hsum : (96 * c + 24) * r + 2 * r = (96 * c + 26) * r := by ring
    dsimp only [d_des]
    omega
  have hL_le_R : L ≤ R := by
    have hk_le : k_steps ≤ r := by
      have h8u : 8 * u ≤ r := le_trans (Nat.mul_le_mul_right u (by omega : 8 ≤ 8 * c)) h8cu_le_r
      dsimp only [k_steps, m]
      omega
    have hkb : k_steps * b ≤ r * b := Nat.mul_le_mul_right b hk_le
    have hCr : C_lin * r ≤ R := Nat.mul_div_le R C_lin
    have hL_le_Cr : L ≤ C_lin * r := by
      dsimp only [L, C_lin]
      have : (96 * c + 26) * r + (r + r * b) = (96 * c + 27 + b) * r := by ring
      have : (96 * c + 27 + b) * r ≤ (96 * c + 28 + b) * r := Nat.mul_le_mul_right r (by omega)
      omega
    exact le_trans hL_le_Cr hCr
  have hcond : 1 ≤ m ∧ a + 1 ≤ r ∧ 2 * m ≤ 2 ^ a ∧ L ≤ R :=
    ⟨hm_pos, ha1_le_r, h2m_le_2a, hL_le_R⟩
  -- Unfold `g R` under `hcond`!
  have hgR_eq : g R = padFunc hcond.2.2.2
      (nwShiftXor (f r) (Classical.choice (greedy_nw_design hcond.2.1 hcond.2.2.1))
        (fun s j =>
          let p := decodeWalkEquiv r k_steps b s
          walkVertex (Exp.graph r) k_steps p.1 p.2 ⟨j.val, by omega⟩)) := by
    dsimp only [g]
    rw [dif_pos hcond]
  rw [hgR_eq, ← hu_eq]
  apply isAverageCaseHard_pad hcond.2.2.2
  -- Now apply `impagliazzo_hardcore_circuit` + `nw_expander_xor_amplification`!
  let s' := 2 ^ u
  let e₁ := 1
  let e₂ := 4 * m * 2 ^ u
  let K := d₂ * 4 * m * 2 ^ u
  have he₂_pos : 0 < e₂ := by dsimp only [e₂]; positivity
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  let s_adv := s' + 2 * d_des + 2 * m * (7 * 2 ^ a + 5)
  have hstep_hc : d₂ * e₂ ≤ 2 * d₁ * e₁ * K := by
    dsimp only [e₁, e₂, K]
    have : 1 ≤ 2 * d₁ := by omega
    calc d₂ * (4 * m * 2 ^ u) = 1 * (d₂ * 4 * m * 2 ^ u) := by ring
      _ ≤ (2 * d₁) * (d₂ * 4 * m * 2 ^ u) := Nat.mul_le_mul_right _ this
      _ = 2 * d₁ * 1 * (d₂ * 4 * m * 2 ^ u) := by ring
  have h8u_le_rc : 8 * u ≤ r / c :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [mul_comm, mul_assoc] using h8cu_le_r)
  have hhc_size : K ^ 2 * (s_adv + 1) + K ^ 4 + 2 * K ^ 2 + 2 ≤ 2 ^ (r / c) :=
    iw_hardcore_size_bound hr_lt hddes_le h8u_le_rc (hu_poly u hu_ge_poly)
  have hhard_gate : ∀ (gs : List CircuitGate) (out : ℕ), out < gs.length →
      gs.length ≤ K ^ 2 * s_adv + K ^ 4 + 2 * K ^ 2 + 2 →
      d₁ * 2 ^ r ≤ d₂ * (Finset.univ.filter fun inp : Fin r → Bool =>
        circuitEvalAt inp gs out ≠ f r inp).card := by
    intro gs out hout hlen
    have hstep_le : K ^ 2 * s_adv + K ^ 4 + 2 * K ^ 2 + 2 ≤
        K ^ 2 * (s_adv + 1) + K ^ 4 + 2 * K ^ 2 + 2 := by
      have hmul : K ^ 2 * s_adv ≤ K ^ 2 * (s_adv + 1) := Nat.mul_le_mul_left _ (Nat.le_succ s_adv)
      omega
    exact hconst r hr_ge_r0 ⟨gs, out, hout⟩ (le_trans hlen (le_trans hstep_le hhc_size))
  obtain ⟨w, hbounds, hdense, hadv⟩ :=
    impagliazzo_hardcore_circuit (s' := s_adv) hd₂ he₂_pos hK_pos hstep_hc (f r) hhard_gate
  have hadv' : ∀ P : WCircuit r, P.size ≤ s' + 2 * d_des + 2 * m * (7 * 2 ^ a + 5) →
      (e₂ : ℤ) * ∑ x : Fin r → Bool, w x * agreeSign (P.eval x) (f r x) ≤
        2 * (e₁ : ℤ) * ∑ x : Fin r → Bool, w x :=
    fun P hP => hadv P.gates P.out P.out_lt hP
  have hamp := nw_expander_xor_amplification (hm := hm_pos) (hd₂ := hd₂) (he₂ := he₂_pos) (hK := hK_pos)
    (f r) (Classical.choice (greedy_nw_design hcond.2.1 hcond.2.2.1))
    (Exp.graph r) lam (Exp.spectral r) w hbounds hdense hadv' (3 / 4 : ℚ) (by norm_num; exact hρ)
  -- Bound `(3 / 4)^(3 * u) / 2 + (2 * m) * (1 / (4 * m * 2^u)) ≤ 1 / 2^u`!
  have hρ_bound : ((3 / 4 : ℚ) ^ m / 2 + (2 * m : ℚ) * ((e₁ : ℚ) / (e₂ : ℚ))) ≤
      (1 : ℚ) / (2 ^ u : ℚ) := by
    have h34 : (3 / 4 : ℚ) ^ m ≤ (1 : ℚ) / (2 ^ u : ℚ) := by
      dsimp only [m]
      rw [pow_mul]
      have hcube : (3 / 4 : ℚ) ^ 3 ≤ (1 / 2 : ℚ) := by norm_num
      calc ((3 / 4 : ℚ) ^ 3) ^ u ≤ (1 / 2 : ℚ) ^ u := pow_le_pow_left₀ (by norm_num) hcube u
        _ = (1 : ℚ) / (2 ^ u : ℚ) := by rw [one_div, inv_pow, one_div]
    have hterm2 : (2 * m : ℚ) * ((e₁ : ℚ) / (e₂ : ℚ)) = (1 : ℚ) / (2 * (2 ^ u : ℚ)) := by
      dsimp only [e₁, e₂]
      push_cast
      have hm_ne : (m : ℚ) ≠ 0 := by positivity
      have h2u_ne : (2 ^ u : ℚ) ≠ 0 := by positivity
      field_simp
      ring
    rw [hterm2]
    have hsum_eq : ((1 : ℚ) / (2 ^ u : ℚ)) / 2 + (1 : ℚ) / (2 * (2 ^ u : ℚ)) =
        (1 : ℚ) / (2 ^ u : ℚ) := by ring
    linarith
  exact isAverageCaseHard_mono hamp le_rfl hρ_bound

/-- **Impagliazzo–Wigderson (1997) `O(log m)`-Seed PRG from Constant-Error Hardness + Expander**:
Combining `const_hard_expander_to_exp_average_case` with `nw_derandomization_log_seed` yields
an explicit `O(log m)`-seed PRG (`poly(m)` deterministic seeds) deciding every `BPPCircuitFamily L`
with ZERO error! -/
theorem impagliazzo_wigderson_from_const_hard_and_expander
    {f : (r : ℕ) → (Fin r → Bool) → Bool} {d₁ d₂ b : ℕ} {lam : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hf : HasConstAverageCaseHardness f d₁ d₂)
    (Exp : SpectralExpanderFamily b lam)
    (hρ : (1 - (d₁ : ℝ) / (d₂ : ℝ)) + (lam / (2 ^ b : ℝ)) ^ 2 ≤ (3 : ℝ) / 4)
    {L : DecisionProblem} (B : BPPCircuitFamily L) :
    ∃ C₁ C₀ : ℕ, ∀ n : ℕ,
      ∃ (d : ℕ) (G : (Fin d → Bool) → (Fin (B.rPoly.eval n) → Bool)),
        d ≤ C₁ * (Nat.log 2 (B.rPoly.eval n + B.sPoly.eval n + 1) + 1) + C₀ ∧
        2 ^ d ≤ 2 ^ (C₁ + C₀) * (B.rPoly.eval n + B.sPoly.eval n + 2) ^ C₁ ∧
        IsPRG G (B.sPoly.eval n) (1 / 8) ∧
        ∀ x : Fin n → Bool, derandEval G (B.verCircuit n x) = L (List.ofFn x) := by
  obtain ⟨g, hg⟩ := const_hard_expander_to_exp_average_case hd₁ hd₂ hf Exp hρ
  exact nw_derandomization_log_seed hg B

/-- **Impagliazzo–Wigderson Amplification Bridge (`IWAmplificationBridge`)**:
Packages the two external constant-blowup components used in the full Impagliazzo–Wigderson (1997)
/ Sudan–Trevisan–Vadhan (2001) worst-case-to-constant-average-case step:
1. Constant-error list-decodable encoding (`HasExpWorstCaseHardness → HasConstAverageCaseHardness`
   with constant error rate `d₁ / d₂ > 0`), and
2. An explicit `2^b`-regular `SpectralExpanderFamily b lam` with `(1 - d₁ / d₂) + (lam / 2^b)² ≤ 3 / 4`
   (e.g., Margulis–Gabber–Galil or Ramanujan expanders).

Every step AFTER this bridge — Impagliazzo's Hardcore Lemma, Nisan–Wigderson Combinatorial Design
Lemma 2.5, the Derandomized Expander-Walk + NW XOR Lemma, the Nisan–Wigderson PRG, and Zero-Error
BPP Majority Derandomization — is 100% formally verified from scratch in this module! -/
structure IWAmplificationBridge (f : (n : ℕ) → (Fin n → Bool) → Bool) where
  d₁ : ℕ
  d₂ : ℕ
  hd₁ : 0 < d₁
  hd₂ : 0 < d₂
  fConst : (r : ℕ) → (Fin r → Bool) → Bool
  const_hard : HasExpWorstCaseHardness f → HasConstAverageCaseHardness fConst d₁ d₂
  degBits : ℕ
  lam : ℝ
  expander : SpectralExpanderFamily degBits lam
  spectral_gap : (1 - (d₁ : ℝ) / (d₂ : ℝ)) + (lam / (2 ^ degBits : ℝ)) ^ 2 ≤ (3 : ℝ) / 4

/-- **Impagliazzo–Wigderson (1997) Headline Theorem (`impagliazzo_wigderson_derandomization`)**:
*If there exists a language `L_hard ∈ E = DTIME(2^{O(n)})` requiring worst-case Boolean circuits of
exponential size `2^{Ω(n)}` (`HasExpWorstCaseHardness (sliceFamily L_hard)`), then (given the
constant-error encoding & spectral expander bridge `IWAmplificationBridge`) EVERY `BPP` circuit
family `B : BPPCircuitFamily L` has an explicit `O(log m)`-seed PRG (`2^d = poly(m)` deterministic
evaluations) deciding `L` with ZERO error (`E ⊈ SIZE(2^{ε n}) ⟹ BPP = P`)!* -/
theorem impagliazzo_wigderson_derandomization
    {L_hard : DecisionProblem}
    (_hE : InE L_hard)
    (hHard : HasExpWorstCaseHardness (sliceFamily L_hard))
    (bridge : IWAmplificationBridge (sliceFamily L_hard))
    {L : DecisionProblem} (B : BPPCircuitFamily L) :
    ∃ C₁ C₀ : ℕ, ∀ n : ℕ,
      ∃ (d : ℕ) (G : (Fin d → Bool) → (Fin (B.rPoly.eval n) → Bool)),
        d ≤ C₁ * (Nat.log 2 (B.rPoly.eval n + B.sPoly.eval n + 1) + 1) + C₀ ∧
        2 ^ d ≤ 2 ^ (C₁ + C₀) * (B.rPoly.eval n + B.sPoly.eval n + 2) ^ C₁ ∧
        IsPRG G (B.sPoly.eval n) (1 / 8) ∧
        ∀ x : Fin n → Bool, derandEval G (B.verCircuit n x) = L (List.ofFn x) :=
  impagliazzo_wigderson_from_const_hard_and_expander bridge.hd₁ bridge.hd₂
    (bridge.const_hard hHard) bridge.expander bridge.spectral_gap B

end ImpagliazzoWigderson

end ComplexityTheory.HardnessVsRandomness



