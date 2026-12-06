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

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Berkowitz (1982) / Wegener (1985) Slice-Function Transfer Theorem

This file formalizes the classical `[PROVED → BARRIER]` slice-function transfer theorem of
Berkowitz (1982) and Wegener (1985) (see also Dunne 1988, Jukna 2012 Ch. 9):
monotone circuit complexity and general (AND/OR/NOT) circuit complexity coincide on every
`k`-slice Boolean function up to a factor of `2` and an explicit polynomial additive overhead.

## Epistemic Scope
All theorems in this file are classical results in Boolean circuit complexity (`[PROVED]` /
`[BARRIER]`). They explain why proving super-polynomial monotone circuit lower bounds on explicit
*slice* functions (unlike `CLIQUE`, which is not a slice function) is equivalent to proving
super-polynomial general circuit lower bounds—illuminating both the monotone-to-general barrier
in Woeginger's monotone-circuit cluster and clique-slice lower-bound programs (where proving a
super-polynomial monotone floor for a single weight layer of `CLIQUE` would imply `NP ⊈ P/poly`).
No claim of progress on `P ≠ NP` is made.

## Contents
1. **Hamming Weight & `k`-Slice Functions**:
   `hammingWeight`, `IsMonotone`, `IsKSlice`, `sliceOf`, `threshold`, and the fact that every
   `k`-slice function is monotone (`IsKSlice.isMonotone`).
2. **Berkowitz Pseudo-Negation Identity (`pseudoNeg`)**:
   On the `k`-slice (`hammingWeight x = k`), the monotone function `pseudoNeg k i` agrees with
   negation `!x i` (`pseudoNeg_eq_not_on_slice`), while being identically `false` below weight `k`
   and identically `true` above weight `k`.
3. **Concrete Straight-Line DAG Circuit Models**:
   - `GeneralCircuit n s` over `{const, AND, OR, NOT}`.
   - `NegInputCircuit n s` over `{const, AND, OR}` with positive and negated inputs `x_i, ¬x_i`.
   - `MonotoneCircuit n s` over `{const, AND, OR}` with positive inputs `x_i` only
     (`MonotoneCircuit.eval_monotone`).
   - Explicit De Morgan push-down (`deMorganPushdown`, `deMorgan_pushdown`) converting any
     `GeneralCircuit n s` into an equivalent `NegInputCircuit n (2 * s)`.
4. **Explicit Polynomial-Size Monotone Threshold & Pseudo-Negation Circuits**:
   Dynamic-programming monotone circuit `monotoneThresholdCircuit n k` of size `2 + 2 * n * k ≤
   2 * (n + 1) * (k + 1)` computing `threshold k`, together with `monotonePseudoNegCircuit n k i`
   computing `pseudoNeg k i`.
5. **Berkowitz–Wegener Slice-Function Transfer (`berkowitz_slice_transfer`)**:
   Every `k`-slice function `f : (Fin n → Bool) → Bool` computed by a `GeneralCircuit n s` is
   computed on *all* inputs `x : Fin n → Bool` by a `MonotoneCircuit n m` with
   `m ≤ 2 * s + sliceTransferOverhead n`, where `sliceTransferOverhead n = 2*n^3 + 2*n^2 + 4*n + 4`
   is independent of `k` and `s`. Corollary `slice_monotone_lb_implies_general_lb` transfers
   monotone lower bounds on slice functions directly to general circuit lower bounds.
6. **Concrete Non-Trivial Kernel-Verified Witnesses**:
   A concrete `n = 3, k = 1` witness wrapping the non-monotone function `fun x => !x 0` into a
   `1`-slice function, computed by a general circuit with a `.not` gate and compiled via
   `compileSliceToMonotone` into a 44-gate monotone circuit verified on all `2^3 = 8` inputs by
   `decide`.

*References:*
- S. J. Berkowitz, *On some relationships between monotone and non-monotone circuit complexity*,
  Technical Report, University of Toronto, 1982.
- I. Wegener, *On the complexity of slice functions*, Theoretical Computer Science 38 (1985),
  55–68.
- P. E. Dunne, *The Complexity of Boolean Networks*, Academic Press, 1988, Chapter 4.
- S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Springer, 2012, Section 9.5.
-/

@[expose] public section

namespace ComplexityTheory.SliceFunctions

/-! ## Section 1: Hamming Weight, Monotonicity, and `k`-Slice Functions -/

/-- The Hamming weight of a Boolean input vector `x : Fin n → Bool`. -/
def hammingWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i = true).card

/-- A Boolean function is monotone if flipping any input bit from `false` to `true` never
decreases its output. -/
def IsMonotone {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x y : Fin n → Bool, (∀ i, x i ≤ y i) → f x ≤ f y

/-- Equivalence between `IsMonotone` and Mathlib's `Monotone` on `Fin n → Bool`. -/
lemma isMonotone_iff_monotone {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsMonotone f ↔ Monotone f :=
  Iff.rfl

/-- A Boolean function `f` is a `k`-slice function if it outputs `false` on all inputs of Hamming
weight `< k` and `true` on all inputs of Hamming weight `> k`. Its values on the `k`-slice
(`hammingWeight x = k`) are arbitrary. -/
def IsKSlice {n : ℕ} (k : ℕ) (f : (Fin n → Bool) → Bool) : Prop :=
  (∀ x, hammingWeight x < k → f x = false) ∧
  (∀ x, k < hammingWeight x → f x = true)

/-- Wrap an arbitrary Boolean function `f` into its `k`-slice function: `false` below weight `k`,
`true` above weight `k`, and `f x` on the `k`-slice. -/
def sliceOf {n : ℕ} (k : ℕ) (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : Bool :=
  if hammingWeight x < k then false
  else if k < hammingWeight x then true
  else f x

/-- The `k`-th Boolean threshold function `T_k(x) = [hammingWeight x ≥ k]`. -/
def threshold {n : ℕ} (k : ℕ) (x : Fin n → Bool) : Bool :=
  decide (k ≤ hammingWeight x)

lemma hammingWeight_le {n : ℕ} (x : Fin n → Bool) : hammingWeight x ≤ n := by
  unfold hammingWeight
  calc (Finset.univ.filter fun i : Fin n => x i = true).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp

lemma hammingWeight_mono {n : ℕ} {x y : Fin n → Bool} (hxy : ∀ i, x i ≤ y i) :
    hammingWeight x ≤ hammingWeight y := by
  unfold hammingWeight
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  have h := hxy i
  rw [hi] at h
  cases hy : y i
  · rw [hy] at h; exact absurd h (by decide)
  · rfl

lemma hammingWeight_lt_of_lt {n : ℕ} {x y : Fin n → Bool}
    (hxy : ∀ i, x i ≤ y i) (hne : x ≠ y) :
    hammingWeight x < hammingWeight y := by
  unfold hammingWeight
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have h := hxy i
    rw [hi] at h
    cases hy : y i
    · rw [hy] at h; exact absurd h (by decide)
    · rfl
  · intro heq
    apply hne
    funext i
    have hmem : (x i = true) ↔ (y i = true) := by
      have h1 := Finset.ext_iff.mp heq i
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using h1
    cases hx : x i <;> cases hy : y i <;> simp_all

lemma isKSlice_sliceOf {n : ℕ} (k : ℕ) (f : (Fin n → Bool) → Bool) :
    IsKSlice k (sliceOf k f) := by
  constructor
  · intro x hx
    simp [sliceOf, hx]
  · intro x hx
    have hnot : ¬ hammingWeight x < k := by omega
    simp [sliceOf, hnot, hx]

lemma sliceOf_eq_on_slice {n : ℕ} (k : ℕ) (f : (Fin n → Bool) → Bool)
    {x : Fin n → Bool} (hx : hammingWeight x = k) :
    sliceOf k f x = f x := by
  simp [sliceOf, hx]

lemma IsKSlice.eq_sliceOf {n : ℕ} {k : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsKSlice k f) (x : Fin n → Bool) :
    f x = sliceOf k f x := by
  unfold sliceOf
  split_ifs with h1 h2
  · exact hf.1 x h1
  · exact hf.2 x h2
  · rfl

/-- Every `k`-slice function is automatically monotone. -/
theorem IsKSlice.isMonotone {n : ℕ} {k : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsKSlice k f) : IsMonotone f := by
  intro x y hxy
  by_cases heq : x = y
  · rw [heq]
  · have hlt : hammingWeight x < hammingWeight y := hammingWeight_lt_of_lt hxy heq
    by_cases hxk : hammingWeight x < k
    · rw [hf.1 x hxk]
      exact Bool.false_le _
    · have hyk : k < hammingWeight y := by omega
      rw [hf.2 y hyk]
      exact Bool.le_true _

/-- The `k`-th threshold function is monotone. -/
theorem threshold_isMonotone {n : ℕ} (k : ℕ) : IsMonotone (threshold (n := n) k) := by
  intro x y hxy
  unfold threshold
  have hle := hammingWeight_mono hxy
  by_cases hx : k ≤ hammingWeight x
  · have hy : k ≤ hammingWeight y := le_trans hx hle
    simp [hx, hy]
  · simp [hx]

/-! ## Section 2: Berkowitz's Pseudo-Negation Identity on the `k`-Slice -/

/-- Berkowitz's `i`-th pseudo-negation for the `k`-slice: true iff at least `k` coordinates
*other than* `i` are set to `true`. -/
def pseudoNeg {n : ℕ} (k : ℕ) (i : Fin n) (x : Fin n → Bool) : Bool :=
  decide (k ≤ (Finset.univ.filter fun j : Fin n => j ≠ i ∧ x j = true).card)

private lemma filter_ne_eq_erase {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    (Finset.univ.filter fun j : Fin n => j ≠ i ∧ x j = true) =
      (Finset.univ.filter fun j : Fin n => x j = true).erase i := by
  ext j
  simp [Finset.mem_erase, and_comm]

private lemma card_filter_ne_of_true {n : ℕ} (i : Fin n) (x : Fin n → Bool) (hxi : x i = true) :
    (Finset.univ.filter fun j : Fin n => j ≠ i ∧ x j = true).card + 1 = hammingWeight x := by
  rw [filter_ne_eq_erase]
  unfold hammingWeight
  have hmem : i ∈ Finset.univ.filter (fun j : Fin n => x j = true) := by simp [hxi]
  have h := Finset.card_erase_of_mem hmem
  have hpos : 0 < (Finset.univ.filter (fun j : Fin n => x j = true)).card :=
    Finset.card_pos.mpr ⟨i, hmem⟩
  omega

private lemma card_filter_ne_of_false {n : ℕ} (i : Fin n) (x : Fin n → Bool) (hxi : x i = false) :
    (Finset.univ.filter fun j : Fin n => j ≠ i ∧ x j = true).card = hammingWeight x := by
  rw [filter_ne_eq_erase]
  unfold hammingWeight
  have hnot : i ∉ Finset.univ.filter (fun j : Fin n => x j = true) := by simp [hxi]
  exact congrArg Finset.card (Finset.erase_eq_of_notMem hnot)

/-- Every pseudo-negation `pseudoNeg k i` is monotone. -/
theorem pseudoNeg_isMonotone {n : ℕ} (k : ℕ) (i : Fin n) : IsMonotone (pseudoNeg k i) := by
  intro x y hxy
  unfold pseudoNeg
  have hle :
      (Finset.univ.filter fun j : Fin n => j ≠ i ∧ x j = true).card ≤
      (Finset.univ.filter fun j : Fin n => j ≠ i ∧ y j = true).card := by
    apply Finset.card_le_card
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    refine ⟨hj.1, ?_⟩
    have h := hxy j
    rw [hj.2] at h
    cases hy : y j
    · rw [hy] at h; exact absurd h (by decide)
    · rfl
  by_cases hx : k ≤ (Finset.univ.filter fun j : Fin n => j ≠ i ∧ x j = true).card
  · have hy : k ≤ (Finset.univ.filter fun j : Fin n => j ≠ i ∧ y j = true).card := le_trans hx hle
    simp [hx, hy]
  · simp [hx]

/-- **Berkowitz Pseudo-Negation Identity**: on every input `x` of Hamming weight `k`, the monotone
function `pseudoNeg k i` agrees identically with Boolean negation `!x i`. -/
theorem pseudoNeg_eq_not_on_slice {n : ℕ} (k : ℕ) (i : Fin n) {x : Fin n → Bool}
    (hx : hammingWeight x = k) :
    pseudoNeg k i x = !x i := by
  unfold pseudoNeg
  cases hxi : x i
  · have hc := card_filter_ne_of_false i x hxi
    rw [hc, hx]
    simp
  · have hc := card_filter_ne_of_true i x hxi
    have hlt : (Finset.univ.filter fun j : Fin n => j ≠ i ∧ x j = true).card < k := by omega
    have hnot : ¬ k ≤ (Finset.univ.filter fun j : Fin n => j ≠ i ∧ x j = true).card := by omega
    simp [hnot]

/-- Below the `k`-slice (`hammingWeight x < k`), `pseudoNeg k i x` is always `false`. -/
theorem pseudoNeg_of_lt {n : ℕ} (k : ℕ) (i : Fin n) {x : Fin n → Bool}
    (hx : hammingWeight x < k) :
    pseudoNeg k i x = false := by
  unfold pseudoNeg
  have hle : (Finset.univ.filter fun j : Fin n => j ≠ i ∧ x j = true).card ≤ hammingWeight x := by
    rw [filter_ne_eq_erase]
    exact Finset.card_erase_le
  have hnot : ¬ k ≤ (Finset.univ.filter fun j : Fin n => j ≠ i ∧ x j = true).card := by omega
  simp [hnot]

/-- Above the `k`-slice (`k < hammingWeight x`), `pseudoNeg k i x` is always `true`. -/
theorem pseudoNeg_of_gt {n : ℕ} (k : ℕ) (i : Fin n) {x : Fin n → Bool}
    (hx : k < hammingWeight x) :
    pseudoNeg k i x = true := by
  unfold pseudoNeg
  have hge : k ≤ (Finset.univ.filter fun j : Fin n => j ≠ i ∧ x j = true).card := by
    cases hxi : x i
    · have hc := card_filter_ne_of_false i x hxi; omega
    · have hc := card_filter_ne_of_true i x hxi; omega
  simp [hge]

/-! ## Section 3: Straight-Line DAG Circuit Models & De Morgan Push-Down -/

/-- A single gate in a fan-in-2 general straight-line Boolean circuit over `{const, AND, OR, NOT}`. -/
inductive GeneralGate (w : ℕ) where
  | const (b : Bool) : GeneralGate w
  | and (i j : Fin w) : GeneralGate w
  | or (i j : Fin w) : GeneralGate w
  | not (i : Fin w) : GeneralGate w
  deriving DecidableEq

/-- Evaluate a single general Boolean gate on the current wire values. -/
def GeneralGate.eval {w : ℕ} (g : GeneralGate w) (wires : Fin w → Bool) : Bool :=
  match g with
  | .const b => b
  | .and i j => wires i && wires j
  | .or i j => wires i || wires j
  | .not i => !wires i

/-- A straight-line DAG sequence of `s` general gates over `n` input wires.
Wires `0, ..., n - 1` carry the inputs; wire `n + t` carries the output of gate `t`. -/
inductive GeneralGateSeq (n : ℕ) : ℕ → Type where
  | empty : GeneralGateSeq n 0
  | snoc {s : ℕ} (prev : GeneralGateSeq n s) (g : GeneralGate (n + s)) :
      GeneralGateSeq n (s + 1)

/-- Evaluate all `n + s` wires of a `GeneralGateSeq n s` on input `x : Fin n → Bool`. -/
def GeneralGateSeq.evalWire {n : ℕ} :
    ∀ {s : ℕ}, GeneralGateSeq n s → (Fin n → Bool) → (Fin (n + s) → Bool)
  | _, .empty, x => x
  | _, .snoc prev g, x => Fin.snoc (prev.evalWire x) (g.eval (prev.evalWire x))

lemma GeneralGateSeq.evalWire_snoc_castSucc {n s : ℕ} (prev : GeneralGateSeq n s)
    (g : GeneralGate (n + s)) (x : Fin n → Bool) (i : Fin (n + s)) :
    (GeneralGateSeq.snoc prev g).evalWire x i.castSucc = prev.evalWire x i :=
  Fin.snoc_castSucc _ _ _

lemma GeneralGateSeq.evalWire_snoc_last {n s : ℕ} (prev : GeneralGateSeq n s)
    (g : GeneralGate (n + s)) (x : Fin n → Bool) :
    (GeneralGateSeq.snoc prev g).evalWire x (Fin.last (n + s)) = g.eval (prev.evalWire x) :=
  Fin.snoc_last _ _

/-- A fan-in-2 general straight-line DAG circuit over `{const, AND, OR, NOT}` of size `s` on `n`
input variables. -/
structure GeneralCircuit (n s : ℕ) where
  gates : GeneralGateSeq n s
  output : Fin (n + s)

/-- Evaluate a general circuit on `x : Fin n → Bool`. -/
def GeneralCircuit.eval {n s : ℕ} (C : GeneralCircuit n s) (x : Fin n → Bool) : Bool :=
  C.gates.evalWire x C.output

/-- A single negation-free fan-in-2 gate (`const`, `AND`, or `OR`) over `w` available wires.
Used for both `NegInputCircuit` (De Morgan circuits with negated input literals) and
`MonotoneCircuit` (positive inputs only). -/
inductive DeMorganGate (w : ℕ) where
  | const (b : Bool) : DeMorganGate w
  | and (i j : Fin w) : DeMorganGate w
  | or (i j : Fin w) : DeMorganGate w
  deriving DecidableEq

/-- Evaluate a single negation-free gate on the current wire values. -/
def DeMorganGate.eval {w : ℕ} (g : DeMorganGate w) (wires : Fin w → Bool) : Bool :=
  match g with
  | .const b => b
  | .and i j => wires i && wires j
  | .or i j => wires i || wires j

/-- Remap wire references of a `DeMorganGate` along `f : Fin w₁ → Fin w₂`. -/
def DeMorganGate.map {w₁ w₂ : ℕ} (f : Fin w₁ → Fin w₂) : DeMorganGate w₁ → DeMorganGate w₂
  | .const b => .const b
  | .and i j => .and (f i) (f j)
  | .or i j => .or (f i) (f j)

lemma DeMorganGate.eval_map {w₁ w₂ : ℕ} (f : Fin w₁ → Fin w₂) (g : DeMorganGate w₁)
    (wires : Fin w₂ → Bool) :
    (g.map f).eval wires = g.eval (fun i => wires (f i)) := by
  cases g <;> rfl

lemma DeMorganGate.eval_mono {w : ℕ} (g : DeMorganGate w) {u v : Fin w → Bool}
    (huv : ∀ i, u i ≤ v i) :
    g.eval u ≤ g.eval v := by
  cases g with
  | const b => exact le_refl b
  | and i j =>
      simp only [DeMorganGate.eval]
      have hi := huv i
      have hj := huv j
      cases hu1 : u i <;> cases hv1 : v i <;> cases hu2 : u j <;> cases hv2 : v j <;> simp_all
  | or i j =>
      simp only [DeMorganGate.eval]
      have hi := huv i
      have hj := huv j
      cases hu1 : u i <;> cases hv1 : v i <;> cases hu2 : u j <;> cases hv2 : v j <;> simp_all

/-- A straight-line DAG sequence of `s` negation-free (`const`/`AND`/`OR`) gates over `m` input
wires. -/
inductive DeMorganGateSeq (m : ℕ) : ℕ → Type where
  | empty : DeMorganGateSeq m 0
  | snoc {s : ℕ} (prev : DeMorganGateSeq m s) (g : DeMorganGate (m + s)) :
      DeMorganGateSeq m (s + 1)

/-- Evaluate all `m + s` wires of a `DeMorganGateSeq m s` on input `x : Fin m → Bool`. -/
def DeMorganGateSeq.evalWire {m : ℕ} :
    ∀ {s : ℕ}, DeMorganGateSeq m s → (Fin m → Bool) → (Fin (m + s) → Bool)
  | _, .empty, x => x
  | _, .snoc prev g, x => Fin.snoc (prev.evalWire x) (g.eval (prev.evalWire x))

lemma DeMorganGateSeq.evalWire_snoc_castSucc {m s : ℕ} (prev : DeMorganGateSeq m s)
    (g : DeMorganGate (m + s)) (x : Fin m → Bool) (i : Fin (m + s)) :
    (DeMorganGateSeq.snoc prev g).evalWire x i.castSucc = prev.evalWire x i :=
  Fin.snoc_castSucc _ _ _

lemma DeMorganGateSeq.evalWire_snoc_last {m s : ℕ} (prev : DeMorganGateSeq m s)
    (g : DeMorganGate (m + s)) (x : Fin m → Bool) :
    (DeMorganGateSeq.snoc prev g).evalWire x (Fin.last (m + s)) = g.eval (prev.evalWire x) :=
  Fin.snoc_last _ _

private lemma fin_snoc_last_of_val {n : ℕ} (p : Fin n → Bool) (v : Bool)
    (k : Fin (n + 1)) (hk : k.val = n) :
    Fin.snoc (α := fun _ => Bool) p v k = v := by
  have heq : k = Fin.last n := Fin.ext hk
  rw [heq]
  exact Fin.snoc_last (α := fun _ => Bool) v p

private lemma fin_snoc_castSucc_of_lt {n : ℕ} (p : Fin n → Bool) (v : Bool)
    (k : Fin (n + 1)) (hk : k.val < n) :
    Fin.snoc (α := fun _ => Bool) p v k = p ⟨k.val, hk⟩ :=
  (congrArg (Fin.snoc (α := fun _ => Bool) p v) (Fin.ext rfl : k = (⟨k.val, hk⟩ : Fin n).castSucc)).trans
    (Fin.snoc_castSucc (α := fun _ => Bool) v p ⟨k.val, hk⟩)

lemma DeMorganGateSeq.evalWire_input {m : ℕ} :
    ∀ {s : ℕ} (seq : DeMorganGateSeq m s) (x : Fin m → Bool) (i : Fin m),
      seq.evalWire x ⟨i.val, by omega⟩ = x i
  | 0, .empty, _, _ => rfl
  | s + 1, .snoc prev g, x, i => by
      have hcast : (⟨i.val, by omega⟩ : Fin (m + (s + 1))) =
          (⟨i.val, by omega⟩ : Fin (m + s)).castSucc := rfl
      rw [hcast, evalWire_snoc_castSucc]
      exact evalWire_input prev x i

lemma DeMorganGateSeq.evalWire_mono {m : ℕ} :
    ∀ {s : ℕ} (seq : DeMorganGateSeq m s) {x y : Fin m → Bool},
      (∀ i, x i ≤ y i) → ∀ w, seq.evalWire x w ≤ seq.evalWire y w
  | 0, .empty, _, _, hxy, w => hxy w
  | s + 1, .snoc prev g, x, y, hxy, w => by
      have hprev := prev.evalWire_mono hxy
      refine Fin.lastCases ?_ ?_ w
      · change (DeMorganGateSeq.snoc prev g).evalWire x (Fin.last (m + s)) ≤
          (DeMorganGateSeq.snoc prev g).evalWire y (Fin.last (m + s))
        rw [evalWire_snoc_last, evalWire_snoc_last]
        exact g.eval_mono hprev
      · intro i
        change (DeMorganGateSeq.snoc prev g).evalWire x i.castSucc ≤
          (DeMorganGateSeq.snoc prev g).evalWire y i.castSucc
        rw [evalWire_snoc_castSucc, evalWire_snoc_castSucc]
        exact hprev i

/-- A monotone straight-line DAG Boolean circuit of size `s` on `n` positive input variables
(no `NOT` gates and no negated input literals). -/
structure MonotoneCircuit (n s : ℕ) where
  gates : DeMorganGateSeq n s
  output : Fin (n + s)

/-- Evaluate a monotone circuit on `x : Fin n → Bool`. -/
def MonotoneCircuit.eval {n s : ℕ} (C : MonotoneCircuit n s) (x : Fin n → Bool) : Bool :=
  C.gates.evalWire x C.output

/-- Every `MonotoneCircuit` computes a monotone Boolean function. -/
theorem MonotoneCircuit.eval_monotone {n s : ℕ} (C : MonotoneCircuit n s) :
    IsMonotone C.eval := by
  intro x y hxy
  exact C.gates.evalWire_mono hxy C.output

/-- Embed a `MonotoneCircuit n s` as a `GeneralCircuit n s` of identical size. -/
def DeMorganGate.toGeneral {w : ℕ} : DeMorganGate w → GeneralGate w
  | .const b => .const b
  | .and i j => .and i j
  | .or i j => .or i j

/-- Embed a `DeMorganGateSeq n s` into `GeneralGateSeq n s`. -/
def DeMorganGateSeq.toGeneral {n : ℕ} :
    ∀ {s : ℕ}, DeMorganGateSeq n s → GeneralGateSeq n s
  | _, .empty => .empty
  | _, .snoc prev g => .snoc prev.toGeneral g.toGeneral

private lemma DeMorganGateSeq.evalWire_toGeneral {n : ℕ} :
    ∀ {s : ℕ} (seq : DeMorganGateSeq n s) (x : Fin n → Bool),
      seq.toGeneral.evalWire x = seq.evalWire x
  | 0, .empty, _ => rfl
  | s + 1, .snoc prev g, x => by
      funext w
      refine Fin.lastCases ?_ ?_ w
      · change (GeneralGateSeq.snoc prev.toGeneral g.toGeneral).evalWire x (Fin.last (n + s)) =
          (DeMorganGateSeq.snoc prev g).evalWire x (Fin.last (n + s))
        rw [GeneralGateSeq.evalWire_snoc_last, DeMorganGateSeq.evalWire_snoc_last,
          evalWire_toGeneral prev x]
        cases g <;> rfl
      · intro i
        change (GeneralGateSeq.snoc prev.toGeneral g.toGeneral).evalWire x i.castSucc =
          (DeMorganGateSeq.snoc prev g).evalWire x i.castSucc
        rw [GeneralGateSeq.evalWire_snoc_castSucc, DeMorganGateSeq.evalWire_snoc_castSucc,
          evalWire_toGeneral prev x]

/-- Every `MonotoneCircuit n s` is also a `GeneralCircuit n s` of the same size computing the
same function. -/
def MonotoneCircuit.toGeneral {n s : ℕ} (C : MonotoneCircuit n s) : GeneralCircuit n s :=
  ⟨C.gates.toGeneral, C.output⟩

theorem MonotoneCircuit.eval_toGeneral {n s : ℕ} (C : MonotoneCircuit n s) (x : Fin n → Bool) :
    C.toGeneral.eval x = C.eval x := by
  unfold MonotoneCircuit.toGeneral GeneralCircuit.eval MonotoneCircuit.eval
  rw [DeMorganGateSeq.evalWire_toGeneral]

/-- The `2 * n` input literals `(x_0, ..., x_{n-1}, ¬x_0, ..., ¬x_{n-1})` supplied to a
`NegInputCircuit`. -/
def negInputs {n : ℕ} (x : Fin n → Bool) (w : Fin (2 * n)) : Bool :=
  if h : w.val < n then x ⟨w.val, h⟩
  else !x ⟨w.val - n, by omega⟩

/-- A De Morgan circuit of size `s` on `n` Boolean variables: a negation-free DAG over the
`2 * n` input literals `x_0, ..., x_{n-1}, ¬x_0, ..., ¬x_{n-1}`. -/
structure NegInputCircuit (n s : ℕ) where
  gates : DeMorganGateSeq (2 * n) s
  output : Fin (2 * n + s)

/-- Evaluate a `NegInputCircuit` on `x : Fin n → Bool`. -/
def NegInputCircuit.eval {n s : ℕ} (C : NegInputCircuit n s) (x : Fin n → Bool) : Bool :=
  C.gates.evalWire (negInputs x) C.output

/-! ### Dual-Rail De Morgan Push-Down (`GeneralCircuit n s → NegInputCircuit n (2 * s)`) -/

/-- Index of the positive rail for wire `w` of a `GeneralGateSeq n s` inside the dual-rail
`DeMorganGateSeq (2 * n) (2 * s)`. -/
def posRail {n s : ℕ} (w : Fin (n + s)) : Fin (2 * n + 2 * s) :=
  if h : w.val < n then ⟨w.val, by omega⟩
  else ⟨2 * n + 2 * (w.val - n), by have hw := w.isLt; omega⟩

/-- Index of the negated rail for wire `w` of a `GeneralGateSeq n s` inside the dual-rail
`DeMorganGateSeq (2 * n) (2 * s)`. -/
def negRail {n s : ℕ} (w : Fin (n + s)) : Fin (2 * n + 2 * s) :=
  if h : w.val < n then ⟨n + w.val, by omega⟩
  else ⟨2 * n + 2 * (w.val - n) + 1, by have hw := w.isLt; omega⟩

private lemma posRail_castSucc {n s : ℕ} (w : Fin (n + s)) :
    posRail (s := s + 1) w.castSucc = (posRail w).castSucc.castSucc := by
  ext
  simp only [posRail, Fin.val_castSucc]
  split_ifs <;> rfl

private lemma negRail_castSucc {n s : ℕ} (w : Fin (n + s)) :
    negRail (s := s + 1) w.castSucc = (negRail w).castSucc.castSucc := by
  ext
  simp only [negRail, Fin.val_castSucc]
  split_ifs <;> rfl

private lemma posRail_last {n s : ℕ} :
    posRail (n := n) (s := s + 1) (Fin.last (n + s)) = (Fin.last (2 * n + 2 * s)).castSucc := by
  ext
  simp only [posRail, Fin.val_last, Fin.val_castSucc]
  split_ifs <;> dsimp only <;> omega

private lemma negRail_last {n s : ℕ} :
    negRail (n := n) (s := s + 1) (Fin.last (n + s)) = Fin.last (2 * n + 2 * s + 1) := by
  ext
  simp only [negRail, Fin.val_last]
  split_ifs <;> dsimp only <;> omega

/-- Positive-rail gate corresponding to a `GeneralGate`. -/
def deMorganPosGate {n s : ℕ} : GeneralGate (n + s) → DeMorganGate (2 * n + 2 * s)
  | .const b => .const b
  | .and i j => .and (posRail i) (posRail j)
  | .or i j => .or (posRail i) (posRail j)
  | .not i => .and (negRail i) (negRail i)

/-- Negated-rail gate corresponding to a `GeneralGate` (applying De Morgan's laws). -/
def deMorganNegGate {n s : ℕ} : GeneralGate (n + s) → DeMorganGate (2 * n + 2 * s)
  | .const b => .const (!b)
  | .and i j => .or (negRail i) (negRail j)
  | .or i j => .and (negRail i) (negRail j)
  | .not i => .and (posRail i) (posRail i)

/-- Dual-rail De Morgan push-down on a `GeneralGateSeq n s`, producing a `DeMorganGateSeq` of size
`2 * s` over `2 * n` literal wires. -/
def deMorganPushdownSeq {n : ℕ} :
    ∀ {s : ℕ}, GeneralGateSeq n s → DeMorganGateSeq (2 * n) (2 * s)
  | 0, .empty => .empty
  | _ + 1, .snoc prev g =>
      let prev' := deMorganPushdownSeq prev
      let withPos := DeMorganGateSeq.snoc prev' (deMorganPosGate g)
      DeMorganGateSeq.snoc withPos ((deMorganNegGate g).map Fin.castSucc)

private lemma deMorganPushdownSeq_eval {n : ℕ} :
    ∀ {s : ℕ} (seq : GeneralGateSeq n s) (x : Fin n → Bool) (w : Fin (n + s)),
      (deMorganPushdownSeq seq).evalWire (negInputs x) (posRail w) = seq.evalWire x w ∧
      (deMorganPushdownSeq seq).evalWire (negInputs x) (negRail w) = !(seq.evalWire x w)
  | 0, .empty, x, w => by
      have hw : w.val < n := w.isLt
      constructor
      · simp only [deMorganPushdownSeq, DeMorganGateSeq.evalWire, GeneralGateSeq.evalWire,
          posRail, hw, ↓reduceDIte, negInputs]
        rfl
      · simp only [deMorganPushdownSeq, DeMorganGateSeq.evalWire, GeneralGateSeq.evalWire,
          negRail, hw, ↓reduceDIte, negInputs]
        have hnot : ¬ (n + w.val < n) := by omega
        simp only [hnot, ↓reduceDIte]
        congr 1
        congr 1
        ext
        simp
  | s + 1, .snoc prev g, x, w => by
      refine Fin.lastCases ?_ ?_ w
      · have ih := deMorganPushdownSeq_eval prev x
        constructor
        · change (deMorganPushdownSeq (prev.snoc g)).evalWire (negInputs x)
              (posRail (Fin.last (n + s))) =
            (prev.snoc g).evalWire x (Fin.last (n + s))
          rw [posRail_last]
          change (DeMorganGateSeq.snoc
            (DeMorganGateSeq.snoc (deMorganPushdownSeq prev) (deMorganPosGate g))
            ((deMorganNegGate g).map Fin.castSucc)).evalWire (negInputs x)
            (Fin.last (2 * n + 2 * s)).castSucc =
            (GeneralGateSeq.snoc prev g).evalWire x (Fin.last (n + s))
          rw [DeMorganGateSeq.evalWire_snoc_castSucc, DeMorganGateSeq.evalWire_snoc_last,
            GeneralGateSeq.evalWire_snoc_last]
          cases g with
          | const b => rfl
          | and i j =>
              simp only [deMorganPosGate, DeMorganGate.eval, GeneralGate.eval,
                (ih i).1, (ih j).1]
          | or i j =>
              simp only [deMorganPosGate, DeMorganGate.eval, GeneralGate.eval,
                (ih i).1, (ih j).1]
          | not i =>
              simp only [deMorganPosGate, DeMorganGate.eval, GeneralGate.eval, (ih i).2,
                Bool.and_self]
        · change (deMorganPushdownSeq (prev.snoc g)).evalWire (negInputs x)
              (negRail (Fin.last (n + s))) =
            !((prev.snoc g).evalWire x (Fin.last (n + s)))
          rw [negRail_last]
          change (DeMorganGateSeq.snoc
            (DeMorganGateSeq.snoc (deMorganPushdownSeq prev) (deMorganPosGate g))
            ((deMorganNegGate g).map Fin.castSucc)).evalWire (negInputs x)
            (Fin.last (2 * n + 2 * s + 1)) =
            !((GeneralGateSeq.snoc prev g).evalWire x (Fin.last (n + s)))
          rw [DeMorganGateSeq.evalWire, fin_snoc_last_of_val _ _ _ (by simp [Fin.val_last]; omega),
            DeMorganGate.eval_map, GeneralGateSeq.evalWire_snoc_last]
          simp only [DeMorganGateSeq.evalWire_snoc_castSucc]
          cases g with
          | const b => rfl
          | and i j =>
              simp only [deMorganNegGate, DeMorganGate.eval, GeneralGate.eval,
                (ih i).2, (ih j).2, Bool.not_and]
          | or i j =>
              simp only [deMorganNegGate, DeMorganGate.eval, GeneralGate.eval,
                (ih i).2, (ih j).2, Bool.not_or]
          | not i =>
              simp only [deMorganNegGate, DeMorganGate.eval, GeneralGate.eval, (ih i).1,
                Bool.and_self, Bool.not_not]
      · intro i
        have ih := deMorganPushdownSeq_eval prev x i
        constructor
        · rw [posRail_castSucc]
          change (DeMorganGateSeq.snoc
            (DeMorganGateSeq.snoc (deMorganPushdownSeq prev) (deMorganPosGate g))
            ((deMorganNegGate g).map Fin.castSucc)).evalWire (negInputs x)
            (posRail i).castSucc.castSucc =
            (GeneralGateSeq.snoc prev g).evalWire x i.castSucc
          rw [DeMorganGateSeq.evalWire_snoc_castSucc, DeMorganGateSeq.evalWire_snoc_castSucc,
            GeneralGateSeq.evalWire_snoc_castSucc]
          exact ih.1
        · rw [negRail_castSucc]
          change (DeMorganGateSeq.snoc
            (DeMorganGateSeq.snoc (deMorganPushdownSeq prev) (deMorganPosGate g))
            ((deMorganNegGate g).map Fin.castSucc)).evalWire (negInputs x)
            (negRail i).castSucc.castSucc =
            !((GeneralGateSeq.snoc prev g).evalWire x i.castSucc)
          rw [DeMorganGateSeq.evalWire_snoc_castSucc, DeMorganGateSeq.evalWire_snoc_castSucc,
            GeneralGateSeq.evalWire_snoc_castSucc]
          exact ih.2

/-- Push all `NOT` gates of a `GeneralCircuit n s` to the inputs, yielding a
`NegInputCircuit n (2 * s)`. -/
def deMorganPushdown {n s : ℕ} (C : GeneralCircuit n s) : NegInputCircuit n (2 * s) :=
  ⟨deMorganPushdownSeq C.gates, posRail C.output⟩

/-- **De Morgan Push-Down Theorem**: every `GeneralCircuit n s` is equivalent to a
`NegInputCircuit` of size `2 * s` (using only `const`, `AND`, `OR` gates over literals
`x_i, ¬x_i`). -/
theorem deMorgan_pushdown {n s : ℕ} (C : GeneralCircuit n s) (x : Fin n → Bool) :
    (deMorganPushdown C).eval x = C.eval x :=
  (deMorganPushdownSeq_eval C.gates x C.output).1

/-! ## Section 4: DAG Composition & Polynomial-Size Monotone Threshold Circuits -/

/-- Lift a wire index of a subcircuit `DeMorganGateSeq m s₂` into the composite circuit
`base.append wireMap seq : DeMorganGateSeq n (s₁ + s₂)`. -/
def liftAppendWire {n m s₁ : ℕ} (wireMap : Fin m → Fin (n + s₁)) (s₂ : ℕ)
    (idx : Fin (m + s₂)) : Fin (n + (s₁ + s₂)) :=
  if h : idx.val < m then
    ⟨(wireMap ⟨idx.val, h⟩).val, by omega⟩
  else
    ⟨n + s₁ + (idx.val - m), by omega⟩

private lemma liftAppendWire_castSucc {n m s₁ s₂ : ℕ} (wireMap : Fin m → Fin (n + s₁))
    (idx : Fin (m + s₂)) :
    liftAppendWire wireMap (s₂ + 1) idx.castSucc = (liftAppendWire wireMap s₂ idx).castSucc := by
  ext
  simp only [liftAppendWire, Fin.val_castSucc]
  split_ifs <;> rfl

private lemma liftAppendWire_last {n m s₁ s₂ : ℕ} (wireMap : Fin m → Fin (n + s₁)) :
    liftAppendWire wireMap (s₂ + 1) (Fin.last (m + s₂)) = Fin.last (n + (s₁ + s₂)) := by
  ext
  simp only [liftAppendWire, Fin.val_last]
  split_ifs <;> dsimp only <;> omega

/-- Append a `DeMorganGateSeq m s₂` onto a `DeMorganGateSeq n s₁`, wiring its `m` inputs to
existing wires given by `wireMap : Fin m → Fin (n + s₁)`. -/
def DeMorganGateSeq.append {n m s₁ : ℕ} (base : DeMorganGateSeq n s₁)
    (wireMap : Fin m → Fin (n + s₁)) :
    ∀ {s₂ : ℕ}, DeMorganGateSeq m s₂ → DeMorganGateSeq n (s₁ + s₂)
  | 0, .empty => base
  | s₂ + 1, .snoc prev g =>
      .snoc (base.append wireMap prev) (g.map (liftAppendWire wireMap s₂))

lemma DeMorganGateSeq.evalWire_append_old {n m s₁ : ℕ} (base : DeMorganGateSeq n s₁)
    (wireMap : Fin m → Fin (n + s₁)) :
    ∀ {s₂ : ℕ} (seq : DeMorganGateSeq m s₂) (x : Fin n → Bool) (w : Fin (n + s₁)),
      (base.append wireMap seq).evalWire x ⟨w.val, by omega⟩ = base.evalWire x w
  | 0, .empty, _, _ => rfl
  | s₂ + 1, .snoc prev g, x, w => by
      have hcast : (⟨w.val, by omega⟩ : Fin (n + (s₁ + (s₂ + 1)))) =
          (⟨w.val, by omega⟩ : Fin (n + (s₁ + s₂))).castSucc := rfl
      rw [DeMorganGateSeq.append, hcast, DeMorganGateSeq.evalWire_snoc_castSucc]
      exact evalWire_append_old base wireMap prev x w

lemma DeMorganGateSeq.evalWire_append_lift {n m s₁ : ℕ} (base : DeMorganGateSeq n s₁)
    (wireMap : Fin m → Fin (n + s₁)) :
    ∀ {s₂ : ℕ} (seq : DeMorganGateSeq m s₂) (x : Fin n → Bool) (idx : Fin (m + s₂)),
      (base.append wireMap seq).evalWire x (liftAppendWire wireMap s₂ idx) =
        seq.evalWire (fun j => base.evalWire x (wireMap j)) idx
  | 0, .empty, x, idx => by
      have hlt : idx.val < m := idx.isLt
      simp only [DeMorganGateSeq.append, liftAppendWire, hlt, ↓reduceDIte,
        DeMorganGateSeq.evalWire]
      rfl
  | s₂ + 1, .snoc prev g, x, idx => by
      refine Fin.lastCases ?_ ?_ idx
      · change (base.append wireMap (.snoc prev g)).evalWire x
            (liftAppendWire wireMap (s₂ + 1) (Fin.last (m + s₂))) =
          (DeMorganGateSeq.snoc prev g).evalWire (fun j => base.evalWire x (wireMap j))
            (Fin.last (m + s₂))
        rw [liftAppendWire_last]
        simp only [DeMorganGateSeq.append, DeMorganGateSeq.evalWire, DeMorganGate.eval_map]
        rw [fin_snoc_last_of_val _ _ _ (by simp [Fin.val_last]),
          fin_snoc_last_of_val _ _ _ (by simp [Fin.val_last])]
        have heq :
            (fun i : Fin (m + s₂) =>
              (base.append wireMap prev).evalWire x (liftAppendWire wireMap s₂ i)) =
            prev.evalWire (fun j => base.evalWire x (wireMap j)) := by
          funext i
          exact evalWire_append_lift base wireMap prev x i
        rw [heq]
      · intro i
        rw [liftAppendWire_castSucc, DeMorganGateSeq.append,
          DeMorganGateSeq.evalWire_snoc_castSucc, DeMorganGateSeq.evalWire_snoc_castSucc]
        exact evalWire_append_lift base wireMap prev x i

/-! ### Explicit Dynamic-Programming Monotone Threshold Circuit -/

/-- Hamming weight of the prefix `(x_0, ..., x_{r-1})`. -/
def prefixWeight {n : ℕ} (x : Fin n → Bool) (r : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin n => i.val < r ∧ x i = true).card

private lemma prefixWeight_zero {n : ℕ} (x : Fin n → Bool) : prefixWeight x 0 = 0 := by
  simp [prefixWeight]

private lemma prefixWeight_self {n : ℕ} (x : Fin n → Bool) :
    prefixWeight x n = hammingWeight x := by
  unfold prefixWeight hammingWeight
  congr 1
  ext i
  simp

private lemma prefixWeight_succ {n : ℕ} (x : Fin n → Bool) {r : ℕ} (hr : r < n) :
    prefixWeight x (r + 1) = prefixWeight x r + if x ⟨r, hr⟩ = true then 1 else 0 := by
  unfold prefixWeight
  cases hxr : x ⟨r, hr⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hlt, hxi⟩
      refine ⟨?_, hxi⟩
      by_contra hge
      have heq : i = ⟨r, hr⟩ := Fin.ext (by dsimp only; omega)
      rw [heq, hxr] at hxi
      exact absurd hxi (by decide)
    · rintro ⟨hlt, hxi⟩
      exact ⟨by omega, hxi⟩
  · simp only [↓reduceIte]
    have heqSet :
        (Finset.univ.filter fun i : Fin n => i.val < r + 1 ∧ x i = true) =
        insert ⟨r, hr⟩ (Finset.univ.filter fun i : Fin n => i.val < r ∧ x i = true) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hlt, hxi⟩
        by_cases hir : i.val = r
        · left; exact Fin.ext hir
        · right; exact ⟨by omega, hxi⟩
      · rintro (rfl | ⟨hlt, hxi⟩)
        · exact ⟨Nat.lt_succ_self r, hxr⟩
        · exact ⟨by omega, hxi⟩
    have hnot : (⟨r, hr⟩ : Fin n) ∉
        Finset.univ.filter (fun i : Fin n => i.val < r ∧ x i = true) := by
      simp
    rw [heqSet, Finset.card_insert_of_notMem hnot]

private lemma threshold_dp_step (w j : ℕ) (b : Bool) :
    (decide (j + 1 ≤ w) || (decide (j ≤ w) && b)) =
      decide (j + 1 ≤ w + if b = true then 1 else 0) := by
  cases b
  · simp
  · simp only [Bool.and_true, ↓reduceIte]
    by_cases h1 : j + 1 ≤ w
    · have h2 : j ≤ w := by omega
      have h3 : j + 1 ≤ w + 1 := by omega
      simp [h1, h2, h3]
    · by_cases h2 : j ≤ w
      · have h3 : j + 1 ≤ w + 1 := by omega
        simp [h1, h2, h3]
      · have h3 : ¬ j + 1 ≤ w + 1 := by omega
        simp [h1, h2, h3]

/-- Intermediate DP state holding a monotone circuit computing thresholds `T_0, ..., T_K` on a
prefix of `m` inputs. -/
structure ThresholdRow (m K : ℕ) where
  size : ℕ
  gates : DeMorganGateSeq m size
  wire : Fin (K + 1) → Fin (m + size)

/-- Append `2 * t` monotone gates implementing the DP recurrence
`T_{j+1}(prefix, x_b) = T_{j+1}(prefix) ∨ (T_j(prefix) ∧ x_b)` for `j = 0, ..., t - 1`. -/
def addBitSeq {m K s₀ : ℕ} (b : Fin m) (oldWire : Fin (K + 1) → Fin (m + s₀))
    (base : DeMorganGateSeq m s₀) :
    (t : ℕ) → t ≤ K → DeMorganGateSeq m (s₀ + 2 * t)
  | 0, _ => base
  | t + 1, ht =>
      let prev := addBitSeq b oldWire base t (by omega)
      let wOldPrev : Fin (m + (s₀ + 2 * t)) := ⟨(oldWire ⟨t, by omega⟩).val, by omega⟩
      let wb : Fin (m + (s₀ + 2 * t)) := ⟨b.val, by omega⟩
      let withAnd : DeMorganGateSeq m ((s₀ + 2 * t) + 1) :=
        .snoc prev (.and wOldPrev wb)
      let wOldCurr : Fin (m + ((s₀ + 2 * t) + 1)) := ⟨(oldWire ⟨t + 1, by omega⟩).val, by omega⟩
      .snoc withAnd (.or wOldCurr (Fin.last (m + (s₀ + 2 * t))))

private lemma evalWire_addBitSeq_old {m K s₀ : ℕ} (b : Fin m)
    (oldWire : Fin (K + 1) → Fin (m + s₀)) (base : DeMorganGateSeq m s₀) (x : Fin m → Bool)
    (w : Fin (m + s₀)) :
    ∀ (t : ℕ) (ht : t ≤ K),
      (addBitSeq b oldWire base t ht).evalWire x ⟨w.val, by omega⟩ = base.evalWire x w
  | 0, _ => rfl
  | t + 1, ht => by
      have hcast : (⟨w.val, by omega⟩ : Fin (m + (s₀ + 2 * (t + 1)))) =
          (⟨w.val, by omega⟩ : Fin (m + (s₀ + 2 * t))).castSucc.castSucc := rfl
      rw [addBitSeq, hcast, DeMorganGateSeq.evalWire_snoc_castSucc,
        DeMorganGateSeq.evalWire_snoc_castSucc]
      exact evalWire_addBitSeq_old b oldWire base x w t (by omega)

private lemma evalWire_addBitSeq_new {m K s₀ : ℕ} (b : Fin m)
    (oldWire : Fin (K + 1) → Fin (m + s₀)) (base : DeMorganGateSeq m s₀) (x : Fin m → Bool) :
    ∀ (t : ℕ) (ht : t ≤ K) (j : ℕ) (hj : j < t),
      (addBitSeq b oldWire base t ht).evalWire x ⟨m + s₀ + 2 * j + 1, by omega⟩ =
        (base.evalWire x (oldWire ⟨j + 1, by omega⟩) ||
          (base.evalWire x (oldWire ⟨j, by omega⟩) && x b))
  | 0, _, _, hj => by omega
  | t + 1, ht, j, hj => by
      by_cases hjt : j < t
      · have hcast : (⟨m + s₀ + 2 * j + 1, by omega⟩ : Fin (m + (s₀ + 2 * (t + 1)))) =
            (⟨m + s₀ + 2 * j + 1, by omega⟩ : Fin (m + (s₀ + 2 * t))).castSucc.castSucc := rfl
        rw [addBitSeq, hcast, DeMorganGateSeq.evalWire_snoc_castSucc,
          DeMorganGateSeq.evalWire_snoc_castSucc]
        exact evalWire_addBitSeq_new b oldWire base x t (by omega) j hjt
      · have hjeq : j = t := by omega
        subst hjeq
        have hlast : (⟨m + s₀ + 2 * j + 1, by omega⟩ : Fin (m + (s₀ + 2 * (j + 1)))) =
            Fin.last (m + ((s₀ + 2 * j) + 1)) := by
          ext; simp only [Fin.val_last]; omega
        rw [hlast]
        simp only [addBitSeq, DeMorganGateSeq.evalWire, DeMorganGate.eval]
        rw [fin_snoc_last_of_val _ _ _ (by simp [Fin.val_last]; omega)]
        rw [fin_snoc_castSucc_of_lt _ _ _ (by
              change (oldWire ⟨j + 1, by omega⟩).val < m + (s₀ + 2 * j)
              have := (oldWire ⟨j + 1, by omega⟩).isLt
              omega),
          fin_snoc_last_of_val _ _ _ (by simp [Fin.val_last]),
          evalWire_addBitSeq_old b oldWire base x (oldWire ⟨j + 1, by omega⟩) j (by omega),
          evalWire_addBitSeq_old b oldWire base x (oldWire ⟨j, by omega⟩) j (by omega),
          DeMorganGateSeq.evalWire_input]

/-- Construct the DP threshold table after processing the first `r` inputs of `m` variables,
computing `T_0, ..., T_K` simultaneously in `2 + 2 * r * K` monotone gates. -/
def thresholdDPRow (m K : ℕ) : (r : ℕ) → r ≤ m → ThresholdRow m K
  | 0, _ =>
      { size := 2
        gates := .snoc (.snoc .empty (.const true)) (.const false)
        wire := fun j => if j.val = 0 then ⟨m, by omega⟩ else ⟨m + 1, by omega⟩ }
  | r + 1, hr =>
      let prev := thresholdDPRow m K r (by omega)
      { size := prev.size + 2 * K
        gates := addBitSeq ⟨r, hr⟩ prev.wire prev.gates K (le_refl K)
        wire := fun j =>
          if h : j.val = 0 then ⟨(prev.wire 0).val, by omega⟩
          else ⟨m + prev.size + 2 * (j.val - 1) + 1, by omega⟩ }

lemma thresholdDPRow_size (m K : ℕ) :
    ∀ (r : ℕ) (hr : r ≤ m), (thresholdDPRow m K r hr).size = 2 + 2 * r * K
  | 0, _ => by simp [thresholdDPRow]
  | r + 1, hr => by
      have ih := thresholdDPRow_size m K r (by omega)
      change (thresholdDPRow m K r (by omega)).size + 2 * K = 2 + 2 * (r + 1) * K
      rw [ih]
      ring

lemma thresholdDPRow_eval (m K : ℕ) (x : Fin m → Bool) :
    ∀ (r : ℕ) (hr : r ≤ m) (j : Fin (K + 1)),
      (thresholdDPRow m K r hr).gates.evalWire x ((thresholdDPRow m K r hr).wire j) =
        decide (j.val ≤ prefixWeight x r)
  | 0, _, j => by
      rw [prefixWeight_zero]
      simp only [thresholdDPRow]
      split_ifs with hj
      · have hcast : (⟨m, by omega⟩ : Fin (m + 2)) = (Fin.last (m + 0)).castSucc := by
          ext; simp [Fin.val_last]
        rw [hcast, DeMorganGateSeq.evalWire_snoc_castSucc, DeMorganGateSeq.evalWire_snoc_last]
        simp [DeMorganGate.eval, hj]
      · have hlast : (⟨m + 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) := by
          ext; simp [Fin.val_last]
        rw [hlast, DeMorganGateSeq.evalWire_snoc_last]
        have hpos : ¬ j.val ≤ 0 := by omega
        simp [DeMorganGate.eval, hpos]
  | r + 1, hr, j => by
      have ih := thresholdDPRow_eval m K x r (by omega)
      simp only [thresholdDPRow]
      split_ifs with hj
      · rw [evalWire_addBitSeq_old]
        have h0 := ih 0
        simp only [Fin.val_zero, Nat.zero_le, decide_true] at h0
        rw [h0, hj]
        simp
      · have hjlt := j.isLt
        rw [evalWire_addBitSeq_new _ _ _ _ K (le_refl K) (j.val - 1) (by omega)]
        have h1 : (⟨j.val - 1 + 1, by omega⟩ : Fin (K + 1)) = j := Fin.ext (by dsimp only; omega)
        rw [h1, ih j, ih ⟨j.val - 1, by omega⟩, prefixWeight_succ x hr]
        have hstep := threshold_dp_step (prefixWeight x r) (j.val - 1) (x ⟨r, hr⟩)
        have hj' : j.val - 1 + 1 = j.val := by omega
        simpa only [hj'] using hstep

/-- Explicit dynamic-programming monotone circuit computing `threshold k` on `n` inputs.
Its size is `(thresholdDPRow n k n (le_refl n)).size = 2 + 2 * n * k ≤ 2 * (n + 1) * (k + 1)`
(cast-free so concrete instances reduce cleanly in the kernel). -/
def monotoneThresholdCircuit (n k : ℕ) :
    MonotoneCircuit n (thresholdDPRow n k n (le_refl n)).size :=
  let row := thresholdDPRow n k n (le_refl n)
  { gates := row.gates
    output := row.wire (Fin.last k) }

/-- The explicit DP monotone threshold circuit has exact size `2 + 2 * n * k`. -/
lemma monotoneThresholdCircuit_size_eq (n k : ℕ) :
    (thresholdDPRow n k n (le_refl n)).size = 2 + 2 * n * k :=
  thresholdDPRow_size n k n (le_refl n)

/-- The explicit DP monotone threshold circuit has size `≤ 2 * (n + 1) * (k + 1)`. -/
lemma monotoneThresholdCircuit_size_le (n k : ℕ) :
    (thresholdDPRow n k n (le_refl n)).size ≤ 2 * (n + 1) * (k + 1) := by
  rw [monotoneThresholdCircuit_size_eq]
  nlinarith

/-- Correctness of `monotoneThresholdCircuit n k`: it computes `threshold k` identically on all
inputs `x : Fin n → Bool`. -/
theorem monotoneThresholdCircuit_eval (n k : ℕ) (x : Fin n → Bool) :
    (monotoneThresholdCircuit n k).eval x = threshold k x := by
  unfold monotoneThresholdCircuit MonotoneCircuit.eval
  dsimp only
  rw [thresholdDPRow_eval n k x n (le_refl n) (Fin.last k), prefixWeight_self]
  rfl

/-! ### Explicit Monotone Circuit for `pseudoNeg k i` -/

/-- Lift a wire index when rewiring inputs of a `DeMorganGateSeq m s` along `Fin m → Fin n`. -/
def liftMapWire {n m : ℕ} (wireMap : Fin m → Fin n) (s : ℕ)
    (idx : Fin (m + s)) : Fin (n + s) :=
  if h : idx.val < m then
    ⟨(wireMap ⟨idx.val, h⟩).val, by omega⟩
  else
    ⟨n + (idx.val - m), by omega⟩

private lemma liftMapWire_castSucc {n m s : ℕ} (wireMap : Fin m → Fin n) (idx : Fin (m + s)) :
    liftMapWire wireMap (s + 1) idx.castSucc = (liftMapWire wireMap s idx).castSucc := by
  ext
  simp only [liftMapWire, Fin.val_castSucc]
  split_ifs <;> rfl

private lemma liftMapWire_last {n m s : ℕ} (wireMap : Fin m → Fin n) :
    liftMapWire wireMap (s + 1) (Fin.last (m + s)) = Fin.last (n + s) := by
  ext
  simp only [liftMapWire, Fin.val_last]
  split_ifs <;> dsimp only <;> omega

/-- Rewire the inputs of a `DeMorganGateSeq m s` along `wireMap : Fin m → Fin n`, preserving
circuit size `s` definitionally. -/
def DeMorganGateSeq.mapInputs {n m : ℕ} (wireMap : Fin m → Fin n) :
    ∀ {s : ℕ}, DeMorganGateSeq m s → DeMorganGateSeq n s
  | 0, .empty => .empty
  | s + 1, .snoc prev g => .snoc (prev.mapInputs wireMap) (g.map (liftMapWire wireMap s))

private lemma DeMorganGateSeq.evalWire_mapInputs {n m : ℕ} (wireMap : Fin m → Fin n) :
    ∀ {s : ℕ} (seq : DeMorganGateSeq m s) (x : Fin n → Bool) (idx : Fin (m + s)),
      (seq.mapInputs wireMap).evalWire x (liftMapWire wireMap s idx) =
        seq.evalWire (fun j => x (wireMap j)) idx
  | 0, .empty, x, idx => by
      have hlt : idx.val < m := idx.isLt
      simp only [DeMorganGateSeq.mapInputs, liftMapWire, hlt, ↓reduceDIte,
        DeMorganGateSeq.evalWire]
      rfl
  | s + 1, .snoc prev g, x, idx => by
      refine Fin.lastCases ?_ ?_ idx
      · change ((DeMorganGateSeq.snoc prev g).mapInputs wireMap).evalWire x
            (liftMapWire wireMap (s + 1) (Fin.last (m + s))) =
          (DeMorganGateSeq.snoc prev g).evalWire (fun j => x (wireMap j)) (Fin.last (m + s))
        rw [liftMapWire_last, DeMorganGateSeq.mapInputs,
          DeMorganGateSeq.evalWire_snoc_last, DeMorganGateSeq.evalWire_snoc_last,
          DeMorganGate.eval_map]
        have heq :
            (fun i : Fin (m + s) =>
              (prev.mapInputs wireMap).evalWire x (liftMapWire wireMap s i)) =
            prev.evalWire (fun j => x (wireMap j)) := by
          funext i
          exact evalWire_mapInputs wireMap prev x i
        rw [heq]
      · intro i
        rw [liftMapWire_castSucc, DeMorganGateSeq.mapInputs,
          DeMorganGateSeq.evalWire_snoc_castSucc, DeMorganGateSeq.evalWire_snoc_castSucc]
        exact evalWire_mapInputs wireMap prev x i

/-- Injection `Fin (n - 1) → Fin n` skipping coordinate `i : Fin n`. -/
def skipIndex {n : ℕ} (i : Fin n) (t : Fin (n - 1)) : Fin n :=
  if h : t.val < i.val then ⟨t.val, lt_trans h i.isLt⟩
  else ⟨t.val + 1, by have ht := t.isLt; have hi := i.isLt; omega⟩

private lemma skipIndex_val {n : ℕ} (i : Fin n) (t : Fin (n - 1)) :
    (skipIndex i t).val = if t.val < i.val then t.val else t.val + 1 := by
  unfold skipIndex
  split_ifs <;> rfl

private lemma skipIndex_ne {n : ℕ} (i : Fin n) (t : Fin (n - 1)) : skipIndex i t ≠ i := by
  intro heq
  have hval := congrArg Fin.val heq
  rw [skipIndex_val] at hval
  split_ifs at hval <;> omega

private lemma skipIndex_injective {n : ℕ} (i : Fin n) : Function.Injective (skipIndex i) := by
  intro t₁ t₂ heq
  have hval := congrArg Fin.val heq
  rw [skipIndex_val, skipIndex_val] at hval
  ext
  split_ifs at hval <;> omega

private lemma hammingWeight_comp_skipIndex {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    hammingWeight (fun t : Fin (n - 1) => x (skipIndex i t)) =
      (Finset.univ.filter fun j : Fin n => j ≠ i ∧ x j = true).card := by
  unfold hammingWeight
  have hEq :
      (Finset.univ.filter fun j : Fin n => j ≠ i ∧ x j = true) =
      (Finset.univ.filter fun t : Fin (n - 1) => x (skipIndex i t) = true).image (skipIndex i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hji, hxj⟩
      have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
      have hj := j.isLt
      have hi := i.isLt
      let t : Fin (n - 1) :=
        if h : j.val < i.val then ⟨j.val, by omega⟩
        else ⟨j.val - 1, by omega⟩
      have hsk : skipIndex i t = j := by
        ext
        rw [skipIndex_val]
        by_cases hlt : j.val < i.val
        · simp only [t, hlt, ↓reduceDIte, ↓reduceIte]
        · have hlt' : ¬ j.val - 1 < i.val := by omega
          simp only [t, hlt, ↓reduceDIte, hlt', ↓reduceIte]
          omega
      refine ⟨t, ?_, hsk⟩
      rw [hsk]
      exact hxj
    · rintro ⟨t, hxt, rfl⟩
      exact ⟨skipIndex_ne i t, hxt⟩
  rw [hEq, Finset.card_image_of_injective _ (skipIndex_injective i)]

private lemma threshold_comp_skipIndex {n : ℕ} (k : ℕ) (i : Fin n) (x : Fin n → Bool) :
    threshold k (fun t : Fin (n - 1) => x (skipIndex i t)) = pseudoNeg k i x := by
  unfold threshold pseudoNeg
  rw [hammingWeight_comp_skipIndex]

/-- Explicit monotone circuit computing `pseudoNeg k i` on `n` inputs in
`2 + 2 * (n - 1) * k` gates. -/
def monotonePseudoNegCircuit (n k : ℕ) (i : Fin n) :
    MonotoneCircuit n (thresholdDPRow (n - 1) k (n - 1) (le_refl (n - 1))).size :=
  let thr := monotoneThresholdCircuit (n - 1) k
  { gates := thr.gates.mapInputs (skipIndex i)
    output := liftMapWire (skipIndex i) _ thr.output }

/-- Correctness of `monotonePseudoNegCircuit`: it computes `pseudoNeg k i` identically on all
inputs `x : Fin n → Bool`. -/
theorem monotonePseudoNegCircuit_eval (n k : ℕ) (i : Fin n) (x : Fin n → Bool) :
    (monotonePseudoNegCircuit n k i).eval x = pseudoNeg k i x := by
  unfold monotonePseudoNegCircuit MonotoneCircuit.eval
  dsimp only
  rw [DeMorganGateSeq.evalWire_mapInputs]
  change (monotoneThresholdCircuit (n - 1) k).eval (fun t => x (skipIndex i t)) = pseudoNeg k i x
  rw [monotoneThresholdCircuit_eval, threshold_comp_skipIndex]

/-! ## Section 5: Berkowitz–Wegener Slice-Function Transfer Theorem -/

/-- A monotone circuit together with `r` designated output wires. -/
structure WireBundle (n r : ℕ) where
  size : ℕ
  gates : DeMorganGateSeq n size
  wire : Fin r → Fin (n + size)

/-- Sequentially build monotone circuits computing `pseudoNeg k 0, ..., pseudoNeg k (r - 1)` on
`n` input variables. -/
def buildPseudoNegBundle (n k : ℕ) : (r : ℕ) → r ≤ n → WireBundle n r
  | 0, _ =>
      { size := 0
        gates := .empty
        wire := Fin.elim0 }
  | r + 1, hr =>
      let prev := buildPseudoNegBundle n k r (by omega)
      let i : Fin n := ⟨r, hr⟩
      let thr := monotoneThresholdCircuit (n - 1) k
      let thrSz := (thresholdDPRow (n - 1) k (n - 1) (le_refl (n - 1))).size
      let wireMap : Fin (n - 1) → Fin (n + prev.size) :=
        fun t => ⟨(skipIndex i t).val, by omega⟩
      { size := prev.size + thrSz
        gates := prev.gates.append wireMap thr.gates
        wire := fun j =>
          if h : j.val < r then ⟨(prev.wire ⟨j.val, h⟩).val, by omega⟩
          else liftAppendWire wireMap thrSz thr.output }

private lemma buildPseudoNegBundle_size (n k : ℕ) :
    ∀ (r : ℕ) (hr : r ≤ n), (buildPseudoNegBundle n k r hr).size = r * (2 + 2 * (n - 1) * k)
  | 0, _ => by simp [buildPseudoNegBundle]
  | r + 1, hr => by
      have ih := buildPseudoNegBundle_size n k r (by omega)
      change (buildPseudoNegBundle n k r (by omega)).size +
          (thresholdDPRow (n - 1) k (n - 1) (le_refl (n - 1))).size =
        (r + 1) * (2 + 2 * (n - 1) * k)
      rw [ih, thresholdDPRow_size]
      ring

private lemma buildPseudoNegBundle_eval (n k : ℕ) (x : Fin n → Bool) :
    ∀ (r : ℕ) (hr : r ≤ n) (j : Fin r),
      (buildPseudoNegBundle n k r hr).gates.evalWire x ((buildPseudoNegBundle n k r hr).wire j) =
        pseudoNeg k ⟨j.val, by omega⟩ x
  | 0, _, j => Fin.elim0 j
  | r + 1, hr, j => by
      have ih := buildPseudoNegBundle_eval n k x r (by omega)
      simp only [buildPseudoNegBundle]
      split_ifs with hlt
      · rw [DeMorganGateSeq.evalWire_append_old]
        exact ih ⟨j.val, hlt⟩
      · have hjr : j.val = r := by omega
        rw [DeMorganGateSeq.evalWire_append_lift]
        have hIn :
            (fun t : Fin (n - 1) =>
              (buildPseudoNegBundle n k r (by omega)).gates.evalWire x
                ⟨(skipIndex ⟨r, hr⟩ t).val, by omega⟩) =
            (fun t : Fin (n - 1) => x (skipIndex ⟨r, hr⟩ t)) := by
          funext t
          exact DeMorganGateSeq.evalWire_input _ x (skipIndex ⟨r, hr⟩ t)
        rw [hIn]
        change (monotoneThresholdCircuit (n - 1) k).eval (fun t => x (skipIndex ⟨r, hr⟩ t)) =
          pseudoNeg k ⟨j.val, by omega⟩ x
        rw [monotoneThresholdCircuit_eval, threshold_comp_skipIndex]
        congr 1
        ext
        exact hjr.symm

/-- Explicit cubic additive overhead `2*n^3 + 2*n^2 + 4*n + 4` in the Berkowitz–Wegener
slice-function transfer theorem (independent of the slice parameter `k` and circuit size `s`),
arising from building `n` independent `O(n^2)` monotone threshold DP circuits (tighter
`O(n log² n)` / `O(n² log n)` additive terms are achievable via sorting networks or prefix–suffix
DP; cubic polynomial overhead already suffices for super-polynomial lower-bound transfer). -/
def sliceTransferOverhead (n : ℕ) : ℕ :=
  2 * n ^ 3 + 2 * n ^ 2 + 4 * n + 4

/-- Main branch (`k ≤ n`) of the Berkowitz–Wegener slice-to-monotone compiler. -/
def compileSlicePos {n s : ℕ} (k : ℕ) (C : GeneralCircuit n s) :
    Σ m : ℕ, MonotoneCircuit n m :=
  let negBundle := buildPseudoNegBundle n k n (le_refl n)
  let dm := deMorganPushdown C
  let litMap : Fin (2 * n) → Fin (n + negBundle.size) := fun w =>
    if h : w.val < n then ⟨w.val, by omega⟩
    else negBundle.wire ⟨w.val - n, by omega⟩
  let s1 := negBundle.size + 2 * s
  let seq1 : DeMorganGateSeq n s1 := negBundle.gates.append litMap dm.gates
  let wMono : Fin (n + s1) := liftAppendWire litMap (2 * s) dm.output
  let thrRow := thresholdDPRow n (k + 1) n (le_refl n)
  let idMap : Fin n → Fin (n + s1) := fun i => ⟨i.val, by omega⟩
  let s2 := s1 + thrRow.size
  let seq2 : DeMorganGateSeq n s2 := seq1.append idMap thrRow.gates
  let wMono' : Fin (n + s2) := ⟨wMono.val, by omega⟩
  let wTk : Fin (n + s2) := liftAppendWire idMap thrRow.size (thrRow.wire ⟨k, by omega⟩)
  let wTk1 : Fin (n + s2) := liftAppendWire idMap thrRow.size (thrRow.wire ⟨k + 1, by omega⟩)
  let seq3 : DeMorganGateSeq n (s2 + 1) := .snoc seq2 (.or wMono' wTk1)
  let seq4 : DeMorganGateSeq n (s2 + 2) :=
    .snoc seq3 (.and (Fin.last (n + s2)) wTk.castSucc)
  ⟨s2 + 2, ⟨seq4, Fin.last (n + (s2 + 1))⟩⟩

/-- Constant-`false` 1-gate monotone circuit used when `k > n`. -/
def compileSliceConstFalse (n : ℕ) : Σ m : ℕ, MonotoneCircuit n m :=
  ⟨1, ⟨.snoc .empty (.const false), Fin.last n⟩⟩

/-- Computable Berkowitz–Wegener compiler transforming any `GeneralCircuit n s` for a `k`-slice
function into a `MonotoneCircuit` of size at most `2 * s + sliceTransferOverhead n`:
- If `k > n`, every `k`-slice function is identically `false`, compiled to a 1-gate `.const false`
  circuit.
- If `k ≤ n`, we:
  1. Push negations to the inputs (`deMorganPushdown`, size `2 * s`).
  2. Compute all `n` monotone pseudo-negations `pseudoNeg k i` (`buildPseudoNegBundle`).
  3. Feed `(x_0, ..., x_{n-1}, pseudoNeg k 0 x, ..., pseudoNeg k (n-1) x)` into the De Morgan
     body, producing `f_mono` matching `C` on the `k`-slice.
  4. Compute `T_k` and `T_{k+1}` simultaneously via `thresholdDPRow n (k + 1)`.
  5. Enforce slice boundary values globally via `(f_mono ∨ T_{k+1}) ∧ T_k`. -/
def compileSliceToMonotone {n s : ℕ} (k : ℕ) (C : GeneralCircuit n s) :
    Σ m : ℕ, MonotoneCircuit n m :=
  if k ≤ n then compileSlicePos k C else compileSliceConstFalse n

/-- Size bound for the compiled monotone circuit: at most `2 * s + sliceTransferOverhead n`,
uniformly in `k`. -/
theorem compileSliceToMonotone_size_le {n s : ℕ} (k : ℕ) (C : GeneralCircuit n s) :
    (compileSliceToMonotone k C).1 ≤ 2 * s + sliceTransferOverhead n := by
  by_cases hkn : k ≤ n
  · simp only [compileSliceToMonotone, hkn, ↓reduceIte, compileSlicePos, sliceTransferOverhead]
    rw [buildPseudoNegBundle_size, thresholdDPRow_size]
    have h1 : n - 1 ≤ n := Nat.sub_le n 1
    have h2 : (n - 1) * k ≤ n * n := Nat.mul_le_mul h1 hkn
    have h3 : n * ((n - 1) * k) ≤ n * (n * n) := Nat.mul_le_mul_left n h2
    have h4 : n * (k + 1) ≤ n * (n + 1) := Nat.mul_le_mul_left n (Nat.add_le_add_right hkn 1)
    nlinarith
  · simp only [compileSliceToMonotone, hkn, ↓reduceIte, compileSliceConstFalse,
      sliceTransferOverhead]
    omega

/-- Global correctness of `compileSliceToMonotone`: if `C` computes a `k`-slice function `f`,
then the compiled monotone circuit agrees with `f` on *every* `x : Fin n → Bool`. -/
theorem compileSliceToMonotone_eval {n s : ℕ} {k : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsKSlice k f) (C : GeneralCircuit n s) (hC : ∀ x, C.eval x = f x)
    (x : Fin n → Bool) :
    (compileSliceToMonotone k C).2.eval x = f x := by
  by_cases hkn : k ≤ n
  · have hEq : compileSliceToMonotone k C = compileSlicePos k C := if_pos hkn
    rw [hEq]
    dsimp only [compileSlicePos, MonotoneCircuit.eval]
    set negBundle := buildPseudoNegBundle n k n (le_refl n)
    set dm := deMorganPushdown C
    set litMap : Fin (2 * n) → Fin (n + negBundle.size) := fun w =>
      if h : w.val < n then ⟨w.val, by omega⟩
      else negBundle.wire ⟨w.val - n, by omega⟩
    set s1 := negBundle.size + 2 * s
    set seq1 : DeMorganGateSeq n s1 := negBundle.gates.append litMap dm.gates
    set wMono : Fin (n + s1) := liftAppendWire litMap (2 * s) dm.output
    set thrRow := thresholdDPRow n (k + 1) n (le_refl n)
    set idMap : Fin n → Fin (n + s1) := fun i => ⟨i.val, by omega⟩
    set s2 := s1 + thrRow.size
    set seq2 : DeMorganGateSeq n s2 := seq1.append idMap thrRow.gates
    set wMono' : Fin (n + s2) := ⟨wMono.val, by omega⟩
    set wTk : Fin (n + s2) := liftAppendWire idMap thrRow.size (thrRow.wire ⟨k, by omega⟩)
    set wTk1 : Fin (n + s2) := liftAppendWire idMap thrRow.size (thrRow.wire ⟨k + 1, by omega⟩)
    rw [DeMorganGateSeq.evalWire_snoc_last]
    simp only [DeMorganGate.eval]
    rw [DeMorganGateSeq.evalWire_snoc_last, DeMorganGateSeq.evalWire_snoc_castSucc]
    simp only [DeMorganGate.eval]
    have hId : (fun i : Fin n => seq1.evalWire x (idMap i)) = x := by
      funext i
      exact DeMorganGateSeq.evalWire_input seq1 x i
    have hTk : seq2.evalWire x wTk = threshold k x := by
      dsimp only [seq2, wTk]
      rw [DeMorganGateSeq.evalWire_append_lift, hId,
        thresholdDPRow_eval n (k + 1) x n (le_refl n) ⟨k, by omega⟩, prefixWeight_self]
      rfl
    have hTk1 : seq2.evalWire x wTk1 = threshold (k + 1) x := by
      dsimp only [seq2, wTk1]
      rw [DeMorganGateSeq.evalWire_append_lift, hId,
        thresholdDPRow_eval n (k + 1) x n (le_refl n) ⟨k + 1, by omega⟩, prefixWeight_self]
      rfl
    have hMonoOld : seq2.evalWire x wMono' = seq1.evalWire x wMono := by
      dsimp only [seq2, wMono']
      exact DeMorganGateSeq.evalWire_append_old seq1 idMap thrRow.gates x wMono
    rw [hTk, hTk1, hMonoOld]
    by_cases hlt : hammingWeight x < k
    · have hTkF : threshold k x = false := by
        unfold threshold
        have hnot : ¬ k ≤ hammingWeight x := by omega
        simp [hnot]
      rw [hTkF, Bool.and_false, hf.1 x hlt]
    · by_cases hgt : k < hammingWeight x
      · have hTkT : threshold k x = true := by
          unfold threshold
          have hge : k ≤ hammingWeight x := by omega
          simp [hge]
        have hTk1T : threshold (k + 1) x = true := by
          unfold threshold
          have hge : k + 1 ≤ hammingWeight x := by omega
          simp [hge]
        rw [hTkT, hTk1T, Bool.or_true, Bool.true_and, hf.2 x hgt]
      · have heq : hammingWeight x = k := by omega
        have hTkT : threshold k x = true := by
          unfold threshold; simp [heq]
        have hTk1F : threshold (k + 1) x = false := by
          unfold threshold
          have hnot : ¬ k + 1 ≤ hammingWeight x := by omega
          simp [hnot]
        rw [hTkT, hTk1F, Bool.or_false, Bool.and_true]
        dsimp only [seq1, wMono]
        rw [DeMorganGateSeq.evalWire_append_lift]
        have hLitEq :
            (fun j : Fin (2 * n) => negBundle.gates.evalWire x (litMap j)) = negInputs x := by
          funext j
          dsimp only [litMap, negInputs]
          split_ifs with hj
          · exact DeMorganGateSeq.evalWire_input negBundle.gates x ⟨j.val, hj⟩
          · rw [buildPseudoNegBundle_eval n k x n (le_refl n) ⟨j.val - n, by omega⟩]
            exact pseudoNeg_eq_not_on_slice k ⟨j.val - n, by omega⟩ heq
        rw [hLitEq]
        change dm.eval x = f x
        rw [deMorgan_pushdown, hC x]
  · have hEq : compileSliceToMonotone k C = compileSliceConstFalse n := if_neg hkn
    rw [hEq]
    dsimp only [compileSliceConstFalse, MonotoneCircuit.eval]
    simp only [DeMorganGateSeq.evalWire, DeMorganGate.eval]
    rw [fin_snoc_last_of_val _ _ _ (by simp [Fin.val_last])]
    have hlt : hammingWeight x < k := lt_of_le_of_lt (hammingWeight_le x) (by omega)
    exact (hf.1 x hlt).symm

/-- **[PROVED → BARRIER] Berkowitz (1982) / Wegener (1985) Slice-Function Transfer Theorem.**
Given any `k`-slice function `f : (Fin n → Bool) → Bool` computed by a general AND/OR/NOT circuit
`C` of size `s`, there exists a monotone AND/OR circuit `M` computing `f` on *all* `{0, 1}^n` of
size at most `2 * s + sliceTransferOverhead n`, where
`sliceTransferOverhead n = 2*n^3 + 2*n^2 + 4*n + 4` is polynomial in `n` and independent of `k`
and `s`. -/
theorem berkowitz_slice_transfer {n k s : ℕ} (f : (Fin n → Bool) → Bool)
    (hf : IsKSlice k f) (C : GeneralCircuit n s) (hC : ∀ x, C.eval x = f x) :
    ∃ (m : ℕ) (M : MonotoneCircuit n m),
      m ≤ 2 * s + sliceTransferOverhead n ∧ ∀ x, M.eval x = f x :=
  ⟨(compileSliceToMonotone k C).1, (compileSliceToMonotone k C).2,
    compileSliceToMonotone_size_le k C, compileSliceToMonotone_eval hf C hC⟩

/-- **[PROVED → BARRIER] Monotone-to-General Lower-Bound Transfer for Slice Functions.**
If every monotone circuit computing a `k`-slice function `f` has size strictly greater than
`2 * s + sliceTransferOverhead n`, then every general AND/OR/NOT circuit computing `f` has size
strictly greater than `s`. -/
theorem slice_monotone_lb_implies_general_lb {n k s : ℕ} (f : (Fin n → Bool) → Bool)
    (hf : IsKSlice k f)
    (hmono : ∀ (m : ℕ) (M : MonotoneCircuit n m),
      (∀ x, M.eval x = f x) → 2 * s + sliceTransferOverhead n < m) :
    ∀ (t : ℕ) (C : GeneralCircuit n t), (∀ x, C.eval x = f x) → s < t := by
  intro t C hC
  obtain ⟨m, M, hmle, hMeval⟩ := berkowitz_slice_transfer f hf C hC
  have hgt := hmono m M hMeval
  omega

/-- Transfer theorem stated directly for `sliceOf k g` of an arbitrary (possibly non-monotone)
Boolean function `g`. -/
theorem berkowitz_slice_transfer_sliceOf {n k s : ℕ} (g : (Fin n → Bool) → Bool)
    (C : GeneralCircuit n s) (hC : ∀ x, C.eval x = sliceOf k g x) :
    ∃ (m : ℕ) (M : MonotoneCircuit n m),
      m ≤ 2 * s + sliceTransferOverhead n ∧ ∀ x, M.eval x = sliceOf k g x :=
  berkowitz_slice_transfer (sliceOf k g) (isKSlice_sliceOf k g) C hC

/-! ## Section 6: Linear-Time Evaluator & Concrete Kernel-Verified Witness (`n = 3, k = 1`) -/

/-- Linear-time forward evaluator storing wire values in a `List Bool` of length `m + s`,
avoiding call-by-name DAG re-evaluation during kernel `decide`. -/
def DeMorganGateSeq.evalList {m : ℕ} :
    ∀ {s : ℕ}, DeMorganGateSeq m s → (Fin m → Bool) → List Bool
  | _, .empty, x => List.ofFn x
  | _, .snoc prev g, x =>
      let ws := prev.evalList x
      let v := match g with
        | .const b => b
        | .and i j => ws.getD i.val false && ws.getD j.val false
        | .or i j => ws.getD i.val false || ws.getD j.val false
      ws ++ [v]

private lemma DeMorganGateSeq.evalList_length {m : ℕ} :
    ∀ {s : ℕ} (seq : DeMorganGateSeq m s) (x : Fin m → Bool),
      (seq.evalList x).length = m + s
  | 0, .empty, x => by simp [evalList]
  | s + 1, .snoc prev g, x => by
      simp only [evalList, List.length_append, List.length_singleton, evalList_length prev x]
      rfl

private lemma list_getD_append_left {l₁ l₂ : List Bool} {i : ℕ} (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i false = l₁.getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma list_getD_append_right_eq {l : List Bool} {v : Bool} :
    (l ++ [v]).getD l.length false = v := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]

private lemma DeMorganGateSeq.evalList_getD {m : ℕ} :
    ∀ {s : ℕ} (seq : DeMorganGateSeq m s) (x : Fin m → Bool) (w : Fin (m + s)),
      (seq.evalList x).getD w.val false = seq.evalWire x w
  | 0, .empty, x, w => by
      have hw : w.val < m := w.isLt
      simp only [evalList, evalWire, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hw,
        ↓reduceDIte, Option.getD_some]
      rfl
  | s + 1, .snoc prev g, x, w => by
      have hlen : (prev.evalList x).length = m + s := evalList_length prev x
      refine Fin.lastCases ?_ ?_ w
      · change ((DeMorganGateSeq.snoc prev g).evalList x).getD (Fin.last (m + s)).val false =
          (DeMorganGateSeq.snoc prev g).evalWire x (Fin.last (m + s))
        rw [evalWire_snoc_last]
        simp only [evalList, Fin.val_last, ← hlen, list_getD_append_right_eq]
        cases g with
        | const b => rfl
        | and i j =>
            simp only [DeMorganGate.eval, evalList_getD prev x i, evalList_getD prev x j]
        | or i j =>
            simp only [DeMorganGate.eval, evalList_getD prev x i, evalList_getD prev x j]
      · intro i
        change ((DeMorganGateSeq.snoc prev g).evalList x).getD i.castSucc.val false =
          (DeMorganGateSeq.snoc prev g).evalWire x i.castSucc
        rw [evalWire_snoc_castSucc]
        simp only [evalList, Fin.val_castSucc]
        rw [list_getD_append_left (by rw [hlen]; exact i.isLt)]
        exact evalList_getD prev x i

/-- Linear-time evaluator for `MonotoneCircuit` (equivalent to `MonotoneCircuit.eval`). -/
def MonotoneCircuit.evalFast {n s : ℕ} (C : MonotoneCircuit n s) (x : Fin n → Bool) : Bool :=
  (C.gates.evalList x).getD C.output.val false

theorem MonotoneCircuit.eval_eq_evalFast {n s : ℕ} (C : MonotoneCircuit n s) (x : Fin n → Bool) :
    C.eval x = C.evalFast x :=
  (DeMorganGateSeq.evalList_getD C.gates x C.output).symm

/-- Non-monotone base function `x ↦ !x 0` on `Fin 3 → Bool`. -/
def witnessBase (x : Fin 3 → Bool) : Bool := !x 0

/-- `witnessBase` is genuinely non-monotone. -/
theorem witnessBase_not_monotone : ¬ IsMonotone witnessBase := by
  intro hmono
  have h := hmono (fun _ => false) (fun i => decide (i = 0)) (by decide)
  exact absurd h (by decide)

/-- The `1`-slice function wrapping `witnessBase`. -/
def witnessSlice (x : Fin 3 → Bool) : Bool := sliceOf 1 witnessBase x

theorem witnessSlice_isKSlice : IsKSlice 1 witnessSlice :=
  isKSlice_sliceOf 1 witnessBase

theorem witnessSlice_isMonotone : IsMonotone witnessSlice :=
  witnessSlice_isKSlice.isMonotone

/-- Kernel-verified Berkowitz pseudo-negation identity on all weight-1 inputs in `{0, 1}^3`. -/
theorem witness_pseudoNeg_on_slice :
    ∀ x : Fin 3 → Bool, hammingWeight x = 1 → pseudoNeg 1 0 x = !x 0 := by
  decide

/-- Concrete 5-gate general circuit (containing a `.not` gate) computing `witnessSlice` on all
8 inputs of `{0, 1}^3`: `(!x 0 ∧ (x 1 ∨ x 2)) ∨ (x 0 ∧ (x 1 ∨ x 2))`. -/
def witnessGeneralCircuit : GeneralCircuit 3 5 :=
  let g0 : GeneralGateSeq 3 1 := .snoc .empty (.not 0)
  let g1 : GeneralGateSeq 3 2 := .snoc g0 (.or 1 2)
  let g2 : GeneralGateSeq 3 3 := .snoc g1 (.and 3 4)
  let g3 : GeneralGateSeq 3 4 := .snoc g2 (.and 0 4)
  let g4 : GeneralGateSeq 3 5 := .snoc g3 (.or 5 6)
  ⟨g4, 7⟩

/-- Kernel verification that `witnessGeneralCircuit` computes `witnessSlice` on all `2^3 = 8`
inputs. -/
theorem witnessGeneralCircuit_eval :
    ∀ x : Fin 3 → Bool, witnessGeneralCircuit.eval x = witnessSlice x := by
  decide

/-- The compiled monotone circuit produced by `compileSliceToMonotone 1 witnessGeneralCircuit`. -/
def witnessCompiledMonotone : Σ m : ℕ, MonotoneCircuit 3 m :=
  compileSliceToMonotone 1 witnessGeneralCircuit

/-- The compiled monotone circuit has exact size 44 (well within `2 * 5 + sliceTransferOverhead 3
= 98`). -/
theorem witnessCompiledMonotone_size : witnessCompiledMonotone.1 = 44 := rfl

theorem witnessCompiledMonotone_size_le :
    witnessCompiledMonotone.1 ≤ 2 * 5 + sliceTransferOverhead 3 := by
  decide

/-- Exhaustive kernel verification via `decide` (through the proved-equivalent linear-time
evaluator `evalFast`) that the compiled 44-gate monotone circuit agrees with `witnessSlice` on
all `2^3 = 8` inputs. -/
theorem witnessCompiledMonotone_eval :
    ∀ x : Fin 3 → Bool, witnessCompiledMonotone.2.eval x = witnessSlice x := by
  intro x
  rw [MonotoneCircuit.eval_eq_evalFast]
  revert x
  decide

end ComplexityTheory.SliceFunctions
