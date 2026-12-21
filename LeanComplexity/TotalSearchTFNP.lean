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

public import LeanComplexity.Complexity
public import LeanComplexity.ApproximationHardness
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
import LeanComplexity.ConcretePolynomialHierarchy
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Total NP Search Problems (`TFNP`), Syntactic Subclasses, and Query Lower Bounds

This module formalizes the classical foundations of `TFNP` (Megiddo–Papadimitriou 1991;
Papadimitriou 1994; Johnson–Papadimitriou–Yannakakis 1988; Fearnley–Goldberg–Hollender–Savani
2020) on top of `LeanComplexity.Complexity` and `LeanComplexity.ApproximationHardness`.

All results are classical and previously published; each is labeled `[PROVED]` (unconditional
mathematical theorem) or `[CONDITIONAL]` (implication from an explicit complexity hypothesis).
No claims regarding `P ≠ NP` or any open complexity-theoretic separation are made.

## Structure

1. **Core `TFNP` Framework:**
   - `TotalSearchProblem`, `InTFNP`, `InFP`, `PolySearchReduces` (reflexivity, transitivity,
     and `FP` closure under reductions).
   - `[PROVED] [CONDITIONAL]` `np_subset_p_implies_tfnp_subset_fp` and `p_eq_np_implies_tfnp_eq_fp`:
     under `P = NP`, every `InTFNP` problem has a concrete polynomial-time `FinTM2` solver
     (`InFP`), proved via prefix self-reduction using `concretePolyPredClass`.
   - `[PROVED] [CONDITIONAL]` `tfnp_eq_fp_implies_np_inter_conp_eq_p`: conversely, `TFNP ⊆ FP` implies
     `NP ∩ coNP = P`.
   - `[PROVED] [CONDITIONAL]` `np_eq_conp_of_tfnp_np_hard` (Megiddo–Papadimitriou 1991): if a `TFNP` problem
     solves an NP-complete decision problem via polynomial-time instance and answer maps, then
     `NP = coNP`.

2. **Canonical Syntactic Classes & Totality Theorems (`[PROVED]`):**
   - `EndOfTheLine` (`PPAD`, `eol_total`), `SinkOfTheLine` (`PPADS`, `eol_sink_total`),
     `Leaf` (`PPA`, `leaf_total` via the Handshaking Lemma), `Pigeon` (`PPP`, `pigeon_total`),
     `LocalSearch` (`PLS`, `pls_total`), and `EOPL` (`eopl_total`, `eopl_sink_total`).

3. **Inclusion Web (`[PROVED]`):**
   - Unified `FiniteSearchProblem` / `FiniteReduces` interface.
   - `ppad_reduces_to_ppa` (bipartite double-cover gadget on `V × Bool`, handling directed
     2-cycles cleanly), `ppad_reduces_to_ppads`, `ppads_reduces_to_ppp`,
     `eopl_reduces_to_ppad`, `eopl_reduces_to_pls`, and `eopl_in_ppad_inter_pls`.

4. **Combinatorial Landmarks (`[PROVED]`):**
   - 2D Sperner's Lemma on the triangulated `m × m` square grid in `PPAD`
     (`sperner2D_to_eol`, `sperner2D_total_via_ppad`), using a 1-row bottom padding strip so
     that `(0, 0) → (1, 0)` is the unique boundary `(0, 1)`-door.
   - Smith's Theorem (1946) via Thomason's Lollipop algorithm (1978) in `PPA`
     (`thomason_to_leaf`, `thomason_second_ham_cycle`): every finite 3-regular graph with a
     Hamiltonian cycle through edge `(u, v)` has a second Hamiltonian cycle through `(u, v)`
     with a strictly distinct undirected edge set.
   - Weighted `LocalMaxCut` in `PLS` (`localMaxCutToPLS`, `localMaxCut_total_via_pls`), bridged
     directly to `ApproximationHardness.IsLocalOptCut` and `maxCut_half_of_local_opt`
     (`unweighted_localMaxCut_via_pls_half_approx`).

5. **Unconditional Deterministic Black-Box Query Lower Bounds (`[PROVED]`):**
   - Adaptive query tree model `QueryAlg`.
   - `pigeon_det_query_lb`: solving `Pigeon` on `Fin (N + 1)` deterministically requires at least
     `N` black-box queries.
   - `eol_det_query_lb`: solving `EndOfTheLine` on `Fin (N + 1)` (source `0`) deterministically
     requires at least `N - 1` black-box queries.

6. **Concrete Finite Witnesses (`[PROVED]`):**
   - `trivialTotalSearch_inFP`, `eol_witness_4`, `pigeon_witness_3`, `sperner_witness_2`,
     `thomason_K4_witness`, and `localMaxCut_witness_K3`.
-/

@[expose] public section

namespace ComplexityTheory.TotalSearchTFNP

open ComplexityTheory

/-! ## Section 1: Core `TFNP` Framework & Complexity Bridges -/

section CoreTFNP

open ConcretePolynomialHierarchy

/-- Bit-doubling chunk encoder for canonical self-delimiting bitstring pairing. -/
def bitPairChunk : List Bool → List Bool
  | [] => []
  | b :: bs => true :: b :: bitPairChunk bs

/-- Canonical self-delimiting pairing of two bitstrings (matching `PolynomialHierarchy.pairBits`). -/
def bitPair (x y : List Bool) : List Bool :=
  bitPairChunk x ++ [false, false] ++ y

/-- Total left inverse of `bitPair` (matching `PolynomialHierarchy.unpairBits`). -/
def bitUnpair : List Bool → List Bool × List Bool
  | true :: b :: rest =>
      let p := bitUnpair rest
      (b :: p.1, p.2)
  | false :: false :: rest => ([], rest)
  | rest => ([], rest)

private lemma bitPairChunk_eq : ∀ l : List Bool, bitPairChunk l = PolynomialHierarchy.encodeChunk l
  | [] => rfl
  | b :: bs => by
    simp only [bitPairChunk, PolynomialHierarchy.encodeChunk, List.flatMap_cons, List.cons_append,
      List.nil_append]
    exact congrArg (fun r => true :: b :: r) (bitPairChunk_eq bs)

private lemma bitPair_eq (x y : List Bool) : bitPair x y = PolynomialHierarchy.pairBits x y := by
  simp only [bitPair, PolynomialHierarchy.pairBits, bitPairChunk_eq]

private lemma bitUnpair_eq : ∀ z : List Bool, bitUnpair z = PolynomialHierarchy.unpairBits z
  | [] => rfl
  | [false] => rfl
  | [true] => rfl
  | false :: true :: _ => rfl
  | false :: false :: _ => rfl
  | true :: b :: rest => by
    simp only [bitUnpair, PolynomialHierarchy.unpairBits, bitUnpair_eq rest]

@[simp]
theorem bitUnpair_bitPair (x y : List Bool) : bitUnpair (bitPair x y) = (x, y) := by
  rw [bitPair_eq, bitUnpair_eq, PolynomialHierarchy.unpairBits_pairBits]

/-- A total NP search problem: a Boolean witness relation `rel : List Bool × List Bool → Bool`,
a polynomial witness-length bound `bound`, and a totality proof guaranteeing that every input `x`
has at least one valid witness of length at most `bound.eval x.length`. -/
structure TotalSearchProblem where
  rel : List Bool × List Bool → Bool
  bound : Polynomial ℕ
  total : ∀ x : List Bool, ∃ w : List Bool, w.length ≤ bound.eval x.length ∧ rel (x, w) = true

/-- `S ∈ TFNP` if its witness relation is decidable in concrete polynomial time
(`ComplexityTheory.IsPolyTime`). -/
def InTFNP (S : TotalSearchProblem) : Prop :=
  IsPolyTime S.rel

/-- `S ∈ FP` if there is a concrete polynomial-time function returning a bounded valid witness
for every input. -/
def InFP (S : TotalSearchProblem) : Prop :=
  ∃ f : List Bool → List Bool, IsPolyTime f ∧
    ∀ x : List Bool, (f x).length ≤ S.bound.eval x.length ∧ S.rel (x, f x) = true

/-- Polynomial-time many-one (Levin) search reduction `S₁ ≤_p S₂`:
a polynomial-time instance map `g` and answer map `h` (taking `bitPair x y`) transforming any
bounded valid witness `y` for `S₂` on `g x` into a bounded valid witness for `S₁` on `x`. -/
def PolySearchReduces (S₁ S₂ : TotalSearchProblem) : Prop :=
  ∃ (g h : List Bool → List Bool),
    IsPolyTime g ∧ IsPolyTime h ∧
    ∀ x y : List Bool,
      y.length ≤ S₂.bound.eval (g x).length →
      S₂.rel (g x, y) = true →
      (h (bitPair x y)).length ≤ S₁.bound.eval x.length ∧
      S₁.rel (x, h (bitPair x y)) = true

/-- Polynomial-time many-one reduction between decision problems. -/
def ManyOnePolyReduces (L₁ L₂ : DecisionProblem) : Prop :=
  ∃ f : List Bool → List Bool, IsPolyTime f ∧ ∀ x : List Bool, L₁ x = L₂ (f x)

/-- `L` is NP-complete under polynomial-time many-one reductions. -/
def IsNPComplete (L : DecisionProblem) : Prop :=
  L ∈ NP ∧ ∀ L' ∈ NP, ManyOnePolyReduces L' L

/-- `[PROVED]` `PolySearchReduces` is reflexive. -/
theorem polySearchReduces_refl (S : TotalSearchProblem) : PolySearchReduces S S := by
  refine ⟨id, fun z => (bitUnpair z).2, isPolyTime_id, ?_, fun x y hy hrel => ?_⟩
  · have hEq : (fun z => (bitUnpair z).2) = fun z => (PolynomialHierarchy.unpairBits z).2 :=
      funext fun z => congrArg Prod.snd (bitUnpair_eq z)
    rw [hEq]
    exact concretePolyPredClass.snd_unpair_fun
  · simpa [bitUnpair_bitPair] using ⟨hy, hrel⟩

/-- `[PROVED]` `PolySearchReduces` is transitive. -/
theorem polySearchReduces_trans {S₁ S₂ S₃ : TotalSearchProblem}
    (h₁₂ : PolySearchReduces S₁ S₂) (h₂₃ : PolySearchReduces S₂ S₃) :
    PolySearchReduces S₁ S₃ := by
  rcases h₁₂ with ⟨g₁, h₁, hg₁, hh₁, hcorr₁⟩
  rcases h₂₃ with ⟨g₂, h₂, hg₂, hh₂, hcorr₂⟩
  let C := concretePolyPredClass
  refine ⟨g₂ ∘ g₁,
    fun z => h₁ (bitPair (bitUnpair z).1 (h₂ (bitPair (g₁ (bitUnpair z).1) (bitUnpair z).2))),
    C.comp_fun hg₂ hg₁, ?_, fun x z hz hrel => ?_⟩
  · have hFst : (fun w => (bitUnpair w).1) ∈ C.funs := by
      have : (fun w => (bitUnpair w).1) = fun w => (PolynomialHierarchy.unpairBits w).1 :=
        funext fun w => congrArg Prod.fst (bitUnpair_eq w)
      rw [this]; exact C.fst_unpair_fun
    have hSnd : (fun w => (bitUnpair w).2) ∈ C.funs := by
      have : (fun w => (bitUnpair w).2) = fun w => (PolynomialHierarchy.unpairBits w).2 :=
        funext fun w => congrArg Prod.snd (bitUnpair_eq w)
      rw [this]; exact C.snd_unpair_fun
    have hPair : ∀ {a b : List Bool → List Bool}, a ∈ C.funs → b ∈ C.funs →
        (fun w => bitPair (a w) (b w)) ∈ C.funs := fun {a b} ha hb => by
      have : (fun w => bitPair (a w) (b w)) =
          fun w => PolynomialHierarchy.pairBits (a w) (b w) :=
        funext fun w => bitPair_eq (a w) (b w)
      rw [this]; exact C.pair_fun ha hb
    exact C.comp_fun hh₁ (hPair hFst (C.comp_fun hh₂ (hPair (C.comp_fun hg₁ hFst) hSnd)))
  · dsimp only
    rw [bitUnpair_bitPair]
    obtain ⟨hy₂, hrel₂⟩ := hcorr₂ (g₁ x) z hz hrel
    exact hcorr₁ x (h₂ (bitPair (g₁ x) z)) hy₂ hrel₂

/-- `[PROVED]` `FP` is closed downward under `PolySearchReduces`. -/
theorem inFP_of_polySearchReduces {S₁ S₂ : TotalSearchProblem}
    (hred : PolySearchReduces S₁ S₂) (hfp : InFP S₂) : InFP S₁ := by
  rcases hred with ⟨g, h, hg, hh, hcorr⟩
  rcases hfp with ⟨f₂, hf₂, hf₂corr⟩
  let C := concretePolyPredClass
  refine ⟨fun x => h (bitPair x (f₂ (g x))), ?_, fun x => ?_⟩
  · have hEq : (fun x => bitPair x (f₂ (g x))) =
        fun x => PolynomialHierarchy.pairBits x (f₂ (g x)) :=
      funext fun x => bitPair_eq x (f₂ (g x))
    exact C.comp_fun hh (hEq ▸ C.pair_fun C.id_fun (C.comp_fun hf₂ hg))
  · obtain ⟨hlen, hrel⟩ := hf₂corr (g x)
    exact hcorr x (f₂ (g x)) hlen hrel

private lemma or_mem_concrete {L₁ L₂ : List Bool → Bool}
    (h₁ : IsPolyTime L₁) (h₂ : IsPolyTime L₂) :
    IsPolyTime (fun x => L₁ x || L₂ x) := by
  let C := concretePolyPredClass
  have h := C.not_mem (C.and_mem (C.not_mem h₁) (C.not_mem h₂))
  have hEq : (fun x => !(PolynomialHierarchy.complLang L₁ x &&
      PolynomialHierarchy.complLang L₂ x)) = (fun x => L₁ x || L₂ x) := by
    funext x; simp only [PolynomialHierarchy.complLang]; cases L₁ x <;> cases L₂ x <;> rfl
  exact hEq ▸ h

private noncomputable def tfnpPrefExt (S : TotalSearchProblem) (u : List Bool) : Bool :=
  letI := Classical.propDecidable
  let x := (PolynomialHierarchy.unpairBits u).1
  let pref := (PolynomialHierarchy.unpairBits u).2
  let B := (Polynomial.C 2 * S.bound).eval x.length
  decide (pref.length ≤ B ∧
    ∃ suf : List Bool, (pref ++ suf).length = B ∧
      (PolynomialHierarchy.decodeZ (pref ++ suf)).length ≤ S.bound.eval x.length ∧
      S.rel (x, PolynomialHierarchy.decodeZ (pref ++ suf)) = true)

private lemma concrete_prefix_ext_mem_NP (S : TotalSearchProblem) (hS : InTFNP S) :
    tfnpPrefExt S ∈ NP := by
  let C := concretePolyPredClass
  let twoP := Polynomial.C 2 * S.bound
  let V : List Bool → Bool := S.rel ∘ PolynomialHierarchy.unpairBits
  have hV : V ∈ C.langs := isPolyTime_prod_to_pairBits hS
  let gU : List Bool → List Bool := fun w => (PolynomialHierarchy.unpairBits w).1
  let gSuf : List Bool → List Bool := fun w => (PolynomialHierarchy.unpairBits w).2
  let gX : List Bool → List Bool := fun w => (PolynomialHierarchy.unpairBits (gU w)).1
  let gPref : List Bool → List Bool := fun w => (PolynomialHierarchy.unpairBits (gU w)).2
  let gBS : List Bool → List Bool := fun w => gPref w ++ gSuf w
  let gZ : List Bool → List Bool := fun w => PolynomialHierarchy.decodeZ (gBS w)
  have hgU : gU ∈ C.funs := C.fst_unpair_fun
  have hgSuf : gSuf ∈ C.funs := C.snd_unpair_fun
  have hgX : gX ∈ C.funs := C.comp_fun C.fst_unpair_fun hgU
  have hgPref : gPref ∈ C.funs := C.comp_fun C.snd_unpair_fun hgU
  have hgBS : gBS ∈ C.funs := C.append_fun hgPref hgSuf
  have hgZ : gZ ∈ C.funs := C.comp_fun C.decodeZ_fun hgBS
  have hLenEq : (fun w => decide ((gBS w).length = twoP.eval (gX w).length)) ∈ C.langs :=
    C.len_eq_poly_mem twoP hgBS hgX
  have hZLen : (fun w => decide ((gZ w).length ≤ S.bound.eval (gX w).length)) ∈ C.langs :=
    C.len_le_poly_mem S.bound hgZ hgX
  have hCheckV : (fun w => V (PolynomialHierarchy.pairBits (gX w) (gZ w))) ∈ C.langs :=
    C.comp_lang hV (C.pair_fun hgX hgZ)
  let inner : List Bool → Bool := fun w =>
    decide ((gBS w).length = twoP.eval (gX w).length) &&
    (decide ((gZ w).length ≤ S.bound.eval (gX w).length) &&
      V (PolynomialHierarchy.pairBits (gX w) (gZ w)))
  have hInner : inner ∈ C.langs := C.and_mem hLenEq (C.and_mem hZLen hCheckV)
  rw [← concreteSigmaP_one_eq_NP]
  refine ⟨twoP, inner, hInner, fun u => ?_⟩
  classical
  simp only [tfnpPrefExt, inner, gU, gSuf, gX, gPref, gBS, gZ, V, twoP, Function.comp_apply,
    PolynomialHierarchy.unpairBits_pairBits, decide_eq_true_eq, Bool.and_eq_true,
    List.length_append]
  constructor
  · rintro ⟨hPrefLe, suf, hLen, hZ, hRel⟩
    have hxLe : (PolynomialHierarchy.unpairBits u).1.length ≤ u.length :=
      PolynomialHierarchy.unpairBits_fst_length_le u
    have hMono : twoP.eval (PolynomialHierarchy.unpairBits u).1.length ≤ twoP.eval u.length :=
      PolynomialHierarchy.poly_eval_mono twoP hxLe
    dsimp only [twoP] at hMono
    exact ⟨suf, by omega, hLen, hZ, hRel⟩
  · rintro ⟨suf, _, hLen, hZ, hRel⟩
    exact ⟨by omega, suf, hLen, hZ, hRel⟩

/-- `[PROVED]` `[CONDITIONAL]` **Search-to-Decision Collapse for `TFNP` (`NP ⊆ P → TFNP ⊆ FP`):**
If every language in `NP` is decidable in polynomial time, then every total NP search problem
has a concrete polynomial-time `FinTM2` solver via adaptive bit-by-bit prefix self-reduction
over `PolynomialHierarchy.encodeZ` / `decodeZ` and `bitLoop`. -/
theorem np_subset_p_implies_tfnp_subset_fp (h : NP ⊆ P) :
    ∀ S : TotalSearchProblem, InTFNP S → InFP S := by
  intro S hS
  let C := concretePolyPredClass
  let twoP := Polynomial.C 2 * S.bound
  let prefExt : DecisionProblem := tfnpPrefExt S
  have hPrefP : prefExt ∈ C.langs := h (concrete_prefix_ext_mem_NP S hS)
  let stepBit : List Bool → Bool := fun w =>
    prefExt (PolynomialHierarchy.pairBits (PolynomialHierarchy.unpairBits w).1
      ((PolynomialHierarchy.unpairBits w).2 ++ [true]))
  have hStep : stepBit ∈ C.langs :=
    C.comp_lang hPrefP
      (C.pair_fun C.fst_unpair_fun (C.append_fun C.snd_unpair_fun (C.const_fun [true])))
  let f : List Bool → List Bool := fun x =>
    PolynomialHierarchy.decodeZ (PolynomialHierarchy.bitLoop stepBit (twoP.eval x.length) x)
  have hfPoly : IsPolyTime f :=
    C.comp_fun C.decodeZ_fun (C.bitLoop_fun twoP hStep C.id_fun)
  refine ⟨f, hfPoly, fun x => ?_⟩
  let B := twoP.eval x.length
  classical
  have hInv : ∀ k : ℕ, k ≤ B →
      prefExt (PolynomialHierarchy.pairBits x (PolynomialHierarchy.bitLoop stepBit k x)) = true := by
    intro k hk
    induction k with
    | zero =>
      obtain ⟨w, hwLen, hwRel⟩ := S.total x
      simp only [prefExt, tfnpPrefExt, PolynomialHierarchy.bitLoop,
        PolynomialHierarchy.unpairBits_pairBits, List.nil_append, List.length_nil, Nat.zero_le,
        true_and, decide_eq_true_eq]
      refine ⟨PolynomialHierarchy.encodeZ (S.bound.eval x.length) w, ?_, ?_, ?_⟩
      · rw [PolynomialHierarchy.encodeZ_length _ _ hwLen]
        simp [Polynomial.eval_mul]
      · simpa [PolynomialHierarchy.decodeZ_encodeZ] using hwLen
      · simpa [PolynomialHierarchy.decodeZ_encodeZ] using hwRel
    | succ k ih =>
      have hkLt : k < B := Nat.lt_of_succ_le hk
      have hPrev := ih (Nat.le_of_lt hkLt)
      let acc := PolynomialHierarchy.bitLoop stepBit k x
      have hAccLen : acc.length = k := PolynomialHierarchy.bitLoop_length stepBit k x
      change prefExt (PolynomialHierarchy.pairBits x
        (acc ++ [stepBit (PolynomialHierarchy.pairBits x acc)])) = true
      have hBit : stepBit (PolynomialHierarchy.pairBits x acc) =
          prefExt (PolynomialHierarchy.pairBits x (acc ++ [true])) := by
        simp [stepBit]
      rw [hBit]
      cases hTrue : prefExt (PolynomialHierarchy.pairBits x (acc ++ [true])) with
      | true => exact hTrue
      | false =>
        simp only [prefExt, tfnpPrefExt, PolynomialHierarchy.unpairBits_pairBits,
          decide_eq_true_eq] at hPrev
        obtain ⟨_, suf, hLen, hZLen, hZRel⟩ := hPrev
        cases suf with
        | nil =>
          simp only [List.append_nil] at hLen
          change acc.length = B at hLen
          omega
        | cons b suf' =>
          have hb : b = false := by
            cases b with
            | false => rfl
            | true =>
              exfalso
              have hContra : prefExt (PolynomialHierarchy.pairBits x (acc ++ [true])) = true := by
                simp only [prefExt, tfnpPrefExt, PolynomialHierarchy.unpairBits_pairBits,
                  decide_eq_true_eq]
                have hAssoc : (acc ++ [true]) ++ suf' = acc ++ true :: suf' := by simp
                have hAcc1 : (acc ++ [true]).length ≤ B := by
                  simp only [List.length_append, List.length_singleton, hAccLen]; omega
                refine ⟨hAcc1, suf', ?_, ?_, ?_⟩
                · rw [hAssoc]; exact hLen
                · rw [hAssoc]; exact hZLen
                · rw [hAssoc]; exact hZRel
              rw [hTrue] at hContra
              exact Bool.false_ne_true hContra
          subst hb
          simp only [prefExt, tfnpPrefExt, PolynomialHierarchy.unpairBits_pairBits,
            decide_eq_true_eq]
          have hAssoc : (acc ++ [false]) ++ suf' = acc ++ false :: suf' := by simp
          have hAcc1 : (acc ++ [false]).length ≤ B := by
            simp only [List.length_append, List.length_singleton, hAccLen]; omega
          refine ⟨hAcc1, suf', ?_, ?_, ?_⟩
          · rw [hAssoc]; exact hLen
          · rw [hAssoc]; exact hZLen
          · rw [hAssoc]; exact hZRel
  have hDone := hInv B le_rfl
  simp only [prefExt, tfnpPrefExt, PolynomialHierarchy.unpairBits_pairBits,
    decide_eq_true_eq] at hDone
  obtain ⟨_, suf, hLen, hZLen, hZRel⟩ := hDone
  have hLoopLen : (PolynomialHierarchy.bitLoop stepBit B x).length = B :=
    PolynomialHierarchy.bitLoop_length stepBit B x
  have hSufNil : suf = [] := by
    change (PolynomialHierarchy.bitLoop stepBit B x ++ suf).length = B at hLen
    rw [List.length_append, hLoopLen] at hLen
    exact List.eq_nil_of_length_eq_zero (by omega)
  subst hSufNil
  simp only [List.append_nil] at hZLen hZRel
  exact ⟨hZLen, hZRel⟩

/-- `[PROVED]` `[CONDITIONAL]` Under `P = NP`, every problem in `TFNP` lies in `FP`. -/
theorem p_eq_np_implies_tfnp_eq_fp (h : P = NP) :
    ∀ S : TotalSearchProblem, InTFNP S → InFP S :=
  np_subset_p_implies_tfnp_subset_fp (by rw [h])

/-- `[PROVED]` `[CONDITIONAL]` Conversely, if `TFNP ⊆ FP`, then `NP ∩ coNP = P`. -/
theorem tfnp_eq_fp_implies_np_inter_conp_eq_p
    (h : ∀ S : TotalSearchProblem, InTFNP S → InFP S) :
    NP ∩ coNP = P := by
  ext L
  constructor
  · rintro ⟨⟨p₁, R₁, hR₁, hSpec₁⟩, ⟨p₂, R₂, hR₂, hSpec₂⟩⟩
    let C := concretePolyPredClass
    let V₁ : List Bool → Bool := R₁ ∘ PolynomialHierarchy.unpairBits
    let V₂ : List Bool → Bool := R₂ ∘ PolynomialHierarchy.unpairBits
    have hV₁ : V₁ ∈ C.langs := isPolyTime_prod_to_pairBits hR₁
    have hV₂ : V₂ ∈ C.langs := isPolyTime_prod_to_pairBits hR₂
    let relRaw : List Bool → Bool := fun z =>
      let x := (PolynomialHierarchy.unpairBits z).1
      let w := (PolynomialHierarchy.unpairBits z).2
      let tag := (PolynomialHierarchy.unpairBits w).1
      let payload := (PolynomialHierarchy.unpairBits w).2
      (decide (tag.length = 1) && decide (payload.length ≤ p₁.eval x.length) &&
        V₁ (PolynomialHierarchy.pairBits x payload)) ||
      (decide (tag.length = 0) && decide (payload.length ≤ p₂.eval x.length) &&
        V₂ (PolynomialHierarchy.pairBits x payload))
    have hRelRaw : relRaw ∈ C.langs := by
      let gX : List Bool → List Bool := fun z => (PolynomialHierarchy.unpairBits z).1
      let gW : List Bool → List Bool := fun z => (PolynomialHierarchy.unpairBits z).2
      let gTag : List Bool → List Bool := fun z => (PolynomialHierarchy.unpairBits (gW z)).1
      let gPay : List Bool → List Bool := fun z => (PolynomialHierarchy.unpairBits (gW z)).2
      have hgX : gX ∈ C.funs := C.fst_unpair_fun
      have hgW : gW ∈ C.funs := C.snd_unpair_fun
      have hgTag : gTag ∈ C.funs := C.comp_fun C.fst_unpair_fun hgW
      have hgPay : gPay ∈ C.funs := C.comp_fun C.snd_unpair_fun hgW
      have hB1 : (fun z => decide ((gTag z).length = 1) &&
          decide ((gPay z).length ≤ p₁.eval (gX z).length) &&
          V₁ (PolynomialHierarchy.pairBits (gX z) (gPay z))) ∈ C.langs := by
        have hTag1 : (fun z => decide ((gTag z).length = 1)) ∈ C.langs := by
          simpa [Polynomial.eval_C] using C.len_eq_poly_mem (Polynomial.C 1) hgTag hgX
        have hPay1 : (fun z => decide ((gPay z).length ≤ p₁.eval (gX z).length)) ∈ C.langs :=
          C.len_le_poly_mem p₁ hgPay hgX
        have hCheck1 : (fun z => V₁ (PolynomialHierarchy.pairBits (gX z) (gPay z))) ∈ C.langs :=
          C.comp_lang hV₁ (C.pair_fun hgX hgPay)
        exact C.and_mem (C.and_mem hTag1 hPay1) hCheck1
      have hB2 : (fun z => decide ((gTag z).length = 0) &&
          decide ((gPay z).length ≤ p₂.eval (gX z).length) &&
          V₂ (PolynomialHierarchy.pairBits (gX z) (gPay z))) ∈ C.langs := by
        have hTag0 : (fun z => decide ((gTag z).length = 0)) ∈ C.langs := by
          simpa [Polynomial.eval_C] using C.len_eq_poly_mem (Polynomial.C 0) hgTag hgX
        have hPay2 : (fun z => decide ((gPay z).length ≤ p₂.eval (gX z).length)) ∈ C.langs :=
          C.len_le_poly_mem p₂ hgPay hgX
        have hCheck2 : (fun z => V₂ (PolynomialHierarchy.pairBits (gX z) (gPay z))) ∈ C.langs :=
          C.comp_lang hV₂ (C.pair_fun hgX hgPay)
        exact C.and_mem (C.and_mem hTag0 hPay2) hCheck2
      exact or_mem_concrete hB1 hB2
    let S : TotalSearchProblem :=
      { rel := fun p => relRaw (PolynomialHierarchy.pairBits p.1 p.2)
        bound := p₁ + p₂ + Polynomial.C 4
        total := fun x => by
          cases hLx : L x with
          | true =>
            obtain ⟨w, hwLen, hwR⟩ := (hSpec₁ x).mp hLx
            refine ⟨PolynomialHierarchy.pairBits [true] w, ?_, ?_⟩
            · simp only [PolynomialHierarchy.pairBits_length, List.length_singleton,
                Polynomial.eval_add, Polynomial.eval_C]
              omega
            · simp [relRaw, V₁, hwLen, hwR]
          | false =>
            have hLc : Lᶜ x = true := by
              change (!(L x)) = true
              simp [hLx]
            obtain ⟨w, hwLen, hwR⟩ := (hSpec₂ x).mp hLc
            refine ⟨PolynomialHierarchy.pairBits [] w, ?_, ?_⟩
            · simp only [PolynomialHierarchy.pairBits_length, List.length_nil,
                Polynomial.eval_add, Polynomial.eval_C]
              omega
            · simp [relRaw, V₂, hwLen, hwR] }
    have hSTFNP : InTFNP S := isPolyTime_pairBits_to_prod hRelRaw
    obtain ⟨f, hfPoly, hfCorr⟩ := h S hSTFNP
    have hDecP : IsPolyTime (fun x : List Bool =>
        decide ((PolynomialHierarchy.unpairBits (f x)).1.length = 1)) := by
      have hMem := C.len_eq_poly_mem (Polynomial.C 1) (C.comp_fun C.fst_unpair_fun hfPoly) C.id_fun
      change IsPolyTime (fun x : List Bool =>
        decide ((PolynomialHierarchy.unpairBits (f x)).1.length =
          (Polynomial.C 1).eval x.length)) at hMem
      simpa [Polynomial.eval_C] using hMem
    have hDecEq : (fun x : List Bool =>
        decide ((PolynomialHierarchy.unpairBits (f x)).1.length = 1)) = L := by
      funext x
      have hRel := (hfCorr x).2
      simp only [S, relRaw, V₁, V₂, Function.comp_apply,
        PolynomialHierarchy.unpairBits_pairBits, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at hRel
      rcases hRel with ⟨⟨hTag1, hPayLen⟩, hR⟩ | ⟨⟨hTag0, hPayLen⟩, hR⟩
      · have hLx : L x = true := (hSpec₁ x).mpr ⟨_, hPayLen, hR⟩
        simp [hTag1, hLx]
      · have hLc : Lᶜ x = true := (hSpec₂ x).mpr ⟨_, hPayLen, hR⟩
        have hLx : L x = false := by
          change (!(L x)) = true at hLc
          cases hVal : L x <;> simp_all
        simp [hTag0, hLx]
    rw [← hDecEq]
    exact hDecP
  · intro hLP
    refine ⟨P_subset_NP_of_tm2 hLP, ?_⟩
    change Lᶜ ∈ NP
    have hLcP : Lᶜ ∈ P := by
      have : Lᶜ ∈ { L' | L'ᶜ ∈ P } := by simpa using hLP
      rwa [coP_eq_P_of_tm2] at this
    exact P_subset_NP_of_tm2 hLcP

/-- `[PROVED]` `NP ⊆ coNP ↔ NP = coNP`, by symmetry of Boolean complementation. -/
theorem np_subset_conp_iff_np_eq_conp : NP ⊆ coNP ↔ NP = coNP := by
  constructor
  · intro hSub
    apply Set.Subset.antisymm hSub
    intro L hL
    have hLc : Lᶜ ∈ NP := hL
    have hLcc : Lᶜᶜ ∈ NP := hSub hLc
    have hEq : Lᶜᶜ = L := compl_compl L
    rwa [hEq] at hLcc
  · intro hEq; rw [hEq]

/-- `[PROVED]` Pulling back `NP` membership along a polynomial-time many-one reduction. -/
theorem mem_NP_of_manyOnePolyReduces {L₁ L₂ : DecisionProblem}
    (hred : ManyOnePolyReduces L₁ L₂) (h₂ : L₂ ∈ NP) : L₁ ∈ NP := by
  rcases hred with ⟨f, hf, hEq⟩
  rcases h₂ with ⟨p, R, hR, hSpec⟩
  let C := concretePolyPredClass
  obtain ⟨pf, hpf⟩ := C.fun_poly_bound hf
  let p' := p.comp pf
  let V : List Bool → Bool := R ∘ PolynomialHierarchy.unpairBits
  have hV : V ∈ C.langs := isPolyTime_prod_to_pairBits hR
  let gX : List Bool → List Bool := fun z => (PolynomialHierarchy.unpairBits z).1
  let gW : List Bool → List Bool := fun z => (PolynomialHierarchy.unpairBits z).2
  let gFX : List Bool → List Bool := fun z => f (gX z)
  have hCheckLen : (fun z => decide ((gW z).length ≤ p.eval (gFX z).length)) ∈ C.langs :=
    C.len_le_poly_mem p C.snd_unpair_fun (C.comp_fun hf C.fst_unpair_fun)
  have hCheckV : (fun z => V (PolynomialHierarchy.pairBits (gFX z) (gW z))) ∈ C.langs :=
    C.comp_lang hV (C.pair_fun (C.comp_fun hf C.fst_unpair_fun) C.snd_unpair_fun)
  let R' : List Bool × List Bool → Bool := fun q =>
    decide (q.2.length ≤ p.eval (f q.1).length) && R (f q.1, q.2)
  have hR' : IsPolyTime R' := by
    have hRaw := C.and_mem hCheckLen hCheckV
    have := isPolyTime_pairBits_to_prod hRaw
    simpa [R', gX, gW, gFX, V] using this
  refine ⟨p', R', hR', fun x => ?_⟩
  rw [hEq x, hSpec (f x)]
  constructor
  · rintro ⟨w, hwLen, hwR⟩
    refine ⟨w, le_trans hwLen ?_, ?_⟩
    · simp only [p', Polynomial.eval_comp]
      exact PolynomialHierarchy.poly_eval_mono p (hpf x)
    · simp [R', hwLen, hwR]
  · rintro ⟨w, _, hw⟩
    simp only [R', Bool.and_eq_true, decide_eq_true_eq] at hw
    exact ⟨w, hw.1, hw.2⟩

/-- `[PROVED]` Core lemma of Megiddo–Papadimitriou (1991): if a decision problem `L` reduces
to a `TFNP` search problem `S` via polynomial-time maps `(g, h)` such that every bounded valid
witness `y` for `S` on `g x` determines `h (x, y) = L x`, then `L ∈ coNP`. -/
theorem mem_coNP_of_tfnp_reduction {L : DecisionProblem} {S : TotalSearchProblem}
    (hS : InTFNP S)
    {g : List Bool → List Bool} {h : List Bool × List Bool → Bool}
    (hg : IsPolyTime g) (hh : IsPolyTime h)
    (hcorr : ∀ x y : List Bool,
      y.length ≤ S.bound.eval (g x).length →
      S.rel (g x, y) = true →
      h (x, y) = L x) :
    L ∈ coNP := by
  let C := concretePolyPredClass
  obtain ⟨pg, hpg⟩ := C.fun_poly_bound hg
  let p' := S.bound.comp pg
  let V : List Bool → Bool := S.rel ∘ PolynomialHierarchy.unpairBits
  let H : List Bool → Bool := h ∘ PolynomialHierarchy.unpairBits
  have hV : V ∈ C.langs := isPolyTime_prod_to_pairBits hS
  have hH : H ∈ C.langs := isPolyTime_prod_to_pairBits hh
  let gX : List Bool → List Bool := fun z => (PolynomialHierarchy.unpairBits z).1
  let gY : List Bool → List Bool := fun z => (PolynomialHierarchy.unpairBits z).2
  let gGX : List Bool → List Bool := fun z => g (gX z)
  have hLen : (fun z => decide ((gY z).length ≤ S.bound.eval (gGX z).length)) ∈ C.langs :=
    C.len_le_poly_mem S.bound C.snd_unpair_fun (C.comp_fun hg C.fst_unpair_fun)
  have hRelCheck : (fun z => V (PolynomialHierarchy.pairBits (gGX z) (gY z))) ∈ C.langs :=
    C.comp_lang hV (C.pair_fun (C.comp_fun hg C.fst_unpair_fun) C.snd_unpair_fun)
  have hNotH : (fun z => !(H (PolynomialHierarchy.pairBits (gX z) (gY z)))) ∈ C.langs :=
    C.not_mem (C.comp_lang hH (C.pair_fun C.fst_unpair_fun C.snd_unpair_fun))
  let R' : List Bool × List Bool → Bool := fun q =>
    decide (q.2.length ≤ S.bound.eval (g q.1).length) && S.rel (g q.1, q.2) && !(h (q.1, q.2))
  have hR' : IsPolyTime R' := by
    have hRaw := C.and_mem (C.and_mem hLen hRelCheck) hNotH
    have := isPolyTime_pairBits_to_prod hRaw
    simpa [R', gX, gY, gGX, V, H] using this
  change Lᶜ ∈ NP
  refine ⟨p', R', hR', fun x => ?_⟩
  have hCompl : Lᶜ x = true ↔ L x = false := by
    change (!(L x)) = true ↔ L x = false
    cases L x <;> simp
  rw [hCompl]
  constructor
  · intro hLx
    obtain ⟨y, hyLen, hyRel⟩ := S.total (g x)
    refine ⟨y, le_trans hyLen ?_, ?_⟩
    · simp only [p', Polynomial.eval_comp]
      exact PolynomialHierarchy.poly_eval_mono S.bound (hpg x)
    · have hxy := hcorr x y hyLen hyRel
      simp [R', hyLen, hyRel, hxy, hLx]
  · rintro ⟨y, _, hy⟩
    simp only [R', Bool.and_eq_true, decide_eq_true_eq] at hy
    have hxy := hcorr x y hy.1.1 hy.1.2
    have hFalse : h (x, y) = false := by
      cases hhx : h (x, y) <;> simp_all
    rw [← hxy, hFalse]

/-- `[PROVED]` `[CONDITIONAL]` **Megiddo–Papadimitriou Theorem (1991):**
If a `TFNP` search problem `S` solves an NP-complete decision problem `L` via polynomial-time
instance and answer maps `(g, h)` such that every valid bounded witness `y` for `S` on `g x`
determines `h (x, y) = L x`, then `NP = coNP`. -/
theorem np_eq_conp_of_tfnp_np_hard {S : TotalSearchProblem} {L : DecisionProblem}
    (hS : InTFNP S) (hComp : IsNPComplete L)
    {g : List Bool → List Bool} {h : List Bool × List Bool → Bool}
    (hg : IsPolyTime g) (hh : IsPolyTime h)
    (hcorr : ∀ x y : List Bool,
      y.length ≤ S.bound.eval (g x).length →
      S.rel (g x, y) = true →
      h (x, y) = L x) :
    NP = coNP := by
  have hLcoNP : Lᶜ ∈ NP := mem_coNP_of_tfnp_reduction hS hg hh hcorr
  rw [← np_subset_conp_iff_np_eq_conp]
  intro L' hL'
  obtain ⟨f, hf, hEq⟩ := hComp.2 L' hL'
  have hComplRed : ManyOnePolyReduces L'ᶜ Lᶜ :=
    ⟨f, hf, fun x => by
      change (!(L' x)) = (!(L (f x)))
      rw [hEq x]⟩
  exact mem_NP_of_manyOnePolyReduces hComplRed hLcoNP

end CoreTFNP

/-! ## Section 2: Canonical Syntactic Classes & Totality Theorems -/

section SyntacticClasses

/-- An `EndOfTheLine` (`PPAD`) / `SinkOfTheLine` (`PPADS`) instance on a finite vertex set `V`:
every vertex has in-degree at most `1` and out-degree at most `1` (induced by matching
`succ u = v ∧ pred v = u` with `u ≠ v`), and `source` has out-degree `1` and in-degree `0`. -/
structure EOLInstance (V : Type) where
  succ : V → V
  pred : V → V
  source : V
  succ_source_ne : succ source ≠ source
  pred_succ_source : pred (succ source) = source
  source_no_pred : pred source = source ∨ succ (pred source) ≠ source

/-- Directed edge predicate of an `EOLInstance`: `u → v` iff `u ≠ v`, `succ u = v`, and
`pred v = u`. -/
def EOLInstance.hasEdge {V : Type} (I : EOLInstance V) (u v : V) : Prop :=
  u ≠ v ∧ I.succ u = v ∧ I.pred v = u

instance instDecidableHasEdge {V : Type} [DecidableEq V] (I : EOLInstance V) (u v : V) :
    Decidable (I.hasEdge u v) := by
  unfold EOLInstance.hasEdge; infer_instance

/-- A vertex `v` is a source in `I` if it has an outgoing edge and no incoming edge. -/
def EOLInstance.IsSource {V : Type} (I : EOLInstance V) (v : V) : Prop :=
  (∃ w : V, I.hasEdge v w) ∧ (∀ u : V, ¬ I.hasEdge u v)

/-- A vertex `v` is a sink in `I` if it has an incoming edge and no outgoing edge. -/
def EOLInstance.IsSink {V : Type} (I : EOLInstance V) (v : V) : Prop :=
  (∃ u : V, I.hasEdge u v) ∧ (∀ w : V, ¬ I.hasEdge v w)

lemma EOLInstance.hasEdge_succ_iff {V : Type} (I : EOLInstance V) (u : V) :
    (∃ w : V, I.hasEdge u w) ↔ I.hasEdge u (I.succ u) :=
  ⟨fun ⟨_, hw⟩ => ⟨by rw [hw.2.1]; exact hw.1, rfl, by rw [hw.2.1]; exact hw.2.2⟩,
    fun h => ⟨I.succ u, h⟩⟩

lemma EOLInstance.hasEdge_pred_iff {V : Type} (I : EOLInstance V) (v : V) :
    (∃ u : V, I.hasEdge u v) ↔ I.hasEdge (I.pred v) v :=
  ⟨fun ⟨_, hu⟩ => ⟨by rw [hu.2.2]; exact hu.1, by rw [hu.2.2]; exact hu.2.1, rfl⟩,
    fun h => ⟨I.pred v, h⟩⟩

lemma EOLInstance.source_isSource {V : Type} (I : EOLInstance V) : I.IsSource I.source := by
  refine ⟨⟨I.succ I.source, I.succ_source_ne.symm, rfl, I.pred_succ_source⟩, fun u hu => ?_⟩
  rcases I.source_no_pred with hp | hs
  · exact hu.1 (by rw [← hu.2.2, hp])
  · exact hs (by rw [hu.2.2, hu.2.1])

/-- Valid solution for `EndOfTheLine` (`PPAD`): any source or sink other than `I.source`. -/
def IsEOLSolution {V : Type} (I : EOLInstance V) (v : V) : Prop :=
  v ≠ I.source ∧ (I.IsSource v ∨ I.IsSink v)

/-- Valid solution for `SinkOfTheLine` (`PPADS`): any sink of `I`. -/
def IsEOLSSolution {V : Type} (I : EOLInstance V) (v : V) : Prop :=
  I.IsSink v

/-- `[PROVED]` In any finite `EOLInstance`, the number of sources equals the number of sinks. -/
theorem eol_card_sources_eq_card_sinks {V : Type} [Fintype V] [DecidableEq V]
    (I : EOLInstance V) :
    letI := Classical.decPred I.IsSource
    letI := Classical.decPred I.IsSink
    (Finset.univ.filter I.IsSource).card = (Finset.univ.filter I.IsSink).card := by
  classical
  let outD (v : V) : ℤ := if ∃ w : V, I.hasEdge v w then 1 else 0
  let inD (v : V) : ℤ := if ∃ u : V, I.hasEdge u v then 1 else 0
  let E : Finset (V × V) := Finset.univ.filter fun p => I.hasEdge p.1 p.2
  have hSumOut : ∑ v : V, (if ∃ w : V, I.hasEdge v w then (1 : ℕ) else 0) = E.card := by
    rw [← Finset.card_filter]
    refine Finset.card_bij (fun v _ => (v, I.succ v)) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (I.hasEdge_succ_iff v).mp hv
    · intro v₁ _ v₂ _ hEq
      exact congrArg Prod.fst hEq
    · intro p hp
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨p.1, by simp; exact ⟨p.2, hp⟩, ?_⟩
      exact Prod.ext rfl hp.2.1
  have hSumIn : ∑ v : V, (if ∃ u : V, I.hasEdge u v then (1 : ℕ) else 0) = E.card := by
    rw [← Finset.card_filter]
    refine Finset.card_bij (fun v _ => (I.pred v, v)) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (I.hasEdge_pred_iff v).mp hv
    · intro v₁ _ v₂ _ hEq
      exact congrArg Prod.snd hEq
    · intro p hp
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨p.2, by simp; exact ⟨p.1, hp⟩, ?_⟩
      exact Prod.ext hp.2.2 rfl
  have hDiff : ∑ v : V, (outD v - inD v) = 0 := by
    rw [Finset.sum_sub_distrib]
    have ho : ∑ v : V, outD v = (E.card : ℤ) := by
      rw [← hSumOut, Nat.cast_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp only [outD]; split_ifs <;> simp
    have hi : ∑ v : V, inD v = (E.card : ℤ) := by
      rw [← hSumIn, Nat.cast_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp only [inD]; split_ifs <;> simp
    rw [ho, hi, sub_self]
  have hDiffEq : ∑ v : V, (outD v - inD v) =
      ((Finset.univ.filter I.IsSource).card : ℤ) -
      ((Finset.univ.filter I.IsSink).card : ℤ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : V => I.IsSource v)]
    have hSrcSum : ∑ v ∈ Finset.univ.filter I.IsSource, (outD v - inD v) =
        ((Finset.univ.filter I.IsSource).card : ℤ) := by
      trans ∑ _v ∈ Finset.univ.filter I.IsSource, (1 : ℤ)
      · refine Finset.sum_congr rfl fun v hv => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, EOLInstance.IsSource] at hv
        have h1 : ∃ w, I.hasEdge v w := hv.1
        have h2 : ¬ ∃ u, I.hasEdge u v := fun ⟨u, hu⟩ => hv.2 u hu
        simp [outD, inD, h1, h2]
      · simp
    rw [hSrcSum]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun v => ¬ I.IsSource v)
      (fun v : V => I.IsSink v)]
    have hFiltSink : (Finset.univ.filter fun v => ¬ I.IsSource v).filter I.IsSink =
        Finset.univ.filter I.IsSink := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hsink hsrc
      obtain ⟨w, hw⟩ := hsrc.1
      exact hsink.2 w hw
    have hSinkSum : ∑ v ∈ Finset.univ.filter I.IsSink, (outD v - inD v) =
        -((Finset.univ.filter I.IsSink).card : ℤ) := by
      trans ∑ _v ∈ Finset.univ.filter I.IsSink, (-1 : ℤ)
      · refine Finset.sum_congr rfl fun v hv => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, EOLInstance.IsSink] at hv
        have h1 : ¬ ∃ w, I.hasEdge v w := fun ⟨w, hw⟩ => hv.2 w hw
        have h2 : ∃ u, I.hasEdge u v := hv.1
        simp [outD, inD, h1, h2]
      · simp
    have hRestZero : ∑ v ∈ (Finset.univ.filter fun v => ¬ I.IsSource v).filter
        (fun v => ¬ I.IsSink v), (outD v - inD v) = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      dsimp only [outD, inD]
      by_cases ho : ∃ w, I.hasEdge v w <;> by_cases hi : ∃ u, I.hasEdge u v
      · simp [ho, hi]
      · exfalso
        exact hv.1 ⟨ho, fun u hu => hi ⟨u, hu⟩⟩
      · exfalso
        exact hv.2 ⟨hi, fun w hw => ho ⟨w, hw⟩⟩
      · simp [ho, hi]
    rw [hFiltSink, hSinkSum, hRestZero]
    ring
  rw [hDiffEq] at hDiff
  omega

/-- `[PROVED]` **Totality of `SinkOfTheLine` (`PPADS`):** every finite `EOLInstance` has a sink. -/
theorem eol_sink_total {V : Type} [Fintype V] [DecidableEq V] (I : EOLInstance V) :
    ∃ v : V, IsEOLSSolution I v := by
  classical
  have hEq := eol_card_sources_eq_card_sinks I
  have hPos : 0 < (Finset.univ.filter I.IsSource).card :=
    Finset.card_pos.mpr ⟨I.source, Finset.mem_filter.mpr ⟨Finset.mem_univ _, I.source_isSource⟩⟩
  rw [hEq] at hPos
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hPos
  exact ⟨v, (Finset.mem_filter.mp hv).2⟩

/-- `[PROVED]` **Totality of `EndOfTheLine` (`PPAD`):** every finite `EOLInstance` has an
end-of-line (in fact a sink) distinct from `I.source`. -/
theorem eol_total {V : Type} [Fintype V] [DecidableEq V] (I : EOLInstance V) :
    ∃ v : V, IsEOLSolution I v := by
  obtain ⟨v, hv⟩ := eol_sink_total I
  refine ⟨v, ?_, Or.inr hv⟩
  intro hEq
  subst hEq
  obtain ⟨u, hu⟩ := hv.1
  exact I.source_isSource.2 u hu

/-- `[PROVED]` **Handshaking Parity Lemma:** every finite simple graph with an odd-degree vertex
`s` has a second distinct odd-degree vertex `v ≠ s`. -/
theorem exists_other_odd_degree {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {s : V} (hs : Odd (G.degree s)) :
    ∃ v : V, v ≠ s ∧ Odd (G.degree v) := by
  by_contra h
  push Not at h
  have hSumEven : Even (∑ v : V, G.degree v) := by
    rw [G.sum_degrees_eq_twice_card_edges]
    exact ⟨G.edgeFinset.card, by ring⟩
  have hSplit : ∑ v : V, G.degree v =
      G.degree s + ∑ v ∈ Finset.univ.erase s, G.degree v :=
    (Finset.add_sum_erase Finset.univ (fun v => G.degree v) (Finset.mem_univ s)).symm
  have hRestEven : Even (∑ v ∈ Finset.univ.erase s, G.degree v) := by
    refine Finset.sum_induction (fun v => G.degree v) Even
      (fun _ _ ha hb => ha.add hb) ⟨0, rfl⟩ ?_
    intro v hv
    have hne : v ≠ s := (Finset.mem_erase.mp hv).1
    exact Nat.not_odd_iff_even.mp (h v hne)
  rw [hSplit] at hSumEven
  have hOdd : Odd (G.degree s + ∑ v ∈ Finset.univ.erase s, G.degree v) :=
    hs.add_even hRestEven
  exact (Nat.not_odd_iff_even.mpr hSumEven) hOdd

/-- Instance-independent vertex degree of `v` in a finite simple graph `G`. -/
noncomputable def graphDeg {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  letI := Classical.decRel G.Adj
  (Finset.univ.filter fun w : V => G.Adj v w).card

/-- `[PROVED]` `graphDeg` agrees with Mathlib's `SimpleGraph.degree` for any decidability
instance. -/
theorem graphDeg_eq_degree {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : graphDeg G v = G.degree v := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  unfold graphDeg
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborFinset]

/-- A `Leaf` (`PPA`) instance: a finite simple graph of maximum degree `≤ 2` with a distinguished
degree-`1` vertex `start`. -/
structure LeafInstance (V : Type) [Fintype V] where
  G : SimpleGraph V
  deg_le_two : ∀ v : V, graphDeg G v ≤ 2
  start : V
  start_deg_one : graphDeg G start = 1

/-- Valid solution for `Leaf` (`PPA`): any degree-`1` vertex distinct from `I.start`. -/
def IsLeafSolution {V : Type} [Fintype V] (I : LeafInstance V) (v : V) : Prop :=
  v ≠ I.start ∧ graphDeg I.G v = 1

/-- `[PROVED]` **Totality of `Leaf` (`PPA`):** every finite `LeafInstance` has a second leaf
distinct from `I.start`, via the Handshaking Lemma. -/
theorem leaf_total {V : Type} [Fintype V] [DecidableEq V] (I : LeafInstance V) :
    ∃ v : V, IsLeafSolution I v := by
  classical
  have hsOdd : Odd (I.G.degree I.start) := by
    rw [← graphDeg_eq_degree, I.start_deg_one]
    exact odd_one
  obtain ⟨v, hne, hvOdd⟩ := exists_other_odd_degree I.G hsOdd
  have hle : I.G.degree v ≤ 2 := by
    rw [← graphDeg_eq_degree]; exact I.deg_le_two v
  have hvEq : I.G.degree v = 1 := by
    rcases hvOdd with ⟨k, hk⟩
    omega
  exact ⟨v, hne, by rw [graphDeg_eq_degree]; exact hvEq⟩

/-- A `Pigeon` (`PPP`) instance: a function `f : Fin (n + 1) → Fin (n + 1)`. -/
structure PigeonInstance (n : ℕ) where
  f : Fin (n + 1) → Fin (n + 1)

/-- Valid solution for `Pigeon` (`PPP`): either a preimage of `0` or a distinct collision pair. -/
def IsPigeonSolution {n : ℕ} (I : PigeonInstance n) (p : Fin (n + 1) × Fin (n + 1)) : Prop :=
  I.f p.1 = ⟨0, Nat.succ_pos n⟩ ∨ (p.1 ≠ p.2 ∧ I.f p.1 = I.f p.2)

/-- `[PROVED]` **Totality of `Pigeon` (`PPP`):** every `f : Fin (n + 1) → Fin (n + 1)` either
hits `0` or has a collision `x ≠ y` with `f x = f y`. -/
theorem pigeon_total {n : ℕ} (I : PigeonInstance n) :
    ∃ p : Fin (n + 1) × Fin (n + 1), IsPigeonSolution I p := by
  let zero : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
  by_cases h0 : ∃ x : Fin (n + 1), I.f x = zero
  · obtain ⟨x, hx⟩ := h0
    exact ⟨(x, x), Or.inl hx⟩
  · push Not at h0
    have hMaps : ∀ x ∈ (Finset.univ : Finset (Fin (n + 1))), I.f x ∈ Finset.univ.erase zero := by
      intro x _
      exact Finset.mem_erase.mpr ⟨h0 x, Finset.mem_univ _⟩
    have hCard : (Finset.univ.erase zero).card < (Finset.univ : Finset (Fin (n + 1))).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ zero), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨x, _, y, _, hne, hEq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hCard hMaps
    exact ⟨(x, y), Or.inr ⟨hne, hEq⟩⟩

/-- A `PLS` (Polynomial Local Search) maximization instance on a state space `S`:
a distinguished initial state `init`, an integer objective `val`, and an improving step map
`improve` that strictly increases `val` whenever it moves. -/
structure PLSInstance (S : Type) where
  init : S
  val : S → ℤ
  improve : S → S
  improve_strict : ∀ s : S, improve s = s ∨ val s < val (improve s)

/-- Valid solution for `PLS`: a fixed point (local optimum) of `improve`. -/
def IsPLSSolution {S : Type} (I : PLSInstance S) (s : S) : Prop :=
  I.improve s = s

/-- `[PROVED]` **Totality of `PLS`:** every finite `PLSInstance` has a local optimum. -/
theorem pls_total {S : Type} [Fintype S] (I : PLSInstance S) :
    ∃ s : S, IsPLSSolution I s := by
  have hne : (Finset.univ : Finset S).Nonempty := ⟨I.init, Finset.mem_univ _⟩
  obtain ⟨s, _, hmax⟩ := Finset.exists_max_image Finset.univ I.val hne
  refine ⟨s, ?_⟩
  rcases I.improve_strict s with hfix | hlt
  · exact hfix
  · exfalso
    exact not_lt_of_ge (hmax (I.improve s) (Finset.mem_univ _)) hlt

/-- An `EOPL` (End of Potential Line) instance (Fearnley–Goldberg–Hollender–Savani 2020):
an `EOLInstance` equipped with a natural-number potential `pot : V → ℕ` strictly increasing
along every directed edge. -/
structure EOPLInstance (V : Type) extends EOLInstance V where
  pot : V → ℕ
  pot_strict_inc : ∀ u v : V, toEOLInstance.hasEdge u v → pot u < pot v

/-- Valid solution for `EOPL`: any end-of-line distinct from `source`. -/
def IsEOPLSolution {V : Type} (I : EOPLInstance V) (v : V) : Prop :=
  IsEOLSolution I.toEOLInstance v

/-- `[PROVED]` Every finite `EOPLInstance` has a sink. -/
theorem eopl_sink_total {V : Type} [Fintype V] [DecidableEq V] (I : EOPLInstance V) :
    ∃ v : V, IsEOLSSolution I.toEOLInstance v :=
  eol_sink_total I.toEOLInstance

/-- `[PROVED]` **Totality of `EOPL`:** every finite `EOPLInstance` has a solution. -/
theorem eopl_total {V : Type} [Fintype V] [DecidableEq V] (I : EOPLInstance V) :
    ∃ v : V, IsEOPLSolution I v :=
  eol_total I.toEOLInstance

end SyntacticClasses

/-! ## Section 3: Inclusion Web (`PPAD`, `PPADS`, `PPA`, `PPP`, `PLS`, `EOPL`) -/

section InclusionWeb

/-- Unified interface for finite total search problems on structured instances. -/
structure FiniteSearchProblem where
  Inst : Type
  Sol : Type
  isValid : Inst → Sol → Prop

/-- Many-one reduction between finite search problems (`P` reduces to `Q`). -/
def FiniteReduces (P Q : FiniteSearchProblem) : Prop :=
  ∃ (toInst : P.Inst → Q.Inst) (fromSol : P.Inst → Q.Sol → P.Sol),
    ∀ x : P.Inst, ∀ y : Q.Sol, Q.isValid (toInst x) y → P.isValid x (fromSol x y)

/-- `[PROVED]` `FiniteReduces` is transitive. -/
theorem FiniteReduces.trans {P Q R : FiniteSearchProblem}
    (h₁ : FiniteReduces P Q) (h₂ : FiniteReduces Q R) :
    FiniteReduces P R := by
  rcases h₁ with ⟨f₁, g₁, hc₁⟩
  rcases h₂ with ⟨f₂, g₂, hc₂⟩
  exact ⟨f₂ ∘ f₁, fun x z => g₁ x (g₂ (f₁ x) z),
    fun x z hz => hc₁ x (g₂ (f₁ x) z) (hc₂ (f₁ x) z hz)⟩

/-- `[PROVED]` Totality pulls back along `FiniteReduces`. -/
theorem FiniteReduces.total {P Q : FiniteSearchProblem}
    (h : FiniteReduces P Q) (hQ : ∀ y : Q.Inst, ∃ s : Q.Sol, Q.isValid y s) :
    ∀ x : P.Inst, ∃ s : P.Sol, P.isValid x s := by
  rcases h with ⟨f, g, hc⟩
  intro x
  obtain ⟨s, hs⟩ := hQ (f x)
  exact ⟨g x s, hc x s hs⟩

/-- `EndOfTheLine` (`PPAD`) on a finite vertex type `V`. -/
def eolProblem (V : Type) : FiniteSearchProblem :=
  ⟨EOLInstance V, V, IsEOLSolution⟩

/-- `SinkOfTheLine` (`PPADS`) on a finite vertex type `V`. -/
def eolsProblem (V : Type) : FiniteSearchProblem :=
  ⟨EOLInstance V, V, IsEOLSSolution⟩

/-- `Leaf` (`PPA`) on a finite vertex type `V`. -/
def leafProblem (V : Type) [Fintype V] : FiniteSearchProblem :=
  ⟨LeafInstance V, V, IsLeafSolution⟩

/-- `Pigeon` (`PPP`) on `Fin (n + 1)`. -/
def pigeonProblem (n : ℕ) : FiniteSearchProblem :=
  ⟨PigeonInstance n, Fin (n + 1) × Fin (n + 1), IsPigeonSolution⟩

/-- `PLS` on a finite state type `S`. -/
def plsProblem (S : Type) : FiniteSearchProblem :=
  ⟨PLSInstance S, S, IsPLSSolution⟩

/-- `EOPL` on a finite vertex type `V`. -/
def eoplProblem (V : Type) : FiniteSearchProblem :=
  ⟨EOPLInstance V, V, IsEOPLSolution⟩

/-- `[PROVED]` **`PPAD ⊆ PPADS`:** every sink of an `EOLInstance` is an end-of-line distinct
from `I.source`. -/
theorem ppad_reduces_to_ppads (V : Type) :
    FiniteReduces (eolProblem V) (eolsProblem V) := by
  refine ⟨id, fun _ v => v, fun I v hv => ?_⟩
  refine ⟨?_, Or.inr hv⟩
  intro hEq
  subst hEq
  obtain ⟨u, hu⟩ := hv.1
  exact I.source_isSource.2 u hu

/-- Bipartite double-cover graph on `V × Bool` implementing Papadimitriou's (1994) reduction
`PPAD ⊆ PPA`. Every non-isolated vertex `v` carries an internal edge `(v, false) — (v, true)`,
and every directed edge `u → v` yields `(u, true) — (v, false)`. Directed 2-cycles remain
degree-2 everywhere, avoiding spurious leaves. -/
def eolToLeafGraph {V : Type} (I : EOLInstance V) : SimpleGraph (V × Bool) where
  Adj p q :=
    (p.1 = q.1 ∧ p.2 ≠ q.2 ∧
      ((∃ w : V, I.hasEdge p.1 w) ∨ (∃ u : V, I.hasEdge u p.1))) ∨
    (p.2 = true ∧ q.2 = false ∧ I.hasEdge p.1 q.1) ∨
    (p.2 = false ∧ q.2 = true ∧ I.hasEdge q.1 p.1)
  symm := ⟨fun p q h => by
    rcases h with ⟨h1, h2, hact⟩ | ⟨h1, h2, he⟩ | ⟨h1, h2, he⟩
    · exact Or.inl ⟨h1.symm, h2.symm, h1 ▸ hact⟩
    · exact Or.inr (Or.inr ⟨h2, h1, he⟩)
    · exact Or.inr (Or.inl ⟨h2, h1, he⟩)⟩
  loopless := ⟨fun p h => by
    rcases h with ⟨_, hne, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · exact hne rfl
    · simp_all
    · simp_all⟩

private lemma eolToLeafGraph_deg_true {V : Type} [Fintype V] [DecidableEq V]
    (I : EOLInstance V) (v : V) :
    letI := Classical.propDecidable
    graphDeg (eolToLeafGraph I) (v, true) =
      (if (∃ w, I.hasEdge v w) ∨ (∃ u, I.hasEdge u v) then 1 else 0) +
      (if ∃ w, I.hasEdge v w then 1 else 0) := by
  classical
  let s1 : Finset (V × Bool) :=
    if (∃ w, I.hasEdge v w) ∨ (∃ u, I.hasEdge u v) then {(v, false)} else ∅
  let s2 : Finset (V × Bool) :=
    if ∃ w, I.hasEdge v w then {(I.succ v, false)} else ∅
  have hFilt : (Finset.univ.filter fun q : V × Bool => (eolToLeafGraph I).Adj (v, true) q) =
      s1 ∪ s2 := by
    ext ⟨w, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    cases b with
    | true =>
      constructor
      · rintro (⟨_, hne, _⟩ | ⟨_, hf, _⟩ | ⟨hf, _, _⟩)
        · exact absurd rfl hne
        · exact absurd hf (by simp)
        · exact absurd hf (by simp)
      · rintro (h | h) <;> (dsimp only [s1, s2] at h; split_ifs at h <;> simp at h)
    | false =>
      constructor
      · rintro (⟨heq, _, hact⟩ | ⟨_, _, he⟩ | ⟨hf, _, _⟩)
        · left
          dsimp only [s1]
          rw [if_pos hact]
          exact Finset.mem_singleton.mpr (Prod.ext heq.symm rfl)
        · right
          dsimp only [s2]
          have hex : ∃ w', I.hasEdge v w' := ⟨w, he⟩
          rw [if_pos hex]
          exact Finset.mem_singleton.mpr (Prod.ext he.2.1.symm rfl)
        · exact absurd hf (by simp)
      · rintro (h | h)
        · dsimp only [s1] at h
          split_ifs at h with hact
          · have hEq := Finset.mem_singleton.mp h
            exact Or.inl ⟨(congrArg Prod.fst hEq).symm, by simp, hact⟩
          · simp at h
        · dsimp only [s2] at h
          split_ifs at h with hex
          · have hEq := Finset.mem_singleton.mp h
            have hw : w = I.succ v := congrArg Prod.fst hEq
            subst hw
            exact Or.inr (Or.inl ⟨rfl, rfl, (I.hasEdge_succ_iff v).mp hex⟩)
          · simp at h
  have hDisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    dsimp only [s1, s2] at h1 h2
    split_ifs at h1 h2 with hact hex
    · rw [Finset.mem_singleton.mp h1] at h2
      exact ((I.hasEdge_succ_iff v).mp hex).1 (congrArg Prod.fst (Finset.mem_singleton.mp h2))
    · simp at h2
    · simp at h1
    · simp at h1
  have hCard : (Finset.univ.filter fun q : V × Bool => (eolToLeafGraph I).Adj (v, true) q).card =
      (if (∃ w, I.hasEdge v w) ∨ (∃ u, I.hasEdge u v) then 1 else 0) +
      (if ∃ w, I.hasEdge v w then 1 else 0) := by
    rw [hFilt, Finset.card_union_of_disjoint hDisj]
    have hs1 : s1.card = if (∃ w, I.hasEdge v w) ∨ (∃ u, I.hasEdge u v) then 1 else 0 := by
      dsimp only [s1]; split_ifs <;> simp
    have hs2 : s2.card = if ∃ w, I.hasEdge v w then 1 else 0 := by
      dsimp only [s2]; split_ifs <;> simp
    rw [hs1, hs2]
  unfold graphDeg
  refine (congrArg Finset.card (by congr 1)).trans (hCard.trans ?_)
  by_cases h1 : (∃ w, I.hasEdge v w) ∨ (∃ u, I.hasEdge u v)
  · rw [if_pos h1, if_pos h1]
    by_cases h2 : ∃ w, I.hasEdge v w
    · rw [if_pos h2, if_pos h2]
    · rw [if_neg h2, if_neg h2]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : ∃ w, I.hasEdge v w
    · rw [if_pos h2, if_pos h2]
    · rw [if_neg h2, if_neg h2]

private lemma eolToLeafGraph_deg_false {V : Type} [Fintype V] [DecidableEq V]
    (I : EOLInstance V) (v : V) :
    letI := Classical.propDecidable
    graphDeg (eolToLeafGraph I) (v, false) =
      (if (∃ w, I.hasEdge v w) ∨ (∃ u, I.hasEdge u v) then 1 else 0) +
      (if ∃ u, I.hasEdge u v then 1 else 0) := by
  classical
  let s1 : Finset (V × Bool) :=
    if (∃ w, I.hasEdge v w) ∨ (∃ u, I.hasEdge u v) then {(v, true)} else ∅
  let s2 : Finset (V × Bool) :=
    if ∃ u, I.hasEdge u v then {(I.pred v, true)} else ∅
  have hFilt : (Finset.univ.filter fun q : V × Bool => (eolToLeafGraph I).Adj (v, false) q) =
      s1 ∪ s2 := by
    ext ⟨w, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    cases b with
    | false =>
      constructor
      · rintro (⟨_, hne, _⟩ | ⟨hf, _, _⟩ | ⟨_, hf, _⟩)
        · exact absurd rfl hne
        · exact absurd hf (by simp)
        · exact absurd hf (by simp)
      · rintro (h | h) <;> (dsimp only [s1, s2] at h; split_ifs at h <;> simp at h)
    | true =>
      constructor
      · rintro (⟨heq, _, hact⟩ | ⟨hf, _, _⟩ | ⟨_, _, he⟩)
        · left
          dsimp only [s1]
          rw [if_pos hact]
          exact Finset.mem_singleton.mpr (Prod.ext heq.symm rfl)
        · exact absurd hf (by simp)
        · right
          dsimp only [s2]
          have hex : ∃ u', I.hasEdge u' v := ⟨w, he⟩
          rw [if_pos hex]
          exact Finset.mem_singleton.mpr (Prod.ext he.2.2.symm rfl)
      · rintro (h | h)
        · dsimp only [s1] at h
          split_ifs at h with hact
          · have hEq := Finset.mem_singleton.mp h
            exact Or.inl ⟨(congrArg Prod.fst hEq).symm, by simp, hact⟩
          · simp at h
        · dsimp only [s2] at h
          split_ifs at h with hex
          · have hEq := Finset.mem_singleton.mp h
            have hw : w = I.pred v := congrArg Prod.fst hEq
            subst hw
            exact Or.inr (Or.inr ⟨rfl, rfl, (I.hasEdge_pred_iff v).mp hex⟩)
          · simp at h
  have hDisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    dsimp only [s1, s2] at h1 h2
    split_ifs at h1 h2 with hact hex
    · rw [Finset.mem_singleton.mp h1] at h2
      exact ((I.hasEdge_pred_iff v).mp hex).1 (congrArg Prod.fst (Finset.mem_singleton.mp h2)).symm
    · simp at h2
    · simp at h1
    · simp at h1
  have hCard : (Finset.univ.filter fun q : V × Bool => (eolToLeafGraph I).Adj (v, false) q).card =
      (if (∃ w, I.hasEdge v w) ∨ (∃ u, I.hasEdge u v) then 1 else 0) +
      (if ∃ u, I.hasEdge u v then 1 else 0) := by
    rw [hFilt, Finset.card_union_of_disjoint hDisj]
    have hs1 : s1.card = if (∃ w, I.hasEdge v w) ∨ (∃ u, I.hasEdge u v) then 1 else 0 := by
      dsimp only [s1]; split_ifs <;> simp
    have hs2 : s2.card = if ∃ u, I.hasEdge u v then 1 else 0 := by
      dsimp only [s2]; split_ifs <;> simp
    rw [hs1, hs2]
  unfold graphDeg
  refine (congrArg Finset.card (by congr 1)).trans (hCard.trans ?_)
  by_cases h1 : (∃ w, I.hasEdge v w) ∨ (∃ u, I.hasEdge u v)
  · rw [if_pos h1, if_pos h1]
    by_cases h2 : ∃ u, I.hasEdge u v
    · rw [if_pos h2, if_pos h2]
    · rw [if_neg h2, if_neg h2]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : ∃ u, I.hasEdge u v
    · rw [if_pos h2, if_pos h2]
    · rw [if_neg h2, if_neg h2]

/-- Construct the `LeafInstance (V × Bool)` from an `EOLInstance V`. -/
noncomputable def eolToLeaf {V : Type} [Fintype V] [DecidableEq V] (I : EOLInstance V) :
    LeafInstance (V × Bool) where
  G := eolToLeafGraph I
  deg_le_two := fun ⟨v, b⟩ => by
    classical
    cases b with
    | true => rw [eolToLeafGraph_deg_true]; split_ifs <;> omega
    | false => rw [eolToLeafGraph_deg_false]; split_ifs <;> omega
  start := (I.source, false)
  start_deg_one := by
    classical
    rw [eolToLeafGraph_deg_false]
    have h1 : ∃ w, I.hasEdge I.source w := I.source_isSource.1
    have h2 : ¬ ∃ u, I.hasEdge u I.source := fun ⟨u, hu⟩ => I.source_isSource.2 u hu
    simp [h1, h2]

private lemma eolToLeaf_deg_one_iff {V : Type} [Fintype V] [DecidableEq V]
    (I : EOLInstance V) (v : V) (b : Bool) :
    graphDeg (eolToLeaf I).G (v, b) = 1 ↔
    (b = true ∧ I.IsSink v) ∨ (b = false ∧ I.IsSource v) := by
  classical
  cases b with
  | true =>
    change graphDeg (eolToLeafGraph I) (v, true) = 1 ↔ _
    rw [eolToLeafGraph_deg_true]
    by_cases ho : ∃ w, I.hasEdge v w <;> by_cases hi : ∃ u, I.hasEdge u v
    · simp [ho, hi, EOLInstance.IsSink]
    · simp [ho, hi, EOLInstance.IsSink]
    · simp [ho, hi, EOLInstance.IsSink]
      exact fun w hw => ho ⟨w, hw⟩
    · simp [ho, hi, EOLInstance.IsSink]
  | false =>
    change graphDeg (eolToLeafGraph I) (v, false) = 1 ↔ _
    rw [eolToLeafGraph_deg_false]
    by_cases ho : ∃ w, I.hasEdge v w <;> by_cases hi : ∃ u, I.hasEdge u v
    · simp [ho, hi, EOLInstance.IsSource]
    · simp [ho, hi, EOLInstance.IsSource]
      exact fun u hu => hi ⟨u, hu⟩
    · simp [ho, hi, EOLInstance.IsSource]
    · simp [ho, hi, EOLInstance.IsSource]

/-- `[PROVED]` **`PPAD ⊆ PPA` (Papadimitriou 1994):** bipartite double-cover reduction from
`EndOfTheLine` on `V` to `Leaf` on `V × Bool`. -/
theorem ppad_reduces_to_ppa (V : Type) [Fintype V] [DecidableEq V] :
    FiniteReduces (eolProblem V) (leafProblem (V × Bool)) := by
  refine ⟨eolToLeaf, fun _ p => p.1, fun I ⟨v, b⟩ ⟨hne, hdeg⟩ => ?_⟩
  have hChar := (eolToLeaf_deg_one_iff I v b).mp hdeg
  rcases hChar with ⟨rfl, hsink⟩ | ⟨rfl, hsrc⟩
  · refine ⟨?_, Or.inr hsink⟩
    intro hEq; subst hEq
    obtain ⟨u, hu⟩ := hsink.1
    exact I.source_isSource.2 u hu
  · refine ⟨?_, Or.inl hsrc⟩
    intro hEq; subst hEq
    exact hne rfl

/-- Step map for Papadimitriou's (1994) reduction `PPADS ⊆ PPP`: follows a valid outgoing edge
and otherwise stays put. -/
def eolsToPigeonMap {V : Type} [DecidableEq V] (I : EOLInstance V) (v : V) : V :=
  if I.hasEdge v (I.succ v) then I.succ v else v

/-- `[PROVED]` **`PPADS ⊆ PPP` (Papadimitriou 1994):** given a bijection `e : V ≃ Fin (n + 1)`
sending `I.source ↦ 0`, any `Pigeon` solution of `e ∘ eolsToPigeonMap I ∘ e.symm` yields a sink
of `I`. -/
theorem ppads_reduces_to_ppp {V : Type} [DecidableEq V] {n : ℕ}
    (I : EOLInstance V) (e : V ≃ Fin (n + 1)) (hsrc : e I.source = ⟨0, Nat.succ_pos n⟩) :
    let P : PigeonInstance n := ⟨fun i => e (eolsToPigeonMap I (e.symm i))⟩
    ∀ p : Fin (n + 1) × Fin (n + 1),
      IsPigeonSolution P p → IsEOLSSolution I (eolsToPigeonMap I (e.symm p.1)) := by
  intro P p hp
  have hNoZero : ∀ x : V, eolsToPigeonMap I x ≠ I.source := by
    intro x hx
    dsimp only [eolsToPigeonMap] at hx
    split_ifs at hx with he
    · rw [hx] at he
      exact I.source_isSource.2 x he
    · subst hx
      exact he ((I.hasEdge_succ_iff I.source).mp I.source_isSource.1)
  rcases hp with h0 | ⟨hne, hEq⟩
  · exfalso
    have : eolsToPigeonMap I (e.symm p.1) = I.source := e.injective (h0.trans hsrc.symm)
    exact hNoZero _ this
  · set x := e.symm p.1
    set y := e.symm p.2
    have hxy : x ≠ y := fun h => hne (e.symm.injective h)
    have hfx : eolsToPigeonMap I x = eolsToPigeonMap I y := e.injective hEq
    dsimp only [eolsToPigeonMap] at hfx ⊢
    by_cases hx : I.hasEdge x (I.succ x) <;> by_cases hy : I.hasEdge y (I.succ y)
    · exfalso
      simp only [hx, hy, ↓reduceIte] at hfx
      have hpred : x = y := by
        rw [← hx.2.2, hfx, hy.2.2]
      exact hxy hpred
    · simp only [hx, hy, ↓reduceIte] at hfx ⊢
      refine ⟨⟨x, hfx ▸ hx⟩, fun w hw => ?_⟩
      exact hy (hfx ▸ (I.hasEdge_succ_iff (I.succ x)).mp ⟨w, hw⟩)
    · simp only [hx, hy, ↓reduceIte] at hfx ⊢
      refine ⟨⟨y, hfx.symm ▸ hy⟩, fun w hw => ?_⟩
      exact hx ((I.hasEdge_succ_iff x).mp ⟨w, hw⟩)
    · exfalso
      simp only [hx, hy, ↓reduceIte] at hfx
      exact hxy hfx

/-- `[PROVED]` **`EOPL ⊆ PPAD`:** forgetting the potential reduces `EOPL` to `EndOfTheLine`. -/
theorem eopl_reduces_to_ppad (V : Type) :
    FiniteReduces (eoplProblem V) (eolProblem V) :=
  ⟨fun I => I.toEOLInstance, fun _ v => v, fun _ _ hv => hv⟩

/-- Construct the `PLSInstance V` from an `EOPLInstance V`: active vertices (`source` or in-degree
`1`) receive strictly positive value `pot v + 1`, inactive vertices receive value `0` and step to
`source`, and active vertices with an outgoing edge step along `succ`. -/
noncomputable def eoplToPLS {V : Type} [DecidableEq V] (I : EOPLInstance V) : PLSInstance V := by
  classical
  let active (v : V) : Prop := v = I.source ∨ ∃ u : V, I.toEOLInstance.hasEdge u v
  refine
    { init := I.source
      val := fun v => if active v then (I.pot v + 1 : ℤ) else 0
      improve := fun v =>
        if active v then
          if I.toEOLInstance.hasEdge v (I.succ v) then I.succ v else v
        else I.source
      improve_strict := fun v => by
        by_cases hact : active v
        · simp only [hact, ↓reduceIte]
          by_cases hedge : I.toEOLInstance.hasEdge v (I.succ v)
          · right
            have hact' : active (I.succ v) := Or.inr ⟨v, hedge⟩
            simp only [hedge, hact', ↓reduceIte]
            have hlt : I.pot v < I.pot (I.succ v) := I.pot_strict_inc v (I.succ v) hedge
            omega
          · left; simp [hedge]
        · right
          have hsrc : active I.source := Or.inl rfl
          simp only [hact, hsrc, ↓reduceIte]
          omega }

/-- `[PROVED]` **`EOPL ⊆ PLS`:** every local optimum of `eoplToPLS I` is a sink of `I` (and
therefore a valid `EOPL` solution). -/
theorem eopl_reduces_to_pls (V : Type) [DecidableEq V] :
    FiniteReduces (eoplProblem V) (plsProblem V) := by
  refine ⟨eoplToPLS, fun _ v => v, fun I (v : V) hv => ?_⟩
  change (eoplToPLS I).improve v = v at hv
  dsimp only [eoplToPLS] at hv
  by_cases h1 : v = I.source ∨ ∃ u, I.hasEdge u v
  · rw [if_pos h1] at hv
    have hnoOut : ¬ I.toEOLInstance.hasEdge v (I.succ v) := by
      intro hedge
      rw [if_pos hedge] at hv
      exact hedge.1 hv.symm
    have hneSrc : v ≠ I.source := by
      intro hEq; subst hEq
      exact hnoOut ((I.toEOLInstance.hasEdge_succ_iff I.source).mp I.toEOLInstance.source_isSource.1)
    have hin : ∃ u : V, I.toEOLInstance.hasEdge u v := h1.resolve_left hneSrc
    exact ⟨hneSrc, Or.inr ⟨hin, fun w hw => hnoOut ((I.toEOLInstance.hasEdge_succ_iff v).mp ⟨w, hw⟩)⟩⟩
  · rw [if_neg h1] at hv
    exact absurd (Or.inl hv.symm) h1

/-- `[PROVED]` **`EOPL ⊆ PPAD ∩ PLS`:** `eoplProblem V` simultaneously reduces to both
`eolProblem V` and `plsProblem V`. -/
theorem eopl_in_ppad_inter_pls (V : Type) [DecidableEq V] :
    FiniteReduces (eoplProblem V) (eolProblem V) ∧
    FiniteReduces (eoplProblem V) (plsProblem V) :=
  ⟨eopl_reduces_to_ppad V, eopl_reduces_to_pls V⟩

end InclusionWeb

/-! ## Section 4: Combinatorial Landmarks (2D Sperner, Smith/Thomason, LocalMaxCut) -/

section Sperner2D

/-- A 3-coloring of the `(m + 1) × (m + 1)` grid (`m ≥ 1`) satisfying Sperner boundary
conditions on the square: bottom edge uses `{0, 1}`, left edge uses `{0, 2}`, right edge uses
`{1, 2}`, and top edge uses `{0, 2}`. (Collapsing the top edge to color `2` recovers the standard
triangular Sperner coloring.) -/
structure SpernerColoring (m : ℕ) where
  hm : 0 < m
  color : Fin (m + 1) × Fin (m + 1) → Fin 3
  bottom_ne_two : ∀ i : Fin (m + 1), color (i, ⟨0, Nat.succ_pos m⟩) ≠ 2
  left_ne_one : ∀ j : Fin (m + 1), color (⟨0, Nat.succ_pos m⟩, j) ≠ 1
  right_ne_zero : ∀ j : Fin (m + 1), color (⟨m, Nat.lt_succ_self m⟩, j) ≠ 0
  top_ne_one : ∀ i : Fin (m + 1), color (i, ⟨m, Nat.lt_succ_self m⟩) ≠ 1

/-- Triangles in the Freudenthal/Kuhn triangulation of an `m × h` grid: `(i, j, false)` is the
lower-right triangle `((i, j), (i+1, j), (i+1, j+1))`, and `(i, j, true)` is the upper-left
triangle `((i, j), (i+1, j+1), (i, j+1))`. -/
abbrev GridTri (m h : ℕ) : Type := Fin m × Fin h × Bool

/-- Counter-clockwise ordered triple of vertices of a grid triangle. -/
def triVerts {m h : ℕ} (t : GridTri m h) :
    (Fin (m + 1) × Fin (h + 1)) × (Fin (m + 1) × Fin (h + 1)) × (Fin (m + 1) × Fin (h + 1)) :=
  let (i, j, upper) := t
  let v00 : Fin (m + 1) × Fin (h + 1) := (⟨i.1, by omega⟩, ⟨j.1, by omega⟩)
  let v10 : Fin (m + 1) × Fin (h + 1) := (⟨i.1 + 1, by omega⟩, ⟨j.1, by omega⟩)
  let v01 : Fin (m + 1) × Fin (h + 1) := (⟨i.1, by omega⟩, ⟨j.1 + 1, by omega⟩)
  let v11 : Fin (m + 1) × Fin (h + 1) := (⟨i.1 + 1, by omega⟩, ⟨j.1 + 1, by omega⟩)
  if upper then (v00, v11, v01) else (v00, v10, v11)

/-- A triangle is trichromatic under `c` if its three vertices receive all three colors `0, 1, 2`. -/
def IsTrichromatic {m h : ℕ} (c : Fin (m + 1) × Fin (h + 1) → Fin 3) (t : GridTri m h) : Prop :=
  let (a, b, d) := triVerts t
  (c a = 0 ∨ c b = 0 ∨ c d = 0) ∧
  (c a = 1 ∨ c b = 1 ∨ c d = 1) ∧
  (c a = 2 ∨ c b = 2 ∨ c d = 2)

/-- Padded coloring on `Fin (m + 1) × Fin (m + 2)`: row `0` is `0` at `i = 0` and `1` for
`i ≥ 1`, while rows `1 .. m + 1` copy `S.color`. This yields a unique boundary `(0, 1)`-door
`(0, 0) → (1, 0)` without creating any trichromatic triangle in the padding row `j = 0`. -/
def padSpernerColor {m : ℕ} (S : SpernerColoring m) (p : Fin (m + 1) × Fin (m + 2)) : Fin 3 :=
  if hj : p.2.1 = 0 then
    if p.1.1 = 0 then 0 else 1
  else
    S.color (p.1, ⟨p.2.1 - 1, by omega⟩)

/-- Local triangle door-counting characterization: a triangle with CCW colors `(c0, c1, c2)` has
an entering `(0, 1)`-door iff one of its CCW directed edges is `(0, 1)`, and an exiting
`(0, 1)`-door iff one of its CCW directed edges is `(1, 0)`. -/
def isDoor01 (a b : Fin 3) : Bool := a == 0 && b == 1
def isDoor10 (a b : Fin 3) : Bool := a == 1 && b == 0

private lemma tri_door_balance (c0 c1 c2 : Fin 3) :
    let ins := (if isDoor01 c0 c1 then 1 else 0) + (if isDoor01 c1 c2 then 1 else 0) +
      (if isDoor01 c2 c0 then 1 else 0)
    let outs := (if isDoor10 c0 c1 then 1 else 0) + (if isDoor10 c1 c2 then 1 else 0) +
      (if isDoor10 c2 c0 then 1 else 0)
    (ins ≤ 1 ∧ outs ≤ 1) ∧
    ((ins = 1 ∧ outs = 0) ∨ (ins = 0 ∧ outs = 1) ↔
      (c0 = 0 ∨ c1 = 0 ∨ c2 = 0) ∧ (c0 = 1 ∨ c1 = 1 ∨ c2 = 1) ∧ (c0 = 2 ∨ c1 = 2 ∨ c2 = 2)) := by
  fin_cases c0 <;> fin_cases c1 <;> fin_cases c2 <;> decide

/-- Directed door crossing out of triangle `t` across its CCW edge `e ∈ {0, 1, 2}`:
returns the adjacent triangle (or `none` if exiting the grid). -/
def triStep {m h : ℕ} (t : GridTri m h) (e : Fin 3) : Option (GridTri m h) :=
  let (i, j, upper) := t
  if upper then
    -- CCW edges: 0 = diagonal (v00→v11), 1 = top (v11→v01), 2 = left (v01→v00)
    match e with
    | ⟨0, _⟩ => some (i, j, false)
    | ⟨1, _⟩ => if hj : j.1 + 1 < h then some (i, ⟨j.1 + 1, hj⟩, false) else none
    | ⟨2, _⟩ => if hi : 0 < i.1 then some (⟨i.1 - 1, by omega⟩, j, false) else none
  else
    -- CCW edges: 0 = bottom (v00→v10), 1 = right (v10→v11), 2 = diagonal (v11→v00)
    match e with
    | ⟨0, _⟩ => if hj : 0 < j.1 then some (i, ⟨j.1 - 1, by omega⟩, true) else none
    | ⟨1, _⟩ => if hi : i.1 + 1 < m then some (⟨i.1 + 1, hi⟩, j, true) else none
    | ⟨2, _⟩ => some (i, j, true)

/-- The `k`-th CCW edge endpoint colors of triangle `t` under `c`. -/
def triEdgeColors {m h : ℕ} (c : Fin (m + 1) × Fin (h + 1) → Fin 3)
    (t : GridTri m h) (e : Fin 3) : Fin 3 × Fin 3 :=
  let (a, b, d) := triVerts t
  match e with
  | ⟨0, _⟩ => (c a, c b)
  | ⟨1, _⟩ => (c b, c d)
  | ⟨2, _⟩ => (c d, c a)

/-- Opposite edge index when crossing from a triangle into its neighbor. -/
def oppEdge {m h : ℕ} (t : GridTri m h) (e : Fin 3) : Fin 3 :=
  if t.2.2 then
    match e with
    | ⟨0, _⟩ => 2
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => 1
  else
    match e with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 0

private lemma triStep_symm {m h : ℕ} (t t' : GridTri m h) (e : Fin 3)
    (hs : triStep t e = some t') :
    triStep t' (oppEdge t e) = some t ∧ t' ≠ t := by
  rcases t with ⟨i, j, upper⟩
  cases upper <;> fin_cases e <;>
    simp only [triStep, oppEdge, ↓reduceIte, Bool.false_eq_true] at hs ⊢
  · split_ifs at hs with hj
    cases hs; simp [Nat.sub_add_cancel hj]
  · split_ifs at hs with hi
    cases hs; simp
  · cases hs; simp
  · cases hs; simp
  · split_ifs at hs with hj
    cases hs; simp
  · split_ifs at hs with hi
    cases hs; simp [Nat.sub_add_cancel hi]

private lemma triEdgeColors_opp {m h : ℕ} (c : Fin (m + 1) × Fin (h + 1) → Fin 3)
    (t t' : GridTri m h) (e : Fin 3) (hs : triStep t e = some t') :
    triEdgeColors c t' (oppEdge t e) = (triEdgeColors c t e).swap := by
  rcases t with ⟨i, j, upper⟩
  cases upper <;> fin_cases e <;>
    simp only [triStep, oppEdge, ↓reduceIte, Bool.false_eq_true] at hs ⊢
  · split_ifs at hs with hj
    cases hs
    simp [triEdgeColors, triVerts, Nat.sub_add_cancel hj]
  · split_ifs at hs with hi
    cases hs
    simp [triEdgeColors, triVerts]
  · cases hs
    simp [triEdgeColors, triVerts]
  · cases hs
    simp [triEdgeColors, triVerts]
  · split_ifs at hs with hj
    cases hs
    simp [triEdgeColors, triVerts]
  · split_ifs at hs with hi
    cases hs
    simp [triEdgeColors, triVerts, Nat.sub_add_cancel hi]

private lemma padSperner_no_boundary_door {m : ℕ} (S : SpernerColoring m)
    (t : GridTri m (m + 1)) (e : Fin 3) (hnone : triStep t e = none) :
    let (a, b) := triEdgeColors (padSpernerColor S) t e
    ¬ (a = 1 ∧ b = 0) ∧ ((a = 0 ∧ b = 1) → t = (⟨0, S.hm⟩, ⟨0, Nat.succ_pos m⟩, false) ∧ e = 0) := by
  rcases t with ⟨i, j, upper⟩
  have hm := S.hm
  cases upper <;> fin_cases e <;>
    simp only [triStep, ↓reduceIte, Bool.false_eq_true] at hnone
  · -- lower triangle, bottom edge (j = 0)
    have hj0 : j.1 = 0 := by split_ifs at hnone with h; omega
    simp only [triEdgeColors, triVerts, Bool.false_eq_true, ↓reduceIte, padSpernerColor, hj0,
      ↓reduceDIte]
    have hR : (if i.1 + 1 = 0 then (0 : Fin 3) else 1) = 1 := by
      rw [if_neg (Nat.succ_ne_zero i.1)]
    rw [hR]
    constructor
    · rintro ⟨_, h0⟩; exact absurd h0 (by decide)
    · rintro ⟨h0, _⟩
      have hi0 : i.1 = 0 := by
        by_contra hne
        rw [if_neg hne] at h0
        exact absurd h0 (by decide)
      exact ⟨by ext <;> simp [hi0, hj0], rfl⟩
  · -- lower triangle, right edge (i + 1 = m)
    have hiM : i.1 + 1 = m := by split_ifs at hnone with h; omega
    simp only [triEdgeColors, triVerts, Bool.false_eq_true, ↓reduceIte, padSpernerColor, hiM]
    have hA : (if hj : j.1 = 0 then if m = 0 then (0 : Fin 3) else 1
        else S.color (⟨m, Nat.lt_succ_self m⟩, ⟨j.1 - 1, by omega⟩)) ≠ 0 := by
      split_ifs with hj hm0
      · omega
      · decide
      · exact S.right_ne_zero ⟨j.1 - 1, by omega⟩
    have hB : (if hj : j.1 + 1 = 0 then if m = 0 then (0 : Fin 3) else 1
        else S.color (⟨m, Nat.lt_succ_self m⟩, ⟨j.1 + 1 - 1, by omega⟩)) ≠ 0 := by
      rw [dif_neg (Nat.succ_ne_zero j.1)]
      exact S.right_ne_zero ⟨j.1 + 1 - 1, by omega⟩
    exact ⟨fun ⟨_, h0⟩ => hB h0, fun ⟨h0, _⟩ => absurd h0 hA⟩
  · simp at hnone
  · simp at hnone
  · -- upper triangle, top edge (j + 1 = m + 1)
    have hjM : j.1 + 1 = m + 1 := by split_ifs at hnone with h; omega
    simp only [triEdgeColors, triVerts, ↓reduceIte, padSpernerColor, hjM]
    have hA : (if hj : m + 1 = 0 then if i.1 + 1 = 0 then (0 : Fin 3) else 1
        else S.color (⟨i.1 + 1, by omega⟩, ⟨m + 1 - 1, by omega⟩)) ≠ 1 := by
      rw [dif_neg (Nat.succ_ne_zero m)]
      exact S.top_ne_one ⟨i.1 + 1, by omega⟩
    have hB : (if hj : m + 1 = 0 then if i.1 = 0 then (0 : Fin 3) else 1
        else S.color (⟨i.1, by omega⟩, ⟨m + 1 - 1, by omega⟩)) ≠ 1 := by
      rw [dif_neg (Nat.succ_ne_zero m)]
      exact S.top_ne_one ⟨i.1, by omega⟩
    exact ⟨fun ⟨h1, _⟩ => hA h1, fun ⟨_, h1⟩ => absurd h1 hB⟩
  · -- upper triangle, left edge (i = 0)
    have hi0 : i.1 = 0 := by split_ifs at hnone with h; omega
    simp only [triEdgeColors, triVerts, ↓reduceIte, padSpernerColor, hi0]
    have hA : (if hj : j.1 + 1 = 0 then if (0 : ℕ) = 0 then (0 : Fin 3) else 1
        else S.color (⟨0, Nat.succ_pos m⟩, ⟨j.1 + 1 - 1, by omega⟩)) ≠ 1 := by
      rw [dif_neg (Nat.succ_ne_zero j.1)]
      exact S.left_ne_one ⟨j.1 + 1 - 1, by omega⟩
    have hB : (if hj : j.1 = 0 then if (0 : ℕ) = 0 then (0 : Fin 3) else 1
        else S.color (⟨0, Nat.succ_pos m⟩, ⟨j.1 - 1, by omega⟩)) ≠ 1 := by
      by_cases hj : j.1 = 0
      · rw [dif_pos hj, if_pos rfl]; decide
      · rw [dif_neg hj]; exact S.left_ne_one ⟨j.1 - 1, by omega⟩
    exact ⟨fun ⟨h1, _⟩ => hA h1, fun ⟨_, h1⟩ => absurd h1 hB⟩

/-- Find the unique edge index `e : Fin 3` of triangle `t` matching a door predicate, or `none`. -/
def findTriEdge {m h : ℕ} (c : Fin (m + 1) × Fin (h + 1) → Fin 3)
    (door : Fin 3 → Fin 3 → Bool) (t : GridTri m h) : Option (Fin 3) :=
  let (a, b, d) := triVerts t
  if door (c a) (c b) then some 0
  else if door (c b) (c d) then some 1
  else if door (c d) (c a) then some 2
  else none

private lemma findTriEdge_spec_01 {m h : ℕ} (c : Fin (m + 1) × Fin (h + 1) → Fin 3)
    (t : GridTri m h) (e : Fin 3) :
    findTriEdge c isDoor01 t = some e ↔
      (triEdgeColors c t e).1 = 0 ∧ (triEdgeColors c t e).2 = 1 := by
  rcases htv : triVerts t with ⟨a, b, d⟩
  have hbal := (tri_door_balance (c a) (c b) (c d)).1.1
  dsimp only [findTriEdge, triEdgeColors]
  rw [htv]
  fin_cases e <;>
    (cases h0 : isDoor01 (c a) (c b) <;> cases h1 : isDoor01 (c b) (c d) <;>
      cases h2 : isDoor01 (c d) (c a) <;>
      simp_all [isDoor01])

private lemma findTriEdge_spec_10 {m h : ℕ} (c : Fin (m + 1) × Fin (h + 1) → Fin 3)
    (t : GridTri m h) (e : Fin 3) :
    findTriEdge c isDoor10 t = some e ↔
      (triEdgeColors c t e).1 = 1 ∧ (triEdgeColors c t e).2 = 0 := by
  rcases htv : triVerts t with ⟨a, b, d⟩
  have hbal := (tri_door_balance (c a) (c b) (c d)).1.2
  dsimp only [findTriEdge, triEdgeColors]
  rw [htv]
  fin_cases e <;>
    (cases h0 : isDoor10 (c a) (c b) <;> cases h1 : isDoor10 (c b) (c d) <;>
      cases h2 : isDoor10 (c d) (c a) <;>
      simp_all [isDoor10])

/-- **Papadimitriou's (1994) Reduction `2D Sperner ≤ PPAD`:** converts any `SpernerColoring m`
into an `EOLInstance` on `Option (GridTri m (m + 1))` whose artificial source is `none`, pointing
into the unique boundary `(0, 1)`-door `(0, 0, false)`. -/
def sperner2D_to_eol {m : ℕ} (S : SpernerColoring m) : EOLInstance (Option (GridTri m (m + 1))) :=
  let c := padSpernerColor S
  let t0 : GridTri m (m + 1) := (⟨0, S.hm⟩, ⟨0, Nat.succ_pos m⟩, false)
  { succ := fun v =>
      match v with
      | none => some t0
      | some t =>
        match findTriEdge c isDoor10 t with
        | some e => triStep t e
        | none => some t
    pred := fun v =>
      match v with
      | none => none
      | some t =>
        match findTriEdge c isDoor01 t with
        | some e => triStep t e
        | none => some t
    source := none
    succ_source_ne := by intro h; cases h
    pred_succ_source := by
      have h01 : findTriEdge c isDoor01 t0 = some 0 := by
        rw [findTriEdge_spec_01]
        simp [triEdgeColors, triVerts, t0, c, padSpernerColor]
      change (match findTriEdge c isDoor01 t0 with | some e => triStep t0 e | none => some t0) = none
      rw [h01]
      rfl
    source_no_pred := Or.inl rfl }

/-- `[PROVED]` Any `EndOfTheLine` solution of `sperner2D_to_eol S` is a trichromatic triangle
lying strictly above the padding row `j = 0`, hence yields a trichromatic triangle of `S`. -/
theorem sperner2D_eol_sol_is_trichromatic {m : ℕ} (S : SpernerColoring m)
    {v : Option (GridTri m (m + 1))} (hv : IsEOLSolution (sperner2D_to_eol S) v) :
    ∃ t : GridTri m m, IsTrichromatic S.color t := by
  let c := padSpernerColor S
  let I := sperner2D_to_eol S
  cases v with
  | none => exact False.elim (hv.1 rfl)
  | some t =>
    have hTri : IsTrichromatic c t := by
      have hOutIff : (∃ w, I.hasEdge (some t) w) ↔ (findTriEdge c isDoor10 t).isSome := by
        rw [I.hasEdge_succ_iff]
        have hSuccEq : I.succ (some t) =
            match findTriEdge c isDoor10 t with | some e => triStep t e | none => some t := by
          dsimp only [I, sperner2D_to_eol, c]
        rw [hSuccEq]
        cases hf : findTriEdge c isDoor10 t with
        | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, iff_false]
          intro h; exact h.1 rfl
        | some e =>
          simp only [Option.isSome_some, iff_true]
          have h10 := (findTriEdge_spec_10 c t e).mp hf
          cases hs : triStep t e with
          | none =>
            exfalso
            exact (padSperner_no_boundary_door S t e hs).1 h10
          | some t' =>
            obtain ⟨hs', hne⟩ := triStep_symm t t' e hs
            have hcol := triEdgeColors_opp c t t' e hs
            have h01 : (triEdgeColors c t' (oppEdge t e)).1 = 0 ∧
                (triEdgeColors c t' (oppEdge t e)).2 = 1 := by
              rw [hcol]; exact ⟨h10.2, h10.1⟩
            have hf' : findTriEdge c isDoor01 t' = some (oppEdge t e) :=
              (findTriEdge_spec_01 c t' (oppEdge t e)).mpr h01
            refine ⟨fun h => hne (Option.some.inj h).symm,
              hSuccEq.trans (by rw [hf]; dsimp only; exact hs), ?_⟩
            change (match findTriEdge c isDoor01 t' with | some e' => triStep t' e' | none => some t') = some t
            rw [hf']; dsimp only; exact hs'
      have hInIff : (∃ u, I.hasEdge u (some t)) ↔ (findTriEdge c isDoor01 t).isSome := by
        rw [I.hasEdge_pred_iff]
        have hPredEq : I.pred (some t) =
            match findTriEdge c isDoor01 t with | some e => triStep t e | none => some t := by
          dsimp only [I, sperner2D_to_eol, c]
        rw [hPredEq]
        cases hf : findTriEdge c isDoor01 t with
        | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, iff_false]
          intro h; exact h.1 rfl
        | some e =>
          simp only [Option.isSome_some, iff_true]
          have h01 := (findTriEdge_spec_01 c t e).mp hf
          cases hs : triStep t e with
          | none =>
            have hEq := (padSperner_no_boundary_door S t e hs).2 h01
            rcases hEq with ⟨rfl, rfl⟩
            refine ⟨(by intro h; cases h), rfl, hPredEq.trans (by rw [hf]; dsimp only; exact hs)⟩
          | some t' =>
            obtain ⟨hs', hne⟩ := triStep_symm t t' e hs
            have hcol := triEdgeColors_opp c t t' e hs
            have h10 : (triEdgeColors c t' (oppEdge t e)).1 = 1 ∧
                (triEdgeColors c t' (oppEdge t e)).2 = 0 := by
              rw [hcol]; exact ⟨h01.2, h01.1⟩
            have hf' : findTriEdge c isDoor10 t' = some (oppEdge t e) :=
              (findTriEdge_spec_10 c t' (oppEdge t e)).mpr h10
            refine ⟨fun h => hne (Option.some.inj h), ?_,
              hPredEq.trans (by rw [hf]; dsimp only; exact hs)⟩
            change (match findTriEdge c isDoor10 t' with | some e' => triStep t' e' | none => some t') = some t
            rw [hf']; dsimp only; exact hs'
      rcases htv : triVerts t with ⟨a, b, d⟩
      have hBal := (tri_door_balance (c a) (c b) (c d)).2
      have hInsBool : (findTriEdge c isDoor01 t).isSome ↔
          (if isDoor01 (c a) (c b) then 1 else 0) + (if isDoor01 (c b) (c d) then 1 else 0) +
          (if isDoor01 (c d) (c a) then 1 else 0) = 1 := by
        have h1 := (tri_door_balance (c a) (c b) (c d)).1.1
        dsimp only [findTriEdge]; rw [htv]
        cases h0 : isDoor01 (c a) (c b) <;> cases h1' : isDoor01 (c b) (c d) <;>
          cases h2 : isDoor01 (c d) (c a) <;> simp_all
      have hOutsBool : (findTriEdge c isDoor10 t).isSome ↔
          (if isDoor10 (c a) (c b) then 1 else 0) + (if isDoor10 (c b) (c d) then 1 else 0) +
          (if isDoor10 (c d) (c a) then 1 else 0) = 1 := by
        have h2 := (tri_door_balance (c a) (c b) (c d)).1.2
        dsimp only [findTriEdge]; rw [htv]
        cases h0 : isDoor10 (c a) (c b) <;> cases h1' : isDoor10 (c b) (c d) <;>
          cases h2' : isDoor10 (c d) (c a) <;> simp_all
      have hIns0 : ¬ (findTriEdge c isDoor01 t).isSome ↔
          (if isDoor01 (c a) (c b) then 1 else 0) + (if isDoor01 (c b) (c d) then 1 else 0) +
          (if isDoor01 (c d) (c a) then 1 else 0) = 0 := by
        have h1 := (tri_door_balance (c a) (c b) (c d)).1.1
        rw [hInsBool]; omega
      have hOuts0 : ¬ (findTriEdge c isDoor10 t).isSome ↔
          (if isDoor10 (c a) (c b) then 1 else 0) + (if isDoor10 (c b) (c d) then 1 else 0) +
          (if isDoor10 (c d) (c a) then 1 else 0) = 0 := by
        have h2 := (tri_door_balance (c a) (c b) (c d)).1.2
        rw [hOutsBool]; omega
      unfold IsTrichromatic
      rw [htv]
      refine hBal.mp ?_
      rcases hv.2 with hsrc | hsink
      · right
        have hOut : (findTriEdge c isDoor10 t).isSome := hOutIff.mp hsrc.1
        have hNoIn : ¬ (findTriEdge c isDoor01 t).isSome :=
          fun h => let ⟨u, hu⟩ := hInIff.mpr h; hsrc.2 u hu
        exact ⟨hIns0.mp hNoIn, hOutsBool.mp hOut⟩
      · left
        have hIn : (findTriEdge c isDoor01 t).isSome := hInIff.mp hsink.1
        have hNoOut : ¬ (findTriEdge c isDoor10 t).isSome :=
          fun h => let ⟨w, hw⟩ := hOutIff.mpr h; hsink.2 w hw
        exact ⟨hInsBool.mp hIn, hOuts0.mp hNoOut⟩
    rcases t with ⟨i, j, upper⟩
    have hjPos : 0 < j.1 := by
      by_contra hj0
      have hjEq : j.1 = 0 := by omega
      have hNo2 : ∀ p : Fin (m + 1) × Fin (m + 2), p.2.1 ≤ 1 → c p ≠ 2 := by
        intro p hp
        dsimp only [c, padSpernerColor]
        split_ifs with h0 h1
        · decide
        · decide
        · have : p.2.1 - 1 = 0 := by omega
          simpa [this] using S.bottom_ne_two p.1
      have h2ex := hTri.2.2
      cases upper
      · change c (⟨i.1, _⟩, ⟨j.1, _⟩) = 2 ∨ c (⟨i.1 + 1, _⟩, ⟨j.1, _⟩) = 2 ∨
          c (⟨i.1 + 1, _⟩, ⟨j.1 + 1, _⟩) = 2 at h2ex
        rcases h2ex with h | h | h
        · exact hNo2 _ (by change j.1 ≤ 1; omega) h
        · exact hNo2 _ (by change j.1 ≤ 1; omega) h
        · exact hNo2 _ (by change j.1 + 1 ≤ 1; omega) h
      · change c (⟨i.1, _⟩, ⟨j.1, _⟩) = 2 ∨ c (⟨i.1 + 1, _⟩, ⟨j.1 + 1, _⟩) = 2 ∨
          c (⟨i.1, _⟩, ⟨j.1 + 1, _⟩) = 2 at h2ex
        rcases h2ex with h | h | h
        · exact hNo2 _ (by change j.1 ≤ 1; omega) h
        · exact hNo2 _ (by change j.1 + 1 ≤ 1; omega) h
        · exact hNo2 _ (by change j.1 + 1 ≤ 1; omega) h
    refine ⟨(i, ⟨j.1 - 1, by omega⟩, upper), ?_⟩
    have hShift : ∀ p : Fin (m + 1) × Fin (m + 1),
        S.color p = c (p.1, ⟨p.2.1 + 1, by omega⟩) := fun p => by
      simp [c, padSpernerColor]
    have hSubAdd : j.1 - 1 + 1 = j.1 := by omega
    have hSubAdd2 : j.1 - 1 + 1 + 1 = j.1 + 1 := by omega
    cases upper <;>
      simpa [IsTrichromatic, triVerts, hShift, hSubAdd, hSubAdd2] using hTri

/-- `[PROVED]` **2D Sperner's Lemma via `PPAD`:** every `SpernerColoring m` has a trichromatic
triangle, deduced directly from `eol_total` on `sperner2D_to_eol S`. -/
theorem sperner2D_total_via_ppad {m : ℕ} (S : SpernerColoring m) :
    ∃ t : GridTri m m, IsTrichromatic S.color t :=
  let ⟨_, hv⟩ := eol_total (sperner2D_to_eol S)
  sperner2D_eol_sol_is_trichromatic S hv

end Sperner2D

section SmithThomason

/-- A Hamiltonian path `p : Fin n ≃ V` starting along the ordered edge `(u, v)` in `G`. -/
abbrev LollipopPath {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V)
    (n : ℕ) (hn : 2 ≤ n) : Type :=
  { p : Fin n ≃ V //
    p ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩ = u ∧
    p ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hn⟩ = v ∧
    ∀ (i : Fin n) (hi : i.1 + 1 < n), G.Adj (p i) (p ⟨i.1 + 1, hi⟩) }

/-- A `LollipopPath` closes to a Hamiltonian cycle through `(u, v)` iff its last vertex is
adjacent to `u`. -/
def LollipopPath.IsCycle {V : Type} [Fintype V] {G : SimpleGraph V} {u v : V}
    {n : ℕ} {hn : 2 ≤ n} (p : LollipopPath G u v n hn) : Prop :=
  G.Adj (p.1 ⟨n - 1, by omega⟩) u

/-- Undirected edge set of the Hamiltonian cycle induced by a `LollipopPath`. -/
def LollipopPath.cycleEdges {V : Type} [Fintype V] {G : SimpleGraph V} {u v : V}
    {n : ℕ} {hn : 2 ≤ n} (p : LollipopPath G u v n hn) : Set (Sym2 V) :=
  { e | ∃ i : Fin n, e = s(p.1 i, p.1 ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩) }

/-- Distinct `LollipopPath`s starting along the same ordered edge `(u, v)` induce strictly
distinct undirected cycle edge sets (for `n ≥ 3`). -/
theorem lollipopPath_cycleEdges_inj {V : Type} [Fintype V] {G : SimpleGraph V} {u v : V}
    {n : ℕ} {hn : 3 ≤ n} {p q : LollipopPath G u v n (by omega)}
    (hEq : p.cycleEdges = q.cycleEdges) : p = q := by
  apply Subtype.ext
  apply Equiv.ext
  have hStep : ∀ t : ℕ, (ht : t < n) → p.1 ⟨t, ht⟩ = q.1 ⟨t, ht⟩ := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro ht
      match t with
      | 0 => exact p.2.1.trans q.2.1.symm
      | 1 => exact p.2.2.1.trans q.2.2.1.symm
      | k + 2 =>
        have hk : p.1 ⟨k, by omega⟩ = q.1 ⟨k, by omega⟩ := ih k (by omega) (by omega)
        have hk1 : p.1 ⟨k + 1, by omega⟩ = q.1 ⟨k + 1, by omega⟩ :=
          ih (k + 1) (by omega) (by omega)
        have hMem : s(p.1 ⟨k + 1, by omega⟩, p.1 ⟨k + 2, ht⟩) ∈ p.cycleEdges := by
          refine ⟨⟨k + 1, by omega⟩, ?_⟩
          have hmod : (k + 1 + 1) % n = k + 2 := Nat.mod_eq_of_lt ht
          simp [hmod]
        rw [hEq] at hMem
        obtain ⟨j, hj⟩ := hMem
        rw [Sym2.eq_iff] at hj
        rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hjEq : j.1 = k + 1 := congrArg Fin.val (q.1.injective (h1.symm.trans hk1))
          have hmod : (j.1 + 1) % n = k + 2 := by rw [hjEq]; exact Nat.mod_eq_of_lt ht
          simpa [hmod] using h2
        · exfalso
          have hjMod : (j.1 + 1) % n = k + 1 := by
            have := congrArg Fin.val (q.1.injective (h1.symm.trans hk1))
            simpa using this
          have hjEq : j.1 = k := by
            by_cases hlt : j.1 + 1 < n
            · rw [Nat.mod_eq_of_lt hlt] at hjMod; omega
            · have : j.1 + 1 = n := by omega
              rw [this, Nat.mod_self] at hjMod; omega
          have hContr : p.1 ⟨k + 2, ht⟩ = p.1 ⟨k, by omega⟩ := by
            calc p.1 ⟨k + 2, ht⟩ = q.1 j := h2
              _ = q.1 ⟨k, by omega⟩ := congrArg q.1 (Fin.ext hjEq)
              _ = p.1 ⟨k, by omega⟩ := hk.symm
          have := congrArg Fin.val (p.1.injective hContr)
          simp only at this
          omega
  intro i
  exact hStep i.1 i.2

/-- Index-reversal involution fixing `0 .. k` and reversing `k + 1 .. n - 1`. -/
def lollipopFlipIdx (n k i : ℕ) : ℕ :=
  if i ≤ k then i else k + n - i

/-- Suffix-reversal permutation on `Fin n` induced by `lollipopFlipIdx`. -/
def lollipopFlipEquiv (n k : ℕ) (_hk : k < n) : Fin n ≃ Fin n where
  toFun i := ⟨lollipopFlipIdx n k i.1, by dsimp only [lollipopFlipIdx]; split_ifs <;> omega⟩
  invFun i := ⟨lollipopFlipIdx n k i.1, by dsimp only [lollipopFlipIdx]; split_ifs <;> omega⟩
  left_inv i := by ext; dsimp only [lollipopFlipIdx]; split_ifs <;> omega
  right_inv i := by ext; dsimp only [lollipopFlipIdx]; split_ifs <;> omega

/-- Perform Thomason's lollipop flip at index `k` (`1 ≤ k`, `k + 2 < n`). -/
def lollipopFlip {V : Type} [Fintype V] {G : SimpleGraph V} {u v : V}
    {n : ℕ} {hn : 2 ≤ n} (p : LollipopPath G u v n hn) (k : ℕ)
    (hk1 : 1 ≤ k) (hk2 : k + 2 < n)
    (hadj : G.Adj (p.1 ⟨k, by omega⟩) (p.1 ⟨n - 1, by omega⟩)) :
    LollipopPath G u v n hn :=
  ⟨(lollipopFlipEquiv n k (by omega)).trans p.1,
    by
      change p.1 ⟨lollipopFlipIdx n k 0, _⟩ = u
      have : lollipopFlipIdx n k 0 = 0 := by simp [lollipopFlipIdx]
      simpa [this] using p.2.1,
    by
      change p.1 ⟨lollipopFlipIdx n k 1, _⟩ = v
      have : lollipopFlipIdx n k 1 = 1 := by simp [lollipopFlipIdx, hk1]
      simpa [this] using p.2.2.1,
    fun i hi => by
      change G.Adj (p.1 ⟨lollipopFlipIdx n k i.1, _⟩) (p.1 ⟨lollipopFlipIdx n k (i.1 + 1), _⟩)
      by_cases hlt : i.1 < k
      · have h1 : lollipopFlipIdx n k i.1 = i.1 := by simp [lollipopFlipIdx]; omega
        have h2 : lollipopFlipIdx n k (i.1 + 1) = i.1 + 1 := by simp [lollipopFlipIdx]; omega
        simpa [h1, h2] using p.2.2.2 i hi
      · by_cases heq : i.1 = k
        · have h1 : lollipopFlipIdx n k i.1 = k := by simp [lollipopFlipIdx, heq]
          have h2 : lollipopFlipIdx n k (i.1 + 1) = n - 1 := by
            simp only [lollipopFlipIdx, heq, show ¬ (k + 1 ≤ k) by omega, ↓reduceIte]; omega
          simpa [h1, h2] using hadj
        · have hgt : k < i.1 := by omega
          have h1 : lollipopFlipIdx n k i.1 = k + n - i.1 := by
            simp only [lollipopFlipIdx, show ¬ (i.1 ≤ k) by omega, ↓reduceIte]
          have h2 : lollipopFlipIdx n k (i.1 + 1) = k + n - i.1 - 1 := by
            simp only [lollipopFlipIdx, show ¬ (i.1 + 1 ≤ k) by omega, ↓reduceIte]; omega
          have hstep := p.2.2.2 ⟨k + n - i.1 - 1, by omega⟩ (by dsimp; omega)
          have hstep' : G.Adj (p.1 ⟨k + n - i.1, by omega⟩) (p.1 ⟨k + n - i.1 - 1, by omega⟩) := by
            simpa [show k + n - i.1 - 1 + 1 = k + n - i.1 by omega] using hstep.symm
          simpa [h1, h2] using hstep'⟩

/-- Thomason's lollipop graph on `LollipopPath G u v n hn`: two paths are adjacent iff one is
obtained from the other by a single lollipop flip at some index `k` with `1 ≤ k` and `k + 2 < n`. -/
def thomasonGraph {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) (n : ℕ) (hn : 2 ≤ n) :
    SimpleGraph (LollipopPath G u v n hn) where
  Adj p q := ∃ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 2 < n)
    (hadj : G.Adj (p.1 ⟨k, by omega⟩) (p.1 ⟨n - 1, by omega⟩)),
    q = lollipopFlip p k hk1 hk2 hadj
  symm := ⟨fun p q => by
    rintro ⟨k, hk1, hk2, hadj, rfl⟩
    have hqAdj : G.Adj ((lollipopFlip p k hk1 hk2 hadj).1 ⟨k, by omega⟩)
        ((lollipopFlip p k hk1 hk2 hadj).1 ⟨n - 1, by omega⟩) := by
      have h1 : lollipopFlipIdx n k k = k := by simp [lollipopFlipIdx]
      have h2 : lollipopFlipIdx n k (n - 1) = k + 1 := by
        simp only [lollipopFlipIdx, show ¬ (n - 1 ≤ k) by omega, ↓reduceIte]; omega
      change G.Adj (p.1 ⟨lollipopFlipIdx n k k, _⟩) (p.1 ⟨lollipopFlipIdx n k (n - 1), _⟩)
      simpa [h1, h2] using p.2.2.2 ⟨k, by omega⟩ (by dsimp; omega)
    refine ⟨k, hk1, hk2, hqAdj, ?_⟩
    apply Subtype.ext
    apply Equiv.ext
    intro i
    change p.1 i = p.1 ((lollipopFlipEquiv n k (by omega)) ((lollipopFlipEquiv n k (by omega)) i))
    exact congrArg p.1 (((lollipopFlipEquiv n k (by omega)).left_inv i).symm)⟩
  loopless := ⟨fun p => by
    rintro ⟨k, hk1, hk2, hadj, hEq⟩
    have hLast := congrArg (fun r : LollipopPath G u v n hn => r.1 ⟨n - 1, by omega⟩) hEq
    have h2 : lollipopFlipIdx n k (n - 1) = k + 1 := by
      simp only [lollipopFlipIdx, show ¬ (n - 1 ≤ k) by omega, ↓reduceIte]; omega
    change p.1 ⟨n - 1, by omega⟩ = p.1 ⟨lollipopFlipIdx n k (n - 1), _⟩ at hLast
    have hVal : n - 1 = lollipopFlipIdx n k (n - 1) := congrArg Fin.val (p.1.injective hLast)
    rw [h2] at hVal
    omega⟩

/-- `[PROVED]` Degree characterization of Thomason's lollipop graph for a 3-regular graph `G`:
a Hamiltonian path `p` has degree `1` iff it closes to a Hamiltonian cycle through `(u, v)`, and
degree `2` otherwise. -/
theorem thomasonGraph_degree {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ w : V, G.degree w = 3)
    {u v : V} {n : ℕ} (hn : 4 ≤ n) (p : LollipopPath G u v n (by omega)) :
    (p.IsCycle → graphDeg (thomasonGraph G u v n (by omega)) p = 1) ∧
    (¬ p.IsCycle → graphDeg (thomasonGraph G u v n (by omega)) p = 2) := by
  classical
  let L := thomasonGraph G u v n (by omega)
  let z := p.1 ⟨n - 1, by omega⟩
  let prev := p.1 ⟨n - 2, by omega⟩
  have hprevMem : prev ∈ G.neighborFinset z := by
    rw [SimpleGraph.mem_neighborFinset]
    have h := p.2.2.2 ⟨n - 2, by omega⟩ (by dsimp; omega)
    simpa [z, prev, show n - 2 + 1 = n - 1 by omega] using h.symm
  let S : Finset V :=
    if p.IsCycle then ((G.neighborFinset z).erase prev).erase u
    else (G.neighborFinset z).erase prev
  have hScard : S.card = if p.IsCycle then 1 else 2 := by
    dsimp only [S]
    by_cases hcyc : p.IsCycle
    · simp only [hcyc, ↓reduceIte]
      have huMem : u ∈ (G.neighborFinset z).erase prev := by
        refine Finset.mem_erase.mpr ⟨?_, ?_⟩
        · intro hEq
          have h0 : p.1 ⟨0, by omega⟩ = p.1 ⟨n - 2, by omega⟩ := p.2.1.trans hEq
          have := congrArg Fin.val (p.1.injective h0)
          simp only at this; omega
        · rw [SimpleGraph.mem_neighborFinset]; exact hcyc
      rw [Finset.card_erase_of_mem huMem, Finset.card_erase_of_mem hprevMem,
        SimpleGraph.card_neighborFinset_eq_degree, hreg z]
    · simp only [hcyc, ↓reduceIte]
      rw [Finset.card_erase_of_mem hprevMem, SimpleGraph.card_neighborFinset_eq_degree, hreg z]
  let nbrs : Finset (LollipopPath G u v n (by omega)) :=
    Finset.univ.filter fun q => L.Adj p q
  have hBij : S.card = nbrs.card := by
    let kOf (w : V) : ℕ := (p.1.symm w).1
    have hBounds : ∀ w ∈ S,
        1 ≤ kOf w ∧ kOf w + 2 < n ∧ G.Adj (p.1 ⟨kOf w, (p.1.symm w).2⟩) z := by
      intro w hw
      have hnePrev : w ≠ prev := by
        dsimp only [S] at hw
        split_ifs at hw
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
        · exact (Finset.mem_erase.mp hw).1
      have hadjW : G.Adj z w := by
        dsimp only [S] at hw
        split_ifs at hw
        · exact (SimpleGraph.mem_neighborFinset G z w).mp
            (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2
        · exact (SimpleGraph.mem_neighborFinset G z w).mp (Finset.mem_erase.mp hw).2
      have hneZ : w ≠ z := (G.ne_of_adj hadjW).symm
      have hne0 : kOf w ≠ 0 := by
        intro h0
        have hwU : w = u := by
          calc w = p.1 (p.1.symm w) := (p.1.apply_symm_apply w).symm
            _ = p.1 ⟨0, by omega⟩ := congrArg p.1 (Fin.ext h0)
            _ = u := p.2.1
        have hcyc : p.IsCycle := hwU ▸ hadjW
        dsimp only [S] at hw
        simp only [hcyc, ↓reduceIte] at hw
        exact (Finset.mem_erase.mp hw).1 hwU
      have hneN2 : kOf w ≠ n - 2 := by
        intro h2
        apply hnePrev
        calc w = p.1 (p.1.symm w) := (p.1.apply_symm_apply w).symm
          _ = p.1 ⟨n - 2, by omega⟩ := congrArg p.1 (Fin.ext h2)
      have hneN1 : kOf w ≠ n - 1 := by
        intro h1
        apply hneZ
        calc w = p.1 (p.1.symm w) := (p.1.apply_symm_apply w).symm
          _ = p.1 ⟨n - 1, by omega⟩ := congrArg p.1 (Fin.ext h1)
      have hlt : kOf w < n := (p.1.symm w).2
      have hadj' : G.Adj (p.1 ⟨kOf w, hlt⟩) z := by
        simpa [kOf] using hadjW.symm
      exact ⟨by omega, by omega, hadj'⟩
    refine Finset.card_bij
      (fun (w : V) (hw : w ∈ S) =>
        let hb := hBounds w hw
        lollipopFlip p (kOf w) hb.1 hb.2.1 hb.2.2) ?_ ?_ ?_
    · intro w hw
      have hb := hBounds w hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨kOf w, hb.1, hb.2.1, hb.2.2, rfl⟩⟩
    · intro w₁ hw₁ w₂ hw₂ hEq
      have hLast := congrArg (fun r : LollipopPath G u v n (by omega) =>
        r.1 ⟨n - 1, by omega⟩) hEq
      have hb₁ := hBounds w₁ hw₁
      have hb₂ := hBounds w₂ hw₂
      have hIdx₁ : lollipopFlipIdx n (kOf w₁) (n - 1) = kOf w₁ + 1 := by
        simp only [lollipopFlipIdx, show ¬ (n - 1 ≤ kOf w₁) by omega, ↓reduceIte]; omega
      have hIdx₂ : lollipopFlipIdx n (kOf w₂) (n - 1) = kOf w₂ + 1 := by
        simp only [lollipopFlipIdx, show ¬ (n - 1 ≤ kOf w₂) by omega, ↓reduceIte]; omega
      change p.1 ⟨lollipopFlipIdx n (kOf w₁) (n - 1), _⟩ =
        p.1 ⟨lollipopFlipIdx n (kOf w₂) (n - 1), _⟩ at hLast
      have hVal : lollipopFlipIdx n (kOf w₁) (n - 1) = lollipopFlipIdx n (kOf w₂) (n - 1) :=
        congrArg Fin.val (p.1.injective hLast)
      rw [hIdx₁, hIdx₂] at hVal
      have hKeq : kOf w₁ = kOf w₂ := Nat.succ.inj hVal
      exact p.1.symm.injective (Fin.ext hKeq)
    · intro q hq
      have hAdj : L.Adj p q := (Finset.mem_filter.mp hq).2
      rcases hAdj with ⟨k, hk1, hk2, hadj, rfl⟩
      let w : V := p.1 ⟨k, by omega⟩
      have hwS : w ∈ S := by
        dsimp only [S]
        have hMemN : w ∈ G.neighborFinset z := (SimpleGraph.mem_neighborFinset G z w).mpr hadj.symm
        have hnePrev : w ≠ prev := fun h => by
          have := congrArg Fin.val (p.1.injective h); simp only at this; omega
        have hneU : w ≠ u := fun h => by
          have h0 : p.1 ⟨k, by omega⟩ = p.1 ⟨0, by omega⟩ := h.trans p.2.1.symm
          have := congrArg Fin.val (p.1.injective h0); simp only at this; omega
        split_ifs
        · exact Finset.mem_erase.mpr ⟨hneU, Finset.mem_erase.mpr ⟨hnePrev, hMemN⟩⟩
        · exact Finset.mem_erase.mpr ⟨hnePrev, hMemN⟩
      refine ⟨w, hwS, ?_⟩
      have hkEq : kOf w = k := by
        change (p.1.symm (p.1 ⟨k, by omega⟩)).1 = k
        simp
      apply Subtype.ext
      apply Equiv.ext
      intro i
      change p.1 ⟨lollipopFlipIdx n (kOf w) i.1, _⟩ = p.1 ⟨lollipopFlipIdx n k i.1, _⟩
      exact congrArg p.1 (Fin.ext (by rw [hkEq]))
  have hGraphEq : graphDeg L p = nbrs.card := by
    unfold graphDeg
    exact congrArg Finset.card (by congr 1)
  have hFinal : graphDeg L p = if p.IsCycle then 1 else 2 :=
    hGraphEq.trans (hBij.symm.trans hScard)
  exact ⟨fun hc => by convert hFinal.trans (if_pos hc),
    fun hnc => by convert hFinal.trans (if_neg hnc)⟩

/-- Construct the `LeafInstance` (`PPA` instance) for Thomason's lollipop argument from a
3-regular finite graph and an initial Hamiltonian cycle `p₀` through `(u, v)`. -/
noncomputable def thomason_to_leaf {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ w : V, G.degree w = 3)
    {u v : V} {n : ℕ} (hn : 4 ≤ n)
    (p₀ : LollipopPath G u v n (by omega)) (hp₀ : p₀.IsCycle) :
    LeafInstance (LollipopPath G u v n (by omega)) where
  G := thomasonGraph G u v n (by omega)
  deg_le_two := fun p => by
    have ⟨h1, h2⟩ := thomasonGraph_degree G hreg hn p
    by_cases hc : p.IsCycle
    · exact le_trans (le_of_eq (h1 hc)) (by decide)
    · exact le_of_eq (h2 hc)
  start := p₀
  start_deg_one := (thomasonGraph_degree G hreg hn p₀).1 hp₀

/-- `[PROVED]` Any finite 3-regular graph containing a vertex has at least `4` vertices. -/
theorem card_ge_four_of_three_regular {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : ∀ w : V, G.degree w = 3) (v : V) :
    4 ≤ Fintype.card V := by
  have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := by
    intro w hw
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v w).mp hw)).symm,
      Finset.mem_univ w⟩
  have hcard := Finset.card_le_card hsub
  rw [SimpleGraph.card_neighborFinset_eq_degree, hreg v,
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at hcard
  omega

/-- `[PROVED]` **Smith's Theorem (1946) / Thomason's Lollipop Algorithm (1978) in `PPA`:**
In every finite 3-regular graph `G`, given a Hamiltonian cycle `p₀` passing through the edge
`(u, v)`, applying `leaf_total` to `thomason_to_leaf` yields a second Hamiltonian cycle `p₁`
passing through `(u, v)` with a strictly distinct undirected edge set (`p₁.cycleEdges ≠ p₀.cycleEdges`). -/
theorem thomason_second_ham_cycle {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ w : V, G.degree w = 3)
    {u v : V} {n : ℕ} (hn : 4 ≤ n)
    (p₀ : LollipopPath G u v n (by omega)) (hp₀ : p₀.IsCycle) :
    ∃ p₁ : LollipopPath G u v n (by omega),
      p₁ ≠ p₀ ∧ p₁.IsCycle ∧ p₁.cycleEdges ≠ p₀.cycleEdges := by
  let I := thomason_to_leaf G hreg hn p₀ hp₀
  have hEx : ∃ p₁ : LollipopPath G u v n (by omega), IsLeafSolution I p₁ :=
    @leaf_total _ _ (Classical.decEq _) I
  obtain ⟨p₁, hne, hdeg⟩ := hEx
  have hcyc : p₁.IsCycle := by
    by_contra hnc
    have h2 := (thomasonGraph_degree G hreg hn p₁).2 hnc
    exact absurd (h2.symm.trans hdeg) (by decide)
  exact ⟨p₁, hne, hcyc,
    fun hEq => hne (lollipopPath_cycleEdges_inj (hn := by omega) hEq)⟩

end SmithThomason

section LocalMaxCutPLS

/-- Total directed weight of edges crossing a cut `S : V → Bool` under edge weights `w`. -/
noncomputable def weightedCutVal {V : Type} [Fintype V] (G : SimpleGraph V) (w : V → V → ℤ)
    (S : V → Bool) : ℤ :=
  letI := Classical.decRel G.Adj
  ∑ p : V × V, if G.Adj p.1 p.2 ∧ S p.1 ≠ S p.2 then w p.1 p.2 else 0

/-- A cut `S : V → Bool` is 1-flip locally optimal for weighted Max-Cut if flipping no single
vertex strictly increases `weightedCutVal G w S`. -/
def IsWeightedLocalOptCut {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → V → ℤ) (S : V → Bool) : Prop :=
  ∀ v : V, weightedCutVal G w (Function.update S v (!S v)) ≤ weightedCutVal G w S

/-- Construct the `PLSInstance (V → Bool)` for weighted 1-flip `LocalMaxCut`. -/
noncomputable def localMaxCutToPLS {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → V → ℤ) (init : V → Bool) : PLSInstance (V → Bool) := by
  classical
  refine
    { init := init
      val := weightedCutVal G w
      improve := fun S =>
        if h : ∃ v : V, weightedCutVal G w S < weightedCutVal G w (Function.update S v (!S v)) then
          Function.update S (Classical.choose h) (!S (Classical.choose h))
        else S
      improve_strict := fun S => by
        by_cases h : ∃ v : V, weightedCutVal G w S < weightedCutVal G w (Function.update S v (!S v))
        · right
          simp only [h, ↓reduceDIte]
          exact Classical.choose_spec h
        · left
          simp [h] }

/-- `[PROVED]` Exact solution equivalence: `S` is a `PLS` local optimum of `localMaxCutToPLS`
iff `S` is a 1-flip locally optimal cut. -/
theorem localMaxCutToPLS_sol_iff {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → V → ℤ) (init : V → Bool) (S : V → Bool) :
    IsPLSSolution (localMaxCutToPLS G w init) S ↔ IsWeightedLocalOptCut G w S := by
  classical
  dsimp only [IsPLSSolution, localMaxCutToPLS, IsWeightedLocalOptCut]
  constructor
  · intro hfix v
    by_contra hlt
    push Not at hlt
    have hex : ∃ u : V, weightedCutVal G w S <
        weightedCutVal G w (Function.update S u (!S u)) := ⟨v, hlt⟩
    simp only [hex, ↓reduceDIte] at hfix
    have hspec := Classical.choose_spec hex
    rw [hfix] at hspec
    exact lt_irrefl _ hspec
  · intro hopt
    have hno : ¬ ∃ u : V, weightedCutVal G w S <
        weightedCutVal G w (Function.update S u (!S u)) := fun ⟨u, hu⟩ =>
      not_lt_of_ge (hopt u) hu
    simp [hno]

/-- `[PROVED]` **Weighted `LocalMaxCut` Totality via `PLS`:** every finite weighted graph has a
1-flip locally optimal cut. -/
theorem localMaxCut_total_via_pls {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → V → ℤ) :
    ∃ S : V → Bool, IsWeightedLocalOptCut G w S := by
  obtain ⟨S, hS⟩ := pls_total (localMaxCutToPLS G w (fun _ => false))
  exact ⟨S, (localMaxCutToPLS_sol_iff G w _ S).mp hS⟩

/-- `[PROVED]` For unit edge weights, `weightedCutVal` equals
`ApproximationHardness.cutDirEdgeCount` cast to `ℤ`. -/
theorem weightedCutVal_one_eq_cutDirEdgeCount {V : Type} [Fintype V]
    (G : SimpleGraph V) (S : V → Bool) :
    weightedCutVal G (fun _ _ => (1 : ℤ)) S =
      (ApproximationHardness.cutDirEdgeCount G S : ℤ) := by
  classical
  unfold weightedCutVal ApproximationHardness.cutDirEdgeCount
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : G.Adj p.1 p.2 ∧ S p.1 ≠ S p.2 <;> simp [h]

/-- `[PROVED]` Unit-weight `IsWeightedLocalOptCut` coincides exactly with
`ApproximationHardness.IsLocalOptCut`. -/
theorem isWeightedLocalOptCut_one_iff {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : V → Bool) :
    IsWeightedLocalOptCut G (fun _ _ => (1 : ℤ)) S ↔ ApproximationHardness.IsLocalOptCut G S := by
  unfold IsWeightedLocalOptCut ApproximationHardness.IsLocalOptCut
  refine forall_congr' fun v => ?_
  rw [weightedCutVal_one_eq_cutDirEdgeCount, weightedCutVal_one_eq_cutDirEdgeCount]
  exact Int.ofNat_le

/-- `[PROVED]` **Bridge to `ApproximationHardness`:** any `PLS` solution of unit-weight
`LocalMaxCut` is an `ApproximationHardness.IsLocalOptCut` and therefore cuts at least half of
all directed edges. -/
theorem unweighted_localMaxCut_via_pls_half_approx {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (init S : V → Bool)
    (hS : IsPLSSolution (localMaxCutToPLS G (fun _ _ => (1 : ℤ)) init) S) :
    ApproximationHardness.IsLocalOptCut G S ∧
    ApproximationHardness.dirEdgeCount G ≤ 2 * ApproximationHardness.cutDirEdgeCount G S := by
  have hloc : ApproximationHardness.IsLocalOptCut G S :=
    (isWeightedLocalOptCut_one_iff G S).mp ((localMaxCutToPLS_sol_iff G _ init S).mp hS)
  exact ⟨hloc, ApproximationHardness.maxCut_half_of_local_opt G hloc⟩

end LocalMaxCutPLS

/-! ## Section 5: Unconditional Deterministic Black-Box Query Lower Bounds -/

section QueryLowerBounds

/-- Deterministic adaptive black-box query algorithm making at most `d` queries to an oracle
`O : Q → R` and returning an answer in `A`. -/
inductive QueryAlg (Q R A : Type) : ℕ → Type
  | done {d : ℕ} (ans : A) : QueryAlg Q R A d
  | query {d : ℕ} (q : Q) (next : R → QueryAlg Q R A d) : QueryAlg Q R A (d + 1)

/-- Evaluate a deterministic query algorithm against oracle `O`. -/
def QueryAlg.eval {Q R A : Type} : {d : ℕ} → QueryAlg Q R A d → (Q → R) → A
  | _, .done ans, _ => ans
  | _, .query q next, O => (next (O q)).eval O

/-- `[PROVED]` **Deterministic Query Lower Bound for `Pigeon` (`PPP`):**
Every deterministic adaptive algorithm that solves `PigeonInstance N` on `Fin (N + 1)` against
every oracle `f : Fin (N + 1) → Fin (N + 1)` must make at least `N` queries. -/
theorem pigeon_det_query_lb {N d : ℕ}
    (alg : QueryAlg (Fin (N + 1)) (Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) d)
    (hcorr : ∀ I : PigeonInstance N, IsPigeonSolution I (alg.eval I.f)) :
    N ≤ d := by
  by_contra hlt
  push Not at hlt
  let zero : Fin (N + 1) := ⟨0, Nat.succ_pos N⟩
  have hAdv : ∀ {k : ℕ}
      (t : QueryAlg (Fin (N + 1)) (Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) k)
      (S : Finset (Fin (N + 1))) (ρ : Fin (N + 1) → Fin (N + 1)),
      S.card + k ≤ N - 1 →
      (∀ x ∈ S, ρ x ≠ zero) →
      (∀ x ∈ S, ∀ y ∈ S, ρ x = ρ y → x = y) →
      ∃ f : Fin (N + 1) → Fin (N + 1),
        (∀ x ∈ S, f x = ρ x) ∧ ¬ IsPigeonSolution ⟨f⟩ (t.eval f) := by
    intro k t
    induction t with
    | @done k' ans =>
      intro S ρ hCard hNZ hInj
      let avail : Finset (Fin (N + 1)) := (Finset.univ.erase zero) \ (S.image ρ)
      have hImgCard : (S.image ρ).card ≤ S.card := Finset.card_image_le
      have hZeroCard : (Finset.univ.erase zero).card = N := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ zero), Finset.card_univ, Fintype.card_fin]
        omega
      have hAvailPos : 0 < avail.card := by
        have hSub : ((Finset.univ.erase zero).card - (S.image ρ).card) ≤ avail.card :=
          Finset.le_card_sdiff (S.image ρ) (Finset.univ.erase zero)
        omega
      obtain ⟨c₁, hc₁⟩ := Finset.card_pos.mp hAvailPos
      have hc₁Mem := Finset.mem_sdiff.mp hc₁
      have hc₁NZ : c₁ ≠ zero := (Finset.mem_erase.mp hc₁Mem.1).1
      have hc₁Fresh : ∀ x ∈ S, ρ x ≠ c₁ := fun x hx hEq =>
        hc₁Mem.2 (Finset.mem_image.mpr ⟨x, hx, hEq⟩)
      rcases ans with ⟨a, b⟩
      let f (x : Fin (N + 1)) : Fin (N + 1) :=
        if x ∈ S then ρ x else if x = a then c₁ else zero
      refine ⟨f, fun x hx => by simp [f, hx], ?_⟩
      change ¬ (f a = zero ∨ (a ≠ b ∧ f a = f b))
      push Not
      constructor
      · dsimp only [f]
        by_cases ha : a ∈ S
        · simp [ha, hNZ a ha]
        · simp [ha, hc₁NZ]
      · intro hab
        dsimp only [f]
        by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
        · simp only [ha, hb, ↓reduceIte]
          exact fun hEq => hab (hInj a ha b hb hEq)
        · simp only [ha, hb, hab.symm, ↓reduceIte]
          exact hNZ a ha
        · simp only [ha, hb, ↓reduceIte]
          exact fun hEq => hc₁Fresh b hb hEq.symm
        · simp only [ha, hb, hab.symm, ↓reduceIte]
          exact hc₁NZ
    | @query k' q next ih =>
      intro S ρ hCard hNZ hInj
      by_cases hq : q ∈ S
      · obtain ⟨f, hAgree, hFail⟩ :=
          ih (ρ q) S ρ (by omega) hNZ hInj
        refine ⟨f, hAgree, ?_⟩
        simp only [QueryAlg.eval, hAgree q hq]
        exact hFail
      · let avail : Finset (Fin (N + 1)) := (Finset.univ.erase zero) \ (S.image ρ)
        have hImgCard : (S.image ρ).card ≤ S.card := Finset.card_image_le
        have hZeroCard : (Finset.univ.erase zero).card = N := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ zero), Finset.card_univ, Fintype.card_fin]
          omega
        have hAvailPos : 0 < avail.card := by
          have hSub : ((Finset.univ.erase zero).card - (S.image ρ).card) ≤ avail.card :=
            Finset.le_card_sdiff (S.image ρ) (Finset.univ.erase zero)
          omega
        obtain ⟨c, hc⟩ := Finset.card_pos.mp hAvailPos
        have hcMem := Finset.mem_sdiff.mp hc
        have hcNZ : c ≠ zero := (Finset.mem_erase.mp hcMem.1).1
        have hcFresh : ∀ x ∈ S, ρ x ≠ c := fun x hx hEq =>
          hcMem.2 (Finset.mem_image.mpr ⟨x, hx, hEq⟩)
        let S' := insert q S
        let ρ' := Function.update ρ q c
        have hCard' : S'.card + k' ≤ N - 1 := by
          rw [Finset.card_insert_of_notMem hq]; omega
        have hNZ' : ∀ x ∈ S', ρ' x ≠ zero := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxS
          · simpa [ρ'] using hcNZ
          · have hne : x ≠ q := fun h => hq (h ▸ hxS)
            simpa [ρ', Function.update_of_ne hne] using hNZ x hxS
        have hInj' : ∀ x ∈ S', ∀ y ∈ S', ρ' x = ρ' y → x = y := by
          intro x hx y hy hEq
          rcases Finset.mem_insert.mp hx with rfl | hxS <;>
            rcases Finset.mem_insert.mp hy with rfl | hyS
          · rfl
          · have hne : y ≠ x := fun h => hq (h ▸ hyS)
            simp only [ρ', Function.update_self, Function.update_of_ne hne] at hEq
            exact absurd hEq.symm (hcFresh y hyS)
          · have hne : x ≠ y := fun h => hq (h ▸ hxS)
            simp only [ρ', Function.update_self, Function.update_of_ne hne] at hEq
            exact absurd hEq (hcFresh x hxS)
          · have hnx : x ≠ q := fun h => hq (h ▸ hxS)
            have hny : y ≠ q := fun h => hq (h ▸ hyS)
            simp only [ρ', Function.update_of_ne hnx, Function.update_of_ne hny] at hEq
            exact hInj x hxS y hyS hEq
        obtain ⟨f, hAgree, hFail⟩ := ih c S' ρ' hCard' hNZ' hInj'
        have hfq : f q = c := by simpa [ρ'] using hAgree q (Finset.mem_insert_self q S)
        refine ⟨f, fun x hx => ?_, ?_⟩
        · have hne : x ≠ q := fun h => hq (h ▸ hx)
          simpa [ρ', Function.update_of_ne hne] using hAgree x (Finset.mem_insert_of_mem hx)
        · simp only [QueryAlg.eval, hfq]
          exact hFail
  obtain ⟨f, _, hFail⟩ := hAdv alg ∅ (fun _ => zero) (by simp; omega)
    (fun _ h => absurd h (Finset.notMem_empty _))
    (fun _ h => absurd h (Finset.notMem_empty _))
  exact hFail (hcorr ⟨f⟩)

/-- Canonical `EOLInstance (Fin (N + 1))` induced by a simple directed chain `ch` starting at
`0` (of length `≥ 2`) with all vertices outside `ch` isolated. -/
def chainEOL {N : ℕ} (ch : List (Fin (N + 1))) (hLen : 2 ≤ ch.length)
    (hHead : ch.head? = some ⟨0, Nat.succ_pos N⟩) (hNodup : ch.Nodup) :
    EOLInstance (Fin (N + 1)) :=
  let nextOf (v : Fin (N + 1)) : Fin (N + 1) :=
    let idx := ch.idxOf v
    if h : idx + 1 < ch.length then ch[idx + 1] else v
  let prevOf (v : Fin (N + 1)) : Fin (N + 1) :=
    let idx := ch.idxOf v
    if h : 0 < idx ∧ idx < ch.length then ch[idx - 1] else v
  let zero : Fin (N + 1) := ⟨0, Nat.succ_pos N⟩
  have hCh0 : ch[0]'(by omega) = zero := by
    cases ch with
    | nil => simp at hLen
    | cons a as => simp at hHead ⊢; exact hHead
  have hIdx0 : ch.idxOf zero = 0 := by
    rw [← hCh0]
    exact hNodup.idxOf_getElem 0 (by omega)
  { succ := nextOf
    pred := prevOf
    source := zero
    succ_source_ne := by
      have h1 : nextOf zero = ch[1]'(by omega) := by
        simp [nextOf, hIdx0, show 1 < ch.length by omega]
      rw [h1, ← hCh0]
      intro hEq
      have := (List.Nodup.getElem_inj_iff hNodup).mp hEq
      omega
    pred_succ_source := by
      have h1 : nextOf zero = ch[1]'(by omega) := by
        simp [nextOf, hIdx0, show 1 < ch.length by omega]
      have hIdx1 : ch.idxOf (ch[1]'(by omega)) = 1 :=
        hNodup.idxOf_getElem 1 (by omega)
      simp [prevOf, h1, hIdx1, hCh0, show 1 < ch.length by omega]
    source_no_pred := Or.inl (by simp [prevOf, hIdx0]) }

private lemma idxOf_eq_len_of_notMem {α : Type*} [BEq α] [LawfulBEq α] {l : List α} {a : α}
    (h : a ∉ l) : l.idxOf a = l.length :=
  le_antisymm List.idxOf_le_length (Nat.le_of_not_lt fun hlt => h (List.idxOf_lt_length_iff.mp hlt))

private lemma chainEOL_hasEdge_iff {N : ℕ} (ch : List (Fin (N + 1))) (hLen : 2 ≤ ch.length)
    (hHead : ch.head? = some ⟨0, Nat.succ_pos N⟩) (hNodup : ch.Nodup)
    (u v : Fin (N + 1)) :
    (chainEOL ch hLen hHead hNodup).hasEdge u v ↔
      ∃ i : ℕ, ∃ hi : i + 1 < ch.length, u = ch[i]'(by omega) ∧ v = ch[i + 1]'hi := by
  constructor
  · rintro ⟨hne, hsucc, _⟩
    dsimp only [chainEOL] at hsucc
    split_ifs at hsucc with hlt
    · have huMem : u ∈ ch := by
        by_contra hnot
        have : ch.idxOf u = ch.length := idxOf_eq_len_of_notMem hnot
        omega
      refine ⟨ch.idxOf u, hlt, ?_, hsucc.symm⟩
      exact (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr huMem)).symm
    · exact absurd hsucc hne
  · rintro ⟨i, hi, rfl, rfl⟩
    have hIdxI : ch.idxOf (ch[i]'(by omega)) = i := hNodup.idxOf_getElem i (by omega)
    have hIdxI1 : ch.idxOf (ch[i + 1]'hi) = i + 1 := hNodup.idxOf_getElem (i + 1) hi
    refine ⟨?_, ?_, ?_⟩
    · intro hEq
      have := (List.Nodup.getElem_inj_iff hNodup).mp hEq
      omega
    · simp [chainEOL, hIdxI, hi]
    · simp [chainEOL, hIdxI1, hi]

private lemma chainEOL_unique_sol {N : ℕ} (ch : List (Fin (N + 1))) (hLen : 2 ≤ ch.length)
    (hHead : ch.head? = some ⟨0, Nat.succ_pos N⟩) (hNodup : ch.Nodup)
    (v : Fin (N + 1)) (hv : IsEOLSolution (chainEOL ch hLen hHead hNodup) v) :
    v = ch[ch.length - 1]'(by omega) := by
  have hCh0 : ch[0]'(by omega) = ⟨0, Nat.succ_pos N⟩ := by
    cases ch with
    | nil => simp at hLen
    | cons a as => simp at hHead ⊢; exact hHead
  rcases hv.2 with ⟨⟨w, hw⟩, hnoIn⟩ | ⟨⟨u, hu⟩, hnoOut⟩
  · exfalso
    rw [chainEOL_hasEdge_iff] at hw
    obtain ⟨i, hi, rfl, _⟩ := hw
    match i with
    | 0 => exact hv.1 hCh0
    | k + 1 =>
      have hin : (chainEOL ch hLen hHead hNodup).hasEdge (ch[k]'(by omega)) (ch[k + 1]'(by omega)) :=
        (chainEOL_hasEdge_iff ch hLen hHead hNodup _ _).mpr ⟨k, by omega, rfl, rfl⟩
      exact hnoIn _ hin
  · rw [chainEOL_hasEdge_iff] at hu
    obtain ⟨i, hi, _, rfl⟩ := hu
    by_cases hlast : i + 1 = ch.length - 1
    · congr 1
    · exfalso
      have hi2 : i + 1 + 1 < ch.length := by omega
      have hout : (chainEOL ch hLen hHead hNodup).hasEdge (ch[i + 1]'hi) (ch[i + 1 + 1]'hi2) :=
        (chainEOL_hasEdge_iff ch hLen hHead hNodup _ _).mpr ⟨i + 1, hi2, rfl, rfl⟩
      exact hnoOut _ hout

/-- `[PROVED]` **Deterministic Query Lower Bound for `EndOfTheLine` (`PPAD`):**
Every deterministic adaptive black-box algorithm that queries `v ↦ (I.succ v, I.pred v)` and
solves `EOLInstance (Fin (N + 1))` (with distinguished source `0`) must make at least `N - 1`
queries. -/
theorem eol_det_query_lb {N d : ℕ}
    (alg : QueryAlg (Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1)) d)
    (hcorr : ∀ I : EOLInstance (Fin (N + 1)),
      I.source = ⟨0, Nat.succ_pos N⟩ → IsEOLSolution I (alg.eval (fun v => (I.succ v, I.pred v)))) :
    N - 1 ≤ d := by
  by_contra hlt
  push Not at hlt
  let zero : Fin (N + 1) := ⟨0, Nat.succ_pos N⟩
  have hAdv : ∀ {k : ℕ}
      (t : QueryAlg (Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1)) k)
      (iso : Finset (Fin (N + 1))) (ch : List (Fin (N + 1))),
      iso.card + ch.length + k ≤ N - 1 →
      ch.head? = some zero →
      ch.Nodup →
      (∀ x ∈ iso, x ∉ ch) →
      ∃ ch' : List (Fin (N + 1)), ∃ (hLen' : 2 ≤ ch'.length)
        (hHead' : ch'.head? = some zero) (hNodup' : ch'.Nodup),
        ch <+: ch' ∧
        (∀ x ∈ iso, x ∉ ch') ∧
        ¬ IsEOLSolution (chainEOL ch' hLen' hHead' hNodup')
          (t.eval (fun v =>
            ((chainEOL ch' hLen' hHead' hNodup').succ v,
             (chainEOL ch' hLen' hHead' hNodup').pred v))) := by
    intro k t
    induction t with
    | @done k' ans =>
      intro iso ch hCard hHead hNodup hDisj
      have hChPos : 1 ≤ ch.length := by
        cases ch with
        | nil => simp at hHead
        | cons _ _ => simp
      let used := iso ∪ ch.toFinset
      have hUsedCard : used.card ≤ iso.card + ch.length := by
        calc (iso ∪ ch.toFinset).card
            ≤ iso.card + ch.toFinset.card := Finset.card_union_le _ _
          _ ≤ iso.card + ch.length := Nat.add_le_add_left ch.toFinset_card_le _
      let free := Finset.univ \ used
      have hFreeCard : 2 ≤ free.card := by
        have hSub := Finset.le_card_sdiff used (Finset.univ : Finset (Fin (N + 1)))
        rw [Finset.card_univ, Fintype.card_fin] at hSub
        dsimp only [free]
        have hN : 2 ≤ N := by omega
        omega
      obtain ⟨w₁, hw₁, w₂, hw₂, hwne⟩ := Finset.one_lt_card.mp (by omega : 1 < free.card)
      have hw₁Not : w₁ ∉ iso ∧ w₁ ∉ ch := by
        have hm := (Finset.mem_sdiff.mp hw₁).2
        simp only [used, Finset.mem_union, List.mem_toFinset, not_or] at hm
        exact hm
      have hw₂Not : w₂ ∉ iso ∧ w₂ ∉ ch := by
        have hm := (Finset.mem_sdiff.mp hw₂).2
        simp only [used, Finset.mem_union, List.mem_toFinset, not_or] at hm
        exact hm
      by_cases hCh2 : 2 ≤ ch.length
      · by_cases hEqLast : ans = ch[ch.length - 1]'(by omega)
        · let ch' := ch ++ [w₁]
          have hLen' : 2 ≤ ch'.length := by simp [ch']; omega
          have hHead' : ch'.head? = some zero := by
            cases ch with
            | nil => simp at hHead
            | cons a as => simpa [ch'] using hHead
          have hNodup' : ch'.Nodup := by
            rw [List.nodup_append]
            exact ⟨hNodup, List.nodup_singleton w₁, fun x hx y hy hxy => by
              simp only [List.mem_singleton] at hy; subst hy; subst hxy; exact hw₁Not.2 hx⟩
          refine ⟨ch', hLen', hHead', hNodup', ⟨[w₁], rfl⟩, ?_, ?_⟩
          · intro x hx hx'
            rcases List.mem_append.mp hx' with hxc | hxw
            · exact hDisj x hx hxc
            · simp only [List.mem_singleton] at hxw
              exact hw₁Not.1 (hxw ▸ hx)
          · intro hsol
            have hUniq := chainEOL_unique_sol ch' hLen' hHead' hNodup' ans hsol
            have hLast' : ch'[ch'.length - 1]'(by omega) = w₁ := by
              simp [ch']
            rw [hLast'] at hUniq
            have : w₁ ∈ ch := by
              rw [← hUniq, hEqLast]
              exact List.getElem_mem (by omega)
            exact hw₁Not.2 this
        · refine ⟨ch, hCh2, hHead, hNodup, List.prefix_refl ch, hDisj, ?_⟩
          intro hsol
          exact hEqLast (chainEOL_unique_sol ch hCh2 hHead hNodup ans hsol)
      · -- `ch.length = 1`, so pick `w ∈ {w₁, w₂}` with `w ≠ ans`
        have hPick : ∃ w : Fin (N + 1), w ∉ iso ∧ w ∉ ch ∧ w ≠ ans := by
          by_cases h1 : w₁ ≠ ans
          · exact ⟨w₁, hw₁Not.1, hw₁Not.2, h1⟩
          · exact ⟨w₂, hw₂Not.1, hw₂Not.2, fun h2 => hwne (by rw [not_not.mp h1, h2])⟩
        obtain ⟨w, hwIso, hwCh, hwAns⟩ := hPick
        let ch' := ch ++ [w]
        have hLen' : 2 ≤ ch'.length := by simp [ch']; omega
        have hHead' : ch'.head? = some zero := by
          cases ch with
          | nil => simp at hHead
          | cons a as => simpa [ch'] using hHead
        have hNodup' : ch'.Nodup := by
          rw [List.nodup_append]
          exact ⟨hNodup, List.nodup_singleton w, fun x hx y hy hxy => by
            simp only [List.mem_singleton] at hy; subst hy; subst hxy; exact hwCh hx⟩
        refine ⟨ch', hLen', hHead', hNodup', ⟨[w], rfl⟩, ?_, ?_⟩
        · intro x hx hx'
          rcases List.mem_append.mp hx' with hxc | hxw
          · exact hDisj x hx hxc
          · simp only [List.mem_singleton] at hxw
            exact hwIso (hxw ▸ hx)
        · intro hsol
          have hUniq := chainEOL_unique_sol ch' hLen' hHead' hNodup' ans hsol
          have hLast' : ch'[ch'.length - 1]'(by omega) = w := by
            simp [ch']
          rw [hLast'] at hUniq
          exact hwAns hUniq.symm
    | @query k' q next ih =>
      intro iso ch hCard hHead hNodup hDisj
      have hChPos : 1 ≤ ch.length := by
        cases ch with
        | nil => simp at hHead
        | cons _ _ => simp
      by_cases hqIso : q ∈ iso
      · obtain ⟨ch', hLen', hHead', hNodup', hPref, hDisj', hFail⟩ :=
          ih (q, q) iso ch (by omega) hHead hNodup hDisj
        have hqNotCh' : q ∉ ch' := hDisj' q hqIso
        have hIdx : ch'.idxOf q = ch'.length := idxOf_eq_len_of_notMem hqNotCh'
        have hAns : ((chainEOL ch' hLen' hHead' hNodup').succ q,
            (chainEOL ch' hLen' hHead' hNodup').pred q) = (q, q) := by
          simp [chainEOL, hIdx]
        refine ⟨ch', hLen', hHead', hNodup', hPref, hDisj', ?_⟩
        simpa [QueryAlg.eval, hAns] using hFail
      · by_cases hqDL : q ∈ ch.dropLast
        · obtain ⟨i, hi, hGet⟩ := List.getElem_of_mem hqDL
          simp only [List.length_dropLast] at hi
          have hqi : ch[i]'(by omega) = q := (List.getElem_dropLast (by simp [hi])).symm.trans hGet
          let sVal : Fin (N + 1) := ch[i + 1]'(by omega)
          let pVal : Fin (N + 1) := if hp : 0 < i then ch[i - 1]'(by omega) else q
          obtain ⟨ch', hLen', hHead', hNodup', hPref, hDisj', hFail⟩ :=
            ih (sVal, pVal) iso ch (by omega) hHead hNodup hDisj
          rcases hPref with ⟨extra, rfl⟩
          have hGetApp : (ch ++ extra)[i]'(by simp; omega) = q := by
            rw [List.getElem_append_left (by omega), hqi]
          have hGetApp1 : (ch ++ extra)[i + 1]'(by simp; omega) = sVal :=
            List.getElem_append_left (by omega)
          have hIdx : (ch ++ extra).idxOf q = i := by
            rw [← hGetApp]
            exact hNodup'.idxOf_getElem i (by simp; omega)
          have hAns : ((chainEOL (ch ++ extra) hLen' hHead' hNodup').succ q,
              (chainEOL (ch ++ extra) hLen' hHead' hNodup').pred q) = (sVal, pVal) := by
            have hLt1 : i + 1 < (ch ++ extra).length := by simp; omega
            have hLt0 : i < (ch ++ extra).length := by simp; omega
            simp only [chainEOL, hIdx, hLt1, hLt0, ↓reduceDIte, and_true, hGetApp1]
            congr 1
            dsimp only [pVal]
            split_ifs with hp
            · exact List.getElem_append_left (by omega)
            · rfl
          refine ⟨ch ++ extra, hLen', hHead', hNodup', ⟨extra, rfl⟩, hDisj', ?_⟩
          simpa [QueryAlg.eval, hAns] using hFail
        · by_cases hqLast : q ∈ ch
          · -- `q` is the current tail of `ch`: extend `ch` by a fresh vertex `w`
            let used := iso ∪ ch.toFinset
            have hUsedCard : used.card ≤ iso.card + ch.length := by
              calc (iso ∪ ch.toFinset).card
                  ≤ iso.card + ch.toFinset.card := Finset.card_union_le _ _
                _ ≤ iso.card + ch.length := Nat.add_le_add_left ch.toFinset_card_le _
            let free := Finset.univ \ used
            have hFreePos : 0 < free.card := by
              have hSub := Finset.le_card_sdiff used (Finset.univ : Finset (Fin (N + 1)))
              rw [Finset.card_univ, Fintype.card_fin] at hSub
              dsimp only [free]
              have hN : 2 ≤ N := by omega
              omega
            obtain ⟨w, hw⟩ := Finset.card_pos.mp hFreePos
            have hwNot : w ∉ iso ∧ w ∉ ch := by
              have hm := (Finset.mem_sdiff.mp hw).2
              simp only [used, Finset.mem_union, List.mem_toFinset, not_or] at hm
              exact hm
            let i := ch.length - 1
            have hqi : ch[i]'(by omega) = q := by
              obtain ⟨j, hj, hgj⟩ := List.getElem_of_mem hqLast
              have hjEq : j = i := by
                by_contra hne
                have hjDL : j < ch.dropLast.length := by simp; omega
                apply hqDL
                rw [← hgj, ← List.getElem_dropLast hjDL]
                exact List.getElem_mem hjDL
              simpa [hjEq] using hgj
            let ch₁ := ch ++ [w]
            have hHead₁ : ch₁.head? = some zero := by
              cases ch with
              | nil => simp at hHead
              | cons a as => simpa [ch₁] using hHead
            have hNodup₁ : ch₁.Nodup := by
              rw [List.nodup_append]
              exact ⟨hNodup, List.nodup_singleton w, fun x hx y hy hxy => by
                simp only [List.mem_singleton] at hy; subst hy; subst hxy; exact hwNot.2 hx⟩
            have hDisj₁ : ∀ x ∈ iso, x ∉ ch₁ := by
              intro x hx hx1
              rcases List.mem_append.mp hx1 with hxc | hxw
              · exact hDisj x hx hxc
              · simp only [List.mem_singleton] at hxw
                exact hwNot.1 (hxw ▸ hx)
            let pVal : Fin (N + 1) := if hp : 0 < i then ch[i - 1]'(by omega) else q
            obtain ⟨ch', hLen', hHead', hNodup', hPref, hDisj', hFail⟩ :=
              ih (w, pVal) iso ch₁ (by simp [ch₁]; omega) hHead₁ hNodup₁ hDisj₁
            rcases hPref with ⟨extra, rfl⟩
            have hGetApp : (ch₁ ++ extra)[i]'(by simp [ch₁]; omega) = q := by
              rw [List.getElem_append_left (by simp [ch₁]; omega),
                List.getElem_append_left (by omega), hqi]
            have hGetApp1 : (ch₁ ++ extra)[i + 1]'(by simp [ch₁]; omega) = w := by
              rw [List.getElem_append_left (by simp [ch₁]; omega)]
              have : i + 1 = ch.length := by omega
              simp [ch₁, this]
            have hIdx : (ch₁ ++ extra).idxOf q = i := by
              rw [← hGetApp]
              exact hNodup'.idxOf_getElem i (by simp [ch₁]; omega)
            have hAns : ((chainEOL (ch₁ ++ extra) hLen' hHead' hNodup').succ q,
                (chainEOL (ch₁ ++ extra) hLen' hHead' hNodup').pred q) = (w, pVal) := by
              have hLt1 : i + 1 < (ch₁ ++ extra).length := by simp [ch₁]; omega
              have hLt0 : i < (ch₁ ++ extra).length := by simp [ch₁]; omega
              simp only [chainEOL, hIdx, hLt1, hLt0, ↓reduceDIte, and_true, hGetApp1]
              congr 1
              dsimp only [pVal]
              split_ifs with hp
              · rw [List.getElem_append_left (by simp [ch₁]; omega),
                  List.getElem_append_left (by omega)]
              · rfl
            refine ⟨ch₁ ++ extra, hLen', hHead', hNodup',
              ⟨w :: extra, by simp [ch₁, List.append_assoc]⟩, hDisj', ?_⟩
            simpa [QueryAlg.eval, hAns] using hFail
          · -- `q` is fresh and outside `ch`: isolate `q`
            let iso' := insert q iso
            have hCard' : iso'.card + ch.length + k' ≤ N - 1 := by
              rw [Finset.card_insert_of_notMem hqIso]; omega
            have hDisj' : ∀ x ∈ iso', x ∉ ch := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hxi
              · exact hqLast
              · exact hDisj x hxi
            obtain ⟨ch', hLen', hHead', hNodup', hPref, hDisjOut, hFail⟩ :=
              ih (q, q) iso' ch hCard' hHead hNodup hDisj'
            have hqNotCh' : q ∉ ch' := hDisjOut q (Finset.mem_insert_self q iso)
            have hIdx : ch'.idxOf q = ch'.length := idxOf_eq_len_of_notMem hqNotCh'
            have hAns : ((chainEOL ch' hLen' hHead' hNodup').succ q,
                (chainEOL ch' hLen' hHead' hNodup').pred q) = (q, q) := by
              simp [chainEOL, hIdx]
            refine ⟨ch', hLen', hHead', hNodup', hPref,
              fun x hx => hDisjOut x (Finset.mem_insert_of_mem hx), ?_⟩
            simpa [QueryAlg.eval, hAns] using hFail
  obtain ⟨ch', hLen', hHead', hNodup', _, _, hFail⟩ :=
    hAdv alg ∅ [zero] (by simp; omega) rfl (List.nodup_singleton zero)
      (fun _ h => absurd h (Finset.notMem_empty _))
  exact hFail (hcorr (chainEOL ch' hLen' hHead' hNodup') rfl)

end QueryLowerBounds

/-! ## Section 6: Concrete Finite Witnesses -/

section ConcreteWitnesses

open ConcretePolynomialHierarchy

/-- `[PROVED]` Trivial `TotalSearchProblem` witnessing that `InTFNP` and `InFP` are inhabited. -/
noncomputable def trivialTotalSearch : TotalSearchProblem where
  rel _ := true
  bound := 0
  total _ := ⟨[], by simp, rfl⟩

/-- `[PROVED]` `trivialTotalSearch` belongs to both `TFNP` and `FP`. -/
theorem trivialTotalSearch_inTFNP_and_inFP :
    InTFNP trivialTotalSearch ∧ InFP trivialTotalSearch := by
  constructor
  · exact isPolyTime_pairBits_to_prod (concretePolyPredClass.const_mem true)
  · exact ⟨fun _ => [], concretePolyPredClass.const_fun [], fun _ => ⟨by simp, rfl⟩⟩

/-- `[PROVED]` Concrete `EOLInstance (Fin 4)` forming the path `0 → 1 → 2 → 3` with unique
end-of-line solution `3`. -/
def eol_witness_4 : EOLInstance (Fin 4) where
  succ := fun
    | 0 => 1
    | 1 => 2
    | 2 => 3
    | 3 => 3
  pred := fun
    | 0 => 0
    | 1 => 0
    | 2 => 1
    | 3 => 2
  source := 0
  succ_source_ne := by decide
  pred_succ_source := by decide
  source_no_pred := Or.inl rfl

/-- `[PROVED]` Verification of `eol_witness_4`: vertex `3` is a sink (and valid `PPAD` solution),
and `eol_total` holds. -/
theorem eol_witness_4_spec :
    IsEOLSSolution eol_witness_4 3 ∧
    IsEOLSolution eol_witness_4 3 ∧
    (∃ v : Fin 4, IsEOLSolution eol_witness_4 v) := by
  have hsink : IsEOLSSolution eol_witness_4 3 := by
    refine ⟨⟨2, by decide, by decide, by decide⟩, fun w hw => ?_⟩
    fin_cases w <;> simp [EOLInstance.hasEdge, eol_witness_4] at hw
  exact ⟨hsink, ⟨by decide, Or.inr hsink⟩, eol_total eol_witness_4⟩

/-- `[PROVED]` Concrete `PigeonInstance 3` on `Fin 4` missing `0` (`0↦1, 1↦2, 2↦3, 3↦1`) with
collision `(0, 3)`. -/
def pigeon_witness_3 : PigeonInstance 3 where
  f := fun
    | 0 => 1
    | 1 => 2
    | 2 => 3
    | 3 => 1

/-- `[PROVED]` Verification of `pigeon_witness_3`: `(0, 3)` is a collision witness and
`pigeon_total` holds. -/
theorem pigeon_witness_3_spec :
    IsPigeonSolution pigeon_witness_3 (0, 3) ∧
    (∃ p : Fin 4 × Fin 4, IsPigeonSolution pigeon_witness_3 p) :=
  ⟨Or.inr ⟨by decide, by decide⟩, pigeon_total pigeon_witness_3⟩

/-- `[PROVED]` Concrete `SpernerColoring 2` on the `2 × 2` grid (`Fin 3 × Fin 3`). -/
def sperner_witness_2 : SpernerColoring 2 where
  hm := by decide
  color := fun (i, j) =>
    match i.1, j.1 with
    | 0, 0 => 0
    | 1, 0 => 0
    | 2, 0 => 1
    | 0, 1 => 0
    | 1, 1 => 2
    | 2, 1 => 1
    | 0, 2 => 2
    | 1, 2 => 2
    | _, _ => 2
  bottom_ne_two := by intro i; fin_cases i <;> decide
  left_ne_one := by intro j; fin_cases j <;> decide
  right_ne_zero := by intro j; fin_cases j <;> decide
  top_ne_one := by intro i; fin_cases i <;> decide

/-- `[PROVED]` Verification of `sperner_witness_2`: triangle `(1, 0, true)` with vertices
`(1, 0)↦0, (2, 1)↦1, (1, 1)↦2` is trichromatic, and `sperner2D_total_via_ppad` produces a
trichromatic triangle. -/
theorem sperner_witness_2_spec :
    IsTrichromatic sperner_witness_2.color (1, 0, true) ∧
    (∃ t : GridTri 2 2, IsTrichromatic sperner_witness_2.color t) := by
  refine ⟨?_, sperner2D_total_via_ppad sperner_witness_2⟩
  unfold IsTrichromatic triVerts
  decide

/-- `[PROVED]` Concrete Thomason lollipop witness on the 3-regular complete graph `K₄`
(`⊤ : SimpleGraph (Fin 4)`): edge `(0, 1)`, initial Hamiltonian cycle `0-1-2-3-0`, yielding a
second Hamiltonian cycle through `(0, 1)` with a strictly distinct undirected edge set. -/
theorem thomason_K4_witness :
    let G : SimpleGraph (Fin 4) := ⊤
    let p₀ : LollipopPath G 0 1 4 (by decide) :=
      ⟨Equiv.refl (Fin 4), rfl, rfl, fun i hi => by
        show (i : Fin 4) ≠ ⟨i.1 + 1, hi⟩
        intro h; have := congrArg Fin.val h; dsimp at this; omega⟩
    ∃ p₁ : LollipopPath G 0 1 4 (by decide),
      p₁ ≠ p₀ ∧ p₁.IsCycle ∧ p₁.cycleEdges ≠ p₀.cycleEdges := by
  let G : SimpleGraph (Fin 4) := ⊤
  have hreg : ∀ w : Fin 4, G.degree w = 3 := fun w => by
    fin_cases w <;> decide
  let p₀ : LollipopPath G 0 1 4 (by decide) :=
    ⟨Equiv.refl (Fin 4), rfl, rfl, fun i hi => by
      show (i : Fin 4) ≠ ⟨i.1 + 1, hi⟩
      intro h; have := congrArg Fin.val h; dsimp at this; omega⟩
  have hp₀ : p₀.IsCycle := by
    unfold LollipopPath.IsCycle
    decide
  exact thomason_second_ham_cycle G hreg (by decide) p₀ hp₀

/-- `[PROVED]` Concrete `LocalMaxCut` witness on `K₃` bridging `localMaxCutToPLS` directly to
`ApproximationHardness.IsLocalOptCut` and the `1/2`-approximation bound. -/
theorem localMaxCut_witness_K3 :
    let G : SimpleGraph (Fin 3) := ⊤
    ∃ S : Fin 3 → Bool,
      IsWeightedLocalOptCut G (fun _ _ => (1 : ℤ)) S ∧
      ApproximationHardness.IsLocalOptCut G S ∧
      ApproximationHardness.dirEdgeCount G ≤ 2 * ApproximationHardness.cutDirEdgeCount G S := by
  let G : SimpleGraph (Fin 3) := ⊤
  obtain ⟨S, hS⟩ := pls_total (localMaxCutToPLS G (fun _ _ => (1 : ℤ)) (fun _ => false))
  have hw := (localMaxCutToPLS_sol_iff G _ _ S).mp hS
  have hhalf := unweighted_localMaxCut_via_pls_half_approx G _ S hS
  exact ⟨S, hw, hhalf.1, hhalf.2⟩

end ConcreteWitnesses

end ComplexityTheory.TotalSearchTFNP

