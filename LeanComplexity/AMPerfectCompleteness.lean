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

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Pairing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Fürer–Goldreich–Mansour–Sipser–Zachos (1989) `AM` Perfect Completeness (`[PROVED]`, `[OPEN]`)

This file formalizes the classic perfect-completeness theorem of Fürer, Goldreich, Mansour,
Sipser, and Zachos (1989) for two-round public-coin Arthur–Merlin protocols (`AM`) against
concrete Mathlib polynomial-time multi-stack Turing machines (`Turing.TM2ComputableInPolyTime`):
every language `L ∈ AM` possesses a polynomial-time verifier `V₁` and coin-length polynomial `p₁`
achieving **perfect completeness** (`goodCoins V₁ x (p₁.eval |x|) = 2 ^ (p₁.eval |x|)` whenever
`L x = true`) while preserving soundness at most `1 / 3` whenever `L x = false`.

## Construction and Proof Architecture

1. **Concrete `FinTM2` Polynomial-Time Combinator Library (`BitEnc`, `PolyTime`)**:
   - Builds compositional closure of `Turing.TM2ComputableInPolyTime` under sequential
     composition, product pairing, conditional branching, and polynomially bounded iteration,
     with explicit stack-growth bounds (`output_length_le`).
   - Constructs concrete binary arithmetic in polynomial time: addition (`polyTime_natAdd`),
     comparison (`polyTime_natLt`), subtraction (`polyTime_natSub`), multiplication
     (`polyTime_natMul`), integer square root (`polyTime_natSqrt`), Cantor pairing and
     unpairing (`polyTime_natPair`, `polyTime_natUnpair`), unary polynomial evaluation,
     bit-slicing, and bitwise XOR (`polyTime_natXor`).

2. **FGMZS Amplified Verifier (`vFgmzs`, `pFgmzs`, `inP_vFgmzs`)**:
   - Given a polynomial-time verifier `V` and coin polynomial `p`, sets `m = p.eval |x|`,
     `t = 12 * (m + 4)`, `m' = (2 * t + 1) * m`, and `k = m' + 2`.
   - Defines the majority-amplified verifier `vAmp` over `(2 * t + 1)` parallel `m`-bit slices
     and the XOR-shift-covered verifier `vFgmzs p V`, in which Merlin sends a single `m'`-bit
     shift `s` together with `k` witness blocks so that `vAmp` accepts on `R_j ^^^ s` for all
     `j < k` (handling the degenerate `m = 0` case directly).
   - Proves `inP_vFgmzs : InP V → InP (vFgmzs p V)` via the concrete `FinTM2` library.

3. **Majority Amplification and XOR Covering (`majority_amplification`, `fgmzs_correct`)**:
   - Proves exponential error reduction by `(2 * t + 1)`-fold majority voting: if at most `1/3`
     of coins are bad, then `9^t * |badMajSet| ≤ 8^t * |α|^(2t+1)`.
   - Applies the probabilistic/counting method over `k` random shifts in `Fin (2 ^ m')` (using
     the XOR bijection `xorFin` and base-`2^w` packing `packEquiv`) to guarantee that for every
     `L x = true` there exists a shift `s` covering all `R_0, …, R_{k-1}` simultaneously
     (perfect completeness), while a union bound over all `2^m'` shifts keeps soundness `≤ 1/3`
     whenever `L x = false`.
   - Combines `inP_vFgmzs` and `fgmzs_correct` to prove `fgmzs_am_perfect_completeness` and the
     resulting `Π₂` verifier characterization `am_pi2_characterization`.

4. **Concrete Expressivity Witnesses**:
   - Proves that the non-constant parity language `parityLang x := decide (x % 2 = 1)` lies in
     both `InP` and `InAM` (using a genuine coin-using protocol with `p = Polynomial.C 1`),
     and verifies exact `goodCoins` evaluations on concrete non-trivial verifiers.

## Epistemic Status and Scope

- **`[PROVED]`**: Fürer–Goldreich–Mansour–Sipser–Zachos (1989) `AM` perfect completeness
  (`fgmzs_am_perfect_completeness`, `fgmzs_correct`, `inP_vFgmzs`), the implied `AM ⊆ Π₂`
  verifier characterization (`am_pi2_characterization`), concrete `FinTM2` polynomial-time
  binary arithmetic (`polyTime_natSqrt`, `polyTime_natPair`, `polyTime_natUnpair`,
  `polyTime_natXor`), majority amplification (`majority_amplification`), XOR shift covering,
  and concrete expressivity witnesses.
- **`[OPEN]`**: Unconditional derandomization of `AM` — including `AM = NP` and even the
  unconditional inclusion `AM ⊆ Σ₂` without unproven circuit-lower-bound hypotheses — remains
  open. Nothing in this file claims to resolve `AM = NP` or unconditional `AM ⊆ Σ₂`.

## References

- Martin Fürer, Oded Goldreich, Yishay Mansour, Michael Sipser, and Stathis Zachos.
  *On Completeness and Soundness in Interactive Proof Systems*.
  Advances in Computing Research, 5:429–442, 1989.
- László Babai. *Trading Group Theory for Randomness*.
  In Proceedings of the 17th Annual ACM Symposium on Theory of Computing (STOC),
  pages 421–429, 1985.
- Sanjeev Arora and Boaz Barak. *Computational Complexity: A Modern Approach*.
  Cambridge University Press, 2009 (Chapter 8: Interactive Proofs).
-/

@[expose] public section

namespace ComplexityTheory.AMPerfectCompleteness

open Turing Computability

/-- `L ∈ P`: `L : ℕ → Bool` is computable in deterministic polynomial time by a Mathlib `FinTM2`
under the standard binary encodings `encodingNatBool` and `encodingBoolBool`. -/
def InP (L : ℕ → Bool) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode L)

open scoped Classical in
/-- Number of Arthur coin strings `r < 2 ^ m` for which Merlin has an accepting reply `y < 2 ^ m`
satisfying `V (Nat.pair x (Nat.pair r y)) = true`. -/
noncomputable def goodCoins (V : ℕ → Bool) (x m : ℕ) : ℕ :=
  ((Finset.range (2 ^ m)).filter fun r =>
    ∃ y ∈ Finset.range (2 ^ m), V (Nat.pair x (Nat.pair r y)) = true).card

/-- `L ∈ AM`: two-round public-coin Arthur–Merlin class with completeness `≥ 2 / 3` and
soundness `≤ 1 / 3` over polynomial-length Arthur coins and Merlin replies. -/
def InAM (L : ℕ → Bool) : Prop :=
  ∃ (p : Polynomial ℕ) (V : ℕ → Bool), InP V ∧ ∀ x : ℕ,
    (L x = true → 2 * 2 ^ p.eval (encodeNat x).length ≤
        3 * goodCoins V x (p.eval (encodeNat x).length)) ∧
    (L x = false → 3 * goodCoins V x (p.eval (encodeNat x).length) ≤
        2 ^ p.eval (encodeNat x).length)

/-! ### Part 1: Basic execution & polynomial helpers -/

lemma rIn_single {σ : Type} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    ∃ n ≤ 1, (flip bind f)^[n] (some a) = some b :=
  ⟨1, le_rfl, h⟩

lemma rIn_trans {σ : Type} {f : σ → Option σ} {a b c : σ} {N₁ N₂ : ℕ}
    (h1 : ∃ n ≤ N₁, (flip bind f)^[n] (some a) = some b)
    (h2 : ∃ m ≤ N₂, (flip bind f)^[m] (some b) = some c) :
    ∃ k ≤ N₁ + N₂, (flip bind f)^[k] (some a) = some c := by
  obtain ⟨n, hn, h1⟩ := h1
  obtain ⟨m, hm, h2⟩ := h2
  refine ⟨m + n, by omega, ?_⟩
  rw [Function.iterate_add_apply, h1, h2]

lemma rIn_mono {σ : Type} {f : σ → Option σ} {a b : σ} {N₁ N₂ : ℕ}
    (h : ∃ n ≤ N₁, (flip bind f)^[n] (some a) = some b) (hle : N₁ ≤ N₂) :
    ∃ n ≤ N₂, (flip bind f)^[n] (some a) = some b := by
  obtain ⟨n, hn, he⟩ := h
  exact ⟨n, hn.trans hle, he⟩

lemma eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

/-! ### Part 2: Bitstring encodings and `PolyTime` -/

def delimit : List Bool → List Bool
  | [] => [false]
  | b :: l => true :: b :: delimit l

lemma length_delimit (l : List Bool) : (delimit l).length = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [delimit, List.length_cons, ih]
    omega

class BitEnc (α : Type) where
  enc : α → List Bool

export BitEnc (enc)

instance : BitEnc (List Bool) where
  enc := id

instance : BitEnc ℕ where
  enc := encodeNat

instance : BitEnc Bool where
  enc := encodeBool

instance {α β : Type} [BitEnc α] [BitEnc β] : BitEnc (α × β) where
  enc p := delimit (enc p.1) ++ enc p.2

def PolyTime {α β : Type} [BitEnc α] [BitEnc β] (f : α → β) : Prop :=
  Nonempty (TM2ComputableInPolyTime (enc (α := α)) (enc (α := β)) f)

lemma inP_iff_polyTime (V : ℕ → Bool) : InP V ↔ PolyTime V := Iff.rfl

lemma polyTime_id {α : Type} [BitEnc α] : PolyTime (id : α → α) :=
  ⟨Turing.idComputableInPolyTime (enc (α := α))⟩

lemma polyTime_of_eq {α β : Type} [BitEnc α] [BitEnc β] {f g : α → β}
    (hg : PolyTime g) (h : ∀ a, f a = g a) : PolyTime f := by
  have hfg : f = g := funext h
  rw [hfg]
  exact hg

lemma polyTime_of_enc_eq {α β : Type} [BitEnc α] [BitEnc β] {f : α → β}
    {g : List Bool → List Bool} (hg : PolyTime g)
    (heq : ∀ a, enc (f a) = g (enc a)) : PolyTime f := by
  obtain ⟨H⟩ := hg
  refine ⟨{ tm := H.tm
            inputAlphabet := H.inputAlphabet
            outputAlphabet := H.outputAlphabet
            time := H.time
            outputsFun := fun a => ?_ }⟩
  have h := H.outputsFun (enc a)
  change TM2OutputsInTime H.tm (List.map H.inputAlphabet.invFun (enc a))
      (some (List.map H.outputAlphabet.invFun (g (enc a))))
      (H.time.eval (enc a).length) at h
  rw [← heq a] at h
  exact h

/-! ### Part 3: Stack growth bounds -/

def stmtPushes {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => stmtPushes q + 1
  | .peek _ _ q => stmtPushes q
  | .pop _ _ q => stmtPushes q
  | .load _ q => stmtPushes q
  | .branch _ q₁ q₂ => max (stmtPushes q₁) (stmtPushes q₂)
  | .goto _ => 0
  | .halt => 0

lemma stepAux_stk_length {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (j : K) :
    ((TM2.stepAux q v S).stk j).length ≤ (S j).length + stmtPushes q := by
  induction q generalizing v S with
  | push k f q ih =>
    refine (ih _ _).trans ?_
    simp only [stmtPushes]
    by_cases h : j = k
    · subst h; simp; omega
    · rw [Function.update_of_ne h]; omega
  | peek k f q ih => exact (ih _ _).trans (by simp [stmtPushes])
  | pop k f q ih =>
    refine (ih _ _).trans ?_
    simp only [stmtPushes]
    by_cases h : j = k
    · subst h; simp
    · rw [Function.update_of_ne h]
  | load a q ih => exact (ih _ _).trans (by simp [stmtPushes])
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPushes]
    cases f v
    · exact (ih₂ _ _).trans (by omega)
    · exact (ih₁ _ _).trans (by omega)
  | goto f => simp [TM2.stepAux]
  | halt => simp [TM2.stepAux]

def maxPushes (tm : FinTM2) : ℕ :=
  letI := tm.ΛFin
  Finset.univ.sup fun l => stmtPushes (tm.m l)

lemma step_stk_length (tm : FinTM2) {c d : tm.Cfg} (h : tm.step c = some d) (j : tm.K) :
    (d.stk j).length ≤ (c.stk j).length + maxPushes tm := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [FinTM2.step, TM2.step] at h
  · simp only [FinTM2.step, TM2.step] at h
    cases Option.some.inj h
    refine (stepAux_stk_length _ _ _ _).trans ?_
    let _ := tm.ΛFin
    have : stmtPushes (tm.m l) ≤ maxPushes tm :=
      Finset.le_sup (f := fun l => stmtPushes (tm.m l)) (Finset.mem_univ l)
    exact Nat.add_le_add_left this _

lemma iterate_none {σ : Type} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

lemma iterate_stk_length (tm : FinTM2) (n : ℕ) :
    ∀ (c d : tm.Cfg), (flip bind tm.step)^[n] (some c) = some d →
      ∀ j, (d.stk j).length ≤ (c.stk j).length + maxPushes tm * n := by
  induction n with
  | zero =>
    intro c d h j
    simp only [Function.iterate_zero, id, Option.some.injEq] at h
    subst h; simp
  | succ n ih =>
    intro c d h j
    rw [Function.iterate_succ_apply] at h
    change (flip bind tm.step)^[n] (tm.step c) = some d at h
    cases hc : tm.step c with
    | none => rw [hc, iterate_none] at h; exact absurd h (by simp)
    | some c' =>
      rw [hc] at h
      have h1 := ih c' d h j
      have h2 := step_stk_length tm hc j
      rw [Nat.mul_succ]; omega

lemma initList_stk_length (tm : FinTM2) (s : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm s).stk k).length ≤ s.length := by
  simp only [initList]
  split
  · rename_i h
    subst h
    rfl
  · simp

lemma haltList_stk_k₁ (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    (haltList tm s).stk tm.k₁ = s := by
  simp [haltList]

lemma output_length_le (tm : FinTM2) {s : List (tm.Γ tm.k₀)} {out : List (tm.Γ tm.k₁)} {T : ℕ}
    (h : TM2OutputsInTime tm s (some out) T) : out.length ≤ s.length + maxPushes tm * T := by
  obtain ⟨⟨n, hn⟩, hle⟩ := h
  have := iterate_stk_length tm n _ _ hn tm.k₁
  rw [haltList_stk_k₁] at this
  have h2 := initList_stk_length tm s tm.k₁
  have h3 : maxPushes tm * n ≤ maxPushes tm * T := Nat.mul_le_mul_left _ hle
  omega

/-! ### Part 4: Composition of polynomial-time TM2 machines -/

section Comp

variable (M1 M2 : FinTM2)

abbrev compK := M1.K ⊕ (M2.K ⊕ Unit)

abbrev compΓ (k : compK M1 M2) : Type :=
  Sum.casesOn (motive := fun _ => Type) k M1.Γ
    (fun k => Sum.casesOn (motive := fun _ => Type) k M2.Γ (fun _ => Bool))

abbrev compΛ := M1.Λ ⊕ (M2.Λ ⊕ Bool)

abbrev compσ := M1.σ × M2.σ × Option Bool

def lift1 : TM2.Stmt M1.Γ M1.Λ M1.σ → TM2.Stmt (compΓ M1 M2) (compΛ M1 M2) (compσ M1 M2)
  | .push k f q => .push (Sum.inl k) (fun v => f v.1) (lift1 q)
  | .peek k f q => .peek (Sum.inl k) (fun v o => (f v.1 o, v.2)) (lift1 q)
  | .pop k f q => .pop (Sum.inl k) (fun v o => (f v.1 o, v.2)) (lift1 q)
  | .load a q => .load (fun v => (a v.1, v.2)) (lift1 q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (lift1 q₁) (lift1 q₂)
  | .goto f => .goto (fun v => Sum.inl (f v.1))
  | .halt => .goto (fun _ => Sum.inr (Sum.inr false))

def lift2 : TM2.Stmt M2.Γ M2.Λ M2.σ → TM2.Stmt (compΓ M1 M2) (compΛ M1 M2) (compσ M1 M2)
  | .push k f q => .push (Sum.inr (Sum.inl k)) (fun v => f v.2.1) (lift2 q)
  | .peek k f q => .peek (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (lift2 q)
  | .pop k f q => .pop (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (lift2 q)
  | .load a q => .load (fun v => (v.1, a v.2.1, v.2.2)) (lift2 q)
  | .branch f q₁ q₂ => .branch (fun v => f v.2.1) (lift2 q₁) (lift2 q₂)
  | .goto f => .goto (fun v => Sum.inr (Sum.inl (f v.2.1)))
  | .halt => .halt

variable (e1 : M1.Γ M1.k₁ → Bool) (e2 : Bool → M2.Γ M2.k₀)

def compProg : compΛ M1 M2 → TM2.Stmt (compΓ M1 M2) (compΛ M1 M2) (compσ M1 M2)
  | .inl l => lift1 M1 M2 (M1.m l)
  | .inr (.inl l) => lift2 M1 M2 (M2.m l)
  | .inr (.inr false) =>
    .pop (Sum.inl M1.k₁) (fun v o => (v.1, v.2.1, o.map e1)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (Sum.inr (Sum.inr ())) (fun v => v.2.2.getD false) <|
          .goto fun _ => Sum.inr (Sum.inr false))
        (.goto fun _ => Sum.inr (Sum.inr true))
  | .inr (.inr true) =>
    .pop (Sum.inr (Sum.inr ())) (fun v o => (v.1, v.2.1, o)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (Sum.inr (Sum.inl M2.k₀)) (fun v => e2 (v.2.2.getD false)) <|
          .goto fun _ => Sum.inr (Sum.inr true))
        (.goto fun _ => Sum.inr (Sum.inl M2.main))

def compTM : FinTM2 :=
  letI := M1.kFin; letI := M2.kFin; letI := M1.ΛFin; letI := M2.ΛFin
  letI := M1.σFin; letI := M2.σFin
  { K := compK M1 M2
    k₀ := Sum.inl M1.k₀
    k₁ := Sum.inr (Sum.inl M2.k₁)
    Γ := compΓ M1 M2
    Λ := compΛ M1 M2
    main := Sum.inl M1.main
    σ := compσ M1 M2
    initialState := (M1.initialState, M2.initialState, none)
    Γk₀Fin := M1.Γk₀Fin
    m := compProg M1 M2 e1 e2 }

def mkStk (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (a : List Bool) :
    ∀ k : compK M1 M2, List (compΓ M1 M2 k)
  | .inl k => S1 k
  | .inr (.inl k) => S2 k
  | .inr (.inr _) => a

end Comp

section CompLemmas

variable (M1 M2 : FinTM2) (e1 : M1.Γ M1.k₁ → Bool) (e2 : Bool → M2.Γ M2.k₀)

lemma mkStk_update_inl (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (a : List Bool)
    (k : M1.K) (l : List (M1.Γ k)) :
    Function.update (mkStk M1 M2 S1 S2 a) (Sum.inl k) l =
      mkStk M1 M2 (Function.update S1 k l) S2 a := by
  funext j
  rcases j with j | j | _
  · by_cases h : j = k
    · subst h; simp [mkStk]
    · simp [mkStk, Function.update_of_ne h]
  · simp [mkStk]
  · simp [mkStk]

lemma mkStk_update_inr (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (a : List Bool)
    (k : M2.K) (l : List (M2.Γ k)) :
    Function.update (mkStk M1 M2 S1 S2 a) (Sum.inr (Sum.inl k)) l =
      mkStk M1 M2 S1 (Function.update S2 k l) a := by
  funext j
  rcases j with j | j | _
  · simp [mkStk]
  · by_cases h : j = k
    · subst h; simp [mkStk]
    · simp [mkStk, Function.update_of_ne h]
  · simp [mkStk]

lemma mkStk_update_buf (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (a a' : List Bool) :
    Function.update (mkStk M1 M2 S1 S2 a) (Sum.inr (Sum.inr ())) a' =
      mkStk M1 M2 S1 S2 a' := by
  funext j
  rcases j with j | j | u
  · simp [mkStk]
  · simp [mkStk]
  · cases u; simp [mkStk]

def liftCfg1 (c : TM2.Cfg M1.Γ M1.Λ M1.σ) :
    TM2.Cfg (compΓ M1 M2) (compΛ M1 M2) (compσ M1 M2) :=
  ⟨c.l.elim (some (Sum.inr (Sum.inr false))) (fun l => some (Sum.inl l)),
    (c.var, M2.initialState, none), mkStk M1 M2 c.stk (fun _ => []) []⟩

def liftCfg2 (c : TM2.Cfg M2.Γ M2.Λ M2.σ) :
    TM2.Cfg (compΓ M1 M2) (compΛ M1 M2) (compσ M1 M2) :=
  ⟨c.l.map (fun l => Sum.inr (Sum.inl l)),
    (M1.initialState, c.var, none), mkStk M1 M2 (fun _ => []) c.stk []⟩

lemma stepAux_lift1 (q : TM2.Stmt M1.Γ M1.Λ M1.σ) (v : M1.σ) (S : ∀ k, List (M1.Γ k)) :
    TM2.stepAux (lift1 M1 M2 q) (v, M2.initialState, none) (mkStk M1 M2 S (fun _ => []) []) =
      liftCfg1 M1 M2 (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [lift1, TM2.stepAux, mkStk, mkStk_update_inl]
    exact ih v (Function.update S k (f v :: S k))
  | peek k f q ih =>
    simp only [lift1, TM2.stepAux, mkStk]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [lift1, TM2.stepAux, mkStk, mkStk_update_inl]
    exact ih (f v (S k).head?) (Function.update S k (S k).tail)
  | load a q ih =>
    simp only [lift1, TM2.stepAux]
    exact ih (a v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [lift1, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => simp [lift1, TM2.stepAux, liftCfg1]
  | halt => simp [lift1, TM2.stepAux, liftCfg1]

lemma stepAux_lift2 (q : TM2.Stmt M2.Γ M2.Λ M2.σ) (v : M2.σ) (S : ∀ k, List (M2.Γ k)) :
    TM2.stepAux (lift2 M1 M2 q) (M1.initialState, v, none) (mkStk M1 M2 (fun _ => []) S []) =
      liftCfg2 M1 M2 (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [lift2, TM2.stepAux, mkStk, mkStk_update_inr]
    exact ih v (Function.update S k (f v :: S k))
  | peek k f q ih =>
    simp only [lift2, TM2.stepAux, mkStk]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [lift2, TM2.stepAux, mkStk, mkStk_update_inr]
    exact ih (f v (S k).head?) (Function.update S k (S k).tail)
  | load a q ih =>
    simp only [lift2, TM2.stepAux]
    exact ih (a v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [lift2, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => simp [lift2, TM2.stepAux, liftCfg2]
  | halt => simp [lift2, TM2.stepAux, liftCfg2]

lemma step_lift1 (l : M1.Λ) (v : M1.σ) (S : ∀ k, List (M1.Γ k)) :
    (compTM M1 M2 e1 e2).step (liftCfg1 M1 M2 ⟨some l, v, S⟩) =
      (M1.step ⟨some l, v, S⟩).map (liftCfg1 M1 M2) := by
  show some (TM2.stepAux (lift1 M1 M2 (M1.m l)) (v, M2.initialState, none)
      (mkStk M1 M2 S (fun _ => []) [])) =
    some (liftCfg1 M1 M2 (TM2.stepAux (M1.m l) v S))
  rw [stepAux_lift1]

lemma step_lift2 (c : TM2.Cfg M2.Γ M2.Λ M2.σ) :
    (compTM M1 M2 e1 e2).step (liftCfg2 M1 M2 c) =
      (M2.step c).map (liftCfg2 M1 M2) := by
  rcases c with ⟨_ | l, v, S⟩
  · rfl
  · show some (TM2.stepAux (lift2 M1 M2 (M2.m l)) (M1.initialState, v, none)
        (mkStk M1 M2 (fun _ => []) S [])) =
      some (liftCfg2 M1 M2 (TM2.stepAux (M2.m l) v S))
    rw [stepAux_lift2]

lemma run_lift1 (n : ℕ) : ∀ (c d : TM2.Cfg M1.Γ M1.Λ M1.σ),
    (flip bind M1.step)^[n] (some c) = some d →
    (flip bind (compTM M1 M2 e1 e2).step)^[n] (some (liftCfg1 M1 M2 c)) =
      some (liftCfg1 M1 M2 d) := by
  induction n with
  | zero =>
    intro c d h
    cases Option.some.inj h
    rfl
  | succ n ih =>
    intro c d h
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind M1.step)^[n] (M1.step c) = some d at h
    rcases c with ⟨_ | l, v, S⟩
    · have hnone : M1.step ⟨none, v, S⟩ = none := rfl
      rw [hnone, iterate_none] at h
      exact absurd h (by simp)
    · change (flip bind (compTM M1 M2 e1 e2).step)^[n]
        ((compTM M1 M2 e1 e2).step (liftCfg1 M1 M2 ⟨some l, v, S⟩)) = _
      rw [step_lift1]
      cases hm : M1.step ⟨some l, v, S⟩ with
      | none => rw [hm, iterate_none] at h; exact absurd h (by simp)
      | some c' => rw [hm] at h; exact ih c' d h

lemma run_lift2 (n : ℕ) (o : Option (TM2.Cfg M2.Γ M2.Λ M2.σ)) :
    (flip bind (compTM M1 M2 e1 e2).step)^[n] (o.map (liftCfg2 M1 M2)) =
      ((flip bind M2.step)^[n] o).map (liftCfg2 M1 M2) := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih =>
    change (flip bind (compTM M1 M2 e1 e2).step)^[n]
        (flip bind (compTM M1 M2 e1 e2).step (o.map (liftCfg2 M1 M2))) =
      ((flip bind M2.step)^[n] (flip bind M2.step o)).map (liftCfg2 M1 M2)
    cases o with
    | none => exact ih none
    | some c =>
      change (flip bind (compTM M1 M2 e1 e2).step)^[n]
        ((compTM M1 M2 e1 e2).step (liftCfg2 M1 M2 c)) = _
      rw [step_lift2]
      exact ih (M2.step c)

def copyCfg (b : Bool) (o : Option Bool) (S1 : ∀ k, List (M1.Γ k))
    (S2 : ∀ k, List (M2.Γ k)) (a : List Bool) :
    TM2.Cfg (compΓ M1 M2) (compΛ M1 M2) (compσ M1 M2) :=
  ⟨some (Sum.inr (Sum.inr b)), (M1.initialState, M2.initialState, o), mkStk M1 M2 S1 S2 a⟩

lemma step_copy0_cons (o : Option Bool) (S1 : ∀ k, List (M1.Γ k))
    (S2 : ∀ k, List (M2.Γ k)) (a : List Bool) (x : M1.Γ M1.k₁) (xs : List (M1.Γ M1.k₁))
    (hx : S1 M1.k₁ = x :: xs) :
    (compTM M1 M2 e1 e2).step (copyCfg M1 M2 false o S1 S2 a) =
      some (copyCfg M1 M2 false (some (e1 x)) (Function.update S1 M1.k₁ xs) S2 (e1 x :: a)) := by
  show some (TM2.stepAux (compProg M1 M2 e1 e2 (Sum.inr (Sum.inr false))) _ _) = _
  simp only [compProg, TM2.stepAux, mkStk, hx, List.head?_cons, List.tail_cons, Option.map_some,
    Option.isSome_some, Bool.cond_true, Option.getD_some, mkStk_update_inl, mkStk_update_buf,
    copyCfg]

lemma step_copy0_nil (o : Option Bool) (S1 : ∀ k, List (M1.Γ k))
    (S2 : ∀ k, List (M2.Γ k)) (a : List Bool) (hx : S1 M1.k₁ = []) :
    (compTM M1 M2 e1 e2).step (copyCfg M1 M2 false o S1 S2 a) =
      some (copyCfg M1 M2 true none (Function.update S1 M1.k₁ []) S2 a) := by
  show some (TM2.stepAux (compProg M1 M2 e1 e2 (Sum.inr (Sum.inr false))) _ _) = _
  simp only [compProg, TM2.stepAux, mkStk, hx, List.head?_nil, List.tail_nil, Option.map_none,
    Option.isSome_none, Bool.cond_false, mkStk_update_inl, copyCfg]

lemma step_copy1_cons (o : Option Bool) (S1 : ∀ k, List (M1.Γ k))
    (S2 : ∀ k, List (M2.Γ k)) (b : Bool) (bs : List Bool) :
    (compTM M1 M2 e1 e2).step (copyCfg M1 M2 true o S1 S2 (b :: bs)) =
      some (copyCfg M1 M2 true (some b) S1 (Function.update S2 M2.k₀ (e2 b :: S2 M2.k₀)) bs) := by
  show some (TM2.stepAux (compProg M1 M2 e1 e2 (Sum.inr (Sum.inr true))) _ _) = _
  simp only [compProg, TM2.stepAux, mkStk, List.head?_cons, List.tail_cons, Option.isSome_some,
    Bool.cond_true, Option.getD_some, mkStk_update_inr, mkStk_update_buf, copyCfg]

lemma step_copy1_nil (o : Option Bool) (S2 : ∀ k, List (M2.Γ k)) :
    (compTM M1 M2 e1 e2).step (copyCfg M1 M2 true o (fun _ => []) S2 []) =
      some (liftCfg2 M1 M2 ⟨some M2.main, M2.initialState, S2⟩) := by
  show some (TM2.stepAux (compProg M1 M2 e1 e2 (Sum.inr (Sum.inr true))) _ _) = _
  simp only [compProg, TM2.stepAux, mkStk, List.head?_nil, List.tail_nil, Option.isSome_none,
    Bool.cond_false, mkStk_update_buf, liftCfg2, Option.map_some]

lemma copy0_run (S2 : ∀ k, List (M2.Γ k)) (out : List (M1.Γ M1.k₁)) :
    ∀ (o : Option Bool) (S1 : ∀ k, List (M1.Γ k)) (a : List Bool),
      S1 M1.k₁ = out →
      ∃ n ≤ out.length + 1,
        (flip bind (compTM M1 M2 e1 e2).step)^[n] (some (copyCfg M1 M2 false o S1 S2 a)) =
          some (copyCfg M1 M2 true none (Function.update S1 M1.k₁ []) S2
            ((out.map e1).reverse ++ a)) := by
  induction out with
  | nil =>
    intro o S1 a h
    rw [List.length_nil, zero_add, List.map_nil, List.reverse_nil, List.nil_append]
    exact rIn_single (step_copy0_nil M1 M2 e1 e2 o S1 S2 a h)
  | cons x xs ih =>
    intro o S1 a h
    have h1 := rIn_single (step_copy0_cons M1 M2 e1 e2 o S1 S2 a x xs h)
    have h2 := ih (some (e1 x)) (Function.update S1 M1.k₁ xs) (e1 x :: a) (Function.update_self _ _ _)
    have h3 := rIn_trans h1 h2
    rw [Function.update_idem] at h3
    rw [List.length_cons, List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact rIn_mono h3 (by omega)

lemma copy1_run (a : List Bool) :
    ∀ (o : Option Bool) (S2 : ∀ k, List (M2.Γ k)),
      ∃ n ≤ a.length + 1,
        (flip bind (compTM M1 M2 e1 e2).step)^[n]
            (some (copyCfg M1 M2 true o (fun _ => []) S2 a)) =
          some (liftCfg2 M1 M2 ⟨some M2.main, M2.initialState,
            Function.update S2 M2.k₀ ((a.map e2).reverse ++ S2 M2.k₀)⟩) := by
  induction a with
  | nil =>
    intro o S2
    rw [List.length_nil, zero_add, List.map_nil, List.reverse_nil, List.nil_append,
      Function.update_eq_self]
    exact rIn_single (step_copy1_nil M1 M2 e1 e2 o S2)
  | cons b bs ih =>
    intro o S2
    have h1 := rIn_single (step_copy1_cons M1 M2 e1 e2 o (fun _ => []) S2 b bs)
    have h2 := ih (some b) (Function.update S2 M2.k₀ (e2 b :: S2 M2.k₀))
    have h3 := rIn_trans h1 h2
    rw [Function.update_idem, Function.update_self] at h3
    rw [List.length_cons, List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact rIn_mono h3 (by omega)

lemma initList_comp (s : List (M1.Γ M1.k₀)) :
    initList (compTM M1 M2 e1 e2) s = liftCfg1 M1 M2 (initList M1 s) := by
  simp only [initList, liftCfg1, compTM, Option.elim_some]
  congr 1
  funext k
  rcases k with k | k | _
  · by_cases h : k = M1.k₀
    · subst h
      change (if h : (Sum.inl M1.k₀ : compK M1 M2) = Sum.inl M1.k₀ then _ else []) =
        if h : M1.k₀ = M1.k₀ then _ else []
      rw [dif_pos rfl, dif_pos rfl]
    · simp [mkStk, h]
  · simp [mkStk]
  · simp [mkStk]

lemma initList_eq_update (M : FinTM2) (s : List (M.Γ M.k₀)) :
    Function.update (fun _ => []) M.k₀ s = (initList M s).stk := by
  funext k
  by_cases h : k = M.k₀
  · subst h; simp [initList]
  · simp [initList, h]

lemma haltList_update_k₁ (M : FinTM2) (out : List (M.Γ M.k₁)) :
    Function.update (haltList M out).stk M.k₁ [] = fun _ => [] := by
  funext k
  by_cases h : k = M.k₁
  · subst h; simp
  · simp [haltList, h]

lemma haltList_comp (out : List (M2.Γ M2.k₁)) :
    liftCfg2 M1 M2 (haltList M2 out) = haltList (compTM M1 M2 e1 e2) out := by
  simp only [liftCfg2, haltList, compTM, Option.map_none]
  congr 1
  funext k
  rcases k with k | k | _
  · simp [mkStk]
  · by_cases h : k = M2.k₁
    · subst h
      change (if h : M2.k₁ = M2.k₁ then _ else []) =
        if h : (Sum.inr (Sum.inl M2.k₁) : compK M1 M2) = Sum.inr (Sum.inl M2.k₁) then _ else []
      rw [dif_pos rfl, dif_pos rfl]
    · simp [mkStk, h]
  · simp [mkStk]

end CompLemmas

theorem polyTime_comp {α β γ : Type} [BitEnc α] [BitEnc β] [BitEnc γ]
    {f : α → β} {g : β → γ} (hg : PolyTime g) (hf : PolyTime f) :
    PolyTime (g ∘ f) := by
  obtain ⟨H1⟩ := hf
  obtain ⟨H2⟩ := hg
  let M1 := H1.tm
  let M2 := H2.tm
  let e1 : M1.Γ M1.k₁ → Bool := H1.outputAlphabet
  let e2 : Bool → M2.Γ M2.k₀ := H2.inputAlphabet.symm
  let N := compTM M1 M2 e1 e2
  let bound : Polynomial ℕ := Polynomial.X + Polynomial.C (maxPushes M1) * H1.time
  let timePoly : Polynomial ℕ :=
    H1.time + (bound + 1) + (bound + 1) + H2.time.comp bound
  refine ⟨{ tm := N
            inputAlphabet := H1.inputAlphabet
            outputAlphabet := H2.outputAlphabet
            time := timePoly
            outputsFun := fun a => ?_ }⟩
  set s1 : List (M1.Γ M1.k₀) := List.map H1.inputAlphabet.invFun (enc a)
  set out1 : List (M1.Γ M1.k₁) := List.map H1.outputAlphabet.invFun (enc (f a))
  set out2 : List (M2.Γ M2.k₁) := List.map H2.outputAlphabet.invFun (enc (g (f a)))
  have hrun1 : TM2OutputsInTime M1 s1 (some out1) (H1.time.eval (enc a).length) :=
    H1.outputsFun a
  have hrun2 : TM2OutputsInTime M2 (List.map H2.inputAlphabet.invFun (enc (f a)))
      (some out2) (H2.time.eval (enc (f a)).length) := H2.outputsFun (f a)
  have hlen_s1 : s1.length = (enc a).length := List.length_map _
  have hlen_out1 : out1.length = (enc (f a)).length := List.length_map _
  have hout_bound : out1.length ≤ bound.eval (enc a).length := by
    have := output_length_le M1 hrun1
    rw [hlen_s1] at this
    simpa [bound] using this
  have hphase1 : ∃ n ≤ H1.time.eval (enc a).length,
      (flip bind N.step)^[n] (some (initList N s1)) =
        some (copyCfg M1 M2 false none (haltList M1 out1).stk (fun _ => []) []) := by
    obtain ⟨⟨n1, hn1⟩, hle1⟩ := hrun1
    refine ⟨n1, hle1, ?_⟩
    rw [initList_comp]
    exact run_lift1 M1 M2 e1 e2 n1 _ _ hn1
  have hphase2 : ∃ n ≤ out1.length + 1,
      (flip bind N.step)^[n]
          (some (copyCfg M1 M2 false none (haltList M1 out1).stk (fun _ => []) [])) =
        some (copyCfg M1 M2 true none (fun _ => []) (fun _ => []) (out1.map e1).reverse) := by
    have h := copy0_run M1 M2 e1 e2 (fun _ => []) out1 none (haltList M1 out1).stk []
      (haltList_stk_k₁ M1 out1)
    rw [haltList_update_k₁, List.append_nil] at h
    exact h
  have hphase3 : ∃ n ≤ (out1.map e1).reverse.length + 1,
      (flip bind N.step)^[n]
          (some (copyCfg M1 M2 true none (fun _ => []) (fun _ => []) (out1.map e1).reverse)) =
        some (liftCfg2 M1 M2 (initList M2 (List.map H2.inputAlphabet.invFun (enc (f a))))) := by
    have h := copy1_run M1 M2 e1 e2 (out1.map e1).reverse none (fun _ => [])
    have heq : (((out1.map e1).reverse.map e2).reverse ++ ([] : List (M2.Γ M2.k₀))) =
        List.map H2.inputAlphabet.invFun (enc (f a)) := by
      simp [out1, e1, e2, List.map_reverse, List.map_map]
    rw [heq, initList_eq_update] at h
    exact h
  have hphase4 : ∃ n ≤ H2.time.eval (enc (f a)).length,
      (flip bind N.step)^[n]
          (some (liftCfg2 M1 M2 (initList M2 (List.map H2.inputAlphabet.invFun (enc (f a)))))) =
        some (haltList N out2) := by
    obtain ⟨⟨n2, hn2⟩, hle2⟩ := hrun2
    refine ⟨n2, hle2, ?_⟩
    have h := run_lift2 M1 M2 e1 e2 n2 (some (initList M2 (List.map H2.inputAlphabet.invFun (enc (f a)))))
    change (flip bind N.step)^[n2]
        (some (liftCfg2 M1 M2 (initList M2 (List.map H2.inputAlphabet.invFun (enc (f a)))))) =
      ((flip bind M2.step)^[n2] (some (initList M2 (List.map H2.inputAlphabet.invFun (enc (f a)))))).map
        (liftCfg2 M1 M2) at h
    rw [h, hn2, Option.map_some]
    exact congrArg some (haltList_comp M1 M2 e1 e2 out2)
  have hall := rIn_trans (rIn_trans (rIn_trans hphase1 hphase2) hphase3) hphase4
  have htotal : H1.time.eval (enc a).length + (out1.length + 1) +
      ((out1.map e1).reverse.length + 1) + H2.time.eval (enc (f a)).length ≤
      timePoly.eval (enc a).length := by
    have hlen_rev : (out1.map e1).reverse.length = out1.length := by simp
    have h2 : H2.time.eval (enc (f a)).length ≤ H2.time.eval (bound.eval (enc a).length) := by
      rw [← hlen_out1]
      exact eval_mono H2.time hout_bound
    simp only [timePoly, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_comp]
    omega
  exact Classical.choice (by
    obtain ⟨m, hle, he⟩ := rIn_mono hall htotal
    exact ⟨⟨⟨m, he⟩, hle⟩⟩)

theorem polyTime_comp' {α β γ : Type} [BitEnc α] [BitEnc β] [BitEnc γ]
    {f : α → β} {g : β → γ} (hg : PolyTime g) (hf : PolyTime f) :
    PolyTime (fun x => g (f x)) :=
  polyTime_comp hg hf

/-! ### Part 5: Right map on pairs (`Prod.map id f`) -/

section PMR

variable (M : FinTM2)

abbrev pmrΓ (k : Fin 3 ⊕ M.K) : Type :=
  Sum.casesOn (motive := fun _ => Type) k (fun _ => Bool) M.Γ

abbrev pmrΛ := M.Λ ⊕ Fin 5

abbrev pmrσ := M.σ × Option Bool

def liftP : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M)
  | .push k f q => .push (Sum.inr k) (fun v => f v.1) (liftP q)
  | .peek k f q => .peek (Sum.inr k) (fun v o => (f v.1 o, v.2)) (liftP q)
  | .pop k f q => .pop (Sum.inr k) (fun v o => (f v.1 o, v.2)) (liftP q)
  | .load a q => .load (fun v => (a v.1, v.2)) (liftP q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (liftP q₁) (liftP q₂)
  | .goto f => .goto (fun v => Sum.inl (f v.1))
  | .halt => .goto (fun _ => Sum.inr 3)

variable (ei : Bool → M.Γ M.k₀) (eo : Bool → M.Γ M.k₁)

def pmr0 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inl 0) (fun v o => (v.1, o)) <|
    .branch (fun v => v.2 == some true)
      (.pop (Sum.inl 0) (fun v o => (v.1, o)) <|
        .push (Sum.inl 1) (fun v => v.2.getD false) <| .goto fun _ => Sum.inr 0)
      (.goto fun _ => Sum.inr 1)

def pmr1 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inl 0) (fun v o => (v.1, o)) <|
    .branch (fun v => v.2.isSome)
      (.push (Sum.inl 2) (fun v => v.2.getD false) <| .goto fun _ => Sum.inr 1)
      (.goto fun _ => Sum.inr 2)

def pmr2 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inl 2) (fun v o => (v.1, o)) <|
    .branch (fun v => v.2.isSome)
      (.push (Sum.inr M.k₀) (fun v => ei (v.2.getD false)) <| .goto fun _ => Sum.inr 2)
      (.goto fun _ => Sum.inl M.main)

def pmr3 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .push (Sum.inr M.k₁) (fun _ => eo false) <| .goto fun _ => Sum.inr 4

def pmr4 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inl 1) (fun v o => (v.1, o)) <|
    .branch (fun v => v.2.isSome)
      (.push (Sum.inr M.k₁) (fun v => eo (v.2.getD false)) <|
        .push (Sum.inr M.k₁) (fun _ => eo true) <| .goto fun _ => Sum.inr 4)
      .halt

def pmrProg : pmrΛ M → TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M)
  | .inl l => liftP M (M.m l)
  | .inr p =>
    if p = 0 then pmr0 M else if p = 1 then pmr1 M else if p = 2 then pmr2 M ei
    else if p = 3 then pmr3 M eo else pmr4 M eo

def pmrTM : FinTM2 :=
  letI := M.kFin; letI := M.ΛFin; letI := M.σFin
  { K := Fin 3 ⊕ M.K
    k₀ := Sum.inl 0
    k₁ := Sum.inr M.k₁
    Γ := pmrΓ M
    Λ := pmrΛ M
    main := Sum.inr 0
    σ := pmrσ M
    initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := pmrProg M ei eo }

def pmrStk (i st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    ∀ k : Fin 3 ⊕ M.K, List (pmrΓ M k)
  | .inl 0 => i
  | .inl 1 => st
  | .inl 2 => b
  | .inr k => S k

lemma pmrStk_update_inr (i st b : List Bool) (S : ∀ k, List (M.Γ k)) (k : M.K)
    (l : List (M.Γ k)) :
    Function.update (pmrStk M i st b S) (Sum.inr k) l =
      pmrStk M i st b (Function.update S k l) := by
  funext j
  rcases j with j | j
  · fin_cases j <;> simp [pmrStk]
  · by_cases h : j = k
    · subst h; simp [pmrStk]
    · simp [pmrStk, Function.update_of_ne h]

lemma pmrStk_update_0 (i st b i' : List Bool) (S : ∀ k, List (M.Γ k)) :
    Function.update (pmrStk M i st b S) (Sum.inl 0) i' = pmrStk M i' st b S := by
  funext j
  rcases j with j | j
  · fin_cases j <;> simp [pmrStk]
  · simp [pmrStk]

lemma pmrStk_update_1 (i st b st' : List Bool) (S : ∀ k, List (M.Γ k)) :
    Function.update (pmrStk M i st b S) (Sum.inl 1) st' = pmrStk M i st' b S := by
  funext j
  rcases j with j | j
  · fin_cases j <;> simp [pmrStk]
  · simp [pmrStk]

lemma pmrStk_update_2 (i st b b' : List Bool) (S : ∀ k, List (M.Γ k)) :
    Function.update (pmrStk M i st b S) (Sum.inl 2) b' = pmrStk M i st b' S := by
  funext j
  rcases j with j | j
  · fin_cases j <;> simp [pmrStk]
  · simp [pmrStk]

end PMR

section PMRLemmas

variable (M : FinTM2) (ei : Bool → M.Γ M.k₀) (eo : Bool → M.Γ M.k₁)

def cfgP (p : Fin 5) (o : Option Bool) (i st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    TM2.Cfg (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  ⟨some (Sum.inr p), (M.initialState, o), pmrStk M i st b S⟩

def liftCfgP (st : List Bool) (c : TM2.Cfg M.Γ M.Λ M.σ) :
    TM2.Cfg (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  ⟨c.l.elim (some (Sum.inr 3)) (fun l => some (Sum.inl l)), (c.var, none), pmrStk M [] st [] c.stk⟩

lemma stepAux_liftP (st : List Bool) (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ)
    (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (liftP M q) (v, none) (pmrStk M [] st [] S) =
      liftCfgP M st (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftP, TM2.stepAux, pmrStk, pmrStk_update_inr]
    exact ih v (Function.update S k (f v :: S k))
  | peek k f q ih =>
    simp only [liftP, TM2.stepAux, pmrStk]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [liftP, TM2.stepAux, pmrStk, pmrStk_update_inr]
    exact ih (f v (S k).head?) (Function.update S k (S k).tail)
  | load a q ih =>
    simp only [liftP, TM2.stepAux]
    exact ih (a v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftP, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => simp [liftP, TM2.stepAux, liftCfgP]
  | halt => simp [liftP, TM2.stepAux, liftCfgP]

lemma step_liftP (st : List Bool) (l : M.Λ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (liftCfgP M st ⟨some l, v, S⟩) =
      (M.step ⟨some l, v, S⟩).map (liftCfgP M st) := by
  show some (TM2.stepAux (liftP M (M.m l)) (v, none) (pmrStk M [] st [] S)) =
    some (liftCfgP M st (TM2.stepAux (M.m l) v S))
  rw [stepAux_liftP]

lemma run_liftP (st : List Bool) (n : ℕ) : ∀ (c d : TM2.Cfg M.Γ M.Λ M.σ),
    (flip bind M.step)^[n] (some c) = some d →
    (flip bind (pmrTM M ei eo).step)^[n] (some (liftCfgP M st c)) =
      some (liftCfgP M st d) := by
  induction n with
  | zero =>
    intro c d h
    cases Option.some.inj h
    rfl
  | succ n ih =>
    intro c d h
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind M.step)^[n] (M.step c) = some d at h
    rcases c with ⟨_ | l, v, S⟩
    · have hnone : M.step ⟨none, v, S⟩ = none := rfl
      rw [hnone, iterate_none] at h
      exact absurd h (by simp)
    · change (flip bind (pmrTM M ei eo).step)^[n]
        ((pmrTM M ei eo).step (liftCfgP M st ⟨some l, v, S⟩)) = _
      rw [step_liftP]
      cases hm : M.step ⟨some l, v, S⟩ with
      | none => rw [hm, iterate_none] at h; exact absurd h (by simp)
      | some c' => rw [hm] at h; exact ih c' d h

lemma step0_true (o : Option Bool) (x : Bool) (rest st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 0 o (true :: x :: rest) st b S) =
      some (cfgP M 0 (some x) rest (x :: st) b S) := by
  show some (TM2.stepAux (pmr0 M) _ _) = _
  simp [pmr0, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, cfgP]

lemma step0_false (o : Option Bool) (rest st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 0 o (false :: rest) st b S) =
      some (cfgP M 1 (some false) rest st b S) := by
  show some (TM2.stepAux (pmr0 M) _ _) = _
  simp [pmr0, TM2.stepAux, pmrStk, pmrStk_update_0, cfgP]

lemma step1_cons (o : Option Bool) (x : Bool) (rest st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 1 o (x :: rest) st b S) =
      some (cfgP M 1 (some x) rest st (x :: b) S) := by
  show some (TM2.stepAux (pmr1 M) _ _) = _
  simp [pmr1, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_2, cfgP]

lemma step1_nil (o : Option Bool) (st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 1 o [] st b S) =
      some (cfgP M 2 none [] st b S) := by
  show some (TM2.stepAux (pmr1 M) _ _) = _
  simp [pmr1, TM2.stepAux, pmrStk, pmrStk_update_0, cfgP]

lemma step2_cons (o : Option Bool) (x : Bool) (st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 2 o [] st (x :: b) S) =
      some (cfgP M 2 (some x) [] st b (Function.update S M.k₀ (ei x :: S M.k₀))) := by
  show some (TM2.stepAux (pmr2 M ei) _ _) = _
  simp [pmr2, TM2.stepAux, pmrStk, pmrStk_update_2, pmrStk_update_inr, cfgP]

lemma step2_nil (o : Option Bool) (st : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 2 o [] st [] S) =
      some (liftCfgP M st ⟨some M.main, M.initialState, S⟩) := by
  show some (TM2.stepAux (pmr2 M ei) _ _) = _
  simp [pmr2, TM2.stepAux, pmrStk, pmrStk_update_2, liftCfgP]

lemma step3 (o : Option Bool) (st : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 3 o [] st [] S) =
      some (cfgP M 4 o [] st [] (Function.update S M.k₁ (eo false :: S M.k₁))) := by
  show some (TM2.stepAux (pmr3 M eo) _ _) = _
  simp [pmr3, TM2.stepAux, pmrStk, pmrStk_update_inr, cfgP]

lemma step4_cons (o : Option Bool) (x : Bool) (st : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 4 o [] (x :: st) [] S) =
      some (cfgP M 4 (some x) [] st []
        (Function.update S M.k₁ (eo true :: eo x :: S M.k₁))) := by
  show some (TM2.stepAux (pmr4 M eo) _ _) = _
  simp [pmr4, TM2.stepAux, pmrStk, pmrStk_update_1, pmrStk_update_inr, Function.update_idem,
    cfgP]

lemma step4_nil (o : Option Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 4 o [] [] [] S) =
      some ⟨none, (M.initialState, none), pmrStk M [] [] [] S⟩ := by
  show some (TM2.stepAux (pmr4 M eo) _ _) = _
  simp only [pmr4, TM2.stepAux, pmrStk, List.head?_nil, List.tail_nil, Option.isSome_none,
    Bool.cond_false, pmrStk_update_1]
  rfl

lemma parse_runP (b : List Bool) (S : ∀ k, List (M.Γ k)) (rest : List Bool) (A : List Bool) :
    ∀ (st : List Bool) (o : Option Bool),
      ∃ n ≤ A.length + 1,
        (flip bind (pmrTM M ei eo).step)^[n] (some (cfgP M 0 o (delimit A ++ rest) st b S)) =
          some (cfgP M 1 (some false) rest (A.reverse ++ st) b S) := by
  induction A with
  | nil =>
    intro st o
    rw [List.length_nil, zero_add, delimit, List.singleton_append, List.reverse_nil, List.nil_append]
    exact rIn_single (step0_false M ei eo o rest st b S)
  | cons x xs ih =>
    intro st o
    have h1 := rIn_single (step0_true M ei eo o x (delimit xs ++ rest) st b S)
    have h2 := ih (x :: st) (some x)
    have h3 := rIn_trans h1 h2
    rw [List.length_cons, delimit, List.cons_append, List.cons_append, List.reverse_cons,
      List.append_assoc, List.singleton_append]
    exact rIn_mono h3 (by omega)

lemma move_runP (st : List Bool) (S : ∀ k, List (M.Γ k)) (B : List Bool) :
    ∀ (b : List Bool) (o : Option Bool),
      ∃ n ≤ B.length + 1,
        (flip bind (pmrTM M ei eo).step)^[n] (some (cfgP M 1 o B st b S)) =
          some (cfgP M 2 none [] st (B.reverse ++ b) S) := by
  induction B with
  | nil =>
    intro b o
    rw [List.length_nil, zero_add, List.reverse_nil, List.nil_append]
    exact rIn_single (step1_nil M ei eo o st b S)
  | cons x xs ih =>
    intro b o
    have h1 := rIn_single (step1_cons M ei eo o x xs st b S)
    have h2 := ih (x :: b) (some x)
    have h3 := rIn_trans h1 h2
    rw [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact rIn_mono h3 (by omega)

lemma buf_runP (st : List Bool) (b : List Bool) :
    ∀ (S : ∀ k, List (M.Γ k)) (o : Option Bool),
      ∃ n ≤ b.length + 1,
        (flip bind (pmrTM M ei eo).step)^[n] (some (cfgP M 2 o [] st b S)) =
          some (liftCfgP M st ⟨some M.main, M.initialState,
            Function.update S M.k₀ ((b.map ei).reverse ++ S M.k₀)⟩) := by
  induction b with
  | nil =>
    intro S o
    rw [List.length_nil, zero_add, List.map_nil, List.reverse_nil, List.nil_append,
      Function.update_eq_self]
    exact rIn_single (step2_nil M ei eo o st S)
  | cons x xs ih =>
    intro S o
    have h1 := rIn_single (step2_cons M ei eo o x st xs S)
    have h2 := ih (Function.update S M.k₀ (ei x :: S M.k₀)) (some x)
    have h3 := rIn_trans h1 h2
    rw [Function.update_idem, Function.update_self] at h3
    rw [List.length_cons, List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact rIn_mono h3 (by omega)

lemma out_runP (l : List Bool) :
    ∀ (S : ∀ k, List (M.Γ k)) (o : Option Bool),
      ∃ n ≤ l.length + 1,
        (flip bind (pmrTM M ei eo).step)^[n] (some (cfgP M 4 o [] l [] S)) =
          some ⟨none, (M.initialState, none), pmrStk M [] [] []
            (Function.update S M.k₁ ((l.reverse.flatMap fun x => [eo true, eo x]) ++ S M.k₁))⟩ := by
  induction l with
  | nil =>
    intro S o
    rw [List.length_nil, zero_add, List.reverse_nil, List.flatMap_nil, List.nil_append,
      Function.update_eq_self]
    exact rIn_single (step4_nil M ei eo o S)
  | cons x xs ih =>
    intro S o
    have h1 := rIn_single (step4_cons M ei eo o x xs S)
    have h2 := ih (Function.update S M.k₁ (eo true :: eo x :: S M.k₁)) (some x)
    have h3 := rIn_trans h1 h2
    rw [Function.update_idem, Function.update_self] at h3
    rw [List.length_cons, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.append_assoc, List.cons_append, List.cons_append,
      List.nil_append]
    exact rIn_mono h3 (by omega)

lemma initList_pmr (l : List Bool) :
    initList (pmrTM M ei eo) l = cfgP M 0 none l [] [] (fun _ => []) := by
  simp only [initList, cfgP, pmrTM]
  congr 1
  funext k
  rcases k with k | k
  · fin_cases k
    · rfl
    · rfl
    · rfl
  · simp [pmrStk]

lemma haltList_pmr (S : ∀ k, List (M.Γ k)) (hS : ∀ k, k ≠ M.k₁ → S k = [])
    (Z : List (M.Γ M.k₁)) :
    (⟨none, (M.initialState, none), pmrStk M [] [] [] (Function.update S M.k₁ Z)⟩ :
      TM2.Cfg (pmrΓ M) (pmrΛ M) (pmrσ M)) = haltList (pmrTM M ei eo) Z := by
  simp only [haltList, pmrTM]
  congr 1
  funext k
  rcases k with k | k
  · fin_cases k <;> rfl
  · by_cases h : k = M.k₁
    · subst h
      change Function.update S M.k₁ Z M.k₁ =
        if h : (Sum.inr M.k₁ : Fin 3 ⊕ M.K) = Sum.inr M.k₁ then _ else []
      rw [Function.update_self, dif_pos rfl]
      rfl
    · simp [pmrStk, h, hS k h]

lemma delimit_eq_flatMap (A : List Bool) :
    delimit A = (A.flatMap fun x => [true, x]) ++ [false] := by
  induction A with
  | nil => rfl
  | cons x xs ih => simp [delimit, ih]

end PMRLemmas

theorem polyTime_prodMap_right {α β γ : Type} [BitEnc α] [BitEnc β] [BitEnc γ]
    {f : β → γ} (hf : PolyTime f) :
    PolyTime (Prod.map (id : α → α) f) := by
  obtain ⟨H⟩ := hf
  let M := H.tm
  let ei : Bool → M.Γ M.k₀ := H.inputAlphabet.symm
  let eo : Bool → M.Γ M.k₁ := H.outputAlphabet.symm
  let N := pmrTM M ei eo
  let timePoly : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + 5 + H.time
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := H.outputAlphabet
            time := timePoly
            outputsFun := fun p => ?_ }⟩
  set A := enc p.1
  set B := enc p.2
  set C := enc (f p.2)
  have hlen : (enc p).length = 2 * A.length + 1 + B.length := by
    change (delimit A ++ B).length = _
    simp [length_delimit]
  have hrunM : TM2OutputsInTime M (List.map H.inputAlphabet.invFun B)
      (some (List.map H.outputAlphabet.invFun C)) (H.time.eval B.length) := H.outputsFun p.2
  have h1 := parse_runP M ei eo [] (fun _ => []) B A [] none
  simp only [List.append_nil] at h1
  have h2 := move_runP M ei eo A.reverse (fun _ => []) B [] (some false)
  simp only [List.append_nil] at h2
  have h3 := buf_runP M ei eo A.reverse B.reverse (fun _ => []) none
  have hB : (B.reverse.map ei).reverse ++ ([] : List (M.Γ M.k₀)) =
      List.map H.inputAlphabet.invFun B := by
    simp [ei, List.map_reverse]
  rw [hB, initList_eq_update] at h3
  have h4 : ∃ n ≤ H.time.eval B.length,
      (flip bind N.step)^[n]
          (some (liftCfgP M A.reverse (initList M (List.map H.inputAlphabet.invFun B)))) =
        some (cfgP M 3 none [] A.reverse []
          (haltList M (List.map H.outputAlphabet.invFun C)).stk) := by
    obtain ⟨⟨nM, hnM⟩, hleM⟩ := hrunM
    exact ⟨nM, hleM, run_liftP M ei eo A.reverse nM _ _ hnM⟩
  have h5 := rIn_single (step3 M ei eo none A.reverse
    (haltList M (List.map H.outputAlphabet.invFun C)).stk)
  have h6 := out_runP M ei eo A.reverse
    (Function.update (haltList M (List.map H.outputAlphabet.invFun C)).stk M.k₁
      (eo false :: (haltList M (List.map H.outputAlphabet.invFun C)).stk M.k₁)) none
  have hall := rIn_trans (rIn_trans (rIn_trans (rIn_trans (rIn_trans h1 h2) h3) h4) h5) h6
  rw [← initList_pmr] at hall
  have hfin : (⟨none, (M.initialState, none), pmrStk M [] [] []
      (Function.update
        (Function.update (haltList M (List.map H.outputAlphabet.invFun C)).stk M.k₁
          (eo false :: (haltList M (List.map H.outputAlphabet.invFun C)).stk M.k₁))
        M.k₁
        ((A.reverse.reverse.flatMap fun x => [eo true, eo x]) ++
          (Function.update (haltList M (List.map H.outputAlphabet.invFun C)).stk M.k₁
            (eo false :: (haltList M (List.map H.outputAlphabet.invFun C)).stk M.k₁)) M.k₁))⟩ :
      TM2.Cfg (pmrΓ M) (pmrΛ M) (pmrσ M)) =
      haltList N (List.map H.outputAlphabet.invFun (enc (Prod.map id f p))) := by
    rw [Function.update_idem, Function.update_self, haltList_stk_k₁, List.reverse_reverse]
    refine (haltList_pmr M ei eo _ (fun k hk => by simp [haltList, hk]) _).trans ?_
    congr 1
    change (A.flatMap fun x => [eo true, eo x]) ++ eo false :: List.map H.outputAlphabet.invFun C =
      List.map H.outputAlphabet.invFun (delimit A ++ C)
    rw [delimit_eq_flatMap, List.append_assoc, List.map_append, List.map_flatMap,
      List.map_append]
    rfl
  have hall' : ∃ n ≤ A.length + 1 + (B.length + 1) + (B.reverse.length + 1) +
      H.time.eval B.length + 1 + (A.reverse.length + 1),
      (flip bind N.step)^[n] (some (initList N (delimit A ++ B))) =
        some (haltList N (List.map H.outputAlphabet.invFun (enc (Prod.map id f p)))) := by
    obtain ⟨n, hle, he⟩ := hall
    exact ⟨n, hle, he.trans (congrArg some hfin)⟩
  have hb : A.length + 1 + (B.length + 1) + (B.reverse.length + 1) + H.time.eval B.length + 1 +
      (A.reverse.length + 1) ≤ timePoly.eval (enc p).length := by
    have hT : H.time.eval B.length ≤ H.time.eval (enc p).length := eval_mono H.time (by omega)
    simp only [timePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_ofNat, List.length_reverse]
    omega
  have hin : List.map (Equiv.refl Bool).invFun (enc p) = delimit A ++ B := by
    change List.map id (delimit A ++ B) = _
    simp
  have key : ∀ l : List Bool, l = delimit A ++ B →
      TM2OutputsInTime N l
        (some (List.map H.outputAlphabet.invFun (enc (Prod.map id f p))))
        (timePoly.eval (enc p).length) := by
    rintro l rfl
    exact Classical.choice (by
      obtain ⟨m, hle, he⟩ := rIn_mono hall' hb
      exact ⟨⟨⟨m, he⟩, hle⟩⟩)
  exact key _ hin

/-! ### Part 6: Counted iteration with polynomial state-size bound -/

section IT

variable (M : FinTM2) (ei : Bool → M.Γ M.k₀) (eo : M.Γ M.k₁ → Bool)

def it0 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) := pmr0 M

def it1 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inl 0) (fun v o => (v.1, o)) <|
    .branch (fun v => v.2.isSome)
      (.goto fun _ => Sum.inr 2)
      (.goto fun _ => Sum.inr 4)

def it2 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inl 1) (fun v o => (v.1, o)) <|
    .branch (fun v => v.2.isSome)
      (.push (Sum.inr M.k₀) (fun v => ei (v.2.getD false)) <| .goto fun _ => Sum.inr 2)
      (.goto fun _ => Sum.inl M.main)

def it3 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inr M.k₁) (fun v o => (v.1, o.map eo)) <|
    .branch (fun v => v.2.isSome)
      (.push (Sum.inl 1) (fun v => v.2.getD false) <| .goto fun _ => Sum.inr 3)
      (.goto fun _ => Sum.inr 1)

def it4 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inl 1) (fun v o => (v.1, o)) <|
    .branch (fun v => v.2.isSome)
      (.push (Sum.inl 2) (fun v => v.2.getD false) <| .goto fun _ => Sum.inr 4)
      .halt

def itProg : pmrΛ M → TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M)
  | .inl l => liftP M (M.m l)
  | .inr p =>
    if p = 0 then it0 M else if p = 1 then it1 M else if p = 2 then it2 M ei
    else if p = 3 then it3 M eo else it4 M

def itTM : FinTM2 :=
  letI := M.kFin; letI := M.ΛFin; letI := M.σFin
  { K := Fin 3 ⊕ M.K
    k₀ := Sum.inl 0
    k₁ := Sum.inl 2
    Γ := pmrΓ M
    Λ := pmrΛ M
    main := Sum.inr 0
    σ := pmrσ M
    initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := itProg M ei eo }

def cfgI (p : Fin 5) (o : Option Bool) (i st out : List Bool) (S : ∀ k, List (M.Γ k)) :
    TM2.Cfg (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  ⟨some (Sum.inr p), (M.initialState, o), pmrStk M i st out S⟩

def liftCfgI (i : List Bool) (c : TM2.Cfg M.Γ M.Λ M.σ) :
    TM2.Cfg (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  ⟨c.l.elim (some (Sum.inr 3)) (fun l => some (Sum.inl l)), (c.var, none), pmrStk M i [] [] c.stk⟩

lemma stepAux_liftI (i : List Bool) (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ)
    (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (liftP M q) (v, none) (pmrStk M i [] [] S) =
      liftCfgI M i (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftP, TM2.stepAux, pmrStk, pmrStk_update_inr]
    exact ih v (Function.update S k (f v :: S k))
  | peek k f q ih =>
    simp only [liftP, TM2.stepAux, pmrStk]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [liftP, TM2.stepAux, pmrStk, pmrStk_update_inr]
    exact ih (f v (S k).head?) (Function.update S k (S k).tail)
  | load a q ih =>
    simp only [liftP, TM2.stepAux]
    exact ih (a v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftP, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => simp [liftP, TM2.stepAux, liftCfgI]
  | halt => simp [liftP, TM2.stepAux, liftCfgI]

lemma step_liftI (i : List Bool) (l : M.Λ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (liftCfgI M i ⟨some l, v, S⟩) =
      (M.step ⟨some l, v, S⟩).map (liftCfgI M i) := by
  show some (TM2.stepAux (liftP M (M.m l)) (v, none) (pmrStk M i [] [] S)) =
    some (liftCfgI M i (TM2.stepAux (M.m l) v S))
  rw [stepAux_liftI]

lemma run_liftI (i : List Bool) (n : ℕ) : ∀ (c d : TM2.Cfg M.Γ M.Λ M.σ),
    (flip bind M.step)^[n] (some c) = some d →
    (flip bind (itTM M ei eo).step)^[n] (some (liftCfgI M i c)) =
      some (liftCfgI M i d) := by
  induction n with
  | zero =>
    intro c d h
    cases Option.some.inj h
    rfl
  | succ n ih =>
    intro c d h
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind M.step)^[n] (M.step c) = some d at h
    rcases c with ⟨_ | l, v, S⟩
    · have hnone : M.step ⟨none, v, S⟩ = none := rfl
      rw [hnone, iterate_none] at h
      exact absurd h (by simp)
    · change (flip bind (itTM M ei eo).step)^[n]
        ((itTM M ei eo).step (liftCfgI M i ⟨some l, v, S⟩)) = _
      rw [step_liftI]
      cases hm : M.step ⟨some l, v, S⟩ with
      | none => rw [hm, iterate_none] at h; exact absurd h (by simp)
      | some c' => rw [hm] at h; exact ih c' d h

lemma it0_true (o : Option Bool) (x : Bool) (rest st out : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 0 o (true :: x :: rest) st out S) =
      some (cfgI M 0 (some x) rest (x :: st) out S) := by
  show some (TM2.stepAux (it0 M) _ _) = _
  simp [it0, pmr0, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, cfgI]

lemma it0_false (o : Option Bool) (rest st out : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 0 o (false :: rest) st out S) =
      some (cfgI M 1 (some false) rest st out S) := by
  show some (TM2.stepAux (it0 M) _ _) = _
  simp [it0, pmr0, TM2.stepAux, pmrStk, pmrStk_update_0, cfgI]

lemma it1_tick (o : Option Bool) (b : Bool) (rest st : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 1 o (b :: rest) st [] S) =
      some (cfgI M 2 (some b) rest st [] S) := by
  show some (TM2.stepAux (it1 M) _ _) = _
  simp [it1, TM2.stepAux, pmrStk, pmrStk_update_0, cfgI]

lemma it1_nil (o : Option Bool) (st : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 1 o [] st [] S) =
      some (cfgI M 4 none [] st [] S) := by
  show some (TM2.stepAux (it1 M) _ _) = _
  simp [it1, TM2.stepAux, pmrStk, pmrStk_update_0, cfgI]

lemma it2_cons (o : Option Bool) (x : Bool) (i st : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 2 o i (x :: st) [] S) =
      some (cfgI M 2 (some x) i st [] (Function.update S M.k₀ (ei x :: S M.k₀))) := by
  show some (TM2.stepAux (it2 M ei) _ _) = _
  simp [it2, TM2.stepAux, pmrStk, pmrStk_update_1, pmrStk_update_inr, cfgI]

lemma it2_nil (o : Option Bool) (i : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 2 o i [] [] S) =
      some (liftCfgI M i ⟨some M.main, M.initialState, S⟩) := by
  show some (TM2.stepAux (it2 M ei) _ _) = _
  simp [it2, TM2.stepAux, pmrStk, pmrStk_update_1, liftCfgI]

lemma it3_cons (o : Option Bool) (i st : List Bool) (S : ∀ k, List (M.Γ k))
    (x : M.Γ M.k₁) (xs : List (M.Γ M.k₁)) (h : S M.k₁ = x :: xs) :
    (itTM M ei eo).step (cfgI M 3 o i st [] S) =
      some (cfgI M 3 (some (eo x)) i (eo x :: st) [] (Function.update S M.k₁ xs)) := by
  show some (TM2.stepAux (it3 M eo) _ _) = _
  simp [it3, TM2.stepAux, pmrStk, h, pmrStk_update_1, pmrStk_update_inr, cfgI]

lemma it3_nil (o : Option Bool) (i st : List Bool) (S : ∀ k, List (M.Γ k)) (h : S M.k₁ = []) :
    (itTM M ei eo).step (cfgI M 3 o i st [] S) =
      some (cfgI M 1 none i st [] (Function.update S M.k₁ [])) := by
  show some (TM2.stepAux (it3 M eo) _ _) = _
  simp [it3, TM2.stepAux, pmrStk, h, pmrStk_update_inr, cfgI]

lemma it4_cons (o : Option Bool) (x : Bool) (st out : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 4 o [] (x :: st) out S) =
      some (cfgI M 4 (some x) [] st (x :: out) S) := by
  show some (TM2.stepAux (it4 M) _ _) = _
  simp [it4, TM2.stepAux, pmrStk, pmrStk_update_1, pmrStk_update_2, cfgI]

lemma it4_nil (o : Option Bool) (out : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 4 o [] [] out S) =
      some ⟨none, (M.initialState, none), pmrStk M [] [] out S⟩ := by
  show some (TM2.stepAux (it4 M) _ _) = _
  simp only [it4, TM2.stepAux, pmrStk, List.head?_nil, List.tail_nil, Option.isSome_none,
    Bool.cond_false, pmrStk_update_1]
  rfl

lemma parse_runI (S : ∀ k, List (M.Γ k)) (rest : List Bool) (A : List Bool) :
    ∀ (st : List Bool) (o : Option Bool),
      ∃ n ≤ A.length + 1,
        (flip bind (itTM M ei eo).step)^[n] (some (cfgI M 0 o (delimit A ++ rest) st [] S)) =
          some (cfgI M 1 (some false) rest (A.reverse ++ st) [] S) := by
  induction A with
  | nil =>
    intro st o
    rw [List.length_nil, zero_add, delimit, List.singleton_append, List.reverse_nil, List.nil_append]
    exact rIn_single (it0_false M ei eo o rest st [] S)
  | cons x xs ih =>
    intro st o
    have h1 := rIn_single (it0_true M ei eo o x (delimit xs ++ rest) st [] S)
    have h2 := ih (x :: st) (some x)
    have h3 := rIn_trans h1 h2
    rw [List.length_cons, delimit, List.cons_append, List.cons_append, List.reverse_cons,
      List.append_assoc, List.singleton_append]
    exact rIn_mono h3 (by omega)

lemma load_runI (i : List Bool) (st : List Bool) :
    ∀ (S : ∀ k, List (M.Γ k)) (o : Option Bool),
      ∃ n ≤ st.length + 1,
        (flip bind (itTM M ei eo).step)^[n] (some (cfgI M 2 o i st [] S)) =
          some (liftCfgI M i ⟨some M.main, M.initialState,
            Function.update S M.k₀ ((st.map ei).reverse ++ S M.k₀)⟩) := by
  induction st with
  | nil =>
    intro S o
    rw [List.length_nil, zero_add, List.map_nil, List.reverse_nil, List.nil_append,
      Function.update_eq_self]
    exact rIn_single (it2_nil M ei eo o i S)
  | cons x xs ih =>
    intro S o
    have h1 := rIn_single (it2_cons M ei eo o x i xs S)
    have h2 := ih (Function.update S M.k₀ (ei x :: S M.k₀)) (some x)
    have h3 := rIn_trans h1 h2
    rw [Function.update_idem, Function.update_self] at h3
    rw [List.length_cons, List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact rIn_mono h3 (by omega)

lemma unload_runI (i : List Bool) (out : List (M.Γ M.k₁)) :
    ∀ (o : Option Bool) (S : ∀ k, List (M.Γ k)) (st : List Bool),
      S M.k₁ = out →
      ∃ n ≤ out.length + 1,
        (flip bind (itTM M ei eo).step)^[n] (some (cfgI M 3 o i st [] S)) =
          some (cfgI M 1 none i ((out.map eo).reverse ++ st) [] (Function.update S M.k₁ [])) := by
  induction out with
  | nil =>
    intro o S st h
    rw [List.length_nil, zero_add, List.map_nil, List.reverse_nil, List.nil_append]
    exact rIn_single (it3_nil M ei eo o i st S h)
  | cons x xs ih =>
    intro o S st h
    have h1 := rIn_single (it3_cons M ei eo o i st S x xs h)
    have h2 := ih (some (eo x)) (Function.update S M.k₁ xs) (eo x :: st) (Function.update_self _ _ _)
    have h3 := rIn_trans h1 h2
    rw [Function.update_idem] at h3
    rw [List.length_cons, List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact rIn_mono h3 (by omega)

lemma finish_runI (S : ∀ k, List (M.Γ k)) (st : List Bool) :
    ∀ (o : Option Bool) (out : List Bool),
      ∃ n ≤ st.length + 1,
        (flip bind (itTM M ei eo).step)^[n] (some (cfgI M 4 o [] st out S)) =
          some ⟨none, (M.initialState, none), pmrStk M [] [] (st.reverse ++ out) S⟩ := by
  induction st with
  | nil =>
    intro o out
    rw [List.length_nil, zero_add, List.reverse_nil, List.nil_append]
    exact rIn_single (it4_nil M ei eo o out S)
  | cons x xs ih =>
    intro o out
    have h1 := rIn_single (it4_cons M ei eo o x xs out S)
    have h2 := ih (some x) (x :: out)
    have h3 := rIn_trans h1 h2
    rw [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact rIn_mono h3 (by omega)

lemma initList_it (l : List Bool) :
    initList (itTM M ei eo) l = cfgI M 0 none l [] [] (fun _ => []) := by
  simp only [initList, cfgI, itTM]
  congr 1
  funext k
  rcases k with k | k
  · fin_cases k <;> rfl
  · simp [pmrStk]

lemma haltList_it (out : List Bool) :
    (⟨none, (M.initialState, none), pmrStk M [] [] out (fun _ => [])⟩ :
      TM2.Cfg (pmrΓ M) (pmrΛ M) (pmrσ M)) = haltList (itTM M ei eo) out := by
  simp only [haltList, itTM]
  congr 1
  funext k
  rcases k with k | k
  · fin_cases k <;> rfl
  · simp [pmrStk]

end IT

theorem polyTime_iterate {α : Type} [BitEnc α] (s : α → α) (hs : PolyTime s)
    (B : Polynomial ℕ)
    (hB : ∀ (a : α) (k j : ℕ), j ≤ k → (enc (s^[j] a)).length ≤ B.eval ((enc a).length + k)) :
    PolyTime (fun p : α × List Bool => s^[p.2.length] p.1) := by
  obtain ⟨H⟩ := hs
  let M := H.tm
  let ei : Bool → M.Γ M.k₀ := H.inputAlphabet.symm
  let eo : M.Γ M.k₁ → Bool := H.outputAlphabet
  let N := itTM M ei eo
  have hrunM : ∀ a : α, TM2OutputsInTime M (List.map H.inputAlphabet.invFun (enc a))
      (some (List.map H.outputAlphabet.invFun (enc (s a))))
      (H.time.eval (enc a).length) := fun a => H.outputsFun a
  have loop : ∀ (u : List Bool) (a : α) (Lb : ℕ) (o : Option Bool),
      (∀ j ≤ u.length, (enc (s^[j] a)).length ≤ Lb) →
      ∃ n ≤ u.length * (2 * Lb + 3 + H.time.eval Lb) + (Lb + 2),
        (flip bind N.step)^[n] (some (cfgI M 1 o u (enc a).reverse [] fun _ => [])) =
          some (haltList N (enc (s^[u.length] a))) := by
    intro u
    induction u with
    | nil =>
      intro a Lb o hL
      have ha0 : (enc a).length ≤ Lb := hL 0 (Nat.zero_le _)
      have h1 := rIn_single (it1_nil M ei eo o (enc a).reverse (fun _ => []))
      have h2 := finish_runI M ei eo (fun _ => []) (enc a).reverse none []
      obtain ⟨n, hn, he⟩ := rIn_trans h1 h2
      refine ⟨n, ?_, he.trans ?_⟩
      · simp only [List.length_nil, Nat.zero_mul, Nat.zero_add,
          List.length_reverse] at hn ⊢
        omega
      · refine Eq.trans ?_ (congrArg some (haltList_it M ei eo (enc a)))
        congr 3
        simp
    | cons b u ih =>
      intro a Lb o hL
      have ha0 : (enc a).length ≤ Lb := hL 0 (Nat.zero_le _)
      have hsa0 : (enc (s a)).length ≤ Lb := by
        have := hL 1 (by simp)
        simpa using this
      have hL' : ∀ j ≤ u.length, (enc (s^[j] (s a))).length ≤ Lb := by
        intro j hj
        have := hL (j + 1) (by simp; omega)
        rwa [Function.iterate_succ_apply] at this
      have h1 := rIn_single (it1_tick M ei eo o b u (enc a).reverse (fun _ => []))
      have h2 := load_runI M ei eo u (enc a).reverse (fun _ => []) (some b)
      have hmid : Function.update (fun _ => []) M.k₀
          (((enc a).reverse.map ei).reverse ++ ([] : List (M.Γ M.k₀))) =
            Function.update (fun _ => []) M.k₀ (List.map H.inputAlphabet.invFun (enc a)) := by
        congr 1; simp [ei, List.map_reverse]
      rw [hmid, initList_eq_update] at h2
      have h3 : ∃ n ≤ H.time.eval (enc a).length,
          (flip bind N.step)^[n] (some (liftCfgI M u
            (initList M (List.map H.inputAlphabet.invFun (enc a))))) =
          some (cfgI M 3 none u [] []
            (haltList M (List.map H.outputAlphabet.invFun (enc (s a)))).stk) := by
        obtain ⟨⟨nM, hnM⟩, hleM⟩ := hrunM a
        exact ⟨nM, hleM, run_liftI M ei eo _ nM _ _ hnM⟩
      have h4 := unload_runI M ei eo u
        (List.map H.outputAlphabet.invFun (enc (s a))) none _ [] (haltList_stk_k₁ _ _)
      rw [haltList_update_k₁] at h4
      have hout : ((List.map H.outputAlphabet.invFun (enc (s a))).map eo).reverse ++ [] =
          (enc (s a)).reverse := by
        simp [eo, List.map_map]
      rw [hout] at h4
      have h5 := ih (s a) Lb none hL'
      rw [← Function.iterate_succ_apply] at h5
      have hall := rIn_trans (rIn_trans (rIn_trans (rIn_trans h1 h2) h3) h4) h5
      refine rIn_mono hall ?_
      have hTa : H.time.eval (enc a).length ≤ H.time.eval Lb := eval_mono _ ha0
      have e1 : (enc a).reverse.length = (enc a).length := List.length_reverse
      have e2 : (List.map H.outputAlphabet.invFun (enc (s a))).length =
          (enc (s a)).length := List.length_map _
      have e4 : (u.length + 1) * (2 * Lb + 3 + H.time.eval Lb) =
          u.length * (2 * Lb + 3 + H.time.eval Lb) + (2 * Lb + 3 + H.time.eval Lb) :=
        Nat.succ_mul _ _
      rw [List.length_cons, e4]
      omega
  let timePoly : Polynomial ℕ :=
    Polynomial.X + 1 + Polynomial.X * (Polynomial.C 2 * B + 3 + H.time.comp B) + (B + 2)
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := timePoly
            outputsFun := fun p => ?_ }⟩
  set A := enc p.1 with hA
  set U := p.2 with hU
  have henc : enc p = delimit A ++ U := rfl
  have hin : List.map (Equiv.refl Bool).invFun (enc p) = delimit A ++ U := by
    rw [henc]; exact List.map_id _
  set n := (enc p).length with hn_def
  have hn : n = 2 * A.length + 1 + U.length := by
    rw [hn_def, henc]
    simp [length_delimit]
  set Lb := B.eval n with hLb
  have hL : ∀ j ≤ U.length, (enc (s^[j] p.1)).length ≤ Lb := by
    intro j hj
    have h1 := hB p.1 U.length j hj
    rw [← hA] at h1
    exact h1.trans (eval_mono B (by omega))
  have h1 := parse_runI M ei eo (fun _ => []) U A [] none
  simp only [List.append_nil] at h1
  have h2 := loop U p.1 Lb (some false) hL
  have hall := rIn_trans h1 h2
  rw [← initList_it] at hall
  have hb : A.length + 1 + (U.length * (2 * Lb + 3 + H.time.eval Lb) + (Lb + 2)) ≤
      timePoly.eval n := by
    simp only [timePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_comp]
    rw [← hLb]
    have hk : U.length * (2 * Lb + 3 + H.time.eval Lb) ≤
        n * (2 * Lb + 3 + H.time.eval Lb) := Nat.mul_le_mul_right _ (by omega)
    omega
  have key : ∀ l : List Bool, l = delimit A ++ U →
      TM2OutputsInTime N l
        (some (List.map (Equiv.refl Bool).invFun (enc (s^[U.length] p.1))))
        (timePoly.eval n) := by
    rintro l rfl
    exact Classical.choice (by
      obtain ⟨m, hle, he⟩ := rIn_mono hall hb
      refine ⟨⟨⟨m, he.trans ?_⟩, hle⟩⟩
      rw [Option.map_some]
      congr 2
      exact (List.map_id _).symm)
  exact key _ hin


/-! ### Part 7: Primitive FinTM2 machines -/

section Primitives

variable {α β γ : Type} [BitEnc α] [BitEnc β] [BitEnc γ]

theorem polyTime_const (b : β) : PolyTime (fun _ : α => b) := by
  let pushRev : List Bool →
      TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool) →
      TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool) :=
    fun l q => l.foldr (fun x acc => .push () (fun _ => x) acc) q
  let target : List Bool := enc b
  let prog : Unit → TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool) := fun _ =>
    .pop () (fun _ o => o) <|
      .branch (fun v => v.isSome)
        (.load (fun _ => none) <| .goto fun _ => ())
        (pushRev target.reverse (.load (fun _ => none) .halt))
  let N : FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Unit
      main := ()
      σ := Option Bool
      initialState := none
      m := prog }
  let cfg (l : Option Unit) (s : List Bool) : N.Cfg := ⟨l, none, fun _ => s⟩
  have stepAux_pushRev (l : List Bool)
      (q : TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool))
      (v : Option Bool) (st : List Bool) :
      TM2.stepAux (pushRev l q) v (fun _ => st) =
        TM2.stepAux q v (fun _ => l.reverse ++ st) := by
    induction l generalizing st with
    | nil => rfl
    | cons x xs ih =>
      show TM2.stepAux (.push () (fun _ => x) (pushRev xs q)) v (fun _ => st) = _
      simp only [TM2.stepAux]
      have hupd : Function.update (fun _ : Unit => st) () (x :: st) = (fun _ : Unit => x :: st) := by
        funext k; cases k; rfl
      rw [hupd, ih (x :: st)]
      simp [List.reverse_cons, List.append_assoc]
  have step_cons (c : Bool) (rest : List Bool) :
      N.step (cfg (some ()) (c :: rest)) = some (cfg (some ()) rest) := by
    show some (TM2.stepAux (prog ()) none (fun _ => c :: rest)) = _
    dsimp only [prog]
    simp only [TM2.stepAux, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true]
    rfl
  have step_nil :
      N.step (cfg (some ()) []) = some (cfg none target) := by
    show some (TM2.stepAux (prog ()) none (fun _ => [])) = _
    dsimp only [prog]
    simp only [TM2.stepAux, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
    have hupd : Function.update (fun _ : Unit => ([] : List Bool)) () [] = (fun _ : Unit => []) := by
      funext k; cases k; rfl
    rw [hupd, stepAux_pushRev]
    simp only [TM2.stepAux, List.reverse_reverse, List.append_nil, cfg]
    rfl
  have run_all (s : List Bool) :
      ∃ n ≤ s.length + 1, (flip bind N.step)^[n] (some (cfg (some ()) s)) =
        some (cfg none target) := by
    induction s with
    | nil => exact rIn_single step_nil
    | cons c s ih =>
      have h := rIn_trans (rIn_single (step_cons c s)) ih
      exact rIn_mono h (by simp; omega)
  have init_eq (l : List Bool) : initList N l = cfg (some ()) l := by
    simp only [initList, cfg, N]; rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l := by
    simp only [haltList, cfg, N]; rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X + 1
            outputsFun := fun a => ?_ }⟩
  set s := enc a
  have hin : List.map (Equiv.refl Bool).invFun (enc a) = s := List.map_id _
  have hout : List.map (Equiv.refl Bool).invFun (enc b) = target := List.map_id _
  have hb : s.length + 1 ≤ (Polynomial.X + 1 : Polynomial ℕ).eval (enc a).length := by simp [s]
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := rIn_mono (run_all s) hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

theorem polyTime_snd : PolyTime (Prod.snd : α × β → β) := by
  let prog : Unit → TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool) := fun _ =>
    .pop () (fun _ o => o) <|
      .branch (fun v => v == some true)
        (.pop () (fun _ _ => none) <| .goto fun _ => ())
        (.load (fun _ => none) .halt)
  let N : FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Unit
      main := ()
      σ := Option Bool
      initialState := none
      m := prog }
  let cfg (l : Option Unit) (s : List Bool) : N.Cfg := ⟨l, none, fun _ => s⟩
  have step_true (c : Bool) (rest : List Bool) :
      N.step (cfg (some ()) (true :: c :: rest)) = some (cfg (some ()) rest) := by
    show some (TM2.stepAux (prog ()) none (fun _ => true :: c :: rest)) = _
    dsimp only [prog]
    simp only [TM2.stepAux, List.head?_cons, List.tail_cons, Function.update_apply, beq_self_eq_true,
      Bool.cond_true]
    rfl
  have step_false (rest : List Bool) :
      N.step (cfg (some ()) (false :: rest)) = some (cfg none rest) := by
    show some (TM2.stepAux (prog ()) none (fun _ => false :: rest)) = _
    dsimp only [prog]
    simp only [TM2.stepAux, List.head?_cons, List.tail_cons, Function.update_apply]
    rfl
  have run_delimit (s t : List Bool) :
      ∃ n ≤ s.length + 1, (flip bind N.step)^[n] (some (cfg (some ()) (delimit s ++ t))) =
        some (cfg none t) := by
    induction s with
    | nil => exact rIn_single (step_false t)
    | cons c s ih =>
      have h := rIn_trans (rIn_single (step_true c (delimit s ++ t))) ih
      exact rIn_mono h (by simp; omega)
  have init_eq (l : List Bool) : initList N l = cfg (some ()) l := by
    simp only [initList, cfg, N]; rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l := by
    simp only [haltList, cfg, N]; rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X
            outputsFun := fun p => ?_ }⟩
  set s := enc p.1
  set t := enc p.2
  have hin : List.map (Equiv.refl Bool).invFun (enc p) = delimit s ++ t := List.map_id _
  have hout : List.map (Equiv.refl Bool).invFun (enc p.2) = t := List.map_id _
  have hlen : (enc p).length = 2 * s.length + 1 + t.length := by
    change (delimit s ++ t).length = _; simp [length_delimit]
  have hb : s.length + 1 ≤ (Polynomial.X : Polynomial ℕ).eval (enc p).length := by
    rw [hlen, Polynomial.eval_X]; omega
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := rIn_mono (run_delimit s t) hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

theorem polyTime_dup : PolyTime (fun a : α => (a, a)) := by
  let prog : Fin 3 → TM2.Stmt (fun _ : Fin 3 => Bool) (Fin 3) (Option Bool)
    | 0 =>
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 1 (fun v => v.getD false) <|
            .push 2 (fun v => v.getD false) <|
            .load (fun _ => none) <| .goto fun _ => 0)
          (.load (fun _ => none) <| .goto fun _ => 1)
    | 1 =>
      .pop 1 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false) <|
            .load (fun _ => none) <| .goto fun _ => 1)
          (.push 0 (fun _ => false) <|
            .load (fun _ => none) <| .goto fun _ => 2)
    | 2 =>
      .pop 2 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false) <|
            .push 0 (fun _ => true) <|
            .load (fun _ => none) <| .goto fun _ => 2)
          (.load (fun _ => none) .halt)
  let N : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 3
      main := 0
      σ := Option Bool
      initialState := none
      m := prog }
  let stk (s0 s1 s2 : List Bool) : Fin 3 → List Bool
    | 0 => s0 | 1 => s1 | 2 => s2
  let cfg (l : Option (Fin 3)) (s0 s1 s2 : List Bool) : N.Cfg := ⟨l, none, stk s0 s1 s2⟩
  have upd0 (s0 s1 s2 a : List Bool) : Function.update (stk s0 s1 s2) 0 a = stk a s1 s2 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s2 a : List Bool) : Function.update (stk s0 s1 s2) 1 a = stk s0 a s2 := by
    funext k; fin_cases k <;> rfl
  have upd2 (s0 s1 s2 a : List Bool) : Function.update (stk s0 s1 s2) 2 a = stk s0 s1 a := by
    funext k; fin_cases k <;> rfl
  have run0 : ∀ (a s1 s2 : List Bool),
      ∃ n ≤ a.length + 1, (flip bind N.step)^[n] (some (cfg (some 0) a s1 s2)) =
        some (cfg (some 1) [] (a.reverse ++ s1) (a.reverse ++ s2)) := by
    intro a
    induction a with
    | nil =>
      intro s1 s2
      refine rIn_single ?_
      show some (TM2.stepAux (prog 0) none (stk [] s1 s2)) = _
      simp only [prog, TM2.stepAux, stk, List.head?_nil, List.tail_nil,
        Option.isSome_none, Bool.cond_false, upd0, cfg, List.reverse_nil, List.nil_append]
      rfl
    | cons x xs ih =>
      intro s1 s2
      have hs : N.step (cfg (some 0) (x :: xs) s1 s2) =
          some (cfg (some 0) xs (x :: s1) (x :: s2)) := by
        show some (TM2.stepAux (prog 0) none (stk (x :: xs) s1 s2)) = _
        simp only [prog, TM2.stepAux, stk, List.head?_cons, List.tail_cons,
          Option.isSome_some, Bool.cond_true, Option.getD_some, upd0, upd1, upd2, cfg]
        rfl
      have h := rIn_trans (rIn_single hs) (ih (x :: s1) (x :: s2))
      rw [List.length_cons, List.reverse_cons, List.append_assoc, List.append_assoc,
        List.singleton_append, List.singleton_append]
      exact rIn_mono h (by omega)
  have run1 : ∀ (b s0 s2 : List Bool),
      ∃ n ≤ b.length + 1, (flip bind N.step)^[n] (some (cfg (some 1) s0 b s2)) =
        some (cfg (some 2) (false :: b.reverse ++ s0) [] s2) := by
    intro b
    induction b with
    | nil =>
      intro s0 s2
      refine rIn_single ?_
      show some (TM2.stepAux (prog 1) none (stk s0 [] s2)) = _
      simp only [prog, TM2.stepAux, stk, List.head?_nil, List.tail_nil, Option.isSome_none,
        Bool.cond_false, upd1, upd0, cfg, List.reverse_nil]
      rfl
    | cons x xs ih =>
      intro s0 s2
      have hs : N.step (cfg (some 1) s0 (x :: xs) s2) =
          some (cfg (some 1) (x :: s0) xs s2) := by
        show some (TM2.stepAux (prog 1) none (stk s0 (x :: xs) s2)) = _
        simp only [prog, TM2.stepAux, stk, List.head?_cons, List.tail_cons, Option.isSome_some,
          Bool.cond_true, Option.getD_some, upd1, upd0, cfg]
        rfl
      have h := rIn_trans (rIn_single hs) (ih (x :: s0) s2)
      rw [List.length_cons, List.reverse_cons, List.cons_append, List.append_assoc,
        List.singleton_append]
      exact rIn_mono h (by omega)
  have run2 : ∀ (c s0 : List Bool),
      ∃ n ≤ c.length + 1, (flip bind N.step)^[n] (some (cfg (some 2) s0 [] c)) =
        some (cfg none ((c.reverse.flatMap fun x => [true, x]) ++ s0) [] []) := by
    intro c
    induction c with
    | nil =>
      intro s0
      refine rIn_single ?_
      show some (TM2.stepAux (prog 2) none (stk s0 [] [])) = _
      simp only [prog, TM2.stepAux, stk, List.head?_nil, List.tail_nil, Option.isSome_none,
        Bool.cond_false, upd2, cfg, List.reverse_nil, List.flatMap_nil, List.nil_append]
      rfl
    | cons x xs ih =>
      intro s0
      have hs : N.step (cfg (some 2) s0 [] (x :: xs)) =
          some (cfg (some 2) (true :: x :: s0) [] xs) := by
        show some (TM2.stepAux (prog 2) none (stk s0 [] (x :: xs))) = _
        simp only [prog, TM2.stepAux, stk, List.head?_cons, List.tail_cons, Option.isSome_some,
          Bool.cond_true, Option.getD_some, upd2, upd0, cfg]
        rfl
      have h := rIn_trans (rIn_single hs) (ih (true :: x :: s0))
      rw [List.length_cons, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.append_assoc, List.cons_append, List.cons_append,
        List.nil_append]
      exact rIn_mono h (by omega)
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] [] := by
    simp only [initList, cfg, N]; congr 1; funext k; fin_cases k <;> rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] [] := by
    simp only [haltList, cfg, N]; congr 1; funext k; fin_cases k <;> rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.C 3 * Polynomial.X + 3
            outputsFun := fun a => ?_ }⟩
  set s := enc a with hs
  have h1 := run0 s [] []
  simp only [List.append_nil] at h1
  have h2 := run1 s.reverse [] s.reverse
  simp only [List.reverse_reverse, List.append_nil] at h2
  have h3 := run2 s.reverse (false :: s)
  simp only [List.reverse_reverse] at h3
  have hall := rIn_trans (rIn_trans h1 h2) h3
  have hout_eq : ((s.flatMap fun x => [true, x]) ++ false :: s) = delimit s ++ s := by
    rw [delimit_eq_flatMap, List.append_assoc]; rfl
  rw [hout_eq] at hall
  have hin : List.map (Equiv.refl Bool).invFun (enc a) = s := List.map_id _
  have hout : List.map (Equiv.refl Bool).invFun (enc (a, a)) = delimit s ++ s := List.map_id _
  have hb : s.length + 1 + (s.reverse.length + 1) + (s.reverse.length + 1) ≤
      (Polynomial.C 3 * Polynomial.X + 3 : Polynomial ℕ).eval (enc a).length := by
    rw [← hs]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_ofNat, List.length_reverse]
    omega
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := rIn_mono hall hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

theorem polyTime_swap : PolyTime (Prod.swap : α × β → β × α) := by
  let prog : Fin 4 → TM2.Stmt (fun _ : Fin 3 => Bool) (Fin 4) (Option Bool)
    | 0 =>
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v == some true)
          (.pop 0 (fun _ o => o) <|
            .push 1 (fun v => v.getD false) <|
            .load (fun _ => none) <| .goto fun _ => 0)
          (.load (fun _ => none) <| .goto fun _ => 1)
    | 1 =>
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 2 (fun v => v.getD false) <|
            .load (fun _ => none) <| .goto fun _ => 1)
          (.load (fun _ => none) <| .goto fun _ => 2)
    | 2 =>
      .pop 1 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false) <|
            .load (fun _ => none) <| .goto fun _ => 2)
          (.push 0 (fun _ => false) <|
            .load (fun _ => none) <| .goto fun _ => 3)
    | 3 =>
      .pop 2 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false) <|
            .push 0 (fun _ => true) <|
            .load (fun _ => none) <| .goto fun _ => 3)
          (.load (fun _ => none) .halt)
  let N : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 4
      main := 0
      σ := Option Bool
      initialState := none
      m := prog }
  let stk (s0 s1 s2 : List Bool) : Fin 3 → List Bool
    | 0 => s0 | 1 => s1 | 2 => s2
  let cfg (l : Option (Fin 4)) (s0 s1 s2 : List Bool) : N.Cfg := ⟨l, none, stk s0 s1 s2⟩
  have upd0 (s0 s1 s2 a : List Bool) : Function.update (stk s0 s1 s2) 0 a = stk a s1 s2 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s2 a : List Bool) : Function.update (stk s0 s1 s2) 1 a = stk s0 a s2 := by
    funext k; fin_cases k <;> rfl
  have upd2 (s0 s1 s2 a : List Bool) : Function.update (stk s0 s1 s2) 2 a = stk s0 s1 a := by
    funext k; fin_cases k <;> rfl
  have run0 : ∀ (a rest s1 : List Bool),
      ∃ n ≤ a.length + 1, (flip bind N.step)^[n] (some (cfg (some 0) (delimit a ++ rest) s1 [])) =
        some (cfg (some 1) rest (a.reverse ++ s1) []) := by
    intro a
    induction a with
    | nil =>
      intro rest s1
      refine rIn_single ?_
      show some (TM2.stepAux (prog 0) none (stk (false :: rest) s1 [])) = _
      simp only [prog, TM2.stepAux, stk, List.head?_cons, List.tail_cons, upd0, cfg,
        List.reverse_nil, List.nil_append]
      rfl
    | cons x xs ih =>
      intro rest s1
      have hs : N.step (cfg (some 0) (true :: x :: (delimit xs ++ rest)) s1 []) =
          some (cfg (some 0) (delimit xs ++ rest) (x :: s1) []) := by
        show some (TM2.stepAux (prog 0) none (stk (true :: x :: (delimit xs ++ rest)) s1 [])) = _
        simp only [prog, TM2.stepAux, stk, List.head?_cons, List.tail_cons,
          beq_self_eq_true, Bool.cond_true, Option.getD_some, upd0, upd1, cfg]
        rfl
      have h := rIn_trans (rIn_single hs) (ih rest (x :: s1))
      rw [List.length_cons, delimit, List.cons_append, List.cons_append, List.reverse_cons,
        List.append_assoc, List.singleton_append]
      exact rIn_mono h (by omega)
  have run1 : ∀ (b s1 s2 : List Bool),
      ∃ n ≤ b.length + 1, (flip bind N.step)^[n] (some (cfg (some 1) b s1 s2)) =
        some (cfg (some 2) [] s1 (b.reverse ++ s2)) := by
    intro b
    induction b with
    | nil =>
      intro s1 s2
      refine rIn_single ?_
      show some (TM2.stepAux (prog 1) none (stk [] s1 s2)) = _
      simp only [prog, TM2.stepAux, stk, List.head?_nil, List.tail_nil, Option.isSome_none,
        Bool.cond_false, upd0, cfg, List.reverse_nil, List.nil_append]
      rfl
    | cons x xs ih =>
      intro s1 s2
      have hs : N.step (cfg (some 1) (x :: xs) s1 s2) =
          some (cfg (some 1) xs s1 (x :: s2)) := by
        show some (TM2.stepAux (prog 1) none (stk (x :: xs) s1 s2)) = _
        simp only [prog, TM2.stepAux, stk, List.head?_cons, List.tail_cons, Option.isSome_some,
          Bool.cond_true, Option.getD_some, upd0, upd2, cfg]
        rfl
      have h := rIn_trans (rIn_single hs) (ih s1 (x :: s2))
      rw [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact rIn_mono h (by omega)
  have run2 : ∀ (s1 s0 s2 : List Bool),
      ∃ n ≤ s1.length + 1, (flip bind N.step)^[n] (some (cfg (some 2) s0 s1 s2)) =
        some (cfg (some 3) (false :: s1.reverse ++ s0) [] s2) := by
    intro s1
    induction s1 with
    | nil =>
      intro s0 s2
      refine rIn_single ?_
      show some (TM2.stepAux (prog 2) none (stk s0 [] s2)) = _
      simp only [prog, TM2.stepAux, stk, List.head?_nil, List.tail_nil, Option.isSome_none,
        Bool.cond_false, upd1, upd0, cfg, List.reverse_nil]
      rfl
    | cons x xs ih =>
      intro s0 s2
      have hs : N.step (cfg (some 2) s0 (x :: xs) s2) =
          some (cfg (some 2) (x :: s0) xs s2) := by
        show some (TM2.stepAux (prog 2) none (stk s0 (x :: xs) s2)) = _
        simp only [prog, TM2.stepAux, stk, List.head?_cons, List.tail_cons, Option.isSome_some,
          Bool.cond_true, Option.getD_some, upd1, upd0, cfg]
        rfl
      have h := rIn_trans (rIn_single hs) (ih (x :: s0) s2)
      rw [List.length_cons, List.reverse_cons, List.cons_append, List.append_assoc,
        List.singleton_append]
      exact rIn_mono h (by omega)
  have run3 : ∀ (s2 s0 : List Bool),
      ∃ n ≤ s2.length + 1, (flip bind N.step)^[n] (some (cfg (some 3) s0 [] s2)) =
        some (cfg none ((s2.reverse.flatMap fun x => [true, x]) ++ s0) [] []) := by
    intro s2
    induction s2 with
    | nil =>
      intro s0
      refine rIn_single ?_
      show some (TM2.stepAux (prog 3) none (stk s0 [] [])) = _
      simp only [prog, TM2.stepAux, stk, List.head?_nil, List.tail_nil, Option.isSome_none,
        Bool.cond_false, upd2, cfg, List.reverse_nil, List.flatMap_nil, List.nil_append]
      rfl
    | cons x xs ih =>
      intro s0
      have hs : N.step (cfg (some 3) s0 [] (x :: xs)) =
          some (cfg (some 3) (true :: x :: s0) [] xs) := by
        show some (TM2.stepAux (prog 3) none (stk s0 [] (x :: xs))) = _
        simp only [prog, TM2.stepAux, stk, List.head?_cons, List.tail_cons, Option.isSome_some,
          Bool.cond_true, Option.getD_some, upd2, upd0, cfg]
        rfl
      have h := rIn_trans (rIn_single hs) (ih (true :: x :: s0))
      rw [List.length_cons, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.append_assoc, List.cons_append, List.cons_append,
        List.nil_append]
      exact rIn_mono h (by omega)
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] [] := by
    simp only [initList, cfg, N]; congr 1; funext k; fin_cases k <;> rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] [] := by
    simp only [haltList, cfg, N]; congr 1; funext k; fin_cases k <;> rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.C 2 * Polynomial.X + 4
            outputsFun := fun p => ?_ }⟩
  set A := enc p.1
  set B := enc p.2
  have h1 := run0 A B []
  simp only [List.append_nil] at h1
  have h2 := run1 B A.reverse []
  simp only [List.append_nil] at h2
  have h3 := run2 A.reverse [] B.reverse
  simp only [List.reverse_reverse, List.append_nil] at h3
  have h4 := run3 B.reverse (false :: A)
  simp only [List.reverse_reverse] at h4
  have hall := rIn_trans (rIn_trans (rIn_trans h1 h2) h3) h4
  have hout_eq : ((B.flatMap fun x => [true, x]) ++ false :: A) = delimit B ++ A := by
    rw [delimit_eq_flatMap, List.append_assoc]; rfl
  rw [hout_eq] at hall
  have hin : List.map (Equiv.refl Bool).invFun (enc p) = delimit A ++ B := List.map_id _
  have hout : List.map (Equiv.refl Bool).invFun (enc p.swap) = delimit B ++ A := List.map_id _
  have hlen : (enc p).length = 2 * A.length + 1 + B.length := by
    change (delimit A ++ B).length = _; simp [length_delimit]
  have hb : A.length + 1 + (B.length + 1) + (A.reverse.length + 1) + (B.reverse.length + 1) ≤
      (Polynomial.C 2 * Polynomial.X + 4 : Polynomial ℕ).eval (enc p).length := by
    rw [hlen]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_ofNat, List.length_reverse]
    omega
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := rIn_mono hall hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

theorem polyTime_select :
    PolyTime (fun p : Bool × (α × α) => if p.1 then p.2.1 else p.2.2) := by
  let prog : Fin 5 → TM2.Stmt (fun _ : Bool => Bool) (Fin 5) (Option Bool)
    | 0 =>
      .pop false (fun _ _ => none) <|
        .pop false (fun _ o => o) <|
          .pop false (fun v _ => v) <|
            .branch (fun v => v.getD false)
              (.load (fun _ => none) <| .goto fun _ => 1)
              (.load (fun _ => none) <| .goto fun _ => 4)
    | 1 =>
      .pop false (fun _ o => o) <|
        .branch (fun v => v == some true)
          (.pop false (fun _ o => o) <|
            .push true (fun v => v.getD false) <|
            .load (fun _ => none) <| .goto fun _ => 1)
          (.load (fun _ => none) <| .goto fun _ => 2)
    | 2 =>
      .pop false (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.load (fun _ => none) <| .goto fun _ => 2)
          (.load (fun _ => none) <| .goto fun _ => 3)
    | 3 =>
      .pop true (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push false (fun v => v.getD false) <|
            .load (fun _ => none) <| .goto fun _ => 3)
          (.load (fun _ => none) .halt)
    | 4 =>
      .pop false (fun _ o => o) <|
        .branch (fun v => v == some true)
          (.pop false (fun _ _ => none) <| .goto fun _ => 4)
          (.load (fun _ => none) .halt)
  let N : FinTM2 :=
    { K := Bool
      k₀ := false
      k₁ := false
      Γ := fun _ => Bool
      Λ := Fin 5
      main := 0
      σ := Option Bool
      initialState := none
      m := prog }
  let stk (s0 s1 : List Bool) : Bool → List Bool
    | false => s0 | true => s1
  let cfg (l : Option (Fin 5)) (s0 s1 : List Bool) : N.Cfg := ⟨l, none, stk s0 s1⟩
  have updF (s0 s1 a : List Bool) : Function.update (stk s0 s1) false a = stk a s1 := by
    funext k; cases k <;> rfl
  have updT (s0 s1 a : List Bool) : Function.update (stk s0 s1) true a = stk s0 a := by
    funext k; cases k <;> rfl
  have step0 (c : Bool) (rest : List Bool) :
      N.step (cfg (some 0) (true :: c :: false :: rest) []) =
        some (cfg (some (if c then 1 else 4)) rest []) := by
    show some (TM2.stepAux (prog 0) none (stk (true :: c :: false :: rest) [])) = _
    cases c
    · simp only [prog, TM2.stepAux, stk, List.head?_cons, List.tail_cons, Option.getD_some,
        Bool.cond_false, updF, cfg]; rfl
    · simp only [prog, TM2.stepAux, stk, List.head?_cons, List.tail_cons, Option.getD_some,
        Bool.cond_true, updF, cfg]; rfl
  have run1 : ∀ (a rest s1 : List Bool),
      ∃ n ≤ a.length + 1, (flip bind N.step)^[n] (some (cfg (some 1) (delimit a ++ rest) s1)) =
        some (cfg (some 2) rest (a.reverse ++ s1)) := by
    intro a
    induction a with
    | nil =>
      intro rest s1
      refine rIn_single ?_
      show some (TM2.stepAux (prog 1) none (stk (false :: rest) s1)) = _
      simp only [prog, TM2.stepAux, stk, List.head?_cons, List.tail_cons, updF, cfg,
        List.reverse_nil, List.nil_append]
      rfl
    | cons x xs ih =>
      intro rest s1
      have hs : N.step (cfg (some 1) (true :: x :: (delimit xs ++ rest)) s1) =
          some (cfg (some 1) (delimit xs ++ rest) (x :: s1)) := by
        show some (TM2.stepAux (prog 1) none (stk (true :: x :: (delimit xs ++ rest)) s1)) = _
        simp only [prog, TM2.stepAux, stk, List.head?_cons, List.tail_cons, beq_self_eq_true,
          Bool.cond_true, Option.getD_some, updF, updT, cfg]
        rfl
      have h := rIn_trans (rIn_single hs) (ih rest (x :: s1))
      rw [List.length_cons, delimit, List.cons_append, List.cons_append, List.reverse_cons,
        List.append_assoc, List.singleton_append]
      exact rIn_mono h (by omega)
  have run2 : ∀ (b s1 : List Bool),
      ∃ n ≤ b.length + 1, (flip bind N.step)^[n] (some (cfg (some 2) b s1)) =
        some (cfg (some 3) [] s1) := by
    intro b
    induction b with
    | nil =>
      intro s1
      refine rIn_single ?_
      show some (TM2.stepAux (prog 2) none (stk [] s1)) = _
      simp only [prog, TM2.stepAux, stk, List.head?_nil, List.tail_nil, Option.isSome_none,
        Bool.cond_false, updF, cfg]
      rfl
    | cons x xs ih =>
      intro s1
      have hs : N.step (cfg (some 2) (x :: xs) s1) = some (cfg (some 2) xs s1) := by
        show some (TM2.stepAux (prog 2) none (stk (x :: xs) s1)) = _
        simp only [prog, TM2.stepAux, stk, List.head?_cons, List.tail_cons, Option.isSome_some,
          Bool.cond_true, updF, cfg]
        rfl
      exact rIn_mono (rIn_trans (rIn_single hs) (ih s1)) (by simp; omega)
  have run3 : ∀ (s1 s0 : List Bool),
      ∃ n ≤ s1.length + 1, (flip bind N.step)^[n] (some (cfg (some 3) s0 s1)) =
        some (cfg none (s1.reverse ++ s0) []) := by
    intro s1
    induction s1 with
    | nil =>
      intro s0
      refine rIn_single ?_
      show some (TM2.stepAux (prog 3) none (stk s0 [])) = _
      simp only [prog, TM2.stepAux, stk, List.head?_nil, List.tail_nil, Option.isSome_none,
        Bool.cond_false, updT, cfg, List.reverse_nil, List.nil_append]
      rfl
    | cons x xs ih =>
      intro s0
      have hs : N.step (cfg (some 3) s0 (x :: xs)) = some (cfg (some 3) (x :: s0) xs) := by
        show some (TM2.stepAux (prog 3) none (stk s0 (x :: xs))) = _
        simp only [prog, TM2.stepAux, stk, List.head?_cons, List.tail_cons, Option.isSome_some,
          Bool.cond_true, Option.getD_some, updT, updF, cfg]
        rfl
      have h := rIn_trans (rIn_single hs) (ih (x :: s0))
      rw [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact rIn_mono h (by omega)
  have run4 : ∀ (a rest : List Bool),
      ∃ n ≤ a.length + 1, (flip bind N.step)^[n] (some (cfg (some 4) (delimit a ++ rest) [])) =
        some (cfg none rest []) := by
    intro a
    induction a with
    | nil =>
      intro rest
      refine rIn_single ?_
      show some (TM2.stepAux (prog 4) none (stk (false :: rest) [])) = _
      simp only [prog, TM2.stepAux, stk, List.head?_cons, List.tail_cons, updF, cfg]
      rfl
    | cons x xs ih =>
      intro rest
      have hs : N.step (cfg (some 4) (true :: x :: (delimit xs ++ rest)) []) =
          some (cfg (some 4) (delimit xs ++ rest) []) := by
        show some (TM2.stepAux (prog 4) none (stk (true :: x :: (delimit xs ++ rest)) [])) = _
        simp only [prog, TM2.stepAux, stk, List.head?_cons, List.tail_cons, beq_self_eq_true,
          Bool.cond_true, updF, cfg]
        rfl
      have h := rIn_trans (rIn_single hs) (ih rest)
      rw [List.length_cons, delimit, List.cons_append, List.cons_append]
      exact rIn_mono h (by omega)
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] := by
    simp only [initList, cfg, N]; congr 1; funext k; cases k <;> rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] := by
    simp only [haltList, cfg, N]; congr 1; funext k; cases k <;> rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.C 2 * Polynomial.X + 4
            outputsFun := fun p => ?_ }⟩
  rcases p with ⟨c, a, b⟩
  set A := enc a
  set B := enc b
  cases c
  · have henc : enc (false, (a, b)) = true :: false :: false :: (delimit A ++ B) := rfl
    have hlen : (enc (false, (a, b))).length = 3 + (2 * A.length + 1 + B.length) := by
      rw [henc]; simp [length_delimit]; omega
    have hin : List.map (Equiv.refl Bool).invFun (enc (false, (a, b))) =
        true :: false :: false :: (delimit A ++ B) := by rw [henc]; exact List.map_id _
    have hout : List.map (Equiv.refl Bool).invFun (enc b) = B := List.map_id _
    have hall := rIn_trans (rIn_single (step0 false (delimit A ++ B))) (run4 A B)
    have hb : 1 + (A.length + 1) ≤
        (Polynomial.C 2 * Polynomial.X + 4 : Polynomial ℕ).eval (enc (false, (a, b))).length := by
      rw [hlen]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_ofNat]
      omega
    dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hin, hout]
    exact Classical.choice (by
      obtain ⟨n, hle, he⟩ := rIn_mono hall hb
      rw [← init_eq, ← halt_eq] at he
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)
  · have henc : enc (true, (a, b)) = true :: true :: false :: (delimit A ++ B) := rfl
    have hlen : (enc (true, (a, b))).length = 3 + (2 * A.length + 1 + B.length) := by
      rw [henc]; simp [length_delimit]; omega
    have hin : List.map (Equiv.refl Bool).invFun (enc (true, (a, b))) =
        true :: true :: false :: (delimit A ++ B) := by rw [henc]; exact List.map_id _
    have hout : List.map (Equiv.refl Bool).invFun (enc a) = A := List.map_id _
    have h0 := rIn_single (step0 true (delimit A ++ B))
    have h1 := run1 A B []
    simp only [List.append_nil] at h1
    have h2 := run2 B A.reverse
    have h3 := run3 A.reverse []
    simp only [List.reverse_reverse, List.append_nil] at h3
    have hall := rIn_trans (rIn_trans (rIn_trans h0 h1) h2) h3
    have hb : 1 + (A.length + 1) + (B.length + 1) + (A.reverse.length + 1) ≤
        (Polynomial.C 2 * Polynomial.X + 4 : Polynomial ℕ).eval (enc (true, (a, b))).length := by
      rw [hlen]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_ofNat, List.length_reverse]
      omega
    dsimp only
    simp only [↓reduceIte]
    rw [hin, hout]
    exact Classical.choice (by
      obtain ⟨n, hle, he⟩ := rIn_mono hall hb
      rw [← init_eq, ← halt_eq] at he
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)

theorem polyTime_cons : PolyTime (fun p : Bool × List Bool => p.1 :: p.2) := by
  let prog : Unit → TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool) := fun _ =>
    .pop () (fun _ _ => none) <|
      .pop () (fun _ o => o) <|
        .pop () (fun v _ => v) <|
          .push () (fun v => v.getD false) <|
            .load (fun _ => none) .halt
  let N : FinTM2 :=
    { K := Unit, k₀ := (), k₁ := (), Γ := fun _ => Bool, Λ := Unit, main := (),
      σ := Option Bool, initialState := none, m := prog }
  refine ⟨{ tm := N, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool,
            time := 1, outputsFun := fun p => ?_ }⟩
  rcases p with ⟨b, l⟩
  have hin : List.map (Equiv.refl Bool).invFun (enc (b, l)) = true :: b :: false :: l :=
    List.map_id _
  have hout : List.map (Equiv.refl Bool).invFun (enc (b :: l)) = b :: l := List.map_id _
  rw [hin, hout]
  refine ⟨⟨1, ?_⟩, by simp⟩
  change N.step (initList N (true :: b :: false :: l)) = some (haltList N (b :: l))
  show some (TM2.stepAux (prog ()) none (initList N (true :: b :: false :: l)).stk) = _
  have hinit : (initList N (true :: b :: false :: l)).stk = fun _ => true :: b :: false :: l := by
    funext k; cases k; rfl
  have hhalt : haltList N (b :: l) = ⟨none, none, fun _ => b :: l⟩ := by
    simp only [haltList, N]; rfl
  rw [hinit, hhalt]
  simp only [prog, TM2.stepAux, List.tail_cons]
  rfl

theorem polyTime_tail : PolyTime (List.tail : List Bool → List Bool) := by
  let prog : Unit → TM2.Stmt (fun _ : Unit => Bool) Unit Unit := fun _ =>
    .pop () (fun _ _ => ()) .halt
  let N : FinTM2 :=
    { K := Unit, k₀ := (), k₁ := (), Γ := fun _ => Bool, Λ := Unit, main := (),
      σ := Unit, initialState := (), m := prog }
  refine ⟨{ tm := N, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool,
            time := 1, outputsFun := fun l => ?_ }⟩
  have hin : List.map (Equiv.refl Bool).invFun (enc l) = l := List.map_id _
  have hout : List.map (Equiv.refl Bool).invFun (enc l.tail) = l.tail := List.map_id _
  rw [hin, hout]
  refine ⟨⟨1, ?_⟩, by simp⟩
  change N.step (initList N l) = some (haltList N l.tail)
  show some (TM2.stepAux (prog ()) () (initList N l).stk) = _
  have hinit : (initList N l).stk = fun _ => l := by funext k; cases k; rfl
  have hhalt : haltList N l.tail = ⟨none, (), fun _ => l.tail⟩ := by
    simp only [haltList, N]; rfl
  rw [hinit, hhalt]
  simp only [prog, TM2.stepAux]
  rfl

private theorem polyTime_headFn (f : Option Bool → Bool) :
    PolyTime (fun l : List Bool => f l.head?) := by
  let prog : Bool → TM2.Stmt (fun _ : Unit => Bool) Bool (Bool × Bool)
    | false =>
      .pop () (fun _ o => (f o, false)) <| .goto fun _ => true
    | true =>
      .pop () (fun v o => (v.1, o.isNone)) <|
        .branch (fun v => v.2)
          (.push () (fun v => v.1) <| .load (fun _ => (false, false)) .halt)
          (.goto fun _ => true)
  let N : FinTM2 :=
    { K := Unit, k₀ := (), k₁ := (), Γ := fun _ => Bool, Λ := Bool, main := false,
      σ := Bool × Bool, initialState := (false, false), m := prog }
  let cfg (l : Option Bool) (v : Bool × Bool) (s : List Bool) : N.Cfg := ⟨l, v, fun _ => s⟩
  have upd (s a : List Bool) : Function.update (fun _ : Unit => s) () a = (fun _ => a) := by
    funext k; cases k; rfl
  have runDrain : ∀ (res : Bool) (s : List Bool),
      ∃ n ≤ s.length + 1, (flip bind N.step)^[n] (some (cfg (some true) (res, false) s)) =
        some (cfg none (false, false) [res]) := by
    intro res s
    induction s with
    | nil =>
      refine rIn_single ?_
      show some (TM2.stepAux (prog true) (res, false) (fun _ => [])) = _
      simp only [prog, TM2.stepAux, List.head?_nil, List.tail_nil, Option.isNone_none,
        Bool.cond_true, upd, cfg]
      rfl
    | cons x xs ih =>
      have hs : N.step (cfg (some true) (res, false) (x :: xs)) =
          some (cfg (some true) (res, false) xs) := by
        show some (TM2.stepAux (prog true) (res, false) (fun _ => x :: xs)) = _
        simp only [prog, TM2.stepAux, List.head?_cons, List.tail_cons, Option.isNone_some,
          Bool.cond_false, upd, cfg]
        rfl
      exact rIn_mono (rIn_trans (rIn_single hs) ih) (by simp; omega)
  have step0 (l : List Bool) :
      N.step (cfg (some false) (false, false) l) =
        some (cfg (some true) (f l.head?, false) l.tail) := by
    show some (TM2.stepAux (prog false) (false, false) (fun _ => l)) = _
    simp only [prog, TM2.stepAux, upd, cfg]
    rfl
  have init_eq (l : List Bool) : initList N l = cfg (some false) (false, false) l := by
    simp only [initList, cfg, N]; rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none (false, false) l := by
    simp only [haltList, cfg, N]; rfl
  refine ⟨{ tm := N, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool,
            time := Polynomial.X + 2, outputsFun := fun l => ?_ }⟩
  have hin : List.map (Equiv.refl Bool).invFun (enc l) = l := List.map_id _
  have hout : List.map (Equiv.refl Bool).invFun (enc (f l.head?)) = [f l.head?] := List.map_id _
  have hall := rIn_trans (rIn_single (step0 l)) (runDrain (f l.head?) l.tail)
  have hb : 1 + (l.tail.length + 1) ≤ (Polynomial.X + 2 : Polynomial ℕ).eval (enc l).length := by
    change 1 + (l.tail.length + 1) ≤ (Polynomial.X + 2 : Polynomial ℕ).eval l.length
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat, List.length_tail]
    omega
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := rIn_mono hall hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

theorem polyTime_headD : PolyTime (fun l : List Bool => l.headD false) := by
  refine polyTime_of_eq (polyTime_headFn (fun o => o.getD false)) ?_
  intro l; cases l <;> rfl

theorem polyTime_isNil : PolyTime (fun l : List Bool => l.isEmpty) := by
  refine polyTime_of_eq (polyTime_headFn Option.isNone) ?_
  intro l; cases l <;> rfl

end Primitives

/-! ### Part 8: Derived combinators -/

section Combinators

variable {α β γ δ : Type} [BitEnc α] [BitEnc β] [BitEnc γ] [BitEnc δ]

theorem polyTime_fst : PolyTime (Prod.fst : α × β → α) :=
  polyTime_of_eq (polyTime_comp polyTime_snd polyTime_swap) (fun _ => rfl)

theorem polyTime_prodMap_left {f : α → γ} (hf : PolyTime f) :
    PolyTime (Prod.map f (id : β → β)) :=
  polyTime_of_eq (polyTime_comp polyTime_swap (polyTime_comp (polyTime_prodMap_right hf) polyTime_swap))
    (fun _ => rfl)

theorem polyTime_pair {f : α → β} {g : α → γ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun a => (f a, g a)) :=
  polyTime_of_eq
    (polyTime_comp (polyTime_prodMap_left hf) (polyTime_comp (polyTime_prodMap_right hg) polyTime_dup))
    (fun _ => rfl)

theorem polyTime_ite {c : α → Bool} {f g : α → β}
    (hc : PolyTime c) (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun a => if c a then f a else g a) :=
  polyTime_of_eq (polyTime_comp polyTime_select (polyTime_pair hc (polyTime_pair hf hg)))
    (fun _ => rfl)

theorem polyTime_boolNot : PolyTime (fun b : Bool => !b) :=
  polyTime_of_eq (polyTime_ite polyTime_id (polyTime_const false) (polyTime_const true))
    (fun b => by cases b <;> rfl)

theorem polyTime_boolAnd : PolyTime (fun p : Bool × Bool => p.1 && p.2) :=
  polyTime_of_eq (polyTime_ite polyTime_fst polyTime_snd (polyTime_const false))
    (fun ⟨a, b⟩ => by cases a <;> rfl)

theorem polyTime_boolOr : PolyTime (fun p : Bool × Bool => p.1 || p.2) :=
  polyTime_of_eq (polyTime_ite polyTime_fst (polyTime_const true) polyTime_snd)
    (fun ⟨a, b⟩ => by cases a <;> rfl)

theorem polyTime_boolXor : PolyTime (fun p : Bool × Bool => xor p.1 p.2) :=
  polyTime_of_eq
    (polyTime_ite polyTime_fst (polyTime_comp polyTime_boolNot polyTime_snd) polyTime_snd)
    (fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl)

def revStep (p : List Bool × List Bool) : List Bool × List Bool :=
  if p.1.isEmpty then p else (p.1.tail, p.1.headD false :: p.2)

lemma revStep_iterate (a b : List Bool) :
    revStep^[a.length] (a, b) = ([], a.reverse ++ b) := by
  induction a generalizing b with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    change revStep^[xs.length] (xs, x :: b) = _
    rw [ih (x :: b), List.reverse_cons, List.append_assoc, List.singleton_append]

lemma revStep_enc_le (p : List Bool × List Bool) :
    (enc (revStep p)).length ≤ (enc p).length := by
  rcases p with ⟨a, b⟩
  cases a with
  | nil => simp [revStep]
  | cons x xs =>
    change (delimit xs ++ (x :: b)).length ≤ (delimit (x :: xs) ++ b).length
    simp [length_delimit]; omega

lemma revStep_iterate_enc_le (p : List Bool × List Bool) (j : ℕ) :
    (enc (revStep^[j] p)).length ≤ (enc p).length := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (revStep_enc_le _).trans ih

theorem polyTime_revAppend : PolyTime (fun p : List Bool × List Bool => p.1.reverse ++ p.2) := by
  have hstep : PolyTime revStep := by
    refine polyTime_ite (polyTime_comp polyTime_isNil polyTime_fst) polyTime_id ?_
    exact polyTime_pair (polyTime_comp polyTime_tail polyTime_fst)
      (polyTime_comp polyTime_cons (polyTime_pair (polyTime_comp polyTime_headD polyTime_fst) polyTime_snd))
  have hit := polyTime_iterate revStep hstep Polynomial.X (fun p k j _ => by
    simp only [Polynomial.eval_X]
    exact (revStep_iterate_enc_le p j).trans (Nat.le_add_right _ _))
  refine polyTime_of_eq
    (polyTime_comp polyTime_snd (polyTime_comp hit (polyTime_pair polyTime_id polyTime_fst))) ?_
  intro ⟨a, b⟩
  simp only [Function.comp_apply, id_eq, revStep_iterate]

theorem polyTime_reverse : PolyTime (List.reverse : List Bool → List Bool) := by
  refine polyTime_of_eq
    (polyTime_comp polyTime_revAppend (polyTime_pair polyTime_id (polyTime_const ([] : List Bool)))) ?_
  intro l; simp

theorem polyTime_append : PolyTime (fun p : List Bool × List Bool => p.1 ++ p.2) := by
  refine polyTime_of_eq
    (polyTime_comp polyTime_revAppend (polyTime_prodMap_left polyTime_reverse)) ?_
  intro p; simp

end Combinators


/-! ### Part 9: Binary arithmetic, `Nat.pair`, `Nat.unpair`, slicing, XOR, and `InP (vFgmzs p V)` -/

section BitArithmetic

def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: l => (if b then 1 else 0) + 2 * bitsToNat l

lemma bitsToNat_nil : bitsToNat [] = 0 := rfl

lemma bitsToNat_cons (b : Bool) (l : List Bool) :
    bitsToNat (b :: l) = (if b then 1 else 0) + 2 * bitsToNat l := rfl

lemma bitsToNat_append (a b : List Bool) :
    bitsToNat (a ++ b) = bitsToNat a + 2 ^ a.length * bitsToNat b := by
  induction a with
  | nil => simp [bitsToNat]
  | cons x xs ih =>
    simp only [List.cons_append, bitsToNat, ih, List.length_cons, pow_succ']
    ring

lemma bitsToNat_lt_two_pow (l : List Bool) : bitsToNat l < 2 ^ l.length := by
  induction l with
  | nil => simp [bitsToNat]
  | cons b xs ih =>
    simp only [bitsToNat, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

lemma bitsToNat_encodePosNum (p : PosNum) : bitsToNat (encodePosNum p) = (p : ℕ) := by
  induction p with
  | one => rfl
  | bit0 p ih =>
    simp only [encodePosNum, bitsToNat, ih]
    change 0 + 2 * (p : ℕ) = (p : ℕ) + (p : ℕ)
    omega
  | bit1 p ih =>
    simp only [encodePosNum, bitsToNat, ih]
    change 1 + 2 * (p : ℕ) = (p : ℕ) + (p : ℕ) + 1
    omega

lemma bitsToNat_encodeNat (n : ℕ) : bitsToNat (encodeNat n) = n := by
  unfold encodeNat
  have hcast : ((n : Num) : ℕ) = n := by simp
  cases hn : (n : Num) with
  | zero =>
    rw [hn] at hcast
    exact hcast
  | pos p =>
    rw [hn] at hcast
    simp only [encodeNum, bitsToNat_encodePosNum]
    simpa [Num.cast_pos] using hcast

lemma encodeNat_posNum (p : PosNum) : encodeNat (p : ℕ) = encodePosNum p := by
  unfold encodeNat
  have h : ((p : ℕ) : Num) = Num.pos p := Num.to_nat_inj.mp (by simp)
  rw [h]; rfl

lemma encodeNat_two_mul_add (b : Bool) (m : ℕ) (hm : m ≠ 0) :
    encodeNat ((if b then 1 else 0) + 2 * m) = b :: encodeNat m := by
  have hcast : ((m : Num) : ℕ) = m := by simp
  cases hn : (m : Num) with
  | zero =>
    rw [hn] at hcast
    exact absurd hcast.symm hm
  | pos p =>
    rw [hn] at hcast
    have hp : (p : ℕ) = m := by simpa [Num.cast_pos] using hcast
    rw [← hp, encodeNat_posNum]
    cases b
    · have h0 : (0 + 2 * (p : ℕ)) = ((PosNum.bit0 p : PosNum) : ℕ) := by
        change 0 + 2 * (p : ℕ) = (p : ℕ) + (p : ℕ); omega
      simp only [Bool.false_eq_true, ↓reduceIte, h0, encodeNat_posNum, encodePosNum]
    · have h1 : (1 + 2 * (p : ℕ)) = ((PosNum.bit1 p : PosNum) : ℕ) := by
        change 1 + 2 * (p : ℕ) = (p : ℕ) + (p : ℕ) + 1; omega
      simp only [↓reduceIte, h1, encodeNat_posNum, encodePosNum]

lemma encodePosNum_getLast (p : PosNum) :
    (encodePosNum p).getLast (encodePosNum_nonempty p) = true := by
  induction p with
  | one => rfl
  | bit0 p ih =>
    simp only [encodePosNum]
    rw [List.getLast_cons (encodePosNum_nonempty p)]
    exact ih
  | bit1 p ih =>
    simp only [encodePosNum]
    rw [List.getLast_cons (encodePosNum_nonempty p)]
    exact ih

lemma encodeNat_getLast (n : ℕ) (h : encodeNat n ≠ []) : (encodeNat n).getLast h = true := by
  unfold encodeNat at h ⊢
  revert h
  generalize (n : Num) = m
  cases m with
  | zero => intro h; exact absurd rfl h
  | pos p => intro _; exact encodePosNum_getLast p

lemma nat_lt_two_pow_encodeNat (n : ℕ) : n < 2 ^ (encodeNat n).length := by
  simpa [bitsToNat_encodeNat] using bitsToNat_lt_two_pow (encodeNat n)

lemma two_pow_pred_le_of_pos (n : ℕ) (hn : 0 < n) :
    2 ^ ((encodeNat n).length - 1) ≤ n := by
  have hne : encodeNat n ≠ [] := by
    intro heq
    have := bitsToNat_encodeNat n
    rw [heq] at this
    simp [bitsToNat] at this
    omega
  have hlast := encodeNat_getLast n hne
  have hsplit : encodeNat n = (encodeNat n).dropLast ++ [true] := by
    have := (List.dropLast_append_getLast hne).symm
    rwa [hlast] at this
  have hlen : (encodeNat n).dropLast.length = (encodeNat n).length - 1 := by simp
  have hval := bitsToNat_encodeNat n
  rw [hsplit, bitsToNat_append, hlen] at hval
  simp only [bitsToNat, ↓reduceIte, Nat.mul_zero, Nat.add_zero, Nat.mul_one] at hval
  omega

lemma length_encodeNat_le_of_le {a b : ℕ} (h : a ≤ b) :
    (encodeNat a).length ≤ (encodeNat b).length := by
  by_cases ha : a = 0
  · subst ha; simp [encodeNat, encodeNum]
  · have h1 := two_pow_pred_le_of_pos a (Nat.pos_of_ne_zero ha)
    have h2 := nat_lt_two_pow_encodeNat b
    have hlt' : (encodeNat a).length - 1 < (encodeNat b).length :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
    omega

lemma length_encodeNat_add_le (a b : ℕ) :
    (encodeNat (a + b)).length ≤ max (encodeNat a).length (encodeNat b).length + 1 := by
  by_cases hab : a + b = 0
  · rw [hab]; simp [encodeNat, encodeNum]
  · have h1 := two_pow_pred_le_of_pos (a + b) (Nat.pos_of_ne_zero hab)
    have ha := nat_lt_two_pow_encodeNat a
    have hb := nat_lt_two_pow_encodeNat b
    have hm1 : 2 ^ (encodeNat a).length ≤ 2 ^ max (encodeNat a).length (encodeNat b).length :=
      Nat.pow_le_pow_right (by decide) (le_max_left _ _)
    have hm2 : 2 ^ (encodeNat b).length ≤ 2 ^ max (encodeNat a).length (encodeNat b).length :=
      Nat.pow_le_pow_right (by decide) (le_max_right _ _)
    have hsum : a + b < 2 ^ (max (encodeNat a).length (encodeNat b).length + 1) := by
      rw [pow_succ']; omega
    have hlt : (encodeNat (a + b)).length - 1 < max (encodeNat a).length (encodeNat b).length + 1 :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
    omega

lemma encodeNat_bitsToNat_of_last (l : List Bool)
    (hl : ∀ h : l ≠ [], l.getLast h = true) :
    encodeNat (bitsToNat l) = l := by
  induction l with
  | nil => rfl
  | cons b xs ih =>
    cases xs with
    | nil =>
      have hb : b = true := hl (List.cons_ne_nil _ _)
      subst hb; rfl
    | cons y ys =>
      have hne : y :: ys ≠ [] := List.cons_ne_nil _ _
      have hlast_xs : ∀ h : y :: ys ≠ [], (y :: ys).getLast h = true := by
        intro h
        have := hl (List.cons_ne_nil b (y :: ys))
        rwa [List.getLast_cons hne] at this
      have ih' := ih hlast_xs
      have hnz : bitsToNat (y :: ys) ≠ 0 := by
        intro hz
        rw [hz] at ih'
        exact absurd ih' (by simp [encodeNat, encodeNum])
      rw [bitsToNat_cons, encodeNat_two_mul_add b _ hnz, ih']

/-- Strip one leading `false` from an MSB-first bitlist. -/
def stripLeadStep (l : List Bool) : List Bool :=
  if l.isEmpty then [] else if l.headD false then l else l.tail

lemma stripLeadStep_len_le (l : List Bool) : (stripLeadStep l).length ≤ l.length := by
  cases l with
  | nil => simp [stripLeadStep]
  | cons b xs => cases b <;> simp [stripLeadStep]

lemma stripLeadStep_iterate_len_le (l : List Bool) (j : ℕ) :
    (stripLeadStep^[j] l).length ≤ l.length := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [Function.iterate_succ_apply']; exact (stripLeadStep_len_le _).trans ih

lemma bitsToNat_reverse_stripLeadStep (l : List Bool) :
    bitsToNat (stripLeadStep l).reverse = bitsToNat l.reverse := by
  cases l with
  | nil => rfl
  | cons b xs =>
    cases b
    · simp only [stripLeadStep, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.headD_cons, List.tail_cons, List.reverse_cons, bitsToNat_append, bitsToNat]
      ring
    · simp [stripLeadStep]

lemma bitsToNat_reverse_stripLeadStep_iterate (l : List Bool) (j : ℕ) :
    bitsToNat (stripLeadStep^[j] l).reverse = bitsToNat l.reverse := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', bitsToNat_reverse_stripLeadStep, ih]

lemma stripLeadStep_iterate_head_true (l : List Bool) (k : ℕ) (hk : l.length ≤ k) :
    ∀ h : stripLeadStep^[k] l ≠ [], (stripLeadStep^[k] l).head h = true := by
  induction l generalizing k with
  | nil =>
    have hnil : ∀ m, stripLeadStep^[m] [] = [] := by
      intro m; induction m with
      | zero => rfl
      | succ m ihm => rw [Function.iterate_succ_apply', ihm]; rfl
    intro h; exact absurd (hnil k) h
  | cons b xs ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      cases b with
      | true =>
        have hfix : ∀ m, stripLeadStep^[m] (true :: xs) = true :: xs := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm => rw [Function.iterate_succ_apply', ihm]; rfl
        intro h
        simp [hfix]
      | false =>
        rw [Function.iterate_succ_apply]
        change ∀ h : stripLeadStep^[k] xs ≠ [], (stripLeadStep^[k] xs).head h = true
        exact ih k (by simp at hk; omega)

def normalize (l : List Bool) : List Bool :=
  (stripLeadStep^[l.length] l.reverse).reverse

lemma bitsToNat_normalize (l : List Bool) : bitsToNat (normalize l) = bitsToNat l := by
  unfold normalize
  rw [bitsToNat_reverse_stripLeadStep_iterate, List.reverse_reverse]

lemma normalize_eq_encodeNat (l : List Bool) : normalize l = encodeNat (bitsToNat l) := by
  rw [← bitsToNat_normalize l]
  symm
  refine encodeNat_bitsToNat_of_last (normalize l) ?_
  intro h
  have hrev_ne : stripLeadStep^[l.length] l.reverse ≠ [] := by
    intro heq
    apply h
    simp [normalize, heq]
  have hhead := stripLeadStep_iterate_head_true l.reverse l.length (by simp) hrev_ne
  have hrev2 : (stripLeadStep^[l.length] l.reverse).reverse ≠ [] := h
  exact (List.getLast_reverse hrev2).trans hhead

theorem polyTime_normalize : PolyTime normalize := by
  have hstep : PolyTime stripLeadStep := by
    refine polyTime_ite polyTime_isNil (polyTime_const ([] : List Bool)) ?_
    exact polyTime_ite polyTime_headD polyTime_id polyTime_tail
  have hit := polyTime_iterate stripLeadStep hstep Polynomial.X (fun a k j _ => by
    simp only [Polynomial.eval_X]
    exact (stripLeadStep_iterate_len_le a j).trans (Nat.le_add_right _ _))
  refine polyTime_of_eq
    (polyTime_comp' polyTime_reverse
      (polyTime_comp' hit (polyTime_pair polyTime_reverse polyTime_id))) ?_
  intro l; rfl

theorem polyTime_natToBits : PolyTime (encodeNat : ℕ → List Bool) :=
  polyTime_of_enc_eq polyTime_id (fun _ => rfl)

theorem polyTime_bitsToNat : PolyTime (bitsToNat : List Bool → ℕ) :=
  polyTime_of_enc_eq polyTime_normalize (fun l => (normalize_eq_encodeNat l).symm)

lemma polyTime_consConst {α : Type} [BitEnc α] (b : Bool) {f : α → List Bool} (hf : PolyTime f) :
    PolyTime (fun x => b :: f x) :=
  polyTime_of_eq (polyTime_comp polyTime_cons (polyTime_pair (polyTime_const b) hf)) (fun _ => rfl)

lemma drop_tail (l : List Bool) (k : ℕ) : l.tail.drop k = l.drop (k + 1) := by
  cases l <;> simp

/-! ### Binary addition, comparison, subtraction, multiplication, square root, pairing -/

def addStep (st : (List Bool × List Bool) × (Bool × List Bool)) :
    (List Bool × List Bool) × (Bool × List Bool) :=
  let a := st.1.1
  let b := st.1.2
  let c := st.2.1
  let acc := st.2.2
  let da := a.headD false
  let db := b.headD false
  ((a.tail, b.tail), ((da && db) || (da && c) || (db && c), xor (xor da db) c :: acc))

lemma addStep_inv (st : (List Bool × List Bool) × (Bool × List Bool)) :
    bitsToNat (addStep st).2.2.reverse +
      2 ^ (addStep st).2.2.length *
        (bitsToNat (addStep st).1.1 + bitsToNat (addStep st).1.2 +
          if (addStep st).2.1 then 1 else 0) =
    bitsToNat st.2.2.reverse +
      2 ^ st.2.2.length *
        (bitsToNat st.1.1 + bitsToNat st.1.2 + if st.2.1 then 1 else 0) := by
  rcases st with ⟨⟨a, b⟩, ⟨c, acc⟩⟩
  simp only [addStep, List.reverse_cons, bitsToNat_append, List.length_cons, List.length_reverse,
    pow_succ']
  rcases a with _ | ⟨ah, at_⟩ <;> rcases b with _ | ⟨bh, bt⟩ <;>
    (try cases ah) <;> (try cases bh) <;> cases c <;> simp [bitsToNat] <;> ring

lemma addStep_iterate_inv (st : (List Bool × List Bool) × (Bool × List Bool)) (k : ℕ) :
    bitsToNat (addStep^[k] st).2.2.reverse +
      2 ^ (addStep^[k] st).2.2.length *
        (bitsToNat (addStep^[k] st).1.1 + bitsToNat (addStep^[k] st).1.2 +
          if (addStep^[k] st).2.1 then 1 else 0) =
    bitsToNat st.2.2.reverse +
      2 ^ st.2.2.length *
        (bitsToNat st.1.1 + bitsToNat st.1.2 + if st.2.1 then 1 else 0) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', addStep_inv, ih]

lemma addStep_iterate_tails (st : (List Bool × List Bool) × (Bool × List Bool)) (k : ℕ) :
    (addStep^[k] st).1.1 = st.1.1.drop k ∧
    (addStep^[k] st).1.2 = st.1.2.drop k ∧
    (addStep^[k] st).2.2.length = st.2.2.length + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with ⟨h1, h2, h3⟩
    exact ⟨by simp [addStep, h1], by simp [addStep, h2], by simp [addStep, h3]; omega⟩

lemma addStep_iterate_carry_false (a b : List Bool) (k : ℕ)
    (ha : a.length ≤ k) (hb : b.length ≤ k) :
    (addStep^[k + 1] ((a, b), (false, []))).2.1 = false := by
  rw [Function.iterate_succ_apply']
  have ht := addStep_iterate_tails ((a, b), (false, [])) k
  dsimp only at ht
  have h1 : (addStep^[k] ((a, b), (false, []))).1.1 = [] := by
    rw [ht.1, List.drop_eq_nil_iff]; exact ha
  have h2 : (addStep^[k] ((a, b), (false, []))).1.2 = [] := by
    rw [ht.2.1, List.drop_eq_nil_iff]; exact hb
  simp [addStep, h1, h2]

lemma bitsToNat_add (a b : List Bool) :
    bitsToNat (addStep^[a.length + b.length + 1] ((a, b), (false, []))).2.2.reverse =
      bitsToNat a + bitsToNat b := by
  have hinv := addStep_iterate_inv ((a, b), (false, [])) (a.length + b.length + 1)
  have ht := addStep_iterate_tails ((a, b), (false, [])) (a.length + b.length + 1)
  dsimp only at ht
  have h1 : (addStep^[a.length + b.length + 1] ((a, b), (false, []))).1.1 = [] := by
    rw [ht.1, List.drop_eq_nil_iff]; omega
  have h2 : (addStep^[a.length + b.length + 1] ((a, b), (false, []))).1.2 = [] := by
    rw [ht.2.1, List.drop_eq_nil_iff]; omega
  have hc := addStep_iterate_carry_false a b (a.length + b.length) (by omega) (by omega)
  rw [h1, h2, hc] at hinv
  simpa [bitsToNat] using hinv

theorem polyTime_natAdd : PolyTime (fun p : ℕ × ℕ => p.1 + p.2) := by
  have hda : PolyTime (fun st : (List Bool × List Bool) × (Bool × List Bool) => st.1.1.headD false) :=
    polyTime_comp' polyTime_headD (polyTime_comp' polyTime_fst polyTime_fst)
  have hdb : PolyTime (fun st : (List Bool × List Bool) × (Bool × List Bool) => st.1.2.headD false) :=
    polyTime_comp' polyTime_headD (polyTime_comp' polyTime_snd polyTime_fst)
  have hc : PolyTime (fun st : (List Bool × List Bool) × (Bool × List Bool) => st.2.1) :=
    polyTime_comp' polyTime_fst polyTime_snd
  have hacc : PolyTime (fun st : (List Bool × List Bool) × (Bool × List Bool) => st.2.2) :=
    polyTime_comp' polyTime_snd polyTime_snd
  have hstep : PolyTime addStep :=
    polyTime_pair
      (polyTime_pair
        (polyTime_comp' polyTime_tail (polyTime_comp' polyTime_fst polyTime_fst))
        (polyTime_comp' polyTime_tail (polyTime_comp' polyTime_snd polyTime_fst)))
      (polyTime_pair
        (polyTime_comp' polyTime_boolOr
          (polyTime_pair
            (polyTime_comp' polyTime_boolOr
              (polyTime_pair
                (polyTime_comp' polyTime_boolAnd (polyTime_pair hda hdb))
                (polyTime_comp' polyTime_boolAnd (polyTime_pair hda hc))))
            (polyTime_comp' polyTime_boolAnd (polyTime_pair hdb hc))))
        (polyTime_comp' polyTime_cons
          (polyTime_pair
            (polyTime_comp' polyTime_boolXor
              (polyTime_pair (polyTime_comp' polyTime_boolXor (polyTime_pair hda hdb)) hc))
            hacc)))
  have hbound : ∀ (st : (List Bool × List Bool) × (Bool × List Bool)) (k j : ℕ), j ≤ k →
      (enc (addStep^[j] st)).length ≤ (Polynomial.X : Polynomial ℕ).eval ((enc st).length + k) := by
    intro ⟨⟨a, b⟩, ⟨c, acc⟩⟩ k j hj
    have ht := addStep_iterate_tails ((a, b), (c, acc)) j
    dsimp only at ht
    simp only [Polynomial.eval_X]
    change (delimit (delimit (addStep^[j] ((a, b), (c, acc))).1.1 ++
        (addStep^[j] ((a, b), (c, acc))).1.2) ++
        (delimit [(addStep^[j] ((a, b), (c, acc))).2.1] ++
        (addStep^[j] ((a, b), (c, acc))).2.2)).length ≤
      (delimit (delimit a ++ b) ++ (delimit [c] ++ acc)).length + k
    simp only [List.length_append, length_delimit, List.length_singleton, ht.1, ht.2.1, ht.2.2,
      List.length_drop]
    omega
  have hit := polyTime_iterate addStep hstep Polynomial.X hbound
  have hinit : PolyTime (fun p : List Bool × List Bool =>
      (((p.1, p.2), (false, ([] : List Bool))), true :: (p.1 ++ p.2))) :=
    polyTime_pair
      (polyTime_pair polyTime_id (polyTime_const (false, ([] : List Bool))))
      (polyTime_consConst true polyTime_append)
  have hbits : PolyTime (fun p : List Bool × List Bool =>
      bitsToNat (addStep^[p.1.length + p.2.length + 1] ((p.1, p.2), (false, []))).2.2.reverse) := by
    refine polyTime_of_eq
      (polyTime_comp' polyTime_bitsToNat
        (polyTime_comp' polyTime_reverse
          (polyTime_comp' polyTime_snd
            (polyTime_comp' polyTime_snd (polyTime_comp' hit hinit))))) ?_
    intro ⟨a, b⟩
    simp only [List.length_cons, List.length_append]
  refine polyTime_of_eq
    (polyTime_comp' hbits
      (polyTime_pair
        (polyTime_comp' polyTime_natToBits polyTime_fst)
        (polyTime_comp' polyTime_natToBits polyTime_snd))) ?_
  intro ⟨x, y⟩
  simp only [bitsToNat_add, bitsToNat_encodeNat]

def ltStep (st : (List Bool × List Bool) × Bool) : (List Bool × List Bool) × Bool :=
  let da := st.1.1.headD false
  let db := st.1.2.headD false
  ((st.1.1.tail, st.1.2.tail), if xor da db then db else st.2)

lemma ltStep_iterate (k : ℕ) :
    ∀ (a b : List Bool) (res : Bool),
      (ltStep^[k] ((a, b), res)).2 =
        decide (bitsToNat (a.take k) < bitsToNat (b.take k) ∨
          (bitsToNat (a.take k) = bitsToNat (b.take k) ∧ res = true)) := by
  induction k with
  | zero =>
    intro a b res
    cases res <;> simp [bitsToNat]
  | succ k ih =>
    intro a b res
    rw [Function.iterate_succ_apply]
    change (ltStep^[k] ((a.tail, b.tail), if xor (a.headD false) (b.headD false) then b.headD false else res)).2 = _
    rw [ih, decide_eq_decide]
    rcases a with _ | ⟨ah, at_⟩ <;> rcases b with _ | ⟨bh, bt⟩ <;>
      (try cases ah) <;> (try cases bh) <;> cases res <;>
      simp [bitsToNat] <;>
      first | exact ⟨fun h => by omega, fun h => by omega⟩ | omega

lemma ltStep_iterate_tails (st : (List Bool × List Bool) × Bool) (k : ℕ) :
    (ltStep^[k] st).1.1 = st.1.1.drop k ∧ (ltStep^[k] st).1.2 = st.1.2.drop k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨by simp [ltStep, ih.1], by simp [ltStep, ih.2]⟩

theorem polyTime_natLt : PolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2)) := by
  have hda : PolyTime (fun st : (List Bool × List Bool) × Bool => st.1.1.headD false) :=
    polyTime_comp' polyTime_headD (polyTime_comp' polyTime_fst polyTime_fst)
  have hdb : PolyTime (fun st : (List Bool × List Bool) × Bool => st.1.2.headD false) :=
    polyTime_comp' polyTime_headD (polyTime_comp' polyTime_snd polyTime_fst)
  have hstep : PolyTime ltStep :=
    polyTime_pair
      (polyTime_pair
        (polyTime_comp' polyTime_tail (polyTime_comp' polyTime_fst polyTime_fst))
        (polyTime_comp' polyTime_tail (polyTime_comp' polyTime_snd polyTime_fst)))
      (polyTime_ite
        (polyTime_of_eq (polyTime_comp polyTime_boolXor (polyTime_pair hda hdb)) (fun _ => rfl))
        hdb polyTime_snd)
  have hbound : ∀ (st : (List Bool × List Bool) × Bool) (k j : ℕ), j ≤ k →
      (enc (ltStep^[j] st)).length ≤ (Polynomial.X : Polynomial ℕ).eval ((enc st).length + k) := by
    intro ⟨⟨a, b⟩, res⟩ k j _
    have ht := ltStep_iterate_tails ((a, b), res) j
    dsimp only at ht
    simp only [Polynomial.eval_X]
    change (delimit (delimit (ltStep^[j] ((a, b), res)).1.1 ++
        (ltStep^[j] ((a, b), res)).1.2) ++ [(ltStep^[j] ((a, b), res)).2]).length ≤
      (delimit (delimit a ++ b) ++ [res]).length + k
    simp only [List.length_append, length_delimit, List.length_singleton, ht.1, ht.2,
      List.length_drop]
    omega
  have hit := polyTime_iterate ltStep hstep Polynomial.X hbound
  have hinit : PolyTime (fun p : List Bool × List Bool => ((p, false), p.1 ++ p.2)) :=
    polyTime_pair (polyTime_pair polyTime_id (polyTime_const false)) polyTime_append
  have hbits : PolyTime (fun p : List Bool × List Bool =>
      decide (bitsToNat p.1 < bitsToNat p.2)) := by
    refine polyTime_of_eq (polyTime_comp' polyTime_snd (polyTime_comp' hit hinit)) ?_
    intro ⟨a, b⟩
    simp only [List.length_append, ltStep_iterate]
    rw [List.take_of_length_le (by omega : a.length ≤ a.length + b.length),
      List.take_of_length_le (by omega : b.length ≤ a.length + b.length)]
    simp
  refine polyTime_of_eq
    (polyTime_comp' hbits
      (polyTime_pair
        (polyTime_comp' polyTime_natToBits polyTime_fst)
        (polyTime_comp' polyTime_natToBits polyTime_snd))) ?_
  intro ⟨x, y⟩
  simp only [bitsToNat_encodeNat]

def subStep (st : (List Bool × List Bool) × (Bool × List Bool)) :
    (List Bool × List Bool) × (Bool × List Bool) :=
  let a := st.1.1
  let b := st.1.2
  let bw := st.2.1
  let acc := st.2.2
  let da := a.headD false
  let db := b.headD false
  ((a.tail, b.tail), (((!da) && (db || bw)) || (db && bw), xor (xor da db) bw :: acc))

lemma subStep_inv (st : (List Bool × List Bool) × (Bool × List Bool)) :
    2 ^ st.2.2.length * bitsToNat st.1.1 +
      (bitsToNat st.2.2.reverse +
        2 ^ (subStep st).2.2.length *
          (bitsToNat (subStep st).1.2 + if (subStep st).2.1 then 1 else 0)) =
    2 ^ (subStep st).2.2.length * bitsToNat (subStep st).1.1 +
      (bitsToNat (subStep st).2.2.reverse +
        2 ^ st.2.2.length * (bitsToNat st.1.2 + if st.2.1 then 1 else 0)) := by
  rcases st with ⟨⟨a, b⟩, ⟨bw, acc⟩⟩
  simp only [subStep, List.reverse_cons, bitsToNat_append, List.length_cons, List.length_reverse,
    pow_succ']
  rcases a with _ | ⟨ah, at_⟩ <;> rcases b with _ | ⟨bh, bt⟩ <;>
    (try cases ah) <;> (try cases bh) <;> cases bw <;> simp [bitsToNat] <;> ring

lemma subStep_iterate_inv (a b : List Bool) (k : ℕ) :
    bitsToNat a +
      2 ^ (subStep^[k] ((a, b), (false, []))).2.2.length *
        (bitsToNat (subStep^[k] ((a, b), (false, []))).1.2 +
          if (subStep^[k] ((a, b), (false, []))).2.1 then 1 else 0) =
    bitsToNat b +
      bitsToNat (subStep^[k] ((a, b), (false, []))).2.2.reverse +
      2 ^ (subStep^[k] ((a, b), (false, []))).2.2.length *
        bitsToNat (subStep^[k] ((a, b), (false, []))).1.1 := by
  induction k with
  | zero => simp [bitsToNat, Nat.add_comm]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hstep := subStep_inv (subStep^[k] ((a, b), (false, [])))
    omega

lemma subStep_iterate_tails (st : (List Bool × List Bool) × (Bool × List Bool)) (k : ℕ) :
    (subStep^[k] st).1.1 = st.1.1.drop k ∧
    (subStep^[k] st).1.2 = st.1.2.drop k ∧
    (subStep^[k] st).2.2.length = st.2.2.length + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with ⟨h1, h2, h3⟩
    exact ⟨by simp [subStep, h1], by simp [subStep, h2], by simp [subStep, h3]; omega⟩

lemma bitsToNat_sub (a b : List Bool) (hle : bitsToNat b ≤ bitsToNat a) :
    bitsToNat (subStep^[a.length + b.length] ((a, b), (false, []))).2.2.reverse =
      bitsToNat a - bitsToNat b := by
  set K := a.length + b.length
  have hinv := subStep_iterate_inv a b K
  have ht := subStep_iterate_tails ((a, b), (false, [])) K
  dsimp only at ht
  have h1 : (subStep^[K] ((a, b), (false, []))).1.1 = [] := by
    rw [ht.1, List.drop_eq_nil_iff]; omega
  have h2 : (subStep^[K] ((a, b), (false, []))).1.2 = [] := by
    rw [ht.2.1, List.drop_eq_nil_iff]; omega
  have hlen : (subStep^[K] ((a, b), (false, []))).2.2.length = K := by simpa using ht.2.2
  rw [h1, h2, hlen] at hinv
  simp only [bitsToNat, Nat.zero_add, Nat.mul_zero, Nat.add_zero] at hinv
  have hlt : bitsToNat (subStep^[K] ((a, b), (false, []))).2.2.reverse < 2 ^ K := by
    have := bitsToNat_lt_two_pow (subStep^[K] ((a, b), (false, []))).2.2.reverse
    rwa [List.length_reverse, hlen] at this
  cases hbw : (subStep^[K] ((a, b), (false, []))).2.1
  · rw [hbw] at hinv; simp at hinv; omega
  · rw [hbw] at hinv; simp at hinv; omega

theorem polyTime_natSub : PolyTime (fun p : ℕ × ℕ => p.1 - p.2) := by
  have hda : PolyTime (fun st : (List Bool × List Bool) × (Bool × List Bool) => st.1.1.headD false) :=
    polyTime_comp' polyTime_headD (polyTime_comp' polyTime_fst polyTime_fst)
  have hdb : PolyTime (fun st : (List Bool × List Bool) × (Bool × List Bool) => st.1.2.headD false) :=
    polyTime_comp' polyTime_headD (polyTime_comp' polyTime_snd polyTime_fst)
  have hbw : PolyTime (fun st : (List Bool × List Bool) × (Bool × List Bool) => st.2.1) :=
    polyTime_comp' polyTime_fst polyTime_snd
  have hacc : PolyTime (fun st : (List Bool × List Bool) × (Bool × List Bool) => st.2.2) :=
    polyTime_comp' polyTime_snd polyTime_snd
  have hstep : PolyTime subStep :=
    polyTime_pair
      (polyTime_pair
        (polyTime_comp' polyTime_tail (polyTime_comp' polyTime_fst polyTime_fst))
        (polyTime_comp' polyTime_tail (polyTime_comp' polyTime_snd polyTime_fst)))
      (polyTime_pair
        (polyTime_comp' polyTime_boolOr
          (polyTime_pair
            (polyTime_comp' polyTime_boolAnd
              (polyTime_pair
                (polyTime_comp' polyTime_boolNot hda)
                (polyTime_comp' polyTime_boolOr (polyTime_pair hdb hbw))))
            (polyTime_comp' polyTime_boolAnd (polyTime_pair hdb hbw))))
        (polyTime_comp' polyTime_cons
          (polyTime_pair
            (polyTime_comp' polyTime_boolXor
              (polyTime_pair (polyTime_comp' polyTime_boolXor (polyTime_pair hda hdb)) hbw))
            hacc)))
  have hbound : ∀ (st : (List Bool × List Bool) × (Bool × List Bool)) (k j : ℕ), j ≤ k →
      (enc (subStep^[j] st)).length ≤ (Polynomial.X : Polynomial ℕ).eval ((enc st).length + k) := by
    intro ⟨⟨a, b⟩, ⟨bw, acc⟩⟩ k j hj
    have ht := subStep_iterate_tails ((a, b), (bw, acc)) j
    dsimp only at ht
    simp only [Polynomial.eval_X]
    change (delimit (delimit (subStep^[j] ((a, b), (bw, acc))).1.1 ++
        (subStep^[j] ((a, b), (bw, acc))).1.2) ++
        (delimit [(subStep^[j] ((a, b), (bw, acc))).2.1] ++
        (subStep^[j] ((a, b), (bw, acc))).2.2)).length ≤
      (delimit (delimit a ++ b) ++ (delimit [bw] ++ acc)).length + k
    simp only [List.length_append, length_delimit, List.length_singleton, ht.1, ht.2.1, ht.2.2,
      List.length_drop]
    omega
  have hit := polyTime_iterate subStep hstep Polynomial.X hbound
  have hinit : PolyTime (fun p : List Bool × List Bool =>
      (((p.1, p.2), (false, ([] : List Bool))), p.1 ++ p.2)) :=
    polyTime_pair
      (polyTime_pair polyTime_id (polyTime_const (false, ([] : List Bool))))
      polyTime_append
  have hraw : PolyTime (fun p : ℕ × ℕ =>
      bitsToNat (subStep^[(encodeNat p.1).length + (encodeNat p.2).length]
        ((encodeNat p.1, encodeNat p.2), (false, []))).2.2.reverse) := by
    refine polyTime_of_eq
      (polyTime_comp' polyTime_bitsToNat
        (polyTime_comp' polyTime_reverse
          (polyTime_comp' polyTime_snd
            (polyTime_comp' polyTime_snd
              (polyTime_comp' hit
                (polyTime_comp' hinit
                  (polyTime_pair
                    (polyTime_comp' polyTime_natToBits polyTime_fst)
                    (polyTime_comp' polyTime_natToBits polyTime_snd)))))))) ?_
    intro ⟨x, y⟩
    simp only [List.length_append]
  refine polyTime_of_eq (polyTime_ite polyTime_natLt (polyTime_const (0 : ℕ)) hraw) ?_
  intro ⟨x, y⟩
  by_cases hlt : x < y
  · simp [hlt, Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)]
  · have hle : bitsToNat (encodeNat y) ≤ bitsToNat (encodeNat x) := by
      simp only [bitsToNat_encodeNat]; omega
    simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, bitsToNat_sub _ _ hle,
      bitsToNat_encodeNat]

def mulStep (st : (List Bool × ℕ) × ℕ) : (List Bool × ℕ) × ℕ :=
  ((st.1.1.tail, st.1.2 + st.1.2), if st.1.1.headD false then st.2 + st.1.2 else st.2)

lemma mulStep_inv (st : (List Bool × ℕ) × ℕ) :
    (mulStep st).2 + bitsToNat (mulStep st).1.1 * (mulStep st).1.2 =
      st.2 + bitsToNat st.1.1 * st.1.2 := by
  rcases st with ⟨⟨a, b⟩, acc⟩
  cases a with
  | nil => simp [mulStep, bitsToNat]
  | cons x xs =>
    cases x <;> simp [mulStep, bitsToNat] <;> ring

lemma mulStep_iterate_inv (st : (List Bool × ℕ) × ℕ) (k : ℕ) :
    (mulStep^[k] st).2 + bitsToNat (mulStep^[k] st).1.1 * (mulStep^[k] st).1.2 =
      st.2 + bitsToNat st.1.1 * st.1.2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', mulStep_inv, ih]

lemma mulStep_iterate_bounds (st : (List Bool × ℕ) × ℕ) (j : ℕ) :
    (mulStep^[j] st).1.1 = st.1.1.drop j ∧
    (encodeNat (mulStep^[j] st).1.2).length ≤ (encodeNat st.1.2).length + j ∧
    (encodeNat (mulStep^[j] st).2).length ≤
      max (encodeNat st.2).length (encodeNat st.1.2).length + j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with ⟨h1, h2, h3⟩
    refine ⟨by simp [mulStep, h1], ?_, ?_⟩
    · simp only [mulStep]
      have := length_encodeNat_add_le (mulStep^[j] st).1.2 (mulStep^[j] st).1.2
      simp only [max_self] at this
      omega
    · simp only [mulStep]
      split_ifs
      · have := length_encodeNat_add_le (mulStep^[j] st).2 (mulStep^[j] st).1.2
        omega
      · omega

theorem polyTime_natMul : PolyTime (fun p : ℕ × ℕ => p.1 * p.2) := by
  have hstep : PolyTime mulStep :=
    polyTime_pair
      (polyTime_pair
        (polyTime_comp' polyTime_tail (polyTime_comp' polyTime_fst polyTime_fst))
        (polyTime_comp' polyTime_natAdd
          (polyTime_pair (polyTime_comp' polyTime_snd polyTime_fst)
            (polyTime_comp' polyTime_snd polyTime_fst))))
      (polyTime_ite
        (polyTime_comp' polyTime_headD (polyTime_comp' polyTime_fst polyTime_fst))
        (polyTime_comp' polyTime_natAdd
          (polyTime_pair polyTime_snd (polyTime_comp' polyTime_snd polyTime_fst)))
        polyTime_snd)
  have hbound : ∀ (st : (List Bool × ℕ) × ℕ) (k j : ℕ), j ≤ k →
      (enc (mulStep^[j] st)).length ≤
        (Polynomial.C 4 * Polynomial.X : Polynomial ℕ).eval ((enc st).length + k) := by
    intro ⟨⟨a, b⟩, acc⟩ k j hj
    have hb := mulStep_iterate_bounds ((a, b), acc) j
    dsimp only at hb
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    change (delimit (delimit (mulStep^[j] ((a, b), acc)).1.1 ++
        encodeNat (mulStep^[j] ((a, b), acc)).1.2) ++
        encodeNat (mulStep^[j] ((a, b), acc)).2).length ≤
      4 * ((delimit (delimit a ++ encodeNat b) ++ encodeNat acc).length + k)
    simp only [List.length_append, length_delimit, hb.1, List.length_drop]
    omega
  have hit := polyTime_iterate mulStep hstep (Polynomial.C 4 * Polynomial.X) hbound
  have hinit : PolyTime (fun p : ℕ × ℕ => (((encodeNat p.1, p.2), (0 : ℕ)), encodeNat p.1)) :=
    polyTime_pair
      (polyTime_pair
        (polyTime_pair (polyTime_comp' polyTime_natToBits polyTime_fst) polyTime_snd)
        (polyTime_const (0 : ℕ)))
      (polyTime_comp' polyTime_natToBits polyTime_fst)
  refine polyTime_of_eq (polyTime_comp' polyTime_snd (polyTime_comp' hit hinit)) ?_
  intro ⟨x, y⟩
  have hinv := mulStep_iterate_inv ((encodeNat x, y), 0) (encodeNat x).length
  have ht := (mulStep_iterate_bounds ((encodeNat x, y), 0) (encodeNat x).length).1
  dsimp only at ht
  rw [List.drop_length] at ht
  rw [ht] at hinv
  simpa [bitsToNat, bitsToNat_encodeNat] using hinv.symm

def pow2BitsStep (l : List Bool) : List Bool := false :: l

lemma bitsToNat_pow2Bits (k : ℕ) : bitsToNat (pow2BitsStep^[k] [true]) = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp only [pow2BitsStep, bitsToNat, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ih, pow_succ']

lemma pow2BitsStep_len (l : List Bool) (j : ℕ) : (pow2BitsStep^[j] l).length = l.length + j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply']; simp [pow2BitsStep, ih]; omega

lemma pow2BitsStep_drop (k j : ℕ) (hj : j ≤ k) :
    (pow2BitsStep^[k] [true]).drop j = pow2BitsStep^[k - j] [true] := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : k - j = (k - (j + 1)) + 1 := by omega
    rw [← List.tail_drop, ih (by omega), h1, Function.iterate_succ_apply']
    rfl

def sqrtStep (st : (ℕ × ℕ) × List Bool) : (ℕ × ℕ) × List Bool :=
  let n := st.1.1
  let r := st.1.2
  let cand := r + bitsToNat st.2
  ((n, if decide (n < cand * cand) then r else cand), st.2.tail)

lemma sqrtStep_iterate_inv (n : ℕ) (L : ℕ) (hL : n < 2 ^ L) :
    ∀ j ≤ L + 1,
      let st := sqrtStep^[j] ((n, 0), pow2BitsStep^[L] [true])
      st.1.1 = n ∧
      st.1.2 * st.1.2 ≤ n ∧
      st.2 = (pow2BitsStep^[L] [true]).drop j ∧
      (j ≤ L → n < (st.1.2 + 2 * 2 ^ (L - j)) * (st.1.2 + 2 * 2 ^ (L - j))) ∧
      (j = L + 1 → n < (st.1.2 + 1) * (st.1.2 + 1)) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨rfl, by simp, rfl, fun _ => ?_, fun h => by omega⟩
    simp only [Nat.sub_zero]
    have h1 : 2 ^ L ≤ 2 * 2 ^ L := by omega
    have h2 : 1 ≤ 2 * 2 ^ L := by have := Nat.one_le_two_pow (n := L); omega
    nlinarith
  | succ j ih =>
    intro hj
    rcases ih (by omega) with ⟨hn, hsq, hdrop, hlt, _⟩
    have hlt_j := hlt (by omega)
    rw [Function.iterate_succ_apply']
    set prev := sqrtStep^[j] ((n, 0), pow2BitsStep^[L] [true])
    have hbit : bitsToNat prev.2 = 2 ^ (L - j) := by
      rw [hdrop, pow2BitsStep_drop L j (by omega), bitsToNat_pow2Bits]
    have htail : prev.2.tail = (pow2BitsStep^[L] [true]).drop (j + 1) := by
      rw [hdrop, List.tail_drop]
    dsimp only [sqrtStep]
    rw [hn, hbit, htail]
    split_ifs with hc
    · have hlt' : n < (prev.1.2 + 2 ^ (L - j)) * (prev.1.2 + 2 ^ (L - j)) :=
        of_decide_eq_true hc
      refine ⟨rfl, hsq, rfl, fun hle => ?_, fun heq => ?_⟩
      · have hpow : 2 * 2 ^ (L - (j + 1)) = 2 ^ (L - j) := by
          have : L - j = L - (j + 1) + 1 := by omega
          rw [this, pow_succ']
        rwa [hpow]
      · have h0 : L - j = 0 := by omega
        simpa [h0] using hlt'
    · have hle' : (prev.1.2 + 2 ^ (L - j)) * (prev.1.2 + 2 ^ (L - j)) ≤ n := by
        have := of_decide_eq_false (Bool.eq_false_iff.mpr hc); omega
      refine ⟨rfl, hle', rfl, fun hle => ?_, fun heq => ?_⟩
      · have hpow : 2 * 2 ^ (L - (j + 1)) = 2 ^ (L - j) := by
          have : L - j = L - (j + 1) + 1 := by omega
          rw [this, pow_succ']
        rw [hpow, Nat.add_assoc]
        have : 2 ^ (L - j) + 2 ^ (L - j) = 2 * 2 ^ (L - j) := by ring
        rwa [this]
      · have h0 : L - j = 0 := by omega
        rw [h0] at hlt_j ⊢
        simpa [Nat.add_assoc] using hlt_j

lemma sqrtStep_enc_bound (st : (ℕ × ℕ) × List Bool) (j : ℕ) :
    (sqrtStep^[j] st).1.1 = st.1.1 ∧
    (sqrtStep^[j] st).2 = st.2.drop j ∧
    (encodeNat (sqrtStep^[j] st).1.2).length ≤
      max (encodeNat st.1.2).length st.2.length + j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with ⟨h1, h2, h3⟩
    refine ⟨by simp [sqrtStep, h1], by simp [sqrtStep, h2], ?_⟩
    simp only [sqrtStep]
    split_ifs
    · omega
    · have hadd := length_encodeNat_add_le (sqrtStep^[j] st).1.2 (bitsToNat (sqrtStep^[j] st).2)
      have hb : (encodeNat (bitsToNat (sqrtStep^[j] st).2)).length ≤ st.2.length := by
        rw [← normalize_eq_encodeNat]
        unfold normalize
        rw [List.length_reverse]
        exact (stripLeadStep_iterate_len_le _ _).trans
          (by rw [List.length_reverse, h2, List.length_drop]; omega)
      omega

theorem polyTime_natSqrt : PolyTime Nat.sqrt := by
  have hpow2 : PolyTime (fun u : List Bool => pow2BitsStep^[u.length] [true]) := by
    have hstep : PolyTime pow2BitsStep := polyTime_consConst false polyTime_id
    have hit := polyTime_iterate pow2BitsStep hstep Polynomial.X (fun l k j hj => by
      change (pow2BitsStep^[j] l).length ≤ Polynomial.eval (l.length + k) Polynomial.X
      simp only [Polynomial.eval_X, pow2BitsStep_len]; omega)
    exact polyTime_of_eq (polyTime_comp hit (polyTime_pair (polyTime_const [true]) polyTime_id))
      (fun _ => rfl)
  have hcand : PolyTime (fun st : (ℕ × ℕ) × List Bool => st.1.2 + bitsToNat st.2) :=
    polyTime_comp' polyTime_natAdd
      (polyTime_pair (polyTime_comp' polyTime_snd polyTime_fst)
        (polyTime_comp' polyTime_bitsToNat polyTime_snd))
  have hstep : PolyTime sqrtStep :=
    polyTime_pair
      (polyTime_pair (polyTime_comp' polyTime_fst polyTime_fst)
        (polyTime_ite
          (polyTime_comp' polyTime_natLt
            (polyTime_pair (polyTime_comp' polyTime_fst polyTime_fst)
              (polyTime_comp' polyTime_natMul (polyTime_pair hcand hcand))))
          (polyTime_comp' polyTime_snd polyTime_fst)
          hcand))
      (polyTime_comp' polyTime_tail polyTime_snd)
  have hbound : ∀ (st : (ℕ × ℕ) × List Bool) (k j : ℕ), j ≤ k →
      (enc (sqrtStep^[j] st)).length ≤
        (Polynomial.C 4 * Polynomial.X : Polynomial ℕ).eval ((enc st).length + k) := by
    intro ⟨⟨n, r⟩, b⟩ k j hj
    have hb := sqrtStep_enc_bound ((n, r), b) j
    dsimp only at hb
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    change (delimit (delimit (encodeNat (sqrtStep^[j] ((n, r), b)).1.1) ++
        encodeNat (sqrtStep^[j] ((n, r), b)).1.2) ++
        (sqrtStep^[j] ((n, r), b)).2).length ≤
      4 * ((delimit (delimit (encodeNat n) ++ encodeNat r) ++ b).length + k)
    simp only [List.length_append, length_delimit, hb.1, hb.2.1, List.length_drop]
    omega
  have hit := polyTime_iterate sqrtStep hstep (Polynomial.C 4 * Polynomial.X) hbound
  have hinit : PolyTime (fun n : ℕ =>
      (((n, (0 : ℕ)), pow2BitsStep^[(encodeNat n).length] [true]), true :: encodeNat n)) :=
    polyTime_pair
      (polyTime_pair
        (polyTime_pair polyTime_id (polyTime_const (0 : ℕ)))
        (polyTime_comp' hpow2 polyTime_natToBits))
      (polyTime_consConst true polyTime_natToBits)
  refine polyTime_of_eq
    (polyTime_comp' polyTime_snd (polyTime_comp' polyTime_fst (polyTime_comp' hit hinit))) ?_
  intro n
  simp only [List.length_cons]
  have hlt := nat_lt_two_pow_encodeNat n
  have hinv := sqrtStep_iterate_inv n (encodeNat n).length hlt ((encodeNat n).length + 1) le_rfl
  set r := (sqrtStep^[(encodeNat n).length + 1] ((n, 0), pow2BitsStep^[(encodeNat n).length] [true])).1.2
  have hle1 : r ≤ n.sqrt := Nat.le_sqrt.mpr hinv.2.1
  have hle2 : n.sqrt ≤ r := by
    by_contra hgt
    have hsucc : r + 1 ≤ n.sqrt := by omega
    have hsq := Nat.le_sqrt.mp hsucc
    have hlt2 : n < (r + 1) * (r + 1) := hinv.2.2.2.2 rfl
    omega
  exact le_antisymm hle2 hle1

theorem polyTime_natPair : PolyTime (fun p : ℕ × ℕ => Nat.pair p.1 p.2) := by
  have ha : PolyTime (Prod.fst : ℕ × ℕ → ℕ) := polyTime_fst
  have hb : PolyTime (Prod.snd : ℕ × ℕ → ℕ) := polyTime_snd
  have h1 : PolyTime (fun p : ℕ × ℕ => p.2 * p.2 + p.1) :=
    polyTime_comp' polyTime_natAdd
      (polyTime_pair (polyTime_comp' polyTime_natMul (polyTime_pair hb hb)) ha)
  have h2 : PolyTime (fun p : ℕ × ℕ => p.1 * p.1 + p.1 + p.2) :=
    polyTime_comp' polyTime_natAdd
      (polyTime_pair
        (polyTime_comp' polyTime_natAdd
          (polyTime_pair (polyTime_comp' polyTime_natMul (polyTime_pair ha ha)) ha))
        hb)
  refine polyTime_of_eq (polyTime_ite polyTime_natLt h1 h2) ?_
  intro ⟨a, b⟩
  simp only [Nat.pair]
  by_cases h : a < b <;> simp [h]

theorem polyTime_natUnpair : PolyTime Nat.unpair := by
  have hs : PolyTime Nat.sqrt := polyTime_natSqrt
  have hd : PolyTime (fun n : ℕ => n - n.sqrt * n.sqrt) :=
    polyTime_comp' polyTime_natSub
      (polyTime_pair polyTime_id (polyTime_comp' polyTime_natMul (polyTime_pair hs hs)))
  refine polyTime_of_eq
    (polyTime_ite
      (polyTime_comp' polyTime_natLt (polyTime_pair hd hs))
      (polyTime_pair hd hs)
      (polyTime_pair hs (polyTime_comp' polyTime_natSub (polyTime_pair hd hs)))) ?_
  intro n
  simp only [Nat.unpair]
  by_cases h : n - n.sqrt * n.sqrt < n.sqrt <;> simp [h]

/-! ### Unary polynomial evaluation, slicing, and bitwise XOR -/

def unaryMulStep (p : List Bool × List Bool) : List Bool × List Bool :=
  (p.1, p.1 ++ p.2)

lemma unaryMulStep_iterate (u acc : List Bool) (k : ℕ) :
    (unaryMulStep^[k] (u, acc)).1 = u ∧
    (unaryMulStep^[k] (u, acc)).2.length = k * u.length + acc.length := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp only [unaryMulStep, ih.1, List.length_append, ih.2, Nat.succ_mul]
    exact ⟨trivial, by omega⟩

def unaryMulList (p : List Bool × List Bool) : List Bool :=
  (unaryMulStep^[p.2.length] (p.1, [])).2

lemma length_unaryMulList (u v : List Bool) :
    (unaryMulList (u, v)).length = u.length * v.length := by
  have h := (unaryMulStep_iterate u [] v.length).2
  simpa [unaryMulList, Nat.mul_comm] using h

theorem polyTime_unaryMulList : PolyTime unaryMulList := by
  have hstep : PolyTime unaryMulStep :=
    polyTime_pair polyTime_fst polyTime_append
  have hbound : ∀ (p : List Bool × List Bool) (k j : ℕ), j ≤ k →
      (enc (unaryMulStep^[j] p)).length ≤
        (Polynomial.X ^ 2 + Polynomial.X : Polynomial ℕ).eval ((enc p).length + k) := by
    intro ⟨u, acc⟩ k j hj
    have h := unaryMulStep_iterate u acc j
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X]
    rw [sq]
    change (delimit (unaryMulStep^[j] (u, acc)).1 ++ (unaryMulStep^[j] (u, acc)).2).length ≤
      ((delimit u ++ acc).length + k) * ((delimit u ++ acc).length + k) +
      ((delimit u ++ acc).length + k)
    simp only [List.length_append, length_delimit, h.1, h.2]
    have hmul : j * u.length ≤ (2 * u.length + 1 + acc.length + k) *
        (2 * u.length + 1 + acc.length + k) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hit := polyTime_iterate unaryMulStep hstep (Polynomial.X ^ 2 + Polynomial.X) hbound
  exact polyTime_of_eq
    (polyTime_comp' polyTime_snd
      (polyTime_comp' hit
        (polyTime_pair (polyTime_pair polyTime_fst (polyTime_const ([] : List Bool))) polyTime_snd)))
    (fun _ => rfl)

lemma exists_polyTime_unaryPoly (q : Polynomial ℕ) :
    ∃ f : List Bool → List Bool, PolyTime f ∧ ∀ u : List Bool, (f u).length = q.eval u.length := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨f₁, hf₁, hl₁⟩
    rcases ih₂ with ⟨f₂, hf₂, hl₂⟩
    refine ⟨fun u => f₁ u ++ f₂ u,
      polyTime_comp' polyTime_append (polyTime_pair hf₁ hf₂), fun u => ?_⟩
    simp [hl₁, hl₂]
  | monomial n a =>
    have hpow : ∀ k : ℕ, ∃ g : List Bool → List Bool,
        PolyTime g ∧ ∀ u : List Bool, (g u).length = u.length ^ k := by
      intro k
      induction k with
      | zero => exact ⟨fun _ => [false], polyTime_const [false], fun _ => by simp⟩
      | succ k ihk =>
        rcases ihk with ⟨g, hg, hlg⟩
        refine ⟨fun u => unaryMulList (u, g u),
          polyTime_comp' polyTime_unaryMulList (polyTime_pair polyTime_id hg), fun u => ?_⟩
        rw [length_unaryMulList, hlg, pow_succ']
    rcases hpow n with ⟨g, hg, hlg⟩
    refine ⟨fun u => unaryMulList (List.replicate a false, g u),
      polyTime_comp' polyTime_unaryMulList
        (polyTime_pair (polyTime_const (List.replicate a false)) hg), fun u => ?_⟩
    rw [length_unaryMulList, List.length_replicate, hlg, Polynomial.eval_monomial]

lemma tail_iterate_eq_drop (l : List Bool) (k : ℕ) :
    List.tail^[k] l = l.drop k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, List.tail_drop]

theorem polyTime_drop : PolyTime (fun p : List Bool × List Bool => p.1.drop p.2.length) := by
  have hit := polyTime_iterate (List.tail : List Bool → List Bool) polyTime_tail Polynomial.X
    (fun l k j _ => by
      simp only [Polynomial.eval_X]
      change (List.tail^[j] l).length ≤ l.length + k
      rw [tail_iterate_eq_drop, List.length_drop]
      omega)
  refine polyTime_of_eq hit ?_
  intro ⟨l, u⟩
  exact (tail_iterate_eq_drop l u.length).symm

def takePadStep (p : List Bool × List Bool) : List Bool × List Bool :=
  (p.1.tail, p.1.headD false :: p.2)

def takePad (w : ℕ) (l : List Bool) : List Bool :=
  (takePadStep^[w] (l, [])).2.reverse

lemma takePadStep_iterate (w : ℕ) :
    ∀ (l acc : List Bool),
      (takePadStep^[w] (l, acc)).1 = l.drop w ∧
      (takePadStep^[w] (l, acc)).2.length = acc.length + w ∧
      bitsToNat (takePadStep^[w] (l, acc)).2.reverse =
        bitsToNat acc.reverse + 2 ^ acc.length * (bitsToNat l % 2 ^ w) := by
  induction w with
  | zero =>
    intro l acc
    simp [Nat.mod_one]
  | succ w ih =>
    intro l acc
    rw [Function.iterate_succ_apply]
    dsimp only [takePadStep]
    rcases ih l.tail (l.headD false :: acc) with ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [h1, drop_tail]
    · simp only [h2, List.length_cons]; omega
    · rw [h3]
      simp only [List.reverse_cons, bitsToNat_append, List.length_cons, List.length_reverse,
        pow_succ']
      have hl : bitsToNat l = (if l.headD false then 1 else 0) + 2 * bitsToNat l.tail := by
        cases l <;> simp [bitsToNat]
      have hmod : ((if l.headD false then 1 else 0) + 2 * bitsToNat l.tail) % (2 * 2 ^ w) =
          (if l.headD false then 1 else 0) + 2 * (bitsToNat l.tail % 2 ^ w) := by
        have hlt : bitsToNat l.tail % 2 ^ w < 2 ^ w := Nat.mod_lt _ (by positivity)
        have hdiv := Nat.div_add_mod (bitsToNat l.tail) (2 ^ w)
        generalize l.headD false = b
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          rw [Nat.mul_mod_mul_left]
        · simp only [↓reduceIte]
          have h1' : 1 + 2 * bitsToNat l.tail =
              (1 + 2 * (bitsToNat l.tail % 2 ^ w)) + (2 * 2 ^ w) * (bitsToNat l.tail / 2 ^ w) := by
            linarith
          rw [h1', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [hl, hmod]
      clear hl hmod
      generalize l.headD false = b
      cases b <;> simp [bitsToNat] <;> ring

lemma bitsToNat_takePad (w : ℕ) (l : List Bool) :
    bitsToNat (takePad w l) = bitsToNat l % 2 ^ w := by
  have h := (takePadStep_iterate w l []).2.2
  simpa [takePad, bitsToNat] using h

lemma bitsToNat_drop (w : ℕ) (l : List Bool) :
    bitsToNat (l.drop w) = bitsToNat l / 2 ^ w := by
  induction w generalizing l with
  | zero => simp
  | succ w ih =>
    cases l with
    | nil => simp [bitsToNat]
    | cons b xs =>
      simp only [List.drop_succ_cons, ih, bitsToNat, pow_succ']
      rw [← Nat.div_div_eq_div_mul]
      congr 1
      cases b
      · simp
      · simp; omega

theorem polyTime_takePad : PolyTime (fun p : List Bool × List Bool => takePad p.2.length p.1) := by
  have hstep : PolyTime takePadStep :=
    polyTime_pair
      (polyTime_comp' polyTime_tail polyTime_fst)
      (polyTime_comp' polyTime_cons (polyTime_pair (polyTime_comp' polyTime_headD polyTime_fst) polyTime_snd))
  have hbound : ∀ (p : List Bool × List Bool) (k j : ℕ), j ≤ k →
      (enc (takePadStep^[j] p)).length ≤ (Polynomial.X : Polynomial ℕ).eval ((enc p).length + k) := by
    intro ⟨l, acc⟩ k j hj
    have ht := takePadStep_iterate j l acc
    simp only [Polynomial.eval_X]
    change (delimit (takePadStep^[j] (l, acc)).1 ++ (takePadStep^[j] (l, acc)).2).length ≤
      (delimit l ++ acc).length + k
    simp only [List.length_append, length_delimit, ht.1, ht.2.1, List.length_drop]
    omega
  have hit := polyTime_iterate takePadStep hstep Polynomial.X hbound
  exact polyTime_of_eq
    (polyTime_comp' polyTime_reverse
      (polyTime_comp' polyTime_snd
        (polyTime_comp' hit
          (polyTime_pair (polyTime_pair polyTime_fst (polyTime_const ([] : List Bool))) polyTime_snd))))
    (fun _ => rfl)

def xorStep (st : (List Bool × List Bool) × List Bool) : (List Bool × List Bool) × List Bool :=
  ((st.1.1.tail, st.1.2.tail), xor (st.1.1.headD false) (st.1.2.headD false) :: st.2)

lemma xorStep_iterate (k : ℕ) :
    ∀ (a b acc : List Bool),
      (xorStep^[k] ((a, b), acc)).1.1 = a.drop k ∧
      (xorStep^[k] ((a, b), acc)).1.2 = b.drop k ∧
      (xorStep^[k] ((a, b), acc)).2.length = acc.length + k ∧
      bitsToNat (xorStep^[k] ((a, b), acc)).2.reverse +
          2 ^ (acc.length + k) * (bitsToNat (a.drop k) ^^^ bitsToNat (b.drop k)) =
        bitsToNat acc.reverse + 2 ^ acc.length * (bitsToNat a ^^^ bitsToNat b) := by
  induction k with
  | zero =>
    intro a b acc
    simp
  | succ k ih =>
    intro a b acc
    rw [Function.iterate_succ_apply]
    dsimp only [xorStep]
    rcases ih a.tail b.tail (xor (a.headD false) (b.headD false) :: acc) with ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h1, drop_tail]
    · rw [h2, drop_tail]
    · simp only [h3, List.length_cons]; omega
    · rw [drop_tail, drop_tail] at h4
      simp only [List.length_cons, List.reverse_cons, bitsToNat_append, List.length_reverse] at h4
      have hlen : acc.length + 1 + k = acc.length + (k + 1) := by omega
      rw [hlen] at h4
      rw [h4]
      have ha : bitsToNat a = (if a.headD false then 1 else 0) + 2 * bitsToNat a.tail := by
        cases a <;> simp [bitsToNat]
      have hb : bitsToNat b = (if b.headD false then 1 else 0) + 2 * bitsToNat b.tail := by
        cases b <;> simp [bitsToNat]
      have hxor_eq : bitsToNat a ^^^ bitsToNat b =
          (if xor (a.headD false) (b.headD false) then 1 else 0) +
            2 * (bitsToNat a.tail ^^^ bitsToNat b.tail) := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_xor]
        cases i with
        | zero =>
          rw [ha, hb]
          clear ha hb
          generalize a.headD false = da
          generalize b.headD false = db
          cases da <;> cases db <;> simp
        | succ i =>
          have hdiv : ∀ (x : Bool) (m : ℕ),
              ((if x then 1 else 0) + 2 * m).testBit (i + 1) = m.testBit i := by
            intro x m
            rw [Nat.testBit_succ]
            cases x <;> simp [Nat.add_div]
          rw [ha, hb, hdiv, hdiv, hdiv, Nat.testBit_xor]
      rw [hxor_eq, pow_succ]
      clear ha hb hxor_eq
      generalize xor (a.headD false) (b.headD false) = dx
      cases dx <;> simp [bitsToNat] <;> ring

theorem polyTime_natXor : PolyTime (fun p : ℕ × ℕ => p.1 ^^^ p.2) := by
  have hda : PolyTime (fun st : (List Bool × List Bool) × List Bool => st.1.1.headD false) :=
    polyTime_comp' polyTime_headD (polyTime_comp' polyTime_fst polyTime_fst)
  have hdb : PolyTime (fun st : (List Bool × List Bool) × List Bool => st.1.2.headD false) :=
    polyTime_comp' polyTime_headD (polyTime_comp' polyTime_snd polyTime_fst)
  have hstep : PolyTime xorStep :=
    polyTime_pair
      (polyTime_pair
        (polyTime_comp' polyTime_tail (polyTime_comp' polyTime_fst polyTime_fst))
        (polyTime_comp' polyTime_tail (polyTime_comp' polyTime_snd polyTime_fst)))
      (polyTime_comp' polyTime_cons
        (polyTime_pair (polyTime_comp' polyTime_boolXor (polyTime_pair hda hdb)) polyTime_snd))
  have hbound : ∀ (st : (List Bool × List Bool) × List Bool) (k j : ℕ), j ≤ k →
      (enc (xorStep^[j] st)).length ≤ (Polynomial.X : Polynomial ℕ).eval ((enc st).length + k) := by
    intro ⟨⟨a, b⟩, acc⟩ k j hj
    have ht := xorStep_iterate j a b acc
    simp only [Polynomial.eval_X]
    change (delimit (delimit (xorStep^[j] ((a, b), acc)).1.1 ++
        (xorStep^[j] ((a, b), acc)).1.2) ++ (xorStep^[j] ((a, b), acc)).2).length ≤
      (delimit (delimit a ++ b) ++ acc).length + k
    simp only [List.length_append, length_delimit, ht.1, ht.2.1, ht.2.2.1, List.length_drop]
    omega
  have hit := polyTime_iterate xorStep hstep Polynomial.X hbound
  have hinit : PolyTime (fun p : List Bool × List Bool =>
      ((p, ([] : List Bool)), p.1 ++ p.2)) :=
    polyTime_pair (polyTime_pair polyTime_id (polyTime_const ([] : List Bool))) polyTime_append
  refine polyTime_of_eq
    (polyTime_comp' polyTime_bitsToNat
      (polyTime_comp' polyTime_reverse
        (polyTime_comp' polyTime_snd
          (polyTime_comp' hit
            (polyTime_comp' hinit
              (polyTime_pair
                (polyTime_comp' polyTime_natToBits polyTime_fst)
                (polyTime_comp' polyTime_natToBits polyTime_snd))))))) ?_
  intro ⟨x, y⟩
  simp only [List.length_append]
  have h := (xorStep_iterate ((encodeNat x).length + (encodeNat y).length)
    (encodeNat x) (encodeNat y) []).2.2.2
  rw [List.drop_eq_nil_iff.mpr (by omega : (encodeNat x).length ≤ _),
    List.drop_eq_nil_iff.mpr (by omega : (encodeNat y).length ≤ _)] at h
  simpa [bitsToNat, bitsToNat_encodeNat] using h.symm

/-! ### Part 10: FGMZS verifier `vFgmzs` and its polynomial-time computability -/

def sliceNat (R w i : ℕ) : ℕ := (R / 2 ^ (i * w)) % 2 ^ w

def vAmp (V : ℕ → Bool) (x m t R Y : ℕ) : Bool :=
  decide (t < ((Finset.range (2 * t + 1)).filter fun i =>
    V (Nat.pair x (Nat.pair (sliceNat R m i) (sliceNat Y m i))) = true).card)

def vFgmzs (p : Polynomial ℕ) (V : ℕ → Bool) (N : ℕ) : Bool :=
  let x := (Nat.unpair N).1
  let ry := Nat.unpair (Nat.unpair N).2
  let r := ry.1
  let y := ry.2
  let m := p.eval (encodeNat x).length
  if m = 0 then
    V (Nat.pair x (Nat.pair 0 0))
  else
    let t := 12 * (m + 4)
    let m' := (2 * t + 1) * m
    let k := m' + 2
    let s := sliceNat y m' 0
    decide (∀ j ∈ Finset.range k,
      vAmp V x m t (sliceNat r m' j ^^^ s) (sliceNat y m' (j + 1)) = true)

def ampStep (V : ℕ → Bool) (st : (ℕ × List Bool) × (List Bool × (List Bool × List Bool))) :
    (ℕ × List Bool) × (List Bool × (List Bool × List Bool)) :=
  let x := st.1.1
  let um := st.1.2
  let rRem := st.2.1
  let yRem := st.2.2.1
  let cnt := st.2.2.2
  let ri := bitsToNat (takePad um.length rRem)
  let yi := bitsToNat (takePad um.length yRem)
  let hit := V (Nat.pair x (Nat.pair ri yi))
  ((x, um), (rRem.drop um.length, (yRem.drop um.length, if hit then false :: cnt else cnt)))

lemma ampStep_iterate (V : ℕ → Bool) (x : ℕ) (um r0 y0 : List Bool) (k : ℕ) :
    let st := (ampStep V)^[k] ((x, um), (r0, (y0, [])))
    st.1 = (x, um) ∧
    st.2.1 = r0.drop (k * um.length) ∧
    st.2.2.1 = y0.drop (k * um.length) ∧
    st.2.2.2.length = ((Finset.range k).filter fun i =>
      V (Nat.pair x (Nat.pair (sliceNat (bitsToNat r0) um.length i)
        (sliceNat (bitsToNat y0) um.length i))) = true).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with ⟨h1, h2, h3, h4⟩
    set prev := (ampStep V)^[k] ((x, um), (r0, (y0, [])))
    have hpx : prev.1.1 = x := by rw [h1]
    have hpum : prev.1.2 = um := by rw [h1]
    dsimp only [ampStep]
    rw [hpx, hpum, h2, h3]
    refine ⟨rfl, by rw [List.drop_drop, Nat.succ_mul, Nat.add_comm],
      by rw [List.drop_drop, Nat.succ_mul, Nat.add_comm], ?_⟩
    rw [Finset.range_add_one, Finset.filter_insert]
    have hri : bitsToNat (takePad um.length (r0.drop (k * um.length))) =
        sliceNat (bitsToNat r0) um.length k := by
      rw [bitsToNat_takePad, bitsToNat_drop]; rfl
    have hyi : bitsToNat (takePad um.length (y0.drop (k * um.length))) =
        sliceNat (bitsToNat y0) um.length k := by
      rw [bitsToNat_takePad, bitsToNat_drop]; rfl
    rw [hri, hyi]
    have hnotmem : k ∉ (Finset.range k).filter (fun i =>
        V (Nat.pair x (Nat.pair (sliceNat (bitsToNat r0) um.length i)
          (sliceNat (bitsToNat y0) um.length i))) = true) := by
      simp
    cases hV : V (Nat.pair x (Nat.pair (sliceNat (bitsToNat r0) um.length k)
        (sliceNat (bitsToNat y0) um.length k)))
    · simp [h4]
    · simp [Finset.card_insert_of_notMem hnotmem, h4]

lemma ampStep_iterate_len (V : ℕ → Bool)
    (st : (ℕ × List Bool) × (List Bool × (List Bool × List Bool))) (j : ℕ) :
    ((ampStep V)^[j] st).1 = st.1 ∧
    ((ampStep V)^[j] st).2.1.length ≤ st.2.1.length ∧
    ((ampStep V)^[j] st).2.2.1.length ≤ st.2.2.1.length ∧
    ((ampStep V)^[j] st).2.2.2.length ≤ st.2.2.2.length + j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with ⟨h1, h2, h3, h4⟩
    refine ⟨by simp [ampStep, h1], ?_, ?_, ?_⟩
    · simp only [ampStep, List.length_drop]; omega
    · simp only [ampStep, List.length_drop]; omega
    · dsimp only [ampStep]
      split_ifs
      · simp only [List.length_cons]; omega
      · omega

def vAmpRun (V : ℕ → Bool)
    (q : ((ℕ × List Bool) × (List Bool × List Bool)) × (ℕ × ℕ)) : Bool :=
  let x := q.1.1.1
  let um := q.1.1.2
  let ut := q.1.2.1
  let uT := q.1.2.2
  let R := q.2.1
  let Y := q.2.2
  let cnt := ((ampStep V)^[uT.length] ((x, um), (encodeNat R, (encodeNat Y, [])))).2.2.2
  !(cnt.drop ut.length).isEmpty

lemma vAmpRun_eq (V : ℕ → Bool) (x : ℕ) (um ut uT : List Bool) (R Y : ℕ)
    (hT : uT.length = 2 * ut.length + 1) :
    vAmpRun V (((x, um), (ut, uT)), (R, Y)) = vAmp V x um.length ut.length R Y := by
  unfold vAmpRun vAmp
  dsimp only
  set cnt := ((ampStep V)^[uT.length] ((x, um), (encodeNat R, (encodeNat Y, [])))).2.2.2
  have h : cnt.length = ((Finset.range (2 * ut.length + 1)).filter fun i =>
      V (Nat.pair x (Nat.pair (sliceNat R um.length i) (sliceNat Y um.length i))) = true).card := by
    have h0 := (ampStep_iterate V x um (encodeNat R) (encodeNat Y) uT.length).2.2.2
    rw [hT, bitsToNat_encodeNat, bitsToNat_encodeNat] at h0
    simpa [cnt, hT] using h0
  have hne : (!(cnt.drop ut.length).isEmpty) = decide (ut.length < cnt.length) := by
    by_cases hlt : ut.length < cnt.length
    · have hd : cnt.drop ut.length ≠ [] := by
        intro heq; have := List.drop_eq_nil_iff.mp heq; omega
      cases hd' : cnt.drop ut.length with
      | nil => exact absurd hd' hd
      | cons _ _ => simp [hlt]
    · have hd : cnt.drop ut.length = [] := List.drop_eq_nil_iff.mpr (by omega)
      simp [hd, hlt]
  rw [hne, h]

theorem polyTime_vAmpRun {V : ℕ → Bool} (hV : PolyTime V) : PolyTime (vAmpRun V) := by
  have hx : PolyTime (fun st : (ℕ × List Bool) × (List Bool × (List Bool × List Bool)) => st.1.1) :=
    polyTime_comp' polyTime_fst polyTime_fst
  have hum : PolyTime (fun st : (ℕ × List Bool) × (List Bool × (List Bool × List Bool)) => st.1.2) :=
    polyTime_comp' polyTime_snd polyTime_fst
  have hr : PolyTime (fun st : (ℕ × List Bool) × (List Bool × (List Bool × List Bool)) => st.2.1) :=
    polyTime_comp' polyTime_fst polyTime_snd
  have hy : PolyTime (fun st : (ℕ × List Bool) × (List Bool × (List Bool × List Bool)) => st.2.2.1) :=
    polyTime_comp' polyTime_fst (polyTime_comp' polyTime_snd polyTime_snd)
  have hcnt : PolyTime (fun st : (ℕ × List Bool) × (List Bool × (List Bool × List Bool)) => st.2.2.2) :=
    polyTime_comp' polyTime_snd (polyTime_comp' polyTime_snd polyTime_snd)
  have hri := polyTime_comp' polyTime_bitsToNat (polyTime_comp' polyTime_takePad (polyTime_pair hr hum))
  have hyi := polyTime_comp' polyTime_bitsToNat (polyTime_comp' polyTime_takePad (polyTime_pair hy hum))
  have hhit := polyTime_comp' hV
    (polyTime_comp' polyTime_natPair (polyTime_pair hx (polyTime_comp' polyTime_natPair (polyTime_pair hri hyi))))
  have hstep : PolyTime (ampStep V) :=
    polyTime_pair polyTime_fst
      (polyTime_pair
        (polyTime_comp' polyTime_drop (polyTime_pair hr hum))
        (polyTime_pair
          (polyTime_comp' polyTime_drop (polyTime_pair hy hum))
          (polyTime_ite hhit (polyTime_consConst false hcnt) hcnt)))
  have hbound : ∀ (st : (ℕ × List Bool) × (List Bool × (List Bool × List Bool))) (k j : ℕ), j ≤ k →
      (enc ((ampStep V)^[j] st)).length ≤ (Polynomial.X : Polynomial ℕ).eval ((enc st).length + k) := by
    intro ⟨⟨x, um⟩, ⟨r, ⟨y, cnt⟩⟩⟩ k j hj
    have hb := ampStep_iterate_len V ((x, um), (r, (y, cnt))) j
    dsimp only at hb
    simp only [Polynomial.eval_X]
    change (delimit (enc ((ampStep V)^[j] ((x, um), (r, (y, cnt)))).1) ++
        (delimit ((ampStep V)^[j] ((x, um), (r, (y, cnt)))).2.1 ++
          (delimit ((ampStep V)^[j] ((x, um), (r, (y, cnt)))).2.2.1 ++
            ((ampStep V)^[j] ((x, um), (r, (y, cnt)))).2.2.2))).length ≤
      (delimit (enc (x, um)) ++ (delimit r ++ (delimit y ++ cnt))).length + k
    simp only [List.length_append, length_delimit, hb.1]
    omega
  have hit := polyTime_iterate (ampStep V) hstep Polynomial.X hbound
  have hq_xum : PolyTime (fun q : ((ℕ × List Bool) × (List Bool × List Bool)) × (ℕ × ℕ) => q.1.1) :=
    polyTime_comp' polyTime_fst polyTime_fst
  have hq_ut : PolyTime (fun q : ((ℕ × List Bool) × (List Bool × List Bool)) × (ℕ × ℕ) => q.1.2.1) :=
    polyTime_comp' polyTime_fst (polyTime_comp' polyTime_snd polyTime_fst)
  have hq_uT : PolyTime (fun q : ((ℕ × List Bool) × (List Bool × List Bool)) × (ℕ × ℕ) => q.1.2.2) :=
    polyTime_comp' polyTime_snd (polyTime_comp' polyTime_snd polyTime_fst)
  have hq_R : PolyTime (fun q : ((ℕ × List Bool) × (List Bool × List Bool)) × (ℕ × ℕ) => encodeNat q.2.1) :=
    polyTime_comp' polyTime_natToBits (polyTime_comp' polyTime_fst polyTime_snd)
  have hq_Y : PolyTime (fun q : ((ℕ × List Bool) × (List Bool × List Bool)) × (ℕ × ℕ) => encodeNat q.2.2) :=
    polyTime_comp' polyTime_natToBits (polyTime_comp' polyTime_snd polyTime_snd)
  have hcntOut : PolyTime (fun q : ((ℕ × List Bool) × (List Bool × List Bool)) × (ℕ × ℕ) =>
      ((ampStep V)^[q.1.2.2.length] ((q.1.1.1, q.1.1.2), (encodeNat q.2.1, (encodeNat q.2.2, [])))).2.2.2) :=
    polyTime_comp' polyTime_snd
      (polyTime_comp' polyTime_snd
        (polyTime_comp' polyTime_snd
          (polyTime_comp' hit
            (polyTime_pair
              (polyTime_pair hq_xum
                (polyTime_pair hq_R (polyTime_pair hq_Y (polyTime_const ([] : List Bool)))))
              hq_uT))))
  exact polyTime_of_eq
    (polyTime_comp' polyTime_boolNot
      (polyTime_comp' polyTime_isNil
        (polyTime_comp' polyTime_drop (polyTime_pair hcntOut hq_ut))))
    (fun _ => rfl)

abbrev OuterCfg :=
  (((ℕ × List Bool) × (List Bool × List Bool)) × (List Bool × ℕ)) ×
    (Bool × (List Bool × List Bool))

def outerStep (V : ℕ → Bool) (st : OuterCfg) : OuterCfg :=
  let params := st.1.1
  let um' := st.1.2.1
  let s := st.1.2.2
  let ok := st.2.1
  let rRem := st.2.2.1
  let yRem := st.2.2.2
  let rj := bitsToNat (takePad um'.length rRem)
  let yj := bitsToNat (takePad um'.length yRem)
  let hit := vAmpRun V (params, (rj ^^^ s, yj))
  (st.1, (ok && hit, (rRem.drop um'.length, yRem.drop um'.length)))

lemma outerStep_iterate (V : ℕ → Bool) (x : ℕ) (um ut uT um' : List Bool) (s : ℕ)
    (r0 y0 : List Bool) (hT : uT.length = 2 * ut.length + 1) (k : ℕ) :
    let st := (outerStep V)^[k] ((((x, um), (ut, uT)), (um', s)), (true, (r0, y0)))
    st.1 = (((x, um), (ut, uT)), (um', s)) ∧
    st.2.2.1 = r0.drop (k * um'.length) ∧
    st.2.2.2 = y0.drop (k * um'.length) ∧
    st.2.1 = decide (∀ j ∈ Finset.range k,
      vAmp V x um.length ut.length
        (sliceNat (bitsToNat r0) um'.length j ^^^ s)
        (sliceNat (bitsToNat y0) um'.length j) = true) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with ⟨h1, h2, h3, h4⟩
    set prev := (outerStep V)^[k] ((((x, um), (ut, uT)), (um', s)), (true, (r0, y0)))
    dsimp only [outerStep]
    rw [h1, h2, h3]
    refine ⟨rfl, by rw [List.drop_drop, Nat.succ_mul, Nat.add_comm],
      by rw [List.drop_drop, Nat.succ_mul, Nat.add_comm], ?_⟩
    have hrj : bitsToNat (takePad um'.length (r0.drop (k * um'.length))) =
        sliceNat (bitsToNat r0) um'.length k := by
      rw [bitsToNat_takePad, bitsToNat_drop]; rfl
    have hyj : bitsToNat (takePad um'.length (y0.drop (k * um'.length))) =
        sliceNat (bitsToNat y0) um'.length k := by
      rw [bitsToNat_takePad, bitsToNat_drop]; rfl
    rw [hrj, hyj, vAmpRun_eq V x um ut uT _ _ hT, h4]
    by_cases hall : ∀ j ∈ Finset.range k,
        vAmp V x um.length ut.length
          (sliceNat (bitsToNat r0) um'.length j ^^^ s)
          (sliceNat (bitsToNat y0) um'.length j) = true
    · by_cases hk : vAmp V x um.length ut.length
          (sliceNat (bitsToNat r0) um'.length k ^^^ s)
          (sliceNat (bitsToNat y0) um'.length k) = true
      · rw [decide_eq_true hall, hk, Bool.and_true]
        symm; rw [decide_eq_true_iff]
        intro j hj
        rw [Finset.mem_range] at hj
        by_cases hjk : j = k
        · subst hjk; exact hk
        · exact hall j (Finset.mem_range.mpr (by omega))
      · have hkf : vAmp V x um.length ut.length
            (sliceNat (bitsToNat r0) um'.length k ^^^ s)
            (sliceNat (bitsToNat y0) um'.length k) = false := by
          cases h : vAmp V x um.length ut.length
            (sliceNat (bitsToNat r0) um'.length k ^^^ s)
            (sliceNat (bitsToNat y0) um'.length k)
          · rfl
          · exact absurd h hk
        rw [decide_eq_true hall, hkf, Bool.and_false]
        symm; rw [decide_eq_false_iff_not]
        intro h
        exact hk (h k (Finset.mem_range.mpr (Nat.lt_succ_self k)))
    · rw [decide_eq_false hall, Bool.false_and]
      symm; rw [decide_eq_false_iff_not]
      intro h
      exact hall (fun j hj => h j (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))))

lemma outerStep_iterate_len (V : ℕ → Bool) (st : OuterCfg) (j : ℕ) :
    ((outerStep V)^[j] st).1 = st.1 ∧
    ((outerStep V)^[j] st).2.2.1.length ≤ st.2.2.1.length ∧
    ((outerStep V)^[j] st).2.2.2.length ≤ st.2.2.2.length := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with ⟨h1, h2, h3⟩
    refine ⟨by simp [outerStep, h1], ?_, ?_⟩
    · simp only [outerStep, List.length_drop]; omega
    · simp only [outerStep, List.length_drop]; omega

theorem inP_vFgmzs (p : Polynomial ℕ) {V : ℕ → Bool} (hV : InP V) : InP (vFgmzs p V) := by
  rw [inP_iff_polyTime] at hV ⊢
  obtain ⟨fPoly, hfPoly, hfPoly_len⟩ := exists_polyTime_unaryPoly p
  have hvAmp := polyTime_vAmpRun hV
  have houterStep : PolyTime (outerStep V) := by
    have hparams : PolyTime (fun st : OuterCfg => st.1.1) :=
      polyTime_comp' polyTime_fst polyTime_fst
    have hum' : PolyTime (fun st : OuterCfg => st.1.2.1) :=
      polyTime_comp' polyTime_fst (polyTime_comp' polyTime_snd polyTime_fst)
    have hs : PolyTime (fun st : OuterCfg => st.1.2.2) :=
      polyTime_comp' polyTime_snd (polyTime_comp' polyTime_snd polyTime_fst)
    have hok : PolyTime (fun st : OuterCfg => st.2.1) :=
      polyTime_comp' polyTime_fst polyTime_snd
    have hr : PolyTime (fun st : OuterCfg => st.2.2.1) :=
      polyTime_comp' polyTime_fst (polyTime_comp' polyTime_snd polyTime_snd)
    have hy : PolyTime (fun st : OuterCfg => st.2.2.2) :=
      polyTime_comp' polyTime_snd (polyTime_comp' polyTime_snd polyTime_snd)
    have hrj := polyTime_comp' polyTime_bitsToNat (polyTime_comp' polyTime_takePad (polyTime_pair hr hum'))
    have hyj := polyTime_comp' polyTime_bitsToNat (polyTime_comp' polyTime_takePad (polyTime_pair hy hum'))
    have hhit := polyTime_comp' hvAmp
      (polyTime_pair hparams
        (polyTime_pair (polyTime_comp' polyTime_natXor (polyTime_pair hrj hs)) hyj))
    exact polyTime_pair polyTime_fst
      (polyTime_pair
        (polyTime_comp' polyTime_boolAnd (polyTime_pair hok hhit))
        (polyTime_pair
          (polyTime_comp' polyTime_drop (polyTime_pair hr hum'))
          (polyTime_comp' polyTime_drop (polyTime_pair hy hum'))))
  have houterBound : ∀ (st : OuterCfg) (k j : ℕ), j ≤ k →
      (enc ((outerStep V)^[j] st)).length ≤ (Polynomial.X : Polynomial ℕ).eval ((enc st).length + k) := by
    intro ⟨p1, ⟨ok, ⟨r, y⟩⟩⟩ k j _
    have hb := outerStep_iterate_len V (p1, (ok, (r, y))) j
    dsimp only at hb
    simp only [Polynomial.eval_X]
    change (delimit (enc ((outerStep V)^[j] (p1, (ok, (r, y)))).1) ++
        (delimit [((outerStep V)^[j] (p1, (ok, (r, y)))).2.1] ++
          (delimit ((outerStep V)^[j] (p1, (ok, (r, y)))).2.2.1 ++
            ((outerStep V)^[j] (p1, (ok, (r, y)))).2.2.2))).length ≤
      (delimit (enc p1) ++ (delimit [ok] ++ (delimit r ++ y))).length + k
    simp only [List.length_append, length_delimit, List.length_singleton, hb.1]
    omega
  have houterIt := polyTime_iterate (outerStep V) houterStep Polynomial.X houterBound
  have hx : PolyTime (fun N : ℕ => (Nat.unpair N).1) :=
    polyTime_comp' polyTime_fst polyTime_natUnpair
  have hr : PolyTime (fun N : ℕ => (Nat.unpair (Nat.unpair N).2).1) :=
    polyTime_comp' polyTime_fst (polyTime_comp' polyTime_natUnpair (polyTime_comp' polyTime_snd polyTime_natUnpair))
  have hy : PolyTime (fun N : ℕ => (Nat.unpair (Nat.unpair N).2).2) :=
    polyTime_comp' polyTime_snd (polyTime_comp' polyTime_natUnpair (polyTime_comp' polyTime_snd polyTime_natUnpair))
  let fm : ℕ → List Bool := fun N => fPoly (encodeNat (Nat.unpair N).1)
  have hum : PolyTime fm :=
    polyTime_comp' hfPoly (polyTime_comp' polyTime_natToBits hx)
  let ft : ℕ → List Bool := fun N => unaryMulList (List.replicate 12 false, fm N ++ List.replicate 4 false)
  have hut : PolyTime ft :=
    polyTime_comp' polyTime_unaryMulList
      (polyTime_pair (polyTime_const (List.replicate 12 false))
        (polyTime_comp' polyTime_append (polyTime_pair hum (polyTime_const (List.replicate 4 false)))))
  let fT : ℕ → List Bool := fun N => false :: (ft N ++ ft N)
  have huT : PolyTime fT :=
    polyTime_consConst false (polyTime_comp' polyTime_append (polyTime_pair hut hut))
  let fm' : ℕ → List Bool := fun N => unaryMulList (fT N, fm N)
  have hum' : PolyTime fm' :=
    polyTime_comp' polyTime_unaryMulList (polyTime_pair huT hum)
  let fk : ℕ → List Bool := fun N => false :: false :: fm' N
  have huk : PolyTime fk :=
    polyTime_consConst false (polyTime_consConst false hum')
  have hyBits : PolyTime (fun N : ℕ => encodeNat (Nat.unpair (Nat.unpair N).2).2) :=
    polyTime_comp' polyTime_natToBits hy
  have hrBits : PolyTime (fun N : ℕ => encodeNat (Nat.unpair (Nat.unpair N).2).1) :=
    polyTime_comp' polyTime_natToBits hr
  let fs : ℕ → ℕ := fun N => bitsToNat (takePad (fm' N).length (encodeNat (Nat.unpair (Nat.unpair N).2).2))
  have hs : PolyTime fs :=
    polyTime_of_eq
      (polyTime_comp polyTime_bitsToNat (polyTime_comp polyTime_takePad (polyTime_pair hyBits hum')))
      (fun _ => rfl)
  let fyRest : ℕ → List Bool := fun N => (encodeNat (Nat.unpair (Nat.unpair N).2).2).drop (fm' N).length
  have hyRest : PolyTime fyRest :=
    polyTime_of_eq (polyTime_comp polyTime_drop (polyTime_pair hyBits hum')) (fun _ => rfl)
  have hzero : PolyTime (fun N : ℕ => V (Nat.pair (Nat.unpair N).1 (Nat.pair 0 0))) :=
    polyTime_comp' hV
      (polyTime_comp' polyTime_natPair (polyTime_pair hx (polyTime_const (Nat.pair 0 0))))
  let fInit : ℕ → OuterCfg × List Bool := fun N =>
    ((((((Nat.unpair N).1, fm N), (ft N, fT N)), (fm' N, fs N)),
      (true, (encodeNat (Nat.unpair (Nat.unpair N).2).1, fyRest N))), fk N)
  have hfInit : PolyTime fInit :=
    polyTime_pair
      (polyTime_pair
        (polyTime_pair
          (polyTime_pair (polyTime_pair hx hum) (polyTime_pair hut huT))
          (polyTime_pair hum' hs))
        (polyTime_pair (polyTime_const true) (polyTime_pair hrBits hyRest)))
      huk
  have hmain : PolyTime (fun N : ℕ => ((outerStep V)^[(fk N).length] (fInit N).1).2.1) :=
    polyTime_of_eq (polyTime_comp polyTime_fst (polyTime_comp polyTime_snd (polyTime_comp houterIt hfInit)))
      (fun _ => rfl)
  refine polyTime_of_eq (polyTime_ite (polyTime_comp' polyTime_isNil hum) hzero hmain) ?_
  intro N
  set x := (Nat.unpair N).1 with hx_def
  set r := (Nat.unpair (Nat.unpair N).2).1 with hr_def
  set y := (Nat.unpair (Nat.unpair N).2).2 with hy_def
  have hm : (fm N).length = p.eval (encodeNat x).length := hfPoly_len (encodeNat x)
  have ht : (ft N).length = 12 * ((fm N).length + 4) := by
    simp only [ft]; rw [length_unaryMulList]; simp
  have hT : (fT N).length = 2 * (ft N).length + 1 := by
    simp only [fT, List.length_cons, List.length_append]; omega
  have hm' : (fm' N).length = (2 * (ft N).length + 1) * (fm N).length := by
    simp only [fm']; rw [length_unaryMulList, hT]
  have hk : (fk N).length = (fm' N).length + 2 := by simp [fk]
  unfold vFgmzs
  dsimp only
  rw [← hx_def, ← hr_def, ← hy_def]
  have hisEmpty : (fm N).isEmpty = decide (p.eval (encodeNat x).length = 0) := by
    rw [← hm]; cases fm N <;> simp
  rw [hisEmpty]
  by_cases hm0 : p.eval (encodeNat x).length = 0
  · simp [hm0]
  · simp only [hm0, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hiter := (outerStep_iterate V x (fm N) (ft N) (fT N) (fm' N) (fs N)
      (encodeNat r) (fyRest N) hT (fk N).length).2.2.2
    change _ = ((outerStep V)^[(fk N).length] (fInit N).1).2.1
    rw [show (fInit N).1 = ((((x, fm N), (ft N, fT N)), (fm' N, fs N)),
        (true, (encodeNat r, fyRest N))) from rfl, hiter]
    have hs_eq : fs N = sliceNat y (fm' N).length 0 := by
      simp only [fs, ← hy_def, bitsToNat_takePad, bitsToNat_encodeNat, sliceNat, Nat.zero_mul,
        pow_zero, Nat.div_one]
    have hy_slice : ∀ j, sliceNat (bitsToNat (fyRest N)) (fm' N).length j =
        sliceNat y (fm' N).length (j + 1) := by
      intro j
      simp only [fyRest, ← hy_def, bitsToNat_drop, bitsToNat_encodeNat, sliceNat]
      rw [Nat.div_div_eq_div_mul, ← pow_add]
      have hexp : (fm' N).length + j * (fm' N).length = (j + 1) * (fm' N).length := by ring
      rw [hexp]
    simp only [bitsToNat_encodeNat, hs_eq, hy_slice]
    simp only [hm, ht, hm', hk]

end BitArithmetic

/-! ### Part 11: FGMZS (1989) Majority Amplification & XOR Covering -/

section FGMZSCombinatorics

private def badMajSet {α : Type*} [Fintype α] [DecidableEq α] (bad : Finset α) (t : ℕ) :
    Finset (Fin (2 * t + 1) → α) :=
  Finset.univ.filter fun f => t < (Finset.univ.filter fun i : Fin (2 * t + 1) => f i ∈ bad).card

private lemma prod_ite_two_one {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p] :
    (∏ i : ι, if p i then (2 : ℕ) else 1) = 2 ^ (Finset.univ.filter p).card := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

private lemma sum_ite_two_one {α : Type*} [Fintype α] [DecidableEq α] (bad : Finset α) :
    (∑ x : α, if x ∈ bad then (2 : ℕ) else 1) = bad.card + Fintype.card α := by
  have hEq : ∀ x : α, (if x ∈ bad then (2 : ℕ) else 1) = (if x ∈ bad then 1 else 0) + 1 := by
    intro x; split_ifs <;> rfl
  simp_rw [hEq, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, Finset.sum_const,
    smul_eq_mul, mul_one, Finset.card_univ]
  have hFilter : (Finset.univ.filter fun x : α => x ∈ bad) = bad := by
    ext x; simp
  rw [hFilter]

private theorem majority_amplification {α : Type*} [Fintype α] [DecidableEq α]
    (bad : Finset α) (t : ℕ) (hbad : 3 * bad.card ≤ Fintype.card α) :
    9 ^ t * (badMajSet bad t).card ≤ 8 ^ t * (Fintype.card α) ^ (2 * t + 1) := by
  let w : (Fin (2 * t + 1) → α) → ℕ := fun f =>
    ∏ i : Fin (2 * t + 1), if f i ∈ bad then 2 else 1
  have hWeightStep : 2 ^ (t + 1) * (badMajSet bad t).card ≤
      (bad.card + Fintype.card α) ^ (2 * t + 1) := by
    calc 2 ^ (t + 1) * (badMajSet bad t).card
        = ∑ _f ∈ badMajSet bad t, 2 ^ (t + 1) := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ f ∈ badMajSet bad t, w f := by
            refine Finset.sum_le_sum fun f hf => ?_
            have hCard : t + 1 ≤ (Finset.univ.filter fun i : Fin (2 * t + 1) => f i ∈ bad).card :=
              (Finset.mem_filter.mp hf).2
            dsimp only [w]
            rw [prod_ite_two_one]
            exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) hCard
      _ ≤ ∑ f : Fin (2 * t + 1) → α, w f :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = ∏ _i : Fin (2 * t + 1), ∑ x : α, (if x ∈ bad then (2 : ℕ) else 1) := by
            symm
            exact Fintype.prod_sum (fun (_ : Fin (2 * t + 1)) (x : α) =>
              if x ∈ bad then (2 : ℕ) else 1)
      _ = (bad.card + Fintype.card α) ^ (2 * t + 1) := by
            simp [sum_ite_two_one]
  have hLin : 3 * (bad.card + Fintype.card α) ≤ 4 * Fintype.card α := by omega
  have hPow : 3 ^ (2 * t + 1) * (bad.card + Fintype.card α) ^ (2 * t + 1) ≤
      4 ^ (2 * t + 1) * (Fintype.card α) ^ (2 * t + 1) := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left hLin (2 * t + 1)
  have hCombined :
      3 ^ (2 * t + 1) * (2 ^ (t + 1) * (badMajSet bad t).card) ≤
      4 ^ (2 * t + 1) * (Fintype.card α) ^ (2 * t + 1) :=
    le_trans (Nat.mul_le_mul_left _ hWeightStep) hPow
  have hLHS : 3 ^ (2 * t + 1) * (2 ^ (t + 1) * (badMajSet bad t).card) =
      2 ^ (t + 1) * (3 * 9 ^ t * (badMajSet bad t).card) := by
    have h3 : (3 : ℕ) ^ (2 * t + 1) = 3 * 9 ^ t := by
      rw [pow_succ, pow_mul]; norm_num; ring
    rw [h3]; ring
  have hRHS : 4 ^ (2 * t + 1) * (Fintype.card α) ^ (2 * t + 1) =
      2 ^ (t + 1) * (2 * 8 ^ t * (Fintype.card α) ^ (2 * t + 1)) := by
    have h4 : (4 : ℕ) ^ (2 * t + 1) = 2 ^ (t + 1) * (2 * 8 ^ t) := by
      have : (4 : ℕ) ^ (2 * t + 1) = 4 * 16 ^ t := by
        rw [pow_succ, pow_mul]; norm_num; ring
      have h16 : (16 : ℕ) ^ t = 2 ^ t * 8 ^ t := by rw [← mul_pow]; rfl
      rw [this, h16, pow_succ]; ring
    rw [h4]; ring
  rw [hLHS, hRHS] at hCombined
  have hSharp := Nat.le_of_mul_le_mul_left hCombined (by positivity)
  have h2 : 2 * (9 ^ t * (badMajSet bad t).card) ≤
      2 * (8 ^ t * (Fintype.card α) ^ (2 * t + 1)) := by
    calc 2 * (9 ^ t * (badMajSet bad t).card)
        ≤ 3 * (9 ^ t * (badMajSet bad t).card) := Nat.mul_le_mul_right _ (by decide)
      _ = 3 * 9 ^ t * (badMajSet bad t).card := by ring
      _ ≤ 2 * 8 ^ t * (Fintype.card α) ^ (2 * t + 1) := hSharp
      _ = 2 * (8 ^ t * (Fintype.card α) ^ (2 * t + 1)) := by ring
  exact Nat.le_of_mul_le_mul_left h2 (by decide)

/-! ### Base-`2^w` packing equivalence -/

def packNat (w k : ℕ) (f : Fin k → Fin (2 ^ w)) : ℕ :=
  ∑ i : Fin k, (f i).val * 2 ^ (i.val * w)

lemma packNat_zero (w : ℕ) (f : Fin 0 → Fin (2 ^ w)) : packNat w 0 f = 0 := by
  simp [packNat]

lemma packNat_succ (w k : ℕ) (f : Fin (k + 1) → Fin (2 ^ w)) :
    packNat w (k + 1) f = (f 0).val + 2 ^ w * packNat w k (fun i => f i.succ) := by
  unfold packNat
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.zero_mul, pow_zero, Nat.mul_one, Fin.val_succ, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hexp : (i.val + 1) * w = w + i.val * w := by ring
  rw [hexp, pow_add]
  ring

lemma packNat_lt (w k : ℕ) (f : Fin k → Fin (2 ^ w)) :
    packNat w k f < 2 ^ (k * w) := by
  induction k with
  | zero => simp [packNat]
  | succ k ih =>
    rw [packNat_succ]
    have h0 : (f 0).val < 2 ^ w := (f 0).isLt
    have htail : packNat w k (fun i => f i.succ) < 2 ^ (k * w) := ih _
    have h1 : (f 0).val + 2 ^ w * packNat w k (fun i => f i.succ) <
        2 ^ w + 2 ^ w * (2 ^ (k * w) - 1) := by
      have : packNat w k (fun i => f i.succ) ≤ 2 ^ (k * w) - 1 := by omega
      have hmul := Nat.mul_le_mul_left (2 ^ w) this
      omega
    have hpow : 2 ^ w + 2 ^ w * (2 ^ (k * w) - 1) = 2 ^ ((k + 1) * w) := by
      have hle : 2 ^ w ≤ 2 ^ w * 2 ^ (k * w) := Nat.le_mul_of_pos_right _ (by positivity)
      have hmul : 2 ^ w * (2 ^ (k * w) - 1) + 2 ^ w = 2 ^ w * 2 ^ (k * w) := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
        exact Nat.sub_add_cancel hle
      rw [Nat.add_comm, hmul, ← pow_add]
      congr 1; ring
    omega

lemma sliceNat_packNat (w k : ℕ) (f : Fin k → Fin (2 ^ w)) (i : Fin k) :
    sliceNat (packNat w k f) w i.val = (f i).val := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [packNat_succ]
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.val_zero, sliceNat, Nat.zero_mul, pow_zero, Nat.div_one]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (f 0).isLt]
    · intro j
      simp only [Fin.val_succ, sliceNat]
      have hexp : (j.val + 1) * w = w + j.val * w := by ring
      rw [hexp, pow_add, ← Nat.div_div_eq_div_mul]
      have hdiv : ((f 0).val + 2 ^ w * packNat w k (fun l => f l.succ)) / 2 ^ w =
          packNat w k (fun l => f l.succ) := by
        rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (f 0).isLt, Nat.zero_add]
      rw [hdiv]
      exact ih (fun l => f l.succ) j

lemma packNat_sliceNat (w k : ℕ) :
    ∀ R < 2 ^ (k * w),
      packNat w k (fun i => ⟨sliceNat R w i.val, Nat.mod_lt _ (by positivity)⟩) = R := by
  induction k with
  | zero =>
    intro R hR
    simp only [Nat.zero_mul, pow_zero] at hR
    simp [packNat]; omega
  | succ k ih =>
    intro R hR
    rw [packNat_succ]
    have h0 : sliceNat R w 0 = R % 2 ^ w := by simp [sliceNat]
    have hq_lt : R / 2 ^ w < 2 ^ (k * w) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      have hexp : k * w + w = (k + 1) * w := by ring
      rwa [hexp]
    have hsucc : (fun i : Fin k => (⟨sliceNat R w i.succ.val, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ w))) =
        (fun i : Fin k => ⟨sliceNat (R / 2 ^ w) w i.val, Nat.mod_lt _ (by positivity)⟩) := by
      funext i
      ext
      simp only [Fin.val_succ, sliceNat]
      have hexp : (i.val + 1) * w = w + i.val * w := by ring
      rw [hexp, pow_add, ← Nat.div_div_eq_div_mul]
    simp only [Fin.val_zero]
    rw [h0, hsucc, ih (R / 2 ^ w) hq_lt, Nat.add_comm, Nat.div_add_mod]

def packEquiv (w k : ℕ) : (Fin k → Fin (2 ^ w)) ≃ Fin (2 ^ (k * w)) where
  toFun f := ⟨packNat w k f, packNat_lt w k f⟩
  invFun R := fun i => ⟨sliceNat R.val w i.val, Nat.mod_lt _ (by positivity)⟩
  left_inv f := by
    funext i
    ext
    exact sliceNat_packNat w k f i
  right_inv R := by
    ext
    exact packNat_sliceNat w k R.val R.isLt

/-! ### Elementary `ℕ` parameter bounds -/

private lemma pow_four_mul_eight_le_nine (u : ℕ) : 4 ^ u * 8 ^ (12 * u) ≤ 9 ^ (12 * u) := by
  have hbase : 4 * 8 ^ 12 ≤ 9 ^ 12 := by decide
  have hpow := Nat.pow_le_pow_left hbase u
  rwa [mul_pow, ← pow_mul, ← pow_mul] at hpow

private lemma add_one_le_four_pow (m : ℕ) : m + 1 ≤ 4 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ']
    omega

private lemma k_lt_four_pow (m : ℕ) :
    (2 * (12 * (m + 4)) + 1) * m + 2 < 4 ^ (m + 4) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h1 : (2 * (12 * (m + 1 + 4)) + 1) * (m + 1) + 2 =
        ((2 * (12 * (m + 4)) + 1) * m + 2) + (48 * m + 121) := by ring
    have h2 : 4 ^ (m + 1 + 4) = 4 ^ (m + 4) + 3 * 4 ^ (m + 4) := by
      have : m + 1 + 4 = (m + 4) + 1 := by omega
      rw [this, pow_succ']; ring
    have h3 : 48 * m + 121 ≤ 3 * 4 ^ (m + 4) := by
      have h4 : m + 1 ≤ 4 ^ m := add_one_le_four_pow m
      have h5 : 4 ^ (m + 4) = 256 * 4 ^ m := by rw [pow_add]; norm_num; ring
      omega
    omega

/-! ### XOR bijection on `Fin (2 ^ w)` -/

def xorFin (w : ℕ) (a : Fin (2 ^ w)) : Fin (2 ^ w) ≃ Fin (2 ^ w) where
  toFun b := ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow a.isLt b.isLt⟩
  invFun b := ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow a.isLt b.isLt⟩
  left_inv b := by
    ext
    dsimp only
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  right_inv b := by
    ext
    dsimp only
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

@[simp] lemma xorFin_val (w : ℕ) (a b : Fin (2 ^ w)) : (xorFin w a b).val = a.val ^^^ b.val := rfl

/-! ### Completeness and soundness of `vFgmzs` -/

private lemma goodCoins_eq_card_fin (V : ℕ → Bool) (x m : ℕ) :
    goodCoins V x m =
      (Finset.univ.filter fun r : Fin (2 ^ m) =>
        ∃ y : Fin (2 ^ m), V (Nat.pair x (Nat.pair r.val y.val)) = true).card := by
  unfold goodCoins
  refine Finset.card_bij
    (fun r hr => (⟨r, by simp only [Finset.mem_filter] at hr; exact Finset.mem_range.mp hr.1⟩ : Fin (2 ^ m)))
    ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter] at hr ⊢
    rcases hr with ⟨_, y, hy, hV⟩
    exact ⟨Finset.mem_univ _, ⟨y, Finset.mem_range.mp hy⟩, hV⟩
  · intro r₁ _ r₂ _ h
    exact congrArg Fin.val h
  · intro r hr
    simp only [Finset.mem_filter] at hr
    rcases hr with ⟨_, y, hV⟩
    refine ⟨r.val, ?_, rfl⟩
    simp only [Finset.mem_filter]
    exact ⟨Finset.mem_range.mpr r.isLt, y.val, Finset.mem_range.mpr y.isLt, hV⟩

private lemma vAmp_good_iff (V : ℕ → Bool) (x m t : ℕ) (R : Fin (2 ^ ((2 * t + 1) * m))) :
    (∃ Y : Fin (2 ^ ((2 * t + 1) * m)), vAmp V x m t R.val Y.val = true) ↔
      t < (Finset.univ.filter fun i : Fin (2 * t + 1) =>
        ∃ y : Fin (2 ^ m),
          V (Nat.pair x (Nat.pair ((packEquiv m (2 * t + 1)).symm R i).val y.val)) = true).card := by
  constructor
  · rintro ⟨Y, hY⟩
    unfold vAmp at hY
    rw [decide_eq_true_iff] at hY
    refine hY.trans_le ?_
    refine Finset.card_le_card_of_injOn
      (fun i => if h : i < 2 * t + 1 then ⟨i, h⟩ else ⟨0, Nat.succ_pos _⟩) ?_ ?_
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hir, hV⟩
      have hlt : i < 2 * t + 1 := Finset.mem_range.mp hir
      dsimp only
      rw [dif_pos hlt]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨sliceNat Y.val m i, Nat.mod_lt _ (by positivity)⟩, ?_⟩
      exact hV
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 : i₁ < 2 * t + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1
      have h2 : i₂ < 2 * t + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1
      dsimp only at heq
      rw [dif_pos h1, dif_pos h2] at heq
      exact congrArg Fin.val heq
  · intro hcard
    classical
    let yFn : Fin (2 * t + 1) → Fin (2 ^ m) := fun i =>
      if h : ∃ y : Fin (2 ^ m),
          V (Nat.pair x (Nat.pair ((packEquiv m (2 * t + 1)).symm R i).val y.val)) = true then
        h.choose
      else
        ⟨0, by positivity⟩
    refine ⟨packEquiv m (2 * t + 1) yFn, ?_⟩
    unfold vAmp
    rw [decide_eq_true_iff]
    refine hcard.trans_le ?_
    refine Finset.card_le_card_of_injOn (fun i : Fin (2 * t + 1) => i.val) ?_ ?_
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨_, hex⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, ?_⟩
      have hslice : sliceNat (packEquiv m (2 * t + 1) yFn).val m i.val = (yFn i).val :=
        sliceNat_packNat m (2 * t + 1) yFn i
      rw [hslice]
      dsimp only [yFn]
      rw [dif_pos hex]
      exact hex.choose_spec
    · intro i₁ _ i₂ _ h
      exact Fin.ext h

private lemma fgmzs_zero_case (p : Polynomial ℕ) (V : ℕ → Bool) (L : ℕ → Bool) (x : ℕ)
    (hm0 : p.eval (encodeNat x).length = 0)
    (hAM : (L x = true → 2 * 2 ^ 0 ≤ 3 * goodCoins V x 0) ∧
      (L x = false → 3 * goodCoins V x 0 ≤ 2 ^ 0)) :
    (L x = true → goodCoins (vFgmzs p V) x 0 = 2 ^ 0) ∧
    (L x = false → 3 * goodCoins (vFgmzs p V) x 0 ≤ 2 ^ 0) := by
  have hv1 : vFgmzs p V (Nat.pair x (Nat.pair 0 0)) = V (Nat.pair x (Nat.pair 0 0)) := by
    unfold vFgmzs
    simp [Nat.unpair_pair, hm0]
  have hgc0 : ∀ W : ℕ → Bool,
      goodCoins W x 0 = if W (Nat.pair x (Nat.pair 0 0)) = true then 1 else 0 := by
    intro W
    rw [goodCoins_eq_card_fin]
    by_cases hW : W (Nat.pair x (Nat.pair 0 0)) = true
    · rw [if_pos hW]
      have hsub : (Finset.univ.filter fun r : Fin (2 ^ 0) =>
          ∃ y : Fin (2 ^ 0), W (Nat.pair x (Nat.pair r.val y.val)) = true) = Finset.univ := by
        ext r; fin_cases r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ⟨⟨0, by decide⟩, hW⟩
      rw [hsub, Finset.card_univ, Fintype.card_fin]; rfl
    · rw [if_neg hW]
      have hsub : (Finset.univ.filter fun r : Fin (2 ^ 0) =>
          ∃ y : Fin (2 ^ 0), W (Nat.pair x (Nat.pair r.val y.val)) = true) = ∅ := by
        ext r; fin_cases r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_exists]
        intro y; fin_cases y; exact hW
      rw [hsub, Finset.card_empty]
  rw [hgc0 V] at hAM
  rw [hgc0 (vFgmzs p V), hv1]
  constructor
  · intro hL
    have h1 := hAM.1 hL
    by_cases hV : V (Nat.pair x (Nat.pair 0 0)) = true
    · simp [hV]
    · simp [hV] at h1
  · intro hL
    have h2 := hAM.2 hL
    simpa using h2

noncomputable def pFgmzs (p : Polynomial ℕ) : Polynomial ℕ :=
  let m' : Polynomial ℕ := (Polynomial.C 24 * Polynomial.X + Polynomial.C 97) * Polynomial.X
  ((m' + Polynomial.C 3) * m').comp p

lemma eval_pFgmzs (p : Polynomial ℕ) (n : ℕ) :
    let m := p.eval n
    let t := 12 * (m + 4)
    let m' := (2 * t + 1) * m
    (pFgmzs p).eval n = (m' + 2 + 1) * m' := by
  simp only [pFgmzs, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_X]
  ring

theorem fgmzs_correct (L : ℕ → Bool) (p : Polynomial ℕ) (V : ℕ → Bool)
    (hAM : ∀ x : ℕ,
      (L x = true → 2 * 2 ^ p.eval (encodeNat x).length ≤
          3 * goodCoins V x (p.eval (encodeNat x).length)) ∧
      (L x = false → 3 * goodCoins V x (p.eval (encodeNat x).length) ≤
          2 ^ p.eval (encodeNat x).length)) :
    ∀ x : ℕ,
      (L x = true → goodCoins (vFgmzs p V) x ((pFgmzs p).eval (encodeNat x).length) =
          2 ^ (pFgmzs p).eval (encodeNat x).length) ∧
      (L x = false → 3 * goodCoins (vFgmzs p V) x ((pFgmzs p).eval (encodeNat x).length) ≤
          2 ^ (pFgmzs p).eval (encodeNat x).length) := by
  classical
  intro x
  set m := p.eval (encodeNat x).length with hm_def
  have hxAM := hAM x
  rw [← hm_def] at hxAM
  by_cases hm0 : m = 0
  · have hp1_0 : (pFgmzs p).eval (encodeNat x).length = 0 := by
      have := eval_pFgmzs p (encodeNat x).length
      rw [← hm_def, hm0] at this
      simpa using this
    rw [hp1_0]
    rw [hm0] at hxAM
    exact fgmzs_zero_case p V L x hm0 hxAM
  · set t := 12 * (m + 4) with ht_def
    set m' := (2 * t + 1) * m with hm'_def
    set k := m' + 2 with hk_def
    have hp1 : (pFgmzs p).eval (encodeNat x).length = (k + 1) * m' := by
      have := eval_pFgmzs p (encodeNat x).length
      simpa [← hm_def, ← ht_def, ← hm'_def, ← hk_def] using this
    rw [hp1]
    let Gorig : Finset (Fin (2 ^ m)) :=
      Finset.univ.filter fun r => ∃ y : Fin (2 ^ m), V (Nat.pair x (Nat.pair r.val y.val)) = true
    have hGorig_card : Gorig.card = goodCoins V x m := (goodCoins_eq_card_fin V x m).symm
    let Gamp : Finset (Fin (2 ^ m')) :=
      Finset.univ.filter fun R => ∃ Y : Fin (2 ^ m'), vAmp V x m t R.val Y.val = true
    have hpow_m' : (2 ^ m) ^ (2 * t + 1) = 2 ^ m' := by
      rw [← pow_mul, Nat.mul_comm]
    constructor
    · intro hLx
      have hcOrig : 2 * 2 ^ m ≤ 3 * Gorig.card := by
        rw [hGorig_card]; exact hxAM.1 hLx
      let Borig : Finset (Fin (2 ^ m)) := Finset.univ \ Gorig
      have hBorig_card : 3 * Borig.card ≤ Fintype.card (Fin (2 ^ m)) := by
        have hs : Borig.card = 2 ^ m - Gorig.card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        have hle : Gorig.card ≤ 2 ^ m := by
          simpa using Finset.card_le_univ Gorig
        rw [hs, Fintype.card_fin]
        omega
      let Bamp : Finset (Fin (2 ^ m')) := Finset.univ \ Gamp
      have hBamp_card : Bamp.card = (badMajSet Borig t).card := by
        refine Finset.card_bij (fun R _ => (packEquiv m (2 * t + 1)).symm R) ?_ ?_ ?_
        · intro R hR
          have hnotG : R ∉ Gamp := (Finset.mem_sdiff.mp hR).2
          have hle_t : ¬ (t < (Finset.univ.filter fun i : Fin (2 * t + 1) =>
              (packEquiv m (2 * t + 1)).symm R i ∈ Gorig).card) := by
            intro hgt
            apply hnotG
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (vAmp_good_iff V x m t R).mpr ?_⟩
            simpa [Gorig] using hgt
          have hcomp : (Finset.univ.filter fun i : Fin (2 * t + 1) =>
              (packEquiv m (2 * t + 1)).symm R i ∈ Borig).card +
              (Finset.univ.filter fun i : Fin (2 * t + 1) =>
                (packEquiv m (2 * t + 1)).symm R i ∈ Gorig).card = 2 * t + 1 := by
            have hdisj : Disjoint
                (Finset.univ.filter fun i : Fin (2 * t + 1) =>
                  (packEquiv m (2 * t + 1)).symm R i ∈ Borig)
                (Finset.univ.filter fun i : Fin (2 * t + 1) =>
                  (packEquiv m (2 * t + 1)).symm R i ∈ Gorig) := by
              rw [Finset.disjoint_filter]
              intro i _ hB hG
              exact (Finset.mem_sdiff.mp hB).2 hG
            rw [← Finset.card_union_of_disjoint hdisj]
            have hunion : (Finset.univ.filter fun i : Fin (2 * t + 1) =>
                (packEquiv m (2 * t + 1)).symm R i ∈ Borig) ∪
                (Finset.univ.filter fun i : Fin (2 * t + 1) =>
                  (packEquiv m (2 * t + 1)).symm R i ∈ Gorig) = Finset.univ := by
              ext i
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                iff_true, Borig, Finset.mem_sdiff]
              tauto
            rw [hunion, Finset.card_univ, Fintype.card_fin]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        · intro R₁ _ R₂ _ heq
          exact (packEquiv m (2 * t + 1)).symm.injective heq
        · intro f hf
          refine ⟨packEquiv m (2 * t + 1) f, ?_, (packEquiv m (2 * t + 1)).symm_apply_apply f⟩
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hG => ?_⟩
          have hgt := (vAmp_good_iff V x m t (packEquiv m (2 * t + 1) f)).mp (Finset.mem_filter.mp hG).2
          rw [(packEquiv m (2 * t + 1)).symm_apply_apply f] at hgt
          have hbad_gt : t < (Finset.univ.filter fun i : Fin (2 * t + 1) => f i ∈ Borig).card :=
            (Finset.mem_filter.mp hf).2
          have hdisj : Disjoint
              (Finset.univ.filter fun i : Fin (2 * t + 1) => f i ∈ Borig)
              (Finset.univ.filter fun i : Fin (2 * t + 1) =>
                ∃ y : Fin (2 ^ m), V (Nat.pair x (Nat.pair (f i).val y.val)) = true) := by
            rw [Finset.disjoint_filter]
            intro i _ hB hex
            exact (Finset.mem_sdiff.mp hB).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩)
          have hle := Finset.card_le_univ
            ((Finset.univ.filter fun i : Fin (2 * t + 1) => f i ∈ Borig) ∪
              (Finset.univ.filter fun i : Fin (2 * t + 1) =>
                ∃ y : Fin (2 ^ m), V (Nat.pair x (Nat.pair (f i).val y.val)) = true))
          rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hle
          omega
      have hAmp := majority_amplification Borig t hBorig_card
      rw [← hBamp_card, Fintype.card_fin, hpow_m'] at hAmp
      have hkB_lt : k * Bamp.card < 2 ^ m' := by
        have h1 : k < 4 ^ (m + 4) := k_lt_four_pow m
        have h2 : 4 ^ (m + 4) * 8 ^ t ≤ 9 ^ t := pow_four_mul_eight_le_nine (m + 4)
        have h3 : k * 8 ^ t < 9 ^ t := by
          have : k * 8 ^ t < 4 ^ (m + 4) * 8 ^ t :=
            Nat.mul_lt_mul_of_pos_right h1 (by positivity)
          omega
        have h4 : 9 ^ t * (k * Bamp.card) < 9 ^ t * 2 ^ m' := by
          calc 9 ^ t * (k * Bamp.card)
              = k * (9 ^ t * Bamp.card) := by ring
            _ ≤ k * (8 ^ t * 2 ^ m') := Nat.mul_le_mul_left k hAmp
            _ = (k * 8 ^ t) * 2 ^ m' := by ring
            _ < 9 ^ t * 2 ^ m' := Nat.mul_lt_mul_of_pos_right h3 (by positivity)
        exact Nat.lt_of_mul_lt_mul_left h4
      rw [goodCoins_eq_card_fin]
      have hall : (Finset.univ.filter fun R₁ : Fin (2 ^ ((k + 1) * m')) =>
          ∃ Y₁ : Fin (2 ^ ((k + 1) * m')),
            vFgmzs p V (Nat.pair x (Nat.pair R₁.val Y₁.val)) = true) = Finset.univ := by
        ext R₁
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        let rj : Fin k → Fin (2 ^ m') := fun j =>
          ⟨sliceNat R₁.val m' j.val, Nat.mod_lt _ (by positivity)⟩
        let badShifts : Fin k → Finset (Fin (2 ^ m')) := fun j =>
          Finset.univ.filter fun s : Fin (2 ^ m') => xorFin m' (rj j) s ∈ Bamp
        have hcard_shift : ∀ j : Fin k, (badShifts j).card = Bamp.card := by
          intro j
          refine Finset.card_bij (fun s _ => xorFin m' (rj j) s)
            (fun s hs => (Finset.mem_filter.mp hs).2)
            (fun s₁ _ s₂ _ h => (xorFin m' (rj j)).injective h)
            (fun b hb => ⟨(xorFin m' (rj j)).symm b,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hb⟩,
              (xorFin m' (rj j)).apply_symm_apply b⟩)
        have hunion_lt : (Finset.univ.biUnion badShifts).card <
            (Finset.univ : Finset (Fin (2 ^ m'))).card := by
          calc (Finset.univ.biUnion badShifts).card
              ≤ ∑ j : Fin k, (badShifts j).card := Finset.card_biUnion_le
            _ = ∑ _j : Fin k, Bamp.card := Finset.sum_congr rfl (fun j _ => hcard_shift j)
            _ = k * Bamp.card := by simp
            _ < 2 ^ m' := hkB_lt
            _ = (Finset.univ : Finset (Fin (2 ^ m'))).card := by simp
        obtain ⟨s, -, hs_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hunion_lt
        have hs_good : ∀ j : Fin k, ∃ Y : Fin (2 ^ m'),
            vAmp V x m t ((rj j).val ^^^ s.val) Y.val = true := by
          intro j
          have hnotB : xorFin m' (rj j) s ∉ Bamp := by
            intro hmem
            apply hs_not
            exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
              Finset.mem_filter.mpr ⟨Finset.mem_univ s, hmem⟩⟩
          have hinG : xorFin m' (rj j) s ∈ Gamp := by
            by_contra hnotG
            exact hnotB (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotG⟩)
          exact (Finset.mem_filter.mp hinG).2
        let yFn : Fin (k + 1) → Fin (2 ^ m') :=
          Fin.cases s (fun j => (hs_good j).choose)
        refine ⟨packEquiv m' (k + 1) yFn, ?_⟩
        unfold vFgmzs
        simp only [Nat.unpair_pair, ← hm_def, hm0, ↓reduceIte, ← ht_def, ← hm'_def, ← hk_def,
          decide_eq_true_eq]
        intro j hj
        let jf : Fin k := ⟨j, Finset.mem_range.mp hj⟩
        have hs0 : sliceNat (packEquiv m' (k + 1) yFn).val m' 0 = s.val := by
          change sliceNat (packNat m' (k + 1) yFn) m' 0 = s.val
          simpa [yFn] using sliceNat_packNat m' (k + 1) yFn 0
        have hyj : sliceNat (packEquiv m' (k + 1) yFn).val m' (j + 1) =
            ((hs_good jf).choose).val := by
          change sliceNat (packNat m' (k + 1) yFn) m' (j + 1) = ((hs_good jf).choose).val
          simpa [yFn, jf] using sliceNat_packNat m' (k + 1) yFn jf.succ
        rw [hs0, hyj]
        exact (hs_good jf).choose_spec
      rw [hall, Finset.card_univ, Fintype.card_fin]
    · intro hLx
      have hsOrig : 3 * Gorig.card ≤ Fintype.card (Fin (2 ^ m)) := by
        rw [hGorig_card, Fintype.card_fin]; exact hxAM.2 hLx
      have hGamp_card : Gamp.card = (badMajSet Gorig t).card := by
        refine Finset.card_bij (fun R _ => (packEquiv m (2 * t + 1)).symm R) ?_ ?_ ?_
        · intro R hR
          have hgt := (vAmp_good_iff V x m t R).mp (Finset.mem_filter.mp hR).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simpa [Gorig] using hgt
        · intro R₁ _ R₂ _ heq
          exact (packEquiv m (2 * t + 1)).symm.injective heq
        · intro f hf
          refine ⟨packEquiv m (2 * t + 1) f, ?_, (packEquiv m (2 * t + 1)).symm_apply_apply f⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (vAmp_good_iff V x m t _).mpr ?_⟩
          rw [(packEquiv m (2 * t + 1)).symm_apply_apply f]
          have hgt := (Finset.mem_filter.mp hf).2
          simpa [Gorig] using hgt
      have hAmp := majority_amplification Gorig t hsOrig
      rw [← hGamp_card, Fintype.card_fin, hpow_m'] at hAmp
      have hGamp_pow : 4 ^ k * Gamp.card ^ k ≤ (2 ^ m') ^ k := by
        have h4t : 4 * 8 ^ t ≤ 9 ^ t := by
          have h1 : 4 ^ (m + 4) * 8 ^ t ≤ 9 ^ t := pow_four_mul_eight_le_nine (m + 4)
          have h2 : 4 ≤ 4 ^ (m + 4) := by
            calc 4 = 4 ^ 1 := by norm_num
              _ ≤ 4 ^ (m + 4) := Nat.pow_le_pow_right (by decide) (by omega)
          have h3 := Nat.mul_le_mul_right (8 ^ t) h2
          exact h3.trans h1
        have hstep : 4 * Gamp.card ≤ 2 ^ m' := by
          have : 9 ^ t * (4 * Gamp.card) ≤ 9 ^ t * 2 ^ m' := by
            calc 9 ^ t * (4 * Gamp.card)
                = 4 * (9 ^ t * Gamp.card) := by ring
              _ ≤ 4 * (8 ^ t * 2 ^ m') := Nat.mul_le_mul_left 4 hAmp
              _ = (4 * 8 ^ t) * 2 ^ m' := by ring
              _ ≤ 9 ^ t * 2 ^ m' := Nat.mul_le_mul_right (2 ^ m') h4t
          exact Nat.le_of_mul_le_mul_left this (by positivity)
        simpa [mul_pow] using Nat.pow_le_pow_left hstep k
      have h3bound : 3 * 2 ^ m' * Gamp.card ^ k ≤ (2 ^ m') ^ k := by
        have h3_le : 3 * 2 ^ m' ≤ 4 ^ k := by
          have h2le4 : 2 ^ m' ≤ 4 ^ m' := Nat.pow_le_pow_left (by decide) m'
          have h4k : 4 ^ k = 16 * 4 ^ m' := by rw [hk_def, pow_add]; norm_num; ring
          omega
        calc 3 * 2 ^ m' * Gamp.card ^ k
            ≤ 4 ^ k * Gamp.card ^ k := Nat.mul_le_mul_right _ h3_le
          _ ≤ (2 ^ m') ^ k := hGamp_pow
      rw [goodCoins_eq_card_fin]
      let goodR1 : Finset (Fin (2 ^ ((k + 1) * m'))) :=
        Finset.univ.filter fun R₁ =>
          ∃ Y₁ : Fin (2 ^ ((k + 1) * m')),
            vFgmzs p V (Nat.pair x (Nat.pair R₁.val Y₁.val)) = true
      let shiftSet (s : Fin (2 ^ m')) : Finset (Fin (k + 1) → Fin (2 ^ m')) :=
        Finset.univ.filter fun f =>
          ∀ j : Fin k, xorFin m' (f j.castSucc) s ∈ Gamp
      have hcard_shiftSet : ∀ s : Fin (2 ^ m'), (shiftSet s).card = Gamp.card ^ k * 2 ^ m' := by
        intro s
        let S : Finset (Fin (2 ^ m')) := Finset.univ.filter fun r => xorFin m' r s ∈ Gamp
        have hScard : S.card = Gamp.card := by
          refine Finset.card_bij (fun r _ => xorFin m' r s)
            (fun r hr => (Finset.mem_filter.mp hr).2)
            (fun r₁ _ r₂ _ h => by
              have h' : (xorFin m' s) r₁ = (xorFin m' s) r₂ := by
                ext
                simp only [xorFin_val]
                rw [Nat.xor_comm s.val r₁.val, Nat.xor_comm s.val r₂.val]
                exact congrArg Fin.val h
              exact (xorFin m' s).injective h')
            (fun b hb => ⟨xorFin m' b s,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have hinv : xorFin m' (xorFin m' b s) s = b := by
                  ext
                  simp only [xorFin_val]
                  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
                rwa [hinv]⟩,
              by
                ext
                simp only [xorFin_val]
                rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]⟩)
        let target : Finset ((Fin k → Fin (2 ^ m')) × Fin (2 ^ m')) :=
          (Fintype.piFinset fun _ : Fin k => S) ×ˢ Finset.univ
        have hbij : (shiftSet s).card = target.card := by
          refine Finset.card_bij (fun f _ => (fun j : Fin k => f j.castSucc, f (Fin.last k)))
            ?_ ?_ ?_
          · intro f hf
            have hf' := (Finset.mem_filter.mp hf).2
            refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf' j⟩, Finset.mem_univ _⟩
          · intro f₁ _ f₂ _ heq
            have h1 := congrArg Prod.fst heq
            have h2 := congrArg Prod.snd heq
            funext i
            refine Fin.lastCases ?_ ?_ i
            · exact h2
            · intro j; exact congrFun h1 j
          · rintro ⟨g, last⟩ hmem
            have hg := Fintype.mem_piFinset.mp (Finset.mem_product.mp hmem).1
            refine ⟨Fin.snoc g last, ?_, ?_⟩
            · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
              simpa [Fin.snoc_castSucc] using (Finset.mem_filter.mp (hg j)).2
            · refine Prod.ext (funext fun j => ?_) ?_
              · simp [Fin.snoc_castSucc]
              · simp [Fin.snoc_last]
        rw [hbij, Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
          Finset.card_univ, Fintype.card_fin, Fintype.card_fin, hScard]
      have hgood_le : goodR1.card ≤ (Finset.univ.biUnion shiftSet).card := by
        refine Finset.card_le_card_of_injOn (fun R₁ => (packEquiv m' (k + 1)).symm R₁) ?_ ?_
        · intro R₁ hR₁
          rcases (Finset.mem_filter.mp hR₁).2 with ⟨Y₁, hV₁⟩
          unfold vFgmzs at hV₁
          simp only [Nat.unpair_pair, ← hm_def, hm0, ↓reduceIte, ← ht_def, ← hm'_def, ← hk_def,
            decide_eq_true_eq] at hV₁
          let s : Fin (2 ^ m') := ⟨sliceNat Y₁.val m' 0, Nat.mod_lt _ (by positivity)⟩
          refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨sliceNat Y₁.val m' (j.val + 1), Nat.mod_lt _ (by positivity)⟩, ?_⟩
          exact hV₁ j.val (Finset.mem_range.mpr j.isLt)
        · intro R₁ _ R₂ _ heq
          exact (packEquiv m' (k + 1)).symm.injective heq
      have hunion_le : (Finset.univ.biUnion shiftSet).card ≤ 2 ^ m' * (Gamp.card ^ k * 2 ^ m') := by
        calc (Finset.univ.biUnion shiftSet).card
            ≤ ∑ s : Fin (2 ^ m'), (shiftSet s).card := Finset.card_biUnion_le
          _ = ∑ _s : Fin (2 ^ m'), Gamp.card ^ k * 2 ^ m' :=
              Finset.sum_congr rfl (fun s _ => hcard_shiftSet s)
          _ = 2 ^ m' * (Gamp.card ^ k * 2 ^ m') := by simp
      have hpow_total : 2 ^ ((k + 1) * m') = (2 ^ m') ^ k * 2 ^ m' := by
        rw [Nat.succ_mul, pow_add, ← pow_mul, Nat.mul_comm m' k]
      calc 3 * goodR1.card
          ≤ 3 * (2 ^ m' * (Gamp.card ^ k * 2 ^ m')) :=
            Nat.mul_le_mul_left 3 (hgood_le.trans hunion_le)
        _ = (3 * 2 ^ m' * Gamp.card ^ k) * 2 ^ m' := by ring
        _ ≤ (2 ^ m') ^ k * 2 ^ m' := Nat.mul_le_mul_right (2 ^ m') h3bound
        _ = 2 ^ ((k + 1) * m') := hpow_total.symm

end FGMZSCombinatorics


/-! ### Part 12: Headline Theorems & Concrete Expressivity Witnesses -/

/-- **Fürer–Goldreich–Mansour–Sipser–Zachos (1989) `AM` Perfect Completeness**:
Every language `L ∈ AM` possesses a polynomial-time verifier `V₁` and coin-length polynomial `p₁`
with **perfect completeness** (`goodCoins V₁ x (p₁.eval |x|) = 2 ^ (p₁.eval |x|)` whenever
`L x = true`) and soundness at most `1 / 3` whenever `L x = false`. -/
theorem fgmzs_am_perfect_completeness (L : ℕ → Bool) (hL : InAM L) :
    ∃ (p₁ : Polynomial ℕ) (V₁ : ℕ → Bool), InP V₁ ∧ ∀ x : ℕ,
      (L x = true → goodCoins V₁ x (p₁.eval (encodeNat x).length) =
          2 ^ p₁.eval (encodeNat x).length) ∧
      (L x = false → 3 * goodCoins V₁ x (p₁.eval (encodeNat x).length) ≤
          2 ^ p₁.eval (encodeNat x).length) := by
  obtain ⟨p, V, hV, hAM⟩ := hL
  exact ⟨pFgmzs p, vFgmzs p V, inP_vFgmzs p hV, fgmzs_correct L p V hAM⟩

/-- Characterization of full acceptance: `goodCoins V x m = 2 ^ m` iff every Arthur coin string
`r < 2 ^ m` has an accepting Merlin reply `y < 2 ^ m`. -/
lemma goodCoins_eq_two_pow_iff (V : ℕ → Bool) (x m : ℕ) :
    goodCoins V x m = 2 ^ m ↔
      ∀ r < 2 ^ m, ∃ y < 2 ^ m, V (Nat.pair x (Nat.pair r y)) = true := by
  rw [goodCoins_eq_card_fin]
  constructor
  · intro h r hr
    have hfull : (Finset.univ.filter fun r : Fin (2 ^ m) =>
        ∃ y : Fin (2 ^ m), V (Nat.pair x (Nat.pair r.val y.val)) = true) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [h])
    have hr' : (⟨r, hr⟩ : Fin (2 ^ m)) ∈ Finset.univ.filter (fun r : Fin (2 ^ m) =>
        ∃ y : Fin (2 ^ m), V (Nat.pair x (Nat.pair r.val y.val)) = true) := by
      rw [hfull]; exact Finset.mem_univ _
    obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hr').2
    exact ⟨y.val, y.isLt, hy⟩
  · intro hall
    have hfull : (Finset.univ.filter fun r : Fin (2 ^ m) =>
        ∃ y : Fin (2 ^ m), V (Nat.pair x (Nat.pair r.val y.val)) = true) = Finset.univ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      obtain ⟨y, hy, hV⟩ := hall r.val r.isLt
      exact ⟨⟨y, hy⟩, hV⟩
    rw [hfull, Finset.card_univ, Fintype.card_fin]

/-- Characterization of zero acceptance: `goodCoins V x m = 0` iff every Arthur coin string
`r < 2 ^ m` and Merlin reply `y < 2 ^ m` is rejected by `V`. -/
lemma goodCoins_eq_zero_iff (V : ℕ → Bool) (x m : ℕ) :
    goodCoins V x m = 0 ↔
      ∀ r < 2 ^ m, ∀ y < 2 ^ m, V (Nat.pair x (Nat.pair r y)) = false := by
  rw [goodCoins_eq_card_fin, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h r hr y hy
    have hne := h (Finset.mem_univ ⟨r, hr⟩)
    cases hV : V (Nat.pair x (Nat.pair r y)) with
    | false => rfl
    | true => exact absurd ⟨⟨y, hy⟩, hV⟩ hne
  · intro h r _
    rintro ⟨y, hV⟩
    rw [h r.val r.isLt y.val y.isLt] at hV
    exact Bool.false_ne_true hV

/-- Protocol-level `Π₂` verifier characterization implied by perfect completeness and soundness
`≤ 1 / 3`: every `L ∈ AM` satisfies `L x = true ↔ ∀ r < 2 ^ m, ∃ y < 2 ^ m, V₁ ⟨x, r, y⟩ = true`
for a polynomial-time verifier `V₁` and polynomial `p₁`. -/
theorem am_pi2_characterization (L : ℕ → Bool) (hL : InAM L) :
    ∃ (p₁ : Polynomial ℕ) (V₁ : ℕ → Bool), InP V₁ ∧ ∀ x : ℕ,
      L x = true ↔ ∀ r < 2 ^ p₁.eval (encodeNat x).length,
        ∃ y < 2 ^ p₁.eval (encodeNat x).length,
          V₁ (Nat.pair x (Nat.pair r y)) = true := by
  obtain ⟨p₁, V₁, hV₁, hpc⟩ := fgmzs_am_perfect_completeness L hL
  refine ⟨p₁, V₁, hV₁, fun x => ?_⟩
  set m := p₁.eval (encodeNat x).length
  constructor
  · intro hLx
    exact (goodCoins_eq_two_pow_iff V₁ x m).mp ((hpc x).1 hLx)
  · intro hall
    cases hLx : L x with
    | true => rfl
    | false =>
      have hs : 3 * goodCoins V₁ x m ≤ 2 ^ m := (hpc x).2 hLx
      have hfull : goodCoins V₁ x m = 2 ^ m := (goodCoins_eq_two_pow_iff V₁ x m).mpr hall
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega

/-! ### Concrete Expressivity Witnesses -/

/-- Non-constant parity language `parityLang x = true ↔ x % 2 = 1`. -/
def parityLang (x : ℕ) : Bool := decide (x % 2 = 1)

private lemma headD_encodeNat_eq_parity (x : ℕ) :
    (encodeNat x).headD false = parityLang x := by
  have hval := bitsToNat_encodeNat x
  cases h : encodeNat x with
  | nil =>
    rw [h] at hval
    simp only [bitsToNat] at hval
    subst hval
    rfl
  | cons b bs =>
    rw [h] at hval
    simp only [bitsToNat] at hval
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, List.headD_cons, parityLang] at hval ⊢
    · have : x % 2 = 0 := by omega
      simp [this]
    · have : x % 2 = 1 := by omega
      simp [this]

/-- Expressivity witness: the non-constant parity language lies in `InP`. -/
theorem inP_parityLang : InP parityLang := by
  rw [inP_iff_polyTime]
  exact polyTime_of_eq (polyTime_comp polyTime_headD polyTime_natToBits)
    (fun x => (headD_encodeNat_eq_parity x).symm)

/-- Expressivity witness: the non-constant parity language lies in `InAM` via a coin-using
protocol (`p = 1`, `parityLang 0 = false`, `parityLang 1 = true`), showing `InAM` is
non-vacuously inhabited by non-constant coin-using languages. -/
theorem inAM_parityLang : InAM parityLang := by
  let V : ℕ → Bool := fun N => parityLang (Nat.unpair N).1
  have hV : InP V := by
    rw [inP_iff_polyTime]
    have hP : PolyTime parityLang := (inP_iff_polyTime parityLang).mp inP_parityLang
    exact polyTime_comp hP (polyTime_comp polyTime_fst polyTime_natUnpair)
  refine ⟨Polynomial.C 1, V, hV, fun x => ?_⟩
  simp only [Polynomial.eval_C]
  constructor
  · intro hLx
    have hgc : goodCoins V x 1 = 2 ^ 1 :=
      (goodCoins_eq_two_pow_iff V x 1).mpr fun r _ => ⟨0, by decide, by
        simp only [V, Nat.unpair_pair, hLx]⟩
    omega
  · intro hLx
    have hgc : goodCoins V x 1 = 0 :=
      (goodCoins_eq_zero_iff V x 1).mpr fun r _ y _ => by
        simp only [V, Nat.unpair_pair, hLx]
    omega

/-- Concrete non-trivial `goodCoins` evaluation: when the verifier accepts iff Merlin's reply
`y` equals Arthur's coin `r`, every coin string `r < 2 ^ 3` has an accepting reply. -/
theorem goodCoins_echo_verifier_witness :
    goodCoins (fun N => decide ((Nat.unpair (Nat.unpair N).2).1 = (Nat.unpair (Nat.unpair N).2).2))
      5 3 = 8 := by
  have h : goodCoins (fun N =>
      decide ((Nat.unpair (Nat.unpair N).2).1 = (Nat.unpair (Nat.unpair N).2).2)) 5 3 = 2 ^ 3 :=
    (goodCoins_eq_two_pow_iff _ 5 3).mpr fun r hr => ⟨r, hr, by simp [Nat.unpair_pair]⟩
  simpa using h

/-- Concrete non-trivial `goodCoins` evaluation: when the verifier accepts iff Arthur's coin
`r` is even and Merlin replies `y = 0`, exactly `4` of the `8` three-bit coins are good. -/
theorem goodCoins_even_coin_witness :
    goodCoins (fun N => decide ((Nat.unpair (Nat.unpair N).2).1 % 2 = 0 ∧
      (Nat.unpair (Nat.unpair N).2).2 = 0)) 7 3 = 4 := by
  classical
  unfold goodCoins
  have hset : (Finset.range (2 ^ 3)).filter (fun r =>
      ∃ y ∈ Finset.range (2 ^ 3),
        decide ((Nat.unpair (Nat.unpair (Nat.pair 7 (Nat.pair r y))).2).1 % 2 = 0 ∧
          (Nat.unpair (Nat.unpair (Nat.pair 7 (Nat.pair r y))).2).2 = 0) = true) =
      {0, 2, 4, 6} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Nat.unpair_pair, decide_eq_true_eq,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hr, _, _, hmod, _⟩
      omega
    · intro hr
      refine ⟨by omega, 0, by omega, by omega, rfl⟩
  rw [hset]
  decide

end ComplexityTheory.AMPerfectCompleteness
