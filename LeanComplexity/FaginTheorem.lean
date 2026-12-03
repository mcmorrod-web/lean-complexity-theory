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

public import LeanComplexity.EhrenfeuchtFraisse
public import LeanComplexity.TM2Subroutine
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fagin's Theorem (`NP = ∃SO` and `coNP = ∀SO` over Finite Structures)

This file formalizes Fagin's Theorem characterizing the complexity class `NP` as existential
second-order logic (`∃SO`) over finite binary-string structures, together with its dual
characterization `coNP = ∀SO`, closure properties, and strict separation `FO ⊊ ∃SO = NP`
extending `LeanComplexity.EhrenfeuchtFraisse`.

## Main definitions and results

1. **Second-Order Logic over Relational Signatures**:
   - `extendSig`, `extendStruct`: Adding finitely many second-order relation symbols to a
     `RelSig` and interpreting them over a `RelStruct`.
   - `ESOSentence`, `ESOSentence.eval`, `USOSentence`, `USOSentence.eval`: Existential and
     universal second-order sentences and their Tarskian semantics.
   - `binStringSig`, `stringStruct`: The canonical relational signature `{<, Bit}` and finite
     structure on `Fin (x.length + 1)` representing any bitstring `x : List Bool` (including `[]`).
   - `FOClass`, `ESOClass`, `USOClass`: Descriptive complexity classes of decision problems.
2. **Closure Properties and `FO ⊊ ESO`**:
   - `fo_subset_eso`, `eso_closed_union`, `eso_closed_inter`.
   - `evenLen_mem_ESOClass`, `evenLen_not_mem_FOClass` (reducing directly to
     `even_not_fo_definable_linearOrder`), and `fo_ssubset_eso : FOClass ⊂ ESOClass`.
3. **Direction 1 (`eso_subset_NP : ESOClass ⊆ NP`)**:
   - Truth-table witness encoding for second-order relations of fixed arities.
   - Structured `FinTM2` bytecode compiler `FOProg` evaluating any fixed `FOFormula` on
     `(stringStruct x, interpOfWitness w)` in polynomial time.
4. **Direction 2 (`NP_subset_eso : NP ⊆ ESOClass`)**:
   - Micro-step decomposition of any `FinTM2` into atomic single-stack transitions.
   - First-order definable base-`(n + 1)` `d`-tuple arithmetic (`<`, `Succ`, `Add`, `Mul`,
     polynomial evaluation) and full computation-trace axiomatization in `∃SO`.
5. **Headline Theorems**:
   - `fagin_theorem : ComplexityTheory.NP = ESOClass`.
   - `fagin_coNP_theorem : ComplexityTheory.coNP = USOClass`.

*References:*
- Ronald Fagin. *Generalized first-order spectra and polynomial-time recognizable sets*.
  Complexity of Computation, SIAM–AMS Proceedings 7:43–73, 1974.
- Neil Immerman. *Descriptive Complexity*. Springer, 1999, Chapter 7.
- Leonid Libkin. *Elements of Finite Model Theory*. Springer, 2004, Chapter 7.
-/

@[expose] public section

open BitstringEncoding Computability StateTransition Turing

namespace ComplexityTheory

/-! ## Section 1: Second-Order Logic, Binary-String Structures, and FO Combinators -/

/-- Extend a relational signature `σ` with `arities.length` fresh relation symbols whose
arities are given by the entries of `arities`. -/
def extendSig (σ : RelSig) (arities : List ℕ) : RelSig where
  Rel := σ.Rel ⊕ Fin arities.length
  arity := Sum.elim σ.arity (fun i => arities[i])

/-- Extend a relational structure `A` over `σ` with interpretations for the fresh relation
symbols of `extendSig σ arities`. -/
def extendStruct {σ : RelSig} (A : RelStruct σ) {arities : List ℕ}
    (interp : ∀ i : Fin arities.length, (Fin arities[i] → A.Dom) → Prop) :
    RelStruct (extendSig σ arities) where
  Dom := A.Dom
  rel := fun r => match r with
    | .inl r₀ => A.rel r₀
    | .inr i => interp i

/-- An existential second-order (`∃SO`) sentence over signature `σ`: a list of relation arities
existentially quantified around a first-order sentence over the extended signature. -/
structure ESOSentence (σ : RelSig) where
  /-- The arities of the existentially quantified second-order relation symbols. -/
  arities : List ℕ
  /-- The first-order body sentence over the extended signature. -/
  body : FOFormula (extendSig σ arities) 0

/-- Tarskian evaluation of an `∃SO` sentence in a structure `A`. -/
def ESOSentence.eval {σ : RelSig} (ψ : ESOSentence σ) (A : RelStruct σ) : Prop :=
  ∃ interp : ∀ i : Fin ψ.arities.length, (Fin ψ.arities[i] → A.Dom) → Prop,
    ψ.body.eval (extendStruct A interp) Fin.elim0

/-- A universal second-order (`∀SO`) sentence over signature `σ`. -/
structure USOSentence (σ : RelSig) where
  /-- The arities of the universally quantified second-order relation symbols. -/
  arities : List ℕ
  /-- The first-order body sentence over the extended signature. -/
  body : FOFormula (extendSig σ arities) 0

/-- Tarskian evaluation of a `∀SO` sentence in a structure `A`. -/
def USOSentence.eval {σ : RelSig} (ψ : USOSentence σ) (A : RelStruct σ) : Prop :=
  ∀ interp : ∀ i : Fin ψ.arities.length, (Fin ψ.arities[i] → A.Dom) → Prop,
    ψ.body.eval (extendStruct A interp) Fin.elim0

/-- Negation duality: the negation of an `∃SO` sentence is a `∀SO` sentence. -/
theorem ESOSentence.not_eval_iff {σ : RelSig} (ψ : ESOSentence σ) (A : RelStruct σ) :
    ¬ ψ.eval A ↔ (USOSentence.mk ψ.arities ψ.body.not).eval A := by
  simp [ESOSentence.eval, USOSentence.eval]

/-- Negation duality: the negation of a `∀SO` sentence is an `∃SO` sentence. -/
theorem USOSentence.not_eval_iff {σ : RelSig} (ψ : USOSentence σ) (A : RelStruct σ) :
    ¬ ψ.eval A ↔ (ESOSentence.mk ψ.arities ψ.body.not).eval A := by
  classical
  simp [ESOSentence.eval, USOSentence.eval]

/-- Relation symbols for finite binary-string structures: strict linear order `<` and unary
bit predicate `Bit`. -/
inductive BinStringRel : Type
  | lt : BinStringRel
  | bit : BinStringRel
  deriving DecidableEq

/-- The relational signature `{<, Bit}` of finite binary strings. -/
def binStringSig : RelSig where
  Rel := BinStringRel
  arity
    | .lt => 2
    | .bit => 1

/-- The canonical finite relational structure representing a bitstring `x : List Bool`.
Its universe is `Fin (x.length + 1)` (always nonempty, with `x.length` as an end sentinel),
`<` is the standard linear order, and `Bit i` holds iff `i < x.length` and `x[i] = true`. -/
def stringStruct (x : List Bool) : RelStruct binStringSig where
  Dom := Fin (x.length + 1)
  rel := fun r v => match r with
    | .lt => (v ⟨0, by decide⟩).val < (v ⟨1, by decide⟩).val
    | .bit => if h : (v ⟨0, by decide⟩).val < x.length then x[(v ⟨0, by decide⟩).val] = true else False

/-- Decision problems definable by first-order sentences over `binStringSig`. -/
def FOClass : DecisionComplexityClass :=
  { L | ∃ φ : FOFormula binStringSig 0,
      ∀ x : List Bool, L x = true ↔ φ.eval (stringStruct x) Fin.elim0 }

/-- Decision problems definable by existential second-order sentences (`∃SO`). -/
def ESOClass : DecisionComplexityClass :=
  { L | ∃ ψ : ESOSentence binStringSig,
      ∀ x : List Bool, L x = true ↔ ψ.eval (stringStruct x) }

/-- Decision problems definable by universal second-order sentences (`∀SO`). -/
def USOClass : DecisionComplexityClass :=
  { L | ∃ ψ : USOSentence binStringSig,
      ∀ x : List Bool, L x = true ↔ ψ.eval (stringStruct x) }

/-! ### First-Order Formula Combinators -/

namespace FOFormula

variable {σ τ : RelSig}

/-- Logical biconditional `φ ↔ ψ`. -/
def iff {m : ℕ} (φ ψ : FOFormula σ m) : FOFormula σ m :=
  (φ.imp ψ).and (ψ.imp φ)

@[simp]
theorem eval_iff {m : ℕ} (φ ψ : FOFormula σ m) (A : RelStruct σ) (a : Fin m → A.Dom) :
    (φ.iff ψ).eval A a ↔ (φ.eval A a ↔ ψ.eval A a) := by
  simp [iff, eval, iff_iff_implies_and_implies]

/-- Disjunction of a list of formulas. -/
def disjList {m : ℕ} : List (FOFormula σ m) → FOFormula σ m
  | [] => .bot
  | φ :: l => φ.or (disjList l)

@[simp]
theorem eval_disjList {m : ℕ} (l : List (FOFormula σ m)) (A : RelStruct σ) (a : Fin m → A.Dom) :
    (disjList l).eval A a ↔ ∃ φ ∈ l, φ.eval A a := by
  induction l with
  | nil => simp [disjList, eval]
  | cons φ l ih => simp [disjList, ih]

/-- Conjunction over a finite family `Fin k → FOFormula σ m`. -/
def conjFin {k m : ℕ} (f : Fin k → FOFormula σ m) : FOFormula σ m :=
  conjList (List.ofFn f)

@[simp]
theorem eval_conjFin {k m : ℕ} (f : Fin k → FOFormula σ m) (A : RelStruct σ)
    (a : Fin m → A.Dom) :
    (conjFin f).eval A a ↔ ∀ i : Fin k, (f i).eval A a := by
  simp [conjFin]

/-- Disjunction over a finite family `Fin k → FOFormula σ m`. -/
def disjFin {k m : ℕ} (f : Fin k → FOFormula σ m) : FOFormula σ m :=
  disjList (List.ofFn f)

@[simp]
theorem eval_disjFin {k m : ℕ} (f : Fin k → FOFormula σ m) (A : RelStruct σ)
    (a : Fin m → A.Dom) :
    (disjFin f).eval A a ↔ ∃ i : Fin k, (f i).eval A a := by
  simp [disjFin]

/-- Rename / substitute free variables along `f : Fin m → Fin m'`. -/
def reindex : ∀ {m m' : ℕ}, (Fin m → Fin m') → FOFormula σ m → FOFormula σ m'
  | _, _, f, .eq i j => .eq (f i) (f j)
  | _, _, f, .rel r v => .rel r (f ∘ v)
  | _, _, _, .bot => .bot
  | _, _, f, .imp φ ψ => .imp (φ.reindex f) (ψ.reindex f)
  | _, m', f, .ex φ => .ex (φ.reindex (Fin.snoc (Fin.castSucc ∘ f) (Fin.last m')))

theorem eval_reindex : ∀ {m m' : ℕ} (f : Fin m → Fin m') (φ : FOFormula σ m)
    (A : RelStruct σ) (a : Fin m' → A.Dom),
    (φ.reindex f).eval A a ↔ φ.eval A (a ∘ f)
  | _, _, _, .eq _ _, _, _ => Iff.rfl
  | _, _, _, .rel _ _, _, _ => Iff.rfl
  | _, _, _, .bot, _, _ => Iff.rfl
  | _, _, f, .imp φ ψ, A, a => by
      simp only [reindex, eval, eval_reindex f φ A a, eval_reindex f ψ A a]
  | _, m', f, .ex φ, A, a => by
      simp only [reindex, eval]
      constructor
      · rintro ⟨x, hx⟩
        refine ⟨x, ?_⟩
        rw [eval_reindex] at hx
        have hcomp : Fin.snoc a x ∘ Fin.snoc (Fin.castSucc ∘ f) (Fin.last m') =
            Fin.snoc (a ∘ f) x := by
          funext i
          refine Fin.lastCases ?_ ?_ i
          · simp
          · intro j; simp
        rwa [hcomp] at hx
      · rintro ⟨x, hx⟩
        refine ⟨x, ?_⟩
        rw [eval_reindex]
        have hcomp : Fin.snoc a x ∘ Fin.snoc (Fin.castSucc ∘ f) (Fin.last m') =
            Fin.snoc (a ∘ f) x := by
          funext i
          refine Fin.lastCases ?_ ?_ i
          · simp
          · intro j; simp
        rwa [hcomp]

/-- Translate a formula along a signature morphism `g : σ.Rel → τ.Rel` preserving arities. -/
def liftSig (g : σ.Rel → τ.Rel) (hg : ∀ r, τ.arity (g r) = σ.arity r) :
    ∀ {m : ℕ}, FOFormula σ m → FOFormula τ m
  | _, .eq i j => .eq i j
  | _, .rel r v => .rel (g r) (v ∘ Fin.cast (hg r))
  | _, .bot => .bot
  | _, .imp φ ψ => .imp (φ.liftSig g hg) (ψ.liftSig g hg)
  | _, .ex φ => .ex (φ.liftSig g hg)

theorem eval_liftSig {Dom : Type} (g : σ.Rel → τ.Rel) (hg : ∀ r, τ.arity (g r) = σ.arity r)
    (relA : ∀ r : σ.Rel, (Fin (σ.arity r) → Dom) → Prop)
    (relB : ∀ r : τ.Rel, (Fin (τ.arity r) → Dom) → Prop)
    (hrel : ∀ (r : σ.Rel) (v : Fin (σ.arity r) → Dom),
      relB (g r) (v ∘ Fin.cast (hg r)) ↔ relA r v) :
    ∀ {m : ℕ} (φ : FOFormula σ m) (a : Fin m → Dom),
      (φ.liftSig g hg).eval ⟨Dom, relB⟩ a ↔ φ.eval ⟨Dom, relA⟩ a
  | _, .eq _ _, _ => Iff.rfl
  | _, .rel r v, a => hrel r (a ∘ v)
  | _, .bot, _ => Iff.rfl
  | _, .imp φ ψ, a => by
      simp only [liftSig, eval, eval_liftSig g hg relA relB hrel φ a,
        eval_liftSig g hg relA relB hrel ψ a]
  | _, .ex φ, a => by
      simp only [liftSig, eval]
      constructor
      · rintro ⟨x, hx⟩
        exact ⟨x, (eval_liftSig g hg relA relB hrel φ (Fin.snoc a x)).mp hx⟩
      · rintro ⟨x, hx⟩
        exact ⟨x, (eval_liftSig g hg relA relB hrel φ (Fin.snoc a x)).mpr hx⟩

/-- Block existential quantification over a `k`-tuple of fresh variables. -/
def exTuple : ∀ {m : ℕ} (k : ℕ), FOFormula σ (m + k) → FOFormula σ m
  | _, 0, φ => φ
  | _, k + 1, φ => exTuple k φ.ex

/-- Block universal quantification over a `k`-tuple of fresh variables. -/
def allTuple : ∀ {m : ℕ} (k : ℕ), FOFormula σ (m + k) → FOFormula σ m
  | _, 0, φ => φ
  | _, k + 1, φ => allTuple k φ.all

private lemma fin_snoc_append {α : Type*} {m k : ℕ} (a : Fin m → α) (b : Fin (k + 1) → α) :
    Fin.snoc (Fin.append a (Fin.init b)) (b (Fin.last k)) = Fin.append a b := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · rw [Fin.snoc_last]
    have hlast : (Fin.last (m + k) : Fin (m + (k + 1))) = Fin.natAdd m (Fin.last k) := by
      ext; simp
    change b (Fin.last k) = Fin.append a b (Fin.last (m + k))
    rw [hlast, Fin.append_right]
  · intro j
    rw [Fin.snoc_castSucc]
    refine Fin.addCases ?_ ?_ j
    · intro j₁
      rw [Fin.append_left]
      have hcast : (Fin.castAdd k j₁).castSucc = Fin.castAdd (k + 1) j₁ := by
        ext; simp
      rw [hcast, Fin.append_left]
    · intro j₂
      rw [Fin.append_right]
      have hcast : (Fin.natAdd m j₂).castSucc = Fin.natAdd m j₂.castSucc := by
        ext; simp
      rw [hcast, Fin.append_right]
      rfl

@[simp]
theorem eval_exTuple {m : ℕ} : ∀ (k : ℕ) (φ : FOFormula σ (m + k)) (A : RelStruct σ)
    (a : Fin m → A.Dom),
    (exTuple k φ).eval A a ↔ ∃ b : Fin k → A.Dom, φ.eval A (Fin.append a b)
  | 0, φ, A, a => by
      constructor
      · intro h
        refine ⟨Fin.elim0, ?_⟩
        have heq : Fin.append a (Fin.elim0 : Fin 0 → A.Dom) = a := by
          funext i; exact Fin.append_left a Fin.elim0 i
        rwa [heq]
      · rintro ⟨b, hb⟩
        have heq : Fin.append a b = a := by
          funext i; exact Fin.append_left a b i
        rwa [heq] at hb
  | k + 1, φ, A, a => by
      simp only [exTuple, eval_exTuple k φ.ex A a, eval]
      constructor
      · rintro ⟨b, x, hx⟩
        refine ⟨Fin.snoc b x, ?_⟩
        have h := fin_snoc_append a (Fin.snoc b x)
        simp only [Fin.init_snoc, Fin.snoc_last] at h
        rwa [← h]
      · rintro ⟨b, hb⟩
        refine ⟨Fin.init b, b (Fin.last k), ?_⟩
        rwa [fin_snoc_append]

@[simp]
theorem eval_allTuple {m : ℕ} : ∀ (k : ℕ) (φ : FOFormula σ (m + k)) (A : RelStruct σ)
    (a : Fin m → A.Dom),
    (allTuple k φ).eval A a ↔ ∀ b : Fin k → A.Dom, φ.eval A (Fin.append a b)
  | 0, φ, A, a => by
      constructor
      · intro h b
        have heq : Fin.append a b = a := by
          funext i; exact Fin.append_left a b i
        rwa [heq]
      · intro h
        have h0 := h Fin.elim0
        have heq : Fin.append a (Fin.elim0 : Fin 0 → A.Dom) = a := by
          funext i; exact Fin.append_left a Fin.elim0 i
        rwa [heq] at h0
  | k + 1, φ, A, a => by
      simp only [allTuple, eval_allTuple k φ.all A a, eval_all]
      constructor
      · intro h b
        have hb := h (Fin.init b) (b (Fin.last k))
        rwa [fin_snoc_append] at hb
      · intro h b x
        have hbx := h (Fin.snoc b x)
        have heq := fin_snoc_append a (Fin.snoc b x)
        simp only [Fin.init_snoc, Fin.snoc_last] at heq
        rwa [heq]

end FOFormula

/-! ### Closure Properties of `ESOClass` and Strict Separation `FO ⊊ ESO` -/

/-- Every first-order definable language is existential second-order definable (`FO ⊆ ∃SO`). -/
theorem fo_subset_eso : FOClass ⊆ ESOClass := by
  rintro L ⟨φ, hφ⟩
  refine ⟨⟨[], φ.liftSig (τ := extendSig binStringSig []) Sum.inl (fun _ => rfl)⟩, fun x => ?_⟩
  rw [hφ x]
  simp only [ESOSentence.eval]
  constructor
  · intro h
    let emptyI : ∀ i : Fin ([] : List ℕ).length,
        (Fin ([] : List ℕ)[i] → (stringStruct x).Dom) → Prop := fun i => Fin.elim0 i
    refine ⟨emptyI, ?_⟩
    exact (FOFormula.eval_liftSig (τ := extendSig binStringSig []) Sum.inl (fun _ => rfl)
      (stringStruct x).rel (extendStruct (stringStruct x) emptyI).rel
      (fun _ _ => Iff.rfl) φ Fin.elim0).mpr h
  · rintro ⟨interp, h⟩
    exact (FOFormula.eval_liftSig (τ := extendSig binStringSig []) Sum.inl (fun _ => rfl)
      (stringStruct x).rel (extendStruct (stringStruct x) interp).rel
      (fun _ _ => Iff.rfl) φ Fin.elim0).mp h

private def liftESOFirstMap {σ : RelSig} (a₁ a₂ : List ℕ) :
    (extendSig σ a₁).Rel → (extendSig σ (a₁ ++ a₂)).Rel
  | .inl r₀ => .inl r₀
  | .inr i => .inr ⟨i.val, by simp; omega⟩

private def liftESOSecondMap {σ : RelSig} (a₁ a₂ : List ℕ) :
    (extendSig σ a₂).Rel → (extendSig σ (a₁ ++ a₂)).Rel
  | .inl r₀ => .inl r₀
  | .inr i => .inr ⟨a₁.length + i.val, by simp⟩

private def liftESOFirst {σ : RelSig} {a₁ a₂ : List ℕ}
    (φ : FOFormula (extendSig σ a₁) 0) : FOFormula (extendSig σ (a₁ ++ a₂)) 0 :=
  φ.liftSig (liftESOFirstMap a₁ a₂)
    (fun r => match r with
      | .inl _ => rfl
      | .inr i => by
          simp only [extendSig, liftESOFirstMap, Sum.elim_inr, Fin.getElem_fin]
          exact List.getElem_append_left i.isLt)

private def liftESOSecond {σ : RelSig} {a₁ a₂ : List ℕ}
    (φ : FOFormula (extendSig σ a₂) 0) : FOFormula (extendSig σ (a₁ ++ a₂)) 0 :=
  φ.liftSig (liftESOSecondMap a₁ a₂)
    (fun r => match r with
      | .inl _ => rfl
      | .inr i => by
          simp only [extendSig, liftESOSecondMap, Sum.elim_inr, Fin.getElem_fin]
          have h1 : a₁.length ≤ a₁.length + i.val := Nat.le_add_right _ _
          rw [List.getElem_append_right h1]
          simp)

private def combineInterp {Dom : Type} {a₁ a₂ : List ℕ}
    (I₁ : ∀ i : Fin a₁.length, (Fin a₁[i] → Dom) → Prop)
    (I₂ : ∀ i : Fin a₂.length, (Fin a₂[i] → Dom) → Prop) :
    ∀ i : Fin (a₁ ++ a₂).length, (Fin (a₁ ++ a₂)[i] → Dom) → Prop :=
  fun i v =>
    if h : i.val < a₁.length then
      I₁ ⟨i.val, h⟩ (v ∘ Fin.cast (List.getElem_append_left h).symm)
    else
      have hge : a₁.length ≤ i.val := Nat.not_lt.mp h
      have hlt : i.val - a₁.length < a₂.length := by
        have := i.isLt
        simp only [List.length_append] at this
        omega
      I₂ ⟨i.val - a₁.length, hlt⟩ (v ∘ Fin.cast (List.getElem_append_right hge).symm)

private def splitInterpFirst {Dom : Type} {a₁ a₂ : List ℕ}
    (I : ∀ i : Fin (a₁ ++ a₂).length, (Fin (a₁ ++ a₂)[i] → Dom) → Prop) :
    ∀ i : Fin a₁.length, (Fin a₁[i] → Dom) → Prop :=
  fun i v =>
    I ⟨i.val, by simp; omega⟩ (v ∘ Fin.cast (List.getElem_append_left i.isLt))

private def splitInterpSecond {Dom : Type} {a₁ a₂ : List ℕ}
    (I : ∀ i : Fin (a₁ ++ a₂).length, (Fin (a₁ ++ a₂)[i] → Dom) → Prop) :
    ∀ i : Fin a₂.length, (Fin a₂[i] → Dom) → Prop :=
  fun i v =>
    I ⟨a₁.length + i.val, by simp⟩
      (v ∘ Fin.cast (by
        simp only [Fin.getElem_fin]
        have h1 : a₁.length ≤ a₁.length + i.val := Nat.le_add_right _ _
        rw [List.getElem_append_right h1]
        simp))

private lemma eval_liftESOFirst {σ : RelSig} {a₁ a₂ : List ℕ} (A : RelStruct σ)
    (φ : FOFormula (extendSig σ a₁) 0)
    (I : ∀ i : Fin (a₁ ++ a₂).length, (Fin (a₁ ++ a₂)[i] → A.Dom) → Prop) :
    (liftESOFirst (a₂ := a₂) φ).eval (extendStruct A I) Fin.elim0 ↔
      φ.eval (extendStruct A (splitInterpFirst I)) Fin.elim0 :=
  FOFormula.eval_liftSig _ _ (extendStruct A (splitInterpFirst I)).rel (extendStruct A I).rel
    (fun r v => by cases r <;> exact Iff.rfl) φ Fin.elim0

private lemma eval_liftESOSecond {σ : RelSig} {a₁ a₂ : List ℕ} (A : RelStruct σ)
    (φ : FOFormula (extendSig σ a₂) 0)
    (I : ∀ i : Fin (a₁ ++ a₂).length, (Fin (a₁ ++ a₂)[i] → A.Dom) → Prop) :
    (liftESOSecond (a₁ := a₁) φ).eval (extendStruct A I) Fin.elim0 ↔
      φ.eval (extendStruct A (splitInterpSecond I)) Fin.elim0 :=
  FOFormula.eval_liftSig _ _ (extendStruct A (splitInterpSecond I)).rel (extendStruct A I).rel
    (fun r v => by cases r <;> exact Iff.rfl) φ Fin.elim0

private lemma splitInterpFirst_combineInterp {Dom : Type} {a₁ a₂ : List ℕ}
    (I₁ : ∀ i : Fin a₁.length, (Fin a₁[i] → Dom) → Prop)
    (I₂ : ∀ i : Fin a₂.length, (Fin a₂[i] → Dom) → Prop) :
    splitInterpFirst (combineInterp I₁ I₂) = I₁ := by
  funext i v
  simp only [splitInterpFirst, combineInterp, i.isLt, ↓reduceDIte]
  rfl

private lemma splitInterpSecond_combineInterp {Dom : Type} {a₁ a₂ : List ℕ}
    (I₁ : ∀ i : Fin a₁.length, (Fin a₁[i] → Dom) → Prop)
    (I₂ : ∀ i : Fin a₂.length, (Fin a₂[i] → Dom) → Prop) :
    splitInterpSecond (combineInterp I₁ I₂) = I₂ := by
  funext i v
  have hnot : ¬ (a₁.length + i.val < a₁.length) := by omega
  simp only [splitInterpSecond, combineInterp, hnot, ↓reduceDIte]
  have hfin : (⟨a₁.length + i.val - a₁.length, by omega⟩ : Fin a₂.length) = i :=
    Fin.ext (Nat.add_sub_cancel_left a₁.length i.val)
  have hcast : ∀ (j : Fin a₂.length) (hj : j = i) (h1 : a₂[j] = (a₁ ++ a₂)[a₁.length + i.val]'(by simp))
      (h2 : (a₁ ++ a₂)[a₁.length + i.val]'(by simp) = a₂[i]),
      I₂ j ((v ∘ Fin.cast h2) ∘ Fin.cast h1) = I₂ i v := by
    rintro j rfl h1 h2
    rfl
  exact hcast _ hfin _ _

/-- `ESOClass` is closed under union (pointwise Boolean `||`). -/
theorem eso_closed_union {L₁ L₂ : DecisionProblem}
    (h₁ : L₁ ∈ ESOClass) (h₂ : L₂ ∈ ESOClass) :
    (fun x => L₁ x || L₂ x) ∈ ESOClass := by
  rcases h₁ with ⟨ψ₁, hψ₁⟩
  rcases h₂ with ⟨ψ₂, hψ₂⟩
  refine ⟨⟨ψ₁.arities ++ ψ₂.arities,
    (liftESOFirst ψ₁.body).or (liftESOSecond ψ₂.body)⟩, fun x => ?_⟩
  simp only [Bool.or_eq_true, hψ₁ x, hψ₂ x, ESOSentence.eval, FOFormula.eval_or,
    eval_liftESOFirst, eval_liftESOSecond]
  constructor
  · rintro (⟨I₁, hI₁⟩ | ⟨I₂, hI₂⟩)
    · refine ⟨combineInterp I₁ (fun _ _ => False), Or.inl ?_⟩
      rwa [splitInterpFirst_combineInterp]
    · refine ⟨combineInterp (fun _ _ => False) I₂, Or.inr ?_⟩
      rwa [splitInterpSecond_combineInterp]
  · rintro ⟨I, hI | hI⟩
    · exact Or.inl ⟨splitInterpFirst I, hI⟩
    · exact Or.inr ⟨splitInterpSecond I, hI⟩

/-- `ESOClass` is closed under intersection (pointwise Boolean `&&`). -/
theorem eso_closed_inter {L₁ L₂ : DecisionProblem}
    (h₁ : L₁ ∈ ESOClass) (h₂ : L₂ ∈ ESOClass) :
    (fun x => L₁ x && L₂ x) ∈ ESOClass := by
  rcases h₁ with ⟨ψ₁, hψ₁⟩
  rcases h₂ with ⟨ψ₂, hψ₂⟩
  refine ⟨⟨ψ₁.arities ++ ψ₂.arities,
    (liftESOFirst ψ₁.body).and (liftESOSecond ψ₂.body)⟩, fun x => ?_⟩
  simp only [Bool.and_eq_true, hψ₁ x, hψ₂ x, ESOSentence.eval, FOFormula.eval_and,
    eval_liftESOFirst, eval_liftESOSecond]
  constructor
  · rintro ⟨⟨I₁, hI₁⟩, ⟨I₂, hI₂⟩⟩
    refine ⟨combineInterp I₁ I₂, ?_, ?_⟩
    · rwa [splitInterpFirst_combineInterp]
    · rwa [splitInterpSecond_combineInterp]
  · rintro ⟨I, hI₁, hI₂⟩
    exact ⟨⟨splitInterpFirst I, hI₁⟩, ⟨splitInterpSecond I, hI₂⟩⟩

/-! ### `EVEN ∈ ESOClass \ FOClass` via `even_not_fo_definable_linearOrder` -/

/-- The language of bitstrings of even length. -/
def evenLen : DecisionProblem :=
  fun x => decide (Even x.length)

/-- Helper: atomic `<` in `binStringSig` lifted into any extended signature. -/
def foLtAtom {arities : List ℕ} {m : ℕ} (i j : Fin m) :
    FOFormula (extendSig binStringSig arities) m :=
  .rel (.inl .lt) (fun k => if k.val = 0 then i else j)

/-- Helper: atomic `Bit` in `binStringSig` lifted into any extended signature. -/
def foBitAtom {arities : List ℕ} {m : ℕ} (i : Fin m) :
    FOFormula (extendSig binStringSig arities) m :=
  .rel (.inl .bit) (fun _ => i)

/-- First-order formula asserting `i` is the minimum element (`0`) of the linear order. -/
def foMin {arities : List ℕ} {m : ℕ} (i : Fin m) :
    FOFormula (extendSig binStringSig arities) m :=
  FOFormula.all (foLtAtom (Fin.last m) (Fin.castSucc i)).not

/-- First-order formula asserting `i` is the maximum element (`n`) of the linear order. -/
def foMax {arities : List ℕ} {m : ℕ} (i : Fin m) :
    FOFormula (extendSig binStringSig arities) m :=
  FOFormula.all (foLtAtom (Fin.castSucc i) (Fin.last m)).not

/-- First-order formula asserting `j` is the immediate successor of `i` (`j = i + 1`). -/
def foSucc {arities : List ℕ} {m : ℕ} (i j : Fin m) :
    FOFormula (extendSig binStringSig arities) m :=
  (foLtAtom i j).and
    (FOFormula.all ((foLtAtom (Fin.castSucc i) (Fin.last m)).and
      (foLtAtom (Fin.last m) (Fin.castSucc j))).not)

@[simp]
lemma eval_foLtAtom {arities : List ℕ} {m : ℕ} (x : List Bool)
    (I : ∀ i : Fin arities.length, (Fin arities[i] → (stringStruct x).Dom) → Prop)
    (a : Fin m → (extendStruct (stringStruct x) I).Dom) (i j : Fin m) :
    (foLtAtom (arities := arities) i j).eval (extendStruct (stringStruct x) I) a ↔
      (a i).val < (a j).val := Iff.rfl

@[simp]
lemma eval_foBitAtom {arities : List ℕ} {m : ℕ} (x : List Bool)
    (I : ∀ i : Fin arities.length, (Fin arities[i] → (stringStruct x).Dom) → Prop)
    (a : Fin m → (extendStruct (stringStruct x) I).Dom) (i : Fin m) :
    (foBitAtom (arities := arities) i).eval (extendStruct (stringStruct x) I) a ↔
      (if h : (a i).val < x.length then x[(a i).val] = true else False) := Iff.rfl

@[simp]
lemma eval_foMin {arities : List ℕ} {m : ℕ} (x : List Bool)
    (I : ∀ i : Fin arities.length, (Fin arities[i] → (stringStruct x).Dom) → Prop)
    (a : Fin m → (extendStruct (stringStruct x) I).Dom) (i : Fin m) :
    (foMin (arities := arities) i).eval (extendStruct (stringStruct x) I) a ↔
      (a i).val = 0 := by
  simp only [foMin, FOFormula.eval_all, FOFormula.eval_not, eval_foLtAtom,
    Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · intro h
    by_contra hne
    exact h ⟨0, Nat.succ_pos _⟩ (Nat.pos_of_ne_zero hne)
  · intro h y hy
    omega

@[simp]
lemma eval_foMax {arities : List ℕ} {m : ℕ} (x : List Bool)
    (I : ∀ i : Fin arities.length, (Fin arities[i] → (stringStruct x).Dom) → Prop)
    (a : Fin m → (extendStruct (stringStruct x) I).Dom) (i : Fin m) :
    (foMax (arities := arities) i).eval (extendStruct (stringStruct x) I) a ↔
      (a i).val = x.length := by
  simp only [foMax, FOFormula.eval_all, FOFormula.eval_not, eval_foLtAtom,
    Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · intro h
    have hlt := (a i).isLt
    by_contra hne
    exact h ⟨x.length, Nat.lt_succ_self _⟩ (show (a i).val < x.length by omega)
  · intro h y hy
    have := y.isLt
    omega

@[simp]
lemma eval_foSucc {arities : List ℕ} {m : ℕ} (x : List Bool)
    (I : ∀ i : Fin arities.length, (Fin arities[i] → (stringStruct x).Dom) → Prop)
    (a : Fin m → (extendStruct (stringStruct x) I).Dom) (i j : Fin m) :
    (foSucc (arities := arities) i j).eval (extendStruct (stringStruct x) I) a ↔
      (a j).val = (a i).val + 1 := by
  simp only [foSucc, FOFormula.eval_and, FOFormula.eval_all, FOFormula.eval_not, eval_foLtAtom,
    Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨hlt, hno⟩
    by_contra hne
    have hlt2 : (a i).val + 1 < (a j).val := by omega
    have hmem : (a i).val + 1 < x.length + 1 := lt_trans hlt2 (a j).isLt
    exact hno ⟨(a i).val + 1, hmem⟩ ⟨show (a i).val < (a i).val + 1 by omega, hlt2⟩
  · intro h
    refine ⟨by omega, fun z ⟨hz1, hz2⟩ => by omega⟩

/-- `EVEN` (bitstrings of even length) is definable in existential second-order logic:
existentially guess a unary predicate `P` that holds at `0`, alternates at every successor,
and holds at `max = x.length`. -/
theorem evenLen_mem_ESOClass : evenLen ∈ ESOClass := by
  let P : ∀ {m : ℕ}, Fin m → FOFormula (extendSig binStringSig [1]) m :=
    fun i => .rel (.inr ⟨0, by simp⟩) (fun _ => i)
  let ax0 : FOFormula (extendSig binStringSig [1]) 0 :=
    FOFormula.all ((foMin (0 : Fin 1)).imp (P 0))
  let axStep : FOFormula (extendSig binStringSig [1]) 0 :=
    FOFormula.all (FOFormula.all
      ((foSucc (0 : Fin 2) (1 : Fin 2)).imp ((P (1 : Fin 2)).iff (P (0 : Fin 2)).not)))
  let axMax : FOFormula (extendSig binStringSig [1]) 0 :=
    FOFormula.all ((foMax (0 : Fin 1)).imp (P 0))
  refine ⟨⟨[1], (ax0.and axStep).and axMax⟩, fun x => ?_⟩
  simp only [evenLen, decide_eq_true_eq, ESOSentence.eval, FOFormula.eval_and]
  constructor
  · intro heven
    let I : ∀ i : Fin ([1] : List ℕ).length,
        (Fin ([1] : List ℕ)[i] → (stringStruct x).Dom) → Prop :=
      fun i v => Even (v ⟨0, by fin_cases i; decide⟩).val
    refine ⟨I, ⟨?_, ?_⟩, ?_⟩
    · simp only [ax0, P, FOFormula.eval_all, FOFormula.eval, eval_foMin]
      intro u hu
      change u.val = 0 at hu
      change Even u.val
      rw [hu]
      exact ⟨0, rfl⟩
    · simp only [axStep, P, FOFormula.eval_all, FOFormula.eval, FOFormula.eval_iff,
        FOFormula.eval_not, eval_foSucc]
      intro u v huv
      change v.val = u.val + 1 at huv
      change Even v.val ↔ ¬ Even u.val
      rw [huv, Nat.even_add_one]
    · simp only [axMax, P, FOFormula.eval_all, FOFormula.eval, eval_foMax]
      intro u hu
      change u.val = x.length at hu
      change Even u.val
      rw [hu]
      exact heven
  · rintro ⟨I, ⟨h0, hstep⟩, hmax⟩
    have hP0 : I ⟨0, by simp⟩ (fun _ => ⟨0, Nat.succ_pos _⟩) := by
      simp only [ax0, P, FOFormula.eval_all, FOFormula.eval, eval_foMin] at h0
      exact h0 ⟨0, Nat.succ_pos _⟩ rfl
    have hPstep : ∀ k (hk : k + 1 < x.length + 1),
        I ⟨0, by simp⟩ (fun _ => ⟨k + 1, hk⟩) ↔ ¬ I ⟨0, by simp⟩ (fun _ => ⟨k, by omega⟩) := by
      intro k hk
      simp only [axStep, P, FOFormula.eval_all, FOFormula.eval, FOFormula.eval_iff,
        FOFormula.eval_not, eval_foSucc] at hstep
      exact hstep ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl
    have hInd : ∀ k (hk : k < x.length + 1),
        I ⟨0, by simp⟩ (fun _ => ⟨k, hk⟩) ↔ Even k := by
      intro k
      induction k with
      | zero =>
          intro hk
          exact ⟨fun _ => ⟨0, rfl⟩, fun _ => hP0⟩
      | succ k ih =>
          intro hk
          rw [hPstep k hk, ih (by omega), Nat.even_add_one]
    simp only [axMax, P, FOFormula.eval_all, FOFormula.eval, eval_foMax] at hmax
    have htop := hmax ⟨x.length, Nat.lt_succ_self _⟩ rfl
    exact (hInd x.length (Nat.lt_succ_self _)).mp htop

/-- Project a `binStringSig` formula onto `linOrderSig` by setting `Bit` identically to `⊥`
(exact on all-zero bitstrings `List.replicate n false`). -/
private def binToLinOrder : ∀ {m : ℕ}, FOFormula binStringSig m → FOFormula linOrderSig m
  | _, .eq i j => .eq i j
  | _, .rel .lt v => .rel () v
  | _, .rel .bit _ => .bot
  | _, .bot => .bot
  | _, .imp φ ψ => .imp (binToLinOrder φ) (binToLinOrder ψ)
  | _, .ex φ => .ex (binToLinOrder φ)

private def castRep (n : ℕ) (i : (finLinearOrder (n + 1)).Dom) :
    (stringStruct (List.replicate n false)).Dom :=
  ⟨i.val, by rw [List.length_replicate]; exact i.isLt⟩

private def uncastRep (n : ℕ) (i : (stringStruct (List.replicate n false)).Dom) :
    (finLinearOrder (n + 1)).Dom :=
  ⟨i.val, by simpa [List.length_replicate] using i.isLt⟩

private lemma eval_binToLinOrder (n : ℕ) :
    ∀ {m : ℕ} (φ : FOFormula binStringSig m) (a : Fin m → (finLinearOrder (n + 1)).Dom),
      (binToLinOrder φ).eval (finLinearOrder (n + 1)) a ↔
        φ.eval (stringStruct (List.replicate n false)) (castRep n ∘ a)
  | _, .eq i j, a => by
      simp only [binToLinOrder, FOFormula.eval]
      exact ⟨fun h => congrArg (castRep n) h, fun h => by
        apply Fin.ext
        exact congrArg (fun z : (stringStruct (List.replicate n false)).Dom => z.val) h⟩
  | _, .rel .lt v, a => Iff.rfl
  | _, .rel .bit v, a => by
      simp only [binToLinOrder, FOFormula.eval, stringStruct, Function.comp_apply,
        List.length_replicate]
      split_ifs with h
      · simp [List.getElem_replicate]
      · exact Iff.rfl
  | _, .bot, _ => Iff.rfl
  | _, .imp φ ψ, a => by
      simp only [binToLinOrder, FOFormula.eval, eval_binToLinOrder n φ a,
        eval_binToLinOrder n ψ a]
  | _, .ex φ, a => by
      simp only [binToLinOrder, FOFormula.eval]
      constructor
      · rintro ⟨x, hx⟩
        refine ⟨castRep n x, ?_⟩
        have hcomp : Fin.snoc (castRep n ∘ a) (castRep n x) = castRep n ∘ Fin.snoc a x := by
          funext i
          refine Fin.lastCases ?_ ?_ i
          · rw [Fin.snoc_last, Function.comp_apply, Fin.snoc_last]
          · intro j
            rw [Fin.snoc_castSucc, Function.comp_apply, Function.comp_apply, Fin.snoc_castSucc]
        rw [hcomp]
        exact (eval_binToLinOrder n φ (Fin.snoc a x)).mp hx
      · rintro ⟨x, hx⟩
        refine ⟨uncastRep n x, ?_⟩
        have hcomp : Fin.snoc (castRep n ∘ a) x = castRep n ∘ Fin.snoc a (uncastRep n x) := by
          funext i
          refine Fin.lastCases ?_ ?_ i
          · rw [Fin.snoc_last, Function.comp_apply, Fin.snoc_last]
            exact Fin.ext rfl
          · intro j
            rw [Fin.snoc_castSucc, Function.comp_apply, Function.comp_apply, Fin.snoc_castSucc]
        rw [hcomp] at hx
        exact (eval_binToLinOrder n φ (Fin.snoc a (uncastRep n x))).mpr hx

/-- `EVEN` is NOT first-order definable over `binStringSig`, proved by direct reduction to
`even_not_fo_definable_linearOrder` from `LeanComplexity.EhrenfeuchtFraisse`. -/
theorem evenLen_not_mem_FOClass : evenLen ∉ FOClass := by
  rintro ⟨φ, hφ⟩
  apply even_not_fo_definable_linearOrder
  let nonempty : FOFormula linOrderSig 0 := FOFormula.ex .top
  refine ⟨nonempty.not.or (binToLinOrder φ).not, fun n => ?_⟩
  cases n with
  | zero =>
      simp only [nonempty, FOFormula.eval_or, FOFormula.eval_not, FOFormula.eval,
        FOFormula.eval_top]
      exact ⟨fun _ => ⟨0, rfl⟩, fun _ => Or.inl (fun ⟨x, _⟩ => Fin.elim0 x)⟩
  | succ m =>
      simp only [nonempty, FOFormula.eval_or, FOFormula.eval_not, FOFormula.eval,
        FOFormula.eval_top]
      have hne : ∃ _ : (finLinearOrder (m + 1)).Dom, True := ⟨⟨0, Nat.succ_pos _⟩, trivial⟩
      have hrep := hφ (List.replicate m false)
      simp only [evenLen, List.length_replicate, decide_eq_true_eq] at hrep
      have heq0 : castRep m ∘ (Fin.elim0 : Fin 0 → (finLinearOrder (m + 1)).Dom) = Fin.elim0 := by
        funext i; exact Fin.elim0 i
      have hbtl := eval_binToLinOrder m φ Fin.elim0
      rw [heq0] at hbtl
      rw [hbtl, ← hrep, Nat.even_add_one]
      tauto

/-- **Strict Separation `FO ⊊ ESO`**: First-order logic is strictly contained in existential
second-order logic over finite binary-string structures. -/
theorem fo_ssubset_eso : FOClass ⊂ ESOClass :=
  Set.ssubset_iff_subset_ne.mpr ⟨fo_subset_eso, fun h =>
    evenLen_not_mem_FOClass (h ▸ evenLen_mem_ESOClass)⟩

/-! ## Section 2: Base-`(n + 1)` Tuple Indexing and Witness Truth Tables -/

/-- Big-endian base-`(n + 1)` numerical value of a tuple `v : Fin a → Fin (n + 1)`.
Computed by Horner's rule from `v 0` (most significant) down to `v (a - 1)`. -/
def tupleIdx (n : ℕ) : ∀ {a : ℕ}, (Fin a → Fin (n + 1)) → ℕ
  | 0, _ => 0
  | a + 1, v => tupleIdx n (Fin.init v) * (n + 1) + (v (Fin.last a)).val

lemma tupleIdx_lt (n : ℕ) : ∀ {a : ℕ} (v : Fin a → Fin (n + 1)),
    tupleIdx n v < (n + 1) ^ a
  | 0, _ => by simp [tupleIdx]
  | a + 1, v => by
      simp only [tupleIdx, pow_succ]
      have h1 := tupleIdx_lt n (Fin.init v)
      have h2 := (v (Fin.last a)).isLt
      calc tupleIdx n (Fin.init v) * (n + 1) + (v (Fin.last a)).val
          < tupleIdx n (Fin.init v) * (n + 1) + (n + 1) := Nat.add_lt_add_left h2 _
        _ = (tupleIdx n (Fin.init v) + 1) * (n + 1) := by ring
        _ ≤ (n + 1) ^ a * (n + 1) := Nat.mul_le_mul_right _ h1

/-- Inverse of `tupleIdx n`: decode a natural number `k` into its big-endian base-`(n + 1)`
`a`-tuple. -/
def tupleOfIdx (n : ℕ) : ∀ (a : ℕ), ℕ → (Fin a → Fin (n + 1))
  | 0, _ => Fin.elim0
  | a + 1, k => Fin.snoc (tupleOfIdx n a (k / (n + 1))) ⟨k % (n + 1), Nat.mod_lt k (Nat.succ_pos n)⟩

lemma tupleIdx_tupleOfIdx (n : ℕ) : ∀ (a k : ℕ), k < (n + 1) ^ a →
    tupleIdx n (tupleOfIdx n a k) = k
  | 0, k, hk => by
      simp only [pow_zero] at hk
      simp only [tupleIdx]
      omega
  | a + 1, k, hk => by
      simp only [tupleOfIdx, tupleIdx, Fin.init_snoc, Fin.snoc_last]
      have hdiv : k / (n + 1) < (n + 1) ^ a := by
        rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos n)]
        simpa [pow_succ] using hk
      rw [tupleIdx_tupleOfIdx n a (k / (n + 1)) hdiv]
      rw [Nat.mul_comm, Nat.div_add_mod]

lemma tupleOfIdx_tupleIdx (n : ℕ) : ∀ {a : ℕ} (v : Fin a → Fin (n + 1)),
    tupleOfIdx n a (tupleIdx n v) = v
  | 0, v => by funext i; exact Fin.elim0 i
  | a + 1, v => by
      simp only [tupleOfIdx, tupleIdx]
      have hpos : 0 < n + 1 := Nat.succ_pos n
      have hlt : (v (Fin.last a)).val < n + 1 := (v (Fin.last a)).isLt
      have hdiv : (tupleIdx n (Fin.init v) * (n + 1) + (v (Fin.last a)).val) / (n + 1) =
          tupleIdx n (Fin.init v) := by
        rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, Nat.add_zero]
      have hmod : (tupleIdx n (Fin.init v) * (n + 1) + (v (Fin.last a)).val) % (n + 1) =
          (v (Fin.last a)).val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rw [hdiv, tupleOfIdx_tupleIdx n (Fin.init v)]
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp only [Fin.snoc_last]
        ext; exact hmod
      · intro j
        simp [Fin.init]

lemma tupleIdx_injective (n a : ℕ) : Function.Injective (tupleIdx n (a := a)) := by
  intro u v huv
  have := congrArg (tupleOfIdx n a) huv
  rwa [tupleOfIdx_tupleIdx, tupleOfIdx_tupleIdx] at this

lemma tupleIdx_snoc (n : ℕ) {a : ℕ} (v : Fin a → Fin (n + 1)) (x : Fin (n + 1)) :
    tupleIdx n (Fin.snoc v x) = tupleIdx n v * (n + 1) + x.val := by
  simp [tupleIdx]

lemma tupleIdx_lt_iff_lex (n : ℕ) : ∀ {a : ℕ} (u v : Fin a → Fin (n + 1)),
    tupleIdx n u < tupleIdx n v ↔
      ∃ i : Fin a, (∀ j : Fin a, j.val < i.val → u j = v j) ∧ (u i).val < (v i).val
  | 0, u, v => by simp [tupleIdx]
  | a + 1, u, v => by
      simp only [tupleIdx]
      have hu := (u (Fin.last a)).isLt
      have hv := (v (Fin.last a)).isLt
      constructor
      · intro hlt
        by_cases heq : tupleIdx n (Fin.init u) = tupleIdx n (Fin.init v)
        · have hinit : Fin.init u = Fin.init v := tupleIdx_injective n a heq
          refine ⟨Fin.last a, fun j hj => ?_, ?_⟩
          · have hjlt : j.val < a := hj
            have := congrFun hinit ⟨j.val, hjlt⟩
            simpa [Fin.init] using this
          · rw [heq] at hlt
            omega
        · have hlt_init : tupleIdx n (Fin.init u) < tupleIdx n (Fin.init v) := by
            by_contra hge
            have hgt : tupleIdx n (Fin.init v) < tupleIdx n (Fin.init u) := by omega
            have hmul : (tupleIdx n (Fin.init v) + 1) * (n + 1) ≤
                tupleIdx n (Fin.init u) * (n + 1) := Nat.mul_le_mul_right _ hgt
            nlinarith
          rcases (tupleIdx_lt_iff_lex n (Fin.init u) (Fin.init v)).mp hlt_init with ⟨i, hpre, hi⟩
          refine ⟨Fin.castSucc i, fun j hj => ?_, hi⟩
          have hjlt : j.val < a := lt_trans hj i.isLt
          exact hpre ⟨j.val, hjlt⟩ hj
      · rintro ⟨i, hpre, hi⟩
        refine Fin.lastCases ?_ ?_ i hpre hi
        · intro hpre' hi'
          have hinit : Fin.init u = Fin.init v := by
            funext j
            exact hpre' (Fin.castSucc j) j.isLt
          rw [hinit]
          omega
        · intro i' hpre' hi'
          have hlt_init : tupleIdx n (Fin.init u) < tupleIdx n (Fin.init v) :=
            (tupleIdx_lt_iff_lex n (Fin.init u) (Fin.init v)).mpr
              ⟨i', fun j hj => hpre' (Fin.castSucc j) hj, hi'⟩
          have hmul : (tupleIdx n (Fin.init u) + 1) * (n + 1) ≤
              tupleIdx n (Fin.init v) * (n + 1) := Nat.mul_le_mul_right _ hlt_init
          nlinarith

/-- Starting bit offset in a flat witness string for the `r`-th second-order relation. -/
def relOffset (arities : List ℕ) (n : ℕ) (r : Fin arities.length) : ℕ :=
  ((arities.take r.val).map (fun a => (n + 1) ^ a)).sum

/-- Total number of bits required to store truth tables for all relations in `arities`. -/
def totalTableSize (arities : List ℕ) (n : ℕ) : ℕ :=
  (arities.map (fun a => (n + 1) ^ a)).sum

private lemma list_split_at {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) :
    l = l.take i ++ l[i] :: l.drop (i + 1) := by
  conv_lhs => rw [← List.take_append_drop i l]
  rw [List.drop_eq_getElem_cons hi]

lemma relOffset_add_lt_totalTableSize (arities : List ℕ) (n : ℕ) (r : Fin arities.length)
    (v : Fin arities[r] → Fin (n + 1)) :
    relOffset arities n r + tupleIdx n v < totalTableSize arities n := by
  unfold relOffset totalTableSize
  conv_rhs => rw [list_split_at arities r.isLt]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  have hlt : tupleIdx n v < (n + 1) ^ arities[r.val] := tupleIdx_lt n v
  omega

lemma relOffset_add_injective (arities : List ℕ) (n : ℕ)
    {r₁ r₂ : Fin arities.length}
    {v₁ : Fin arities[r₁] → Fin (n + 1)} {v₂ : Fin arities[r₂] → Fin (n + 1)}
    (h : relOffset arities n r₁ + tupleIdx n v₁ = relOffset arities n r₂ + tupleIdx n v₂) :
    r₁ = r₂ := by
  by_contra hne
  wlog hlt : r₁.val < r₂.val generalizing r₁ r₂ v₁ v₂
  · exact this h.symm (Ne.symm hne) (by omega)
  have htake : arities.take r₂.val =
      arities.take r₁.val ++ arities[r₁.val] ::
        (arities.drop (r₁.val + 1)).take (r₂.val - r₁.val - 1) := by
    have hsplit := congrArg (List.take r₂.val) (list_split_at arities r₁.isLt)
    rw [List.take_append] at hsplit
    have hlen : (arities.take r₁.val).length = r₁.val := List.length_take_of_le (le_of_lt r₁.isLt)
    have htake1 : (arities.take r₁.val).take r₂.val = arities.take r₁.val :=
      List.take_of_length_le (by omega)
    rw [htake1, hlen] at hsplit
    have hsub : r₂.val - r₁.val = (r₂.val - r₁.val - 1) + 1 := by omega
    rw [hsub, List.take_succ_cons] at hsplit
    exact hsplit
  unfold relOffset at h
  rw [htake] at h
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at h
  have hv₁ : tupleIdx n v₁ < (n + 1) ^ arities[r₁.val] := tupleIdx_lt n v₁
  omega

/-- Decode a flat witness bitstring `w` into an interpretation of `arities` over `Fin (n + 1)`. -/
def interpOfWitness (arities : List ℕ) (n : ℕ) (w : List Bool) :
    ∀ r : Fin arities.length, (Fin arities[r] → Fin (n + 1)) → Prop :=
  fun r v => w[relOffset arities n r + tupleIdx n v]? = some true

/-- Encode an interpretation `I` of `arities` over `Fin (n + 1)` as a flat truth-table bitstring
of exact length `totalTableSize arities n`. -/
noncomputable def witnessOfInterp (arities : List ℕ) (n : ℕ)
    (I : ∀ r : Fin arities.length, (Fin arities[r] → Fin (n + 1)) → Prop) : List Bool :=
  letI := Classical.propDecidable
  (List.finRange arities.length).flatMap fun r =>
    List.ofFn fun k : Fin ((n + 1) ^ arities[r]) =>
      decide (I r (tupleOfIdx n arities[r] k.val))

private lemma witnessOfInterp_length_aux (arities : List ℕ) (n : ℕ)
    (I : ∀ r : Fin arities.length, (Fin arities[r] → Fin (n + 1)) → Prop) :
    ∀ (l : List (Fin arities.length)),
      (l.flatMap fun r =>
        letI := Classical.propDecidable
        List.ofFn fun k : Fin ((n + 1) ^ arities[r]) =>
          decide (I r (tupleOfIdx n arities[r] k.val))).length =
      (l.map fun r => (n + 1) ^ arities[r]).sum
  | [] => rfl
  | r :: l => by
      simp only [List.flatMap_cons, List.length_append, List.length_ofFn, List.map_cons,
        List.sum_cons, witnessOfInterp_length_aux arities n I l]

lemma length_witnessOfInterp (arities : List ℕ) (n : ℕ)
    (I : ∀ r : Fin arities.length, (Fin arities[r] → Fin (n + 1)) → Prop) :
    (witnessOfInterp arities n I).length = totalTableSize arities n := by
  unfold witnessOfInterp totalTableSize
  rw [witnessOfInterp_length_aux]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    simp

lemma interpOfWitness_witnessOfInterp (arities : List ℕ) (n : ℕ)
    (I : ∀ r : Fin arities.length, (Fin arities[r] → Fin (n + 1)) → Prop) :
    interpOfWitness arities n (witnessOfInterp arities n I) = I := by
  classical
  funext r v
  apply propext
  unfold interpOfWitness witnessOfInterp
  let f : Fin arities.length → List Bool := fun r' =>
    List.ofFn fun k : Fin ((n + 1) ^ arities[r']) =>
      decide (I r' (tupleOfIdx n arities[r'] k.val))
  have hsplit : List.finRange arities.length =
      (List.finRange arities.length).take r.val ++
      r :: (List.finRange arities.length).drop (r.val + 1) := by
    have hlt : r.val < (List.finRange arities.length).length := by simp
    have h := list_split_at (List.finRange arities.length) hlt
    simpa using h
  have hflat : (List.finRange arities.length).flatMap f =
      ((List.finRange arities.length).take r.val).flatMap f ++
      f r ++ ((List.finRange arities.length).drop (r.val + 1)).flatMap f := by
    conv_lhs => rw [hsplit]
    simp [List.flatMap_append, List.flatMap_cons, List.append_assoc]
  have hpreLen : (((List.finRange arities.length).take r.val).flatMap f).length =
      relOffset arities n r := by
    rw [witnessOfInterp_length_aux]
    unfold relOffset
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      simp
  change ((List.finRange arities.length).flatMap f)[relOffset arities n r + tupleIdx n v]? =
      some true ↔ I r v
  rw [hflat, List.append_assoc, List.getElem?_append_right (by omega), hpreLen,
    Nat.add_sub_cancel_left]
  have hvlt : tupleIdx n v < (f r).length := by
    simp only [f, List.length_ofFn]
    exact tupleIdx_lt n v
  rw [List.getElem?_append_left hvlt, List.getElem?_eq_getElem hvlt]
  simp only [f, List.getElem_ofFn, Option.some.injEq, decide_eq_true_eq, tupleOfIdx_tupleIdx]

/-- Explicit polynomial upper bound for `totalTableSize arities n`. -/
noncomputable def tableSizePoly (arities : List ℕ) : Polynomial ℕ :=
  (arities.map (fun a => (Polynomial.X + 1) ^ a)).sum

lemma totalTableSize_eq_tableSizePoly (arities : List ℕ) (n : ℕ) :
    totalTableSize arities n = (tableSizePoly arities).eval n := by
  unfold totalTableSize tableSizePoly
  induction arities with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one, ih]

/-! ## Section 3: Direction 1 — `ESO ⊆ NP` (`eso_subset_NP`) -/

section ESOSubsetNP

private def evalsToInTime_trans {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m n : ℕ}
    (h1 : EvalsToInTime f a (some b) m) (h2 : EvalsToInTime f b c n) :
    EvalsToInTime f a c (m + n) :=
  evalsToInTime_mono (h1.trans _ _ _ _ _ _ h2) (by omega)

/-- Stack indices of the fixed-formula FO model-checking `FinTM2` with `M` variable registers. -/
private inductive FOStk (M : ℕ) : Type
  | inp : FOStk M
  | out : FOStk M
  | stkX : FOStk M
  | scrX : FOStk M
  | stkW : FOStk M
  | scrW : FOStk M
  | var (i : Fin M) : FOStk M
  | cnt (i : Fin M) : FOStk M
  | scrU1 : FOStk M
  | scrU2 : FOStk M
  | acc : FOStk M
  | base : FOStk M
  | tmp : FOStk M
  | res : FOStk M
  deriving DecidableEq

private def foStkEquiv (M : ℕ) : FOStk M ≃ (Fin 12 ⊕ Fin M ⊕ Fin M) where
  toFun
    | .inp => .inl 0
    | .out => .inl 1
    | .stkX => .inl 2
    | .scrX => .inl 3
    | .stkW => .inl 4
    | .scrW => .inl 5
    | .scrU1 => .inl 6
    | .scrU2 => .inl 7
    | .acc => .inl 8
    | .base => .inl 9
    | .tmp => .inl 10
    | .res => .inl 11
    | .var i => .inr (.inl i)
    | .cnt i => .inr (.inr i)
  invFun
    | .inl ⟨0, _⟩ => .inp
    | .inl ⟨1, _⟩ => .out
    | .inl ⟨2, _⟩ => .stkX
    | .inl ⟨3, _⟩ => .scrX
    | .inl ⟨4, _⟩ => .stkW
    | .inl ⟨5, _⟩ => .scrW
    | .inl ⟨6, _⟩ => .scrU1
    | .inl ⟨7, _⟩ => .scrU2
    | .inl ⟨8, _⟩ => .acc
    | .inl ⟨9, _⟩ => .base
    | .inl ⟨10, _⟩ => .tmp
    | .inl ⟨11, _⟩ => .res
    | .inr (.inl i) => .var i
    | .inr (.inr i) => .cnt i
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with (i | i | i)
    · fin_cases i <;> rfl
    · rfl
    · rfl

private instance (M : ℕ) : Fintype (FOStk M) :=
  Fintype.ofEquiv _ (foStkEquiv M).symm

/-- Alphabet of each stack in `FOStk M`. -/
private abbrev FOΓ (M : ℕ) : FOStk M → Type
  | .inp => Bool
  | .out => Bool
  | .stkX => Bool
  | .scrX => Bool
  | .stkW => Bool
  | .scrW => Bool
  | .res => Bool
  | .var _ => Unit
  | .cnt _ => Unit
  | .scrU1 => Unit
  | .scrU2 => Unit
  | .acc => Unit
  | .base => Unit
  | .tmp => Unit

/-- Finite control register for `FOProg` machines. -/
private abbrev FOState := Option Bool × Option Bool

/-- A `FinTM2` with `FOStk M` stacks and `FOState` control register. -/
private abbrev mkFOTM {M : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (main : Λ) (m : Λ → TM2.Stmt (FOΓ M) Λ FOState) : FinTM2 where
  K := FOStk M
  k₀ := .inp
  k₁ := .out
  Γ := FOΓ M
  Λ := Λ
  main := main
  σ := FOState
  initialState := (none, none)
  m := m

/-! ### Reusable `FinTM2` Loop Primitives on `FOStk M` -/

private lemma update_same_val {α : Type*} [DecidableEq α] {β : α → Type*}
    (f : ∀ a, β a) (a : α) : Function.update f a (f a) = f :=
  Function.update_eq_self a f

private def drainUnitStmt {M : ℕ} {Λ : Type} (k : FOStk M) (_hk : FOΓ M k = Unit)
    (loopLbl exitLbl : Λ) : TM2.Stmt (FOΓ M) Λ FOState :=
  .pop k (fun s o => (s.1, o.map fun _ => true))
    (.branch (fun s => s.2.isSome)
      (.load (fun s => (s.1, none)) (.goto fun _ => loopLbl))
      (.load (fun s => (s.1, none)) (.goto fun _ => exitLbl)))

private def drainUnit_runs {M : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (main : Λ) (m : Λ → TM2.Stmt (FOΓ M) Λ FOState)
    (k : FOStk M) (hk : FOΓ M k = Unit) (loopLbl exitLbl : Λ)
    (hm : m loopLbl = drainUnitStmt k hk loopLbl exitLbl)
    (s₁ : Option Bool) (S : ∀ j : FOStk M, List (FOΓ M j)) :
    EvalsToInTime (mkFOTM main m).step
      ⟨some loopLbl, (s₁, none), S⟩
      (some ⟨some exitLbl, (s₁, none), Function.update S k []⟩)
      ((S k).length + 1) := by
  generalize hl : S k = l
  induction l generalizing S with
  | nil =>
      have hstep : (mkFOTM main m).step ⟨some loopLbl, (s₁, none), S⟩ =
          some ⟨some exitLbl, (s₁, none), Function.update S k []⟩ := by
        simp only [FinTM2.step, TM2.step, mkFOTM, hm, drainUnitStmt, TM2.stepAux, hl,
          List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false]
        rfl
      exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | cons u l ih =>
      have hstep : (mkFOTM main m).step ⟨some loopLbl, (s₁, none), S⟩ =
          some ⟨some loopLbl, (s₁, none), Function.update S k l⟩ := by
        simp only [FinTM2.step, TM2.step, mkFOTM, hm, drainUnitStmt, TM2.stepAux, hl,
          List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true]
        rfl
      have hrest := ih (Function.update S k l) (by simp)
      rw [Function.update_idem] at hrest
      exact evalsToInTime_step hstep hrest

private def drainBoolStmt {M : ℕ} {Λ : Type} (k : FOStk M) (_hk : FOΓ M k = Bool)
    (loopLbl exitLbl : Λ) : TM2.Stmt (FOΓ M) Λ FOState :=
  .pop k (fun s o => (s.1, o.map fun _ => true))
    (.branch (fun s => s.2.isSome)
      (.load (fun s => (s.1, none)) (.goto fun _ => loopLbl))
      (.load (fun s => (s.1, none)) (.goto fun _ => exitLbl)))

private def drainBool_runs {M : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (main : Λ) (m : Λ → TM2.Stmt (FOΓ M) Λ FOState)
    (k : FOStk M) (hk : FOΓ M k = Bool) (loopLbl exitLbl : Λ)
    (hm : m loopLbl = drainBoolStmt k hk loopLbl exitLbl)
    (s₁ : Option Bool) (S : ∀ j : FOStk M, List (FOΓ M j)) :
    EvalsToInTime (mkFOTM main m).step
      ⟨some loopLbl, (s₁, none), S⟩
      (some ⟨some exitLbl, (s₁, none), Function.update S k []⟩)
      ((S k).length + 1) := by
  generalize hl : S k = l
  induction l generalizing S with
  | nil =>
      have hstep : (mkFOTM main m).step ⟨some loopLbl, (s₁, none), S⟩ =
          some ⟨some exitLbl, (s₁, none), Function.update S k []⟩ := by
        simp only [FinTM2.step, TM2.step, mkFOTM, hm, drainBoolStmt, TM2.stepAux, hl,
          List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false]
        rfl
      exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | cons b l ih =>
      have hstep : (mkFOTM main m).step ⟨some loopLbl, (s₁, none), S⟩ =
          some ⟨some loopLbl, (s₁, none), Function.update S k l⟩ := by
        simp only [FinTM2.step, TM2.step, mkFOTM, hm, drainBoolStmt, TM2.stepAux, hl,
          List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true]
        rfl
      have hrest := ih (Function.update S k l) (by simp)
      rw [Function.update_idem] at hrest
      exact evalsToInTime_step hstep hrest

private def moveUnitStmt {M : ℕ} {Λ : Type} (src dst : FOStk M)
    (_hsrc : FOΓ M src = Unit) (hdst : FOΓ M dst = Unit)
    (loopLbl exitLbl : Λ) : TM2.Stmt (FOΓ M) Λ FOState :=
  .pop src (fun s o => (s.1, o.map fun _ => true))
    (.branch (fun s => s.2.isSome)
      (.push dst (fun _ => hdst ▸ ())
        (.load (fun s => (s.1, none)) (.goto fun _ => loopLbl)))
      (.load (fun s => (s.1, none)) (.goto fun _ => exitLbl)))

private def moveUnit_runs {M : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (main : Λ) (m : Λ → TM2.Stmt (FOΓ M) Λ FOState)
    (src dst : FOStk M) (hne : src ≠ dst)
    (hsrc : FOΓ M src = Unit) (hdst : FOΓ M dst = Unit)
    (loopLbl exitLbl : Λ)
    (hm : m loopLbl = moveUnitStmt src dst hsrc hdst loopLbl exitLbl)
    (s₁ : Option Bool) (S : ∀ j : FOStk M, List (FOΓ M j)) :
    EvalsToInTime (mkFOTM main m).step
      ⟨some loopLbl, (s₁, none), S⟩
      (some ⟨some exitLbl, (s₁, none),
        Function.update (Function.update S src []) dst
          (List.replicate (S src).length (hdst ▸ ()) ++ S dst)⟩)
      ((S src).length + 1) := by
  generalize hl : S src = l
  induction l generalizing S with
  | nil =>
      have hstep : (mkFOTM main m).step ⟨some loopLbl, (s₁, none), S⟩ =
          some ⟨some exitLbl, (s₁, none),
            Function.update (Function.update S src []) dst
              (List.replicate 0 (hdst ▸ ()) ++ S dst)⟩ := by
        simp only [FinTM2.step, TM2.step, mkFOTM, hm, moveUnitStmt, TM2.stepAux, hl,
          List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false,
          List.replicate_zero, List.nil_append]
        congr 2
        have : Function.update S src [] dst = S dst := Function.update_of_ne hne.symm [] S
        rw [← this, Function.update_eq_self]
      exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | cons u l ih =>
      let S' := Function.update (Function.update S src l) dst ((hdst ▸ ()) :: S dst)
      have hstep : (mkFOTM main m).step ⟨some loopLbl, (s₁, none), S⟩ =
          some ⟨some loopLbl, (s₁, none), S'⟩ := by
        simp only [FinTM2.step, TM2.step, mkFOTM, hm, moveUnitStmt, TM2.stepAux, hl,
          List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true, S',
          Function.update_of_ne hne.symm]
        rfl
      have hS'src : S' src = l := by
        simp [S', Function.update_of_ne hne]
      have hrest := ih S' hS'src
      have hS'dst : S' dst = (hdst ▸ ()) :: S dst := by simp [S']
      have hupd :
          Function.update (Function.update S' src []) dst
            (List.replicate l.length (hdst ▸ ()) ++ S' dst) =
          Function.update (Function.update S src []) dst
            (List.replicate (l.length + 1) (hdst ▸ ()) ++ S dst) := by
        funext k
        by_cases hk1 : k = dst
        · subst hk1
          simp only [Function.update_self, hS'dst, List.replicate_succ', List.append_assoc,
            List.singleton_append]
        · by_cases hk2 : k = src
          · subst hk2
            simp [Function.update_of_ne hk1]
          · simp [S', Function.update_of_ne hk1, Function.update_of_ne hk2]
      rw [hupd] at hrest
      exact evalsToInTime_step hstep hrest

private def moveBoolStmt {M : ℕ} {Λ : Type} (src dst : FOStk M)
    (hsrc : FOΓ M src = Bool) (hdst : FOΓ M dst = Bool)
    (loopLbl exitLbl : Λ) : TM2.Stmt (FOΓ M) Λ FOState :=
  .pop src (fun s o => (s.1, o.map (fun b => hsrc ▸ b)))
    (.branch (fun s => s.2.isSome)
      (.push dst (fun s => hdst ▸ (s.2.getD false))
        (.load (fun s => (s.1, none)) (.goto fun _ => loopLbl)))
      (.load (fun s => (s.1, none)) (.goto fun _ => exitLbl)))

private def moveBool_runs {M : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (main : Λ) (m : Λ → TM2.Stmt (FOΓ M) Λ FOState)
    (src dst : FOStk M) (hne : src ≠ dst)
    (hsrc : FOΓ M src = Bool) (hdst : FOΓ M dst = Bool)
    (loopLbl exitLbl : Λ)
    (hm : m loopLbl = moveBoolStmt src dst hsrc hdst loopLbl exitLbl)
    (s₁ : Option Bool) (S : ∀ j : FOStk M, List (FOΓ M j)) :
    EvalsToInTime (mkFOTM main m).step
      ⟨some loopLbl, (s₁, none), S⟩
      (some ⟨some exitLbl, (s₁, none),
        Function.update (Function.update S src []) dst
          (((S src).map (fun b => hdst ▸ (hsrc ▸ b))).reverse ++ S dst)⟩)
      ((S src).length + 1) := by
  generalize hl : S src = l
  induction l generalizing S with
  | nil =>
      have hstep : (mkFOTM main m).step ⟨some loopLbl, (s₁, none), S⟩ =
          some ⟨some exitLbl, (s₁, none),
            Function.update (Function.update S src []) dst
              ((([] : List (FOΓ M src)).map (fun b => hdst ▸ (hsrc ▸ b))).reverse ++ S dst)⟩ := by
        simp only [FinTM2.step, TM2.step, mkFOTM, hm, moveBoolStmt, TM2.stepAux, hl,
          List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false,
          List.map_nil, List.reverse_nil, List.nil_append]
        congr 2
        have : Function.update S src [] dst = S dst := Function.update_of_ne hne.symm [] S
        rw [← this, Function.update_eq_self]
      exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | cons b l ih =>
      let b' : FOΓ M dst := hdst ▸ (hsrc ▸ b)
      let S' := Function.update (Function.update S src l) dst (b' :: S dst)
      have hstep : (mkFOTM main m).step ⟨some loopLbl, (s₁, none), S⟩ =
          some ⟨some loopLbl, (s₁, none), S'⟩ := by
        simp only [FinTM2.step, TM2.step, mkFOTM, hm, moveBoolStmt, TM2.stepAux, hl,
          List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
          Option.getD_some, S', b', Function.update_of_ne hne.symm]
        rfl
      have hS'src : S' src = l := by simp [S', Function.update_of_ne hne]
      have hrest := ih S' hS'src
      have hS'dst : S' dst = b' :: S dst := by simp [S']
      have hupd :
          Function.update (Function.update S' src []) dst
            ((l.map (fun c => hdst ▸ (hsrc ▸ c))).reverse ++ S' dst) =
          Function.update (Function.update S src []) dst
            (((b :: l).map (fun c => hdst ▸ (hsrc ▸ c))).reverse ++ S dst) := by
        funext k
        by_cases hk1 : k = dst
        · subst hk1
          simp [Function.update_self, hS'dst, b']
        · by_cases hk2 : k = src
          · subst hk2
            simp [Function.update_of_ne hk1]
          · simp [S', Function.update_of_ne hk1, Function.update_of_ne hk2]
      rw [hupd] at hrest
      exact evalsToInTime_step hstep hrest

private def copyUnitStmt {M : ℕ} {Λ : Type} (src dst1 dst2 : FOStk M)
    (_hsrc : FOΓ M src = Unit) (hdst1 : FOΓ M dst1 = Unit) (hdst2 : FOΓ M dst2 = Unit)
    (loopLbl exitLbl : Λ) : TM2.Stmt (FOΓ M) Λ FOState :=
  .pop src (fun s o => (s.1, o.map fun _ => true))
    (.branch (fun s => s.2.isSome)
      (.push dst1 (fun _ => hdst1 ▸ ())
        (.push dst2 (fun _ => hdst2 ▸ ())
          (.load (fun s => (s.1, none)) (.goto fun _ => loopLbl))))
      (.load (fun s => (s.1, none)) (.goto fun _ => exitLbl)))

private def copyUnit_runs {M : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (main : Λ) (m : Λ → TM2.Stmt (FOΓ M) Λ FOState)
    (src dst1 dst2 : FOStk M) (h12 : src ≠ dst1) (h13 : src ≠ dst2) (h23 : dst1 ≠ dst2)
    (hsrc : FOΓ M src = Unit) (hdst1 : FOΓ M dst1 = Unit) (hdst2 : FOΓ M dst2 = Unit)
    (loopLbl exitLbl : Λ)
    (hm : m loopLbl = copyUnitStmt src dst1 dst2 hsrc hdst1 hdst2 loopLbl exitLbl)
    (S : ∀ j : FOStk M, List (FOΓ M j)) :
    EvalsToInTime (mkFOTM main m).step
      ⟨some loopLbl, (none, none), S⟩
      (some ⟨some exitLbl, (none, none),
        Function.update
          (Function.update (Function.update S src []) dst1
            (List.replicate (S src).length (hdst1 ▸ ()) ++ S dst1))
          dst2 (List.replicate (S src).length (hdst2 ▸ ()) ++ S dst2)⟩)
      ((S src).length + 1) := by
  generalize hl : S src = l
  induction l generalizing S with
  | nil =>
      have hstep : (mkFOTM main m).step ⟨some loopLbl, (none, none), S⟩ =
          some ⟨some exitLbl, (none, none),
            Function.update
              (Function.update (Function.update S src []) dst1
                (List.replicate 0 (hdst1 ▸ ()) ++ S dst1))
              dst2 (List.replicate 0 (hdst2 ▸ ()) ++ S dst2)⟩ := by
        simp only [FinTM2.step, TM2.step, mkFOTM, hm, copyUnitStmt, TM2.stepAux, hl,
          List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false,
          List.replicate_zero, List.nil_append]
        congr 2
        funext k
        by_cases hk2 : k = dst2
        · subst hk2; simp [Function.update_of_ne h13.symm]
        · by_cases hk1 : k = dst1
          · subst hk1; simp [Function.update_of_ne hk2, Function.update_of_ne h12.symm]
          · by_cases hk0 : k = src
            · subst hk0; simp [Function.update_of_ne hk2, Function.update_of_ne hk1]
            · simp [Function.update_of_ne hk2, Function.update_of_ne hk1, Function.update_of_ne hk0]
      exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | cons u l ih =>
      let S' := Function.update
        (Function.update (Function.update S src l) dst1 ((hdst1 ▸ ()) :: S dst1))
        dst2 ((hdst2 ▸ ()) :: S dst2)
      have hstep : (mkFOTM main m).step ⟨some loopLbl, (none, none), S⟩ =
          some ⟨some loopLbl, (none, none), S'⟩ := by
        simp only [FinTM2.step, TM2.step, mkFOTM, hm, copyUnitStmt, TM2.stepAux, hl,
          List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true, S',
          Function.update_of_ne h12.symm, Function.update_of_ne h13.symm,
          Function.update_of_ne h23.symm]
        rfl
      have hS'src : S' src = l := by
        simp [S', Function.update_of_ne h13, Function.update_of_ne h12]
      have hrest := ih S' hS'src
      have hS'dst1 : S' dst1 = (hdst1 ▸ ()) :: S dst1 := by
        simp [S', Function.update_of_ne h23]
      have hS'dst2 : S' dst2 = (hdst2 ▸ ()) :: S dst2 := by simp [S']
      have hupd :
          Function.update
            (Function.update (Function.update S' src []) dst1
              (List.replicate l.length (hdst1 ▸ ()) ++ S' dst1))
            dst2 (List.replicate l.length (hdst2 ▸ ()) ++ S' dst2) =
          Function.update
            (Function.update (Function.update S src []) dst1
              (List.replicate (l.length + 1) (hdst1 ▸ ()) ++ S dst1))
            dst2 (List.replicate (l.length + 1) (hdst2 ▸ ()) ++ S dst2) := by
        funext k
        by_cases hk2 : k = dst2
        · subst hk2
          simp only [Function.update_self, hS'dst2, List.replicate_succ', List.append_assoc,
            List.singleton_append]
        · by_cases hk1 : k = dst1
          · subst hk1
            simp only [Function.update_of_ne hk2, Function.update_self, hS'dst1,
              List.replicate_succ', List.append_assoc, List.singleton_append]
          · by_cases hk0 : k = src
            · subst hk0
              simp [Function.update_of_ne hk2, Function.update_of_ne hk1]
            · simp [S', Function.update_of_ne hk2, Function.update_of_ne hk1,
                Function.update_of_ne hk0]
      rw [hupd] at hrest
      exact evalsToInTime_step hstep hrest

private def copyXToUnitStmt {M : ℕ} {Λ : Type} (dst : FOStk M) (hdst : FOΓ M dst = Unit)
    (loopLbl exitLbl : Λ) : TM2.Stmt (FOΓ M) Λ FOState :=
  .pop .stkX (fun _ o => (none, o))
    (.branch (fun s => s.2.isSome)
      (.push .scrX (fun s => s.2.getD false)
        (.push dst (fun _ => hdst ▸ ())
          (.load (fun _ => (none, none)) (.goto fun _ => loopLbl))))
      (.load (fun _ => (none, none)) (.goto fun _ => exitLbl)))

private def copyXToUnit_runs {M : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (main : Λ) (m : Λ → TM2.Stmt (FOΓ M) Λ FOState)
    (dst : FOStk M) (hdst : FOΓ M dst = Unit)
    (hdx : dst ≠ .stkX) (hds : dst ≠ .scrX)
    (loopLbl exitLbl : Λ)
    (hm : m loopLbl = copyXToUnitStmt dst hdst loopLbl exitLbl)
    (S : ∀ j : FOStk M, List (FOΓ M j)) :
    EvalsToInTime (mkFOTM main m).step
      ⟨some loopLbl, (none, none), S⟩
      (some ⟨some exitLbl, (none, none),
        Function.update
          (Function.update (Function.update S .stkX []) .scrX ((S .stkX).reverse ++ S .scrX))
          dst (List.replicate (S .stkX).length (hdst ▸ ()) ++ S dst)⟩)
      ((S .stkX).length + 1) := by
  generalize hl : S .stkX = l
  induction l generalizing S with
  | nil =>
      have hstep : (mkFOTM main m).step ⟨some loopLbl, (none, none), S⟩ =
          some ⟨some exitLbl, (none, none),
            Function.update
              (Function.update (Function.update S .stkX []) .scrX (([] : List Bool).reverse ++ S .scrX))
              dst (List.replicate 0 (hdst ▸ ()) ++ S dst)⟩ := by
        simp only [FinTM2.step, TM2.step, mkFOTM, hm, copyXToUnitStmt, TM2.stepAux, hl,
          List.head?_nil, List.tail_nil, Option.isSome_none, cond_false,
          List.reverse_nil, List.nil_append, List.replicate_zero]
        congr 2
        funext k
        by_cases hk2 : k = dst
        · subst hk2; simp [Function.update_of_ne hdx]
        · by_cases hk1 : k = .scrX
          · subst hk1; simp [Function.update_of_ne hk2]
          · by_cases hk0 : k = .stkX
            · subst hk0; simp [Function.update_of_ne hk2]
            · simp [Function.update_of_ne hk2, Function.update_of_ne hk1, Function.update_of_ne hk0]
      exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | cons b l ih =>
      let S' := Function.update
        (Function.update (Function.update S .stkX l) .scrX (b :: S .scrX))
        dst ((hdst ▸ ()) :: S dst)
      have hstep : (mkFOTM main m).step ⟨some loopLbl, (none, none), S⟩ =
          some ⟨some loopLbl, (none, none), S'⟩ := by
        simp only [FinTM2.step, TM2.step, mkFOTM, hm, copyXToUnitStmt, TM2.stepAux, hl,
          List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some, S',
          Function.update_of_ne hdx, Function.update_of_ne hds]
        simp
        rfl
      have hS'x : S' .stkX = l := by
        simp [S', Function.update_of_ne hdx.symm]
      have hrest := ih S' hS'x
      have hS'scr : S' .scrX = b :: S .scrX := by
        simp [S', Function.update_of_ne hds.symm]
      have hS'dst : S' dst = (hdst ▸ ()) :: S dst := by simp [S']
      have hupd :
          Function.update
            (Function.update (Function.update S' .stkX []) .scrX (l.reverse ++ S' .scrX))
            dst (List.replicate l.length (hdst ▸ ()) ++ S' dst) =
          Function.update
            (Function.update (Function.update S .stkX []) .scrX ((b :: l).reverse ++ S .scrX))
            dst (List.replicate (l.length + 1) (hdst ▸ ()) ++ S dst) := by
        funext k
        by_cases hk2 : k = dst
        · subst hk2
          simp only [Function.update_self, hS'dst, List.replicate_succ', List.append_assoc,
            List.singleton_append]
        · by_cases hk1 : k = .scrX
          · subst hk1
            simp [Function.update_of_ne hk2, hS'scr]
          · by_cases hk0 : k = .stkX
            · subst hk0
              simp [Function.update_of_ne hk2]
            · simp [S', Function.update_of_ne hk2, Function.update_of_ne hk1,
                Function.update_of_ne hk0]
      rw [hupd] at hrest
      exact evalsToInTime_step hstep hrest

/-! ### Structured Bytecode `FOProg` for Evaluating Fixed `FOFormula`s -/

/-- Structured imperative bytecode programs operating on `FOStk M`. -/
private inductive FOProg (M : ℕ) : Type
  | pushRes (b : Bool) : FOProg M
  | combineImp : FOProg M
  | cmpEq (i j : Fin M) : FOProg M
  | cmpLt (i j : Fin M) : FOProg M
  | lookupBit (i : Fin M) : FOProg M
  | setAccOne : FOProg M
  | mulAccByN : FOProg M
  | moveAccToBase : FOProg M
  | moveBaseToAcc : FOProg M
  | addVarToAcc (i : Fin M) : FOProg M
  | lookupW : FOProg M
  | seq (p₁ p₂ : FOProg M) : FOProg M
  | exLoop (i : Fin M) (body : FOProg M) : FOProg M

private inductive CmpLbl | loop | rest1 | rest2 | push deriving DecidableEq
private inductive LookupLbl | loop | restU | restB | push deriving DecidableEq
private inductive AddVarLbl | copy | rest deriving DecidableEq
private inductive MulLbl | toTmp | outer | copyX | restX deriving DecidableEq
private inductive ExLbl | init | copyX | restX | head | after | drain deriving DecidableEq

private instance : Fintype CmpLbl where
  elems := {.loop, .rest1, .rest2, .push}
  complete := by intro x; cases x <;> simp

private instance : Fintype LookupLbl where
  elems := {.loop, .restU, .restB, .push}
  complete := by intro x; cases x <;> simp

private instance : Fintype AddVarLbl where
  elems := {.copy, .rest}
  complete := by intro x; cases x <;> simp

private instance : Fintype MulLbl where
  elems := {.toTmp, .outer, .copyX, .restX}
  complete := by intro x; cases x <;> simp

private instance : Fintype ExLbl where
  elems := {.init, .copyX, .restX, .head, .after, .drain}
  complete := by intro x; cases x <;> simp

/-- Control label type associated with a compiled `FOProg M`. -/
private def FOProg.Label {M : ℕ} : FOProg M → Type
  | .pushRes _ => Unit
  | .combineImp => Unit
  | .cmpEq _ _ => CmpLbl
  | .cmpLt _ _ => CmpLbl
  | .lookupBit _ => LookupLbl
  | .setAccOne => Unit
  | .mulAccByN => MulLbl
  | .moveAccToBase => Unit
  | .moveBaseToAcc => Unit
  | .addVarToAcc _ => AddVarLbl
  | .lookupW => LookupLbl
  | .seq p₁ p₂ => p₁.Label ⊕ p₂.Label
  | .exLoop _ body => ExLbl ⊕ body.Label

private instance FOProg.labelDecEq {M : ℕ} : ∀ p : FOProg M, DecidableEq p.Label
  | .pushRes _ => inferInstanceAs (DecidableEq Unit)
  | .combineImp => inferInstanceAs (DecidableEq Unit)
  | .cmpEq _ _ => inferInstanceAs (DecidableEq CmpLbl)
  | .cmpLt _ _ => inferInstanceAs (DecidableEq CmpLbl)
  | .lookupBit _ => inferInstanceAs (DecidableEq LookupLbl)
  | .setAccOne => inferInstanceAs (DecidableEq Unit)
  | .mulAccByN => inferInstanceAs (DecidableEq MulLbl)
  | .moveAccToBase => inferInstanceAs (DecidableEq Unit)
  | .moveBaseToAcc => inferInstanceAs (DecidableEq Unit)
  | .addVarToAcc _ => inferInstanceAs (DecidableEq AddVarLbl)
  | .lookupW => inferInstanceAs (DecidableEq LookupLbl)
  | .seq p₁ p₂ =>
      letI := FOProg.labelDecEq p₁
      letI := FOProg.labelDecEq p₂
      inferInstanceAs (DecidableEq (p₁.Label ⊕ p₂.Label))
  | .exLoop _ body =>
      letI := FOProg.labelDecEq body
      inferInstanceAs (DecidableEq (ExLbl ⊕ body.Label))

private instance FOProg.labelFintype {M : ℕ} : ∀ p : FOProg M, Fintype p.Label
  | .pushRes _ => inferInstanceAs (Fintype Unit)
  | .combineImp => inferInstanceAs (Fintype Unit)
  | .cmpEq _ _ => inferInstanceAs (Fintype CmpLbl)
  | .cmpLt _ _ => inferInstanceAs (Fintype CmpLbl)
  | .lookupBit _ => inferInstanceAs (Fintype LookupLbl)
  | .setAccOne => inferInstanceAs (Fintype Unit)
  | .mulAccByN => inferInstanceAs (Fintype MulLbl)
  | .moveAccToBase => inferInstanceAs (Fintype Unit)
  | .moveBaseToAcc => inferInstanceAs (Fintype Unit)
  | .addVarToAcc _ => inferInstanceAs (Fintype AddVarLbl)
  | .lookupW => inferInstanceAs (Fintype LookupLbl)
  | .seq p₁ p₂ =>
      letI := FOProg.labelFintype p₁
      letI := FOProg.labelFintype p₂
      inferInstanceAs (Fintype (p₁.Label ⊕ p₂.Label))
  | .exLoop _ body =>
      letI := FOProg.labelFintype body
      inferInstanceAs (Fintype (ExLbl ⊕ body.Label))

/-- Entry label of a compiled `FOProg M`. -/
private def FOProg.entry {M : ℕ} : (p : FOProg M) → p.Label
  | .pushRes _ => ()
  | .combineImp => ()
  | .cmpEq _ _ => .loop
  | .cmpLt _ _ => .loop
  | .lookupBit _ => .loop
  | .setAccOne => ()
  | .mulAccByN => .toTmp
  | .moveAccToBase => ()
  | .moveBaseToAcc => ()
  | .addVarToAcc _ => .copy
  | .lookupW => .loop
  | .seq p₁ _ => .inl p₁.entry
  | .exLoop _ _ => .inl .init

/-- Compile each label of `p : FOProg M` into a `TM2.Stmt` embedded via `inj` with exit `cont`. -/
private def FOProg.stmt {M : ℕ} {Λ : Type} :
    (p : FOProg M) → (p.Label → Λ) → Λ → p.Label → TM2.Stmt (FOΓ M) Λ FOState
  | .pushRes b, _, cont, () =>
      .push .res (fun _ => b) (.goto fun _ => cont)
  | .combineImp, _, cont, () =>
      .pop .res (fun _ o₂ => (o₂, none))
        (.pop .res (fun s o₁ => (s.1, o₁))
          (.push .res (fun s => !(s.2.getD false) || (s.1.getD false))
            (.load (fun _ => (none, none)) (.goto fun _ => cont))))
  | .cmpEq i j, inj, cont, l =>
      if i = j then
        .push .res (fun _ => true) (.goto fun _ => cont)
      else
        match l with
        | .loop =>
            .pop (.var i) (fun _ o₁ => (o₁.map fun _ => true, none))
              (.pop (.var j) (fun s o₂ => (s.1, o₂.map fun _ => true))
                (.branch (fun s => s.1.isSome)
                  (.branch (fun s => s.2.isSome)
                    (.push .scrU1 (fun _ => ())
                      (.push .scrU2 (fun _ => ())
                        (.load (fun _ => (none, none)) (.goto fun _ => inj .loop))))
                    (.push .scrU1 (fun _ => ())
                      (.load (fun _ => (some false, none)) (.goto fun _ => inj .rest1))))
                  (.branch (fun s => s.2.isSome)
                    (.push .scrU2 (fun _ => ())
                      (.load (fun _ => (some false, none)) (.goto fun _ => inj .rest1)))
                    (.load (fun _ => (some true, none)) (.goto fun _ => inj .rest1)))))
        | .rest1 => moveUnitStmt .scrU1 (.var i) rfl rfl (inj .rest1) (inj .rest2)
        | .rest2 => moveUnitStmt .scrU2 (.var j) rfl rfl (inj .rest2) (inj .push)
        | .push =>
            .push .res (fun s => s.1.getD false)
              (.load (fun _ => (none, none)) (.goto fun _ => cont))
  | .cmpLt i j, inj, cont, l =>
      if i = j then
        .push .res (fun _ => false) (.goto fun _ => cont)
      else
        match l with
        | .loop =>
            .pop (.var i) (fun _ o₁ => (o₁.map fun _ => true, none))
              (.pop (.var j) (fun s o₂ => (s.1, o₂.map fun _ => true))
                (.branch (fun s => s.1.isSome)
                  (.branch (fun s => s.2.isSome)
                    (.push .scrU1 (fun _ => ())
                      (.push .scrU2 (fun _ => ())
                        (.load (fun _ => (none, none)) (.goto fun _ => inj .loop))))
                    (.push .scrU1 (fun _ => ())
                      (.load (fun _ => (some false, none)) (.goto fun _ => inj .rest1))))
                  (.branch (fun s => s.2.isSome)
                    (.push .scrU2 (fun _ => ())
                      (.load (fun _ => (some true, none)) (.goto fun _ => inj .rest1)))
                    (.load (fun _ => (some false, none)) (.goto fun _ => inj .rest1)))))
        | .rest1 => moveUnitStmt .scrU1 (.var i) rfl rfl (inj .rest1) (inj .rest2)
        | .rest2 => moveUnitStmt .scrU2 (.var j) rfl rfl (inj .rest2) (inj .push)
        | .push =>
            .push .res (fun s => s.1.getD false)
              (.load (fun _ => (none, none)) (.goto fun _ => cont))
  | .lookupBit i, inj, cont, l =>
      match l with
      | .loop =>
          .pop (.var i) (fun _ o => (o.map fun _ => true, none))
            (.branch (fun s => s.1.isSome)
              (.push .scrU1 (fun _ => ())
                (.pop .stkX (fun _ ob => (none, ob))
                  (.branch (fun s => s.2.isSome)
                    (.push .scrX (fun s => s.2.getD false)
                      (.load (fun _ => (none, none)) (.goto fun _ => inj .loop)))
                    (.load (fun _ => (none, none)) (.goto fun _ => inj .loop)))))
              (.peek .stkX (fun _ ob => (some (ob == some true), none))
                (.goto fun _ => inj .restU)))
      | .restU => moveUnitStmt .scrU1 (.var i) rfl rfl (inj .restU) (inj .restB)
      | .restB => moveBoolStmt .scrX .stkX rfl rfl (inj .restB) (inj .push)
      | .push =>
          .push .res (fun s => s.1.getD false)
            (.load (fun _ => (none, none)) (.goto fun _ => cont))
  | .setAccOne, _, cont, () =>
      .push .acc (fun _ => ()) (.goto fun _ => cont)
  | .mulAccByN, inj, cont, l =>
      match l with
      | .toTmp => moveUnitStmt .acc .tmp rfl rfl (inj .toTmp) (inj .outer)
      | .outer =>
          .pop .tmp (fun _ o => (none, o.map fun _ => true))
            (.branch (fun s => s.2.isSome)
              (.push .acc (fun _ => ())
                (.load (fun _ => (none, none)) (.goto fun _ => inj .copyX)))
              (.load (fun _ => (none, none)) (.goto fun _ => cont)))
      | .copyX => copyXToUnitStmt .acc rfl (inj .copyX) (inj .restX)
      | .restX => moveBoolStmt .scrX .stkX rfl rfl (inj .restX) (inj .outer)
  | .moveAccToBase, inj, cont, () =>
      moveUnitStmt .acc .base rfl rfl (inj ()) cont
  | .moveBaseToAcc, inj, cont, () =>
      moveUnitStmt .base .acc rfl rfl (inj ()) cont
  | .addVarToAcc i, inj, cont, l =>
      match l with
      | .copy => copyUnitStmt (.var i) .acc .scrU1 rfl rfl rfl (inj .copy) (inj .rest)
      | .rest => moveUnitStmt .scrU1 (.var i) rfl rfl (inj .rest) cont
  | .lookupW, inj, cont, l =>
      match l with
      | .loop =>
          .pop .acc (fun _ o => (o.map fun _ => true, none))
            (.branch (fun s => s.1.isSome)
              (.pop .stkW (fun _ ob => (none, ob))
                (.branch (fun s => s.2.isSome)
                  (.push .scrW (fun s => s.2.getD false)
                    (.load (fun _ => (none, none)) (.goto fun _ => inj .loop)))
                  (.load (fun _ => (none, none)) (.goto fun _ => inj .loop))))
              (.peek .stkW (fun _ ob => (some (ob == some true), none))
                (.goto fun _ => inj .restU)))
      | .restU => .goto fun _ => inj .restB
      | .restB => moveBoolStmt .scrW .stkW rfl rfl (inj .restB) (inj .push)
      | .push =>
          .push .res (fun s => s.1.getD false)
            (.load (fun _ => (none, none)) (.goto fun _ => cont))
  | .seq p₁ p₂, inj, cont, l =>
      match l with
      | .inl l₁ => p₁.stmt (inj ∘ .inl) (inj (.inr p₂.entry)) l₁
      | .inr l₂ => p₂.stmt (inj ∘ .inr) cont l₂
  | .exLoop i body, inj, cont, l =>
      match l with
      | .inl .init =>
          .push .res (fun _ => false)
            (.push (.cnt i) (fun _ => ())
              (.goto fun _ => inj (.inl .copyX)))
      | .inl .copyX => copyXToUnitStmt (.cnt i) rfl (inj (.inl .copyX)) (inj (.inl .restX))
      | .inl .restX => moveBoolStmt .scrX .stkX rfl rfl (inj (.inl .restX)) (inj (.inl .head))
      | .inl .head =>
          .pop (.cnt i) (fun _ o => (none, o.map fun _ => true))
            (.branch (fun s => s.2.isSome)
              (.load (fun _ => (none, none)) (.goto fun _ => inj (.inr body.entry)))
              (.load (fun _ => (none, none)) (.goto fun _ => inj (.inl .drain))))
      | .inl .after =>
          .pop .res (fun _ ob => (ob, none))
            (.pop .res (fun s ofound => (s.1, ofound))
              (.push .res (fun s => (s.2.getD false) || (s.1.getD false))
                (.push (.var i) (fun _ => ())
                  (.load (fun _ => (none, none)) (.goto fun _ => inj (.inl .head))))))
      | .inl .drain => drainUnitStmt (.var i) rfl (inj (.inl .drain)) cont
      | .inr lb => body.stmt (inj ∘ .inr) (inj (.inl .after)) lb

/-! ### Step-by-Step Verification Lemmas for Atomic `FOProg` Instructions -/

private def cmp_loop_runs {M : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (main : Λ) (m : Λ → TM2.Stmt (FOΓ M) Λ FOState)
    (isLt : Bool) (i j : Fin M)
    (inj : CmpLbl → Λ) (cont : Λ)
    (hm : ∀ l, m (inj l) =
      if isLt then (FOProg.cmpLt i j).stmt inj cont l else (FOProg.cmpEq i j).stmt inj cont l)
    (S : ∀ k : FOStk M, List (FOΓ M k))
    (hscr1 : S .scrU1 = []) (hscr2 : S .scrU2 = []) :
    EvalsToInTime (mkFOTM main m).step
      ⟨some (inj .loop), (none, none), S⟩
      (some ⟨some cont, (none, none),
        Function.update S .res
          ((if isLt then decide ((S (.var i)).length < (S (.var j)).length)
            else decide ((S (.var i)).length = (S (.var j)).length)) :: S .res)⟩)
      (2 * (S (.var i)).length + 2 * (S (.var j)).length + 4) := by
  by_cases hij : i = j
  · subst hij
    have hstep : (mkFOTM main m).step ⟨some (inj .loop), (none, none), S⟩ =
        some ⟨some cont, (none, none),
          Function.update S .res
            ((if isLt then decide ((S (.var i)).length < (S (.var i)).length)
              else decide ((S (.var i)).length = (S (.var i)).length)) :: S .res)⟩ := by
      cases isLt <;>
        simp only [FinTM2.step, TM2.step, mkFOTM, hm .loop, FOProg.stmt, ↓reduceIte,
          Bool.false_eq_true, TM2.stepAux, lt_irrefl, decide_false, decide_true] <;> rfl
    exact evalsToInTime_mono (evalsToInTime_step hstep (EvalsToInTime.refl _ _)) (by omega)
  · have hloop : ∀ (l₁ l₂ s₁ s₂ : List Unit) (S' : ∀ k : FOStk M, List (FOΓ M k)),
        S' (.var i) = l₁ → S' (.var j) = l₂ → S' .scrU1 = s₁ → S' .scrU2 = s₂ →
        EvalsToInTime (mkFOTM main m).step
          ⟨some (inj .loop), (none, none), S'⟩
          (some ⟨some (inj .rest1),
            (some (if isLt then decide (l₁.length < l₂.length) else decide (l₁.length = l₂.length)), none),
            Function.update
              (Function.update
                (Function.update
                  (Function.update S' (.var i) (l₁.drop (min l₁.length l₂.length + 1)))
                  (.var j) (l₂.drop (min l₁.length l₂.length + 1)))
                .scrU1 (List.replicate (min l₁.length (l₂.length + 1)) () ++ s₁))
              .scrU2 (List.replicate (min l₂.length (l₁.length + 1)) () ++ s₂)⟩)
          (min l₁.length l₂.length + 1) := by
      intro l₁
      induction l₁ with
      | nil =>
          intro l₂ s₁ s₂ S' h1 h2 hs1 hs2
          cases l₂ with
          | nil =>
            have hstep : (mkFOTM main m).step ⟨some (inj .loop), (none, none), S'⟩ =
                some ⟨some (inj .rest1), (some (!isLt), none), S'⟩ := by
              have hneij : (FOStk.var j : FOStk M) ≠ .var i := fun h => hij (FOStk.var.inj h).symm
              cases isLt <;>
                simp only [FinTM2.step, TM2.step, mkFOTM, hm .loop, FOProg.stmt, hij, ↓reduceIte,
                  TM2.stepAux, Bool.false_eq_true, h1, Function.update_of_ne hneij, h2,
                  List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false,
                  Bool.not_false, Bool.not_true]
              all_goals
                congr 2
                funext k
                by_cases hk2 : k = .var j
                · subst hk2; simp [h2]
                · by_cases hk1 : k = .var i
                  · subst hk1; simp [Function.update_of_ne hk2, h1]
                  · simp [Function.update_of_ne hk2, Function.update_of_ne hk1]
            have hS'eq :
                Function.update
                  (Function.update
                    (Function.update (Function.update S' (.var i) []) (.var j) [])
                    .scrU1 (List.replicate 0 () ++ s₁))
                  .scrU2 (List.replicate 0 () ++ s₂) = S' := by
              funext k
              by_cases hk4 : k = .scrU2
              · subst hk4; simp [hs2]
              · by_cases hk3 : k = .scrU1
                · subst hk3; simp [hs1]
                · by_cases hk2 : k = .var j
                  · subst hk2; simp [h2]
                  · by_cases hk1 : k = .var i
                    · subst hk1
                      simp [Function.update_of_ne hk2, h1]
                    · simp [Function.update_of_ne hk4, Function.update_of_ne hk3,
                        Function.update_of_ne hk2, Function.update_of_ne hk1]
            have hres : (if isLt then decide (0 < 0) else decide True) = !isLt := by
              cases isLt <;> decide
            simp only [List.length_nil, Nat.min_self, Nat.zero_min, List.drop_nil, hres, hS'eq]
            exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
          | cons u₂ l₂ =>
            have hneij : (FOStk.var j : FOStk M) ≠ .var i := fun h => hij (FOStk.var.inj h).symm
            let S'' := Function.update
              (Function.update (Function.update S' (.var i) []) (.var j) l₂)
              .scrU2 (() :: s₂)
            have hstep : (mkFOTM main m).step ⟨some (inj .loop), (none, none), S'⟩ =
                some ⟨some (inj .rest1), (some isLt, none), S''⟩ := by
              cases isLt <;>
                simp only [FinTM2.step, TM2.step, mkFOTM, hm .loop, FOProg.stmt, hij, ↓reduceIte,
                  TM2.stepAux, Bool.false_eq_true, h1, Function.update_of_ne hneij, h2,
                  List.head?_nil, List.tail_nil, List.head?_cons, List.tail_cons,
                  Option.map_none, Option.map_some, Option.isSome_none, Option.isSome_some,
                  cond_false, cond_true, S'']
              all_goals
                simp [hs2]
                rfl
            have hS''eq :
                Function.update
                  (Function.update
                    (Function.update (Function.update S' (.var i) []) (.var j) l₂)
                    .scrU1 s₁)
                  .scrU2 (() :: s₂) = S'' := by
              funext k
              by_cases hk4 : k = .scrU2
              · subst hk4; simp [S'']
              · by_cases hk3 : k = .scrU1
                · subst hk3; simp [S'', hs1]
                · simp [S'', Function.update_of_ne hk4, Function.update_of_ne hk3]
            have hres : (if isLt then decide (0 < l₂.length + 1) else decide (0 = l₂.length + 1)) =
                isLt := by cases isLt <;> simp
            simp only [List.length_nil, List.length_cons, Nat.zero_min, List.drop_nil,
              Nat.zero_add, List.drop_succ_cons, List.drop_zero, Nat.min_eq_right (Nat.le_add_left 1 l₂.length),
              List.replicate_zero, List.nil_append, List.replicate_one, List.singleton_append,
              hres, hS''eq]
            exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
      | cons u₁ l₁ ih =>
          intro l₂ s₁ s₂ S' h1 h2 hs1 hs2
          have hneij : (FOStk.var j : FOStk M) ≠ .var i := fun h => hij (FOStk.var.inj h).symm
          cases l₂ with
          | nil =>
              let S'' := Function.update
                (Function.update (Function.update S' (.var i) l₁) (.var j) [])
                .scrU1 (() :: s₁)
              have hstep : (mkFOTM main m).step ⟨some (inj .loop), (none, none), S'⟩ =
                  some ⟨some (inj .rest1), (some false, none), S''⟩ := by
                cases isLt <;>
                  simp only [FinTM2.step, TM2.step, mkFOTM, hm .loop, FOProg.stmt, hij, ↓reduceIte,
                    TM2.stepAux, Bool.false_eq_true, h1, Function.update_of_ne hneij, h2,
                    List.head?_nil, List.tail_nil, List.head?_cons, List.tail_cons,
                    Option.map_none, Option.map_some, Option.isSome_none, Option.isSome_some,
                    cond_false, cond_true, S'']
                all_goals
                  simp [hs1]
                  rfl
              have hS''eq :
                  Function.update
                    (Function.update
                      (Function.update (Function.update S' (.var i) l₁) (.var j) [])
                      .scrU1 (() :: s₁))
                    .scrU2 s₂ = S'' := by
                funext k
                by_cases hk4 : k = .scrU2
                · subst hk4; simp [S'', hs2]
                · simp [S'', Function.update_of_ne hk4]
              have hres : (if isLt then decide (l₁.length + 1 < 0) else decide (l₁.length + 1 = 0)) =
                  false := by cases isLt <;> simp
              simp only [List.length_cons, List.length_nil, Nat.min_zero, Nat.zero_min, Nat.zero_add,
                List.drop_succ_cons, List.drop_zero, List.drop_nil,
                Nat.min_eq_right (Nat.le_add_left 1 l₁.length),
                List.replicate_one, List.singleton_append, List.replicate_zero, List.nil_append,
                hres, hS''eq]
              exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
          | cons u₂ l₂ =>
              let S'' := Function.update
                (Function.update
                  (Function.update (Function.update S' (.var i) l₁) (.var j) l₂)
                  .scrU1 (() :: s₁))
                .scrU2 (() :: s₂)
              have hstep : (mkFOTM main m).step ⟨some (inj .loop), (none, none), S'⟩ =
                  some ⟨some (inj .loop), (none, none), S''⟩ := by
                cases isLt <;>
                  simp only [FinTM2.step, TM2.step, mkFOTM, hm .loop, FOProg.stmt, hij, ↓reduceIte,
                    TM2.stepAux, Bool.false_eq_true, h1, Function.update_of_ne hneij, h2,
                    List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some,
                    cond_true, S'']
                all_goals
                  simp [hs1, hs2]
                  rfl
              have hrest := ih l₂ (() :: s₁) (() :: s₂) S''
                (by simp [S'', Function.update_of_ne hneij.symm])
                (by simp [S''])
                (by simp [S''])
                (by simp [S''])
              have hres :
                  (if isLt then decide (l₁.length < l₂.length) else decide (l₁.length = l₂.length)) =
                  (if isLt then decide ((u₁ :: l₁).length < (u₂ :: l₂).length)
                    else decide ((u₁ :: l₁).length = (u₂ :: l₂).length)) := by
                cases isLt <;> simp
              have hS''eq :
                  Function.update
                    (Function.update
                      (Function.update
                        (Function.update S'' (.var i) (l₁.drop (min l₁.length l₂.length + 1)))
                        (.var j) (l₂.drop (min l₁.length l₂.length + 1)))
                      .scrU1 (List.replicate (min l₁.length (l₂.length + 1)) () ++ () :: s₁))
                    .scrU2 (List.replicate (min l₂.length (l₁.length + 1)) () ++ () :: s₂) =
                  Function.update
                    (Function.update
                      (Function.update
                        (Function.update S' (.var i) ((u₁ :: l₁).drop (min (u₁ :: l₁).length (u₂ :: l₂).length + 1)))
                        (.var j) ((u₂ :: l₂).drop (min (u₁ :: l₁).length (u₂ :: l₂).length + 1)))
                      .scrU1 (List.replicate (min (u₁ :: l₁).length ((u₂ :: l₂).length + 1)) () ++ s₁))
                    .scrU2 (List.replicate (min (u₂ :: l₂).length ((u₁ :: l₁).length + 1)) () ++ s₂) := by
                have hm1 : min (l₁.length + 1) (l₂.length + 2) = min l₁.length (l₂.length + 1) + 1 := by omega
                have hm2 : min (l₂.length + 1) (l₁.length + 2) = min l₂.length (l₁.length + 1) + 1 := by omega
                have hm3 : min (l₁.length + 1) (l₂.length + 1) = min l₁.length l₂.length + 1 := by omega
                funext k
                by_cases hk4 : k = .scrU2
                · subst hk4
                  simp only [Function.update_self, List.length_cons, hm2, List.replicate_succ',
                    List.append_assoc, List.singleton_append]
                · by_cases hk3 : k = .scrU1
                  · subst hk3
                    simp only [Function.update_of_ne hk4, Function.update_self, List.length_cons,
                      hm1, List.replicate_succ', List.append_assoc, List.singleton_append]
                  · by_cases hk2 : k = .var j
                    · subst hk2
                      simp only [Function.update_of_ne hk4, Function.update_of_ne hk3,
                        Function.update_self, List.length_cons, hm3, List.drop_succ_cons]
                    · by_cases hk1 : k = .var i
                      · subst hk1
                        simp only [Function.update_of_ne hk4, Function.update_of_ne hk3,
                          Function.update_of_ne hk2, Function.update_self, List.length_cons, hm3,
                          List.drop_succ_cons]
                      · simp [S'', Function.update_of_ne hk4, Function.update_of_ne hk3,
                          Function.update_of_ne hk2, Function.update_of_ne hk1]
              rw [hres, hS''eq] at hrest
              exact evalsToInTime_mono (evalsToInTime_step hstep hrest)
                (by simp only [List.length_cons]; omega)
    let b := if isLt then decide ((S (.var i)).length < (S (.var j)).length)
      else decide ((S (.var i)).length = (S (.var j)).length)
    have h1 := hloop (S (.var i)) (S (.var j)) [] [] S rfl rfl hscr1 hscr2
    let S1 := Function.update
      (Function.update
        (Function.update
          (Function.update S (.var i) ((S (.var i)).drop (min (S (.var i)).length (S (.var j)).length + 1)))
          (.var j) ((S (.var j)).drop (min (S (.var i)).length (S (.var j)).length + 1)))
        .scrU1 (List.replicate (min (S (.var i)).length ((S (.var j)).length + 1)) () ++ []))
      .scrU2 (List.replicate (min (S (.var j)).length ((S (.var i)).length + 1)) () ++ [])
    have h2 := moveUnit_runs main m .scrU1 (.var i) (by simp) rfl rfl (inj .rest1) (inj .rest2)
      (by have := hm .rest1; cases isLt <;> simpa [FOProg.stmt, hij] using this) (some b) S1
    let S2 := Function.update (Function.update S1 .scrU1 []) (.var i)
      (List.replicate (S1 .scrU1).length () ++ S1 (.var i))
    have h3 := moveUnit_runs main m .scrU2 (.var j) (by simp) rfl rfl (inj .rest2) (inj .push)
      (by have := hm .rest2; cases isLt <;> simpa [FOProg.stmt, hij] using this) (some b) S2
    let S3 := Function.update (Function.update S2 .scrU2 []) (.var j)
      (List.replicate (S2 .scrU2).length () ++ S2 (.var j))
    have hS3_eq : S3 = S := by
      have hrep_drop : ∀ (l : List Unit) (k : ℕ), k ≤ l.length →
          List.replicate k () ++ l.drop k = l := by
        intro l
        induction l with
        | nil => intro k hk; simp [Nat.eq_zero_of_le_zero hk]
        | cons u l ih =>
            intro k hk
            cases k with
            | zero => simp
            | succ k =>
                simp only [List.replicate_succ, List.cons_append, List.drop_succ_cons]
                rw [ih k (by simp at hk; omega)]
      have hmin1 : min (S (.var i)).length ((S (.var j)).length + 1) ≤ (S (.var i)).length :=
        Nat.min_le_left _ _
      have hmin2 : min (S (.var j)).length ((S (.var i)).length + 1) ≤ (S (.var j)).length :=
        Nat.min_le_left _ _
      have hdrop1 : (S (.var i)).drop (min (S (.var i)).length (S (.var j)).length + 1) =
          (S (.var i)).drop (min (S (.var i)).length ((S (.var j)).length + 1)) := by
        by_cases h : (S (.var i)).length ≤ (S (.var j)).length
        · have h1' : min (S (.var i)).length (S (.var j)).length + 1 = (S (.var i)).length + 1 := by omega
          have h2' : min (S (.var i)).length ((S (.var j)).length + 1) = (S (.var i)).length := by omega
          rw [h1', h2', List.drop_of_length_le (by omega), List.drop_length]
        · have h1' : min (S (.var i)).length (S (.var j)).length + 1 = (S (.var j)).length + 1 := by omega
          have h2' : min (S (.var i)).length ((S (.var j)).length + 1) = (S (.var j)).length + 1 := by omega
          rw [h1', h2']
      have hdrop2 : (S (.var j)).drop (min (S (.var i)).length (S (.var j)).length + 1) =
          (S (.var j)).drop (min (S (.var j)).length ((S (.var i)).length + 1)) := by
        by_cases h : (S (.var j)).length ≤ (S (.var i)).length
        · have h1' : min (S (.var i)).length (S (.var j)).length + 1 = (S (.var j)).length + 1 := by omega
          have h2' : min (S (.var j)).length ((S (.var i)).length + 1) = (S (.var j)).length := by omega
          rw [h1', h2', List.drop_of_length_le (by omega), List.drop_length]
        · have h1' : min (S (.var i)).length (S (.var j)).length + 1 = (S (.var i)).length + 1 := by omega
          have h2' : min (S (.var j)).length ((S (.var i)).length + 1) = (S (.var i)).length + 1 := by omega
          rw [h1', h2']
      have hneij : (FOStk.var j : FOStk M) ≠ .var i := fun h => hij (FOStk.var.inj h).symm
      funext k
      by_cases hk1 : k = .var j
      · subst hk1
        simp only [S3, S2, S1, Function.update_self, Function.update_of_ne hneij, hdrop2]
        have h21 : (FOStk.scrU2 : FOStk M) ≠ .scrU1 := by simp
        have h2i : (FOStk.scrU2 : FOStk M) ≠ .var i := by simp
        have hji : (FOStk.var j : FOStk M) ≠ .scrU1 := by simp
        have hj2 : (FOStk.var j : FOStk M) ≠ .scrU2 := by simp
        simp only [Function.update_of_ne h2i, Function.update_of_ne h21, Function.update_of_ne hji,
          Function.update_of_ne hj2, Function.update_self, List.append_nil, List.length_replicate]
        exact hrep_drop _ _ hmin2
      · by_cases hk2 : k = .scrU2
        · subst hk2; simp [S3, hscr2]
        · by_cases hk3 : k = .var i
          · subst hk3
            have hi1 : (FOStk.var i : FOStk M) ≠ .scrU1 := by simp
            have h12 : (FOStk.scrU1 : FOStk M) ≠ .scrU2 := by simp
            simp only [S3, S2, S1, Function.update_of_ne hk1, Function.update_of_ne hk2,
              Function.update_self, Function.update_of_ne h12, Function.update_of_ne hi1,
              List.append_nil, List.length_replicate, hdrop1]
            exact hrep_drop _ _ hmin1
          · by_cases hk4 : k = .scrU1
            · subst hk4; simp [S3, S2, hscr1]
            · simp [S3, S2, S1, Function.update_of_ne hk1, Function.update_of_ne hk2,
                Function.update_of_ne hk3, Function.update_of_ne hk4]
    have hpush : EvalsToInTime (mkFOTM main m).step
        ⟨some (inj .push), (some b, none), S3⟩
        (some ⟨some cont, (none, none), Function.update S .res (b :: S .res)⟩) 1 := by
      have hstep : (mkFOTM main m).step ⟨some (inj .push), (some b, none), S3⟩ =
          some ⟨some cont, (none, none), Function.update S .res (b :: S .res)⟩ := by
        rw [hS3_eq]
        cases isLt <;>
          simp only [FinTM2.step, TM2.step, mkFOTM, hm .push, FOProg.stmt, hij, ↓reduceIte,
            TM2.stepAux, Bool.false_eq_true, Option.getD_some] <;> rfl
      exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    have hchain := evalsToInTime_trans (evalsToInTime_trans (evalsToInTime_trans h1 h2) h3) hpush
    have hS1len : (S1 .scrU1).length ≤ (S (.var i)).length := by
      simp only [S1, Function.update_of_ne (by simp : (FOStk.scrU1 : FOStk M) ≠ .scrU2),
        Function.update_self, List.append_nil, List.length_replicate]
      exact Nat.min_le_left _ _
    have hS2len : (S2 .scrU2).length ≤ (S (.var j)).length := by
      simp only [S2, S1,
        Function.update_of_ne (by simp : (FOStk.scrU2 : FOStk M) ≠ .var i),
        Function.update_of_ne (by simp : (FOStk.scrU2 : FOStk M) ≠ .scrU1),
        Function.update_self, List.append_nil, List.length_replicate]
      exact Nat.min_le_left _ _
    exact evalsToInTime_mono hchain (by omega)

private def lookupBit_runs {M : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (main : Λ) (m : Λ → TM2.Stmt (FOΓ M) Λ FOState)
    (i : Fin M) (inj : LookupLbl → Λ) (cont : Λ)
    (hm : ∀ l, m (inj l) = (FOProg.lookupBit i).stmt inj cont l)
    (S : ∀ k : FOStk M, List (FOΓ M k))
    (hscrU : S .scrU1 = []) (hscrX : S .scrX = []) :
    EvalsToInTime (mkFOTM main m).step
      ⟨some (inj .loop), (none, none), S⟩
      (some ⟨some cont, (none, none),
        Function.update S .res (((S .stkX)[(S (.var i)).length]? == some true) :: S .res)⟩)
      (3 * (S (.var i)).length + 4) := by
  have hloop : ∀ (lu : List Unit) (lb : List Bool) (su : List Unit) (sb : List Bool)
      (S' : ∀ k : FOStk M, List (FOΓ M k)),
      S' (.var i) = lu → S' .stkX = lb → S' .scrU1 = su → S' .scrX = sb →
      EvalsToInTime (mkFOTM main m).step
        ⟨some (inj .loop), (none, none), S'⟩
        (some ⟨some (inj .restU), (some (lb[lu.length]? == some true), none),
          Function.update
            (Function.update
              (Function.update (Function.update S' (.var i) []) .stkX (lb.drop lu.length))
              .scrU1 (List.replicate lu.length () ++ su))
            .scrX ((lb.take lu.length).reverse ++ sb)⟩)
        (lu.length + 1) := by
    intro lu
    induction lu with
    | nil =>
        intro lb su sb S' h1 h2 h3 h4
        have hstep : (mkFOTM main m).step ⟨some (inj .loop), (none, none), S'⟩ =
            some ⟨some (inj .restU), (some (lb[0]? == some true), none), S'⟩ := by
          rw [← List.head?_eq_getElem?]
          simp only [FinTM2.step, TM2.step, mkFOTM, hm .loop, FOProg.stmt, TM2.stepAux, h1,
            List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false,
            Function.update_of_ne (by simp : (FOStk.stkX : FOStk M) ≠ .var i), h2]
          congr 2
          rw [← h1, Function.update_eq_self]
        have hS'eq :
            Function.update
              (Function.update
                (Function.update (Function.update S' (.var i) []) .stkX (lb.drop 0))
                .scrU1 (List.replicate 0 () ++ su))
              .scrX ((lb.take 0).reverse ++ sb) = S' := by
          funext k
          by_cases hk4 : k = .scrX
          · subst hk4; simp [h4]
          · by_cases hk3 : k = .scrU1
            · subst hk3; simp [h3]
            · by_cases hk2 : k = .stkX
              · subst hk2; simp [h2]
              · by_cases hk1 : k = .var i
                · subst hk1; simp [h1]
                · simp [Function.update_of_ne hk4, Function.update_of_ne hk3,
                    Function.update_of_ne hk2, Function.update_of_ne hk1]
        simp only [List.length_nil, hS'eq]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons u lu ih =>
        intro lb su sb S' h1 h2 h3 h4
        cases lb with
        | nil =>
            let S'' := Function.update
              (Function.update (Function.update S' (.var i) lu) .scrU1 (() :: su))
              .stkX []
            have hstep : (mkFOTM main m).step ⟨some (inj .loop), (none, none), S'⟩ =
                some ⟨some (inj .loop), (none, none), S''⟩ := by
              simp only [FinTM2.step, TM2.step, mkFOTM, hm .loop, FOProg.stmt, TM2.stepAux, h1,
                List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
                Function.update_of_ne (by simp : (FOStk.scrU1 : FOStk M) ≠ .var i), h3,
                Function.update_of_ne (by simp : (FOStk.stkX : FOStk M) ≠ .scrU1),
                Function.update_of_ne (by simp : (FOStk.stkX : FOStk M) ≠ .var i), h2,
                List.head?_nil, List.tail_nil, Option.isSome_none, cond_false, S'']
              rfl
            have hrest := ih [] (() :: su) sb S''
              (by simp [S'']) (by simp [S'']) (by simp [S'']) (by simp [S'', h4])
            have hS''eq :
                Function.update
                  (Function.update
                    (Function.update (Function.update S'' (.var i) []) .stkX ([] : List Bool))
                    .scrU1 (List.replicate lu.length () ++ () :: su))
                  .scrX (([] : List Bool) ++ sb) =
                Function.update
                  (Function.update
                    (Function.update (Function.update S' (.var i) []) .stkX ([] : List Bool))
                    .scrU1 (List.replicate (lu.length + 1) () ++ su))
                  .scrX (([] : List Bool) ++ sb) := by
              funext k
              by_cases hk4 : k = .scrX
              · subst hk4; simp
              · by_cases hk3 : k = .scrU1
                · subst hk3
                  simp only [Function.update_of_ne hk4, Function.update_self, List.replicate_succ',
                    List.append_assoc, List.singleton_append]
                · by_cases hk2 : k = .stkX
                  · subst hk2; simp
                  · by_cases hk1 : k = .var i
                    · subst hk1; simp
                    · simp [S'', Function.update_of_ne hk4, Function.update_of_ne hk3,
                        Function.update_of_ne hk2, Function.update_of_ne hk1]
            simp only [List.length_cons, List.getElem?_nil, List.drop_nil, List.take_nil,
              List.reverse_nil] at hrest ⊢
            rw [hS''eq] at hrest
            exact evalsToInTime_step hstep hrest
        | cons b lb =>
            let S'' := Function.update
              (Function.update
                (Function.update (Function.update S' (.var i) lu) .scrU1 (() :: su))
                .stkX lb)
              .scrX (b :: sb)
            have hstep : (mkFOTM main m).step ⟨some (inj .loop), (none, none), S'⟩ =
                some ⟨some (inj .loop), (none, none), S''⟩ := by
              simp only [FinTM2.step, TM2.step, mkFOTM, hm .loop, FOProg.stmt, TM2.stepAux, h1,
                List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
                Function.update_of_ne (by simp : (FOStk.scrU1 : FOStk M) ≠ .var i), h3,
                Function.update_of_ne (by simp : (FOStk.stkX : FOStk M) ≠ .scrU1),
                Function.update_of_ne (by simp : (FOStk.stkX : FOStk M) ≠ .var i), h2,
                Option.getD_some,
                Function.update_of_ne (by simp : (FOStk.scrX : FOStk M) ≠ .stkX),
                Function.update_of_ne (by simp : (FOStk.scrX : FOStk M) ≠ .scrU1),
                Function.update_of_ne (by simp : (FOStk.scrX : FOStk M) ≠ .var i), h4, S'']
              rfl
            have hrest := ih lb (() :: su) (b :: sb) S''
              (by simp [S'']) (by simp [S'']) (by simp [S'']) (by simp [S''])
            have hS''eq :
                Function.update
                  (Function.update
                    (Function.update (Function.update S'' (.var i) []) .stkX (lb.drop lu.length))
                    .scrU1 (List.replicate lu.length () ++ () :: su))
                  .scrX ((lb.take lu.length).reverse ++ b :: sb) =
                Function.update
                  (Function.update
                    (Function.update (Function.update S' (.var i) []) .stkX ((b :: lb).drop (lu.length + 1)))
                    .scrU1 (List.replicate (lu.length + 1) () ++ su))
                  .scrX (((b :: lb).take (lu.length + 1)).reverse ++ sb) := by
              funext k
              by_cases hk4 : k = .scrX
              · subst hk4; simp
              · by_cases hk3 : k = .scrU1
                · subst hk3
                  simp only [Function.update_of_ne hk4, Function.update_self, List.replicate_succ',
                    List.append_assoc, List.singleton_append]
                · by_cases hk2 : k = .stkX
                  · subst hk2; simp
                  · by_cases hk1 : k = .var i
                    · subst hk1; simp
                    · simp [S'', Function.update_of_ne hk4, Function.update_of_ne hk3,
                        Function.update_of_ne hk2, Function.update_of_ne hk1]
            simp only [List.length_cons, List.getElem?_cons_succ]
            rw [hS''eq] at hrest
            exact evalsToInTime_step hstep hrest
  let b := (S .stkX)[(S (.var i)).length]? == some true
  have h1 := hloop (S (.var i)) (S .stkX) [] [] S rfl rfl hscrU hscrX
  let S1 := Function.update
    (Function.update
      (Function.update (Function.update S (.var i) []) .stkX ((S .stkX).drop (S (.var i)).length))
      .scrU1 (List.replicate (S (.var i)).length () ++ []))
    .scrX (((S .stkX).take (S (.var i)).length).reverse ++ [])
  have h2 := moveUnit_runs main m .scrU1 (.var i) (by simp) rfl rfl (inj .restU) (inj .restB)
    (hm .restU) (some b) S1
  let S2 := Function.update (Function.update S1 .scrU1 []) (.var i)
    (List.replicate (S1 .scrU1).length () ++ S1 (.var i))
  have h3 := moveBool_runs main m .scrX .stkX (by simp) rfl rfl (inj .restB) (inj .push)
    (hm .restB) (some b) S2
  let S3 := Function.update (Function.update S2 .scrX []) .stkX
    (((S2 .scrX).map id).reverse ++ S2 .stkX)
  have hS3_eq : S3 = S := by
    funext k
    by_cases hk1 : k = .stkX
    · subst hk1
      simp only [S3, S2, S1, Function.update_self, List.map_id, List.append_nil,
        Function.update_of_ne (by simp : (FOStk.scrX : FOStk M) ≠ .var i),
        Function.update_of_ne (by simp : (FOStk.scrX : FOStk M) ≠ .scrU1),
        Function.update_of_ne (by simp : (FOStk.stkX : FOStk M) ≠ .var i),
        Function.update_of_ne (by simp : (FOStk.stkX : FOStk M) ≠ .scrU1),
        Function.update_of_ne (by simp : (FOStk.stkX : FOStk M) ≠ .scrX),
        List.reverse_reverse, List.take_append_drop]
    · by_cases hk2 : k = .scrX
      · subst hk2; simp [S3, hscrX]
      · by_cases hk3 : k = .var i
        · subst hk3
          simp only [S3, S2, S1, Function.update_of_ne hk1, Function.update_of_ne hk2,
            Function.update_self,
            Function.update_of_ne (by simp : (FOStk.scrU1 : FOStk M) ≠ .scrX),
            Function.update_of_ne (by simp : (FOStk.var i : FOStk M) ≠ .scrU1),
            List.append_nil, List.length_replicate]
          have hrep : ∀ l : List Unit, List.replicate l.length () = l := by
            intro l; induction l with | nil => rfl | cons u l ih => simp [List.replicate_succ, ih]
          exact hrep (S (.var i))
        · by_cases hk4 : k = .scrU1
          · subst hk4; simp [S3, S2, hscrU]
          · simp [S3, S2, S1, Function.update_of_ne hk1, Function.update_of_ne hk2,
              Function.update_of_ne hk3, Function.update_of_ne hk4]
  have hpush : EvalsToInTime (mkFOTM main m).step
      ⟨some (inj .push), (some b, none), S3⟩
      (some ⟨some cont, (none, none), Function.update S .res (b :: S .res)⟩) 1 := by
    have hstep : (mkFOTM main m).step ⟨some (inj .push), (some b, none), S3⟩ =
        some ⟨some cont, (none, none), Function.update S .res (b :: S .res)⟩ := by
      rw [hS3_eq]
      simp only [FinTM2.step, TM2.step, mkFOTM, hm .push, FOProg.stmt, TM2.stepAux, Option.getD_some]
      rfl
    exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  have hchain := evalsToInTime_trans (evalsToInTime_trans (evalsToInTime_trans h1 h2) h3) hpush
  have hS1len : (S1 .scrU1).length = (S (.var i)).length := by
    simp [S1]
  have hS2len : (S2 .scrX).length ≤ (S (.var i)).length := by
    simp only [S2, S1,
      Function.update_of_ne (by simp : (FOStk.scrX : FOStk M) ≠ .var i),
      Function.update_of_ne (by simp : (FOStk.scrX : FOStk M) ≠ .scrU1),
      Function.update_self, List.append_nil, List.length_reverse, List.length_take]
    exact Nat.min_le_left _ _
  exact evalsToInTime_mono hchain (by omega)

private def lookupW_runs {M : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (main : Λ) (m : Λ → TM2.Stmt (FOΓ M) Λ FOState)
    (inj : LookupLbl → Λ) (cont : Λ)
    (hm : ∀ l, m (inj l) = (FOProg.lookupW (M := M)).stmt inj cont l)
    (S : ∀ k : FOStk M, List (FOΓ M k))
    (hscrW : S .scrW = []) :
    EvalsToInTime (mkFOTM main m).step
      ⟨some (inj .loop), (none, none), S⟩
      (some ⟨some cont, (none, none),
        Function.update (Function.update S .acc []) .res
          (((S .stkW)[(S .acc).length]? == some true) :: S .res)⟩)
      (2 * (S .acc).length + 4) := by
  have hloop : ∀ (lu : List Unit) (lb : List Bool) (sb : List Bool)
      (S' : ∀ k : FOStk M, List (FOΓ M k)),
      S' .acc = lu → S' .stkW = lb → S' .scrW = sb →
      EvalsToInTime (mkFOTM main m).step
        ⟨some (inj .loop), (none, none), S'⟩
        (some ⟨some (inj .restU), (some (lb[lu.length]? == some true), none),
          Function.update
            (Function.update (Function.update S' .acc []) .stkW (lb.drop lu.length))
            .scrW ((lb.take lu.length).reverse ++ sb)⟩)
        (lu.length + 1) := by
    intro lu
    induction lu with
    | nil =>
        intro lb sb S' h1 h2 h3
        have hstep : (mkFOTM main m).step ⟨some (inj .loop), (none, none), S'⟩ =
            some ⟨some (inj .restU), (some (lb[0]? == some true), none), S'⟩ := by
          rw [← List.head?_eq_getElem?]
          simp only [FinTM2.step, TM2.step, mkFOTM, hm .loop, FOProg.stmt, TM2.stepAux, h1,
            List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false,
            Function.update_of_ne (by simp : (FOStk.stkW : FOStk M) ≠ .acc), h2]
          congr 2
          rw [← h1, Function.update_eq_self]
        have hS'eq :
            Function.update
              (Function.update (Function.update S' .acc []) .stkW (lb.drop 0))
              .scrW ((lb.take 0).reverse ++ sb) = S' := by
          funext k
          by_cases hk3 : k = .scrW
          · subst hk3; simp [h3]
          · by_cases hk2 : k = .stkW
            · subst hk2; simp [h2]
            · by_cases hk1 : k = .acc
              · subst hk1; simp [h1]
              · simp [Function.update_of_ne hk3, Function.update_of_ne hk2,
                  Function.update_of_ne hk1]
        simp only [List.length_nil, hS'eq]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons u lu ih =>
        intro lb sb S' h1 h2 h3
        cases lb with
        | nil =>
            let S'' := Function.update (Function.update S' .acc lu) .stkW []
            have hstep : (mkFOTM main m).step ⟨some (inj .loop), (none, none), S'⟩ =
                some ⟨some (inj .loop), (none, none), S''⟩ := by
              simp only [FinTM2.step, TM2.step, mkFOTM, hm .loop, FOProg.stmt, TM2.stepAux, h1,
                List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
                Function.update_of_ne (by simp : (FOStk.stkW : FOStk M) ≠ .acc), h2,
                List.head?_nil, List.tail_nil, Option.isSome_none, cond_false, S'']
              rfl
            have hrest := ih [] sb S'' (by simp [S'']) (by simp [S'']) (by simp [S'', h3])
            have hS''eq :
                Function.update
                  (Function.update (Function.update S'' .acc []) .stkW ([] : List Bool))
                  .scrW (([] : List Bool) ++ sb) =
                Function.update
                  (Function.update (Function.update S' .acc []) .stkW ([] : List Bool))
                  .scrW (([] : List Bool) ++ sb) := by
              funext k
              by_cases hk3 : k = .scrW
              · subst hk3; simp
              · by_cases hk2 : k = .stkW
                · subst hk2; simp
                · by_cases hk1 : k = .acc
                  · subst hk1; simp
                  · simp [S'', Function.update_of_ne hk3, Function.update_of_ne hk2,
                      Function.update_of_ne hk1]
            simp only [List.length_cons, List.getElem?_nil, List.drop_nil, List.take_nil,
              List.reverse_nil] at hrest ⊢
            rw [hS''eq] at hrest
            exact evalsToInTime_step hstep hrest
        | cons b lb =>
            let S'' := Function.update
              (Function.update (Function.update S' .acc lu) .stkW lb)
              .scrW (b :: sb)
            have hstep : (mkFOTM main m).step ⟨some (inj .loop), (none, none), S'⟩ =
                some ⟨some (inj .loop), (none, none), S''⟩ := by
              simp only [FinTM2.step, TM2.step, mkFOTM, hm .loop, FOProg.stmt, TM2.stepAux, h1,
                List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
                Function.update_of_ne (by simp : (FOStk.stkW : FOStk M) ≠ .acc), h2,
                Option.getD_some,
                Function.update_of_ne (by simp : (FOStk.scrW : FOStk M) ≠ .stkW),
                Function.update_of_ne (by simp : (FOStk.scrW : FOStk M) ≠ .acc), h3, S'']
              rfl
            have hrest := ih lb (b :: sb) S'' (by simp [S'']) (by simp [S'']) (by simp [S''])
            have hS''eq :
                Function.update
                  (Function.update (Function.update S'' .acc []) .stkW (lb.drop lu.length))
                  .scrW ((lb.take lu.length).reverse ++ b :: sb) =
                Function.update
                  (Function.update (Function.update S' .acc []) .stkW ((b :: lb).drop (lu.length + 1)))
                  .scrW (((b :: lb).take (lu.length + 1)).reverse ++ sb) := by
              funext k
              by_cases hk3 : k = .scrW
              · subst hk3; simp
              · by_cases hk2 : k = .stkW
                · subst hk2; simp
                · by_cases hk1 : k = .acc
                  · subst hk1; simp
                  · simp [S'', Function.update_of_ne hk3, Function.update_of_ne hk2,
                      Function.update_of_ne hk1]
            simp only [List.length_cons, List.getElem?_cons_succ]
            rw [hS''eq] at hrest
            exact evalsToInTime_step hstep hrest
  let b := (S .stkW)[(S .acc).length]? == some true
  have h1 := hloop (S .acc) (S .stkW) [] S rfl rfl hscrW
  let S1 := Function.update
    (Function.update (Function.update S .acc []) .stkW ((S .stkW).drop (S .acc).length))
    .scrW (((S .stkW).take (S .acc).length).reverse ++ [])
  have h2 : EvalsToInTime (mkFOTM main m).step
      ⟨some (inj .restU), (some b, none), S1⟩
      (some ⟨some (inj .restB), (some b, none), S1⟩) 1 := by
    have hstep : (mkFOTM main m).step ⟨some (inj .restU), (some b, none), S1⟩ =
        some ⟨some (inj .restB), (some b, none), S1⟩ := by
      simp only [FinTM2.step, TM2.step, mkFOTM, hm .restU, FOProg.stmt, TM2.stepAux]
      rfl
    exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  have h3 := moveBool_runs main m .scrW .stkW (by simp) rfl rfl (inj .restB) (inj .push)
    (hm .restB) (some b) S1
  let S2 := Function.update (Function.update S1 .scrW []) .stkW
    (((S1 .scrW).map id).reverse ++ S1 .stkW)
  have hS2_eq : S2 = Function.update S .acc [] := by
    funext k
    by_cases hk1 : k = .stkW
    · subst hk1
      simp only [S2, S1, Function.update_self, List.map_id, List.append_nil,
        Function.update_of_ne (by simp : (FOStk.stkW : FOStk M) ≠ .scrW),
        Function.update_of_ne (by simp : (FOStk.stkW : FOStk M) ≠ .acc),
        List.reverse_reverse, List.take_append_drop]
    · by_cases hk2 : k = .scrW
      · subst hk2; simp [S2, hscrW]
      · by_cases hk3 : k = .acc
        · subst hk3; simp [S2, S1]
        · simp [S2, S1, Function.update_of_ne hk1, Function.update_of_ne hk2,
            Function.update_of_ne hk3]
  have hpush : EvalsToInTime (mkFOTM main m).step
      ⟨some (inj .push), (some b, none), S2⟩
      (some ⟨some cont, (none, none),
        Function.update (Function.update S .acc []) .res (b :: S .res)⟩) 1 := by
    have hstep : (mkFOTM main m).step ⟨some (inj .push), (some b, none), S2⟩ =
        some ⟨some cont, (none, none),
          Function.update (Function.update S .acc []) .res (b :: S .res)⟩ := by
      rw [hS2_eq]
      simp only [FinTM2.step, TM2.step, mkFOTM, hm .push, FOProg.stmt, TM2.stepAux,
        Option.getD_some, Function.update_of_ne (by simp : (FOStk.res : FOStk M) ≠ .acc)]
      rfl
    exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  have hchain := evalsToInTime_trans (evalsToInTime_trans (evalsToInTime_trans h1 h2) h3) hpush
  have hS1len : (S1 .scrW).length ≤ (S .acc).length := by
    simp only [S1, Function.update_self, List.append_nil, List.length_reverse, List.length_take]
    exact Nat.min_le_left _ _
  exact evalsToInTime_mono hchain (by omega)

private def mulAccByN_runs {M : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (main : Λ) (m : Λ → TM2.Stmt (FOΓ M) Λ FOState)
    (inj : MulLbl → Λ) (cont : Λ)
    (hm : ∀ l, m (inj l) = (FOProg.mulAccByN (M := M)).stmt inj cont l)
    (S : ∀ k : FOStk M, List (FOΓ M k))
    (htmp : S .tmp = []) (hscrX : S .scrX = []) :
    EvalsToInTime (mkFOTM main m).step
      ⟨some (inj .toTmp), (none, none), S⟩
      (some ⟨some cont, (none, none),
        Function.update S .acc (List.replicate ((S .acc).length * ((S .stkX).length + 1)) ())⟩)
      ((S .acc).length * (2 * (S .stkX).length + 4) + 2) := by
  have h1 := moveUnit_runs main m .acc .tmp (by simp) rfl rfl (inj .toTmp) (inj .outer)
    (hm .toTmp) none S
  let S1 := Function.update (Function.update S .acc []) .tmp
    (List.replicate (S .acc).length () ++ S .tmp)
  have houter : ∀ (lt la : List Unit) (S' : ∀ k : FOStk M, List (FOΓ M k)),
      S' .tmp = lt → S' .acc = la → S' .scrX = [] → S' .stkX = S .stkX →
      EvalsToInTime (mkFOTM main m).step
        ⟨some (inj .outer), (none, none), S'⟩
        (some ⟨some cont, (none, none),
          Function.update (Function.update S' .tmp []) .acc
            (List.replicate (lt.length * ((S .stkX).length + 1) + la.length) ())⟩)
        (lt.length * (2 * (S .stkX).length + 3) + 1) := by
    intro lt
    induction lt with
    | nil =>
        intro la S' ht ha hsc hx
        have hstep : (mkFOTM main m).step ⟨some (inj .outer), (none, none), S'⟩ =
            some ⟨some cont, (none, none), S'⟩ := by
          simp only [FinTM2.step, TM2.step, mkFOTM, hm .outer, FOProg.stmt, TM2.stepAux, ht,
            List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false]
          congr 2
          rw [← ht, Function.update_eq_self]
        have hS'eq :
            Function.update (Function.update S' .tmp []) .acc
              (List.replicate (0 * ((S .stkX).length + 1) + la.length) ()) = S' := by
          have hrep : ∀ l : List Unit, List.replicate l.length () = l := by
            intro l; induction l with | nil => rfl | cons u l ih => simp [List.replicate_succ, ih]
          funext k
          by_cases hk1 : k = .acc
          · subst hk1; simp [ha, hrep]
          · by_cases hk2 : k = .tmp
            · subst hk2; simp [ht]
            · simp [Function.update_of_ne hk1, Function.update_of_ne hk2]
        simp only [List.length_nil]
        rw [hS'eq]
        simp only [Nat.zero_mul]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons u lt ih =>
        intro la S' ht ha hsc hx
        let Sa := Function.update (Function.update S' .tmp lt) .acc (() :: la)
        have hstep : (mkFOTM main m).step ⟨some (inj .outer), (none, none), S'⟩ =
            some ⟨some (inj .copyX), (none, none), Sa⟩ := by
          simp only [FinTM2.step, TM2.step, mkFOTM, hm .outer, FOProg.stmt, TM2.stepAux, ht,
            List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
            Function.update_of_ne (by simp : (FOStk.acc : FOStk M) ≠ .tmp), ha, Sa]
          rfl
        have hcp := copyXToUnit_runs main m .acc rfl (by simp) (by simp)
          (inj .copyX) (inj .restX) (hm .copyX) Sa
        let Sb := Function.update
          (Function.update (Function.update Sa .stkX []) .scrX ((Sa .stkX).reverse ++ Sa .scrX))
          .acc (List.replicate (Sa .stkX).length () ++ Sa .acc)
        have hrs := moveBool_runs main m .scrX .stkX (by simp) rfl rfl
          (inj .restX) (inj .outer) (hm .restX) none Sb
        let Sc := Function.update (Function.update Sb .scrX []) .stkX
          (((Sb .scrX).map id).reverse ++ Sb .stkX)
        have hSaX : Sa .stkX = S .stkX := by simp [Sa, hx]
        have hSaScr : Sa .scrX = [] := by simp [Sa, hsc]
        have hSaAcc : Sa .acc = () :: la := by simp [Sa]
        have hScTmp : Sc .tmp = lt := by simp [Sc, Sb, Sa]
        have hScScr : Sc .scrX = [] := by simp [Sc]
        have hScX : Sc .stkX = S .stkX := by
          simp [Sc, Sb, hSaX, hSaScr]
        have hScAcc : Sc .acc = List.replicate ((S .stkX).length + 1) () ++ la := by
          simp only [Sc, Sb,
            Function.update_of_ne (by simp : (FOStk.acc : FOStk M) ≠ .stkX),
            Function.update_of_ne (by simp : (FOStk.acc : FOStk M) ≠ .scrX),
            Function.update_self, hSaX, hSaAcc, List.replicate_succ', List.append_assoc,
            List.singleton_append]
        have hrest := ih (List.replicate ((S .stkX).length + 1) () ++ la) Sc hScTmp hScAcc hScScr hScX
        have hSceq :
            Function.update (Function.update Sc .tmp []) .acc
              (List.replicate (lt.length * ((S .stkX).length + 1) +
                (List.replicate ((S .stkX).length + 1) () ++ la).length) ()) =
            Function.update (Function.update S' .tmp []) .acc
              (List.replicate ((lt.length + 1) * ((S .stkX).length + 1) + la.length) ()) := by
          funext k
          by_cases hk1 : k = .acc
          · subst hk1
            simp only [Function.update_self, List.length_append, List.length_replicate]
            congr 1; ring
          · by_cases hk2 : k = .tmp
            · subst hk2; simp
            · by_cases hk3 : k = .stkX
              · subst hk3; simp [hScX, hx]
              · by_cases hk4 : k = .scrX
                · subst hk4; simp [hScScr, hsc]
                · simp [Sc, Sb, Sa, Function.update_of_ne hk1, Function.update_of_ne hk2,
                    Function.update_of_ne hk3, Function.update_of_ne hk4]
        rw [hSceq] at hrest
        have hchain := evalsToInTime_step hstep (evalsToInTime_trans (evalsToInTime_trans hcp hrs) hrest)
        have hSbLen : (Sb .scrX).length = (S .stkX).length := by
          simp [Sb, hSaX, hSaScr]
        have hbound :
            (Sa .stkX).length + 1 + ((Sb .scrX).length + 1) +
              (lt.length * (2 * (S .stkX).length + 3) + 1) + 1 ≤
            (u :: lt).length * (2 * (S .stkX).length + 3) + 1 := by
          rw [hSaX, hSbLen, List.length_cons]
          have : (lt.length + 1) * (2 * (S .stkX).length + 3) =
              lt.length * (2 * (S .stkX).length + 3) + (2 * (S .stkX).length + 3) := by ring
          omega
        exact evalsToInTime_mono hchain hbound
  have h2 := houter (List.replicate (S .acc).length ()) [] S1
    (by simp [S1, htmp]) (by simp [S1]) (by simp [S1, hscrX]) (by simp [S1])
  simp only [List.length_nil] at h2
  have hS1final :
      Function.update (Function.update S1 .tmp []) .acc
        (List.replicate ((List.replicate (S .acc).length ()).length * ((S .stkX).length + 1) + 0) ()) =
      Function.update S .acc (List.replicate ((S .acc).length * ((S .stkX).length + 1)) ()) := by
    funext k
    by_cases hk1 : k = .acc
    · subst hk1; simp
    · by_cases hk2 : k = .tmp
      · subst hk2; simp [htmp]
      · simp [S1, Function.update_of_ne hk1, Function.update_of_ne hk2]
  rw [hS1final] at h2
  have hchain := evalsToInTime_trans h1 h2
  have hbound :
      (S .acc).length + 1 + ((List.replicate (S .acc).length ()).length * (2 * (S .stkX).length + 3) + 1) ≤
      (S .acc).length * (2 * (S .stkX).length + 4) + 2 := by
    simp only [List.length_replicate]
    have : (S .acc).length * (2 * (S .stkX).length + 4) =
        (S .acc).length + (S .acc).length * (2 * (S .stkX).length + 3) := by ring
    omega
  exact evalsToInTime_mono hchain hbound

private def addVarToAcc_runs {M : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (main : Λ) (m : Λ → TM2.Stmt (FOΓ M) Λ FOState)
    (i : Fin M) (inj : AddVarLbl → Λ) (cont : Λ)
    (hm : ∀ l, m (inj l) = (FOProg.addVarToAcc i).stmt inj cont l)
    (S : ∀ k : FOStk M, List (FOΓ M k)) (hscr : S .scrU1 = []) :
    EvalsToInTime (mkFOTM main m).step
      ⟨some (inj .copy), (none, none), S⟩
      (some ⟨some cont, (none, none),
        Function.update S .acc (List.replicate (S (.var i)).length () ++ S .acc)⟩)
      (2 * (S (.var i)).length + 2) := by
  have h1 := copyUnit_runs main m (.var i) .acc .scrU1 (by simp) (by simp) (by simp)
    rfl rfl rfl (inj .copy) (inj .rest) (hm .copy) S
  let S1 := Function.update
    (Function.update (Function.update S (.var i) []) .acc
      (List.replicate (S (.var i)).length () ++ S .acc))
    .scrU1 (List.replicate (S (.var i)).length () ++ S .scrU1)
  have h2 := moveUnit_runs main m .scrU1 (.var i) (by simp) rfl rfl (inj .rest) cont
    (hm .rest) none S1
  let S2 := Function.update (Function.update S1 .scrU1 []) (.var i)
    (List.replicate (S1 .scrU1).length () ++ S1 (.var i))
  have hS2eq : S2 = Function.update S .acc (List.replicate (S (.var i)).length () ++ S .acc) := by
    have hrep : ∀ l : List Unit, List.replicate l.length () = l := by
      intro l; induction l with | nil => rfl | cons u l ih => simp [List.replicate_succ, ih]
    funext k
    by_cases hk1 : k = .var i
    · subst hk1
      simp [S2, S1, hscr, hrep]
    · by_cases hk2 : k = .scrU1
      · subst hk2; simp [S2, hscr]
      · by_cases hk3 : k = .acc
        · subst hk3; simp [S2, S1]
        · simp [S2, S1, Function.update_of_ne hk1, Function.update_of_ne hk2,
            Function.update_of_ne hk3]
  change EvalsToInTime (mkFOTM main m).step _ (some ⟨some cont, (none, none), S2⟩) _ at h2
  rw [hS2eq] at h2
  have hS1len : (S1 .scrU1).length = (S (.var i)).length := by simp [S1, hscr]
  exact evalsToInTime_mono (evalsToInTime_trans h1 h2) (by omega)

/-! ### Compiling `FOFormula` to `FOProg` and Polynomial-Time Correctness -/

/-- Compute `(n + 1) ^ a` into `acc` (starting with `acc = []`). -/
private def progPowN {M : ℕ} : ℕ → FOProg M
  | 0 => .setAccOne
  | a + 1 => .seq (progPowN a) .mulAccByN

private def progPowN_runs {M : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (main : Λ) (m : Λ → TM2.Stmt (FOΓ M) Λ FOState) :
    ∀ (a : ℕ) (inj : (progPowN (M := M) a).Label → Λ) (cont : Λ),
      (∀ l, m (inj l) = (progPowN a).stmt inj cont l) →
      ∀ (S : ∀ k : FOStk M, List (FOΓ M k)),
        S .acc = [] → S .tmp = [] → S .scrX = [] →
        EvalsToInTime (mkFOTM main m).step
          ⟨some (inj (progPowN a).entry), (none, none), S⟩
          (some ⟨some cont, (none, none),
            Function.update S .acc (List.replicate (((S .stkX).length + 1) ^ a) ())⟩)
          ((a + 1) * (4 * ((S .stkX).length + 1) ^ (a + 1) + 4)) := by
  intro a
  induction a with
  | zero =>
      intro inj cont hm S hacc _ _
      have hstep : (mkFOTM main m).step ⟨some (inj ()), (none, none), S⟩ =
          some ⟨some cont, (none, none), Function.update S .acc (List.replicate 1 ())⟩ := by
        simp only [FinTM2.step, TM2.step, mkFOTM, hm (), progPowN, FOProg.stmt, TM2.stepAux, hacc,
          List.replicate_one]
        rfl
      have h1 := evalsToInTime_step hstep (EvalsToInTime.refl _ _)
      have htb : 1 ≤ (0 + 1) * (4 * ((S .stkX).length + 1) ^ (0 + 1) + 4) := by simp
      exact evalsToInTime_mono h1 htb
  | succ a ih =>
      intro inj cont hm S hacc htmp hscrX
      have h1 := ih (inj ∘ .inl) (inj (.inr .toTmp))
        (fun l => hm (.inl l)) S hacc htmp hscrX
      let S1 := Function.update S .acc (List.replicate (((S .stkX).length + 1) ^ a) ())
      have h2 := mulAccByN_runs main m (inj ∘ .inr) cont
        (fun l => hm (.inr l)) S1
        (by simp [S1, htmp]) (by simp [S1, hscrX])
      have hS1eq :
          Function.update S1 .acc (List.replicate ((S1 .acc).length * ((S1 .stkX).length + 1)) ()) =
          Function.update S .acc (List.replicate (((S .stkX).length + 1) ^ (a + 1)) ()) := by
        simp only [S1, Function.update_idem, Function.update_self, List.length_replicate,
          Function.update_of_ne (by simp : (FOStk.stkX : FOStk M) ≠ .acc), pow_succ]
      rw [hS1eq] at h2
      have hchain := evalsToInTime_trans h1 h2
      have hS1acc : (S1 .acc).length = ((S .stkX).length + 1) ^ a := by simp [S1]
      have hS1x : (S1 .stkX).length = (S .stkX).length := by simp [S1]
      have hpow_le : ((S .stkX).length + 1) ^ (a + 1) ≤ ((S .stkX).length + 1) ^ (a + 2) :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
      have hpow_le' : ((S .stkX).length + 1) ^ a * (2 * (S .stkX).length + 4) + 2 ≤
          4 * ((S .stkX).length + 1) ^ (a + 2) + 4 := by
        have h1' : 2 * (S .stkX).length + 4 ≤ 4 * ((S .stkX).length + 1) := by omega
        have h2' : ((S .stkX).length + 1) ^ a * (2 * (S .stkX).length + 4) ≤
            ((S .stkX).length + 1) ^ a * (4 * ((S .stkX).length + 1)) :=
          Nat.mul_le_mul_left _ h1'
        have h3' : ((S .stkX).length + 1) ^ a * (4 * ((S .stkX).length + 1)) =
            4 * ((S .stkX).length + 1) ^ (a + 1) := by ring
        omega
      have hbound :
          (a + 1) * (4 * ((S .stkX).length + 1) ^ (a + 1) + 4) +
            ((S1 .acc).length * (2 * (S1 .stkX).length + 4) + 2) ≤
          (a + 1 + 1) * (4 * ((S .stkX).length + 1) ^ (a + 1 + 1) + 4) := by
        rw [hS1acc, hS1x]
        have hmul : (a + 1) * (4 * ((S .stkX).length + 1) ^ (a + 1) + 4) ≤
            (a + 1) * (4 * ((S .stkX).length + 1) ^ (a + 2) + 4) :=
          Nat.mul_le_mul_left _ (by omega)
        have hadd : (a + 1 + 1) * (4 * ((S .stkX).length + 1) ^ (a + 1 + 1) + 4) =
            (a + 1) * (4 * ((S .stkX).length + 1) ^ (a + 2) + 4) +
            (4 * ((S .stkX).length + 1) ^ (a + 2) + 4) := by ring
        omega
      exact evalsToInTime_mono hchain hbound

/-- Accumulate `∑ a ∈ l, (n + 1) ^ a` into `base` (starting with `acc = []`). -/
private def progSumPows {M : ℕ} : List ℕ → FOProg M
  | [] => .moveAccToBase
  | a :: l => .seq (.seq (progPowN a) .moveAccToBase) (progSumPows l)

private noncomputable def progSumPowsPoly : List ℕ → Polynomial ℕ
  | [] => 1
  | a :: l =>
      Polynomial.C (a + 1) * (4 * (Polynomial.X + 1) ^ (a + 1) + 4) +
        ((Polynomial.X + 1) ^ a + 1) + progSumPowsPoly l

private noncomputable def progSumPows_runs {M : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (main : Λ) (m : Λ → TM2.Stmt (FOΓ M) Λ FOState) :
    ∀ (l : List ℕ) (inj : (progSumPows (M := M) l).Label → Λ) (cont : Λ),
      (∀ lb, m (inj lb) = (progSumPows l).stmt inj cont lb) →
      ∀ (S : ∀ k : FOStk M, List (FOΓ M k)),
        S .acc = [] → S .tmp = [] → S .scrX = [] →
        EvalsToInTime (mkFOTM main m).step
          ⟨some (inj (progSumPows l).entry), (none, none), S⟩
          (some ⟨some cont, (none, none),
            Function.update S .base
              (List.replicate (l.map (fun a => ((S .stkX).length + 1) ^ a)).sum () ++ S .base)⟩)
          ((progSumPowsPoly l).eval (S .stkX).length) := by
  intro l
  induction l with
  | nil =>
      intro inj cont hm S hacc _ _
      have h1 := moveUnit_runs main m .acc .base (by simp) rfl rfl (inj ()) cont (hm ()) none S
      have heq : Function.update (Function.update S .acc []) .base
          (List.replicate (S .acc).length () ++ S .base) =
          Function.update S .base (List.replicate 0 () ++ S .base) := by
        simp only [hacc, List.length_nil, List.replicate_zero, List.nil_append]
        funext k
        by_cases hk : k = .base
        · subst hk; simp
        · by_cases hk2 : k = .acc
          · subst hk2; simp [hacc]
          · simp [Function.update_of_ne hk, Function.update_of_ne hk2]
      rw [heq] at h1
      simpa [progSumPows, FOProg.entry, progSumPowsPoly, hacc] using h1
  | cons a l ih =>
      intro inj cont hm S hacc htmp hscrX
      have h1 := progPowN_runs main m a (inj ∘ .inl ∘ .inl) (inj (.inl (.inr ())))
        (fun lb => hm (.inl (.inl lb)))
        S hacc htmp hscrX
      let S1 := Function.update S .acc (List.replicate (((S .stkX).length + 1) ^ a) ())
      have h2 := moveUnit_runs main m .acc .base (by simp) rfl rfl
        (inj (.inl (.inr ()))) (inj (.inr (progSumPows l).entry))
        (hm (.inl (.inr ()))) none S1
      let S2 := Function.update (Function.update S1 .acc []) .base
        (List.replicate (S1 .acc).length () ++ S1 .base)
      have h3 := ih (inj ∘ .inr) cont
        (fun lb => hm (.inr lb))
        S2 (by simp [S2]) (by simp [S2, S1, htmp]) (by simp [S2, S1, hscrX])
      have hS2x : S2 .stkX = S .stkX := by simp [S2, S1]
      have hS2final :
          Function.update S2 .base
            (List.replicate (l.map (fun b => ((S2 .stkX).length + 1) ^ b)).sum () ++ S2 .base) =
          Function.update S .base
            (List.replicate ((a :: l).map (fun b => ((S .stkX).length + 1) ^ b)).sum () ++ S .base) := by
        rw [hS2x]
        funext k
        by_cases hk1 : k = .base
        · subst hk1
          simp only [Function.update_self, S2, S1,
            Function.update_of_ne (by simp : (FOStk.base : FOStk M) ≠ .acc),
            List.length_replicate, List.map_cons, List.sum_cons, ← List.append_assoc,
            ← List.replicate_add]
          congr 2; omega
        · by_cases hk2 : k = .acc
          · subst hk2; simp [S2, hacc]
          · simp [S2, S1, Function.update_of_ne hk1, Function.update_of_ne hk2]
      rw [hS2final] at h3
      have hchain := evalsToInTime_trans (evalsToInTime_trans h1 h2) h3
      have hS1acc : (S1 .acc).length = ((S .stkX).length + 1) ^ a := by simp [S1]
      have hbound :
          (a + 1) * (4 * ((S .stkX).length + 1) ^ (a + 1) + 4) + ((S1 .acc).length + 1) +
            (progSumPowsPoly l).eval (S2 .stkX).length ≤
          (progSumPowsPoly (a :: l)).eval (S .stkX).length := by
        rw [hS1acc, hS2x]
        simp only [progSumPowsPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
        omega
      exact evalsToInTime_mono hchain hbound

/-- Compute `tupleIdx n (a ∘ v)` into `acc` (starting with `acc = []`). -/
private def progTupleIdx {M : ℕ} : ∀ {k : ℕ}, (Fin k → Fin M) → FOProg M
  | 0, _ => .moveAccToBase
  | k + 1, v =>
      match k with
      | 0 => .addVarToAcc (v 0)
      | _ + 1 => .seq (.seq (progTupleIdx (Fin.init v)) .mulAccByN) (.addVarToAcc (v (Fin.last _)))

private noncomputable def progTupleIdxPoly : ℕ → Polynomial ℕ
  | 0 => 1
  | 1 => 2 * Polynomial.X + 2
  | k + 2 =>
      progTupleIdxPoly (k + 1) +
        ((Polynomial.X + 1) ^ (k + 1) * (2 * Polynomial.X + 4) + 2) +
        (2 * Polynomial.X + 2)

private noncomputable def progTupleIdx_runs {M : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (main : Λ) (m : Λ → TM2.Stmt (FOΓ M) Λ FOState) :
    ∀ {k : ℕ} (v : Fin k → Fin M)
      (inj : (progTupleIdx v).Label → Λ) (cont : Λ),
      (∀ lb, m (inj lb) = (progTupleIdx v).stmt inj cont lb) →
      ∀ (S : ∀ j : FOStk M, List (FOΓ M j))
        (hboundV : ∀ i : Fin k, (S (.var (v i))).length < (S .stkX).length + 1),
        S .acc = [] → S .tmp = [] → S .scrX = [] → S .scrU1 = [] →
        EvalsToInTime (mkFOTM main m).step
          ⟨some (inj (progTupleIdx v).entry), (none, none), S⟩
          (some ⟨some cont, (none, none),
            Function.update S .acc
              (List.replicate (tupleIdx (S .stkX).length (fun i => ⟨(S (.var (v i))).length, hboundV i⟩)) ())⟩)
          ((progTupleIdxPoly k).eval (S .stkX).length) := by
  intro k
  induction k with
  | zero =>
      intro v inj cont hm S _ hacc _ _ _
      have h1 := moveUnit_runs main m .acc .base (by simp) rfl rfl (inj ()) cont (hm ()) none S
      have heq : Function.update (Function.update S .acc []) .base
          (List.replicate (S .acc).length () ++ S .base) =
          Function.update S .acc (List.replicate 0 ()) := by
        simp only [hacc, List.length_nil, List.replicate_zero, List.nil_append]
        funext j
        by_cases hj : j = .base
        · subst hj; simp
        · by_cases hj2 : j = .acc
          · subst hj2; simp
          · simp [Function.update_of_ne hj, Function.update_of_ne hj2]
      rw [heq] at h1
      simpa [progTupleIdx, FOProg.entry, progTupleIdxPoly, tupleIdx, hacc] using h1
  | succ k ih =>
      cases k with
      | zero =>
          intro v inj cont hm S hboundV hacc _ _ hscr1
          have h1 := addVarToAcc_runs main m (v 0) inj cont hm S hscr1
          have heq : Function.update S .acc (List.replicate (S (.var (v 0))).length () ++ S .acc) =
              Function.update S .acc
                (List.replicate (tupleIdx (S .stkX).length (fun i => ⟨(S (.var (v i))).length, hboundV i⟩)) ()) := by
            simp [hacc, tupleIdx]
          rw [heq] at h1
          have hle : (S (.var (v 0))).length ≤ (S .stkX).length := by
            have := hboundV 0; omega
          have htb : 2 * (S (.var (v 0))).length + 2 ≤ (progTupleIdxPoly 1).eval (S .stkX).length := by
            simp only [progTupleIdxPoly, Polynomial.eval_add, Polynomial.eval_mul,
              Polynomial.eval_X, Polynomial.eval_ofNat]
            omega
          exact evalsToInTime_mono h1 htb
      | succ k =>
          intro v inj cont hm S hboundV hacc htmp hscrX hscr1
          let vInit := Fin.init v
          have hboundInit : ∀ i : Fin (k + 1), (S (.var (vInit i))).length < (S .stkX).length + 1 :=
            fun i => hboundV (Fin.castSucc i)
          have h1 := ih vInit (inj ∘ .inl ∘ .inl) (inj (.inl (.inr .toTmp)))
            (fun lb => hm (.inl (.inl lb)))
            S hboundInit hacc htmp hscrX hscr1
          let idxInit := tupleIdx (S .stkX).length (fun i => ⟨(S (.var (vInit i))).length, hboundInit i⟩)
          let S1 := Function.update S .acc (List.replicate idxInit ())
          have h2 := mulAccByN_runs main m (inj ∘ .inl ∘ .inr) (inj (.inr .copy))
            (fun lb => hm (.inl (.inr lb)))
            S1 (by simp [S1, htmp]) (by simp [S1, hscrX])
          let S2 := Function.update S1 .acc (List.replicate ((S1 .acc).length * ((S1 .stkX).length + 1)) ())
          have h3 := addVarToAcc_runs main m (v (Fin.last (k + 1))) (inj ∘ .inr) cont
            (fun lb => hm (.inr lb))
            S2 (by simp [S2, S1, hscr1])
          have hS2final :
              Function.update S2 .acc (List.replicate (S2 (.var (v (Fin.last (k + 1))))).length () ++ S2 .acc) =
              Function.update S .acc
                (List.replicate (tupleIdx (S .stkX).length (fun i => ⟨(S (.var (v i))).length, hboundV i⟩)) ()) := by
            simp only [S2, S1, Function.update_idem, Function.update_self,
              Function.update_of_ne (by simp : (FOStk.var (v (Fin.last (k + 1))) : FOStk M) ≠ .acc),
              Function.update_of_ne (by simp : (FOStk.stkX : FOStk M) ≠ .acc),
              List.length_replicate, ← List.replicate_add]
            congr 2
            change (S (.var (v (Fin.last (k + 1))))).length + idxInit * ((S .stkX).length + 1) =
              idxInit * ((S .stkX).length + 1) + (S (.var (v (Fin.last (k + 1))))).length
            omega
          rw [hS2final] at h3
          have hchain := evalsToInTime_trans (evalsToInTime_trans h1 h2) h3
          have hidx_lt : idxInit < ((S .stkX).length + 1) ^ (k + 1) := tupleIdx_lt _ _
          have hS1acc : (S1 .acc).length = idxInit := by simp [S1]
          have hS1x : (S1 .stkX).length = (S .stkX).length := by simp [S1]
          have hS2v : (S2 (.var (v (Fin.last (k + 1))))).length ≤ (S .stkX).length := by
            simp only [S2, S1,
              Function.update_of_ne (by simp : (FOStk.var (v (Fin.last (k + 1))) : FOStk M) ≠ .acc)]
            have := hboundV (Fin.last (k + 1)); omega
          have hbound :
              (progTupleIdxPoly (k + 1)).eval (S .stkX).length +
                ((S1 .acc).length * (2 * (S1 .stkX).length + 4) + 2) +
                (2 * (S2 (.var (v (Fin.last (k + 1))))).length + 2) ≤
              (progTupleIdxPoly (k + 2)).eval (S .stkX).length := by
            rw [hS1acc, hS1x]
            simp only [progTupleIdxPoly, Polynomial.eval_add, Polynomial.eval_mul,
              Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
            have hmul : idxInit * (2 * (S .stkX).length + 4) ≤
                ((S .stkX).length + 1) ^ (k + 1) * (2 * (S .stkX).length + 4) :=
              Nat.mul_le_mul_right _ (le_of_lt hidx_lt)
            omega
          exact evalsToInTime_mono hchain hbound

/-- Compile an arbitrary `FOFormula` over `extendSig binStringSig arities` into an `FOProg M`. -/
private def compileFO {arities : List ℕ} {M : ℕ} :
    ∀ {m : ℕ} (φ : FOFormula (extendSig binStringSig arities) m),
      m + φ.quantifierRank ≤ M → FOProg M
  | _, .bot, _ => .pushRes false
  | _, .eq i j, hM => .cmpEq ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  | _, .rel (.inl .lt) v, hM =>
      let i := v ⟨0, Nat.zero_lt_two⟩
      let j := v ⟨1, Nat.one_lt_two⟩
      .cmpLt ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  | _, .rel (.inl .bit) v, hM =>
      let i := v ⟨0, Nat.zero_lt_one⟩
      .lookupBit ⟨i.val, by omega⟩
  | _, .rel (.inr r) v, hM =>
      .seq
        (.seq (progSumPows (arities.take r.val))
          (.seq (progTupleIdx (fun p => ⟨(v p).val, by omega⟩)) .moveBaseToAcc))
        .lookupW
  | _, .imp φ ψ, hM =>
      have h1 : _ + φ.quantifierRank ≤ M := by
        simp only [FOFormula.quantifierRank] at hM; omega
      have h2 : _ + ψ.quantifierRank ≤ M := by
        simp only [FOFormula.quantifierRank] at hM; omega
      .seq (.seq (compileFO φ h1) (compileFO ψ h2)) .combineImp
  | m, .ex φ, hM =>
      have h1 : (m + 1) + φ.quantifierRank ≤ M := by
        simp only [FOFormula.quantifierRank] at hM; omega
      .exLoop ⟨m, by simp only [FOFormula.quantifierRank] at hM; omega⟩ (compileFO φ h1)

/-- Explicit polynomial time bound for evaluating `φ` on an input string of length `n`. -/
private noncomputable def compileFOPoly {arities : List ℕ} :
    ∀ {m : ℕ}, FOFormula (extendSig binStringSig arities) m → Polynomial ℕ
  | _, .bot => 1
  | _, .eq _ _ => 4 * Polynomial.X + 4
  | _, .rel (.inl .lt) _ => 4 * Polynomial.X + 4
  | _, .rel (.inl .bit) _ => 3 * Polynomial.X + 4
  | _, .rel (.inr r) _ =>
      progSumPowsPoly (arities.take r.val) +
        progTupleIdxPoly arities[r] +
        (tableSizePoly arities + 1) +
        (2 * tableSizePoly arities + 4)
  | _, .imp φ ψ => compileFOPoly φ + compileFOPoly ψ + 1
  | _, .ex φ => (Polynomial.X + 1) * (compileFOPoly φ + 2) + 3 * Polynomial.X + 6

/-- Boolean truth value of an `FOFormula` under a structure and assignment. -/
noncomputable def evalBool {σ : RelSig} {m : ℕ} (φ : FOFormula σ m)
    (A : RelStruct σ) (a : Fin m → A.Dom) : Bool :=
  @decide (φ.eval A a) (Classical.propDecidable _)

lemma evalBool_eq_true_iff {σ : RelSig} {m : ℕ} (φ : FOFormula σ m)
    (A : RelStruct σ) (a : Fin m → A.Dom) :
    evalBool φ A a = true ↔ φ.eval A a := by
  simp [evalBool]

private lemma decide_classical_eq_true (P : Prop) :
    @decide P (Classical.propDecidable P) = true ↔ P :=
  Iff.of_eq (@decide_eq_true_eq P (Classical.propDecidable P))

/-- Main correctness & polynomial-time theorem for compiled `FOFormula`s. -/
private noncomputable def compileFO_runs {arities : List ℕ} {M : ℕ}
    {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (main : Λ) (mf : Λ → TM2.Stmt (FOΓ M) Λ FOState) :
    ∀ {m : ℕ} (φ : FOFormula (extendSig binStringSig arities) m)
      (hM : m + φ.quantifierRank ≤ M)
      (inj : (compileFO φ hM).Label → Λ) (cont : Λ),
      (∀ lb, mf (inj lb) = (compileFO φ hM).stmt inj cont lb) →
      ∀ (x w : List Bool) (a : Fin m → Fin (x.length + 1))
        (S : ∀ k : FOStk M, List (FOΓ M k)),
        S .stkX = x → S .stkW = w →
        S .scrX = [] → S .scrW = [] → S .scrU1 = [] → S .scrU2 = [] →
        S .acc = [] → S .base = [] → S .tmp = [] →
        (∀ i : Fin m, (S (.var ⟨i.val, by omega⟩)).length = (a i).val) →
        (∀ j : Fin M, m ≤ j.val → S (.var j) = []) →
        (∀ j : Fin M, m ≤ j.val → S (.cnt j) = []) →
        EvalsToInTime (mkFOTM main mf).step
          ⟨some (inj (compileFO φ hM).entry), (none, none), S⟩
          (some ⟨some cont, (none, none),
            Function.update S .res
              (evalBool φ (extendStruct (stringStruct x) (interpOfWitness arities x.length w)) a ::
                S .res)⟩)
          ((compileFOPoly φ).eval x.length) := by
  intro m φ
  induction φ with
  | @bot m =>
      intro hM inj cont hm x w a S _ _ _ _ _ _ _ _ _ _ _ _
      have hstep : (mkFOTM main mf).step ⟨some (inj ()), (none, none), S⟩ =
          some ⟨some cont, (none, none), Function.update S .res (false :: S .res)⟩ := by
        simp only [FinTM2.step, TM2.step, mkFOTM, hm (), compileFO, FOProg.stmt, TM2.stepAux]
        rfl
      have h1 := evalsToInTime_step hstep (EvalsToInTime.refl _ _)
      have hdec : evalBool (FOFormula.bot (σ := extendSig binStringSig arities) (m := m))
          (extendStruct (stringStruct x) (interpOfWitness arities x.length w)) a = false := by
        simp only [evalBool, FOFormula.eval]
        exact @decide_eq_false _ (Classical.propDecidable _) id
      rw [hdec]
      exact evalsToInTime_mono h1 (by simp [compileFOPoly])
  | @eq m i j =>
      intro hM inj cont hm x w a S hx hw hscrX hscrW hscr1 hscr2 hacc hbase htmp hvars _ _
      let i' : Fin M := ⟨i.val, by omega⟩
      let j' : Fin M := ⟨j.val, by omega⟩
      have hrun := cmp_loop_runs main mf false i' j' inj cont
        (fun l => by simpa [compileFO] using hm l) S hscr1 hscr2
      have hdec : decide ((S (.var i')).length = (S (.var j')).length) =
          evalBool (FOFormula.eq (σ := extendSig binStringSig arities) i j)
            (extendStruct (stringStruct x) (interpOfWitness arities x.length w)) a := by
        apply Bool.eq_iff_iff.mpr
        rw [hvars i, hvars j]
        simp only [evalBool, decide_classical_eq_true, decide_eq_true_eq]
        simp only [FOFormula.eval]
        exact Fin.ext_iff.symm
      simp only [Bool.false_eq_true, ↓reduceIte, hdec] at hrun
      have hle1 : (S (.var i')).length ≤ x.length := by
        rw [hvars i]; have := (a i).isLt; omega
      have hle2 : (S (.var j')).length ≤ x.length := by
        rw [hvars j]; have := (a j).isLt; omega
      have htb : 2 * (S (.var i')).length + 2 * (S (.var j')).length + 4 ≤
          (compileFOPoly (arities := arities) (.eq i j)).eval x.length := by
        simp only [compileFOPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_ofNat]
        omega
      exact evalsToInTime_mono hrun htb
  | @rel m r v =>
      intro hM inj cont hm x w a S hx hw hscrX hscrW hscr1 hscr2 hacc hbase htmp hvars _ _
      cases r with
      | inl r₀ =>
          cases r₀ with
          | lt =>
              let i := v ⟨0, Nat.zero_lt_two⟩
              let j := v ⟨1, Nat.one_lt_two⟩
              let i' : Fin M := ⟨i.val, by omega⟩
              let j' : Fin M := ⟨j.val, by omega⟩
              have hrun := cmp_loop_runs main mf true i' j' inj cont
                (fun l => by simpa [compileFO, i, j, i', j'] using hm l) S hscr1 hscr2
              have hdec : decide ((S (.var i')).length < (S (.var j')).length) =
                  evalBool (FOFormula.rel (σ := extendSig binStringSig arities) (Sum.inl .lt) v)
                    (extendStruct (stringStruct x) (interpOfWitness arities x.length w)) a := by
                apply Bool.eq_iff_iff.mpr
                rw [hvars i, hvars j]
                simp [evalBool, FOFormula.eval, extendStruct, stringStruct, i, j]
                rfl
              simp only [↓reduceIte, hdec] at hrun
              have hle1 : (S (.var i')).length ≤ x.length := by
                rw [hvars i]; have := (a i).isLt; omega
              have hle2 : (S (.var j')).length ≤ x.length := by
                rw [hvars j]; have := (a j).isLt; omega
              have htb : 2 * (S (.var i')).length + 2 * (S (.var j')).length + 4 ≤
                  (compileFOPoly (arities := arities)
                    (.rel (Sum.inl .lt) v)).eval x.length := by
                simp only [compileFOPoly, Polynomial.eval_add, Polynomial.eval_mul,
                  Polynomial.eval_X, Polynomial.eval_ofNat]
                omega
              exact evalsToInTime_mono hrun htb
          | bit =>
              let i := v ⟨0, Nat.zero_lt_one⟩
              let i' : Fin M := ⟨i.val, by omega⟩
              have hrun := lookupBit_runs main mf i' inj cont hm S hscr1 hscrX
              have hdec : ((S .stkX)[(S (.var i')).length]? == some true) =
                  evalBool (FOFormula.rel (σ := extendSig binStringSig arities) (Sum.inl .bit) v)
                    (extendStruct (stringStruct x) (interpOfWitness arities x.length w)) a := by
                apply Bool.eq_iff_iff.mpr
                rw [hx, hvars i]
                simp only [evalBool, decide_eq_true_eq]
                change (x[(a i).val]? == some true) = true ↔
                  (if h : (a i).val < x.length then x[(a i).val] = true else False)
                by_cases hlt : (a i).val < x.length
                · rw [List.getElem?_eq_getElem hlt, dif_pos hlt]
                  cases x[(a i).val] <;> simp
                · rw [List.getElem?_eq_none (Nat.not_lt.mp hlt), dif_neg hlt]
                  simp
              rw [hdec] at hrun
              have hle : (S (.var i')).length ≤ x.length := by
                rw [hvars i]; have := (a i).isLt; omega
              have htb : 3 * (S (.var i')).length + 4 ≤
                  (compileFOPoly (arities := arities)
                    (.rel (Sum.inl .bit) v)).eval x.length := by
                simp only [compileFOPoly, Polynomial.eval_add, Polynomial.eval_mul,
                  Polynomial.eval_X, Polynomial.eval_ofNat]
                omega
              exact evalsToInTime_mono hrun htb
      | inr r =>
          let v' : Fin arities[r] → Fin M := fun p => ⟨(v p).val, by omega⟩
          have h1 := progSumPows_runs main mf (arities.take r.val)
            (inj ∘ .inl ∘ .inl) (inj (.inl (.inr (.inl (progTupleIdx v').entry))))
            (fun lb => hm (.inl (.inl lb)))
            S hacc htmp hscrX
          let S1 := Function.update S .base
            (List.replicate ((arities.take r.val).map (fun c => ((S .stkX).length + 1) ^ c)).sum () ++ S .base)
          have hS1x : S1 .stkX = x := by simp [S1, hx]
          have hboundV : ∀ p : Fin arities[r], (S1 (.var (v' p))).length < (S1 .stkX).length + 1 := by
            intro p
            rw [hS1x]
            simp only [S1, Function.update_of_ne (by simp : (FOStk.var (v' p) : FOStk M) ≠ .base),
              v', hvars (v p)]
            exact (a (v p)).isLt
          have h2 := progTupleIdx_runs main mf v'
            (inj ∘ .inl ∘ .inr ∘ .inl) (inj (.inl (.inr (.inr ()))))
            (fun lb => hm (.inl (.inr (.inl lb))))
            S1 hboundV (by simp [S1, hacc]) (by simp [S1, htmp]) (by simp [S1, hscrX]) (by simp [S1, hscr1])
          let idxVal := tupleIdx (S1 .stkX).length (fun p => ⟨(S1 (.var (v' p))).length, hboundV p⟩)
          let S2 := Function.update S1 .acc (List.replicate idxVal ())
          have h3 := moveUnit_runs main mf .base .acc (by simp) rfl rfl
            (inj (.inl (.inr (.inr ())))) (inj (.inr .loop))
            (hm (.inl (.inr (.inr ())))) none S2
          let S3 := Function.update (Function.update S2 .base []) .acc
            (List.replicate (S2 .base).length () ++ S2 .acc)
          have h4 := lookupW_runs main mf (inj ∘ .inr) cont
            (fun lb => hm (.inr lb))
            S3 (by simp [S3, S2, S1, hscrW])
          have hidxEq : idxVal = tupleIdx x.length (a ∘ v) := by
            have hgen : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂)
                (u₁ : Fin arities[r] → Fin (n₁ + 1)) (u₂ : Fin arities[r] → Fin (n₂ + 1)),
                (∀ p, (u₁ p).val = (u₂ p).val) → tupleIdx n₁ u₁ = tupleIdx n₂ u₂ := by
              rintro n₁ n₂ rfl u₁ u₂ hu
              congr 1; funext p; exact Fin.ext (hu p)
            exact hgen (S1 .stkX).length x.length (congrArg List.length hS1x) _ _ (fun p => by
              simp only [S1, Function.update_of_ne (by simp : (FOStk.var (v' p) : FOStk M) ≠ .base),
                v', hvars (v p)]
              rfl)
          have hbaseLen : (S2 .base).length = relOffset arities x.length r := by
            simp [S2, S1, hx, hbase, relOffset]
          have hS3acc : (S3 .acc).length = relOffset arities x.length r + tupleIdx x.length (a ∘ v) := by
            simp only [S3, Function.update_self, List.length_append, List.length_replicate, hbaseLen]
            simp [S2, hidxEq]
          have hS3w : S3 .stkW = w := by simp [S3, S2, S1, hw]
          have hS3res : S3 .res = S .res := by simp [S3, S2, S1]
          have hS3final :
              Function.update (Function.update S3 .acc []) .res
                (((S3 .stkW)[(S3 .acc).length]? == some true) :: S3 .res) =
              Function.update S .res
                (evalBool (FOFormula.rel (σ := extendSig binStringSig arities) (Sum.inr r) v)
                  (extendStruct (stringStruct x) (interpOfWitness arities x.length w)) a :: S .res) := by
            rw [hS3w, hS3acc, hS3res]
            have hdec : (w[relOffset arities x.length r + tupleIdx x.length (a ∘ v)]? == some true) =
                evalBool (FOFormula.rel (σ := extendSig binStringSig arities) (Sum.inr r) v)
                  (extendStruct (stringStruct x) (interpOfWitness arities x.length w)) a := by
              apply Bool.eq_iff_iff.mpr
              simp only [evalBool, decide_eq_true_eq]
              change (w[relOffset arities x.length r + tupleIdx x.length (a ∘ v)]? == some true) = true ↔
                w[relOffset arities x.length r + tupleIdx x.length (a ∘ v)]? = some true
              simp
            rw [hdec]
            funext k
            by_cases hk1 : k = .res
            · subst hk1; simp
            · by_cases hk2 : k = .acc
              · subst hk2; simp [hacc]
              · by_cases hk3 : k = .base
                · subst hk3; simp [S3, hbase]
                · simp [S3, S2, S1, Function.update_of_ne hk1, Function.update_of_ne hk2,
                    Function.update_of_ne hk3]
          change EvalsToInTime (mkFOTM main mf).step _ (some ⟨some cont, (none, none),
            Function.update (Function.update S3 .acc []) .res
              (((S3 .stkW)[(S3 .acc).length]? == some true) :: S3 .res)⟩) _ at h4
          rw [hS3final] at h4
          have hchain := evalsToInTime_trans
            (evalsToInTime_trans (evalsToInTime_trans h1 h2) h3) h4
          have hltTot : relOffset arities x.length r + tupleIdx x.length (a ∘ v) <
              totalTableSize arities x.length :=
            relOffset_add_lt_totalTableSize arities x.length r (a ∘ v)
          have htotEq : totalTableSize arities x.length = (tableSizePoly arities).eval x.length :=
            totalTableSize_eq_tableSizePoly arities x.length
          have hbound :
              (progSumPowsPoly (arities.take r.val)).eval (S .stkX).length +
                (progTupleIdxPoly arities[r]).eval (S1 .stkX).length +
                ((S2 .base).length + 1) + (2 * (S3 .acc).length + 4) ≤
              (compileFOPoly (arities := arities) (.rel (Sum.inr r) v)).eval x.length := by
            rw [hx, hS1x, hbaseLen, hS3acc]
            simp only [compileFOPoly, Polynomial.eval_add, Polynomial.eval_mul,
              Polynomial.eval_one, Polynomial.eval_ofNat]
            omega
          exact evalsToInTime_mono hchain hbound
  | @imp m φ ψ ihφ ihψ =>
      intro hM inj cont hm x w a S hx hw hscrX hscrW hscr1 hscr2 hacc hbase htmp hvars hhiV hhiC
      have hM1 : m + φ.quantifierRank ≤ M := by
        simp only [FOFormula.quantifierRank] at hM; omega
      have hM2 : m + ψ.quantifierRank ≤ M := by
        simp only [FOFormula.quantifierRank] at hM; omega
      have h1 := ihφ hM1 (inj ∘ .inl ∘ .inl) (inj (.inl (.inr (compileFO ψ hM2).entry)))
        (fun lb => hm (.inl (.inl lb)))
        x w a S hx hw hscrX hscrW hscr1 hscr2 hacc hbase htmp hvars hhiV hhiC
      let b₁ := evalBool φ (extendStruct (stringStruct x) (interpOfWitness arities x.length w)) a
      let S1 := Function.update S .res (b₁ :: S .res)
      have h2 := ihψ hM2 (inj ∘ .inl ∘ .inr) (inj (.inr ()))
        (fun lb => hm (.inl (.inr lb)))
        x w a S1
        (by simp [S1, hx]) (by simp [S1, hw]) (by simp [S1, hscrX]) (by simp [S1, hscrW])
        (by simp [S1, hscr1]) (by simp [S1, hscr2]) (by simp [S1, hacc]) (by simp [S1, hbase])
        (by simp [S1, htmp]) (fun i => by simp [S1, hvars i])
        (fun j hj => by simp [S1, hhiV j hj]) (fun j hj => by simp [S1, hhiC j hj])
      let b₂ := evalBool ψ (extendStruct (stringStruct x) (interpOfWitness arities x.length w)) a
      let S2 := Function.update S1 .res (b₂ :: S1 .res)
      have hstep : (mkFOTM main mf).step ⟨some (inj (.inr ())), (none, none), S2⟩ =
          some ⟨some cont, (none, none),
            Function.update S .res ((!b₁ || b₂) :: S .res)⟩ := by
        have hm' : mf (inj (.inr ())) = (FOProg.combineImp (M := M)).stmt (inj ∘ .inr) cont () :=
          hm (.inr ())
        simp only [FinTM2.step, TM2.step, mkFOTM, hm', FOProg.stmt, TM2.stepAux, S2, S1,
          Function.update_self, Function.update_idem, List.head?_cons, List.tail_cons,
          Option.getD_some]
        rfl
      have hdec : (!b₁ || b₂) =
          evalBool (φ.imp ψ) (extendStruct (stringStruct x) (interpOfWitness arities x.length w)) a := by
        apply Bool.eq_iff_iff.mpr
        rw [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
        have h1' : b₁ = true ↔ φ.eval (extendStruct (stringStruct x) (interpOfWitness arities x.length w)) a :=
          decide_classical_eq_true _
        have h2' : b₂ = true ↔ ψ.eval (extendStruct (stringStruct x) (interpOfWitness arities x.length w)) a :=
          decide_classical_eq_true _
        have h3' : evalBool (φ.imp ψ) (extendStruct (stringStruct x) (interpOfWitness arities x.length w)) a = true ↔
            (φ.imp ψ).eval (extendStruct (stringStruct x) (interpOfWitness arities x.length w)) a :=
          decide_classical_eq_true _
        rw [ne_eq, h1', h2', h3']
        simp only [FOFormula.eval]
        tauto
      rw [hdec] at hstep
      have h3 := evalsToInTime_step hstep (EvalsToInTime.refl _ _)
      have hchain := evalsToInTime_trans (evalsToInTime_trans h1 h2) h3
      have hbound :
          (compileFOPoly φ).eval x.length + (compileFOPoly ψ).eval x.length + 1 ≤
          (compileFOPoly (φ.imp ψ)).eval x.length := by
        simp only [compileFOPoly, Polynomial.eval_add, Polynomial.eval_one]
        omega
      exact evalsToInTime_mono hchain hbound
  | @ex m φ ihφ =>
      intro hM inj cont hm x w a S hx hw hscrX hscrW hscr1 hscr2 hacc hbase htmp hvars hhiV hhiC
      have hM1 : (m + 1) + φ.quantifierRank ≤ M := by
        simp only [FOFormula.quantifierRank] at hM; omega
      let iM : Fin M := ⟨m, by simp only [FOFormula.quantifierRank] at hM; omega⟩
      have hinitStep : (mkFOTM main mf).step ⟨some (inj (.inl .init)), (none, none), S⟩ =
          some ⟨some (inj (.inl .copyX)), (none, none),
            Function.update (Function.update S .res (false :: S .res)) (.cnt iM) [()]⟩ := by
        have hm' := hm (.inl .init)
        simp only [FinTM2.step, TM2.step, mkFOTM, hm', compileFO, FOProg.stmt, TM2.stepAux,
          Function.update_of_ne (by simp : (FOStk.cnt iM : FOStk M) ≠ .res),
          hhiC iM (le_refl m), iM]
        rfl
      let S1 := Function.update (Function.update S .res (false :: S .res)) (.cnt iM) [()]
      have hcopy := copyXToUnit_runs main mf (.cnt iM) rfl (by simp) (by simp)
        (inj (.inl .copyX)) (inj (.inl .restX))
        (hm (.inl .copyX)) S1
      let S2 := Function.update
        (Function.update (Function.update S1 .stkX []) .scrX ((S1 .stkX).reverse ++ S1 .scrX))
        (.cnt iM) (List.replicate (S1 .stkX).length () ++ S1 (.cnt iM))
      have hrestX := moveBool_runs main mf .scrX .stkX (by simp) rfl rfl
        (inj (.inl .restX)) (inj (.inl .head))
        (hm (.inl .restX)) none S2
      let S3 := Function.update (Function.update S2 .scrX []) .stkX
        (((S2 .scrX).map id).reverse ++ S2 .stkX)
      have hS3_eq : S3 = Function.update (Function.update S .res (false :: S .res)) (.cnt iM)
          (List.replicate (x.length + 1) ()) := by
        have hS1x : S1 .stkX = x := by simp [S1, hx]
        have hS1scr : S1 .scrX = [] := by simp [S1, hscrX]
        funext k
        by_cases hk1 : k = .stkX
        · subst hk1; simp [S3, S2, hS1x, hS1scr, hx]
        · by_cases hk2 : k = .scrX
          · subst hk2; simp [S3, hscrX]
          · by_cases hk3 : k = .cnt iM
            · subst hk3
              simp only [S3, S2, Function.update_of_ne hk1, Function.update_of_ne hk2,
                Function.update_self, hS1x, S1, List.replicate_succ']
            · by_cases hk4 : k = .res
              · subst hk4; simp [S3, S2, S1]
              · simp [S3, S2, S1, Function.update_of_ne hk1, Function.update_of_ne hk2,
                  Function.update_of_ne hk3, Function.update_of_ne hk4]
      have hloop : ∀ (rem k : ℕ) (hsum : k + rem = x.length + 1) (found : Bool),
          let SL := Function.update
            (Function.update
              (Function.update S .res (found :: S .res))
              (.cnt iM) (List.replicate rem ()))
            (.var iM) (List.replicate k ())
          let foundFinal : Bool := found ||
            @decide (∃ j : Fin (x.length + 1), k ≤ j.val ∧
              φ.eval (extendStruct (stringStruct x) (interpOfWitness arities x.length w)) (Fin.snoc a j))
              (Classical.propDecidable _)
          EvalsToInTime (mkFOTM main mf).step
            ⟨some (inj (.inl .head)), (none, none), SL⟩
            (some ⟨some (inj (.inl .drain)), (none, none),
              Function.update
                (Function.update
                  (Function.update S .res (foundFinal :: S .res))
                  (.cnt iM) [])
                (.var iM) (List.replicate (x.length + 1) ())⟩)
            (rem * ((compileFOPoly φ).eval x.length + 2) + 1) := by
        intro rem
        induction rem with
        | zero =>
            intro k hsum found
            have hk : k = x.length + 1 := by omega
            have hstep : (mkFOTM main mf).step
                ⟨some (inj (.inl .head)), (none, none),
                  Function.update
                    (Function.update
                      (Function.update S .res (found :: S .res))
                      (.cnt iM) (List.replicate 0 ()))
                    (.var iM) (List.replicate k ())⟩ =
                some ⟨some (inj (.inl .drain)), (none, none),
                  Function.update
                    (Function.update
                      (Function.update S .res (found :: S .res))
                      (.cnt iM) [])
                    (.var iM) (List.replicate (x.length + 1) ())⟩ := by
              have hm' := hm (.inl .head)
              simp only [FinTM2.step, TM2.step, mkFOTM, hm', compileFO, FOProg.stmt, TM2.stepAux,
                Function.update_of_ne (by simp : (FOStk.cnt iM : FOStk M) ≠ .var iM),
                Function.update_self, List.replicate_zero, List.head?_nil, List.tail_nil,
                Option.map_none, Option.isSome_none, cond_false, hk, iM]
              congr 2
              funext u
              by_cases hu1 : u = .var iM
              · subst hu1; simp [iM]
              · by_cases hu2 : u = .cnt iM
                · subst hu2; simp [iM]
                · have hu1' : u ≠ .var ⟨m, by simp only [FOFormula.quantifierRank] at hM; omega⟩ := hu1
                  have hu2' : u ≠ .cnt ⟨m, by simp only [FOFormula.quantifierRank] at hM; omega⟩ := hu2
                  simp [Function.update_of_ne hu1', Function.update_of_ne hu2']
            have hno : ¬ ∃ j : Fin (x.length + 1), k ≤ j.val ∧
                φ.eval (extendStruct (stringStruct x) (interpOfWitness arities x.length w)) (Fin.snoc a j) := by
              rintro ⟨j, hj, _⟩; have := j.isLt; omega
            have hdec0 : @decide (∃ j : Fin (x.length + 1), k ≤ j.val ∧
                φ.eval (extendStruct (stringStruct x) (interpOfWitness arities x.length w)) (Fin.snoc a j))
                (Classical.propDecidable _) = false :=
              @decide_eq_false _ (Classical.propDecidable _) hno
            simp only [hdec0, Bool.or_false, Nat.zero_mul, Nat.zero_add]
            exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
        | succ rem ih =>
            intro k hsum found
            have hklt : k < x.length + 1 := by omega
            let SL := Function.update
              (Function.update
                (Function.update S .res (found :: S .res))
                (.cnt iM) (List.replicate (rem + 1) ()))
              (.var iM) (List.replicate k ())
            let Sbody := Function.update
              (Function.update
                (Function.update S .res (found :: S .res))
                (.cnt iM) (List.replicate rem ()))
              (.var iM) (List.replicate k ())
            have hhead : (mkFOTM main mf).step ⟨some (inj (.inl .head)), (none, none), SL⟩ =
                some ⟨some (inj (.inr (compileFO φ hM1).entry)), (none, none), Sbody⟩ := by
              have hm' := hm (.inl .head)
              simp only [FinTM2.step, TM2.step, mkFOTM, hm', compileFO, FOProg.stmt, TM2.stepAux, SL,
                Function.update_of_ne (by simp : (FOStk.cnt iM : FOStk M) ≠ .var iM),
                Function.update_self, List.replicate_succ, List.head?_cons, List.tail_cons,
                Option.map_some, Option.isSome_some, cond_true, iM]
              congr 2
              funext u
              by_cases hu1 : u = .var iM
              · subst hu1; simp [Sbody, iM]
              · by_cases hu2 : u = .cnt iM
                · subst hu2; simp [Sbody, iM]
                · have hu1' : u ≠ .var ⟨m, by simp only [FOFormula.quantifierRank] at hM; omega⟩ := hu1
                  have hu2' : u ≠ .cnt ⟨m, by simp only [FOFormula.quantifierRank] at hM; omega⟩ := hu2
                  simp [Sbody, iM, Function.update_of_ne hu1', Function.update_of_ne hu2']
            let ak : Fin (m + 1) → Fin (x.length + 1) := Fin.snoc a ⟨k, hklt⟩
            have hbody := ihφ hM1 (inj ∘ .inr) (inj (.inl .after))
              (fun lb => hm (.inr lb))
              x w ak Sbody
              (by simp [Sbody, hx]) (by simp [Sbody, hw]) (by simp [Sbody, hscrX])
              (by simp [Sbody, hscrW]) (by simp [Sbody, hscr1]) (by simp [Sbody, hscr2])
              (by simp [Sbody, hacc]) (by simp [Sbody, hbase]) (by simp [Sbody, htmp])
              (fun i => by
                refine Fin.lastCases ?_ ?_ i
                · simp [Sbody, ak, iM]
                · intro j
                  have hne : (FOStk.var ⟨j.val, by omega⟩ : FOStk M) ≠ .var iM := by
                    intro h; have := congrArg Fin.val (FOStk.var.inj h); dsimp [iM] at this; omega
                  simp [Sbody, ak, Function.update_of_ne hne, hvars j])
              (fun j hj => by
                have hne : (FOStk.var j : FOStk M) ≠ .var iM := by
                  intro h; have := congrArg Fin.val (FOStk.var.inj h); dsimp [iM] at this; omega
                simp [Sbody, Function.update_of_ne hne, hhiV j (by omega)])
              (fun j hj => by
                have hne : (FOStk.cnt j : FOStk M) ≠ .cnt iM := by
                  intro h; have := congrArg Fin.val (FOStk.cnt.inj h); dsimp [iM] at this; omega
                simp [Sbody, Function.update_of_ne hne, hhiC j (by omega)])
            let bk := evalBool φ (extendStruct (stringStruct x) (interpOfWitness arities x.length w)) ak
            let Safter := Function.update Sbody .res (bk :: Sbody .res)
            let Snext := Function.update
              (Function.update
                (Function.update S .res ((found || bk) :: S .res))
                (.cnt iM) (List.replicate rem ()))
              (.var iM) (List.replicate (k + 1) ())
            have hafter : (mkFOTM main mf).step ⟨some (inj (.inl .after)), (none, none), Safter⟩ =
                some ⟨some (inj (.inl .head)), (none, none), Snext⟩ := by
              have hm' := hm (.inl .after)
              have hSbodyRes : Sbody .res = found :: S .res := by simp [Sbody]
              have hSbodyVar : Sbody (.var iM) = List.replicate k () := by simp [Sbody]
              simp only [FinTM2.step, TM2.step, mkFOTM, hm', compileFO, FOProg.stmt, TM2.stepAux,
                Safter, Function.update_self, List.head?_cons, List.tail_cons, hSbodyRes,
                Option.getD_some, Function.update_idem,
                Function.update_of_ne (by simp : (FOStk.var iM : FOStk M) ≠ .res), hSbodyVar, iM]
              congr 2
              funext u
              by_cases hu1 : u = .var iM
              · subst hu1; simp [Snext, iM, List.replicate_succ]
              · by_cases hu2 : u = .res
                · subst hu2; simp [Snext, iM]
                · by_cases hu3 : u = .cnt iM
                  · subst hu3; simp [Snext, Sbody, iM]
                  · have hu1' : u ≠ .var ⟨m, by simp only [FOFormula.quantifierRank] at hM; omega⟩ := hu1
                    have hu3' : u ≠ .cnt ⟨m, by simp only [FOFormula.quantifierRank] at hM; omega⟩ := hu3
                    simp [Snext, Sbody, iM, Function.update_of_ne hu1', Function.update_of_ne hu2,
                      Function.update_of_ne hu3']
            have hih := ih (k + 1) (by omega) (found || bk)
            have hfoundEq :
                ((found || bk) ||
                  @decide (∃ j : Fin (x.length + 1), k + 1 ≤ j.val ∧
                    φ.eval (extendStruct (stringStruct x) (interpOfWitness arities x.length w)) (Fin.snoc a j))
                    (Classical.propDecidable _)) =
                (found ||
                  @decide (∃ j : Fin (x.length + 1), k ≤ j.val ∧
                    φ.eval (extendStruct (stringStruct x) (interpOfWitness arities x.length w)) (Fin.snoc a j))
                    (Classical.propDecidable _)) := by
              rw [Bool.or_assoc]
              congr 1
              apply Bool.eq_iff_iff.mpr
              simp only [bk, ak, evalBool, Bool.or_eq_true, decide_eq_true_eq]
              constructor
              · rintro (h | ⟨j, hj, hφ⟩)
                · exact ⟨⟨k, hklt⟩, le_refl k, h⟩
                · exact ⟨j, by omega, hφ⟩
              · rintro ⟨j, hj, hφ⟩
                by_cases hjk : j.val = k
                · left
                  have hjeq : j = ⟨k, hklt⟩ := Fin.ext hjk
                  rwa [← hjeq]
                · right
                  exact ⟨j, by omega, hφ⟩
            rw [hfoundEq] at hih
            have hchain := evalsToInTime_step hhead
              (evalsToInTime_trans hbody (evalsToInTime_step hafter hih))
            have hbound :
                (compileFOPoly φ).eval x.length + (rem * ((compileFOPoly φ).eval x.length + 2) + 1 + 1) + 1 ≤
                (rem + 1) * ((compileFOPoly φ).eval x.length + 2) + 1 := by
              have : (rem + 1) * ((compileFOPoly φ).eval x.length + 2) =
                  rem * ((compileFOPoly φ).eval x.length + 2) + ((compileFOPoly φ).eval x.length + 2) := by ring
              omega
            exact evalsToInTime_mono hchain hbound
      have hloop0 := hloop (x.length + 1) 0 (by omega) false
      have hSL0 :
          Function.update
            (Function.update
              (Function.update S .res (false :: S .res))
              (.cnt iM) (List.replicate (x.length + 1) ()))
            (.var iM) (List.replicate 0 ()) = S3 := by
        rw [hS3_eq]
        funext k
        by_cases hk : k = .var iM
        · subst hk; simp [hhiV iM (le_refl m)]
        · simp [Function.update_of_ne hk]
      dsimp only at hloop0
      rw [hSL0] at hloop0
      let resEx := evalBool (FOFormula.ex φ)
        (extendStruct (stringStruct x) (interpOfWitness arities x.length w)) a
      have hfound0 :
          (false || @decide (∃ j : Fin (x.length + 1), 0 ≤ j.val ∧
            φ.eval (extendStruct (stringStruct x) (interpOfWitness arities x.length w)) (Fin.snoc a j))
            (Classical.propDecidable _)) =
          resEx := by
        apply Bool.eq_iff_iff.mpr
        simp only [resEx, evalBool, Bool.false_or, decide_classical_eq_true]
        simp only [FOFormula.eval, Nat.zero_le, true_and]
        rfl
      rw [hfound0] at hloop0
      let S4 := Function.update
        (Function.update (Function.update S .res (resEx :: S .res)) (.cnt iM) [])
        (.var iM) (List.replicate (x.length + 1) ())
      have hdrain := drainUnit_runs main mf (.var iM) rfl (inj (.inl .drain)) cont
        (hm (.inl .drain)) none S4
      have hS4final : Function.update S4 (.var iM) [] = Function.update S .res (resEx :: S .res) := by
        funext k
        by_cases hk1 : k = .var iM
        · subst hk1; simp [hhiV iM (le_refl m)]
        · by_cases hk2 : k = .cnt iM
          · subst hk2; simp [S4, hhiC iM (le_refl m)]
          · simp [S4, Function.update_of_ne hk1, Function.update_of_ne hk2]
      rw [hS4final] at hdrain
      have hchain := evalsToInTime_step hinitStep
        (evalsToInTime_trans
          (evalsToInTime_trans (evalsToInTime_trans hcopy hrestX) hloop0)
          hdrain)
      have hS1x : (S1 .stkX).length = x.length := by simp [S1, hx]
      have hS2scr : (S2 .scrX).length = x.length := by simp [S2, S1, hx, hscrX]
      have hS4v : (S4 (.var iM)).length = x.length + 1 := by simp [S4]
      have hbound :
          (S1 .stkX).length + 1 + ((S2 .scrX).length + 1) +
            ((x.length + 1) * ((compileFOPoly φ).eval x.length + 2) + 1) +
            ((S4 (.var iM)).length + 1) + 1 ≤
          (compileFOPoly (FOFormula.ex φ)).eval x.length := by
        rw [hS1x, hS2scr, hS4v]
        simp only [compileFOPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_one, Polynomial.eval_ofNat]
        omega
      exact evalsToInTime_mono hchain hbound

/-! ### Top-Level Verifier `FinTM2` Parsing `bitEncode (x, w)` and Running `compileFO` -/

private inductive TopLbl
  | parseX | parseW | revX | revW | drainX | drainW | emitOut
  deriving DecidableEq

private instance : Fintype TopLbl where
  elems := {.parseX, .parseW, .revX, .revW, .drainX, .drainW, .emitOut}
  complete := by intro x; cases x <;> simp

private lemma bitEncode_listBool_cons' (b : Bool) (l : List Bool) :
    bitEncode (b :: l) = true :: b :: false :: bitEncode l := rfl

private lemma bitEncode_listBool_nil' : bitEncode ([] : List Bool) = [] := rfl

private lemma length_bitEncode_listBool' (l : List Bool) : (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
      rw [bitEncode_listBool_cons']
      simp only [List.length_cons, ih]
      omega

private lemma length_bitEncode_pair' (x w : List Bool) :
    (bitEncode (x, w)).length = 6 * x.length + 3 * w.length + 1 := by
  change (delimit (bitEncode x) ++ bitEncode w).length = _
  rw [List.length_append, length_delimit, length_bitEncode_listBool', length_bitEncode_listBool']
  omega

/-- Every fixed sentence `φ : FOFormula (extendSig binStringSig arities) 0` induces a
polynomial-time verifiable relation `R (x, w) = decide (φ.eval (stringStruct x, interpOfWitness w))`. -/
theorem evalFO_isPolyTime {arities : List ℕ}
    (φ : FOFormula (extendSig binStringSig arities) 0) :
    IsPolyTime (fun p : List Bool × List Bool =>
      evalBool φ (extendStruct (stringStruct p.1) (interpOfWitness arities p.1.length p.2))
        Fin.elim0) := by
  let M : ℕ := φ.quantifierRank
  have hM : 0 + φ.quantifierRank ≤ M := by simp [M]
  let prog : FOProg M := compileFO φ hM
  let mf : TopLbl ⊕ prog.Label → TM2.Stmt (FOΓ M) (TopLbl ⊕ prog.Label) FOState
    | .inl .parseX =>
        .pop .inp (fun _ o => (o, none))
          (.branch (fun s => s.1 == some true)
            (.pop .inp (fun _ _ => (none, none))
              (.pop .inp (fun _ _ => (none, none))
                (.pop .inp (fun _ o => (o, none))
                  (.push .scrX (fun s => s.1.getD false)
                    (.pop .inp (fun _ _ => (none, none))
                      (.pop .inp (fun _ _ => (none, none))
                        (.load (fun _ => (none, none)) (.goto fun _ => .inl .parseX))))))))
            (.load (fun _ => (none, none)) (.goto fun _ => .inl .parseW)))
    | .inl .parseW =>
        .pop .inp (fun _ o => (o, none))
          (.branch (fun s => s.1 == some true)
            (.pop .inp (fun _ o => (o, none))
              (.push .scrW (fun s => s.1.getD false)
                (.pop .inp (fun _ _ => (none, none))
                  (.load (fun _ => (none, none)) (.goto fun _ => .inl .parseW)))))
            (.load (fun _ => (none, none)) (.goto fun _ => .inl .revX)))
    | .inl .revX => moveBoolStmt .scrX .stkX rfl rfl (.inl .revX) (.inl .revW)
    | .inl .revW => moveBoolStmt .scrW .stkW rfl rfl (.inl .revW) (.inr prog.entry)
    | .inl .drainX => drainBoolStmt .stkX rfl (.inl .drainX) (.inl .drainW)
    | .inl .drainW => drainBoolStmt .stkW rfl (.inl .drainW) (.inl .emitOut)
    | .inl .emitOut =>
        .pop .res (fun _ o => (o, none))
          (.push .out (fun s => s.1.getD false)
            (.load (fun _ => (none, none)) .halt))
    | .inr lb => prog.stmt Sum.inr (.inl .drainX) lb
  let tm : FinTM2 := mkFOTM (.inl .parseX) mf
  have hparseX : ∀ (x rest acc : List Bool) (S : ∀ k : FOStk M, List (FOΓ M k)),
      S .inp = delimit (bitEncode x) ++ rest → S .scrX = acc →
      EvalsToInTime tm.step
        ⟨some (.inl .parseX), (none, none), S⟩
        (some ⟨some (.inl .parseW), (none, none),
          Function.update (Function.update S .inp rest) .scrX (x.reverse ++ acc)⟩)
        (x.length + 1) := by
    intro x
    induction x with
    | nil =>
        intro rest acc S hinp hscr
        have hstep : tm.step ⟨some (.inl .parseX), (none, none), S⟩ =
            some ⟨some (.inl .parseW), (none, none),
              Function.update (Function.update S .inp rest) .scrX (([] : List Bool).reverse ++ acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, mkFOTM, mf, TM2.stepAux, hinp, bitEncode_listBool_nil',
            delimit, List.cons_append, List.nil_append, List.head?_cons, List.tail_cons,
            List.reverse_nil]
          change some (⟨some (.inl .parseW), (none, none), Function.update S .inp rest⟩ : tm.Cfg) = _
          congr 2
          funext k
          by_cases hk : k = .scrX
          · subst hk; simp [hscr]
          · simp [Function.update_of_ne hk]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b x ih =>
        intro rest acc S hinp hscr
        let S' := Function.update (Function.update S .inp (delimit (bitEncode x) ++ rest))
          .scrX (b :: acc)
        have hstep : tm.step ⟨some (.inl .parseX), (none, none), S⟩ =
            some ⟨some (.inl .parseX), (none, none), S'⟩ := by
          simp only [FinTM2.step, TM2.step, tm, mkFOTM, mf, TM2.stepAux, hinp, bitEncode_listBool_cons',
            delimit, List.cons_append, List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true,
            Option.getD_some, Function.update_self, Function.update_idem,
            Function.update_of_ne (by simp : (FOStk.scrX : FOStk M) ≠ .inp),
            Function.update_of_ne (by simp : (FOStk.inp : FOStk M) ≠ .scrX), hscr]
          congr 2
          funext k
          by_cases hk1 : k = .scrX
          · subst hk1; simp [S']
          · by_cases hk2 : k = .inp
            · subst hk2; simp [S']
            · simp [S', Function.update_of_ne hk1, Function.update_of_ne hk2]
        have hrest := ih rest (b :: acc) S' (by simp [S']) (by simp [S'])
        have hupd :
            Function.update (Function.update S' .inp rest) .scrX (x.reverse ++ b :: acc) =
            Function.update (Function.update S .inp rest) .scrX ((b :: x).reverse ++ acc) := by
          funext k
          by_cases hk1 : k = .scrX
          · subst hk1; simp
          · by_cases hk2 : k = .inp
            · subst hk2; simp
            · simp [S', Function.update_of_ne hk1, Function.update_of_ne hk2]
        rw [hupd] at hrest
        exact evalsToInTime_step hstep hrest
  have hparseW : ∀ (w acc : List Bool) (S : ∀ k : FOStk M, List (FOΓ M k)),
      S .inp = bitEncode w → S .scrW = acc →
      EvalsToInTime tm.step
        ⟨some (.inl .parseW), (none, none), S⟩
        (some ⟨some (.inl .revX), (none, none),
          Function.update (Function.update S .inp []) .scrW (w.reverse ++ acc)⟩)
        (w.length + 1) := by
    intro w
    induction w with
    | nil =>
        intro acc S hinp hscr
        have hstep : tm.step ⟨some (.inl .parseW), (none, none), S⟩ =
            some ⟨some (.inl .revX), (none, none),
              Function.update (Function.update S .inp []) .scrW (([] : List Bool).reverse ++ acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, mkFOTM, mf, TM2.stepAux, hinp, bitEncode_listBool_nil',
            List.head?_nil, List.tail_nil, List.reverse_nil, List.nil_append]
          change some (⟨some (.inl .revX), (none, none), Function.update S .inp []⟩ : tm.Cfg) = _
          congr 2
          funext k
          by_cases hk : k = .scrW
          · subst hk; simp [hscr]
          · simp [Function.update_of_ne hk]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b w ih =>
        intro acc S hinp hscr
        let S' := Function.update (Function.update S .inp (bitEncode w)) .scrW (b :: acc)
        have hstep : tm.step ⟨some (.inl .parseW), (none, none), S⟩ =
            some ⟨some (.inl .parseW), (none, none), S'⟩ := by
          simp only [FinTM2.step, TM2.step, tm, mkFOTM, mf, TM2.stepAux, hinp, bitEncode_listBool_cons',
            List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true, Option.getD_some,
            Function.update_self, Function.update_idem,
            Function.update_of_ne (by simp : (FOStk.scrW : FOStk M) ≠ .inp),
            Function.update_of_ne (by simp : (FOStk.inp : FOStk M) ≠ .scrW), hscr]
          congr 2
          funext k
          by_cases hk1 : k = .scrW
          · subst hk1; simp [S']
          · by_cases hk2 : k = .inp
            · subst hk2; simp [S']
            · simp [S', Function.update_of_ne hk1, Function.update_of_ne hk2]
        have hrest := ih (b :: acc) S' (by simp [S']) (by simp [S'])
        have hupd :
            Function.update (Function.update S' .inp []) .scrW (w.reverse ++ b :: acc) =
            Function.update (Function.update S .inp []) .scrW ((b :: w).reverse ++ acc) := by
          funext k
          by_cases hk1 : k = .scrW
          · subst hk1; simp
          · by_cases hk2 : k = .inp
            · subst hk2; simp
            · simp [S', Function.update_of_ne hk1, Function.update_of_ne hk2]
        rw [hupd] at hrest
        exact evalsToInTime_step hstep hrest
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := compileFOPoly φ + 3 * Polynomial.X + Polynomial.C 10
    outputsFun := fun p => by
      rcases p with ⟨x, w⟩
      let S0 : ∀ k : FOStk M, List (FOΓ M k) := (initList tm (bitEncode (x, w))).stk
      have hS0_eq : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode (x, w))) =
          ⟨some (.inl .parseX), (none, none), S0⟩ := by
        change initList tm (List.map id (bitEncode (x, w))) = _
        rw [List.map_id]; rfl
      have hS0_inp : S0 .inp = delimit (bitEncode x) ++ bitEncode w := rfl
      have hS0_other : ∀ k : FOStk M, k ≠ .inp → S0 k = [] := by
        intro k hk; simp [S0, initList, tm, mkFOTM, hk]
      have hp1 := hparseX x (bitEncode w) [] S0 hS0_inp (hS0_other .scrX (by simp))
      let S1 := Function.update (Function.update S0 .inp (bitEncode w)) .scrX (x.reverse ++ [])
      have hp2 := hparseW w [] S1 (by simp [S1]) (by simp [S1, hS0_other .scrW (by simp)])
      let S2 := Function.update (Function.update S1 .inp []) .scrW (w.reverse ++ [])
      have hp3 := moveBool_runs (.inl .parseX) mf .scrX .stkX (by simp) rfl rfl
        (.inl .revX) (.inl .revW) rfl none S2
      let S3 := Function.update (Function.update S2 .scrX []) .stkX
        (((S2 .scrX).map id).reverse ++ S2 .stkX)
      have hp4 := moveBool_runs (.inl .parseX) mf .scrW .stkW (by simp) rfl rfl
        (.inl .revW) (.inr prog.entry) rfl none S3
      let S4 := Function.update (Function.update S3 .scrW []) .stkW
        (((S3 .scrW).map id).reverse ++ S3 .stkW)
      have hS4_stkX : S4 .stkX = x := by
        simp [S4, S3, S2, S1, hS0_other .stkX (by simp)]
      have hS4_stkW : S4 .stkW = w := by
        simp [S4, S3, S2, S1, hS0_other .stkW (by simp)]
      have hS4_other : ∀ k : FOStk M, k ≠ .stkX → k ≠ .stkW → S4 k = [] := by
        intro k hk1 hk2
        by_cases hk3 : k = .scrW
        · subst hk3; simp [S4]
        · by_cases hk4 : k = .scrX
          · subst hk4; simp [S4, S3]
          · by_cases hk5 : k = .inp
            · subst hk5; simp [S4, S3, S2]
            · simp [S4, S3, S2, S1, Function.update_of_ne hk1, Function.update_of_ne hk2,
                Function.update_of_ne hk3, Function.update_of_ne hk4,
                Function.update_of_ne hk5, hS0_other k hk5]
      have hp5 := compileFO_runs (.inl .parseX) mf φ hM Sum.inr (.inl .drainX)
        (fun _ => rfl) x w Fin.elim0 S4
        hS4_stkX hS4_stkW
        (hS4_other .scrX (by simp) (by simp))
        (hS4_other .scrW (by simp) (by simp))
        (hS4_other .scrU1 (by simp) (by simp))
        (hS4_other .scrU2 (by simp) (by simp))
        (hS4_other .acc (by simp) (by simp))
        (hS4_other .base (by simp) (by simp))
        (hS4_other .tmp (by simp) (by simp))
        (fun i => Fin.elim0 i)
        (fun j _ => hS4_other (.var j) (by simp) (by simp))
        (fun j _ => hS4_other (.cnt j) (by simp) (by simp))
      let outB : Bool := evalBool φ
        (extendStruct (stringStruct x) (interpOfWitness arities x.length w)) Fin.elim0
      let S5 := Function.update S4 .res (outB :: S4 .res)
      have hp6 := drainBool_runs (.inl .parseX) mf .stkX rfl (.inl .drainX) (.inl .drainW) rfl none S5
      let S6 := Function.update S5 .stkX []
      have hp7 := drainBool_runs (.inl .parseX) mf .stkW rfl (.inl .drainW) (.inl .emitOut) rfl none S6
      let S7 := Function.update S6 .stkW []
      have hp8 : EvalsToInTime tm.step
          ⟨some (.inl .emitOut), (none, none), S7⟩
          (some (haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode outB)))) 1 := by
        have hstep : tm.step ⟨some (.inl .emitOut), (none, none), S7⟩ =
            some (haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode outB))) := by
          have hS7res : S7 .res = [outB] := by
            simp [S7, S6, S5, hS4_other .res (by simp) (by simp)]
          have hS7out : S7 .out = [] := by
            simp [S7, S6, S5, hS4_other .out (by simp) (by simp)]
          simp only [FinTM2.step, TM2.step, tm, mkFOTM, mf, TM2.stepAux, hS7res, List.head?_cons,
            List.tail_cons, Option.getD_some,
            Function.update_of_ne (by simp : (FOStk.out : FOStk M) ≠ .res), hS7out]
          change some (⟨none, (none, none), _⟩ : tm.Cfg) = some (⟨none, (none, none), _⟩ : tm.Cfg)
          congr 2
          funext k
          by_cases hk1 : k = .out
          · subst hk1; rfl
          · by_cases hk2 : k = .res
            · subst hk2; simp [tm]
            · by_cases hk3 : k = .stkW
              · subst hk3; simp [S7, tm]
              · by_cases hk4 : k = .stkX
                · subst hk4; simp [S7, S6, tm]
                · simp [S7, S6, S5, tm, hk1,
                    Function.update_of_ne hk2, Function.update_of_ne hk3, Function.update_of_ne hk4,
                    hS4_other k hk4 hk3]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
      have hchain := evalsToInTime_trans
        (evalsToInTime_trans
          (evalsToInTime_trans
            (evalsToInTime_trans
              (evalsToInTime_trans
                (evalsToInTime_trans (evalsToInTime_trans hp1 hp2) hp3) hp4) hp5) hp6) hp7) hp8
      rw [← hS0_eq] at hchain
      have hS2scrX : (S2 .scrX).length = x.length := by simp [S2, S1]
      have hS3scrW : (S3 .scrW).length = w.length := by simp [S3, S2]
      have hS5x : (S5 .stkX).length = x.length := by simp [S5, hS4_stkX]
      have hS6w : (S6 .stkW).length = w.length := by simp [S6, S5, hS4_stkW]
      have hlenPair : (bitEncode (x, w)).length = 6 * x.length + 3 * w.length + 1 :=
        length_bitEncode_pair' x w
      have hmono := poly_eval_mono (compileFOPoly φ) (show x.length ≤ (bitEncode (x, w)).length by omega)
      have hbound :
          x.length + 1 + (w.length + 1) + ((S2 .scrX).length + 1) + ((S3 .scrW).length + 1) +
            (compileFOPoly φ).eval x.length + ((S5 .stkX).length + 1) + ((S6 .stkW).length + 1) + 1 ≤
          (compileFOPoly φ + 3 * Polynomial.X + Polynomial.C 10).eval (bitEncode (x, w)).length := by
        rw [hS2scrX, hS3scrW, hS5x, hS6w]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
          Polynomial.eval_ofNat]
        omega
      exact evalsToInTime_mono hchain hbound }⟩

/-- **Fagin's Theorem (Direction 1): `ESO ⊆ NP`**.
Every decision problem definable by an existential second-order sentence over `binStringSig`
belongs to `ComplexityTheory.NP`. -/
theorem eso_subset_NP : ESOClass ⊆ NP := by
  rintro L ⟨⟨arities, φ⟩, hL⟩
  let R : List Bool × List Bool → Bool := fun p =>
    evalBool φ (extendStruct (stringStruct p.1) (interpOfWitness arities p.1.length p.2))
      Fin.elim0
  refine ⟨tableSizePoly arities, R, evalFO_isPolyTime φ, fun x => ?_⟩
  rw [hL x]
  simp only [ESOSentence.eval, R, evalBool_eq_true_iff]
  constructor
  · rintro ⟨I, hI⟩
    let I' : ∀ r : Fin arities.length, (Fin arities[r] → Fin (x.length + 1)) → Prop := I
    refine ⟨witnessOfInterp arities x.length I', ?_, ?_⟩
    · rw [length_witnessOfInterp arities x.length I', totalTableSize_eq_tableSizePoly]
    · have hrt := interpOfWitness_witnessOfInterp arities x.length I'
      change φ.eval (extendStruct (stringStruct x) (interpOfWitness arities x.length (witnessOfInterp arities x.length I'))) Fin.elim0
      rwa [hrt]
  · rintro ⟨w, _, hw⟩
    exact ⟨interpOfWitness arities x.length w, hw⟩

end ESOSubsetNP

/-!
## Section 4: Direction 2 — `NP ⊆ ESO`

Given any decision problem `L ∈ NP` with polynomial witness bound `p : Polynomial ℕ` and
polynomial-time `FinTM2` verifier `M` computing `R : List Bool × List Bool → Bool`, we construct
an explicit `ESOSentence binStringSig` `ψ_L` such that
`∀ x : List Bool, L x = true ↔ ψ_L.eval (stringStruct x)`.

The proof proceeds in four clean stages:
- **4A**: Decompose any `M : FinTM2` into atomic **micro-steps** (`microStep M`) where each step
  executes a single `push`/`peek`/`pop`/`load`/`branch`/`goto`/`halt` instruction (altering at most
  one stack by height `±1`) and stutters once halted, and prove that all reachable stack symbols
  lie in a finite set `reachSyms M k`.
- **4B**: Build first-order `d`-tuple arithmetic over `Fin (n + 1)` (`<`, `=`, `0`, `max`, `Succ`,
  plus existentially quantified `Add` and `Mul` relations, constants, and polynomial evaluation),
  and prove that for any polynomial `Q : Polynomial ℕ` there exists `d ≥ 1` with
  `∀ n ≥ 1, Q.eval n < (n + 1) ^ d`.
- **4C**: Encode a polynomial-length witness `w` and the entire micro-step computation tableau of
  `M` on `bitEncode (x, w)` (indexing each stack bottom-up so `push`/`pop` never shift existing
  cells) as an `ESOSentence binStringSig`.
- **4D**: Prove completeness (from an accepting witness `w`) and soundness (by induction on time
  `t < (n + 1) ^ d`), handling `x = []` separately via `∀ u v, u = v`.
-/

section NPSubsetESO

/-! ### 4A. Micro-Step Decomposition and Finite Reachable Alphabets for `FinTM2` -/

/-- Locations (sub-statement paths) inside a `TM2.Stmt`. -/
private def StmtLoc {K : Type} {Γ : K → Type} {Λ σ : Type} :
    TM2.Stmt Γ Λ σ → Type
  | .push _ _ q => Unit ⊕ StmtLoc q
  | .peek _ _ q => Unit ⊕ StmtLoc q
  | .pop _ _ q => Unit ⊕ StmtLoc q
  | .load _ q => Unit ⊕ StmtLoc q
  | .branch _ q₁ q₂ => Unit ⊕ (StmtLoc q₁ ⊕ StmtLoc q₂)
  | .goto _ => Unit
  | .halt => Unit

@[instance_reducible]
private def stmtLocFintype {K : Type} {Γ : K → Type} {Λ σ : Type} :
    ∀ q : TM2.Stmt Γ Λ σ, Fintype (StmtLoc q)
  | .push _ _ q => @instFintypeSum Unit (StmtLoc q) inferInstance (stmtLocFintype q)
  | .peek _ _ q => @instFintypeSum Unit (StmtLoc q) inferInstance (stmtLocFintype q)
  | .pop _ _ q => @instFintypeSum Unit (StmtLoc q) inferInstance (stmtLocFintype q)
  | .load _ q => @instFintypeSum Unit (StmtLoc q) inferInstance (stmtLocFintype q)
  | .branch _ q₁ q₂ =>
      @instFintypeSum Unit (StmtLoc q₁ ⊕ StmtLoc q₂) inferInstance
        (@instFintypeSum (StmtLoc q₁) (StmtLoc q₂) (stmtLocFintype q₁) (stmtLocFintype q₂))
  | .goto _ => (inferInstance : Fintype Unit)
  | .halt => (inferInstance : Fintype Unit)

@[instance_reducible]
private def stmtLocDecidableEq {K : Type} {Γ : K → Type} {Λ σ : Type} :
    ∀ q : TM2.Stmt Γ Λ σ, DecidableEq (StmtLoc q)
  | .push _ _ q => @instDecidableEqSum Unit (StmtLoc q) inferInstance (stmtLocDecidableEq q)
  | .peek _ _ q => @instDecidableEqSum Unit (StmtLoc q) inferInstance (stmtLocDecidableEq q)
  | .pop _ _ q => @instDecidableEqSum Unit (StmtLoc q) inferInstance (stmtLocDecidableEq q)
  | .load _ q => @instDecidableEqSum Unit (StmtLoc q) inferInstance (stmtLocDecidableEq q)
  | .branch _ q₁ q₂ =>
      @instDecidableEqSum Unit (StmtLoc q₁ ⊕ StmtLoc q₂) inferInstance
        (@instDecidableEqSum (StmtLoc q₁) (StmtLoc q₂)
          (stmtLocDecidableEq q₁) (stmtLocDecidableEq q₂))
  | .goto _ => (inferInstance : DecidableEq Unit)
  | .halt => (inferInstance : DecidableEq Unit)

/-- Entry location of a `TM2.Stmt`. -/
private def stmtEntry {K : Type} {Γ : K → Type} {Λ σ : Type} :
    ∀ q : TM2.Stmt Γ Λ σ, StmtLoc q
  | .push _ _ _ => .inl ()
  | .peek _ _ _ => .inl ()
  | .pop _ _ _ => .inl ()
  | .load _ _ => .inl ()
  | .branch _ _ _ => .inl ()
  | .goto _ => ()
  | .halt => ()

/-- Maximum number of atomic instructions executed along any path of a `TM2.Stmt`. -/
private def stmtDepth {K : Type} {Γ : K → Type} {Λ σ : Type} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtDepth q
  | .peek _ _ q => 1 + stmtDepth q
  | .pop _ _ q => 1 + stmtDepth q
  | .load _ q => 1 + stmtDepth q
  | .branch _ q₁ q₂ => 1 + max (stmtDepth q₁) (stmtDepth q₂)
  | .goto _ => 1
  | .halt => 1

/-- Flat atomic micro-instruction extracted from a `TM2.Stmt` node. -/
private inductive MicroAction (M : FinTM2) (L : Type) : Type
  | push (k : M.K) (f : M.σ → M.Γ k) (next : L)
  | peek (k : M.K) (f : M.σ → Option (M.Γ k) → M.σ) (next : L)
  | pop (k : M.K) (f : M.σ → Option (M.Γ k) → M.σ) (next : L)
  | load (f : M.σ → M.σ) (next : L)
  | branch (f : M.σ → Bool) (nextT nextF : L)
  | goto (f : M.σ → M.Λ)
  | halt

/-- Extract the atomic `MicroAction` at location `loc` of `q`, given an embedding into `L`. -/
private def stmtAction {M : FinTM2} {L : Type} :
    ∀ (q : TM2.Stmt M.Γ M.Λ M.σ), (StmtLoc q → L) → StmtLoc q → MicroAction M L
  | .push k f q', emb, .inl () => .push k f (emb (.inr (stmtEntry q')))
  | .push _ _ q', emb, .inr loc => stmtAction q' (emb ∘ .inr) loc
  | .peek k f q', emb, .inl () => .peek k f (emb (.inr (stmtEntry q')))
  | .peek _ _ q', emb, .inr loc => stmtAction q' (emb ∘ .inr) loc
  | .pop k f q', emb, .inl () => .pop k f (emb (.inr (stmtEntry q')))
  | .pop _ _ q', emb, .inr loc => stmtAction q' (emb ∘ .inr) loc
  | .load f q', emb, .inl () => .load f (emb (.inr (stmtEntry q')))
  | .load _ q', emb, .inr loc => stmtAction q' (emb ∘ .inr) loc
  | .branch f q₁ q₂, emb, .inl () =>
      .branch f (emb (.inr (.inl (stmtEntry q₁)))) (emb (.inr (.inr (stmtEntry q₂))))
  | .branch _ q₁ _, emb, .inr (.inl loc) => stmtAction q₁ (emb ∘ .inr ∘ .inl) loc
  | .branch _ _ q₂, emb, .inr (.inr loc) => stmtAction q₂ (emb ∘ .inr ∘ .inr) loc
  | .goto f, _, () => .goto f
  | .halt, _, () => .halt

/-- Micro-step control label: `none` means halted, `some ⟨l, loc⟩` points inside `M.m l`. -/
private abbrev MicroLabel (M : FinTM2) : Type :=
  Option (Σ l : M.Λ, StmtLoc (M.m l))

@[instance_reducible]
private noncomputable def microLabelFintype (M : FinTM2) : Fintype (MicroLabel M) :=
  letI := M.ΛFin
  letI : ∀ l : M.Λ, Fintype (StmtLoc (M.m l)) := fun l => stmtLocFintype (M.m l)
  inferInstance

@[instance_reducible]
private noncomputable def microLabelDecidableEq (M : FinTM2) : DecidableEq (MicroLabel M) :=
  letI := Classical.decEq M.Λ
  letI : ∀ l : M.Λ, DecidableEq (StmtLoc (M.m l)) := fun l => stmtLocDecidableEq (M.m l)
  inferInstance

/-- Atomic action executed at a non-halted micro-label `s`. -/
private def microAction (M : FinTM2) (s : Σ l : M.Λ, StmtLoc (M.m l)) :
    MicroAction M (MicroLabel M) :=
  stmtAction (M.m s.1) (fun loc => some ⟨s.1, loc⟩) s.2

/-- Micro-step machine configuration. -/
private structure MicroCfg (M : FinTM2) where
  l : MicroLabel M
  var : M.σ
  stk : ∀ k : M.K, List (M.Γ k)

/-- Embed a macro-level `M.Cfg` into `MicroCfg M`. -/
private def toMicroCfg (M : FinTM2) (c : M.Cfg) : MicroCfg M where
  l := c.l.map fun l => ⟨l, stmtEntry (M.m l)⟩
  var := c.var
  stk := c.stk

/-- Execute one atomic micro-step (stuttering on `l = none`). -/
private def microStep (M : FinTM2) (c : MicroCfg M) : MicroCfg M :=
  letI := M.kDecidableEq
  match c.l with
  | none => c
  | some s =>
      match microAction M s with
      | .push k f next =>
          { l := next, var := c.var, stk := Function.update c.stk k (f c.var :: c.stk k) }
      | .peek k f next =>
          { l := next, var := f c.var (c.stk k).head?, stk := c.stk }
      | .pop k f next =>
          { l := next, var := f c.var (c.stk k).head?,
            stk := Function.update c.stk k (c.stk k).tail }
      | .load f next =>
          { l := next, var := f c.var, stk := c.stk }
      | .branch f nextT nextF =>
          { l := if f c.var then nextT else nextF, var := c.var, stk := c.stk }
      | .goto f =>
          { l := some ⟨f c.var, stmtEntry (M.m (f c.var))⟩, var := c.var, stk := c.stk }
      | .halt =>
          { l := none, var := c.var, stk := c.stk }

private lemma microStep_halted (M : FinTM2) (v : M.σ) (S : ∀ k : M.K, List (M.Γ k)) :
    microStep M ⟨none, v, S⟩ = ⟨none, v, S⟩ := rfl

private lemma iterate_microStep_halted (M : FinTM2) (v : M.σ) (S : ∀ k : M.K, List (M.Γ k)) :
    ∀ t : ℕ, (microStep M)^[t] ⟨none, v, S⟩ = ⟨none, v, S⟩
  | 0 => rfl
  | t + 1 => by
      rw [Function.iterate_succ_apply, microStep_halted]
      exact iterate_microStep_halted M v S t

/-- Every `TM2.stepAux q v S` is simulated in `≤ stmtDepth q` micro-steps. -/
private lemma stmt_microStep_sim (M : FinTM2) :
    ∀ (q : TM2.Stmt M.Γ M.Λ M.σ) (emb : StmtLoc q → Σ l : M.Λ, StmtLoc (M.m l)),
      (∀ loc, microAction M (emb loc) = stmtAction q (fun loc' => some (emb loc')) loc) →
      ∀ (v : M.σ) (S : ∀ k : M.K, List (M.Γ k)),
        ∃ t : ℕ, t ≤ stmtDepth q ∧
          (microStep M)^[t] ⟨some (emb (stmtEntry q)), v, S⟩ =
            toMicroCfg M (@TM2.stepAux M.K M.Γ M.Λ M.σ M.kDecidableEq q v S) := by
  intro q
  induction q with
  | push k f q' ih =>
      intro emb hemb v S
      let _ := M.kDecidableEq
      have hstep : microStep M ⟨some (emb (.inl ())), v, S⟩ =
          ⟨some (emb (.inr (stmtEntry q'))), v, Function.update S k (f v :: S k)⟩ := by
        simp [microStep, hemb (.inl ()), stmtAction]
      obtain ⟨t, ht, hsim⟩ := ih (emb ∘ .inr) (fun loc => hemb (.inr loc)) v
        (Function.update S k (f v :: S k))
      refine ⟨t + 1, by simp only [stmtDepth]; omega, ?_⟩
      rw [Function.iterate_succ_apply]
      change (microStep M)^[t] (microStep M ⟨some (emb (.inl ())), v, S⟩) = _
      rw [hstep]
      exact hsim
  | peek k f q' ih =>
      intro emb hemb v S
      have hstep : microStep M ⟨some (emb (.inl ())), v, S⟩ =
          ⟨some (emb (.inr (stmtEntry q'))), f v (S k).head?, S⟩ := by
        simp [microStep, hemb (.inl ()), stmtAction]
      obtain ⟨t, ht, hsim⟩ := ih (emb ∘ .inr) (fun loc => hemb (.inr loc)) (f v (S k).head?) S
      refine ⟨t + 1, by simp only [stmtDepth]; omega, ?_⟩
      rw [Function.iterate_succ_apply]
      change (microStep M)^[t] (microStep M ⟨some (emb (.inl ())), v, S⟩) = _
      rw [hstep]
      exact hsim
  | pop k f q' ih =>
      intro emb hemb v S
      let _ := M.kDecidableEq
      have hstep : microStep M ⟨some (emb (.inl ())), v, S⟩ =
          ⟨some (emb (.inr (stmtEntry q'))), f v (S k).head?, Function.update S k (S k).tail⟩ := by
        simp [microStep, hemb (.inl ()), stmtAction]
      obtain ⟨t, ht, hsim⟩ := ih (emb ∘ .inr) (fun loc => hemb (.inr loc))
        (f v (S k).head?) (Function.update S k (S k).tail)
      refine ⟨t + 1, by simp only [stmtDepth]; omega, ?_⟩
      rw [Function.iterate_succ_apply]
      change (microStep M)^[t] (microStep M ⟨some (emb (.inl ())), v, S⟩) = _
      rw [hstep]
      exact hsim
  | load f q' ih =>
      intro emb hemb v S
      have hstep : microStep M ⟨some (emb (.inl ())), v, S⟩ =
          ⟨some (emb (.inr (stmtEntry q'))), f v, S⟩ := by
        simp [microStep, hemb (.inl ()), stmtAction]
      obtain ⟨t, ht, hsim⟩ := ih (emb ∘ .inr) (fun loc => hemb (.inr loc)) (f v) S
      refine ⟨t + 1, by simp only [stmtDepth]; omega, ?_⟩
      rw [Function.iterate_succ_apply]
      change (microStep M)^[t] (microStep M ⟨some (emb (.inl ())), v, S⟩) = _
      rw [hstep]
      exact hsim
  | branch f q₁ q₂ ih₁ ih₂ =>
      intro emb hemb v S
      cases hfv : f v with
      | true =>
          have hstep : microStep M ⟨some (emb (.inl ())), v, S⟩ =
              ⟨some (emb (.inr (.inl (stmtEntry q₁)))), v, S⟩ := by
            simp [microStep, hemb (.inl ()), stmtAction, hfv]
          obtain ⟨t, ht, hsim⟩ := ih₁ (emb ∘ .inr ∘ .inl) (fun loc => hemb (.inr (.inl loc))) v S
          refine ⟨t + 1, by simp only [stmtDepth]; omega, ?_⟩
          rw [Function.iterate_succ_apply]
          change (microStep M)^[t] (microStep M ⟨some (emb (.inl ())), v, S⟩) = _
          rw [hstep]
          simp only [TM2.stepAux, hfv, cond_true]
          exact hsim
      | false =>
          have hstep : microStep M ⟨some (emb (.inl ())), v, S⟩ =
              ⟨some (emb (.inr (.inr (stmtEntry q₂)))), v, S⟩ := by
            simp [microStep, hemb (.inl ()), stmtAction, hfv]
          obtain ⟨t, ht, hsim⟩ := ih₂ (emb ∘ .inr ∘ .inr) (fun loc => hemb (.inr (.inr loc))) v S
          refine ⟨t + 1, by simp only [stmtDepth]; omega, ?_⟩
          rw [Function.iterate_succ_apply]
          change (microStep M)^[t] (microStep M ⟨some (emb (.inl ())), v, S⟩) = _
          rw [hstep]
          simp only [TM2.stepAux, hfv, cond_false]
          exact hsim
  | goto f =>
      intro emb hemb v S
      refine ⟨1, le_refl 1, ?_⟩
      simp only [Function.iterate_one, stmtEntry, microStep, hemb (), stmtAction, toMicroCfg,
        TM2.stepAux, Option.map_some]
  | halt =>
      intro emb hemb v S
      refine ⟨1, le_refl 1, ?_⟩
      simp only [Function.iterate_one, stmtEntry, microStep, hemb (), stmtAction, toMicroCfg,
        TM2.stepAux, Option.map_none]

/-- Maximum `stmtDepth` over all labels of `M`. -/
private noncomputable def maxStmtDepth (M : FinTM2) : ℕ :=
  letI := M.ΛFin
  Finset.univ.sup (fun l : M.Λ => stmtDepth (M.m l))

private lemma stmtDepth_le_maxStmtDepth (M : FinTM2) (l : M.Λ) :
    stmtDepth (M.m l) ≤ maxStmtDepth M := by
  let _ := M.ΛFin
  exact Finset.le_sup (f := fun l : M.Λ => stmtDepth (M.m l)) (Finset.mem_univ l)

/-- Multi-step forward simulation: any `s` macro-steps of `M` are simulated in
`≤ s * maxStmtDepth M` micro-steps. -/
private lemma microStep_simulates_macro (M : FinTM2) :
    ∀ (s : ℕ) (c c' : M.Cfg),
      (flip bind M.step)^[s] (some c) = some c' →
      ∃ t : ℕ, t ≤ s * maxStmtDepth M ∧
        (microStep M)^[t] (toMicroCfg M c) = toMicroCfg M c' := by
  intro s
  induction s with
  | zero =>
      intro c c' h
      simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
      subst h
      exact ⟨0, Nat.zero_le _, rfl⟩
  | succ s ih =>
      intro c c' h
      rw [Function.iterate_succ_apply] at h
      change (flip bind M.step)^[s] (M.step c) = some c' at h
      rcases c with ⟨cl, cv, cS⟩
      cases cl with
      | none =>
          have hstep : M.step ⟨none, cv, cS⟩ = none := rfl
          rw [hstep, iterate_bind_none] at h
          cases h
      | some l =>
          let c1 : M.Cfg := @TM2.stepAux M.K M.Γ M.Λ M.σ M.kDecidableEq (M.m l) cv cS
          have hstep : M.step ⟨some l, cv, cS⟩ = some c1 := rfl
          rw [hstep] at h
          obtain ⟨t₁, ht₁, hsim₁⟩ := stmt_microStep_sim M (M.m l) (fun loc => ⟨l, loc⟩)
            (fun _ => rfl) cv cS
          obtain ⟨t₂, ht₂, hsim₂⟩ := ih c1 c' h
          have hdepth := stmtDepth_le_maxStmtDepth M l
          refine ⟨t₁ + t₂, ?_, ?_⟩
          · calc t₁ + t₂ ≤ maxStmtDepth M + s * maxStmtDepth M := by omega
              _ = (s + 1) * maxStmtDepth M := by ring
          · rw [Nat.add_comm, Function.iterate_add_apply]
            change (microStep M)^[t₂] ((microStep M)^[t₁] ⟨some ⟨l, stmtEntry (M.m l)⟩, cv, cS⟩) = _
            rw [hsim₁]
            exact hsim₂

/-- If `M` halts on `c` in `≤ B` macro-steps with final configuration `c'` (`c'.l = none`),
then iterating `microStep M` for ANY `T ≥ B * maxStmtDepth M` lands on `toMicroCfg M c'`. -/
private lemma microStep_reaches_halted (M : FinTM2) {c c' : M.Cfg} {B : ℕ}
    (heval : EvalsToInTime M.step c (some c') B) (hhalt : c'.l = none)
    {T : ℕ} (hT : B * maxStmtDepth M ≤ T) :
    (microStep M)^[T] (toMicroCfg M c) = toMicroCfg M c' := by
  obtain ⟨t, ht, hsim⟩ := microStep_simulates_macro M heval.steps c c' heval.evals_in_steps
  have htT : t ≤ T := le_trans ht (le_trans (Nat.mul_le_mul_right _ heval.steps_le_m) hT)
  have hsplit : T = (T - t) + t := by omega
  rw [hsplit, Function.iterate_add_apply, hsim]
  have hto' : toMicroCfg M c' = ⟨none, c'.var, c'.stk⟩ := by
    simp [toMicroCfg, hhalt]
  rw [hto']
  exact iterate_microStep_halted M c'.var c'.stk (T - t)

/-- Each micro-step grows every stack by at most 1. -/
private lemma microStep_stk_length_le (M : FinTM2) (c : MicroCfg M) (k : M.K) :
    ((microStep M c).stk k).length ≤ (c.stk k).length + 1 := by
  let _ := M.kDecidableEq
  cases hcl : c.l with
  | none =>
      simp [microStep, hcl]
  | some s =>
      simp only [microStep, hcl]
      cases microAction M s with
      | push k' f next =>
          by_cases hk : k = k'
          · subst hk; simp
          · simp [Function.update_of_ne hk]
      | peek k' f next => simp
      | pop k' f next =>
          by_cases hk : k = k'
          · subst hk; simp; omega
          · simp [Function.update_of_ne hk]
      | load f next => simp
      | branch f nextT nextF => simp
      | goto f => simp
      | halt => simp

private lemma iterate_microStep_stk_length_le (M : FinTM2) (c : MicroCfg M) (k : M.K) :
    ∀ t : ℕ, (((microStep M)^[t] c).stk k).length ≤ (c.stk k).length + t
  | 0 => by simp
  | t + 1 => by
      rw [Function.iterate_succ_apply']
      have h1 := microStep_stk_length_le M ((microStep M)^[t] c) k
      have h2 := iterate_microStep_stk_length_le M c k t
      omega

/-- All symbols pushed onto stack `k` by any `.push k f _` sub-statement of `q`. -/
private noncomputable def stmtPushedSyms (M : FinTM2) (k : M.K) :
    TM2.Stmt M.Γ M.Λ M.σ → Finset (M.Γ k) :=
  letI := M.kDecidableEq
  letI := M.σFin
  letI := Classical.decEq (M.Γ k)
  fun q => match q with
  | .push k' f q' =>
      (if h : k' = k then Finset.univ.image (fun v : M.σ => h ▸ f v) else ∅) ∪
        stmtPushedSyms M k q'
  | .peek _ _ q' => stmtPushedSyms M k q'
  | .pop _ _ q' => stmtPushedSyms M k q'
  | .load _ q' => stmtPushedSyms M k q'
  | .branch _ q₁ q₂ => stmtPushedSyms M k q₁ ∪ stmtPushedSyms M k q₂
  | .goto _ => ∅
  | .halt => ∅

private lemma stmtAction_push_mem (M : FinTM2) {L : Type} :
    ∀ (q : TM2.Stmt M.Γ M.Λ M.σ) (emb : StmtLoc q → L) (loc : StmtLoc q)
      (k : M.K) (f : M.σ → M.Γ k) (next : L),
      stmtAction q emb loc = .push k f next →
      ∀ v : M.σ, f v ∈ stmtPushedSyms M k q := by
  intro q
  induction q with
  | push k' f' q' ih =>
      intro emb loc k f next hact v
      cases loc with
      | inl u =>
          cases u
          simp only [stmtAction] at hact
          injection hact with hk hf _
          subst hk
          have hfv : f v = f' v := (congrFun (eq_of_heq hf) v).symm
          rw [hfv]
          let _ := M.kDecidableEq
          let _ := M.σFin
          let _ := Classical.decEq (M.Γ k')
          simp only [stmtPushedSyms, ↓reduceDIte, Finset.mem_union, Finset.mem_image,
            Finset.mem_univ, true_and]
          exact Or.inl ⟨v, rfl⟩
      | inr loc' =>
          have hmem := ih (emb ∘ .inr) loc' k f next hact v
          let _ := M.kDecidableEq
          let _ := M.σFin
          let _ := Classical.decEq (M.Γ k)
          simp only [stmtPushedSyms, Finset.mem_union]
          exact Or.inr hmem
  | peek k' f' q' ih =>
      intro emb loc k f next hact v
      cases loc with
      | inl u => cases u; simp [stmtAction] at hact
      | inr loc' => exact ih (emb ∘ .inr) loc' k f next hact v
  | pop k' f' q' ih =>
      intro emb loc k f next hact v
      cases loc with
      | inl u => cases u; simp [stmtAction] at hact
      | inr loc' => exact ih (emb ∘ .inr) loc' k f next hact v
  | load f' q' ih =>
      intro emb loc k f next hact v
      cases loc with
      | inl u => cases u; simp [stmtAction] at hact
      | inr loc' => exact ih (emb ∘ .inr) loc' k f next hact v
  | branch f' q₁ q₂ ih₁ ih₂ =>
      intro emb loc k f next hact v
      cases loc with
      | inl u => cases u; simp [stmtAction] at hact
      | inr loc' =>
          let _ := Classical.decEq (M.Γ k)
          cases loc' with
          | inl loc₁ =>
              simp only [stmtPushedSyms, Finset.mem_union]
              exact Or.inl (ih₁ (emb ∘ .inr ∘ .inl) loc₁ k f next hact v)
          | inr loc₂ =>
              simp only [stmtPushedSyms, Finset.mem_union]
              exact Or.inr (ih₂ (emb ∘ .inr ∘ .inr) loc₂ k f next hact v)
  | goto f' =>
      intro emb loc k f next hact
      cases loc; simp [stmtAction] at hact
  | halt =>
      intro emb loc k f next hact
      cases loc; simp [stmtAction] at hact

/-- Finite reachable alphabet on stack `k` of `M`, guaranteed to include all input symbols on
`M.k₀`, both output Boolean symbols on `M.k₁` (via `outA`), and every pushed symbol. -/
private noncomputable def reachSyms (M : FinTM2) (outA : M.Γ M.k₁ ≃ Bool) (k : M.K) :
    Finset (M.Γ k) :=
  letI := M.kDecidableEq
  letI := M.ΛFin
  letI := M.Γk₀Fin
  letI := Classical.decEq (M.Γ k)
  (if h : k = M.k₀ then Finset.univ.image (fun a : M.Γ M.k₀ => h ▸ a) else ∅) ∪
  (if h : k = M.k₁ then Finset.univ.image (fun b : Bool => h ▸ outA.invFun b) else ∅) ∪
  Finset.univ.biUnion (fun l : M.Λ => stmtPushedSyms M k (M.m l))

private lemma mem_reachSyms_of_k₀ (M : FinTM2) (outA : M.Γ M.k₁ ≃ Bool) (a : M.Γ M.k₀) :
    a ∈ reachSyms M outA M.k₀ := by
  let _ := M.kDecidableEq
  let _ := M.ΛFin
  let _ := M.Γk₀Fin
  let _ := Classical.decEq (M.Γ M.k₀)
  simp only [reachSyms, ↓reduceDIte, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inl (Or.inl ⟨a, rfl⟩)

private lemma mem_reachSyms_of_out (M : FinTM2) (outA : M.Γ M.k₁ ≃ Bool) (b : Bool) :
    outA.invFun b ∈ reachSyms M outA M.k₁ := by
  let _ := M.kDecidableEq
  let _ := M.ΛFin
  let _ := M.Γk₀Fin
  let _ := Classical.decEq (M.Γ M.k₁)
  simp only [reachSyms, ↓reduceDIte, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inl (Or.inr ⟨b, rfl⟩)

private lemma mem_reachSyms_of_push (M : FinTM2) (outA : M.Γ M.k₁ ≃ Bool)
    (s : Σ l : M.Λ, StmtLoc (M.m l)) (k : M.K) (f : M.σ → M.Γ k) (next : MicroLabel M)
    (hact : microAction M s = .push k f next) (v : M.σ) :
    f v ∈ reachSyms M outA k := by
  let _ := M.kDecidableEq
  let _ := M.ΛFin
  let _ := M.Γk₀Fin
  let _ := Classical.decEq (M.Γ k)
  have hmem := stmtAction_push_mem M (M.m s.1)
    (fun loc : StmtLoc (M.m s.1) => (some ⟨s.1, loc⟩ : MicroLabel M)) s.2 k f next hact v
  simp only [reachSyms, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact Or.inr ⟨s.1, hmem⟩

/-- Micro-steps preserve membership of all stack symbols in `reachSyms`. -/
private lemma microStep_preserves_reachSyms (M : FinTM2) (outA : M.Γ M.k₁ ≃ Bool)
    (c : MicroCfg M) (hc : ∀ k a, a ∈ c.stk k → a ∈ reachSyms M outA k) :
    ∀ k a, a ∈ (microStep M c).stk k → a ∈ reachSyms M outA k := by
  let _ := M.kDecidableEq
  intro k a ha
  cases hcl : c.l with
  | none =>
      simp only [microStep, hcl] at ha
      exact hc k a ha
  | some s =>
      simp only [microStep, hcl] at ha
      cases hact : microAction M s with
      | push k' f next =>
          rw [hact] at ha
          by_cases hk : k = k'
          · subst hk
            simp only [Function.update_self, List.mem_cons] at ha
            rcases ha with rfl | ha'
            · exact mem_reachSyms_of_push M outA s k f next hact c.var
            · exact hc k a ha'
          · simp only [Function.update_of_ne hk] at ha
            exact hc k a ha
      | peek k' f next =>
          rw [hact] at ha; exact hc k a ha
      | pop k' f next =>
          rw [hact] at ha
          by_cases hk : k = k'
          · subst hk
            simp only [Function.update_self] at ha
            exact hc k a (List.mem_of_mem_tail ha)
          · simp only [Function.update_of_ne hk] at ha
            exact hc k a ha
      | load f next =>
          rw [hact] at ha; exact hc k a ha
      | branch f nextT nextF =>
          rw [hact] at ha; exact hc k a ha
      | goto f =>
          rw [hact] at ha; exact hc k a ha
      | halt =>
          rw [hact] at ha; exact hc k a ha

private lemma iterate_microStep_reachSyms (M : FinTM2) (outA : M.Γ M.k₁ ≃ Bool)
    (input : List (M.Γ M.k₀)) :
    ∀ t k a, a ∈ ((microStep M)^[t] (toMicroCfg M (initList M input))).stk k →
      a ∈ reachSyms M outA k := by
  intro t
  induction t with
  | zero =>
      intro k a ha
      simp only [Function.iterate_zero, id_eq, toMicroCfg, initList] at ha
      by_cases hk : k = M.k₀
      · subst hk; exact mem_reachSyms_of_k₀ M outA a
      · simp [hk] at ha
  | succ t ih =>
      intro k a ha
      rw [Function.iterate_succ_apply'] at ha
      exact microStep_preserves_reachSyms M outA _ ih k a ha

/-! ### 4B. First-Order `d`-Tuple Arithmetic over `Fin (n + 1)` -/

/-- Concatenate two `d`-tuples into a `(2 * d)`-tuple. -/
private def concat2 {α : Type*} {d : ℕ} (u v : Fin d → α) : Fin (2 * d) → α :=
  fun i =>
    if h1 : i.val < d then u ⟨i.val, h1⟩
    else v ⟨i.val - d, by omega⟩

/-- Concatenate three `d`-tuples into a `(3 * d)`-tuple. -/
private def concat3 {α : Type*} {d : ℕ} (u v w : Fin d → α) : Fin (3 * d) → α :=
  fun i =>
    if h1 : i.val < d then u ⟨i.val, h1⟩
    else if h2 : i.val < 2 * d then v ⟨i.val - d, by omega⟩
    else w ⟨i.val - 2 * d, by omega⟩

private lemma comp_concat2 {α β : Type*} {d : ℕ} (f : α → β) (u v : Fin d → α) :
    f ∘ concat2 u v = concat2 (f ∘ u) (f ∘ v) := by
  funext i; simp only [Function.comp_apply, concat2]; split_ifs <;> rfl

private lemma comp_concat3 {α β : Type*} {d : ℕ} (f : α → β) (u v w : Fin d → α) :
    f ∘ concat3 u v w = concat3 (f ∘ u) (f ∘ v) (f ∘ w) := by
  funext i; simp only [Function.comp_apply, concat3]; split_ifs <;> rfl

private lemma append_comp_castAdd {α : Type*} {m k d : ℕ} (a : Fin m → α) (b : Fin k → α)
    (u : Fin d → Fin m) :
    Fin.append a b ∘ Fin.castAdd k ∘ u = a ∘ u := by
  funext i; exact Fin.append_left a b (u i)

private lemma append_comp_natAdd {α : Type*} {m k d : ℕ} (a : Fin m → α) (b : Fin k → α)
    (u : Fin d → Fin k) :
    Fin.append a b ∘ Fin.natAdd m ∘ u = b ∘ u := by
  funext i; exact Fin.append_right a b (u i)

private lemma append_comp_natAdd_id {α : Type*} {m k : ℕ} (a : Fin m → α) (b : Fin k → α) :
    Fin.append a b ∘ Fin.natAdd m = b := by
  funext i; exact Fin.append_right a b i

private lemma tupleIdx_eq_zero_iff (n : ℕ) :
    ∀ {d : ℕ} (u : Fin d → Fin (n + 1)), tupleIdx n u = 0 ↔ ∀ i : Fin d, (u i).val = 0 := by
  intro d
  induction d with
  | zero =>
      intro u; simp [tupleIdx]
  | succ d ih =>
      intro u
      rw [tupleIdx, Nat.add_eq_zero_iff, Nat.mul_eq_zero]
      simp only [Nat.succ_ne_zero, or_false, ih (Fin.init u)]
      constructor
      · rintro ⟨hinit, hlast⟩ i
        refine Fin.lastCases ?_ ?_ i
        · exact hlast
        · intro j; exact hinit j
      · intro h
        exact ⟨fun j => h j.castSucc, h (Fin.last d)⟩

private lemma tupleIdx_eq_max_iff (n : ℕ) :
    ∀ {d : ℕ} (u : Fin d → Fin (n + 1)),
      tupleIdx n u = (n + 1) ^ d - 1 ↔ ∀ i : Fin d, (u i).val = n := by
  intro d
  induction d with
  | zero =>
      intro u; simp [tupleIdx]
  | succ d ih =>
      intro u
      have hpow_pos : 0 < (n + 1) ^ d := Nat.pos_of_ne_zero (pow_ne_zero d (Nat.succ_ne_zero n))
      have hinit_lt : tupleIdx n (Fin.init u) < (n + 1) ^ d := tupleIdx_lt n (Fin.init u)
      have hlast_lt : (u (Fin.last d)).val < n + 1 := (u (Fin.last d)).isLt
      have hpow_succ : (n + 1) ^ (d + 1) = (n + 1) ^ d * (n + 1) := pow_succ (n + 1) d
      have harith : tupleIdx n (Fin.init u) * (n + 1) + (u (Fin.last d)).val =
          (n + 1) ^ d * (n + 1) - 1 ↔
          tupleIdx n (Fin.init u) = (n + 1) ^ d - 1 ∧ (u (Fin.last d)).val = n := by
        constructor
        · intro heq
          have hle1 : tupleIdx n (Fin.init u) ≤ (n + 1) ^ d - 1 := by omega
          have hmul : tupleIdx n (Fin.init u) * (n + 1) ≤ ((n + 1) ^ d - 1) * (n + 1) :=
            Nat.mul_le_mul_right _ hle1
          have hsub : ((n + 1) ^ d - 1) * (n + 1) + n = (n + 1) ^ d * (n + 1) - 1 := by
            cases hq : (n + 1) ^ d with
            | zero => omega
            | succ q => simp only [Nat.add_sub_cancel]; ring_nf; omega
          have hge1 : tupleIdx n (Fin.init u) ≥ (n + 1) ^ d - 1 := by
            by_contra hlt
            push Not at hlt
            have hle2 : tupleIdx n (Fin.init u) + 1 ≤ (n + 1) ^ d - 1 := by omega
            have hmul2 : (tupleIdx n (Fin.init u) + 1) * (n + 1) ≤ ((n + 1) ^ d - 1) * (n + 1) :=
              Nat.mul_le_mul_right _ hle2
            have : tupleIdx n (Fin.init u) * (n + 1) + (n + 1) =
                (tupleIdx n (Fin.init u) + 1) * (n + 1) := by ring
            omega
          have hi : tupleIdx n (Fin.init u) = (n + 1) ^ d - 1 := by omega
          rw [hi] at heq
          exact ⟨hi, by omega⟩
        · rintro ⟨hi, hl⟩
          rw [hi, hl]
          cases hq : (n + 1) ^ d with
          | zero => omega
          | succ q => simp only [Nat.add_sub_cancel]; ring_nf; omega
      rw [tupleIdx, hpow_succ, harith, ih (Fin.init u)]
      constructor
      · rintro ⟨hinit, hlast⟩ i
        refine Fin.lastCases ?_ ?_ i
        · exact hlast
        · intro j; exact hinit j
      · intro h
        exact ⟨fun j => h j.castSucc, h (Fin.last d)⟩

private lemma tupleIdx_single_val (n : ℕ) :
    ∀ {d : ℕ} (hd : 1 ≤ d) (u : Fin d → Fin (n + 1)) (v : Fin (n + 1)),
      (tupleIdx n u = v.val) ↔
      ((∀ i : Fin (d - 1), (u ⟨i.val, by omega⟩).val = 0) ∧ u ⟨d - 1, by omega⟩ = v) := by
  intro d hd
  cases d with
  | zero => omega
  | succ d =>
      intro u v
      simp only [Nat.add_sub_cancel, tupleIdx]
      have hlt : (u (Fin.last d)).val < n + 1 := (u (Fin.last d)).isLt
      have hv : v.val < n + 1 := v.isLt
      have hstep : tupleIdx n (Fin.init u) * (n + 1) + (u (Fin.last d)).val = v.val ↔
          tupleIdx n (Fin.init u) = 0 ∧ u (Fin.last d) = v := by
        constructor
        · intro heq
          have hz : tupleIdx n (Fin.init u) = 0 := by
            by_contra hne
            have h1 : 1 ≤ tupleIdx n (Fin.init u) := Nat.pos_of_ne_zero hne
            have h2 : n + 1 ≤ tupleIdx n (Fin.init u) * (n + 1) := by
              simpa using Nat.mul_le_mul_right (n + 1) h1
            omega
          rw [hz, Nat.zero_mul, Nat.zero_add] at heq
          exact ⟨hz, Fin.ext heq⟩
        · rintro ⟨hz, hl⟩
          rw [hz, hl]; simp
      rw [hstep, tupleIdx_eq_zero_iff]
      rfl

/-- Integer index of a `d`-tuple over `(extendStruct (stringStruct x) I).Dom`, typed directly
over `extendStruct.Dom` so rewriting lemmas apply without unfolding `RelStruct.Dom`. -/
private def domIdx {arities : List ℕ} {x : List Bool}
    {I : ∀ i : Fin arities.length, (Fin arities[i] → (stringStruct x).Dom) → Prop}
    {d : ℕ} (u : Fin d → (extendStruct (stringStruct x) I).Dom) : ℕ :=
  tupleIdx x.length u

private def domOfIdx {arities : List ℕ} {x : List Bool}
    {I : ∀ i : Fin arities.length, (Fin arities[i] → (stringStruct x).Dom) → Prop}
    (d k : ℕ) : Fin d → (extendStruct (stringStruct x) I).Dom :=
  tupleOfIdx x.length d k

private lemma domIdx_lt {arities : List ℕ} {x : List Bool}
    {I : ∀ i : Fin arities.length, (Fin arities[i] → (stringStruct x).Dom) → Prop}
    {d : ℕ} (u : Fin d → (extendStruct (stringStruct x) I).Dom) :
    domIdx u < (x.length + 1) ^ d :=
  tupleIdx_lt x.length u

private lemma domIdx_domOfIdx {arities : List ℕ} {x : List Bool}
    {I : ∀ i : Fin arities.length, (Fin arities[i] → (stringStruct x).Dom) → Prop}
    (d k : ℕ) (hk : k < (x.length + 1) ^ d) :
    domIdx (domOfIdx (I := I) d k) = k :=
  tupleIdx_tupleOfIdx x.length d k hk

private lemma domOfIdx_domIdx {arities : List ℕ} {x : List Bool}
    {I : ∀ i : Fin arities.length, (Fin arities[i] → (stringStruct x).Dom) → Prop}
    {d : ℕ} (u : Fin d → (extendStruct (stringStruct x) I).Dom) :
    domOfIdx (I := I) d (domIdx u) = u :=
  tupleOfIdx_tupleIdx x.length u

private lemma domIdx_injective {arities : List ℕ} {x : List Bool}
    {I : ∀ i : Fin arities.length, (Fin arities[i] → (stringStruct x).Dom) → Prop}
    (d : ℕ) :
    Function.Injective (domIdx (I := I) (d := d)) :=
  tupleIdx_injective x.length d

/-- FO formula asserting equality of two `d`-tuples of free variables. -/
private def foEqTuple {arities : List ℕ} {d m : ℕ} (u v : Fin d → Fin m) :
    FOFormula (extendSig binStringSig arities) m :=
  FOFormula.conjFin fun i => FOFormula.eq (u i) (v i)

private lemma eval_foEqTuple {arities : List ℕ} {d m : ℕ} (x : List Bool)
    (I : ∀ i : Fin arities.length, (Fin arities[i] → (stringStruct x).Dom) → Prop)
    (u v : Fin d → Fin m) (a : Fin m → (extendStruct (stringStruct x) I).Dom) :
    (foEqTuple u v).eval (extendStruct (stringStruct x) I) a ↔
      domIdx (a ∘ u) = domIdx (a ∘ v) := by
  simp only [foEqTuple, FOFormula.eval_conjFin, FOFormula.eval]
  constructor
  · intro h
    congr 1; funext i; exact h i
  · intro h i
    have hfun := domIdx_injective (I := I) d h
    exact congrFun hfun i

/-- FO formula asserting strict lexicographic order `u < v` on `d`-tuples. -/
private def foLtTuple {arities : List ℕ} {d m : ℕ} (u v : Fin d → Fin m) :
    FOFormula (extendSig binStringSig arities) m :=
  FOFormula.disjFin fun i : Fin d =>
    FOFormula.and
      (FOFormula.conjFin fun j : Fin i.val =>
        FOFormula.eq (u ⟨j.val, by omega⟩) (v ⟨j.val, by omega⟩))
      (foLtAtom (u i) (v i))

private lemma eval_foLtTuple {arities : List ℕ} {d m : ℕ} (x : List Bool)
    (I : ∀ i : Fin arities.length, (Fin arities[i] → (stringStruct x).Dom) → Prop)
    (u v : Fin d → Fin m) (a : Fin m → (extendStruct (stringStruct x) I).Dom) :
    (foLtTuple u v).eval (extendStruct (stringStruct x) I) a ↔
      domIdx (a ∘ u) < domIdx (a ∘ v) := by
  change _ ↔ tupleIdx x.length (a ∘ u) < tupleIdx x.length (a ∘ v)
  rw [tupleIdx_lt_iff_lex]
  simp only [foLtTuple, FOFormula.eval_disjFin, FOFormula.eval_and, FOFormula.eval_conjFin,
    FOFormula.eval, eval_foLtAtom]
  constructor
  · rintro ⟨i, hpre, hlt⟩
    exact ⟨i, fun j hj => hpre ⟨j.val, hj⟩, hlt⟩
  · rintro ⟨i, hpre, hlt⟩
    exact ⟨i, fun j => hpre ⟨j.val, by omega⟩ j.isLt, hlt⟩

/-- FO formula asserting `domIdx u = 0`. -/
private def foZeroTuple {arities : List ℕ} {d m : ℕ} (u : Fin d → Fin m) :
    FOFormula (extendSig binStringSig arities) m :=
  FOFormula.conjFin fun i => foMin (u i)

private lemma eval_foZeroTuple {arities : List ℕ} {d m : ℕ} (x : List Bool)
    (I : ∀ i : Fin arities.length, (Fin arities[i] → (stringStruct x).Dom) → Prop)
    (u : Fin d → Fin m) (a : Fin m → (extendStruct (stringStruct x) I).Dom) :
    (foZeroTuple u).eval (extendStruct (stringStruct x) I) a ↔
      domIdx (a ∘ u) = 0 := by
  change _ ↔ tupleIdx x.length (a ∘ u) = 0
  rw [tupleIdx_eq_zero_iff]
  simp only [foZeroTuple, FOFormula.eval_conjFin, eval_foMin]
  rfl

/-- FO formula asserting `domIdx u = (x.length + 1) ^ d - 1`. -/
private def foMaxTuple {arities : List ℕ} {d m : ℕ} (u : Fin d → Fin m) :
    FOFormula (extendSig binStringSig arities) m :=
  FOFormula.conjFin fun i => foMax (u i)

private lemma eval_foMaxTuple {arities : List ℕ} {d m : ℕ} (x : List Bool)
    (I : ∀ i : Fin arities.length, (Fin arities[i] → (stringStruct x).Dom) → Prop)
    (u : Fin d → Fin m) (a : Fin m → (extendStruct (stringStruct x) I).Dom) :
    (foMaxTuple u).eval (extendStruct (stringStruct x) I) a ↔
      domIdx (a ∘ u) = (x.length + 1) ^ d - 1 := by
  change _ ↔ tupleIdx x.length (a ∘ u) = (x.length + 1) ^ d - 1
  rw [tupleIdx_eq_max_iff]
  simp only [foMaxTuple, FOFormula.eval_conjFin, eval_foMax]
  rfl

/-- FO formula asserting `domIdx v = domIdx u + 1`. -/
private def foSuccTuple {arities : List ℕ} {d m : ℕ} (u v : Fin d → Fin m) :
    FOFormula (extendSig binStringSig arities) m :=
  FOFormula.and (foLtTuple u v)
    (FOFormula.allTuple d
      (FOFormula.not
        (FOFormula.and
          (foLtTuple (Fin.castAdd d ∘ u) (Fin.natAdd m))
          (foLtTuple (Fin.natAdd m) (Fin.castAdd d ∘ v)))))

private lemma eval_foSuccTuple {arities : List ℕ} {d m : ℕ} (x : List Bool)
    (I : ∀ i : Fin arities.length, (Fin arities[i] → (stringStruct x).Dom) → Prop)
    (u v : Fin d → Fin m) (a : Fin m → (extendStruct (stringStruct x) I).Dom) :
    (foSuccTuple u v).eval (extendStruct (stringStruct x) I) a ↔
      domIdx (a ∘ u) + 1 = domIdx (a ∘ v) := by
  simp only [foSuccTuple, FOFormula.eval_and, eval_foLtTuple, FOFormula.eval_allTuple,
    FOFormula.eval_not, append_comp_castAdd, append_comp_natAdd_id]
  constructor
  · rintro ⟨hlt, hno⟩
    by_contra hne
    have hmid : domIdx (a ∘ u) + 1 < domIdx (a ∘ v) := by omega
    have hlt_pow : domIdx (a ∘ u) + 1 < (x.length + 1) ^ d :=
      lt_trans hmid (domIdx_lt (a ∘ v))
    let b := domOfIdx (I := I) d (domIdx (a ∘ u) + 1)
    have hb : domIdx b = domIdx (a ∘ u) + 1 := domIdx_domOfIdx d _ hlt_pow
    have hcon := hno b
    rw [hb] at hcon
    exact hcon ⟨by omega, hmid⟩
  · intro heq
    exact ⟨by omega, fun b ⟨h1, h2⟩ => by omega⟩

/-- FO formula asserting `domIdx u = (a xVar).val` (for `d ≥ 1`). -/
private def foSingleVal {arities : List ℕ} {d m : ℕ} (hd : 1 ≤ d)
    (xVar : Fin m) (u : Fin d → Fin m) :
    FOFormula (extendSig binStringSig arities) m :=
  FOFormula.and
    (FOFormula.conjFin fun i : Fin (d - 1) => foMin (u ⟨i.val, by omega⟩))
    (FOFormula.eq (u ⟨d - 1, by omega⟩) xVar)

private lemma eval_foSingleVal {arities : List ℕ} {d m : ℕ} (hd : 1 ≤ d) (x : List Bool)
    (I : ∀ i : Fin arities.length, (Fin arities[i] → (stringStruct x).Dom) → Prop)
    (xVar : Fin m) (u : Fin d → Fin m) (a : Fin m → (extendStruct (stringStruct x) I).Dom) :
    (foSingleVal hd xVar u).eval (extendStruct (stringStruct x) I) a ↔
      domIdx (a ∘ u) = (a xVar).val := by
  change _ ↔ tupleIdx x.length (a ∘ u) = (a xVar).val
  rw [tupleIdx_single_val x.length hd (a ∘ u) (a xVar)]
  simp only [foSingleVal, FOFormula.eval_and, FOFormula.eval_conjFin, eval_foMin, FOFormula.eval]
  rfl

/-- FO formula asserting `domIdx u = x.length` (for `d ≥ 1`). -/
private def foN {arities : List ℕ} {d m : ℕ} (hd : 1 ≤ d) (u : Fin d → Fin m) :
    FOFormula (extendSig binStringSig arities) m :=
  FOFormula.and
    (FOFormula.conjFin fun i : Fin (d - 1) => foMin (u ⟨i.val, by omega⟩))
    (foMax (u ⟨d - 1, by omega⟩))

private lemma eval_foN {arities : List ℕ} {d m : ℕ} (hd : 1 ≤ d) (x : List Bool)
    (I : ∀ i : Fin arities.length, (Fin arities[i] → (stringStruct x).Dom) → Prop)
    (u : Fin d → Fin m) (a : Fin m → (extendStruct (stringStruct x) I).Dom) :
    (foN hd u).eval (extendStruct (stringStruct x) I) a ↔
      domIdx (a ∘ u) = x.length := by
  change _ ↔ tupleIdx x.length (a ∘ u) = x.length
  have h := tupleIdx_single_val x.length hd (a ∘ u) ⟨x.length, Nat.lt_succ_self _⟩
  simp only [Fin.ext_iff] at h
  rw [h]
  simp only [foN, FOFormula.eval_and, FOFormula.eval_conjFin, eval_foMin, eval_foMax]
  rfl

/-- FO formula asserting `domIdx u = k` for a fixed natural constant `k`. -/
private def foConst {arities : List ℕ} {d : ℕ} :
    ∀ {m : ℕ}, ℕ → (Fin d → Fin m) → FOFormula (extendSig binStringSig arities) m
  | _, 0, u => foZeroTuple u
  | m, k + 1, u =>
      FOFormula.exTuple d
        (FOFormula.and
          (foConst k (Fin.natAdd m))
          (foSuccTuple (Fin.natAdd m) (Fin.castAdd d ∘ u)))

private lemma eval_foConst {arities : List ℕ} {d : ℕ} (x : List Bool)
    (I : ∀ i : Fin arities.length, (Fin arities[i] → (stringStruct x).Dom) → Prop) :
    ∀ {m : ℕ} (k : ℕ) (u : Fin d → Fin m) (a : Fin m → (extendStruct (stringStruct x) I).Dom),
      k < (x.length + 1) ^ d →
      ((foConst k u).eval (extendStruct (stringStruct x) I) a ↔
        domIdx (a ∘ u) = k) := by
  intro m k
  induction k generalizing m with
  | zero =>
      intro u a _
      exact eval_foZeroTuple x I u a
  | succ k ih =>
      intro u a hklt
      simp only [foConst, FOFormula.eval_exTuple, FOFormula.eval_and, eval_foSuccTuple,
        append_comp_castAdd, append_comp_natAdd_id]
      have hklt' : k < (x.length + 1) ^ d := by omega
      constructor
      · rintro ⟨b, hb1, hb2⟩
        rw [ih (Fin.natAdd m) (Fin.append a b) hklt', append_comp_natAdd_id] at hb1
        omega
      · intro heq
        let b := domOfIdx (I := I) d k
        refine ⟨b, ?_, ?_⟩
        · rw [ih (Fin.natAdd m) (Fin.append a b) hklt', append_comp_natAdd_id]
          exact domIdx_domOfIdx d k hklt'
        · rw [domIdx_domOfIdx d k hklt', heq]

/-- Relation lookup typed directly over `(extendStruct (stringStruct x) I).Dom` so rewriting
lemmas apply at reducible transparency without unfolding `RelStruct.Dom`. -/
private def domRel {arities : List ℕ} {x : List Bool}
    (I : ∀ i : Fin arities.length, (Fin arities[i] → (stringStruct x).Dom) → Prop)
    (r : Fin arities.length) (v : Fin arities[r] → (extendStruct (stringStruct x) I).Dom) : Prop :=
  I r v

/-- Atomic `Add(u, v, w)` relation when `arities[0] = 3 * d`. -/
private def foAddAtom {d : ℕ} {rest : List ℕ} {m : ℕ} (u v w : Fin d → Fin m) :
    FOFormula (extendSig binStringSig (3 * d :: 3 * d :: rest)) m :=
  FOFormula.rel (Sum.inr ⟨0, by simp⟩) (concat3 u v w)

/-- Atomic `Mul(u, v, w)` relation when `arities[1] = 3 * d`. -/
private def foMulAtom {d : ℕ} {rest : List ℕ} {m : ℕ} (u v w : Fin d → Fin m) :
    FOFormula (extendSig binStringSig (3 * d :: 3 * d :: rest)) m :=
  FOFormula.rel (Sum.inr ⟨1, by simp⟩) (concat3 u v w)

private lemma eval_foAddAtom {d : ℕ} {rest : List ℕ} {m : ℕ} (x : List Bool)
    (I : ∀ i : Fin (3 * d :: 3 * d :: rest).length,
      (Fin (3 * d :: 3 * d :: rest)[i] → (stringStruct x).Dom) → Prop)
    (u v w : Fin d → Fin m) (a : Fin m → (extendStruct (stringStruct x) I).Dom) :
    (foAddAtom (rest := rest) u v w).eval (extendStruct (stringStruct x) I) a ↔
      domRel I ⟨0, by simp⟩ (concat3 (a ∘ u) (a ∘ v) (a ∘ w)) := by
  simp only [foAddAtom, FOFormula.eval, extendStruct]
  change domRel I ⟨0, by simp⟩ (a ∘ concat3 u v w) ↔ _
  rw [comp_concat3]
  exact Iff.rfl

private lemma eval_foMulAtom {d : ℕ} {rest : List ℕ} {m : ℕ} (x : List Bool)
    (I : ∀ i : Fin (3 * d :: 3 * d :: rest).length,
      (Fin (3 * d :: 3 * d :: rest)[i] → (stringStruct x).Dom) → Prop)
    (u v w : Fin d → Fin m) (a : Fin m → (extendStruct (stringStruct x) I).Dom) :
    (foMulAtom (rest := rest) u v w).eval (extendStruct (stringStruct x) I) a ↔
      domRel I ⟨1, by simp⟩ (concat3 (a ∘ u) (a ∘ v) (a ∘ w)) := by
  simp only [foMulAtom, FOFormula.eval, extendStruct]
  change domRel I ⟨1, by simp⟩ (a ∘ concat3 u v w) ↔ _
  rw [comp_concat3]
  exact Iff.rfl

/-- Helper selecting the `j`-th `d`-tuple block out of `k * d` variables. -/
private def blockVar {d k : ℕ} (j : Fin k) : Fin d → Fin (k * d) :=
  fun i => ⟨j.val * d + i.val, by
    have hj := j.isLt
    have hi := i.isLt
    have hmul : (j.val + 1) * d ≤ k * d := Nat.mul_le_mul_right d hj
    have hadd : j.val * d + d = (j.val + 1) * d := by ring
    omega⟩

/-- Helper selecting the `j`-th `d`-tuple block out of `0 + k * d` variables. -/
private def blockVar0 {d k : ℕ} (j : Fin k) : Fin d → Fin (0 + k * d) :=
  Fin.natAdd 0 ∘ blockVar (d := d) (k := k) j

/-- FO sentence axiomatizing `Add(a, b, c) ↔ a + b = c` (with no wraparound). -/
private def axAdd {d : ℕ} {rest : List ℕ} :
    FOFormula (extendSig binStringSig (3 * d :: 3 * d :: rest)) 0 :=
  FOFormula.and
    (FOFormula.allTuple (3 * d)
      (FOFormula.imp
        (foZeroTuple (d := d) (blockVar0 (k := 3) ⟨1, by decide⟩))
        (FOFormula.iff
          (foAddAtom (rest := rest)
            (blockVar0 (k := 3) ⟨0, by decide⟩)
            (blockVar0 (k := 3) ⟨1, by decide⟩)
            (blockVar0 (k := 3) ⟨2, by decide⟩))
          (foEqTuple
            (blockVar0 (k := 3) ⟨2, by decide⟩)
            (blockVar0 (k := 3) ⟨0, by decide⟩)))))
    (FOFormula.allTuple (4 * d)
      (FOFormula.imp
        (foSuccTuple (d := d)
          (blockVar0 (k := 4) ⟨1, by decide⟩)
          (blockVar0 (k := 4) ⟨2, by decide⟩))
        (FOFormula.iff
          (foAddAtom (rest := rest)
            (blockVar0 (k := 4) ⟨0, by decide⟩)
            (blockVar0 (k := 4) ⟨2, by decide⟩)
            (blockVar0 (k := 4) ⟨3, by decide⟩))
          (FOFormula.exTuple d
            (FOFormula.and
              (foAddAtom (rest := rest)
                (Fin.castAdd d ∘ blockVar0 (k := 4) ⟨0, by decide⟩)
                (Fin.castAdd d ∘ blockVar0 (k := 4) ⟨1, by decide⟩)
                (Fin.natAdd (0 + 4 * d)))
              (foSuccTuple
                (Fin.natAdd (0 + 4 * d))
                (Fin.castAdd d ∘ blockVar0 (k := 4) ⟨3, by decide⟩)))))))

/-- FO sentence axiomatizing `Mul(a, b, c) ↔ a * b = c` (given `axAdd`). -/
private def axMul {d : ℕ} {rest : List ℕ} :
    FOFormula (extendSig binStringSig (3 * d :: 3 * d :: rest)) 0 :=
  FOFormula.and
    (FOFormula.allTuple (3 * d)
      (FOFormula.imp
        (foZeroTuple (d := d) (blockVar0 (k := 3) ⟨1, by decide⟩))
        (FOFormula.iff
          (foMulAtom (rest := rest)
            (blockVar0 (k := 3) ⟨0, by decide⟩)
            (blockVar0 (k := 3) ⟨1, by decide⟩)
            (blockVar0 (k := 3) ⟨2, by decide⟩))
          (foZeroTuple (blockVar0 (k := 3) ⟨2, by decide⟩)))))
    (FOFormula.allTuple (4 * d)
      (FOFormula.imp
        (foSuccTuple (d := d)
          (blockVar0 (k := 4) ⟨1, by decide⟩)
          (blockVar0 (k := 4) ⟨2, by decide⟩))
        (FOFormula.iff
          (foMulAtom (rest := rest)
            (blockVar0 (k := 4) ⟨0, by decide⟩)
            (blockVar0 (k := 4) ⟨2, by decide⟩)
            (blockVar0 (k := 4) ⟨3, by decide⟩))
          (FOFormula.exTuple d
            (FOFormula.and
              (foMulAtom (rest := rest)
                (Fin.castAdd d ∘ blockVar0 (k := 4) ⟨0, by decide⟩)
                (Fin.castAdd d ∘ blockVar0 (k := 4) ⟨1, by decide⟩)
                (Fin.natAdd (0 + 4 * d)))
              (foAddAtom (rest := rest)
                (Fin.natAdd (0 + 4 * d))
                (Fin.castAdd d ∘ blockVar0 (k := 4) ⟨0, by decide⟩)
                (Fin.castAdd d ∘ blockVar0 (k := 4) ⟨3, by decide⟩)))))))

/-- Pack 4 `d`-tuples into a `(4 * d)`-tuple. -/
private def concat4 {α : Type*} {d : ℕ} (u₁ u₂ u₃ u₄ : Fin d → α) : Fin (4 * d) → α :=
  fun i =>
    if h1 : i.val < d then u₁ ⟨i.val, h1⟩
    else if h2 : i.val < 2 * d then u₂ ⟨i.val - d, by omega⟩
    else if h3 : i.val < 3 * d then u₃ ⟨i.val - 2 * d, by omega⟩
    else u₄ ⟨i.val - 3 * d, by omega⟩

private lemma concat3_blockVar {α : Type*} {d : ℕ} (u₀ u₁ u₂ : Fin d → α) :
    (concat3 u₀ u₁ u₂ ∘ blockVar (k := 3) ⟨0, by decide⟩ = u₀) ∧
    (concat3 u₀ u₁ u₂ ∘ blockVar (k := 3) ⟨1, by decide⟩ = u₁) ∧
    (concat3 u₀ u₁ u₂ ∘ blockVar (k := 3) ⟨2, by decide⟩ = u₂) := by
  refine ⟨?_, ?_, ?_⟩ <;> funext i
  · simp only [Function.comp_apply, concat3, blockVar, Nat.zero_mul, Nat.zero_add, i.isLt,
      ↓reduceDIte]
  · have h1 : ¬ (1 * d + i.val < d) := by omega
    have h2 : 1 * d + i.val < 2 * d := by have := i.isLt; omega
    simp only [Function.comp_apply, concat3, blockVar, h1, h2, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp; omega
  · have h1 : ¬ (2 * d + i.val < d) := by omega
    have h2 : ¬ (2 * d + i.val < 2 * d) := by omega
    simp only [Function.comp_apply, concat3, blockVar, h1, h2, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp; omega

private lemma concat4_blockVar {α : Type*} {d : ℕ} (u₀ u₁ u₂ u₃ : Fin d → α) :
    (concat4 u₀ u₁ u₂ u₃ ∘ blockVar (k := 4) ⟨0, by decide⟩ = u₀) ∧
    (concat4 u₀ u₁ u₂ u₃ ∘ blockVar (k := 4) ⟨1, by decide⟩ = u₁) ∧
    (concat4 u₀ u₁ u₂ u₃ ∘ blockVar (k := 4) ⟨2, by decide⟩ = u₂) ∧
    (concat4 u₀ u₁ u₂ u₃ ∘ blockVar (k := 4) ⟨3, by decide⟩ = u₃) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i
  · simp only [Function.comp_apply, concat4, blockVar, Nat.zero_mul, Nat.zero_add, i.isLt,
      ↓reduceDIte]
  · have h1 : ¬ (1 * d + i.val < d) := by omega
    have h2 : 1 * d + i.val < 2 * d := by have := i.isLt; omega
    simp only [Function.comp_apply, concat4, blockVar, h1, h2, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp; omega
  · have h1 : ¬ (2 * d + i.val < d) := by omega
    have h2 : ¬ (2 * d + i.val < 2 * d) := by omega
    have h3 : 2 * d + i.val < 3 * d := by have := i.isLt; omega
    simp only [Function.comp_apply, concat4, blockVar, h1, h2, h3, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp; omega
  · have h1 : ¬ (3 * d + i.val < d) := by omega
    have h2 : ¬ (3 * d + i.val < 2 * d) := by omega
    have h3 : ¬ (3 * d + i.val < 3 * d) := by omega
    simp only [Function.comp_apply, concat4, blockVar, h1, h2, h3, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp; omega

private lemma append_elim0_blockVar0 {α : Type*} {d k : ℕ} (b : Fin (k * d) → α) (j : Fin k) :
    Fin.append (Fin.elim0 : Fin 0 → α) b ∘ blockVar0 (d := d) (k := k) j =
      b ∘ blockVar (d := d) (k := k) j := by
  funext i; exact Fin.append_right Fin.elim0 b (blockVar j i)

private lemma eval_axAdd_iff {d : ℕ} {rest : List ℕ} (x : List Bool)
    (I : ∀ i : Fin (3 * d :: 3 * d :: rest).length,
      (Fin (3 * d :: 3 * d :: rest)[i] → (stringStruct x).Dom) → Prop) :
    (axAdd (d := d) (rest := rest)).eval (extendStruct (stringStruct x) I) Fin.elim0 ↔
      ∀ u v w : Fin d → (extendStruct (stringStruct x) I).Dom,
        domRel I ⟨0, by simp⟩ (concat3 u v w) ↔ domIdx u + domIdx v = domIdx w := by
  simp only [axAdd, FOFormula.eval_and, FOFormula.eval_allTuple, FOFormula.eval,
    FOFormula.eval_iff, eval_foZeroTuple, eval_foEqTuple, eval_foSuccTuple,
    FOFormula.eval_exTuple, eval_foAddAtom,
    append_comp_castAdd, append_comp_natAdd_id, append_elim0_blockVar0]
  constructor
  · rintro ⟨hbase, hstep⟩ u v w
    suffices ∀ (k : ℕ) (hk : k < (x.length + 1) ^ d)
        (u w : Fin d → (extendStruct (stringStruct x) I).Dom),
        domRel I ⟨0, by simp⟩ (concat3 u (domOfIdx (I := I) d k) w) ↔ domIdx u + k = domIdx w by
      have h := this (domIdx v) (domIdx_lt v) u w
      rwa [domOfIdx_domIdx] at h
    intro k
    induction k with
    | zero =>
        intro hk u w
        let v0 := domOfIdx (I := I) d 0
        have hv0 : domIdx v0 = 0 := domIdx_domOfIdx d 0 hk
        have hb := hbase (concat3 u v0 w)
        obtain ⟨h0, h1, h2⟩ := concat3_blockVar u v0 w
        rw [h0, h1, h2, hv0] at hb
        rw [hb rfl]
        omega
    | succ k ih =>
        intro hk u w
        let vk := domOfIdx (I := I) d k
        let vk1 := domOfIdx (I := I) d (k + 1)
        have hvk : domIdx vk = k := domIdx_domOfIdx d k (by omega)
        have hvk1 : domIdx vk1 = k + 1 := domIdx_domOfIdx d (k + 1) hk
        have hs := hstep (concat4 u vk vk1 w)
        obtain ⟨h0, h1, h2, h3⟩ := concat4_blockVar u vk vk1 w
        rw [h0, h1, h2, h3] at hs
        rw [hs (by omega)]
        constructor
        · rintro ⟨c, hc1, hc2⟩
          rw [ih (by omega) u c] at hc1
          omega
        · intro heq
          have hclt : domIdx u + k < (x.length + 1) ^ d := by
            have := domIdx_lt w; omega
          let c := domOfIdx (I := I) d (domIdx u + k)
          refine ⟨c, ?_, ?_⟩
          · rw [ih (by omega) u c, domIdx_domOfIdx d _ hclt]
          · rw [domIdx_domOfIdx d _ hclt]; omega
  · intro hI
    constructor
    · intro b hb0
      rw [hI]
      omega
    · intro b hsucc
      rw [hI]
      constructor
      · intro heq
        have hclt : domIdx (b ∘ blockVar ⟨0, by decide⟩) +
            domIdx (b ∘ blockVar ⟨1, by decide⟩) < (x.length + 1) ^ d := by
          have := domIdx_lt (b ∘ blockVar ⟨3, by decide⟩); omega
        let c := domOfIdx (I := I) d
          (domIdx (b ∘ blockVar ⟨0, by decide⟩) + domIdx (b ∘ blockVar ⟨1, by decide⟩))
        refine ⟨c, ?_, ?_⟩
        · rw [hI, domIdx_domOfIdx d _ hclt]
        · rw [domIdx_domOfIdx d _ hclt]; omega
      · rintro ⟨c, hc1, hc2⟩
        rw [hI] at hc1
        omega

private lemma eval_axMul_iff {d : ℕ} {rest : List ℕ} (x : List Bool)
    (I : ∀ i : Fin (3 * d :: 3 * d :: rest).length,
      (Fin (3 * d :: 3 * d :: rest)[i] → (stringStruct x).Dom) → Prop)
    (hAdd : ∀ u v w : Fin d → (extendStruct (stringStruct x) I).Dom,
      domRel I ⟨0, by simp⟩ (concat3 u v w) ↔ domIdx u + domIdx v = domIdx w) :
    (axMul (d := d) (rest := rest)).eval (extendStruct (stringStruct x) I) Fin.elim0 ↔
      ∀ u v w : Fin d → (extendStruct (stringStruct x) I).Dom,
        domRel I ⟨1, by simp⟩ (concat3 u v w) ↔ domIdx u * domIdx v = domIdx w := by
  simp only [axMul, FOFormula.eval_and, FOFormula.eval_allTuple, FOFormula.eval,
    FOFormula.eval_iff, eval_foZeroTuple, eval_foSuccTuple, FOFormula.eval_exTuple,
    eval_foMulAtom, eval_foAddAtom,
    append_comp_castAdd, append_comp_natAdd_id, append_elim0_blockVar0]
  constructor
  · rintro ⟨hbase, hstep⟩ u v w
    suffices ∀ (k : ℕ) (hk : k < (x.length + 1) ^ d)
        (u w : Fin d → (extendStruct (stringStruct x) I).Dom),
        domRel I ⟨1, by simp⟩ (concat3 u (domOfIdx (I := I) d k) w) ↔ domIdx u * k = domIdx w by
      have h := this (domIdx v) (domIdx_lt v) u w
      rwa [domOfIdx_domIdx] at h
    intro k
    induction k with
    | zero =>
        intro hk u w
        let v0 := domOfIdx (I := I) d 0
        have hv0 : domIdx v0 = 0 := domIdx_domOfIdx d 0 hk
        have hb := hbase (concat3 u v0 w)
        obtain ⟨h0, h1, h2⟩ := concat3_blockVar u v0 w
        rw [h0, h1, h2, hv0] at hb
        rw [hb rfl]
        simp [eq_comm]
    | succ k ih =>
        intro hk u w
        let vk := domOfIdx (I := I) d k
        let vk1 := domOfIdx (I := I) d (k + 1)
        have hvk : domIdx vk = k := domIdx_domOfIdx d k (by omega)
        have hvk1 : domIdx vk1 = k + 1 := domIdx_domOfIdx d (k + 1) hk
        have hs := hstep (concat4 u vk vk1 w)
        obtain ⟨h0, h1, h2, h3⟩ := concat4_blockVar u vk vk1 w
        rw [h0, h1, h2, h3] at hs
        rw [hs (by omega)]
        constructor
        · rintro ⟨c, hc1, hc2⟩
          rw [ih (by omega) u c] at hc1
          rw [hAdd] at hc2
          rw [Nat.mul_succ]; omega
        · intro heq
          have hmul : domIdx u * (k + 1) = domIdx u * k + domIdx u := by ring
          have hclt : domIdx u * k < (x.length + 1) ^ d := by
            have := domIdx_lt w; omega
          let c := domOfIdx (I := I) d (domIdx u * k)
          refine ⟨c, ?_, ?_⟩
          · rw [ih (by omega) u c, domIdx_domOfIdx d _ hclt]
          · rw [hAdd, domIdx_domOfIdx d _ hclt]; omega
  · intro hI
    constructor
    · intro b hb0
      rw [hI, hb0, Nat.mul_zero, eq_comm]
    · intro b hsucc
      rw [hI]
      have hmul : domIdx (b ∘ blockVar ⟨0, by decide⟩) * domIdx (b ∘ blockVar ⟨2, by decide⟩) =
          domIdx (b ∘ blockVar ⟨0, by decide⟩) * domIdx (b ∘ blockVar ⟨1, by decide⟩) +
          domIdx (b ∘ blockVar ⟨0, by decide⟩) := by
        rw [← hsucc]; ring
      constructor
      · intro heq
        have hclt : domIdx (b ∘ blockVar ⟨0, by decide⟩) *
            domIdx (b ∘ blockVar ⟨1, by decide⟩) < (x.length + 1) ^ d := by
          have := domIdx_lt (b ∘ blockVar ⟨3, by decide⟩); omega
        let c := domOfIdx (I := I) d
          (domIdx (b ∘ blockVar ⟨0, by decide⟩) * domIdx (b ∘ blockVar ⟨1, by decide⟩))
        refine ⟨c, ?_, ?_⟩
        · rw [hI, domIdx_domOfIdx d _ hclt]
        · rw [hAdd, domIdx_domOfIdx d _ hclt]; omega
      · rintro ⟨c, hc1, hc2⟩
        rw [hI] at hc1
        rw [hAdd] at hc2
        omega

private lemma poly_eval_eq_sum_range (p : Polynomial ℕ) (n : ℕ) :
    p.eval n = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * n ^ i := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  refine Finset.sum_subset (fun i hi => ?_) (fun i _ hni => ?_)
  · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp i hi))
  · rw [Polynomial.notMem_support_iff.mp hni, zero_mul]

/-- Horner evaluation of a coefficient list `c₀ + n * (c₁ + n * (...))`. -/
private def evalPolyList : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: cs, n => c + n * evalPolyList cs n

private lemma evalPolyList_eq_poly_eval (p : Polynomial ℕ) (n : ℕ) :
    evalPolyList (List.ofFn fun i : Fin (p.natDegree + 1) => p.coeff i.val) n = p.eval n := by
  have hgen : ∀ (k : ℕ) (f : ℕ → ℕ),
      evalPolyList (List.ofFn fun i : Fin k => f i.val) n =
        ∑ i ∈ Finset.range k, f i * n ^ i := by
    intro k
    induction k with
    | zero =>
        intro f; simp [evalPolyList]
    | succ k ih =>
        intro f
        rw [List.ofFn_succ, evalPolyList]
        have hih := ih (fun j => f (j + 1))
        simp only [Fin.val_zero, Fin.val_succ] at hih ⊢
        rw [hih, Finset.sum_range_succ', Finset.mul_sum]
        simp only [pow_zero, mul_one, pow_succ']
        rw [Nat.add_comm]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
  rw [hgen (p.natDegree + 1) (fun i => p.coeff i), poly_eval_eq_sum_range]

/-- FO formula asserting `domIdx y = evalPolyList cs x.length` (using `Add`, `Mul`, and `foN`). -/
private def foEvalPolyList {d : ℕ} (hd : 1 ≤ d) {rest : List ℕ} :
    ∀ {m : ℕ}, List ℕ → (Fin d → Fin m) →
      FOFormula (extendSig binStringSig (3 * d :: 3 * d :: rest)) m
  | _, [], y => foZeroTuple y
  | m, c :: cs, y =>
      FOFormula.exTuple (4 * d)
        (FOFormula.and
          (FOFormula.and
            (foEvalPolyList hd cs (Fin.natAdd m ∘ blockVar (k := 4) ⟨0, by decide⟩))
            (foN hd (Fin.natAdd m ∘ blockVar (k := 4) ⟨1, by decide⟩)))
          (FOFormula.and
            (FOFormula.and
              (foMulAtom (rest := rest)
                (Fin.natAdd m ∘ blockVar (k := 4) ⟨1, by decide⟩)
                (Fin.natAdd m ∘ blockVar (k := 4) ⟨0, by decide⟩)
                (Fin.natAdd m ∘ blockVar (k := 4) ⟨2, by decide⟩))
              (foConst c (Fin.natAdd m ∘ blockVar (k := 4) ⟨3, by decide⟩)))
            (foAddAtom (rest := rest)
              (Fin.natAdd m ∘ blockVar (k := 4) ⟨3, by decide⟩)
              (Fin.natAdd m ∘ blockVar (k := 4) ⟨2, by decide⟩)
              (Fin.castAdd (4 * d) ∘ y))))

private lemma eval_foEvalPolyList {d : ℕ} (hd : 1 ≤ d) {rest : List ℕ} (x : List Bool)
    (hx : 1 ≤ x.length)
    (I : ∀ i : Fin (3 * d :: 3 * d :: rest).length,
      (Fin (3 * d :: 3 * d :: rest)[i] → (stringStruct x).Dom) → Prop)
    (hAdd : ∀ u v w : Fin d → (extendStruct (stringStruct x) I).Dom,
      domRel I ⟨0, by simp⟩ (concat3 u v w) ↔ domIdx u + domIdx v = domIdx w)
    (hMul : ∀ u v w : Fin d → (extendStruct (stringStruct x) I).Dom,
      domRel I ⟨1, by simp⟩ (concat3 u v w) ↔ domIdx u * domIdx v = domIdx w) :
    ∀ {m : ℕ} (cs : List ℕ) (y : Fin d → Fin m)
      (a : Fin m → (extendStruct (stringStruct x) I).Dom),
      evalPolyList cs x.length < (x.length + 1) ^ d →
      ((foEvalPolyList hd cs y).eval (extendStruct (stringStruct x) I) a ↔
        domIdx (a ∘ y) = evalPolyList cs x.length) := by
  intro m cs
  induction cs generalizing m with
  | nil =>
      intro y a _
      exact eval_foZeroTuple x I y a
  | cons c cs ih =>
      intro y a hlt
      simp only [evalPolyList] at hlt ⊢
      have hprod_le : evalPolyList cs x.length ≤ x.length * evalPolyList cs x.length := by
        simpa using Nat.mul_le_mul_right (evalPolyList cs x.length) hx
      have hcs_lt : evalPolyList cs x.length < (x.length + 1) ^ d := by omega
      have hc_lt : c < (x.length + 1) ^ d := by omega
      have hprod_lt : x.length * evalPolyList cs x.length < (x.length + 1) ^ d := by omega
      have hn_lt : x.length < (x.length + 1) ^ d := by
        calc x.length < x.length + 1 := Nat.lt_succ_self _
          _ = (x.length + 1) ^ 1 := (pow_one _).symm
          _ ≤ (x.length + 1) ^ d := Nat.pow_le_pow_right (Nat.succ_pos _) hd
      simp only [foEvalPolyList, FOFormula.eval_exTuple, FOFormula.eval_and, eval_foN,
        eval_foMulAtom, eval_foAddAtom, append_comp_castAdd, append_comp_natAdd]
      constructor
      · rintro ⟨b, ⟨hrec, hnv⟩, ⟨hmul, hc⟩, hadd⟩
        rw [ih (Fin.natAdd m ∘ blockVar (k := 4) ⟨0, by decide⟩) (Fin.append a b) hcs_lt,
          append_comp_natAdd] at hrec
        rw [eval_foConst x I c _ _ hc_lt, append_comp_natAdd] at hc
        rw [hMul] at hmul
        rw [hAdd] at hadd
        rw [hrec, hnv] at hmul
        rw [hc, ← hmul] at hadd
        exact hadd.symm
      · intro heq
        let u0 := domOfIdx (I := I) d (evalPolyList cs x.length)
        let u1 := domOfIdx (I := I) d x.length
        let u2 := domOfIdx (I := I) d (x.length * evalPolyList cs x.length)
        let u3 := domOfIdx (I := I) d c
        let b := concat4 u0 u1 u2 u3
        obtain ⟨hb0, hb1, hb2, hb3⟩ := concat4_blockVar u0 u1 u2 u3
        refine ⟨b, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
        · rw [ih (Fin.natAdd m ∘ blockVar (k := 4) ⟨0, by decide⟩) (Fin.append a b) hcs_lt,
            append_comp_natAdd, hb0]
          exact domIdx_domOfIdx d _ hcs_lt
        · rw [hb1]
          exact domIdx_domOfIdx d _ hn_lt
        · rw [hMul, hb1, hb0, hb2,
            domIdx_domOfIdx d _ hn_lt,
            domIdx_domOfIdx d _ hcs_lt,
            domIdx_domOfIdx d _ hprod_lt]
        · rw [eval_foConst x I c _ _ hc_lt, append_comp_natAdd, hb3]
          exact domIdx_domOfIdx d _ hc_lt
        · rw [hAdd, hb3, hb2,
            domIdx_domOfIdx d _ hc_lt,
            domIdx_domOfIdx d _ hprod_lt, heq]

/-- For every polynomial `Q : Polynomial ℕ`, there exists `d ≥ 1` such that
`Q.eval n < (n + 1) ^ d` for all `n ≥ 1`. -/
private lemma exists_pow_gt_poly (Q : Polynomial ℕ) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ n : ℕ, 1 ≤ n → Q.eval n < (n + 1) ^ d := by
  let C : ℕ := (Finset.range (Q.natDegree + 1)).sum (fun i => Q.coeff i) + 1
  refine ⟨Q.natDegree + C + 1, by omega, fun n hn => ?_⟩
  have h1 : Q.eval n ≤ C * (n + 1) ^ Q.natDegree := by
    rw [poly_eval_eq_sum_range]
    have hsum : ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * n ^ i ≤
        ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * (n + 1) ^ Q.natDegree := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : i ≤ Q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      refine Nat.mul_le_mul_left _ ?_
      calc n ^ i ≤ (n + 1) ^ i := Nat.pow_le_pow_left (Nat.le_succ n) i
        _ ≤ (n + 1) ^ Q.natDegree := Nat.pow_le_pow_right (Nat.succ_pos n) hi'
    calc ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * n ^ i
        ≤ ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * (n + 1) ^ Q.natDegree := hsum
      _ = (∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i) * (n + 1) ^ Q.natDegree :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ C * (n + 1) ^ Q.natDegree := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have h2 : C < (n + 1) ^ (C + 1) := by
    have hpow2 : ∀ k : ℕ, k < 2 ^ k := fun k => Nat.lt_two_pow_self
    have h2le : 2 ^ C ≤ (n + 1) ^ C := Nat.pow_le_pow_left (by omega) C
    have h2lt : (n + 1) ^ C ≤ (n + 1) ^ (C + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ C)
    exact lt_of_lt_of_le (hpow2 C) (le_trans h2le h2lt)
  have h3 : C * (n + 1) ^ Q.natDegree < (n + 1) ^ (C + 1) * (n + 1) ^ Q.natDegree :=
    Nat.mul_lt_mul_of_pos_right h2 (pow_pos (Nat.succ_pos n) Q.natDegree)
  have h4 : (n + 1) ^ (C + 1) * (n + 1) ^ Q.natDegree = (n + 1) ^ (Q.natDegree + C + 1) := by
    rw [← pow_add]; congr 1; omega
  omega

/-! ### 4C. Verifier Tableau Specification & Input Encoding Formulas -/

/-- Once `microStep M` reaches a halted configuration (`l = none`) at step `t₀`, stack heights
remain bounded by `(c.stk k).length + t₀` for ALL `t : ℕ` (including `t > t₀`). -/
private lemma iterate_microStep_halted_stk_length_le (M : FinTM2) (c : MicroCfg M) (k : M.K)
    {t₀ : ℕ} (hhalt : ((microStep M)^[t₀] c).l = none) (t : ℕ) :
    (((microStep M)^[t] c).stk k).length ≤ (c.stk k).length + t₀ := by
  by_cases ht : t ≤ t₀
  · have h := iterate_microStep_stk_length_le M c k t
    omega
  · have hsplit : t = (t - t₀) + t₀ := by omega
    rw [hsplit, Function.iterate_add_apply]
    have hc₀ : (microStep M)^[t₀] c =
        ⟨none, ((microStep M)^[t₀] c).var, ((microStep M)^[t₀] c).stk⟩ := by
      cases h : (microStep M)^[t₀] c with
      | mk l v s =>
          rw [h] at hhalt
          simp only at hhalt
          subst hhalt
          rfl
    rw [hc₀, iterate_microStep_halted]
    exact iterate_microStep_stk_length_le M c k t₀

/-- Length of `bitEncode (l : List Bool)` is `3 * l.length`. -/
private lemma length_bitEncode_list_bool (l : List Bool) :
    (BitstringEncoding.bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
      have hcons : BitstringEncoding.bitEncode (b :: l) =
          true :: b :: false :: BitstringEncoding.bitEncode l := rfl
      rw [hcons]
      simp only [List.length_cons, ih]
      omega

/-- Length of `bitEncode (x, w)` is `6 * x.length + 3 * w.length + 1`. -/
private lemma length_bitEncode_pair (x w : List Bool) :
    (BitstringEncoding.bitEncode (x, w)).length = 6 * x.length + 3 * w.length + 1 := by
  have hpair : BitstringEncoding.bitEncode (x, w) =
      BitstringEncoding.delimit (BitstringEncoding.bitEncode x) ++
        BitstringEncoding.bitEncode w := rfl
  rw [hpair, List.length_append, BitstringEncoding.length_delimit,
    length_bitEncode_list_bool x, length_bitEncode_list_bool w]
  omega

/-- Exact bit characterization of `bitEncode (l : List Bool)`. -/
private lemma getElem_bitEncode_list_bool (l : List Bool) (k : ℕ)
    (hk : k < (BitstringEncoding.bitEncode l).length) :
    (BitstringEncoding.bitEncode l)[k] = true ↔
      ∃ j : ℕ, j < l.length ∧
        (k = 3 * j ∨ (k = 3 * j + 1 ∧ ∃ hj : j < l.length, l[j]'hj = true)) := by
  induction l generalizing k with
  | nil =>
      rw [length_bitEncode_list_bool] at hk
      simp at hk
  | cons b l ih =>
      have hcons : BitstringEncoding.bitEncode (b :: l) =
          true :: b :: false :: BitstringEncoding.bitEncode l := rfl
      simp only [hcons] at hk ⊢
      match k with
      | 0 =>
          simp only [List.getElem_cons_zero, true_iff]
          exact ⟨0, Nat.succ_pos _, Or.inl rfl⟩
      | 1 =>
          simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          constructor
          · intro hb
            exact ⟨0, Nat.succ_pos _, Or.inr ⟨rfl, Nat.succ_pos _, hb⟩⟩
          · rintro ⟨j, hj, h1 | ⟨h2, _, hlj⟩⟩
            · omega
            · have hj0 : j = 0 := by omega
              subst hj0
              simpa using hlj
      | 2 =>
          simp only [List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true, false_iff]
          rintro ⟨j, _, h1 | ⟨h2, _, _⟩⟩ <;> omega
      | k + 3 =>
          have hk' : k < (BitstringEncoding.bitEncode l).length := by
            simp only [List.length_cons] at hk; omega
          simp only [List.getElem_cons_succ]
          rw [ih k hk']
          constructor
          · rintro ⟨j, hj, h1 | ⟨h2, hj', hlj⟩⟩
            · exact ⟨j + 1, Nat.succ_lt_succ hj, Or.inl (by omega)⟩
            · exact ⟨j + 1, Nat.succ_lt_succ hj, Or.inr ⟨by omega, Nat.succ_lt_succ hj', hlj⟩⟩
          · rintro ⟨j, hj, h1 | ⟨h2, hj', hlj⟩⟩
            · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
              exact ⟨j', Nat.lt_of_succ_lt_succ hj, Or.inl (by omega)⟩
            · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
              exact ⟨j', Nat.lt_of_succ_lt_succ hj,
                Or.inr ⟨by omega, Nat.lt_of_succ_lt_succ hj', hlj⟩⟩

/-- Exact bit characterization of `delimit (bitEncode (x : List Bool))`. -/
private lemma getElem_delimit_bitEncode_list_bool (x : List Bool) (k : ℕ)
    (hk : k < (BitstringEncoding.delimit (BitstringEncoding.bitEncode x)).length) :
    (BitstringEncoding.delimit (BitstringEncoding.bitEncode x))[k] = true ↔
      ∃ i : ℕ, i < x.length ∧
        (k = 6 * i ∨ k = 6 * i + 1 ∨ k = 6 * i + 2 ∨
          (k = 6 * i + 3 ∧ ∃ hi : i < x.length, x[i]'hi = true) ∨
          k = 6 * i + 4) := by
  induction x generalizing k with
  | nil =>
      have hnil : BitstringEncoding.delimit (BitstringEncoding.bitEncode ([] : List Bool)) =
          [false] := rfl
      simp only [hnil] at hk ⊢
      match k with
      | 0 => simp
      | k + 1 => simp at hk
  | cons b x ih =>
      have hcons : BitstringEncoding.delimit (BitstringEncoding.bitEncode (b :: x)) =
          true :: true :: true :: b :: true :: false ::
            BitstringEncoding.delimit (BitstringEncoding.bitEncode x) := rfl
      simp only [hcons] at hk ⊢
      match k with
      | 0 =>
          simp only [List.getElem_cons_zero, true_iff]
          exact ⟨0, Nat.succ_pos _, Or.inl rfl⟩
      | 1 =>
          simp only [List.getElem_cons_succ, List.getElem_cons_zero, true_iff]
          exact ⟨0, Nat.succ_pos _, Or.inr (Or.inl rfl)⟩
      | 2 =>
          simp only [List.getElem_cons_succ, List.getElem_cons_zero, true_iff]
          exact ⟨0, Nat.succ_pos _, Or.inr (Or.inr (Or.inl rfl))⟩
      | 3 =>
          simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          constructor
          · intro hb
            exact ⟨0, Nat.succ_pos _, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Nat.succ_pos _, hb⟩)))⟩
          · rintro ⟨i, _, h0 | h1 | h2 | ⟨h3, _, hxi⟩ | h4⟩
            · omega
            · omega
            · omega
            · have hi0 : i = 0 := by omega
              subst hi0; simpa using hxi
            · omega
      | 4 =>
          simp only [List.getElem_cons_succ, List.getElem_cons_zero, true_iff]
          exact ⟨0, Nat.succ_pos _, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
      | 5 =>
          simp only [List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true, false_iff]
          rintro ⟨i, _, h0 | h1 | h2 | ⟨h3, _, _⟩ | h4⟩ <;> omega
      | k + 6 =>
          have hk' : k < (BitstringEncoding.delimit (BitstringEncoding.bitEncode x)).length := by
            simp only [List.length_cons] at hk; omega
          simp only [List.getElem_cons_succ]
          rw [ih k hk']
          constructor
          · rintro ⟨i, hi, h0 | h1 | h2 | ⟨h3, hi', hxi⟩ | h4⟩
            · exact ⟨i + 1, Nat.succ_lt_succ hi, Or.inl (by omega)⟩
            · exact ⟨i + 1, Nat.succ_lt_succ hi, Or.inr (Or.inl (by omega))⟩
            · exact ⟨i + 1, Nat.succ_lt_succ hi, Or.inr (Or.inr (Or.inl (by omega)))⟩
            · exact ⟨i + 1, Nat.succ_lt_succ hi,
                Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, Nat.succ_lt_succ hi', hxi⟩)))⟩
            · exact ⟨i + 1, Nat.succ_lt_succ hi,
                Or.inr (Or.inr (Or.inr (Or.inr (by omega))))⟩
          · rintro ⟨i, hi, h0 | h1 | h2 | ⟨h3, hi', hxi⟩ | h4⟩
            · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
              exact ⟨i', Nat.lt_of_succ_lt_succ hi, Or.inl (by omega)⟩
            · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
              exact ⟨i', Nat.lt_of_succ_lt_succ hi, Or.inr (Or.inl (by omega))⟩
            · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
              exact ⟨i', Nat.lt_of_succ_lt_succ hi, Or.inr (Or.inr (Or.inl (by omega)))⟩
            · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
              exact ⟨i', Nat.lt_of_succ_lt_succ hi,
                Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, Nat.lt_of_succ_lt_succ hi', hxi⟩)))⟩
            · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
              exact ⟨i', Nat.lt_of_succ_lt_succ hi,
                Or.inr (Or.inr (Or.inr (Or.inr (by omega))))⟩

/-- Exact bit characterization of `bitEncode (x, w)` for any pair of bitstrings. -/
private lemma getElem_bitEncode_pair_iff (x w : List Bool) (idx : ℕ)
    (hidx : idx < (BitstringEncoding.bitEncode (x, w)).length) :
    (BitstringEncoding.bitEncode (x, w))[idx] = true ↔
      (∃ i : ℕ, i < x.length ∧
        (idx = 6 * i ∨ idx = 6 * i + 1 ∨ idx = 6 * i + 2 ∨
          (idx = 6 * i + 3 ∧ ∃ hi : i < x.length, x[i]'hi = true) ∨
          idx = 6 * i + 4)) ∨
      (∃ j : ℕ, j < w.length ∧
        (idx = 6 * x.length + 1 + 3 * j ∨
          (idx = 6 * x.length + 1 + 3 * j + 1 ∧ ∃ hj : j < w.length, w[j]'hj = true))) := by
  have hpair : BitstringEncoding.bitEncode (x, w) =
      BitstringEncoding.delimit (BitstringEncoding.bitEncode x) ++
        BitstringEncoding.bitEncode w := rfl
  have hlen1 : (BitstringEncoding.delimit (BitstringEncoding.bitEncode x)).length =
      6 * x.length + 1 := by
    rw [BitstringEncoding.length_delimit, length_bitEncode_list_bool]; omega
  have hlen2 : (BitstringEncoding.bitEncode w).length = 3 * w.length :=
    length_bitEncode_list_bool w
  simp only [hpair] at hidx ⊢
  by_cases hlt : idx < (BitstringEncoding.delimit (BitstringEncoding.bitEncode x)).length
  · rw [List.getElem_append_left hlt, getElem_delimit_bitEncode_list_bool x idx hlt]
    constructor
    · exact Or.inl
    · rintro (hL | ⟨j, _, h1 | ⟨h2, _, _⟩⟩)
      · exact hL
      · omega
      · omega
  · have hge : (BitstringEncoding.delimit (BitstringEncoding.bitEncode x)).length ≤ idx :=
      Nat.le_of_not_lt hlt
    rw [List.getElem_append_right hge]
    have hsub : idx - (BitstringEncoding.delimit (BitstringEncoding.bitEncode x)).length <
        (BitstringEncoding.bitEncode w).length := by
      rw [List.length_append] at hidx; omega
    rw [getElem_bitEncode_list_bool w _ hsub]
    constructor
    · rintro ⟨j, hj, h1 | ⟨h2, hj', hwj⟩⟩
      · exact Or.inr ⟨j, hj, Or.inl (by omega)⟩
      · exact Or.inr ⟨j, hj, Or.inr ⟨by omega, hj', hwj⟩⟩
    · rintro (⟨i, hi, h0 | h1 | h2 | ⟨h3, _, _⟩ | h4⟩ | ⟨j, hj, h1 | ⟨h2, hj', hwj⟩⟩)
      · omega
      · omega
      · omega
      · omega
      · omega
      · exact ⟨j, hj, Or.inl (by omega)⟩
      · exact ⟨j, hj, Or.inr ⟨by omega, hj', hwj⟩⟩

/-- Combined finite control state `(micro-label, finite variable state)` of `M`. -/
private abbrev QState (M : FinTM2) : Type := MicroLabel M × M.σ

/-- Finite reachable stack-cell symbol `(stack k, symbol a ∈ reachSyms M outA k)`. -/
private abbrev CellSym (M : FinTM2) (outA : M.Γ M.k₁ ≃ Bool) : Type :=
  Σ k : M.K, { a : M.Γ k // a ∈ reachSyms M outA k }

@[instance_reducible]
private noncomputable def qStateFintype (M : FinTM2) : Fintype (QState M) :=
  letI := microLabelFintype M
  letI := M.σFin
  inferInstance

@[instance_reducible]
private noncomputable def cellSymFintype (M : FinTM2) (outA : M.Γ M.k₁ ≃ Bool) :
    Fintype (CellSym M outA) :=
  letI := M.kFin
  inferInstance

/-- Bundled parameters for a fixed verifier tableau over `d`-tuples. -/
private structure TabSpec where
  M : FinTM2
  inA : M.Γ M.k₀ ≃ Bool
  outA : M.Γ M.k₁ ≃ Bool
  p : Polynomial ℕ
  d : ℕ
  hd : 1 ≤ d
  nQ : ℕ
  eQ : QState M ≃ Fin nQ
  nK : ℕ
  eK : M.K ≃ Fin nK
  nC : ℕ
  eC : CellSym M outA ≃ Fin nC

/-- Tail of the tableau relation arities (after `Add` and `Mul`). -/
private def TabSpec.restArities (S : TabSpec) : List ℕ :=
  [S.d, S.d] ++ List.replicate S.nQ S.d ++
    List.replicate S.nK (2 * S.d) ++ List.replicate S.nC (2 * S.d)

/-- Full arity list for the verifier tableau:
- `0`: `Add` (`3*d`)
- `1`: `Mul` (`3*d`)
- `2`: `WLen` (`d`)
- `3`: `WBit` (`d`)
- `4 .. 4+nQ-1`: `State_q` (`d`)
- `4+nQ .. 4+nQ+nK-1`: `Top_k` (`2*d`)
- `4+nQ+nK .. 4+nQ+nK+nC-1`: `Cell_{k,a}` (`2*d`) -/
private abbrev TabSpec.arities (S : TabSpec) : List ℕ :=
  3 * S.d :: 3 * S.d :: S.restArities

private lemma TabSpec.arities_length (S : TabSpec) :
    S.arities.length = 4 + S.nQ + S.nK + S.nC := by
  simp only [TabSpec.arities, TabSpec.restArities, List.length_cons, List.length_append,
    List.length_replicate, List.length_nil]
  omega

private def TabSpec.idxWLen (S : TabSpec) : Fin S.arities.length :=
  ⟨2, by rw [S.arities_length]; omega⟩

private def TabSpec.idxWBit (S : TabSpec) : Fin S.arities.length :=
  ⟨3, by rw [S.arities_length]; omega⟩

private def TabSpec.idxState (S : TabSpec) (q : QState S.M) : Fin S.arities.length :=
  ⟨4 + (S.eQ q).val, by rw [S.arities_length]; have := (S.eQ q).isLt; omega⟩

private def TabSpec.idxTop (S : TabSpec) (k : S.M.K) : Fin S.arities.length :=
  ⟨4 + S.nQ + (S.eK k).val, by rw [S.arities_length]; have := (S.eK k).isLt; omega⟩

private def TabSpec.idxCell (S : TabSpec) (c : CellSym S.M S.outA) : Fin S.arities.length :=
  ⟨4 + S.nQ + S.nK + (S.eC c).val, by rw [S.arities_length]; have := (S.eC c).isLt; omega⟩

private lemma TabSpec.arity_wlen (S : TabSpec) : S.arities[S.idxWLen] = S.d := by
  simp [TabSpec.arities, TabSpec.restArities, TabSpec.idxWLen]

private lemma TabSpec.arity_wbit (S : TabSpec) : S.arities[S.idxWBit] = S.d := by
  simp [TabSpec.arities, TabSpec.restArities, TabSpec.idxWBit]

private lemma TabSpec.arity_state (S : TabSpec) (q : QState S.M) :
    S.arities[S.idxState q] = S.d := by
  have hlt : (S.eQ q).val < S.nQ := (S.eQ q).isLt
  have hsplit : S.arities = [3 * S.d, 3 * S.d, S.d, S.d] ++
      (List.replicate S.nQ S.d ++ List.replicate S.nK (2 * S.d) ++
        List.replicate S.nC (2 * S.d)) := by
    simp [TabSpec.arities, TabSpec.restArities]
  simp only [TabSpec.idxState, Fin.getElem_fin, hsplit]
  rw [List.getElem_append_right (by simp), List.getElem_append_left (by simp; omega),
    List.getElem_append_left (by simp [hlt])]
  exact List.getElem_replicate _

private lemma TabSpec.arity_top (S : TabSpec) (k : S.M.K) :
    S.arities[S.idxTop k] = 2 * S.d := by
  have hlt : (S.eK k).val < S.nK := (S.eK k).isLt
  have hsplit : S.arities = [3 * S.d, 3 * S.d, S.d, S.d] ++
      (List.replicate S.nQ S.d ++ List.replicate S.nK (2 * S.d) ++
        List.replicate S.nC (2 * S.d)) := by
    simp [TabSpec.arities, TabSpec.restArities]
  simp only [TabSpec.idxTop, Fin.getElem_fin, hsplit]
  rw [List.getElem_append_right (by simp; omega), List.getElem_append_left (by simp; omega),
    List.getElem_append_right (by simp; omega)]
  exact List.getElem_replicate _

private lemma TabSpec.arity_cell (S : TabSpec) (c : CellSym S.M S.outA) :
    S.arities[S.idxCell c] = 2 * S.d := by
  have hlt : (S.eC c).val < S.nC := (S.eC c).isLt
  have hsplit : S.arities = [3 * S.d, 3 * S.d, S.d, S.d] ++
      (List.replicate S.nQ S.d ++ List.replicate S.nK (2 * S.d) ++
        List.replicate S.nC (2 * S.d)) := by
    simp [TabSpec.arities, TabSpec.restArities]
  simp only [TabSpec.idxCell, Fin.getElem_fin, hsplit]
  rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega),
    List.getElem_replicate]

/-- Index-preserving cast on `Fin`, avoiding `Eq.rec`. -/
private def finCast {a b : ℕ} (h : a = b) (i : Fin a) : Fin b :=
  ⟨i.val, h ▸ i.isLt⟩

private lemma finCast_comp_symm {a b : ℕ} (h : a = b) :
    finCast h ∘ finCast h.symm = id := by
  funext i; rfl

private lemma finCast_symm_comp {a b : ℕ} (h : a = b) :
    finCast h.symm ∘ finCast h = id := by
  funext i; rfl

private lemma concat2_blockVar {α : Type*} {d : ℕ} (u₀ u₁ : Fin d → α) :
    (concat2 u₀ u₁ ∘ blockVar (k := 2) ⟨0, by decide⟩ = u₀) ∧
    (concat2 u₀ u₁ ∘ blockVar (k := 2) ⟨1, by decide⟩ = u₁) := by
  refine ⟨?_, ?_⟩ <;> funext i
  · simp only [Function.comp_apply, concat2, blockVar, Nat.zero_mul, Nat.zero_add, i.isLt,
      ↓reduceDIte]
  · have h1 : ¬ (1 * d + i.val < d) := by omega
    simp only [Function.comp_apply, concat2, blockVar, h1, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp; omega

private lemma snoc_comp_castSucc {α : Type*} {m d : ℕ} (a : Fin m → α) (b : α)
    (u : Fin d → Fin m) :
    Fin.snoc a b ∘ Fin.castSucc ∘ u = a ∘ u := by
  funext i; simp [Fin.snoc_castSucc]

/-- Semantic 1-tuple relation lookup over `domRel`. -/
private def rel1 {arities : List ℕ} {d : ℕ} {x : List Bool}
    (I : ∀ i : Fin arities.length, (Fin arities[i] → (stringStruct x).Dom) → Prop)
    (r : Fin arities.length) (hr : arities[r] = d)
    (u : Fin d → (extendStruct (stringStruct x) I).Dom) : Prop :=
  domRel I r (u ∘ finCast hr)

/-- Semantic 2-tuple relation lookup over `domRel`. -/
private def rel2 {arities : List ℕ} {d : ℕ} {x : List Bool}
    (I : ∀ i : Fin arities.length, (Fin arities[i] → (stringStruct x).Dom) → Prop)
    (r : Fin arities.length) (hr : arities[r] = 2 * d)
    (u v : Fin d → (extendStruct (stringStruct x) I).Dom) : Prop :=
  domRel I r (concat2 u v ∘ finCast hr)

/-- Atomic 1-tuple relation formula. -/
private def foRel1 {arities : List ℕ} {d m : ℕ}
    (r : Fin arities.length) (hr : arities[r] = d) (u : Fin d → Fin m) :
    FOFormula (extendSig binStringSig arities) m :=
  FOFormula.rel (Sum.inr r) (u ∘ finCast hr)

/-- Atomic 2-tuple relation formula. -/
private def foRel2 {arities : List ℕ} {d m : ℕ}
    (r : Fin arities.length) (hr : arities[r] = 2 * d) (u v : Fin d → Fin m) :
    FOFormula (extendSig binStringSig arities) m :=
  FOFormula.rel (Sum.inr r) (concat2 u v ∘ finCast hr)

private lemma eval_foRel1 {arities : List ℕ} {d m : ℕ} (x : List Bool)
    (I : ∀ i : Fin arities.length, (Fin arities[i] → (stringStruct x).Dom) → Prop)
    (r : Fin arities.length) (hr : arities[r] = d)
    (u : Fin d → Fin m) (a : Fin m → (extendStruct (stringStruct x) I).Dom) :
    (foRel1 r hr u).eval (extendStruct (stringStruct x) I) a ↔
      rel1 I r hr (a ∘ u) := Iff.rfl

private lemma eval_foRel2 {arities : List ℕ} {d m : ℕ} (x : List Bool)
    (I : ∀ i : Fin arities.length, (Fin arities[i] → (stringStruct x).Dom) → Prop)
    (r : Fin arities.length) (hr : arities[r] = 2 * d)
    (u v : Fin d → Fin m) (a : Fin m → (extendStruct (stringStruct x) I).Dom) :
    (foRel2 r hr u v).eval (extendStruct (stringStruct x) I) a ↔
      rel2 I r hr (a ∘ u) (a ∘ v) := by
  simp only [foRel2, FOFormula.eval, extendStruct]
  change domRel I r ((a ∘ concat2 u v) ∘ finCast hr) ↔ rel2 I r hr (a ∘ u) (a ∘ v)
  rw [comp_concat2]
  exact Iff.rfl

private def foWLen (S : TabSpec) {m : ℕ} (u : Fin S.d → Fin m) :
    FOFormula (extendSig binStringSig S.arities) m :=
  foRel1 S.idxWLen S.arity_wlen u

private def foWBit (S : TabSpec) {m : ℕ} (u : Fin S.d → Fin m) :
    FOFormula (extendSig binStringSig S.arities) m :=
  foRel1 S.idxWBit S.arity_wbit u

private def foState (S : TabSpec) (q : QState S.M) {m : ℕ} (u : Fin S.d → Fin m) :
    FOFormula (extendSig binStringSig S.arities) m :=
  foRel1 (S.idxState q) (S.arity_state q) u

private def foTop (S : TabSpec) (k : S.M.K) {m : ℕ} (t h : Fin S.d → Fin m) :
    FOFormula (extendSig binStringSig S.arities) m :=
  foRel2 (S.idxTop k) (S.arity_top k) t h

private def foCell (S : TabSpec) (c : CellSym S.M S.outA) {m : ℕ} (t p : Fin S.d → Fin m) :
    FOFormula (extendSig binStringSig S.arities) m :=
  foRel2 (S.idxCell c) (S.arity_cell c) t p

/-- FO formula asserting that a unique index `i : Fin n` satisfies `f i`. -/
private def foUniqueFin {σ : RelSig} {m n : ℕ} (f : Fin n → FOFormula σ m) : FOFormula σ m :=
  FOFormula.disjFin fun i =>
    FOFormula.and (f i)
      (FOFormula.conjFin fun j => if j = i then f i else FOFormula.not (f j))

private lemma eval_foUniqueFin {σ : RelSig} {m n : ℕ} (A : RelStruct σ)
    (f : Fin n → FOFormula σ m) (a : Fin m → A.Dom) :
    (foUniqueFin f).eval A a ↔ ∃! i : Fin n, (f i).eval A a := by
  simp only [foUniqueFin, FOFormula.eval_disjFin, FOFormula.eval_and, FOFormula.eval_conjFin]
  constructor
  · rintro ⟨i, hi, hall⟩
    refine ⟨i, hi, fun j hj => ?_⟩
    by_contra hne
    have h := hall j
    simp only [hne, ↓reduceIte, FOFormula.eval_not] at h
    exact h hj
  · rintro ⟨i, hi, huniq⟩
    refine ⟨i, hi, fun j => ?_⟩
    by_cases hje : j = i
    · simp only [hje, ↓reduceIte]; exact hi
    · simp only [hje, ↓reduceIte, FOFormula.eval_not]
      intro hj; exact hje (huniq j hj)

/-- FO sentence characterizing the empty bitstring `x = []` (domain of size 1). -/
private def foIsEmpty {arities : List ℕ} : FOFormula (extendSig binStringSig arities) 0 :=
  FOFormula.all (FOFormula.all (FOFormula.eq ⟨0, by decide⟩ ⟨1, by decide⟩))

private lemma eval_foIsEmpty {arities : List ℕ} (x : List Bool)
    (I : ∀ i : Fin arities.length, (Fin arities[i] → (stringStruct x).Dom) → Prop) :
    (foIsEmpty (arities := arities)).eval (extendStruct (stringStruct x) I) Fin.elim0 ↔
      x = [] := by
  simp only [foIsEmpty, FOFormula.eval_all, FOFormula.eval]
  constructor
  · intro h
    cases x with
    | nil => rfl
    | cons b xs =>
        have heq := h ⟨0, Nat.succ_pos _⟩ ⟨1, by simp⟩
        have hv : (0 : ℕ) = 1 := congrArg Fin.val heq
        omega
  · rintro rfl a b
    exact @Subsingleton.elim (Fin 1) inferInstance _ _

/-- Build a second-order tableau interpretation from high-level numeric predicates. -/
private def mkTabInterp (S : TabSpec) (x : List Bool)
    (PAdd PMul : ℕ → ℕ → ℕ → Prop)
    (PWLen PWBit : ℕ → Prop)
    (PState : QState S.M → ℕ → Prop)
    (PTop : S.M.K → ℕ → ℕ → Prop)
    (PCell : CellSym S.M S.outA → ℕ → ℕ → Prop) :
    ∀ i : Fin S.arities.length, (Fin S.arities[i] → (stringStruct x).Dom) → Prop :=
  fun i v =>
    if h0 : i.val = 0 then
      have hi : i = ⟨0, by rw [S.arities_length]; omega⟩ := Fin.ext h0
      have ha : S.arities[i] = 3 * S.d :=
        congrArg (fun j : Fin S.arities.length => S.arities[j]) hi
      let v' : Fin (3 * S.d) → Fin (x.length + 1) := v ∘ finCast ha.symm
      PAdd (tupleIdx x.length (v' ∘ blockVar (k := 3) ⟨0, by decide⟩))
           (tupleIdx x.length (v' ∘ blockVar (k := 3) ⟨1, by decide⟩))
           (tupleIdx x.length (v' ∘ blockVar (k := 3) ⟨2, by decide⟩))
    else if h1 : i.val = 1 then
      have hi : i = ⟨1, by rw [S.arities_length]; omega⟩ := Fin.ext h1
      have ha : S.arities[i] = 3 * S.d :=
        congrArg (fun j : Fin S.arities.length => S.arities[j]) hi
      let v' : Fin (3 * S.d) → Fin (x.length + 1) := v ∘ finCast ha.symm
      PMul (tupleIdx x.length (v' ∘ blockVar (k := 3) ⟨0, by decide⟩))
           (tupleIdx x.length (v' ∘ blockVar (k := 3) ⟨1, by decide⟩))
           (tupleIdx x.length (v' ∘ blockVar (k := 3) ⟨2, by decide⟩))
    else if h2 : i.val = 2 then
      have hi : i = S.idxWLen := Fin.ext h2
      have ha : S.arities[i] = S.d :=
        (congrArg (fun j : Fin S.arities.length => S.arities[j]) hi).trans S.arity_wlen
      PWLen (tupleIdx x.length (v ∘ finCast ha.symm))
    else if h3 : i.val = 3 then
      have hi : i = S.idxWBit := Fin.ext h3
      have ha : S.arities[i] = S.d :=
        (congrArg (fun j : Fin S.arities.length => S.arities[j]) hi).trans S.arity_wbit
      PWBit (tupleIdx x.length (v ∘ finCast ha.symm))
    else if hQ : i.val < 4 + S.nQ then
      let q := S.eQ.symm ⟨i.val - 4, by omega⟩
      have hi : i = S.idxState q := by
        apply Fin.ext; simp [TabSpec.idxState, q]; omega
      have ha : S.arities[i] = S.d :=
        (congrArg (fun j : Fin S.arities.length => S.arities[j]) hi).trans (S.arity_state q)
      PState q (tupleIdx x.length (v ∘ finCast ha.symm))
    else if hK : i.val < 4 + S.nQ + S.nK then
      let k := S.eK.symm ⟨i.val - (4 + S.nQ), by omega⟩
      have hi : i = S.idxTop k := by
        apply Fin.ext; simp [TabSpec.idxTop, k]; omega
      have ha : S.arities[i] = 2 * S.d :=
        (congrArg (fun j : Fin S.arities.length => S.arities[j]) hi).trans (S.arity_top k)
      let v' : Fin (2 * S.d) → Fin (x.length + 1) := v ∘ finCast ha.symm
      PTop k (tupleIdx x.length (v' ∘ blockVar (k := 2) ⟨0, by decide⟩))
             (tupleIdx x.length (v' ∘ blockVar (k := 2) ⟨1, by decide⟩))
    else
      have hC : i.val < 4 + S.nQ + S.nK + S.nC := by
        have hlen := S.arities_length
        have hilt := i.isLt
        omega
      let c := S.eC.symm ⟨i.val - (4 + S.nQ + S.nK), by omega⟩
      have hi : i = S.idxCell c := by
        apply Fin.ext; simp [TabSpec.idxCell, c]; omega
      have ha : S.arities[i] = 2 * S.d :=
        (congrArg (fun j : Fin S.arities.length => S.arities[j]) hi).trans (S.arity_cell c)
      let v' : Fin (2 * S.d) → Fin (x.length + 1) := v ∘ finCast ha.symm
      PCell c (tupleIdx x.length (v' ∘ blockVar (k := 2) ⟨0, by decide⟩))
              (tupleIdx x.length (v' ∘ blockVar (k := 2) ⟨1, by decide⟩))

private lemma mkTabInterp_add (S : TabSpec) (x : List Bool)
    (PAdd PMul : ℕ → ℕ → ℕ → Prop) (PWLen PWBit : ℕ → Prop)
    (PState : QState S.M → ℕ → Prop) (PTop : S.M.K → ℕ → ℕ → Prop)
    (PCell : CellSym S.M S.outA → ℕ → ℕ → Prop)
    (u v w : Fin S.d → (extendStruct (stringStruct x)
      (mkTabInterp S x PAdd PMul PWLen PWBit PState PTop PCell)).Dom) :
    domRel (mkTabInterp S x PAdd PMul PWLen PWBit PState PTop PCell) ⟨0, by simp [TabSpec.arities]⟩
      (concat3 u v w) ↔ PAdd (domIdx u) (domIdx v) (domIdx w) := by
  simp only [domRel, mkTabInterp, ↓reduceDIte]
  obtain ⟨h0, h1, h2⟩ := concat3_blockVar u v w
  change PAdd (domIdx (concat3 u v w ∘ blockVar (k := 3) ⟨0, by decide⟩))
              (domIdx (concat3 u v w ∘ blockVar (k := 3) ⟨1, by decide⟩))
              (domIdx (concat3 u v w ∘ blockVar (k := 3) ⟨2, by decide⟩)) ↔ _
  rw [h0, h1, h2]

private lemma mkTabInterp_mul (S : TabSpec) (x : List Bool)
    (PAdd PMul : ℕ → ℕ → ℕ → Prop) (PWLen PWBit : ℕ → Prop)
    (PState : QState S.M → ℕ → Prop) (PTop : S.M.K → ℕ → ℕ → Prop)
    (PCell : CellSym S.M S.outA → ℕ → ℕ → Prop)
    (u v w : Fin S.d → (extendStruct (stringStruct x)
      (mkTabInterp S x PAdd PMul PWLen PWBit PState PTop PCell)).Dom) :
    domRel (mkTabInterp S x PAdd PMul PWLen PWBit PState PTop PCell) ⟨1, by simp [TabSpec.arities]⟩
      (concat3 u v w) ↔ PMul (domIdx u) (domIdx v) (domIdx w) := by
  simp only [domRel, mkTabInterp, show (1 : ℕ) ≠ 0 by decide, ↓reduceDIte]
  obtain ⟨h0, h1, h2⟩ := concat3_blockVar u v w
  change PMul (domIdx (concat3 u v w ∘ blockVar (k := 3) ⟨0, by decide⟩))
              (domIdx (concat3 u v w ∘ blockVar (k := 3) ⟨1, by decide⟩))
              (domIdx (concat3 u v w ∘ blockVar (k := 3) ⟨2, by decide⟩)) ↔ _
  rw [h0, h1, h2]

private lemma mkTabInterp_wlen (S : TabSpec) (x : List Bool)
    (PAdd PMul : ℕ → ℕ → ℕ → Prop) (PWLen PWBit : ℕ → Prop)
    (PState : QState S.M → ℕ → Prop) (PTop : S.M.K → ℕ → ℕ → Prop)
    (PCell : CellSym S.M S.outA → ℕ → ℕ → Prop)
    (u : Fin S.d → (extendStruct (stringStruct x)
      (mkTabInterp S x PAdd PMul PWLen PWBit PState PTop PCell)).Dom) :
    rel1 (mkTabInterp S x PAdd PMul PWLen PWBit PState PTop PCell) S.idxWLen S.arity_wlen u ↔
      PWLen (domIdx u) := by
  simp only [rel1, domRel, mkTabInterp, TabSpec.idxWLen,
    show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceDIte]
  have hcomp : (u ∘ finCast S.arity_wlen) ∘ finCast S.arity_wlen.symm = u := by
    rw [Function.comp_assoc, finCast_comp_symm]; rfl
  change PWLen (domIdx ((u ∘ finCast S.arity_wlen) ∘ finCast S.arity_wlen.symm)) ↔ _
  rw [hcomp]

private lemma mkTabInterp_wbit (S : TabSpec) (x : List Bool)
    (PAdd PMul : ℕ → ℕ → ℕ → Prop) (PWLen PWBit : ℕ → Prop)
    (PState : QState S.M → ℕ → Prop) (PTop : S.M.K → ℕ → ℕ → Prop)
    (PCell : CellSym S.M S.outA → ℕ → ℕ → Prop)
    (u : Fin S.d → (extendStruct (stringStruct x)
      (mkTabInterp S x PAdd PMul PWLen PWBit PState PTop PCell)).Dom) :
    rel1 (mkTabInterp S x PAdd PMul PWLen PWBit PState PTop PCell) S.idxWBit S.arity_wbit u ↔
      PWBit (domIdx u) := by
  simp only [rel1, domRel, mkTabInterp, TabSpec.idxWBit,
    show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceDIte]
  have hcomp : (u ∘ finCast S.arity_wbit) ∘ finCast S.arity_wbit.symm = u := by
    rw [Function.comp_assoc, finCast_comp_symm]; rfl
  change PWBit (domIdx ((u ∘ finCast S.arity_wbit) ∘ finCast S.arity_wbit.symm)) ↔ _
  rw [hcomp]

private lemma mkTabInterp_state (S : TabSpec) (x : List Bool)
    (PAdd PMul : ℕ → ℕ → ℕ → Prop) (PWLen PWBit : ℕ → Prop)
    (PState : QState S.M → ℕ → Prop) (PTop : S.M.K → ℕ → ℕ → Prop)
    (PCell : CellSym S.M S.outA → ℕ → ℕ → Prop) (q : QState S.M)
    (u : Fin S.d → (extendStruct (stringStruct x)
      (mkTabInterp S x PAdd PMul PWLen PWBit PState PTop PCell)).Dom) :
    rel1 (mkTabInterp S x PAdd PMul PWLen PWBit PState PTop PCell)
      (S.idxState q) (S.arity_state q) u ↔ PState q (domIdx u) := by
  have hlt : 4 + (S.eQ q).val < 4 + S.nQ := by have := (S.eQ q).isLt; omega
  have hne0 : 4 + (S.eQ q).val ≠ 0 := by omega
  have hne1 : 4 + (S.eQ q).val ≠ 1 := by omega
  have hne2 : 4 + (S.eQ q).val ≠ 2 := by omega
  have hne3 : 4 + (S.eQ q).val ≠ 3 := by omega
  simp only [rel1, domRel, mkTabInterp, TabSpec.idxState, hne0, hne1, hne2, hne3, hlt, ↓reduceDIte]
  have hq : S.eQ.symm ⟨4 + (S.eQ q).val - 4, by omega⟩ = q := by
    have : (⟨4 + (S.eQ q).val - 4, by omega⟩ : Fin S.nQ) = S.eQ q := by
      apply Fin.ext; dsimp; omega
    rw [this, Equiv.symm_apply_apply]
  have hcomp : (u ∘ finCast (S.arity_state q)) ∘ finCast (S.arity_state q).symm = u := by
    rw [Function.comp_assoc, finCast_comp_symm]; rfl
  change PState (S.eQ.symm ⟨4 + (S.eQ q).val - 4, by omega⟩)
    (domIdx ((u ∘ finCast (S.arity_state q)) ∘ finCast (S.arity_state q).symm)) ↔ _
  rw [hq, hcomp]

private lemma mkTabInterp_top (S : TabSpec) (x : List Bool)
    (PAdd PMul : ℕ → ℕ → ℕ → Prop) (PWLen PWBit : ℕ → Prop)
    (PState : QState S.M → ℕ → Prop) (PTop : S.M.K → ℕ → ℕ → Prop)
    (PCell : CellSym S.M S.outA → ℕ → ℕ → Prop) (k : S.M.K)
    (u v : Fin S.d → (extendStruct (stringStruct x)
      (mkTabInterp S x PAdd PMul PWLen PWBit PState PTop PCell)).Dom) :
    rel2 (mkTabInterp S x PAdd PMul PWLen PWBit PState PTop PCell)
      (S.idxTop k) (S.arity_top k) u v ↔ PTop k (domIdx u) (domIdx v) := by
  have hlt : 4 + S.nQ + (S.eK k).val < 4 + S.nQ + S.nK := by have := (S.eK k).isLt; omega
  have hne0 : 4 + S.nQ + (S.eK k).val ≠ 0 := by omega
  have hne1 : 4 + S.nQ + (S.eK k).val ≠ 1 := by omega
  have hne2 : 4 + S.nQ + (S.eK k).val ≠ 2 := by omega
  have hne3 : 4 + S.nQ + (S.eK k).val ≠ 3 := by omega
  have hnQ : ¬ (4 + S.nQ + (S.eK k).val < 4 + S.nQ) := by omega
  simp only [rel2, domRel, mkTabInterp, TabSpec.idxTop,
    hne0, hne1, hne2, hne3, hnQ, hlt, ↓reduceDIte]
  have hk : S.eK.symm ⟨4 + S.nQ + (S.eK k).val - (4 + S.nQ), by omega⟩ = k := by
    have : (⟨4 + S.nQ + (S.eK k).val - (4 + S.nQ), by omega⟩ : Fin S.nK) = S.eK k := by
      apply Fin.ext; dsimp; omega
    rw [this, Equiv.symm_apply_apply]
  have hcomp : (concat2 u v ∘ finCast (S.arity_top k)) ∘ finCast (S.arity_top k).symm =
      concat2 u v := by
    rw [Function.comp_assoc, finCast_comp_symm]; rfl
  obtain ⟨h0, h1⟩ := concat2_blockVar u v
  change PTop (S.eK.symm ⟨4 + S.nQ + (S.eK k).val - (4 + S.nQ), by omega⟩)
    (domIdx (((concat2 u v ∘ finCast (S.arity_top k)) ∘ finCast (S.arity_top k).symm) ∘
      blockVar (k := 2) ⟨0, by decide⟩))
    (domIdx (((concat2 u v ∘ finCast (S.arity_top k)) ∘ finCast (S.arity_top k).symm) ∘
      blockVar (k := 2) ⟨1, by decide⟩)) ↔ _
  rw [hk, hcomp, h0, h1]

private lemma mkTabInterp_cell (S : TabSpec) (x : List Bool)
    (PAdd PMul : ℕ → ℕ → ℕ → Prop) (PWLen PWBit : ℕ → Prop)
    (PState : QState S.M → ℕ → Prop) (PTop : S.M.K → ℕ → ℕ → Prop)
    (PCell : CellSym S.M S.outA → ℕ → ℕ → Prop) (c : CellSym S.M S.outA)
    (u v : Fin S.d → (extendStruct (stringStruct x)
      (mkTabInterp S x PAdd PMul PWLen PWBit PState PTop PCell)).Dom) :
    rel2 (mkTabInterp S x PAdd PMul PWLen PWBit PState PTop PCell)
      (S.idxCell c) (S.arity_cell c) u v ↔ PCell c (domIdx u) (domIdx v) := by
  have hne0 : 4 + S.nQ + S.nK + (S.eC c).val ≠ 0 := by omega
  have hne1 : 4 + S.nQ + S.nK + (S.eC c).val ≠ 1 := by omega
  have hne2 : 4 + S.nQ + S.nK + (S.eC c).val ≠ 2 := by omega
  have hne3 : 4 + S.nQ + S.nK + (S.eC c).val ≠ 3 := by omega
  have hnQ : ¬ (4 + S.nQ + S.nK + (S.eC c).val < 4 + S.nQ) := by omega
  have hnK : ¬ (4 + S.nQ + S.nK + (S.eC c).val < 4 + S.nQ + S.nK) := by omega
  simp only [rel2, domRel, mkTabInterp, TabSpec.idxCell,
    hne0, hne1, hne2, hne3, hnQ, hnK, ↓reduceDIte]
  have hc : S.eC.symm ⟨4 + S.nQ + S.nK + (S.eC c).val - (4 + S.nQ + S.nK), by
      have := (S.eC c).isLt; omega⟩ = c := by
    have : (⟨4 + S.nQ + S.nK + (S.eC c).val - (4 + S.nQ + S.nK), by
        have := (S.eC c).isLt; omega⟩ : Fin S.nC) = S.eC c := by
      apply Fin.ext; dsimp; omega
    rw [this, Equiv.symm_apply_apply]
  have hcomp : (concat2 u v ∘ finCast (S.arity_cell c)) ∘ finCast (S.arity_cell c).symm =
      concat2 u v := by
    rw [Function.comp_assoc, finCast_comp_symm]; rfl
  obtain ⟨h0, h1⟩ := concat2_blockVar u v
  change PCell (S.eC.symm ⟨4 + S.nQ + S.nK + (S.eC c).val - (4 + S.nQ + S.nK), by
      have := (S.eC c).isLt; omega⟩)
    (domIdx (((concat2 u v ∘ finCast (S.arity_cell c)) ∘ finCast (S.arity_cell c).symm) ∘
      blockVar (k := 2) ⟨0, by decide⟩))
    (domIdx (((concat2 u v ∘ finCast (S.arity_cell c)) ∘ finCast (S.arity_cell c).symm) ∘
      blockVar (k := 2) ⟨1, by decide⟩)) ↔ _
  rw [hc, hcomp, h0, h1]

/-- FO formula asserting `domIdx u + k = domIdx v`. -/
private def foAddConst {d : ℕ} {rest : List ℕ} {m : ℕ} (k : ℕ) (u v : Fin d → Fin m) :
    FOFormula (extendSig binStringSig (3 * d :: 3 * d :: rest)) m :=
  FOFormula.exTuple d
    (FOFormula.and
      (foConst k (Fin.natAdd m))
      (foAddAtom (rest := rest) (Fin.castAdd d ∘ u) (Fin.natAdd m) (Fin.castAdd d ∘ v)))

private lemma eval_foAddConst {d : ℕ} {rest : List ℕ} {m : ℕ} (x : List Bool)
    (I : ∀ i : Fin (3 * d :: 3 * d :: rest).length,
      (Fin (3 * d :: 3 * d :: rest)[i] → (stringStruct x).Dom) → Prop)
    (hAdd : ∀ u v w : Fin d → (extendStruct (stringStruct x) I).Dom,
      domRel I ⟨0, by simp⟩ (concat3 u v w) ↔ domIdx u + domIdx v = domIdx w)
    (k : ℕ) (hk : k < (x.length + 1) ^ d)
    (u v : Fin d → Fin m) (a : Fin m → (extendStruct (stringStruct x) I).Dom) :
    (foAddConst (rest := rest) k u v).eval (extendStruct (stringStruct x) I) a ↔
      domIdx (a ∘ u) + k = domIdx (a ∘ v) := by
  simp only [foAddConst, FOFormula.eval_exTuple, FOFormula.eval_and, eval_foAddAtom,
    append_comp_castAdd, append_comp_natAdd_id]
  constructor
  · rintro ⟨c, hc, hadd⟩
    rw [eval_foConst x I k _ _ hk, append_comp_natAdd_id] at hc
    rw [hAdd] at hadd
    omega
  · intro heq
    let c := domOfIdx (I := I) d k
    refine ⟨c, ?_, ?_⟩
    · rw [eval_foConst x I k _ _ hk, append_comp_natAdd_id]
      exact domIdx_domOfIdx d k hk
    · rw [hAdd, domIdx_domOfIdx d k hk]; exact heq

/-- FO formula asserting `k * domIdx u = domIdx v`. -/
private def foMulConst {d : ℕ} {rest : List ℕ} {m : ℕ} (k : ℕ) (u v : Fin d → Fin m) :
    FOFormula (extendSig binStringSig (3 * d :: 3 * d :: rest)) m :=
  FOFormula.exTuple d
    (FOFormula.and
      (foConst k (Fin.natAdd m))
      (foMulAtom (rest := rest) (Fin.natAdd m) (Fin.castAdd d ∘ u) (Fin.castAdd d ∘ v)))

private lemma eval_foMulConst {d : ℕ} {rest : List ℕ} {m : ℕ} (x : List Bool)
    (I : ∀ i : Fin (3 * d :: 3 * d :: rest).length,
      (Fin (3 * d :: 3 * d :: rest)[i] → (stringStruct x).Dom) → Prop)
    (hMul : ∀ u v w : Fin d → (extendStruct (stringStruct x) I).Dom,
      domRel I ⟨1, by simp⟩ (concat3 u v w) ↔ domIdx u * domIdx v = domIdx w)
    (k : ℕ) (hk : k < (x.length + 1) ^ d)
    (u v : Fin d → Fin m) (a : Fin m → (extendStruct (stringStruct x) I).Dom) :
    (foMulConst (rest := rest) k u v).eval (extendStruct (stringStruct x) I) a ↔
      k * domIdx (a ∘ u) = domIdx (a ∘ v) := by
  simp only [foMulConst, FOFormula.eval_exTuple, FOFormula.eval_and, eval_foMulAtom,
    append_comp_castAdd, append_comp_natAdd_id]
  constructor
  · rintro ⟨c, hc, hmul⟩
    rw [eval_foConst x I k _ _ hk, append_comp_natAdd_id] at hc
    rw [hMul] at hmul
    rw [hc] at hmul
    exact hmul
  · intro heq
    let c := domOfIdx (I := I) d k
    refine ⟨c, ?_, ?_⟩
    · rw [eval_foConst x I k _ _ hk, append_comp_natAdd_id]
      exact domIdx_domOfIdx d k hk
    · rw [hMul, domIdx_domOfIdx d k hk]; exact heq

/-- FO formula asserting `c₁ * domIdx u + c₂ = domIdx v`. -/
private def foMulAddConst {d : ℕ} {rest : List ℕ} {m : ℕ} (c₁ c₂ : ℕ) (u v : Fin d → Fin m) :
    FOFormula (extendSig binStringSig (3 * d :: 3 * d :: rest)) m :=
  FOFormula.exTuple d
    (FOFormula.and
      (foMulConst (rest := rest) c₁ (Fin.castAdd d ∘ u) (Fin.natAdd m))
      (foAddConst (rest := rest) c₂ (Fin.natAdd m) (Fin.castAdd d ∘ v)))

private lemma eval_foMulAddConst {d : ℕ} {rest : List ℕ} {m : ℕ} (x : List Bool)
    (I : ∀ i : Fin (3 * d :: 3 * d :: rest).length,
      (Fin (3 * d :: 3 * d :: rest)[i] → (stringStruct x).Dom) → Prop)
    (hAdd : ∀ u v w : Fin d → (extendStruct (stringStruct x) I).Dom,
      domRel I ⟨0, by simp⟩ (concat3 u v w) ↔ domIdx u + domIdx v = domIdx w)
    (hMul : ∀ u v w : Fin d → (extendStruct (stringStruct x) I).Dom,
      domRel I ⟨1, by simp⟩ (concat3 u v w) ↔ domIdx u * domIdx v = domIdx w)
    (c₁ c₂ : ℕ) (hc₁ : c₁ < (x.length + 1) ^ d) (hc₂ : c₂ < (x.length + 1) ^ d)
    (u v : Fin d → Fin m) (a : Fin m → (extendStruct (stringStruct x) I).Dom) :
    (foMulAddConst (rest := rest) c₁ c₂ u v).eval (extendStruct (stringStruct x) I) a ↔
      c₁ * domIdx (a ∘ u) + c₂ = domIdx (a ∘ v) := by
  simp only [foMulAddConst, FOFormula.eval_exTuple, FOFormula.eval_and]
  constructor
  · rintro ⟨p, hp1, hp2⟩
    rw [eval_foMulConst x I hMul c₁ hc₁, append_comp_castAdd, append_comp_natAdd_id] at hp1
    rw [eval_foAddConst x I hAdd c₂ hc₂, append_comp_castAdd, append_comp_natAdd_id] at hp2
    omega
  · intro heq
    have hplt : c₁ * domIdx (a ∘ u) < (x.length + 1) ^ d := by
      have := domIdx_lt (a ∘ v); omega
    let p := domOfIdx (I := I) d (c₁ * domIdx (a ∘ u))
    refine ⟨p, ?_, ?_⟩
    · rw [eval_foMulConst x I hMul c₁ hc₁, append_comp_castAdd, append_comp_natAdd_id]
      exact (domIdx_domOfIdx d _ hplt).symm
    · rw [eval_foAddConst x I hAdd c₂ hc₂, append_comp_castAdd, append_comp_natAdd_id,
        domIdx_domOfIdx d _ hplt]
      exact heq

/-- FO formula asserting `domIdx u < x.length ∧ x[domIdx u] = true` (for `d ≥ 1`). -/
private def foTupleBit {arities : List ℕ} {d m : ℕ} (hd : 1 ≤ d) (u : Fin d → Fin m) :
    FOFormula (extendSig binStringSig arities) m :=
  FOFormula.ex
    (FOFormula.and
      (foSingleVal hd (Fin.last m) (Fin.castSucc ∘ u))
      (foBitAtom (Fin.last m)))

private lemma eval_foTupleBit {arities : List ℕ} {d m : ℕ} (hd : 1 ≤ d) (x : List Bool)
    (I : ∀ i : Fin arities.length, (Fin arities[i] → (stringStruct x).Dom) → Prop)
    (u : Fin d → Fin m) (a : Fin m → (extendStruct (stringStruct x) I).Dom) :
    (foTupleBit (arities := arities) hd u).eval (extendStruct (stringStruct x) I) a ↔
      ∃ h : domIdx (a ∘ u) < x.length, x[domIdx (a ∘ u)]'h = true := by
  simp only [foTupleBit, FOFormula.eval, FOFormula.eval_and, eval_foSingleVal,
    eval_foBitAtom, Fin.snoc_last, snoc_comp_castSucc]
  constructor
  · rintro ⟨v, hv, hbit⟩
    split_ifs at hbit with hlt
    · exact ⟨hv ▸ hlt, by simpa [hv] using hbit⟩
  · rintro ⟨hlt, hbit⟩
    let v : (extendStruct (stringStruct x) I).Dom := ⟨domIdx (a ∘ u), by omega⟩
    refine ⟨v, rfl, ?_⟩
    simpa only [v, hlt, ↓reduceDIte] using hbit

/-- FO formula asserting `domIdx L = 6 * x.length + 3 * domIdx mVar + 1`. -/
private def foInputLen (S : TabSpec) {m : ℕ} (mVar LVar : Fin S.d → Fin m) :
    FOFormula (extendSig binStringSig S.arities) m :=
  FOFormula.exTuple (4 * S.d)
    (FOFormula.and
      (FOFormula.and
        (foN S.hd (Fin.natAdd m ∘ blockVar (k := 4) ⟨0, by decide⟩))
        (foMulConst (rest := S.restArities) 6
          (Fin.natAdd m ∘ blockVar (k := 4) ⟨0, by decide⟩)
          (Fin.natAdd m ∘ blockVar (k := 4) ⟨1, by decide⟩)))
      (FOFormula.and
        (foMulConst (rest := S.restArities) 3
          (Fin.castAdd (4 * S.d) ∘ mVar)
          (Fin.natAdd m ∘ blockVar (k := 4) ⟨2, by decide⟩))
        (FOFormula.and
          (foAddAtom (rest := S.restArities)
            (Fin.natAdd m ∘ blockVar (k := 4) ⟨1, by decide⟩)
            (Fin.natAdd m ∘ blockVar (k := 4) ⟨2, by decide⟩)
            (Fin.natAdd m ∘ blockVar (k := 4) ⟨3, by decide⟩))
          (foSuccTuple
            (Fin.natAdd m ∘ blockVar (k := 4) ⟨3, by decide⟩)
            (Fin.castAdd (4 * S.d) ∘ LVar)))))

private lemma eval_foInputLen (S : TabSpec) {m : ℕ} (x : List Bool)
    (I : ∀ i : Fin S.arities.length, (Fin S.arities[i] → (stringStruct x).Dom) → Prop)
    (hAdd : ∀ u v w : Fin S.d → (extendStruct (stringStruct x) I).Dom,
      domRel I ⟨0, by simp [TabSpec.arities]⟩ (concat3 u v w) ↔ domIdx u + domIdx v = domIdx w)
    (hMul : ∀ u v w : Fin S.d → (extendStruct (stringStruct x) I).Dom,
      domRel I ⟨1, by simp [TabSpec.arities]⟩ (concat3 u v w) ↔ domIdx u * domIdx v = domIdx w)
    (h6 : 6 < (x.length + 1) ^ S.d)
    (mVar LVar : Fin S.d → Fin m) (a : Fin m → (extendStruct (stringStruct x) I).Dom)
    (hbound : 6 * x.length + 3 * domIdx (a ∘ mVar) + 1 < (x.length + 1) ^ S.d) :
    (foInputLen S mVar LVar).eval (extendStruct (stringStruct x) I) a ↔
      domIdx (a ∘ LVar) = 6 * x.length + 3 * domIdx (a ∘ mVar) + 1 := by
  have h3 : 3 < (x.length + 1) ^ S.d := by omega
  simp only [foInputLen, FOFormula.eval_exTuple, FOFormula.eval_and, eval_foN,
    eval_foAddAtom, eval_foSuccTuple, append_comp_castAdd, append_comp_natAdd]
  constructor
  · rintro ⟨b, ⟨hn, h6n⟩, h3m, hsum, hsucc⟩
    rw [eval_foMulConst x I hMul 6 h6, append_comp_natAdd, append_comp_natAdd] at h6n
    rw [eval_foMulConst x I hMul 3 h3, append_comp_castAdd, append_comp_natAdd] at h3m
    rw [hAdd] at hsum
    omega
  · intro heq
    let u0 := domOfIdx (I := I) S.d x.length
    let u1 := domOfIdx (I := I) S.d (6 * x.length)
    let u2 := domOfIdx (I := I) S.d (3 * domIdx (a ∘ mVar))
    let u3 := domOfIdx (I := I) S.d (6 * x.length + 3 * domIdx (a ∘ mVar))
    let b := concat4 u0 u1 u2 u3
    obtain ⟨hb0, hb1, hb2, hb3⟩ := concat4_blockVar u0 u1 u2 u3
    have hnlt : x.length < (x.length + 1) ^ S.d := by omega
    have h6lt : 6 * x.length < (x.length + 1) ^ S.d := by omega
    have h3lt : 3 * domIdx (a ∘ mVar) < (x.length + 1) ^ S.d := by omega
    have hslt : 6 * x.length + 3 * domIdx (a ∘ mVar) < (x.length + 1) ^ S.d := by omega
    refine ⟨b, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [hb0]; exact domIdx_domOfIdx S.d _ hnlt
    · rw [eval_foMulConst x I hMul 6 h6, append_comp_natAdd, append_comp_natAdd, hb0, hb1,
        domIdx_domOfIdx S.d _ hnlt, domIdx_domOfIdx S.d _ h6lt]
    · rw [eval_foMulConst x I hMul 3 h3, append_comp_castAdd, append_comp_natAdd, hb2,
        domIdx_domOfIdx S.d _ h3lt]
    · rw [hAdd, hb1, hb2, hb3,
        domIdx_domOfIdx S.d _ h6lt, domIdx_domOfIdx S.d _ h3lt, domIdx_domOfIdx S.d _ hslt]
    · rw [hb3, domIdx_domOfIdx S.d _ hslt, heq]

/-- FO formula asserting that bit `idx` of `bitEncode (x, w)` is `true`
(with witness length `mVar` and witness bits given by `foWBit`). -/
private def foInputBitTrue (S : TabSpec) {m : ℕ} (mVar idxVar : Fin S.d → Fin m) :
    FOFormula (extendSig binStringSig S.arities) m :=
  FOFormula.or
    (FOFormula.exTuple (2 * S.d)
      (FOFormula.and
        (FOFormula.and
          (foN S.hd (Fin.natAdd m ∘ blockVar (k := 2) ⟨0, by decide⟩))
          (foLtTuple
            (Fin.natAdd m ∘ blockVar (k := 2) ⟨1, by decide⟩)
            (Fin.natAdd m ∘ blockVar (k := 2) ⟨0, by decide⟩)))
        (FOFormula.or
          (foMulAddConst (rest := S.restArities) 6 0
            (Fin.natAdd m ∘ blockVar (k := 2) ⟨1, by decide⟩) (Fin.castAdd (2 * S.d) ∘ idxVar))
          (FOFormula.or
            (foMulAddConst (rest := S.restArities) 6 1
              (Fin.natAdd m ∘ blockVar (k := 2) ⟨1, by decide⟩) (Fin.castAdd (2 * S.d) ∘ idxVar))
            (FOFormula.or
              (foMulAddConst (rest := S.restArities) 6 2
                (Fin.natAdd m ∘ blockVar (k := 2) ⟨1, by decide⟩)
                (Fin.castAdd (2 * S.d) ∘ idxVar))
              (FOFormula.or
                (FOFormula.and
                  (foMulAddConst (rest := S.restArities) 6 3
                    (Fin.natAdd m ∘ blockVar (k := 2) ⟨1, by decide⟩)
                    (Fin.castAdd (2 * S.d) ∘ idxVar))
                  (foTupleBit S.hd (Fin.natAdd m ∘ blockVar (k := 2) ⟨1, by decide⟩)))
                (foMulAddConst (rest := S.restArities) 6 4
                  (Fin.natAdd m ∘ blockVar (k := 2) ⟨1, by decide⟩)
                  (Fin.castAdd (2 * S.d) ∘ idxVar))))))))
    (FOFormula.exTuple (4 * S.d)
      (FOFormula.and
        (FOFormula.and
          (foN S.hd (Fin.natAdd m ∘ blockVar (k := 4) ⟨0, by decide⟩))
          (foMulAddConst (rest := S.restArities) 6 1
            (Fin.natAdd m ∘ blockVar (k := 4) ⟨0, by decide⟩)
            (Fin.natAdd m ∘ blockVar (k := 4) ⟨1, by decide⟩)))
        (FOFormula.and
          (foLtTuple
            (Fin.natAdd m ∘ blockVar (k := 4) ⟨2, by decide⟩)
            (Fin.castAdd (4 * S.d) ∘ mVar))
          (FOFormula.and
            (foAddAtom (rest := S.restArities)
              (Fin.natAdd m ∘ blockVar (k := 4) ⟨1, by decide⟩)
              (Fin.natAdd m ∘ blockVar (k := 4) ⟨3, by decide⟩)
              (Fin.castAdd (4 * S.d) ∘ idxVar))
            (FOFormula.or
              (foMulAddConst (rest := S.restArities) 3 0
                (Fin.natAdd m ∘ blockVar (k := 4) ⟨2, by decide⟩)
                (Fin.natAdd m ∘ blockVar (k := 4) ⟨3, by decide⟩))
              (FOFormula.and
                (foMulAddConst (rest := S.restArities) 3 1
                  (Fin.natAdd m ∘ blockVar (k := 4) ⟨2, by decide⟩)
                  (Fin.natAdd m ∘ blockVar (k := 4) ⟨3, by decide⟩))
                (foWBit S (Fin.natAdd m ∘ blockVar (k := 4) ⟨2, by decide⟩))))))))

private lemma eval_foInputBitTrue (S : TabSpec) {m : ℕ} (x : List Bool)
    (I : ∀ i : Fin S.arities.length, (Fin S.arities[i] → (stringStruct x).Dom) → Prop)
    (hAdd : ∀ u v w : Fin S.d → (extendStruct (stringStruct x) I).Dom,
      domRel I ⟨0, by simp [TabSpec.arities]⟩ (concat3 u v w) ↔ domIdx u + domIdx v = domIdx w)
    (hMul : ∀ u v w : Fin S.d → (extendStruct (stringStruct x) I).Dom,
      domRel I ⟨1, by simp [TabSpec.arities]⟩ (concat3 u v w) ↔ domIdx u * domIdx v = domIdx w)
    (h6 : 6 < (x.length + 1) ^ S.d)
    (mVar idxVar : Fin S.d → Fin m) (a : Fin m → (extendStruct (stringStruct x) I).Dom)
    (w : List Bool) (hwlen : w.length = domIdx (a ∘ mVar))
    (hwbit : ∀ j : ℕ, (hj : j < w.length) →
      (rel1 I S.idxWBit S.arity_wbit (domOfIdx (I := I) S.d j) ↔ w[j]'hj = true))
    (hbound : 6 * x.length + 3 * w.length + 1 < (x.length + 1) ^ S.d)
    (hidx : domIdx (a ∘ idxVar) < (BitstringEncoding.bitEncode (x, w)).length) :
    (foInputBitTrue S mVar idxVar).eval (extendStruct (stringStruct x) I) a ↔
      (BitstringEncoding.bitEncode (x, w))[domIdx (a ∘ idxVar)]'hidx = true := by
  have h0 : 0 < (x.length + 1) ^ S.d := by omega
  have h1 : 1 < (x.length + 1) ^ S.d := by omega
  have h2 : 2 < (x.length + 1) ^ S.d := by omega
  have h3 : 3 < (x.length + 1) ^ S.d := by omega
  have h4 : 4 < (x.length + 1) ^ S.d := by omega
  rw [getElem_bitEncode_pair_iff x w _ hidx]
  simp only [foInputBitTrue, FOFormula.eval_or, FOFormula.eval_exTuple, FOFormula.eval_and,
    eval_foN, eval_foLtTuple, eval_foAddAtom, eval_foTupleBit, foWBit, eval_foRel1,
    append_comp_castAdd, append_comp_natAdd]
  constructor
  · rintro (⟨b, ⟨hn, hilt⟩, hcases⟩ | ⟨b, ⟨hn, h6n1⟩, hjlt, hadd, hcases⟩)
    · left
      let i := domIdx (b ∘ blockVar (k := 2) ⟨1, by decide⟩)
      have hi : i < x.length := by omega
      refine ⟨i, hi, ?_⟩
      rcases hcases with h0' | h1' | h2' | ⟨h3', hbit⟩ | h4'
      · rw [eval_foMulAddConst x I hAdd hMul 6 0 h6 h0, append_comp_natAdd, append_comp_castAdd]
          at h0'
        exact Or.inl (by omega)
      · rw [eval_foMulAddConst x I hAdd hMul 6 1 h6 h1, append_comp_natAdd, append_comp_castAdd]
          at h1'
        exact Or.inr (Or.inl (by omega))
      · rw [eval_foMulAddConst x I hAdd hMul 6 2 h6 h2, append_comp_natAdd, append_comp_castAdd]
          at h2'
        exact Or.inr (Or.inr (Or.inl (by omega)))
      · rw [eval_foMulAddConst x I hAdd hMul 6 3 h6 h3, append_comp_natAdd, append_comp_castAdd]
          at h3'
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, hbit⟩)))
      · rw [eval_foMulAddConst x I hAdd hMul 6 4 h6 h4, append_comp_natAdd, append_comp_castAdd]
          at h4'
        exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
    · right
      rw [eval_foMulAddConst x I hAdd hMul 6 1 h6 h1, append_comp_natAdd, append_comp_natAdd]
        at h6n1
      rw [hAdd] at hadd
      let j := domIdx (b ∘ blockVar (k := 4) ⟨2, by decide⟩)
      have hj : j < w.length := by omega
      refine ⟨j, hj, ?_⟩
      rcases hcases with hc0 | ⟨hc1, hwb⟩
      · rw [eval_foMulAddConst x I hAdd hMul 3 0 h3 h0, append_comp_natAdd, append_comp_natAdd]
          at hc0
        exact Or.inl (by omega)
      · rw [eval_foMulAddConst x I hAdd hMul 3 1 h3 h1, append_comp_natAdd, append_comp_natAdd]
          at hc1
        have hdomj : b ∘ blockVar (k := 4) ⟨2, by decide⟩ = domOfIdx (I := I) S.d j :=
          (domOfIdx_domIdx _).symm
        rw [hdomj, hwbit j hj] at hwb
        exact Or.inr ⟨by omega, hj, hwb⟩
  · rintro (⟨i, hi, hcases⟩ | ⟨j, hj, hcases⟩)
    · left
      have hnlt : x.length < (x.length + 1) ^ S.d := by omega
      have hilt : i < (x.length + 1) ^ S.d := by omega
      let u0 := domOfIdx (I := I) S.d x.length
      let u1 := domOfIdx (I := I) S.d i
      let b := concat2 u0 u1
      obtain ⟨hb0, hb1⟩ := concat2_blockVar u0 u1
      refine ⟨b, ⟨?_, ?_⟩, ?_⟩
      · rw [hb0]; exact domIdx_domOfIdx S.d _ hnlt
      · rw [hb0, hb1, domIdx_domOfIdx S.d _ hnlt, domIdx_domOfIdx S.d _ hilt]; exact hi
      · rcases hcases with h0' | h1' | h2' | ⟨h3', hi', hxi⟩ | h4'
        · left
          rw [eval_foMulAddConst x I hAdd hMul 6 0 h6 h0, append_comp_natAdd, append_comp_castAdd,
            hb1, domIdx_domOfIdx S.d _ hilt]
          omega
        · right; left
          rw [eval_foMulAddConst x I hAdd hMul 6 1 h6 h1, append_comp_natAdd, append_comp_castAdd,
            hb1, domIdx_domOfIdx S.d _ hilt]
          omega
        · right; right; left
          rw [eval_foMulAddConst x I hAdd hMul 6 2 h6 h2, append_comp_natAdd, append_comp_castAdd,
            hb1, domIdx_domOfIdx S.d _ hilt]
          omega
        · right; right; right; left
          refine ⟨?_, ?_⟩
          · rw [eval_foMulAddConst x I hAdd hMul 6 3 h6 h3, append_comp_natAdd,
              append_comp_castAdd, hb1, domIdx_domOfIdx S.d _ hilt]
            omega
          · simp only [b, hb1, u1, domIdx_domOfIdx S.d _ hilt]
            exact ⟨hi', hxi⟩
        · right; right; right; right
          rw [eval_foMulAddConst x I hAdd hMul 6 4 h6 h4, append_comp_natAdd, append_comp_castAdd,
            hb1, domIdx_domOfIdx S.d _ hilt]
          omega
    · right
      have hnlt : x.length < (x.length + 1) ^ S.d := by omega
      have h6n1lt : 6 * x.length + 1 < (x.length + 1) ^ S.d := by omega
      have hjlt : j < (x.length + 1) ^ S.d := by omega
      let r := domIdx (a ∘ idxVar) - (6 * x.length + 1)
      have hrlt : r < (x.length + 1) ^ S.d := by
        have := domIdx_lt (a ∘ idxVar); omega
      let u0 := domOfIdx (I := I) S.d x.length
      let u1 := domOfIdx (I := I) S.d (6 * x.length + 1)
      let u2 := domOfIdx (I := I) S.d j
      let u3 := domOfIdx (I := I) S.d r
      let b := concat4 u0 u1 u2 u3
      obtain ⟨hb0, hb1, hb2, hb3⟩ := concat4_blockVar u0 u1 u2 u3
      refine ⟨b, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
      · rw [hb0]; exact domIdx_domOfIdx S.d _ hnlt
      · rw [eval_foMulAddConst x I hAdd hMul 6 1 h6 h1, append_comp_natAdd, append_comp_natAdd,
          hb0, hb1, domIdx_domOfIdx S.d _ hnlt, domIdx_domOfIdx S.d _ h6n1lt]
      · rw [hb2, domIdx_domOfIdx S.d _ hjlt]; omega
      · rw [hAdd, hb1, hb3, domIdx_domOfIdx S.d _ h6n1lt, domIdx_domOfIdx S.d _ hrlt]
        rcases hcases with hc0 | ⟨hc1, _, _⟩ <;> omega
      · rcases hcases with hc0 | ⟨hc1, hj', hwj⟩
        · left
          rw [eval_foMulAddConst x I hAdd hMul 3 0 h3 h0, append_comp_natAdd, append_comp_natAdd,
            hb2, hb3, domIdx_domOfIdx S.d _ hjlt, domIdx_domOfIdx S.d _ hrlt]
          omega
        · right
          refine ⟨?_, ?_⟩
          · rw [eval_foMulAddConst x I hAdd hMul 3 1 h3 h1, append_comp_natAdd,
              append_comp_natAdd, hb2, hb3, domIdx_domOfIdx S.d _ hjlt,
              domIdx_domOfIdx S.d _ hrlt]
            omega
          · rw [hb2, hwbit j hj']
            exact hwj

/-! ### 4D. Verifier Tableau Axioms, Completeness, Soundness & `NP ⊆ ESOClass` -/

private def foTrue {σ : RelSig} {m : ℕ} : FOFormula σ m :=
  FOFormula.imp FOFormula.bot FOFormula.bot

private lemma eval_foTrue {σ : RelSig} {m : ℕ} (A : RelStruct σ) (a : Fin m → A.Dom) :
    (foTrue (σ := σ) (m := m)).eval A a ↔ True := by
  simp [foTrue, FOFormula.eval]

private lemma eval_foWLen (S : TabSpec) {m : ℕ} (x : List Bool)
    (I : ∀ i : Fin S.arities.length, (Fin S.arities[i] → (stringStruct x).Dom) → Prop)
    (u : Fin S.d → Fin m) (a : Fin m → (extendStruct (stringStruct x) I).Dom) :
    (foWLen S u).eval (extendStruct (stringStruct x) I) a ↔
      rel1 I S.idxWLen S.arity_wlen (a ∘ u) := Iff.rfl

private lemma eval_foWBit (S : TabSpec) {m : ℕ} (x : List Bool)
    (I : ∀ i : Fin S.arities.length, (Fin S.arities[i] → (stringStruct x).Dom) → Prop)
    (u : Fin S.d → Fin m) (a : Fin m → (extendStruct (stringStruct x) I).Dom) :
    (foWBit S u).eval (extendStruct (stringStruct x) I) a ↔
      rel1 I S.idxWBit S.arity_wbit (a ∘ u) := Iff.rfl

private lemma eval_foState (S : TabSpec) (q : QState S.M) {m : ℕ} (x : List Bool)
    (I : ∀ i : Fin S.arities.length, (Fin S.arities[i] → (stringStruct x).Dom) → Prop)
    (u : Fin S.d → Fin m) (a : Fin m → (extendStruct (stringStruct x) I).Dom) :
    (foState S q u).eval (extendStruct (stringStruct x) I) a ↔
      rel1 I (S.idxState q) (S.arity_state q) (a ∘ u) := Iff.rfl

private lemma eval_foTop (S : TabSpec) (k : S.M.K) {m : ℕ} (x : List Bool)
    (I : ∀ i : Fin S.arities.length, (Fin S.arities[i] → (stringStruct x).Dom) → Prop)
    (t h : Fin S.d → Fin m) (a : Fin m → (extendStruct (stringStruct x) I).Dom) :
    (foTop S k t h).eval (extendStruct (stringStruct x) I) a ↔
      rel2 I (S.idxTop k) (S.arity_top k) (a ∘ t) (a ∘ h) :=
  eval_foRel2 x I (S.idxTop k) (S.arity_top k) t h a

private lemma eval_foCell (S : TabSpec) (c : CellSym S.M S.outA) {m : ℕ} (x : List Bool)
    (I : ∀ i : Fin S.arities.length, (Fin S.arities[i] → (stringStruct x).Dom) → Prop)
    (t p : Fin S.d → Fin m) (a : Fin m → (extendStruct (stringStruct x) I).Dom) :
    (foCell S c t p).eval (extendStruct (stringStruct x) I) a ↔
      rel2 I (S.idxCell c) (S.arity_cell c) (a ∘ t) (a ∘ p) :=
  eval_foRel2 x I (S.idxCell c) (S.arity_cell c) t p a

/-- Finite conjunction over all reachable symbols on stack `k`. -/
private noncomputable def foStackCells (S : TabSpec) (k : S.M.K) {m : ℕ}
    (body : { a : S.M.Γ k // a ∈ reachSyms S.M S.outA k } →
      FOFormula (extendSig binStringSig S.arities) m) :
    FOFormula (extendSig binStringSig S.arities) m :=
  FOFormula.conjFin fun i : Fin (Fintype.card { a : S.M.Γ k // a ∈ reachSyms S.M S.outA k }) =>
    body ((Fintype.equivFin { a : S.M.Γ k // a ∈ reachSyms S.M S.outA k }).symm i)

private lemma eval_foStackCells (S : TabSpec) (k : S.M.K) {m : ℕ} (x : List Bool)
    (I : ∀ i : Fin S.arities.length, (Fin S.arities[i] → (stringStruct x).Dom) → Prop)
    (body : { a : S.M.Γ k // a ∈ reachSyms S.M S.outA k } →
      FOFormula (extendSig binStringSig S.arities) m)
    (a : Fin m → (extendStruct (stringStruct x) I).Dom) :
    (foStackCells S k body).eval (extendStruct (stringStruct x) I) a ↔
      ∀ c : { a : S.M.Γ k // a ∈ reachSyms S.M S.outA k },
        (body c).eval (extendStruct (stringStruct x) I) a := by
  simp only [foStackCells, FOFormula.eval_conjFin]
  constructor
  · intro h c
    simpa using h (Fintype.equivFin _ c)
  · intro h i
    exact h _

/-- FO formula asserting that cell `(t, p)` on stack `k` holds a unique reachable symbol. -/
private noncomputable def foUniqueStackCell (S : TabSpec) (k : S.M.K) {m : ℕ}
    (t p : Fin S.d → Fin m) : FOFormula (extendSig binStringSig S.arities) m :=
  foUniqueFin fun i : Fin (Fintype.card { a : S.M.Γ k // a ∈ reachSyms S.M S.outA k }) =>
    foCell S ⟨k, (Fintype.equivFin { a : S.M.Γ k // a ∈ reachSyms S.M S.outA k }).symm i⟩ t p

private lemma eval_foUniqueStackCell (S : TabSpec) (k : S.M.K) {m : ℕ} (x : List Bool)
    (I : ∀ i : Fin S.arities.length, (Fin S.arities[i] → (stringStruct x).Dom) → Prop)
    (t p : Fin S.d → Fin m) (a : Fin m → (extendStruct (stringStruct x) I).Dom) :
    (foUniqueStackCell S k t p).eval (extendStruct (stringStruct x) I) a ↔
      ∃! c : { a : S.M.Γ k // a ∈ reachSyms S.M S.outA k },
        rel2 I (S.idxCell ⟨k, c⟩) (S.arity_cell ⟨k, c⟩) (a ∘ t) (a ∘ p) := by
  rw [foUniqueStackCell, eval_foUniqueFin]
  let e := Fintype.equivFin { a : S.M.Γ k // a ∈ reachSyms S.M S.outA k }
  constructor
  · rintro ⟨i, hi, huniq⟩
    rw [eval_foCell] at hi
    refine ⟨e.symm i, hi, fun c hc => ?_⟩
    have hci : e c = i := huniq (e c) (by dsimp only; rw [eval_foCell]; simpa [e] using hc)
    rw [← hci]; exact (e.symm_apply_apply c).symm
  · rintro ⟨c, hc, huniq⟩
    refine ⟨e c, ?_, fun j hj => ?_⟩
    · dsimp only; rw [eval_foCell]; simpa [e] using hc
    · dsimp only at hj; rw [eval_foCell] at hj
      have heq : e.symm j = c := huniq (e.symm j) hj
      rw [← heq]; exact (e.apply_symm_apply j).symm

/-- Clause 1: `Add` and `Mul` represent exact addition and multiplication on `[0, (n+1)^d - 1]`. -/
private def axArith (S : TabSpec) : FOFormula (extendSig binStringSig S.arities) 0 :=
  FOFormula.and
    (axAdd (d := S.d) (rest := S.restArities))
    (axMul (d := S.d) (rest := S.restArities))

private lemma eval_axArith_iff (S : TabSpec) (x : List Bool)
    (I : ∀ i : Fin S.arities.length, (Fin S.arities[i] → (stringStruct x).Dom) → Prop) :
    (axArith S).eval (extendStruct (stringStruct x) I) Fin.elim0 ↔
      (∀ u v w : Fin S.d → (extendStruct (stringStruct x) I).Dom,
        domRel I ⟨0, by simp [TabSpec.arities]⟩ (concat3 u v w) ↔ domIdx u + domIdx v = domIdx w) ∧
      (∀ u v w : Fin S.d → (extendStruct (stringStruct x) I).Dom,
        domRel I ⟨1, by simp [TabSpec.arities]⟩ (concat3 u v w) ↔ domIdx u * domIdx v = domIdx w) := by
  simp only [axArith, FOFormula.eval_and, eval_axAdd_iff]
  constructor
  · rintro ⟨hAdd, hMul⟩
    exact ⟨hAdd, (eval_axMul_iff x I hAdd).mp hMul⟩
  · rintro ⟨hAdd, hMul⟩
    exact ⟨hAdd, (eval_axMul_iff x I hAdd).mpr hMul⟩

/-- Clause 2: `WLen` picks a unique witness length `m ≤ S.p.eval n`. -/
private def axWitness (S : TabSpec) : FOFormula (extendSig binStringSig S.arities) 0 :=
  FOFormula.exTuple (2 * S.d)
    (FOFormula.and
      (FOFormula.and
        (foWLen S (blockVar0 (k := 2) ⟨0, by decide⟩))
        (FOFormula.allTuple S.d
          (FOFormula.imp
            (foWLen S (Fin.natAdd (0 + 2 * S.d)))
            (foEqTuple (Fin.natAdd (0 + 2 * S.d))
              (Fin.castAdd S.d ∘ blockVar0 (k := 2) ⟨0, by decide⟩)))))
      (FOFormula.and
        (foEvalPolyList S.hd (rest := S.restArities)
          (List.ofFn fun i : Fin (S.p.natDegree + 1) => S.p.coeff i.val)
          (blockVar0 (k := 2) ⟨1, by decide⟩))
        (FOFormula.or
          (foLtTuple (blockVar0 (k := 2) ⟨0, by decide⟩) (blockVar0 (k := 2) ⟨1, by decide⟩))
          (foEqTuple (blockVar0 (k := 2) ⟨0, by decide⟩) (blockVar0 (k := 2) ⟨1, by decide⟩)))))

private lemma eval_axWitness (S : TabSpec) (x : List Bool) (hx : 1 ≤ x.length)
    (I : ∀ i : Fin S.arities.length, (Fin S.arities[i] → (stringStruct x).Dom) → Prop)
    (hAdd : ∀ u v w : Fin S.d → (extendStruct (stringStruct x) I).Dom,
      domRel I ⟨0, by simp [TabSpec.arities]⟩ (concat3 u v w) ↔ domIdx u + domIdx v = domIdx w)
    (hMul : ∀ u v w : Fin S.d → (extendStruct (stringStruct x) I).Dom,
      domRel I ⟨1, by simp [TabSpec.arities]⟩ (concat3 u v w) ↔ domIdx u * domIdx v = domIdx w)
    (hpbound : S.p.eval x.length < (x.length + 1) ^ S.d) :
    (axWitness S).eval (extendStruct (stringStruct x) I) Fin.elim0 ↔
      ∃ m : ℕ, m ≤ S.p.eval x.length ∧
        ∀ u : Fin S.d → (extendStruct (stringStruct x) I).Dom,
          rel1 I S.idxWLen S.arity_wlen u ↔ domIdx u = m := by
  have hpoly_lt : evalPolyList (List.ofFn fun i : Fin (S.p.natDegree + 1) => S.p.coeff i.val)
      x.length < (x.length + 1) ^ S.d := by
    rwa [evalPolyList_eq_poly_eval]
  simp only [axWitness, FOFormula.eval_exTuple, FOFormula.eval_and, eval_foWLen,
    FOFormula.eval_allTuple, FOFormula.eval, eval_foEqTuple, FOFormula.eval_or, eval_foLtTuple,
    append_comp_castAdd, append_comp_natAdd_id, append_elim0_blockVar0]
  constructor
  · rintro ⟨b, ⟨hm, huniq⟩, hpeval, hle⟩
    rw [eval_foEvalPolyList S.hd x hx I hAdd hMul _ _ _ hpoly_lt,
      append_elim0_blockVar0, evalPolyList_eq_poly_eval] at hpeval
    refine ⟨domIdx (b ∘ blockVar (k := 2) ⟨0, by decide⟩), by omega, fun u => ⟨?_, ?_⟩⟩
    · intro hu; exact huniq u hu
    · intro heq
      have hu : u = b ∘ blockVar (k := 2) ⟨0, by decide⟩ := domIdx_injective S.d heq
      rwa [hu]
  · rintro ⟨m, hmle, hmiff⟩
    have hmlt : m < (x.length + 1) ^ S.d := by omega
    let u0 := domOfIdx (I := I) S.d m
    let u1 := domOfIdx (I := I) S.d (S.p.eval x.length)
    let b := concat2 u0 u1
    obtain ⟨hb0, hb1⟩ := concat2_blockVar u0 u1
    refine ⟨b, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hb0, hmiff]; exact domIdx_domOfIdx S.d m hmlt
    · intro u hu
      rw [hb0, domIdx_domOfIdx S.d m hmlt]
      exact (hmiff u).mp hu
    · rw [eval_foEvalPolyList S.hd x hx I hAdd hMul _ _ _ hpoly_lt,
        append_elim0_blockVar0, evalPolyList_eq_poly_eval, hb1]
      exact domIdx_domOfIdx S.d _ hpbound
    · rw [hb0, hb1, domIdx_domOfIdx S.d m hmlt, domIdx_domOfIdx S.d _ hpbound]
      omega

/-- Clause 3: At every step `t`, unique control state `q`, unique stack height `h` for each
stack `k`, and unique cell symbol for each `p < h`. -/
private noncomputable def axUnique (S : TabSpec) : FOFormula (extendSig binStringSig S.arities) 0 :=
  FOFormula.allTuple S.d
    (FOFormula.and
      (foUniqueFin fun iq : Fin S.nQ => foState S (S.eQ.symm iq) (Fin.natAdd 0))
      (FOFormula.conjFin fun ik : Fin S.nK =>
        let k := S.eK.symm ik
        FOFormula.and
          (FOFormula.exTuple S.d
            (FOFormula.and
              (foTop S k (Fin.castAdd S.d ∘ Fin.natAdd 0) (Fin.natAdd (0 + S.d)))
              (FOFormula.allTuple S.d
                (FOFormula.imp
                  (foTop S k (Fin.castAdd S.d ∘ Fin.castAdd S.d ∘ Fin.natAdd 0)
                    (Fin.natAdd (0 + S.d + S.d)))
                  (foEqTuple (Fin.natAdd (0 + S.d + S.d))
                    (Fin.castAdd S.d ∘ Fin.natAdd (0 + S.d)))))))
          (FOFormula.allTuple (2 * S.d)
            (FOFormula.imp
              (FOFormula.and
                (foTop S k (Fin.castAdd (2 * S.d) ∘ Fin.natAdd 0)
                  (Fin.natAdd (0 + S.d) ∘ blockVar (k := 2) ⟨0, by decide⟩))
                (foLtTuple
                  (Fin.natAdd (0 + S.d) ∘ blockVar (k := 2) ⟨1, by decide⟩)
                  (Fin.natAdd (0 + S.d) ∘ blockVar (k := 2) ⟨0, by decide⟩)))
              (foUniqueStackCell S k (Fin.castAdd (2 * S.d) ∘ Fin.natAdd 0)
                (Fin.natAdd (0 + S.d) ∘ blockVar (k := 2) ⟨1, by decide⟩))))))

private lemma eval_axUnique (S : TabSpec) (x : List Bool)
    (I : ∀ i : Fin S.arities.length, (Fin S.arities[i] → (stringStruct x).Dom) → Prop) :
    (axUnique S).eval (extendStruct (stringStruct x) I) Fin.elim0 ↔
      ∀ t : Fin S.d → (extendStruct (stringStruct x) I).Dom,
        (∃! q : QState S.M, rel1 I (S.idxState q) (S.arity_state q) t) ∧
        (∀ k : S.M.K,
          (∃! h : Fin S.d → (extendStruct (stringStruct x) I).Dom,
            rel2 I (S.idxTop k) (S.arity_top k) t h) ∧
          (∀ h p : Fin S.d → (extendStruct (stringStruct x) I).Dom,
            rel2 I (S.idxTop k) (S.arity_top k) t h → domIdx p < domIdx h →
              ∃! c : { a : S.M.Γ k // a ∈ reachSyms S.M S.outA k },
                rel2 I (S.idxCell ⟨k, c⟩) (S.arity_cell ⟨k, c⟩) t p)) := by
  simp only [axUnique, FOFormula.eval_allTuple, FOFormula.eval_and, eval_foUniqueFin,
    FOFormula.eval_conjFin, FOFormula.eval_exTuple, FOFormula.eval, eval_foState, eval_foTop,
    eval_foEqTuple, eval_foLtTuple, eval_foUniqueStackCell,
    append_comp_castAdd, append_comp_natAdd, append_comp_natAdd_id]
  constructor
  · intro hall t
    obtain ⟨hq, hk⟩ := hall t
    refine ⟨?_, fun k => ?_⟩
    · rcases hq with ⟨iq, hiq, huniq⟩
      refine ⟨S.eQ.symm iq, hiq, fun q' hq' => ?_⟩
      have heq : S.eQ q' = iq := huniq (S.eQ q') (by simpa using hq')
      rw [← heq]; exact (S.eQ.symm_apply_apply q').symm
    · have hkk := hk (S.eK k)
      generalize hk' : S.eK.symm (S.eK k) = k' at hkk
      rw [Equiv.symm_apply_apply] at hk'
      subst hk'
      obtain ⟨⟨h, hh, hhuniq⟩, hcell⟩ := hkk
      refine ⟨⟨h, hh, fun h' hh' => domIdx_injective S.d (hhuniq h' hh')⟩, fun h p hth hlt => ?_⟩
      have hc := hcell (concat2 h p)
      obtain ⟨hb0, hb1⟩ := concat2_blockVar h p
      rw [hb0, hb1] at hc
      exact hc ⟨hth, hlt⟩
  · intro hall t
    obtain ⟨hq, hk⟩ := hall t
    refine ⟨?_, fun ik => ?_⟩
    · rcases hq with ⟨q, hq, huniq⟩
      refine ⟨S.eQ q, by simpa using hq, fun iq hiq => ?_⟩
      have heq : S.eQ.symm iq = q := huniq (S.eQ.symm iq) hiq
      rw [← heq]; exact (S.eQ.apply_symm_apply iq).symm
    · obtain ⟨⟨h, hh, hhuniq⟩, hcell⟩ := hk (S.eK.symm ik)
      refine ⟨⟨h, hh, fun h' hh' => congrArg domIdx (hhuniq h' hh')⟩, fun hp ⟨hth, hlt⟩ => ?_⟩
      exact hcell _ _ hth hlt

/-- Clause 4: Initial configuration at `t = 0` matches `toMicroCfg M (initList M input)`. -/
private def axInit (S : TabSpec) : FOFormula (extendSig binStringSig S.arities) 0 :=
  letI := S.M.kDecidableEq
  FOFormula.allTuple S.d
    (FOFormula.imp
      (foZeroTuple (Fin.natAdd 0))
      (FOFormula.and
        (foState S (some ⟨S.M.main, stmtEntry (S.M.m S.M.main)⟩, S.M.initialState) (Fin.natAdd 0))
        (FOFormula.and
          (FOFormula.conjFin fun ik : Fin S.nK =>
            let k := S.eK.symm ik
            if k = S.M.k₀ then foTrue else foTop S k (Fin.natAdd 0) (Fin.natAdd 0))
          (FOFormula.exTuple (2 * S.d)
            (FOFormula.and
              (FOFormula.and
                (foWLen S (Fin.natAdd (0 + S.d) ∘ blockVar (k := 2) ⟨0, by decide⟩))
                (FOFormula.and
                  (foInputLen S
                    (Fin.natAdd (0 + S.d) ∘ blockVar (k := 2) ⟨0, by decide⟩)
                    (Fin.natAdd (0 + S.d) ∘ blockVar (k := 2) ⟨1, by decide⟩))
                  (foTop S S.M.k₀ (Fin.castAdd (2 * S.d) ∘ Fin.natAdd 0)
                    (Fin.natAdd (0 + S.d) ∘ blockVar (k := 2) ⟨1, by decide⟩))))
              (FOFormula.allTuple S.d
                (FOFormula.imp
                  (foLtTuple (Fin.natAdd (0 + S.d + 2 * S.d))
                    (Fin.castAdd S.d ∘ Fin.natAdd (0 + S.d) ∘ blockVar (k := 2) ⟨1, by decide⟩))
                  (FOFormula.exTuple (2 * S.d)
                    (FOFormula.and
                      (FOFormula.and
                        (foAddAtom (rest := S.restArities)
                          (Fin.natAdd (0 + S.d + 2 * S.d + S.d) ∘ blockVar (k := 2) ⟨0, by decide⟩)
                          (Fin.castAdd (2 * S.d) ∘ Fin.natAdd (0 + S.d + 2 * S.d))
                          (Fin.natAdd (0 + S.d + 2 * S.d + S.d) ∘ blockVar (k := 2) ⟨1, by decide⟩))
                        (foSuccTuple
                          (Fin.natAdd (0 + S.d + 2 * S.d + S.d) ∘ blockVar (k := 2) ⟨1, by decide⟩)
                          (Fin.castAdd (2 * S.d) ∘ Fin.castAdd S.d ∘
                            Fin.natAdd (0 + S.d) ∘ blockVar (k := 2) ⟨1, by decide⟩)))
                      (FOFormula.and
                        (FOFormula.imp
                          (foInputBitTrue S
                            (Fin.castAdd (2 * S.d) ∘ Fin.castAdd S.d ∘
                              Fin.natAdd (0 + S.d) ∘ blockVar (k := 2) ⟨0, by decide⟩)
                            (Fin.natAdd (0 + S.d + 2 * S.d + S.d) ∘ blockVar (k := 2) ⟨0, by decide⟩))
                          (foCell S ⟨S.M.k₀, S.inA.invFun true,
                              mem_reachSyms_of_k₀ S.M S.outA (S.inA.invFun true)⟩
                            (Fin.castAdd (2 * S.d) ∘ Fin.castAdd S.d ∘
                              Fin.castAdd (2 * S.d) ∘ Fin.natAdd 0)
                            (Fin.castAdd (2 * S.d) ∘ Fin.natAdd (0 + S.d + 2 * S.d))))
                        (FOFormula.imp
                          (FOFormula.not
                            (foInputBitTrue S
                              (Fin.castAdd (2 * S.d) ∘ Fin.castAdd S.d ∘
                                Fin.natAdd (0 + S.d) ∘ blockVar (k := 2) ⟨0, by decide⟩)
                              (Fin.natAdd (0 + S.d + 2 * S.d + S.d) ∘ blockVar (k := 2) ⟨0, by decide⟩)))
                          (foCell S ⟨S.M.k₀, S.inA.invFun false,
                              mem_reachSyms_of_k₀ S.M S.outA (S.inA.invFun false)⟩
                            (Fin.castAdd (2 * S.d) ∘ Fin.castAdd S.d ∘
                              Fin.castAdd (2 * S.d) ∘ Fin.natAdd 0)
                            (Fin.castAdd (2 * S.d) ∘ Fin.natAdd (0 + S.d + 2 * S.d))))))))))))))

/-- Stack `k` keeps the same height and bottom-up cells `< h` from `t` to `t'`. -/
private noncomputable def foStackSame (S : TabSpec) (k : S.M.K) {m : ℕ}
    (t t' : Fin S.d → Fin m) : FOFormula (extendSig binStringSig S.arities) m :=
  FOFormula.allTuple S.d
    (FOFormula.imp
      (foTop S k (Fin.castAdd S.d ∘ t) (Fin.natAdd m))
      (FOFormula.and
        (foTop S k (Fin.castAdd S.d ∘ t') (Fin.natAdd m))
        (FOFormula.allTuple S.d
          (FOFormula.imp
            (foLtTuple (Fin.natAdd (m + S.d)) (Fin.castAdd S.d ∘ Fin.natAdd m))
            (foStackCells S k fun c =>
              FOFormula.imp
                (foCell S ⟨k, c⟩ (Fin.castAdd S.d ∘ Fin.castAdd S.d ∘ t) (Fin.natAdd (m + S.d)))
                (foCell S ⟨k, c⟩ (Fin.castAdd S.d ∘ Fin.castAdd S.d ∘ t') (Fin.natAdd (m + S.d))))))))

private lemma eval_foStackSame (S : TabSpec) (k : S.M.K) {m : ℕ} (x : List Bool)
    (I : ∀ i : Fin S.arities.length, (Fin S.arities[i] → (stringStruct x).Dom) → Prop)
    (t t' : Fin S.d → Fin m) (a : Fin m → (extendStruct (stringStruct x) I).Dom) :
    (foStackSame S k t t').eval (extendStruct (stringStruct x) I) a ↔
      ∀ h : Fin S.d → (extendStruct (stringStruct x) I).Dom,
        rel2 I (S.idxTop k) (S.arity_top k) (a ∘ t) h →
          rel2 I (S.idxTop k) (S.arity_top k) (a ∘ t') h ∧
          ∀ p : Fin S.d → (extendStruct (stringStruct x) I).Dom,
            domIdx p < domIdx h →
            ∀ c : { a : S.M.Γ k // a ∈ reachSyms S.M S.outA k },
              rel2 I (S.idxCell ⟨k, c⟩) (S.arity_cell ⟨k, c⟩) (a ∘ t) p →
              rel2 I (S.idxCell ⟨k, c⟩) (S.arity_cell ⟨k, c⟩) (a ∘ t') p := by
  simp only [foStackSame, FOFormula.eval_allTuple, FOFormula.eval, FOFormula.eval_and,
    eval_foTop, eval_foLtTuple, eval_foStackCells, eval_foCell,
    append_comp_castAdd, append_comp_natAdd_id]

/-- All stacks except `kOpt` stay unchanged from `t` to `t'`. -/
private noncomputable def foAllStacksSameExcept (S : TabSpec) (kOpt : Option S.M.K) {m : ℕ}
    (t t' : Fin S.d → Fin m) : FOFormula (extendSig binStringSig S.arities) m :=
  letI := S.M.kDecidableEq
  FOFormula.conjFin fun ik : Fin S.nK =>
    let k := S.eK.symm ik
    if some k = kOpt then foTrue else foStackSame S k t t'

private lemma eval_foAllStacksSameExcept (S : TabSpec) (kOpt : Option S.M.K) {m : ℕ}
    (x : List Bool)
    (I : ∀ i : Fin S.arities.length, (Fin S.arities[i] → (stringStruct x).Dom) → Prop)
    (t t' : Fin S.d → Fin m) (a : Fin m → (extendStruct (stringStruct x) I).Dom) :
    (foAllStacksSameExcept S kOpt t t').eval (extendStruct (stringStruct x) I) a ↔
      ∀ k : S.M.K, some k ≠ kOpt →
        (foStackSame S k t t').eval (extendStruct (stringStruct x) I) a := by
  let _ := S.M.kDecidableEq
  simp only [foAllStacksSameExcept, FOFormula.eval_conjFin]
  constructor
  · intro hall k hk
    have h := hall (S.eK k)
    simp only [Equiv.symm_apply_apply, hk, ↓reduceIte] at h
    exact h
  · intro hall ik
    by_cases hk : some (S.eK.symm ik) = kOpt
    · simp only [hk, ↓reduceIte, eval_foTrue]
    · simp only [hk, ↓reduceIte]
      exact hall (S.eK.symm ik) hk

/-- Stack `k` pushes symbol `c` (with `c.1 = k`) from `t` to `t'`. -/
private noncomputable def foStackPush (S : TabSpec) (k : S.M.K) (c : CellSym S.M S.outA)
    {m : ℕ} (t t' : Fin S.d → Fin m) : FOFormula (extendSig binStringSig S.arities) m :=
  FOFormula.allTuple S.d
    (FOFormula.imp
      (foTop S k (Fin.castAdd S.d ∘ t) (Fin.natAdd m))
      (FOFormula.and
        (FOFormula.exTuple S.d
          (FOFormula.and
            (foSuccTuple (Fin.castAdd S.d ∘ Fin.natAdd m) (Fin.natAdd (m + S.d)))
            (foTop S k (Fin.castAdd S.d ∘ Fin.castAdd S.d ∘ t') (Fin.natAdd (m + S.d)))))
        (FOFormula.and
          (foCell S c (Fin.castAdd S.d ∘ t') (Fin.natAdd m))
          (FOFormula.allTuple S.d
            (FOFormula.imp
              (foLtTuple (Fin.natAdd (m + S.d)) (Fin.castAdd S.d ∘ Fin.natAdd m))
              (foStackCells S k fun a =>
                FOFormula.imp
                  (foCell S ⟨k, a⟩ (Fin.castAdd S.d ∘ Fin.castAdd S.d ∘ t) (Fin.natAdd (m + S.d)))
                  (foCell S ⟨k, a⟩ (Fin.castAdd S.d ∘ Fin.castAdd S.d ∘ t')
                    (Fin.natAdd (m + S.d)))))))))

private lemma eval_foStackPush (S : TabSpec) (k : S.M.K) (c : CellSym S.M S.outA)
    {m : ℕ} (x : List Bool)
    (I : ∀ i : Fin S.arities.length, (Fin S.arities[i] → (stringStruct x).Dom) → Prop)
    (t t' : Fin S.d → Fin m) (a : Fin m → (extendStruct (stringStruct x) I).Dom) :
    (foStackPush S k c t t').eval (extendStruct (stringStruct x) I) a ↔
      ∀ h : Fin S.d → (extendStruct (stringStruct x) I).Dom,
        rel2 I (S.idxTop k) (S.arity_top k) (a ∘ t) h →
          (∃ h' : Fin S.d → (extendStruct (stringStruct x) I).Dom,
            domIdx h + 1 = domIdx h' ∧ rel2 I (S.idxTop k) (S.arity_top k) (a ∘ t') h') ∧
          rel2 I (S.idxCell c) (S.arity_cell c) (a ∘ t') h ∧
          ∀ p : Fin S.d → (extendStruct (stringStruct x) I).Dom,
            domIdx p < domIdx h →
            ∀ b : { a : S.M.Γ k // a ∈ reachSyms S.M S.outA k },
              rel2 I (S.idxCell ⟨k, b⟩) (S.arity_cell ⟨k, b⟩) (a ∘ t) p →
              rel2 I (S.idxCell ⟨k, b⟩) (S.arity_cell ⟨k, b⟩) (a ∘ t') p := by
  simp only [foStackPush, FOFormula.eval_allTuple, FOFormula.eval, FOFormula.eval_and,
    FOFormula.eval_exTuple, eval_foTop, eval_foSuccTuple, eval_foCell, eval_foLtTuple,
    eval_foStackCells, append_comp_castAdd, append_comp_natAdd_id]

/-- Stack `k` pops its top symbol (or stays empty if height 0) from `t` to `t'`. -/
private noncomputable def foStackPop (S : TabSpec) (k : S.M.K) {m : ℕ}
    (t t' : Fin S.d → Fin m) : FOFormula (extendSig binStringSig S.arities) m :=
  FOFormula.allTuple S.d
    (FOFormula.imp
      (foTop S k (Fin.castAdd S.d ∘ t) (Fin.natAdd m))
      (FOFormula.and
        (FOFormula.imp
          (foZeroTuple (Fin.natAdd m))
          (foTop S k (Fin.castAdd S.d ∘ t') (Fin.natAdd m)))
        (FOFormula.allTuple S.d
          (FOFormula.imp
            (foSuccTuple (Fin.natAdd (m + S.d)) (Fin.castAdd S.d ∘ Fin.natAdd m))
            (FOFormula.and
              (foTop S k (Fin.castAdd S.d ∘ Fin.castAdd S.d ∘ t') (Fin.natAdd (m + S.d)))
              (FOFormula.allTuple S.d
                (FOFormula.imp
                  (foLtTuple (Fin.natAdd (m + S.d + S.d)) (Fin.castAdd S.d ∘ Fin.natAdd (m + S.d)))
                  (foStackCells S k fun b =>
                    FOFormula.imp
                      (foCell S ⟨k, b⟩
                        (Fin.castAdd S.d ∘ Fin.castAdd S.d ∘ Fin.castAdd S.d ∘ t)
                        (Fin.natAdd (m + S.d + S.d)))
                      (foCell S ⟨k, b⟩
                        (Fin.castAdd S.d ∘ Fin.castAdd S.d ∘ Fin.castAdd S.d ∘ t')
                        (Fin.natAdd (m + S.d + S.d)))))))))))

private lemma eval_foStackPop (S : TabSpec) (k : S.M.K) {m : ℕ} (x : List Bool)
    (I : ∀ i : Fin S.arities.length, (Fin S.arities[i] → (stringStruct x).Dom) → Prop)
    (t t' : Fin S.d → Fin m) (a : Fin m → (extendStruct (stringStruct x) I).Dom) :
    (foStackPop S k t t').eval (extendStruct (stringStruct x) I) a ↔
      ∀ h : Fin S.d → (extendStruct (stringStruct x) I).Dom,
        rel2 I (S.idxTop k) (S.arity_top k) (a ∘ t) h →
          (domIdx h = 0 → rel2 I (S.idxTop k) (S.arity_top k) (a ∘ t') h) ∧
          ∀ h' : Fin S.d → (extendStruct (stringStruct x) I).Dom,
            domIdx h' + 1 = domIdx h →
              rel2 I (S.idxTop k) (S.arity_top k) (a ∘ t') h' ∧
              ∀ p : Fin S.d → (extendStruct (stringStruct x) I).Dom,
                domIdx p < domIdx h' →
                ∀ b : { a : S.M.Γ k // a ∈ reachSyms S.M S.outA k },
                  rel2 I (S.idxCell ⟨k, b⟩) (S.arity_cell ⟨k, b⟩) (a ∘ t) p →
                  rel2 I (S.idxCell ⟨k, b⟩) (S.arity_cell ⟨k, b⟩) (a ∘ t') p := by
  simp only [foStackPop, FOFormula.eval_allTuple, FOFormula.eval, FOFormula.eval_and,
    eval_foTop, eval_foZeroTuple, eval_foSuccTuple, eval_foLtTuple, eval_foStackCells,
    eval_foCell, append_comp_castAdd, append_comp_natAdd_id]

/-- State update for `.peek` / `.pop`: reads `(stk k).head?` and updates state to
`(next, f v head?)` at `t'`. -/
private noncomputable def foPeekState (S : TabSpec) (k : S.M.K)
    (f : S.M.σ → Option (S.M.Γ k) → S.M.σ) (v : S.M.σ) (next : MicroLabel S.M)
    {m : ℕ} (t t' : Fin S.d → Fin m) : FOFormula (extendSig binStringSig S.arities) m :=
  FOFormula.allTuple S.d
    (FOFormula.imp
      (foTop S k (Fin.castAdd S.d ∘ t) (Fin.natAdd m))
      (FOFormula.and
        (FOFormula.imp
          (foZeroTuple (Fin.natAdd m))
          (foState S (next, f v none) (Fin.castAdd S.d ∘ t')))
        (FOFormula.allTuple S.d
          (FOFormula.imp
            (foSuccTuple (Fin.natAdd (m + S.d)) (Fin.castAdd S.d ∘ Fin.natAdd m))
            (foStackCells S k fun b =>
              FOFormula.imp
                (foCell S ⟨k, b⟩ (Fin.castAdd S.d ∘ Fin.castAdd S.d ∘ t) (Fin.natAdd (m + S.d)))
                (foState S (next, f v (some b.val)) (Fin.castAdd S.d ∘ Fin.castAdd S.d ∘ t')))))))

private lemma eval_foPeekState (S : TabSpec) (k : S.M.K)
    (f : S.M.σ → Option (S.M.Γ k) → S.M.σ) (v : S.M.σ) (next : MicroLabel S.M)
    {m : ℕ} (x : List Bool)
    (I : ∀ i : Fin S.arities.length, (Fin S.arities[i] → (stringStruct x).Dom) → Prop)
    (t t' : Fin S.d → Fin m) (a : Fin m → (extendStruct (stringStruct x) I).Dom) :
    (foPeekState S k f v next t t').eval (extendStruct (stringStruct x) I) a ↔
      ∀ h : Fin S.d → (extendStruct (stringStruct x) I).Dom,
        rel2 I (S.idxTop k) (S.arity_top k) (a ∘ t) h →
          (domIdx h = 0 →
            rel1 I (S.idxState (next, f v none)) (S.arity_state (next, f v none)) (a ∘ t')) ∧
          ∀ h' : Fin S.d → (extendStruct (stringStruct x) I).Dom,
            domIdx h' + 1 = domIdx h →
            ∀ b : { a : S.M.Γ k // a ∈ reachSyms S.M S.outA k },
              rel2 I (S.idxCell ⟨k, b⟩) (S.arity_cell ⟨k, b⟩) (a ∘ t) h' →
              rel1 I (S.idxState (next, f v (some b.val)))
                (S.arity_state (next, f v (some b.val))) (a ∘ t') := by
  simp only [foPeekState, FOFormula.eval_allTuple, FOFormula.eval, FOFormula.eval_and,
    eval_foTop, eval_foZeroTuple, eval_foState, eval_foSuccTuple, eval_foStackCells,
    eval_foCell, append_comp_castAdd, append_comp_natAdd_id]

/-- Single micro-step transition formula from state `q` at `t` to `t'`. -/
private noncomputable def foTrans (S : TabSpec) (q : QState S.M) {m : ℕ}
    (t t' : Fin S.d → Fin m) : FOFormula (extendSig binStringSig S.arities) m :=
  match q.1 with
  | none =>
      FOFormula.and
        (foState S (none, q.2) t')
        (foAllStacksSameExcept S none t t')
  | some s =>
      match hact : microAction S.M s with
      | .push k f next =>
          FOFormula.and
            (foState S (next, q.2) t')
            (FOFormula.and
              (foStackPush S k ⟨k, f q.2, mem_reachSyms_of_push S.M S.outA s k f next hact q.2⟩
                t t')
              (foAllStacksSameExcept S (some k) t t'))
      | .peek k f next =>
          FOFormula.and
            (foPeekState S k f q.2 next t t')
            (foAllStacksSameExcept S none t t')
      | .pop k f next =>
          FOFormula.and
            (foPeekState S k f q.2 next t t')
            (FOFormula.and
              (foStackPop S k t t')
              (foAllStacksSameExcept S (some k) t t'))
      | .load f next =>
          FOFormula.and
            (foState S (next, f q.2) t')
            (foAllStacksSameExcept S none t t')
      | .branch f nextT nextF =>
          FOFormula.and
            (foState S (if f q.2 then nextT else nextF, q.2) t')
            (foAllStacksSameExcept S none t t')
      | .goto f =>
          FOFormula.and
            (foState S (some ⟨f q.2, stmtEntry (S.M.m (f q.2))⟩, q.2) t')
            (foAllStacksSameExcept S none t t')
      | .halt =>
          FOFormula.and
            (foState S (none, q.2) t')
            (foAllStacksSameExcept S none t t')

/-- Clause 5: Local single-step transition holds for every successor pair `(t, t')`. -/
private noncomputable def axStep (S : TabSpec) : FOFormula (extendSig binStringSig S.arities) 0 :=
  FOFormula.allTuple (2 * S.d)
    (FOFormula.imp
      (foSuccTuple (blockVar0 (k := 2) ⟨0, by decide⟩) (blockVar0 (k := 2) ⟨1, by decide⟩))
      (FOFormula.conjFin fun iq : Fin S.nQ =>
        FOFormula.imp
          (foState S (S.eQ.symm iq) (blockVar0 (k := 2) ⟨0, by decide⟩))
          (foTrans S (S.eQ.symm iq)
            (blockVar0 (k := 2) ⟨0, by decide⟩)
            (blockVar0 (k := 2) ⟨1, by decide⟩))))

private lemma eval_axStep (S : TabSpec) (x : List Bool)
    (I : ∀ i : Fin S.arities.length, (Fin S.arities[i] → (stringStruct x).Dom) → Prop) :
    (axStep S).eval (extendStruct (stringStruct x) I) Fin.elim0 ↔
      ∀ t t' : Fin S.d → (extendStruct (stringStruct x) I).Dom,
        domIdx t + 1 = domIdx t' →
        ∀ q : QState S.M,
          rel1 I (S.idxState q) (S.arity_state q) t →
          (foTrans S q (blockVar0 (k := 2) ⟨0, by decide⟩) (blockVar0 (k := 2) ⟨1, by decide⟩)).eval
            (extendStruct (stringStruct x) I) (Fin.append Fin.elim0 (concat2 t t')) := by
  simp only [axStep, FOFormula.eval_allTuple, FOFormula.eval, eval_foSuccTuple,
    FOFormula.eval_conjFin, eval_foState, append_elim0_blockVar0]
  constructor
  · intro h t t' hsucc q hq
    have h' := h (concat2 t t')
    obtain ⟨hb0, hb1⟩ := concat2_blockVar t t'
    rw [hb0, hb1] at h'
    have hq' := h' hsucc (S.eQ q)
    simp only [Equiv.symm_apply_apply] at hq'
    exact hq' hq
  · intro h b hsucc iq hq
    let t := b ∘ blockVar (k := 2) ⟨0, by decide⟩
    let t' := b ∘ blockVar (k := 2) ⟨1, by decide⟩
    have hb : concat2 t t' = b := by
      funext i
      simp only [concat2, t, t', Function.comp_apply, blockVar]
      by_cases hi : i.val < S.d
      · simp only [hi, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega
      · simp only [hi, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega
    have hres := h t t' hsucc (S.eQ.symm iq) hq
    rwa [hb] at hres

/-- Clause 6: At the final step `t = (n + 1)^d - 1`, output cell `(k₁, 0)` holds `outA.invFun true`. -/
private def axAccept (S : TabSpec) : FOFormula (extendSig binStringSig S.arities) 0 :=
  FOFormula.exTuple (2 * S.d)
    (FOFormula.and
      (foMaxTuple (blockVar0 (k := 2) ⟨0, by decide⟩))
      (FOFormula.and
        (foZeroTuple (blockVar0 (k := 2) ⟨1, by decide⟩))
        (foCell S ⟨S.M.k₁, S.outA.invFun true, mem_reachSyms_of_out S.M S.outA true⟩
          (blockVar0 (k := 2) ⟨0, by decide⟩)
          (blockVar0 (k := 2) ⟨1, by decide⟩))))

private lemma eval_axAccept (S : TabSpec) (x : List Bool)
    (I : ∀ i : Fin S.arities.length, (Fin S.arities[i] → (stringStruct x).Dom) → Prop) :
    (axAccept S).eval (extendStruct (stringStruct x) I) Fin.elim0 ↔
      rel2 I
        (S.idxCell ⟨S.M.k₁, S.outA.invFun true, mem_reachSyms_of_out S.M S.outA true⟩)
        (S.arity_cell ⟨S.M.k₁, S.outA.invFun true, mem_reachSyms_of_out S.M S.outA true⟩)
        (domOfIdx (I := I) S.d ((x.length + 1) ^ S.d - 1))
        (domOfIdx (I := I) S.d 0) := by
  have hpos : 0 < (x.length + 1) ^ S.d := pow_pos (Nat.succ_pos _) S.d
  have hmaxlt : (x.length + 1) ^ S.d - 1 < (x.length + 1) ^ S.d := by omega
  simp only [axAccept, FOFormula.eval_exTuple, FOFormula.eval_and, eval_foMaxTuple,
    eval_foZeroTuple, eval_foCell, append_elim0_blockVar0]
  constructor
  · rintro ⟨b, hmax, hz, hcell⟩
    have ht : b ∘ blockVar (k := 2) ⟨0, by decide⟩ =
        domOfIdx (I := I) S.d ((x.length + 1) ^ S.d - 1) := by
      apply domIdx_injective
      rw [hmax, domIdx_domOfIdx S.d _ hmaxlt]
    have h0 : b ∘ blockVar (k := 2) ⟨1, by decide⟩ = domOfIdx (I := I) S.d 0 := by
      apply domIdx_injective
      rw [hz, domIdx_domOfIdx S.d 0 hpos]
    rwa [← ht, ← h0]
  · intro hcell
    let u0 := domOfIdx (I := I) S.d ((x.length + 1) ^ S.d - 1)
    let u1 := domOfIdx (I := I) S.d 0
    obtain ⟨hb0, hb1⟩ := concat2_blockVar u0 u1
    refine ⟨concat2 u0 u1, ?_, ?_, ?_⟩
    · rw [hb0]; exact domIdx_domOfIdx S.d _ hmaxlt
    · rw [hb1]; exact domIdx_domOfIdx S.d 0 hpos
    · rwa [hb0, hb1]

/-- Conjunction of all 6 verifier tableau axioms. -/
private noncomputable def tabSentence (S : TabSpec) :
    FOFormula (extendSig binStringSig S.arities) 0 :=
  FOFormula.and (axArith S)
    (FOFormula.and (axWitness S)
      (FOFormula.and (axUnique S)
        (FOFormula.and (axInit S)
          (FOFormula.and (axStep S) (axAccept S)))))

/-- Initial micro-configuration of `S.M` on encoded pair `(x, w)`. -/
private def initCfg (S : TabSpec) (x w : List Bool) : MicroCfg S.M :=
  toMicroCfg S.M (initList S.M ((BitstringEncoding.bitEncode (x, w)).map S.inA.invFun))

/-- Deterministic micro-step trace of `S.M` starting from `initCfg S x w`. -/
private def trace (S : TabSpec) (x w : List Bool) (t : ℕ) : MicroCfg S.M :=
  (microStep S.M)^[t] (initCfg S x w)

private lemma trace_succ (S : TabSpec) (x w : List Bool) (t : ℕ) :
    trace S x w (t + 1) = microStep S.M (trace S x w t) :=
  Function.iterate_succ_apply' (microStep S.M) t (initCfg S x w)

private lemma poly_eval_mono (P : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    P.eval a ≤ P.eval b := by
  rw [poly_eval_eq_sum_range, poly_eval_eq_sum_range]
  refine Finset.sum_le_sum fun i _ => ?_
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)

/-- Completeness: any accepting verifier witness `w` (`w.length ≤ S.p.eval x.length`,
`R (x, w) = true`) induces a second-order interpretation satisfying `tabSentence S`. -/
private lemma tabSentence_complete (S : TabSpec) (R : (List Bool × List Bool) → Bool)
    (x : List Bool) (hx : 1 ≤ x.length)
    (h6 : 6 < (x.length + 1) ^ S.d)
    (hpbound : S.p.eval x.length < (x.length + 1) ^ S.d)
    (w : List Bool) (hwlen : w.length ≤ S.p.eval x.length)
    (hLbound : 6 * x.length + 3 * w.length + 1 < (x.length + 1) ^ S.d)
    (hstkbound : ∀ t k, ((trace S x w t).stk k).length + 1 < (x.length + 1) ^ S.d)
    (hhalt : trace S x w ((x.length + 1) ^ S.d - 1) =
      toMicroCfg S.M (haltList S.M [S.outA.invFun (R (x, w))]))
    (hR : R (x, w) = true) :
    ∃ I : ∀ i : Fin S.arities.length, (Fin S.arities[i] → (stringStruct x).Dom) → Prop,
      (tabSentence S).eval (extendStruct (stringStruct x) I) Fin.elim0 := by
  let PAdd : ℕ → ℕ → ℕ → Prop := fun a b c => a + b = c
  let PMul : ℕ → ℕ → ℕ → Prop := fun a b c => a * b = c
  let PWLen : ℕ → Prop := fun k => k = w.length
  let PWBit : ℕ → Prop := fun j => ∃ hj : j < w.length, w[j]'hj = true
  let PState : QState S.M → ℕ → Prop := fun q t =>
    ((trace S x w t).l, (trace S x w t).var) = q
  let PTop : S.M.K → ℕ → ℕ → Prop := fun k t h =>
    ((trace S x w t).stk k).length = h
  let PCell : CellSym S.M S.outA → ℕ → ℕ → Prop := fun c t p =>
    ∃ hp : p < ((trace S x w t).stk c.1).length,
      ((trace S x w t).stk c.1).reverse[p]'(by simpa) = c.2.val
  let I := mkTabInterp S x PAdd PMul PWLen PWBit PState PTop PCell
  have hAdd : ∀ u v w' : Fin S.d → (extendStruct (stringStruct x) I).Dom,
      domRel I ⟨0, by simp [TabSpec.arities]⟩ (concat3 u v w') ↔
        domIdx u + domIdx v = domIdx w' :=
    fun u v w' => mkTabInterp_add S x PAdd PMul PWLen PWBit PState PTop PCell u v w'
  have hMul : ∀ u v w' : Fin S.d → (extendStruct (stringStruct x) I).Dom,
      domRel I ⟨1, by simp [TabSpec.arities]⟩ (concat3 u v w') ↔
        domIdx u * domIdx v = domIdx w' :=
    fun u v w' => mkTabInterp_mul S x PAdd PMul PWLen PWBit PState PTop PCell u v w'
  have hWLen : ∀ u : Fin S.d → (extendStruct (stringStruct x) I).Dom,
      rel1 I S.idxWLen S.arity_wlen u ↔ domIdx u = w.length :=
    fun u => mkTabInterp_wlen S x PAdd PMul PWLen PWBit PState PTop PCell u
  have hWBit : ∀ u : Fin S.d → (extendStruct (stringStruct x) I).Dom,
      rel1 I S.idxWBit S.arity_wbit u ↔ ∃ hj : domIdx u < w.length, w[domIdx u]'hj = true :=
    fun u => mkTabInterp_wbit S x PAdd PMul PWLen PWBit PState PTop PCell u
  have hState : ∀ q u,
      rel1 I (S.idxState q) (S.arity_state q) u ↔
        ((trace S x w (domIdx u)).l, (trace S x w (domIdx u)).var) = q :=
    fun q u => mkTabInterp_state S x PAdd PMul PWLen PWBit PState PTop PCell q u
  have hTop : ∀ k u v,
      rel2 I (S.idxTop k) (S.arity_top k) u v ↔
        ((trace S x w (domIdx u)).stk k).length = domIdx v :=
    fun k u v => mkTabInterp_top S x PAdd PMul PWLen PWBit PState PTop PCell k u v
  have hCell : ∀ c u v,
      rel2 I (S.idxCell c) (S.arity_cell c) u v ↔
        ∃ hp : domIdx v < ((trace S x w (domIdx u)).stk c.1).length,
          ((trace S x w (domIdx u)).stk c.1).reverse[domIdx v]'(by simpa) = c.2.val :=
    fun c u v => mkTabInterp_cell S x PAdd PMul PWLen PWBit PState PTop PCell c u v
  refine ⟨I, ?_⟩
  simp only [tabSentence, FOFormula.eval_and]
  -- 1. axArith
  refine ⟨(eval_axArith_iff S x I).mpr ⟨hAdd, hMul⟩, ?_⟩
  -- 2. axWitness
  refine ⟨(eval_axWitness S x hx I hAdd hMul hpbound).mpr ⟨w.length, hwlen, hWLen⟩, ?_⟩
  -- 3. axUnique
  refine ⟨(eval_axUnique S x I).mpr fun t => ?_, ?_⟩
  · refine ⟨?_, fun k => ⟨?_, ?_⟩⟩
    · refine ⟨((trace S x w (domIdx t)).l, (trace S x w (domIdx t)).var),
        (hState _ t).mpr rfl, fun q hq => ((hState q t).mp hq).symm⟩
    · have hlenlt : ((trace S x w (domIdx t)).stk k).length < (x.length + 1) ^ S.d := by
        have := hstkbound (domIdx t) k; omega
      let hu := domOfIdx (I := I) S.d ((trace S x w (domIdx t)).stk k).length
      refine ⟨hu, (hTop k t hu).mpr (domIdx_domOfIdx S.d _ hlenlt).symm, fun h' hh' => ?_⟩
      have hh'_eq : ((trace S x w (domIdx t)).stk k).length = domIdx h' := (hTop k t h').mp hh'
      apply domIdx_injective S.d
      rw [← hh'_eq, domIdx_domOfIdx S.d _ hlenlt]
    · intro h p hth hlt
      have hlen : ((trace S x w (domIdx t)).stk k).length = domIdx h := (hTop k t h).mp hth
      have hp : domIdx p < ((trace S x w (domIdx t)).stk k).length := by omega
      let sym : S.M.Γ k := ((trace S x w (domIdx t)).stk k).reverse[domIdx p]'(by simpa)
      have hmem : sym ∈ reachSyms S.M S.outA k := by
        apply iterate_microStep_reachSyms S.M S.outA _ (domIdx t) k sym
        exact List.mem_reverse.mp (List.getElem_mem _)
      refine ⟨⟨sym, hmem⟩, (hCell ⟨k, sym, hmem⟩ t p).mpr ⟨hp, rfl⟩, fun c hc => ?_⟩
      obtain ⟨_, hceq⟩ := (hCell ⟨k, c⟩ t p).mp hc
      exact Subtype.ext hceq.symm
  -- 4. axInit
  refine ⟨?_, ?_⟩
  · let _ := S.M.kDecidableEq
    simp only [axInit, FOFormula.eval_allTuple, FOFormula.eval, eval_foZeroTuple,
      FOFormula.eval_and, eval_foState, FOFormula.eval_conjFin, FOFormula.eval_exTuple,
      eval_foWLen, eval_foTop, eval_foLtTuple, eval_foAddAtom, eval_foSuccTuple,
      eval_foCell, FOFormula.eval_not,
      append_comp_castAdd, append_comp_natAdd, append_comp_natAdd_id]
    intro t ht0
    have htr0 : trace S x w (domIdx t) = initCfg S x w := by
      rw [ht0]; rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hState, htr0]; rfl
    · intro ik
      by_cases hk : S.eK.symm ik = S.M.k₀
      · simp only [hk, ↓reduceIte, eval_foTrue]
      · simp only [hk, ↓reduceIte]
        rw [eval_foTop, append_comp_natAdd_id, hTop, htr0, ht0]
        simp [initCfg, toMicroCfg, initList, hk]
    · have hwlt : w.length < (x.length + 1) ^ S.d := by omega
      let Lin := 6 * x.length + 3 * w.length + 1
      let u0 := domOfIdx (I := I) S.d w.length
      let u1 := domOfIdx (I := I) S.d Lin
      obtain ⟨hb0, hb1⟩ := concat2_blockVar u0 u1
      refine ⟨concat2 u0 u1, ⟨?_, ?_, ?_⟩, fun p hplt => ?_⟩
      · rw [hb0, hWLen]; exact domIdx_domOfIdx S.d _ hwlt
      · rw [eval_foInputLen S x I hAdd hMul h6 _ _ _
            (by rw [append_comp_natAdd, hb0, domIdx_domOfIdx S.d _ hwlt]; exact hLbound),
          append_comp_natAdd, append_comp_natAdd, hb0, hb1,
          domIdx_domOfIdx S.d _ hwlt, domIdx_domOfIdx S.d _ hLbound]
      · rw [hb1, hTop, htr0, domIdx_domOfIdx S.d _ hLbound]
        simp [initCfg, toMicroCfg, initList, length_bitEncode_pair]
      · rw [hb1, domIdx_domOfIdx S.d _ hLbound] at hplt
        let idx := Lin - 1 - domIdx p
        let s := Lin - 1
        have hidxlt : idx < (x.length + 1) ^ S.d := by omega
        have hslt : s < (x.length + 1) ^ S.d := by omega
        let v0 := domOfIdx (I := I) S.d idx
        let v1 := domOfIdx (I := I) S.d s
        obtain ⟨hv0, hv1⟩ := concat2_blockVar v0 v1
        have hidx_len : idx < (BitstringEncoding.bitEncode (x, w)).length := by
          rw [length_bitEncode_pair]; omega
        have hwbit_iff : ∀ j : ℕ, (hj : j < w.length) →
            (rel1 I S.idxWBit S.arity_wbit (domOfIdx (I := I) S.d j) ↔ w[j]'hj = true) := by
          intro j hj
          have hjlt : j < (x.length + 1) ^ S.d := by omega
          rw [hWBit, domIdx_domOfIdx S.d j hjlt]
          exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hj, h⟩⟩
        have hbit_eval := eval_foInputBitTrue S x I hAdd hMul h6
          (Fin.castAdd (2 * S.d) ∘ Fin.castAdd S.d ∘
            Fin.natAdd (0 + S.d) ∘ blockVar (k := 2) ⟨0, by decide⟩)
          (Fin.natAdd (0 + S.d + 2 * S.d + S.d) ∘ blockVar (k := 2) ⟨0, by decide⟩)
          (Fin.append (Fin.append (Fin.append (Fin.append Fin.elim0 t) (concat2 u0 u1)) p)
            (concat2 v0 v1))
          w
          (by simp only [append_comp_castAdd, append_comp_natAdd, hb0, u0,
                domIdx_domOfIdx S.d _ hwlt])
          hwbit_iff hLbound
          (by simp only [append_comp_natAdd, hv0, v0, domIdx_domOfIdx S.d _ hidxlt]; exact hidx_len)
        simp only [append_comp_natAdd, hv0, v0, domIdx_domOfIdx S.d _ hidxlt] at hbit_eval
        refine ⟨concat2 v0 v1, ⟨?_, ?_⟩, ?_, ?_⟩
        · rw [hAdd, hv0, hv1, domIdx_domOfIdx S.d _ hidxlt, domIdx_domOfIdx S.d _ hslt]
          omega
        · rw [hb1, hv1, domIdx_domOfIdx S.d _ hslt, domIdx_domOfIdx S.d _ hLbound]
          omega
        · intro htrue
          have hb_true : (BitstringEncoding.bitEncode (x, w))[idx]'hidx_len = true :=
            hbit_eval.mp htrue
          rw [hCell]
          have hstkeq : (trace S x w (domIdx t)).stk S.M.k₀ =
              (BitstringEncoding.bitEncode (x, w)).map S.inA.invFun := by
            rw [htr0]; simp [initCfg, toMicroCfg, initList]
          have hplen : domIdx p < ((trace S x w (domIdx t)).stk S.M.k₀).length := by
            rw [hstkeq, List.length_map, length_bitEncode_pair]; exact hplt
          refine ⟨hplen, ?_⟩
          simp only [hstkeq, List.getElem_reverse, List.getElem_map, List.length_map,
            length_bitEncode_pair]
          exact congrArg S.inA.invFun hb_true
        · intro hfalse
          have hb_false : (BitstringEncoding.bitEncode (x, w))[idx]'hidx_len = false := by
            cases hbv : (BitstringEncoding.bitEncode (x, w))[idx]'hidx_len with
            | false => rfl
            | true => exact False.elim (hfalse (hbit_eval.mpr hbv))
          rw [hCell]
          have hstkeq : (trace S x w (domIdx t)).stk S.M.k₀ =
              (BitstringEncoding.bitEncode (x, w)).map S.inA.invFun := by
            rw [htr0]; simp [initCfg, toMicroCfg, initList]
          have hplen : domIdx p < ((trace S x w (domIdx t)).stk S.M.k₀).length := by
            rw [hstkeq, List.length_map, length_bitEncode_pair]; exact hplt
          refine ⟨hplen, ?_⟩
          simp only [hstkeq, List.getElem_reverse, List.getElem_map, List.length_map,
            length_bitEncode_pair]
          exact congrArg S.inA.invFun hb_false
  -- 5. axStep & 6. axAccept
  refine ⟨?_, ?_⟩
  · rw [eval_axStep]
    intro t t' hsucc q hq
    have hcfg_q : ((trace S x w (domIdx t)).l, (trace S x w (domIdx t)).var) = q :=
      (hState q t).mp hq
    have htr' : trace S x w (domIdx t') = microStep S.M (trace S x w (domIdx t)) := by
      rw [← hsucc, trace_succ]
    obtain ⟨hb0, hb1⟩ := concat2_blockVar t t'
    have hsame_stk : ∀ k : S.M.K,
        (trace S x w (domIdx t')).stk k = (trace S x w (domIdx t)).stk k →
        (foStackSame S k (blockVar0 (k := 2) ⟨0, by decide⟩)
          (blockVar0 (k := 2) ⟨1, by decide⟩)).eval
            (extendStruct (stringStruct x) I) (Fin.append Fin.elim0 (concat2 t t')) := by
      intro k hkeq
      rw [eval_foStackSame]
      simp only [append_elim0_blockVar0, hb0, hb1, hTop, hCell, hkeq]
      intro h hh
      exact ⟨hh, fun p _ c hc => hc⟩
    have hpeek_fn : ∀ (k : S.M.K) (f : S.M.σ → Option (S.M.Γ k) → S.M.σ) (next : MicroLabel S.M),
        (trace S x w (domIdx t')).l = next →
        (trace S x w (domIdx t')).var = f q.2 ((trace S x w (domIdx t)).stk k).head? →
        (foPeekState S k f q.2 next (blockVar0 (k := 2) ⟨0, by decide⟩)
          (blockVar0 (k := 2) ⟨1, by decide⟩)).eval
            (extendStruct (stringStruct x) I) (Fin.append Fin.elim0 (concat2 t t')) := by
      intro k f next hl' hv'
      rw [eval_foPeekState]
      simp only [append_elim0_blockVar0, hb0, hb1, hTop, hState, hCell]
      intro h hh
      constructor
      · intro hh0
        have hnil : (trace S x w (domIdx t)).stk k = [] :=
          List.eq_nil_of_length_eq_zero (hh.trans hh0)
        rw [hl', hv', hnil]; rfl
      · intro h' hh' b ⟨hbp, hbeq⟩
        cases hstk : (trace S x w (domIdx t)).stk k with
        | nil => simp [hstk] at hh; omega
        | cons a rest =>
            simp only [hstk, List.length_cons] at hh hbp
            have hidx_eq : domIdx h' = rest.length := by omega
            have ha_eq : a = b.val := by
              simp only [hstk, List.reverse_cons] at hbeq
              rw [List.getElem_append_right (by simp; omega)] at hbeq
              simpa [hidx_eq] using hbeq
            rw [hl', hv', hstk, List.head?_cons, ha_eq]
    rcases q with ⟨ql, qv⟩
    have hl_eq : (trace S x w (domIdx t)).l = ql := congrArg Prod.fst hcfg_q
    have hv_eq : (trace S x w (domIdx t)).var = qv := congrArg Prod.snd hcfg_q
    cases ql with
    | none =>
        have hstep : trace S x w (domIdx t') = trace S x w (domIdx t) := by
          rw [htr']; simp [microStep, hl_eq]
        simp only [foTrans, FOFormula.eval_and, eval_foState, eval_foAllStacksSameExcept,
          append_elim0_blockVar0, hb1]
        exact ⟨(hState _ t').mpr (by rw [hstep, hl_eq, hv_eq]),
          fun k _ => hsame_stk k (by rw [hstep])⟩
    | some s =>
        simp only [foTrans]
        split
        · rename_i k f next hact
          let _ := S.M.kDecidableEq
          have hstep : trace S x w (domIdx t') =
              { l := next, var := qv,
                stk := Function.update ((trace S x w (domIdx t)).stk) k
                  (f qv :: (trace S x w (domIdx t)).stk k) } := by
            rw [htr']; simp [microStep, hl_eq, hv_eq, hact]
          simp only [FOFormula.eval_and, eval_foState, eval_foStackPush,
            eval_foAllStacksSameExcept, append_elim0_blockVar0, hb0, hb1]
          refine ⟨(hState _ t').mpr (by rw [hstep]), ?_, fun k' hk' => ?_⟩
          · intro h hh
            have hhlen : ((trace S x w (domIdx t)).stk k).length = domIdx h := (hTop k t h).mp hh
            have hlt1 : domIdx h + 1 < (x.length + 1) ^ S.d := by
              have := hstkbound (domIdx t) k; omega
            let h' := domOfIdx (I := I) S.d (domIdx h + 1)
            refine ⟨⟨h', (domIdx_domOfIdx S.d _ hlt1).symm, ?_⟩, ?_, fun p hplt b hb => ?_⟩
            · rw [hTop]
              simp only [hstep, Function.update_self, List.length_cons, hhlen, h',
                domIdx_domOfIdx S.d _ hlt1]
            · rw [hCell]
              refine ⟨by simp only [hstep, Function.update_self, List.length_cons, hhlen]; omega, ?_⟩
              simp only [hstep, Function.update_self, List.reverse_cons]
              rw [List.getElem_append_right (by simp [hhlen])]
              simp [hhlen]
            · obtain ⟨hbp, hbeq⟩ := (hCell ⟨k, b⟩ t p).mp hb
              rw [hCell]
              refine ⟨by simp only [hstep, Function.update_self, List.length_cons]; omega, ?_⟩
              simp only [hstep, Function.update_self, List.reverse_cons]
              rw [List.getElem_append_left (by simp [hhlen]; omega)]
              exact hbeq
          · have hne : k' ≠ k := fun heq => hk' (congrArg some heq)
            exact hsame_stk k' (by simp only [hstep, Function.update_of_ne hne])
        · rename_i k f next hact
          have hstep : trace S x w (domIdx t') =
              { l := next, var := f qv ((trace S x w (domIdx t)).stk k).head?,
                stk := (trace S x w (domIdx t)).stk } := by
            rw [htr']; simp [microStep, hl_eq, hv_eq, hact]
          simp only [FOFormula.eval_and, eval_foAllStacksSameExcept]
          exact ⟨hpeek_fn k f next (by rw [hstep]) (by rw [hstep]),
            fun k' _ => hsame_stk k' (by rw [hstep])⟩
        · rename_i k f next hact
          let _ := S.M.kDecidableEq
          have hstep : trace S x w (domIdx t') =
              { l := next, var := f qv ((trace S x w (domIdx t)).stk k).head?,
                stk := Function.update ((trace S x w (domIdx t)).stk) k
                  ((trace S x w (domIdx t)).stk k).tail } := by
            rw [htr']; simp [microStep, hl_eq, hv_eq, hact]
          simp only [FOFormula.eval_and, eval_foStackPop, eval_foAllStacksSameExcept,
            append_elim0_blockVar0, hb0, hb1]
          refine ⟨hpeek_fn k f next (by rw [hstep]) (by rw [hstep]), ?_, fun k' hk' => ?_⟩
          · intro h hh
            have hhlen : ((trace S x w (domIdx t)).stk k).length = domIdx h := (hTop k t h).mp hh
            constructor
            · intro hh0
              have hnil : (trace S x w (domIdx t)).stk k = [] :=
                List.eq_nil_of_length_eq_zero (hhlen.trans hh0)
              rw [hTop]; simp only [hstep, Function.update_self, hnil, List.tail_nil,
                List.length_nil]; exact hh0.symm
            · intro h' hh'
              cases hstk : (trace S x w (domIdx t)).stk k with
              | nil => simp [hstk] at hhlen; omega
              | cons a rest =>
                  simp only [hstk, List.length_cons] at hhlen
                  have hrestlen : rest.length = domIdx h' := by omega
                  refine ⟨?_, fun p hplt b hb => ?_⟩
                  · rw [hTop]; simp only [hstep, Function.update_self, hstk, List.tail_cons]
                    exact hrestlen
                  · obtain ⟨_, hbeq⟩ := (hCell ⟨k, b⟩ t p).mp hb
                    rw [hCell]
                    refine ⟨by simp only [hstep, Function.update_self, hstk, List.tail_cons]; omega, ?_⟩
                    simp only [hstep, Function.update_self, hstk, List.tail_cons]
                    simp only [hstk, List.reverse_cons] at hbeq
                    rw [List.getElem_append_left (by simp [hrestlen]; omega)] at hbeq
                    exact hbeq
          · have hne : k' ≠ k := fun heq => hk' (congrArg some heq)
            exact hsame_stk k' (by simp only [hstep, Function.update_of_ne hne])
        · rename_i f next hact
          have hstep : trace S x w (domIdx t') =
              { l := next, var := f qv, stk := (trace S x w (domIdx t)).stk } := by
            rw [htr']; simp [microStep, hl_eq, hv_eq, hact]
          simp only [FOFormula.eval_and, eval_foState, eval_foAllStacksSameExcept,
            append_elim0_blockVar0, hb1]
          exact ⟨(hState _ t').mpr (by rw [hstep]), fun k _ => hsame_stk k (by rw [hstep])⟩
        · rename_i f nextT nextF hact
          have hstep : trace S x w (domIdx t') =
              { l := if f qv then nextT else nextF, var := qv,
                stk := (trace S x w (domIdx t)).stk } := by
            rw [htr']; simp [microStep, hl_eq, hv_eq, hact]
          simp only [FOFormula.eval_and, eval_foState, eval_foAllStacksSameExcept,
            append_elim0_blockVar0, hb1]
          exact ⟨(hState _ t').mpr (by rw [hstep]), fun k _ => hsame_stk k (by rw [hstep])⟩
        · rename_i f hact
          have hstep : trace S x w (domIdx t') =
              { l := some ⟨f qv, stmtEntry (S.M.m (f qv))⟩, var := qv,
                stk := (trace S x w (domIdx t)).stk } := by
            rw [htr']
            cases hcfg : trace S x w (domIdx t) with
            | mk cl cv cS =>
                rw [hcfg] at hl_eq hv_eq
                dsimp only at hl_eq hv_eq
                subst hl_eq hv_eq
                simp [microStep, hact]
          simp only [FOFormula.eval_and, eval_foState, eval_foAllStacksSameExcept,
            append_elim0_blockVar0, hb1]
          exact ⟨(hState _ t').mpr (by rw [hstep]), fun k _ => hsame_stk k (by rw [hstep])⟩
        · rename_i hact
          have hstep : trace S x w (domIdx t') =
              { l := none, var := qv, stk := (trace S x w (domIdx t)).stk } := by
            rw [htr']; simp [microStep, hl_eq, hv_eq, hact]
          simp only [FOFormula.eval_and, eval_foState, eval_foAllStacksSameExcept,
            append_elim0_blockVar0, hb1]
          exact ⟨(hState _ t').mpr (by rw [hstep]), fun k _ => hsame_stk k (by rw [hstep])⟩
  · rw [eval_axAccept, hCell]
    have hpos : 0 < (x.length + 1) ^ S.d := pow_pos (Nat.succ_pos _) S.d
    have hmaxlt : (x.length + 1) ^ S.d - 1 < (x.length + 1) ^ S.d := by omega
    rw [domIdx_domOfIdx S.d _ hmaxlt, domIdx_domOfIdx S.d 0 hpos, hhalt, hR]
    simp [toMicroCfg, haltList]

/-- Soundness: any second-order interpretation satisfying `tabSentence S` yields a witness `w`
with `w.length ≤ S.p.eval x.length` and `R (x, w) = true`. -/
private lemma tabSentence_sound (S : TabSpec) (R : (List Bool × List Bool) → Bool)
    (x : List Bool) (hx : 1 ≤ x.length)
    (h6 : 6 < (x.length + 1) ^ S.d)
    (hpbound : S.p.eval x.length < (x.length + 1) ^ S.d)
    (hLbound : ∀ w : List Bool, w.length ≤ S.p.eval x.length →
      6 * x.length + 3 * w.length + 1 < (x.length + 1) ^ S.d)
    (hstkbound : ∀ w : List Bool, w.length ≤ S.p.eval x.length →
      ∀ t k, ((trace S x w t).stk k).length + 1 < (x.length + 1) ^ S.d)
    (hhalt : ∀ w : List Bool, w.length ≤ S.p.eval x.length →
      trace S x w ((x.length + 1) ^ S.d - 1) =
        toMicroCfg S.M (haltList S.M [S.outA.invFun (R (x, w))]))
    (I : ∀ i : Fin S.arities.length, (Fin S.arities[i] → (stringStruct x).Dom) → Prop)
    (hsat : (tabSentence S).eval (extendStruct (stringStruct x) I) Fin.elim0) :
    ∃ w : List Bool, w.length ≤ S.p.eval x.length ∧ R (x, w) = true := by
  simp only [tabSentence, FOFormula.eval_and] at hsat
  obtain ⟨hArith, hWit, hUniq, hInit, hStep, hAcc⟩ := hsat
  obtain ⟨hAdd, hMul⟩ := (eval_axArith_iff S x I).mp hArith
  obtain ⟨m, hmle, hmiff⟩ := (eval_axWitness S x hx I hAdd hMul hpbound).mp hWit
  have hUniq' := (eval_axUnique S x I).mp hUniq
  have hStep' := (eval_axStep S x I).mp hStep
  have hAcc' := (eval_axAccept S x I).mp hAcc
  let w : List Bool := List.ofFn fun j : Fin m =>
    @decide (rel1 I S.idxWBit S.arity_wbit (domOfIdx (I := I) S.d j.val))
      (Classical.propDecidable _)
  have hwlen : w.length = m := List.length_ofFn
  have hwle : w.length ≤ S.p.eval x.length := hwlen ▸ hmle
  have hwbit : ∀ j : ℕ, (hj : j < w.length) →
      (rel1 I S.idxWBit S.arity_wbit (domOfIdx (I := I) S.d j) ↔ w[j]'hj = true) := by
    intro j hj
    have hjm : j < m := by omega
    simp only [w, List.getElem_ofFn, decide_eq_true_eq]
  have hL : 6 * x.length + 3 * w.length + 1 < (x.length + 1) ^ S.d := hLbound w hwle
  have hstk : ∀ t k, ((trace S x w t).stk k).length + 1 < (x.length + 1) ^ S.d :=
    hstkbound w hwle
  have hmatches : ∀ (t : ℕ) (ht : t < (x.length + 1) ^ S.d),
      let tu := domOfIdx (I := I) S.d t
      let cfg := trace S x w t
      rel1 I (S.idxState (cfg.l, cfg.var)) (S.arity_state (cfg.l, cfg.var)) tu ∧
      (∀ k : S.M.K,
        rel2 I (S.idxTop k) (S.arity_top k) tu (domOfIdx (I := I) S.d (cfg.stk k).length)) ∧
      (∀ (k : S.M.K) (p : ℕ) (hp : p < (cfg.stk k).length),
        let sym := (cfg.stk k).reverse[p]'(by simpa)
        have hmem : sym ∈ reachSyms S.M S.outA k :=
          iterate_microStep_reachSyms S.M S.outA _ t k sym
            (List.mem_reverse.mp (List.getElem_mem _))
        rel2 I (S.idxCell ⟨k, sym, hmem⟩) (S.arity_cell ⟨k, sym, hmem⟩) tu
          (domOfIdx (I := I) S.d p)) := by
    intro t
    induction t with
    | zero =>
        intro ht0
        let _ := S.M.kDecidableEq
        simp only [axInit, FOFormula.eval_allTuple, FOFormula.eval, eval_foZeroTuple,
          FOFormula.eval_and, eval_foState, FOFormula.eval_conjFin, FOFormula.eval_exTuple,
          eval_foWLen, eval_foTop, eval_foLtTuple, eval_foAddAtom, eval_foSuccTuple,
          eval_foCell, FOFormula.eval_not,
          append_comp_castAdd, append_comp_natAdd, append_comp_natAdd_id] at hInit
        let t0 := domOfIdx (I := I) S.d 0
        have ht0_idx : domIdx t0 = 0 := domIdx_domOfIdx S.d 0 ht0
        obtain ⟨hinit_st, hinit_other, b, ⟨hbm, hbL, hbk0⟩, hinit_cells⟩ := hInit t0 ht0_idx
        have hm_eq : domIdx (b ∘ blockVar (k := 2) ⟨0, by decide⟩) = w.length := by
          rw [hmiff] at hbm; omega
        rw [eval_foInputLen S x I hAdd hMul h6 _ _ _ (by
              rw [append_comp_natAdd, hm_eq]; exact hL),
          append_comp_natAdd, append_comp_natAdd, hm_eq] at hbL
        have hL_eq : b ∘ blockVar (k := 2) ⟨1, by decide⟩ =
            domOfIdx (I := I) S.d (6 * x.length + 3 * w.length + 1) := by
          apply domIdx_injective S.d
          rw [hbL, domIdx_domOfIdx S.d _ hL]
        refine ⟨hinit_st, fun k => ?_, fun k p hp => ?_⟩
        · by_cases hk : k = S.M.k₀
          · subst hk
            have hlen : ((trace S x w 0).stk S.M.k₀).length = 6 * x.length + 3 * w.length + 1 := by
              simp [trace, initCfg, toMicroCfg, initList, length_bitEncode_pair]
            rw [hlen, ← hL_eq]
            exact hbk0
          · have hlen : ((trace S x w 0).stk k).length = 0 := by
              simp [trace, initCfg, toMicroCfg, initList, hk]
            rw [hlen]
            have ho := hinit_other (S.eK k)
            simp only [Equiv.symm_apply_apply, hk, ↓reduceIte, eval_foTop,
              append_comp_natAdd_id] at ho
            exact ho
        · by_cases hk : k = S.M.k₀
          · subst hk
            have hstkeq : (trace S x w 0).stk S.M.k₀ =
                (BitstringEncoding.bitEncode (x, w)).map S.inA.invFun := by
              simp [trace, initCfg, toMicroCfg, initList]
            have hplt_L : p < 6 * x.length + 3 * w.length + 1 := by
              rw [hstkeq, List.length_map, length_bitEncode_pair] at hp; exact hp
            have hplt_pow : p < (x.length + 1) ^ S.d := by omega
            let pu := domOfIdx (I := I) S.d p
            have hpu : domIdx pu = p := domIdx_domOfIdx S.d p hplt_pow
            obtain ⟨b2, ⟨hadd2, hsucc2⟩, himpT, himpF⟩ :=
              hinit_cells pu (by rw [hpu, hbL]; exact hplt_L)
            rw [hAdd] at hadd2
            have hidx_eq : domIdx (b2 ∘ blockVar (k := 2) ⟨0, by decide⟩) =
                6 * x.length + 3 * w.length + 1 - 1 - p := by omega
            have hidx_len : domIdx (b2 ∘ blockVar (k := 2) ⟨0, by decide⟩) <
                (BitstringEncoding.bitEncode (x, w)).length := by
              rw [length_bitEncode_pair]; omega
            have hbit_eval := eval_foInputBitTrue S x I hAdd hMul h6
              (Fin.castAdd (2 * S.d) ∘ Fin.castAdd S.d ∘
                Fin.natAdd (0 + S.d) ∘ blockVar (k := 2) ⟨0, by decide⟩)
              (Fin.natAdd (0 + S.d + 2 * S.d + S.d) ∘ blockVar (k := 2) ⟨0, by decide⟩)
              (Fin.append (Fin.append (Fin.append (Fin.append Fin.elim0 t0) b) pu) b2)
              w
              (by simp only [append_comp_castAdd, append_comp_natAdd, hm_eq])
              hwbit hL
              (by simp only [append_comp_natAdd]; exact hidx_len)
            simp only [append_comp_natAdd] at hbit_eval
            have hsym_eq : ((trace S x w 0).stk S.M.k₀).reverse[p]'(by simpa) =
                S.inA.invFun ((BitstringEncoding.bitEncode (x, w))[
                  domIdx (b2 ∘ blockVar (k := 2) ⟨0, by decide⟩)]'hidx_len) := by
              simp only [hstkeq, List.getElem_reverse, List.getElem_map, List.length_map,
                length_bitEncode_pair]
              congr 1
              have : 6 * x.length + 3 * w.length + 1 - 1 - p =
                  domIdx (b2 ∘ blockVar (k := 2) ⟨0, by decide⟩) := hidx_eq.symm
              simp only [this]
            cases hbv : (BitstringEncoding.bitEncode (x, w))[
                domIdx (b2 ∘ blockVar (k := 2) ⟨0, by decide⟩)]'hidx_len with
            | true =>
                have hres := himpT (hbit_eval.mpr hbv)
                have hsub : (⟨((trace S x w 0).stk S.M.k₀).reverse[p]'(by simpa),
                    iterate_microStep_reachSyms S.M S.outA _ 0 S.M.k₀ _
                      (List.mem_reverse.mp (List.getElem_mem _))⟩ :
                    { a : S.M.Γ S.M.k₀ // a ∈ reachSyms S.M S.outA S.M.k₀ }) =
                    ⟨S.inA.invFun true, mem_reachSyms_of_k₀ S.M S.outA (S.inA.invFun true)⟩ :=
                  Subtype.ext (by dsimp only; rw [hsym_eq, hbv])
                simpa only [hsub] using hres
            | false =>
                have hres := himpF (fun ht => by
                  have := hbit_eval.mp ht; rw [hbv] at this; exact Bool.noConfusion this)
                have hsub : (⟨((trace S x w 0).stk S.M.k₀).reverse[p]'(by simpa),
                    iterate_microStep_reachSyms S.M S.outA _ 0 S.M.k₀ _
                      (List.mem_reverse.mp (List.getElem_mem _))⟩ :
                    { a : S.M.Γ S.M.k₀ // a ∈ reachSyms S.M S.outA S.M.k₀ }) =
                    ⟨S.inA.invFun false, mem_reachSyms_of_k₀ S.M S.outA (S.inA.invFun false)⟩ :=
                  Subtype.ext (by dsimp only; rw [hsym_eq, hbv])
                simpa only [hsub] using hres
          · simp [trace, initCfg, toMicroCfg, initList, hk] at hp
    | succ t ih =>
        intro ht1
        have hpos : 0 < (x.length + 1) ^ S.d := pow_pos (Nat.succ_pos _) S.d
        have ht : t < (x.length + 1) ^ S.d := by omega
        obtain ⟨ih_st, ih_top, ih_cell⟩ := ih ht
        let tu := domOfIdx (I := I) S.d t
        let tu' := domOfIdx (I := I) S.d (t + 1)
        have hsucc : domIdx tu + 1 = domIdx tu' := by
          rw [domIdx_domOfIdx S.d t ht, domIdx_domOfIdx S.d (t + 1) ht1]
        have htr := hStep' tu tu' hsucc ((trace S x w t).l, (trace S x w t).var) ih_st
        obtain ⟨hb0, hb1⟩ := concat2_blockVar tu tu'
        have htr_succ : trace S x w (t + 1) = microStep S.M (trace S x w t) :=
          trace_succ S x w t
        have hsame_from : ∀ k : S.M.K,
            (trace S x w (t + 1)).stk k = (trace S x w t).stk k →
            (foStackSame S k (blockVar0 (k := 2) ⟨0, by decide⟩)
              (blockVar0 (k := 2) ⟨1, by decide⟩)).eval
                (extendStruct (stringStruct x) I) (Fin.append Fin.elim0 (concat2 tu tu')) →
            rel2 I (S.idxTop k) (S.arity_top k) tu'
              (domOfIdx (I := I) S.d ((trace S x w (t + 1)).stk k).length) ∧
            ∀ (p : ℕ) (hp : p < ((trace S x w (t + 1)).stk k).length),
              let sym := ((trace S x w (t + 1)).stk k).reverse[p]'(by simpa)
              have hmem : sym ∈ reachSyms S.M S.outA k :=
                iterate_microStep_reachSyms S.M S.outA _ (t + 1) k sym
                  (List.mem_reverse.mp (List.getElem_mem _))
              rel2 I (S.idxCell ⟨k, sym, hmem⟩) (S.arity_cell ⟨k, sym, hmem⟩) tu'
                (domOfIdx (I := I) S.d p) := by
          intro k hkeq hfs
          rw [eval_foStackSame] at hfs
          simp only [append_elim0_blockVar0, hb0, hb1] at hfs
          have hlenlt : ((trace S x w t).stk k).length < (x.length + 1) ^ S.d := by
            have := hstk t k; omega
          obtain ⟨htop', hcells'⟩ := hfs (domOfIdx (I := I) S.d ((trace S x w t).stk k).length)
            (ih_top k)
          refine ⟨by rw [hkeq]; exact htop', fun p hp => ?_⟩
          have hp_t : p < ((trace S x w t).stk k).length := by rwa [← hkeq]
          have hplt_pow : p < (x.length + 1) ^ S.d := by omega
          let sym_t := ((trace S x w t).stk k).reverse[p]'(by simpa)
          have hmem_t : sym_t ∈ reachSyms S.M S.outA k :=
            iterate_microStep_reachSyms S.M S.outA _ t k sym_t
              (List.mem_reverse.mp (List.getElem_mem _))
          have hc' := hcells' (domOfIdx (I := I) S.d p)
            (by rw [domIdx_domOfIdx S.d p hplt_pow, domIdx_domOfIdx S.d _ hlenlt]; exact hp_t)
            ⟨sym_t, hmem_t⟩ (ih_cell k p hp_t)
          have hsub : (⟨((trace S x w (t + 1)).stk k).reverse[p]'(by simpa),
              iterate_microStep_reachSyms S.M S.outA _ (t + 1) k _
                (List.mem_reverse.mp (List.getElem_mem _))⟩ :
              { a : S.M.Γ k // a ∈ reachSyms S.M S.outA k }) = ⟨sym_t, hmem_t⟩ :=
            Subtype.ext (by simp [sym_t, hkeq])
          simpa only [hsub] using hc'
        have hpeek_from : ∀ (k : S.M.K) (f : S.M.σ → Option (S.M.Γ k) → S.M.σ)
            (next : MicroLabel S.M),
            (foPeekState S k f (trace S x w t).var next
              (blockVar0 (k := 2) ⟨0, by decide⟩)
              (blockVar0 (k := 2) ⟨1, by decide⟩)).eval
                (extendStruct (stringStruct x) I) (Fin.append Fin.elim0 (concat2 tu tu')) →
            rel1 I
              (S.idxState (next, f (trace S x w t).var ((trace S x w t).stk k).head?))
              (S.arity_state (next, f (trace S x w t).var ((trace S x w t).stk k).head?)) tu' := by
          intro k f next hfp
          rw [eval_foPeekState] at hfp
          simp only [append_elim0_blockVar0, hb0, hb1] at hfp
          have hlenlt : ((trace S x w t).stk k).length < (x.length + 1) ^ S.d := by
            have := hstk t k; omega
          obtain ⟨hz, hnz⟩ := hfp (domOfIdx (I := I) S.d ((trace S x w t).stk k).length) (ih_top k)
          cases hstkeq : (trace S x w t).stk k with
          | nil =>
              have hz' := hz (by simp [hstkeq, domIdx_domOfIdx S.d 0 hpos])
              simpa [hstkeq] using hz'
          | cons a rest =>
              have hrlt : rest.length < (x.length + 1) ^ S.d := by
                have := hstk t k; simp [hstkeq] at this; omega
              have hlen_eq : ((trace S x w t).stk k).length = rest.length + 1 := by simp [hstkeq]
              have hpt : rest.length < ((trace S x w t).stk k).length := by omega
              have hcell_top := ih_cell k rest.length hpt
              have ha_eq : ((trace S x w t).stk k).reverse[rest.length]'(by simpa) = a := by
                simp only [hstkeq, List.reverse_cons]
                rw [List.getElem_append_right (by simp)]
                simp
              have hres := hnz (domOfIdx (I := I) S.d rest.length)
                (by rw [domIdx_domOfIdx S.d _ hrlt, domIdx_domOfIdx S.d _ hlenlt, hlen_eq])
                ⟨((trace S x w t).stk k).reverse[rest.length]'(by simpa),
                  iterate_microStep_reachSyms S.M S.outA _ t k _
                    (List.mem_reverse.mp (List.getElem_mem _))⟩
                hcell_top
              have hq_eq :
                  (next, f (trace S x w t).var
                    (some (((trace S x w t).stk k).reverse[rest.length]'(by simpa)))) =
                  (next, f (trace S x w t).var (a :: rest).head?) := by
                rw [ha_eq, List.head?_cons]
              exact (congrArg (fun q => rel1 I (S.idxState q) (S.arity_state q) tu') hq_eq).mp hres
        cases hcl : (trace S x w t).l with
        | none =>
            have hstep : trace S x w (t + 1) = trace S x w t := by
              rw [htr_succ]; simp [microStep, hcl]
            simp only [foTrans, hcl, FOFormula.eval_and, eval_foState,
              eval_foAllStacksSameExcept, append_elim0_blockVar0, hb1] at htr
            obtain ⟨hst', hsame⟩ := htr
            refine ⟨by rw [hstep, hcl]; exact hst',
              fun k => (hsame_from k (by rw [hstep]) (hsame k (by simp))).1,
              fun k p hp => (hsame_from k (by rw [hstep]) (hsame k (by simp))).2 p hp⟩
        | some s =>
            simp only [foTrans, hcl] at htr
            split at htr
            · rename_i k f next hact
              let _ := S.M.kDecidableEq
              simp only [FOFormula.eval_and, eval_foState, eval_foStackPush,
                eval_foAllStacksSameExcept, append_elim0_blockVar0, hb0, hb1] at htr
              obtain ⟨hst', hpush, hsame⟩ := htr
              have hstep : trace S x w (t + 1) =
                  { l := next, var := (trace S x w t).var,
                    stk := Function.update ((trace S x w t).stk) k
                      (f (trace S x w t).var :: (trace S x w t).stk k) } := by
                rw [htr_succ]; simp [microStep, hcl, hact]
              have hlenlt : ((trace S x w t).stk k).length < (x.length + 1) ^ S.d := by
                have := hstk t k; omega
              have hlenlt1 : ((trace S x w t).stk k).length + 1 < (x.length + 1) ^ S.d :=
                hstk t k
              obtain ⟨⟨h', hh', htop'⟩, htopcell', hbotcells'⟩ :=
                hpush (domOfIdx (I := I) S.d ((trace S x w t).stk k).length) (ih_top k)
              have hh'_eq : h' = domOfIdx (I := I) S.d (((trace S x w t).stk k).length + 1) := by
                apply domIdx_injective S.d
                rw [← hh', domIdx_domOfIdx S.d _ hlenlt, domIdx_domOfIdx S.d _ hlenlt1]
              refine ⟨by rw [hstep]; exact hst', fun k' => ?_, fun k' p hp => ?_⟩
              · by_cases hk : k' = k
                · subst k'
                  simp only [hstep, Function.update_self, List.length_cons, ← hh'_eq]
                  exact htop'
                · exact (hsame_from k' (by simp only [hstep, Function.update_of_ne hk])
                    (hsame k' (by simp [hk]))).1
              · by_cases hk : k' = k
                · subst k'
                  have hp_le : p ≤ ((trace S x w t).stk k).length := by
                    simp only [hstep, Function.update_self, List.length_cons] at hp; omega
                  rcases lt_or_eq_of_le hp_le with hplt | rfl
                  · have hplt_pow : p < (x.length + 1) ^ S.d := by omega
                    let sym_t := ((trace S x w t).stk k).reverse[p]'(by simpa)
                    have hmem_t : sym_t ∈ reachSyms S.M S.outA k :=
                      iterate_microStep_reachSyms S.M S.outA _ t k sym_t
                        (List.mem_reverse.mp (List.getElem_mem _))
                    have hc' := hbotcells' (domOfIdx (I := I) S.d p)
                      (by rw [domIdx_domOfIdx S.d p hplt_pow, domIdx_domOfIdx S.d _ hlenlt]; exact hplt)
                      ⟨sym_t, hmem_t⟩ (ih_cell k p hplt)
                    have hsub : (⟨((trace S x w (t + 1)).stk k).reverse[p]'(by simpa),
                        iterate_microStep_reachSyms S.M S.outA _ (t + 1) k _
                          (List.mem_reverse.mp (List.getElem_mem _))⟩ :
                        { a : S.M.Γ k // a ∈ reachSyms S.M S.outA k }) = ⟨sym_t, hmem_t⟩ := by
                      apply Subtype.ext
                      simp only [hstep, Function.update_self, List.reverse_cons, sym_t]
                      rw [List.getElem_append_left (by simp; omega)]
                    simpa only [hsub] using hc'
                  · have hsub : (⟨((trace S x w (t + 1)).stk k).reverse[
                          ((trace S x w t).stk k).length]'(by simpa),
                        iterate_microStep_reachSyms S.M S.outA _ (t + 1) k _
                          (List.mem_reverse.mp (List.getElem_mem _))⟩ :
                        { a : S.M.Γ k // a ∈ reachSyms S.M S.outA k }) =
                        ⟨f (trace S x w t).var,
                          mem_reachSyms_of_push S.M S.outA s k f next hact (trace S x w t).var⟩ := by
                      apply Subtype.ext
                      simp only [hstep, Function.update_self, List.reverse_cons]
                      rw [List.getElem_append_right (by simp)]
                      simp
                    simpa only [hsub] using htopcell'
                · exact (hsame_from k' (by simp only [hstep, Function.update_of_ne hk])
                    (hsame k' (by simp [hk]))).2 p hp
            · rename_i k f next hact
              simp only [FOFormula.eval_and, eval_foAllStacksSameExcept] at htr
              obtain ⟨hfp, hsame⟩ := htr
              have hstep : trace S x w (t + 1) =
                  { l := next, var := f (trace S x w t).var ((trace S x w t).stk k).head?,
                    stk := (trace S x w t).stk } := by
                rw [htr_succ]; simp [microStep, hcl, hact]
              refine ⟨by rw [hstep]; exact hpeek_from k f next hfp,
                fun k' => (hsame_from k' (by rw [hstep]) (hsame k' (by simp))).1,
                fun k' p hp => (hsame_from k' (by rw [hstep]) (hsame k' (by simp))).2 p hp⟩
            · rename_i k f next hact
              let _ := S.M.kDecidableEq
              simp only [FOFormula.eval_and, eval_foStackPop, eval_foAllStacksSameExcept,
                append_elim0_blockVar0, hb0, hb1] at htr
              obtain ⟨hfp, hpop, hsame⟩ := htr
              have hstep : trace S x w (t + 1) =
                  { l := next, var := f (trace S x w t).var ((trace S x w t).stk k).head?,
                    stk := Function.update ((trace S x w t).stk) k
                      ((trace S x w t).stk k).tail } := by
                rw [htr_succ]; simp [microStep, hcl, hact]
              have hlenlt : ((trace S x w t).stk k).length < (x.length + 1) ^ S.d := by
                have := hstk t k; omega
              obtain ⟨hpop0, hpop_succ⟩ :=
                hpop (domOfIdx (I := I) S.d ((trace S x w t).stk k).length) (ih_top k)
              refine ⟨by rw [hstep]; exact hpeek_from k f next hfp,
                fun k' => ?_, fun k' p hp => ?_⟩
              · by_cases hk : k' = k
                · subst k'
                  simp only [hstep, Function.update_self]
                  cases hstkeq : (trace S x w t).stk k with
                  | nil =>
                      have hz := hpop0 (by simp [hstkeq, domIdx_domOfIdx S.d 0 hpos])
                      simpa [hstkeq] using hz
                  | cons a rest =>
                      have hrlt : rest.length < (x.length + 1) ^ S.d := by
                        have := hstk t k; simp [hstkeq] at this; omega
                      have hps := (hpop_succ (domOfIdx (I := I) S.d rest.length)
                        (by rw [domIdx_domOfIdx S.d _ hrlt, domIdx_domOfIdx S.d _ hlenlt,
                              hstkeq, List.length_cons])).1
                      simpa [hstkeq] using hps
                · exact (hsame_from k' (by simp only [hstep, Function.update_of_ne hk])
                    (hsame k' (by simp [hk]))).1
              · by_cases hk : k' = k
                · subst k'
                  cases hstkeq : (trace S x w t).stk k with
                  | nil => simp [hstep, hstkeq] at hp
                  | cons a rest =>
                      have hplt : p < rest.length := by
                        simpa [hstep, hstkeq] using hp
                      have hrlt : rest.length < (x.length + 1) ^ S.d := by
                        have := hstk t k; simp [hstkeq] at this; omega
                      have hplt_pow : p < (x.length + 1) ^ S.d := by omega
                      have hp_t : p < ((trace S x w t).stk k).length := by
                        simp [hstkeq]; omega
                      let sym_t := ((trace S x w t).stk k).reverse[p]'(by simpa)
                      have hmem_t : sym_t ∈ reachSyms S.M S.outA k :=
                        iterate_microStep_reachSyms S.M S.outA _ t k sym_t
                          (List.mem_reverse.mp (List.getElem_mem _))
                      have hcells' := (hpop_succ (domOfIdx (I := I) S.d rest.length)
                        (by rw [domIdx_domOfIdx S.d _ hrlt, domIdx_domOfIdx S.d _ hlenlt,
                              hstkeq, List.length_cons])).2
                      have hc' := hcells' (domOfIdx (I := I) S.d p)
                        (by rw [domIdx_domOfIdx S.d p hplt_pow, domIdx_domOfIdx S.d _ hrlt]; exact hplt)
                        ⟨sym_t, hmem_t⟩ (ih_cell k p hp_t)
                      have hsub : (⟨((trace S x w (t + 1)).stk k).reverse[p]'(by simpa),
                          iterate_microStep_reachSyms S.M S.outA _ (t + 1) k _
                            (List.mem_reverse.mp (List.getElem_mem _))⟩ :
                          { a : S.M.Γ k // a ∈ reachSyms S.M S.outA k }) = ⟨sym_t, hmem_t⟩ := by
                        apply Subtype.ext
                        simp only [hstep, Function.update_self, hstkeq, List.tail_cons, sym_t,
                          List.reverse_cons]
                        rw [List.getElem_append_left (by simp; omega)]
                      simpa only [hsub] using hc'
                · exact (hsame_from k' (by simp only [hstep, Function.update_of_ne hk])
                    (hsame k' (by simp [hk]))).2 p hp
            · rename_i f next hact
              simp only [FOFormula.eval_and, eval_foState, eval_foAllStacksSameExcept,
                append_elim0_blockVar0, hb1] at htr
              obtain ⟨hst', hsame⟩ := htr
              have hstep : trace S x w (t + 1) =
                  { l := next, var := f (trace S x w t).var, stk := (trace S x w t).stk } := by
                rw [htr_succ]; simp [microStep, hcl, hact]
              refine ⟨by rw [hstep]; exact hst',
                fun k => (hsame_from k (by rw [hstep]) (hsame k (by simp))).1,
                fun k p hp => (hsame_from k (by rw [hstep]) (hsame k (by simp))).2 p hp⟩
            · rename_i f nextT nextF hact
              simp only [FOFormula.eval_and, eval_foState, eval_foAllStacksSameExcept,
                append_elim0_blockVar0, hb1] at htr
              obtain ⟨hst', hsame⟩ := htr
              have hstep : trace S x w (t + 1) =
                  { l := if f (trace S x w t).var then nextT else nextF,
                    var := (trace S x w t).var, stk := (trace S x w t).stk } := by
                rw [htr_succ]; simp [microStep, hcl, hact]
              refine ⟨by rw [hstep]; exact hst',
                fun k => (hsame_from k (by rw [hstep]) (hsame k (by simp))).1,
                fun k p hp => (hsame_from k (by rw [hstep]) (hsame k (by simp))).2 p hp⟩
            · rename_i f hact
              simp only [FOFormula.eval_and, eval_foState, eval_foAllStacksSameExcept,
                append_elim0_blockVar0, hb1] at htr
              obtain ⟨hst', hsame⟩ := htr
              have hstep : trace S x w (t + 1) =
                  { l := some ⟨f (trace S x w t).var, stmtEntry (S.M.m (f (trace S x w t).var))⟩,
                    var := (trace S x w t).var, stk := (trace S x w t).stk } := by
                rw [htr_succ]; simp [microStep, hcl, hact]
              refine ⟨by rw [hstep]; exact hst',
                fun k => (hsame_from k (by rw [hstep]) (hsame k (by simp))).1,
                fun k p hp => (hsame_from k (by rw [hstep]) (hsame k (by simp))).2 p hp⟩
            · rename_i hact
              simp only [FOFormula.eval_and, eval_foState, eval_foAllStacksSameExcept,
                append_elim0_blockVar0, hb1] at htr
              obtain ⟨hst', hsame⟩ := htr
              have hstep : trace S x w (t + 1) =
                  { l := none, var := (trace S x w t).var, stk := (trace S x w t).stk } := by
                rw [htr_succ]; simp [microStep, hcl, hact]
              refine ⟨by rw [hstep]; exact hst',
                fun k => (hsame_from k (by rw [hstep]) (hsame k (by simp))).1,
                fun k p hp => (hsame_from k (by rw [hstep]) (hsame k (by simp))).2 p hp⟩
  -- Evaluate at final step T = (n + 1)^d - 1
  have hpos : 0 < (x.length + 1) ^ S.d := pow_pos (Nat.succ_pos _) S.d
  have h1lt : 1 < (x.length + 1) ^ S.d := by omega
  have hmaxlt : (x.length + 1) ^ S.d - 1 < (x.length + 1) ^ S.d := by omega
  obtain ⟨_, htop_end, hcell_end⟩ := hmatches ((x.length + 1) ^ S.d - 1) hmaxlt
  have hhalt_w := hhalt w hwle
  have hstk_end : (trace S x w ((x.length + 1) ^ S.d - 1)).stk S.M.k₁ =
      [S.outA.invFun (R (x, w))] := by
    rw [hhalt_w]; simp [toMicroCfg, haltList]
  have htop_k1 : rel2 I (S.idxTop S.M.k₁) (S.arity_top S.M.k₁)
      (domOfIdx (I := I) S.d ((x.length + 1) ^ S.d - 1)) (domOfIdx (I := I) S.d 1) := by
    simpa [hstk_end] using htop_end S.M.k₁
  have hcell_R : rel2 I
      (S.idxCell ⟨S.M.k₁, S.outA.invFun (R (x, w)), mem_reachSyms_of_out S.M S.outA (R (x, w))⟩)
      (S.arity_cell ⟨S.M.k₁, S.outA.invFun (R (x, w)), mem_reachSyms_of_out S.M S.outA (R (x, w))⟩)
      (domOfIdx (I := I) S.d ((x.length + 1) ^ S.d - 1)) (domOfIdx (I := I) S.d 0) := by
    have h0lt : 0 < ((trace S x w ((x.length + 1) ^ S.d - 1)).stk S.M.k₁).length := by
      rw [hstk_end]; simp
    have hce := hcell_end S.M.k₁ 0 h0lt
    have hsub : (⟨((trace S x w ((x.length + 1) ^ S.d - 1)).stk S.M.k₁).reverse[0]'(by simpa),
        iterate_microStep_reachSyms S.M S.outA _ ((x.length + 1) ^ S.d - 1) S.M.k₁ _
          (List.mem_reverse.mp (List.getElem_mem _))⟩ :
        { a : S.M.Γ S.M.k₁ // a ∈ reachSyms S.M S.outA S.M.k₁ }) =
        ⟨S.outA.invFun (R (x, w)), mem_reachSyms_of_out S.M S.outA (R (x, w))⟩ := by
      apply Subtype.ext; simp [hstk_end]
    simpa only [hsub] using hce
  obtain ⟨c0, _, hc0_uniq⟩ := (hUniq' (domOfIdx (I := I) S.d ((x.length + 1) ^ S.d - 1))).2 S.M.k₁
    |>.2 (domOfIdx (I := I) S.d 1) (domOfIdx (I := I) S.d 0) htop_k1
      (by rw [domIdx_domOfIdx S.d 0 hpos, domIdx_domOfIdx S.d 1 h1lt]; omega)
  have heq1 := hc0_uniq ⟨S.outA.invFun (R (x, w)), mem_reachSyms_of_out S.M S.outA (R (x, w))⟩
    hcell_R
  have heq2 := hc0_uniq ⟨S.outA.invFun true, mem_reachSyms_of_out S.M S.outA true⟩ hAcc'
  have hval : S.outA.invFun (R (x, w)) = S.outA.invFun true :=
    congrArg Subtype.val (heq1.trans heq2.symm)
  exact ⟨w, hwle, S.outA.symm.injective hval⟩

end NPSubsetESO

/-- **Direction 2 of Fagin's Theorem (`NP ⊆ ∃SO`)**:
Every decision problem `L ∈ ComplexityTheory.NP` is definable by an existential second-order
sentence over finite binary-string structures `stringStruct x`. -/
theorem NP_subset_eso : NP ⊆ ESOClass := by
  intro L hL
  rcases hL with ⟨p, R, ⟨H⟩, hspec⟩
  let M : FinTM2 := H.tm
  let inA : M.Γ M.k₀ ≃ Bool := H.inputAlphabet
  let outA : M.Γ M.k₁ ≃ Bool := H.outputAlphabet
  let Pin : Polynomial ℕ := Polynomial.C 6 * Polynomial.X + Polynomial.C 3 * p + 1
  let Q : Polynomial ℕ :=
    p + Pin + Polynomial.C (maxStmtDepth M) * (H.time.comp Pin) + Polynomial.C 12
  obtain ⟨d, hd, hQ⟩ := exists_pow_gt_poly Q
  let _ : Fintype (QState M) := qStateFintype M
  let _ : Fintype M.K := M.kFin
  let _ : Fintype (CellSym M outA) := cellSymFintype M outA
  let S : TabSpec :=
    { M := M
      inA := inA
      outA := outA
      p := p
      d := d
      hd := hd
      nQ := Fintype.card (QState M)
      eQ := Fintype.equivFin (QState M)
      nK := Fintype.card M.K
      eK := Fintype.equivFin M.K
      nC := Fintype.card (CellSym M outA)
      eC := Fintype.equivFin (CellSym M outA) }
  let body : FOFormula (extendSig binStringSig S.arities) 0 :=
    if L [] = true then
      FOFormula.or (foIsEmpty (arities := S.arities)) (tabSentence S)
    else
      FOFormula.and (FOFormula.not (foIsEmpty (arities := S.arities))) (tabSentence S)
  refine ⟨⟨S.arities, body⟩, fun x => ?_⟩
  by_cases hx0 : x = []
  · subst hx0
    cases hLnil : L [] with
    | true =>
        simp only [body, hLnil, ↓reduceIte, ESOSentence.eval, FOFormula.eval_or,
          eval_foIsEmpty, true_or, exists_const]
    | false =>
        simp only [body, hLnil, Bool.false_eq_true, ↓reduceIte, ESOSentence.eval,
          FOFormula.eval_and, FOFormula.eval_not, eval_foIsEmpty, not_true_eq_false, false_and,
          exists_const]
  · have hx : 1 ≤ x.length := by
      cases x with
      | nil => exact absurd rfl hx0
      | cons _ _ => simp
    have hQ_eval : Q.eval x.length < (x.length + 1) ^ S.d := hQ x.length hx
    have hPin_eval : Pin.eval x.length = 6 * x.length + 3 * p.eval x.length + 1 := by
      simp [Pin]
    have hQ_expand : Q.eval x.length =
        p.eval x.length + Pin.eval x.length +
          maxStmtDepth M * H.time.eval (Pin.eval x.length) + 12 := by
      simp [Q, Polynomial.eval_comp]
    have h6 : 6 < (x.length + 1) ^ S.d := by omega
    have hpbound : S.p.eval x.length < (x.length + 1) ^ S.d := by
      change p.eval x.length < (x.length + 1) ^ S.d; omega
    have hLbound : ∀ w : List Bool, w.length ≤ S.p.eval x.length →
        6 * x.length + 3 * w.length + 1 < (x.length + 1) ^ S.d := by
      intro w hw; change w.length ≤ p.eval x.length at hw; omega
    have hmicro_halt : ∀ w : List Bool, w.length ≤ S.p.eval x.length →
        H.time.eval (BitstringEncoding.bitEncode (x, w)).length * maxStmtDepth M ≤
          (x.length + 1) ^ S.d - 1 ∧
        trace S x w (H.time.eval (BitstringEncoding.bitEncode (x, w)).length * maxStmtDepth M) =
          toMicroCfg M (haltList M [outA.invFun (R (x, w))]) := by
      intro w hw
      have hlen_le : (BitstringEncoding.bitEncode (x, w)).length ≤ Pin.eval x.length := by
        rw [length_bitEncode_pair, hPin_eval]; change w.length ≤ p.eval x.length at hw; omega
      have htime_le : H.time.eval (BitstringEncoding.bitEncode (x, w)).length ≤
          H.time.eval (Pin.eval x.length) := poly_eval_mono H.time hlen_le
      have hmul_le : H.time.eval (BitstringEncoding.bitEncode (x, w)).length * maxStmtDepth M ≤
          maxStmtDepth M * H.time.eval (Pin.eval x.length) := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ htime_le
      refine ⟨by omega, ?_⟩
      exact microStep_reaches_halted M (H.outputsFun (x, w)) rfl (le_refl _)
    have hhalt : ∀ w : List Bool, w.length ≤ S.p.eval x.length →
        trace S x w ((x.length + 1) ^ S.d - 1) =
          toMicroCfg S.M (haltList S.M [S.outA.invFun (R (x, w))]) := by
      intro w hw
      obtain ⟨hT, _⟩ := hmicro_halt w hw
      exact microStep_reaches_halted M (H.outputsFun (x, w)) rfl hT
    have hstkbound : ∀ w : List Bool, w.length ≤ S.p.eval x.length →
        ∀ t k, ((trace S x w t).stk k).length + 1 < (x.length + 1) ^ S.d := by
      intro w hw t k
      obtain ⟨_, hreach⟩ := hmicro_halt w hw
      have hhalt_l : (trace S x w (H.time.eval (BitstringEncoding.bitEncode (x, w)).length *
          maxStmtDepth M)).l = none := by
        rw [hreach]; rfl
      have hle := iterate_microStep_halted_stk_length_le M (initCfg S x w) k hhalt_l t
      have hinit_le : ((initCfg S x w).stk k).length ≤ Pin.eval x.length := by
        let _ := M.kDecidableEq
        by_cases hk : k = S.M.k₀
        · subst hk
          have hstkeq : (initCfg S x w).stk S.M.k₀ =
              (BitstringEncoding.bitEncode (x, w)).map S.inA.invFun := by
            simp [initCfg, toMicroCfg, initList]
          rw [hstkeq, List.length_map, length_bitEncode_pair, hPin_eval]
          change w.length ≤ p.eval x.length at hw; omega
        · simp only [initCfg, toMicroCfg, initList, hk, ↓reduceDIte, List.length_nil]
          exact Nat.zero_le _
      have hlen_le : (BitstringEncoding.bitEncode (x, w)).length ≤ Pin.eval x.length := by
        rw [length_bitEncode_pair, hPin_eval]; change w.length ≤ p.eval x.length at hw; omega
      have htime_le : H.time.eval (BitstringEncoding.bitEncode (x, w)).length ≤
          H.time.eval (Pin.eval x.length) := poly_eval_mono H.time hlen_le
      have hmul_le : H.time.eval (BitstringEncoding.bitEncode (x, w)).length * maxStmtDepth M ≤
          maxStmtDepth M * H.time.eval (Pin.eval x.length) := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ htime_le
      change ((trace S x w t).stk k).length ≤ _ at hle
      omega
    have hbody_iff : (ESOSentence.mk S.arities body).eval (stringStruct x) ↔
        ∃ I : ∀ i : Fin S.arities.length, (Fin S.arities[i] → (stringStruct x).Dom) → Prop,
          (tabSentence S).eval (extendStruct (stringStruct x) I) Fin.elim0 := by
      cases hLnil : L [] with
      | true =>
          simp only [body, hLnil, ↓reduceIte, ESOSentence.eval, FOFormula.eval_or,
            eval_foIsEmpty, hx0, false_or]
      | false =>
          simp only [body, hLnil, Bool.false_eq_true, ↓reduceIte, ESOSentence.eval,
            FOFormula.eval_and, FOFormula.eval_not, eval_foIsEmpty, hx0, not_false_eq_true,
            true_and]
    rw [hbody_iff, hspec x]
    constructor
    · rintro ⟨w, hwle, hR⟩
      exact tabSentence_complete S R x hx h6 hpbound w hwle (hLbound w hwle)
        (hstkbound w hwle) (hhalt w hwle) hR
    · rintro ⟨I, hsat⟩
      exact tabSentence_sound S R x hx h6 hpbound hLbound hstkbound hhalt I hsat

/-! ## Section 5: Fagin's Theorem (`NP = ∃SO`) and Dual (`coNP = ∀SO`) -/

/-- **Fagin's Theorem (1974)**:
Over finite binary-string structures, the complexity class `NP` equals the class of decision
problems definable in existential second-order logic (`∃SO`). -/
theorem fagin_theorem : NP = ESOClass :=
  Set.Subset.antisymm NP_subset_eso eso_subset_NP

/-- **Fagin's Theorem for `coNP`**:
Over finite binary-string structures, the complexity class `coNP` equals the class of decision
problems definable in universal second-order logic (`∀SO`). -/
theorem fagin_coNP_theorem : coNP = USOClass := by
  ext L
  simp only [coNP, Set.mem_ofPred_eq, fagin_theorem, ESOClass, USOClass]
  constructor
  · rintro ⟨ψ, hψ⟩
    refine ⟨⟨ψ.arities, ψ.body.not⟩, fun x => ?_⟩
    rw [← ESOSentence.not_eval_iff, ← hψ x]
    simp only [Pi.compl_apply]
    cases L x <;> decide
  · rintro ⟨ψ, hψ⟩
    refine ⟨⟨ψ.arities, ψ.body.not⟩, fun x => ?_⟩
    rw [← USOSentence.not_eval_iff, ← hψ x]
    simp only [Pi.compl_apply]
    cases L x <;> decide

end ComplexityTheory



