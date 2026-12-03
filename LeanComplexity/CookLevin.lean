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
public import LeanComplexity.Complexity
public import LeanComplexity.TM2Subroutine
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concrete Cook–Levin Theorem (`SAT` and `3-SAT` NP-Completeness for `ComplexityTheory.NP`)

This file proves the concrete Cook–Levin theorem for Mathlib/LeanComplexity's `FinTM2`-based
complexity classes `ComplexityTheory.P` and `ComplexityTheory.NP`:

1. **Concrete CNF / 3-CNF formulas and unambiguous bitstring encodings** (`encodeCNF`, `encodeCNF3`,
   `decodeCNF`, `decodeCNF3`, `SATLang`, `SAT3Lang`).
2. **Linear-size Tseitin transformation** (`tseitin3CNF : List CircuitGate → ℕ → CNF3`) with
   completeness, soundness (`circuit_sat_iff_tseitin3CNF_sat`), and linear clause bound, plus
   general `CNF → 3-CNF` clause splitting (`cnfTo3CNF`, `satisfiableCNF_iff_satisfiableCNF3`).
3. **Concrete `FinTM2` polynomial-time NP verifiers** establishing `SAT3Lang ∈ ComplexityTheory.NP`
   and `SATLang ∈ ComplexityTheory.NP`.
4. **Concrete polynomial-time Karp reducibility and Cook–Levin theorem** via an atomic micro-step
   simulation of arbitrary `FinTM2` verifiers, a uniform Horn-clause 3-CNF tableau, and a concrete
   polynomial-time `FinTM2` compiler emitting `encodeCNF3 (tableau3CNF ...)`:
   * `cook_levin_SAT3_complete : IsNPComplete SAT3Lang`
   * `cook_levin_SAT_complete : IsNPComplete SATLang`
   * `P_eq_NP_iff_SAT3_in_P : ComplexityTheory.P = ComplexityTheory.NP ↔ SAT3Lang ∈ ComplexityTheory.P`
   * `P_eq_NP_iff_SAT_in_P : ComplexityTheory.P = ComplexityTheory.NP ↔ SATLang ∈ ComplexityTheory.P`
-/

@[expose] public section

open BitstringEncoding Computability StateTransition Turing

namespace ComplexityTheory.CookLevin

/-! ## Section 1: Concrete CNF, 3-CNF, and Canonical Bitstring Encodings -/

section CNFFormulas

/-- A Boolean literal: variable index `var : ℕ` together with polarity `sign : Bool`
(`true` for positive literal `x_var`, `false` for negated literal `¬x_var`). -/
structure Literal where
  var : ℕ
  sign : Bool
  deriving DecidableEq, Repr

/-- Positive literal `x_v`. -/
def Literal.pos (v : ℕ) : Literal := ⟨v, true⟩

/-- Negative literal `¬x_v`. -/
def Literal.neg (v : ℕ) : Literal := ⟨v, false⟩

/-- A general CNF clause (disjunction of literals). -/
abbrev Clause := List Literal

/-- A general CNF formula (conjunction of clauses). -/
abbrev CNF := List Clause

/-- A 3-CNF clause (disjunction of three literals). -/
structure Clause3 where
  l1 : Literal
  l2 : Literal
  l3 : Literal
  deriving DecidableEq, Repr

/-- A 3-CNF formula (conjunction of 3-clauses). -/
abbrev CNF3 := List Clause3

/-- Unit clause `(l)` padded to a 3-clause. -/
def Clause3.unit (l : Literal) : Clause3 := ⟨l, l, l⟩

/-- Binary clause `(l1 ∨ l2)` padded to a 3-clause. -/
def Clause3.pair (l1 l2 : Literal) : Clause3 := ⟨l1, l2, l2⟩

/-- Evaluate a literal under truth assignment `a : ℕ → Bool`. -/
def evalLiteral (a : ℕ → Bool) (l : Literal) : Bool :=
  a l.var == l.sign

/-- Evaluate a general clause under truth assignment `a`. -/
def evalClause (a : ℕ → Bool) (c : Clause) : Bool :=
  c.any (evalLiteral a)

/-- Evaluate a general CNF formula under truth assignment `a`. -/
def evalCNF (a : ℕ → Bool) (φ : CNF) : Bool :=
  φ.all (evalClause a)

/-- Evaluate a 3-clause under truth assignment `a`. -/
def evalClause3 (a : ℕ → Bool) (c : Clause3) : Bool :=
  evalLiteral a c.l1 || evalLiteral a c.l2 || evalLiteral a c.l3

/-- Evaluate a 3-CNF formula under truth assignment `a`. -/
def evalCNF3 (a : ℕ → Bool) (φ : CNF3) : Bool :=
  φ.all (evalClause3 a)

/-- Satisfiability of a general CNF formula. -/
def SatisfiableCNF (φ : CNF) : Prop :=
  ∃ a : ℕ → Bool, evalCNF a φ = true

/-- Satisfiability of a 3-CNF formula. -/
def SatisfiableCNF3 (φ : CNF3) : Prop :=
  ∃ a : ℕ → Bool, evalCNF3 a φ = true

@[simp] lemma evalLiteral_pos (a : ℕ → Bool) (v : ℕ) :
    evalLiteral a (Literal.pos v) = a v := by
  simp [evalLiteral, Literal.pos]

@[simp] lemma evalLiteral_neg (a : ℕ → Bool) (v : ℕ) :
    evalLiteral a (Literal.neg v) = !(a v) := by
  simp [evalLiteral, Literal.neg]

@[simp] lemma evalClause3_unit (a : ℕ → Bool) (l : Literal) :
    evalClause3 a (Clause3.unit l) = evalLiteral a l := by
  simp [Clause3.unit, evalClause3]

@[simp] lemma evalClause3_pair (a : ℕ → Bool) (l1 l2 : Literal) :
    evalClause3 a (Clause3.pair l1 l2) = (evalLiteral a l1 || evalLiteral a l2) := by
  simp [Clause3.pair, evalClause3]

@[simp] lemma evalCNF_nil (a : ℕ → Bool) : evalCNF a [] = true := rfl

@[simp] lemma evalCNF_cons (a : ℕ → Bool) (c : Clause) (φ : CNF) :
    evalCNF a (c :: φ) = (evalClause a c && evalCNF a φ) := rfl

@[simp] lemma evalCNF_append (a : ℕ → Bool) (φ₁ φ₂ : CNF) :
    evalCNF a (φ₁ ++ φ₂) = (evalCNF a φ₁ && evalCNF a φ₂) := by
  simp [evalCNF, List.all_append]

@[simp] lemma evalCNF3_nil (a : ℕ → Bool) : evalCNF3 a [] = true := rfl

@[simp] lemma evalCNF3_cons (a : ℕ → Bool) (c : Clause3) (φ : CNF3) :
    evalCNF3 a (c :: φ) = (evalClause3 a c && evalCNF3 a φ) := rfl

@[simp] lemma evalCNF3_append (a : ℕ → Bool) (φ₁ φ₂ : CNF3) :
    evalCNF3 a (φ₁ ++ φ₂) = (evalCNF3 a φ₁ && evalCNF3 a φ₂) := by
  simp [evalCNF3, List.all_append]

lemma evalCNF_eq_true_iff (a : ℕ → Bool) (φ : CNF) :
    evalCNF a φ = true ↔ ∀ c ∈ φ, evalClause a c = true := by
  simp [evalCNF]

lemma evalCNF3_eq_true_iff (a : ℕ → Bool) (φ : CNF3) :
    evalCNF3 a φ = true ↔ ∀ c ∈ φ, evalClause3 a c = true := by
  simp [evalCNF3]

/-! ### Unambiguous Bitstring Encodings and Total Decoders -/

/-- Self-delimiting bitstring encoding of a literal: polarity bit followed by unary variable index
`true^var ++ [false]`. -/
def encodeLiteral (l : Literal) : List Bool :=
  l.sign :: List.replicate l.var true ++ [false]

/-- Self-delimiting bitstring encoding of a general clause: each literal is preceded by `true`,
terminated by `false`. -/
def encodeClause : Clause → List Bool
  | [] => [false]
  | l :: ls => true :: encodeLiteral l ++ encodeClause ls

/-- Canonical unambiguous bitstring encoding of a general CNF formula. -/
def encodeCNF (φ : CNF) : List Bool :=
  (φ.map encodeClause).flatten

/-- Self-delimiting bitstring encoding of a 3-clause. -/
def encodeClause3 (c : Clause3) : List Bool :=
  encodeLiteral c.l1 ++ encodeLiteral c.l2 ++ encodeLiteral c.l3

/-- Canonical unambiguous bitstring encoding of a 3-CNF formula. -/
def encodeCNF3 (φ : CNF3) : List Bool :=
  (φ.map encodeClause3).flatten

/-- Parse a unary natural number `true^n ++ [false]` from the front of a bitstring. -/
def parseUnaryNat : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (parseUnaryNat rest).map fun p => (p.1 + 1, p.2)

/-- Parse one literal from the front of a bitstring. -/
def parseLiteral : List Bool → Option (Literal × List Bool)
  | [] => none
  | s :: rest => (parseUnaryNat rest).map fun p => (⟨p.1, s⟩, p.2)

/-- Fuel-bounded parser for one general clause. -/
def parseClauseAux : ℕ → List Bool → Option (Clause × List Bool)
  | _, false :: rest => some ([], rest)
  | 0, _ => none
  | fuel + 1, true :: rest =>
      (parseLiteral rest).bind fun p =>
        (parseClauseAux fuel p.2).map fun q => (p.1 :: q.1, q.2)
  | _ + 1, [] => none

/-- Parse one general clause from the front of a bitstring. -/
def parseClause (bs : List Bool) : Option (Clause × List Bool) :=
  parseClauseAux bs.length bs

/-- Parse one 3-clause from the front of a bitstring. -/
def parseClause3 (bs : List Bool) : Option (Clause3 × List Bool) :=
  (parseLiteral bs).bind fun p1 =>
    (parseLiteral p1.2).bind fun p2 =>
      (parseLiteral p2.2).map fun p3 => (⟨p1.1, p2.1, p3.1⟩, p3.2)

/-- Fuel-bounded decoder for a general CNF formula. -/
def decodeCNFAux : ℕ → List Bool → Option CNF
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, bs =>
      (parseClause bs).bind fun p =>
        (decodeCNFAux fuel p.2).map (p.1 :: ·)

/-- Total decoder for general CNF formulas. -/
def decodeCNF (bs : List Bool) : Option CNF :=
  decodeCNFAux bs.length bs

/-- Fuel-bounded decoder for a 3-CNF formula. -/
def decodeCNF3Aux : ℕ → List Bool → Option CNF3
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, bs =>
      (parseClause3 bs).bind fun p =>
        (decodeCNF3Aux fuel p.2).map (p.1 :: ·)

/-- Total decoder for 3-CNF formulas. -/
def decodeCNF3 (bs : List Bool) : Option CNF3 :=
  decodeCNF3Aux bs.length bs

lemma parseUnaryNat_replicate (n : ℕ) (rest : List Bool) :
    parseUnaryNat (List.replicate n true ++ false :: rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, parseUnaryNat, ih]

lemma parseUnaryNat_length_lt {bs : List Bool} {n : ℕ} {rest : List Bool}
    (h : parseUnaryNat bs = some (n, rest)) : rest.length + n < bs.length := by
  induction bs generalizing n rest with
  | nil => simp [parseUnaryNat] at h
  | cons b bs ih =>
      cases b with
      | false =>
          simp only [parseUnaryNat, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp
      | true =>
          simp only [parseUnaryNat, Option.map_eq_some_iff] at h
          rcases h with ⟨⟨m, r⟩, hm, hEq⟩
          injection hEq with h1 h2
          subst h1 h2
          have := ih hm
          simp only [List.length_cons]
          omega

lemma parseLiteral_encodeLiteral (l : Literal) (rest : List Bool) :
    parseLiteral (encodeLiteral l ++ rest) = some (l, rest) := by
  unfold encodeLiteral parseLiteral
  have h1 : (l.sign :: List.replicate l.var true ++ [false]) ++ rest =
      l.sign :: (List.replicate l.var true ++ false :: rest) := by
    simp [List.append_assoc]
  rw [h1]
  simp [parseUnaryNat_replicate]

lemma parseLiteral_length_lt {bs : List Bool} {l : Literal} {rest : List Bool}
    (h : parseLiteral bs = some (l, rest)) : rest.length + l.var + 1 < bs.length := by
  cases bs with
  | nil => simp [parseLiteral] at h
  | cons s bs' =>
      simp only [parseLiteral, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨v, r⟩, hv, hEq⟩
      injection hEq with h1 h2
      subst h1 h2
      have hlt := parseUnaryNat_length_lt hv
      simp only [List.length_cons]
      omega

lemma length_encodeLiteral (l : Literal) : (encodeLiteral l).length = l.var + 2 := by
  simp [encodeLiteral]

lemma length_encodeClause_pos (c : Clause) : 0 < (encodeClause c).length := by
  cases c <;> simp [encodeClause]

lemma parseClauseAux_encodeClause (c : Clause) (rest : List Bool) (fuel : ℕ)
    (hfuel : c.length ≤ fuel) :
    parseClauseAux fuel (encodeClause c ++ rest) = some (c, rest) := by
  induction c generalizing fuel with
  | nil =>
      cases fuel <;> rfl
  | cons l ls ih =>
      cases fuel with
      | zero => simp at hfuel
      | succ fuel =>
          have h1 : encodeClause (l :: ls) ++ rest =
              true :: (encodeLiteral l ++ (encodeClause ls ++ rest)) := by
            simp [encodeClause, List.append_assoc]
          rw [h1]
          simp only [parseClauseAux, parseLiteral_encodeLiteral, Option.bind_some]
          rw [ih fuel (by simpa using hfuel)]
          rfl

lemma length_le_length_encodeClause (c : Clause) : c.length ≤ (encodeClause c).length := by
  induction c with
  | nil => simp [encodeClause]
  | cons l ls ih =>
      simp only [encodeClause, List.cons_append, List.length_cons, List.length_append,
        length_encodeLiteral]
      omega

lemma parseClause_encodeClause (c : Clause) (rest : List Bool) :
    parseClause (encodeClause c ++ rest) = some (c, rest) := by
  unfold parseClause
  apply parseClauseAux_encodeClause
  have := length_le_length_encodeClause c
  rw [List.length_append]
  omega

lemma parseClause3_encodeClause3 (c : Clause3) (rest : List Bool) :
    parseClause3 (encodeClause3 c ++ rest) = some (c, rest) := by
  unfold encodeClause3 parseClause3
  have h1 : (encodeLiteral c.l1 ++ encodeLiteral c.l2 ++ encodeLiteral c.l3) ++ rest =
      encodeLiteral c.l1 ++ (encodeLiteral c.l2 ++ (encodeLiteral c.l3 ++ rest)) := by
    simp [List.append_assoc]
  rw [h1, parseLiteral_encodeLiteral, Option.bind_some, parseLiteral_encodeLiteral,
    Option.bind_some, parseLiteral_encodeLiteral]
  rfl

lemma length_le_length_encodeCNF (φ : CNF) : φ.length ≤ (encodeCNF φ).length := by
  induction φ with
  | nil => simp [encodeCNF]
  | cons c φ ih =>
      have hpos := length_encodeClause_pos c
      simp only [encodeCNF, List.map_cons, List.flatten_cons, List.length_append,
        List.length_cons] at ih ⊢
      omega

lemma length_encodeClause3 (c : Clause3) :
    (encodeClause3 c).length = c.l1.var + c.l2.var + c.l3.var + 6 := by
  simp only [encodeClause3, List.length_append, length_encodeLiteral]
  omega

lemma length_le_length_encodeCNF3 (φ : CNF3) : φ.length ≤ (encodeCNF3 φ).length := by
  induction φ with
  | nil => simp [encodeCNF3]
  | cons c φ ih =>
      have hpos : 0 < (encodeClause3 c).length := by rw [length_encodeClause3]; omega
      simp only [encodeCNF3, List.map_cons, List.flatten_cons, List.length_append,
        List.length_cons] at ih ⊢
      omega

private lemma decodeCNFAux_encodeCNF (φ : CNF) (fuel : ℕ) (hfuel : φ.length ≤ fuel) :
    decodeCNFAux fuel (encodeCNF φ) = some φ := by
  induction φ generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons c φ ih =>
      cases fuel with
      | zero => simp at hfuel
      | succ fuel =>
          have hne : encodeCNF (c :: φ) ≠ [] := by
            intro heq
            have := length_encodeClause_pos c
            have h2 : (encodeCNF (c :: φ)).length = (encodeClause c).length + (encodeCNF φ).length := by
              simp [encodeCNF]
            rw [heq] at h2
            simp at h2
            omega
          cases hbs : encodeCNF (c :: φ) with
          | nil => exact absurd hbs hne
          | cons b bs =>
              simp only [decodeCNFAux, ← hbs]
              have hcat : encodeCNF (c :: φ) = encodeClause c ++ encodeCNF φ := by
                simp [encodeCNF]
              rw [hcat, parseClause_encodeClause, Option.bind_some]
              rw [ih fuel (by simpa using hfuel)]
              rfl

/-- Decoding `encodeCNF φ` recovers `φ` exactly. -/
theorem decodeCNF_encodeCNF (φ : CNF) : decodeCNF (encodeCNF φ) = some φ :=
  decodeCNFAux_encodeCNF φ _ (length_le_length_encodeCNF φ)

/-- `encodeCNF` is injective. -/
theorem encodeCNF_injective : Function.Injective encodeCNF := by
  intro φ₁ φ₂ h
  have h1 := congrArg decodeCNF h
  rw [decodeCNF_encodeCNF, decodeCNF_encodeCNF] at h1
  exact Option.some.inj h1

private lemma decodeCNF3Aux_encodeCNF3 (φ : CNF3) (fuel : ℕ) (hfuel : φ.length ≤ fuel) :
    decodeCNF3Aux fuel (encodeCNF3 φ) = some φ := by
  induction φ generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons c φ ih =>
      cases fuel with
      | zero => simp at hfuel
      | succ fuel =>
          have hne : encodeCNF3 (c :: φ) ≠ [] := by
            intro heq
            have hpos : 0 < (encodeClause3 c).length := by rw [length_encodeClause3]; omega
            have h2 : (encodeCNF3 (c :: φ)).length = (encodeClause3 c).length + (encodeCNF3 φ).length := by
              simp [encodeCNF3]
            rw [heq] at h2
            simp at h2
            omega
          cases hbs : encodeCNF3 (c :: φ) with
          | nil => exact absurd hbs hne
          | cons b bs =>
              simp only [decodeCNF3Aux, ← hbs]
              have hcat : encodeCNF3 (c :: φ) = encodeClause3 c ++ encodeCNF3 φ := by
                simp [encodeCNF3]
              rw [hcat, parseClause3_encodeClause3, Option.bind_some]
              rw [ih fuel (by simpa using hfuel)]
              rfl

/-- Decoding `encodeCNF3 φ` recovers `φ` exactly. -/
theorem decodeCNF3_encodeCNF3 (φ : CNF3) : decodeCNF3 (encodeCNF3 φ) = some φ :=
  decodeCNF3Aux_encodeCNF3 φ _ (length_le_length_encodeCNF3 φ)

/-- `encodeCNF3` is injective. -/
theorem encodeCNF3_injective : Function.Injective encodeCNF3 := by
  intro φ₁ φ₂ h
  have h1 := congrArg decodeCNF3 h
  rw [decodeCNF3_encodeCNF3, decodeCNF3_encodeCNF3] at h1
  exact Option.some.inj h1

lemma parseClauseAux_var_lt {fuel : ℕ} {bs : List Bool} {c : Clause} {rest : List Bool}
    (h : parseClauseAux fuel bs = some (c, rest)) :
    rest.length < bs.length ∧ ∀ l ∈ c, l.var < bs.length := by
  induction fuel generalizing bs c rest with
  | zero =>
      cases bs with
      | nil => simp [parseClauseAux] at h
      | cons b bs' =>
          cases b with
          | false =>
              simp only [parseClauseAux, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              simp
          | true => simp [parseClauseAux] at h
  | succ fuel ih =>
      cases bs with
      | nil => simp [parseClauseAux] at h
      | cons b bs' =>
          cases b with
          | false =>
              simp only [parseClauseAux, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              simp
          | true =>
              simp only [parseClauseAux, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
              rcases h with ⟨⟨l, r1⟩, hl, ⟨⟨ls, r2⟩, hls, hEq⟩⟩
              dsimp only at hls hEq
              injection hEq with hc hr
              subst hc hr
              have hlt1 := parseLiteral_length_lt hl
              have ⟨hlt2, hvars⟩ := ih hls
              refine ⟨by simp only [List.length_cons]; omega, ?_⟩
              intro l' hl'
              simp only [List.mem_cons] at hl'
              rcases hl' with rfl | hmem
              · simp only [List.length_cons]; omega
              · have := hvars l' hmem
                simp only [List.length_cons]; omega

lemma parseClause3_var_lt {bs : List Bool} {c : Clause3} {rest : List Bool}
    (h : parseClause3 bs = some (c, rest)) :
    rest.length < bs.length ∧ c.l1.var < bs.length ∧ c.l2.var < bs.length ∧ c.l3.var < bs.length := by
  unfold parseClause3 at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  rcases h with ⟨⟨l1, r1⟩, h1, ⟨l2, r2⟩, h2, ⟨l3, r3⟩, h3, hEq⟩
  dsimp only at h2 h3 hEq
  injection hEq with hc hr
  subst hc hr
  have hl1 := parseLiteral_length_lt h1
  have hl2 := parseLiteral_length_lt h2
  have hl3 := parseLiteral_length_lt h3
  dsimp only
  refine ⟨by omega, by omega, by omega, by omega⟩

lemma decodeCNFAux_var_lt {fuel : ℕ} {bs : List Bool} {φ : CNF}
    (h : decodeCNFAux fuel bs = some φ) :
    ∀ c ∈ φ, ∀ l ∈ c, l.var < bs.length := by
  induction fuel generalizing bs φ with
  | zero =>
      cases bs with
      | nil =>
          simp only [decodeCNFAux, Option.some.injEq] at h
          subst h
          simp
      | cons _ _ => simp [decodeCNFAux] at h
  | succ fuel ih =>
      cases bs with
      | nil =>
          simp only [decodeCNFAux, Option.some.injEq] at h
          subst h
          simp
      | cons b bs' =>
          simp only [decodeCNFAux, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
          rcases h with ⟨⟨c, r⟩, hc, ⟨φ', hφ', hEq⟩⟩
          subst hEq
          have ⟨hr, hvars⟩ := parseClauseAux_var_lt hc
          have hvars' := ih hφ'
          intro c' hc' l hl
          simp only [List.mem_cons] at hc'
          rcases hc' with rfl | hmem
          · exact hvars l hl
          · exact lt_trans (hvars' c' hmem l hl) hr

lemma decodeCNF_var_lt {bs : List Bool} {φ : CNF} (h : decodeCNF bs = some φ) :
    ∀ c ∈ φ, ∀ l ∈ c, l.var < bs.length :=
  decodeCNFAux_var_lt h

lemma decodeCNF3Aux_var_lt {fuel : ℕ} {bs : List Bool} {φ : CNF3}
    (h : decodeCNF3Aux fuel bs = some φ) :
    ∀ c ∈ φ, c.l1.var < bs.length ∧ c.l2.var < bs.length ∧ c.l3.var < bs.length := by
  induction fuel generalizing bs φ with
  | zero =>
      cases bs with
      | nil =>
          simp only [decodeCNF3Aux, Option.some.injEq] at h
          subst h
          simp
      | cons _ _ => simp [decodeCNF3Aux] at h
  | succ fuel ih =>
      cases bs with
      | nil =>
          simp only [decodeCNF3Aux, Option.some.injEq] at h
          subst h
          simp
      | cons b bs' =>
          simp only [decodeCNF3Aux, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
          rcases h with ⟨⟨c, r⟩, hc, ⟨φ', hφ', hEq⟩⟩
          subst hEq
          have ⟨hr, hv1, hv2, hv3⟩ := parseClause3_var_lt hc
          have hvars' := ih hφ'
          intro c' hc'
          simp only [List.mem_cons] at hc'
          rcases hc' with rfl | hmem
          · exact ⟨hv1, hv2, hv3⟩
          · have ⟨a1, a2, a3⟩ := hvars' c' hmem
            exact ⟨lt_trans a1 hr, lt_trans a2 hr, lt_trans a3 hr⟩

lemma decodeCNF3_var_lt {bs : List Bool} {φ : CNF3} (h : decodeCNF3 bs = some φ) :
    ∀ c ∈ φ, c.l1.var < bs.length ∧ c.l2.var < bs.length ∧ c.l3.var < bs.length :=
  decodeCNF3Aux_var_lt h

lemma parseClauseAux_fuel_eq {fuel₁ fuel₂ : ℕ} {bs : List Bool}
    (h₁ : bs.length ≤ fuel₁) (h₂ : bs.length ≤ fuel₂) :
    parseClauseAux fuel₁ bs = parseClauseAux fuel₂ bs := by
  induction hn : bs.length using Nat.strong_induction_on generalizing bs fuel₁ fuel₂ with
  | h n ih =>
      cases bs with
      | nil =>
          cases fuel₁ <;> cases fuel₂ <;> rfl
      | cons b bs' =>
          cases b with
          | false =>
              cases fuel₁ <;> cases fuel₂ <;> rfl
          | true =>
              cases fuel₁ with
              | zero => simp at h₁
              | succ f₁ =>
                  cases fuel₂ with
                  | zero => simp at h₂
                  | succ f₂ =>
                      simp only [parseClauseAux]
                      cases hl : parseLiteral bs' with
                      | none => rfl
                      | some p =>
                          have hlt := parseLiteral_length_lt hl
                          have hlt_n : p.2.length < n := by
                            simp only [List.length_cons] at hn; omega
                          have hle1 : p.2.length ≤ f₁ := by
                            simp only [List.length_cons] at h₁; omega
                          have hle2 : p.2.length ≤ f₂ := by
                            simp only [List.length_cons] at h₂; omega
                          simp only [Option.bind_some]
                          rw [ih p.2.length hlt_n hle1 hle2 rfl]

lemma decodeCNFAux_fuel_eq {fuel₁ fuel₂ : ℕ} {bs : List Bool}
    (h₁ : bs.length ≤ fuel₁) (h₂ : bs.length ≤ fuel₂) :
    decodeCNFAux fuel₁ bs = decodeCNFAux fuel₂ bs := by
  induction hn : bs.length using Nat.strong_induction_on generalizing bs fuel₁ fuel₂ with
  | h n ih =>
      cases bs with
      | nil => cases fuel₁ <;> cases fuel₂ <;> rfl
      | cons b bs' =>
          cases fuel₁ with
          | zero => simp at h₁
          | succ f₁ =>
              cases fuel₂ with
              | zero => simp at h₂
              | succ f₂ =>
                  simp only [decodeCNFAux]
                  cases hp : parseClause (b :: bs') with
                  | none => rfl
                  | some p =>
                      have hlt := (parseClauseAux_var_lt hp).1
                      have hlt_n : p.2.length < n := by
                        simp only [List.length_cons] at hn hlt; omega
                      have hle1 : p.2.length ≤ f₁ := by
                        simp only [List.length_cons] at h₁ hlt; omega
                      have hle2 : p.2.length ≤ f₂ := by
                        simp only [List.length_cons] at h₂ hlt; omega
                      simp only [Option.bind_some]
                      rw [ih p.2.length hlt_n hle1 hle2 rfl]

lemma decodeCNF3Aux_fuel_eq {fuel₁ fuel₂ : ℕ} {bs : List Bool}
    (h₁ : bs.length ≤ fuel₁) (h₂ : bs.length ≤ fuel₂) :
    decodeCNF3Aux fuel₁ bs = decodeCNF3Aux fuel₂ bs := by
  induction hn : bs.length using Nat.strong_induction_on generalizing bs fuel₁ fuel₂ with
  | h n ih =>
      cases bs with
      | nil => cases fuel₁ <;> cases fuel₂ <;> rfl
      | cons b bs' =>
          cases fuel₁ with
          | zero => simp at h₁
          | succ f₁ =>
              cases fuel₂ with
              | zero => simp at h₂
              | succ f₂ =>
                  simp only [decodeCNF3Aux]
                  cases hp : parseClause3 (b :: bs') with
                  | none => rfl
                  | some p =>
                      have hlt := (parseClause3_var_lt hp).1
                      have hlt_n : p.2.length < n := by
                        simp only [List.length_cons] at hn hlt; omega
                      have hle1 : p.2.length ≤ f₁ := by
                        simp only [List.length_cons] at h₁ hlt; omega
                      have hle2 : p.2.length ≤ f₂ := by
                        simp only [List.length_cons] at h₂ hlt; omega
                      simp only [Option.bind_some]
                      rw [ih p.2.length hlt_n hle1 hle2 rfl]

lemma parseClause_cons_true (bs : List Bool) :
    parseClause (true :: bs) =
      (parseLiteral bs).bind fun p =>
        (parseClause p.2).map fun q => (p.1 :: q.1, q.2) := by
  unfold parseClause
  simp only [List.length_cons, parseClauseAux]
  cases hl : parseLiteral bs with
  | none => rfl
  | some p =>
      have hlt := parseLiteral_length_lt hl
      simp only [Option.bind_some]
      rw [parseClauseAux_fuel_eq (fuel₁ := bs.length) (fuel₂ := p.2.length) (by omega) le_rfl]

lemma decodeCNF_cons (b : Bool) (bs : List Bool) :
    decodeCNF (b :: bs) =
      (parseClause (b :: bs)).bind fun p =>
        (decodeCNF p.2).map (p.1 :: ·) := by
  unfold decodeCNF
  simp only [List.length_cons, decodeCNFAux]
  cases hp : parseClause (b :: bs) with
  | none => rfl
  | some p =>
      have hlt := (parseClauseAux_var_lt hp).1
      simp only [List.length_cons] at hlt
      simp only [Option.bind_some]
      rw [decodeCNFAux_fuel_eq (fuel₁ := bs.length) (fuel₂ := p.2.length) (by omega) le_rfl]

lemma decodeCNF3_cons (b : Bool) (bs : List Bool) :
    decodeCNF3 (b :: bs) =
      (parseClause3 (b :: bs)).bind fun p =>
        (decodeCNF3 p.2).map (p.1 :: ·) := by
  unfold decodeCNF3
  simp only [List.length_cons, decodeCNF3Aux]
  cases hp : parseClause3 (b :: bs) with
  | none => rfl
  | some p =>
      have hlt := (parseClause3_var_lt hp).1
      simp only [List.length_cons] at hlt
      simp only [Option.bind_some]
      rw [decodeCNF3Aux_fuel_eq (fuel₁ := bs.length) (fuel₂ := p.2.length) (by omega) le_rfl]

/-- The decision problem `SAT` over canonical bitstring encodings of CNF formulas. -/
noncomputable def SATLang : DecisionProblem := fun bs =>
  match decodeCNF bs with
  | some φ => by classical exact decide (SatisfiableCNF φ)
  | none => false

/-- The decision problem `3-SAT` over canonical bitstring encodings of 3-CNF formulas. -/
noncomputable def SAT3Lang : DecisionProblem := fun bs =>
  match decodeCNF3 bs with
  | some φ => by classical exact decide (SatisfiableCNF3 φ)
  | none => false

lemma SATLang_eq_true_iff (bs : List Bool) :
    SATLang bs = true ↔ ∃ φ : CNF, decodeCNF bs = some φ ∧ SatisfiableCNF φ := by
  unfold SATLang
  cases h : decodeCNF bs with
  | none => simp
  | some φ =>
      classical
      simp

lemma SATLang_encodeCNF_iff (φ : CNF) :
    SATLang (encodeCNF φ) = true ↔ SatisfiableCNF φ := by
  rw [SATLang_eq_true_iff]
  simp [decodeCNF_encodeCNF]

lemma SAT3Lang_eq_true_iff (bs : List Bool) :
    SAT3Lang bs = true ↔ ∃ φ : CNF3, decodeCNF3 bs = some φ ∧ SatisfiableCNF3 φ := by
  unfold SAT3Lang
  cases h : decodeCNF3 bs with
  | none => simp
  | some φ =>
      classical
      simp

lemma SAT3Lang_encodeCNF3_iff (φ : CNF3) :
    SAT3Lang (encodeCNF3 φ) = true ↔ SatisfiableCNF3 φ := by
  rw [SAT3Lang_eq_true_iff]
  simp [decodeCNF3_encodeCNF3]

end CNFFormulas

/-! ## Section 2: Linear-Size Tseitin Transformation and CNF-to-3-CNF Splitting -/

section TseitinAndSplitting

/-- Evaluate a straight-line Boolean circuit at its final output wire (`false` if empty). -/
def circuitEval {n : ℕ} (inp : Fin n → Bool) (C : List CircuitGate) : Bool :=
  circuitEvalAt inp C (C.length - 1)

private lemma circuitValuesAux_length {n : ℕ} (inp : Fin n → Bool) (acc : List Bool)
    (C : List CircuitGate) :
    (circuitValuesAux inp acc C).length = acc.length + C.length := by
  induction C generalizing acc with
  | nil => simp [circuitValuesAux]
  | cons g gs ih =>
      simp only [circuitValuesAux, ih, List.length_append, List.length_cons, List.length_nil]
      omega

private lemma circuitValues_length {n : ℕ} (inp : Fin n → Bool) (C : List CircuitGate) :
    (circuitValues inp C).length = C.length := by
  simpa [circuitValues] using circuitValuesAux_length inp [] C

private lemma getD_append_left_local {α} (l₁ l₂ : List α) (i : ℕ) (d : α) (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  induction l₁ generalizing i with
  | nil => simp at hi
  | cons a l ih =>
      cases i with
      | zero => rfl
      | succ i =>
          simp only [List.cons_append, List.getD_cons_succ, List.length_cons] at hi ⊢
          exact ih i (Nat.lt_of_succ_lt_succ hi)

private lemma getD_append_last_local {α} (l : List α) (a d : α) :
    (l ++ [a]).getD l.length d = a := by
  induction l with
  | nil => rfl
  | cons _ _ _ => simp

private lemma circuitValuesAux_getD_prefix {n : ℕ} (inp : Fin n → Bool) (acc : List Bool)
    (C : List CircuitGate) (i : ℕ) (hi : i < acc.length) :
    (circuitValuesAux inp acc C).getD i false = acc.getD i false := by
  induction C generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      rw [circuitValuesAux, ih]
      · exact getD_append_left_local acc [circuitEvalOne inp acc g] i false hi
      · rw [List.length_append]; omega

private lemma circuitValuesAux_append {n : ℕ} (inp : Fin n → Bool) (acc : List Bool)
    (C₁ C₂ : List CircuitGate) :
    circuitValuesAux inp acc (C₁ ++ C₂) =
      circuitValuesAux inp (circuitValuesAux inp acc C₁) C₂ := by
  induction C₁ generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.cons_append, circuitValuesAux]
      exact ih _

private lemma circuitEvalAt_append {n : ℕ} (inp : Fin n → Bool) (C₁ C₂ : List CircuitGate)
    (i : ℕ) (hi : i < C₁.length) :
    circuitEvalAt inp (C₁ ++ C₂) i = circuitEvalAt inp C₁ i := by
  simp only [circuitEvalAt, circuitValues, circuitValuesAux_append]
  have hlen : (circuitValuesAux inp [] C₁).length = C₁.length := circuitValues_length inp C₁
  exact circuitValuesAux_getD_prefix inp _ C₂ i (by omega)

private lemma circuitValuesAux_snoc {n : ℕ} (inp : Fin n → Bool) (acc : List Bool)
    (C : List CircuitGate) (g : CircuitGate) :
    circuitValuesAux inp acc (C ++ [g]) =
      circuitValuesAux inp acc C ++ [circuitEvalOne inp (circuitValuesAux inp acc C) g] := by
  induction C generalizing acc with
  | nil => rfl
  | cons g' gs ih =>
      simp only [List.cons_append, circuitValuesAux]
      exact ih _

private lemma circuitEvalAt_last {n : ℕ} (inp : Fin n → Bool) (C : List CircuitGate)
    (g : CircuitGate) :
    circuitEvalAt inp (C ++ [g]) C.length = circuitEvalOne inp (circuitValues inp C) g := by
  have hlen : (circuitValues inp C).length = C.length := circuitValues_length inp C
  simp only [circuitEvalAt, circuitValues, circuitValuesAux_snoc]
  rw [← hlen]
  exact getD_append_last_local _ _ false

/-- 3-CNF clauses encoding the equivalence `wire (n + i) ↔ gate i` for a single `CircuitGate`. -/
def tseitinGate (n i : ℕ) : CircuitGate → CNF3
  | .const true => [Clause3.unit (.pos (n + i))]
  | .const false => [Clause3.unit (.neg (n + i))]
  | .input j =>
      if j < n then
        [Clause3.pair (.neg (n + i)) (.pos j), Clause3.pair (.pos (n + i)) (.neg j)]
      else
        [Clause3.unit (.neg (n + i))]
  | .not a =>
      if a < i then
        [Clause3.pair (.neg (n + i)) (.neg (n + a)), Clause3.pair (.pos (n + i)) (.pos (n + a))]
      else
        [Clause3.unit (.pos (n + i))]
  | .and a b =>
      if a < i ∧ b < i then
        [Clause3.pair (.neg (n + i)) (.pos (n + a)),
         Clause3.pair (.neg (n + i)) (.pos (n + b)),
         ⟨.pos (n + i), .neg (n + a), .neg (n + b)⟩]
      else
        [Clause3.unit (.neg (n + i))]
  | .or a b =>
      if a < i ∧ b < i then
        [Clause3.pair (.pos (n + i)) (.neg (n + a)),
         Clause3.pair (.pos (n + i)) (.neg (n + b)),
         ⟨.neg (n + i), .pos (n + a), .pos (n + b)⟩]
      else if a < i then
        [Clause3.pair (.neg (n + i)) (.pos (n + a)), Clause3.pair (.pos (n + i)) (.neg (n + a))]
      else if b < i then
        [Clause3.pair (.neg (n + i)) (.pos (n + b)), Clause3.pair (.pos (n + i)) (.neg (n + b))]
      else
        [Clause3.unit (.neg (n + i))]

/-- Helper accumulating Tseitin clauses over gates starting at wire index `i`. -/
def tseitinGatesAux (n : ℕ) : ℕ → List CircuitGate → CNF3
  | _, [] => []
  | i, g :: gs => tseitinGate n i g ++ tseitinGatesAux n (i + 1) gs

/-- Linear-size Tseitin 3-CNF transformation of a straight-line Boolean circuit `C` on `n` inputs.
Variables `0 .. n-1` correspond to inputs and variables `n + i` correspond to gate `i`. -/
def tseitin3CNF (C : List CircuitGate) (n : ℕ) : CNF3 :=
  match C with
  | [] => [Clause3.unit (.pos 0), Clause3.unit (.neg 0)]
  | _ :: _ => tseitinGatesAux n 0 C ++ [Clause3.unit (.pos (n + (C.length - 1)))]

lemma tseitinGate_length_le (n i : ℕ) (g : CircuitGate) : (tseitinGate n i g).length ≤ 3 := by
  cases g with
  | const b => cases b <;> simp [tseitinGate]
  | input j => simp only [tseitinGate]; split_ifs <;> simp
  | not a => simp only [tseitinGate]; split_ifs <;> simp
  | and a b => simp only [tseitinGate]; split_ifs <;> simp
  | or a b => simp only [tseitinGate]; split_ifs <;> simp

lemma tseitinGatesAux_length_le (n i : ℕ) (C : List CircuitGate) :
    (tseitinGatesAux n i C).length ≤ 3 * C.length := by
  induction C generalizing i with
  | nil => simp [tseitinGatesAux]
  | cons g gs ih =>
      simp only [tseitinGatesAux, List.length_append, List.length_cons]
      have h1 := tseitinGate_length_le n i g
      have h2 := ih (i + 1)
      omega

/-- Linear size bound: `|tseitin3CNF C n| ≤ 3 * |C| + 2`. -/
theorem tseitin3CNF_length_le (C : List CircuitGate) (n : ℕ) :
    (tseitin3CNF C n).length ≤ 3 * C.length + 2 := by
  cases C with
  | nil => simp [tseitin3CNF]
  | cons g gs =>
      simp only [tseitin3CNF, List.length_append, List.length_cons, List.length_nil]
      have h := tseitinGatesAux_length_le n 0 (g :: gs)
      simp only [List.length_cons] at h
      omega

private lemma tseitinGatesAux_append (n i : ℕ) (C₁ C₂ : List CircuitGate) :
    tseitinGatesAux n i (C₁ ++ C₂) =
      tseitinGatesAux n i C₁ ++ tseitinGatesAux n (i + C₁.length) C₂ := by
  induction C₁ generalizing i with
  | nil => simp [tseitinGatesAux]
  | cons g gs ih =>
      simp only [List.cons_append, tseitinGatesAux, List.length_cons, List.append_assoc]
      rw [ih (i + 1), show i + 1 + gs.length = i + (gs.length + 1) by omega]

private lemma eval_tseitinGate_iff {n : ℕ} (a : ℕ → Bool) (inp : Fin n → Bool)
    (acc : List Bool) (g : CircuitGate)
    (hinp : ∀ j : Fin n, a j.val = inp j)
    (hacc : ∀ k < acc.length, a (n + k) = acc.getD k false) :
    evalCNF3 a (tseitinGate n acc.length g) = true ↔
      a (n + acc.length) = circuitEvalOne inp acc g := by
  cases g with
  | const b =>
      cases b <;> simp [tseitinGate, circuitEvalOne]
  | input j =>
      simp only [tseitinGate, circuitEvalOne]
      by_cases hj : j < n
      · rw [if_pos hj, dif_pos hj]
        simp only [evalCNF3_cons, evalCNF3_nil, evalClause3_pair, evalLiteral_neg,
          evalLiteral_pos, Bool.and_true, hinp ⟨j, hj⟩]
        cases a (n + acc.length) <;> cases inp ⟨j, hj⟩ <;> decide
      · rw [if_neg hj, dif_neg hj]
        simp
  | not u =>
      simp only [tseitinGate, circuitEvalOne]
      by_cases hu : u < acc.length
      · rw [if_pos hu]
        simp only [evalCNF3_cons, evalCNF3_nil, evalClause3_pair, evalLiteral_neg,
          evalLiteral_pos, Bool.and_true, hacc u hu]
        cases a (n + acc.length) <;> cases acc.getD u false <;> decide
      · rw [if_neg hu]
        have hget : acc.getD u false = false := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hu)]
        rw [hget]
        simp
  | and u v =>
      simp only [tseitinGate, circuitEvalOne]
      by_cases huv : u < acc.length ∧ v < acc.length
      · rw [if_pos huv]
        simp only [evalCNF3_cons, evalCNF3_nil, evalClause3, Clause3.pair, evalLiteral_neg,
          evalLiteral_pos, Bool.and_true, hacc u huv.1, hacc v huv.2]
        cases a (n + acc.length) <;> cases acc.getD u false <;> cases acc.getD v false <;> decide
      · rw [if_neg huv]
        have hfalse : (acc.getD u false && acc.getD v false) = false := by
          by_cases hu : u < acc.length
          · have hv : ¬(v < acc.length) := fun h => huv ⟨hu, h⟩
            have hget : acc.getD v false = false := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hv)]
            rw [hget, Bool.and_false]
          · have hget : acc.getD u false = false := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hu)]
            rw [hget, Bool.false_and]
        rw [hfalse]
        simp
  | or u v =>
      simp only [tseitinGate, circuitEvalOne]
      by_cases hu : u < acc.length
      · by_cases hv : v < acc.length
        · rw [if_pos ⟨hu, hv⟩]
          simp only [evalCNF3_cons, evalCNF3_nil, evalClause3, Clause3.pair, evalLiteral_neg,
            evalLiteral_pos, Bool.and_true, hacc u hu, hacc v hv]
          cases a (n + acc.length) <;> cases acc.getD u false <;> cases acc.getD v false <;> decide
        · rw [if_neg (fun h => hv h.2), if_pos hu]
          have hget : acc.getD v false = false := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hv)]
          rw [hget]
          simp only [evalCNF3_cons, evalCNF3_nil, evalClause3_pair, evalLiteral_neg,
            evalLiteral_pos, Bool.and_true, Bool.or_false, hacc u hu]
          cases a (n + acc.length) <;> cases acc.getD u false <;> decide
      · by_cases hv : v < acc.length
        · rw [if_neg (fun h => hu h.1), if_neg hu, if_pos hv]
          have hget : acc.getD u false = false := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hu)]
          rw [hget]
          simp only [evalCNF3_cons, evalCNF3_nil, evalClause3_pair, evalLiteral_neg,
            evalLiteral_pos, Bool.and_true, Bool.false_or, hacc v hv]
          cases a (n + acc.length) <;> cases acc.getD v false <;> decide
        · rw [if_neg (fun h => hu h.1), if_neg hu, if_neg hv]
          have hgu : acc.getD u false = false := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hu)]
          have hgv : acc.getD v false = false := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hv)]
          rw [hgu, hgv]
          simp

private lemma eval_tseitinGatesAux_iff {n : ℕ} (a : ℕ → Bool) (inp : Fin n → Bool)
    (C : List CircuitGate) (hinp : ∀ j : Fin n, a j.val = inp j) :
    evalCNF3 a (tseitinGatesAux n 0 C) = true ↔
      ∀ k < C.length, a (n + k) = circuitEvalAt inp C k := by
  induction C using List.reverseRecOn with
  | nil => simp [tseitinGatesAux]
  | append_singleton C g ih =>
      rw [tseitinGatesAux_append, Nat.zero_add, evalCNF3_append, Bool.and_eq_true]
      simp only [tseitinGatesAux, List.append_nil]
      constructor
      · rintro ⟨h1, h2⟩
        have hpref := ih.mp h1
        have hacc : ∀ k < (circuitValues inp C).length,
            a (n + k) = (circuitValues inp C).getD k false := by
          intro k hk
          rw [circuitValues_length] at hk
          exact hpref k hk
        have hlast := (eval_tseitinGate_iff a inp (circuitValues inp C) g hinp hacc).mp
          (by simpa [circuitValues_length] using h2)
        rw [circuitValues_length] at hlast
        intro k hk
        simp only [List.length_append, List.length_singleton] at hk
        by_cases hlt : k < C.length
        · rw [circuitEvalAt_append inp C [g] k hlt]
          exact hpref k hlt
        · have hkEq : k = C.length := by omega
          subst hkEq
          rw [circuitEvalAt_last]
          exact hlast
      · intro hall
        have hpref : ∀ k < C.length, a (n + k) = circuitEvalAt inp C k := by
          intro k hk
          rw [← circuitEvalAt_append inp C [g] k hk]
          exact hall k (by simp; omega)
        refine ⟨ih.mpr hpref, ?_⟩
        have hacc : ∀ k < (circuitValues inp C).length,
            a (n + k) = (circuitValues inp C).getD k false := by
          intro k hk
          rw [circuitValues_length] at hk
          exact hpref k hk
        rw [← circuitValues_length inp C]
        rw [eval_tseitinGate_iff a inp (circuitValues inp C) g hinp hacc]
        rw [circuitValues_length, ← circuitEvalAt_last]
        exact hall C.length (by simp)

/-- **Completeness and Soundness of the Tseitin Transformation:**
A straight-line Boolean circuit `C` on `n` inputs is satisfiable if and only if
its linear-size Tseitin 3-CNF formula `tseitin3CNF C n` is satisfiable. -/
theorem circuit_sat_iff_tseitin3CNF_sat (C : List CircuitGate) (n : ℕ) :
    (∃ inp : Fin n → Bool, circuitEval inp C = true) ↔ SatisfiableCNF3 (tseitin3CNF C n) := by
  cases C with
  | nil =>
      constructor
      · rintro ⟨inp, h⟩
        simp [circuitEval, circuitEvalAt, circuitValues, circuitValuesAux] at h
      · rintro ⟨a, h⟩
        simp only [tseitin3CNF, evalCNF3_cons, evalCNF3_nil, evalClause3_unit,
          evalLiteral_pos, evalLiteral_neg, Bool.and_true] at h
        cases a 0 <;> simp at h
  | cons g gs =>
      constructor
      · rintro ⟨inp, hsat⟩
        let a : ℕ → Bool := fun v =>
          if h : v < n then inp ⟨v, h⟩
          else circuitEvalAt inp (g :: gs) (v - n)
        refine ⟨a, ?_⟩
        have hinp : ∀ j : Fin n, a j.val = inp j := fun j => by
          simp [a, j.isLt]
        have hwires : ∀ k < (g :: gs).length, a (n + k) = circuitEvalAt inp (g :: gs) k :=
          fun k _ => by simp [a]
        simp only [tseitin3CNF, evalCNF3_append, Bool.and_eq_true]
        refine ⟨(eval_tseitinGatesAux_iff a inp (g :: gs) hinp).mpr hwires, ?_⟩
        simp only [evalCNF3_cons, evalCNF3_nil, evalClause3_unit, evalLiteral_pos, Bool.and_true]
        rw [hwires ((g :: gs).length - 1) (by simp)]
        exact hsat
      · rintro ⟨a, hsat⟩
        simp only [tseitin3CNF, evalCNF3_append, Bool.and_eq_true, evalCNF3_cons, evalCNF3_nil,
          evalClause3_unit, evalLiteral_pos, Bool.and_true] at hsat
        let inp : Fin n → Bool := fun j => a j.val
        have hinp : ∀ j : Fin n, a j.val = inp j := fun _ => rfl
        have hwires := (eval_tseitinGatesAux_iff a inp (g :: gs) hinp).mp hsat.1
        refine ⟨inp, ?_⟩
        unfold circuitEval
        rw [← hwires ((g :: gs).length - 1) (by simp)]
        exact hsat.2

/-! ### General `CNF → 3-CNF` Clause-Splitting Reduction -/

/-- Strict upper bound on all variable indices appearing in a clause. -/
def clauseMaxVar : Clause → ℕ
  | [] => 0
  | l :: ls => max (l.var + 1) (clauseMaxVar ls)

/-- Strict upper bound on all variable indices appearing in a CNF formula. -/
def cnfMaxVar : CNF → ℕ
  | [] => 0
  | c :: cs => max (clauseMaxVar c) (cnfMaxVar cs)

lemma clauseMaxVar_gt {c : Clause} {l : Literal} (h : l ∈ c) : l.var < clauseMaxVar c := by
  induction c with
  | nil => simp at h
  | cons l' ls ih =>
      simp only [List.mem_cons] at h
      simp only [clauseMaxVar]
      rcases h with rfl | hmem
      · omega
      · have := ih hmem; omega

lemma cnfMaxVar_gt {φ : CNF} {c : Clause} {l : Literal} (hc : c ∈ φ) (hl : l ∈ c) :
    l.var < cnfMaxVar φ := by
  induction φ with
  | nil => simp at hc
  | cons c' cs ih =>
      simp only [List.mem_cons] at hc
      simp only [cnfMaxVar]
      rcases hc with rfl | hmem
      · have := clauseMaxVar_gt hl; omega
      · have := ih hmem; omega

/-- Split one general clause into equisatisfiable 3-clauses using fresh variables starting at `next`,
returning `(clauses, nextFresh)`. -/
def splitClause : ℕ → Clause → CNF3 × ℕ
  | next, [] => ([Clause3.unit (.pos next), Clause3.unit (.neg next)], next + 1)
  | next, [l1] => ([Clause3.unit l1], next)
  | next, [l1, l2] => ([Clause3.pair l1 l2], next)
  | next, [l1, l2, l3] => ([⟨l1, l2, l3⟩], next)
  | next, l1 :: l2 :: l3 :: l4 :: rest =>
      let recRes := splitClause (next + 1) (.neg next :: l3 :: l4 :: rest)
      (⟨l1, l2, .pos next⟩ :: recRes.1, recRes.2)
termination_by _ c => c.length

/-- Split a general CNF formula into a 3-CNF formula using fresh variables starting at `next`. -/
def cnfTo3CNFAux : ℕ → CNF → CNF3 × ℕ
  | next, [] => ([], next)
  | next, c :: cs =>
      let r1 := splitClause next c
      let r2 := cnfTo3CNFAux r1.2 cs
      (r1.1 ++ r2.1, r2.2)

/-- General `CNF → 3-CNF` clause-splitting reduction. -/
def cnfTo3CNF (φ : CNF) : CNF3 :=
  (cnfTo3CNFAux (cnfMaxVar φ) φ).1

private lemma splitClause_next_le (next : ℕ) (c : Clause) :
    next ≤ (splitClause next c).2 := by
  match c with
  | [] => simp [splitClause]
  | [_] | [_, _] | [_, _, _] => simp [splitClause]
  | l1 :: l2 :: l3 :: l4 :: rest =>
      unfold splitClause
      have ih := splitClause_next_le (next + 1) (.neg next :: l3 :: l4 :: rest)
      dsimp only
      omega
termination_by c.length

private lemma splitClause_vars_lt (next : ℕ) (c : Clause) (hvars : ∀ l ∈ c, l.var < next) :
    ∀ cl ∈ (splitClause next c).1,
      cl.l1.var < (splitClause next c).2 ∧
      cl.l2.var < (splitClause next c).2 ∧
      cl.l3.var < (splitClause next c).2 := by
  match c with
  | [] =>
      intro cl hcl
      simp only [splitClause, List.mem_cons, List.not_mem_nil, or_false] at hcl ⊢
      rcases hcl with rfl | rfl <;> simp [Clause3.unit, Literal.pos, Literal.neg]
  | [l1] =>
      intro cl hcl
      simp only [splitClause, List.mem_cons, List.not_mem_nil, or_false] at hcl ⊢
      subst hcl
      have h1 := hvars l1 (by simp)
      exact ⟨h1, h1, h1⟩
  | [l1, l2] =>
      intro cl hcl
      simp only [splitClause, List.mem_cons, List.not_mem_nil, or_false] at hcl ⊢
      subst hcl
      have h1 := hvars l1 (by simp)
      have h2 := hvars l2 (by simp)
      exact ⟨h1, h2, h2⟩
  | [l1, l2, l3] =>
      intro cl hcl
      simp only [splitClause, List.mem_cons, List.not_mem_nil, or_false] at hcl ⊢
      subst hcl
      exact ⟨hvars l1 (by simp), hvars l2 (by simp), hvars l3 (by simp)⟩
  | l1 :: l2 :: l3 :: l4 :: rest =>
      intro cl hcl
      unfold splitClause at hcl ⊢
      dsimp only at hcl ⊢
      have hle := splitClause_next_le (next + 1) (.neg next :: l3 :: l4 :: rest)
      simp only [List.mem_cons] at hcl
      rcases hcl with rfl | hmem
      · have h1 := hvars l1 (by simp)
        have h2 := hvars l2 (by simp)
        exact ⟨by dsimp only; omega, by dsimp only; omega, by simp [Literal.pos]; omega⟩
      · have hvars' : ∀ l ∈ (.neg next :: l3 :: l4 :: rest), l.var < next + 1 := by
          intro l hl
          simp only [List.mem_cons] at hl
          rcases hl with rfl | hl
          · simp [Literal.neg]
          · have := hvars l (by simp [hl]); omega
        exact splitClause_vars_lt (next + 1) (.neg next :: l3 :: l4 :: rest) hvars' cl hmem
termination_by c.length

private lemma evalCNF3_agree {a b : ℕ → Bool} {φ : CNF3} {bound : ℕ}
    (hvars : ∀ cl ∈ φ, cl.l1.var < bound ∧ cl.l2.var < bound ∧ cl.l3.var < bound)
    (hagree : ∀ v < bound, a v = b v) :
    evalCNF3 a φ = evalCNF3 b φ := by
  induction φ with
  | nil => rfl
  | cons cl φ ih =>
      simp only [evalCNF3_cons]
      have ⟨h1, h2, h3⟩ := hvars cl (by simp)
      have hcl : evalClause3 a cl = evalClause3 b cl := by
        simp only [evalClause3, evalLiteral, hagree cl.l1.var h1, hagree cl.l2.var h2,
          hagree cl.l3.var h3]
      rw [hcl, ih (fun cl' h => hvars cl' (by simp [h]))]

private lemma splitClause_complete (next : ℕ) (c : Clause) (hvars : ∀ l ∈ c, l.var < next)
    (a : ℕ → Bool) (hsat : evalClause a c = true) :
    ∃ a' : ℕ → Bool, (∀ v < next, a' v = a v) ∧ evalCNF3 a' (splitClause next c).1 = true := by
  match c with
  | [] => simp [evalClause] at hsat
  | [l1] =>
      refine ⟨a, fun _ _ => rfl, ?_⟩
      simpa [splitClause, evalClause] using hsat
  | [l1, l2] =>
      refine ⟨a, fun _ _ => rfl, ?_⟩
      simpa [splitClause, evalClause] using hsat
  | [l1, l2, l3] =>
      refine ⟨a, fun _ _ => rfl, ?_⟩
      simpa [splitClause, evalClause, evalClause3, Bool.or_assoc] using hsat
  | l1 :: l2 :: l3 :: l4 :: rest =>
      let zVal : Bool := !(evalLiteral a l1 || evalLiteral a l2)
      let a1 : ℕ → Bool := fun v => if v = next then zVal else a v
      have hvars' : ∀ l ∈ (.neg next :: l3 :: l4 :: rest), l.var < next + 1 := by
        intro l hl
        simp only [List.mem_cons] at hl
        rcases hl with rfl | hl
        · simp [Literal.neg]
        · have := hvars l (by simp [hl]); omega
      have hsat1 : evalClause a1 (.neg next :: l3 :: l4 :: rest) = true := by
        change (evalLiteral a1 (.neg next) || (l3 :: l4 :: rest).any (evalLiteral a1)) = true
        rw [Bool.or_eq_true, evalLiteral_neg]
        by_cases h12 : (evalLiteral a l1 || evalLiteral a l2) = true
        · left
          simp [a1, zVal, h12]
        · right
          have h12f : evalLiteral a l1 = false ∧ evalLiteral a l2 = false := by
            cases h1 : evalLiteral a l1 <;> cases h2 : evalLiteral a l2 <;> simp_all
          have hsat' : (evalLiteral a l1 || (evalLiteral a l2 || (l3 :: l4 :: rest).any (evalLiteral a))) = true := hsat
          rw [h12f.1, h12f.2, Bool.false_or, Bool.false_or] at hsat'
          rw [List.any_eq_true] at hsat' ⊢
          rcases hsat' with ⟨l, hl, hlt_true⟩
          refine ⟨l, hl, ?_⟩
          have hlt : l.var < next := hvars l (by simp [hl])
          simpa [evalLiteral, a1, Nat.ne_of_lt hlt] using hlt_true
      obtain ⟨a', hagree1, hrec⟩ :=
        splitClause_complete (next + 1) (.neg next :: l3 :: l4 :: rest) hvars' a1 hsat1
      refine ⟨a', ?_, ?_⟩
      · intro v hv
        rw [hagree1 v (by omega)]
        simp [a1, Nat.ne_of_lt hv]
      · unfold splitClause
        simp only [evalCNF3_cons, Bool.and_eq_true]
        refine ⟨?_, hrec⟩
        have hl1 : evalLiteral a' l1 = evalLiteral a l1 := by
          have hlt := hvars l1 (by simp)
          simp only [evalLiteral, hagree1 l1.var (by omega), a1, if_neg (Nat.ne_of_lt hlt)]
        have hl2 : evalLiteral a' l2 = evalLiteral a l2 := by
          have hlt := hvars l2 (by simp)
          simp only [evalLiteral, hagree1 l2.var (by omega), a1, if_neg (Nat.ne_of_lt hlt)]
        have hz : a' next = zVal := by
          rw [hagree1 next (by omega)]
          simp [a1]
        simp only [evalClause3, evalLiteral_pos, hl1, hl2, hz, zVal]
        cases evalLiteral a l1 <;> cases evalLiteral a l2 <;> decide
termination_by c.length

private lemma splitClause_sound (next : ℕ) (c : Clause) (a : ℕ → Bool)
    (hsat : evalCNF3 a (splitClause next c).1 = true) :
    evalClause a c = true := by
  match c with
  | [] =>
      simp only [splitClause, evalCNF3_cons, evalCNF3_nil, evalClause3_unit,
        evalLiteral_pos, evalLiteral_neg, Bool.and_true] at hsat
      cases a next <;> simp at hsat
  | [l1] =>
      simpa [splitClause, evalClause] using hsat
  | [l1, l2] =>
      simpa [splitClause, evalClause] using hsat
  | [l1, l2, l3] =>
      simpa [splitClause, evalClause, evalClause3, Bool.or_assoc] using hsat
  | l1 :: l2 :: l3 :: l4 :: rest =>
      unfold splitClause at hsat
      simp only [evalCNF3_cons, Bool.and_eq_true] at hsat
      have hih := splitClause_sound (next + 1) (.neg next :: l3 :: l4 :: rest) a hsat.2
      unfold evalClause at hih ⊢
      rw [List.any_cons, evalLiteral_neg] at hih
      rw [List.any_cons, List.any_cons]
      have hfirst := hsat.1
      simp only [evalClause3, evalLiteral_pos] at hfirst
      cases hzn : a next with
      | false =>
          simp only [hzn, Bool.or_false] at hfirst
          rw [← Bool.or_assoc, hfirst, Bool.true_or]
      | true =>
          simp only [hzn, Bool.not_true, Bool.false_or] at hih
          rw [hih, Bool.or_true, Bool.or_true]
termination_by c.length

private lemma cnfTo3CNFAux_complete (next : ℕ) (φ : CNF)
    (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.var < next) (a : ℕ → Bool) (hsat : evalCNF a φ = true) :
    ∃ a' : ℕ → Bool, (∀ v < next, a' v = a v) ∧ evalCNF3 a' (cnfTo3CNFAux next φ).1 = true := by
  induction φ generalizing next a with
  | nil => exact ⟨a, fun _ _ => rfl, rfl⟩
  | cons c cs ih =>
      simp only [evalCNF_cons, Bool.and_eq_true] at hsat
      have hvc : ∀ l ∈ c, l.var < next := hvars c (by simp)
      obtain ⟨a1, hag1, hsat1⟩ := splitClause_complete next c hvc a hsat.1
      have hle := splitClause_next_le next c
      have hvcs : ∀ c' ∈ cs, ∀ l ∈ c', l.var < (splitClause next c).2 := by
        intro c' hc' l hl
        have := hvars c' (by simp [hc']) l hl
        omega
      have hsat_cs : evalCNF a1 cs = true := by
        rw [evalCNF_eq_true_iff] at hsat ⊢
        intro c' hc'
        have horig := hsat.2 c' hc'
        unfold evalClause at horig ⊢
        rw [List.any_eq_true] at horig ⊢
        rcases horig with ⟨l, hl, hlt_true⟩
        refine ⟨l, hl, ?_⟩
        have hlt := hvars c' (by simp [hc']) l hl
        simpa [evalLiteral, hag1 l.var hlt] using hlt_true
      obtain ⟨a2, hag2, hsat2⟩ := ih (splitClause next c).2 hvcs a1 hsat_cs
      refine ⟨a2, ?_, ?_⟩
      · intro v hv
        rw [hag2 v (by omega), hag1 v hv]
      · simp only [cnfTo3CNFAux, evalCNF3_append, Bool.and_eq_true]
        refine ⟨?_, hsat2⟩
        rw [evalCNF3_agree (splitClause_vars_lt next c hvc) hag2]
        exact hsat1

private lemma cnfTo3CNFAux_sound (next : ℕ) (φ : CNF) (a : ℕ → Bool)
    (hsat : evalCNF3 a (cnfTo3CNFAux next φ).1 = true) :
    evalCNF a φ = true := by
  induction φ generalizing next with
  | nil => rfl
  | cons c cs ih =>
      simp only [cnfTo3CNFAux, evalCNF3_append, Bool.and_eq_true] at hsat
      simp only [evalCNF_cons, Bool.and_eq_true]
      exact ⟨splitClause_sound next c a hsat.1, ih _ hsat.2⟩

/-- **Equisatisfiability of General `CNF → 3-CNF` Clause Splitting:**
A general CNF formula `φ` is satisfiable if and only if `cnfTo3CNF φ` is satisfiable. -/
theorem satisfiableCNF_iff_satisfiableCNF3 (φ : CNF) :
    SatisfiableCNF φ ↔ SatisfiableCNF3 (cnfTo3CNF φ) := by
  constructor
  · rintro ⟨a, hsat⟩
    obtain ⟨a', _, h3⟩ := cnfTo3CNFAux_complete (cnfMaxVar φ) φ
      (fun c hc l hl => cnfMaxVar_gt hc hl) a hsat
    exact ⟨a', h3⟩
  · rintro ⟨a, hsat⟩
    exact ⟨a, cnfTo3CNFAux_sound (cnfMaxVar φ) φ a hsat⟩

end TseitinAndSplitting

/-! ## Section 3: Concrete Polynomial-Time Karp Reducibility and Transcoders -/

section KarpAndTranscoders

/-- Concrete polynomial-time Karp (many-one) reducibility between decision problems over raw
bitstrings (`TM2ComputableInPolyTime id id f`). -/
def PolyTimeKarpReduces (L₁ L₂ : DecisionProblem) : Prop :=
  ∃ f : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime id id f) ∧ ∀ x, L₁ x ↔ L₂ (f x)

/-- Concrete NP-completeness for `ComplexityTheory.NP` under polynomial-time Karp reductions. -/
def IsNPComplete (L : DecisionProblem) : Prop :=
  L ∈ NP ∧ ∀ L' ∈ NP, PolyTimeKarpReduces L' L

/-- Reflexivity of polynomial-time Karp reducibility. -/
theorem PolyTimeKarpReduces.refl (L : DecisionProblem) : PolyTimeKarpReduces L L :=
  ⟨id, ⟨Turing.idComputableInPolyTime id⟩, fun _ => Iff.rfl⟩

/-- Transitivity of polynomial-time Karp reducibility via `TM2ComputableInPolyTime.comp`. -/
theorem PolyTimeKarpReduces.trans {L₁ L₂ L₃ : DecisionProblem}
    (h₁₂ : PolyTimeKarpReduces L₁ L₂) (h₂₃ : PolyTimeKarpReduces L₂ L₃) :
    PolyTimeKarpReduces L₁ L₃ := by
  rcases h₁₂ with ⟨f, ⟨hf⟩, hred₁⟩
  rcases h₂₃ with ⟨g, ⟨hg⟩, hred₂⟩
  exact ⟨g ∘ f, hf.comp hg, fun x => (hred₁ x).trans (hred₂ (f x))⟩

private def evalsToInTime_trans {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m n : ℕ}
    (h1 : EvalsToInTime f a (some b) m) (h2 : EvalsToInTime f b c n) :
    EvalsToInTime f a c (m + n) :=
  evalsToInTime_mono (h1.trans _ _ _ _ _ _ h2) (by omega)

/-- Delimited raw pair encoding `List Bool × List Bool → List (Option Bool)`. -/
def encPairRaw (p : List Bool × List Bool) : List (Option Bool) :=
  p.1.map some ++ [none] ++ p.2.map some

private lemma bitEncode_listBool_cons_eq (b : Bool) (l : List Bool) :
    bitEncode (b :: l) = true :: b :: false :: bitEncode l := rfl

private lemma length_bitEncode_listBool_eq (l : List Bool) :
    (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
      rw [bitEncode_listBool_cons_eq]
      simp only [List.length_cons, ih]
      omega

private lemma delimit_bitEncode_cons_eq (b : Bool) (l : List Bool) :
    delimit (bitEncode (b :: l)) =
      true :: true :: true :: b :: true :: false :: delimit (bitEncode l) := rfl

private lemma length_bitEncode_pair_eq (q w : List Bool) :
    (bitEncode (q, w)).length = 6 * q.length + 3 * w.length + 1 := by
  change (delimit (bitEncode q) ++ bitEncode w).length = _
  rw [List.length_append, length_delimit, length_bitEncode_listBool_eq,
    length_bitEncode_listBool_eq]
  omega

/-- Polynomial-time `FinTM2` stripping `BitstringEncoding` on `List Bool`:
`bitEncode l ↦ l`. -/
private noncomputable def decodeListBoolTM :
    TM2ComputableInPolyTime (bitEncode : List Bool → List Bool) id id := by
  let tm : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 2
      Γ := fun _ => Bool
      Λ := Fin 2
      main := 0
      σ := Option Bool
      initialState := none
      m := fun
        | 0 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.pop 0 (fun _ o => o)
                  (.push 1 (fun v => v.getD false)
                    (.pop 0 (fun _ _ => none) (.goto fun _ => 0))))
                (.load (fun _ => none) (.goto fun _ => 1)))
        | 1 =>
            .pop 1 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 2 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 1)))
                (.load (fun _ => none) .halt)) }
  let mkS : List Bool → List Bool → List Bool → ∀ k : Fin 3, List Bool
    | s0, _, _, 0 => s0
    | _, s1, _, 1 => s1
    | _, _, s2, 2 => s2
  have hupd0 : ∀ s0 s0' s1 s2, Function.update (mkS s0 s1 s2) 0 s0' = mkS s0' s1 s2 := by
    intro s0 s0' s1 s2; funext k; fin_cases k <;> rfl
  have hupd1 : ∀ s0 s1 s1' s2, Function.update (mkS s0 s1 s2) 1 s1' = mkS s0 s1' s2 := by
    intro s0 s1 s1' s2; funext k; fin_cases k <;> rfl
  have hupd2 : ∀ s0 s1 s2 s2', Function.update (mkS s0 s1 s2) 2 s2' = mkS s0 s1 s2' := by
    intro s0 s1 s2 s2'; funext k; fin_cases k <;> rfl
  have hparse : ∀ (l acc : List Bool),
      EvalsToInTime tm.step
        ⟨some 0, none, mkS (bitEncode l) acc []⟩
        (some ⟨some 1, none, mkS [] (l.reverse ++ acc) []⟩)
        (l.length + 1) := by
    intro l
    induction l with
    | nil =>
        intro acc
        have hstep : tm.step ⟨some 0, none, mkS (bitEncode ([] : List Bool)) acc []⟩ =
            some ⟨some 1, none, mkS [] acc []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, hupd0]
          rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro acc
        have hstep : tm.step ⟨some 0, none, mkS (bitEncode (b :: l)) acc []⟩ =
            some ⟨some 0, none, mkS (bitEncode l) (b :: acc) []⟩ := by
          rw [bitEncode_listBool_cons_eq]
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, hupd0, hupd1]
          rfl
        have hrest := ih (b :: acc)
        have hrev : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hrevOut : ∀ (s1 acc : List Bool),
      EvalsToInTime tm.step
        ⟨some 1, none, mkS [] s1 acc⟩
        (some ⟨none, none, mkS [] [] (s1.reverse ++ acc)⟩)
        (s1.length + 1) := by
    intro s1
    induction s1 with
    | nil =>
        intro acc
        have hstep : tm.step ⟨some 1, none, mkS [] [] acc⟩ =
            some ⟨none, none, mkS [] [] acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, hupd1]
          rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b s1 ih =>
        intro acc
        have hstep : tm.step ⟨some 1, none, mkS [] (b :: s1) acc⟩ =
            some ⟨some 1, none, mkS [] s1 (b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, hupd1, hupd2]
          rfl
        have hrest := ih (b :: acc)
        have hrev : s1.reverse ++ b :: acc = (b :: s1).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  exact
    { tm := tm
      inputAlphabet := Equiv.refl Bool
      outputAlphabet := Equiv.refl Bool
      time := Polynomial.X + Polynomial.C 2
      outputsFun := fun l => by
        have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode l)) =
            ⟨some 0, none, mkS (bitEncode l) [] []⟩ := by
          change initList tm (List.map id (bitEncode l)) = _
          rw [List.map_id]
          unfold initList; congr 1; funext k; fin_cases k <;> rfl
        have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun l) =
            ⟨none, none, mkS [] [] l⟩ := by
          change haltList tm (List.map id l) = _
          rw [List.map_id]
          unfold haltList; congr 1; funext k; fin_cases k <;> rfl
        have h1 := hparse l []
        have h2 := hrevOut l.reverse []
        simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h1 h2
        have hchain := evalsToInTime_trans h1 h2
        rw [← hinit, ← hhalt] at hchain
        have hlen := length_bitEncode_listBool_eq l
        exact evalsToInTime_mono hchain (by simp [hlen]; omega) }

/-- Polynomial-time `FinTM2` encoding a raw `List Bool` into `BitstringEncoding.bitEncode`:
`l ↦ bitEncode l`. -/
private noncomputable def encodeListBoolTM :
    TM2ComputableInPolyTime id (bitEncode : List Bool → List Bool) id := by
  let tm : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 2
      Γ := fun _ => Bool
      Λ := Fin 2
      main := 0
      σ := Option Bool
      initialState := none
      m := fun
        | 0 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 1 (fun _ => true)
                  (.push 1 (fun v => v.getD false)
                    (.push 1 (fun _ => false)
                      (.load (fun _ => none) (.goto fun _ => 0)))))
                (.load (fun _ => none) (.goto fun _ => 1)))
        | 1 =>
            .pop 1 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 2 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 1)))
                (.load (fun _ => none) .halt)) }
  let mkS : List Bool → List Bool → List Bool → ∀ k : Fin 3, List Bool
    | s0, _, _, 0 => s0
    | _, s1, _, 1 => s1
    | _, _, s2, 2 => s2
  have hupd0 : ∀ s0 s0' s1 s2, Function.update (mkS s0 s1 s2) 0 s0' = mkS s0' s1 s2 := by
    intro s0 s0' s1 s2; funext k; fin_cases k <;> rfl
  have hupd1 : ∀ s0 s1 s1' s2, Function.update (mkS s0 s1 s2) 1 s1' = mkS s0 s1' s2 := by
    intro s0 s1 s1' s2; funext k; fin_cases k <;> rfl
  have hupd2 : ∀ s0 s1 s2 s2', Function.update (mkS s0 s1 s2) 2 s2' = mkS s0 s1 s2' := by
    intro s0 s1 s2 s2'; funext k; fin_cases k <;> rfl
  have hexpand : ∀ (l acc : List Bool),
      EvalsToInTime tm.step
        ⟨some 0, none, mkS l acc []⟩
        (some ⟨some 1, none, mkS [] ((bitEncode l).reverse ++ acc) []⟩)
        (l.length + 1) := by
    intro l
    induction l with
    | nil =>
        intro acc
        have hstep : tm.step ⟨some 0, none, mkS [] acc []⟩ =
            some ⟨some 1, none, mkS [] acc []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, hupd0]
          rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro acc
        have hstep : tm.step ⟨some 0, none, mkS (b :: l) acc []⟩ =
            some ⟨some 0, none, mkS l (false :: b :: true :: acc) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, hupd0, hupd1]
          rfl
        have hrest := ih (false :: b :: true :: acc)
        have hrev : (bitEncode l).reverse ++ false :: b :: true :: acc =
            (bitEncode (b :: l)).reverse ++ acc := by
          rw [bitEncode_listBool_cons_eq]
          simp [List.append_assoc]
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hrevOut : ∀ (s1 acc : List Bool),
      EvalsToInTime tm.step
        ⟨some 1, none, mkS [] s1 acc⟩
        (some ⟨none, none, mkS [] [] (s1.reverse ++ acc)⟩)
        (s1.length + 1) := by
    intro s1
    induction s1 with
    | nil =>
        intro acc
        have hstep : tm.step ⟨some 1, none, mkS [] [] acc⟩ =
            some ⟨none, none, mkS [] [] acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, hupd1]
          rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b s1 ih =>
        intro acc
        have hstep : tm.step ⟨some 1, none, mkS [] (b :: s1) acc⟩ =
            some ⟨some 1, none, mkS [] s1 (b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, hupd1, hupd2]
          rfl
        have hrest := ih (b :: acc)
        have hrev : s1.reverse ++ b :: acc = (b :: s1).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  exact
    { tm := tm
      inputAlphabet := Equiv.refl Bool
      outputAlphabet := Equiv.refl Bool
      time := Polynomial.C 4 * Polynomial.X + Polynomial.C 2
      outputsFun := fun l => by
        have hinit : initList tm (List.map (Equiv.refl Bool).invFun l) =
            ⟨some 0, none, mkS l [] []⟩ := by
          change initList tm (List.map id l) = _
          rw [List.map_id]
          unfold initList; congr 1; funext k; fin_cases k <;> rfl
        have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode l)) =
            ⟨none, none, mkS [] [] (bitEncode l)⟩ := by
          change haltList tm (List.map id (bitEncode l)) = _
          rw [List.map_id]
          unfold haltList; congr 1; funext k; fin_cases k <;> rfl
        have h1 := hexpand l []
        have h2 := hrevOut (bitEncode l).reverse []
        simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h1 h2
        have hchain := evalsToInTime_trans h1 h2
        rw [← hinit, ← hhalt] at hchain
        have hlen := length_bitEncode_listBool_eq l
        exact evalsToInTime_mono hchain (by simp [hlen]; omega) }

/-- Polynomial-time `FinTM2` transcoding `bitEncode (q, w)` into `encPairRaw (q, w)`. -/
private noncomputable def decodePairRawTM :
    TM2ComputableInPolyTime (bitEncode : List Bool × List Bool → List Bool) encPairRaw id := by
  let Γ : Fin 3 → Type := fun
    | 0 => Bool
    | 1 => Option Bool
    | 2 => Option Bool
  let tm : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 2
      Γ := Γ
      Λ := Fin 3
      main := 0
      σ := Option (Option Bool)
      initialState := none
      m := fun
        | 0 =>
            .pop 0 (fun _ o => o.map some)
              (.branch (fun v => v == some (some true))
                (.pop 0 (fun _ _ => none)
                  (.pop 0 (fun _ _ => none)
                    (.pop 0 (fun _ o => o.map some)
                      (.push 1 (fun v => v.join)
                        (.pop 0 (fun _ _ => none)
                          (.pop 0 (fun _ _ => none)
                            (.load (fun _ => none) (.goto fun _ => 0))))))))
                (.push 1 (fun _ => none) (.load (fun _ => none) (.goto fun _ => 1))))
        | 1 =>
            .pop 0 (fun _ o => o.map some)
              (.branch (fun v => v.isSome)
                (.pop 0 (fun _ o => o.map some)
                  (.push 1 (fun v => v.join)
                    (.pop 0 (fun _ _ => none) (.load (fun _ => none) (.goto fun _ => 1)))))
                (.load (fun _ => none) (.goto fun _ => 2)))
        | 2 =>
            .pop 1 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 2 (fun v => v.getD none) (.load (fun _ => none) (.goto fun _ => 2)))
                (.load (fun _ => none) .halt)) }
  let mkS : List Bool → List (Option Bool) → List (Option Bool) → ∀ k : Fin 3, List (Γ k)
    | s0, _, _, 0 => s0
    | _, s1, _, 1 => s1
    | _, _, s2, 2 => s2
  have hupd0 : ∀ s0 s0' s1 s2, Function.update (mkS s0 s1 s2) 0 s0' = mkS s0' s1 s2 := by
    intro s0 s0' s1 s2; funext k; fin_cases k <;> rfl
  have hupd1 : ∀ s0 s1 s1' s2, Function.update (mkS s0 s1 s2) 1 s1' = mkS s0 s1' s2 := by
    intro s0 s1 s1' s2; funext k; fin_cases k <;> rfl
  have hupd2 : ∀ s0 s1 s2 s2', Function.update (mkS s0 s1 s2) 2 s2' = mkS s0 s1 s2' := by
    intro s0 s1 s2 s2'; funext k; fin_cases k <;> rfl
  have hparseQ : ∀ (q : List Bool) (rest : List Bool) (acc : List (Option Bool)),
      EvalsToInTime tm.step
        ⟨some 0, none, mkS (delimit (bitEncode q) ++ rest) acc []⟩
        (some ⟨some 1, none, mkS rest (none :: (q.map some).reverse ++ acc) []⟩)
        (q.length + 1) := by
    intro q
    induction q with
    | nil =>
        intro rest acc
        have hstep : tm.step ⟨some 0, none, mkS (delimit (bitEncode ([] : List Bool)) ++ rest) acc []⟩ =
            some ⟨some 1, none, mkS rest (none :: acc) []⟩ := by
          change tm.step ⟨some 0, none, mkS (false :: rest) acc []⟩ = _
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            hupd0, hupd1]
          rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b q ih =>
        intro rest acc
        have hstep : tm.step ⟨some 0, none, mkS (delimit (bitEncode (b :: q)) ++ rest) acc []⟩ =
            some ⟨some 0, none, mkS (delimit (bitEncode q) ++ rest) (some b :: acc) []⟩ := by
          rw [delimit_bitEncode_cons_eq]
          simp only [List.cons_append, FinTM2.step, TM2.step, tm, TM2.stepAux, mkS,
            List.head?_cons, List.tail_cons, hupd0, hupd1]
          rfl
        have hrest := ih rest (some b :: acc)
        have hrev : none :: (q.map some).reverse ++ some b :: acc =
            none :: ((b :: q).map some).reverse ++ acc := by
          simp [List.append_assoc]
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hparseW : ∀ (w : List Bool) (acc : List (Option Bool)),
      EvalsToInTime tm.step
        ⟨some 1, none, mkS (bitEncode w) acc []⟩
        (some ⟨some 2, none, mkS [] ((w.map some).reverse ++ acc) []⟩)
        (w.length + 1) := by
    intro w
    induction w with
    | nil =>
        intro acc
        have hstep : tm.step ⟨some 1, none, mkS (bitEncode ([] : List Bool)) acc []⟩ =
            some ⟨some 2, none, mkS [] acc []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, hupd0]
          rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b w ih =>
        intro acc
        have hstep : tm.step ⟨some 1, none, mkS (bitEncode (b :: w)) acc []⟩ =
            some ⟨some 1, none, mkS (bitEncode w) (some b :: acc) []⟩ := by
          rw [bitEncode_listBool_cons_eq]
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            hupd0, hupd1]
          rfl
        have hrest := ih (some b :: acc)
        have hrev : (w.map some).reverse ++ some b :: acc =
            ((b :: w).map some).reverse ++ acc := by
          simp [List.append_assoc]
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hrevOut : ∀ (s1 acc : List (Option Bool)),
      EvalsToInTime tm.step
        ⟨some 2, none, mkS [] s1 acc⟩
        (some ⟨none, none, mkS [] [] (s1.reverse ++ acc)⟩)
        (s1.length + 1) := by
    intro s1
    induction s1 with
    | nil =>
        intro acc
        have hstep : tm.step ⟨some 2, none, mkS [] [] acc⟩ =
            some ⟨none, none, mkS [] [] acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, hupd1]
          rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x s1 ih =>
        intro acc
        have hstep : tm.step ⟨some 2, none, mkS [] (x :: s1) acc⟩ =
            some ⟨some 2, none, mkS [] s1 (x :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, hupd1, hupd2]
          rfl
        have hrest := ih (x :: acc)
        have hrev : s1.reverse ++ x :: acc = (x :: s1).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  exact
    { tm := tm
      inputAlphabet := Equiv.refl Bool
      outputAlphabet := Equiv.refl (Option Bool)
      time := Polynomial.X + Polynomial.C 4
      outputsFun := fun ⟨q, w⟩ => by
        have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode (q, w))) =
            ⟨some 0, none, mkS (delimit (bitEncode q) ++ bitEncode w) [] []⟩ := by
          change initList tm (List.map id (bitEncode (q, w))) = _
          rw [List.map_id]
          unfold initList; congr 1; funext k; fin_cases k <;> rfl
        have hhalt : haltList tm (List.map (Equiv.refl (Option Bool)).invFun (encPairRaw (q, w))) =
            ⟨none, none, mkS [] [] (encPairRaw (q, w))⟩ := by
          change haltList tm (List.map id (encPairRaw (q, w))) = _
          rw [List.map_id]
          unfold haltList; congr 1; funext k; fin_cases k <;> rfl
        have h1 := hparseQ q (bitEncode w) []
        have h2 := hparseW w (none :: (q.map some).reverse)
        have hrev_eq : ((w.map some).reverse ++ none :: (q.map some).reverse).reverse =
            encPairRaw (q, w) := by
          simp [encPairRaw, List.append_assoc]
        have h3 := hrevOut ((w.map some).reverse ++ none :: (q.map some).reverse) []
        simp only [List.append_nil] at h1 h3
        rw [hrev_eq] at h3
        have hchain := evalsToInTime_trans (evalsToInTime_trans h1 h2) h3
        rw [← hinit, ← hhalt] at hchain
        have hlen := length_bitEncode_pair_eq q w
        have hlen3 : ((w.map some).reverse ++ none :: (q.map some).reverse).length =
            w.length + 1 + q.length := by
          simp; omega
        exact evalsToInTime_mono hchain (by rw [hlen3]; simp [hlen]; omega) }

/-- Closure of `ComplexityTheory.P` downward under polynomial-time Karp reductions. -/
theorem mem_P_of_polyTimeKarpReduces {L₁ L₂ : DecisionProblem}
    (hred : PolyTimeKarpReduces L₁ L₂) (hL₂ : L₂ ∈ P) : L₁ ∈ P := by
  rcases hred with ⟨f, ⟨hf⟩, hiff⟩
  obtain ⟨hM₂⟩ := hL₂
  obtain ⟨h1⟩ := decodeListBoolTM.comp hf
  obtain ⟨h2⟩ := h1.comp encodeListBoolTM
  obtain ⟨h3⟩ := h2.comp hM₂
  have heq : L₁ = L₂ ∘ (id ∘ (f ∘ id)) := by
    funext x
    exact Bool.eq_iff_iff.mpr (hiff x)
  rw [heq]
  exact ⟨h3⟩

/-- For any NP-complete language `L`, `P = NP` holds if and only if `L ∈ P`. -/
theorem P_eq_NP_iff_of_NPComplete {L : DecisionProblem} (hL : IsNPComplete L) :
    P = NP ↔ L ∈ P := by
  constructor
  · intro hEq
    rw [hEq]
    exact hL.1
  · intro hLP
    apply Set.Subset.antisymm P_subset_NP_of_tm2
    intro L' hL'
    exact mem_P_of_polyTimeKarpReduces (hL.2 L' hL') hLP

end KarpAndTranscoders

/-! ## Section 4: Concrete NP Membership for `3-SAT` and `SAT`, and `3-SAT ≤_p SAT` -/

section NPMembership

/-- Concrete verification relation for `SAT3Lang`. -/
def sat3Verif (p : List Bool × List Bool) : Bool :=
  match decodeCNF3 p.1 with
  | some φ => evalCNF3 (fun v => p.2.getD v false) φ
  | none => false

/-- Concrete verification relation for `SATLang`. -/
def satVerif (p : List Bool × List Bool) : Bool :=
  match decodeCNF p.1 with
  | some φ => evalCNF (fun v => p.2.getD v false) φ
  | none => false

private lemma sat3Verif_nil (w : List Bool) : sat3Verif ([], w) = true := rfl

private lemma sat3Verif_cons (b : Bool) (bs w : List Bool) :
    sat3Verif (b :: bs, w) =
      match parseClause3 (b :: bs) with
      | none => false
      | some (c, rest) => evalClause3 (fun v => w.getD v false) c && sat3Verif (rest, w) := by
  unfold sat3Verif
  rw [decodeCNF3_cons]
  cases hp : parseClause3 (b :: bs) with
  | none => rfl
  | some p =>
      rcases p with ⟨c, rest⟩
      simp only [Option.bind_some]
      cases hd : decodeCNF3 rest with
      | none => simp
      | some φ => simp

private lemma satVerif_nil (w : List Bool) : satVerif ([], w) = true := rfl

private lemma satVerif_cons (b : Bool) (bs w : List Bool) :
    satVerif (b :: bs, w) =
      match parseClause (b :: bs) with
      | none => false
      | some (c, rest) => evalClause (fun v => w.getD v false) c && satVerif (rest, w) := by
  unfold satVerif
  rw [decodeCNF_cons]
  cases hp : parseClause (b :: bs) with
  | none => rfl
  | some p =>
      rcases p with ⟨c, rest⟩
      simp only [Option.bind_some]
      cases hd : decodeCNF rest with
      | none => simp
      | some φ => simp

private lemma drop_getD_eq_headD (w : List Bool) (v : ℕ) :
    (w.drop v).head?.getD false = w.getD v false := by
  induction w generalizing v with
  | nil => simp
  | cons b w ih =>
      cases v with
      | zero => rfl
      | succ v => simp

private lemma reverse_take_append_drop (w : List Bool) (v : ℕ) :
    (w.take v).reverse.reverse ++ w.drop v = w := by
  simp [List.take_append_drop]

private inductive V3Stack | inp | xStk | wStk | wBak | out deriving DecidableEq
private instance : Fintype V3Stack where
  elems := {.inp, .xStk, .wStk, .wBak, .out}
  complete := by intro k; cases k <;> simp

private abbrev V3Γ : V3Stack → Type
  | .inp => Option Bool
  | _ => Bool

private inductive V3Label
  | splitX | revX | splitW | revW | clauseStart | readSign | readVar | restoreW | clearAll
  deriving DecidableEq

private instance : Fintype V3Label where
  elems := {.splitX, .revX, .splitW, .revW, .clauseStart, .readSign, .readVar, .restoreW, .clearAll}
  complete := by intro l; cases l <;> simp

private structure V3State where
  litIdx : Fin 3
  clauseSat : Bool
  litSign : Bool
  res : Bool
  tmpOpt : Option (Option Bool)
  tmpBool : Option Bool
  deriving DecidableEq

private instance : Fintype V3State :=
  Fintype.ofEquiv (Fin 3 × Bool × Bool × Bool × Option (Option Bool) × Option Bool)
    { toFun := fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩
      invFun := fun s => ⟨s.litIdx, s.clauseSat, s.litSign, s.res, s.tmpOpt, s.tmpBool⟩
      left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl }

private def v3Init : V3State := ⟨0, false, false, false, none, none⟩

/-- Polynomial-time `FinTM2` computing `sat3Verif` on `encPairRaw (x, w)`. -/
private noncomputable def sat3VerifRawTM :
    TM2ComputableInPolyTime encPairRaw (bitEncode : Bool → List Bool) sat3Verif := by
  let tm : FinTM2 :=
    { K := V3Stack
      k₀ := .inp
      k₁ := .out
      Γ := V3Γ
      Λ := V3Label
      main := .splitX
      σ := V3State
      initialState := v3Init
      m := fun
        | .splitX =>
            .pop .inp (fun s o => { s with tmpOpt := o })
              (.branch (fun s => match s.tmpOpt with | some (some _) => true | _ => false)
                (.push .wBak (fun s => (s.tmpOpt.join).getD false)
                  (.load (fun _ => v3Init) (.goto fun _ => .splitX)))
                (.load (fun _ => v3Init) (.goto fun _ => .revX)))
        | .revX =>
            .pop .wBak (fun s o => { s with tmpBool := o })
              (.branch (fun s => s.tmpBool.isSome)
                (.push .xStk (fun s => s.tmpBool.getD false)
                  (.load (fun _ => v3Init) (.goto fun _ => .revX)))
                (.load (fun _ => v3Init) (.goto fun _ => .splitW)))
        | .splitW =>
            .pop .inp (fun s o => { s with tmpOpt := o })
              (.branch (fun s => match s.tmpOpt with | some (some _) => true | _ => false)
                (.push .wBak (fun s => (s.tmpOpt.join).getD false)
                  (.load (fun _ => v3Init) (.goto fun _ => .splitW)))
                (.load (fun _ => v3Init) (.goto fun _ => .revW)))
        | .revW =>
            .pop .wBak (fun s o => { s with tmpBool := o })
              (.branch (fun s => s.tmpBool.isSome)
                (.push .wStk (fun s => s.tmpBool.getD false)
                  (.load (fun _ => v3Init) (.goto fun _ => .revW)))
                (.load (fun _ => v3Init) (.goto fun _ => .clauseStart)))
        | .clauseStart =>
            .peek .xStk (fun s o => { s with tmpBool := o })
              (.branch (fun s => s.tmpBool.isSome)
                (.load (fun _ => { v3Init with litIdx := 0, clauseSat := false })
                  (.goto fun _ => .readSign))
                (.load (fun _ => { v3Init with res := true })
                  (.goto fun _ => .clearAll)))
        | .readSign =>
            .pop .xStk (fun s o => { s with tmpBool := o })
              (.branch (fun s => s.tmpBool.isSome)
                (.load (fun s => { s with litSign := s.tmpBool.getD false, tmpBool := none })
                  (.goto fun _ => .readVar))
                (.load (fun _ => { v3Init with res := false })
                  (.goto fun _ => .clearAll)))
        | .readVar =>
            .pop .xStk (fun s o => { s with tmpBool := o })
              (.branch (fun s => s.tmpBool == some true)
                (.pop .wStk (fun s o => { s with tmpBool := o })
                  (.branch (fun s => s.tmpBool.isSome)
                    (.push .wBak (fun s => s.tmpBool.getD false)
                      (.load (fun s => { s with tmpBool := none }) (.goto fun _ => .readVar)))
                    (.load (fun s => { s with tmpBool := none }) (.goto fun _ => .readVar))))
                (.branch (fun s => s.tmpBool == some false)
                  (.peek .wStk (fun s o =>
                    { s with
                      clauseSat := s.clauseSat || (o.getD false == s.litSign)
                      tmpBool := none })
                    (.goto fun _ => .restoreW))
                  (.load (fun _ => { v3Init with res := false })
                    (.goto fun _ => .clearAll))))
        | .restoreW =>
            .pop .wBak (fun s o => { s with tmpBool := o })
              (.branch (fun s => s.tmpBool.isSome)
                (.push .wStk (fun s => s.tmpBool.getD false)
                  (.load (fun s => { s with tmpBool := none }) (.goto fun _ => .restoreW)))
                (.branch (fun s => s.litIdx == 0)
                  (.load (fun s => { s with litIdx := 1, tmpBool := none })
                    (.goto fun _ => .readSign))
                  (.branch (fun s => s.litIdx == 1)
                    (.load (fun s => { s with litIdx := 2, tmpBool := none })
                      (.goto fun _ => .readSign))
                    (.branch (fun s => s.clauseSat)
                      (.load (fun _ => v3Init) (.goto fun _ => .clauseStart))
                      (.load (fun _ => { v3Init with res := false })
                        (.goto fun _ => .clearAll))))))
        | .clearAll =>
            .pop .xStk (fun s o => { s with tmpBool := o })
              (.branch (fun s => s.tmpBool.isSome)
                (.load (fun s => { s with tmpBool := none }) (.goto fun _ => .clearAll))
                (.pop .wStk (fun s o => { s with tmpBool := o })
                  (.branch (fun s => s.tmpBool.isSome)
                    (.load (fun s => { s with tmpBool := none }) (.goto fun _ => .clearAll))
                    (.pop .wBak (fun s o => { s with tmpBool := o })
                      (.branch (fun s => s.tmpBool.isSome)
                        (.load (fun s => { s with tmpBool := none }) (.goto fun _ => .clearAll))
                        (.push .out (fun s => s.res)
                          (.load (fun _ => v3Init) .halt))))))) }
  let mkS : List (Option Bool) → List Bool → List Bool → List Bool → List Bool →
      ∀ k : V3Stack, List (V3Γ k)
    | a, _, _, _, _, .inp => a
    | _, b, _, _, _, .xStk => b
    | _, _, c, _, _, .wStk => c
    | _, _, _, d, _, .wBak => d
    | _, _, _, _, e, .out => e
  have hupd_inp : ∀ a a' b c d e, Function.update (mkS a b c d e) .inp a' = mkS a' b c d e := by
    intro a a' b c d e; funext k; cases k <;> rfl
  have hupd_x : ∀ a b b' c d e, Function.update (mkS a b c d e) .xStk b' = mkS a b' c d e := by
    intro a b b' c d e; funext k; cases k <;> rfl
  have hupd_w : ∀ a b c c' d e, Function.update (mkS a b c d e) .wStk c' = mkS a b c' d e := by
    intro a b c c' d e; funext k; cases k <;> rfl
  have hupd_wb : ∀ a b c d d' e, Function.update (mkS a b c d e) .wBak d' = mkS a b c d' e := by
    intro a b c d d' e; funext k; cases k <;> rfl
  have hupd_out : ∀ a b c d e e', Function.update (mkS a b c d e) .out e' = mkS a b c d e' := by
    intro a b c d e e'; funext k; cases k <;> rfl
  have hclear : ∀ (r : Bool) (xs ws wb : List Bool),
      EvalsToInTime tm.step
        ⟨some .clearAll, { v3Init with res := r }, mkS [] xs ws wb []⟩
        (some ⟨none, v3Init, mkS [] [] [] [] [r]⟩)
        (xs.length + ws.length + wb.length + 1) := by
    intro r xs
    induction xs with
    | nil =>
        intro ws
        induction ws with
        | nil =>
            intro wb
            induction wb with
            | nil =>
                have hstep : tm.step ⟨some .clearAll, { v3Init with res := r }, mkS [] [] [] [] []⟩ =
                    some ⟨none, v3Init, mkS [] [] [] [] [r]⟩ := by
                  simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil,
                    List.tail_nil, Option.isSome_none, cond_false, hupd_x, hupd_w, hupd_wb,
                    hupd_out]
                  rfl
                exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
            | cons b wb ih =>
                have hstep : tm.step ⟨some .clearAll, { v3Init with res := r }, mkS [] [] [] (b :: wb) []⟩ =
                    some ⟨some .clearAll, { v3Init with res := r }, mkS [] [] [] wb []⟩ := by
                  simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil,
                    List.tail_nil, List.head?_cons, List.tail_cons, Option.isSome_none,
                    Option.isSome_some, cond_false, cond_true, hupd_x, hupd_w, hupd_wb]
                  rfl
                exact evalsToInTime_mono (evalsToInTime_step hstep ih)
                  (by simp only [List.length_cons]; omega)
        | cons b ws ih =>
            intro wb
            have hstep : tm.step ⟨some .clearAll, { v3Init with res := r }, mkS [] [] (b :: ws) wb []⟩ =
                some ⟨some .clearAll, { v3Init with res := r }, mkS [] [] ws wb []⟩ := by
              simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil,
                List.tail_nil, List.head?_cons, List.tail_cons, Option.isSome_none,
                Option.isSome_some, cond_false, cond_true, hupd_x, hupd_w]
              rfl
            exact evalsToInTime_mono (evalsToInTime_step hstep (ih wb))
              (by simp only [List.length_cons]; omega)
    | cons b xs ih =>
        intro ws wb
        have hstep : tm.step ⟨some .clearAll, { v3Init with res := r }, mkS [] (b :: xs) ws wb []⟩ =
            some ⟨some .clearAll, { v3Init with res := r }, mkS [] xs ws wb []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, hupd_x]
          rfl
        exact evalsToInTime_mono (evalsToInTime_step hstep (ih ws wb))
          (by simp only [List.length_cons]; omega)
  have hsplitX : ∀ (x : List Bool) (rest : List (Option Bool)) (acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .splitX, v3Init, mkS (x.map some ++ none :: rest) [] [] acc []⟩
        (some ⟨some .revX, v3Init, mkS rest [] [] (x.reverse ++ acc) []⟩)
        (x.length + 1) := by
    intro x
    induction x with
    | nil =>
        intro rest acc
        have hstep : tm.step ⟨some .splitX, v3Init, mkS (none :: rest) [] [] acc []⟩ =
            some ⟨some .revX, v3Init, mkS rest [] [] acc []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            hupd_inp]
          rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b x ih =>
        intro rest acc
        have hstep : tm.step ⟨some .splitX, v3Init, mkS (some b :: (x.map some ++ none :: rest)) [] [] acc []⟩ =
            some ⟨some .splitX, v3Init, mkS (x.map some ++ none :: rest) [] [] (b :: acc) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            hupd_inp, hupd_wb]
          rfl
        have hrest := ih rest (b :: acc)
        have hrev : x.reverse ++ b :: acc = (b :: x).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hrevX : ∀ (s acc : List Bool) (rest : List (Option Bool)),
      EvalsToInTime tm.step
        ⟨some .revX, v3Init, mkS rest acc [] s []⟩
        (some ⟨some .splitW, v3Init, mkS rest (s.reverse ++ acc) [] [] []⟩)
        (s.length + 1) := by
    intro s
    induction s with
    | nil =>
        intro acc rest
        have hstep : tm.step ⟨some .revX, v3Init, mkS rest acc [] [] []⟩ =
            some ⟨some .splitW, v3Init, mkS rest acc [] [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, hupd_wb]
          rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b s ih =>
        intro acc rest
        have hstep : tm.step ⟨some .revX, v3Init, mkS rest acc [] (b :: s) []⟩ =
            some ⟨some .revX, v3Init, mkS rest (b :: acc) [] s []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, hupd_wb, hupd_x]
          rfl
        have hrest := ih (b :: acc) rest
        have hrev : s.reverse ++ b :: acc = (b :: s).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hsplitW : ∀ (w x acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .splitW, v3Init, mkS (w.map some) x [] acc []⟩
        (some ⟨some .revW, v3Init, mkS [] x [] (w.reverse ++ acc) []⟩)
        (w.length + 1) := by
    intro w
    induction w with
    | nil =>
        intro x acc
        have hstep : tm.step ⟨some .splitW, v3Init, mkS [] x [] acc []⟩ =
            some ⟨some .revW, v3Init, mkS [] x [] acc []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            hupd_inp]
          rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b w ih =>
        intro x acc
        have hstep : tm.step ⟨some .splitW, v3Init, mkS (some b :: w.map some) x [] acc []⟩ =
            some ⟨some .splitW, v3Init, mkS (w.map some) x [] (b :: acc) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            hupd_inp, hupd_wb]
          rfl
        have hrest := ih x (b :: acc)
        have hrev : w.reverse ++ b :: acc = (b :: w).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hrevW : ∀ (s x acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .revW, v3Init, mkS [] x acc s []⟩
        (some ⟨some .clauseStart, v3Init, mkS [] x (s.reverse ++ acc) [] []⟩)
        (s.length + 1) := by
    intro s
    induction s with
    | nil =>
        intro x acc
        have hstep : tm.step ⟨some .revW, v3Init, mkS [] x acc [] []⟩ =
            some ⟨some .clauseStart, v3Init, mkS [] x acc [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, hupd_wb]
          rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b s ih =>
        intro x acc
        have hstep : tm.step ⟨some .revW, v3Init, mkS [] x acc (b :: s) []⟩ =
            some ⟨some .revW, v3Init, mkS [] x (b :: acc) s []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, hupd_wb, hupd_w]
          rfl
        have hrest := ih x (b :: acc)
        have hrev : s.reverse ++ b :: acc = (b :: s).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hrestore : ∀ (wb xs ws : List Bool) (idx : Fin 3) (csat lsign : Bool),
      EvalsToInTime tm.step
        ⟨some .restoreW, ⟨idx, csat, lsign, false, none, none⟩, mkS [] xs ws wb []⟩
        (some ⟨some .restoreW, ⟨idx, csat, lsign, false, none, none⟩,
          mkS [] xs (wb.reverse ++ ws) [] []⟩)
        wb.length := by
    intro wb
    induction wb with
    | nil =>
        intro xs ws idx csat lsign
        simpa using EvalsToInTime.refl tm.step
          ⟨some .restoreW, ⟨idx, csat, lsign, false, none, none⟩, mkS [] xs ws [] []⟩
    | cons b wb ih =>
        intro xs ws idx csat lsign
        have hstep : tm.step
            ⟨some .restoreW, ⟨idx, csat, lsign, false, none, none⟩, mkS [] xs ws (b :: wb) []⟩ =
            some ⟨some .restoreW, ⟨idx, csat, lsign, false, none, none⟩, mkS [] xs (b :: ws) wb []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, hupd_wb, hupd_w]
          rfl
        have hrest := ih xs (b :: ws) idx csat lsign
        have hrev : wb.reverse ++ b :: ws = (b :: wb).reverse ++ ws := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hreadVar : ∀ (xs ws wb : List Bool) (idx : Fin 3) (csat lsign : Bool),
      match parseUnaryNat xs with
      | none =>
          EvalsToInTime tm.step
            ⟨some .readVar, ⟨idx, csat, lsign, false, none, none⟩, mkS [] xs ws wb []⟩
            (some ⟨none, v3Init, mkS [] [] [] [] [false]⟩)
            (xs.length + ws.length + wb.length + 2)
      | some (v, rest) =>
          EvalsToInTime tm.step
            ⟨some .readVar, ⟨idx, csat, lsign, false, none, none⟩, mkS [] xs ws wb []⟩
            (some ⟨some .restoreW,
              ⟨idx, csat || (ws.getD v false == lsign), lsign, false, none, none⟩,
              mkS [] rest (ws.drop v) ((ws.take v).reverse ++ wb) []⟩)
            (v + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro ws wb idx csat lsign
        simp only [parseUnaryNat]
        have hstep : tm.step
            ⟨some .readVar, ⟨idx, csat, lsign, false, none, none⟩, mkS [] [] ws wb []⟩ =
            some ⟨some .clearAll, { v3Init with res := false }, mkS [] [] ws wb []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            hupd_x]
          rfl
        exact evalsToInTime_mono (evalsToInTime_step hstep (hclear false [] ws wb))
          (by simp only [List.length_nil]; omega)
    | cons b xs ih =>
        intro ws wb idx csat lsign
        cases b with
        | false =>
            simp only [parseUnaryNat, List.drop_zero, List.take_zero, List.reverse_nil,
              List.nil_append]
            have hstep : tm.step
                ⟨some .readVar, ⟨idx, csat, lsign, false, none, none⟩,
                  mkS [] (false :: xs) ws wb []⟩ =
                some ⟨some .restoreW,
                  ⟨idx, csat || (ws.head?.getD false == lsign), lsign, false, none, none⟩,
                  mkS [] xs ws wb []⟩ := by
              simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons,
                List.tail_cons, hupd_x]
              rfl
            have h0 : ws.head?.getD false = ws.getD 0 false := by cases ws <;> rfl
            rw [h0] at hstep
            exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
        | true =>
            simp only [parseUnaryNat]
            cases ws with
            | nil =>
                have hstep : tm.step
                    ⟨some .readVar, ⟨idx, csat, lsign, false, none, none⟩,
                      mkS [] (true :: xs) [] wb []⟩ =
                    some ⟨some .readVar, ⟨idx, csat, lsign, false, none, none⟩,
                      mkS [] xs [] wb []⟩ := by
                  simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons,
                    List.tail_cons, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false,
                    hupd_x, hupd_w]
                  rfl
                have hih := ih [] wb idx csat lsign
                cases hp : parseUnaryNat xs with
                | none =>
                    rw [hp] at hih
                    simp only [Option.map_none]
                    exact evalsToInTime_mono (evalsToInTime_step hstep hih)
                      (by simp only [List.length_cons, List.length_nil]; omega)
                | some p =>
                    rw [hp] at hih
                    rcases p with ⟨v, rest⟩
                    simp only [Option.map_some, List.drop_nil, List.take_nil, List.reverse_nil,
                      List.nil_append] at hih ⊢
                    exact evalsToInTime_step hstep hih
            | cons w0 ws' =>
                have hstep : tm.step
                    ⟨some .readVar, ⟨idx, csat, lsign, false, none, none⟩,
                      mkS [] (true :: xs) (w0 :: ws') wb []⟩ =
                    some ⟨some .readVar, ⟨idx, csat, lsign, false, none, none⟩,
                      mkS [] xs ws' (w0 :: wb) []⟩ := by
                  simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons,
                    List.tail_cons, Option.isSome_some, cond_true, Option.getD_some,
                    hupd_x, hupd_w, hupd_wb]
                  rfl
                have hih := ih ws' (w0 :: wb) idx csat lsign
                cases hp : parseUnaryNat xs with
                | none =>
                    rw [hp] at hih
                    simp only [Option.map_none]
                    exact evalsToInTime_mono (evalsToInTime_step hstep hih)
                      (by simp only [List.length_cons]; omega)
                | some p =>
                    rw [hp] at hih
                    rcases p with ⟨v, rest⟩
                    simp only [Option.map_some, List.drop_succ_cons, List.take_succ_cons,
                      List.reverse_cons, List.append_assoc, List.singleton_append,
                      List.getD_cons_succ] at hih ⊢
                    exact evalsToInTime_step hstep hih
  have hreadLit : ∀ (ls : Bool) (xs w : List Bool) (idx : Fin 3) (csat : Bool),
      match parseLiteral xs with
      | none =>
          EvalsToInTime tm.step
            ⟨some .readSign, ⟨idx, csat, ls, false, none, none⟩, mkS [] xs w [] []⟩
            (some ⟨none, v3Init, mkS [] [] [] [] [false]⟩)
            (xs.length + w.length + 3)
      | some (lit, rest) =>
          EvalsToInTime tm.step
            ⟨some .readSign, ⟨idx, csat, ls, false, none, none⟩, mkS [] xs w [] []⟩
            (some ⟨some .restoreW,
              ⟨idx, csat || evalLiteral (fun v => w.getD v false) lit, lit.sign, false, none, none⟩,
              mkS [] rest w [] []⟩)
            (lit.var + w.length + 2) := by
    intro ls xs w idx csat
    cases xs with
    | nil =>
        simp only [parseLiteral]
        have hstep : tm.step
            ⟨some .readSign, ⟨idx, csat, ls, false, none, none⟩, mkS [] [] w [] []⟩ =
            some ⟨some .clearAll, { v3Init with res := false }, mkS [] [] w [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, hupd_x]
          rfl
        exact evalsToInTime_mono (evalsToInTime_step hstep (hclear false [] w []))
          (by simp only [List.length_nil]; omega)
    | cons s xs' =>
        simp only [parseLiteral]
        have hstep : tm.step
            ⟨some .readSign, ⟨idx, csat, ls, false, none, none⟩, mkS [] (s :: xs') w [] []⟩ =
            some ⟨some .readVar, ⟨idx, csat, s, false, none, none⟩, mkS [] xs' w [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, hupd_x]
          rfl
        have hrv := hreadVar xs' w [] idx csat s
        cases hp : parseUnaryNat xs' with
        | none =>
            rw [hp] at hrv
            simp only [Option.map_none]
            exact evalsToInTime_mono (evalsToInTime_step hstep hrv)
              (by simp only [List.length_cons, List.length_nil]; omega)
        | some p =>
            rw [hp] at hrv
            rcases p with ⟨v, rest⟩
            simp only [Option.map_some, List.append_nil] at hrv ⊢
            have hrest := hrestore (w.take v).reverse rest (w.drop v) idx
              (csat || (w.getD v false == s)) s
            rw [reverse_take_append_drop] at hrest
            have hchain := evalsToInTime_step hstep (evalsToInTime_trans hrv hrest)
            have hlen : (w.take v).reverse.length ≤ w.length := by simp
            exact evalsToInTime_mono hchain (by omega)
  have hloopAux : ∀ (n : ℕ) (xs : List Bool), xs.length = n → ∀ (w : List Bool),
      EvalsToInTime tm.step
        ⟨some .clauseStart, v3Init, mkS [] xs w [] []⟩
        (some ⟨none, v3Init, mkS [] [] [] [] [sat3Verif (xs, w)]⟩)
        (xs.length * (w.length + 10) + w.length + 5) := fun n =>
    Nat.strongRecOn n fun n ih xs hn w => by
      cases xs with
      | nil =>
          rw [sat3Verif_nil]
          have hstep : tm.step ⟨some .clauseStart, v3Init, mkS [] [] w [] []⟩ =
              some ⟨some .clearAll, { v3Init with res := true }, mkS [] [] w [] []⟩ := by
            simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil,
              Option.isSome_none, cond_false]
            rfl
          exact evalsToInTime_mono (evalsToInTime_step hstep (hclear true [] w []))
            (by simp only [List.length_nil]; omega)
      | cons b bs =>
          rw [sat3Verif_cons]
          have hstart : tm.step ⟨some .clauseStart, v3Init, mkS [] (b :: bs) w [] []⟩ =
              some ⟨some .readSign, ⟨0, false, false, false, none, none⟩,
                mkS [] (b :: bs) w [] []⟩ := by
            simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons,
              Option.isSome_some, cond_true]
            rfl
          have hl1 := hreadLit false (b :: bs) w 0 false
          unfold parseClause3
          cases hp1 : parseLiteral (b :: bs) with
          | none =>
              rw [hp1] at hl1
              simp only [Option.bind_none]
              exact evalsToInTime_mono (evalsToInTime_step hstart hl1)
                (by simp only [List.length_cons]; nlinarith)
          | some p1 =>
              rw [hp1] at hl1
              rcases p1 with ⟨l1, r1⟩
              simp only [Option.bind_some, Bool.false_or] at hl1 ⊢
              have hlt1 := parseLiteral_length_lt hp1
              have hstep1 : tm.step
                  ⟨some .restoreW, ⟨0, evalLiteral (fun v => w.getD v false) l1, l1.sign,
                    false, none, none⟩, mkS [] r1 w [] []⟩ =
                  some ⟨some .readSign, ⟨1, evalLiteral (fun v => w.getD v false) l1, l1.sign,
                    false, none, none⟩, mkS [] r1 w [] []⟩ := by
                simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil,
                  List.tail_nil, Option.isSome_none, cond_false, hupd_wb]
                rfl
              have hl2 := hreadLit l1.sign r1 w 1 (evalLiteral (fun v => w.getD v false) l1)
              cases hp2 : parseLiteral r1 with
              | none =>
                  rw [hp2] at hl2
                  simp only [Option.bind_none]
                  have hchain := evalsToInTime_step hstart
                    (evalsToInTime_trans hl1 (evalsToInTime_step hstep1 hl2))
                  exact evalsToInTime_mono hchain (by
                    simp only [List.length_cons] at hlt1 ⊢
                    nlinarith)
              | some p2 =>
                  rw [hp2] at hl2
                  rcases p2 with ⟨l2, r2⟩
                  simp only [Option.bind_some] at hl2 ⊢
                  have hlt2 := parseLiteral_length_lt hp2
                  have hstep2 : tm.step
                      ⟨some .restoreW, ⟨1,
                        evalLiteral (fun v => w.getD v false) l1 ||
                          evalLiteral (fun v => w.getD v false) l2,
                        l2.sign, false, none, none⟩, mkS [] r2 w [] []⟩ =
                      some ⟨some .readSign, ⟨2,
                        evalLiteral (fun v => w.getD v false) l1 ||
                          evalLiteral (fun v => w.getD v false) l2,
                        l2.sign, false, none, none⟩, mkS [] r2 w [] []⟩ := by
                    simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil,
                      List.tail_nil, Option.isSome_none, cond_false, hupd_wb]
                    rfl
                  have hl3 := hreadLit l2.sign r2 w 2
                    (evalLiteral (fun v => w.getD v false) l1 ||
                      evalLiteral (fun v => w.getD v false) l2)
                  cases hp3 : parseLiteral r2 with
                  | none =>
                      rw [hp3] at hl3
                      simp only [Option.map_none]
                      have hchain := evalsToInTime_step hstart
                        (evalsToInTime_trans hl1
                          (evalsToInTime_step hstep1
                            (evalsToInTime_trans hl2 (evalsToInTime_step hstep2 hl3))))
                      exact evalsToInTime_mono hchain (by
                        simp only [List.length_cons] at hlt1 ⊢
                        nlinarith)
                  | some p3 =>
                      rw [hp3] at hl3
                      rcases p3 with ⟨l3, r3⟩
                      simp only [Option.map_some] at hl3 ⊢
                      have hlt3 := parseLiteral_length_lt hp3
                      set csat3 := evalClause3 (fun v => w.getD v false) ⟨l1, l2, l3⟩
                      cases hcs : csat3 with
                      | false =>
                          have hstep3 : tm.step
                              ⟨some .restoreW, ⟨2, csat3, l3.sign, false, none, none⟩,
                                mkS [] r3 w [] []⟩ =
                              some ⟨some .clearAll, { v3Init with res := false },
                                mkS [] r3 w [] []⟩ := by
                            rw [hcs]
                            simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS,
                              List.head?_nil, List.tail_nil, Option.isSome_none, cond_false,
                              hupd_wb]
                            rfl
                          have hchain := evalsToInTime_step hstart
                            (evalsToInTime_trans hl1
                              (evalsToInTime_step hstep1
                                (evalsToInTime_trans hl2
                                  (evalsToInTime_step hstep2
                                    (evalsToInTime_trans hl3
                                      (evalsToInTime_step hstep3 (hclear false r3 w [])))))))
                          simp only [Bool.false_and]
                          exact evalsToInTime_mono hchain (by
                            simp only [List.length_cons, List.length_nil] at hlt1 ⊢
                            nlinarith)
                      | true =>
                          have hstep3 : tm.step
                              ⟨some .restoreW, ⟨2, csat3, l3.sign, false, none, none⟩,
                                mkS [] r3 w [] []⟩ =
                              some ⟨some .clauseStart, v3Init, mkS [] r3 w [] []⟩ := by
                            rw [hcs]
                            simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS,
                              List.head?_nil, List.tail_nil, Option.isSome_none, cond_false,
                              hupd_wb]
                            rfl
                          have hlt_n : r3.length < n := by
                            simp only [List.length_cons] at hn hlt1; omega
                          have hrec := ih r3.length hlt_n r3 rfl w
                          have hchain := evalsToInTime_step hstart
                            (evalsToInTime_trans hl1
                              (evalsToInTime_step hstep1
                                (evalsToInTime_trans hl2
                                  (evalsToInTime_step hstep2
                                    (evalsToInTime_trans hl3
                                      (evalsToInTime_step hstep3 hrec))))))
                          simp only [Bool.true_and]
                          exact evalsToInTime_mono hchain (by
                            simp only [List.length_cons] at hlt1 ⊢
                            have hdiff : r3.length + 6 + l1.var + l2.var + l3.var ≤ bs.length + 1 := by
                              omega
                            nlinarith)
  exact
    { tm := tm
      inputAlphabet := Equiv.refl (Option Bool)
      outputAlphabet := Equiv.refl Bool
      time := Polynomial.X * Polynomial.X + Polynomial.C 16 * Polynomial.X + Polynomial.C 12
      outputsFun := fun ⟨x, w⟩ => by
        have hinit : initList tm (List.map (Equiv.refl (Option Bool)).invFun (encPairRaw (x, w))) =
            ⟨some .splitX, v3Init, mkS (x.map some ++ none :: w.map some) [] [] [] []⟩ := by
          change initList tm (List.map id (encPairRaw (x, w))) = _
          rw [List.map_id]
          unfold initList encPairRaw
          simp only [List.append_assoc, List.singleton_append]
          congr 1; funext k; cases k <;> rfl
        have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode (sat3Verif (x, w)))) =
            ⟨none, v3Init, mkS [] [] [] [] [sat3Verif (x, w)]⟩ := by
          change haltList tm (List.map id [sat3Verif (x, w)]) = _
          rw [List.map_id]
          unfold haltList; congr 1; funext k; cases k <;> rfl
        have h1 := hsplitX x (w.map some) []
        have h2 := hrevX x.reverse [] (w.map some)
        have h3 := hsplitW w x []
        have h4 := hrevW w.reverse x []
        have h5 := hloopAux x.length x rfl w
        simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h1 h2 h3 h4
        have hchain := evalsToInTime_trans (evalsToInTime_trans
          (evalsToInTime_trans (evalsToInTime_trans h1 h2) h3) h4) h5
        rw [← hinit, ← hhalt] at hchain
        have hlen : (encPairRaw (x, w)).length = x.length + w.length + 1 := by
          simp [encPairRaw]; omega
        exact evalsToInTime_mono hchain (by
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
            hlen]
          nlinarith) }

/-- **Concrete NP Membership of `3-SAT`:** `SAT3Lang ∈ ComplexityTheory.NP`. -/
theorem sat3_mem_NP : SAT3Lang ∈ NP := by
  refine ⟨Polynomial.X, sat3Verif, decodePairRawTM.comp sat3VerifRawTM, fun x => ?_⟩
  rw [SAT3Lang_eq_true_iff]
  constructor
  · rintro ⟨φ, hdec, a, hsat⟩
    let w : List Bool := List.ofFn fun i : Fin x.length => a i.val
    refine ⟨w, by simp [w], ?_⟩
    unfold sat3Verif
    rw [hdec]
    dsimp only
    have hvars := decodeCNF3_var_lt hdec
    have hagree : ∀ v < x.length, w.getD v false = a v := by
      intro v hv
      simp [w, List.getD_eq_getElem?_getD, hv]
    rw [evalCNF3_agree hvars hagree]
    exact hsat
  · rintro ⟨w, _, hverif⟩
    unfold sat3Verif at hverif
    dsimp only at hverif
    cases hdec : decodeCNF3 x with
    | none => simp [hdec] at hverif
    | some φ =>
        rw [hdec] at hverif
        exact ⟨φ, rfl, fun v => w.getD v false, hverif⟩

/-! ### Concrete NP Membership of General `SAT` (`sat_mem_NP`) -/

private inductive VLabel
  | splitX | revX | splitW | revW | clauseStart | tagStep | readSign | readVar | restoreW | clearAll
  deriving DecidableEq

private instance : Fintype VLabel where
  elems := {.splitX, .revX, .splitW, .revW, .clauseStart, .tagStep, .readSign, .readVar,
    .restoreW, .clearAll}
  complete := by intro l; cases l <;> simp

private structure VState where
  clauseSat : Bool
  litSign : Bool
  res : Bool
  tmpOpt : Option (Option Bool)
  tmpBool : Option Bool
  deriving DecidableEq

private instance : Fintype VState :=
  Fintype.ofEquiv (Bool × Bool × Bool × Option (Option Bool) × Option Bool)
    { toFun := fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩
      invFun := fun s => ⟨s.clauseSat, s.litSign, s.res, s.tmpOpt, s.tmpBool⟩
      left_inv := fun ⟨_, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _⟩ => rfl }

private def vInit : VState := ⟨false, false, false, none, none⟩

/-- Polynomial-time `FinTM2` computing `satVerif` on `encPairRaw (x, w)`. -/
private noncomputable def satVerifRawTM :
    TM2ComputableInPolyTime encPairRaw (bitEncode : Bool → List Bool) satVerif := by
  let tm : FinTM2 :=
    { K := V3Stack
      k₀ := .inp
      k₁ := .out
      Γ := V3Γ
      Λ := VLabel
      main := .splitX
      σ := VState
      initialState := vInit
      m := fun
        | .splitX =>
            .pop .inp (fun s o => { s with tmpOpt := o })
              (.branch (fun s => match s.tmpOpt with | some (some _) => true | _ => false)
                (.push .wBak (fun s => (s.tmpOpt.join).getD false)
                  (.load (fun _ => vInit) (.goto fun _ => .splitX)))
                (.load (fun _ => vInit) (.goto fun _ => .revX)))
        | .revX =>
            .pop .wBak (fun s o => { s with tmpBool := o })
              (.branch (fun s => s.tmpBool.isSome)
                (.push .xStk (fun s => s.tmpBool.getD false)
                  (.load (fun _ => vInit) (.goto fun _ => .revX)))
                (.load (fun _ => vInit) (.goto fun _ => .splitW)))
        | .splitW =>
            .pop .inp (fun s o => { s with tmpOpt := o })
              (.branch (fun s => match s.tmpOpt with | some (some _) => true | _ => false)
                (.push .wBak (fun s => (s.tmpOpt.join).getD false)
                  (.load (fun _ => vInit) (.goto fun _ => .splitW)))
                (.load (fun _ => vInit) (.goto fun _ => .revW)))
        | .revW =>
            .pop .wBak (fun s o => { s with tmpBool := o })
              (.branch (fun s => s.tmpBool.isSome)
                (.push .wStk (fun s => s.tmpBool.getD false)
                  (.load (fun _ => vInit) (.goto fun _ => .revW)))
                (.load (fun _ => vInit) (.goto fun _ => .clauseStart)))
        | .clauseStart =>
            .peek .xStk (fun s o => { s with tmpBool := o })
              (.branch (fun s => s.tmpBool.isSome)
                (.load (fun _ => { vInit with clauseSat := false })
                  (.goto fun _ => .tagStep))
                (.load (fun _ => { vInit with res := true })
                  (.goto fun _ => .clearAll)))
        | .tagStep =>
            .pop .xStk (fun s o => { s with tmpBool := o })
              (.branch (fun s => s.tmpBool == some true)
                (.load (fun s => { s with tmpBool := none }) (.goto fun _ => .readSign))
                (.branch (fun s => s.tmpBool == some false)
                  (.branch (fun s => s.clauseSat)
                    (.load (fun _ => vInit) (.goto fun _ => .clauseStart))
                    (.load (fun _ => { vInit with res := false })
                      (.goto fun _ => .clearAll)))
                  (.load (fun _ => { vInit with res := false })
                    (.goto fun _ => .clearAll))))
        | .readSign =>
            .pop .xStk (fun s o => { s with tmpBool := o })
              (.branch (fun s => s.tmpBool.isSome)
                (.load (fun s => { s with litSign := s.tmpBool.getD false, tmpBool := none })
                  (.goto fun _ => .readVar))
                (.load (fun _ => { vInit with res := false })
                  (.goto fun _ => .clearAll)))
        | .readVar =>
            .pop .xStk (fun s o => { s with tmpBool := o })
              (.branch (fun s => s.tmpBool == some true)
                (.pop .wStk (fun s o => { s with tmpBool := o })
                  (.branch (fun s => s.tmpBool.isSome)
                    (.push .wBak (fun s => s.tmpBool.getD false)
                      (.load (fun s => { s with tmpBool := none }) (.goto fun _ => .readVar)))
                    (.load (fun s => { s with tmpBool := none }) (.goto fun _ => .readVar))))
                (.branch (fun s => s.tmpBool == some false)
                  (.peek .wStk (fun s o =>
                    { s with
                      clauseSat := s.clauseSat || (o.getD false == s.litSign)
                      tmpBool := none })
                    (.goto fun _ => .restoreW))
                  (.load (fun _ => { vInit with res := false })
                    (.goto fun _ => .clearAll))))
        | .restoreW =>
            .pop .wBak (fun s o => { s with tmpBool := o })
              (.branch (fun s => s.tmpBool.isSome)
                (.push .wStk (fun s => s.tmpBool.getD false)
                  (.load (fun s => { s with tmpBool := none }) (.goto fun _ => .restoreW)))
                (.load (fun s => { s with tmpBool := none }) (.goto fun _ => .tagStep)))
        | .clearAll =>
            .pop .xStk (fun s o => { s with tmpBool := o })
              (.branch (fun s => s.tmpBool.isSome)
                (.load (fun s => { s with tmpBool := none }) (.goto fun _ => .clearAll))
                (.pop .wStk (fun s o => { s with tmpBool := o })
                  (.branch (fun s => s.tmpBool.isSome)
                    (.load (fun s => { s with tmpBool := none }) (.goto fun _ => .clearAll))
                    (.pop .wBak (fun s o => { s with tmpBool := o })
                      (.branch (fun s => s.tmpBool.isSome)
                        (.load (fun s => { s with tmpBool := none }) (.goto fun _ => .clearAll))
                        (.push .out (fun s => s.res)
                          (.load (fun _ => vInit) .halt))))))) }
  let mkS : List (Option Bool) → List Bool → List Bool → List Bool → List Bool →
      ∀ k : V3Stack, List (V3Γ k)
    | a, _, _, _, _, .inp => a
    | _, b, _, _, _, .xStk => b
    | _, _, c, _, _, .wStk => c
    | _, _, _, d, _, .wBak => d
    | _, _, _, _, e, .out => e
  have hupd_inp : ∀ a a' b c d e, Function.update (mkS a b c d e) .inp a' = mkS a' b c d e := by
    intro a a' b c d e; funext k; cases k <;> rfl
  have hupd_x : ∀ a b b' c d e, Function.update (mkS a b c d e) .xStk b' = mkS a b' c d e := by
    intro a b b' c d e; funext k; cases k <;> rfl
  have hupd_w : ∀ a b c c' d e, Function.update (mkS a b c d e) .wStk c' = mkS a b c' d e := by
    intro a b c c' d e; funext k; cases k <;> rfl
  have hupd_wb : ∀ a b c d d' e, Function.update (mkS a b c d e) .wBak d' = mkS a b c d' e := by
    intro a b c d d' e; funext k; cases k <;> rfl
  have hupd_out : ∀ a b c d e e', Function.update (mkS a b c d e) .out e' = mkS a b c d e' := by
    intro a b c d e e'; funext k; cases k <;> rfl
  have hclear : ∀ (r : Bool) (xs ws wb : List Bool),
      EvalsToInTime tm.step
        ⟨some .clearAll, { vInit with res := r }, mkS [] xs ws wb []⟩
        (some ⟨none, vInit, mkS [] [] [] [] [r]⟩)
        (xs.length + ws.length + wb.length + 1) := by
    intro r xs
    induction xs with
    | nil =>
        intro ws
        induction ws with
        | nil =>
            intro wb
            induction wb with
            | nil =>
                have hstep : tm.step ⟨some .clearAll, { vInit with res := r }, mkS [] [] [] [] []⟩ =
                    some ⟨none, vInit, mkS [] [] [] [] [r]⟩ := by
                  simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil,
                    List.tail_nil, Option.isSome_none, cond_false, hupd_x, hupd_w, hupd_wb,
                    hupd_out]
                  rfl
                exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
            | cons b wb ih =>
                have hstep : tm.step ⟨some .clearAll, { vInit with res := r }, mkS [] [] [] (b :: wb) []⟩ =
                    some ⟨some .clearAll, { vInit with res := r }, mkS [] [] [] wb []⟩ := by
                  simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil,
                    List.tail_nil, List.head?_cons, List.tail_cons, Option.isSome_none,
                    Option.isSome_some, cond_false, cond_true, hupd_x, hupd_w, hupd_wb]
                  rfl
                exact evalsToInTime_mono (evalsToInTime_step hstep ih)
                  (by simp only [List.length_cons]; omega)
        | cons b ws ih =>
            intro wb
            have hstep : tm.step ⟨some .clearAll, { vInit with res := r }, mkS [] [] (b :: ws) wb []⟩ =
                some ⟨some .clearAll, { vInit with res := r }, mkS [] [] ws wb []⟩ := by
              simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil,
                List.tail_nil, List.head?_cons, List.tail_cons, Option.isSome_none,
                Option.isSome_some, cond_false, cond_true, hupd_x, hupd_w]
              rfl
            exact evalsToInTime_mono (evalsToInTime_step hstep (ih wb))
              (by simp only [List.length_cons]; omega)
    | cons b xs ih =>
        intro ws wb
        have hstep : tm.step ⟨some .clearAll, { vInit with res := r }, mkS [] (b :: xs) ws wb []⟩ =
            some ⟨some .clearAll, { vInit with res := r }, mkS [] xs ws wb []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, hupd_x]
          rfl
        exact evalsToInTime_mono (evalsToInTime_step hstep (ih ws wb))
          (by simp only [List.length_cons]; omega)
  have hsplitX : ∀ (x : List Bool) (rest : List (Option Bool)) (acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .splitX, vInit, mkS (x.map some ++ none :: rest) [] [] acc []⟩
        (some ⟨some .revX, vInit, mkS rest [] [] (x.reverse ++ acc) []⟩)
        (x.length + 1) := by
    intro x
    induction x with
    | nil =>
        intro rest acc
        have hstep : tm.step ⟨some .splitX, vInit, mkS (none :: rest) [] [] acc []⟩ =
            some ⟨some .revX, vInit, mkS rest [] [] acc []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            hupd_inp]
          rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b x ih =>
        intro rest acc
        have hstep : tm.step ⟨some .splitX, vInit, mkS (some b :: (x.map some ++ none :: rest)) [] [] acc []⟩ =
            some ⟨some .splitX, vInit, mkS (x.map some ++ none :: rest) [] [] (b :: acc) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            hupd_inp, hupd_wb]
          rfl
        have hrest := ih rest (b :: acc)
        have hrev : x.reverse ++ b :: acc = (b :: x).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hrevX : ∀ (s acc : List Bool) (rest : List (Option Bool)),
      EvalsToInTime tm.step
        ⟨some .revX, vInit, mkS rest acc [] s []⟩
        (some ⟨some .splitW, vInit, mkS rest (s.reverse ++ acc) [] [] []⟩)
        (s.length + 1) := by
    intro s
    induction s with
    | nil =>
        intro acc rest
        have hstep : tm.step ⟨some .revX, vInit, mkS rest acc [] [] []⟩ =
            some ⟨some .splitW, vInit, mkS rest acc [] [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, hupd_wb]
          rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b s ih =>
        intro acc rest
        have hstep : tm.step ⟨some .revX, vInit, mkS rest acc [] (b :: s) []⟩ =
            some ⟨some .revX, vInit, mkS rest (b :: acc) [] s []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, hupd_wb, hupd_x]
          rfl
        have hrest := ih (b :: acc) rest
        have hrev : s.reverse ++ b :: acc = (b :: s).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hsplitW : ∀ (w x acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .splitW, vInit, mkS (w.map some) x [] acc []⟩
        (some ⟨some .revW, vInit, mkS [] x [] (w.reverse ++ acc) []⟩)
        (w.length + 1) := by
    intro w
    induction w with
    | nil =>
        intro x acc
        have hstep : tm.step ⟨some .splitW, vInit, mkS [] x [] acc []⟩ =
            some ⟨some .revW, vInit, mkS [] x [] acc []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            hupd_inp]
          rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b w ih =>
        intro x acc
        have hstep : tm.step ⟨some .splitW, vInit, mkS (some b :: w.map some) x [] acc []⟩ =
            some ⟨some .splitW, vInit, mkS (w.map some) x [] (b :: acc) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            hupd_inp, hupd_wb]
          rfl
        have hrest := ih x (b :: acc)
        have hrev : w.reverse ++ b :: acc = (b :: w).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hrevW : ∀ (s x acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .revW, vInit, mkS [] x acc s []⟩
        (some ⟨some .clauseStart, vInit, mkS [] x (s.reverse ++ acc) [] []⟩)
        (s.length + 1) := by
    intro s
    induction s with
    | nil =>
        intro x acc
        have hstep : tm.step ⟨some .revW, vInit, mkS [] x acc [] []⟩ =
            some ⟨some .clauseStart, vInit, mkS [] x acc [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, hupd_wb]
          rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b s ih =>
        intro x acc
        have hstep : tm.step ⟨some .revW, vInit, mkS [] x acc (b :: s) []⟩ =
            some ⟨some .revW, vInit, mkS [] x (b :: acc) s []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, hupd_wb, hupd_w]
          rfl
        have hrest := ih x (b :: acc)
        have hrev : s.reverse ++ b :: acc = (b :: s).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hrestore : ∀ (wb xs ws : List Bool) (csat lsign : Bool),
      EvalsToInTime tm.step
        ⟨some .restoreW, ⟨csat, lsign, false, none, none⟩, mkS [] xs ws wb []⟩
        (some ⟨some .tagStep, ⟨csat, lsign, false, none, none⟩,
          mkS [] xs (wb.reverse ++ ws) [] []⟩)
        (wb.length + 1) := by
    intro wb
    induction wb with
    | nil =>
        intro xs ws csat lsign
        have hstep : tm.step
            ⟨some .restoreW, ⟨csat, lsign, false, none, none⟩, mkS [] xs ws [] []⟩ =
            some ⟨some .tagStep, ⟨csat, lsign, false, none, none⟩, mkS [] xs ws [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, hupd_wb]
          rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b wb ih =>
        intro xs ws csat lsign
        have hstep : tm.step
            ⟨some .restoreW, ⟨csat, lsign, false, none, none⟩, mkS [] xs ws (b :: wb) []⟩ =
            some ⟨some .restoreW, ⟨csat, lsign, false, none, none⟩, mkS [] xs (b :: ws) wb []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, hupd_wb, hupd_w]
          rfl
        have hrest := ih xs (b :: ws) csat lsign
        have hrev : wb.reverse ++ b :: ws = (b :: wb).reverse ++ ws := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hreadVar : ∀ (xs ws wb : List Bool) (csat lsign : Bool),
      match parseUnaryNat xs with
      | none =>
          EvalsToInTime tm.step
            ⟨some .readVar, ⟨csat, lsign, false, none, none⟩, mkS [] xs ws wb []⟩
            (some ⟨none, vInit, mkS [] [] [] [] [false]⟩)
            (xs.length + ws.length + wb.length + 2)
      | some (v, rest) =>
          EvalsToInTime tm.step
            ⟨some .readVar, ⟨csat, lsign, false, none, none⟩, mkS [] xs ws wb []⟩
            (some ⟨some .restoreW,
              ⟨csat || (ws.getD v false == lsign), lsign, false, none, none⟩,
              mkS [] rest (ws.drop v) ((ws.take v).reverse ++ wb) []⟩)
            (v + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro ws wb csat lsign
        simp only [parseUnaryNat]
        have hstep : tm.step
            ⟨some .readVar, ⟨csat, lsign, false, none, none⟩, mkS [] [] ws wb []⟩ =
            some ⟨some .clearAll, { vInit with res := false }, mkS [] [] ws wb []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            hupd_x]
          rfl
        exact evalsToInTime_mono (evalsToInTime_step hstep (hclear false [] ws wb))
          (by simp only [List.length_nil]; omega)
    | cons b xs ih =>
        intro ws wb csat lsign
        cases b with
        | false =>
            simp only [parseUnaryNat, List.drop_zero, List.take_zero, List.reverse_nil,
              List.nil_append]
            have hstep : tm.step
                ⟨some .readVar, ⟨csat, lsign, false, none, none⟩,
                  mkS [] (false :: xs) ws wb []⟩ =
                some ⟨some .restoreW,
                  ⟨csat || (ws.head?.getD false == lsign), lsign, false, none, none⟩,
                  mkS [] xs ws wb []⟩ := by
              simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons,
                List.tail_cons, hupd_x]
              rfl
            have h0 : ws.head?.getD false = ws.getD 0 false := by cases ws <;> rfl
            rw [h0] at hstep
            exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
        | true =>
            simp only [parseUnaryNat]
            cases ws with
            | nil =>
                have hstep : tm.step
                    ⟨some .readVar, ⟨csat, lsign, false, none, none⟩,
                      mkS [] (true :: xs) [] wb []⟩ =
                    some ⟨some .readVar, ⟨csat, lsign, false, none, none⟩,
                      mkS [] xs [] wb []⟩ := by
                  simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons,
                    List.tail_cons, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false,
                    hupd_x, hupd_w]
                  rfl
                have hih := ih [] wb csat lsign
                cases hp : parseUnaryNat xs with
                | none =>
                    rw [hp] at hih
                    simp only [Option.map_none]
                    exact evalsToInTime_mono (evalsToInTime_step hstep hih)
                      (by simp only [List.length_cons, List.length_nil]; omega)
                | some p =>
                    rw [hp] at hih
                    rcases p with ⟨v, rest⟩
                    simp only [Option.map_some, List.drop_nil, List.take_nil, List.reverse_nil,
                      List.nil_append] at hih ⊢
                    exact evalsToInTime_step hstep hih
            | cons w0 ws' =>
                have hstep : tm.step
                    ⟨some .readVar, ⟨csat, lsign, false, none, none⟩,
                      mkS [] (true :: xs) (w0 :: ws') wb []⟩ =
                    some ⟨some .readVar, ⟨csat, lsign, false, none, none⟩,
                      mkS [] xs ws' (w0 :: wb) []⟩ := by
                  simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons,
                    List.tail_cons, Option.isSome_some, cond_true, Option.getD_some,
                    hupd_x, hupd_w, hupd_wb]
                  rfl
                have hih := ih ws' (w0 :: wb) csat lsign
                cases hp : parseUnaryNat xs with
                | none =>
                    rw [hp] at hih
                    simp only [Option.map_none]
                    exact evalsToInTime_mono (evalsToInTime_step hstep hih)
                      (by simp only [List.length_cons]; omega)
                | some p =>
                    rw [hp] at hih
                    rcases p with ⟨v, rest⟩
                    simp only [Option.map_some, List.drop_succ_cons, List.take_succ_cons,
                      List.reverse_cons, List.append_assoc, List.singleton_append,
                      List.getD_cons_succ] at hih ⊢
                    exact evalsToInTime_step hstep hih
  have hclauseAux : ∀ (n : ℕ) (xs : List Bool), xs.length = n → ∀ (w : List Bool) (csat lsign : Bool),
      match parseClause xs with
      | none =>
          EvalsToInTime tm.step
            ⟨some .tagStep, ⟨csat, lsign, false, none, none⟩, mkS [] xs w [] []⟩
            (some ⟨none, vInit, mkS [] [] [] [] [false]⟩)
            (xs.length * (w.length + 6) + w.length + 5)
      | some (c, rest) =>
          if csat || evalClause (fun v => w.getD v false) c then
            EvalsToInTime tm.step
              ⟨some .tagStep, ⟨csat, lsign, false, none, none⟩, mkS [] xs w [] []⟩
              (some ⟨some .clauseStart, vInit, mkS [] rest w [] []⟩)
              ((xs.length - rest.length) * (w.length + 6))
          else
            EvalsToInTime tm.step
              ⟨some .tagStep, ⟨csat, lsign, false, none, none⟩, mkS [] xs w [] []⟩
              (some ⟨none, vInit, mkS [] [] [] [] [false]⟩)
              (xs.length * (w.length + 6) + w.length + 5) := fun n =>
    Nat.strongRecOn n fun n ih xs hn w csat lsign => by
      cases xs with
      | nil =>
          simp only [parseClause]
          have hstep : tm.step
              ⟨some .tagStep, ⟨csat, lsign, false, none, none⟩, mkS [] [] w [] []⟩ =
              some ⟨some .clearAll, { vInit with res := false }, mkS [] [] w [] []⟩ := by
            simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil,
              List.tail_nil, hupd_x]
            rfl
          exact evalsToInTime_mono (evalsToInTime_step hstep (hclear false [] w []))
            (by simp only [List.length_nil]; omega)
      | cons b bs =>
          cases b with
          | false =>
              have hp : parseClause (false :: bs) = some ([], bs) := rfl
              rw [hp]
              simp only [evalClause, List.any_nil, Bool.or_false]
              cases csat with
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have hstep : tm.step
                      ⟨some .tagStep, ⟨false, lsign, false, none, none⟩,
                        mkS [] (false :: bs) w [] []⟩ =
                      some ⟨some .clearAll, { vInit with res := false }, mkS [] bs w [] []⟩ := by
                    simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons,
                      List.tail_cons, hupd_x]
                    rfl
                  exact evalsToInTime_mono (evalsToInTime_step hstep (hclear false bs w []))
                    (by simp only [List.length_cons, List.length_nil]; nlinarith)
              | true =>
                  simp only [↓reduceIte]
                  have hstep : tm.step
                      ⟨some .tagStep, ⟨true, lsign, false, none, none⟩,
                        mkS [] (false :: bs) w [] []⟩ =
                      some ⟨some .clauseStart, vInit, mkS [] bs w [] []⟩ := by
                    simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons,
                      List.tail_cons, hupd_x]
                    rfl
                  exact evalsToInTime_mono (evalsToInTime_step hstep (EvalsToInTime.refl _ _))
                    (by simp only [List.length_cons, Nat.add_sub_cancel_left, one_mul]; omega)
          | true =>
              rw [parseClause_cons_true]
              have htag : tm.step
                  ⟨some .tagStep, ⟨csat, lsign, false, none, none⟩,
                    mkS [] (true :: bs) w [] []⟩ =
                  some ⟨some .readSign, ⟨csat, lsign, false, none, none⟩, mkS [] bs w [] []⟩ := by
                simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons,
                  List.tail_cons, hupd_x]
                rfl
              cases bs with
              | nil =>
                  simp only [parseLiteral, Option.bind_none]
                  have hs2 : tm.step
                      ⟨some .readSign, ⟨csat, lsign, false, none, none⟩, mkS [] [] w [] []⟩ =
                      some ⟨some .clearAll, { vInit with res := false }, mkS [] [] w [] []⟩ := by
                    simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil,
                      List.tail_nil, Option.isSome_none, cond_false, hupd_x]
                    rfl
                  exact evalsToInTime_mono
                    (evalsToInTime_step htag (evalsToInTime_step hs2 (hclear false [] w [])))
                    (by simp only [List.length_cons, List.length_nil]; nlinarith)
              | cons s bs' =>
                  simp only [parseLiteral]
                  have hs2 : tm.step
                      ⟨some .readSign, ⟨csat, lsign, false, none, none⟩,
                        mkS [] (s :: bs') w [] []⟩ =
                      some ⟨some .readVar, ⟨csat, s, false, none, none⟩, mkS [] bs' w [] []⟩ := by
                    simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons,
                      List.tail_cons, Option.isSome_some, cond_true, Option.getD_some, hupd_x]
                    rfl
                  have hrv := hreadVar bs' w [] csat s
                  cases hu : parseUnaryNat bs' with
                  | none =>
                      rw [hu] at hrv
                      simp only [Option.map_none, Option.bind_none]
                      exact evalsToInTime_mono
                        (evalsToInTime_step htag (evalsToInTime_step hs2 hrv))
                        (by simp only [List.length_cons, List.length_nil]; nlinarith)
                  | some p =>
                      rw [hu] at hrv
                      rcases p with ⟨v, r1⟩
                      simp only [Option.map_some, Option.bind_some, List.append_nil] at hrv ⊢
                      have hltU := parseUnaryNat_length_lt hu
                      have hrest := hrestore (w.take v).reverse r1 (w.drop v)
                        (csat || (w.getD v false == s)) s
                      rw [reverse_take_append_drop] at hrest
                      have hlt_n : r1.length < n := by
                        simp only [List.length_cons] at hn; omega
                      have hrec := ih r1.length hlt_n r1 rfl w (csat || (w.getD v false == s)) s
                      have hpref_steps := evalsToInTime_step htag
                        (evalsToInTime_step hs2 (evalsToInTime_trans hrv hrest))
                      have htake : (w.take v).reverse.length ≤ w.length := by simp
                      cases hpc : parseClause r1 with
                      | none =>
                          rw [hpc] at hrec
                          dsimp only at hrec
                          simp only [Option.map_none]
                          exact evalsToInTime_mono (evalsToInTime_trans hpref_steps hrec) (by
                            simp only [List.length_cons]
                            have hdiff : r1.length + v + 3 ≤ bs'.length + 2 := by omega
                            nlinarith)
                      | some q =>
                          rw [hpc] at hrec
                          rcases q with ⟨ls, r2⟩
                          dsimp only at hrec
                          simp only [Option.map_some]
                          have hlt2 := (parseClauseAux_var_lt hpc).1
                          have hbool : (csat || evalClause (fun k => w.getD k false) (⟨v, s⟩ :: ls)) =
                              ((csat || (w.getD v false == s)) ||
                                evalClause (fun k => w.getD k false) ls) := by
                            simp [evalClause, evalLiteral, Bool.or_assoc]
                          rw [hbool]
                          split_ifs at hrec ⊢ with hsat
                          · exact evalsToInTime_mono (evalsToInTime_trans hpref_steps hrec) (by
                              simp only [List.length_cons]
                              have h1 : bs'.length + 2 - r2.length ≥ (r1.length - r2.length) + v + 3 := by
                                omega
                              nlinarith)
                          · exact evalsToInTime_mono (evalsToInTime_trans hpref_steps hrec) (by
                              simp only [List.length_cons]
                              have h1 : r1.length + v + 3 ≤ bs'.length + 2 := by omega
                              nlinarith)
  have hloopAux : ∀ (n : ℕ) (xs : List Bool), xs.length = n → ∀ (w : List Bool),
      EvalsToInTime tm.step
        ⟨some .clauseStart, vInit, mkS [] xs w [] []⟩
        (some ⟨none, vInit, mkS [] [] [] [] [satVerif (xs, w)]⟩)
        (xs.length * (w.length + 8) + w.length + 6) := fun n =>
    Nat.strongRecOn n fun n ih xs hn w => by
      cases xs with
      | nil =>
          rw [satVerif_nil]
          have hstep : tm.step ⟨some .clauseStart, vInit, mkS [] [] w [] []⟩ =
              some ⟨some .clearAll, { vInit with res := true }, mkS [] [] w [] []⟩ := by
            simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil,
              Option.isSome_none, cond_false]
            rfl
          exact evalsToInTime_mono (evalsToInTime_step hstep (hclear true [] w []))
            (by simp only [List.length_nil]; omega)
      | cons b bs =>
          rw [satVerif_cons]
          have hstart : tm.step ⟨some .clauseStart, vInit, mkS [] (b :: bs) w [] []⟩ =
              some ⟨some .tagStep, ⟨false, false, false, none, none⟩,
                mkS [] (b :: bs) w [] []⟩ := by
            simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons,
              Option.isSome_some, cond_true]
            rfl
          have hc := hclauseAux (b :: bs).length (b :: bs) rfl w false false
          cases hpc : parseClause (b :: bs) with
          | none =>
              rw [hpc] at hc
              dsimp only at hc ⊢
              exact evalsToInTime_mono (evalsToInTime_step hstart hc)
                (by simp only [List.length_cons]; nlinarith)
          | some p =>
              rw [hpc] at hc
              rcases p with ⟨c, rest⟩
              dsimp only at hc ⊢
              simp only [Bool.false_or] at hc
              have hlt := (parseClauseAux_var_lt hpc).1
              cases hsat : evalClause (fun v => w.getD v false) c with
              | false =>
                  rw [hsat] at hc
                  simp only [Bool.false_eq_true, ↓reduceIte] at hc
                  rw [Bool.false_and]
                  exact evalsToInTime_mono (evalsToInTime_step hstart hc)
                    (by simp only [List.length_cons]; nlinarith)
              | true =>
                  rw [hsat] at hc
                  simp only [↓reduceIte] at hc
                  rw [Bool.true_and]
                  have hlt_n : rest.length < n := by omega
                  have hrec := ih rest.length hlt_n rest rfl w
                  exact evalsToInTime_mono
                    (evalsToInTime_step hstart (evalsToInTime_trans hc hrec))
                    (by
                      simp only [List.length_cons] at hlt ⊢
                      have hsub : (bs.length + 1 - rest.length) + rest.length = bs.length + 1 := by
                        omega
                      nlinarith)
  exact
    { tm := tm
      inputAlphabet := Equiv.refl (Option Bool)
      outputAlphabet := Equiv.refl Bool
      time := Polynomial.X * Polynomial.X + Polynomial.C 14 * Polynomial.X + Polynomial.C 12
      outputsFun := fun ⟨x, w⟩ => by
        have hinit : initList tm (List.map (Equiv.refl (Option Bool)).invFun (encPairRaw (x, w))) =
            ⟨some .splitX, vInit, mkS (x.map some ++ none :: w.map some) [] [] [] []⟩ := by
          change initList tm (List.map id (encPairRaw (x, w))) = _
          rw [List.map_id]
          unfold initList encPairRaw
          simp only [List.append_assoc, List.singleton_append]
          congr 1; funext k; cases k <;> rfl
        have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode (satVerif (x, w)))) =
            ⟨none, vInit, mkS [] [] [] [] [satVerif (x, w)]⟩ := by
          change haltList tm (List.map id [satVerif (x, w)]) = _
          rw [List.map_id]
          unfold haltList; congr 1; funext k; cases k <;> rfl
        have h1 := hsplitX x (w.map some) []
        have h2 := hrevX x.reverse [] (w.map some)
        have h3 := hsplitW w x []
        have h4 := hrevW w.reverse x []
        have h5 := hloopAux x.length x rfl w
        simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h1 h2 h3 h4
        have hchain := evalsToInTime_trans (evalsToInTime_trans
          (evalsToInTime_trans (evalsToInTime_trans h1 h2) h3) h4) h5
        rw [← hinit, ← hhalt] at hchain
        have hlen : (encPairRaw (x, w)).length = x.length + w.length + 1 := by
          simp [encPairRaw]; omega
        exact evalsToInTime_mono hchain (by
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
            hlen]
          nlinarith) }

/-- **Concrete NP Membership of General `SAT`:** `SATLang ∈ ComplexityTheory.NP`. -/
theorem sat_mem_NP : SATLang ∈ NP := by
  refine ⟨Polynomial.X, satVerif, decodePairRawTM.comp satVerifRawTM, fun x => ?_⟩
  rw [SATLang_eq_true_iff]
  constructor
  · rintro ⟨φ, hdec, a, hsat⟩
    let w : List Bool := List.ofFn fun i : Fin x.length => a i.val
    refine ⟨w, by simp [w], ?_⟩
    unfold satVerif
    rw [hdec]
    dsimp only
    have hvars := decodeCNF_var_lt hdec
    rw [evalCNF_eq_true_iff] at hsat ⊢
    intro c hc
    have hc_sat := hsat c hc
    unfold evalClause at hc_sat ⊢
    rw [List.any_eq_true] at hc_sat ⊢
    rcases hc_sat with ⟨l, hl, hl_true⟩
    refine ⟨l, hl, ?_⟩
    have hlt := hvars c hc l hl
    have hget : w.getD l.var false = a l.var := by
      simp [w, List.getD_eq_getElem?_getD, hlt]
    rw [evalLiteral, hget]
    exact hl_true
  · rintro ⟨w, _, hverif⟩
    unfold satVerif at hverif
    dsimp only at hverif
    cases hdec : decodeCNF x with
    | none => simp [hdec] at hverif
    | some φ =>
        rw [hdec] at hverif
        exact ⟨φ, rfl, fun v => w.getD v false, hverif⟩

/-! ### Concrete Polynomial-Time Karp Reduction `SAT3Lang ≤_p SATLang` -/

/-- Embed a 3-CNF formula directly into a general CNF formula. -/
def cnf3ToCNF (φ : CNF3) : CNF :=
  φ.map fun c => [c.l1, c.l2, c.l3]

lemma evalCNF_cnf3ToCNF (a : ℕ → Bool) (φ : CNF3) :
    evalCNF a (cnf3ToCNF φ) = evalCNF3 a φ := by
  induction φ with
  | nil => rfl
  | cons c φ ih =>
      simp only [cnf3ToCNF, List.map_cons, evalCNF_cons, evalCNF3_cons] at ih ⊢
      rw [ih]
      congr 1
      simp [evalClause, evalClause3, Bool.or_assoc]

/-- Bitstring-level Karp reduction `SAT3Lang → SATLang`: translates valid `encodeCNF3 φ` into
`encodeCNF (cnf3ToCNF φ)` and sends malformed bitstrings to `[false] = encodeCNF [[]]`. -/
def sat3ToSatBytes (bs : List Bool) : List Bool :=
  match decodeCNF3 bs with
  | some φ => encodeCNF (cnf3ToCNF φ)
  | none => [false]

private inductive T3Label | clauseStart | readSign | readVar | revOut | failClear deriving DecidableEq
private instance : Fintype T3Label where
  elems := {.clauseStart, .readSign, .readVar, .revOut, .failClear}
  complete := by intro l; cases l <;> simp

private structure T3State where
  litIdx : Fin 3
  tmp : Option Bool
  deriving DecidableEq

private instance : Fintype T3State :=
  Fintype.ofEquiv (Fin 3 × Option Bool)
    { toFun := fun ⟨a, b⟩ => ⟨a, b⟩
      invFun := fun s => ⟨s.litIdx, s.tmp⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

private def t3Init : T3State := ⟨0, none⟩

private noncomputable def sat3ToSatTM : TM2ComputableInPolyTime id id sat3ToSatBytes := by
  let tm : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 2
      Γ := fun _ => Bool
      Λ := T3Label
      main := .clauseStart
      σ := T3State
      initialState := t3Init
      m := fun
        | .clauseStart =>
            .peek 0 (fun s o => { s with tmp := o })
              (.branch (fun s => s.tmp.isSome)
                (.load (fun _ => ⟨0, none⟩) (.goto fun _ => .readSign))
                (.load (fun _ => t3Init) (.goto fun _ => .revOut)))
        | .readSign =>
            .pop 0 (fun s o => { s with tmp := o })
              (.branch (fun s => s.tmp.isSome)
                (.push 1 (fun _ => true)
                  (.push 1 (fun s => s.tmp.getD false)
                    (.load (fun s => { s with tmp := none }) (.goto fun _ => .readVar))))
                (.load (fun _ => t3Init) (.goto fun _ => .failClear)))
        | .readVar =>
            .pop 0 (fun s o => { s with tmp := o })
              (.branch (fun s => s.tmp == some true)
                (.push 1 (fun _ => true)
                  (.load (fun s => { s with tmp := none }) (.goto fun _ => .readVar)))
                (.branch (fun s => s.tmp == some false)
                  (.push 1 (fun _ => false)
                    (.branch (fun s => s.litIdx == 0)
                      (.load (fun _ => ⟨1, none⟩) (.goto fun _ => .readSign))
                      (.branch (fun s => s.litIdx == 1)
                        (.load (fun _ => ⟨2, none⟩) (.goto fun _ => .readSign))
                        (.push 1 (fun _ => false)
                          (.load (fun _ => t3Init) (.goto fun _ => .clauseStart))))))
                  (.load (fun _ => t3Init) (.goto fun _ => .failClear))))
        | .revOut =>
            .pop 1 (fun s o => { s with tmp := o })
              (.branch (fun s => s.tmp.isSome)
                (.push 2 (fun s => s.tmp.getD false)
                  (.load (fun _ => t3Init) (.goto fun _ => .revOut)))
                (.load (fun _ => t3Init) .halt))
        | .failClear =>
            .pop 0 (fun s o => { s with tmp := o })
              (.branch (fun s => s.tmp.isSome)
                (.load (fun _ => t3Init) (.goto fun _ => .failClear))
                (.pop 1 (fun s o => { s with tmp := o })
                  (.branch (fun s => s.tmp.isSome)
                    (.load (fun _ => t3Init) (.goto fun _ => .failClear))
                    (.push 2 (fun _ => false) (.load (fun _ => t3Init) .halt))))) }
  let mkS : List Bool → List Bool → List Bool → ∀ k : Fin 3, List Bool
    | a, _, _, 0 => a
    | _, b, _, 1 => b
    | _, _, c, 2 => c
  have hupd0 : ∀ a a' b c, Function.update (mkS a b c) 0 a' = mkS a' b c := by
    intro a a' b c; funext k; fin_cases k <;> rfl
  have hupd1 : ∀ a b b' c, Function.update (mkS a b c) 1 b' = mkS a b' c := by
    intro a b b' c; funext k; fin_cases k <;> rfl
  have hupd2 : ∀ a b c c', Function.update (mkS a b c) 2 c' = mkS a b c' := by
    intro a b c c'; funext k; fin_cases k <;> rfl
  have hrevOut : ∀ (s1 acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .revOut, t3Init, mkS [] s1 acc⟩
        (some ⟨none, t3Init, mkS [] [] (s1.reverse ++ acc)⟩)
        (s1.length + 1) := by
    intro s1
    induction s1 with
    | nil =>
        intro acc
        have hstep : tm.step ⟨some .revOut, t3Init, mkS [] [] acc⟩ =
            some ⟨none, t3Init, mkS [] [] acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, hupd1]
          rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b s1 ih =>
        intro acc
        have hstep : tm.step ⟨some .revOut, t3Init, mkS [] (b :: s1) acc⟩ =
            some ⟨some .revOut, t3Init, mkS [] s1 (b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, hupd1, hupd2]
          rfl
        have hrest := ih (b :: acc)
        have hrev : s1.reverse ++ b :: acc = (b :: s1).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hfail : ∀ (s0 s1 : List Bool),
      EvalsToInTime tm.step
        ⟨some .failClear, t3Init, mkS s0 s1 []⟩
        (some ⟨none, t3Init, mkS [] [] [false]⟩)
        (s0.length + s1.length + 1) := by
    intro s0
    induction s0 with
    | nil =>
        intro s1
        induction s1 with
        | nil =>
            have hstep : tm.step ⟨some .failClear, t3Init, mkS [] [] []⟩ =
                some ⟨none, t3Init, mkS [] [] [false]⟩ := by
              simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
                Option.isSome_none, cond_false, hupd0, hupd1, hupd2]
              rfl
            exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
        | cons b s1 ih =>
            have hstep : tm.step ⟨some .failClear, t3Init, mkS [] (b :: s1) []⟩ =
                some ⟨some .failClear, t3Init, mkS [] s1 []⟩ := by
              simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
                List.head?_cons, List.tail_cons, Option.isSome_none, Option.isSome_some,
                cond_false, cond_true, hupd0, hupd1]
              rfl
            exact evalsToInTime_mono (evalsToInTime_step hstep ih)
              (by simp only [List.length_cons]; omega)
    | cons b s0 ih =>
        intro s1
        have hstep : tm.step ⟨some .failClear, t3Init, mkS (b :: s0) s1 []⟩ =
            some ⟨some .failClear, t3Init, mkS s0 s1 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, hupd0]
          rfl
        exact evalsToInTime_mono (evalsToInTime_step hstep (ih s1))
          (by simp only [List.length_cons]; omega)
  have hreadVar : ∀ (xs acc : List Bool) (idx : Fin 3),
      match parseUnaryNat xs with
      | none =>
          EvalsToInTime tm.step
            ⟨some .readVar, ⟨idx, none⟩, mkS xs acc []⟩
            (some ⟨none, t3Init, mkS [] [] [false]⟩)
            (2 * xs.length + acc.length + 2)
      | some (v, rest) =>
          let nextCfg : tm.Cfg :=
            if idx = 0 then ⟨some .readSign, ⟨1, none⟩,
              mkS rest (false :: List.replicate v true ++ acc) []⟩
            else if idx = 1 then ⟨some .readSign, ⟨2, none⟩,
              mkS rest (false :: List.replicate v true ++ acc) []⟩
            else ⟨some .clauseStart, t3Init,
              mkS rest (false :: false :: List.replicate v true ++ acc) []⟩
          EvalsToInTime tm.step
            ⟨some .readVar, ⟨idx, none⟩, mkS xs acc []⟩
            (some nextCfg)
            (v + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro acc idx
        simp only [parseUnaryNat]
        have hstep : tm.step ⟨some .readVar, ⟨idx, none⟩, mkS [] acc []⟩ =
            some ⟨some .failClear, t3Init, mkS [] acc []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            hupd0]
          rfl
        exact evalsToInTime_mono (evalsToInTime_step hstep (hfail [] acc))
          (by simp only [List.length_nil]; omega)
    | cons b xs ih =>
        intro acc idx
        cases b with
        | false =>
            simp only [parseUnaryNat, List.replicate_zero]
            match idx with
            | ⟨0, _⟩ =>
                have hstep : tm.step ⟨some .readVar, ⟨⟨0, by decide⟩, none⟩, mkS (false :: xs) acc []⟩ =
                    some ⟨some .readSign, ⟨1, none⟩, mkS xs (false :: acc) []⟩ := by
                  simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons,
                    List.tail_cons, hupd0, hupd1]
                  rfl
                exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
            | ⟨1, _⟩ =>
                have hstep : tm.step ⟨some .readVar, ⟨⟨1, by decide⟩, none⟩, mkS (false :: xs) acc []⟩ =
                    some ⟨some .readSign, ⟨2, none⟩, mkS xs (false :: acc) []⟩ := by
                  simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons,
                    List.tail_cons, hupd0, hupd1]
                  rfl
                exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
            | ⟨2, _⟩ =>
                have hstep : tm.step ⟨some .readVar, ⟨⟨2, by decide⟩, none⟩, mkS (false :: xs) acc []⟩ =
                    some ⟨some .clauseStart, t3Init, mkS xs (false :: false :: acc) []⟩ := by
                  simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons,
                    List.tail_cons, hupd0, hupd1]
                  rfl
                exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
        | true =>
            simp only [parseUnaryNat]
            have hstep : tm.step ⟨some .readVar, ⟨idx, none⟩, mkS (true :: xs) acc []⟩ =
                some ⟨some .readVar, ⟨idx, none⟩, mkS xs (true :: acc) []⟩ := by
              simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons,
                List.tail_cons, hupd0, hupd1]
              rfl
            have hih := ih (true :: acc) idx
            cases hu : parseUnaryNat xs with
            | none =>
                rw [hu] at hih
                simp only [Option.map_none]
                exact evalsToInTime_mono (evalsToInTime_step hstep hih)
                  (by simp only [List.length_cons]; omega)
            | some p =>
                rw [hu] at hih
                rcases p with ⟨v, rest⟩
                simp only [Option.map_some]
                have hrep : List.replicate v true ++ true :: acc =
                    List.replicate (v + 1) true ++ acc := by
                  rw [List.replicate_succ', List.append_assoc, List.singleton_append]
                have hrep1 : false :: List.replicate v true ++ true :: acc =
                    false :: List.replicate (v + 1) true ++ acc := by
                  simpa [List.cons_append] using congrArg (false :: ·) hrep
                have hrep2 : false :: false :: List.replicate v true ++ true :: acc =
                    false :: false :: List.replicate (v + 1) true ++ acc := by
                  simpa [List.cons_append] using congrArg (false :: ·) hrep1
                dsimp only at hih ⊢
                rw [hrep1, hrep2] at hih
                exact evalsToInTime_step hstep hih
  have hreadLit : ∀ (xs acc : List Bool) (idx : Fin 3),
      match parseLiteral xs with
      | none =>
          EvalsToInTime tm.step
            ⟨some .readSign, ⟨idx, none⟩, mkS xs acc []⟩
            (some ⟨none, t3Init, mkS [] [] [false]⟩)
            (2 * xs.length + acc.length + 5)
      | some (l, rest) =>
          let encRev := (true :: encodeLiteral l).reverse
          let nextCfg : tm.Cfg :=
            if idx = 0 then ⟨some .readSign, ⟨1, none⟩, mkS rest (encRev ++ acc) []⟩
            else if idx = 1 then ⟨some .readSign, ⟨2, none⟩, mkS rest (encRev ++ acc) []⟩
            else ⟨some .clauseStart, t3Init, mkS rest (false :: encRev ++ acc) []⟩
          EvalsToInTime tm.step
            ⟨some .readSign, ⟨idx, none⟩, mkS xs acc []⟩
            (some nextCfg)
            (l.var + 2) := by
    intro xs acc idx
    cases xs with
    | nil =>
        simp only [parseLiteral]
        have hstep : tm.step ⟨some .readSign, ⟨idx, none⟩, mkS [] acc []⟩ =
            some ⟨some .failClear, t3Init, mkS [] acc []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, hupd0]
          rfl
        exact evalsToInTime_mono (evalsToInTime_step hstep (hfail [] acc))
          (by simp only [List.length_nil]; omega)
    | cons s xs' =>
        simp only [parseLiteral]
        have hstep : tm.step ⟨some .readSign, ⟨idx, none⟩, mkS (s :: xs') acc []⟩ =
            some ⟨some .readVar, ⟨idx, none⟩, mkS xs' (s :: true :: acc) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, hupd0, hupd1]
          rfl
        have hrv := hreadVar xs' (s :: true :: acc) idx
        cases hu : parseUnaryNat xs' with
        | none =>
            rw [hu] at hrv
            simp only [Option.map_none]
            exact evalsToInTime_mono (evalsToInTime_step hstep hrv)
              (by simp only [List.length_cons]; omega)
        | some p =>
            rw [hu] at hrv
            rcases p with ⟨v, rest⟩
            simp only [Option.map_some]
            have hrev : (true :: encodeLiteral ⟨v, s⟩).reverse ++ acc =
                false :: List.replicate v true ++ s :: true :: acc := by
              simp [encodeLiteral, List.append_assoc]
            have hrev2 : false :: (true :: encodeLiteral ⟨v, s⟩).reverse ++ acc =
                false :: false :: List.replicate v true ++ s :: true :: acc := by
              simpa [List.cons_append] using congrArg (false :: ·) hrev
            dsimp only at hrv ⊢
            rw [hrev, hrev2]
            exact evalsToInTime_step hstep hrv
  have hloopAux : ∀ (n : ℕ) (xs : List Bool), xs.length = n → ∀ (acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .clauseStart, t3Init, mkS xs acc []⟩
        (some ⟨none, t3Init, mkS [] [] (match decodeCNF3 xs with
          | some φ => acc.reverse ++ encodeCNF (cnf3ToCNF φ)
          | none => [false])⟩)
        (6 * xs.length + acc.length + 5) := fun n =>
    Nat.strongRecOn n fun n ih xs hn acc => by
      cases xs with
      | nil =>
          have hd : decodeCNF3 [] = some [] := rfl
          rw [hd]
          dsimp only
          have hstep : tm.step ⟨some .clauseStart, t3Init, mkS [] acc []⟩ =
              some ⟨some .revOut, t3Init, mkS [] acc []⟩ := by
            simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil,
              Option.isSome_none, cond_false]
            rfl
          have hrev := hrevOut acc []
          have hnil : acc.reverse ++ encodeCNF (cnf3ToCNF []) = acc.reverse ++ [] := rfl
          rw [hnil]
          exact evalsToInTime_mono (evalsToInTime_step hstep hrev)
            (by simp only [List.length_nil]; omega)
      | cons b bs =>
          rw [decodeCNF3_cons]
          unfold parseClause3
          have hstart : tm.step ⟨some .clauseStart, t3Init, mkS (b :: bs) acc []⟩ =
              some ⟨some .readSign, ⟨0, none⟩, mkS (b :: bs) acc []⟩ := by
            simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons,
              Option.isSome_some, cond_true]
            rfl
          have hl1 := hreadLit (b :: bs) acc 0
          cases hp1 : parseLiteral (b :: bs) with
          | none =>
              rw [hp1] at hl1
              simp only [Option.bind_none]
              exact evalsToInTime_mono (evalsToInTime_step hstart hl1)
                (by simp only [List.length_cons]; omega)
          | some p1 =>
              rw [hp1] at hl1
              rcases p1 with ⟨l1, r1⟩
              simp only [Option.bind_some, ↓reduceIte] at hl1 ⊢
              have hlt1 := parseLiteral_length_lt hp1
              let acc1 := (true :: encodeLiteral l1).reverse ++ acc
              have hl2 := hreadLit r1 acc1 1
              cases hp2 : parseLiteral r1 with
              | none =>
                  rw [hp2] at hl2
                  simp only [Option.bind_none]
                  have hlen1 : acc1.length = l1.var + 3 + acc.length := by
                    simp [acc1, length_encodeLiteral]; omega
                  exact evalsToInTime_mono
                    (evalsToInTime_step hstart (evalsToInTime_trans hl1 hl2))
                    (by simp only [List.length_cons] at hlt1 ⊢; omega)
              | some p2 =>
                  rw [hp2] at hl2
                  rcases p2 with ⟨l2, r2⟩
                  simp only [Option.bind_some, Fin.one_eq_zero_iff, ↓reduceIte] at hl2 ⊢
                  have hlt2 := parseLiteral_length_lt hp2
                  let acc2 := (true :: encodeLiteral l2).reverse ++ acc1
                  have hl3 := hreadLit r2 acc2 2
                  cases hp3 : parseLiteral r2 with
                  | none =>
                      rw [hp3] at hl3
                      simp only [Option.map_none, Option.bind_none]
                      have hlen2 : acc2.length = l2.var + 3 + (l1.var + 3 + acc.length) := by
                        simp [acc2, acc1, length_encodeLiteral]; omega
                      exact evalsToInTime_mono
                        (evalsToInTime_step hstart
                          (evalsToInTime_trans hl1 (evalsToInTime_trans hl2 hl3)))
                        (by simp only [List.length_cons] at hlt1 ⊢; omega)
                  | some p3 =>
                      rw [hp3] at hl3
                      rcases p3 with ⟨l3, r3⟩
                      simp only [Option.map_some, Option.bind_some] at hl3 ⊢
                      have hlt3 := parseLiteral_length_lt hp3
                      have hneq20 : ¬((2 : Fin 3) = 0) := by decide
                      have hneq21 : ¬((2 : Fin 3) = 1) := by decide
                      simp only [hneq20, hneq21, ↓reduceIte] at hl3
                      let acc3 := false :: (true :: encodeLiteral l3).reverse ++ acc2
                      have hlt_n : r3.length < n := by
                        simp only [List.length_cons] at hn hlt1; omega
                      have hrec := ih r3.length hlt_n r3 rfl acc3
                      have hlen3 : acc3.length =
                          l3.var + l2.var + l1.var + 10 + acc.length := by
                        simp [acc3, acc2, acc1, length_encodeLiteral]; omega
                      have hchain := evalsToInTime_step hstart
                        (evalsToInTime_trans hl1
                          (evalsToInTime_trans hl2 (evalsToInTime_trans hl3 hrec)))
                      have hchain' := evalsToInTime_mono (m₂ := 6 * (b :: bs).length + acc.length + 5)
                        hchain (by simp only [List.length_cons] at hlt1 ⊢; omega)
                      cases hd : decodeCNF3 r3 with
                      | none =>
                          rw [hd] at hchain'
                          exact hchain'
                      | some φ =>
                          rw [hd] at hchain'
                          dsimp only at hchain'
                          simp only [Option.map_some]
                          have heq : acc3.reverse ++ encodeCNF (cnf3ToCNF φ) =
                              acc.reverse ++ encodeCNF (cnf3ToCNF (⟨l1, l2, l3⟩ :: φ)) := by
                            simp only [acc3, acc2, acc1, cnf3ToCNF, List.map_cons, encodeCNF,
                              List.flatten_cons, encodeClause, List.reverse_cons,
                              List.reverse_append, List.reverse_reverse, List.append_assoc,
                              List.cons_append, List.nil_append]
                          rw [heq] at hchain'
                          exact hchain'
  exact
    { tm := tm
      inputAlphabet := Equiv.refl Bool
      outputAlphabet := Equiv.refl Bool
      time := Polynomial.C 6 * Polynomial.X + Polynomial.C 5
      outputsFun := fun bs => by
        have hinit : initList tm (List.map (Equiv.refl Bool).invFun bs) =
            ⟨some .clauseStart, t3Init, mkS bs [] []⟩ := by
          change initList tm (List.map id bs) = _
          rw [List.map_id]
          unfold initList; congr 1; funext k; fin_cases k <;> rfl
        have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (sat3ToSatBytes bs)) =
            ⟨none, t3Init, mkS [] [] (sat3ToSatBytes bs)⟩ := by
          change haltList tm (List.map id (sat3ToSatBytes bs)) = _
          rw [List.map_id]
          unfold haltList; congr 1; funext k; fin_cases k <;> rfl
        have hrun := hloopAux bs.length bs rfl []
        have hout : (match decodeCNF3 bs with
            | some φ => ([] : List Bool).reverse ++ encodeCNF (cnf3ToCNF φ)
            | none => [false]) = sat3ToSatBytes bs := by
          unfold sat3ToSatBytes
          cases decodeCNF3 bs <;> simp
        rw [hout, ← hinit, ← hhalt] at hrun
        exact evalsToInTime_mono hrun (by simp) }

/-- Concrete polynomial-time Karp reduction from `3-SAT` to `SAT`. -/
theorem sat3_reduces_to_sat : PolyTimeKarpReduces SAT3Lang SATLang := by
  refine ⟨sat3ToSatBytes, ⟨sat3ToSatTM⟩, fun x => ?_⟩
  rw [SAT3Lang_eq_true_iff, SATLang_eq_true_iff]
  unfold sat3ToSatBytes
  cases hdec : decodeCNF3 x with
  | none =>
      have hfalse : decodeCNF [false] = some [[]] := by
        simpa [encodeCNF, encodeClause] using decodeCNF_encodeCNF [[]]
      simp [hfalse, SatisfiableCNF, evalClause]
  | some φ =>
      rw [decodeCNF_encodeCNF]
      simp only [Option.some.injEq, exists_eq_left', SatisfiableCNF3, SatisfiableCNF,
        evalCNF_cnf3ToCNF]

end NPMembership

/-! ## Section 5: Atomic Micro-Step Semantics for `FinTM2` -/

section MicroSemantics

private local instance (M : FinTM2) : Fintype M.K := M.kFin
private local instance (M : FinTM2) : Fintype M.Λ := M.ΛFin
private local instance (M : FinTM2) : Fintype M.σ := M.σFin

/-- Number of AST nodes in a `TM2.Stmt`. Always strictly positive. -/
private def stmtSize {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtSize q
  | .peek _ _ q => 1 + stmtSize q
  | .pop _ _ q => 1 + stmtSize q
  | .load _ q => 1 + stmtSize q
  | .branch _ q₁ q₂ => 1 + stmtSize q₁ + stmtSize q₂
  | .goto _ => 1
  | .halt => 1

private lemma stmtSize_pos {K : Type} {Γ : K → Type} {Λ σ : Type} (q : TM2.Stmt Γ Λ σ) :
    0 < stmtSize q := by
  cases q <;> simp [stmtSize]

/-- Preorder lookup of sub-statement at index `i` inside `root`. -/
private def stmtAt {K : Type} {Γ : K → Type} {Λ σ : Type} :
    TM2.Stmt Γ Λ σ → ℕ → TM2.Stmt Γ Λ σ
  | q, 0 => q
  | .push _ _ q, i + 1 => stmtAt q i
  | .peek _ _ q, i + 1 => stmtAt q i
  | .pop _ _ q, i + 1 => stmtAt q i
  | .load _ q, i + 1 => stmtAt q i
  | .branch _ q₁ q₂, i + 1 =>
      if i < stmtSize q₁ then stmtAt q₁ i else stmtAt q₂ (i - stmtSize q₁)
  | .goto _, _ + 1 => .halt
  | .halt, _ + 1 => .halt

private lemma stmtAt_bounds {K : Type} {Γ : K → Type} {Λ σ : Type}
    (root : TM2.Stmt Γ Λ σ) :
    ∀ i, i < stmtSize root → i + stmtSize (stmtAt root i) ≤ stmtSize root := by
  induction root with
  | push _ _ q ih =>
      intro i hi
      cases i with
      | zero => simp [stmtAt]
      | succ i =>
          simp only [stmtSize, stmtAt] at hi ⊢
          have := ih i (by omega)
          omega
  | peek _ _ q ih =>
      intro i hi
      cases i with
      | zero => simp [stmtAt]
      | succ i =>
          simp only [stmtSize, stmtAt] at hi ⊢
          have := ih i (by omega)
          omega
  | pop _ _ q ih =>
      intro i hi
      cases i with
      | zero => simp [stmtAt]
      | succ i =>
          simp only [stmtSize, stmtAt] at hi ⊢
          have := ih i (by omega)
          omega
  | load _ q ih =>
      intro i hi
      cases i with
      | zero => simp [stmtAt]
      | succ i =>
          simp only [stmtSize, stmtAt] at hi ⊢
          have := ih i (by omega)
          omega
  | branch _ q₁ q₂ ih₁ ih₂ =>
      intro i hi
      cases i with
      | zero => simp [stmtAt]
      | succ i =>
          simp only [stmtSize, stmtAt] at hi ⊢
          split_ifs with h1
          · have := ih₁ i h1; omega
          · have := ih₂ (i - stmtSize q₁) (by omega); omega
  | goto _ =>
      intro i hi
      cases i with
      | zero => simp [stmtAt]
      | succ i => simp [stmtSize] at hi
  | halt =>
      intro i hi
      cases i with
      | zero => simp [stmtAt]
      | succ i => simp [stmtSize] at hi

/-- Maximum AST size across all labels of a `FinTM2`. -/
private def maxStmtSize (M : FinTM2) : ℕ :=
  Finset.univ.sup fun lab : M.Λ => stmtSize (M.m lab)

private lemma stmtSize_le_maxStmtSize (M : FinTM2) (lab : M.Λ) :
    stmtSize (M.m lab) ≤ maxStmtSize M :=
  Finset.le_sup (f := fun l : M.Λ => stmtSize (M.m l)) (Finset.mem_univ lab)

private lemma maxStmtSize_pos (M : FinTM2) : 0 < maxStmtSize M :=
  lt_of_lt_of_le (stmtSize_pos (M.m M.main)) (stmtSize_le_maxStmtSize M M.main)

/-- Finite symbolic stack alphabet for an arbitrary `FinTM2`: either an initial input bit
or a value pushed at program point `(lab, idx)` from finite state `v`. -/
private inductive MTok (M : FinTM2)
  | input (b : Bool)
  | pushed (lab : M.Λ) (idx : Fin (stmtSize (M.m lab))) (v : M.σ)

private noncomputable instance (M : FinTM2) : Fintype (MTok M) :=
  Fintype.ofEquiv (Bool ⊕ ((Σ lab : M.Λ, Fin (stmtSize (M.m lab))) × M.σ))
    { toFun := fun
        | .inl b => .input b
        | .inr (⟨lab, idx⟩, v) => .pushed lab idx v
      invFun := fun
        | .input b => .inl b
        | .pushed lab idx v => .inr (⟨lab, idx⟩, v)
      left_inv := fun
        | .inl _ => rfl
        | .inr (⟨_, _⟩, _) => rfl
      right_inv := fun
        | .input _ => rfl
        | .pushed _ _ _ => rfl }

/-- Decode a symbolic token `MTok M` on stack `k` back into `Option (M.Γ k)`. -/
private def decodeMTok {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) (k : M.K) :
    MTok M → Option (M.Γ k)
  | .input b => if h : k = M.k₀ then some (h ▸ inpA.invFun b) else none
  | .pushed lab idx v =>
      match stmtAt (M.m lab) idx.val with
      | .push k' f _ => if h : k = k' then some (h ▸ f v) else none
      | _ => none

/-- Decode a whole list of symbolic tokens on stack `k`. -/
private def decodeMTokList {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) (k : M.K) :
    List (MTok M) → Option (List (M.Γ k))
  | [] => some []
  | t :: ts =>
      (decodeMTok inpA k t).bind fun g =>
        (decodeMTokList inpA k ts).map (g :: ·)

private lemma decodeMTokList_head? {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) (k : M.K)
    {ts : List (MTok M)} {real : List (M.Γ k)}
    (h : decodeMTokList inpA k ts = some real) :
    ts.head?.bind (decodeMTok inpA k) = real.head? := by
  cases ts with
  | nil =>
      simp only [decodeMTokList, Option.some.injEq] at h
      subst h; rfl
  | cons t ts' =>
      simp only [decodeMTokList, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      rcases h with ⟨g, hg, ⟨gs, _, hEq⟩⟩
      subst hEq
      simp [hg]

private lemma decodeMTokList_tail {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) (k : M.K)
    {ts : List (MTok M)} {real : List (M.Γ k)}
    (h : decodeMTokList inpA k ts = some real) :
    decodeMTokList inpA k ts.tail = some real.tail := by
  cases ts with
  | nil =>
      simp only [decodeMTokList, Option.some.injEq] at h
      subst h; rfl
  | cons t ts' =>
      simp only [decodeMTokList, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      rcases h with ⟨g, _, ⟨gs, hgs, hEq⟩⟩
      subst hEq
      exact hgs

private lemma decodeMTokList_inputs {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) (bs : List Bool) :
    decodeMTokList inpA M.k₀ (bs.map MTok.input) = some (bs.map inpA.invFun) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      simp [decodeMTokList, decodeMTok, ih]

/-- Finite micro program counter: `none` when halted, `some ⟨lab, idx⟩` at sub-statement `idx`. -/
private abbrev MicroPC (M : FinTM2) := Option (Σ lab : M.Λ, Fin (stmtSize (M.m lab)))

/-- Finite micro head state `(pc, v)`. -/
private abbrev MicroHead (M : FinTM2) := MicroPC M × M.σ

/-- Atomic micro-step action induced by a head state `h : MicroHead M`. -/
private inductive MicroAction (M : FinTM2)
  | stay (next : MicroHead M)
  | push (k : M.K) (tok : MTok M) (next : MicroHead M)
  | peek (k : M.K) (next : Option (MTok M) → MicroHead M)
  | pop (k : M.K) (next : Option (MTok M) → MicroHead M)

/-- Determine the single atomic action for head state `h`. -/
private def microAction {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) : MicroHead M → MicroAction M
  | (none, v) => .stay (none, v)
  | (some ⟨lab, idx⟩, v) =>
      let hbd := stmtAt_bounds (M.m lab) idx.val idx.isLt
      match hq : stmtAt (M.m lab) idx.val with
      | .push k _ q =>
          have hlt : idx.val + 1 < stmtSize (M.m lab) := by
            rw [hq] at hbd; simp only [stmtSize] at hbd; have := stmtSize_pos q; omega
          .push k (.pushed lab idx v) (some ⟨lab, ⟨idx.val + 1, hlt⟩⟩, v)
      | .peek k f q =>
          have hlt : idx.val + 1 < stmtSize (M.m lab) := by
            rw [hq] at hbd; simp only [stmtSize] at hbd; have := stmtSize_pos q; omega
          .peek k fun o => (some ⟨lab, ⟨idx.val + 1, hlt⟩⟩, f v (o.bind (decodeMTok inpA k)))
      | .pop k f q =>
          have hlt : idx.val + 1 < stmtSize (M.m lab) := by
            rw [hq] at hbd; simp only [stmtSize] at hbd; have := stmtSize_pos q; omega
          .pop k fun o => (some ⟨lab, ⟨idx.val + 1, hlt⟩⟩, f v (o.bind (decodeMTok inpA k)))
      | .load f q =>
          have hlt : idx.val + 1 < stmtSize (M.m lab) := by
            rw [hq] at hbd; simp only [stmtSize] at hbd; have := stmtSize_pos q; omega
          .stay (some ⟨lab, ⟨idx.val + 1, hlt⟩⟩, f v)
      | .branch f q₁ q₂ =>
          have hlt1 : idx.val + 1 < stmtSize (M.m lab) := by
            rw [hq] at hbd; simp only [stmtSize] at hbd
            have := stmtSize_pos q₁; have := stmtSize_pos q₂; omega
          have hlt2 : idx.val + 1 + stmtSize q₁ < stmtSize (M.m lab) := by
            rw [hq] at hbd; simp only [stmtSize] at hbd
            have := stmtSize_pos q₂; omega
          if f v then .stay (some ⟨lab, ⟨idx.val + 1, hlt1⟩⟩, v)
          else .stay (some ⟨lab, ⟨idx.val + 1 + stmtSize q₁, hlt2⟩⟩, v)
      | .goto f =>
          .stay (some ⟨f v, ⟨0, stmtSize_pos (M.m (f v))⟩⟩, v)
      | .halt =>
          .stay (none, v)

/-- Micro-machine configuration over symbolic stacks. -/
private structure MicroCfg (M : FinTM2) where
  head : MicroHead M
  stk : M.K → List (MTok M)

/-- Execute one atomic micro-step. -/
private def microStep {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) (c : MicroCfg M) : MicroCfg M :=
  match microAction inpA c.head with
  | .stay next => ⟨next, c.stk⟩
  | .push k tok next => ⟨next, Function.update c.stk k (tok :: c.stk k)⟩
  | .peek k next => ⟨next (c.stk k).head?, c.stk⟩
  | .pop k next => ⟨next (c.stk k).head?, Function.update c.stk k (c.stk k).tail⟩

private lemma microStep_stk_length_le {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool)
    (c : MicroCfg M) (k : M.K) :
    ((microStep inpA c).stk k).length ≤ (c.stk k).length + 1 := by
  unfold microStep
  cases microAction inpA c.head with
  | stay _ => simp
  | push k' tok _ =>
      dsimp only
      by_cases hk : k = k'
      · subst hk; simp
      · simp [Function.update_of_ne hk]
  | peek _ _ => simp
  | pop k' _ =>
      dsimp only
      by_cases hk : k = k'
      · subst hk; simp only [Function.update_self, List.length_tail]; omega
      · simp [Function.update_of_ne hk]

private lemma microStep_iterate_stk_length_le {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool)
    (c : MicroCfg M) (k : M.K) (t : ℕ) :
    (((microStep inpA)^[t] c).stk k).length ≤ (c.stk k).length + t := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Function.iterate_succ_apply']
      have h1 := microStep_stk_length_le inpA ((microStep inpA)^[t] c) k
      omega

private lemma microStep_halted {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool)
    (v : M.σ) (S : M.K → List (MTok M)) :
    microStep inpA ⟨(none, v), S⟩ = ⟨(none, v), S⟩ := rfl

private lemma microStep_iterate_halted {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool)
    (v : M.σ) (S : M.K → List (MTok M)) (t : ℕ) :
    (microStep inpA)^[t] ⟨(none, v), S⟩ = ⟨(none, v), S⟩ := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih, microStep_halted]

/-- Convert a real `FinTM2` label (`Option M.Λ`) into its entry `MicroPC M`. -/
private def labelToPC {M : FinTM2} : Option M.Λ → MicroPC M
  | none => none
  | some lab => some ⟨lab, ⟨0, stmtSize_pos (M.m lab)⟩⟩

/-- Correspondence between a symbolic `MicroCfg M` and a real `M.Cfg`. -/
private def MicroDecodes {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool)
    (mc : MicroCfg M) (rc : M.Cfg) : Prop :=
  mc.head = (labelToPC rc.l, rc.var) ∧
    ∀ k : M.K, decodeMTokList inpA k (mc.stk k) = some (rc.stk k)

private lemma stmtAt_zero {K : Type} {Γ : K → Type} {Λ σ : Type} (q : TM2.Stmt Γ Λ σ) :
    stmtAt q 0 = q := by
  cases q <;> rfl

/-- Executing a sub-statement `q` embedded at offset `off` inside `M.m lab` takes `s` micro-steps
(`1 ≤ s ≤ stmtSize q`) and agrees with `TM2.stepAux q`. -/
private lemma microRun_agrees_stepAux {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool)
    (lab : M.Λ) (q : TM2.Stmt M.Γ M.Λ M.σ) :
    ∀ (off : ℕ) (_hoff : off + stmtSize q ≤ stmtSize (M.m lab)),
      (∀ j < stmtSize q, stmtAt (M.m lab) (off + j) = stmtAt q j) →
      ∀ (v : M.σ) (mS : M.K → List (MTok M)) (rS : ∀ k : M.K, List (M.Γ k)),
        (∀ k : M.K, decodeMTokList inpA k (mS k) = some (rS k)) →
        ∃ s : ℕ, s ≤ stmtSize q ∧
          MicroDecodes inpA
            ((microStep inpA)^[s] ⟨(some ⟨lab, ⟨off, by have := stmtSize_pos q; omega⟩⟩, v), mS⟩)
            (TM2.stepAux q v rS) := by
  induction q with
  | halt =>
      intro off hoff hemb v mS rS hdec
      have h0 : stmtAt (M.m lab) off = .halt := by
        simpa [stmtAt_zero] using hemb 0 (by simp [stmtSize])
      refine ⟨1, by simp [stmtSize], ?_⟩
      have hact : microAction inpA (some ⟨lab, ⟨off, by have := stmtSize_pos (.halt : TM2.Stmt M.Γ M.Λ M.σ); omega⟩⟩, v) =
          .stay (none, v) := by
        unfold microAction; dsimp only
        split <;> rename_i hq <;> rw [h0] at hq <;> cases hq
      have h1 : microStep inpA ⟨(some ⟨lab, ⟨off, by have := stmtSize_pos (.halt : TM2.Stmt M.Γ M.Λ M.σ); omega⟩⟩, v), mS⟩ =
          ⟨(none, v), mS⟩ := by
        unfold microStep; rw [hact]
      rw [Function.iterate_one, h1]
      exact ⟨rfl, hdec⟩
  | goto f =>
      intro off hoff hemb v mS rS hdec
      have h0 : stmtAt (M.m lab) off = .goto f := by
        simpa [stmtAt_zero] using hemb 0 (by simp [stmtSize])
      refine ⟨1, by simp [stmtSize], ?_⟩
      have hact : microAction inpA (some ⟨lab, ⟨off, by have := stmtSize_pos (.goto f : TM2.Stmt M.Γ M.Λ M.σ); omega⟩⟩, v) =
          .stay (some ⟨f v, ⟨0, stmtSize_pos (M.m (f v))⟩⟩, v) := by
        unfold microAction; dsimp only
        split <;> rename_i hq <;> rw [h0] at hq <;> cases hq
        rfl
      have h1 : microStep inpA ⟨(some ⟨lab, ⟨off, by have := stmtSize_pos (.goto f : TM2.Stmt M.Γ M.Λ M.σ); omega⟩⟩, v), mS⟩ =
          ⟨(some ⟨f v, ⟨0, stmtSize_pos (M.m (f v))⟩⟩, v), mS⟩ := by
        unfold microStep; rw [hact]
      rw [Function.iterate_one, h1]
      exact ⟨rfl, hdec⟩
  | load f q ih =>
      intro off hoff hemb v mS rS hdec
      have h0 : stmtAt (M.m lab) off = .load f q := by
        simpa [stmtAt_zero] using hemb 0 (stmtSize_pos _)
      have hact : microAction inpA (some ⟨lab, ⟨off, by have := stmtSize_pos (.load f q); omega⟩⟩, v) =
          .stay (some ⟨lab, ⟨off + 1, by simp only [stmtSize] at hoff; have := stmtSize_pos q; omega⟩⟩, f v) := by
        unfold microAction; dsimp only
        split <;> rename_i hq <;> rw [h0] at hq <;> cases hq
        rfl
      have h1 : microStep inpA
          ⟨(some ⟨lab, ⟨off, by have := stmtSize_pos (.load f q); omega⟩⟩, v), mS⟩ =
          ⟨(some ⟨lab, ⟨off + 1, by simp only [stmtSize] at hoff; have := stmtSize_pos q; omega⟩⟩,
            f v), mS⟩ := by
        unfold microStep; rw [hact]
      have hemb' : ∀ j < stmtSize q, stmtAt (M.m lab) (off + 1 + j) = stmtAt q j := by
        intro j hj
        have := hemb (j + 1) (by simp only [stmtSize]; omega)
        simpa [stmtAt, Nat.add_assoc, Nat.add_comm 1 j] using this
      obtain ⟨s, hs, hres⟩ := ih (off + 1) (by simp only [stmtSize] at hoff; omega) hemb' (f v) mS rS hdec
      refine ⟨s + 1, by simp only [stmtSize]; omega, ?_⟩
      rw [Function.iterate_succ_apply, h1]
      exact hres
  | push k f q ih =>
      intro off hoff hemb v mS rS hdec
      have h0 : stmtAt (M.m lab) off = .push k f q := by
        simpa [stmtAt_zero] using hemb 0 (stmtSize_pos _)
      let idx : Fin (stmtSize (M.m lab)) := ⟨off, by have := stmtSize_pos (.push k f q); omega⟩
      have hact : microAction inpA (some ⟨lab, idx⟩, v) =
          .push k (.pushed lab idx v)
            (some ⟨lab, ⟨off + 1, by simp only [stmtSize] at hoff; have := stmtSize_pos q; omega⟩⟩, v) := by
        unfold microAction; dsimp only [idx]
        split <;> rename_i hq <;> rw [h0] at hq <;> cases hq
        rfl
      have h1 : microStep inpA ⟨(some ⟨lab, idx⟩, v), mS⟩ =
          ⟨(some ⟨lab, ⟨off + 1, by simp only [stmtSize] at hoff; have := stmtSize_pos q; omega⟩⟩, v),
            Function.update mS k (.pushed lab idx v :: mS k)⟩ := by
        unfold microStep; rw [hact]
      have hdec' : ∀ k' : M.K,
          decodeMTokList inpA k' (Function.update mS k (.pushed lab idx v :: mS k) k') =
            some (Function.update rS k (f v :: rS k) k') := by
        intro k'
        by_cases hk : k' = k
        · subst hk
          simp only [Function.update_self, decodeMTokList, decodeMTok, idx, h0, ↓reduceDIte,
            Option.bind_some, hdec k', Option.map_some]
        · simp [Function.update_of_ne hk, hdec k']
      have hemb' : ∀ j < stmtSize q, stmtAt (M.m lab) (off + 1 + j) = stmtAt q j := by
        intro j hj
        have := hemb (j + 1) (by simp only [stmtSize]; omega)
        simpa [stmtAt, Nat.add_assoc, Nat.add_comm 1 j] using this
      obtain ⟨s, hs, hres⟩ := ih (off + 1) (by simp only [stmtSize] at hoff; omega) hemb' v _ _ hdec'
      refine ⟨s + 1, by simp only [stmtSize]; omega, ?_⟩
      rw [Function.iterate_succ_apply, h1]
      exact hres
  | peek k f q ih =>
      intro off hoff hemb v mS rS hdec
      have h0 : stmtAt (M.m lab) off = .peek k f q := by
        simpa [stmtAt_zero] using hemb 0 (stmtSize_pos _)
      have hhead : (mS k).head?.bind (decodeMTok inpA k) = (rS k).head? :=
        decodeMTokList_head? inpA k (hdec k)
      have hact : microAction inpA (some ⟨lab, ⟨off, by have := stmtSize_pos (.peek k f q); omega⟩⟩, v) =
          .peek k fun o => (some ⟨lab, ⟨off + 1, by simp only [stmtSize] at hoff; have := stmtSize_pos q; omega⟩⟩,
            f v (o.bind (decodeMTok inpA k))) := by
        unfold microAction; dsimp only
        split <;> rename_i hq <;> rw [h0] at hq <;> cases hq
        rfl
      have h1 : microStep inpA
          ⟨(some ⟨lab, ⟨off, by have := stmtSize_pos (.peek k f q); omega⟩⟩, v), mS⟩ =
          ⟨(some ⟨lab, ⟨off + 1, by simp only [stmtSize] at hoff; have := stmtSize_pos q; omega⟩⟩,
            f v (rS k).head?), mS⟩ := by
        unfold microStep; rw [hact]; dsimp only; rw [hhead]
      have hemb' : ∀ j < stmtSize q, stmtAt (M.m lab) (off + 1 + j) = stmtAt q j := by
        intro j hj
        have := hemb (j + 1) (by simp only [stmtSize]; omega)
        simpa [stmtAt, Nat.add_assoc, Nat.add_comm 1 j] using this
      obtain ⟨s, hs, hres⟩ := ih (off + 1) (by simp only [stmtSize] at hoff; omega) hemb' _ mS rS hdec
      refine ⟨s + 1, by simp only [stmtSize]; omega, ?_⟩
      rw [Function.iterate_succ_apply, h1]
      exact hres
  | pop k f q ih =>
      intro off hoff hemb v mS rS hdec
      have h0 : stmtAt (M.m lab) off = .pop k f q := by
        simpa [stmtAt_zero] using hemb 0 (stmtSize_pos _)
      have hhead : (mS k).head?.bind (decodeMTok inpA k) = (rS k).head? :=
        decodeMTokList_head? inpA k (hdec k)
      have hact : microAction inpA (some ⟨lab, ⟨off, by have := stmtSize_pos (.pop k f q); omega⟩⟩, v) =
          .pop k fun o => (some ⟨lab, ⟨off + 1, by simp only [stmtSize] at hoff; have := stmtSize_pos q; omega⟩⟩,
            f v (o.bind (decodeMTok inpA k))) := by
        unfold microAction; dsimp only
        split <;> rename_i hq <;> rw [h0] at hq <;> cases hq
        rfl
      have h1 : microStep inpA
          ⟨(some ⟨lab, ⟨off, by have := stmtSize_pos (.pop k f q); omega⟩⟩, v), mS⟩ =
          ⟨(some ⟨lab, ⟨off + 1, by simp only [stmtSize] at hoff; have := stmtSize_pos q; omega⟩⟩,
            f v (rS k).head?), Function.update mS k (mS k).tail⟩ := by
        unfold microStep; rw [hact]; dsimp only; rw [hhead]
      have hdec' : ∀ k' : M.K,
          decodeMTokList inpA k' (Function.update mS k (mS k).tail k') =
            some (Function.update rS k (rS k).tail k') := by
        intro k'
        by_cases hk : k' = k
        · subst hk
          simp only [Function.update_self]
          exact decodeMTokList_tail inpA k' (hdec k')
        · simp [Function.update_of_ne hk, hdec k']
      have hemb' : ∀ j < stmtSize q, stmtAt (M.m lab) (off + 1 + j) = stmtAt q j := by
        intro j hj
        have := hemb (j + 1) (by simp only [stmtSize]; omega)
        simpa [stmtAt, Nat.add_assoc, Nat.add_comm 1 j] using this
      obtain ⟨s, hs, hres⟩ := ih (off + 1) (by simp only [stmtSize] at hoff; omega) hemb' _ _ _ hdec'
      refine ⟨s + 1, by simp only [stmtSize]; omega, ?_⟩
      rw [Function.iterate_succ_apply, h1]
      exact hres
  | branch f q₁ q₂ ih₁ ih₂ =>
      intro off hoff hemb v mS rS hdec
      have h0 : stmtAt (M.m lab) off = .branch f q₁ q₂ := by
        simpa [stmtAt_zero] using hemb 0 (stmtSize_pos _)
      cases hfv : f v with
      | true =>
          have hact : microAction inpA (some ⟨lab, ⟨off, by have := stmtSize_pos (.branch f q₁ q₂); omega⟩⟩, v) =
              .stay (some ⟨lab, ⟨off + 1, by simp only [stmtSize] at hoff; have := stmtSize_pos q₁; have := stmtSize_pos q₂; omega⟩⟩, v) := by
            unfold microAction; dsimp only
            split <;> rename_i hq <;> rw [h0] at hq <;> cases hq
            simp [hfv]
          have h1 : microStep inpA
              ⟨(some ⟨lab, ⟨off, by have := stmtSize_pos (.branch f q₁ q₂); omega⟩⟩, v), mS⟩ =
              ⟨(some ⟨lab, ⟨off + 1, by simp only [stmtSize] at hoff; have := stmtSize_pos q₁; have := stmtSize_pos q₂; omega⟩⟩, v), mS⟩ := by
            unfold microStep; rw [hact]
          have hemb' : ∀ j < stmtSize q₁, stmtAt (M.m lab) (off + 1 + j) = stmtAt q₁ j := by
            intro j hj
            have := hemb (j + 1) (by simp only [stmtSize]; omega)
            simpa [stmtAt, hj, Nat.add_assoc, Nat.add_comm 1 j] using this
          obtain ⟨s, hs, hres⟩ := ih₁ (off + 1) (by simp only [stmtSize] at hoff; omega) hemb' v mS rS hdec
          refine ⟨s + 1, by simp only [stmtSize]; omega, ?_⟩
          rw [Function.iterate_succ_apply, h1]
          simpa [TM2.stepAux, hfv] using hres
      | false =>
          have hact : microAction inpA (some ⟨lab, ⟨off, by have := stmtSize_pos (.branch f q₁ q₂); omega⟩⟩, v) =
              .stay (some ⟨lab, ⟨off + 1 + stmtSize q₁, by simp only [stmtSize] at hoff; have := stmtSize_pos q₂; omega⟩⟩, v) := by
            unfold microAction; dsimp only
            split <;> rename_i hq <;> rw [h0] at hq <;> cases hq
            simp [hfv]
          have h1 : microStep inpA
              ⟨(some ⟨lab, ⟨off, by have := stmtSize_pos (.branch f q₁ q₂); omega⟩⟩, v), mS⟩ =
              ⟨(some ⟨lab, ⟨off + 1 + stmtSize q₁, by simp only [stmtSize] at hoff; have := stmtSize_pos q₂; omega⟩⟩, v), mS⟩ := by
            unfold microStep; rw [hact]
          have hemb' : ∀ j < stmtSize q₂, stmtAt (M.m lab) (off + 1 + stmtSize q₁ + j) = stmtAt q₂ j := by
            intro j hj
            have := hemb (stmtSize q₁ + j + 1) (by simp only [stmtSize]; omega)
            have hge : ¬(stmtSize q₁ + j < stmtSize q₁) := by omega
            have hsub : stmtSize q₁ + j - stmtSize q₁ = j := by omega
            have hadd : off + (stmtSize q₁ + j + 1) = off + 1 + stmtSize q₁ + j := by omega
            rw [hadd] at this
            simpa [stmtAt, hge, hsub] using this
          obtain ⟨s, hs, hres⟩ := ih₂ (off + 1 + stmtSize q₁)
            (by simp only [stmtSize] at hoff; omega) hemb' v mS rS hdec
          refine ⟨s + 1, by simp only [stmtSize]; omega, ?_⟩
          rw [Function.iterate_succ_apply, h1]
          simpa [TM2.stepAux, hfv] using hres

private lemma iterate_optionBind_none {α : Type*} (f : α → Option α) (n : ℕ) :
    (flip Option.bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

private lemma microRun_agrees_iterate {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) :
    ∀ (steps : ℕ) (mc : MicroCfg M) (rc rc' : M.Cfg),
      MicroDecodes inpA mc rc →
      (flip Option.bind M.step)^[steps] (some rc) = some rc' →
      ∃ s : ℕ, s ≤ steps * maxStmtSize M ∧
        MicroDecodes inpA ((microStep inpA)^[s] mc) rc' := by
  intro steps
  induction steps with
  | zero =>
      intro mc rc rc' hdec hrun
      simp only [Function.iterate_zero_apply, Option.some.injEq] at hrun
      subst hrun
      exact ⟨0, by simp, hdec⟩
  | succ steps ih =>
      intro mc rc rc' hdec hrun
      rw [Function.iterate_succ_apply] at hrun
      change (flip Option.bind M.step)^[steps] (M.step rc) = some rc' at hrun
      rcases rc with ⟨rl, rv, rS⟩
      cases rl with
      | none =>
          have hnone : M.step ⟨none, rv, rS⟩ = none := rfl
          rw [hnone, iterate_optionBind_none] at hrun
          nomatch hrun
      | some lab =>
          have hstep : M.step ⟨some lab, rv, rS⟩ = some (TM2.stepAux (M.m lab) rv rS) := rfl
          rw [hstep] at hrun
          rcases mc with ⟨mhead, mS⟩
          have hmhead : mhead = (some ⟨lab, ⟨0, stmtSize_pos (M.m lab)⟩⟩, rv) := hdec.1
          subst hmhead
          obtain ⟨s1, hs1, hdec1⟩ := microRun_agrees_stepAux inpA lab (M.m lab) 0
            (by simp) (fun j _ => by simp) rv mS rS hdec.2
          obtain ⟨s2, hs2, hdec2⟩ := ih ((microStep inpA)^[s1] _) _ rc' hdec1 hrun
          have hmax := stmtSize_le_maxStmtSize M lab
          refine ⟨s2 + s1, ?_, ?_⟩
          · rw [Nat.succ_mul]; omega
          · rw [Function.iterate_add_apply]
            exact hdec2

/-- Extract the output Boolean from cell `0` of stack `M.k₁`. -/
private def outBitMTok {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool) :
    Option (MTok M) → Bool
  | none => false
  | some t =>
      match decodeMTok inpA M.k₁ t with
      | some g => outA g
      | none => false

/-- Initial micro-configuration for raw input bitstring `bs` on stack `M.k₀`. -/
private def initMicroCfg (M : FinTM2) (bs : List Bool) : MicroCfg M where
  head := (some ⟨M.main, ⟨0, stmtSize_pos (M.m M.main)⟩⟩, M.initialState)
  stk := fun k => if k = M.k₀ then bs.map MTok.input else []

private lemma initMicroCfg_decodes {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) (bs : List Bool) :
    MicroDecodes inpA (initMicroCfg M bs) (initList M (bs.map inpA.invFun)) := by
  refine ⟨rfl, fun k => ?_⟩
  by_cases hk : k = M.k₀
  · subst hk
    simp [initMicroCfg, initList, decodeMTokList_inputs]
  · simp [initMicroCfg, initList, hk, decodeMTokList]

/-- Key simulation bridge: for any polynomial-time verifier `H` computing `R : (List Bool × List Bool) → Bool`,
after `T ≥ maxStmtSize H.tm * H.time.eval (bitEncode (x, w)).length` micro-steps from `initMicroCfg H.tm (bitEncode (x, w))`,
cell `0` of stack `H.tm.k₁` decodes via `outBitMTok` to `R (x, w)`. -/
private lemma microRun_computes_R {R : (List Bool × List Bool) → Bool}
    (H : TM2ComputableInPolyTime (bitEncode : List Bool × List Bool → List Bool)
      (bitEncode : Bool → List Bool) R)
    (x w : List Bool) (T : ℕ)
    (hT : maxStmtSize H.tm * H.time.eval (bitEncode (x, w)).length ≤ T) :
    outBitMTok H.inputAlphabet H.outputAlphabet
      ((((microStep H.inputAlphabet)^[T]
        (initMicroCfg H.tm (bitEncode (x, w)))).stk H.tm.k₁)[0]?) = R (x, w) := by
  let ev := H.outputsFun (x, w)
  have hinit := initMicroCfg_decodes H.inputAlphabet (bitEncode (x, w))
  have hrun := ev.evals_in_steps
  obtain ⟨s, hs, hdec⟩ := microRun_agrees_iterate H.inputAlphabet ev.steps
    (initMicroCfg H.tm (bitEncode (x, w)))
    (initList H.tm ((bitEncode (x, w)).map H.inputAlphabet.invFun))
    (haltList H.tm ((bitEncode (R (x, w))).map H.outputAlphabet.invFun))
    hinit hrun
  have hs_le_T : s ≤ T := by
    have hev : ev.steps ≤ H.time.eval (bitEncode (x, w)).length := ev.steps_le_m
    have hmul : ev.steps * maxStmtSize H.tm ≤
        H.time.eval (bitEncode (x, w)).length * maxStmtSize H.tm :=
      Nat.mul_le_mul_right _ hev
    rw [Nat.mul_comm] at hT
    omega
  set mcS := (microStep H.inputAlphabet)^[s] (initMicroCfg H.tm (bitEncode (x, w)))
  have hhead : mcS.head = (none, H.tm.initialState) := by
    simpa [haltList, labelToPC] using hdec.1
  have hpad : (microStep H.inputAlphabet)^[T] (initMicroCfg H.tm (bitEncode (x, w))) = mcS := by
    have hsplit : T = (T - s) + s := by omega
    rw [hsplit, Function.iterate_add_apply]
    have hstay : ∀ c : MicroCfg H.tm, c.head = (none, H.tm.initialState) →
        (microStep H.inputAlphabet)^[T - s] c = c := by
      rintro ⟨mh, mS⟩ hmh
      dsimp only at hmh; subst hmh
      exact microStep_iterate_halted H.inputAlphabet H.tm.initialState mS (T - s)
    exact hstay _ hhead
  rw [hpad]
  have hstk := hdec.2 H.tm.k₁
  have hk1 : (haltList H.tm ((bitEncode (R (x, w))).map H.outputAlphabet.invFun)).stk H.tm.k₁ =
      [H.outputAlphabet.invFun (R (x, w))] := by
    simp [haltList, show bitEncode (R (x, w)) = [R (x, w)] by rfl]
  rw [hk1] at hstk
  have hhead_dec := decodeMTokList_head? H.inputAlphabet H.tm.k₁ hstk
  cases h0 : (mcS.stk H.tm.k₁)[0]? with
  | none =>
      have hnil : (mcS.stk H.tm.k₁).head? = none := by
        rw [List.head?_eq_getElem?]; exact h0
      rw [hnil] at hhead_dec
      simp at hhead_dec
  | some tok =>
      have hcons : (mcS.stk H.tm.k₁).head? = some tok := by
        rw [List.head?_eq_getElem?]; exact h0
      rw [hcons, Option.bind_some, List.head?_cons] at hhead_dec
      simp only [outBitMTok, hhead_dec]
      exact H.outputAlphabet.right_inv (R (x, w))

end MicroSemantics

/-! ## Section 6: Uniform Horn-Tableau 3-CNF via Finite Clause Templates -/

section HornTableau

private local instance (M : FinTM2) : Fintype M.K := M.kFin
private local instance (M : FinTM2) : Fintype M.Λ := M.ΛFin
private local instance (M : FinTM2) : Fintype M.σ := M.σFin

/-- Base register selector for uniform clause templates. -/
private inductive BaseReg | zero | wIdx | baseH | baseC deriving DecidableEq

private instance : Fintype BaseReg where
  elems := {.zero, .wIdx, .baseH, .baseC}
  complete := by intro b; cases b <;> simp

/-- Current unary accumulator values during template instantiation. -/
private structure TmplRegs where
  wIdx : ℕ
  baseH : ℕ
  baseC : ℕ
  sliceS : ℕ

/-- A literal template whose variable index is `base + (if addS then S else 0) + off`. -/
private structure LitTmpl (maxOff : ℕ) where
  sign : Bool
  base : BaseReg
  addS : Bool
  off : Fin maxOff
  deriving DecidableEq

/-- A 3-clause template. -/
private structure ClauseTmpl (maxOff : ℕ) where
  l1 : LitTmpl maxOff
  l2 : LitTmpl maxOff
  l3 : LitTmpl maxOff
  deriving DecidableEq

private def evalLitTmpl {maxOff : ℕ} (r : TmplRegs) (l : LitTmpl maxOff) : Literal :=
  let b := match l.base with
    | .zero => 0
    | .wIdx => r.wIdx
    | .baseH => r.baseH
    | .baseC => r.baseC
  ⟨b + (match l.addS with | false => 0 | true => r.sliceS) + l.off.val, l.sign⟩

private def evalClauseTmpl {maxOff : ℕ} (r : TmplRegs) (c : ClauseTmpl maxOff) : Clause3 :=
  ⟨evalLitTmpl r c.l1, evalLitTmpl r c.l2, evalLitTmpl r c.l3⟩

private def evalTmplList {maxOff : ℕ} (r : TmplRegs) (cs : List (ClauseTmpl maxOff)) : CNF3 :=
  cs.map (evalClauseTmpl r)

private def ClauseTmpl.unit {maxOff : ℕ} (l : LitTmpl maxOff) : ClauseTmpl maxOff := ⟨l, l, l⟩
private def ClauseTmpl.pair {maxOff : ℕ} (l1 l2 : LitTmpl maxOff) : ClauseTmpl maxOff := ⟨l1, l2, l2⟩

private lemma evalClauseTmpl_unit {maxOff : ℕ} (r : TmplRegs) (l : LitTmpl maxOff) :
    evalClauseTmpl r (ClauseTmpl.unit l) = Clause3.unit (evalLitTmpl r l) := rfl

private lemma evalClauseTmpl_pair {maxOff : ℕ} (r : TmplRegs) (l1 l2 : LitTmpl maxOff) :
    evalClauseTmpl r (ClauseTmpl.pair l1 l2) = Clause3.pair (evalLitTmpl r l1) (evalLitTmpl r l2) := rfl

/-- Identifiers for the 13 fixed clause-template blocks emitted by the Cook–Levin compiler. -/
private inductive TmId
  | mono
  | initHead
  | initOther
  | initBit (b : Bool)
  | initW0
  | initW1
  | initW2
  | initBlank
  | stepHead
  | stepCellMid
  | stepCellLast
  | accept
  deriving DecidableEq

private instance : Fintype TmId where
  elems := {.mono, .initHead, .initOther, .initBit false, .initBit true,
    .initW0, .initW1, .initW2, .initBlank, .stepHead, .stepCellMid, .stepCellLast, .accept}
  complete := by
    intro x
    cases x with
    | initBit b => cases b <;> simp
    | _ => simp

/-- Fixed finite-table parameters extracted from a `FinTM2` verifier `(M, inpA, outA)`. -/
private structure TableauSpec (M : FinTM2) where
  nH : ℕ
  nC : ℕ
  headEquiv : MicroHead M ≃ Fin nH
  cellEquiv : (M.K × Option (MTok M)) ≃ Fin nC
  tmList : TmId → List (ClauseTmpl (nH + 2 * nC + 3))

private noncomputable def specHIdx (M : FinTM2) (h : MicroHead M) : ℕ :=
  (Fintype.equivFin (MicroHead M) h).val

private noncomputable def specCIdx (M : FinTM2) (k : M.K) (s : Option (MTok M)) : ℕ :=
  (Fintype.equivFin (M.K × Option (MTok M)) (k, s)).val

private lemma specHIdx_lt (M : FinTM2) (h : MicroHead M) :
    specHIdx M h < Fintype.card (MicroHead M) :=
  (Fintype.equivFin (MicroHead M) h).isLt

private lemma specCIdx_lt (M : FinTM2) (k : M.K) (s : Option (MTok M)) :
    specCIdx M k s < Fintype.card (M.K × Option (MTok M)) :=
  (Fintype.equivFin (M.K × Option (MTok M)) (k, s)).isLt

private noncomputable abbrev specMaxOff (M : FinTM2) : ℕ :=
  Fintype.card (MicroHead M) + 2 * Fintype.card (M.K × Option (MTok M)) + 3

private noncomputable def specTmMono (M : FinTM2) : List (ClauseTmpl (specMaxOff M)) :=
  [ClauseTmpl.pair ⟨false, .wIdx, false, ⟨2, by dsimp only [specMaxOff]; omega⟩⟩
                   ⟨true, .wIdx, false, ⟨0, by dsimp only [specMaxOff]; omega⟩⟩]

private noncomputable def specTmInitHead (M : FinTM2) : List (ClauseTmpl (specMaxOff M)) :=
  let hInit : MicroHead M := (some ⟨M.main, ⟨0, stmtSize_pos (M.m M.main)⟩⟩, M.initialState)
  [ClauseTmpl.unit ⟨true, .baseH, false, ⟨specHIdx M hInit, by dsimp only [specMaxOff]; have := specHIdx_lt M hInit; omega⟩⟩]

open Classical in
private noncomputable def specTmInitOther (M : FinTM2) : List (ClauseTmpl (specMaxOff M)) :=
  ((Finset.univ : Finset M.K).toList.filter fun k => decide (k ≠ M.k₀)).map fun k =>
    ClauseTmpl.unit ⟨true, .baseC, false, ⟨specCIdx M k none, by dsimp only [specMaxOff]; have := specCIdx_lt M k none; omega⟩⟩

private noncomputable def specTmInitBit (M : FinTM2) (b : Bool) : List (ClauseTmpl (specMaxOff M)) :=
  [ClauseTmpl.unit ⟨true, .baseC, false,
    ⟨specCIdx M M.k₀ (some (.input b)), by dsimp only [specMaxOff]; have := specCIdx_lt M M.k₀ (some (.input b)); omega⟩⟩]

private noncomputable def specTmInitW0 (M : FinTM2) : List (ClauseTmpl (specMaxOff M)) :=
  [ClauseTmpl.pair ⟨false, .wIdx, false, ⟨0, by dsimp only [specMaxOff]; omega⟩⟩
     ⟨true, .baseC, false, ⟨specCIdx M M.k₀ (some (.input true)), by dsimp only [specMaxOff]; have := specCIdx_lt M M.k₀ (some (.input true)); omega⟩⟩,
   ClauseTmpl.pair ⟨true, .wIdx, false, ⟨0, by dsimp only [specMaxOff]; omega⟩⟩
     ⟨true, .baseC, false, ⟨specCIdx M M.k₀ none, by dsimp only [specMaxOff]; have := specCIdx_lt M M.k₀ none; omega⟩⟩]

private noncomputable def specTmInitW1 (M : FinTM2) : List (ClauseTmpl (specMaxOff M)) :=
  [⟨⟨false, .wIdx, false, ⟨0, by dsimp only [specMaxOff]; omega⟩⟩,
    ⟨false, .wIdx, false, ⟨1, by dsimp only [specMaxOff]; omega⟩⟩,
    ⟨true, .baseC, false, ⟨specCIdx M M.k₀ (some (.input true)), by dsimp only [specMaxOff]; have := specCIdx_lt M M.k₀ (some (.input true)); omega⟩⟩⟩,
   ⟨⟨false, .wIdx, false, ⟨0, by dsimp only [specMaxOff]; omega⟩⟩,
    ⟨true, .wIdx, false, ⟨1, by dsimp only [specMaxOff]; omega⟩⟩,
    ⟨true, .baseC, false, ⟨specCIdx M M.k₀ (some (.input false)), by dsimp only [specMaxOff]; have := specCIdx_lt M M.k₀ (some (.input false)); omega⟩⟩⟩,
   ClauseTmpl.pair ⟨true, .wIdx, false, ⟨0, by dsimp only [specMaxOff]; omega⟩⟩
     ⟨true, .baseC, false, ⟨specCIdx M M.k₀ none, by dsimp only [specMaxOff]; have := specCIdx_lt M M.k₀ none; omega⟩⟩]

private noncomputable def specTmInitW2 (M : FinTM2) : List (ClauseTmpl (specMaxOff M)) :=
  [ClauseTmpl.pair ⟨false, .wIdx, false, ⟨0, by dsimp only [specMaxOff]; omega⟩⟩
     ⟨true, .baseC, false, ⟨specCIdx M M.k₀ (some (.input false)), by dsimp only [specMaxOff]; have := specCIdx_lt M M.k₀ (some (.input false)); omega⟩⟩,
   ClauseTmpl.pair ⟨true, .wIdx, false, ⟨0, by dsimp only [specMaxOff]; omega⟩⟩
     ⟨true, .baseC, false, ⟨specCIdx M M.k₀ none, by dsimp only [specMaxOff]; have := specCIdx_lt M M.k₀ none; omega⟩⟩]

private noncomputable def specTmInitBlank (M : FinTM2) : List (ClauseTmpl (specMaxOff M)) :=
  [ClauseTmpl.unit ⟨true, .baseC, false,
    ⟨specCIdx M M.k₀ none, by dsimp only [specMaxOff]; have := specCIdx_lt M M.k₀ none; omega⟩⟩]

private noncomputable def specCopyStackClauses (M : FinTM2)
    (litH : LitTmpl (specMaxOff M)) (k : M.K) : List (ClauseTmpl (specMaxOff M)) :=
  (Finset.univ : Finset (Option (MTok M))).toList.map fun s =>
    ⟨litH,
     ⟨false, .baseC, false, ⟨specCIdx M k s, by dsimp only [specMaxOff]; have := specCIdx_lt M k s; omega⟩⟩,
     ⟨true, .baseC, true, ⟨specCIdx M k s, by dsimp only [specMaxOff]; have := specCIdx_lt M k s; omega⟩⟩⟩

private noncomputable def specTmStepHead {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) :
    List (ClauseTmpl (specMaxOff M)) :=
  (Finset.univ : Finset (MicroHead M)).toList.flatMap fun h =>
    let litH : LitTmpl (specMaxOff M) := ⟨false, .baseH, false, ⟨specHIdx M h, by dsimp only [specMaxOff]; have := specHIdx_lt M h; omega⟩⟩
    match microAction inpA h with
    | .stay next =>
        [ClauseTmpl.pair litH
          ⟨true, .baseH, true, ⟨specHIdx M next, by dsimp only [specMaxOff]; have := specHIdx_lt M next; omega⟩⟩]
    | .push k0 tok next =>
        [ClauseTmpl.pair litH
          ⟨true, .baseH, true, ⟨specHIdx M next, by dsimp only [specMaxOff]; have := specHIdx_lt M next; omega⟩⟩,
         ClauseTmpl.pair litH
          ⟨true, .baseH, true, ⟨Fintype.card (MicroHead M) + specCIdx M k0 (some tok),
            by dsimp only [specMaxOff]; have := specCIdx_lt M k0 (some tok); omega⟩⟩]
    | .peek k0 next =>
        (Finset.univ : Finset (Option (MTok M))).toList.map fun sTop =>
          ⟨litH,
           ⟨false, .baseH, false, ⟨Fintype.card (MicroHead M) + specCIdx M k0 sTop,
             by dsimp only [specMaxOff]; have := specCIdx_lt M k0 sTop; omega⟩⟩,
           ⟨true, .baseH, true, ⟨specHIdx M (next sTop), by dsimp only [specMaxOff]; have := specHIdx_lt M (next sTop); omega⟩⟩⟩
    | .pop k0 next =>
        (Finset.univ : Finset (Option (MTok M))).toList.map fun sTop =>
          ⟨litH,
           ⟨false, .baseH, false, ⟨Fintype.card (MicroHead M) + specCIdx M k0 sTop,
             by dsimp only [specMaxOff]; have := specCIdx_lt M k0 sTop; omega⟩⟩,
           ⟨true, .baseH, true, ⟨specHIdx M (next sTop), by dsimp only [specMaxOff]; have := specHIdx_lt M (next sTop); omega⟩⟩⟩

open Classical in
private noncomputable def specTmStepCellMid {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) :
    List (ClauseTmpl (specMaxOff M)) :=
  (Finset.univ : Finset (MicroHead M)).toList.flatMap fun h =>
    let litH : LitTmpl (specMaxOff M) := ⟨false, .baseH, false, ⟨specHIdx M h, by dsimp only [specMaxOff]; have := specHIdx_lt M h; omega⟩⟩
    match microAction inpA h with
    | .stay _ | .peek _ _ =>
        (Finset.univ : Finset M.K).toList.flatMap fun k => specCopyStackClauses M litH k
    | .push k0 _ _ =>
        (Finset.univ : Finset M.K).toList.flatMap fun k =>
          if k = k0 then
            (Finset.univ : Finset (Option (MTok M))).toList.map fun s =>
              ⟨litH,
               ⟨false, .baseC, false, ⟨specCIdx M k0 s, by dsimp only [specMaxOff]; have := specCIdx_lt M k0 s; omega⟩⟩,
               ⟨true, .baseC, true, ⟨Fintype.card (M.K × Option (MTok M)) + specCIdx M k0 s,
                 by dsimp only [specMaxOff]; have := specCIdx_lt M k0 s; omega⟩⟩⟩
          else specCopyStackClauses M litH k
    | .pop k0 _ =>
        (Finset.univ : Finset M.K).toList.flatMap fun k =>
          if k = k0 then
            (Finset.univ : Finset (Option (MTok M))).toList.map fun s =>
              ⟨litH,
               ⟨false, .baseC, false, ⟨Fintype.card (M.K × Option (MTok M)) + specCIdx M k0 s,
                 by dsimp only [specMaxOff]; have := specCIdx_lt M k0 s; omega⟩⟩,
               ⟨true, .baseC, true, ⟨specCIdx M k0 s, by dsimp only [specMaxOff]; have := specCIdx_lt M k0 s; omega⟩⟩⟩
          else specCopyStackClauses M litH k

open Classical in
private noncomputable def specTmStepCellLast {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) :
    List (ClauseTmpl (specMaxOff M)) :=
  (Finset.univ : Finset (MicroHead M)).toList.flatMap fun h =>
    let litH : LitTmpl (specMaxOff M) := ⟨false, .baseH, false, ⟨specHIdx M h, by dsimp only [specMaxOff]; have := specHIdx_lt M h; omega⟩⟩
    match microAction inpA h with
    | .stay _ | .peek _ _ =>
        (Finset.univ : Finset M.K).toList.flatMap fun k => specCopyStackClauses M litH k
    | .push k0 _ _ =>
        (Finset.univ : Finset M.K).toList.flatMap fun k =>
          if k = k0 then [] else specCopyStackClauses M litH k
    | .pop k0 _ =>
        (Finset.univ : Finset M.K).toList.flatMap fun k =>
          if k = k0 then
            [ClauseTmpl.pair litH
              ⟨true, .baseC, true, ⟨specCIdx M k0 none, by dsimp only [specMaxOff]; have := specCIdx_lt M k0 none; omega⟩⟩]
          else specCopyStackClauses M litH k

private noncomputable def specTmAccept {M : FinTM2}
    (inpA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool) :
    List (ClauseTmpl (specMaxOff M)) :=
  ((Finset.univ : Finset (Option (MTok M))).toList.filter fun s => !(outBitMTok inpA outA s)).map fun s =>
    ClauseTmpl.unit ⟨false, .baseH, false,
      ⟨Fintype.card (MicroHead M) + specCIdx M M.k₁ s, by dsimp only [specMaxOff]; have := specCIdx_lt M M.k₁ s; omega⟩⟩

private noncomputable def mkTableauSpec {M : FinTM2}
    (inpA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool) : TableauSpec M where
  nH := Fintype.card (MicroHead M)
  nC := Fintype.card (M.K × Option (MTok M))
  headEquiv := Fintype.equivFin (MicroHead M)
  cellEquiv := Fintype.equivFin (M.K × Option (MTok M))
  tmList := fun
    | .mono => specTmMono M
    | .initHead => specTmInitHead M
    | .initOther => specTmInitOther M
    | .initBit b => specTmInitBit M b
    | .initW0 => specTmInitW0 M
    | .initW1 => specTmInitW1 M
    | .initW2 => specTmInitW2 M
    | .initBlank => specTmInitBlank M
    | .stepHead => specTmStepHead inpA
    | .stepCellMid => specTmStepCellMid inpA
    | .stepCellLast => specTmStepCellLast inpA
    | .accept => specTmAccept inpA outA

/-- Emit the 6 initial `k₀` cells corresponding to `delimit (bitEncode [b]) = [true, true, true, b, true, false]`. -/
private def emitInitXBit {M : FinTM2} (spec : TableauSpec M) (S : ℕ) (bH bC : ℕ) (b : Bool) : CNF3 :=
  evalTmplList ⟨0, bH, bC, S⟩ (spec.tmList (.initBit true)) ++
  evalTmplList ⟨0, bH, bC + spec.nC, S⟩ (spec.tmList (.initBit true)) ++
  evalTmplList ⟨0, bH, bC + 2 * spec.nC, S⟩ (spec.tmList (.initBit true)) ++
  evalTmplList ⟨0, bH, bC + 3 * spec.nC, S⟩ (spec.tmList (.initBit b)) ++
  evalTmplList ⟨0, bH, bC + 4 * spec.nC, S⟩ (spec.tmList (.initBit true)) ++
  evalTmplList ⟨0, bH, bC + 5 * spec.nC, S⟩ (spec.tmList (.initBit false))

/-- Sequential helper for emitting `x` bits onto stack `k₀`. -/
private def emitInitX {M : FinTM2} (spec : TableauSpec M) (S bH : ℕ) : ℕ → List Bool → CNF3
  | _, [] => []
  | bC, b :: bs => emitInitXBit spec S bH bC b ++ emitInitX spec S bH (bC + 6 * spec.nC) bs

/-- Sequential helper for emitting witness triples onto stack `k₀`. -/
private def emitInitW {M : FinTM2} (spec : TableauSpec M) (S bH : ℕ) : ℕ → ℕ → ℕ → CNF3
  | 0, _, _ => []
  | k + 1, wI, bC =>
      evalTmplList ⟨wI, bH, bC, S⟩ (spec.tmList .initW0) ++
      evalTmplList ⟨wI, bH, bC + spec.nC, S⟩ (spec.tmList .initW1) ++
      evalTmplList ⟨wI, bH, bC + 2 * spec.nC, S⟩ (spec.tmList .initW2) ++
      emitInitW spec S bH k (wI + 2) (bC + 3 * spec.nC)

/-- Sequential helper for emitting `k` copies of `tmId` while bumping `baseC += nC`. -/
private def emitRepeatC {M : FinTM2} (spec : TableauSpec M) (S bH : ℕ) (id : TmId) : ℕ → ℕ → CNF3
  | 0, _ => []
  | k + 1, bC => evalTmplList ⟨0, bH, bC, S⟩ (spec.tmList id) ++ emitRepeatC spec S bH id k (bC + spec.nC)

/-- Sequential helper for witness monotonicity clauses. -/
private def emitMono {M : FinTM2} (spec : TableauSpec M) (S : ℕ) : ℕ → ℕ → CNF3
  | 0, _ => []
  | k + 1, wI => evalTmplList ⟨wI, 0, 0, S⟩ (spec.tmList .mono) ++ emitMono spec S k (wI + 2)

/-- Sequential helper for cell-by-cell transition clauses over `cap` cells. -/
private def emitStepCells {M : FinTM2} (spec : TableauSpec M) (S bH : ℕ) : ℕ → ℕ → CNF3
  | 0, _ => []
  | 1, bC => evalTmplList ⟨0, bH, bC, S⟩ (spec.tmList .stepCellLast)
  | k + 2, bC =>
      evalTmplList ⟨0, bH, bC, S⟩ (spec.tmList .stepCellMid) ++
      emitStepCells spec S bH (k + 1) (bC + spec.nC)

/-- Sequential helper for `T` transition steps. -/
private def emitSteps {M : FinTM2} (spec : TableauSpec M) (cap S : ℕ) : ℕ → ℕ → CNF3
  | 0, _ => []
  | t + 1, bH =>
      evalTmplList ⟨0, bH, 0, S⟩ (spec.tmList .stepHead) ++
      emitStepCells spec S bH cap (bH + spec.nH) ++
      emitSteps spec cap S t (bH + S)

/-- Uniform Horn-tableau 3-CNF formula parameterized by explicit unary dimensions `(x, m, T, cap, S)`.
This exact definition is emitted verbatim by the concrete `FinTM2` compiler in Section 7. -/
private def tableau3CNFGen {M : FinTM2} (spec : TableauSpec M)
    (x : List Bool) (m T cap S : ℕ) : CNF3 :=
  let bH0 := 2 * m
  let bC0 := bH0 + spec.nH
  let bCX := bC0 + 6 * x.length * spec.nC
  let bCW := bCX + spec.nC
  let bCB := bCW + 3 * m * spec.nC
  emitMono spec S (m - 1) 0 ++
  evalTmplList ⟨0, bH0, 0, S⟩ (spec.tmList .initHead) ++
  emitRepeatC spec S bH0 .initOther cap bC0 ++
  emitInitX spec S bH0 bC0 x ++
  evalTmplList ⟨0, bH0, bCX, S⟩ (spec.tmList (.initBit false)) ++
  emitInitW spec S bH0 m 0 bCW ++
  emitRepeatC spec S bH0 .initBlank (T + 1) bCB ++
  emitSteps spec cap S T bH0 ++
  evalTmplList ⟨0, bH0 + T * S, 0, S⟩ (spec.tmList .accept)

/-! ### Exact Soundness and Completeness of `tableau3CNFGen` -/

private lemma evalCNF3_emitMono {M : FinTM2} (spec : TableauSpec M) (S : ℕ)
    (a : ℕ → Bool) (k wI : ℕ) :
    evalCNF3 a (emitMono spec S k wI) = true ↔
      ∀ j < k, evalCNF3 a (evalTmplList ⟨wI + 2 * j, 0, 0, S⟩ (spec.tmList .mono)) = true := by
  induction k generalizing wI with
  | zero => simp [emitMono]
  | succ k ih =>
      simp only [emitMono, evalCNF3_append, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨h0, hrest⟩ j hj
        cases j with
        | zero => simpa using h0
        | succ j =>
            have := hrest j (by omega)
            rw [show wI + 2 + 2 * j = wI + 2 * (j + 1) by omega] at this
            exact this
      · intro hall
        refine ⟨by simpa using hall 0 (by omega), fun j hj => ?_⟩
        have := hall (j + 1) (by omega)
        rw [show wI + 2 + 2 * j = wI + 2 * (j + 1) by omega]
        exact this

private lemma evalCNF3_emitRepeatC {M : FinTM2} (spec : TableauSpec M) (S bH : ℕ) (id : TmId)
    (a : ℕ → Bool) (k bC : ℕ) :
    evalCNF3 a (emitRepeatC spec S bH id k bC) = true ↔
      ∀ i < k, evalCNF3 a (evalTmplList ⟨0, bH, bC + i * spec.nC, S⟩ (spec.tmList id)) = true := by
  induction k generalizing bC with
  | zero => simp [emitRepeatC]
  | succ k ih =>
      simp only [emitRepeatC, evalCNF3_append, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨h0, hrest⟩ i hi
        cases i with
        | zero => simpa using h0
        | succ i =>
            have := hrest i (by omega)
            simpa [Nat.succ_mul, Nat.add_assoc, Nat.add_comm] using this
      · intro hall
        refine ⟨by simpa using hall 0 (by omega), fun i hi => ?_⟩
        have := hall (i + 1) (by omega)
        simpa [Nat.succ_mul, Nat.add_assoc, Nat.add_comm] using this

private lemma evalCNF3_emitInitX {M : FinTM2} (spec : TableauSpec M) (S bH : ℕ)
    (a : ℕ → Bool) (x : List Bool) (bC : ℕ) :
    evalCNF3 a (emitInitX spec S bH bC x) = true ↔
      ∀ idx (hidx : idx < x.length),
        evalCNF3 a (emitInitXBit spec S bH (bC + 6 * idx * spec.nC) x[idx]) = true := by
  induction x generalizing bC with
  | nil => simp [emitInitX]
  | cons b bs ih =>
      simp only [emitInitX, evalCNF3_append, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨h0, hrest⟩ idx hidx
        cases idx with
        | zero => simpa using h0
        | succ idx =>
            have := hrest idx (by simp at hidx; omega)
            have heq : bC + 6 * spec.nC + 6 * idx * spec.nC = bC + 6 * (idx + 1) * spec.nC := by
              ring
            rw [heq] at this
            simpa using this
      · intro hall
        refine ⟨?_, fun idx hidx => ?_⟩
        · have h0 := hall 0 (by simp)
          simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero, List.getElem_cons_zero] at h0
          exact h0
        · have := hall (idx + 1) (by simp; omega)
          have heq : bC + 6 * spec.nC + 6 * idx * spec.nC = bC + 6 * (idx + 1) * spec.nC := by
            ring
          rw [heq]
          simpa using this

private lemma evalCNF3_emitInitW {M : FinTM2} (spec : TableauSpec M) (S bH : ℕ)
    (a : ℕ → Bool) (k wI bC : ℕ) :
    evalCNF3 a (emitInitW spec S bH k wI bC) = true ↔
      ∀ j < k,
        evalCNF3 a (evalTmplList ⟨wI + 2 * j, bH, bC + 3 * j * spec.nC, S⟩ (spec.tmList .initW0)) = true ∧
        evalCNF3 a (evalTmplList ⟨wI + 2 * j, bH, bC + (3 * j + 1) * spec.nC, S⟩ (spec.tmList .initW1)) = true ∧
        evalCNF3 a (evalTmplList ⟨wI + 2 * j, bH, bC + (3 * j + 2) * spec.nC, S⟩ (spec.tmList .initW2)) = true := by
  induction k generalizing wI bC with
  | zero => simp [emitInitW]
  | succ k ih =>
      simp only [emitInitW, evalCNF3_append, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨⟨⟨h0, h1⟩, h2⟩, hrest⟩ j hj
        cases j with
        | zero =>
            refine ⟨by simpa using h0, by simpa using h1, by simpa using h2⟩
        | succ j =>
            have := hrest j (by omega)
            have hw : wI + 2 + 2 * j = wI + 2 * (j + 1) := by omega
            have hc0 : bC + 3 * spec.nC + 3 * j * spec.nC = bC + 3 * (j + 1) * spec.nC := by ring
            have hc1 : bC + 3 * spec.nC + (3 * j + 1) * spec.nC = bC + (3 * (j + 1) + 1) * spec.nC := by ring
            have hc2 : bC + 3 * spec.nC + (3 * j + 2) * spec.nC = bC + (3 * (j + 1) + 2) * spec.nC := by ring
            rw [hw, hc0, hc1, hc2] at this
            exact this
      · intro hall
        have h0 := hall 0 (by omega)
        refine ⟨⟨⟨by simpa using h0.1, by simpa using h0.2.1⟩, by simpa using h0.2.2⟩,
          fun j hj => ?_⟩
        have := hall (j + 1) (by omega)
        have hw : wI + 2 + 2 * j = wI + 2 * (j + 1) := by omega
        have hc0 : bC + 3 * spec.nC + 3 * j * spec.nC = bC + 3 * (j + 1) * spec.nC := by ring
        have hc1 : bC + 3 * spec.nC + (3 * j + 1) * spec.nC = bC + (3 * (j + 1) + 1) * spec.nC := by ring
        have hc2 : bC + 3 * spec.nC + (3 * j + 2) * spec.nC = bC + (3 * (j + 1) + 2) * spec.nC := by ring
        rw [hw, hc0, hc1, hc2]
        exact this

private lemma evalCNF3_emitStepCells {M : FinTM2} (spec : TableauSpec M) (S bH : ℕ)
    (a : ℕ → Bool) (cap bC : ℕ) :
    evalCNF3 a (emitStepCells spec S bH cap bC) = true ↔
      (∀ i, i + 1 < cap →
        evalCNF3 a (evalTmplList ⟨0, bH, bC + i * spec.nC, S⟩ (spec.tmList .stepCellMid)) = true) ∧
      (0 < cap →
        evalCNF3 a (evalTmplList ⟨0, bH, bC + (cap - 1) * spec.nC, S⟩ (spec.tmList .stepCellLast)) = true) := by
  induction cap generalizing bC with
  | zero => simp [emitStepCells]
  | succ cap ih =>
      cases cap with
      | zero =>
          simp only [emitStepCells, Nat.zero_add, Nat.sub_self, zero_mul, add_zero]
          constructor
          · intro h; exact ⟨fun i hi => by omega, fun _ => h⟩
          · intro h; exact h.2 (by omega)
      | succ k =>
          simp only [emitStepCells, evalCNF3_append, Bool.and_eq_true, ih]
          constructor
          · rintro ⟨h0, hmid, hlast⟩
            refine ⟨fun i hi => ?_, fun _ => ?_⟩
            · cases i with
              | zero => simpa using h0
              | succ i =>
                  have := hmid i (by omega)
                  have heq : bC + spec.nC + i * spec.nC = bC + (i + 1) * spec.nC := by ring
                  rw [heq] at this
                  exact this
            · have := hlast (by omega)
              have heq : bC + spec.nC + (k + 1 - 1) * spec.nC = bC + (k + 1 + 1 - 1) * spec.nC := by
                have hk1 : k + 1 - 1 = k := by omega
                have hk2 : k + 1 + 1 - 1 = k + 1 := by omega
                rw [hk1, hk2]; ring
              rw [heq] at this
              exact this
          · rintro ⟨hmid, hlast⟩
            refine ⟨by simpa using hmid 0 (by omega), fun i hi => ?_, fun _ => ?_⟩
            · have := hmid (i + 1) (by omega)
              have heq : bC + spec.nC + i * spec.nC = bC + (i + 1) * spec.nC := by ring
              rw [heq]
              exact this
            · have := hlast (by omega)
              have heq : bC + spec.nC + (k + 1 - 1) * spec.nC = bC + (k + 1 + 1 - 1) * spec.nC := by
                have hk1 : k + 1 - 1 = k := by omega
                have hk2 : k + 1 + 1 - 1 = k + 1 := by omega
                rw [hk1, hk2]; ring
              rw [heq]
              exact this

private lemma evalCNF3_emitSteps {M : FinTM2} (spec : TableauSpec M) (cap S : ℕ)
    (a : ℕ → Bool) (T bH : ℕ) :
    evalCNF3 a (emitSteps spec cap S T bH) = true ↔
      ∀ t < T,
        evalCNF3 a (evalTmplList ⟨0, bH + t * S, 0, S⟩ (spec.tmList .stepHead)) = true ∧
        evalCNF3 a (emitStepCells spec S (bH + t * S) cap (bH + t * S + spec.nH)) = true := by
  induction T generalizing bH with
  | zero => simp [emitSteps]
  | succ T ih =>
      simp only [emitSteps, evalCNF3_append, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨⟨h0, hc0⟩, hrest⟩ t ht
        cases t with
        | zero => simpa using And.intro h0 hc0
        | succ t =>
            have := hrest t (by omega)
            have heq : bH + S + t * S = bH + (t + 1) * S := by ring
            rw [heq] at this
            exact this
      · intro hall
        have h0 := hall 0 (by omega)
        refine ⟨⟨by simpa using h0.1, by simpa using h0.2⟩, fun t ht => ?_⟩
        have := hall (t + 1) (by omega)
        have heq : bH + S + t * S = bH + (t + 1) * S := by ring
        rw [heq]
        exact this

/-- Extract the active prefix length from a monotone Boolean predicate on `0 .. m - 1`. -/
private def activeLen (a : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if a (2 * k) then k + 1 else activeLen a k

private lemma activeLen_le (a : ℕ → Bool) (m : ℕ) : activeLen a m ≤ m := by
  induction m with
  | zero => simp [activeLen]
  | succ k ih =>
      unfold activeLen
      split_ifs <;> omega

private lemma activeLen_spec (a : ℕ → Bool) (m : ℕ)
    (hmono : ∀ j, j + 1 < m → a (2 * (j + 1)) = true → a (2 * j) = true) :
    ∀ j < m, a (2 * j) = decide (j < activeLen a m) := by
  induction m with
  | zero => intro j hj; omega
  | succ k ih =>
      have hmono' : ∀ j, j + 1 < k → a (2 * (j + 1)) = true → a (2 * j) = true :=
        fun j hj => hmono j (by omega)
      have hdown : ∀ j ≤ k, a (2 * k) = true → a (2 * j) = true := by
        intro j hj hk_true
        have hrev : ∀ d, d ≤ k → a (2 * (k - d)) = true := by
          intro d
          induction d with
          | zero => intro _; simpa using hk_true
          | succ d ihd =>
              intro hd
              have hprev := ihd (by omega)
              have hstep := hmono (k - (d + 1)) (by omega)
              rw [show k - (d + 1) + 1 = k - d by omega] at hstep
              exact hstep hprev
        have := hrev (k - j) (by omega)
        rwa [Nat.sub_sub_self hj] at this
      intro j hj
      unfold activeLen
      cases hk : a (2 * k) with
      | true =>
          simp only [↓reduceIte]
          have hj_true : a (2 * j) = true := hdown j (by omega) hk
          simp [hj_true, hj]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hjk : j = k
          · subst hjk
            have hle := activeLen_le a j
            have hnot : ¬(j < activeLen a j) := by omega
            simp [hk, hnot]
          · exact ih hmono' j (by omega)

private lemma delimit_bitEncode_getElem?_six (x : List Bool) (idx : ℕ) (hidx : idx < x.length) :
    (delimit (bitEncode x))[6 * idx]? = some true ∧
    (delimit (bitEncode x))[6 * idx + 1]? = some true ∧
    (delimit (bitEncode x))[6 * idx + 2]? = some true ∧
    (delimit (bitEncode x))[6 * idx + 3]? = some x[idx] ∧
    (delimit (bitEncode x))[6 * idx + 4]? = some true ∧
    (delimit (bitEncode x))[6 * idx + 5]? = some false := by
  induction x generalizing idx with
  | nil => simp at hidx
  | cons b bs ih =>
      rw [delimit_bitEncode_cons_eq]
      cases idx with
      | zero => simp
      | succ idx =>
          have h1 := ih idx (by simp at hidx; omega)
          have hshift : ∀ k, (true :: true :: true :: b :: true :: false :: delimit (bitEncode bs))[k + 6]? =
              (delimit (bitEncode bs))[k]? := fun _ => rfl
          have h0 : 6 * (idx + 1) = 6 * idx + 6 := by omega
          have h1' : 6 * (idx + 1) + 1 = (6 * idx + 1) + 6 := by omega
          have h2' : 6 * (idx + 1) + 2 = (6 * idx + 2) + 6 := by omega
          have h3' : 6 * (idx + 1) + 3 = (6 * idx + 3) + 6 := by omega
          have h4' : 6 * (idx + 1) + 4 = (6 * idx + 4) + 6 := by omega
          have h5' : 6 * (idx + 1) + 5 = (6 * idx + 5) + 6 := by omega
          rw [h5', h4', h3', h2', h1', h0, hshift, hshift, hshift, hshift, hshift, hshift]
          simpa using h1

private lemma delimit_bitEncode_getElem?_end (x : List Bool) :
    (delimit (bitEncode x))[6 * x.length]? = some false := by
  induction x with
  | nil => rfl
  | cons b bs ih =>
      rw [delimit_bitEncode_cons_eq]
      have hmul : 6 * (b :: bs).length = 6 * bs.length + 6 := by simp; omega
      rw [hmul]
      exact ih

private lemma bitEncode_getElem?_three (w : List Bool) (j : ℕ) (hj : j < w.length) :
    (bitEncode w)[3 * j]? = some true ∧
    (bitEncode w)[3 * j + 1]? = some w[j] ∧
    (bitEncode w)[3 * j + 2]? = some false := by
  induction w generalizing j with
  | nil => simp at hj
  | cons b ws ih =>
      rw [bitEncode_listBool_cons_eq]
      cases j with
      | zero => simp
      | succ j =>
          have h1 := ih j (by simp at hj; omega)
          have hshift : ∀ k, (true :: b :: false :: bitEncode ws)[k + 3]? =
              (bitEncode ws)[k]? := fun _ => rfl
          have h0 : 3 * (j + 1) = 3 * j + 3 := by omega
          have h1' : 3 * (j + 1) + 1 = (3 * j + 1) + 3 := by omega
          have h2' : 3 * (j + 1) + 2 = (3 * j + 2) + 3 := by omega
          rw [h2', h1', h0, hshift, hshift, hshift]
          simpa using h1

private lemma initMicroCfg_k0_cell (M : FinTM2) (x w : List Bool) (m : ℕ) (hw : w.length ≤ m) (i : ℕ) :
    ((initMicroCfg M (bitEncode (x, w))).stk M.k₀)[i]? =
      if _h1 : i < 6 * x.length then
        ((delimit (bitEncode x))[i]?).map MTok.input
      else if _h2 : i = 6 * x.length then
        some (MTok.input false)
      else if _h3 : i < 6 * x.length + 1 + 3 * m then
        let j := (i - (6 * x.length + 1)) / 3
        let rem := (i - (6 * x.length + 1)) % 3
        if hj : j < w.length then
          if rem = 0 then some (MTok.input true)
          else if rem = 1 then some (MTok.input w[j])
          else some (MTok.input false)
        else none
      else none := by
  simp only [initMicroCfg, ↓reduceIte, List.getElem?_map]
  have hpair : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  have hdl : (delimit (bitEncode x)).length = 6 * x.length + 1 := by
    rw [length_delimit, length_bitEncode_listBool_eq]; omega
  have hwl : (bitEncode w).length = 3 * w.length := length_bitEncode_listBool_eq w
  rw [hpair]
  by_cases h1 : i < 6 * x.length
  · rw [dif_pos h1, List.getElem?_append_left (by omega)]
  · rw [dif_neg h1]
    by_cases h2 : i = 6 * x.length
    · rw [dif_pos h2, List.getElem?_append_left (by omega), h2, delimit_bitEncode_getElem?_end]
      rfl
    · rw [dif_neg h2]
      by_cases h3 : i < 6 * x.length + 1 + 3 * m
      · rw [dif_pos h3, List.getElem?_append_right (by omega), hdl]
        set d := i - (6 * x.length + 1)
        set j := d / 3
        set rem := d % 3
        by_cases hj : j < w.length
        · rw [dif_pos hj]
          have h3w := bitEncode_getElem?_three w j hj
          by_cases hr0 : rem = 0
          · rw [if_pos hr0, show d = 3 * j by omega, h3w.1]; rfl
          · rw [if_neg hr0]
            by_cases hr1 : rem = 1
            · rw [if_pos hr1, show d = 3 * j + 1 by omega, h3w.2.1]; rfl
            · rw [if_neg hr1, show d = 3 * j + 2 by omega, h3w.2.2]; rfl
        · rw [dif_neg hj]
          have hge : (bitEncode w).length ≤ d := by rw [hwl]; omega
          rw [List.getElem?_eq_none hge]; rfl
      · rw [dif_neg h3, List.getElem?_append_right (by omega), hdl]
        have hge : (bitEncode w).length ≤ i - (6 * x.length + 1) := by rw [hwl]; omega
        rw [List.getElem?_eq_none hge]; rfl

/-- **Soundness** of the uniform Horn-tableau 3-CNF formula. -/
private theorem tableau3CNF_sound {R : (List Bool × List Bool) → Bool}
    (H : TM2ComputableInPolyTime (bitEncode : List Bool × List Bool → List Bool)
      (bitEncode : Bool → List Bool) R)
    (p : Polynomial ℕ) (x : List Bool) :
    let spec := mkTableauSpec H.inputAlphabet H.outputAlphabet
    let m := p.eval x.length
    let T := maxStmtSize H.tm * H.time.eval (6 * x.length + 1 + 3 * m)
    let cap := 6 * x.length + 1 + 3 * m + T + 1
    let S := spec.nH + cap * spec.nC
    SatisfiableCNF3 (tableau3CNFGen spec x m T cap S) →
      ∃ w : List Bool, w.length ≤ m ∧ R (x, w) = true := by
  classical
  dsimp only
  let M := H.tm
  let inpA := H.inputAlphabet
  let outA := H.outputAlphabet
  let spec := mkTableauSpec inpA outA
  let m := p.eval x.length
  let T := maxStmtSize M * H.time.eval (6 * x.length + 1 + 3 * m)
  let cap := 6 * x.length + 1 + 3 * m + T + 1
  let S := spec.nH + cap * spec.nC
  change SatisfiableCNF3 (tableau3CNFGen spec x m T cap S) →
    ∃ w : List Bool, w.length ≤ m ∧ R (x, w) = true
  let varH (t : ℕ) (h : MicroHead M) : ℕ := (2 * m) + t * S + specHIdx M h
  let varC (t : ℕ) (k : M.K) (i : ℕ) (s : Option (MTok M)) : ℕ :=
    (2 * m) + t * S + spec.nH + i * spec.nC + specCIdx M k s
  have hcap_pos : 0 < cap := by simp [cap]
  rintro ⟨a, hsat⟩
  simp only [tableau3CNFGen, evalCNF3_append, Bool.and_eq_true] at hsat
  rcases hsat with ⟨⟨⟨⟨⟨⟨⟨⟨hMono, hInitH⟩, hInitOther⟩, hInitX⟩, hInitDelim⟩, hInitW⟩, hInitBlank⟩, hSteps⟩, hAccept⟩
  -- 1. Extract witness w from active prefix of a (2*j)
  rw [evalCNF3_emitMono] at hMono
  have hmono_bool : ∀ j, j + 1 < m → a (2 * (j + 1)) = true → a (2 * j) = true := by
    intro j hj hnext
    have hc := hMono j (by omega)
    simp only [spec, mkTableauSpec, specTmMono, evalTmplList, List.map_cons, List.map_nil, evalCNF3_cons, evalCNF3_nil,
      evalClauseTmpl_pair, evalClause3_pair, evalLitTmpl, evalLiteral, Bool.and_true,
      Bool.or_eq_true, beq_iff_eq] at hc
    have h1 : 0 + 2 * j + 0 + 2 = 2 * (j + 1) := by omega
    have h2 : 0 + 2 * j + 0 + 0 = 2 * j := by omega
    rw [h1, h2, hnext] at hc
    simpa using hc
  let kW := activeLen a m
  have hkW_le : kW ≤ m := activeLen_le a m
  let w : List Bool := List.ofFn fun j : Fin kW => a (2 * j.val + 1)
  have hw_len : w.length = kW := List.length_ofFn
  have hw_le : w.length ≤ m := by omega
  have hactive : ∀ j < m, a (2 * j) = decide (j < w.length) := by
    intro j hj; rw [hw_len]; exact activeLen_spec a m hmono_bool j hj
  -- 2. Base case t = 0
  let cfg (t : ℕ) : MicroCfg M := (microStep inpA)^[t] (initMicroCfg M (bitEncode (x, w)))
  have hbase_head : a (varH 0 (cfg 0).head) = true := by
    simp only [spec, mkTableauSpec, specTmInitHead, evalTmplList, List.map_cons, List.map_nil, evalCNF3_cons, evalCNF3_nil,
      evalClauseTmpl_unit, evalClause3_unit, evalLitTmpl, evalLiteral, Bool.and_true,
      beq_iff_eq] at hInitH
    simpa [varH, cfg, initMicroCfg] using hInitH
  have hbase_cell : ∀ k : M.K, ∀ i < cap, a (varC 0 k i ((cfg 0).stk k)[i]?) = true := by
    intro k i hi
    by_cases hk : k = M.k₀
    · subst hk
      rw [show (cfg 0).stk M.k₀ = (initMicroCfg M (bitEncode (x, w))).stk M.k₀ from rfl]
      rw [initMicroCfg_k0_cell M x w m hw_le i]
      by_cases h1 : i < 6 * x.length
      · rw [dif_pos h1]
        rw [evalCNF3_emitInitX] at hInitX
        have hq : i / 6 < x.length := by omega
        have hx6 := hInitX (i / 6) hq
        have hdel := delimit_bitEncode_getElem?_six x (i / 6) hq
        simp only [emitInitXBit, evalCNF3_append, Bool.and_eq_true, spec, mkTableauSpec,
          specTmInitBit, evalTmplList, List.map_cons, List.map_nil, evalCNF3_cons, evalCNF3_nil, evalClauseTmpl_unit, evalClause3_unit,
          evalLitTmpl, evalLiteral, Bool.and_true, beq_iff_eq] at hx6
        have hrem : i % 6 = 0 ∨ i % 6 = 1 ∨ i % 6 = 2 ∨ i % 6 = 3 ∨ i % 6 = 4 ∨ i % 6 = 5 := by omega
        rcases hrem with r0 | r1 | r2 | r3 | r4 | r5
        · have hiEq : i = 6 * (i / 6) := by omega
          rw [hiEq, hdel.1]
          have hidx_eq : (2 * m) + Fintype.card (MicroHead M) + 6 * (i / 6) * Fintype.card (M.K × Option (MTok M)) + 0 +
              specCIdx M M.k₀ (some (.input true)) =
              varC 0 M.k₀ (6 * (i / 6)) (some (.input true)) := by dsimp only [varC, spec, mkTableauSpec]; ring
          rw [Option.map_some, ← hidx_eq]; exact hx6.1.1.1.1.1
        · have hiEq : i = 6 * (i / 6) + 1 := by omega
          rw [hiEq, hdel.2.1]
          have hidx_eq : (2 * m) + Fintype.card (MicroHead M) + 6 * (i / 6) * Fintype.card (M.K × Option (MTok M)) +
              Fintype.card (M.K × Option (MTok M)) + 0 + specCIdx M M.k₀ (some (.input true)) =
              varC 0 M.k₀ (6 * (i / 6) + 1) (some (.input true)) := by dsimp only [varC, spec, mkTableauSpec]; ring
          rw [Option.map_some, ← hidx_eq]; exact hx6.1.1.1.1.2
        · have hiEq : i = 6 * (i / 6) + 2 := by omega
          rw [hiEq, hdel.2.2.1]
          have hidx_eq : (2 * m) + Fintype.card (MicroHead M) + 6 * (i / 6) * Fintype.card (M.K × Option (MTok M)) +
              2 * Fintype.card (M.K × Option (MTok M)) + 0 + specCIdx M M.k₀ (some (.input true)) =
              varC 0 M.k₀ (6 * (i / 6) + 2) (some (.input true)) := by dsimp only [varC, spec, mkTableauSpec]; ring
          rw [Option.map_some, ← hidx_eq]; exact hx6.1.1.1.2
        · have hiEq : i = 6 * (i / 6) + 3 := by omega
          rw [hiEq, hdel.2.2.2.1]
          have hidx_eq : (2 * m) + Fintype.card (MicroHead M) + 6 * (i / 6) * Fintype.card (M.K × Option (MTok M)) +
              3 * Fintype.card (M.K × Option (MTok M)) + 0 + specCIdx M M.k₀ (some (.input x[i / 6])) =
              varC 0 M.k₀ (6 * (i / 6) + 3) (some (.input x[i / 6])) := by dsimp only [varC, spec, mkTableauSpec]; ring
          rw [Option.map_some, ← hidx_eq]; exact hx6.1.1.2
        · have hiEq : i = 6 * (i / 6) + 4 := by omega
          rw [hiEq, hdel.2.2.2.2.1]
          have hidx_eq : (2 * m) + Fintype.card (MicroHead M) + 6 * (i / 6) * Fintype.card (M.K × Option (MTok M)) +
              4 * Fintype.card (M.K × Option (MTok M)) + 0 + specCIdx M M.k₀ (some (.input true)) =
              varC 0 M.k₀ (6 * (i / 6) + 4) (some (.input true)) := by dsimp only [varC, spec, mkTableauSpec]; ring
          rw [Option.map_some, ← hidx_eq]; exact hx6.1.2
        · have hiEq : i = 6 * (i / 6) + 5 := by omega
          rw [hiEq, hdel.2.2.2.2.2]
          have hidx_eq : (2 * m) + Fintype.card (MicroHead M) + 6 * (i / 6) * Fintype.card (M.K × Option (MTok M)) +
              5 * Fintype.card (M.K × Option (MTok M)) + 0 + specCIdx M M.k₀ (some (.input false)) =
              varC 0 M.k₀ (6 * (i / 6) + 5) (some (.input false)) := by dsimp only [varC, spec, mkTableauSpec]; ring
          rw [Option.map_some, ← hidx_eq]; exact hx6.2
      · rw [dif_neg h1]
        by_cases h2 : i = 6 * x.length
        · rw [dif_pos h2, h2]
          simp only [spec, mkTableauSpec, specTmInitBit, evalTmplList, List.map_cons, List.map_nil, evalCNF3_cons, evalCNF3_nil,
            evalClauseTmpl_unit, evalClause3_unit, evalLitTmpl, evalLiteral, Bool.and_true,
            beq_iff_eq] at hInitDelim
          have hidx_eq : (2 * m) + Fintype.card (MicroHead M) + 6 * x.length * Fintype.card (M.K × Option (MTok M)) + 0 +
              specCIdx M M.k₀ (some (.input false)) =
              varC 0 M.k₀ (6 * x.length) (some (.input false)) := by dsimp only [varC, spec, mkTableauSpec]; ring
          rw [← hidx_eq]; exact hInitDelim
        · rw [dif_neg h2]
          by_cases h3 : i < 6 * x.length + 1 + 3 * m
          · rw [dif_pos h3]
            rw [evalCNF3_emitInitW] at hInitW
            set d := i - (6 * x.length + 1)
            set j := d / 3
            set rem := d % 3
            have hj_lt : j < m := by omega
            have hwj := hInitW j hj_lt
            have hact := hactive j hj_lt
            have hrem : rem = 0 ∨ rem = 1 ∨ rem = 2 := by omega
            rcases hrem with r0 | r1 | r2
            · have hc := hwj.1
              simp only [spec, mkTableauSpec, specTmInitW0, evalTmplList, List.map_cons, List.map_nil, evalCNF3_cons, evalCNF3_nil,
                evalClauseTmpl_pair, evalClause3_pair, evalLitTmpl, evalLiteral, Bool.and_true,
                Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
              have hiEq : i = 6 * x.length + 1 + 3 * j := by omega
              have hbase_eq : (2 * m) + Fintype.card (MicroHead M) + 6 * x.length * Fintype.card (M.K × Option (MTok M)) +
                  Fintype.card (M.K × Option (MTok M)) + 3 * j * Fintype.card (M.K × Option (MTok M)) + 0 =
                  (2 * m) + 0 * S + spec.nH + i * spec.nC := by rw [hiEq]; dsimp only [spec, mkTableauSpec]; ring
              by_cases hjl : j < w.length
              · rw [dif_pos hjl, if_pos r0]
                have ha : a (2 * j) = true := by simpa [hjl] using hact
                have hc1 := hc.1
                rw [show 0 + 2 * j + 0 + 0 = 2 * j by omega, ha] at hc1
                dsimp only [M] at hbase_eq; simpa only [varC, hbase_eq, Bool.true_eq_false, Bool.false_eq_true, false_or, or_false, M] using hc1
              · rw [dif_neg hjl]
                have ha : a (2 * j) = false := by simpa [hjl] using hact
                have hc2 := hc.2
                rw [show 0 + 2 * j + 0 + 0 = 2 * j by omega, ha] at hc2
                dsimp only [M] at hbase_eq; simpa only [varC, hbase_eq, Bool.true_eq_false, Bool.false_eq_true, false_or, or_false, M] using hc2
            · have hc := hwj.2.1
              simp only [spec, mkTableauSpec, specTmInitW1, evalTmplList, List.map_cons, List.map_nil, evalCNF3_cons, evalCNF3_nil,
                evalClauseTmpl_pair, evalClause3_pair] at hc
              simp only [evalClauseTmpl, evalClause3, evalLitTmpl, evalLiteral,
                Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
              have hiEq : i = 6 * x.length + 1 + (3 * j + 1) := by omega
              have hbase_eq : (2 * m) + Fintype.card (MicroHead M) + 6 * x.length * Fintype.card (M.K × Option (MTok M)) +
                  Fintype.card (M.K × Option (MTok M)) + (3 * j + 1) * Fintype.card (M.K × Option (MTok M)) + 0 =
                  (2 * m) + 0 * S + spec.nH + i * spec.nC := by rw [hiEq]; dsimp only [spec, mkTableauSpec]; ring
              by_cases hjl : j < w.length
              · rw [dif_pos hjl, if_neg (by omega), if_pos r1]
                have ha : a (2 * j) = true := by simpa [hjl] using hact
                have hwj_eq : w[j] = a (2 * j + 1) := by simp [w]
                rw [hwj_eq]
                cases hb : a (2 * j + 1) with
                | true =>
                    have hc1 := hc.1
                    rw [show 0 + 2 * j + 0 + 1 = 2 * j + 1 by omega,
                        show 0 + 2 * j + 0 + 0 = 2 * j by omega, ha, hb] at hc1
                    dsimp only [M] at hbase_eq; simpa only [varC, hbase_eq, Bool.true_eq_false, Bool.false_eq_true, false_or, or_false, M] using hc1
                | false =>
                    have hc2 := hc.2.1
                    rw [show 0 + 2 * j + 0 + 1 = 2 * j + 1 by omega,
                        show 0 + 2 * j + 0 + 0 = 2 * j by omega, ha, hb] at hc2
                    dsimp only [M] at hbase_eq; simpa only [varC, hbase_eq, Bool.true_eq_false, Bool.false_eq_true, false_or, or_false, M] using hc2
              · rw [dif_neg hjl]
                have ha : a (2 * j) = false := by simpa [hjl] using hact
                have hc3 := hc.2.2
                rw [show 0 + 2 * j + 0 + 0 = 2 * j by omega, ha] at hc3
                dsimp only [M] at hbase_eq; simpa only [varC, hbase_eq, Bool.true_eq_false, Bool.false_eq_true, false_or, or_false, M] using hc3
            · have hc := hwj.2.2
              simp only [spec, mkTableauSpec, specTmInitW2, evalTmplList, List.map_cons, List.map_nil, evalCNF3_cons, evalCNF3_nil,
                evalClauseTmpl_pair, evalClause3_pair, evalLitTmpl, evalLiteral, Bool.and_true,
                Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
              have hiEq : i = 6 * x.length + 1 + (3 * j + 2) := by omega
              have hbase_eq : (2 * m) + Fintype.card (MicroHead M) + 6 * x.length * Fintype.card (M.K × Option (MTok M)) +
                  Fintype.card (M.K × Option (MTok M)) + (3 * j + 2) * Fintype.card (M.K × Option (MTok M)) + 0 =
                  (2 * m) + 0 * S + spec.nH + i * spec.nC := by rw [hiEq]; dsimp only [spec, mkTableauSpec]; ring
              by_cases hjl : j < w.length
              · rw [dif_pos hjl, if_neg (by omega), if_neg (by omega)]
                have ha : a (2 * j) = true := by simpa [hjl] using hact
                have hc1 := hc.1
                rw [show 0 + 2 * j + 0 + 0 = 2 * j by omega, ha] at hc1
                dsimp only [M] at hbase_eq; simpa only [varC, hbase_eq, Bool.true_eq_false, Bool.false_eq_true, false_or, or_false, M] using hc1
              · rw [dif_neg hjl]
                have ha : a (2 * j) = false := by simpa [hjl] using hact
                have hc2 := hc.2
                rw [show 0 + 2 * j + 0 + 0 = 2 * j by omega, ha] at hc2
                dsimp only [M] at hbase_eq; simpa only [varC, hbase_eq, Bool.true_eq_false, Bool.false_eq_true, false_or, or_false, M] using hc2
          · rw [dif_neg h3]
            rw [evalCNF3_emitRepeatC] at hInitBlank
            let u := i - (6 * x.length + 1 + 3 * m)
            have hu : u < T + 1 := by omega
            have hbl := hInitBlank u hu
            simp only [spec, mkTableauSpec, specTmInitBlank, evalTmplList, List.map_cons, List.map_nil, evalCNF3_cons, evalCNF3_nil,
              evalClauseTmpl_unit, evalClause3_unit, evalLitTmpl, evalLiteral, Bool.and_true,
              beq_iff_eq] at hbl
            have hbase_eq : (2 * m) + Fintype.card (MicroHead M) + 6 * x.length * Fintype.card (M.K × Option (MTok M)) +
                Fintype.card (M.K × Option (MTok M)) + 3 * m * Fintype.card (M.K × Option (MTok M)) +
                u * Fintype.card (M.K × Option (MTok M)) + 0 =
                (2 * m) + 0 * S + spec.nH + i * spec.nC := by
              have hiEq : i = 6 * x.length + 1 + 3 * m + u := by omega
              rw [hiEq]; dsimp only [spec, mkTableauSpec]; ring
            dsimp only [M] at hbase_eq; simpa only [varC, hbase_eq, Bool.true_eq_false, Bool.false_eq_true, false_or, or_false, M] using hbl
    · -- Other stack k ≠ M.k₀
      have hnone : ((cfg 0).stk k)[i]? = none := by simp [cfg, initMicroCfg, hk, M]
      rw [hnone]
      rw [evalCNF3_emitRepeatC] at hInitOther
      have hio := hInitOther i hi
      rw [evalCNF3_eq_true_iff] at hio
      have hmem_k : k ∈ (Finset.univ : Finset M.K).toList.filter (fun k' => decide (k' ≠ M.k₀)) := by
        simp [hk]
      let cl : ClauseTmpl (specMaxOff M) :=
        ClauseTmpl.unit ⟨true, .baseC, false, ⟨specCIdx M k none, by dsimp only [specMaxOff]; have := specCIdx_lt M k none; omega⟩⟩
      have hcl_mem : evalClauseTmpl ⟨0, (2 * m), (2 * m) + spec.nH + i * spec.nC, S⟩ cl ∈
          evalTmplList ⟨0, (2 * m), (2 * m) + spec.nH + i * spec.nC, S⟩ (spec.tmList .initOther) := by
        apply List.mem_map_of_mem
        change cl ∈ specTmInitOther M
        unfold specTmInitOther
        exact List.mem_map_of_mem hmem_k
      have hev := hio _ hcl_mem
      simp only [cl, evalClauseTmpl_unit, evalClause3_unit, evalLitTmpl, evalLiteral,
        beq_iff_eq] at hev
      have heq : (2 * m) + spec.nH + i * spec.nC + 0 + specCIdx M k none = varC 0 k i none := by
        dsimp only [varC]; ring
      simpa only [heq] using hev
  -- 3. Horn-clause induction over t = 0 .. T
  rw [evalCNF3_emitSteps] at hSteps
  have hind : ∀ t ≤ T, a (varH t (cfg t).head) = true ∧
      ∀ k : M.K, ∀ i < cap, a (varC t k i ((cfg t).stk k)[i]?) = true := by
    intro t
    induction t with
    | zero => intro _; exact ⟨hbase_head, hbase_cell⟩
    | succ t ih =>
        intro ht
        obtain ⟨ihH, ihC⟩ := ih (by omega)
        obtain ⟨hSH, hSC⟩ := hSteps t (by omega)
        rw [evalCNF3_emitStepCells] at hSC
        have hmemH : (cfg t).head ∈ (Finset.univ : Finset (MicroHead M)).toList := by simp
        have hcfg_next : cfg (t + 1) = microStep inpA (cfg t) := Function.iterate_succ_apply' _ _ _
        have hstk_len : ∀ k : M.K, ((cfg t).stk k).length ≤ cap - 1 := by
          intro k
          have hgrow := microStep_iterate_stk_length_le inpA (initMicroCfg M (bitEncode (x, w))) k t
          have h0len : ((initMicroCfg M (bitEncode (x, w))).stk k).length ≤ 6 * x.length + 1 + 3 * m := by
            by_cases hk : k = M.k₀
            · subst hk
              simp only [initMicroCfg, ↓reduceIte, List.length_map, length_bitEncode_pair_eq]
              omega
            · simp [initMicroCfg, hk]
          dsimp only [cfg, cap]; omega
        have useSH : ∀ cl ∈ specTmStepHead inpA,
            evalClause3 a (evalClauseTmpl ⟨0, (2 * m) + t * S, 0, S⟩ cl) = true := by
          rw [evalCNF3_eq_true_iff] at hSH
          intro cl hcl
          exact hSH _ (List.mem_map_of_mem hcl)
        have useMid : ∀ i, i + 1 < cap → ∀ cl ∈ specTmStepCellMid inpA,
            evalClause3 a (evalClauseTmpl ⟨0, (2 * m) + t * S, (2 * m) + t * S + spec.nH + i * spec.nC, S⟩ cl) = true := by
          intro i hi cl hcl
          have h := hSC.1 i hi
          rw [evalCNF3_eq_true_iff] at h
          exact h _ (List.mem_map_of_mem hcl)
        have useLast : ∀ cl ∈ specTmStepCellLast inpA,
            evalClause3 a (evalClauseTmpl ⟨0, (2 * m) + t * S, (2 * m) + t * S + spec.nH + (cap - 1) * spec.nC, S⟩ cl) = true := by
          intro cl hcl
          have h := hSC.2 hcap_pos
          rw [evalCNF3_eq_true_iff] at h
          exact h _ (List.mem_map_of_mem hcl)
        let litH : LitTmpl (specMaxOff M) :=
          ⟨false, .baseH, false, ⟨specHIdx M (cfg t).head, by dsimp only [specMaxOff]; have := specHIdx_lt M (cfg t).head; omega⟩⟩
        have copyCell : ∀ k : M.K, ∀ i < cap,
            (∀ cl ∈ specCopyStackClauses M litH k,
              cl ∈ (if i + 1 < cap then specTmStepCellMid inpA else specTmStepCellLast inpA)) →
            a (varC (t + 1) k i ((cfg t).stk k)[i]?) = true := by
          intro k i hi hmem_all
          set s := ((cfg t).stk k)[i]?
          let cl : ClauseTmpl (specMaxOff M) :=
            ⟨litH,
             ⟨false, .baseC, false, ⟨specCIdx M k s, by dsimp only [specMaxOff]; have := specCIdx_lt M k s; omega⟩⟩,
             ⟨true, .baseC, true, ⟨specCIdx M k s, by dsimp only [specMaxOff]; have := specCIdx_lt M k s; omega⟩⟩⟩
          have hcl_in : cl ∈ (if i + 1 < cap then specTmStepCellMid inpA else specTmStepCellLast inpA) :=
            hmem_all cl (List.mem_map_of_mem (by simp))
          have hev : evalClause3 a (evalClauseTmpl ⟨0, (2 * m) + t * S, (2 * m) + t * S + spec.nH + i * spec.nC, S⟩ cl) = true := by
            by_cases hmid : i + 1 < cap
            · rw [if_pos hmid] at hcl_in
              exact useMid i hmid cl hcl_in
            · rw [if_neg hmid] at hcl_in
              have hiLast : i = cap - 1 := by omega
              rw [hiLast]
              exact useLast cl hcl_in
          simp only [cl, litH, evalClauseTmpl, evalLitTmpl, evalClause3, evalLiteral, Bool.or_eq_true,
            beq_iff_eq] at hev
          have h1 : (2 * m) + t * S + 0 + specHIdx M (cfg t).head = varH t (cfg t).head := by dsimp only [varH]; omega
          have h2 : (2 * m) + t * S + spec.nH + i * spec.nC + 0 + specCIdx M k s = varC t k i s := by dsimp only [varC]; omega
          have h3 : (2 * m) + t * S + spec.nH + i * spec.nC + S + specCIdx M k s = varC (t + 1) k i s := by
            dsimp only [varC]; ring
          rw [h1, h2, h3, ihH, ihC k i hi] at hev
          simpa using hev
        rw [hcfg_next]
        unfold microStep
        cases hact : microAction inpA (cfg t).head with
        | stay next =>
            dsimp only
            refine ⟨?_, fun k i hi => ?_⟩
            · let cl : ClauseTmpl (specMaxOff M) :=
                ClauseTmpl.pair litH
                  ⟨true, .baseH, true, ⟨specHIdx M next, by dsimp only [specMaxOff]; have := specHIdx_lt M next; omega⟩⟩
              have hcl : cl ∈ specTmStepHead inpA := by
                unfold specTmStepHead; rw [List.mem_flatMap]
                refine ⟨(cfg t).head, hmemH, ?_⟩
                simp [hact, cl, litH, M]
              have hev := useSH cl hcl
              simp only [cl, litH, evalClauseTmpl_pair, evalClause3_pair, evalLitTmpl,
                evalLiteral, Bool.or_eq_true, beq_iff_eq] at hev
              have h1 : (2 * m) + t * S + 0 + specHIdx M (cfg t).head = varH t (cfg t).head := by dsimp only [varH]; omega
              have h2 : (2 * m) + t * S + S + specHIdx M next = varH (t + 1) next := by dsimp only [varH]; ring
              rw [h1, h2, ihH] at hev
              simpa using hev
            · apply copyCell k i hi
              intro cl hcl
              split_ifs
              · unfold specTmStepCellMid; rw [List.mem_flatMap]
                refine ⟨(cfg t).head, hmemH, ?_⟩
                simp only [hact, List.mem_flatMap]; exact ⟨k, by simp, hcl⟩
              · unfold specTmStepCellLast; rw [List.mem_flatMap]
                refine ⟨(cfg t).head, hmemH, ?_⟩
                simp only [hact, List.mem_flatMap]; exact ⟨k, by simp, hcl⟩
        | push k0 tok next =>
            dsimp only
            refine ⟨?_, fun k i hi => ?_⟩
            · let cl : ClauseTmpl (specMaxOff M) :=
                ClauseTmpl.pair litH
                  ⟨true, .baseH, true, ⟨specHIdx M next, by dsimp only [specMaxOff]; have := specHIdx_lt M next; omega⟩⟩
              have hcl : cl ∈ specTmStepHead inpA := by
                unfold specTmStepHead; rw [List.mem_flatMap]
                refine ⟨(cfg t).head, hmemH, ?_⟩
                simp [hact, cl, litH, M]
              have hev := useSH cl hcl
              simp only [cl, litH, evalClauseTmpl_pair, evalClause3_pair, evalLitTmpl,
                evalLiteral, Bool.or_eq_true, beq_iff_eq] at hev
              have h1 : (2 * m) + t * S + 0 + specHIdx M (cfg t).head = varH t (cfg t).head := by dsimp only [varH]; omega
              have h2 : (2 * m) + t * S + S + specHIdx M next = varH (t + 1) next := by dsimp only [varH]; ring
              rw [h1, h2, ihH] at hev
              simpa using hev
            · by_cases hk : k = k0
              · subst hk
                simp only [Function.update_self]
                cases i with
                | zero =>
                    simp only [List.getElem?_cons_zero]
                    let cl : ClauseTmpl (specMaxOff M) :=
                      ClauseTmpl.pair litH
                        ⟨true, .baseH, true, ⟨Fintype.card (MicroHead M) + specCIdx M k (some tok),
                          by dsimp only [specMaxOff]; have := specCIdx_lt M k (some tok); omega⟩⟩
                    have hcl : cl ∈ specTmStepHead inpA := by
                      unfold specTmStepHead; rw [List.mem_flatMap]
                      refine ⟨(cfg t).head, hmemH, ?_⟩
                      simp [hact, cl, litH, M]
                    have hev := useSH cl hcl
                    simp only [cl, litH, evalClauseTmpl_pair, evalClause3_pair, evalLitTmpl,
                      evalLiteral, Bool.or_eq_true, beq_iff_eq] at hev
                    have h1 : (2 * m) + t * S + 0 + specHIdx M (cfg t).head = varH t (cfg t).head := by dsimp only [varH]; omega
                    have h2 : (2 * m) + t * S + S + (Fintype.card (MicroHead M) + specCIdx M k (some tok)) =
                        varC (t + 1) k 0 (some tok) := by dsimp only [varC, spec, mkTableauSpec]; ring
                    rw [h1, h2, ihH] at hev
                    simpa using hev
                | succ i' =>
                    simp only [List.getElem?_cons_succ]
                    set s := ((cfg t).stk k)[i']?
                    let cl : ClauseTmpl (specMaxOff M) :=
                      ⟨litH,
                       ⟨false, .baseC, false, ⟨specCIdx M k s, by dsimp only [specMaxOff]; have := specCIdx_lt M k s; omega⟩⟩,
                       ⟨true, .baseC, true, ⟨Fintype.card (M.K × Option (MTok M)) + specCIdx M k s,
                         by dsimp only [specMaxOff]; have := specCIdx_lt M k s; omega⟩⟩⟩
                    have hcl : cl ∈ specTmStepCellMid inpA := by
                      unfold specTmStepCellMid; rw [List.mem_flatMap]
                      refine ⟨(cfg t).head, hmemH, ?_⟩
                      simp only [hact, List.mem_flatMap]
                      refine ⟨k, by simp, ?_⟩
                      simp only [↓reduceIte]
                      exact List.mem_map_of_mem (by simp)
                    have hev := useMid i' (by omega) cl hcl
                    simp only [cl, litH, evalClauseTmpl, evalLitTmpl, evalClause3, evalLiteral,
                      Bool.or_eq_true, beq_iff_eq] at hev
                    have h1 : (2 * m) + t * S + 0 + specHIdx M (cfg t).head = varH t (cfg t).head := by dsimp only [varH]; omega
                    have h2 : (2 * m) + t * S + spec.nH + i' * spec.nC + 0 + specCIdx M k s = varC t k i' s := by
                      dsimp only [varC]; omega
                    have h3 : (2 * m) + t * S + spec.nH + i' * spec.nC + S + (Fintype.card (M.K × Option (MTok M)) + specCIdx M k s) =
                        varC (t + 1) k (i' + 1) s := by dsimp only [varC, spec, mkTableauSpec]; ring
                    rw [h1, h2, h3, ihH, ihC k i' (by omega)] at hev
                    simpa using hev
              · simp only [Function.update_of_ne hk]
                apply copyCell k i hi
                intro cl hcl
                split_ifs
                · unfold specTmStepCellMid; rw [List.mem_flatMap]
                  refine ⟨(cfg t).head, hmemH, ?_⟩
                  simp only [hact, List.mem_flatMap]
                  exact ⟨k, by simp, by rw [if_neg hk]; exact hcl⟩
                · unfold specTmStepCellLast; rw [List.mem_flatMap]
                  refine ⟨(cfg t).head, hmemH, ?_⟩
                  simp only [hact, List.mem_flatMap]
                  exact ⟨k, by simp, by rw [if_neg hk]; exact hcl⟩
        | peek k0 next =>
            dsimp only
            refine ⟨?_, fun k i hi => ?_⟩
            · set sTop := ((cfg t).stk k0).head?
              have hsTop_eq : sTop = ((cfg t).stk k0)[0]? := List.head?_eq_getElem?
              let cl : ClauseTmpl (specMaxOff M) :=
                ⟨litH,
                 ⟨false, .baseH, false, ⟨Fintype.card (MicroHead M) + specCIdx M k0 sTop,
                   by dsimp only [specMaxOff]; have := specCIdx_lt M k0 sTop; omega⟩⟩,
                 ⟨true, .baseH, true, ⟨specHIdx M (next sTop), by dsimp only [specMaxOff]; have := specHIdx_lt M (next sTop); omega⟩⟩⟩
              have hcl : cl ∈ specTmStepHead inpA := by
                unfold specTmStepHead; rw [List.mem_flatMap]
                refine ⟨(cfg t).head, hmemH, ?_⟩
                simp only [hact]
                exact List.mem_map_of_mem (by simp)
              have hev := useSH cl hcl
              simp only [cl, litH, evalClauseTmpl, evalLitTmpl, evalClause3, evalLiteral,
                Bool.or_eq_true, beq_iff_eq] at hev
              have h1 : (2 * m) + t * S + 0 + specHIdx M (cfg t).head = varH t (cfg t).head := by dsimp only [varH]; omega
              have h2 : (2 * m) + t * S + 0 + (Fintype.card (MicroHead M) + specCIdx M k0 sTop) = varC t k0 0 sTop := by
                dsimp only [varC, spec, mkTableauSpec]; ring
              have h3 : (2 * m) + t * S + S + specHIdx M (next sTop) = varH (t + 1) (next sTop) := by
                dsimp only [varH]; ring
              have ihTop : a (varC t k0 0 sTop) = true := by rw [hsTop_eq]; exact ihC k0 0 hcap_pos
              rw [h1, h2, h3, ihH, ihTop] at hev
              simpa using hev
            · apply copyCell k i hi
              intro cl hcl
              split_ifs
              · unfold specTmStepCellMid; rw [List.mem_flatMap]
                refine ⟨(cfg t).head, hmemH, ?_⟩
                simp only [hact, List.mem_flatMap]; exact ⟨k, by simp, hcl⟩
              · unfold specTmStepCellLast; rw [List.mem_flatMap]
                refine ⟨(cfg t).head, hmemH, ?_⟩
                simp only [hact, List.mem_flatMap]; exact ⟨k, by simp, hcl⟩
        | pop k0 next =>
            dsimp only
            refine ⟨?_, fun k i hi => ?_⟩
            · set sTop := ((cfg t).stk k0).head?
              have hsTop_eq : sTop = ((cfg t).stk k0)[0]? := List.head?_eq_getElem?
              let cl : ClauseTmpl (specMaxOff M) :=
                ⟨litH,
                 ⟨false, .baseH, false, ⟨Fintype.card (MicroHead M) + specCIdx M k0 sTop,
                   by dsimp only [specMaxOff]; have := specCIdx_lt M k0 sTop; omega⟩⟩,
                 ⟨true, .baseH, true, ⟨specHIdx M (next sTop), by dsimp only [specMaxOff]; have := specHIdx_lt M (next sTop); omega⟩⟩⟩
              have hcl : cl ∈ specTmStepHead inpA := by
                unfold specTmStepHead; rw [List.mem_flatMap]
                refine ⟨(cfg t).head, hmemH, ?_⟩
                simp only [hact]
                exact List.mem_map_of_mem (by simp)
              have hev := useSH cl hcl
              simp only [cl, litH, evalClauseTmpl, evalLitTmpl, evalClause3, evalLiteral,
                Bool.or_eq_true, beq_iff_eq] at hev
              have h1 : (2 * m) + t * S + 0 + specHIdx M (cfg t).head = varH t (cfg t).head := by dsimp only [varH]; omega
              have h2 : (2 * m) + t * S + 0 + (Fintype.card (MicroHead M) + specCIdx M k0 sTop) = varC t k0 0 sTop := by
                dsimp only [varC, spec, mkTableauSpec]; ring
              have h3 : (2 * m) + t * S + S + specHIdx M (next sTop) = varH (t + 1) (next sTop) := by
                dsimp only [varH]; ring
              have ihTop : a (varC t k0 0 sTop) = true := by rw [hsTop_eq]; exact ihC k0 0 hcap_pos
              rw [h1, h2, h3, ihH, ihTop] at hev
              simpa using hev
            · by_cases hk : k = k0
              · subst hk
                simp only [Function.update_self]
                by_cases hmid : i + 1 < cap
                · have htail_get : ((cfg t).stk k).tail[i]? = ((cfg t).stk k)[i + 1]? := by
                    cases (cfg t).stk k <;> simp
                  rw [htail_get]
                  set s := ((cfg t).stk k)[i + 1]?
                  let cl : ClauseTmpl (specMaxOff M) :=
                    ⟨litH,
                     ⟨false, .baseC, false, ⟨Fintype.card (M.K × Option (MTok M)) + specCIdx M k s,
                       by dsimp only [specMaxOff]; have := specCIdx_lt M k s; omega⟩⟩,
                     ⟨true, .baseC, true, ⟨specCIdx M k s, by dsimp only [specMaxOff]; have := specCIdx_lt M k s; omega⟩⟩⟩
                  have hcl : cl ∈ specTmStepCellMid inpA := by
                    unfold specTmStepCellMid; rw [List.mem_flatMap]
                    refine ⟨(cfg t).head, hmemH, ?_⟩
                    simp only [hact, List.mem_flatMap]
                    refine ⟨k, by simp, ?_⟩
                    simp only [↓reduceIte]
                    exact List.mem_map_of_mem (by simp)
                  have hev := useMid i hmid cl hcl
                  simp only [cl, litH, evalClauseTmpl, evalLitTmpl, evalClause3, evalLiteral,
                    Bool.or_eq_true, beq_iff_eq] at hev
                  have h1 : (2 * m) + t * S + 0 + specHIdx M (cfg t).head = varH t (cfg t).head := by dsimp only [varH]; omega
                  have h2 : (2 * m) + t * S + spec.nH + i * spec.nC + 0 + (Fintype.card (M.K × Option (MTok M)) + specCIdx M k s) =
                      varC t k (i + 1) s := by dsimp only [varC, spec, mkTableauSpec]; ring
                  have h3 : (2 * m) + t * S + spec.nH + i * spec.nC + S + specCIdx M k s = varC (t + 1) k i s := by
                    dsimp only [varC]; ring
                  rw [h1, h2, h3, ihH, ihC k (i + 1) hmid] at hev
                  simpa using hev
                · have hiLast : i = cap - 1 := by omega
                  have htail_none : ((cfg t).stk k).tail[i]? = none := by
                    rw [List.getElem?_eq_none_iff]
                    have := hstk_len k
                    simp only [List.length_tail]; omega
                  rw [htail_none, hiLast]
                  let cl : ClauseTmpl (specMaxOff M) :=
                    ClauseTmpl.pair litH
                      ⟨true, .baseC, true, ⟨specCIdx M k none, by dsimp only [specMaxOff]; have := specCIdx_lt M k none; omega⟩⟩
                  have hcl : cl ∈ specTmStepCellLast inpA := by
                    unfold specTmStepCellLast; rw [List.mem_flatMap]
                    refine ⟨(cfg t).head, hmemH, ?_⟩
                    simp only [hact, List.mem_flatMap]
                    refine ⟨k, by simp, ?_⟩
                    simp [cl, litH, M]
                  have hev := useLast cl hcl
                  simp only [cl, litH, evalClauseTmpl_pair, evalClause3_pair, evalLitTmpl,
                    evalLiteral, Bool.or_eq_true, beq_iff_eq] at hev
                  have h1 : (2 * m) + t * S + 0 + specHIdx M (cfg t).head = varH t (cfg t).head := by dsimp only [varH]; omega
                  have h2 : (2 * m) + t * S + spec.nH + (cap - 1) * spec.nC + S + specCIdx M k none =
                      varC (t + 1) k (cap - 1) none := by dsimp only [varC]; ring
                  rw [h1, h2, ihH] at hev
                  simpa using hev
              · simp only [Function.update_of_ne hk]
                apply copyCell k i hi
                intro cl hcl
                split_ifs
                · unfold specTmStepCellMid; rw [List.mem_flatMap]
                  refine ⟨(cfg t).head, hmemH, ?_⟩
                  simp only [hact, List.mem_flatMap]
                  exact ⟨k, by simp, by rw [if_neg hk]; exact hcl⟩
                · unfold specTmStepCellLast; rw [List.mem_flatMap]
                  refine ⟨(cfg t).head, hmemH, ?_⟩
                  simp only [hact, List.mem_flatMap]
                  exact ⟨k, by simp, by rw [if_neg hk]; exact hcl⟩
  -- 4. Acceptance check at t = T
  have hT_cell := (hind T le_rfl).2 M.k₁ 0 hcap_pos
  set sOut := ((cfg T).stk M.k₁)[0]?
  have hT_bound : maxStmtSize M * H.time.eval (bitEncode (x, w)).length ≤ T := by
    have hlen_le : (bitEncode (x, w)).length ≤ 6 * x.length + 1 + 3 * m := by
      rw [length_bitEncode_pair_eq]; omega
    exact Nat.mul_le_mul_left _ (poly_eval_mono H.time hlen_le)
  have hR_eq : outBitMTok inpA outA sOut = R (x, w) :=
    microRun_computes_R H x w T hT_bound
  refine ⟨w, hw_le, ?_⟩
  rw [← hR_eq]
  cases hout : outBitMTok inpA outA sOut with
  | true => rfl
  | false =>
      rw [evalCNF3_eq_true_iff] at hAccept
      let cl : ClauseTmpl (specMaxOff M) :=
        ClauseTmpl.unit ⟨false, .baseH, false,
          ⟨Fintype.card (MicroHead M) + specCIdx M M.k₁ sOut, by dsimp only [specMaxOff]; have := specCIdx_lt M M.k₁ sOut; omega⟩⟩
      have hcl : cl ∈ specTmAccept inpA outA := by
        unfold specTmAccept
        exact List.mem_map_of_mem (by simp [hout])
      have hev := hAccept _ (List.mem_map_of_mem hcl)
      dsimp only [spec, mkTableauSpec] at hev
      simp only [cl, evalClauseTmpl_unit, evalClause3_unit, evalLitTmpl,
        evalLiteral, beq_iff_eq] at hev
      have heq_idx : (2 * m) + T * S + 0 + (Fintype.card (MicroHead M) + specCIdx M M.k₁ sOut) =
          varC T M.k₁ 0 sOut := by dsimp only [varC, spec, mkTableauSpec]; ring
      rw [heq_idx, hT_cell] at hev
      cases hev

/-- **Completeness** of the uniform Horn-tableau 3-CNF formula. -/
private theorem tableau3CNF_complete {R : (List Bool × List Bool) → Bool}
    (H : TM2ComputableInPolyTime (bitEncode : List Bool × List Bool → List Bool)
      (bitEncode : Bool → List Bool) R)
    (p : Polynomial ℕ) (x : List Bool) :
    let spec := mkTableauSpec H.inputAlphabet H.outputAlphabet
    let m := p.eval x.length
    let T := maxStmtSize H.tm * H.time.eval (6 * x.length + 1 + 3 * m)
    let cap := 6 * x.length + 1 + 3 * m + T + 1
    let S := spec.nH + cap * spec.nC
    (∃ w : List Bool, w.length ≤ m ∧ R (x, w) = true) →
      SatisfiableCNF3 (tableau3CNFGen spec x m T cap S) := by
  classical
  dsimp only
  let M := H.tm
  let inpA := H.inputAlphabet
  let outA := H.outputAlphabet
  let spec := mkTableauSpec inpA outA
  let m := p.eval x.length
  let T := maxStmtSize M * H.time.eval (6 * x.length + 1 + 3 * m)
  let cap := 6 * x.length + 1 + 3 * m + T + 1
  let S := spec.nH + cap * spec.nC
  change (∃ w : List Bool, w.length ≤ m ∧ R (x, w) = true) →
    SatisfiableCNF3 (tableau3CNFGen spec x m T cap S)
  let varH (t : ℕ) (h : MicroHead M) : ℕ := (2 * m) + t * S + specHIdx M h
  let varC (t : ℕ) (k : M.K) (i : ℕ) (s : Option (MTok M)) : ℕ :=
    (2 * m) + t * S + spec.nH + i * spec.nC + specCIdx M k s
  have hcap_pos : 0 < cap := by simp [cap]
  rintro ⟨w, hw_le, hRw⟩
  let cfg (t : ℕ) : MicroCfg M := (microStep inpA)^[t] (initMicroCfg M (bitEncode (x, w)))
  let a : ℕ → Bool := fun v =>
    if v < 2 * m then
      if v % 2 = 0 then decide (v / 2 < w.length)
      else w.getD (v / 2) false
    else
      let rel := v - 2 * m
      let t := rel / S
      let off := rel % S
      if h_head : off < spec.nH then
        decide ((cfg t).head = spec.headEquiv.symm ⟨off, h_head⟩)
      else
        let rem := off - spec.nH
        let i := rem / spec.nC
        let c := rem % spec.nC
        if h_cell : c < spec.nC then
          let ks := spec.cellEquiv.symm ⟨c, h_cell⟩
          decide (((cfg t).stk ks.1)[i]? = ks.2)
        else false
  have hnH_pos : 0 < spec.nH := by
    have h0 : MicroHead M := (none, M.initialState)
    exact lt_of_le_of_lt (Nat.zero_le _) (specHIdx_lt M h0)
  have hS_pos : 0 < S := by dsimp only [S]; omega
  have ha_w0 : ∀ j < m, a (2 * j) = decide (j < w.length) := by
    intro j hj
    have h1 : 2 * j < 2 * m := by omega
    have h2 : (2 * j) % 2 = 0 := by omega
    have h3 : (2 * j) / 2 = j := by omega
    simp only [a, if_pos h1, if_pos h2, h3]
  have ha_w1 : ∀ j < m, a (2 * j + 1) = w.getD j false := by
    intro j hj
    have h1 : 2 * j + 1 < 2 * m := by omega
    have h2 : (2 * j + 1) % 2 ≠ 0 := by omega
    have h3 : (2 * j + 1) / 2 = j := by omega
    simp only [a, if_pos h1, if_neg h2, h3]
  have ha_H : ∀ (t : ℕ) (h : MicroHead M), a (varH t h) = decide ((cfg t).head = h) := by
    intro t h
    have hltH : specHIdx M h < spec.nH := specHIdx_lt M h
    have hltS : specHIdx M h < S := by dsimp only [S]; omega
    have hge : ¬(varH t h < 2 * m) := by dsimp only [varH]; omega
    have hsub : varH t h - 2 * m = t * S + specHIdx M h := by dsimp only [varH]; omega
    have hdiv : (t * S + specHIdx M h) / S = t := by
      rw [Nat.mul_comm, Nat.mul_add_div hS_pos, Nat.div_eq_of_lt hltS, Nat.add_zero]
    have hmod : (t * S + specHIdx M h) % S = specHIdx M h := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hltS]
    simp only [a, if_neg hge, hsub, hdiv, hmod, dif_pos hltH]
    have hsymm : spec.headEquiv.symm ⟨specHIdx M h, hltH⟩ = h := by
      have heq : (⟨specHIdx M h, hltH⟩ : Fin spec.nH) = spec.headEquiv h := Fin.ext rfl
      rw [heq]; exact spec.headEquiv.symm_apply_apply h
    rw [hsymm]
  have ha_C : ∀ (t : ℕ) (k : M.K) (i : ℕ) (hi : i < cap) (s : Option (MTok M)),
      a (varC t k i s) = decide (((cfg t).stk k)[i]? = s) := by
    intro t k i hi s
    have hltC : specCIdx M k s < spec.nC := specCIdx_lt M k s
    have hnC_pos : 0 < spec.nC := lt_of_le_of_lt (Nat.zero_le _) hltC
    have hltS : spec.nH + i * spec.nC + specCIdx M k s < S := by
      dsimp only [S]
      have h1 : (i + 1) * spec.nC ≤ cap * spec.nC := Nat.mul_le_mul_right _ hi
      rw [Nat.succ_mul] at h1
      omega
    have hge : ¬(varC t k i s < 2 * m) := by dsimp only [varC]; omega
    have hsub : varC t k i s - 2 * m = t * S + (spec.nH + i * spec.nC + specCIdx M k s) := by
      dsimp only [varC]; omega
    have hdiv : (t * S + (spec.nH + i * spec.nC + specCIdx M k s)) / S = t := by
      rw [Nat.mul_comm, Nat.mul_add_div hS_pos, Nat.div_eq_of_lt hltS, Nat.add_zero]
    have hmod : (t * S + (spec.nH + i * spec.nC + specCIdx M k s)) % S =
        spec.nH + i * spec.nC + specCIdx M k s := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hltS]
    have hnotH : ¬(spec.nH + i * spec.nC + specCIdx M k s < spec.nH) := by omega
    have hrem : spec.nH + i * spec.nC + specCIdx M k s - spec.nH = i * spec.nC + specCIdx M k s := by omega
    have hdivC : (i * spec.nC + specCIdx M k s) / spec.nC = i := by
      rw [Nat.mul_comm, Nat.mul_add_div hnC_pos, Nat.div_eq_of_lt hltC, Nat.add_zero]
    have hmodC : (i * spec.nC + specCIdx M k s) % spec.nC = specCIdx M k s := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hltC]
    simp only [a, if_neg hge, hsub, hdiv, hmod, dif_neg hnotH, hrem, hdivC, hmodC, dif_pos hltC]
    have hsymm : spec.cellEquiv.symm ⟨specCIdx M k s, hltC⟩ = (k, s) := by
      have heq : (⟨specCIdx M k s, hltC⟩ : Fin spec.nC) = spec.cellEquiv (k, s) := Fin.ext rfl
      rw [heq]; exact spec.cellEquiv.symm_apply_apply (k, s)
    rw [hsymm]
  refine ⟨a, ?_⟩
  simp only [tableau3CNFGen, evalCNF3_append, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · -- 1. Mono
    rw [evalCNF3_emitMono]
    intro j hj
    simp only [spec, mkTableauSpec, specTmMono, evalTmplList, List.map_cons, List.map_nil, evalCNF3_cons, evalCNF3_nil,
      evalClauseTmpl_pair, evalClause3_pair, evalLitTmpl, evalLiteral, Bool.and_true,
      Bool.or_eq_true, beq_iff_eq]
    rw [show 0 + 2 * j + 0 + 2 = 2 * (j + 1) by omega,
        show 0 + 2 * j + 0 + 0 = 2 * j by omega,
        ha_w0 (j + 1) (by omega), ha_w0 j (by omega)]
    by_cases hlt : j + 1 < w.length
    · right; simp [show j < w.length by omega]
    · left; simp [hlt]
  · -- 2. Init head
    simp only [spec, mkTableauSpec, specTmInitHead, evalTmplList, List.map_cons, List.map_nil, evalCNF3_cons, evalCNF3_nil,
      evalClauseTmpl_unit, evalClause3_unit, evalLitTmpl, evalLiteral, Bool.and_true,
      beq_iff_eq]
    have heq : (2 * m) + 0 + specHIdx M (cfg 0).head = varH 0 (cfg 0).head := by dsimp only [varH]; omega
    change a ((2 * m) + 0 + specHIdx M (cfg 0).head) = true
    rw [heq, ha_H]; simp
  · -- 3. Init other stacks
    rw [evalCNF3_emitRepeatC]
    intro i hi
    rw [evalCNF3_eq_true_iff]
    intro cl hcl
    unfold evalTmplList at hcl
    dsimp only [spec, mkTableauSpec] at hcl
    rw [List.mem_map] at hcl
    rcases hcl with ⟨ct, hct, rfl⟩
    unfold specTmInitOther at hct
    rw [List.mem_map] at hct
    rcases hct with ⟨k, hk, rfl⟩
    simp only [List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and,
      decide_eq_true_eq] at hk
    have heq : (2 * m) + Fintype.card (MicroHead H.tm) + i * Fintype.card (H.tm.K × Option (MTok H.tm)) + 0 + specCIdx H.tm k none = varC 0 k i none := by
      dsimp only [varC, spec, mkTableauSpec, M]; ring
    simp only [evalClauseTmpl_unit, evalClause3_unit, evalLitTmpl, evalLiteral,
      beq_iff_eq]
    rw [heq, ha_C 0 k i hi none]
    simp [cfg, initMicroCfg, hk, M]
  · -- 4a. Init x bits
    rw [evalCNF3_emitInitX]
    intro idx hidx
    have hdel := delimit_bitEncode_getElem?_six x idx hidx
    simp only [emitInitXBit, evalCNF3_append, Bool.and_eq_true, spec, mkTableauSpec,
      specTmInitBit, evalTmplList, List.map_cons, List.map_nil, evalCNF3_cons, evalCNF3_nil, evalClauseTmpl_unit, evalClause3_unit,
      evalLitTmpl, evalLiteral, Bool.and_true, beq_iff_eq]
    have hbit : ∀ d (hd : d < 6) (b : Bool),
        (delimit (bitEncode x))[6 * idx + d]? = some b →
        a ((2 * m) + Fintype.card (MicroHead M) + 6 * idx * Fintype.card (M.K × Option (MTok M)) +
          d * Fintype.card (M.K × Option (MTok M)) + 0 + specCIdx M M.k₀ (some (.input b))) = true := by
      intro d hd b hb
      have heq : (2 * m) + Fintype.card (MicroHead M) + 6 * idx * Fintype.card (M.K × Option (MTok M)) +
          d * Fintype.card (M.K × Option (MTok M)) + 0 + specCIdx M M.k₀ (some (.input b)) =
          varC 0 M.k₀ (6 * idx + d) (some (.input b)) := by dsimp only [varC, spec, mkTableauSpec]; ring
      rw [heq, ha_C 0 M.k₀ (6 * idx + d) (by omega) (some (.input b))]
      have hic := initMicroCfg_k0_cell M x w m hw_le (6 * idx + d)
      rw [dif_pos (by omega), hb] at hic
      rw [decide_eq_true_eq]; exact hic
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simpa only [Nat.zero_mul, Nat.add_zero] using hbit 0 (by omega) true hdel.1
    · simpa only [Nat.one_mul] using hbit 1 (by omega) true hdel.2.1
    · exact hbit 2 (by omega) true hdel.2.2.1
    · exact hbit 3 (by omega) x[idx] hdel.2.2.2.1
    · exact hbit 4 (by omega) true hdel.2.2.2.2.1
    · exact hbit 5 (by omega) false hdel.2.2.2.2.2
  · -- 4b. Init delim
    simp only [spec, mkTableauSpec, specTmInitBit, evalTmplList, List.map_cons, List.map_nil, evalCNF3_cons, evalCNF3_nil,
      evalClauseTmpl_unit, evalClause3_unit, evalLitTmpl, evalLiteral, Bool.and_true, beq_iff_eq]
    have heq : (2 * m) + Fintype.card (MicroHead M) + 6 * x.length * Fintype.card (M.K × Option (MTok M)) + 0 +
        specCIdx M M.k₀ (some (.input false)) =
        varC 0 M.k₀ (6 * x.length) (some (.input false)) := by dsimp only [varC, spec, mkTableauSpec]; ring
    rw [heq, ha_C 0 M.k₀ (6 * x.length) (by omega) (some (.input false))]
    have hic := initMicroCfg_k0_cell M x w m hw_le (6 * x.length)
    rw [dif_neg (by omega), dif_pos rfl] at hic
    rw [decide_eq_true_eq]; exact hic
  · -- 4c. Init witness triples
    rw [evalCNF3_emitInitW]
    intro j hj
    simp only [spec, mkTableauSpec, specTmInitW0, specTmInitW1, specTmInitW2,
      evalTmplList, List.map_cons, List.map_nil, evalCNF3_cons, evalCNF3_nil,
      evalClauseTmpl_pair, evalClause3_pair]
    simp only [evalClauseTmpl, evalClause3, evalLitTmpl, evalLiteral, Bool.and_true,
      Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    have hw0 : 0 + 2 * j + 0 + 0 = 2 * j := by omega
    have hw1 : 0 + 2 * j + 0 + 1 = 2 * j + 1 := by omega
    have hcellW : ∀ rem (s : Option (MTok M)),
        (2 * m) + Fintype.card (MicroHead M) + 6 * x.length * Fintype.card (M.K × Option (MTok M)) +
          Fintype.card (M.K × Option (MTok M)) + (3 * j + rem) * Fintype.card (M.K × Option (MTok M)) + 0 +
          specCIdx M M.k₀ s = varC 0 M.k₀ (6 * x.length + 1 + 3 * j + rem) s := by
      intro rem s; dsimp only [varC, spec, mkTableauSpec]; ring
    have hic0 := initMicroCfg_k0_cell M x w m hw_le (6 * x.length + 1 + 3 * j)
    have hic1 := initMicroCfg_k0_cell M x w m hw_le (6 * x.length + 1 + 3 * j + 1)
    have hic2 := initMicroCfg_k0_cell M x w m hw_le (6 * x.length + 1 + 3 * j + 2)
    have hdiv0 : (6 * x.length + 1 + 3 * j - (6 * x.length + 1)) / 3 = j := by omega
    have hmod0 : (6 * x.length + 1 + 3 * j - (6 * x.length + 1)) % 3 = 0 := by omega
    have hdiv1 : (6 * x.length + 1 + 3 * j + 1 - (6 * x.length + 1)) / 3 = j := by omega
    have hmod1 : (6 * x.length + 1 + 3 * j + 1 - (6 * x.length + 1)) % 3 = 1 := by omega
    have hdiv2 : (6 * x.length + 1 + 3 * j + 2 - (6 * x.length + 1)) / 3 = j := by omega
    have hmod2 : (6 * x.length + 1 + 3 * j + 2 - (6 * x.length + 1)) % 3 = 2 := by omega
    rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)] at hic0 hic1 hic2
    simp only [hdiv0, hmod0, hdiv1, hmod1, hdiv2, hmod2] at hic0 hic1 hic2
    by_cases hjl : j < w.length
    · have ha0 : a (2 * j) = true := by simpa [hjl] using ha_w0 j hj
      have ha1 : a (2 * j + 1) = w[j] := by
        rw [ha_w1 j hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl]; rfl
      rw [dif_pos hjl] at hic0 hic1 hic2
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
      · right
        rw [show (2 * m) + Fintype.card (MicroHead M) + 6 * x.length * Fintype.card (M.K × Option (MTok M)) +
            Fintype.card (M.K × Option (MTok M)) + 3 * j * Fintype.card (M.K × Option (MTok M)) + 0 +
            specCIdx M M.k₀ (some (.input true)) = varC 0 M.k₀ (6 * x.length + 1 + 3 * j) (some (.input true)) by
              simpa using hcellW 0 (some (.input true))]
        rw [ha_C 0 M.k₀ _ (by omega) _]; rw [decide_eq_true_eq]; exact hic0
      · left; rw [hw0, ha0]
      · cases hbj : w[j] with
        | true =>
            right
            rw [hcellW 1 (some (.input true)), ha_C 0 M.k₀ _ (by omega) _]; rw [decide_eq_true_eq]; simpa [cfg, hbj] using hic1
        | false => left; right; rw [hw1, ha1, hbj]
      · cases hbj : w[j] with
        | true => left; right; rw [hw1, ha1, hbj]
        | false =>
            right
            rw [hcellW 1 (some (.input false)), ha_C 0 M.k₀ _ (by omega) _]; rw [decide_eq_true_eq]; simpa [cfg, hbj] using hic1
      · left; rw [hw0, ha0]
      · right
        rw [hcellW 2 (some (.input false)), ha_C 0 M.k₀ _ (by omega) _]; rw [decide_eq_true_eq]; exact hic2
      · left; rw [hw0, ha0]
    · have ha0 : a (2 * j) = false := by simpa [hjl] using ha_w0 j hj
      rw [dif_neg hjl] at hic0 hic1 hic2
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
      · left; rw [hw0, ha0]
      · right
        rw [show (2 * m) + Fintype.card (MicroHead M) + 6 * x.length * Fintype.card (M.K × Option (MTok M)) +
            Fintype.card (M.K × Option (MTok M)) + 3 * j * Fintype.card (M.K × Option (MTok M)) + 0 +
            specCIdx M M.k₀ none = varC 0 M.k₀ (6 * x.length + 1 + 3 * j) none by
              simpa using hcellW 0 none]
        rw [ha_C 0 M.k₀ _ (by omega) _]; rw [decide_eq_true_eq]; exact hic0
      · left; left; rw [hw0, ha0]
      · left; left; rw [hw0, ha0]
      · right
        rw [hcellW 1 none, ha_C 0 M.k₀ _ (by omega) _]; rw [decide_eq_true_eq]; exact hic1
      · left; rw [hw0, ha0]
      · right
        rw [hcellW 2 none, ha_C 0 M.k₀ _ (by omega) _]; rw [decide_eq_true_eq]; exact hic2
  · -- 4d. Init blank padding
    rw [evalCNF3_emitRepeatC]
    intro u hu
    simp only [spec, mkTableauSpec, specTmInitBlank, evalTmplList, List.map_cons, List.map_nil, evalCNF3_cons, evalCNF3_nil,
      evalClauseTmpl_unit, evalClause3_unit, evalLitTmpl, evalLiteral, Bool.and_true, beq_iff_eq]
    have heq : (2 * m) + Fintype.card (MicroHead M) + 6 * x.length * Fintype.card (M.K × Option (MTok M)) +
        Fintype.card (M.K × Option (MTok M)) + 3 * m * Fintype.card (M.K × Option (MTok M)) +
        u * Fintype.card (M.K × Option (MTok M)) + 0 + specCIdx M M.k₀ none =
        varC 0 M.k₀ (6 * x.length + 1 + 3 * m + u) none := by dsimp only [varC, spec, mkTableauSpec]; ring
    rw [heq, ha_C 0 M.k₀ _ (by omega) none]
    have hic := initMicroCfg_k0_cell M x w m hw_le (6 * x.length + 1 + 3 * m + u)
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)] at hic
    rw [decide_eq_true_eq]; exact hic
  · -- 5. Transitions (t = 0 .. T - 1)
    rw [evalCNF3_emitSteps]
    intro t ht
    have hcfg_next : cfg (t + 1) = microStep inpA (cfg t) := Function.iterate_succ_apply' _ _ _
    have hstk_len : ∀ k : M.K, ((cfg t).stk k).length ≤ cap - 1 := by
      intro k
      have hgrow := microStep_iterate_stk_length_le inpA (initMicroCfg M (bitEncode (x, w))) k t
      have h0len : ((initMicroCfg M (bitEncode (x, w))).stk k).length ≤ 6 * x.length + 1 + 3 * m := by
        by_cases hk : k = M.k₀
        · subst hk
          simp only [initMicroCfg, ↓reduceIte, List.length_map, length_bitEncode_pair_eq]
          omega
        · simp [initMicroCfg, hk]
      dsimp only [cfg, cap]; omega
    refine ⟨?_, ?_⟩
    · -- 5a. stepHead
      rw [evalCNF3_eq_true_iff]
      intro cl hcl
      unfold evalTmplList at hcl
      dsimp only [spec, mkTableauSpec] at hcl
      rw [List.mem_map] at hcl
      rcases hcl with ⟨ct, hct, rfl⟩
      unfold specTmStepHead at hct
      rw [List.mem_flatMap] at hct
      rcases hct with ⟨h, _, hct⟩
      by_cases hh : (cfg t).head = h
      · subst hh
        cases hact : microAction inpA (cfg t).head with
        | stay next =>
            simp only [hact, List.mem_cons, List.not_mem_nil, or_false] at hct
            subst hct
            simp only [evalClauseTmpl_pair, evalClause3_pair, evalLitTmpl,
              evalLiteral, Bool.or_eq_true, beq_iff_eq]
            right
            have h2 : (2 * m) + t * S + S + specHIdx M next = varH (t + 1) next := by dsimp only [varH]; ring
            rw [h2, ha_H, hcfg_next]; simp [microStep, hact]
        | push k0 tok next =>
            simp only [hact, List.mem_cons, List.not_mem_nil, or_false] at hct
            rcases hct with rfl | rfl
            · simp only [evalClauseTmpl_pair, evalClause3_pair, evalLitTmpl,
                evalLiteral, Bool.or_eq_true, beq_iff_eq]
              right
              have h2 : (2 * m) + t * S + S + specHIdx M next = varH (t + 1) next := by dsimp only [varH]; ring
              rw [h2, ha_H, hcfg_next]; simp [microStep, hact]
            · simp only [evalClauseTmpl_pair, evalClause3_pair, evalLitTmpl,
                evalLiteral, Bool.or_eq_true, beq_iff_eq]
              right
              have h2 : (2 * m) + t * S + S + (Fintype.card (MicroHead M) + specCIdx M k0 (some tok)) =
                  varC (t + 1) k0 0 (some tok) := by dsimp only [varC, spec, mkTableauSpec]; ring
              rw [h2, ha_C (t + 1) k0 0 hcap_pos (some tok), hcfg_next]; simp [microStep, hact]
        | peek k0 next =>
            simp only [hact, List.mem_map] at hct
            rcases hct with ⟨sTop, _, rfl⟩
            simp only [evalClauseTmpl, evalLitTmpl, evalClause3, evalLiteral, Bool.or_eq_true, beq_iff_eq]
            have h2 : (2 * m) + t * S + 0 + (Fintype.card (MicroHead M) + specCIdx M k0 sTop) =
                varC t k0 0 sTop := by dsimp only [varC, spec, mkTableauSpec]; ring
            have h3 : (2 * m) + t * S + S + specHIdx M (next sTop) = varH (t + 1) (next sTop) := by
              dsimp only [varH]; ring
            rw [h2, h3, ha_C t k0 0 hcap_pos sTop, ha_H]
            by_cases hs : ((cfg t).stk k0)[0]? = sTop
            · right; rw [hcfg_next]; simp [microStep, hact, List.head?_eq_getElem?, hs]
            · left; right; simp [hs]
        | pop k0 next =>
            simp only [hact, List.mem_map] at hct
            rcases hct with ⟨sTop, _, rfl⟩
            simp only [evalClauseTmpl, evalLitTmpl, evalClause3, evalLiteral, Bool.or_eq_true, beq_iff_eq]
            have h2 : (2 * m) + t * S + 0 + (Fintype.card (MicroHead M) + specCIdx M k0 sTop) =
                varC t k0 0 sTop := by dsimp only [varC, spec, mkTableauSpec]; ring
            have h3 : (2 * m) + t * S + S + specHIdx M (next sTop) = varH (t + 1) (next sTop) := by
              dsimp only [varH]; ring
            rw [h2, h3, ha_C t k0 0 hcap_pos sTop, ha_H]
            by_cases hs : ((cfg t).stk k0)[0]? = sTop
            · right; rw [hcfg_next]; simp [microStep, hact, List.head?_eq_getElem?, hs]
            · left; right; simp [hs]
      · have hfalse : a ((2 * m) + t * S + 0 + specHIdx H.tm h) = false := by
          have heq : (2 * m) + t * S + 0 + specHIdx H.tm h = varH t h := by dsimp only [varH, M]; omega
          rw [heq, ha_H]; simp [hh]
        cases hact : microAction inpA h with
        | stay _ =>
            simp only [hact, List.mem_cons, List.not_mem_nil, or_false] at hct
            subst hct; simp only [evalClauseTmpl_pair, evalClause3_pair, evalLitTmpl, evalLiteral, hfalse, beq_self_eq_true, Bool.true_or]
        | push _ _ _ =>
            simp only [hact, List.mem_cons, List.not_mem_nil, or_false] at hct
            rcases hct with rfl | rfl <;>
              simp only [evalClauseTmpl_pair, evalClause3_pair, evalLitTmpl, evalLiteral, hfalse, beq_self_eq_true, Bool.true_or]
        | peek _ _ =>
            simp only [hact, List.mem_map] at hct
            rcases hct with ⟨_, _, rfl⟩
            simp only [evalClauseTmpl, evalLitTmpl, evalClause3, evalLiteral, hfalse, beq_self_eq_true, Bool.true_or]
        | pop _ _ =>
            simp only [hact, List.mem_map] at hct
            rcases hct with ⟨_, _, rfl⟩
            simp only [evalClauseTmpl, evalLitTmpl, evalClause3, evalLiteral, hfalse, beq_self_eq_true, Bool.true_or]
    · -- 5b. stepCells
      rw [evalCNF3_emitStepCells]
      have hcopy_ok : ∀ (i : ℕ) (hi : i < cap) (k : M.K) (s : Option (MTok M))
          (hunchanged : (cfg (t + 1)).stk k = (cfg t).stk k),
          evalClause3 a (evalClauseTmpl ⟨0, (2 * m) + t * S, (2 * m) + t * S + Fintype.card (MicroHead M) + i * Fintype.card (M.K × Option (MTok M)), S⟩
            (⟨⟨false, .baseH, false, ⟨specHIdx M (cfg t).head, by dsimp only [specMaxOff]; have := specHIdx_lt M (cfg t).head; omega⟩⟩,
             ⟨false, .baseC, false, ⟨specCIdx M k s, by dsimp only [specMaxOff]; have := specCIdx_lt M k s; omega⟩⟩,
             ⟨true, .baseC, true, ⟨specCIdx M k s, by dsimp only [specMaxOff]; have := specCIdx_lt M k s; omega⟩⟩⟩ : ClauseTmpl (specMaxOff M))) = true := by
        intro i hi k s hunchanged
        simp only [evalClauseTmpl, evalLitTmpl, evalClause3, evalLiteral, Bool.or_eq_true, beq_iff_eq]
        have h2 : (2 * m) + t * S + Fintype.card (MicroHead M) + i * Fintype.card (M.K × Option (MTok M)) + 0 + specCIdx M k s = varC t k i s := by
          dsimp only [varC, spec, mkTableauSpec]; ring
        have h3 : (2 * m) + t * S + Fintype.card (MicroHead M) + i * Fintype.card (M.K × Option (MTok M)) + S + specCIdx M k s = varC (t + 1) k i s := by
          dsimp only [varC, spec, mkTableauSpec]; ring
        rw [h2, h3, ha_C t k i hi s, ha_C (t + 1) k i hi s, hunchanged]
        by_cases hs : ((cfg t).stk k)[i]? = s
        · right; simp [hs]
        · left; right; simp [hs]
      refine ⟨fun i hi => ?_, fun _ => ?_⟩
      · -- Mid cells
        rw [evalCNF3_eq_true_iff]
        intro cl hcl
        unfold evalTmplList at hcl
        dsimp only [spec, mkTableauSpec] at hcl
        rw [List.mem_map] at hcl
        rcases hcl with ⟨ct, hct, rfl⟩
        unfold specTmStepCellMid at hct
        rw [List.mem_flatMap] at hct
        rcases hct with ⟨h, _, hct⟩
        by_cases hh : (cfg t).head = h
        · subst hh
          cases hact : microAction inpA (cfg t).head with
          | stay _ =>
              simp only [hact, specCopyStackClauses, List.mem_flatMap, List.mem_map] at hct
              rcases hct with ⟨k, _, s, _, rfl⟩
              exact hcopy_ok i (by omega) k s (by rw [hcfg_next]; simp [microStep, hact])
          | peek _ _ =>
              simp only [hact, specCopyStackClauses, List.mem_flatMap, List.mem_map] at hct
              rcases hct with ⟨k, _, s, _, rfl⟩
              exact hcopy_ok i (by omega) k s (by rw [hcfg_next]; simp [microStep, hact])
          | push k0 tok _ =>
              simp only [hact, List.mem_flatMap] at hct
              rcases hct with ⟨k, _, hct⟩
              by_cases hk : k = k0
              · subst hk
                simp only [↓reduceIte, List.mem_map] at hct
                rcases hct with ⟨s, _, rfl⟩
                simp only [evalClauseTmpl, evalLitTmpl, evalClause3, evalLiteral, Bool.or_eq_true, beq_iff_eq]
                have h2 : (2 * m) + t * S + Fintype.card (MicroHead M) + i * Fintype.card (M.K × Option (MTok M)) + 0 + specCIdx M k s = varC t k i s := by
                  dsimp only [varC, spec, mkTableauSpec]; ring
                have h3 : (2 * m) + t * S + Fintype.card (MicroHead M) + i * Fintype.card (M.K × Option (MTok M)) + S + (Fintype.card (M.K × Option (MTok M)) + specCIdx M k s) =
                    varC (t + 1) k (i + 1) s := by dsimp only [varC, spec, mkTableauSpec]; ring
                rw [h2, h3, ha_C t k i (by omega) s, ha_C (t + 1) k (i + 1) hi s, hcfg_next]
                simp only [microStep, hact, Function.update_self, List.getElem?_cons_succ]
                by_cases hs : ((cfg t).stk k)[i]? = s
                · right; simp [hs]
                · left; right; simp [hs]
              · simp only [if_neg hk, specCopyStackClauses, List.mem_map] at hct
                rcases hct with ⟨s, _, rfl⟩
                exact hcopy_ok i (by omega) k s (by rw [hcfg_next]; simp [microStep, hact, Function.update_of_ne hk])
          | pop k0 _ =>
              simp only [hact, List.mem_flatMap] at hct
              rcases hct with ⟨k, _, hct⟩
              by_cases hk : k = k0
              · subst hk
                simp only [↓reduceIte, List.mem_map] at hct
                rcases hct with ⟨s, _, rfl⟩
                simp only [evalClauseTmpl, evalLitTmpl, evalClause3, evalLiteral, Bool.or_eq_true, beq_iff_eq]
                have h2 : (2 * m) + t * S + Fintype.card (MicroHead M) + i * Fintype.card (M.K × Option (MTok M)) + 0 + (Fintype.card (M.K × Option (MTok M)) + specCIdx M k s) =
                    varC t k (i + 1) s := by dsimp only [varC, spec, mkTableauSpec]; ring
                have h3 : (2 * m) + t * S + Fintype.card (MicroHead M) + i * Fintype.card (M.K × Option (MTok M)) + S + specCIdx M k s = varC (t + 1) k i s := by
                  dsimp only [varC, spec, mkTableauSpec]; ring
                rw [h2, h3, ha_C t k (i + 1) hi s, ha_C (t + 1) k i (by omega) s, hcfg_next]
                have htail : ((cfg t).stk k).tail[i]? = ((cfg t).stk k)[i + 1]? := by
                  cases (cfg t).stk k <;> simp
                simp only [microStep, hact, Function.update_self, htail]
                by_cases hs : ((cfg t).stk k)[i + 1]? = s
                · right; simp [hs]
                · left; right; simp [hs]
              · simp only [if_neg hk, specCopyStackClauses, List.mem_map] at hct
                rcases hct with ⟨s, _, rfl⟩
                exact hcopy_ok i (by omega) k s (by rw [hcfg_next]; simp [microStep, hact, Function.update_of_ne hk])
        · have hfalse : a ((2 * m) + t * S + 0 + specHIdx H.tm h) = false := by
            have heq : (2 * m) + t * S + 0 + specHIdx H.tm h = varH t h := by dsimp only [varH, M]; omega
            rw [heq, ha_H]; simp [hh]
          cases hact : microAction inpA h with
          | stay _ | peek _ _ =>
              simp only [hact, specCopyStackClauses, List.mem_flatMap, List.mem_map] at hct
              rcases hct with ⟨_, _, _, _, rfl⟩
              simp only [evalClauseTmpl, evalLitTmpl, evalClause3, evalLiteral, hfalse, beq_self_eq_true, Bool.true_or]
          | push k0 _ _ | pop k0 _ =>
              simp only [hact, List.mem_flatMap] at hct
              rcases hct with ⟨k, _, hct⟩
              split_ifs at hct <;>
              · simp only [specCopyStackClauses, List.mem_map] at hct
                rcases hct with ⟨_, _, rfl⟩
                simp only [evalClauseTmpl, evalLitTmpl, evalClause3, evalLiteral, hfalse, beq_self_eq_true, Bool.true_or]
      · -- Last cell
        rw [evalCNF3_eq_true_iff]
        intro cl hcl
        unfold evalTmplList at hcl
        dsimp only [spec, mkTableauSpec] at hcl
        rw [List.mem_map] at hcl
        rcases hcl with ⟨ct, hct, rfl⟩
        unfold specTmStepCellLast at hct
        rw [List.mem_flatMap] at hct
        rcases hct with ⟨h, _, hct⟩
        by_cases hh : (cfg t).head = h
        · subst hh
          cases hact : microAction inpA (cfg t).head with
          | stay _ =>
              simp only [hact, specCopyStackClauses, List.mem_flatMap, List.mem_map] at hct
              rcases hct with ⟨k, _, s, _, rfl⟩
              exact hcopy_ok (cap - 1) (by omega) k s (by rw [hcfg_next]; simp [microStep, hact])
          | peek _ _ =>
              simp only [hact, specCopyStackClauses, List.mem_flatMap, List.mem_map] at hct
              rcases hct with ⟨k, _, s, _, rfl⟩
              exact hcopy_ok (cap - 1) (by omega) k s (by rw [hcfg_next]; simp [microStep, hact])
          | push k0 _ _ =>
              simp only [hact, List.mem_flatMap] at hct
              rcases hct with ⟨k, _, hct⟩
              by_cases hk : k = k0
              · simp [hk] at hct
              · simp only [if_neg hk, specCopyStackClauses, List.mem_map] at hct
                rcases hct with ⟨s, _, rfl⟩
                exact hcopy_ok (cap - 1) (by omega) k s (by rw [hcfg_next]; simp [microStep, hact, Function.update_of_ne hk])
          | pop k0 _ =>
              simp only [hact, List.mem_flatMap] at hct
              rcases hct with ⟨k, _, hct⟩
              by_cases hk : k = k0
              · subst hk
                simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hct
                subst hct
                simp only [evalClauseTmpl_pair, evalClause3_pair, evalLitTmpl,
                  evalLiteral, Bool.or_eq_true, beq_iff_eq]
                right
                have h2 : (2 * m) + t * S + Fintype.card (MicroHead M) + (cap - 1) * Fintype.card (M.K × Option (MTok M)) + S + specCIdx M k none =
                    varC (t + 1) k (cap - 1) none := by dsimp only [varC, spec, mkTableauSpec]; ring
                rw [h2, ha_C (t + 1) k (cap - 1) (by omega) none, hcfg_next]
                simp only [microStep, hact, Function.update_self]
                have hnone : ((cfg t).stk k).tail[cap - 1]? = none := by
                  rw [List.getElem?_eq_none_iff]
                  have := hstk_len k
                  simp only [List.length_tail]; omega
                simp [hnone]
              · simp only [if_neg hk, specCopyStackClauses, List.mem_map] at hct
                rcases hct with ⟨s, _, rfl⟩
                exact hcopy_ok (cap - 1) (by omega) k s (by rw [hcfg_next]; simp [microStep, hact, Function.update_of_ne hk])
        · have hfalse : a ((2 * m) + t * S + 0 + specHIdx H.tm h) = false := by
            have heq : (2 * m) + t * S + 0 + specHIdx H.tm h = varH t h := by dsimp only [varH, M]; omega
            rw [heq, ha_H]; simp [hh]
          cases hact : microAction inpA h with
          | stay _ | peek _ _ =>
              simp only [hact, specCopyStackClauses, List.mem_flatMap, List.mem_map] at hct
              rcases hct with ⟨_, _, _, _, rfl⟩
              simp only [evalClauseTmpl, evalLitTmpl, evalClause3, evalLiteral, hfalse, beq_self_eq_true, Bool.true_or]
          | push k0 _ _ =>
              simp only [hact, List.mem_flatMap] at hct
              rcases hct with ⟨k, _, hct⟩
              by_cases hk : k = k0
              · simp [hk] at hct
              · simp only [if_neg hk, specCopyStackClauses, List.mem_map] at hct
                rcases hct with ⟨_, _, rfl⟩
                simp only [evalClauseTmpl, evalLitTmpl, evalClause3, evalLiteral, hfalse, beq_self_eq_true, Bool.true_or]
          | pop k0 _ =>
              simp only [hact, List.mem_flatMap] at hct
              rcases hct with ⟨k, _, hct⟩
              by_cases hk : k = k0
              · simp only [if_pos hk, List.mem_cons, List.not_mem_nil, or_false] at hct
                subst hct
                simp only [evalClauseTmpl_pair, evalClause3_pair, evalLitTmpl, evalLiteral, hfalse, beq_self_eq_true, Bool.true_or]
              · simp only [if_neg hk, specCopyStackClauses, List.mem_map] at hct
                rcases hct with ⟨_, _, rfl⟩
                simp only [evalClauseTmpl, evalLitTmpl, evalClause3, evalLiteral, hfalse, beq_self_eq_true, Bool.true_or]
  · -- 6. Acceptance at t = T
    rw [evalCNF3_eq_true_iff]
    intro cl hcl
    unfold evalTmplList at hcl
    dsimp only [spec, mkTableauSpec] at hcl
    rw [List.mem_map] at hcl
    rcases hcl with ⟨ct, hct, rfl⟩
    unfold specTmAccept at hct
    rw [List.mem_map] at hct
    rcases hct with ⟨s, hs, rfl⟩
    simp only [List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and,
      Bool.not_eq_true'] at hs
    have hT_bound : maxStmtSize M * H.time.eval (bitEncode (x, w)).length ≤ T := by
      have hlen_le : (bitEncode (x, w)).length ≤ 6 * x.length + 1 + 3 * m := by
        rw [length_bitEncode_pair_eq]; omega
      exact Nat.mul_le_mul_left _ (poly_eval_mono H.time hlen_le)
    have hR_eq : outBitMTok inpA outA (((cfg T).stk M.k₁)[0]?) = R (x, w) :=
      microRun_computes_R H x w T hT_bound
    have hne : ((cfg T).stk M.k₁)[0]? ≠ s := by
      intro heq
      rw [heq, hs] at hR_eq
      rw [hRw] at hR_eq
      cases hR_eq
    simp only [evalClauseTmpl_unit, evalClause3_unit, evalLitTmpl, evalLiteral, beq_iff_eq]
    have heq_idx : (2 * m) + T * S + 0 + (Fintype.card (MicroHead M) + specCIdx M M.k₁ s) =
        varC T M.k₁ 0 s := by dsimp only [varC, spec, mkTableauSpec]; ring
    rw [heq_idx, ha_C T M.k₁ 0 hcap_pos s]
    simp [hne]

/-- **Soundness and Completeness of the Uniform Horn-Tableau 3-CNF Formula.** -/
private theorem tableau3CNF_sat_iff {R : (List Bool × List Bool) → Bool}
    (H : TM2ComputableInPolyTime (bitEncode : List Bool × List Bool → List Bool)
      (bitEncode : Bool → List Bool) R)
    (p : Polynomial ℕ) (x : List Bool) :
    let spec := mkTableauSpec H.inputAlphabet H.outputAlphabet
    let m := p.eval x.length
    let T := maxStmtSize H.tm * H.time.eval (6 * x.length + 1 + 3 * m)
    let cap := 6 * x.length + 1 + 3 * m + T + 1
    let S := spec.nH + cap * spec.nC
    SatisfiableCNF3 (tableau3CNFGen spec x m T cap S) ↔
      ∃ w : List Bool, w.length ≤ m ∧ R (x, w) = true :=
  ⟨tableau3CNF_sound H p x, tableau3CNF_complete H p x⟩

end HornTableau

/-! ## Section 7: Concrete Polynomial-Time `FinTM2` Cook–Levin Reduction Compiler -/

section Stage1UnaryPoly

/-- Intermediate encoding carrying raw input `x : List Bool` followed by a list of
`none`-delimited unary natural-number parameters. -/
private def encWithUnary (p : List Bool × List ℕ) : List (Option Bool) :=
  p.1.map some ++ (p.2.map fun k => none :: List.replicate k (some true)).flatten

/-- Specialized 5-tuple encoding `(x, m, T, cap, S)` bridging Stage 1 and Stage 2. -/
private def encParams5 (p : List Bool × ℕ × ℕ × ℕ × ℕ) : List (Option Bool) :=
  encWithUnary (p.1, [p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2])

private lemma encWithUnary_append_singleton (x : List Bool) (ks : List ℕ) (k : ℕ) :
    encWithUnary (x, ks ++ [k]) =
      encWithUnary (x, ks) ++ none :: List.replicate k (some true) := by
  simp [encWithUnary, List.append_assoc]

private lemma length_encWithUnary_x_le (x : List Bool) (ks : List ℕ) :
    x.length ≤ (encWithUnary (x, ks)).length := by
  simp only [encWithUnary, List.length_append, List.length_map]
  omega

private lemma length_encWithUnary_last_le (x : List Bool) (ks : List ℕ) (acc : ℕ) :
    acc ≤ (encWithUnary (x, ks ++ [acc])).length := by
  rw [encWithUnary_append_singleton]
  simp only [List.length_append, List.length_cons, List.length_replicate]
  omega

/-- Stage 1a: Lift `x : List Bool` to `encWithUnary (x, []) = x.map some`. -/
private noncomputable def toOptBoolTM :
    TM2ComputableInPolyTime (id : List Bool → List Bool) encWithUnary (fun x : List Bool => (x, [])) := by
  let Γ : Fin 3 → Type := fun
    | 0 => Bool
    | 1 => Option Bool
    | 2 => Option Bool
  let tm : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 2
      Γ := Γ
      Λ := Fin 2
      main := 0
      σ := Option (Option Bool)
      initialState := none
      m := fun
        | 0 =>
            .pop 0 (fun _ o => o.map some)
              (.branch Option.isSome
                (.push 1 (fun s => s.getD none) (.load (fun _ => none) (.goto fun _ => 0)))
                (.load (fun _ => none) (.goto fun _ => 1)))
        | 1 =>
            .pop 1 (fun _ o => o)
              (.branch Option.isSome
                (.push 2 (fun s => s.getD none) (.load (fun _ => none) (.goto fun _ => 1)))
                (.load (fun _ => none) .halt)) }
  let mkS : List Bool → List (Option Bool) → List (Option Bool) → ∀ k : Fin 3, List (Γ k)
    | a, _, _, 0 => a
    | _, b, _, 1 => b
    | _, _, c, 2 => c
  have hupd0 : ∀ a a' b c, Function.update (mkS a b c) 0 a' = mkS a' b c := by
    intro a a' b c; funext k; fin_cases k <;> rfl
  have hupd1 : ∀ a b b' c, Function.update (mkS a b c) 1 b' = mkS a b' c := by
    intro a b b' c; funext k; fin_cases k <;> rfl
  have hupd2 : ∀ a b c c', Function.update (mkS a b c) 2 c' = mkS a b c' := by
    intro a b c c'; funext k; fin_cases k <;> rfl
  have hrev : ∀ (bs acc : List (Option Bool)),
      EvalsToInTime tm.step ⟨some 1, none, mkS [] bs acc⟩
        (some ⟨none, none, mkS [] [] (bs.reverseAux acc)⟩) (bs.length + 1) := by
    intro bs
    induction bs with
    | nil =>
        intro acc
        have hstep : tm.step ⟨some 1, none, mkS [] [] acc⟩ = some ⟨none, none, mkS [] [] acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, hupd1]; rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b bs ih =>
        intro acc
        have hstep : tm.step ⟨some 1, none, mkS [] (b :: bs) acc⟩ =
            some ⟨some 1, none, mkS [] bs (b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, hupd1, hupd2]; rfl
        exact evalsToInTime_step hstep (ih (b :: acc))
  have hread : ∀ (xs : List Bool) (acc : List (Option Bool)),
      EvalsToInTime tm.step ⟨some 0, none, mkS xs acc []⟩
        (some ⟨some 1, none, mkS [] ((xs.map some).reverseAux acc) []⟩) (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro acc
        have hstep : tm.step ⟨some 0, none, mkS [] acc []⟩ = some ⟨some 1, none, mkS [] acc []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.map_none, Option.isSome_none, cond_false, hupd0]; rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro acc
        have hstep : tm.step ⟨some 0, none, mkS (b :: xs) acc []⟩ =
            some ⟨some 0, none, mkS xs (some b :: acc) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.map_some, Option.isSome_some, cond_true, Option.getD_some, hupd0, hupd1]; rfl
        exact evalsToInTime_step hstep (ih (some b :: acc))
  refine
    { tm := tm
      inputAlphabet := Equiv.refl Bool
      outputAlphabet := Equiv.refl (Option Bool)
      time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
      outputsFun := fun x => ?_ }
  have hinit : initList tm (x.map (Equiv.refl Bool).invFun) = ⟨some 0, none, mkS x [] []⟩ := by
    simp only [initList, tm]
    congr 1; funext k; fin_cases k <;> simp [mkS]
  have hhalt : haltList tm ((encWithUnary (x, [])).map (Equiv.refl (Option Bool)).invFun) =
      ⟨none, none, mkS [] [] (x.map some)⟩ := by
    simp only [haltList, encWithUnary, List.map_nil, List.flatten_nil, List.append_nil, tm]
    congr 1; funext k; fin_cases k <;> simp [mkS]
  change EvalsToInTime tm.step (initList tm (x.map (Equiv.refl Bool).invFun))
    (some (haltList tm ((encWithUnary (x, [])).map (Equiv.refl (Option Bool)).invFun)))
    ((Polynomial.C 2 * Polynomial.X + Polynomial.C 2).eval x.length)
  rw [hinit, hhalt]
  have h1 := hread x []
  have h2 := hrev ((x.map some).reverseAux []) []
  have htot := evalsToInTime_trans h1 h2
  have hres : ((x.map some).reverseAux []).reverseAux [] = x.map some := by
    simp [List.reverseAux_eq]
  rw [hres] at htot
  refine evalsToInTime_mono htot ?_
  simp only [List.reverseAux_eq, List.append_nil, List.length_reverse, List.length_map,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

/-- Stage 1b: Append a new unary `0` block (`[none]`) to `encWithUnary (x, ks)`. -/
private noncomputable def appendZeroTM :
    TM2ComputableInPolyTime encWithUnary encWithUnary (fun p => (p.1, p.2 ++ [0])) := by
  let tm : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 2
      Γ := fun _ => Option Bool
      Λ := Fin 2
      main := 0
      σ := Option (Option Bool)
      initialState := none
      m := fun
        | 0 =>
            .pop 0 (fun _ o => o)
              (.branch Option.isSome
                (.push 1 (fun s => s.getD none) (.load (fun _ => none) (.goto fun _ => 0)))
                (.push 1 (fun _ => none) (.load (fun _ => none) (.goto fun _ => 1))))
        | 1 =>
            .pop 1 (fun _ o => o)
              (.branch Option.isSome
                (.push 2 (fun s => s.getD none) (.load (fun _ => none) (.goto fun _ => 1)))
                (.load (fun _ => none) .halt)) }
  let mkS : List (Option Bool) → List (Option Bool) → List (Option Bool) →
      ∀ _k : Fin 3, List (Option Bool)
    | a, _, _, 0 => a
    | _, b, _, 1 => b
    | _, _, c, 2 => c
  have hupd0 : ∀ a a' b c, Function.update (mkS a b c) 0 a' = mkS a' b c := by
    intro a a' b c; funext k; fin_cases k <;> rfl
  have hupd1 : ∀ a b b' c, Function.update (mkS a b c) 1 b' = mkS a b' c := by
    intro a b b' c; funext k; fin_cases k <;> rfl
  have hupd2 : ∀ a b c c', Function.update (mkS a b c) 2 c' = mkS a b c' := by
    intro a b c c'; funext k; fin_cases k <;> rfl
  have hrev : ∀ (bs acc : List (Option Bool)),
      EvalsToInTime tm.step ⟨some 1, none, mkS [] bs acc⟩
        (some ⟨none, none, mkS [] [] (bs.reverseAux acc)⟩) (bs.length + 1) := by
    intro bs
    induction bs with
    | nil =>
        intro acc
        have hstep : tm.step ⟨some 1, none, mkS [] [] acc⟩ = some ⟨none, none, mkS [] [] acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, hupd1]; rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b bs ih =>
        intro acc
        have hstep : tm.step ⟨some 1, none, mkS [] (b :: bs) acc⟩ =
            some ⟨some 1, none, mkS [] bs (b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, hupd1, hupd2]; rfl
        exact evalsToInTime_step hstep (ih (b :: acc))
  have hcopy : ∀ (xs acc : List (Option Bool)),
      EvalsToInTime tm.step ⟨some 0, none, mkS xs acc []⟩
        (some ⟨some 1, none, mkS [] (none :: xs.reverseAux acc) []⟩) (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro acc
        have hstep : tm.step ⟨some 0, none, mkS [] acc []⟩ =
            some ⟨some 1, none, mkS [] (none :: acc) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, hupd0, hupd1]; rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro acc
        have hstep : tm.step ⟨some 0, none, mkS (b :: xs) acc []⟩ =
            some ⟨some 0, none, mkS xs (b :: acc) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, hupd0, hupd1]; rfl
        exact evalsToInTime_step hstep (ih (b :: acc))
  refine
    { tm := tm
      inputAlphabet := Equiv.refl (Option Bool)
      outputAlphabet := Equiv.refl (Option Bool)
      time := Polynomial.C 2 * Polynomial.X + Polynomial.C 3
      outputsFun := fun ⟨x, ks⟩ => ?_ }
  have hinit : initList tm ((encWithUnary (x, ks)).map (Equiv.refl (Option Bool)).invFun) =
      ⟨some 0, none, mkS (encWithUnary (x, ks)) [] []⟩ := by
    simp only [initList, tm]
    congr 1; funext k; fin_cases k <;> simp [mkS]
  have hhalt : haltList tm ((encWithUnary (x, ks ++ [0])).map (Equiv.refl (Option Bool)).invFun) =
      ⟨none, none, mkS [] [] (encWithUnary (x, ks) ++ [none])⟩ := by
    simp only [haltList, encWithUnary_append_singleton, List.replicate_zero, tm]
    congr 1; funext k; fin_cases k <;> simp [mkS]
  change EvalsToInTime tm.step
    (initList tm ((encWithUnary (x, ks)).map (Equiv.refl (Option Bool)).invFun))
    (some (haltList tm ((encWithUnary (x, ks ++ [0])).map (Equiv.refl (Option Bool)).invFun)))
    ((Polynomial.C 2 * Polynomial.X + Polynomial.C 3).eval (encWithUnary (x, ks)).length)
  rw [hinit, hhalt]
  have htot := evalsToInTime_trans (hcopy (encWithUnary (x, ks)) [])
    (hrev (none :: (encWithUnary (x, ks)).reverseAux []) [])
  have hres : (none :: (encWithUnary (x, ks)).reverseAux []).reverseAux [] =
      encWithUnary (x, ks) ++ [none] := by
    simp [List.reverseAux_eq]
  rw [hres] at htot
  refine evalsToInTime_mono htot ?_
  simp only [List.length_cons, List.reverseAux_eq, List.append_nil, List.length_reverse,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

/-- Pure Horner step on the last unary parameter of `(x, ks)`. -/
private def hornerStepFn (c : ℕ) : (List Bool × List ℕ) → (List Bool × List ℕ)
  | (x, ks) =>
      match ks.reverse with
      | [] => (x, [])
      | acc :: revRest => (x, revRest.reverse ++ [acc * x.length + c])

private inductive HStack
  | inp | xStk | xBak | accStk | resStk | out
  deriving DecidableEq

private instance : Fintype HStack where
  elems := {.inp, .xStk, .xBak, .accStk, .resStk, .out}
  complete := by intro s; cases s <;> simp

private abbrev HΓ : HStack → Type
  | .inp => Option Bool
  | .xStk => Unit
  | .xBak => Unit
  | .accStk => Unit
  | .resStk => Option Bool
  | .out => Option Bool

private inductive HLab (c : ℕ)
  | readX
  | moveRest
  | popAcc
  | pushC (i : Fin (c + 1))
  | mulOuter
  | mulCopyX
  | mulRestoreX
  | clearX
  | revOut
  deriving DecidableEq

private instance (c : ℕ) : Fintype (HLab c) :=
  Fintype.ofEquiv (Unit ⊕ Unit ⊕ Unit ⊕ Fin (c + 1) ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit)
    { toFun := fun
        | .inl () => .readX
        | .inr (.inl ()) => .moveRest
        | .inr (.inr (.inl ())) => .popAcc
        | .inr (.inr (.inr (.inl i))) => .pushC i
        | .inr (.inr (.inr (.inr (.inl ())))) => .mulOuter
        | .inr (.inr (.inr (.inr (.inr (.inl ()))))) => .mulCopyX
        | .inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))) => .mulRestoreX
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))) => .clearX
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ()))))))) => .revOut
      invFun := fun
        | .readX => .inl ()
        | .moveRest => .inr (.inl ())
        | .popAcc => .inr (.inr (.inl ()))
        | .pushC i => .inr (.inr (.inr (.inl i)))
        | .mulOuter => .inr (.inr (.inr (.inr (.inl ()))))
        | .mulCopyX => .inr (.inr (.inr (.inr (.inr (.inl ())))))
        | .mulRestoreX => .inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))
        | .clearX => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))
        | .revOut => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))))
      left_inv := by intro x; rcases x with ⟨⟩ | ⟨⟩ | ⟨⟩ | i | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ <;> rfl
      right_inv := by intro x; cases x <;> rfl }

/-- Stage 1c: Concrete poly-time `FinTM2` implementing `hornerStepFn c`:
`(x, ks ++ [acc]) ↦ (x, ks ++ [acc * x.length + c])`. -/
private noncomputable def hornerStepTM (c : ℕ) :
    TM2ComputableInPolyTime encWithUnary encWithUnary (hornerStepFn c) := by
  let tm : FinTM2 :=
    { K := HStack
      k₀ := .inp
      k₁ := .out
      Γ := HΓ
      Γk₀Fin := inferInstanceAs (Fintype (Option Bool))
      Λ := HLab c
      main := .readX
      σ := Option (Option Bool)
      initialState := none
      m := fun
        | .readX =>
            .pop .inp (fun _ o => o)
              (.branch (fun s => match s with | some (some _) => true | _ => false)
                (.push .resStk (fun s => s.getD none)
                  (.push .xStk (fun _ => ())
                    (.load (fun _ => none) (.goto fun _ => .readX))))
                (.branch (fun s => match s with | some none => true | _ => false)
                  (.push .resStk (fun _ => none)
                    (.load (fun _ => none) (.goto fun _ => .moveRest)))
                  (.load (fun _ => none) (.goto fun _ => .clearX))))
        | .moveRest =>
            .pop .inp (fun _ o => o)
              (.branch Option.isSome
                (.push .resStk (fun s => s.getD none)
                  (.load (fun _ => none) (.goto fun _ => .moveRest)))
                (.load (fun _ => none) (.goto fun _ => .popAcc)))
        | .popAcc =>
            .pop .resStk (fun _ o => o)
              (.branch (fun s => match s with | some (some _) => true | _ => false)
                (.push .accStk (fun _ => ())
                  (.load (fun _ => none) (.goto fun _ => .popAcc)))
                (.branch (fun s => match s with | some none => true | _ => false)
                  (.push .resStk (fun _ => none)
                    (.load (fun _ => none) (.goto fun _ => .pushC ⟨0, by omega⟩)))
                  (.load (fun _ => none) (.goto fun _ => .clearX))))
        | .pushC i =>
            if h : i.val < c then
              .push .resStk (fun _ => some true)
                (.load (fun _ => none) (.goto fun _ => .pushC ⟨i.val + 1, by omega⟩))
            else
              .load (fun _ => none) (.goto fun _ => .mulOuter)
        | .mulOuter =>
            .pop .accStk (fun _ o => o.map fun _ => none)
              (.branch Option.isSome
                (.load (fun _ => none) (.goto fun _ => .mulCopyX))
                (.load (fun _ => none) (.goto fun _ => .clearX)))
        | .mulCopyX =>
            .pop .xStk (fun _ o => o.map fun _ => none)
              (.branch Option.isSome
                (.push .xBak (fun _ => ())
                  (.push .resStk (fun _ => some true)
                    (.load (fun _ => none) (.goto fun _ => .mulCopyX))))
                (.load (fun _ => none) (.goto fun _ => .mulRestoreX)))
        | .mulRestoreX =>
            .pop .xBak (fun _ o => o.map fun _ => none)
              (.branch Option.isSome
                (.push .xStk (fun _ => ())
                  (.load (fun _ => none) (.goto fun _ => .mulRestoreX)))
                (.load (fun _ => none) (.goto fun _ => .mulOuter)))
        | .clearX =>
            .pop .xStk (fun _ o => o.map fun _ => none)
              (.branch Option.isSome
                (.load (fun _ => none) (.goto fun _ => .clearX))
                (.load (fun _ => none) (.goto fun _ => .revOut)))
        | .revOut =>
            .pop .resStk (fun _ o => o)
              (.branch Option.isSome
                (.push .out (fun s => s.getD none)
                  (.load (fun _ => none) (.goto fun _ => .revOut)))
                (.load (fun _ => none) .halt)) }
  let mkS : List (Option Bool) → List Unit → List Unit → List Unit →
      List (Option Bool) → List (Option Bool) → ∀ k : HStack, List (HΓ k)
    | a, _, _, _, _, _, .inp => a
    | _, b, _, _, _, _, .xStk => b
    | _, _, d, _, _, _, .xBak => d
    | _, _, _, e, _, _, .accStk => e
    | _, _, _, _, f, _, .resStk => f
    | _, _, _, _, _, g, .out => g
  have hupd_inp : ∀ a a' b d e f g, Function.update (mkS a b d e f g) .inp a' = mkS a' b d e f g := by
    intro a a' b d e f g; funext k; cases k <;> rfl
  have hupd_x : ∀ a b b' d e f g, Function.update (mkS a b d e f g) .xStk b' = mkS a b' d e f g := by
    intro a b b' d e f g; funext k; cases k <;> rfl
  have hupd_xb : ∀ a b d d' e f g, Function.update (mkS a b d e f g) .xBak d' = mkS a b d' e f g := by
    intro a b d d' e f g; funext k; cases k <;> rfl
  have hupd_acc : ∀ a b d e e' f g, Function.update (mkS a b d e f g) .accStk e' = mkS a b d e' f g := by
    intro a b d e e' f g; funext k; cases k <;> rfl
  have hupd_res : ∀ a b d e f f' g, Function.update (mkS a b d e f g) .resStk f' = mkS a b d e f' g := by
    intro a b d e f f' g; funext k; cases k <;> rfl
  have hupd_out : ∀ a b d e f g g', Function.update (mkS a b d e f g) .out g' = mkS a b d e f g' := by
    intro a b d e f g g'; funext k; cases k <;> rfl
  have hrevOut : ∀ (rs out : List (Option Bool)),
      EvalsToInTime tm.step ⟨some .revOut, none, mkS [] [] [] [] rs out⟩
        (some ⟨none, none, mkS [] [] [] [] [] (rs.reverseAux out)⟩) (rs.length + 1) := by
    intro rs
    induction rs with
    | nil =>
        intro out
        have hstep : tm.step ⟨some .revOut, none, mkS [] [] [] [] [] out⟩ =
            some ⟨none, none, mkS [] [] [] [] [] out⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, hupd_res]; rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons r rs ih =>
        intro out
        have hstep : tm.step ⟨some .revOut, none, mkS [] [] [] [] (r :: rs) out⟩ =
            some ⟨some .revOut, none, mkS [] [] [] [] rs (r :: out)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, hupd_res, hupd_out]; rfl
        exact evalsToInTime_step hstep (ih (r :: out))
  have hclearX : ∀ (xs : List Unit) (rs : List (Option Bool)),
      EvalsToInTime tm.step ⟨some .clearX, none, mkS [] xs [] [] rs []⟩
        (some ⟨some .revOut, none, mkS [] [] [] [] rs []⟩) (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro rs
        have hstep : tm.step ⟨some .clearX, none, mkS [] [] [] [] rs []⟩ =
            some ⟨some .revOut, none, mkS [] [] [] [] rs []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.map_none, Option.isSome_none, cond_false, hupd_x]; rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons u xs ih =>
        intro rs
        have hstep : tm.step ⟨some .clearX, none, mkS [] (u :: xs) [] [] rs []⟩ =
            some ⟨some .clearX, none, mkS [] xs [] [] rs []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.map_some, Option.isSome_some, cond_true, hupd_x]; rfl
        exact evalsToInTime_step hstep (ih rs)
  have hmulRestore : ∀ (xb xs acc : List Unit) (rs : List (Option Bool)),
      EvalsToInTime tm.step ⟨some .mulRestoreX, none, mkS [] xs xb acc rs []⟩
        (some ⟨some .mulOuter, none, mkS [] (List.replicate xb.length () ++ xs) [] acc rs []⟩)
        (xb.length + 1) := by
    intro xb
    induction xb with
    | nil =>
        intro xs acc rs
        have hstep : tm.step ⟨some .mulRestoreX, none, mkS [] xs [] acc rs []⟩ =
            some ⟨some .mulOuter, none, mkS [] xs [] acc rs []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.map_none, Option.isSome_none, cond_false, hupd_xb]; rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons u xb ih =>
        intro xs acc rs
        have hstep : tm.step ⟨some .mulRestoreX, none, mkS [] xs (u :: xb) acc rs []⟩ =
            some ⟨some .mulRestoreX, none, mkS [] (() :: xs) xb acc rs []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.map_some, Option.isSome_some, cond_true, hupd_xb, hupd_x]; rfl
        have hrest := ih (() :: xs) acc rs
        have hrep : List.replicate xb.length () ++ () :: xs = List.replicate (u :: xb).length () ++ xs := by
          simp [List.replicate_succ', List.append_assoc]
        rw [hrep] at hrest
        exact evalsToInTime_step hstep hrest
  have hmulCopy : ∀ (xs xb acc : List Unit) (rs : List (Option Bool)),
      EvalsToInTime tm.step ⟨some .mulCopyX, none, mkS [] xs xb acc rs []⟩
        (some ⟨some .mulRestoreX, none,
          mkS [] [] (List.replicate xs.length () ++ xb) acc (List.replicate xs.length (some true) ++ rs) []⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro xb acc rs
        have hstep : tm.step ⟨some .mulCopyX, none, mkS [] [] xb acc rs []⟩ =
            some ⟨some .mulRestoreX, none, mkS [] [] xb acc rs []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.map_none, Option.isSome_none, cond_false, hupd_x]; rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons u xs ih =>
        intro xb acc rs
        have hstep : tm.step ⟨some .mulCopyX, none, mkS [] (u :: xs) xb acc rs []⟩ =
            some ⟨some .mulCopyX, none, mkS [] xs (() :: xb) acc (some true :: rs) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.map_some, Option.isSome_some, cond_true, hupd_x, hupd_xb, hupd_res]; rfl
        have hrest := ih (() :: xb) acc (some true :: rs)
        have hrep1 : List.replicate xs.length () ++ () :: xb = List.replicate (u :: xs).length () ++ xb := by
          simp [List.replicate_succ', List.append_assoc]
        have hrep2 : List.replicate xs.length (some true) ++ some true :: rs =
            List.replicate (u :: xs).length (some true) ++ rs := by
          simp [List.replicate_succ', List.append_assoc]
        rw [hrep1, hrep2] at hrest
        exact evalsToInTime_step hstep hrest
  have hmulOuter : ∀ (acc : List Unit) (nx : ℕ) (rs : List (Option Bool)),
      EvalsToInTime tm.step ⟨some .mulOuter, none, mkS [] (List.replicate nx ()) [] acc rs []⟩
        (some ⟨some .clearX, none,
          mkS [] (List.replicate nx ()) [] [] (List.replicate (acc.length * nx) (some true) ++ rs) []⟩)
        (acc.length * (2 * nx + 3) + 1) := by
    intro acc
    induction acc with
    | nil =>
        intro nx rs
        have hstep : tm.step ⟨some .mulOuter, none, mkS [] (List.replicate nx ()) [] [] rs []⟩ =
            some ⟨some .clearX, none, mkS [] (List.replicate nx ()) [] [] rs []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.map_none, Option.isSome_none, cond_false, hupd_acc]; rfl
        simp only [List.length_nil, Nat.zero_mul, List.replicate_zero, List.nil_append]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons u acc ih =>
        intro nx rs
        have hstep : tm.step ⟨some .mulOuter, none, mkS [] (List.replicate nx ()) [] (u :: acc) rs []⟩ =
            some ⟨some .mulCopyX, none, mkS [] (List.replicate nx ()) [] acc rs []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.map_some, Option.isSome_some, cond_true, hupd_acc]; rfl
        have hc := hmulCopy (List.replicate nx ()) [] acc rs
        simp only [List.length_replicate, List.append_nil] at hc
        have hr := hmulRestore (List.replicate nx ()) [] acc (List.replicate nx (some true) ++ rs)
        simp only [List.length_replicate, List.append_nil] at hr
        have hrest := ih nx (List.replicate nx (some true) ++ rs)
        have hrep : List.replicate (acc.length * nx) (some true) ++
            (List.replicate nx (some true) ++ rs) =
            List.replicate ((u :: acc).length * nx) (some true) ++ rs := by
          rw [← List.append_assoc, ← List.replicate_add]
          congr 2; simp only [List.length_cons, Nat.succ_mul]
        rw [hrep] at hrest
        have hchain := evalsToInTime_step hstep (evalsToInTime_trans hc (evalsToInTime_trans hr hrest))
        refine evalsToInTime_mono hchain ?_
        simp only [List.length_cons, Nat.succ_mul]
        omega
  have hpushC : ∀ (k : ℕ) (hk : k ≤ c) (xs acc : List Unit) (rs : List (Option Bool)),
      EvalsToInTime tm.step ⟨some (.pushC ⟨c - k, by omega⟩), none, mkS [] xs [] acc rs []⟩
        (some ⟨some .mulOuter, none, mkS [] xs [] acc (List.replicate k (some true) ++ rs) []⟩)
        (k + 1) := by
    intro k
    induction k with
    | zero =>
        intro _ xs acc rs
        have hstep : tm.step ⟨some (.pushC ⟨c - 0, by omega⟩), none, mkS [] xs [] acc rs []⟩ =
            some ⟨some .mulOuter, none, mkS [] xs [] acc rs []⟩ := by
          have hnot : ¬(c - 0 < c) := by omega
          simp only [FinTM2.step, TM2.step, tm, dif_neg hnot, TM2.stepAux]; rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ k ih =>
        intro hk xs acc rs
        have hlt : c - (k + 1) < c := by omega
        have hstep : tm.step ⟨some (.pushC ⟨c - (k + 1), by omega⟩), none, mkS [] xs [] acc rs []⟩ =
            some ⟨some (.pushC ⟨c - k, by omega⟩), none, mkS [] xs [] acc (some true :: rs) []⟩ := by
          have heq : (⟨c - (k + 1) + 1, by omega⟩ : Fin (c + 1)) = ⟨c - k, by omega⟩ := by
            ext; dsimp only; omega
          simp only [FinTM2.step, TM2.step, tm, dif_pos hlt, TM2.stepAux, hupd_res, heq]; rfl
        have hrest := ih (by omega) xs acc (some true :: rs)
        have hrep : List.replicate k (some true) ++ some true :: rs =
            List.replicate (k + 1) (some true) ++ rs := by
          simp [List.replicate_succ', List.append_assoc]
        rw [hrep] at hrest
        exact evalsToInTime_step hstep hrest
  have hpopAcc : ∀ (k : ℕ) (xs acc : List Unit) (rs : List (Option Bool)),
      EvalsToInTime tm.step
        ⟨some .popAcc, none, mkS [] xs [] acc (List.replicate k (some true) ++ none :: rs) []⟩
        (some ⟨some (.pushC ⟨0, by omega⟩), none,
          mkS [] xs [] (List.replicate k () ++ acc) (none :: rs) []⟩)
        (k + 1) := by
    intro k
    induction k with
    | zero =>
        intro xs acc rs
        have hstep : tm.step ⟨some .popAcc, none, mkS [] xs [] acc (none :: rs) []⟩ =
            some ⟨some (.pushC ⟨0, by omega⟩), none, mkS [] xs [] acc (none :: rs) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            cond_false, cond_true, hupd_res]; rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ k ih =>
        intro xs acc rs
        have hstep : tm.step
            ⟨some .popAcc, none, mkS [] xs [] acc (some true :: (List.replicate k (some true) ++ none :: rs)) []⟩ =
            some ⟨some .popAcc, none, mkS [] xs [] (() :: acc) (List.replicate k (some true) ++ none :: rs) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            cond_true, hupd_res, hupd_acc]; rfl
        have hrest := ih xs (() :: acc) rs
        have hrep : List.replicate k () ++ () :: acc = List.replicate (k + 1) () ++ acc := by
          simp [List.replicate_succ', List.append_assoc]
        rw [hrep] at hrest
        exact evalsToInTime_step hstep hrest
  have hmoveRest : ∀ (rest : List (Option Bool)) (xs : List Unit) (rs : List (Option Bool)),
      EvalsToInTime tm.step ⟨some .moveRest, none, mkS rest xs [] [] rs []⟩
        (some ⟨some .popAcc, none, mkS [] xs [] [] (rest.reverseAux rs) []⟩) (rest.length + 1) := by
    intro rest
    induction rest with
    | nil =>
        intro xs rs
        have hstep : tm.step ⟨some .moveRest, none, mkS [] xs [] [] rs []⟩ =
            some ⟨some .popAcc, none, mkS [] xs [] [] rs []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, hupd_inp]; rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons t rest ih =>
        intro xs rs
        have hstep : tm.step ⟨some .moveRest, none, mkS (t :: rest) xs [] [] rs []⟩ =
            some ⟨some .moveRest, none, mkS rest xs [] [] (t :: rs) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, hupd_inp, hupd_res]; rfl
        exact evalsToInTime_step hstep (ih xs (t :: rs))
  have hreadX : ∀ (x : List Bool) (tail : List (Option Bool)) (nx : ℕ) (rs : List (Option Bool)),
      EvalsToInTime tm.step ⟨some .readX, none, mkS (x.map some ++ tail) (List.replicate nx ()) [] [] rs []⟩
        (some ⟨some .readX, none,
          mkS tail (List.replicate (nx + x.length) ()) [] [] ((x.map some).reverseAux rs) []⟩)
        x.length := by
    intro x
    induction x with
    | nil =>
        intro tail nx rs
        simpa using EvalsToInTime.refl tm.step ⟨some .readX, none, mkS tail (List.replicate nx ()) [] [] rs []⟩
    | cons b x ih =>
        intro tail nx rs
        have hstep : tm.step
            ⟨some .readX, none, mkS (some b :: (x.map some ++ tail)) (List.replicate nx ()) [] [] rs []⟩ =
            some ⟨some .readX, none,
              mkS (x.map some ++ tail) (List.replicate (nx + 1) ()) [] [] (some b :: rs) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            cond_true, Option.getD_some, hupd_inp, hupd_res, hupd_x, List.replicate_succ]; rfl
        have hrest := ih tail (nx + 1) (some b :: rs)
        have hlen : nx + 1 + x.length = nx + (b :: x).length := by simp; omega
        rw [hlen] at hrest
        exact evalsToInTime_step hstep hrest
  refine
    { tm := tm
      inputAlphabet := Equiv.refl (Option Bool)
      outputAlphabet := Equiv.refl (Option Bool)
      time := Polynomial.C 3 * Polynomial.X ^ 2 + Polynomial.C 9 * Polynomial.X + Polynomial.C (2 * c + 10)
      outputsFun := fun ⟨x, ks⟩ => ?_ }
  have hinit : initList tm ((encWithUnary (x, ks)).map (Equiv.refl (Option Bool)).invFun) =
      ⟨some .readX, none, mkS (encWithUnary (x, ks)) [] [] [] [] []⟩ := by
    simp only [initList, tm]
    congr 1; funext k; cases k <;> simp [mkS]
  have hhalt : haltList tm ((encWithUnary (hornerStepFn c (x, ks))).map (Equiv.refl (Option Bool)).invFun) =
      ⟨none, none, mkS [] [] [] [] [] (encWithUnary (hornerStepFn c (x, ks)))⟩ := by
    simp only [haltList, tm]
    congr 1; funext k; cases k <;> simp [mkS]
  change EvalsToInTime tm.step
    (initList tm ((encWithUnary (x, ks)).map (Equiv.refl (Option Bool)).invFun))
    (some (haltList tm ((encWithUnary (hornerStepFn c (x, ks))).map (Equiv.refl (Option Bool)).invFun)))
    ((Polynomial.C 3 * Polynomial.X ^ 2 + Polynomial.C 9 * Polynomial.X + Polynomial.C (2 * c + 10)).eval
      (encWithUnary (x, ks)).length)
  rw [hinit, hhalt]
  cases hrev_ks : ks.reverse with
  | nil =>
      have hks : ks = [] := by simpa using congrArg List.reverse hrev_ks
      subst hks
      have hfn : hornerStepFn c (x, []) = (x, []) := rfl
      rw [hfn]
      have henc : encWithUnary (x, []) = x.map some ++ [] := by simp [encWithUnary]
      rw [henc]
      have h1 := hreadX x [] 0 []
      simp only [List.replicate_zero, Nat.zero_add] at h1
      have hstop : tm.step ⟨some .readX, none, mkS [] (List.replicate x.length ()) [] [] ((x.map some).reverseAux []) []⟩ =
          some ⟨some .clearX, none, mkS [] (List.replicate x.length ()) [] [] ((x.map some).reverseAux []) []⟩ := by
        simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
          cond_false, hupd_inp]; rfl
      have h2 := hclearX (List.replicate x.length ()) ((x.map some).reverseAux [])
      have h3 := hrevOut ((x.map some).reverseAux []) []
      have htot := evalsToInTime_trans h1 (evalsToInTime_step hstop (evalsToInTime_trans h2 h3))
      have hres : ((x.map some).reverseAux []).reverseAux [] = x.map some ++ [] := by
        simp [List.reverseAux_eq]
      rw [hres] at htot
      refine evalsToInTime_mono htot ?_
      simp only [List.length_append, List.length_nil, List.length_map, List.length_replicate,
        List.reverseAux_eq, List.length_reverse, Nat.add_zero, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
      nlinarith
  | cons acc revRest =>
      have hks : ks = revRest.reverse ++ [acc] := by
        have := congrArg List.reverse hrev_ks
        simpa using this
      have hfn : hornerStepFn c (x, ks) = (x, revRest.reverse ++ [acc * x.length + c]) := by
        simp [hornerStepFn, hrev_ks]
      rw [hfn]
      set ks' := revRest.reverse
      set N := (encWithUnary (x, ks)).length
      have hNx : x.length ≤ N := length_encWithUnary_x_le x ks
      have hNacc : acc ≤ N := by dsimp only [N]; rw [hks]; exact length_encWithUnary_last_le x ks' acc
      -- Constructively extract the tail after the first `none` delimiter
      cases hks_cons : ks with
      | nil => exact absurd (hks_cons ▸ hks) (by simp)
      | cons k0 kt =>
      let rest : List (Option Bool) :=
        List.replicate k0 (some true) ++ (kt.map fun k => none :: List.replicate k (some true)).flatten
      have henc_split : encWithUnary (x, k0 :: kt) = x.map some ++ (none :: rest) := rfl
      have hlen_rest : rest.length ≤ N := by
        have : N = x.length + 1 + rest.length := by
          dsimp only [N]; rw [hks_cons, henc_split]; simp; omega
        omega
      have h1 := hreadX x (none :: rest) 0 []
      simp only [List.replicate_zero, Nat.zero_add] at h1
      rw [← henc_split, ← hks_cons] at h1
      have hsep : tm.step
          ⟨some .readX, none, mkS (none :: rest) (List.replicate x.length ()) [] [] ((x.map some).reverseAux []) []⟩ =
          some ⟨some .moveRest, none,
            mkS rest (List.replicate x.length ()) [] [] (none :: (x.map some).reverseAux []) []⟩ := by
        simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
          cond_false, cond_true, hupd_inp, hupd_res]; rfl
      have h2 := hmoveRest rest (List.replicate x.length ()) (none :: (x.map some).reverseAux [])
      have hrev_eq : rest.reverseAux (none :: (x.map some).reverseAux []) =
          List.replicate acc (some true) ++ none :: (encWithUnary (x, ks')).reverse := by
        have hfull : rest.reverseAux (none :: (x.map some).reverseAux []) = (encWithUnary (x, ks)).reverse := by
          rw [hks_cons, henc_split]; simp [List.reverseAux_eq, List.append_assoc]
        rw [hfull, hks, encWithUnary_append_singleton]
        simp [List.append_assoc]
      rw [hrev_eq] at h2
      have h3 := hpopAcc acc (List.replicate x.length ()) [] (encWithUnary (x, ks')).reverse
      simp only [List.append_nil] at h3
      have h4 := hpushC c le_rfl (List.replicate x.length ()) (List.replicate acc ())
        (none :: (encWithUnary (x, ks')).reverse)
      simp only [Nat.sub_self] at h4
      have h5 := hmulOuter (List.replicate acc ()) x.length
        (List.replicate c (some true) ++ none :: (encWithUnary (x, ks')).reverse)
      simp only [List.length_replicate] at h5
      have h6 := hclearX (List.replicate x.length ())
        (List.replicate (acc * x.length) (some true) ++
          (List.replicate c (some true) ++ none :: (encWithUnary (x, ks')).reverse))
      simp only [List.length_replicate] at h6
      have h7 := hrevOut
        (List.replicate (acc * x.length) (some true) ++
          (List.replicate c (some true) ++ none :: (encWithUnary (x, ks')).reverse)) []
      have htot := evalsToInTime_trans h1
        (evalsToInTime_step hsep
          (evalsToInTime_trans h2
            (evalsToInTime_trans h3
              (evalsToInTime_trans h4
                (evalsToInTime_trans h5 (evalsToInTime_trans h6 h7))))))
      have hfinal : (List.replicate (acc * x.length) (some true) ++
          (List.replicate c (some true) ++ none :: (encWithUnary (x, ks')).reverse)).reverseAux [] =
          encWithUnary (x, ks' ++ [acc * x.length + c]) := by
        rw [encWithUnary_append_singleton]
        simp only [List.reverseAux_eq, List.append_nil, List.reverse_append, List.reverse_cons,
          List.reverse_replicate, List.reverse_reverse, List.append_assoc, List.cons_append,
          List.nil_append]
        rw [show acc * x.length + c = c + acc * x.length by omega, List.replicate_add]
      rw [hfinal, hks_cons] at htot
      have hpre_len : (encWithUnary (x, ks')).length ≤ N := by
        dsimp only [N]; rw [hks, encWithUnary_append_singleton]; simp
      refine evalsToInTime_mono htot ?_
      simp only [List.length_append, List.length_cons, List.length_replicate, List.length_reverse,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
        Polynomial.eval_X]
      nlinarith

/-- Horner polynomial evaluation over `ℕ`. -/
private def hornerPoly (q : Polynomial ℕ) (n : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc => hornerPoly q n k (acc * n + q.coeff k)

private lemma hornerPoly_eq (q : Polynomial ℕ) (n : ℕ) :
    ∀ k acc, hornerPoly q n k acc = acc * n ^ k + ∑ i ∈ Finset.range k, q.coeff i * n ^ i := by
  intro k
  induction k with
  | zero => intro acc; simp [hornerPoly]
  | succ k ih =>
      intro acc
      simp only [hornerPoly, ih, Finset.sum_range_succ]
      ring

private lemma hornerPoly_eval (q : Polynomial ℕ) (n : ℕ) :
    hornerPoly q n (q.natDegree + 1) 0 = q.eval n := by
  rw [hornerPoly_eq, zero_mul, zero_add, Polynomial.eval_eq_sum, Polynomial.sum_def]
  symm
  apply Finset.sum_subset (fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp i hi)))
  intro i _ hi
  simp [Polynomial.notMem_support_iff.mp hi]

private def hornerPolyFn (q : Polynomial ℕ) (k : ℕ) : (List Bool × List ℕ) → (List Bool × List ℕ)
  | (x, ks) =>
      match ks.reverse with
      | [] => (x, [])
      | acc :: revRest => (x, revRest.reverse ++ [hornerPoly q x.length k acc])

private lemma hornerPolyFn_zero (q : Polynomial ℕ) : hornerPolyFn q 0 = id := by
  funext ⟨x, ks⟩
  cases h : ks.reverse with
  | nil =>
      have hks : ks = [] := by simpa using congrArg List.reverse h
      subst hks; simp [hornerPolyFn]
  | cons acc revRest =>
      have hks : ks = revRest.reverse ++ [acc] := by
        have := congrArg List.reverse h; simpa using this
      simp [hornerPolyFn, hornerPoly, hks]

private lemma hornerPolyFn_succ (q : Polynomial ℕ) (k : ℕ) :
    hornerPolyFn q (k + 1) = hornerPolyFn q k ∘ hornerStepFn (q.coeff k) := by
  funext ⟨x, ks⟩
  cases h : ks.reverse with
  | nil =>
      have hks : ks = [] := by simpa using congrArg List.reverse h
      subst hks; simp [hornerPolyFn, hornerStepFn]
  | cons acc revRest =>
      simp [hornerPolyFn, hornerStepFn, h, hornerPoly]

/-- Stage 1d: Append `q.eval x.length` in unary to `encWithUnary (x, ks)` for any `q : Polynomial ℕ`. -/
private lemma appendUnaryPolyTM (q : Polynomial ℕ) :
    Nonempty (TM2ComputableInPolyTime encWithUnary encWithUnary
      (fun p => (p.1, p.2 ++ [q.eval p.1.length]))) := by
  have hhorner : ∀ k, Nonempty (TM2ComputableInPolyTime encWithUnary encWithUnary (hornerPolyFn q k)) := by
    intro k
    induction k with
    | zero =>
        rw [hornerPolyFn_zero]
        exact ⟨Turing.idComputableInPolyTime encWithUnary⟩
    | succ k ih =>
        rcases ih with ⟨hih⟩
        rw [hornerPolyFn_succ]
        exact (hornerStepTM (q.coeff k)).comp hih
  rcases hhorner (q.natDegree + 1) with ⟨hh⟩
  have hcomp := appendZeroTM.comp hh
  rcases hcomp with ⟨hc⟩
  have hfn : hornerPolyFn q (q.natDegree + 1) ∘ (fun p : List Bool × List ℕ => (p.1, p.2 ++ [0])) =
      fun p => (p.1, p.2 ++ [q.eval p.1.length]) := by
    funext ⟨x, ks⟩
    simp [hornerPolyFn, hornerPoly_eval]
  rw [hfn] at hc
  exact ⟨hc⟩

/-- Stage 1 complete: compute `x ↦ (x, p.eval |x|, qT.eval |x|, qCap.eval |x|, qS.eval |x|)`
in unary under `encParams5`. -/
private lemma stage1TM (p qT qCap qS : Polynomial ℕ) :
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) encParams5
      (fun x : List Bool => (x, p.eval x.length, qT.eval x.length, qCap.eval x.length, qS.eval x.length))) := by
  rcases appendUnaryPolyTM p with ⟨hp⟩
  rcases appendUnaryPolyTM qT with ⟨hT⟩
  rcases appendUnaryPolyTM qCap with ⟨hCap⟩
  rcases appendUnaryPolyTM qS with ⟨hS⟩
  rcases toOptBoolTM.comp hp with ⟨h1⟩
  rcases h1.comp hT with ⟨h2⟩
  rcases h2.comp hCap with ⟨h3⟩
  rcases h3.comp hS with ⟨h4⟩
  refine ⟨
    { tm := h4.tm
      inputAlphabet := h4.inputAlphabet
      outputAlphabet := h4.outputAlphabet
      time := h4.time
      outputsFun := fun x => ?_ }⟩
  have heq : encParams5 (x, p.eval x.length, qT.eval x.length, qCap.eval x.length, qS.eval x.length) =
      encWithUnary
        (((fun r : List Bool × List ℕ => (r.1, r.2 ++ [qS.eval r.1.length])) ∘
          ((fun r : List Bool × List ℕ => (r.1, r.2 ++ [qCap.eval r.1.length])) ∘
           ((fun r : List Bool × List ℕ => (r.1, r.2 ++ [qT.eval r.1.length])) ∘
            ((fun r : List Bool × List ℕ => (r.1, r.2 ++ [p.eval r.1.length])) ∘
             fun x : List Bool => (x, []))))) x) := by
    simp [encParams5]
  rw [heq]
  exact h4.outputsFun x

end Stage1UnaryPoly

section Stage2Emitter

private lemma encodeCNF3_nil : encodeCNF3 [] = [] := rfl

private lemma encodeCNF3_cons (c : Clause3) (φ : CNF3) :
    encodeCNF3 (c :: φ) = encodeClause3 c ++ encodeCNF3 φ := by
  simp [encodeCNF3]

private lemma encodeCNF3_append (φ₁ φ₂ : CNF3) :
    encodeCNF3 (φ₁ ++ φ₂) = encodeCNF3 φ₁ ++ encodeCNF3 φ₂ := by
  simp [encodeCNF3]

private lemma encodeLiteral_reverse (l : Literal) :
    (encodeLiteral l).reverse = false :: List.replicate l.var true ++ [l.sign] := by
  simp [encodeLiteral]

private lemma encodeClause3_reverse (c : Clause3) :
    (encodeClause3 c).reverse =
      (encodeLiteral c.l3).reverse ++ (encodeLiteral c.l2).reverse ++ (encodeLiteral c.l1).reverse := by
  simp [encodeClause3, List.append_assoc]

private inductive S2Stack
  | inp | xStk | xBak | mStk | tStk | capStk | cBak
  | sStk | wIdx | baseH | baseC | bak | outRev | out
  deriving DecidableEq

private instance : Fintype S2Stack where
  elems := {.inp, .xStk, .xBak, .mStk, .tStk, .capStk, .cBak,
    .sStk, .wIdx, .baseH, .baseC, .bak, .outRev, .out}
  complete := by intro s; cases s <;> simp

private abbrev S2Γ : S2Stack → Type
  | .inp => Option Bool
  | .xStk => Bool
  | .xBak => Bool
  | .mStk => Unit
  | .tStk => Unit
  | .capStk => Unit
  | .cBak => Unit
  | .sStk => Unit
  | .wIdx => Unit
  | .baseH => Unit
  | .baseC => Unit
  | .bak => Unit
  | .outRev => Bool
  | .out => Bool

private structure S2Tape where
  inp : List (Option Bool) := []
  xStk : List Bool := []
  xBak : List Bool := []
  mStk : List Unit := []
  tStk : List Unit := []
  capStk : List Unit := []
  cBak : List Unit := []
  sStk : List Unit := []
  wIdx : List Unit := []
  baseH : List Unit := []
  baseC : List Unit := []
  bak : List Unit := []
  outRev : List Bool := []
  out : List Bool := []

private def S2Tape.toStk (t : S2Tape) : ∀ k : S2Stack, List (S2Γ k)
  | .inp => t.inp
  | .xStk => t.xStk
  | .xBak => t.xBak
  | .mStk => t.mStk
  | .tStk => t.tStk
  | .capStk => t.capStk
  | .cBak => t.cBak
  | .sStk => t.sStk
  | .wIdx => t.wIdx
  | .baseH => t.baseH
  | .baseC => t.baseC
  | .bak => t.bak
  | .outRev => t.outRev
  | .out => t.out

private def S2Tape.regs (t : S2Tape) : TmplRegs :=
  ⟨t.wIdx.length, t.baseH.length, t.baseC.length, t.sStk.length⟩

private lemma s2_upd_inp {dec : DecidableEq S2Stack} (t : S2Tape) (v) :
    @Function.update S2Stack (fun k => List (S2Γ k)) dec t.toStk .inp v = ({ t with inp := v }).toStk := by
  funext k; cases k <;> simp [Function.update, S2Tape.toStk]
private lemma s2_upd_xStk {dec : DecidableEq S2Stack} (t : S2Tape) (v) :
    @Function.update S2Stack (fun k => List (S2Γ k)) dec t.toStk .xStk v = ({ t with xStk := v }).toStk := by
  funext k; cases k <;> simp [Function.update, S2Tape.toStk]
private lemma s2_upd_xBak {dec : DecidableEq S2Stack} (t : S2Tape) (v) :
    @Function.update S2Stack (fun k => List (S2Γ k)) dec t.toStk .xBak v = ({ t with xBak := v }).toStk := by
  funext k; cases k <;> simp [Function.update, S2Tape.toStk]
private lemma s2_upd_mStk {dec : DecidableEq S2Stack} (t : S2Tape) (v) :
    @Function.update S2Stack (fun k => List (S2Γ k)) dec t.toStk .mStk v = ({ t with mStk := v }).toStk := by
  funext k; cases k <;> simp [Function.update, S2Tape.toStk]
private lemma s2_upd_tStk {dec : DecidableEq S2Stack} (t : S2Tape) (v) :
    @Function.update S2Stack (fun k => List (S2Γ k)) dec t.toStk .tStk v = ({ t with tStk := v }).toStk := by
  funext k; cases k <;> simp [Function.update, S2Tape.toStk]
private lemma s2_upd_capStk {dec : DecidableEq S2Stack} (t : S2Tape) (v) :
    @Function.update S2Stack (fun k => List (S2Γ k)) dec t.toStk .capStk v = ({ t with capStk := v }).toStk := by
  funext k; cases k <;> simp [Function.update, S2Tape.toStk]
private lemma s2_upd_cBak {dec : DecidableEq S2Stack} (t : S2Tape) (v) :
    @Function.update S2Stack (fun k => List (S2Γ k)) dec t.toStk .cBak v = ({ t with cBak := v }).toStk := by
  funext k; cases k <;> simp [Function.update, S2Tape.toStk]
private lemma s2_upd_sStk {dec : DecidableEq S2Stack} (t : S2Tape) (v) :
    @Function.update S2Stack (fun k => List (S2Γ k)) dec t.toStk .sStk v = ({ t with sStk := v }).toStk := by
  funext k; cases k <;> simp [Function.update, S2Tape.toStk]
private lemma s2_upd_wIdx {dec : DecidableEq S2Stack} (t : S2Tape) (v) :
    @Function.update S2Stack (fun k => List (S2Γ k)) dec t.toStk .wIdx v = ({ t with wIdx := v }).toStk := by
  funext k; cases k <;> simp [Function.update, S2Tape.toStk]
private lemma s2_upd_baseH {dec : DecidableEq S2Stack} (t : S2Tape) (v) :
    @Function.update S2Stack (fun k => List (S2Γ k)) dec t.toStk .baseH v = ({ t with baseH := v }).toStk := by
  funext k; cases k <;> simp [Function.update, S2Tape.toStk]
private lemma s2_upd_baseC {dec : DecidableEq S2Stack} (t : S2Tape) (v) :
    @Function.update S2Stack (fun k => List (S2Γ k)) dec t.toStk .baseC v = ({ t with baseC := v }).toStk := by
  funext k; cases k <;> simp [Function.update, S2Tape.toStk]
private lemma s2_upd_bak {dec : DecidableEq S2Stack} (t : S2Tape) (v) :
    @Function.update S2Stack (fun k => List (S2Γ k)) dec t.toStk .bak v = ({ t with bak := v }).toStk := by
  funext k; cases k <;> simp [Function.update, S2Tape.toStk]
private lemma s2_upd_outRev {dec : DecidableEq S2Stack} (t : S2Tape) (v) :
    @Function.update S2Stack (fun k => List (S2Γ k)) dec t.toStk .outRev v = ({ t with outRev := v }).toStk := by
  funext k; cases k <;> simp [Function.update, S2Tape.toStk]
private lemma s2_upd_out {dec : DecidableEq S2Stack} (t : S2Tape) (v) :
    @Function.update S2Stack (fun k => List (S2Γ k)) dec t.toStk .out v = ({ t with out := v }).toStk := by
  funext k; cases k <;> simp [Function.update, S2Tape.toStk]

private inductive EmitRet
  | monoNext
  | afterInitHead
  | initOtherBump
  | initX (b : Bool) (stage : Fin 6)
  | afterDelim
  | initW (stage : Fin 3)
  | initBlankBump
  | stepHeadDone
  | stepCellMidDone
  | stepCellLastDone
  | afterAccept
  deriving DecidableEq

private instance : Fintype EmitRet :=
  Fintype.ofEquiv
    (Unit ⊕ Unit ⊕ Unit ⊕ (Bool × Fin 6) ⊕ Unit ⊕ Fin 3 ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit)
    { toFun := fun
        | .inl () => .monoNext
        | .inr (.inl ()) => .afterInitHead
        | .inr (.inr (.inl ())) => .initOtherBump
        | .inr (.inr (.inr (.inl (b, s)))) => .initX b s
        | .inr (.inr (.inr (.inr (.inl ())))) => .afterDelim
        | .inr (.inr (.inr (.inr (.inr (.inl s))))) => .initW s
        | .inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))) => .initBlankBump
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))) => .stepHeadDone
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))) => .stepCellMidDone
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))) => .stepCellLastDone
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ()))))))))) => .afterAccept
      invFun := fun
        | .monoNext => .inl ()
        | .afterInitHead => .inr (.inl ())
        | .initOtherBump => .inr (.inr (.inl ()))
        | .initX b s => .inr (.inr (.inr (.inl (b, s))))
        | .afterDelim => .inr (.inr (.inr (.inr (.inl ()))))
        | .initW s => .inr (.inr (.inr (.inr (.inr (.inl s)))))
        | .initBlankBump => .inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))
        | .stepHeadDone => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))
        | .stepCellMidDone => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))
        | .stepCellLastDone => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))
        | .afterAccept => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))))))
      left_inv := by
        intro x; rcases x with ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨b, s⟩ | ⟨⟩ | s | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ <;> rfl
      right_inv := by intro x; cases x <;> rfl }

private inductive CopyHRet
  | toInitOther
  | toInitX
  | toStepCells
  deriving DecidableEq

private instance : Fintype CopyHRet where
  elems := {.toInitOther, .toInitX, .toStepCells}
  complete := by intro x; cases x <;> simp

private inductive AddCRet
  | toInitOtherLoop
  | toInitXStage (b : Bool) (stage : Fin 6)
  | toInitWLoop
  | toInitW1
  | toInitW2
  | toInitWIncW
  | toInitBlankLoop
  | toStepCellsLoop
  deriving DecidableEq

private instance : Fintype AddCRet :=
  Fintype.ofEquiv (Unit ⊕ (Bool × Fin 6) ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit)
    { toFun := fun
        | .inl () => .toInitOtherLoop
        | .inr (.inl (b, s)) => .toInitXStage b s
        | .inr (.inr (.inl ())) => .toInitWLoop
        | .inr (.inr (.inr (.inl ()))) => .toInitW1
        | .inr (.inr (.inr (.inr (.inl ())))) => .toInitW2
        | .inr (.inr (.inr (.inr (.inr (.inl ()))))) => .toInitWIncW
        | .inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))) => .toInitBlankLoop
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))) => .toStepCellsLoop
      invFun := fun
        | .toInitOtherLoop => .inl ()
        | .toInitXStage b s => .inr (.inl (b, s))
        | .toInitWLoop => .inr (.inr (.inl ()))
        | .toInitW1 => .inr (.inr (.inr (.inl ())))
        | .toInitW2 => .inr (.inr (.inr (.inr (.inl ()))))
        | .toInitWIncW => .inr (.inr (.inr (.inr (.inr (.inl ())))))
        | .toInitBlankLoop => .inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))
        | .toStepCellsLoop => .inr (.inr (.inr (.inr (.inr (.inr (.inr ()))))))
      left_inv := by intro x; rcases x with ⟨⟩ | ⟨b, s⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ <;> rfl
      right_inv := by intro x; cases x <;> rfl }

private inductive S2EmitLab (maxTmLen maxOff : ℕ)
  | clause (id : TmId) (ci : Fin (maxTmLen + 1)) (ret : EmitRet)
  | litSign (id : TmId) (ci : Fin (maxTmLen + 1)) (li : Fin 3) (ret : EmitRet)
  | copyBase (id : TmId) (ci : Fin (maxTmLen + 1)) (li : Fin 3) (ret : EmitRet)
  | restoreBase (id : TmId) (ci : Fin (maxTmLen + 1)) (li : Fin 3) (ret : EmitRet)
  | addS (id : TmId) (ci : Fin (maxTmLen + 1)) (li : Fin 3) (ret : EmitRet)
  | restoreS (id : TmId) (ci : Fin (maxTmLen + 1)) (li : Fin 3) (ret : EmitRet)
  | emitOff (id : TmId) (ci : Fin (maxTmLen + 1)) (li : Fin 3) (rem : Fin (maxOff + 1)) (ret : EmitRet)
  deriving DecidableEq

private instance (maxTmLen maxOff : ℕ) : Fintype (S2EmitLab maxTmLen maxOff) :=
  let A := TmId × Fin (maxTmLen + 1) × EmitRet
  let B := TmId × Fin (maxTmLen + 1) × Fin 3 × EmitRet
  let C := TmId × Fin (maxTmLen + 1) × Fin 3 × Fin (maxOff + 1) × EmitRet
  Fintype.ofEquiv (A ⊕ B ⊕ B ⊕ B ⊕ B ⊕ B ⊕ C)
    { toFun := fun
        | .inl (id, ci, r) => .clause id ci r
        | .inr (.inl (id, ci, li, r)) => .litSign id ci li r
        | .inr (.inr (.inl (id, ci, li, r))) => .copyBase id ci li r
        | .inr (.inr (.inr (.inl (id, ci, li, r)))) => .restoreBase id ci li r
        | .inr (.inr (.inr (.inr (.inl (id, ci, li, r))))) => .addS id ci li r
        | .inr (.inr (.inr (.inr (.inr (.inl (id, ci, li, r)))))) => .restoreS id ci li r
        | .inr (.inr (.inr (.inr (.inr (.inr (id, ci, li, rem, r)))))) => .emitOff id ci li rem r
      invFun := fun
        | .clause id ci r => .inl (id, ci, r)
        | .litSign id ci li r => .inr (.inl (id, ci, li, r))
        | .copyBase id ci li r => .inr (.inr (.inl (id, ci, li, r)))
        | .restoreBase id ci li r => .inr (.inr (.inr (.inl (id, ci, li, r))))
        | .addS id ci li r => .inr (.inr (.inr (.inr (.inl (id, ci, li, r)))))
        | .restoreS id ci li r => .inr (.inr (.inr (.inr (.inr (.inl (id, ci, li, r))))))
        | .emitOff id ci li rem r => .inr (.inr (.inr (.inr (.inr (.inr (id, ci, li, rem, r))))))
      left_inv := by intro x; rcases x with ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;> rfl
      right_inv := by intro x; cases x <;> rfl }

private inductive S2UtilLab (nH nC : ℕ)
  | addC (rem : Fin (nC + 1)) (ret : AddCRet)
  | resetBaseC_clear (ret : CopyHRet)
  | resetBaseC_copy (ret : CopyHRet)
  | resetBaseC_restore (ret : CopyHRet)
  | resetBaseC_addH (rem : Fin (nH + 1)) (ret : CopyHRet)
  | addSBaseH_copy
  | addSBaseH_restore
  deriving DecidableEq

private instance (nH nC : ℕ) : Fintype (S2UtilLab nH nC) :=
  Fintype.ofEquiv
    ((Fin (nC + 1) × AddCRet) ⊕ CopyHRet ⊕ CopyHRet ⊕ CopyHRet ⊕ (Fin (nH + 1) × CopyHRet) ⊕ Unit ⊕ Unit)
    { toFun := fun
        | .inl (rem, r) => .addC rem r
        | .inr (.inl r) => .resetBaseC_clear r
        | .inr (.inr (.inl r)) => .resetBaseC_copy r
        | .inr (.inr (.inr (.inl r))) => .resetBaseC_restore r
        | .inr (.inr (.inr (.inr (.inl (rem, r))))) => .resetBaseC_addH rem r
        | .inr (.inr (.inr (.inr (.inr (.inl ()))))) => .addSBaseH_copy
        | .inr (.inr (.inr (.inr (.inr (.inr ()))))) => .addSBaseH_restore
      invFun := fun
        | .addC rem r => .inl (rem, r)
        | .resetBaseC_clear r => .inr (.inl r)
        | .resetBaseC_copy r => .inr (.inr (.inl r))
        | .resetBaseC_restore r => .inr (.inr (.inr (.inl r)))
        | .resetBaseC_addH rem r => .inr (.inr (.inr (.inr (.inl (rem, r)))))
        | .addSBaseH_copy => .inr (.inr (.inr (.inr (.inr (.inl ())))))
        | .addSBaseH_restore => .inr (.inr (.inr (.inr (.inr (.inr ())))))
      left_inv := by intro x; rcases x with ⟨_, _⟩ | _ | _ | _ | ⟨_, _⟩ | ⟨⟩ | ⟨⟩ <;> rfl
      right_inv := by intro x; cases x <;> rfl }

private inductive S2PhaseLab
  | unpX | revX | unpM | unpT | unpCap | unpS
  | monoStart | monoLoop | monoBump | monoRestore | clearW1
  | initOtherLoop | initOtherRestore
  | initXLoop
  | initWLoop | initWIncW | clearW2
  | initBlankFirst | initBlankLoop | initBlankRestore | clearCBeforeSteps
  | stepsLoop | stepCellsLoop | stepCellsRestore | clearCInSteps
  | clearAll | revOut
  deriving DecidableEq

private instance : Fintype S2PhaseLab where
  elems := {.unpX, .revX, .unpM, .unpT, .unpCap, .unpS,
    .monoStart, .monoLoop, .monoBump, .monoRestore, .clearW1,
    .initOtherLoop, .initOtherRestore,
    .initXLoop,
    .initWLoop, .initWIncW, .clearW2,
    .initBlankFirst, .initBlankLoop, .initBlankRestore, .clearCBeforeSteps,
    .stepsLoop, .stepCellsLoop, .stepCellsRestore, .clearCInSteps,
    .clearAll, .revOut}
  complete := by intro x; cases x <;> simp

private inductive S2Lab (maxTmLen maxOff nH nC : ℕ)
  | phase (p : S2PhaseLab)
  | util (u : S2UtilLab nH nC)
  | emit (e : S2EmitLab maxTmLen maxOff)
  deriving DecidableEq

private instance (maxTmLen maxOff nH nC : ℕ) : Fintype (S2Lab maxTmLen maxOff nH nC) :=
  Fintype.ofEquiv (S2PhaseLab ⊕ S2UtilLab nH nC ⊕ S2EmitLab maxTmLen maxOff)
    { toFun := fun
        | .inl p => .phase p
        | .inr (.inl u) => .util u
        | .inr (.inr e) => .emit e
      invFun := fun
        | .phase p => .inl p
        | .util u => .inr (.inl u)
        | .emit e => .inr (.inr e)
      left_inv := by intro x; rcases x with _ | _ | _ <;> rfl
      right_inv := by intro x; cases x <;> rfl }

private def specMaxTmLen {M : FinTM2} (spec : TableauSpec M) : ℕ :=
  (Finset.univ : Finset TmId).sup fun id => (spec.tmList id).length

private lemma spec_tmList_len_le {M : FinTM2} (spec : TableauSpec M) (id : TmId) :
    (spec.tmList id).length ≤ specMaxTmLen spec :=
  Finset.le_sup (f := fun id => (spec.tmList id).length) (Finset.mem_univ id)

private def s2GetLit {M : FinTM2} (spec : TableauSpec M) (id : TmId) (ci : ℕ) (li : Fin 3) :
    LitTmpl (spec.nH + 2 * spec.nC + 3) :=
  match (spec.tmList id)[ci]? with
  | none => ⟨false, .zero, false, ⟨0, by omega⟩⟩
  | some c =>
      match li with
      | ⟨0, _⟩ => c.l1
      | ⟨1, _⟩ => c.l2
      | ⟨2, _⟩ => c.l3

private def s2EmitRetTarget {maxTmLen maxOff nH nC : ℕ} : EmitRet → S2Lab maxTmLen maxOff nH nC
  | .monoNext => .phase .monoBump
  | .afterInitHead => .util (.resetBaseC_clear .toInitOther)
  | .initOtherBump => .util (.addC ⟨nC, by omega⟩ .toInitOtherLoop)
  | .initX b st => .util (.addC ⟨nC, by omega⟩ (.toInitXStage b st))
  | .afterDelim => .util (.addC ⟨nC, by omega⟩ .toInitWLoop)
  | .initW ⟨0, _⟩ => .util (.addC ⟨nC, by omega⟩ .toInitW1)
  | .initW ⟨1, _⟩ => .util (.addC ⟨nC, by omega⟩ .toInitW2)
  | .initW ⟨2, _⟩ => .util (.addC ⟨nC, by omega⟩ .toInitWIncW)
  | .initBlankBump => .util (.addC ⟨nC, by omega⟩ .toInitBlankLoop)
  | .stepHeadDone => .util (.resetBaseC_clear .toStepCells)
  | .stepCellMidDone => .util (.addC ⟨nC, by omega⟩ .toStepCellsLoop)
  | .stepCellLastDone => .phase .stepCellsRestore
  | .afterAccept => .phase .clearAll

private def s2CopyHRetTarget {maxTmLen maxOff nH nC : ℕ} : CopyHRet → S2Lab maxTmLen maxOff nH nC
  | .toInitOther => .phase .initOtherLoop
  | .toInitX => .phase .initXLoop
  | .toStepCells => .phase .stepCellsLoop

private def s2AddCRetTarget {maxTmLen maxOff nH nC : ℕ} : AddCRet → S2Lab maxTmLen maxOff nH nC
  | .toInitOtherLoop => .phase .initOtherLoop
  | .toInitXStage b ⟨0, _⟩ => .emit (.clause (.initBit true) ⟨0, by omega⟩ (.initX b ⟨1, by omega⟩))
  | .toInitXStage b ⟨1, _⟩ => .emit (.clause (.initBit true) ⟨0, by omega⟩ (.initX b ⟨2, by omega⟩))
  | .toInitXStage b ⟨2, _⟩ => .emit (.clause (.initBit b) ⟨0, by omega⟩ (.initX b ⟨3, by omega⟩))
  | .toInitXStage b ⟨3, _⟩ => .emit (.clause (.initBit true) ⟨0, by omega⟩ (.initX b ⟨4, by omega⟩))
  | .toInitXStage b ⟨4, _⟩ => .emit (.clause (.initBit false) ⟨0, by omega⟩ (.initX b ⟨5, by omega⟩))
  | .toInitXStage _ ⟨5, _⟩ => .phase .initXLoop
  | .toInitWLoop => .phase .initWLoop
  | .toInitW1 => .emit (.clause .initW1 ⟨0, by omega⟩ (.initW ⟨1, by omega⟩))
  | .toInitW2 => .emit (.clause .initW2 ⟨0, by omega⟩ (.initW ⟨2, by omega⟩))
  | .toInitWIncW => .phase .initWIncW
  | .toInitBlankLoop => .phase .initBlankLoop
  | .toStepCellsLoop => .phase .stepCellsLoop

/-- Transition program for the Stage 2 `FinTM2` emitter. -/
private def stage2Prog {M : FinTM2} (spec : TableauSpec M) :
    S2Lab (specMaxTmLen spec) (spec.nH + 2 * spec.nC + 3) spec.nH spec.nC →
      Turing.TM2.Stmt S2Γ (S2Lab (specMaxTmLen spec) (spec.nH + 2 * spec.nC + 3) spec.nH spec.nC)
        (Option (Option Bool)) :=
  let maxTmLen := specMaxTmLen spec
  fun
      | .phase .unpX =>
          .pop .inp (fun _ o => o)
            (.branch (fun s => match s with | some (some _) => true | _ => false)
              (.push .xBak (fun s => s.join.getD false)
                (.load (fun _ => none) (.goto fun _ => .phase .unpX)))
              (.load (fun _ => none) (.goto fun _ => .phase .revX)))
      | .phase .revX =>
          .pop .xBak (fun _ o => o.map some)
            (.branch Option.isSome
              (.push .xStk (fun s => s.join.getD false)
                (.load (fun _ => none) (.goto fun _ => .phase .revX)))
              (.load (fun _ => none) (.goto fun _ => .phase .unpM)))
      | .phase .unpM =>
          .pop .inp (fun _ o => o)
            (.branch (fun s => match s with | some (some _) => true | _ => false)
              (.push .mStk (fun _ => ())
                (.load (fun _ => none) (.goto fun _ => .phase .unpM)))
              (.load (fun _ => none) (.goto fun _ => .phase .unpT)))
      | .phase .unpT =>
          .pop .inp (fun _ o => o)
            (.branch (fun s => match s with | some (some _) => true | _ => false)
              (.push .tStk (fun _ => ())
                (.load (fun _ => none) (.goto fun _ => .phase .unpT)))
              (.load (fun _ => none) (.goto fun _ => .phase .unpCap)))
      | .phase .unpCap =>
          .pop .inp (fun _ o => o)
            (.branch (fun s => match s with | some (some _) => true | _ => false)
              (.push .capStk (fun _ => ())
                (.load (fun _ => none) (.goto fun _ => .phase .unpCap)))
              (.load (fun _ => none) (.goto fun _ => .phase .unpS)))
      | .phase .unpS =>
          .pop .inp (fun _ o => o)
            (.branch (fun s => match s with | some (some _) => true | _ => false)
              (.push .sStk (fun _ => ())
                (.load (fun _ => none) (.goto fun _ => .phase .unpS)))
              (.load (fun _ => none) (.goto fun _ => .phase .monoStart)))
      | .phase .monoStart =>
          .pop .mStk (fun _ o => o.map fun _ => none)
            (.branch Option.isSome
              (.push .cBak (fun _ => ())
                (.load (fun _ => none) (.goto fun _ => .phase .monoLoop)))
              (.load (fun _ => none) (.goto fun _ => .phase .monoRestore)))
      | .phase .monoLoop =>
          .pop .mStk (fun _ o => o.map fun _ => none)
            (.branch Option.isSome
              (.push .cBak (fun _ => ())
                (.load (fun _ => none) (.goto fun _ => .emit (.clause .mono ⟨0, by omega⟩ .monoNext))))
              (.load (fun _ => none) (.goto fun _ => .phase .monoRestore)))
      | .phase .monoBump =>
          .push .wIdx (fun _ => ())
            (.push .wIdx (fun _ => ())
              (.load (fun _ => none) (.goto fun _ => .phase .monoLoop)))
      | .phase .monoRestore =>
          .pop .cBak (fun _ o => o.map fun _ => none)
            (.branch Option.isSome
              (.push .mStk (fun _ => ())
                (.push .baseH (fun _ => ())
                  (.push .baseH (fun _ => ())
                    (.load (fun _ => none) (.goto fun _ => .phase .monoRestore)))))
              (.load (fun _ => none) (.goto fun _ => .phase .clearW1)))
      | .phase .clearW1 =>
          .pop .wIdx (fun _ o => o.map fun _ => none)
            (.branch Option.isSome
              (.load (fun _ => none) (.goto fun _ => .phase .clearW1))
              (.load (fun _ => none) (.goto fun _ => .emit (.clause .initHead ⟨0, by omega⟩ .afterInitHead))))
      | .phase .initOtherLoop =>
          .pop .capStk (fun _ o => o.map fun _ => none)
            (.branch Option.isSome
              (.push .cBak (fun _ => ())
                (.load (fun _ => none) (.goto fun _ => .emit (.clause .initOther ⟨0, by omega⟩ .initOtherBump))))
              (.load (fun _ => none) (.goto fun _ => .phase .initOtherRestore)))
      | .phase .initOtherRestore =>
          .pop .cBak (fun _ o => o.map fun _ => none)
            (.branch Option.isSome
              (.push .capStk (fun _ => ())
                (.load (fun _ => none) (.goto fun _ => .phase .initOtherRestore)))
              (.load (fun _ => none) (.goto fun _ => .util (.resetBaseC_clear .toInitX))))
      | .phase .initXLoop =>
          .pop .xStk (fun _ o => o.map some)
            (.branch (fun s => match s with | some (some true) => true | _ => false)
              (.load (fun _ => none) (.goto fun _ => .emit (.clause (.initBit true) ⟨0, by omega⟩ (.initX true ⟨0, by omega⟩))))
              (.branch (fun s => match s with | some (some false) => true | _ => false)
                (.load (fun _ => none) (.goto fun _ => .emit (.clause (.initBit true) ⟨0, by omega⟩ (.initX false ⟨0, by omega⟩))))
                (.load (fun _ => none) (.goto fun _ => .emit (.clause (.initBit false) ⟨0, by omega⟩ .afterDelim)))))
      | .phase .initWLoop =>
          .pop .mStk (fun _ o => o.map fun _ => none)
            (.branch Option.isSome
              (.load (fun _ => none) (.goto fun _ => .emit (.clause .initW0 ⟨0, by omega⟩ (.initW ⟨0, by omega⟩))))
              (.load (fun _ => none) (.goto fun _ => .phase .clearW2)))
      | .phase .initWIncW =>
          .push .wIdx (fun _ => ())
            (.push .wIdx (fun _ => ())
              (.load (fun _ => none) (.goto fun _ => .phase .initWLoop)))
      | .phase .clearW2 =>
          .pop .wIdx (fun _ o => o.map fun _ => none)
            (.branch Option.isSome
              (.load (fun _ => none) (.goto fun _ => .phase .clearW2))
              (.load (fun _ => none) (.goto fun _ => .phase .initBlankFirst)))
      | .phase .initBlankFirst =>
          .load (fun _ => none) (.goto fun _ => .emit (.clause .initBlank ⟨0, by omega⟩ .initBlankBump))
      | .phase .initBlankLoop =>
          .pop .tStk (fun _ o => o.map fun _ => none)
            (.branch Option.isSome
              (.push .cBak (fun _ => ())
                (.load (fun _ => none) (.goto fun _ => .emit (.clause .initBlank ⟨0, by omega⟩ .initBlankBump))))
              (.load (fun _ => none) (.goto fun _ => .phase .initBlankRestore)))
      | .phase .initBlankRestore =>
          .pop .cBak (fun _ o => o.map fun _ => none)
            (.branch Option.isSome
              (.push .tStk (fun _ => ())
                (.load (fun _ => none) (.goto fun _ => .phase .initBlankRestore)))
              (.load (fun _ => none) (.goto fun _ => .phase .clearCBeforeSteps)))
      | .phase .clearCBeforeSteps =>
          .pop .baseC (fun _ o => o.map fun _ => none)
            (.branch Option.isSome
              (.load (fun _ => none) (.goto fun _ => .phase .clearCBeforeSteps))
              (.load (fun _ => none) (.goto fun _ => .phase .stepsLoop)))
      | .phase .stepsLoop =>
          .pop .tStk (fun _ o => o.map fun _ => none)
            (.branch Option.isSome
              (.load (fun _ => none) (.goto fun _ => .emit (.clause .stepHead ⟨0, by omega⟩ .stepHeadDone)))
              (.load (fun _ => none) (.goto fun _ => .emit (.clause .accept ⟨0, by omega⟩ .afterAccept))))
      | .phase .stepCellsLoop =>
          .pop .capStk (fun _ o => o.map fun _ => none)
            (.branch Option.isSome
              (.push .cBak (fun _ => ())
                (.peek .capStk (fun _ o => o.map fun _ => none)
                  (.branch Option.isSome
                    (.load (fun _ => none) (.goto fun _ => .emit (.clause .stepCellMid ⟨0, by omega⟩ .stepCellMidDone)))
                    (.load (fun _ => none) (.goto fun _ => .emit (.clause .stepCellLast ⟨0, by omega⟩ .stepCellLastDone))))))
              (.load (fun _ => none) (.goto fun _ => .phase .stepCellsRestore)))
      | .phase .stepCellsRestore =>
          .pop .cBak (fun _ o => o.map fun _ => none)
            (.branch Option.isSome
              (.push .capStk (fun _ => ())
                (.load (fun _ => none) (.goto fun _ => .phase .stepCellsRestore)))
              (.load (fun _ => none) (.goto fun _ => .phase .clearCInSteps)))
      | .phase .clearCInSteps =>
          .pop .baseC (fun _ o => o.map fun _ => none)
            (.branch Option.isSome
              (.load (fun _ => none) (.goto fun _ => .phase .clearCInSteps))
              (.load (fun _ => none) (.goto fun _ => .util .addSBaseH_copy)))
      | .phase .clearAll =>
          .pop .capStk (fun _ o => o.map fun _ => none)
            (.branch Option.isSome
              (.load (fun _ => none) (.goto fun _ => .phase .clearAll))
              (.pop .sStk (fun _ o => o.map fun _ => none)
                (.branch Option.isSome
                  (.load (fun _ => none) (.goto fun _ => .phase .clearAll))
                  (.pop .baseH (fun _ o => o.map fun _ => none)
                    (.branch Option.isSome
                      (.load (fun _ => none) (.goto fun _ => .phase .clearAll))
                      (.pop .baseC (fun _ o => o.map fun _ => none)
                        (.branch Option.isSome
                          (.load (fun _ => none) (.goto fun _ => .phase .clearAll))
                          (.load (fun _ => none) (.goto fun _ => .phase .revOut)))))))))
      | .phase .revOut =>
          .pop .outRev (fun _ o => o.map some)
            (.branch Option.isSome
              (.push .out (fun s => s.join.getD false)
                (.load (fun _ => none) (.goto fun _ => .phase .revOut)))
              (.load (fun _ => none) .halt))
      | .util (.addC rem ret) =>
          if h : 0 < rem.val then
            .push .baseC (fun _ => ())
              (.load (fun _ => none) (.goto fun _ => .util (.addC ⟨rem.val - 1, by omega⟩ ret)))
          else
            .load (fun _ => none) (.goto fun _ => s2AddCRetTarget ret)
      | .util (.resetBaseC_clear ret) =>
          .pop .baseC (fun _ o => o.map fun _ => none)
            (.branch Option.isSome
              (.load (fun _ => none) (.goto fun _ => .util (.resetBaseC_clear ret)))
              (.load (fun _ => none) (.goto fun _ => .util (.resetBaseC_copy ret))))
      | .util (.resetBaseC_copy ret) =>
          .pop .baseH (fun _ o => o.map fun _ => none)
            (.branch Option.isSome
              (.push .bak (fun _ => ())
                (.push .baseC (fun _ => ())
                  (.load (fun _ => none) (.goto fun _ => .util (.resetBaseC_copy ret)))))
              (.load (fun _ => none) (.goto fun _ => .util (.resetBaseC_restore ret))))
      | .util (.resetBaseC_restore ret) =>
          .pop .bak (fun _ o => o.map fun _ => none)
            (.branch Option.isSome
              (.push .baseH (fun _ => ())
                (.load (fun _ => none) (.goto fun _ => .util (.resetBaseC_restore ret))))
              (.load (fun _ => none) (.goto fun _ => .util (.resetBaseC_addH ⟨spec.nH, by omega⟩ ret))))
      | .util (.resetBaseC_addH rem ret) =>
          if h : 0 < rem.val then
            .push .baseC (fun _ => ())
              (.load (fun _ => none) (.goto fun _ => .util (.resetBaseC_addH ⟨rem.val - 1, by omega⟩ ret)))
          else
            .load (fun _ => none) (.goto fun _ => s2CopyHRetTarget ret)
      | .util .addSBaseH_copy =>
          .pop .sStk (fun _ o => o.map fun _ => none)
            (.branch Option.isSome
              (.push .bak (fun _ => ())
                (.push .baseH (fun _ => ())
                  (.load (fun _ => none) (.goto fun _ => .util .addSBaseH_copy))))
              (.load (fun _ => none) (.goto fun _ => .util .addSBaseH_restore)))
      | .util .addSBaseH_restore =>
          .pop .bak (fun _ o => o.map fun _ => none)
            (.branch Option.isSome
              (.push .sStk (fun _ => ())
                (.load (fun _ => none) (.goto fun _ => .util .addSBaseH_restore)))
              (.load (fun _ => none) (.goto fun _ => .phase .stepsLoop)))
      | .emit (.clause id ci ret) =>
          if _h : ci.val < (spec.tmList id).length then
            .load (fun _ => none) (.goto fun _ => .emit (.litSign id ci ⟨0, by omega⟩ ret))
          else
            .load (fun _ => none) (.goto fun _ => s2EmitRetTarget ret)
      | .emit (.litSign id ci li ret) =>
          let lit := s2GetLit spec id ci.val li
          match lit.base with
          | .zero =>
              .push .outRev (fun _ => lit.sign)
                (.load (fun _ => none) (.goto fun _ => .emit (.addS id ci li ret)))
          | _ =>
              .push .outRev (fun _ => lit.sign)
                (.load (fun _ => none) (.goto fun _ => .emit (.copyBase id ci li ret)))
      | .emit (.copyBase id ci li ret) =>
          let lit := s2GetLit spec id ci.val li
          match lit.base with
          | .wIdx =>
              .pop .wIdx (fun _ o => o.map fun _ => none)
                (.branch Option.isSome
                  (.push .bak (fun _ => ())
                    (.push .outRev (fun _ => true)
                      (.load (fun _ => none) (.goto fun _ => .emit (.copyBase id ci li ret)))))
                  (.load (fun _ => none) (.goto fun _ => .emit (.restoreBase id ci li ret))))
          | .baseH =>
              .pop .baseH (fun _ o => o.map fun _ => none)
                (.branch Option.isSome
                  (.push .bak (fun _ => ())
                    (.push .outRev (fun _ => true)
                      (.load (fun _ => none) (.goto fun _ => .emit (.copyBase id ci li ret)))))
                  (.load (fun _ => none) (.goto fun _ => .emit (.restoreBase id ci li ret))))
          | .baseC =>
              .pop .baseC (fun _ o => o.map fun _ => none)
                (.branch Option.isSome
                  (.push .bak (fun _ => ())
                    (.push .outRev (fun _ => true)
                      (.load (fun _ => none) (.goto fun _ => .emit (.copyBase id ci li ret)))))
                  (.load (fun _ => none) (.goto fun _ => .emit (.restoreBase id ci li ret))))
          | .zero =>
              .load (fun _ => none) (.goto fun _ => .emit (.addS id ci li ret))
      | .emit (.restoreBase id ci li ret) =>
          let lit := s2GetLit spec id ci.val li
          match lit.base with
          | .wIdx =>
              .pop .bak (fun _ o => o.map fun _ => none)
                (.branch Option.isSome
                  (.push .wIdx (fun _ => ())
                    (.load (fun _ => none) (.goto fun _ => .emit (.restoreBase id ci li ret))))
                  (.load (fun _ => none) (.goto fun _ => .emit (.addS id ci li ret))))
          | .baseH =>
              .pop .bak (fun _ o => o.map fun _ => none)
                (.branch Option.isSome
                  (.push .baseH (fun _ => ())
                    (.load (fun _ => none) (.goto fun _ => .emit (.restoreBase id ci li ret))))
                  (.load (fun _ => none) (.goto fun _ => .emit (.addS id ci li ret))))
          | .baseC =>
              .pop .bak (fun _ o => o.map fun _ => none)
                (.branch Option.isSome
                  (.push .baseC (fun _ => ())
                    (.load (fun _ => none) (.goto fun _ => .emit (.restoreBase id ci li ret))))
                  (.load (fun _ => none) (.goto fun _ => .emit (.addS id ci li ret))))
          | .zero =>
              .load (fun _ => none) (.goto fun _ => .emit (.addS id ci li ret))
      | .emit (.addS id ci li ret) =>
          let lit := s2GetLit spec id ci.val li
          if lit.addS then
            .pop .sStk (fun _ o => o.map fun _ => none)
              (.branch Option.isSome
                (.push .bak (fun _ => ())
                  (.push .outRev (fun _ => true)
                    (.load (fun _ => none) (.goto fun _ => .emit (.addS id ci li ret)))))
                (.load (fun _ => none) (.goto fun _ => .emit (.restoreS id ci li ret))))
          else
            .load (fun _ => none) (.goto fun _ => .emit (.emitOff id ci li ⟨lit.off.val, by omega⟩ ret))
      | .emit (.restoreS id ci li ret) =>
          let lit := s2GetLit spec id ci.val li
          .pop .bak (fun _ o => o.map fun _ => none)
            (.branch Option.isSome
              (.push .sStk (fun _ => ())
                (.load (fun _ => none) (.goto fun _ => .emit (.restoreS id ci li ret))))
              (.load (fun _ => none) (.goto fun _ => .emit (.emitOff id ci li ⟨lit.off.val, by omega⟩ ret))))
      | .emit (.emitOff id ci li rem ret) =>
          if h : 0 < rem.val then
            .push .outRev (fun _ => true)
              (.load (fun _ => none) (.goto fun _ => .emit (.emitOff id ci li ⟨rem.val - 1, by omega⟩ ret)))
          else if hli : li.val < 2 then
            .push .outRev (fun _ => false)
              (.load (fun _ => none) (.goto fun _ => .emit (.litSign id ci ⟨li.val + 1, by omega⟩ ret)))
          else if hci : ci.val < maxTmLen then
            .push .outRev (fun _ => false)
              (.load (fun _ => none) (.goto fun _ => .emit (.clause id ⟨ci.val + 1, by omega⟩ ret)))
          else
            .push .outRev (fun _ => false)
              (.load (fun _ => none) (.goto fun _ => s2EmitRetTarget ret))

/-- Concrete Stage 2 `FinTM2` that reads `encParams5 (x, m, T, cap, S)` and emits
`encodeCNF3 (tableau3CNFGen spec x m T cap S)`. -/
private abbrev stage2FinTM2 {M : FinTM2} (spec : TableauSpec M) : FinTM2 :=
  { K := S2Stack
    k₀ := .inp
    k₁ := .out
    Γ := S2Γ
    Γk₀Fin := inferInstanceAs (Fintype (Option Bool))
    Λ := S2Lab (specMaxTmLen spec) (spec.nH + 2 * spec.nC + 3) spec.nH spec.nC
    main := .phase .unpX
    σ := Option (Option Bool)
    initialState := none
    m := stage2Prog spec }

/-! ### Modular Correctness and Time Lemmas for `stage2FinTM2` -/

private lemma list_unit_eq_replicate (l : List Unit) : l = List.replicate l.length () := by
  induction l with
  | nil => rfl
  | cons u l ih =>
      cases u
      simp only [List.length_cons, List.replicate_succ]
      exact congrArg (() :: ·) ih

private def s2_emitOff_evals {M : FinTM2} (spec : TableauSpec M)
    (id : TmId) (ci : Fin (specMaxTmLen spec + 1)) (li : Fin 3) (ret : EmitRet)
    (k : ℕ) (hk : k ≤ spec.nH + 2 * spec.nC + 3) (t : S2Tape) :
    EvalsToInTime (stage2FinTM2 spec).step
      ⟨some (.emit (.emitOff id ci li ⟨k, by omega⟩ ret)), none, t.toStk⟩
      (some ⟨some (if hli : li.val < 2 then .emit (.litSign id ci ⟨li.val + 1, by omega⟩ ret)
        else if hci : ci.val < specMaxTmLen spec then .emit (.clause id ⟨ci.val + 1, by omega⟩ ret)
        else s2EmitRetTarget ret), none,
        ({ t with outRev := false :: List.replicate k true ++ t.outRev }).toStk⟩)
      (k + 1) := by
  induction k generalizing t with
  | zero =>
      have h0 : ¬(0 < (0 : ℕ)) := by omega
      by_cases hli : li.val < 2
      · have hstep : (stage2FinTM2 spec).step
            ⟨some (.emit (.emitOff id ci li ⟨0, by omega⟩ ret)), none, t.toStk⟩ =
            some ⟨some (.emit (.litSign id ci ⟨li.val + 1, by omega⟩ ret)), none,
              ({ t with outRev := false :: t.outRev }).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, dif_neg h0, dif_pos hli, TM2.stepAux,
            S2Tape.toStk, s2_upd_outRev]; rfl
        simp only [hli, ↓reduceDIte, List.replicate_zero, List.singleton_append]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
      · by_cases hci : ci.val < specMaxTmLen spec
        · have hstep : (stage2FinTM2 spec).step
              ⟨some (.emit (.emitOff id ci li ⟨0, by omega⟩ ret)), none, t.toStk⟩ =
              some ⟨some (.emit (.clause id ⟨ci.val + 1, by omega⟩ ret)), none,
                ({ t with outRev := false :: t.outRev }).toStk⟩ := by
            simp only [FinTM2.step, TM2.step, stage2Prog, dif_neg h0, dif_neg hli, dif_pos hci,
              TM2.stepAux, S2Tape.toStk, s2_upd_outRev]; rfl
          simp only [hli, hci, ↓reduceDIte, List.replicate_zero, List.singleton_append]
          exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
        · have hstep : (stage2FinTM2 spec).step
              ⟨some (.emit (.emitOff id ci li ⟨0, by omega⟩ ret)), none, t.toStk⟩ =
              some ⟨some (s2EmitRetTarget ret), none,
                ({ t with outRev := false :: t.outRev }).toStk⟩ := by
            simp only [FinTM2.step, TM2.step, stage2Prog, dif_neg h0, dif_neg hli, dif_neg hci,
              TM2.stepAux, S2Tape.toStk, s2_upd_outRev]; rfl
          simp only [hli, hci, ↓reduceDIte, List.replicate_zero, List.singleton_append]
          exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | succ k ih =>
      have hpos : 0 < k + 1 := by omega
      have hstep : (stage2FinTM2 spec).step
          ⟨some (.emit (.emitOff id ci li ⟨k + 1, by omega⟩ ret)), none, t.toStk⟩ =
          some ⟨some (.emit (.emitOff id ci li ⟨k, by omega⟩ ret)), none,
            ({ t with outRev := true :: t.outRev }).toStk⟩ := by
        have hsub : (⟨k + 1 - 1, by omega⟩ : Fin (spec.nH + 2 * spec.nC + 3 + 1)) = ⟨k, by omega⟩ := by
          ext; dsimp only; omega
        simp only [FinTM2.step, TM2.step, stage2Prog, dif_pos hpos, TM2.stepAux, S2Tape.toStk,
          s2_upd_outRev, hsub]; rfl
      have hrest := ih (by omega) { t with outRev := true :: t.outRev }
      have hrep : false :: List.replicate k true ++ true :: t.outRev =
          false :: List.replicate (k + 1) true ++ t.outRev := by
        simp [List.replicate_succ', List.append_assoc]
      dsimp only at hrest
      rw [hrep] at hrest
      exact evalsToInTime_step hstep hrest

private def s2_restoreS_evals {M : FinTM2} (spec : TableauSpec M)
    (id : TmId) (ci : Fin (specMaxTmLen spec + 1)) (li : Fin 3) (ret : EmitRet)
    (bs : List Unit) (t : S2Tape) (hbak : t.bak = bs) :
    EvalsToInTime (stage2FinTM2 spec).step
      ⟨some (.emit (.restoreS id ci li ret)), none, t.toStk⟩
      (some ⟨some (.emit (.emitOff id ci li ⟨(s2GetLit spec id ci.val li).off.val, by omega⟩ ret)), none,
        ({ t with sStk := List.replicate bs.length () ++ t.sStk, bak := [] }).toStk⟩)
      (bs.length + 1) := by
  induction bs generalizing t with
  | nil =>
      have hstep : (stage2FinTM2 spec).step ⟨some (.emit (.restoreS id ci li ret)), none, t.toStk⟩ =
          some ⟨some (.emit (.emitOff id ci li ⟨(s2GetLit spec id ci.val li).off.val, by omega⟩ ret)), none,
            ({ t with bak := [] }).toStk⟩ := by
        simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hbak,
          List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false, s2_upd_bak]; rfl
      simp only [List.length_nil, List.replicate_zero, List.nil_append]
      exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | cons u bs ih =>
      have hstep : (stage2FinTM2 spec).step ⟨some (.emit (.restoreS id ci li ret)), none, t.toStk⟩ =
          some ⟨some (.emit (.restoreS id ci li ret)), none,
            ({ t with sStk := () :: t.sStk, bak := bs }).toStk⟩ := by
        simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hbak,
          List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
          s2_upd_bak, s2_upd_sStk]; rfl
      have hrest := ih { t with sStk := () :: t.sStk, bak := bs } rfl
      have hrep : List.replicate bs.length () ++ () :: t.sStk =
          List.replicate (u :: bs).length () ++ t.sStk := by
        simp [List.replicate_succ', List.append_assoc]
      dsimp only at hrest
      rw [hrep] at hrest
      exact evalsToInTime_step hstep hrest

private def s2_addS_loop_evals {M : FinTM2} (spec : TableauSpec M)
    (id : TmId) (ci : Fin (specMaxTmLen spec + 1)) (li : Fin 3) (ret : EmitRet)
    (hadd : (s2GetLit spec id ci.val li).addS = true)
    (ss : List Unit) (t : S2Tape) (hs : t.sStk = ss) :
    EvalsToInTime (stage2FinTM2 spec).step
      ⟨some (.emit (.addS id ci li ret)), none, t.toStk⟩
      (some ⟨some (.emit (.restoreS id ci li ret)), none,
        ({ t with sStk := [], bak := List.replicate ss.length () ++ t.bak,
                  outRev := List.replicate ss.length true ++ t.outRev }).toStk⟩)
      (ss.length + 1) := by
  induction ss generalizing t with
  | nil =>
      have hstep : (stage2FinTM2 spec).step ⟨some (.emit (.addS id ci li ret)), none, t.toStk⟩ =
          some ⟨some (.emit (.restoreS id ci li ret)), none, ({ t with sStk := [] }).toStk⟩ := by
        simp only [FinTM2.step, TM2.step, stage2Prog, hadd, ↓reduceIte, TM2.stepAux,
          S2Tape.toStk, hs, List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none,
          cond_false, s2_upd_sStk]; rfl
      simp only [List.length_nil, List.replicate_zero, List.nil_append]
      exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | cons u ss ih =>
      have hstep : (stage2FinTM2 spec).step ⟨some (.emit (.addS id ci li ret)), none, t.toStk⟩ =
          some ⟨some (.emit (.addS id ci li ret)), none,
            ({ t with sStk := ss, bak := () :: t.bak, outRev := true :: t.outRev }).toStk⟩ := by
        simp only [FinTM2.step, TM2.step, stage2Prog, hadd, ↓reduceIte, TM2.stepAux,
          S2Tape.toStk, hs, List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some,
          cond_true, s2_upd_sStk, s2_upd_bak, s2_upd_outRev]; rfl
      have hrest := ih { t with sStk := ss, bak := () :: t.bak, outRev := true :: t.outRev } rfl
      have hrep1 : List.replicate ss.length () ++ () :: t.bak =
          List.replicate (u :: ss).length () ++ t.bak := by
        simp [List.replicate_succ', List.append_assoc]
      have hrep2 : List.replicate ss.length true ++ true :: t.outRev =
          List.replicate (u :: ss).length true ++ t.outRev := by
        simp [List.replicate_succ', List.append_assoc]
      dsimp only at hrest
      rw [hrep1, hrep2] at hrest
      exact evalsToInTime_step hstep hrest

private def s2_addS_evals {M : FinTM2} (spec : TableauSpec M)
    (id : TmId) (ci : Fin (specMaxTmLen spec + 1)) (li : Fin 3) (ret : EmitRet)
    (t : S2Tape) (hbak : t.bak = []) :
    let lit := s2GetLit spec id ci.val li
    let nS := match lit.addS with | false => 0 | true => t.sStk.length
    EvalsToInTime (stage2FinTM2 spec).step
      ⟨some (.emit (.addS id ci li ret)), none, t.toStk⟩
      (some ⟨some (.emit (.emitOff id ci li ⟨lit.off.val, by omega⟩ ret)), none,
        ({ t with outRev := List.replicate nS true ++ t.outRev }).toStk⟩)
      (2 * t.sStk.length + 2) := by
  dsimp only
  cases hadd : (s2GetLit spec id ci.val li).addS with
  | false =>
      have hstep : (stage2FinTM2 spec).step ⟨some (.emit (.addS id ci li ret)), none, t.toStk⟩ =
          some ⟨some (.emit (.emitOff id ci li ⟨(s2GetLit spec id ci.val li).off.val, by omega⟩ ret)),
            none, t.toStk⟩ := by
        simp only [FinTM2.step, TM2.step, stage2Prog, hadd, Bool.false_eq_true, ↓reduceIte,
          TM2.stepAux]; rfl
      simp only [List.replicate_zero, List.nil_append]
      exact evalsToInTime_mono (evalsToInTime_step hstep (EvalsToInTime.refl _ _)) (by omega)
  | true =>
      have h1 := s2_addS_loop_evals spec id ci li ret hadd t.sStk t rfl
      rw [hbak, List.append_nil] at h1
      have h2 := s2_restoreS_evals spec id ci li ret (List.replicate t.sStk.length ())
        { t with sStk := [], bak := List.replicate t.sStk.length (),
                 outRev := List.replicate t.sStk.length true ++ t.outRev } rfl
      have htot := evalsToInTime_trans h1 h2
      have ht_eq : ({ t with sStk := List.replicate (List.replicate t.sStk.length ()).length () ++ [],
                             bak := [],
                             outRev := List.replicate t.sStk.length true ++ t.outRev } : S2Tape) =
          { t with outRev := List.replicate t.sStk.length true ++ t.outRev } := by
        cases t with
        | mk _ _ _ _ _ _ _ sStk _ _ _ bak _ _ =>
            dsimp only at hbak ⊢
            subst hbak
            simp only [List.length_replicate, List.append_nil]
            congr 1
            exact (list_unit_eq_replicate sStk).symm
      dsimp only at htot
      rw [ht_eq] at htot
      exact evalsToInTime_mono htot (by simp; omega)

private def s2_copyRestoreBase_evals {M : FinTM2} (spec : TableauSpec M)
    (id : TmId) (ci : Fin (specMaxTmLen spec + 1)) (li : Fin 3) (ret : EmitRet)
    (t : S2Tape) (hbak : t.bak = [])
    (hne : (s2GetLit spec id ci.val li).base ≠ .zero) :
    let nB := match (s2GetLit spec id ci.val li).base with
      | .zero => 0
      | .wIdx => t.wIdx.length
      | .baseH => t.baseH.length
      | .baseC => t.baseC.length
    EvalsToInTime (stage2FinTM2 spec).step
      ⟨some (.emit (.copyBase id ci li ret)), none, t.toStk⟩
      (some ⟨some (.emit (.addS id ci li ret)), none,
        ({ t with outRev := List.replicate nB true ++ t.outRev }).toStk⟩)
      (2 * nB + 2) := by
  dsimp only
  cases hb : (s2GetLit spec id ci.val li).base with
  | zero => exact absurd hb hne
  | wIdx =>
      have hcopy : ∀ (ws : List Unit) (t' : S2Tape), t'.wIdx = ws →
          EvalsToInTime (stage2FinTM2 spec).step
            ⟨some (.emit (.copyBase id ci li ret)), none, t'.toStk⟩
            (some ⟨some (.emit (.restoreBase id ci li ret)), none,
              ({ t' with wIdx := [], bak := List.replicate ws.length () ++ t'.bak,
                         outRev := List.replicate ws.length true ++ t'.outRev }).toStk⟩)
            (ws.length + 1) := by
        intro ws
        induction ws with
        | nil =>
            intro t' hw
            have hstep : (stage2FinTM2 spec).step ⟨some (.emit (.copyBase id ci li ret)), none, t'.toStk⟩ =
                some ⟨some (.emit (.restoreBase id ci li ret)), none, ({ t' with wIdx := [] }).toStk⟩ := by
              simp only [FinTM2.step, TM2.step, stage2Prog, hb, TM2.stepAux, S2Tape.toStk, hw,
                List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false,
                s2_upd_wIdx]; rfl
            simp only [List.length_nil, List.replicate_zero, List.nil_append]
            exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
        | cons u ws ih =>
            intro t' hw
            have hstep : (stage2FinTM2 spec).step ⟨some (.emit (.copyBase id ci li ret)), none, t'.toStk⟩ =
                some ⟨some (.emit (.copyBase id ci li ret)), none,
                  ({ t' with wIdx := ws, bak := () :: t'.bak, outRev := true :: t'.outRev }).toStk⟩ := by
              simp only [FinTM2.step, TM2.step, stage2Prog, hb, TM2.stepAux, S2Tape.toStk, hw,
                List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
                s2_upd_wIdx, s2_upd_bak, s2_upd_outRev]; rfl
            have hrest := ih { t' with wIdx := ws, bak := () :: t'.bak, outRev := true :: t'.outRev } rfl
            have hrep1 : List.replicate ws.length () ++ () :: t'.bak = List.replicate (u :: ws).length () ++ t'.bak := by
              simp [List.replicate_succ', List.append_assoc]
            have hrep2 : List.replicate ws.length true ++ true :: t'.outRev = List.replicate (u :: ws).length true ++ t'.outRev := by
              simp [List.replicate_succ', List.append_assoc]
            dsimp only at hrest; rw [hrep1, hrep2] at hrest
            exact evalsToInTime_step hstep hrest
      have hrest_loop : ∀ (bs : List Unit) (t' : S2Tape), t'.bak = bs →
          EvalsToInTime (stage2FinTM2 spec).step
            ⟨some (.emit (.restoreBase id ci li ret)), none, t'.toStk⟩
            (some ⟨some (.emit (.addS id ci li ret)), none,
              ({ t' with wIdx := List.replicate bs.length () ++ t'.wIdx, bak := [] }).toStk⟩)
            (bs.length + 1) := by
        intro bs
        induction bs with
        | nil =>
            intro t' hbk
            have hstep : (stage2FinTM2 spec).step ⟨some (.emit (.restoreBase id ci li ret)), none, t'.toStk⟩ =
                some ⟨some (.emit (.addS id ci li ret)), none, ({ t' with bak := [] }).toStk⟩ := by
              simp only [FinTM2.step, TM2.step, stage2Prog, hb, TM2.stepAux, S2Tape.toStk, hbk,
                List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false,
                s2_upd_bak]; rfl
            simp only [List.length_nil, List.replicate_zero, List.nil_append]
            exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
        | cons u bs ih =>
            intro t' hbk
            have hstep : (stage2FinTM2 spec).step ⟨some (.emit (.restoreBase id ci li ret)), none, t'.toStk⟩ =
                some ⟨some (.emit (.restoreBase id ci li ret)), none,
                  ({ t' with wIdx := () :: t'.wIdx, bak := bs }).toStk⟩ := by
              simp only [FinTM2.step, TM2.step, stage2Prog, hb, TM2.stepAux, S2Tape.toStk, hbk,
                List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
                s2_upd_bak, s2_upd_wIdx]; rfl
            have hrest := ih { t' with wIdx := () :: t'.wIdx, bak := bs } rfl
            have hrep : List.replicate bs.length () ++ () :: t'.wIdx = List.replicate (u :: bs).length () ++ t'.wIdx := by
              simp [List.replicate_succ', List.append_assoc]
            dsimp only at hrest; rw [hrep] at hrest
            exact evalsToInTime_step hstep hrest
      have h1 := hcopy t.wIdx t rfl
      rw [hbak, List.append_nil] at h1
      have h2 := hrest_loop (List.replicate t.wIdx.length ())
        { t with wIdx := [], bak := List.replicate t.wIdx.length (),
                 outRev := List.replicate t.wIdx.length true ++ t.outRev } rfl
      have htot := evalsToInTime_trans h1 h2
      have ht_eq : ({ t with wIdx := List.replicate (List.replicate t.wIdx.length ()).length () ++ [],
                             bak := [],
                             outRev := List.replicate t.wIdx.length true ++ t.outRev } : S2Tape) =
          { t with outRev := List.replicate t.wIdx.length true ++ t.outRev } := by
        cases t with
        | mk _ _ _ _ _ _ _ _ wIdx _ _ bak _ _ =>
            dsimp only at hbak ⊢; subst hbak; simp only [List.length_replicate, List.append_nil]
            congr 1; exact (list_unit_eq_replicate wIdx).symm
      dsimp only at htot; rw [ht_eq] at htot
      exact evalsToInTime_mono htot (by simp; omega)
  | baseH =>
      have hcopy : ∀ (ws : List Unit) (t' : S2Tape), t'.baseH = ws →
          EvalsToInTime (stage2FinTM2 spec).step
            ⟨some (.emit (.copyBase id ci li ret)), none, t'.toStk⟩
            (some ⟨some (.emit (.restoreBase id ci li ret)), none,
              ({ t' with baseH := [], bak := List.replicate ws.length () ++ t'.bak,
                         outRev := List.replicate ws.length true ++ t'.outRev }).toStk⟩)
            (ws.length + 1) := by
        intro ws
        induction ws with
        | nil =>
            intro t' hw
            have hstep : (stage2FinTM2 spec).step ⟨some (.emit (.copyBase id ci li ret)), none, t'.toStk⟩ =
                some ⟨some (.emit (.restoreBase id ci li ret)), none, ({ t' with baseH := [] }).toStk⟩ := by
              simp only [FinTM2.step, TM2.step, stage2Prog, hb, TM2.stepAux, S2Tape.toStk, hw,
                List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false,
                s2_upd_baseH]; rfl
            simp only [List.length_nil, List.replicate_zero, List.nil_append]
            exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
        | cons u ws ih =>
            intro t' hw
            have hstep : (stage2FinTM2 spec).step ⟨some (.emit (.copyBase id ci li ret)), none, t'.toStk⟩ =
                some ⟨some (.emit (.copyBase id ci li ret)), none,
                  ({ t' with baseH := ws, bak := () :: t'.bak, outRev := true :: t'.outRev }).toStk⟩ := by
              simp only [FinTM2.step, TM2.step, stage2Prog, hb, TM2.stepAux, S2Tape.toStk, hw,
                List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
                s2_upd_baseH, s2_upd_bak, s2_upd_outRev]; rfl
            have hrest := ih { t' with baseH := ws, bak := () :: t'.bak, outRev := true :: t'.outRev } rfl
            have hrep1 : List.replicate ws.length () ++ () :: t'.bak = List.replicate (u :: ws).length () ++ t'.bak := by
              simp [List.replicate_succ', List.append_assoc]
            have hrep2 : List.replicate ws.length true ++ true :: t'.outRev = List.replicate (u :: ws).length true ++ t'.outRev := by
              simp [List.replicate_succ', List.append_assoc]
            dsimp only at hrest; rw [hrep1, hrep2] at hrest
            exact evalsToInTime_step hstep hrest
      have hrest_loop : ∀ (bs : List Unit) (t' : S2Tape), t'.bak = bs →
          EvalsToInTime (stage2FinTM2 spec).step
            ⟨some (.emit (.restoreBase id ci li ret)), none, t'.toStk⟩
            (some ⟨some (.emit (.addS id ci li ret)), none,
              ({ t' with baseH := List.replicate bs.length () ++ t'.baseH, bak := [] }).toStk⟩)
            (bs.length + 1) := by
        intro bs
        induction bs with
        | nil =>
            intro t' hbk
            have hstep : (stage2FinTM2 spec).step ⟨some (.emit (.restoreBase id ci li ret)), none, t'.toStk⟩ =
                some ⟨some (.emit (.addS id ci li ret)), none, ({ t' with bak := [] }).toStk⟩ := by
              simp only [FinTM2.step, TM2.step, stage2Prog, hb, TM2.stepAux, S2Tape.toStk, hbk,
                List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false,
                s2_upd_bak]; rfl
            simp only [List.length_nil, List.replicate_zero, List.nil_append]
            exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
        | cons u bs ih =>
            intro t' hbk
            have hstep : (stage2FinTM2 spec).step ⟨some (.emit (.restoreBase id ci li ret)), none, t'.toStk⟩ =
                some ⟨some (.emit (.restoreBase id ci li ret)), none,
                  ({ t' with baseH := () :: t'.baseH, bak := bs }).toStk⟩ := by
              simp only [FinTM2.step, TM2.step, stage2Prog, hb, TM2.stepAux, S2Tape.toStk, hbk,
                List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
                s2_upd_bak, s2_upd_baseH]; rfl
            have hrest := ih { t' with baseH := () :: t'.baseH, bak := bs } rfl
            have hrep : List.replicate bs.length () ++ () :: t'.baseH = List.replicate (u :: bs).length () ++ t'.baseH := by
              simp [List.replicate_succ', List.append_assoc]
            dsimp only at hrest; rw [hrep] at hrest
            exact evalsToInTime_step hstep hrest
      have h1 := hcopy t.baseH t rfl
      rw [hbak, List.append_nil] at h1
      have h2 := hrest_loop (List.replicate t.baseH.length ())
        { t with baseH := [], bak := List.replicate t.baseH.length (),
                 outRev := List.replicate t.baseH.length true ++ t.outRev } rfl
      have htot := evalsToInTime_trans h1 h2
      have ht_eq : ({ t with baseH := List.replicate (List.replicate t.baseH.length ()).length () ++ [],
                             bak := [],
                             outRev := List.replicate t.baseH.length true ++ t.outRev } : S2Tape) =
          { t with outRev := List.replicate t.baseH.length true ++ t.outRev } := by
        cases t with
        | mk _ _ _ _ _ _ _ _ _ baseH _ bak _ _ =>
            dsimp only at hbak ⊢; subst hbak; simp only [List.length_replicate, List.append_nil]
            congr 1; exact (list_unit_eq_replicate baseH).symm
      dsimp only at htot; rw [ht_eq] at htot
      exact evalsToInTime_mono htot (by simp; omega)
  | baseC =>
      have hcopy : ∀ (ws : List Unit) (t' : S2Tape), t'.baseC = ws →
          EvalsToInTime (stage2FinTM2 spec).step
            ⟨some (.emit (.copyBase id ci li ret)), none, t'.toStk⟩
            (some ⟨some (.emit (.restoreBase id ci li ret)), none,
              ({ t' with baseC := [], bak := List.replicate ws.length () ++ t'.bak,
                         outRev := List.replicate ws.length true ++ t'.outRev }).toStk⟩)
            (ws.length + 1) := by
        intro ws
        induction ws with
        | nil =>
            intro t' hw
            have hstep : (stage2FinTM2 spec).step ⟨some (.emit (.copyBase id ci li ret)), none, t'.toStk⟩ =
                some ⟨some (.emit (.restoreBase id ci li ret)), none, ({ t' with baseC := [] }).toStk⟩ := by
              simp only [FinTM2.step, TM2.step, stage2Prog, hb, TM2.stepAux, S2Tape.toStk, hw,
                List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false,
                s2_upd_baseC]; rfl
            simp only [List.length_nil, List.replicate_zero, List.nil_append]
            exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
        | cons u ws ih =>
            intro t' hw
            have hstep : (stage2FinTM2 spec).step ⟨some (.emit (.copyBase id ci li ret)), none, t'.toStk⟩ =
                some ⟨some (.emit (.copyBase id ci li ret)), none,
                  ({ t' with baseC := ws, bak := () :: t'.bak, outRev := true :: t'.outRev }).toStk⟩ := by
              simp only [FinTM2.step, TM2.step, stage2Prog, hb, TM2.stepAux, S2Tape.toStk, hw,
                List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
                s2_upd_baseC, s2_upd_bak, s2_upd_outRev]; rfl
            have hrest := ih { t' with baseC := ws, bak := () :: t'.bak, outRev := true :: t'.outRev } rfl
            have hrep1 : List.replicate ws.length () ++ () :: t'.bak = List.replicate (u :: ws).length () ++ t'.bak := by
              simp [List.replicate_succ', List.append_assoc]
            have hrep2 : List.replicate ws.length true ++ true :: t'.outRev = List.replicate (u :: ws).length true ++ t'.outRev := by
              simp [List.replicate_succ', List.append_assoc]
            dsimp only at hrest; rw [hrep1, hrep2] at hrest
            exact evalsToInTime_step hstep hrest
      have hrest_loop : ∀ (bs : List Unit) (t' : S2Tape), t'.bak = bs →
          EvalsToInTime (stage2FinTM2 spec).step
            ⟨some (.emit (.restoreBase id ci li ret)), none, t'.toStk⟩
            (some ⟨some (.emit (.addS id ci li ret)), none,
              ({ t' with baseC := List.replicate bs.length () ++ t'.baseC, bak := [] }).toStk⟩)
            (bs.length + 1) := by
        intro bs
        induction bs with
        | nil =>
            intro t' hbk
            have hstep : (stage2FinTM2 spec).step ⟨some (.emit (.restoreBase id ci li ret)), none, t'.toStk⟩ =
                some ⟨some (.emit (.addS id ci li ret)), none, ({ t' with bak := [] }).toStk⟩ := by
              simp only [FinTM2.step, TM2.step, stage2Prog, hb, TM2.stepAux, S2Tape.toStk, hbk,
                List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false,
                s2_upd_bak]; rfl
            simp only [List.length_nil, List.replicate_zero, List.nil_append]
            exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
        | cons u bs ih =>
            intro t' hbk
            have hstep : (stage2FinTM2 spec).step ⟨some (.emit (.restoreBase id ci li ret)), none, t'.toStk⟩ =
                some ⟨some (.emit (.restoreBase id ci li ret)), none,
                  ({ t' with baseC := () :: t'.baseC, bak := bs }).toStk⟩ := by
              simp only [FinTM2.step, TM2.step, stage2Prog, hb, TM2.stepAux, S2Tape.toStk, hbk,
                List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
                s2_upd_bak, s2_upd_baseC]; rfl
            have hrest := ih { t' with baseC := () :: t'.baseC, bak := bs } rfl
            have hrep : List.replicate bs.length () ++ () :: t'.baseC = List.replicate (u :: bs).length () ++ t'.baseC := by
              simp [List.replicate_succ', List.append_assoc]
            dsimp only at hrest; rw [hrep] at hrest
            exact evalsToInTime_step hstep hrest
      have h1 := hcopy t.baseC t rfl
      rw [hbak, List.append_nil] at h1
      have h2 := hrest_loop (List.replicate t.baseC.length ())
        { t with baseC := [], bak := List.replicate t.baseC.length (),
                 outRev := List.replicate t.baseC.length true ++ t.outRev } rfl
      have htot := evalsToInTime_trans h1 h2
      have ht_eq : ({ t with baseC := List.replicate (List.replicate t.baseC.length ()).length () ++ [],
                             bak := [],
                             outRev := List.replicate t.baseC.length true ++ t.outRev } : S2Tape) =
          { t with outRev := List.replicate t.baseC.length true ++ t.outRev } := by
        cases t with
        | mk _ _ _ _ _ _ _ _ _ _ baseC bak _ _ =>
            dsimp only at hbak ⊢; subst hbak; simp only [List.length_replicate, List.append_nil]
            congr 1; exact (list_unit_eq_replicate baseC).symm
      dsimp only at htot; rw [ht_eq] at htot
      exact evalsToInTime_mono htot (by simp; omega)

private def s2EmitLitCost {M : FinTM2} (spec : TableauSpec M) (B : ℕ) : ℕ :=
  2 * B + (spec.nH + 2 * spec.nC + 3) + 6

private def s2EmitListCost {M : FinTM2} (spec : TableauSpec M) (B : ℕ) : ℕ :=
  specMaxTmLen spec * (3 * s2EmitLitCost spec B + 1) + 1

private def s2_emitLit_evals {M : FinTM2} (spec : TableauSpec M)
    (id : TmId) (ci : Fin (specMaxTmLen spec + 1)) (li : Fin 3) (ret : EmitRet)
    (t : S2Tape) (hbak : t.bak = []) (B : ℕ)
    (hB : t.wIdx.length + t.baseH.length + t.baseC.length + t.sStk.length ≤ B) :
    EvalsToInTime (stage2FinTM2 spec).step
      ⟨some (.emit (.litSign id ci li ret)), none, t.toStk⟩
      (some ⟨some (if hli : li.val < 2 then .emit (.litSign id ci ⟨li.val + 1, by omega⟩ ret)
        else if hci : ci.val < specMaxTmLen spec then .emit (.clause id ⟨ci.val + 1, by omega⟩ ret)
        else s2EmitRetTarget ret), none,
        ({ t with outRev := (encodeLiteral (evalLitTmpl t.regs (s2GetLit spec id ci.val li))).reverse ++ t.outRev }).toStk⟩)
      (s2EmitLitCost spec B) := by
  let lit := s2GetLit spec id ci.val li
  let nB := match lit.base with
    | .zero => 0 | .wIdx => t.wIdx.length | .baseH => t.baseH.length | .baseC => t.baseC.length
  let nS := match lit.addS with | false => 0 | true => t.sStk.length
  have h1 : EvalsToInTime (stage2FinTM2 spec).step
      ⟨some (.emit (.litSign id ci li ret)), none, t.toStk⟩
      (some ⟨some (.emit (.addS id ci li ret)), none,
        ({ t with outRev := List.replicate nB true ++ lit.sign :: t.outRev }).toStk⟩)
      (2 * nB + 3) := by
    cases hb : lit.base with
    | zero =>
        have hstep : (stage2FinTM2 spec).step ⟨some (.emit (.litSign id ci li ret)), none, t.toStk⟩ =
            some ⟨some (.emit (.addS id ci li ret)), none, ({ t with outRev := lit.sign :: t.outRev }).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, lit, hb, TM2.stepAux, S2Tape.toStk,
            s2_upd_outRev]; rfl
        have hnB : nB = 0 := by simp [nB, hb]
        rw [hnB, List.replicate_zero, List.nil_append]
        exact evalsToInTime_mono (evalsToInTime_step hstep (EvalsToInTime.refl _ _)) (by omega)
    | wIdx | baseH | baseC =>
        have hne : (s2GetLit spec id ci.val li).base ≠ .zero := by simp [lit] at hb; simp [hb]
        have hstep : (stage2FinTM2 spec).step ⟨some (.emit (.litSign id ci li ret)), none, t.toStk⟩ =
            some ⟨some (.emit (.copyBase id ci li ret)), none, ({ t with outRev := lit.sign :: t.outRev }).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, lit, hb, TM2.stepAux, S2Tape.toStk,
            s2_upd_outRev]; rfl
        have hcb := s2_copyRestoreBase_evals spec id ci li ret { t with outRev := lit.sign :: t.outRev } hbak hne
        exact evalsToInTime_step hstep hcb
  have h2 := s2_addS_evals spec id ci li ret
    { t with outRev := List.replicate nB true ++ lit.sign :: t.outRev } hbak
  have h3 := s2_emitOff_evals spec id ci li ret lit.off.val (by omega)
    { t with outRev := List.replicate nS true ++ (List.replicate nB true ++ lit.sign :: t.outRev) }
  have htot := evalsToInTime_trans h1 (evalsToInTime_trans h2 h3)
  have hout : false :: List.replicate lit.off.val true ++
      (List.replicate nS true ++ (List.replicate nB true ++ lit.sign :: t.outRev)) =
      (encodeLiteral (evalLitTmpl t.regs lit)).reverse ++ t.outRev := by
    rw [encodeLiteral_reverse]
    have hvar : (evalLitTmpl t.regs lit).var = nB + nS + lit.off.val := by
      simp only [evalLitTmpl, S2Tape.regs, nB, nS]
    have hsign : (evalLitTmpl t.regs lit).sign = lit.sign := rfl
    rw [hvar, hsign]
    have hrep : List.replicate lit.off.val true ++ (List.replicate nS true ++ List.replicate nB true) =
        List.replicate (nB + nS + lit.off.val) true := by
      rw [← List.replicate_add, ← List.replicate_add]
      congr 1; omega
    simp only [List.cons_append, List.append_assoc, List.nil_append]
    rw [← hrep]
    simp only [List.append_assoc]
  dsimp only at htot
  rw [hout] at htot
  refine evalsToInTime_mono htot ?_
  have hnB_le : nB ≤ t.wIdx.length + t.baseH.length + t.baseC.length := by
    dsimp only [nB]; cases lit.base <;> dsimp only <;> omega
  have hoff_le : lit.off.val ≤ spec.nH + 2 * spec.nC + 3 := by omega
  dsimp only [s2EmitLitCost]
  omega

/-- **Shared Clause-List Emitter Lemma**: starting at `.emit (.clause id ⟨0, _⟩ ret)` with `t.bak = []`,
`stage2FinTM2 spec` emits `(encodeCNF3 (evalTmplList t.regs (spec.tmList id))).reverse` onto `t.outRev`
while preserving ALL other stacks, in time `≤ s2EmitListCost spec B`. -/
private def s2_emitClauseList_evals {M : FinTM2} (spec : TableauSpec M)
    (id : TmId) (ret : EmitRet) (t : S2Tape) (hbak : t.bak = []) (B : ℕ)
    (hB : t.wIdx.length + t.baseH.length + t.baseC.length + t.sStk.length ≤ B) :
    EvalsToInTime (stage2FinTM2 spec).step
      ⟨some (.emit (.clause id ⟨0, by omega⟩ ret)), none, t.toStk⟩
      (some ⟨some (s2EmitRetTarget ret), none,
        ({ t with outRev := (encodeCNF3 (evalTmplList t.regs (spec.tmList id))).reverse ++ t.outRev }).toStk⟩)
      (s2EmitListCost spec B) := by
  have hloop : ∀ (k : ℕ) (hk : k ≤ (spec.tmList id).length) (t' : S2Tape),
      t'.bak = [] →
      t'.wIdx.length + t'.baseH.length + t'.baseC.length + t'.sStk.length ≤ B →
      EvalsToInTime (stage2FinTM2 spec).step
        ⟨some (.emit (.clause id ⟨(spec.tmList id).length - k, by
          have := spec_tmList_len_le spec id; omega⟩ ret)), none, t'.toStk⟩
        (some ⟨some (s2EmitRetTarget ret), none,
          ({ t' with outRev := (encodeCNF3 (evalTmplList t'.regs ((spec.tmList id).drop ((spec.tmList id).length - k)))).reverse ++ t'.outRev }).toStk⟩)
        (k * (3 * s2EmitLitCost spec B + 1) + 1) := by
    intro k
    induction k with
    | zero =>
        intro _ t' _ _
        have hnot : ¬((spec.tmList id).length - 0 < (spec.tmList id).length) := by omega
        have hstep : (stage2FinTM2 spec).step
            ⟨some (.emit (.clause id ⟨(spec.tmList id).length - 0, by
              have := spec_tmList_len_le spec id; omega⟩ ret)), none, t'.toStk⟩ =
            some ⟨some (s2EmitRetTarget ret), none, t'.toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, dif_neg hnot, TM2.stepAux]; rfl
        have hdrop : (spec.tmList id).drop ((spec.tmList id).length - 0) = [] := by simp
        rw [hdrop]
        simp only [evalTmplList, List.map_nil, encodeCNF3_nil, List.reverse_nil, List.nil_append,
          Nat.zero_mul, Nat.zero_add]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ k ih =>
        intro hk t' hbak' hB'
        set idx := (spec.tmList id).length - (k + 1)
        have hidx_lt : idx < (spec.tmList id).length := by omega
        have hmax := spec_tmList_len_le spec id
        have hci_fin : idx < specMaxTmLen spec + 1 := by omega
        let ci : Fin (specMaxTmLen spec + 1) := ⟨idx, hci_fin⟩
        have hstart : (stage2FinTM2 spec).step ⟨some (.emit (.clause id ci ret)), none, t'.toStk⟩ =
            some ⟨some (.emit (.litSign id ci ⟨0, by omega⟩ ret)), none, t'.toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, ci, dif_pos hidx_lt, TM2.stepAux]; rfl
        have hdrop_cons : (spec.tmList id).drop idx = (spec.tmList id)[idx] :: (spec.tmList id).drop (idx + 1) :=
          List.drop_eq_getElem_cons hidx_lt
        set c := (spec.tmList id)[idx]
        have hget : (spec.tmList id)[idx]? = some c := List.getElem?_eq_getElem hidx_lt
        have hl0 : s2GetLit spec id idx ⟨0, by omega⟩ = c.l1 := by simp [s2GetLit, hget]
        have hl1 : s2GetLit spec id idx ⟨1, by omega⟩ = c.l2 := by simp [s2GetLit, hget]
        have hl2 : s2GetLit spec id idx ⟨2, by omega⟩ = c.l3 := by simp [s2GetLit, hget]
        have he0 := s2_emitLit_evals spec id ci ⟨0, by omega⟩ ret t' hbak' B hB'
        simp only [show (0 : ℕ) < 2 by omega, ↓reduceDIte, ci, hl0] at he0
        have he1 := s2_emitLit_evals spec id ci ⟨1, by omega⟩ ret
          { t' with outRev := (encodeLiteral (evalLitTmpl t'.regs c.l1)).reverse ++ t'.outRev } hbak' B hB'
        simp only [show (1 : ℕ) < 2 by omega, ↓reduceDIte, ci, hl1] at he1
        have he2 := s2_emitLit_evals spec id ci ⟨2, by omega⟩ ret
          { t' with outRev := (encodeLiteral (evalLitTmpl t'.regs c.l2)).reverse ++
                              ((encodeLiteral (evalLitTmpl t'.regs c.l1)).reverse ++ t'.outRev) } hbak' B hB'
        have hnot2 : ¬((2 : ℕ) < 2) := by omega
        have hci_lt : idx < specMaxTmLen spec := by omega
        simp only [hnot2, hci_lt, ↓reduceDIte, ci, hl2] at he2
        have hidx1 : (⟨idx + 1, by omega⟩ : Fin (specMaxTmLen spec + 1)) =
            ⟨(spec.tmList id).length - k, by omega⟩ := by
          ext; dsimp only [idx]; omega
        rw [hidx1] at he2
        have h3lits := evalsToInTime_step hstart (evalsToInTime_trans he0 (evalsToInTime_trans he1 he2))
        have hc_rev : (encodeLiteral (evalLitTmpl t'.regs c.l3)).reverse ++
            ((encodeLiteral (evalLitTmpl t'.regs c.l2)).reverse ++
             ((encodeLiteral (evalLitTmpl t'.regs c.l1)).reverse ++ t'.outRev)) =
            (encodeClause3 (evalClauseTmpl t'.regs c)).reverse ++ t'.outRev := by
          rw [encodeClause3_reverse]; simp [evalClauseTmpl, List.append_assoc]
        dsimp only [S2Tape.regs] at h3lits hc_rev
        rw [hc_rev] at h3lits
        have hrest := ih (by omega)
          { t' with outRev := (encodeClause3 (evalClauseTmpl t'.regs c)).reverse ++ t'.outRev } hbak' hB'
        have htot := evalsToInTime_trans h3lits hrest
        have hdrop_eq : (spec.tmList id).drop ((spec.tmList id).length - k) = (spec.tmList id).drop (idx + 1) := by
          congr 1; omega
        have hfinal : (encodeCNF3 (evalTmplList t'.regs ((spec.tmList id).drop ((spec.tmList id).length - k)))).reverse ++
            ((encodeClause3 (evalClauseTmpl t'.regs c)).reverse ++ t'.outRev) =
            (encodeCNF3 (evalTmplList t'.regs ((spec.tmList id).drop idx))).reverse ++ t'.outRev := by
          rw [hdrop_eq, hdrop_cons]
          simp [evalTmplList, encodeCNF3_cons, List.reverse_append, List.append_assoc]
        have hr_out : ({ t' with outRev := (encodeClause3 (evalClauseTmpl t'.regs c)).reverse ++ t'.outRev } : S2Tape).regs =
            t'.regs := rfl
        dsimp only at htot
        rw [hr_out, hfinal] at htot
        refine evalsToInTime_mono htot ?_
        have : (k + 1) * (3 * s2EmitLitCost spec B + 1) =
            k * (3 * s2EmitLitCost spec B + 1) + (3 * s2EmitLitCost spec B + 1) := by ring
        omega
  have h0 := hloop (spec.tmList id).length le_rfl t hbak hB
  simp only [Nat.sub_self, List.drop_zero] at h0
  refine evalsToInTime_mono h0 ?_
  dsimp only [s2EmitListCost]
  have hle := spec_tmList_len_le spec id
  have := Nat.mul_le_mul_right (3 * s2EmitLitCost spec B + 1) hle
  omega

private def s2_addC_evals {M : FinTM2} (spec : TableauSpec M)
    (ret : AddCRet) (k : ℕ) (hk : k ≤ spec.nC) (t : S2Tape) :
    EvalsToInTime (stage2FinTM2 spec).step
      ⟨some (.util (.addC ⟨k, by omega⟩ ret)), none, t.toStk⟩
      (some ⟨some (s2AddCRetTarget ret), none,
        ({ t with baseC := List.replicate k () ++ t.baseC }).toStk⟩)
      (k + 1) := by
  induction k generalizing t with
  | zero =>
      have h0 : ¬(0 < (0 : ℕ)) := by omega
      have hstep : (stage2FinTM2 spec).step ⟨some (.util (.addC ⟨0, by omega⟩ ret)), none, t.toStk⟩ =
          some ⟨some (s2AddCRetTarget ret), none, t.toStk⟩ := by
        simp only [FinTM2.step, TM2.step, stage2Prog, dif_neg h0, TM2.stepAux]; rfl
      simp only [List.replicate_zero, List.nil_append]
      exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | succ k ih =>
      have hpos : 0 < k + 1 := by omega
      have hstep : (stage2FinTM2 spec).step ⟨some (.util (.addC ⟨k + 1, by omega⟩ ret)), none, t.toStk⟩ =
          some ⟨some (.util (.addC ⟨k, by omega⟩ ret)), none, ({ t with baseC := () :: t.baseC }).toStk⟩ := by
        have hsub : (⟨k + 1 - 1, by omega⟩ : Fin (spec.nC + 1)) = ⟨k, by omega⟩ := by
          ext; dsimp only; omega
        simp only [FinTM2.step, TM2.step, stage2Prog, dif_pos hpos, TM2.stepAux, S2Tape.toStk,
          s2_upd_baseC, hsub]; rfl
      have hrest := ih (by omega) { t with baseC := () :: t.baseC }
      have hrep : List.replicate k () ++ () :: t.baseC = List.replicate (k + 1) () ++ t.baseC := by
        simp [List.replicate_succ', List.append_assoc]
      dsimp only at hrest; rw [hrep] at hrest
      exact evalsToInTime_step hstep hrest

private def s2_resetBaseC_evals {M : FinTM2} (spec : TableauSpec M)
    (ret : CopyHRet) (t : S2Tape) (hbak : t.bak = []) :
    EvalsToInTime (stage2FinTM2 spec).step
      ⟨some (.util (.resetBaseC_clear ret)), none, t.toStk⟩
      (some ⟨some (s2CopyHRetTarget ret), none,
        ({ t with baseC := List.replicate (t.baseH.length + spec.nH) () }).toStk⟩)
      (t.baseC.length + 2 * t.baseH.length + spec.nH + 4) := by
  have hclr : ∀ (cs : List Unit) (t' : S2Tape), t'.baseC = cs →
      EvalsToInTime (stage2FinTM2 spec).step
        ⟨some (.util (.resetBaseC_clear ret)), none, t'.toStk⟩
        (some ⟨some (.util (.resetBaseC_copy ret)), none, ({ t' with baseC := [] }).toStk⟩)
        (cs.length + 1) := by
    intro cs
    induction cs with
    | nil =>
        intro t' hc
        have hstep : (stage2FinTM2 spec).step ⟨some (.util (.resetBaseC_clear ret)), none, t'.toStk⟩ =
            some ⟨some (.util (.resetBaseC_copy ret)), none, ({ t' with baseC := [] }).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hc,
            List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false,
            s2_upd_baseC]; rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons u cs ih =>
        intro t' hc
        have hstep : (stage2FinTM2 spec).step ⟨some (.util (.resetBaseC_clear ret)), none, t'.toStk⟩ =
            some ⟨some (.util (.resetBaseC_clear ret)), none, ({ t' with baseC := cs }).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hc,
            List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
            s2_upd_baseC]; rfl
        exact evalsToInTime_step hstep (ih { t' with baseC := cs } rfl)
  have hcopy : ∀ (hs : List Unit) (t' : S2Tape), t'.baseH = hs →
      EvalsToInTime (stage2FinTM2 spec).step
        ⟨some (.util (.resetBaseC_copy ret)), none, t'.toStk⟩
        (some ⟨some (.util (.resetBaseC_restore ret)), none,
          ({ t' with baseH := [], bak := List.replicate hs.length () ++ t'.bak,
                     baseC := List.replicate hs.length () ++ t'.baseC }).toStk⟩)
        (hs.length + 1) := by
    intro hs
    induction hs with
    | nil =>
        intro t' hh
        have hstep : (stage2FinTM2 spec).step ⟨some (.util (.resetBaseC_copy ret)), none, t'.toStk⟩ =
            some ⟨some (.util (.resetBaseC_restore ret)), none, ({ t' with baseH := [] }).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hh,
            List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false,
            s2_upd_baseH]; rfl
        simp only [List.length_nil, List.replicate_zero, List.nil_append]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons u hs ih =>
        intro t' hh
        have hstep : (stage2FinTM2 spec).step ⟨some (.util (.resetBaseC_copy ret)), none, t'.toStk⟩ =
            some ⟨some (.util (.resetBaseC_copy ret)), none,
              ({ t' with baseH := hs, bak := () :: t'.bak, baseC := () :: t'.baseC }).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hh,
            List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
            s2_upd_baseH, s2_upd_bak, s2_upd_baseC]; rfl
        have hrest := ih { t' with baseH := hs, bak := () :: t'.bak, baseC := () :: t'.baseC } rfl
        have hrep1 : List.replicate hs.length () ++ () :: t'.bak = List.replicate (u :: hs).length () ++ t'.bak := by
          simp [List.replicate_succ', List.append_assoc]
        have hrep2 : List.replicate hs.length () ++ () :: t'.baseC = List.replicate (u :: hs).length () ++ t'.baseC := by
          simp [List.replicate_succ', List.append_assoc]
        dsimp only at hrest; rw [hrep1, hrep2] at hrest
        exact evalsToInTime_step hstep hrest
  have hrest_loop : ∀ (bs : List Unit) (t' : S2Tape), t'.bak = bs →
      EvalsToInTime (stage2FinTM2 spec).step
        ⟨some (.util (.resetBaseC_restore ret)), none, t'.toStk⟩
        (some ⟨some (.util (.resetBaseC_addH ⟨spec.nH, by omega⟩ ret)), none,
          ({ t' with baseH := List.replicate bs.length () ++ t'.baseH, bak := [] }).toStk⟩)
        (bs.length + 1) := by
    intro bs
    induction bs with
    | nil =>
        intro t' hbk
        have hstep : (stage2FinTM2 spec).step ⟨some (.util (.resetBaseC_restore ret)), none, t'.toStk⟩ =
            some ⟨some (.util (.resetBaseC_addH ⟨spec.nH, by omega⟩ ret)), none, ({ t' with bak := [] }).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hbk,
            List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false,
            s2_upd_bak]; rfl
        simp only [List.length_nil, List.replicate_zero, List.nil_append]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons u bs ih =>
        intro t' hbk
        have hstep : (stage2FinTM2 spec).step ⟨some (.util (.resetBaseC_restore ret)), none, t'.toStk⟩ =
            some ⟨some (.util (.resetBaseC_restore ret)), none,
              ({ t' with baseH := () :: t'.baseH, bak := bs }).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hbk,
            List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
            s2_upd_bak, s2_upd_baseH]; rfl
        have hrest := ih { t' with baseH := () :: t'.baseH, bak := bs } rfl
        have hrep : List.replicate bs.length () ++ () :: t'.baseH = List.replicate (u :: bs).length () ++ t'.baseH := by
          simp [List.replicate_succ', List.append_assoc]
        dsimp only at hrest; rw [hrep] at hrest
        exact evalsToInTime_step hstep hrest
  have haddH : ∀ (k : ℕ) (hk : k ≤ spec.nH) (t' : S2Tape),
      EvalsToInTime (stage2FinTM2 spec).step
        ⟨some (.util (.resetBaseC_addH ⟨k, by omega⟩ ret)), none, t'.toStk⟩
        (some ⟨some (s2CopyHRetTarget ret), none,
          ({ t' with baseC := List.replicate k () ++ t'.baseC }).toStk⟩)
        (k + 1) := by
    intro k
    induction k with
    | zero =>
        intro _ t'
        have h0 : ¬(0 < (0 : ℕ)) := by omega
        have hstep : (stage2FinTM2 spec).step ⟨some (.util (.resetBaseC_addH ⟨0, by omega⟩ ret)), none, t'.toStk⟩ =
            some ⟨some (s2CopyHRetTarget ret), none, t'.toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, dif_neg h0, TM2.stepAux]; rfl
        simp only [List.replicate_zero, List.nil_append]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ k ih =>
        intro hk t'
        have hpos : 0 < k + 1 := by omega
        have hstep : (stage2FinTM2 spec).step ⟨some (.util (.resetBaseC_addH ⟨k + 1, by omega⟩ ret)), none, t'.toStk⟩ =
            some ⟨some (.util (.resetBaseC_addH ⟨k, by omega⟩ ret)), none, ({ t' with baseC := () :: t'.baseC }).toStk⟩ := by
          have hsub : (⟨k + 1 - 1, by omega⟩ : Fin (spec.nH + 1)) = ⟨k, by omega⟩ := by
            ext; dsimp only; omega
          simp only [FinTM2.step, TM2.step, stage2Prog, dif_pos hpos, TM2.stepAux, S2Tape.toStk,
            s2_upd_baseC, hsub]; rfl
        have hrest := ih (by omega) { t' with baseC := () :: t'.baseC }
        have hrep : List.replicate k () ++ () :: t'.baseC = List.replicate (k + 1) () ++ t'.baseC := by
          simp [List.replicate_succ', List.append_assoc]
        dsimp only at hrest; rw [hrep] at hrest
        exact evalsToInTime_step hstep hrest
  have h1 := hclr t.baseC t rfl
  have h2 := hcopy t.baseH { t with baseC := [] } rfl
  have hbak_nil : List.replicate t.baseH.length () ++ t.bak = List.replicate t.baseH.length () := by
    rw [hbak, List.append_nil]
  dsimp only at h2
  rw [hbak_nil, List.append_nil] at h2
  have h3 := hrest_loop (List.replicate t.baseH.length ())
    { t with baseH := [], bak := List.replicate t.baseH.length (), baseC := List.replicate t.baseH.length () } rfl
  have h4 := haddH spec.nH le_rfl
    { t with baseH := List.replicate (List.replicate t.baseH.length ()).length () ++ [],
             bak := [], baseC := List.replicate t.baseH.length () }
  have htot := evalsToInTime_trans h1 (evalsToInTime_trans h2 (evalsToInTime_trans h3 h4))
  have ht_eq : ({ t with baseH := List.replicate (List.replicate t.baseH.length ()).length () ++ [],
                         bak := [],
                         baseC := List.replicate spec.nH () ++ List.replicate t.baseH.length () } : S2Tape) =
      { t with baseC := List.replicate (t.baseH.length + spec.nH) () } := by
    cases t with
    | mk _ _ _ _ _ _ _ _ _ baseH _ bak _ _ =>
        dsimp only at hbak ⊢; subst hbak
        simp only [List.length_replicate, List.append_nil, ← List.replicate_add]
        congr 1
        · exact (list_unit_eq_replicate baseH).symm
        · congr 1; omega
  dsimp only at htot; rw [ht_eq] at htot
  exact evalsToInTime_mono htot (by simp; omega)

private def s2_addSBaseH_evals {M : FinTM2} (spec : TableauSpec M)
    (t : S2Tape) (hbak : t.bak = []) :
    EvalsToInTime (stage2FinTM2 spec).step
      ⟨some (.util .addSBaseH_copy), none, t.toStk⟩
      (some ⟨some (.phase .stepsLoop), none,
        ({ t with baseH := List.replicate t.sStk.length () ++ t.baseH }).toStk⟩)
      (2 * t.sStk.length + 2) := by
  have hcopy : ∀ (ss : List Unit) (t' : S2Tape), t'.sStk = ss →
      EvalsToInTime (stage2FinTM2 spec).step
        ⟨some (.util .addSBaseH_copy), none, t'.toStk⟩
        (some ⟨some (.util .addSBaseH_restore), none,
          ({ t' with sStk := [], bak := List.replicate ss.length () ++ t'.bak,
                     baseH := List.replicate ss.length () ++ t'.baseH }).toStk⟩)
        (ss.length + 1) := by
    intro ss
    induction ss with
    | nil =>
        intro t' hs
        have hstep : (stage2FinTM2 spec).step ⟨some (.util .addSBaseH_copy), none, t'.toStk⟩ =
            some ⟨some (.util .addSBaseH_restore), none, ({ t' with sStk := [] }).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hs,
            List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false,
            s2_upd_sStk]; rfl
        simp only [List.length_nil, List.replicate_zero, List.nil_append]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons u ss ih =>
        intro t' hs
        have hstep : (stage2FinTM2 spec).step ⟨some (.util .addSBaseH_copy), none, t'.toStk⟩ =
            some ⟨some (.util .addSBaseH_copy), none,
              ({ t' with sStk := ss, bak := () :: t'.bak, baseH := () :: t'.baseH }).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hs,
            List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
            s2_upd_sStk, s2_upd_bak, s2_upd_baseH]; rfl
        have hrest := ih { t' with sStk := ss, bak := () :: t'.bak, baseH := () :: t'.baseH } rfl
        have hrep1 : List.replicate ss.length () ++ () :: t'.bak = List.replicate (u :: ss).length () ++ t'.bak := by
          simp [List.replicate_succ', List.append_assoc]
        have hrep2 : List.replicate ss.length () ++ () :: t'.baseH = List.replicate (u :: ss).length () ++ t'.baseH := by
          simp [List.replicate_succ', List.append_assoc]
        dsimp only at hrest; rw [hrep1, hrep2] at hrest
        exact evalsToInTime_step hstep hrest
  have hrest_loop : ∀ (bs : List Unit) (t' : S2Tape), t'.bak = bs →
      EvalsToInTime (stage2FinTM2 spec).step
        ⟨some (.util .addSBaseH_restore), none, t'.toStk⟩
        (some ⟨some (.phase .stepsLoop), none,
          ({ t' with sStk := List.replicate bs.length () ++ t'.sStk, bak := [] }).toStk⟩)
        (bs.length + 1) := by
    intro bs
    induction bs with
    | nil =>
        intro t' hbk
        have hstep : (stage2FinTM2 spec).step ⟨some (.util .addSBaseH_restore), none, t'.toStk⟩ =
            some ⟨some (.phase .stepsLoop), none, ({ t' with bak := [] }).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hbk,
            List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false,
            s2_upd_bak]; rfl
        simp only [List.length_nil, List.replicate_zero, List.nil_append]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons u bs ih =>
        intro t' hbk
        have hstep : (stage2FinTM2 spec).step ⟨some (.util .addSBaseH_restore), none, t'.toStk⟩ =
            some ⟨some (.util .addSBaseH_restore), none,
              ({ t' with sStk := () :: t'.sStk, bak := bs }).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hbk,
            List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
            s2_upd_bak, s2_upd_sStk]; rfl
        have hrest := ih { t' with sStk := () :: t'.sStk, bak := bs } rfl
        have hrep : List.replicate bs.length () ++ () :: t'.sStk = List.replicate (u :: bs).length () ++ t'.sStk := by
          simp [List.replicate_succ', List.append_assoc]
        dsimp only at hrest; rw [hrep] at hrest
        exact evalsToInTime_step hstep hrest
  have h1 := hcopy t.sStk t rfl
  rw [hbak, List.append_nil] at h1
  have h2 := hrest_loop (List.replicate t.sStk.length ())
    { t with sStk := [], bak := List.replicate t.sStk.length (),
             baseH := List.replicate t.sStk.length () ++ t.baseH } rfl
  have htot := evalsToInTime_trans h1 h2
  have ht_eq : ({ t with sStk := List.replicate (List.replicate t.sStk.length ()).length () ++ [],
                         bak := [],
                         baseH := List.replicate t.sStk.length () ++ t.baseH } : S2Tape) =
      { t with baseH := List.replicate t.sStk.length () ++ t.baseH } := by
    cases t with
    | mk _ _ _ _ _ _ _ sStk _ _ _ bak _ _ =>
        dsimp only at hbak ⊢; subst hbak; simp only [List.length_replicate, List.append_nil]
        congr 1; exact (list_unit_eq_replicate sStk).symm
  dsimp only at htot; rw [ht_eq] at htot
  exact evalsToInTime_mono htot (by simp; omega)

private def s2_unpack_evals {M : FinTM2} (spec : TableauSpec M)
    (x : List Bool) (m T cap S : ℕ) :
    EvalsToInTime (stage2FinTM2 spec).step
      ⟨some (.phase .unpX), none, ({ inp := encParams5 (x, m, T, cap, S) } : S2Tape).toStk⟩
      (some ⟨some (.phase .monoStart), none,
        ({ xStk := x, mStk := List.replicate m (), tStk := List.replicate T (),
           capStk := List.replicate cap (), sStk := List.replicate S () } : S2Tape).toStk⟩)
      (2 * x.length + m + T + cap + S + 6) := by
  have hunpX : ∀ (xs : List Bool) (tail : List (Option Bool)) (xb : List Bool),
      EvalsToInTime (stage2FinTM2 spec).step
        ⟨some (.phase .unpX), none, ({ inp := xs.map some ++ none :: tail, xBak := xb } : S2Tape).toStk⟩
        (some ⟨some (.phase .revX), none, ({ inp := tail, xBak := xs.reverseAux xb } : S2Tape).toStk⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro tail xb
        have hstep : (stage2FinTM2 spec).step
            ⟨some (.phase .unpX), none, ({ inp := none :: tail, xBak := xb } : S2Tape).toStk⟩ =
            some ⟨some (.phase .revX), none, ({ inp := tail, xBak := xb } : S2Tape).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk,
            List.head?_cons, List.tail_cons, cond_false, s2_upd_inp]; rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro tail xb
        have hstep : (stage2FinTM2 spec).step
            ⟨some (.phase .unpX), none, ({ inp := some b :: (xs.map some ++ none :: tail), xBak := xb } : S2Tape).toStk⟩ =
            some ⟨some (.phase .unpX), none, ({ inp := xs.map some ++ none :: tail, xBak := b :: xb } : S2Tape).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk,
            List.head?_cons, List.tail_cons, cond_true, Option.join_some, Option.getD_some,
            s2_upd_inp, s2_upd_xBak]; rfl
        exact evalsToInTime_step hstep (ih tail (b :: xb))
  have hrevX : ∀ (xb xs : List Bool) (tail : List (Option Bool)),
      EvalsToInTime (stage2FinTM2 spec).step
        ⟨some (.phase .revX), none, ({ inp := tail, xStk := xs, xBak := xb } : S2Tape).toStk⟩
        (some ⟨some (.phase .unpM), none, ({ inp := tail, xStk := xb.reverseAux xs } : S2Tape).toStk⟩)
        (xb.length + 1) := by
    intro xb
    induction xb with
    | nil =>
        intro xs tail
        have hstep : (stage2FinTM2 spec).step
            ⟨some (.phase .revX), none, ({ inp := tail, xStk := xs, xBak := [] } : S2Tape).toStk⟩ =
            some ⟨some (.phase .unpM), none, ({ inp := tail, xStk := xs } : S2Tape).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk,
            List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false,
            s2_upd_xBak]; rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b xb ih =>
        intro xs tail
        have hstep : (stage2FinTM2 spec).step
            ⟨some (.phase .revX), none, ({ inp := tail, xStk := xs, xBak := b :: xb } : S2Tape).toStk⟩ =
            some ⟨some (.phase .revX), none, ({ inp := tail, xStk := b :: xs, xBak := xb } : S2Tape).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk,
            List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
            Option.join_some, Option.getD_some, s2_upd_xBak, s2_upd_xStk]; rfl
        exact evalsToInTime_step hstep (ih (b :: xs) tail)
  have hunpM : ∀ (k : ℕ) (tail : List (Option Bool)) (acc : List Unit),
      EvalsToInTime (stage2FinTM2 spec).step
        ⟨some (.phase .unpM), none, ({ inp := List.replicate k (some true) ++ none :: tail, xStk := x, mStk := acc } : S2Tape).toStk⟩
        (some ⟨some (.phase .unpT), none, ({ inp := tail, xStk := x, mStk := List.replicate k () ++ acc } : S2Tape).toStk⟩)
        (k + 1) := by
    intro k
    induction k with
    | zero =>
        intro tail acc
        have hstep : (stage2FinTM2 spec).step
            ⟨some (.phase .unpM), none, ({ inp := none :: tail, xStk := x, mStk := acc } : S2Tape).toStk⟩ =
            some ⟨some (.phase .unpT), none, ({ inp := tail, xStk := x, mStk := acc } : S2Tape).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk,
            List.head?_cons, List.tail_cons, cond_false, s2_upd_inp]; rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ k ih =>
        intro tail acc
        have hstep : (stage2FinTM2 spec).step
            ⟨some (.phase .unpM), none, ({ inp := some true :: (List.replicate k (some true) ++ none :: tail), xStk := x, mStk := acc } : S2Tape).toStk⟩ =
            some ⟨some (.phase .unpM), none, ({ inp := List.replicate k (some true) ++ none :: tail, xStk := x, mStk := () :: acc } : S2Tape).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk,
            List.head?_cons, List.tail_cons, cond_true, s2_upd_inp, s2_upd_mStk]; rfl
        have hrest := ih tail (() :: acc)
        have hrep : List.replicate k () ++ () :: acc = List.replicate (k + 1) () ++ acc := by
          simp [List.replicate_succ', List.append_assoc]
        rw [hrep] at hrest
        exact evalsToInTime_step hstep hrest
  have hunpT : ∀ (k : ℕ) (tail : List (Option Bool)) (acc : List Unit),
      EvalsToInTime (stage2FinTM2 spec).step
        ⟨some (.phase .unpT), none, ({ inp := List.replicate k (some true) ++ none :: tail, xStk := x, mStk := List.replicate m (), tStk := acc } : S2Tape).toStk⟩
        (some ⟨some (.phase .unpCap), none, ({ inp := tail, xStk := x, mStk := List.replicate m (), tStk := List.replicate k () ++ acc } : S2Tape).toStk⟩)
        (k + 1) := by
    intro k
    induction k with
    | zero =>
        intro tail acc
        have hstep : (stage2FinTM2 spec).step
            ⟨some (.phase .unpT), none, ({ inp := none :: tail, xStk := x, mStk := List.replicate m (), tStk := acc } : S2Tape).toStk⟩ =
            some ⟨some (.phase .unpCap), none, ({ inp := tail, xStk := x, mStk := List.replicate m (), tStk := acc } : S2Tape).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk,
            List.head?_cons, List.tail_cons, cond_false, s2_upd_inp]; rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ k ih =>
        intro tail acc
        have hstep : (stage2FinTM2 spec).step
            ⟨some (.phase .unpT), none, ({ inp := some true :: (List.replicate k (some true) ++ none :: tail), xStk := x, mStk := List.replicate m (), tStk := acc } : S2Tape).toStk⟩ =
            some ⟨some (.phase .unpT), none, ({ inp := List.replicate k (some true) ++ none :: tail, xStk := x, mStk := List.replicate m (), tStk := () :: acc } : S2Tape).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk,
            List.head?_cons, List.tail_cons, cond_true, s2_upd_inp, s2_upd_tStk]; rfl
        have hrest := ih tail (() :: acc)
        have hrep : List.replicate k () ++ () :: acc = List.replicate (k + 1) () ++ acc := by
          simp [List.replicate_succ', List.append_assoc]
        rw [hrep] at hrest
        exact evalsToInTime_step hstep hrest
  have hunpCap : ∀ (k : ℕ) (tail : List (Option Bool)) (acc : List Unit),
      EvalsToInTime (stage2FinTM2 spec).step
        ⟨some (.phase .unpCap), none, ({ inp := List.replicate k (some true) ++ none :: tail, xStk := x, mStk := List.replicate m (), tStk := List.replicate T (), capStk := acc } : S2Tape).toStk⟩
        (some ⟨some (.phase .unpS), none, ({ inp := tail, xStk := x, mStk := List.replicate m (), tStk := List.replicate T (), capStk := List.replicate k () ++ acc } : S2Tape).toStk⟩)
        (k + 1) := by
    intro k
    induction k with
    | zero =>
        intro tail acc
        have hstep : (stage2FinTM2 spec).step
            ⟨some (.phase .unpCap), none, ({ inp := none :: tail, xStk := x, mStk := List.replicate m (), tStk := List.replicate T (), capStk := acc } : S2Tape).toStk⟩ =
            some ⟨some (.phase .unpS), none, ({ inp := tail, xStk := x, mStk := List.replicate m (), tStk := List.replicate T (), capStk := acc } : S2Tape).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk,
            List.head?_cons, List.tail_cons, cond_false, s2_upd_inp]; rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ k ih =>
        intro tail acc
        have hstep : (stage2FinTM2 spec).step
            ⟨some (.phase .unpCap), none, ({ inp := some true :: (List.replicate k (some true) ++ none :: tail), xStk := x, mStk := List.replicate m (), tStk := List.replicate T (), capStk := acc } : S2Tape).toStk⟩ =
            some ⟨some (.phase .unpCap), none, ({ inp := List.replicate k (some true) ++ none :: tail, xStk := x, mStk := List.replicate m (), tStk := List.replicate T (), capStk := () :: acc } : S2Tape).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk,
            List.head?_cons, List.tail_cons, cond_true, s2_upd_inp, s2_upd_capStk]; rfl
        have hrest := ih tail (() :: acc)
        have hrep : List.replicate k () ++ () :: acc = List.replicate (k + 1) () ++ acc := by
          simp [List.replicate_succ', List.append_assoc]
        rw [hrep] at hrest
        exact evalsToInTime_step hstep hrest
  have hunpS : ∀ (k : ℕ) (acc : List Unit),
      EvalsToInTime (stage2FinTM2 spec).step
        ⟨some (.phase .unpS), none, ({ inp := List.replicate k (some true), xStk := x, mStk := List.replicate m (), tStk := List.replicate T (), capStk := List.replicate cap (), sStk := acc } : S2Tape).toStk⟩
        (some ⟨some (.phase .monoStart), none, ({ xStk := x, mStk := List.replicate m (), tStk := List.replicate T (), capStk := List.replicate cap (), sStk := List.replicate k () ++ acc } : S2Tape).toStk⟩)
        (k + 1) := by
    intro k
    induction k with
    | zero =>
        intro acc
        have hstep : (stage2FinTM2 spec).step
            ⟨some (.phase .unpS), none, ({ inp := [], xStk := x, mStk := List.replicate m (), tStk := List.replicate T (), capStk := List.replicate cap (), sStk := acc } : S2Tape).toStk⟩ =
            some ⟨some (.phase .monoStart), none, ({ xStk := x, mStk := List.replicate m (), tStk := List.replicate T (), capStk := List.replicate cap (), sStk := acc } : S2Tape).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk,
            List.head?_nil, List.tail_nil, cond_false, s2_upd_inp]; rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ k ih =>
        intro acc
        have hstep : (stage2FinTM2 spec).step
            ⟨some (.phase .unpS), none, ({ inp := some true :: List.replicate k (some true), xStk := x, mStk := List.replicate m (), tStk := List.replicate T (), capStk := List.replicate cap (), sStk := acc } : S2Tape).toStk⟩ =
            some ⟨some (.phase .unpS), none, ({ inp := List.replicate k (some true), xStk := x, mStk := List.replicate m (), tStk := List.replicate T (), capStk := List.replicate cap (), sStk := () :: acc } : S2Tape).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk,
            List.head?_cons, List.tail_cons, cond_true, s2_upd_inp, s2_upd_sStk]; rfl
        have hrest := ih (() :: acc)
        have hrep : List.replicate k () ++ () :: acc = List.replicate (k + 1) () ++ acc := by
          simp [List.replicate_succ', List.append_assoc]
        rw [hrep] at hrest
        exact evalsToInTime_step hstep hrest
  let tailX := List.replicate m (some true) ++ none :: (List.replicate T (some true) ++ none :: (List.replicate cap (some true) ++ none :: List.replicate S (some true)))
  have henc : encParams5 (x, m, T, cap, S) = x.map some ++ none :: tailX := by
    simp [encParams5, encWithUnary, tailX]
  rw [henc]
  have h1 := hunpX x tailX []
  have h2 := hrevX (x.reverseAux []) [] tailX
  have hrev_x : (x.reverseAux []).reverseAux [] = x := by simp [List.reverseAux_eq]
  rw [hrev_x] at h2
  have h3 := hunpM m (List.replicate T (some true) ++ none :: (List.replicate cap (some true) ++ none :: List.replicate S (some true))) []
  simp only [List.append_nil] at h3
  have h4 := hunpT T (List.replicate cap (some true) ++ none :: List.replicate S (some true)) []
  simp only [List.append_nil] at h4
  have h5 := hunpCap cap (List.replicate S (some true)) []
  simp only [List.append_nil] at h5
  have h6 := hunpS S []
  simp only [List.append_nil] at h6
  have htot := evalsToInTime_trans h1
    (evalsToInTime_trans h2
      (evalsToInTime_trans h3
        (evalsToInTime_trans h4 (evalsToInTime_trans h5 h6))))
  refine evalsToInTime_mono htot ?_
  simp only [List.reverseAux_eq, List.append_nil, List.length_reverse]
  omega

private def s2_phaseMonoAndInitHead_evals {M : FinTM2} (spec : TableauSpec M)
    (m : ℕ) (t : S2Tape) (hm : t.mStk.length = m) (hcb : t.cBak = []) (hw : t.wIdx = [])
    (hbH : t.baseH = []) (hbC : t.baseC = []) (hbak : t.bak = []) (B : ℕ)
    (hB : 2 * m + t.sStk.length ≤ B) :
    EvalsToInTime (stage2FinTM2 spec).step
      ⟨some (.phase .monoStart), none, t.toStk⟩
      (some ⟨some (.util (.resetBaseC_clear .toInitOther)), none,
        ({ t with baseH := List.replicate (2 * m) (),
                  outRev := (encodeCNF3 (emitMono spec t.sStk.length (m - 1) 0 ++
                              evalTmplList ⟨0, 2 * m, 0, t.sStk.length⟩ (spec.tmList .initHead))).reverse ++
                            t.outRev }).toStk⟩)
      ((m + 1) * (s2EmitListCost spec B + 4) + 2 * m + 4) := by
  have hloop : ∀ (k : ℕ) (t' : S2Tape), t'.mStk.length = k → t'.baseH = [] → t'.baseC = [] → t'.bak = [] →
      t'.wIdx.length + 2 * k + t'.sStk.length ≤ B →
      EvalsToInTime (stage2FinTM2 spec).step
        ⟨some (.phase .monoLoop), none, t'.toStk⟩
        (some ⟨some (.phase .monoRestore), none,
          ({ t' with mStk := [], cBak := List.replicate k () ++ t'.cBak,
                     wIdx := List.replicate (2 * k) () ++ t'.wIdx,
                     outRev := (encodeCNF3 (emitMono spec t'.sStk.length k t'.wIdx.length)).reverse ++ t'.outRev }).toStk⟩)
        (k * (s2EmitListCost spec B + 2) + 1) := by
    intro k
    induction k with
    | zero =>
        intro t' hk _ _ _ _
        have hnil : t'.mStk = [] := List.eq_nil_of_length_eq_zero hk
        have hstep : (stage2FinTM2 spec).step ⟨some (.phase .monoLoop), none, t'.toStk⟩ =
            some ⟨some (.phase .monoRestore), none, ({ t' with mStk := [] }).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hnil,
            List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false,
            s2_upd_mStk]; rfl
        simp only [emitMono, encodeCNF3_nil, List.reverse_nil, List.nil_append, List.replicate_zero,
          Nat.mul_zero, Nat.zero_mul, Nat.zero_add]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ k ih =>
        intro t' hk hbH' hbC' hbak' hB'
        cases hms : t'.mStk with
        | nil => simp [hms] at hk
        | cons u ms =>
            have hms_len : ms.length = k := by simp [hms] at hk; exact hk
            have hstep1 : (stage2FinTM2 spec).step ⟨some (.phase .monoLoop), none, t'.toStk⟩ =
                some ⟨some (.emit (.clause .mono ⟨0, by omega⟩ .monoNext)), none,
                  ({ t' with mStk := ms, cBak := () :: t'.cBak }).toStk⟩ := by
              simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hms,
                List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
                s2_upd_mStk, s2_upd_cBak]; rfl
            have hem := s2_emitClauseList_evals spec .mono .monoNext
              { t' with mStk := ms, cBak := () :: t'.cBak } hbak' B (by simp [hbH', hbC']; omega)
            have hregs : ({ t' with mStk := ms, cBak := () :: t'.cBak } : S2Tape).regs =
                ⟨t'.wIdx.length, 0, 0, t'.sStk.length⟩ := by simp [S2Tape.regs, hbH', hbC']
            rw [hregs] at hem
            set out1 := (encodeCNF3 (evalTmplList ⟨t'.wIdx.length, 0, 0, t'.sStk.length⟩ (spec.tmList .mono))).reverse ++ t'.outRev
            have hbump : (stage2FinTM2 spec).step
                ⟨some (.phase .monoBump), none, ({ t' with mStk := ms, cBak := () :: t'.cBak, outRev := out1 }).toStk⟩ =
                some ⟨some (.phase .monoLoop), none,
                  ({ t' with mStk := ms, cBak := () :: t'.cBak, wIdx := () :: () :: t'.wIdx, outRev := out1 }).toStk⟩ := by
              simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, s2_upd_wIdx]; rfl
            have hrest := ih { t' with mStk := ms, cBak := () :: t'.cBak, wIdx := () :: () :: t'.wIdx, outRev := out1 }
              hms_len hbH' hbC' hbak' (by simp; omega)
            have htot := evalsToInTime_step hstep1 (evalsToInTime_trans hem (evalsToInTime_step hbump hrest))
            have hrep1 : List.replicate k () ++ () :: t'.cBak = List.replicate (k + 1) () ++ t'.cBak := by
              simp [List.replicate_succ', List.append_assoc]
            have hrep2 : List.replicate (2 * k) () ++ () :: () :: t'.wIdx =
                List.replicate (2 * (k + 1)) () ++ t'.wIdx := by
              rw [show 2 * (k + 1) = 2 * k + 2 by omega, List.replicate_add]
              simp [List.append_assoc]
            have hout_eq : (encodeCNF3 (emitMono spec t'.sStk.length k (t'.wIdx.length + 2))).reverse ++ out1 =
                (encodeCNF3 (emitMono spec t'.sStk.length (k + 1) t'.wIdx.length)).reverse ++ t'.outRev := by
              simp only [out1, emitMono, encodeCNF3_append, List.reverse_append, List.append_assoc]
            dsimp only at htot
            simp only [List.length_cons] at htot
            rw [hrep1, hrep2, hout_eq] at htot
            refine evalsToInTime_mono htot ?_
            rw [Nat.succ_mul]; omega
  have hrestore : ∀ (bs : List Unit) (t' : S2Tape), t'.cBak = bs →
      EvalsToInTime (stage2FinTM2 spec).step
        ⟨some (.phase .monoRestore), none, t'.toStk⟩
        (some ⟨some (.phase .clearW1), none,
          ({ t' with mStk := List.replicate bs.length () ++ t'.mStk,
                     cBak := [],
                     baseH := List.replicate (2 * bs.length) () ++ t'.baseH }).toStk⟩)
        (bs.length + 1) := by
    intro bs
    induction bs with
    | nil =>
        intro t' hbk
        have hstep : (stage2FinTM2 spec).step ⟨some (.phase .monoRestore), none, t'.toStk⟩ =
            some ⟨some (.phase .clearW1), none, ({ t' with cBak := [] }).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hbk,
            List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false,
            s2_upd_cBak]; rfl
        simp only [List.length_nil, Nat.mul_zero, List.replicate_zero, List.nil_append]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons u bs ih =>
        intro t' hbk
        have hstep : (stage2FinTM2 spec).step ⟨some (.phase .monoRestore), none, t'.toStk⟩ =
            some ⟨some (.phase .monoRestore), none,
              ({ t' with mStk := () :: t'.mStk, cBak := bs, baseH := () :: () :: t'.baseH }).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hbk,
            List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
            s2_upd_cBak, s2_upd_mStk, s2_upd_baseH]; rfl
        have hrest := ih { t' with mStk := () :: t'.mStk, cBak := bs, baseH := () :: () :: t'.baseH } rfl
        have hrep1 : List.replicate bs.length () ++ () :: t'.mStk = List.replicate (u :: bs).length () ++ t'.mStk := by
          simp [List.replicate_succ', List.append_assoc]
        have hrep2 : List.replicate (2 * bs.length) () ++ () :: () :: t'.baseH =
            List.replicate (2 * (u :: bs).length) () ++ t'.baseH := by
          simp only [List.length_cons, show 2 * (bs.length + 1) = 2 * bs.length + 2 by omega,
            List.replicate_add]
          simp [List.append_assoc]
        dsimp only at hrest; rw [hrep1, hrep2] at hrest
        exact evalsToInTime_step hstep hrest
  have hclearW : ∀ (ws : List Unit) (t' : S2Tape), t'.wIdx = ws →
      EvalsToInTime (stage2FinTM2 spec).step
        ⟨some (.phase .clearW1), none, t'.toStk⟩
        (some ⟨some (.emit (.clause .initHead ⟨0, by omega⟩ .afterInitHead)), none,
          ({ t' with wIdx := [] }).toStk⟩)
        (ws.length + 1) := by
    intro ws
    induction ws with
    | nil =>
        intro t' hw'
        have hstep : (stage2FinTM2 spec).step ⟨some (.phase .clearW1), none, t'.toStk⟩ =
            some ⟨some (.emit (.clause .initHead ⟨0, by omega⟩ .afterInitHead)), none,
              ({ t' with wIdx := [] }).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hw',
            List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false,
            s2_upd_wIdx]; rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons u ws ih =>
        intro t' hw'
        have hstep : (stage2FinTM2 spec).step ⟨some (.phase .clearW1), none, t'.toStk⟩ =
            some ⟨some (.phase .clearW1), none, ({ t' with wIdx := ws }).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hw',
            List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
            s2_upd_wIdx]; rfl
        exact evalsToInTime_step hstep (ih { t' with wIdx := ws } rfl)
  -- Dispatch on m = 0 vs m = m' + 1
  cases hms : t.mStk with
  | nil =>
      have hm0 : m = 0 := by simp [hms] at hm; omega
      subst hm0
      have h1 : (stage2FinTM2 spec).step ⟨some (.phase .monoStart), none, t.toStk⟩ =
          some ⟨some (.phase .monoRestore), none, ({ t with mStk := [] }).toStk⟩ := by
        simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hms,
          List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false,
          s2_upd_mStk]; rfl
      have h2 := hrestore [] { t with mStk := [] } hcb
      have h3 := hclearW [] { t with mStk := [], cBak := [], baseH := List.replicate 0 () ++ t.baseH } hw
      have h4 := s2_emitClauseList_evals spec .initHead .afterInitHead
        { t with mStk := [], cBak := [], wIdx := [], baseH := List.replicate 0 () ++ t.baseH } hbak B
        (by simp [hbH, hbC]; omega)
      have htot := evalsToInTime_step h1 (evalsToInTime_trans h2 (evalsToInTime_trans h3 h4))
      have ht_eq : ({ t with mStk := [], cBak := [], wIdx := [], baseH := List.replicate 0 () ++ t.baseH,
                             outRev := (encodeCNF3 (evalTmplList
                               ({ t with mStk := [], cBak := [], wIdx := [], baseH := List.replicate 0 () ++ t.baseH } : S2Tape).regs
                               (spec.tmList .initHead))).reverse ++ t.outRev } : S2Tape) =
          { t with baseH := List.replicate 0 (),
                   outRev := (encodeCNF3 (emitMono spec t.sStk.length 0 0 ++
                               evalTmplList ⟨0, 0, 0, t.sStk.length⟩ (spec.tmList .initHead))).reverse ++
                             t.outRev } := by
        cases t with
        | mk _ _ _ mStk _ _ cBak _ wIdx baseH baseC _ _ _ =>
            dsimp only at hms hcb hw hbH hbC ⊢
            subst hms hcb hw hbH hbC
            simp [S2Tape.regs, emitMono]
      dsimp only [s2EmitRetTarget] at htot; rw [ht_eq, hms] at htot
      simp only [Nat.mul_zero, Nat.zero_sub]
      exact evalsToInTime_mono htot (by simp; omega)
  | cons u ms =>
      have hms_len : ms.length = m - 1 := by simp [hms] at hm; omega
      have h1 : (stage2FinTM2 spec).step ⟨some (.phase .monoStart), none, t.toStk⟩ =
          some ⟨some (.phase .monoLoop), none, ({ t with mStk := ms, cBak := [()] }).toStk⟩ := by
        simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hms, hcb,
          List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
          s2_upd_mStk, s2_upd_cBak]; rfl
      have h2 := hloop (m - 1) { t with mStk := ms, cBak := [()] } hms_len hbH hbC hbak
        (by simp [hw]; omega)
      dsimp only at h2
      have h2_c : List.replicate (m - 1) () ++ [()] = List.replicate m () := by
        have hm_eq : m = (m - 1) + 1 := by simp [hms] at hm; omega
        conv_rhs => rw [hm_eq, List.replicate_succ']
      have hw_nil : List.replicate (2 * (m - 1)) () ++ t.wIdx = List.replicate (2 * (m - 1)) () := by
        rw [hw, List.append_nil]
      have hw_len : t.wIdx.length = 0 := by simp [hw]
      rw [h2_c, hw_nil, hw_len] at h2
      have h3 := hrestore (List.replicate m ())
        { t with mStk := [], cBak := List.replicate m (), wIdx := List.replicate (2 * (m - 1)) (),
                 outRev := (encodeCNF3 (emitMono spec t.sStk.length (m - 1) 0)).reverse ++ t.outRev } rfl
      have h4 := hclearW (List.replicate (2 * (m - 1)) ())
        { t with mStk := List.replicate (List.replicate m ()).length () ++ [],
                 cBak := [], wIdx := List.replicate (2 * (m - 1)) (),
                 baseH := List.replicate (2 * (List.replicate m ()).length) () ++ t.baseH,
                 outRev := (encodeCNF3 (emitMono spec t.sStk.length (m - 1) 0)).reverse ++ t.outRev } rfl
      have h5 := s2_emitClauseList_evals spec .initHead .afterInitHead
        { t with mStk := List.replicate (List.replicate m ()).length () ++ [],
                 cBak := [], wIdx := [],
                 baseH := List.replicate (2 * (List.replicate m ()).length) () ++ t.baseH,
                 outRev := (encodeCNF3 (emitMono spec t.sStk.length (m - 1) 0)).reverse ++ t.outRev } hbak B
        (by simp [hbH, hbC]; omega)
      have htot := evalsToInTime_step h1
        (evalsToInTime_trans h2 (evalsToInTime_trans h3 (evalsToInTime_trans h4 h5)))
      have ht_eq : ({ t with mStk := List.replicate (List.replicate m ()).length () ++ [],
                             cBak := [], wIdx := [],
                             baseH := List.replicate (2 * (List.replicate m ()).length) () ++ t.baseH,
                             outRev := (encodeCNF3 (evalTmplList
                               ({ t with mStk := List.replicate (List.replicate m ()).length () ++ [],
                                         cBak := [], wIdx := [],
                                         baseH := List.replicate (2 * (List.replicate m ()).length) () ++ t.baseH,
                                         outRev := (encodeCNF3 (emitMono spec t.sStk.length (m - 1) 0)).reverse ++ t.outRev } : S2Tape).regs
                               (spec.tmList .initHead))).reverse ++
                               ((encodeCNF3 (emitMono spec t.sStk.length (m - 1) 0)).reverse ++ t.outRev) } : S2Tape) =
          { t with baseH := List.replicate (2 * m) (),
                   outRev := (encodeCNF3 (emitMono spec t.sStk.length (m - 1) 0 ++
                               evalTmplList ⟨0, 2 * m, 0, t.sStk.length⟩ (spec.tmList .initHead))).reverse ++
                             t.outRev } := by
        cases t with
        | mk _ _ _ mStk _ _ cBak _ wIdx baseH baseC _ _ _ =>
            dsimp only at hm hcb hw hbH hbC ⊢
            subst hcb hw hbH hbC
            simp only [S2Tape.regs, List.length_replicate, List.append_nil, List.length_nil,
              encodeCNF3_append, List.reverse_append, List.append_assoc]
            congr 1
            rw [← hm]; exact (list_unit_eq_replicate mStk).symm
      dsimp only [s2EmitRetTarget] at htot; rw [ht_eq, hms] at htot
      refine evalsToInTime_mono htot ?_
      simp only [List.length_replicate]
      have hm_pos : 1 ≤ m := by simp [hms] at hm; omega
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hsub : m' + 1 - 1 = m' := Nat.add_sub_cancel m' 1
      rw [hsub]
      have h1' : (m' + 1 + 1) * (s2EmitListCost spec B + 4) =
          m' * (s2EmitListCost spec B + 2) + 2 * m' + 2 * s2EmitListCost spec B + 8 := by ring
      omega

private def s2_phaseInitOther_evals {M : FinTM2} (spec : TableauSpec M)
    (cap : ℕ) (t : S2Tape) (hcap : t.capStk.length = cap) (hcb : t.cBak = []) (hw : t.wIdx = []) (hbak : t.bak = [])
    (B : ℕ) (hB : t.baseH.length + t.baseC.length + cap * spec.nC + t.sStk.length ≤ B) :
    EvalsToInTime (stage2FinTM2 spec).step
      ⟨some (.phase .initOtherLoop), none, t.toStk⟩
      (some ⟨some (.util (.resetBaseC_clear .toInitX)), none,
        ({ t with baseC := List.replicate (cap * spec.nC) () ++ t.baseC,
                  outRev := (encodeCNF3 (emitRepeatC spec t.sStk.length t.baseH.length .initOther cap t.baseC.length)).reverse ++
                            t.outRev }).toStk⟩)
      (cap * (s2EmitListCost spec B + spec.nC + 3) + 2) := by
  have hloop : ∀ (k : ℕ) (t' : S2Tape), t'.capStk.length = k → t'.wIdx = [] → t'.bak = [] →
      t'.baseH.length + t'.baseC.length + k * spec.nC + t'.sStk.length ≤ B →
      EvalsToInTime (stage2FinTM2 spec).step
        ⟨some (.phase .initOtherLoop), none, t'.toStk⟩
        (some ⟨some (.phase .initOtherRestore), none,
          ({ t' with capStk := [], cBak := List.replicate k () ++ t'.cBak,
                     baseC := List.replicate (k * spec.nC) () ++ t'.baseC,
                     outRev := (encodeCNF3 (emitRepeatC spec t'.sStk.length t'.baseH.length .initOther k t'.baseC.length)).reverse ++
                               t'.outRev }).toStk⟩)
        (k * (s2EmitListCost spec B + spec.nC + 2) + 1) := by
    intro k
    induction k with
    | zero =>
        intro t' hk _ _ _
        have hnil : t'.capStk = [] := List.eq_nil_of_length_eq_zero hk
        have hstep : (stage2FinTM2 spec).step ⟨some (.phase .initOtherLoop), none, t'.toStk⟩ =
            some ⟨some (.phase .initOtherRestore), none, ({ t' with capStk := [] }).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hnil,
            List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false,
            s2_upd_capStk]; rfl
        simp only [emitRepeatC, encodeCNF3_nil, List.reverse_nil, List.nil_append, List.replicate_zero,
          Nat.zero_mul, Nat.zero_add]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ k ih =>
        intro t' hk hw' hbak' hB'
        cases hcs : t'.capStk with
        | nil => simp [hcs] at hk
        | cons u cs =>
            have hcs_len : cs.length = k := by simp [hcs] at hk; exact hk
            have h1 : (stage2FinTM2 spec).step ⟨some (.phase .initOtherLoop), none, t'.toStk⟩ =
                some ⟨some (.emit (.clause .initOther ⟨0, by omega⟩ .initOtherBump)), none,
                  ({ t' with capStk := cs, cBak := () :: t'.cBak }).toStk⟩ := by
              simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hcs,
                List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
                s2_upd_capStk, s2_upd_cBak]; rfl
            have h2 := s2_emitClauseList_evals spec .initOther .initOtherBump
              { t' with capStk := cs, cBak := () :: t'.cBak } hbak' B (by simp [hw']; omega)
            have hregs : ({ t' with capStk := cs, cBak := () :: t'.cBak } : S2Tape).regs =
                ⟨0, t'.baseH.length, t'.baseC.length, t'.sStk.length⟩ := by simp [S2Tape.regs, hw']
            rw [hregs] at h2
            set out1 := (encodeCNF3 (evalTmplList ⟨0, t'.baseH.length, t'.baseC.length, t'.sStk.length⟩ (spec.tmList .initOther))).reverse ++ t'.outRev
            have h3 := s2_addC_evals spec .toInitOtherLoop spec.nC le_rfl
              { t' with capStk := cs, cBak := () :: t'.cBak, outRev := out1 }
            have h4 := ih { t' with capStk := cs, cBak := () :: t'.cBak,
                                    baseC := List.replicate spec.nC () ++ t'.baseC, outRev := out1 }
              hcs_len hw' hbak' (by simp only [List.length_append, List.length_replicate, Nat.succ_mul] at hB' ⊢; omega)
            have htot := evalsToInTime_step h1 (evalsToInTime_trans h2 (evalsToInTime_trans h3 h4))
            have hrep1 : List.replicate k () ++ () :: t'.cBak = List.replicate (k + 1) () ++ t'.cBak := by
              simp [List.replicate_succ', List.append_assoc]
            have hrep2 : List.replicate (k * spec.nC) () ++ (List.replicate spec.nC () ++ t'.baseC) =
                List.replicate ((k + 1) * spec.nC) () ++ t'.baseC := by
              rw [← List.append_assoc, ← List.replicate_add]; congr 2; rw [Nat.succ_mul]
            have hout_eq : (encodeCNF3 (emitRepeatC spec t'.sStk.length t'.baseH.length .initOther k
                (spec.nC + t'.baseC.length))).reverse ++ out1 =
                (encodeCNF3 (emitRepeatC spec t'.sStk.length t'.baseH.length .initOther (k + 1)
                t'.baseC.length)).reverse ++ t'.outRev := by
              rw [show spec.nC + t'.baseC.length = t'.baseC.length + spec.nC by omega]
              simp only [out1, emitRepeatC, encodeCNF3_append, List.reverse_append, List.append_assoc]
            dsimp only at htot
            simp only [List.length_append, List.length_replicate] at htot
            rw [hrep1, hrep2, hout_eq] at htot
            refine evalsToInTime_mono htot ?_
            rw [Nat.succ_mul]; omega
  have hrest : ∀ (bs : List Unit) (t' : S2Tape), t'.cBak = bs →
      EvalsToInTime (stage2FinTM2 spec).step
        ⟨some (.phase .initOtherRestore), none, t'.toStk⟩
        (some ⟨some (.util (.resetBaseC_clear .toInitX)), none,
          ({ t' with capStk := List.replicate bs.length () ++ t'.capStk, cBak := [] }).toStk⟩)
        (bs.length + 1) := by
    intro bs
    induction bs with
    | nil =>
        intro t' hbk
        have hstep : (stage2FinTM2 spec).step ⟨some (.phase .initOtherRestore), none, t'.toStk⟩ =
            some ⟨some (.util (.resetBaseC_clear .toInitX)), none, ({ t' with cBak := [] }).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hbk,
            List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false,
            s2_upd_cBak]; rfl
        simp only [List.length_nil, List.replicate_zero, List.nil_append]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons u bs ih =>
        intro t' hbk
        have hstep : (stage2FinTM2 spec).step ⟨some (.phase .initOtherRestore), none, t'.toStk⟩ =
            some ⟨some (.phase .initOtherRestore), none,
              ({ t' with capStk := () :: t'.capStk, cBak := bs }).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hbk,
            List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
            s2_upd_cBak, s2_upd_capStk]; rfl
        have hr := ih { t' with capStk := () :: t'.capStk, cBak := bs } rfl
        have hrep : List.replicate bs.length () ++ () :: t'.capStk = List.replicate (u :: bs).length () ++ t'.capStk := by
          simp [List.replicate_succ', List.append_assoc]
        dsimp only at hr; rw [hrep] at hr
        exact evalsToInTime_step hstep hr
  have h1 := hloop cap t hcap hw hbak hB
  rw [hcb, List.append_nil] at h1
  have h2 := hrest (List.replicate cap ())
    { t with capStk := [], cBak := List.replicate cap (),
             baseC := List.replicate (cap * spec.nC) () ++ t.baseC,
             outRev := (encodeCNF3 (emitRepeatC spec t.sStk.length t.baseH.length .initOther cap t.baseC.length)).reverse ++
                       t.outRev } rfl
  have htot := evalsToInTime_trans h1 h2
  have ht_eq : ({ t with capStk := List.replicate (List.replicate cap ()).length () ++ [],
                         cBak := [],
                         baseC := List.replicate (cap * spec.nC) () ++ t.baseC,
                         outRev := (encodeCNF3 (emitRepeatC spec t.sStk.length t.baseH.length .initOther cap t.baseC.length)).reverse ++
                                   t.outRev } : S2Tape) =
      { t with baseC := List.replicate (cap * spec.nC) () ++ t.baseC,
               outRev := (encodeCNF3 (emitRepeatC spec t.sStk.length t.baseH.length .initOther cap t.baseC.length)).reverse ++
                         t.outRev } := by
    cases t with
    | mk _ _ _ _ _ capStk cBak _ _ _ _ _ _ _ =>
        dsimp only at hcap hcb ⊢; subst hcb
        simp only [List.length_replicate, List.append_nil]
        congr 1; rw [← hcap]; exact (list_unit_eq_replicate capStk).symm
  dsimp only at htot; rw [ht_eq] at htot
  refine evalsToInTime_mono htot ?_
  simp only [List.length_replicate]
  nlinarith

private def s2_phaseInitXAndDelim_evals {M : FinTM2} (spec : TableauSpec M)
    (xs : List Bool) (t : S2Tape) (hx : t.xStk = xs) (hw : t.wIdx = []) (hbak : t.bak = [])
    (B : ℕ) (hB : t.baseH.length + t.baseC.length + (6 * xs.length + 1) * spec.nC + t.sStk.length ≤ B) :
    EvalsToInTime (stage2FinTM2 spec).step
      ⟨some (.phase .initXLoop), none, t.toStk⟩
      (some ⟨some (.phase .initWLoop), none,
        ({ t with xStk := [],
                  baseC := List.replicate ((6 * xs.length + 1) * spec.nC) () ++ t.baseC,
                  outRev := (encodeCNF3 (emitInitX spec t.sStk.length t.baseH.length t.baseC.length xs ++
                              evalTmplList ⟨0, t.baseH.length, t.baseC.length + 6 * xs.length * spec.nC, t.sStk.length⟩
                                (spec.tmList (.initBit false)))).reverse ++ t.outRev }).toStk⟩)
      (xs.length * (6 * (s2EmitListCost spec B + spec.nC + 1) + 1) + (s2EmitListCost spec B + spec.nC + 2)) := by
  induction xs generalizing t with
  | nil =>
      have h1 : (stage2FinTM2 spec).step ⟨some (.phase .initXLoop), none, t.toStk⟩ =
          some ⟨some (.emit (.clause (.initBit false) ⟨0, by omega⟩ .afterDelim)), none, ({ t with xStk := [] }).toStk⟩ := by
        simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hx,
          List.head?_nil, List.tail_nil, Option.map_none, cond_false, s2_upd_xStk]; rfl
      have h2 := s2_emitClauseList_evals spec (.initBit false) .afterDelim { t with xStk := [] } hbak B
        (by simp [hw]; omega)
      have hregs : ({ t with xStk := [] } : S2Tape).regs = ⟨0, t.baseH.length, t.baseC.length, t.sStk.length⟩ := by
        simp [S2Tape.regs, hw]
      rw [hregs] at h2
      have h3 := s2_addC_evals spec .toInitWLoop spec.nC le_rfl
        { t with xStk := [],
                 outRev := (encodeCNF3 (evalTmplList ⟨0, t.baseH.length, t.baseC.length, t.sStk.length⟩
                             (spec.tmList (.initBit false)))).reverse ++ t.outRev }
      have htot := evalsToInTime_step h1 (evalsToInTime_trans h2 h3)
      dsimp only [s2AddCRetTarget] at htot
      simp only [List.length_nil, Nat.mul_zero, Nat.zero_mul, Nat.zero_add, Nat.one_mul, emitInitX,
        List.nil_append, Nat.add_zero]
      exact evalsToInTime_mono htot (by omega)
  | cons b xs ih =>
      have h1 : (stage2FinTM2 spec).step ⟨some (.phase .initXLoop), none, t.toStk⟩ =
          some ⟨some (.emit (.clause (.initBit true) ⟨0, by omega⟩ (.initX b ⟨0, by omega⟩))), none,
            ({ t with xStk := xs }).toStk⟩ := by
        cases b <;>
          (simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hx,
            List.head?_cons, List.tail_cons, Option.map_some, cond_true, cond_false, s2_upd_xStk]; rfl)
      have hstepBit : ∀ (bit : Bool) (st : Fin 6) (k : ℕ) (t' : S2Tape),
          t'.wIdx = [] → t'.bak = [] → t'.baseH.length = t.baseH.length → t'.sStk.length = t.sStk.length →
          t'.baseC.length = t.baseC.length + k * spec.nC → k ≤ 5 →
          EvalsToInTime (stage2FinTM2 spec).step
            ⟨some (.emit (.clause (.initBit bit) ⟨0, by omega⟩ (.initX b st))), none, t'.toStk⟩
            (some ⟨some (s2AddCRetTarget (.toInitXStage b st)), none,
              ({ t' with baseC := List.replicate spec.nC () ++ t'.baseC,
                         outRev := (encodeCNF3 (evalTmplList ⟨0, t.baseH.length, t.baseC.length + k * spec.nC, t.sStk.length⟩
                                     (spec.tmList (.initBit bit)))).reverse ++ t'.outRev }).toStk⟩)
            (s2EmitListCost spec B + spec.nC + 1) := by
        intro bit st k t' hw' hbak' hbH' hs' hlen hk
        have he := s2_emitClauseList_evals spec (.initBit bit) (.initX b st) t' hbak' B (by
          simp only [List.length_cons] at hB
          rw [hw', List.length_nil, hbH', hs', hlen]
          have : k * spec.nC ≤ 5 * spec.nC := Nat.mul_le_mul_right _ hk
          nlinarith)
        have hregs : t'.regs = ⟨0, t.baseH.length, t.baseC.length + k * spec.nC, t.sStk.length⟩ := by
          simp [S2Tape.regs, hw', hbH', hlen, hs']
        rw [hregs] at he
        dsimp only [s2EmitRetTarget] at he
        have ha := s2_addC_evals spec (.toInitXStage b st) spec.nC le_rfl
          { t' with outRev := (encodeCNF3 (evalTmplList ⟨0, t.baseH.length, t.baseC.length + k * spec.nC, t.sStk.length⟩
                                (spec.tmList (.initBit bit)))).reverse ++ t'.outRev }
        exact evalsToInTime_mono (evalsToInTime_trans he ha) (by omega)
      set t0 : S2Tape := { t with xStk := xs }
      have hs0 := hstepBit true ⟨0, by omega⟩ 0 t0 hw hbak rfl rfl (by simp [t0]) (by omega)
      set t1 : S2Tape := { t0 with baseC := List.replicate spec.nC () ++ t0.baseC,
                                   outRev := (encodeCNF3 (evalTmplList ⟨0, t.baseH.length, t.baseC.length + 0 * spec.nC, t.sStk.length⟩
                                               (spec.tmList (.initBit true)))).reverse ++ t0.outRev }
      have hs1 := hstepBit true ⟨1, by omega⟩ 1 t1 hw hbak rfl rfl (by simp [t1, t0]; omega) (by omega)
      set t2 : S2Tape := { t1 with baseC := List.replicate spec.nC () ++ t1.baseC,
                                   outRev := (encodeCNF3 (evalTmplList ⟨0, t.baseH.length, t.baseC.length + 1 * spec.nC, t.sStk.length⟩
                                               (spec.tmList (.initBit true)))).reverse ++ t1.outRev }
      have hs2 := hstepBit true ⟨2, by omega⟩ 2 t2 hw hbak rfl rfl (by simp [t2, t1, t0]; omega) (by omega)
      set t3 : S2Tape := { t2 with baseC := List.replicate spec.nC () ++ t2.baseC,
                                   outRev := (encodeCNF3 (evalTmplList ⟨0, t.baseH.length, t.baseC.length + 2 * spec.nC, t.sStk.length⟩
                                               (spec.tmList (.initBit true)))).reverse ++ t2.outRev }
      have hs3 := hstepBit b ⟨3, by omega⟩ 3 t3 hw hbak rfl rfl (by simp [t3, t2, t1, t0]; omega) (by omega)
      set t4 : S2Tape := { t3 with baseC := List.replicate spec.nC () ++ t3.baseC,
                                   outRev := (encodeCNF3 (evalTmplList ⟨0, t.baseH.length, t.baseC.length + 3 * spec.nC, t.sStk.length⟩
                                               (spec.tmList (.initBit b)))).reverse ++ t3.outRev }
      have hs4 := hstepBit true ⟨4, by omega⟩ 4 t4 hw hbak rfl rfl (by simp [t4, t3, t2, t1, t0]; omega) (by omega)
      set t5 : S2Tape := { t4 with baseC := List.replicate spec.nC () ++ t4.baseC,
                                   outRev := (encodeCNF3 (evalTmplList ⟨0, t.baseH.length, t.baseC.length + 4 * spec.nC, t.sStk.length⟩
                                               (spec.tmList (.initBit true)))).reverse ++ t4.outRev }
      have hs5 := hstepBit false ⟨5, by omega⟩ 5 t5 hw hbak rfl rfl (by simp [t5, t4, t3, t2, t1, t0]; omega) (by omega)
      set t6 : S2Tape := { t5 with baseC := List.replicate spec.nC () ++ t5.baseC,
                                   outRev := (encodeCNF3 (evalTmplList ⟨0, t.baseH.length, t.baseC.length + 5 * spec.nC, t.sStk.length⟩
                                               (spec.tmList (.initBit false)))).reverse ++ t5.outRev }
      have ht6_baseC : t6.baseC = List.replicate (6 * spec.nC) () ++ t.baseC := by
        simp only [t6, t5, t4, t3, t2, t1, t0]
        rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
            ← List.replicate_add, ← List.replicate_add, ← List.replicate_add, ← List.replicate_add, ← List.replicate_add]
        congr 2; omega
      have ht6_out : t6.outRev =
          (encodeCNF3 (emitInitXBit spec t.sStk.length t.baseH.length t.baseC.length b)).reverse ++ t.outRev := by
        simp only [t6, t5, t4, t3, t2, t1, t0, emitInitXBit, Nat.zero_mul, Nat.add_zero, Nat.one_mul,
          encodeCNF3_append, List.reverse_append, List.append_assoc]
      have hih := ih t6 rfl hw hbak (by
        rw [ht6_baseC]
        simp only [t6, t5, t4, t3, t2, t1, t0, List.length_append, List.length_replicate, List.length_cons] at hB ⊢
        nlinarith)
      have htot := evalsToInTime_step h1
        (evalsToInTime_trans hs0 (evalsToInTime_trans hs1 (evalsToInTime_trans hs2
          (evalsToInTime_trans hs3 (evalsToInTime_trans hs4 (evalsToInTime_trans hs5 hih))))))
      have hfin_eq : ({ t6 with xStk := [],
                                baseC := List.replicate ((6 * xs.length + 1) * spec.nC) () ++ t6.baseC,
                                outRev := (encodeCNF3 (emitInitX spec t6.sStk.length t6.baseH.length t6.baseC.length xs ++
                                            evalTmplList ⟨0, t6.baseH.length, t6.baseC.length + 6 * xs.length * spec.nC, t6.sStk.length⟩
                                              (spec.tmList (.initBit false)))).reverse ++ t6.outRev } : S2Tape) =
          { t with xStk := [],
                   baseC := List.replicate ((6 * (b :: xs).length + 1) * spec.nC) () ++ t.baseC,
                   outRev := (encodeCNF3 (emitInitX spec t.sStk.length t.baseH.length t.baseC.length (b :: xs) ++
                               evalTmplList ⟨0, t.baseH.length, t.baseC.length + 6 * (b :: xs).length * spec.nC, t.sStk.length⟩
                                 (spec.tmList (.initBit false)))).reverse ++ t.outRev } := by
        have hlen6 : t6.baseC.length = t.baseC.length + 6 * spec.nC := by
          rw [ht6_baseC, List.length_append, List.length_replicate]; omega
        have hbaseH6 : t6.baseH = t.baseH := rfl
        have hsStk6 : t6.sStk = t.sStk := rfl
        have hrep : List.replicate ((6 * xs.length + 1) * spec.nC) () ++ t6.baseC =
            List.replicate ((6 * (b :: xs).length + 1) * spec.nC) () ++ t.baseC := by
          rw [ht6_baseC, ← List.append_assoc, ← List.replicate_add]
          congr 2; simp only [List.length_cons]; ring
        have hidx : t6.baseC.length + 6 * xs.length * spec.nC =
            t.baseC.length + 6 * (b :: xs).length * spec.nC := by
          rw [hlen6]; simp only [List.length_cons]; ring
        have hout_fin : (encodeCNF3 (emitInitX spec t6.sStk.length t6.baseH.length t6.baseC.length xs ++
            evalTmplList ⟨0, t6.baseH.length, t6.baseC.length + 6 * xs.length * spec.nC, t6.sStk.length⟩
              (spec.tmList (.initBit false)))).reverse ++ t6.outRev =
            (encodeCNF3 (emitInitX spec t.sStk.length t.baseH.length t.baseC.length (b :: xs) ++
              evalTmplList ⟨0, t.baseH.length, t.baseC.length + 6 * (b :: xs).length * spec.nC, t.sStk.length⟩
                (spec.tmList (.initBit false)))).reverse ++ t.outRev := by
          rw [ht6_out, hidx, hlen6, hbaseH6, hsStk6]
          simp only [emitInitX, encodeCNF3_append, List.reverse_append, List.append_assoc]
        cases t with
        | mk inp out xStk xBak mStk tStk capStk cBak sStk wIdx baseH baseC bak outRev =>
            dsimp only [t6, t5, t4, t3, t2, t1, t0] at hrep hout_fin ⊢
            rw [hrep, hout_fin]
      dsimp only at htot; rw [hfin_eq] at htot
      refine evalsToInTime_mono htot ?_
      simp only [List.length_cons]
      nlinarith

private def s2_phaseInitW_evals {M : FinTM2} (spec : TableauSpec M)
    (m : ℕ) (t : S2Tape) (hm : t.mStk.length = m) (hw : t.wIdx = []) (hbak : t.bak = [])
    (B : ℕ) (hB : t.baseH.length + t.baseC.length + 2 * m + 3 * m * spec.nC + t.sStk.length ≤ B) :
    EvalsToInTime (stage2FinTM2 spec).step
      ⟨some (.phase .initWLoop), none, t.toStk⟩
      (some ⟨some (.phase .initBlankFirst), none,
        ({ t with mStk := [], wIdx := [],
                  baseC := List.replicate (3 * m * spec.nC) () ++ t.baseC,
                  outRev := (encodeCNF3 (emitInitW spec t.sStk.length t.baseH.length m 0 t.baseC.length)).reverse ++
                            t.outRev }).toStk⟩)
      (m * (3 * (s2EmitListCost spec B + spec.nC + 1) + 4) + 2) := by
  have hloop : ∀ (k : ℕ) (t' : S2Tape), t'.mStk.length = k → t'.bak = [] →
      t'.wIdx.length + 2 * k + t'.baseH.length + t'.baseC.length + 3 * k * spec.nC + t'.sStk.length ≤ B →
      EvalsToInTime (stage2FinTM2 spec).step
        ⟨some (.phase .initWLoop), none, t'.toStk⟩
        (some ⟨some (.phase .clearW2), none,
          ({ t' with mStk := [],
                     wIdx := List.replicate (2 * k) () ++ t'.wIdx,
                     baseC := List.replicate (3 * k * spec.nC) () ++ t'.baseC,
                     outRev := (encodeCNF3 (emitInitW spec t'.sStk.length t'.baseH.length k t'.wIdx.length t'.baseC.length)).reverse ++
                               t'.outRev }).toStk⟩)
        (k * (3 * (s2EmitListCost spec B + spec.nC + 1) + 2) + 1) := by
    intro k
    induction k with
    | zero =>
        intro t' hk _ _
        have hnil : t'.mStk = [] := List.eq_nil_of_length_eq_zero hk
        have hstep : (stage2FinTM2 spec).step ⟨some (.phase .initWLoop), none, t'.toStk⟩ =
            some ⟨some (.phase .clearW2), none, ({ t' with mStk := [] }).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hnil,
            List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false,
            s2_upd_mStk]; rfl
        simp only [emitInitW, encodeCNF3_nil, List.reverse_nil, List.nil_append, Nat.mul_zero,
          Nat.zero_mul, List.replicate_zero, Nat.zero_add]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ k ih =>
        intro t' hk hbak' hB'
        cases hms : t'.mStk with
        | nil => simp [hms] at hk
        | cons u ms =>
            have hms_len : ms.length = k := by simp [hms] at hk; exact hk
            have h1 : (stage2FinTM2 spec).step ⟨some (.phase .initWLoop), none, t'.toStk⟩ =
                some ⟨some (.emit (.clause .initW0 ⟨0, by omega⟩ (.initW ⟨0, by omega⟩))), none,
                  ({ t' with mStk := ms }).toStk⟩ := by
              simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hms,
                List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
                s2_upd_mStk]; rfl
            set t0 : S2Tape := { t' with mStk := ms }
            have he0 := s2_emitClauseList_evals spec .initW0 (.initW ⟨0, by omega⟩) t0 hbak' B (by
              simp only [t0]; omega)
            have hr0 : t0.regs = ⟨t'.wIdx.length, t'.baseH.length, t'.baseC.length, t'.sStk.length⟩ := rfl
            rw [hr0] at he0
            have ha0 := s2_addC_evals spec .toInitW1 spec.nC le_rfl
              { t0 with outRev := (encodeCNF3 (evalTmplList ⟨t'.wIdx.length, t'.baseH.length, t'.baseC.length, t'.sStk.length⟩
                                    (spec.tmList .initW0))).reverse ++ t'.outRev }
            set t1 : S2Tape :=
              { t0 with baseC := List.replicate spec.nC () ++ t'.baseC,
                        outRev := (encodeCNF3 (evalTmplList ⟨t'.wIdx.length, t'.baseH.length, t'.baseC.length, t'.sStk.length⟩
                                    (spec.tmList .initW0))).reverse ++ t'.outRev }
            have he1 := s2_emitClauseList_evals spec .initW1 (.initW ⟨1, by omega⟩) t1 hbak' B (by
              simp only [t1, t0, List.length_append, List.length_replicate]; nlinarith)
            have hr1 : t1.regs = ⟨t'.wIdx.length, t'.baseH.length, t'.baseC.length + spec.nC, t'.sStk.length⟩ := by
              simp only [S2Tape.regs, t1, t0, List.length_append, List.length_replicate]; congr 1; omega
            rw [hr1] at he1
            have ha1 := s2_addC_evals spec .toInitW2 spec.nC le_rfl
              { t1 with outRev := (encodeCNF3 (evalTmplList ⟨t'.wIdx.length, t'.baseH.length, t'.baseC.length + spec.nC, t'.sStk.length⟩
                                    (spec.tmList .initW1))).reverse ++ t1.outRev }
            set t2 : S2Tape :=
              { t1 with baseC := List.replicate spec.nC () ++ t1.baseC,
                        outRev := (encodeCNF3 (evalTmplList ⟨t'.wIdx.length, t'.baseH.length, t'.baseC.length + spec.nC, t'.sStk.length⟩
                                    (spec.tmList .initW1))).reverse ++ t1.outRev }
            have he2 := s2_emitClauseList_evals spec .initW2 (.initW ⟨2, by omega⟩) t2 hbak' B (by
              simp only [t2, t1, t0, List.length_append, List.length_replicate]; nlinarith)
            have hr2 : t2.regs = ⟨t'.wIdx.length, t'.baseH.length, t'.baseC.length + 2 * spec.nC, t'.sStk.length⟩ := by
              simp only [S2Tape.regs, t2, t1, t0, List.length_append, List.length_replicate]; congr 1; omega
            rw [hr2] at he2
            have ha2 := s2_addC_evals spec .toInitWIncW spec.nC le_rfl
              { t2 with outRev := (encodeCNF3 (evalTmplList ⟨t'.wIdx.length, t'.baseH.length, t'.baseC.length + 2 * spec.nC, t'.sStk.length⟩
                                    (spec.tmList .initW2))).reverse ++ t2.outRev }
            set t3 : S2Tape :=
              { t2 with baseC := List.replicate spec.nC () ++ t2.baseC,
                        outRev := (encodeCNF3 (evalTmplList ⟨t'.wIdx.length, t'.baseH.length, t'.baseC.length + 2 * spec.nC, t'.sStk.length⟩
                                    (spec.tmList .initW2))).reverse ++ t2.outRev }
            have hinc : (stage2FinTM2 spec).step ⟨some (.phase .initWIncW), none, t3.toStk⟩ =
                some ⟨some (.phase .initWLoop), none, ({ t3 with wIdx := () :: () :: t3.wIdx }).toStk⟩ := by
              simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, s2_upd_wIdx]; rfl
            set t4 : S2Tape := { t3 with wIdx := () :: () :: t3.wIdx }
            have ht4_baseC : t4.baseC = List.replicate (3 * spec.nC) () ++ t'.baseC := by
              simp only [t4, t3, t2, t1]
              rw [← List.append_assoc, ← List.append_assoc, ← List.replicate_add, ← List.replicate_add]
              congr 2; omega
            have hih := ih t4 hms_len hbak' (by
              rw [ht4_baseC]
              simp only [t4, t3, t2, t1, t0, List.length_cons, List.length_append, List.length_replicate] at hB' ⊢
              nlinarith)
            have htot := evalsToInTime_step h1
              (evalsToInTime_trans he0 (evalsToInTime_trans ha0
                (evalsToInTime_trans he1 (evalsToInTime_trans ha1
                  (evalsToInTime_trans he2 (evalsToInTime_trans ha2 (evalsToInTime_step hinc hih)))))))
            have hrepW : List.replicate (2 * k) () ++ t4.wIdx = List.replicate (2 * (k + 1)) () ++ t'.wIdx := by
              simp only [t4, t3, t2, t1, t0, show 2 * (k + 1) = 2 * k + 2 by omega, List.replicate_add]
              simp [List.append_assoc]
            have hrepC : List.replicate (3 * k * spec.nC) () ++ t4.baseC =
                List.replicate (3 * (k + 1) * spec.nC) () ++ t'.baseC := by
              rw [ht4_baseC, ← List.append_assoc, ← List.replicate_add]
              congr 2; ring
            have hout_eq : (encodeCNF3 (emitInitW spec t4.sStk.length t4.baseH.length k t4.wIdx.length t4.baseC.length)).reverse ++ t4.outRev =
                (encodeCNF3 (emitInitW spec t'.sStk.length t'.baseH.length (k + 1) t'.wIdx.length t'.baseC.length)).reverse ++ t'.outRev := by
              have hwl : t4.wIdx.length = t'.wIdx.length + 2 := by simp [t4, t3, t2, t1, t0]
              have hcl : t4.baseC.length = t'.baseC.length + 3 * spec.nC := by
                rw [ht4_baseC, List.length_append, List.length_replicate]; omega
              have hbh : t4.baseH.length = t'.baseH.length := rfl
              have hsl : t4.sStk.length = t'.sStk.length := rfl
              rw [hwl, hcl, hbh, hsl]
              simp only [t4, t3, t2, t1, emitInitW, encodeCNF3_append, List.reverse_append, List.append_assoc]
            have hfin_eq : ({ t4 with mStk := [],
                                      wIdx := List.replicate (2 * k) () ++ t4.wIdx,
                                      baseC := List.replicate (3 * k * spec.nC) () ++ t4.baseC,
                                      outRev := (encodeCNF3 (emitInitW spec t4.sStk.length t4.baseH.length k t4.wIdx.length t4.baseC.length)).reverse ++
                                                t4.outRev } : S2Tape) =
                { t' with mStk := [],
                          wIdx := List.replicate (2 * (k + 1)) () ++ t'.wIdx,
                          baseC := List.replicate (3 * (k + 1) * spec.nC) () ++ t'.baseC,
                          outRev := (encodeCNF3 (emitInitW spec t'.sStk.length t'.baseH.length (k + 1) t'.wIdx.length t'.baseC.length)).reverse ++
                                    t'.outRev } := by
              cases t' with
              | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
                  dsimp only [t4, t3, t2, t1, t0] at hrepW hrepC hout_eq ⊢
                  rw [hrepW, hrepC, hout_eq]
            dsimp only at htot; rw [hfin_eq] at htot
            refine evalsToInTime_mono htot ?_
            rw [Nat.succ_mul]; nlinarith
  have hclr : ∀ (ws : List Unit) (t' : S2Tape), t'.wIdx = ws →
      EvalsToInTime (stage2FinTM2 spec).step
        ⟨some (.phase .clearW2), none, t'.toStk⟩
        (some ⟨some (.phase .initBlankFirst), none, ({ t' with wIdx := [] }).toStk⟩)
        (ws.length + 1) := by
    intro ws
    induction ws with
    | nil =>
        intro t' hw'
        have hstep : (stage2FinTM2 spec).step ⟨some (.phase .clearW2), none, t'.toStk⟩ =
            some ⟨some (.phase .initBlankFirst), none, ({ t' with wIdx := [] }).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hw',
            List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false,
            s2_upd_wIdx]; rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons u ws ih =>
        intro t' hw'
        have hstep : (stage2FinTM2 spec).step ⟨some (.phase .clearW2), none, t'.toStk⟩ =
            some ⟨some (.phase .clearW2), none, ({ t' with wIdx := ws }).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hw',
            List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
            s2_upd_wIdx]; rfl
        exact evalsToInTime_step hstep (ih { t' with wIdx := ws } rfl)
  have h1 := hloop m t hm hbak (by rw [hw, List.length_nil]; omega)
  rw [hw, List.append_nil, List.length_nil] at h1
  have h2 := hclr (List.replicate (2 * m) ())
    { t with mStk := [], wIdx := List.replicate (2 * m) (),
             baseC := List.replicate (3 * m * spec.nC) () ++ t.baseC,
             outRev := (encodeCNF3 (emitInitW spec t.sStk.length t.baseH.length m 0 t.baseC.length)).reverse ++ t.outRev } rfl
  have htot := evalsToInTime_trans h1 h2
  refine evalsToInTime_mono htot ?_
  simp only [List.length_replicate]
  nlinarith

private def s2_phaseInitBlank_evals {M : FinTM2} (spec : TableauSpec M)
    (T : ℕ) (t : S2Tape) (hT : t.tStk.length = T) (hcb : t.cBak = []) (hw : t.wIdx = []) (hbak : t.bak = [])
    (B : ℕ) (hB : t.baseH.length + t.baseC.length + (T + 1) * spec.nC + t.sStk.length ≤ B) :
    EvalsToInTime (stage2FinTM2 spec).step
      ⟨some (.phase .initBlankFirst), none, t.toStk⟩
      (some ⟨some (.phase .stepsLoop), none,
        ({ t with baseC := [],
                  outRev := (encodeCNF3 (emitRepeatC spec t.sStk.length t.baseH.length .initBlank (T + 1) t.baseC.length)).reverse ++
                            t.outRev }).toStk⟩)
      ((T + 1) * (s2EmitListCost spec B + 2 * spec.nC + 3) + t.baseC.length + 4) := by
  have hloop : ∀ (k : ℕ) (t' : S2Tape), t'.tStk.length = k → t'.wIdx = [] → t'.bak = [] →
      t'.baseH.length + t'.baseC.length + k * spec.nC + t'.sStk.length ≤ B →
      EvalsToInTime (stage2FinTM2 spec).step
        ⟨some (.phase .initBlankLoop), none, t'.toStk⟩
        (some ⟨some (.phase .initBlankRestore), none,
          ({ t' with tStk := [], cBak := List.replicate k () ++ t'.cBak,
                     baseC := List.replicate (k * spec.nC) () ++ t'.baseC,
                     outRev := (encodeCNF3 (emitRepeatC spec t'.sStk.length t'.baseH.length .initBlank k t'.baseC.length)).reverse ++
                               t'.outRev }).toStk⟩)
        (k * (s2EmitListCost spec B + spec.nC + 2) + 1) := by
    intro k
    induction k with
    | zero =>
        intro t' hk _ _ _
        have hnil : t'.tStk = [] := List.eq_nil_of_length_eq_zero hk
        have hstep : (stage2FinTM2 spec).step ⟨some (.phase .initBlankLoop), none, t'.toStk⟩ =
            some ⟨some (.phase .initBlankRestore), none, ({ t' with tStk := [] }).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hnil,
            List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false,
            s2_upd_tStk]; rfl
        simp only [emitRepeatC, encodeCNF3_nil, List.reverse_nil, List.nil_append, Nat.zero_mul,
          List.replicate_zero, Nat.zero_add]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ k ih =>
        intro t' hk hw' hbak' hB'
        cases hts : t'.tStk with
        | nil => simp [hts] at hk
        | cons u ts =>
            have hts_len : ts.length = k := by simp [hts] at hk; exact hk
            have h1 : (stage2FinTM2 spec).step ⟨some (.phase .initBlankLoop), none, t'.toStk⟩ =
                some ⟨some (.emit (.clause .initBlank ⟨0, by omega⟩ .initBlankBump)), none,
                  ({ t' with tStk := ts, cBak := () :: t'.cBak }).toStk⟩ := by
              simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hts,
                List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
                s2_upd_tStk, s2_upd_cBak]; rfl
            have h2 := s2_emitClauseList_evals spec .initBlank .initBlankBump
              { t' with tStk := ts, cBak := () :: t'.cBak } hbak' B (by simp [hw']; omega)
            have hregs : ({ t' with tStk := ts, cBak := () :: t'.cBak } : S2Tape).regs =
                ⟨0, t'.baseH.length, t'.baseC.length, t'.sStk.length⟩ := by simp [S2Tape.regs, hw']
            rw [hregs] at h2
            set out1 := (encodeCNF3 (evalTmplList ⟨0, t'.baseH.length, t'.baseC.length, t'.sStk.length⟩
              (spec.tmList .initBlank))).reverse ++ t'.outRev
            have h3 := s2_addC_evals spec .toInitBlankLoop spec.nC le_rfl
              { t' with tStk := ts, cBak := () :: t'.cBak, outRev := out1 }
            have h4 := ih { t' with tStk := ts, cBak := () :: t'.cBak,
                                    baseC := List.replicate spec.nC () ++ t'.baseC, outRev := out1 }
              hts_len hw' hbak' (by simp only [List.length_append, List.length_replicate, Nat.succ_mul] at hB' ⊢; omega)
            have htot := evalsToInTime_step h1 (evalsToInTime_trans h2 (evalsToInTime_trans h3 h4))
            have hrep1 : List.replicate k () ++ () :: t'.cBak = List.replicate (k + 1) () ++ t'.cBak := by
              simp [List.replicate_succ', List.append_assoc]
            have hrep2 : List.replicate (k * spec.nC) () ++ (List.replicate spec.nC () ++ t'.baseC) =
                List.replicate ((k + 1) * spec.nC) () ++ t'.baseC := by
              rw [← List.append_assoc, ← List.replicate_add]; congr 2; rw [Nat.succ_mul]
            have hout_eq : (encodeCNF3 (emitRepeatC spec t'.sStk.length t'.baseH.length .initBlank k
                (spec.nC + t'.baseC.length))).reverse ++ out1 =
                (encodeCNF3 (emitRepeatC spec t'.sStk.length t'.baseH.length .initBlank (k + 1)
                t'.baseC.length)).reverse ++ t'.outRev := by
              rw [show spec.nC + t'.baseC.length = t'.baseC.length + spec.nC by omega]
              simp only [out1, emitRepeatC, encodeCNF3_append, List.reverse_append, List.append_assoc]
            dsimp only at htot
            simp only [List.length_append, List.length_replicate] at htot
            rw [hrep1, hrep2, hout_eq] at htot
            refine evalsToInTime_mono htot ?_
            rw [Nat.succ_mul]; omega
  have hrest : ∀ (bs : List Unit) (t' : S2Tape), t'.cBak = bs →
      EvalsToInTime (stage2FinTM2 spec).step
        ⟨some (.phase .initBlankRestore), none, t'.toStk⟩
        (some ⟨some (.phase .clearCBeforeSteps), none,
          ({ t' with tStk := List.replicate bs.length () ++ t'.tStk, cBak := [] }).toStk⟩)
        (bs.length + 1) := by
    intro bs
    induction bs with
    | nil =>
        intro t' hbk
        have hstep : (stage2FinTM2 spec).step ⟨some (.phase .initBlankRestore), none, t'.toStk⟩ =
            some ⟨some (.phase .clearCBeforeSteps), none, ({ t' with cBak := [] }).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hbk,
            List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false,
            s2_upd_cBak]; rfl
        simp only [List.length_nil, List.replicate_zero, List.nil_append]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons u bs ih =>
        intro t' hbk
        have hstep : (stage2FinTM2 spec).step ⟨some (.phase .initBlankRestore), none, t'.toStk⟩ =
            some ⟨some (.phase .initBlankRestore), none, ({ t' with tStk := () :: t'.tStk, cBak := bs }).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hbk,
            List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
            s2_upd_cBak, s2_upd_tStk]; rfl
        have hr := ih { t' with tStk := () :: t'.tStk, cBak := bs } rfl
        have hrep : List.replicate bs.length () ++ () :: t'.tStk = List.replicate (u :: bs).length () ++ t'.tStk := by
          simp [List.replicate_succ', List.append_assoc]
        dsimp only at hr; rw [hrep] at hr
        exact evalsToInTime_step hstep hr
  have hclrC : ∀ (cs : List Unit) (t' : S2Tape), t'.baseC = cs →
      EvalsToInTime (stage2FinTM2 spec).step
        ⟨some (.phase .clearCBeforeSteps), none, t'.toStk⟩
        (some ⟨some (.phase .stepsLoop), none, ({ t' with baseC := [] }).toStk⟩)
        (cs.length + 1) := by
    intro cs
    induction cs with
    | nil =>
        intro t' hc
        have hstep : (stage2FinTM2 spec).step ⟨some (.phase .clearCBeforeSteps), none, t'.toStk⟩ =
            some ⟨some (.phase .stepsLoop), none, ({ t' with baseC := [] }).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hc,
            List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false,
            s2_upd_baseC]; rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons u cs ih =>
        intro t' hc
        have hstep : (stage2FinTM2 spec).step ⟨some (.phase .clearCBeforeSteps), none, t'.toStk⟩ =
            some ⟨some (.phase .clearCBeforeSteps), none, ({ t' with baseC := cs }).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hc,
            List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
            s2_upd_baseC]; rfl
        exact evalsToInTime_step hstep (ih { t' with baseC := cs } rfl)
  have h0 : (stage2FinTM2 spec).step ⟨some (.phase .initBlankFirst), none, t.toStk⟩ =
      some ⟨some (.emit (.clause .initBlank ⟨0, by omega⟩ .initBlankBump)), none, t.toStk⟩ := by
    simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux]; rfl
  have he0 := s2_emitClauseList_evals spec .initBlank .initBlankBump t hbak B (by simp [hw]; omega)
  have hr0 : t.regs = ⟨0, t.baseH.length, t.baseC.length, t.sStk.length⟩ := by simp [S2Tape.regs, hw]
  rw [hr0] at he0
  set out0 := (encodeCNF3 (evalTmplList ⟨0, t.baseH.length, t.baseC.length, t.sStk.length⟩ (spec.tmList .initBlank))).reverse ++ t.outRev
  have ha0 := s2_addC_evals spec .toInitBlankLoop spec.nC le_rfl { t with outRev := out0 }
  set t1 : S2Tape := { t with baseC := List.replicate spec.nC () ++ t.baseC, outRev := out0 }
  have h1 := hloop T t1 hT hw hbak (by
    simp only [t1, List.length_append, List.length_replicate, Nat.succ_mul] at hB ⊢; omega)
  dsimp only [t1] at h1
  have hcb_nil : List.replicate T () ++ t.cBak = List.replicate T () := by rw [hcb, List.append_nil]
  rw [hcb_nil] at h1
  have h2 := hrest (List.replicate T ())
    { t with tStk := [], cBak := List.replicate T (),
             baseC := List.replicate (T * spec.nC) () ++ (List.replicate spec.nC () ++ t.baseC),
             outRev := (encodeCNF3 (emitRepeatC spec t.sStk.length t.baseH.length .initBlank T
               (List.replicate spec.nC () ++ t.baseC).length)).reverse ++ out0 } rfl
  have h3 := hclrC (List.replicate (T * spec.nC) () ++ (List.replicate spec.nC () ++ t.baseC))
    { t with tStk := List.replicate (List.replicate T ()).length () ++ [], cBak := [],
             baseC := List.replicate (T * spec.nC) () ++ (List.replicate spec.nC () ++ t.baseC),
             outRev := (encodeCNF3 (emitRepeatC spec t.sStk.length t.baseH.length .initBlank T
               (List.replicate spec.nC () ++ t.baseC).length)).reverse ++ out0 } rfl
  have htot := evalsToInTime_step h0
    (evalsToInTime_trans he0 (evalsToInTime_trans ha0 (evalsToInTime_trans h1 (evalsToInTime_trans h2 h3))))
  have hout_eq : (encodeCNF3 (emitRepeatC spec t.sStk.length t.baseH.length .initBlank T
      (List.replicate spec.nC () ++ t.baseC).length)).reverse ++ out0 =
      (encodeCNF3 (emitRepeatC spec t.sStk.length t.baseH.length .initBlank (T + 1) t.baseC.length)).reverse ++ t.outRev := by
    have hlen : (List.replicate spec.nC () ++ t.baseC).length = t.baseC.length + spec.nC := by
      simp only [List.length_append, List.length_replicate]; omega
    rw [hlen]
    simp only [out0, emitRepeatC, encodeCNF3_append, List.reverse_append, List.append_assoc]
  have ht_eq : ({ t with tStk := List.replicate (List.replicate T ()).length () ++ [], cBak := [], baseC := [],
                         outRev := (encodeCNF3 (emitRepeatC spec t.sStk.length t.baseH.length .initBlank T
                           (List.replicate spec.nC () ++ t.baseC).length)).reverse ++ out0 } : S2Tape) =
      { t with baseC := [],
               outRev := (encodeCNF3 (emitRepeatC spec t.sStk.length t.baseH.length .initBlank (T + 1) t.baseC.length)).reverse ++ t.outRev } := by
    rw [hout_eq]
    cases t with
    | mk _ _ _ _ tStk _ cBak _ _ _ _ _ _ _ =>
        dsimp only at hT hcb ⊢; subst hcb
        simp only [List.length_replicate, List.append_nil]
        congr 1; rw [← hT]; exact (list_unit_eq_replicate tStk).symm
  dsimp only at htot; rw [ht_eq] at htot
  refine evalsToInTime_mono htot ?_
  simp only [List.length_append, List.length_replicate]
  nlinarith

private def s2_phaseStepCells_evals {M : FinTM2} (spec : TableauSpec M)
    (cap : ℕ) (t : S2Tape) (hcap : t.capStk.length = cap) (hcb : t.cBak = []) (hw : t.wIdx = []) (hbak : t.bak = [])
    (B : ℕ) (hB : t.baseH.length + t.baseC.length + cap * spec.nC + t.sStk.length ≤ B) :
    EvalsToInTime (stage2FinTM2 spec).step
      ⟨some (.phase .stepCellsLoop), none, t.toStk⟩
      (some ⟨some (.phase .stepsLoop), none,
        ({ t with baseH := List.replicate t.sStk.length () ++ t.baseH,
                  baseC := [],
                  outRev := (encodeCNF3 (emitStepCells spec t.sStk.length t.baseH.length cap t.baseC.length)).reverse ++
                            t.outRev }).toStk⟩)
      (cap * (s2EmitListCost spec B + 2 * spec.nC + 3) + t.baseC.length + 2 * t.sStk.length + 5) := by
  have hloop : ∀ (k : ℕ) (t' : S2Tape), t'.capStk.length = k → t'.wIdx = [] → t'.bak = [] →
      t'.baseH.length + t'.baseC.length + k * spec.nC + t'.sStk.length ≤ B →
      EvalsToInTime (stage2FinTM2 spec).step
        ⟨some (.phase .stepCellsLoop), none, t'.toStk⟩
        (some ⟨some (.phase .stepCellsRestore), none,
          ({ t' with capStk := [], cBak := List.replicate k () ++ t'.cBak,
                     baseC := List.replicate ((k - 1) * spec.nC) () ++ t'.baseC,
                     outRev := (encodeCNF3 (emitStepCells spec t'.sStk.length t'.baseH.length k t'.baseC.length)).reverse ++
                               t'.outRev }).toStk⟩)
        (k * (s2EmitListCost spec B + spec.nC + 2) + 1) := by
    intro k
    induction k with
    | zero =>
        intro t' hk _ _ _
        have hnil : t'.capStk = [] := List.eq_nil_of_length_eq_zero hk
        have hstep : (stage2FinTM2 spec).step ⟨some (.phase .stepCellsLoop), none, t'.toStk⟩ =
            some ⟨some (.phase .stepCellsRestore), none, ({ t' with capStk := [] }).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hnil,
            List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false,
            s2_upd_capStk]; rfl
        simp only [emitStepCells, encodeCNF3_nil, List.reverse_nil, List.nil_append, Nat.zero_sub,
          Nat.zero_mul, List.replicate_zero, Nat.zero_add]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ k ih =>
        intro t' hk hw' hbak' hB'
        cases hcs : t'.capStk with
        | nil => simp [hcs] at hk
        | cons u cs =>
            cases cs with
            | nil =>
                have hk0 : k = 0 := by simp [hcs] at hk; omega
                subst hk0
                have h1 : (stage2FinTM2 spec).step ⟨some (.phase .stepCellsLoop), none, t'.toStk⟩ =
                    some ⟨some (.emit (.clause .stepCellLast ⟨0, by omega⟩ .stepCellLastDone)), none,
                      ({ t' with capStk := [], cBak := () :: t'.cBak }).toStk⟩ := by
                  simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hcs,
                    List.head?_cons, List.tail_cons, List.head?_nil, Option.map_some, Option.map_none,
                    Option.isSome_some, Option.isSome_none, cond_true, cond_false,
                    s2_upd_capStk, s2_upd_cBak]; rfl
                have h2 := s2_emitClauseList_evals spec .stepCellLast .stepCellLastDone
                  { t' with capStk := [], cBak := () :: t'.cBak } hbak' B (by simp [hw']; omega)
                have hregs : ({ t' with capStk := [], cBak := () :: t'.cBak } : S2Tape).regs =
                    ⟨0, t'.baseH.length, t'.baseC.length, t'.sStk.length⟩ := by simp [S2Tape.regs, hw']
                rw [hregs] at h2
                have htot := evalsToInTime_step h1 h2
                simp only [emitStepCells, Nat.add_sub_cancel, Nat.zero_mul, List.replicate_zero,
                  List.nil_append]
                exact evalsToInTime_mono htot (by omega)
            | cons v cs' =>
                have hcs_len : (v :: cs').length = k := by simp [hcs] at hk; exact hk
                have hk_pos : 1 ≤ k := by simp at hcs_len; omega
                have h1 : (stage2FinTM2 spec).step ⟨some (.phase .stepCellsLoop), none, t'.toStk⟩ =
                    some ⟨some (.emit (.clause .stepCellMid ⟨0, by omega⟩ .stepCellMidDone)), none,
                      ({ t' with capStk := v :: cs', cBak := () :: t'.cBak }).toStk⟩ := by
                  simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hcs,
                    List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
                    s2_upd_capStk, s2_upd_cBak]; rfl
                have h2 := s2_emitClauseList_evals spec .stepCellMid .stepCellMidDone
                  { t' with capStk := v :: cs', cBak := () :: t'.cBak } hbak' B (by simp [hw']; omega)
                have hregs : ({ t' with capStk := v :: cs', cBak := () :: t'.cBak } : S2Tape).regs =
                    ⟨0, t'.baseH.length, t'.baseC.length, t'.sStk.length⟩ := by simp [S2Tape.regs, hw']
                rw [hregs] at h2
                set out1 := (encodeCNF3 (evalTmplList ⟨0, t'.baseH.length, t'.baseC.length, t'.sStk.length⟩
                  (spec.tmList .stepCellMid))).reverse ++ t'.outRev
                have h3 := s2_addC_evals spec .toStepCellsLoop spec.nC le_rfl
                  { t' with capStk := v :: cs', cBak := () :: t'.cBak, outRev := out1 }
                have h4 := ih { t' with capStk := v :: cs', cBak := () :: t'.cBak,
                                        baseC := List.replicate spec.nC () ++ t'.baseC, outRev := out1 }
                  hcs_len hw' hbak' (by simp only [List.length_append, List.length_replicate, Nat.succ_mul] at hB' ⊢; omega)
                have htot := evalsToInTime_step h1 (evalsToInTime_trans h2 (evalsToInTime_trans h3 h4))
                have hrep1 : List.replicate k () ++ () :: t'.cBak = List.replicate (k + 1) () ++ t'.cBak := by
                  simp [List.replicate_succ', List.append_assoc]
                have hrep2 : List.replicate ((k - 1) * spec.nC) () ++ (List.replicate spec.nC () ++ t'.baseC) =
                    List.replicate ((k + 1 - 1) * spec.nC) () ++ t'.baseC := by
                  rw [← List.append_assoc, ← List.replicate_add]
                  congr 2
                  have : k - 1 + 1 = k := by omega
                  rw [show k + 1 - 1 = k by omega, ← this, Nat.succ_mul, Nat.add_sub_cancel]
                have hout_eq : (encodeCNF3 (emitStepCells spec t'.sStk.length t'.baseH.length k
                    (spec.nC + t'.baseC.length))).reverse ++ out1 =
                    (encodeCNF3 (emitStepCells spec t'.sStk.length t'.baseH.length (k + 1) t'.baseC.length)).reverse ++ t'.outRev := by
                  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
                  rw [show spec.nC + t'.baseC.length = t'.baseC.length + spec.nC by omega]
                  simp only [out1, emitStepCells, encodeCNF3_append, List.reverse_append, List.append_assoc]
                dsimp only at htot
                simp only [List.length_append, List.length_replicate] at htot
                rw [hrep1, hrep2, hout_eq] at htot
                refine evalsToInTime_mono htot ?_
                rw [Nat.succ_mul]; omega
  have hrest : ∀ (bs : List Unit) (t' : S2Tape), t'.cBak = bs →
      EvalsToInTime (stage2FinTM2 spec).step
        ⟨some (.phase .stepCellsRestore), none, t'.toStk⟩
        (some ⟨some (.phase .clearCInSteps), none,
          ({ t' with capStk := List.replicate bs.length () ++ t'.capStk, cBak := [] }).toStk⟩)
        (bs.length + 1) := by
    intro bs
    induction bs with
    | nil =>
        intro t' hbk
        have hstep : (stage2FinTM2 spec).step ⟨some (.phase .stepCellsRestore), none, t'.toStk⟩ =
            some ⟨some (.phase .clearCInSteps), none, ({ t' with cBak := [] }).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hbk,
            List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false,
            s2_upd_cBak]; rfl
        simp only [List.length_nil, List.replicate_zero, List.nil_append]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons u bs ih =>
        intro t' hbk
        have hstep : (stage2FinTM2 spec).step ⟨some (.phase .stepCellsRestore), none, t'.toStk⟩ =
            some ⟨some (.phase .stepCellsRestore), none, ({ t' with capStk := () :: t'.capStk, cBak := bs }).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hbk,
            List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
            s2_upd_cBak, s2_upd_capStk]; rfl
        have hr := ih { t' with capStk := () :: t'.capStk, cBak := bs } rfl
        have hrep : List.replicate bs.length () ++ () :: t'.capStk = List.replicate (u :: bs).length () ++ t'.capStk := by
          simp [List.replicate_succ', List.append_assoc]
        dsimp only at hr; rw [hrep] at hr
        exact evalsToInTime_step hstep hr
  have hclrC : ∀ (cs : List Unit) (t' : S2Tape), t'.baseC = cs →
      EvalsToInTime (stage2FinTM2 spec).step
        ⟨some (.phase .clearCInSteps), none, t'.toStk⟩
        (some ⟨some (.util .addSBaseH_copy), none, ({ t' with baseC := [] }).toStk⟩)
        (cs.length + 1) := by
    intro cs
    induction cs with
    | nil =>
        intro t' hc
        have hstep : (stage2FinTM2 spec).step ⟨some (.phase .clearCInSteps), none, t'.toStk⟩ =
            some ⟨some (.util .addSBaseH_copy), none, ({ t' with baseC := [] }).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hc,
            List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false,
            s2_upd_baseC]; rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons u cs ih =>
        intro t' hc
        have hstep : (stage2FinTM2 spec).step ⟨some (.phase .clearCInSteps), none, t'.toStk⟩ =
            some ⟨some (.phase .clearCInSteps), none, ({ t' with baseC := cs }).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hc,
            List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
            s2_upd_baseC]; rfl
        exact evalsToInTime_step hstep (ih { t' with baseC := cs } rfl)
  have h1 := hloop cap t hcap hw hbak hB
  rw [hcb, List.append_nil] at h1
  have h2 := hrest (List.replicate cap ())
    { t with capStk := [], cBak := List.replicate cap (),
             baseC := List.replicate ((cap - 1) * spec.nC) () ++ t.baseC,
             outRev := (encodeCNF3 (emitStepCells spec t.sStk.length t.baseH.length cap t.baseC.length)).reverse ++ t.outRev } rfl
  have h3 := hclrC (List.replicate ((cap - 1) * spec.nC) () ++ t.baseC)
    { t with capStk := List.replicate (List.replicate cap ()).length () ++ [], cBak := [],
             baseC := List.replicate ((cap - 1) * spec.nC) () ++ t.baseC,
             outRev := (encodeCNF3 (emitStepCells spec t.sStk.length t.baseH.length cap t.baseC.length)).reverse ++ t.outRev } rfl
  have h4 := s2_addSBaseH_evals spec
    { t with capStk := List.replicate (List.replicate cap ()).length () ++ [], cBak := [], baseC := [],
             outRev := (encodeCNF3 (emitStepCells spec t.sStk.length t.baseH.length cap t.baseC.length)).reverse ++ t.outRev } hbak
  have htot := evalsToInTime_trans h1 (evalsToInTime_trans h2 (evalsToInTime_trans h3 h4))
  have ht_eq : ({ t with capStk := List.replicate (List.replicate cap ()).length () ++ [], cBak := [],
                         baseH := List.replicate t.sStk.length () ++ t.baseH, baseC := [],
                         outRev := (encodeCNF3 (emitStepCells spec t.sStk.length t.baseH.length cap t.baseC.length)).reverse ++ t.outRev } : S2Tape) =
      { t with baseH := List.replicate t.sStk.length () ++ t.baseH, baseC := [],
               outRev := (encodeCNF3 (emitStepCells spec t.sStk.length t.baseH.length cap t.baseC.length)).reverse ++ t.outRev } := by
    cases t with
    | mk _ _ _ _ _ capStk cBak _ _ _ _ _ _ _ =>
        dsimp only at hcap hcb ⊢; subst hcb
        simp only [List.length_replicate, List.append_nil]
        congr 1; rw [← hcap]; exact (list_unit_eq_replicate capStk).symm
  dsimp only at htot; rw [ht_eq] at htot
  refine evalsToInTime_mono htot ?_
  simp only [List.length_append, List.length_replicate]
  have hsub : (cap - 1) * spec.nC ≤ cap * spec.nC := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  nlinarith

private def s2_phaseStepsAndAccept_evals {M : FinTM2} (spec : TableauSpec M)
    (T cap : ℕ) (t : S2Tape) (hT : t.tStk.length = T) (hcap : t.capStk.length = cap)
    (hcb : t.cBak = []) (hw : t.wIdx = []) (hbC : t.baseC = []) (hbak : t.bak = [])
    (B : ℕ) (hB : 2 * (t.baseH.length + T * t.sStk.length) + spec.nH + cap * spec.nC + t.sStk.length ≤ B) :
    EvalsToInTime (stage2FinTM2 spec).step
      ⟨some (.phase .stepsLoop), none, t.toStk⟩
      (some ⟨some (.phase .clearAll), none,
        ({ t with tStk := [],
                  baseH := List.replicate (T * t.sStk.length) () ++ t.baseH,
                  baseC := [],
                  outRev := (encodeCNF3 (emitSteps spec cap t.sStk.length T t.baseH.length ++
                              evalTmplList ⟨0, t.baseH.length + T * t.sStk.length, 0, t.sStk.length⟩
                                (spec.tmList .accept))).reverse ++ t.outRev }).toStk⟩)
      (T * ((cap + 1) * (s2EmitListCost spec B + 2 * spec.nC + 3) + 3 * B + 10) + s2EmitListCost spec B + 1) := by
  induction T generalizing t with
  | zero =>
      have hnil : t.tStk = [] := List.eq_nil_of_length_eq_zero hT
      have h1 : (stage2FinTM2 spec).step ⟨some (.phase .stepsLoop), none, t.toStk⟩ =
          some ⟨some (.emit (.clause .accept ⟨0, by omega⟩ .afterAccept)), none, ({ t with tStk := [] }).toStk⟩ := by
        simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hnil,
          List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false,
          s2_upd_tStk]; rfl
      have h2 := s2_emitClauseList_evals spec .accept .afterAccept { t with tStk := [] } hbak B (by
        simp [hw, hbC]; omega)
      have hregs : ({ t with tStk := [] } : S2Tape).regs = ⟨0, t.baseH.length, 0, t.sStk.length⟩ := by
        simp [S2Tape.regs, hw, hbC]
      rw [hregs] at h2
      have htot := evalsToInTime_step h1 h2
      simp only [emitSteps, List.nil_append, Nat.zero_mul, Nat.add_zero, List.replicate_zero, Nat.zero_add]
      have ht_eq : ({ t with tStk := [],
                             outRev := (encodeCNF3 (evalTmplList ⟨0, t.baseH.length, 0, t.sStk.length⟩ (spec.tmList .accept))).reverse ++ t.outRev } : S2Tape) =
          { t with tStk := [], baseC := [],
                   outRev := (encodeCNF3 (evalTmplList ⟨0, t.baseH.length, 0, t.sStk.length⟩ (spec.tmList .accept))).reverse ++ t.outRev } := by
        cases t with
        | mk _ _ _ _ _ _ _ _ _ _ _ baseC _ _ =>
            dsimp only at hbC ⊢; subst hbC; rfl
      dsimp only at htot; rw [ht_eq] at htot
      exact evalsToInTime_mono htot (by omega)
  | succ k ih =>
      cases hts : t.tStk with
      | nil => simp [hts] at hT
      | cons u ts =>
          have hts_len : ts.length = k := by simp [hts] at hT; exact hT
          have h1 : (stage2FinTM2 spec).step ⟨some (.phase .stepsLoop), none, t.toStk⟩ =
              some ⟨some (.emit (.clause .stepHead ⟨0, by omega⟩ .stepHeadDone)), none,
                ({ t with tStk := ts }).toStk⟩ := by
            simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hts,
              List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
              s2_upd_tStk]; rfl
          have h2 := s2_emitClauseList_evals spec .stepHead .stepHeadDone { t with tStk := ts } hbak B (by
            simp [hw, hbC]; omega)
          have hregs : ({ t with tStk := ts } : S2Tape).regs = ⟨0, t.baseH.length, 0, t.sStk.length⟩ := by
            simp [S2Tape.regs, hw, hbC]
          rw [hregs] at h2
          set out1 := (encodeCNF3 (evalTmplList ⟨0, t.baseH.length, 0, t.sStk.length⟩ (spec.tmList .stepHead))).reverse ++ t.outRev
          have h3 := s2_resetBaseC_evals spec .toStepCells { t with tStk := ts, outRev := out1 } hbak
          set t2 : S2Tape := { t with tStk := ts, baseC := List.replicate (t.baseH.length + spec.nH) (), outRev := out1 }
          have h4 := s2_phaseStepCells_evals spec cap t2 hcap hcb hw hbak B (by
            simp only [t2, List.length_replicate, Nat.succ_mul] at hB ⊢; omega)
          set t3 : S2Tape :=
            { t2 with baseH := List.replicate t.sStk.length () ++ t.baseH,
                      baseC := [],
                      outRev := (encodeCNF3 (emitStepCells spec t.sStk.length t.baseH.length cap (t.baseH.length + spec.nH))).reverse ++ out1 }
          have h4' : EvalsToInTime (stage2FinTM2 spec).step
              ⟨some (.phase .stepCellsLoop), none, t2.toStk⟩
              (some ⟨some (.phase .stepsLoop), none, t3.toStk⟩)
              (cap * (s2EmitListCost spec B + 2 * spec.nC + 3) + (t.baseH.length + spec.nH) + 2 * t.sStk.length + 5) := by
            simpa [t2, t3] using h4
          have h5 := ih t3 hts_len hcap hcb hw rfl hbak (by
            simp only [t3, t2, List.length_append, List.length_replicate, Nat.succ_mul] at hB ⊢
            omega)
          have htot := evalsToInTime_step h1
            (evalsToInTime_trans h2 (evalsToInTime_trans h3 (evalsToInTime_trans h4' h5)))
          have hrepH : List.replicate (k * t.sStk.length) () ++ (List.replicate t.sStk.length () ++ t.baseH) =
              List.replicate ((k + 1) * t.sStk.length) () ++ t.baseH := by
            rw [← List.append_assoc, ← List.replicate_add]; congr 2; rw [Nat.succ_mul]
          have hlenH : t3.baseH.length = t.baseH.length + t.sStk.length := by
            simp only [t3, List.length_append, List.length_replicate]; omega
          have hidx_fin : t3.baseH.length + k * t.sStk.length = t.baseH.length + (k + 1) * t.sStk.length := by
            rw [hlenH]; ring
          have hout_eq : (encodeCNF3 (emitSteps spec cap t3.sStk.length k t3.baseH.length ++
              evalTmplList ⟨0, t3.baseH.length + k * t3.sStk.length, 0, t3.sStk.length⟩ (spec.tmList .accept))).reverse ++ t3.outRev =
              (encodeCNF3 (emitSteps spec cap t.sStk.length (k + 1) t.baseH.length ++
                evalTmplList ⟨0, t.baseH.length + (k + 1) * t.sStk.length, 0, t.sStk.length⟩ (spec.tmList .accept))).reverse ++ t.outRev := by
            have hs3 : t3.sStk.length = t.sStk.length := rfl
            rw [hs3, hidx_fin, hlenH]
            simp only [t3, out1, emitSteps, encodeCNF3_append, List.reverse_append, List.append_assoc]
          have hfin_eq : ({ t3 with tStk := [],
                                    baseH := List.replicate (k * t3.sStk.length) () ++ t3.baseH,
                                    baseC := [],
                                    outRev := (encodeCNF3 (emitSteps spec cap t3.sStk.length k t3.baseH.length ++
                                                evalTmplList ⟨0, t3.baseH.length + k * t3.sStk.length, 0, t3.sStk.length⟩
                                                  (spec.tmList .accept))).reverse ++ t3.outRev } : S2Tape) =
              { t with tStk := [],
                       baseH := List.replicate ((k + 1) * t.sStk.length) () ++ t.baseH,
                       baseC := [],
                       outRev := (encodeCNF3 (emitSteps spec cap t.sStk.length (k + 1) t.baseH.length ++
                                   evalTmplList ⟨0, t.baseH.length + (k + 1) * t.sStk.length, 0, t.sStk.length⟩
                                     (spec.tmList .accept))).reverse ++ t.outRev } := by
            cases t with
            | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
                dsimp only [t3, t2] at hrepH hout_eq ⊢
                rw [hrepH, hout_eq]
          dsimp only at htot; rw [hfin_eq] at htot
          refine evalsToInTime_mono htot ?_
          have hbC0 : t.baseC.length = 0 := by simp [hbC]
          have hB_le : 3 * t.baseH.length + 2 * spec.nH + 2 * t.sStk.length ≤ 3 * B := by
            have : 2 * t.baseH.length + spec.nH + t.sStk.length ≤ B := by omega
            omega
          rw [hbC0, Nat.succ_mul]
          nlinarith

private def s2_clearAllAndRevOut_evals {M : FinTM2} (spec : TableauSpec M)
    (t : S2Tape) (hinp : t.inp = []) (hout : t.out = []) (hx : t.xStk = []) (hxb : t.xBak = [])
    (hm : t.mStk = []) (hT : t.tStk = []) (hcb : t.cBak = []) (hw : t.wIdx = []) (hbak : t.bak = []) :
    EvalsToInTime (stage2FinTM2 spec).step
      ⟨some (.phase .clearAll), none, t.toStk⟩
      (some ⟨none, none, ({ out := t.outRev.reverse } : S2Tape).toStk⟩)
      (t.capStk.length + t.sStk.length + t.baseH.length + t.baseC.length + t.outRev.length + 2) := by
  have hclrCap : ∀ (cs : List Unit) (t' : S2Tape), t'.capStk = cs →
      EvalsToInTime (stage2FinTM2 spec).step
        ⟨some (.phase .clearAll), none, t'.toStk⟩
        (some ⟨some (.phase .clearAll), none, ({ t' with capStk := [] }).toStk⟩)
        cs.length := by
    intro cs
    induction cs with
    | nil =>
        intro t' hcs
        have heq : ({ t' with capStk := [] } : S2Tape) = t' := by
          cases t'; dsimp only at hcs ⊢; subst hcs; rfl
        rw [heq]; exact EvalsToInTime.refl _ _
    | cons u cs ih =>
        intro t' hcs
        have hstep : (stage2FinTM2 spec).step ⟨some (.phase .clearAll), none, t'.toStk⟩ =
            some ⟨some (.phase .clearAll), none, ({ t' with capStk := cs }).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hcs,
            List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
            s2_upd_capStk]; rfl
        exact evalsToInTime_step hstep (ih { t' with capStk := cs } rfl)
  have hclrS : ∀ (ss : List Unit) (t' : S2Tape), t'.capStk = [] → t'.sStk = ss →
      EvalsToInTime (stage2FinTM2 spec).step
        ⟨some (.phase .clearAll), none, t'.toStk⟩
        (some ⟨some (.phase .clearAll), none, ({ t' with sStk := [] }).toStk⟩)
        ss.length := by
    intro ss
    induction ss with
    | nil =>
        intro t' _ hss
        have heq : ({ t' with sStk := [] } : S2Tape) = t' := by
          cases t'; dsimp only at hss ⊢; subst hss; rfl
        rw [heq]; exact EvalsToInTime.refl _ _
    | cons u ss ih =>
        intro t' hcap hss
        have hstep : (stage2FinTM2 spec).step ⟨some (.phase .clearAll), none, t'.toStk⟩ =
            some ⟨some (.phase .clearAll), none, ({ t' with sStk := ss }).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hcap, hss,
            List.head?_nil, List.tail_nil, List.head?_cons, List.tail_cons,
            Option.map_none, Option.map_some, Option.isSome_none, Option.isSome_some,
            cond_false, cond_true, s2_upd_capStk, s2_upd_sStk]; rfl
        exact evalsToInTime_step hstep (ih { t' with sStk := ss } hcap rfl)
  have hclrH : ∀ (hs : List Unit) (t' : S2Tape), t'.capStk = [] → t'.sStk = [] → t'.baseH = hs →
      EvalsToInTime (stage2FinTM2 spec).step
        ⟨some (.phase .clearAll), none, t'.toStk⟩
        (some ⟨some (.phase .clearAll), none, ({ t' with baseH := [] }).toStk⟩)
        hs.length := by
    intro hs
    induction hs with
    | nil =>
        intro t' _ _ hhs
        have heq : ({ t' with baseH := [] } : S2Tape) = t' := by
          cases t'; dsimp only at hhs ⊢; subst hhs; rfl
        rw [heq]; exact EvalsToInTime.refl _ _
    | cons u hs ih =>
        intro t' hcap hs' hhs
        have hstep : (stage2FinTM2 spec).step ⟨some (.phase .clearAll), none, t'.toStk⟩ =
            some ⟨some (.phase .clearAll), none, ({ t' with baseH := hs }).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hcap, hs', hhs,
            List.head?_nil, List.tail_nil, List.head?_cons, List.tail_cons,
            Option.map_none, Option.map_some, Option.isSome_none, Option.isSome_some,
            cond_false, cond_true, s2_upd_capStk, s2_upd_sStk, s2_upd_baseH]; rfl
        exact evalsToInTime_step hstep (ih { t' with baseH := hs } hcap hs' rfl)
  have hclrC : ∀ (cs : List Unit) (t' : S2Tape), t'.capStk = [] → t'.sStk = [] → t'.baseH = [] → t'.baseC = cs →
      EvalsToInTime (stage2FinTM2 spec).step
        ⟨some (.phase .clearAll), none, t'.toStk⟩
        (some ⟨some (.phase .revOut), none, ({ t' with baseC := [] }).toStk⟩)
        (cs.length + 1) := by
    intro cs
    induction cs with
    | nil =>
        intro t' hcap hs' hh hcs
        have hstep : (stage2FinTM2 spec).step ⟨some (.phase .clearAll), none, t'.toStk⟩ =
            some ⟨some (.phase .revOut), none, ({ t' with baseC := [] }).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hcap, hs', hh, hcs,
            List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false,
            s2_upd_capStk, s2_upd_sStk, s2_upd_baseH, s2_upd_baseC]; rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons u cs ih =>
        intro t' hcap hs' hh hcs
        have hstep : (stage2FinTM2 spec).step ⟨some (.phase .clearAll), none, t'.toStk⟩ =
            some ⟨some (.phase .clearAll), none, ({ t' with baseC := cs }).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk, hcap, hs', hh, hcs,
            List.head?_nil, List.tail_nil, List.head?_cons, List.tail_cons,
            Option.map_none, Option.map_some, Option.isSome_none, Option.isSome_some,
            cond_false, cond_true, s2_upd_capStk, s2_upd_sStk, s2_upd_baseH, s2_upd_baseC]; rfl
        exact evalsToInTime_step hstep (ih { t' with baseC := cs } hcap hs' hh rfl)
  have hrev : ∀ (bs acc : List Bool),
      EvalsToInTime (stage2FinTM2 spec).step
        ⟨some (.phase .revOut), none, ({ out := acc, outRev := bs } : S2Tape).toStk⟩
        (some ⟨none, none, ({ out := bs.reverseAux acc } : S2Tape).toStk⟩)
        (bs.length + 1) := by
    intro bs
    induction bs with
    | nil =>
        intro acc
        have hstep : (stage2FinTM2 spec).step
            ⟨some (.phase .revOut), none, ({ out := acc, outRev := [] } : S2Tape).toStk⟩ =
            some ⟨none, none, ({ out := acc } : S2Tape).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk,
            List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false,
            s2_upd_outRev]; rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b bs ih =>
        intro acc
        have hstep : (stage2FinTM2 spec).step
            ⟨some (.phase .revOut), none, ({ out := acc, outRev := b :: bs } : S2Tape).toStk⟩ =
            some ⟨some (.phase .revOut), none, ({ out := b :: acc, outRev := bs } : S2Tape).toStk⟩ := by
          simp only [FinTM2.step, TM2.step, stage2Prog, TM2.stepAux, S2Tape.toStk,
            List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
            Option.join_some, Option.getD_some, s2_upd_outRev, s2_upd_out]; rfl
        exact evalsToInTime_step hstep (ih (b :: acc))
  have h1 := hclrCap t.capStk t rfl
  have h2 := hclrS t.sStk { t with capStk := [] } rfl rfl
  have h3 := hclrH t.baseH { t with capStk := [], sStk := [] } rfl rfl rfl
  have h4 := hclrC t.baseC { t with capStk := [], sStk := [], baseH := [] } rfl rfl rfl rfl
  have ht_clean : ({ t with capStk := [], sStk := [], baseH := [], baseC := [] } : S2Tape) =
      { out := [], outRev := t.outRev } := by
    cases t with
    | mk inp out xStk xBak mStk tStk capStk cBak sStk wIdx baseH baseC bak outRev =>
        dsimp only at hinp hout hx hxb hm hT hcb hw hbak ⊢
        subst hinp hout hx hxb hm hT hcb hw hbak; rfl
  have h5 := hrev t.outRev []
  rw [← ht_clean] at h5
  simp only [List.reverseAux_eq, List.append_nil] at h5
  have htot := evalsToInTime_trans h1 (evalsToInTime_trans h2 (evalsToInTime_trans h3 (evalsToInTime_trans h4 h5)))
  exact evalsToInTime_mono htot (by omega)

/-! ### Output Length Bound and Final Stage 2 Poly-Time Compiler -/

private lemma length_encodeCNF3_evalTmplList_le {M : FinTM2} (spec : TableauSpec M)
    (r : TmplRegs) (id : TmId) (B : ℕ)
    (hB : r.wIdx + r.baseH + r.baseC + r.sliceS ≤ B) :
    (encodeCNF3 (evalTmplList r (spec.tmList id))).length ≤
      specMaxTmLen spec * (3 * (B + spec.nH + 2 * spec.nC + 3) + 6) := by
  have hcl : ∀ (cs : List (ClauseTmpl (spec.nH + 2 * spec.nC + 3))),
      (encodeCNF3 (evalTmplList r cs)).length ≤ cs.length * (3 * (B + spec.nH + 2 * spec.nC + 3) + 6) := by
    intro cs
    induction cs with
    | nil => simp [evalTmplList, encodeCNF3]
    | cons c cs ih =>
        simp only [evalTmplList, List.map_cons, encodeCNF3_cons, List.length_append, List.length_cons]
        have hlit : ∀ (l : LitTmpl (spec.nH + 2 * spec.nC + 3)),
            (evalLitTmpl r l).var ≤ B + spec.nH + 2 * spec.nC + 3 := by
          intro l
          dsimp only [evalLitTmpl]
          have h1 : (match l.base with | .zero => 0 | .wIdx => r.wIdx | .baseH => r.baseH | .baseC => r.baseC) ≤
              r.wIdx + r.baseH + r.baseC := by cases l.base <;> dsimp only <;> omega
          have h2 : (match l.addS with | false => 0 | true => r.sliceS) ≤ r.sliceS := by cases l.addS <;> dsimp only <;> omega
          have h3 : l.off.val ≤ spec.nH + 2 * spec.nC + 3 := by omega
          omega
        have hc : (encodeClause3 (evalClauseTmpl r c)).length ≤ 3 * (B + spec.nH + 2 * spec.nC + 3) + 6 := by
          rw [length_encodeClause3]
          have h1 := hlit c.l1; have h2 := hlit c.l2; have h3 := hlit c.l3
          dsimp only [evalClauseTmpl] at *
          omega
        have hmul : (cs.length + 1) * (3 * (B + spec.nH + 2 * spec.nC + 3) + 6) =
            cs.length * (3 * (B + spec.nH + 2 * spec.nC + 3) + 6) + (3 * (B + spec.nH + 2 * spec.nC + 3) + 6) := by ring
        dsimp only [evalTmplList] at ih
        omega
  have hlen : (spec.tmList id).length ≤ specMaxTmLen spec := spec_tmList_len_le spec id
  have h1 := hcl (spec.tmList id)
  exact le_trans h1 (Nat.mul_le_mul_right _ hlen)

private lemma length_encodeCNF3_tableau3CNFGen_le {M : FinTM2} (spec : TableauSpec M)
    (x : List Bool) (m T cap S N : ℕ)
    (hx : x.length ≤ N) (hm : m ≤ N) (hT : T ≤ N) (hcap : cap ≤ N) (hS : S ≤ N) :
    let B := 2 * N * N + (10 * spec.nC + 10) * N + (spec.nH + 2 * spec.nC + 2)
    let L := specMaxTmLen spec * (3 * (B + spec.nH + 2 * spec.nC + 3) + 6)
    (encodeCNF3 (tableau3CNFGen spec x m T cap S)).length ≤ (N * N + 13 * N + 4) * L := by
  dsimp only
  set B := 2 * N * N + (10 * spec.nC + 10) * N + (spec.nH + 2 * spec.nC + 2)
  set L := specMaxTmLen spec * (3 * (B + spec.nH + 2 * spec.nC + 3) + 6)
  have hL_eval : ∀ r id, r.wIdx + r.baseH + r.baseC + r.sliceS ≤ B →
      (encodeCNF3 (evalTmplList r (spec.tmList id))).length ≤ L :=
    fun r id h => length_encodeCNF3_evalTmplList_le spec r id B h
  have hMono : ∀ k wI, wI + 2 * k + S ≤ B → (encodeCNF3 (emitMono spec S k wI)).length ≤ k * L := by
    intro k; induction k with
    | zero => intro _ _; simp [emitMono, encodeCNF3]
    | succ k ih =>
        intro wI hB
        simp only [emitMono, encodeCNF3_append, List.length_append, Nat.succ_mul]
        have h1 := hL_eval ⟨wI, 0, 0, S⟩ .mono (by dsimp only; omega)
        have h2 := ih (wI + 2) (by omega)
        omega
  have hRepC : ∀ bH id k bC, bH + bC + k * spec.nC + S ≤ B →
      (encodeCNF3 (emitRepeatC spec S bH id k bC)).length ≤ k * L := by
    intro bH id k; induction k with
    | zero => intro _ _; simp [emitRepeatC, encodeCNF3]
    | succ k ih =>
        intro bC hB
        simp only [emitRepeatC, encodeCNF3_append, List.length_append, Nat.succ_mul]
        have h1 := hL_eval ⟨0, bH, bC, S⟩ id (by dsimp only; omega)
        have h2 := ih (bC + spec.nC) (by rw [Nat.succ_mul] at hB; omega)
        omega
  have hInitX : ∀ bH xs bC, bH + bC + 6 * xs.length * spec.nC + S ≤ B →
      (encodeCNF3 (emitInitX spec S bH bC xs)).length ≤ 6 * xs.length * L := by
    intro bH xs; induction xs with
    | nil => intro _ _; simp [emitInitX, encodeCNF3]
    | cons b xs ih =>
        intro bC hB
        simp only [emitInitX, emitInitXBit, encodeCNF3_append, List.length_append, List.length_cons] at hB ⊢
        have hsplit : 6 * (xs.length + 1) * spec.nC = 6 * xs.length * spec.nC + 6 * spec.nC := by ring
        rw [hsplit] at hB
        have h0 := hL_eval ⟨0, bH, bC, S⟩ (.initBit true) (by dsimp only; omega)
        have h1 := hL_eval ⟨0, bH, bC + spec.nC, S⟩ (.initBit true) (by dsimp only; omega)
        have h2 := hL_eval ⟨0, bH, bC + 2 * spec.nC, S⟩ (.initBit true) (by dsimp only; omega)
        have h3 := hL_eval ⟨0, bH, bC + 3 * spec.nC, S⟩ (.initBit b) (by dsimp only; omega)
        have h4 := hL_eval ⟨0, bH, bC + 4 * spec.nC, S⟩ (.initBit true) (by dsimp only; omega)
        have h5 := hL_eval ⟨0, bH, bC + 5 * spec.nC, S⟩ (.initBit false) (by dsimp only; omega)
        have h6 := ih (bC + 6 * spec.nC) (by omega)
        have : 6 * (xs.length + 1) * L = 6 * xs.length * L + 6 * L := by ring
        omega
  have hInitW : ∀ bH k wI bC, wI + 2 * k + bH + bC + 3 * k * spec.nC + S ≤ B →
      (encodeCNF3 (emitInitW spec S bH k wI bC)).length ≤ 3 * k * L := by
    intro bH k; induction k with
    | zero => intro _ _ _; simp [emitInitW, encodeCNF3]
    | succ k ih =>
        intro wI bC hB
        simp only [emitInitW, encodeCNF3_append, List.length_append]
        have hsplit : 3 * (k + 1) * spec.nC = 3 * k * spec.nC + 3 * spec.nC := by ring
        rw [hsplit] at hB
        have h0 := hL_eval ⟨wI, bH, bC, S⟩ .initW0 (by dsimp only; omega)
        have h1 := hL_eval ⟨wI, bH, bC + spec.nC, S⟩ .initW1 (by dsimp only; omega)
        have h2 := hL_eval ⟨wI, bH, bC + 2 * spec.nC, S⟩ .initW2 (by dsimp only; omega)
        have h3 := ih (wI + 2) (bC + 3 * spec.nC) (by omega)
        have : 3 * (k + 1) * L = 3 * k * L + 3 * L := by ring
        omega
  have hStepCells : ∀ bH k bC, bH + bC + k * spec.nC + S ≤ B →
      (encodeCNF3 (emitStepCells spec S bH k bC)).length ≤ k * L := by
    intro bH k; induction k with
    | zero => intro _ _; simp [emitStepCells, encodeCNF3]
    | succ k ih =>
        intro bC hB
        cases k with
        | zero =>
            simp only [emitStepCells, Nat.zero_add, Nat.one_mul]
            exact hL_eval ⟨0, bH, bC, S⟩ .stepCellLast (by dsimp only; omega)
        | succ k' =>
            simp only [emitStepCells, encodeCNF3_append, List.length_append]
            have hsplit : (k' + 1 + 1) * spec.nC = (k' + 1) * spec.nC + spec.nC := by ring
            rw [hsplit] at hB
            have h1 := hL_eval ⟨0, bH, bC, S⟩ .stepCellMid (by dsimp only; omega)
            have h2 := ih (bC + spec.nC) (by omega)
            have : (k' + 1 + 1) * L = (k' + 1) * L + L := by ring
            omega
  have hSteps : ∀ k bH, 2 * (bH + k * S) + spec.nH + cap * spec.nC + S ≤ B →
      (encodeCNF3 (emitSteps spec cap S k bH)).length ≤ k * (cap + 1) * L := by
    intro k; induction k with
    | zero => intro _ _; simp [emitSteps, encodeCNF3]
    | succ k ih =>
        intro bH hB
        simp only [emitSteps, encodeCNF3_append, List.length_append]
        have hsplit : (k + 1) * S = k * S + S := by ring
        rw [hsplit] at hB
        have h1 := hL_eval ⟨0, bH, 0, S⟩ .stepHead (by dsimp only; omega)
        have h2 := hStepCells bH cap (bH + spec.nH) (by omega)
        have h3 := ih (bH + S) (by omega)
        have : (k + 1) * (cap + 1) * L = k * (cap + 1) * L + cap * L + L := by ring
        omega
  have hTS : T * S ≤ N * N := Nat.mul_le_mul hT hS
  have hTcap : T * cap ≤ N * N := Nat.mul_le_mul hT hcap
  have hB_exp : B = 2 * (N * N) + 10 * (N * spec.nC) + 10 * N + spec.nH + 2 * spec.nC + 2 := by
    dsimp only [B]; ring
  have hcapC : cap * spec.nC ≤ N * spec.nC := Nat.mul_le_mul_right _ hcap
  have hxC : 6 * x.length * spec.nC ≤ 6 * (N * spec.nC) := by
    calc 6 * x.length * spec.nC = 6 * (x.length * spec.nC) := by ring
      _ ≤ 6 * (N * spec.nC) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hx)
  have hmC : 3 * m * spec.nC ≤ 3 * (N * spec.nC) := by
    calc 3 * m * spec.nC = 3 * (m * spec.nC) := by ring
      _ ≤ 3 * (N * spec.nC) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hm)
  have hTC : (T + 1) * spec.nC ≤ N * spec.nC + spec.nC := by
    calc (T + 1) * spec.nC = T * spec.nC + spec.nC := by ring
      _ ≤ N * spec.nC + spec.nC := by have := Nat.mul_le_mul_right spec.nC hT; omega
  have hB_ge : 2 * (2 * m + T * S) + spec.nH + cap * spec.nC + S ≤ B := by
    rw [hB_exp]; omega
  simp only [tableau3CNFGen, encodeCNF3_append, List.length_append]
  have e1 := hMono (m - 1) 0 (by rw [hB_exp]; omega)
  have e2 := hL_eval ⟨0, 2 * m, 0, S⟩ .initHead (by dsimp only; rw [hB_exp]; omega)
  have e3 := hRepC (2 * m) .initOther cap (2 * m + spec.nH) (by rw [hB_exp]; omega)
  have e4 := hInitX (2 * m) x (2 * m + spec.nH) (by rw [hB_exp]; omega)
  have e5 := hL_eval ⟨0, 2 * m, 2 * m + spec.nH + 6 * x.length * spec.nC, S⟩ (.initBit false) (by dsimp only; rw [hB_exp]; omega)
  have e6 := hInitW (2 * m) m 0 (2 * m + spec.nH + 6 * x.length * spec.nC + spec.nC) (by rw [hB_exp]; omega)
  have e7 := hRepC (2 * m) .initBlank (T + 1)
    (2 * m + spec.nH + 6 * x.length * spec.nC + spec.nC + 3 * m * spec.nC) (by rw [hB_exp]; omega)
  have e8 := hSteps T (2 * m) hB_ge
  have e9 := hL_eval ⟨0, 2 * m + T * S, 0, S⟩ .accept (by dsimp only; omega)
  have hm1 : (m - 1) * L ≤ N * L := Nat.mul_le_mul_right _ (by omega)
  have hcapL : cap * L ≤ N * L := Nat.mul_le_mul_right _ hcap
  have hxL : 6 * x.length * L ≤ 6 * N * L := Nat.mul_le_mul_right _ (by omega)
  have hmL : 3 * m * L ≤ 3 * N * L := Nat.mul_le_mul_right _ (by omega)
  have hTL : (T + 1) * L ≤ (N + 1) * L := Nat.mul_le_mul_right _ (by omega)
  have hStepsL : T * (cap + 1) * L ≤ (N * N + N) * L := by
    refine Nat.mul_le_mul_right _ ?_
    calc T * (cap + 1) = T * cap + T := by ring
      _ ≤ N * N + N := by omega
  have hsum : (N * L) + L + (N * L) + (6 * N * L) + L + (3 * N * L) + ((N + 1) * L) + ((N * N + N) * L) + L =
      (N * N + 13 * N + 4) * L := by ring
  omega

private lemma s2_total_time_le (xl m T cap S N nH nC B C L bCB outLen : ℕ)
    (hxN : xl ≤ N) (hmN : m ≤ N) (hTN : T ≤ N) (hcapN : cap ≤ N) (hSN : S ≤ N)
    (hB_exp : B = 2 * (N * N) + 10 * (N * nC) + 10 * N + nH + 2 * nC + 2)
    (hTS : T * S ≤ N * N) (hTcap : T * cap ≤ N * N)
    (hbCB : bCB ≤ B) (hcapC : cap * nC ≤ B)
    (hout : outLen ≤ (N * N + 13 * N + 4) * L) :
    2 * xl + m + T + cap + S + 6 +
      ((m + 1) * (C + 4) + 2 * m + 4 +
        (0 + 2 * (2 * m) + nH + 4 +
          (cap * (C + nC + 3) + 2 +
            (cap * nC + (2 * m + nH) + 2 * (2 * m) + nH + 4 +
              (xl * (6 * (C + nC + 1) + 1) + (C + nC + 2) +
                (m * (3 * (C + nC + 1) + 4) + 2 +
                  ((T + 1) * (C + 2 * nC + 3) + bCB + 4 +
                    (T * ((cap + 1) * (C + 2 * nC + 3) + 3 * B + 10) + C + 1 +
                      (cap + S + (T * S + 2 * m) + 0 + outLen + 2))))))))) ≤
    (2 * N * N + 30 * N + 15) * (C + L + 4 * B + (2 * nC + 30)) + 100 := by
  set K := C + L + 4 * B + (2 * nC + 30)
  have h1 : (m + 1) * (C + 4) ≤ (N + 1) * K := Nat.mul_le_mul (by omega) (by dsimp only [K]; omega)
  have h2 : cap * (C + nC + 3) ≤ N * K := Nat.mul_le_mul hcapN (by dsimp only [K]; omega)
  have h3 : xl * (6 * (C + nC + 1) + 1) ≤ 6 * N * K := by
    have : 6 * (C + nC + 1) + 1 ≤ 6 * K := by dsimp only [K]; omega
    calc xl * (6 * (C + nC + 1) + 1) ≤ N * (6 * K) := Nat.mul_le_mul hxN this
      _ = 6 * N * K := by ring
  have h4 : m * (3 * (C + nC + 1) + 4) ≤ 3 * N * K := by
    have : 3 * (C + nC + 1) + 4 ≤ 3 * K := by dsimp only [K]; omega
    calc m * (3 * (C + nC + 1) + 4) ≤ N * (3 * K) := Nat.mul_le_mul hmN this
      _ = 3 * N * K := by ring
  have h5 : (T + 1) * (C + 2 * nC + 3) ≤ (N + 1) * K := Nat.mul_le_mul (by omega) (by dsimp only [K]; omega)
  have h6 : T * ((cap + 1) * (C + 2 * nC + 3) + 3 * B + 10) ≤ (N * N + 2 * N) * K := by
    have h6a : T * (cap + 1) * (C + 2 * nC + 3) ≤ (N * N + N) * K := by
      refine Nat.mul_le_mul ?_ (by dsimp only [K]; omega)
      calc T * (cap + 1) = T * cap + T := by ring
        _ ≤ N * N + N := by omega
    have h6b : T * (3 * B + 10) ≤ N * K := Nat.mul_le_mul hTN (by dsimp only [K]; omega)
    calc T * ((cap + 1) * (C + 2 * nC + 3) + 3 * B + 10)
        = T * (cap + 1) * (C + 2 * nC + 3) + T * (3 * B + 10) := by ring
      _ ≤ (N * N + N) * K + N * K := by omega
      _ = (N * N + 2 * N) * K := by ring
  have h7 : outLen ≤ (N * N + 13 * N + 4) * K :=
    le_trans hout (Nat.mul_le_mul_left _ (by dsimp only [K]; omega))
  have hN_le_B : 20 * N + 2 * nH + 2 * B + 2 * (N * N) ≤ 4 * B := by
    rw [hB_exp]; omega
  have hlin : (2 * xl + m + T + cap + S + 6) + (2 * m + 4) + (0 + 2 * (2 * m) + nH + 4) + 2 +
      (cap * nC + (2 * m + nH) + 2 * (2 * m) + nH + 4) + (C + nC + 2) + 2 +
      (bCB + 4) + (C + 1) + (cap + S + (T * S + 2 * m) + 0 + 2) ≤ 4 * K + 40 := by
    have hspec_le : nH ≤ B := by rw [hB_exp]; omega
    have hspecC_le : nC ≤ K := by dsimp only [K]; omega
    have hB_le_K : 4 * B ≤ K := by dsimp only [K]; omega
    have hC_le_K : C ≤ K := by dsimp only [K]; omega
    omega
  have hsum_K : (N + 1) * K + N * K + 6 * N * K + 3 * N * K + (N + 1) * K +
      (N * N + 2 * N) * K + (N * N + 13 * N + 4) * K + 4 * K =
      (2 * N * N + 27 * N + 10) * K := by ring
  have hle_K : (2 * N * N + 27 * N + 10) * K ≤ (2 * N * N + 30 * N + 15) * K :=
    Nat.mul_le_mul_right K (by omega)
  omega

/-- **Stage 2 Complete**: Concrete polynomial-time `FinTM2` mapping `encParams5 (x, m, T, cap, S)`
to `encodeCNF3 (tableau3CNFGen spec x m T cap S)`. -/
private noncomputable def stage2TM {M : FinTM2} (spec : TableauSpec M) :
    TM2ComputableInPolyTime encParams5 (id : List Bool → List Bool)
      (fun p => encodeCNF3 (tableau3CNFGen spec p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) := by
  let cB1 : ℕ := 10 * spec.nC + 10
  let cB0 : ℕ := spec.nH + 2 * spec.nC + 2
  let polyB : Polynomial ℕ := Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C cB1 * Polynomial.X + Polynomial.C cB0
  let polyLit : Polynomial ℕ := Polynomial.C 2 * polyB + Polynomial.C (spec.nH + 2 * spec.nC + 9)
  let polyList : Polynomial ℕ := Polynomial.C (specMaxTmLen spec) * (Polynomial.C 3 * polyLit + Polynomial.C 1) + Polynomial.C 1
  let polyL : Polynomial ℕ := Polynomial.C (specMaxTmLen spec) * (Polynomial.C 3 * (polyB + Polynomial.C (spec.nH + 2 * spec.nC + 3)) + Polynomial.C 6)
  let polyTime : Polynomial ℕ :=
    (Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 30 * Polynomial.X + Polynomial.C 15) *
      (polyList + polyL + Polynomial.C 4 * polyB + Polynomial.C (2 * spec.nC + 30)) +
    Polynomial.C 100
  refine
    { tm := stage2FinTM2 spec
      inputAlphabet := Equiv.refl (Option Bool)
      outputAlphabet := Equiv.refl Bool
      time := polyTime
      outputsFun := fun ⟨x, m, T, cap, S⟩ => ?_ }
  set N := (encParams5 (x, m, T, cap, S)).length
  have hN_eq : N = x.length + m + T + cap + S + 4 := by
    simp [N, encParams5, encWithUnary]; omega
  have hxN : x.length ≤ N := by omega
  have hmN : m ≤ N := by omega
  have hTN : T ≤ N := by omega
  have hcapN : cap ≤ N := by omega
  have hSN : S ≤ N := by omega
  set B := 2 * N * N + (10 * spec.nC + 10) * N + (spec.nH + 2 * spec.nC + 2)
  have hB_eval : polyB.eval N = B := by
    simp only [polyB, cB1, cB0, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, B]
    ring
  have hList_eval : polyList.eval N = s2EmitListCost spec B := by
    simp only [polyList, polyLit, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      hB_eval, s2EmitListCost, s2EmitLitCost]
    ring
  have hL_eval : polyL.eval N = specMaxTmLen spec * (3 * (B + spec.nH + 2 * spec.nC + 3) + 6) := by
    simp only [polyL, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hB_eval]
    ring
  have hB_exp : B = 2 * (N * N) + 10 * (N * spec.nC) + 10 * N + spec.nH + 2 * spec.nC + 2 := by
    dsimp only [B]; ring
  have hTS : T * S ≤ N * N := Nat.mul_le_mul hTN hSN
  have hTcap : T * cap ≤ N * N := Nat.mul_le_mul hTN hcapN
  have hcapC : cap * spec.nC ≤ N * spec.nC := Nat.mul_le_mul_right _ hcapN
  have hxC : 6 * x.length * spec.nC ≤ 6 * (N * spec.nC) := by
    calc 6 * x.length * spec.nC = 6 * (x.length * spec.nC) := by ring
      _ ≤ 6 * (N * spec.nC) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hxN)
  have hmC : 3 * m * spec.nC ≤ 3 * (N * spec.nC) := by
    calc 3 * m * spec.nC = 3 * (m * spec.nC) := by ring
      _ ≤ 3 * (N * spec.nC) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hmN)
  have hTC : (T + 1) * spec.nC ≤ N * spec.nC + spec.nC := by
    calc (T + 1) * spec.nC = T * spec.nC + spec.nC := by ring
      _ ≤ N * spec.nC + spec.nC := by have := Nat.mul_le_mul_right spec.nC hTN; omega
  have h_unp := s2_unpack_evals spec x m T cap S
  set t1 : S2Tape :=
    { xStk := x, mStk := List.replicate m (), tStk := List.replicate T (),
      capStk := List.replicate cap (), sStk := List.replicate S () }
  have h_mono := s2_phaseMonoAndInitHead_evals spec m t1 (by simp [t1]) rfl rfl rfl rfl rfl B (by
    simp only [t1, List.length_replicate]; rw [hB_exp]; omega)
  set out1 := (encodeCNF3 (emitMono spec S (m - 1) 0 ++
    evalTmplList ⟨0, 2 * m, 0, S⟩ (spec.tmList .initHead))).reverse
  set t2 : S2Tape := { t1 with baseH := List.replicate (2 * m) (), outRev := out1 }
  have h_mono' : EvalsToInTime (stage2FinTM2 spec).step
      ⟨some (.phase .monoStart), none, t1.toStk⟩
      (some ⟨some (.util (.resetBaseC_clear .toInitOther)), none, t2.toStk⟩)
      ((m + 1) * (s2EmitListCost spec B + 4) + 2 * m + 4) := by
    simpa [t1, t2, out1] using h_mono
  have h_rst1 := s2_resetBaseC_evals spec .toInitOther t2 rfl
  set t3 : S2Tape := { t2 with baseC := List.replicate (2 * m + spec.nH) () }
  have h_rst1' : EvalsToInTime (stage2FinTM2 spec).step
      ⟨some (.util (.resetBaseC_clear .toInitOther)), none, t2.toStk⟩
      (some ⟨some (.phase .initOtherLoop), none, t3.toStk⟩)
      (0 + 2 * (2 * m) + spec.nH + 4) := by
    simpa [t2, t3, t1, s2CopyHRetTarget] using h_rst1
  have h_other := s2_phaseInitOther_evals spec cap t3 (by simp [t3, t2, t1]) rfl rfl rfl B (by
    simp only [t3, t2, t1, List.length_replicate]; rw [hB_exp]; omega)
  set out2 := (encodeCNF3 (emitRepeatC spec S (2 * m) .initOther cap (2 * m + spec.nH))).reverse ++ out1
  set t4 : S2Tape :=
    { t3 with baseC := List.replicate (cap * spec.nC) () ++ List.replicate (2 * m + spec.nH) (),
              outRev := out2 }
  have h_other' : EvalsToInTime (stage2FinTM2 spec).step
      ⟨some (.phase .initOtherLoop), none, t3.toStk⟩
      (some ⟨some (.util (.resetBaseC_clear .toInitX)), none, t4.toStk⟩)
      (cap * (s2EmitListCost spec B + spec.nC + 3) + 2) := by
    simpa [t3, t4, t2, t1, out2] using h_other
  have h_rst2 := s2_resetBaseC_evals spec .toInitX t4 rfl
  set t5 : S2Tape := { t4 with baseC := List.replicate (2 * m + spec.nH) () }
  have h_rst2' : EvalsToInTime (stage2FinTM2 spec).step
      ⟨some (.util (.resetBaseC_clear .toInitX)), none, t4.toStk⟩
      (some ⟨some (.phase .initXLoop), none, t5.toStk⟩)
      (cap * spec.nC + (2 * m + spec.nH) + 2 * (2 * m) + spec.nH + 4) := by
    simpa [t4, t5, t3, t2, t1, s2CopyHRetTarget] using h_rst2
  have h_initX := s2_phaseInitXAndDelim_evals spec x t5 rfl rfl rfl B (by
    simp only [t5, t4, t3, t2, t1, List.length_replicate]
    have : (6 * x.length + 1) * spec.nC = 6 * x.length * spec.nC + spec.nC := by ring
    rw [this, hB_exp]; omega)
  set bCX := (2 * m + spec.nH) + 6 * x.length * spec.nC
  set out3 := (encodeCNF3 (emitInitX spec S (2 * m) (2 * m + spec.nH) x ++
    evalTmplList ⟨0, 2 * m, bCX, S⟩ (spec.tmList (.initBit false)))).reverse ++ out2
  set t6 : S2Tape :=
    { t5 with xStk := [],
              baseC := List.replicate ((6 * x.length + 1) * spec.nC) () ++ List.replicate (2 * m + spec.nH) (),
              outRev := out3 }
  have h_initX' : EvalsToInTime (stage2FinTM2 spec).step
      ⟨some (.phase .initXLoop), none, t5.toStk⟩
      (some ⟨some (.phase .initWLoop), none, t6.toStk⟩)
      (x.length * (6 * (s2EmitListCost spec B + spec.nC + 1) + 1) + (s2EmitListCost spec B + spec.nC + 2)) := by
    simpa [t5, t6, t4, t3, t2, t1, bCX, out3] using h_initX
  have h_initW := s2_phaseInitW_evals spec m t6 (by simp [t6, t5, t4, t3, t2, t1]) rfl rfl B (by
    simp only [t6, t5, t4, t3, t2, t1, List.length_append, List.length_replicate]
    have : (6 * x.length + 1) * spec.nC = 6 * x.length * spec.nC + spec.nC := by ring
    rw [this, hB_exp]; omega)
  set bCW := bCX + spec.nC
  have ht6_baseC_len : t6.baseC.length = bCW := by
    simp only [t6, List.length_append, List.length_replicate, bCW, bCX]; ring
  set out4 := (encodeCNF3 (emitInitW spec S (2 * m) m 0 bCW)).reverse ++ out3
  set t7 : S2Tape :=
    { t6 with mStk := [], wIdx := [],
              baseC := List.replicate (3 * m * spec.nC) () ++ t6.baseC,
              outRev := out4 }
  rw [ht6_baseC_len] at h_initW
  have h_initW' : EvalsToInTime (stage2FinTM2 spec).step
      ⟨some (.phase .initWLoop), none, t6.toStk⟩
      (some ⟨some (.phase .initBlankFirst), none, t7.toStk⟩)
      (m * (3 * (s2EmitListCost spec B + spec.nC + 1) + 4) + 2) := by
    simpa [t6, t7, t5, t4, t3, t2, t1, out4] using h_initW
  have h_initBlank := s2_phaseInitBlank_evals spec T t7 (by simp [t7, t6, t5, t4, t3, t2, t1]) rfl rfl rfl B (by
    simp only [t7, t6, t5, t4, t3, t2, t1, List.length_append, List.length_replicate]
    have : (6 * x.length + 1) * spec.nC = 6 * x.length * spec.nC + spec.nC := by ring
    rw [this, hB_exp]; omega)
  set bCB := bCW + 3 * m * spec.nC
  have ht7_baseC_len : t7.baseC.length = bCB := by
    simp only [t7, List.length_append, List.length_replicate, ht6_baseC_len, bCB]; omega
  set out5 := (encodeCNF3 (emitRepeatC spec S (2 * m) .initBlank (T + 1) bCB)).reverse ++ out4
  set t8 : S2Tape := { t7 with baseC := [], outRev := out5 }
  rw [ht7_baseC_len] at h_initBlank
  have h_initBlank' : EvalsToInTime (stage2FinTM2 spec).step
      ⟨some (.phase .initBlankFirst), none, t7.toStk⟩
      (some ⟨some (.phase .stepsLoop), none, t8.toStk⟩)
      ((T + 1) * (s2EmitListCost spec B + 2 * spec.nC + 3) + bCB + 4) := by
    simpa [t7, t8, t6, t5, t4, t3, t2, t1, out5] using h_initBlank
  have h_steps := s2_phaseStepsAndAccept_evals spec T cap t8
    (by simp [t8, t7, t6, t5, t4, t3, t2, t1]) (by simp [t8, t7, t6, t5, t4, t3, t2, t1])
    rfl rfl rfl rfl B (by
      simp only [t8, t7, t6, t5, t4, t3, t2, t1, List.length_replicate]; rw [hB_exp]; omega)
  set out6 := (encodeCNF3 (emitSteps spec cap S T (2 * m) ++
    evalTmplList ⟨0, 2 * m + T * S, 0, S⟩ (spec.tmList .accept))).reverse ++ out5
  set t9 : S2Tape :=
    { t8 with tStk := [], baseH := List.replicate (T * S) () ++ List.replicate (2 * m) (),
              baseC := [], outRev := out6 }
  have h_steps' : EvalsToInTime (stage2FinTM2 spec).step
      ⟨some (.phase .stepsLoop), none, t8.toStk⟩
      (some ⟨some (.phase .clearAll), none, t9.toStk⟩)
      (T * ((cap + 1) * (s2EmitListCost spec B + 2 * spec.nC + 3) + 3 * B + 10) + s2EmitListCost spec B + 1) := by
    simpa [t8, t9, t7, t6, t5, t4, t3, t2, t1, out6] using h_steps
  have h_clr := s2_clearAllAndRevOut_evals spec t9 rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hout6_eq : out6 = (encodeCNF3 (tableau3CNFGen spec x m T cap S)).reverse := by
    simp only [out6, out5, out4, out3, out2, out1, tableau3CNFGen, bCB, bCW, bCX,
      encodeCNF3_append, List.reverse_append, List.append_assoc]
  have htot := evalsToInTime_trans h_unp
    (evalsToInTime_trans h_mono'
      (evalsToInTime_trans h_rst1'
        (evalsToInTime_trans h_other'
          (evalsToInTime_trans h_rst2'
            (evalsToInTime_trans h_initX'
              (evalsToInTime_trans h_initW'
                (evalsToInTime_trans h_initBlank'
                  (evalsToInTime_trans h_steps' h_clr))))))))
  have hinit : initList (stage2FinTM2 spec) ((encParams5 (x, m, T, cap, S)).map (Equiv.refl (Option Bool)).invFun) =
      ⟨some (.phase .unpX), none, ({ inp := encParams5 (x, m, T, cap, S) } : S2Tape).toStk⟩ := by
    simp only [initList]
    congr 1; funext k; cases k <;> simp [S2Tape.toStk]
  have hhalt : haltList (stage2FinTM2 spec) ((encodeCNF3 (tableau3CNFGen spec x m T cap S)).map (Equiv.refl Bool).invFun) =
      ⟨none, none, ({ out := t9.outRev.reverse } : S2Tape).toStk⟩ := by
    have hrev_eq : t9.outRev.reverse = encodeCNF3 (tableau3CNFGen spec x m T cap S) := by
      simp only [t9, hout6_eq, List.reverse_reverse]
    rw [hrev_eq]
    simp only [haltList]
    congr 1; funext k; cases k <;> simp [S2Tape.toStk]
  unfold TM2OutputsInTime
  dsimp only
  simp only [Option.map_some, id_eq]
  rw [hinit, hhalt]
  refine evalsToInTime_mono htot ?_
  have hlen_out : t9.outRev.length ≤ (N * N + 13 * N + 4) * (polyL.eval N) := by
    simp only [t9, hout6_eq, List.length_reverse, hL_eval]
    exact length_encodeCNF3_tableau3CNFGen_le spec x m T cap S N hxN hmN hTN hcapN hSN
  have hbCB_le : bCB ≤ B := by
    dsimp only [bCB, bCW, bCX]; rw [hB_exp]; omega
  have hcapC_le : cap * spec.nC ≤ B := by
    rw [hB_exp]; omega
  have h_eval_polyTime : polyTime.eval N =
      (2 * N * N + 30 * N + 15) * (s2EmitListCost spec B + polyL.eval N + 4 * B + (2 * spec.nC + 30)) + 100 := by
    simp only [polyTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, hList_eval, hB_eval]
    ring
  rw [h_eval_polyTime]
  simp only [t9, t8, t7, t6, t5, t4, t3, t2, t1, List.length_append, List.length_replicate, List.length_nil] at hlen_out ⊢
  exact s2_total_time_le x.length m T cap S N spec.nH spec.nC B (s2EmitListCost spec B) (polyL.eval N) bCB out6.length
    hxN hmN hTN hcapN hSN hB_exp hTS hTcap hbCB_le hcapC_le hlen_out

/-- **Full Concrete Cook–Levin Reduction Compiler**:
For any fixed `FinTM2` verifier `M` with `spec : TableauSpec M` and any polynomial dimension
functions `p, qT, qCap, qS : Polynomial ℕ`, the map
`x ↦ encodeCNF3 (tableau3CNFGen spec x (p.eval |x|) (qT.eval |x|) (qCap.eval |x|) (qS.eval |x|))`
is `TM2ComputableInPolyTime id id`. -/
private lemma tableau3CNF_polyTime {M : FinTM2} (spec : TableauSpec M)
    (p qT qCap qS : Polynomial ℕ) :
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun x : List Bool =>
        encodeCNF3 (tableau3CNFGen spec x
          (p.eval x.length) (qT.eval x.length) (qCap.eval x.length) (qS.eval x.length)))) := by
  rcases stage1TM p qT qCap qS with ⟨h1⟩
  exact h1.comp (stage2TM spec)

end Stage2Emitter

/-! ## Section 8: The Concrete Cook–Levin Theorem (`3-SAT` and `SAT` NP-Completeness) -/

section CookLevinTheorems

/-- **Cook–Levin NP-Hardness of `3-SAT`**: Every language `L ∈ ComplexityTheory.NP`
polynomial-time Karp-reduces to `SAT3Lang` via an explicit `TM2ComputableInPolyTime id id`
compiler emitting the uniform Horn-tableau 3-CNF of the `FinTM2` verifier for `L`. -/
theorem cook_levin_SAT3_hard : ∀ L ∈ NP, PolyTimeKarpReduces L SAT3Lang := by
  rintro L ⟨p, R, hpoly, hL⟩
  rcases hpoly with ⟨H⟩
  let spec := mkTableauSpec H.inputAlphabet H.outputAlphabet
  let qInLen : Polynomial ℕ :=
    Polynomial.C 6 * Polynomial.X + Polynomial.C 1 + Polynomial.C 3 * p
  let qT : Polynomial ℕ :=
    Polynomial.C (maxStmtSize H.tm) * H.time.comp qInLen
  let qCap : Polynomial ℕ := qInLen + qT + Polynomial.C 1
  let qS : Polynomial ℕ := Polynomial.C spec.nH + qCap * Polynomial.C spec.nC
  let f : List Bool → List Bool := fun x =>
    encodeCNF3 (tableau3CNFGen spec x
      (p.eval x.length) (qT.eval x.length) (qCap.eval x.length) (qS.eval x.length))
  refine ⟨f, tableau3CNF_polyTime spec p qT qCap qS, fun x => ?_⟩
  have hqIn : qInLen.eval x.length = 6 * x.length + 1 + 3 * p.eval x.length := by
    simp only [qInLen, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hqT : qT.eval x.length = maxStmtSize H.tm * H.time.eval (6 * x.length + 1 + 3 * p.eval x.length) := by
    simp only [qT, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, hqIn]
  have hqCap : qCap.eval x.length = 6 * x.length + 1 + 3 * p.eval x.length + qT.eval x.length + 1 := by
    simp only [qCap, Polynomial.eval_add, Polynomial.eval_C, hqIn]
  have hqS : qS.eval x.length = spec.nH + qCap.eval x.length * spec.nC := by
    simp only [qS, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  have hsat_iff : SatisfiableCNF3 (tableau3CNFGen spec x
      (p.eval x.length) (qT.eval x.length) (qCap.eval x.length) (qS.eval x.length)) ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true := by
    rw [hqS, hqCap, hqT]
    exact tableau3CNF_sat_iff H p x
  rw [hL x]
  dsimp only [f]
  rw [SAT3Lang_encodeCNF3_iff]
  exact hsat_iff.symm

/-- **Concrete Cook–Levin Theorem (`3-SAT`)**: `SAT3Lang` is NP-complete for `ComplexityTheory.NP`. -/
theorem cook_levin_SAT3_complete : IsNPComplete SAT3Lang :=
  ⟨sat3_mem_NP, cook_levin_SAT3_hard⟩

/-- **Concrete Cook–Levin Theorem (`SAT`)**: `SATLang` is NP-complete for `ComplexityTheory.NP`. -/
theorem cook_levin_SAT_complete : IsNPComplete SATLang :=
  ⟨sat_mem_NP, fun L hL => (cook_levin_SAT3_hard L hL).trans sat3_reduces_to_sat⟩

/-- **Millennium Equivalence (`3-SAT`)**: `P = NP` if and only if `SAT3Lang ∈ P`. -/
theorem P_eq_NP_iff_SAT3_in_P : P = NP ↔ SAT3Lang ∈ P :=
  P_eq_NP_iff_of_NPComplete cook_levin_SAT3_complete

/-- **Millennium Equivalence (`SAT`)**: `P = NP` if and only if `SATLang ∈ P`. -/
theorem P_eq_NP_iff_SAT_in_P : P = NP ↔ SATLang ∈ P :=
  P_eq_NP_iff_of_NPComplete cook_levin_SAT_complete

end CookLevinTheorems

end ComplexityTheory.CookLevin
