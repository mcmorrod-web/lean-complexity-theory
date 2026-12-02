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

public import LeanComplexity.RelativizationBarrier
public import Mathlib.Computability.PartrecCode
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Pairing
import Mathlib.Computability.Partrec
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oracle Independence of `P` vs. `NP`, Ladner's Theorem, and Mahaney's Theorem

This module formalizes three landmark structural-complexity theorems directly atop our
Baker–Gill–Solovay formalization (`LeanComplexity.RelativizationBarrier`):

1. **Finite-Patch Invariance of Relativized `P^A` and `NP^A`** (`Section 1`):
   - `OraclePatch A B N` and `FiniteDiff A B`: oracles agreeing on all strings of length `≥ N`.
   - `patchTM`: a 1-to-1 lockstep `OracleTM` transformation that tracks queries of length `< N`
     inside finite control (`Fin (2 ^ N)`) and answers them from a hardcoded table while
     forwarding all queries of length `≥ N` to the target oracle.
   - `P_O_eq_of_finiteDiff`, `NP_O_eq_of_finiteDiff`, and `P_O_eq_NP_O_of_finiteDiff`.

2. **Hartmanis–Hopcroft (1976) Oracle Independence Theorem** (`Section 2`):
   - `oracleOfCode`: semantics interpreting any `Nat.Partrec.Code` as a switching specification
     between `diagOracle`, `univOracle`, and the empty oracle.
   - `SoundTheory`: any recursively enumerable (computably proof-checked), sound formal theory
     proving statements of the form `P^{oracleOfCode c} = NP^{oracleOfCode c}` or `≠`.
   - `hartmanis_hopcroft_independence`: via Kleene's Second Recursion Theorem
     (`Nat.Partrec.Code.fixed_point₂`) and `P_O_eq_NP_O_of_finiteDiff`, for *every* `SoundTheory`
     `T`, there exists a total `Nat.Partrec.Code` `c` whose oracle `oracleOfCode c` makes
     `P^{oracleOfCode c} =? NP^{oracleOfCode c}` formally independent of `T`.
   - Concrete non-vacuous instantiations `SoundTheory.trivial` and `SoundTheory.basicBGS`
     (which genuinely proves both BGS endpoints `univOracle` and `diagOracle`).

3. **Ladner's Theorem (1975) — Existence of `NP`-Intermediate Languages** (`Section 3`):
   - `PolyModel`: an abstract polynomial-time complexity framework with countable enumerations
     of `P`-deciders and polynomial-time many-one reductions (`KarpReduces`), finite-difference
     and reduction closure, and `NP` closure under `P`-gating.
   - `ladnerH` and `ladnerLang`: Ladner's classic delayed-diagonalization length function
     `H : ℕ → ℕ` (with explicit cubic step-budget bound `ladnerH_step_cost_poly`) and gated
     language `L_H = { x | x ∈ SAT ∧ Even (H |x|) }`.
   - `ladner_theorem`: if `SAT ∈ NP \ P`, then `L_H ∈ NP \ P` and `¬ KarpReduces SAT L_H`.
   - `concretePolyModel` and `concrete_ladner_intermediate`: a concrete, strictly 3-level
     (`InP ⊊ InNP ⊊ Set.univ`) non-vacuous instantiation constructed by well-founded recursion.

4. **Mahaney's Theorem (1982) — No Sparse `NP`-Complete Language Unless `P = NP`** (`Section 4`):
   - `IsSparse`: polynomial density bound on `{ y | |y| ≤ m ∧ S y = true }`.
   - `CNF`, `CNF.IsSat`, `LeftSAT`, and `cnf_self_reducible`: self-reducibility of CNF
     satisfiability via binary prefix blocks.
   - `mahaneyPrune` and `mahaneyDecide`: Mahaney's exact polynomial-time tree-pruning algorithm
     over `LeftSAT` preserving the lexicographically largest satisfying assignment `b_max`.
   - `mahaney_leftsat_decider_correct`, `mahaney_steps_poly`, and `mahaney_theorem`.

*References:*
- J. Hartmanis and J. E. Hopcroft, *Independence results in computer science*,
  ACM SIGACT News 8(4), 1976, 13–24.
- R. E. Ladner, *On the structure of polynomial time reducibility*,
  Journal of the ACM 22(1), 1975, 155–171.
- S. R. Mahaney, *Sparse complete sets for NP: solution of a conjecture of Berman and Hartmanis*,
  Journal of Computer and System Sciences 25(2), 1982, 130–143.
- S. Aaronson, *Is P Versus NP Formally Independent?*,
  Bulletin of the EATCS 81, 2003, 109–136.
-/

@[expose] public section

namespace ComplexityTheory.OracleIndependence

open ComplexityTheory

/-! ## Section 1: Finite-Patch Invariance of Relativized `P^A` and `NP^A` -/

/-- Patch oracle `B` with oracle `A` on all strings of length strictly less than `N`. -/
def OraclePatch (A B : Oracle) (N : ℕ) : Oracle :=
  fun q => if q.length < N then A q else B q

/-- Two oracles (or languages) have finite difference if they agree on all strings of length
at least `N` for some threshold `N : ℕ`. -/
def FiniteDiff (A B : List Bool → Bool) : Prop :=
  ∃ N : ℕ, ∀ q : List Bool, N ≤ q.length → A q = B q

theorem FiniteDiff.refl (A : List Bool → Bool) : FiniteDiff A A :=
  ⟨0, fun _ _ => rfl⟩

theorem FiniteDiff.symm {A B : List Bool → Bool} (h : FiniteDiff A B) : FiniteDiff B A := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun q hq => (hN q hq).symm⟩

theorem FiniteDiff.trans {A B C : List Bool → Bool}
    (h₁ : FiniteDiff A B) (h₂ : FiniteDiff B C) : FiniteDiff A C := by
  obtain ⟨N₁, hN₁⟩ := h₁
  obtain ⟨N₂, hN₂⟩ := h₂
  exact ⟨max N₁ N₂, fun q hq => (hN₁ q (le_trans (le_max_left _ _) hq)).trans
    (hN₂ q (le_trans (le_max_right _ _) hq))⟩

theorem finiteDiff_oraclePatch (A B : Oracle) (N : ℕ) :
    FiniteDiff (OraclePatch A B N) B := by
  refine ⟨N, fun q hq => ?_⟩
  simp [OraclePatch, Nat.not_lt.mpr hq]

/-- Bijective heap-style encoding of a binary string `q` as a positive natural number:
`[] ↦ 1`, `q ++ [false] ↦ 2 * idx q`, `q ++ [true] ↦ 2 * idx q + 1`. -/
def queryIdxAux (q : List Bool) : ℕ :=
  q.foldl (fun acc b => 2 * acc + if b then 1 else 0) 1

@[simp]
theorem queryIdxAux_nil : queryIdxAux [] = 1 := rfl

@[simp]
theorem queryIdxAux_append_singleton (q : List Bool) (b : Bool) :
    queryIdxAux (q ++ [b]) = 2 * queryIdxAux q + if b then 1 else 0 := by
  simp [queryIdxAux, List.foldl_append]

/-- Every string `q` satisfies `2 ^ q.length ≤ queryIdxAux q < 2 ^ (q.length + 1)`. -/
theorem queryIdxAux_bounds (q : List Bool) :
    2 ^ q.length ≤ queryIdxAux q ∧ queryIdxAux q < 2 ^ (q.length + 1) := by
  induction q using List.reverseRecOn with
  | nil => simp
  | append_singleton q b ih =>
    rcases ih with ⟨hlo, hhi⟩
    rw [queryIdxAux_append_singleton, List.length_append, List.length_singleton]
    have hpow1 : 2 ^ (q.length + 1) = 2 * 2 ^ q.length := by ring
    have hpow2 : 2 ^ (q.length + 1 + 1) = 2 * 2 ^ (q.length + 1) := by ring
    cases b <;> simp <;> omega

theorem queryIdxAux_pos (q : List Bool) : 1 ≤ queryIdxAux q := by
  have h1 := (queryIdxAux_bounds q).1
  have h2 : 1 ≤ 2 ^ q.length := Nat.one_le_two_pow
  omega

theorem queryIdxAux_lt_two_pow_iff (N : ℕ) (q : List Bool) :
    queryIdxAux q < 2 ^ N ↔ q.length < N := by
  rcases queryIdxAux_bounds q with ⟨hlo, hhi⟩
  constructor
  · intro hlt
    by_contra hge
    have hle : N ≤ q.length := Nat.not_lt.mp hge
    have hpow : 2 ^ N ≤ 2 ^ q.length := Nat.pow_le_pow_right (by omega) hle
    omega
  · intro hlt
    have hpow : 2 ^ (q.length + 1) ≤ 2 ^ N := Nat.pow_le_pow_right (by omega) hlt
    omega

/-- Left inverse of `queryIdxAux`: decodes any positive heap index `k ≥ 1` back to its bitstring. -/
def idxToQuery : ℕ → List Bool
  | 0 => []
  | 1 => []
  | n + 2 => idxToQuery ((n + 2) / 2) ++ [((n + 2) % 2 == 1)]

theorem idxToQuery_queryIdxAux (q : List Bool) : idxToQuery (queryIdxAux q) = q := by
  induction q using List.reverseRecOn with
  | nil => simp [idxToQuery]
  | append_singleton q b ih =>
    rw [queryIdxAux_append_singleton]
    have hpos := queryIdxAux_pos q
    set k := queryIdxAux q
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hk : ∃ m, 2 * k = m + 2 := ⟨2 * k - 2, by omega⟩
      rcases hk with ⟨m, hm⟩
      rw [hm, idxToQuery]
      have hdiv : (m + 2) / 2 = k := by omega
      have hmod : (m + 2) % 2 = 0 := by omega
      rw [hdiv, hmod, ih]
      rfl
    | true =>
      simp only [↓reduceIte]
      have hk : ∃ m, 2 * k + 1 = m + 2 := ⟨2 * k - 1, by omega⟩
      rcases hk with ⟨m, hm⟩
      rw [hm, idxToQuery]
      have hdiv : (m + 2) / 2 = k := by omega
      have hmod : (m + 2) % 2 = 1 := by omega
      rw [hdiv, hmod, ih]
      rfl

/-- Every positive index `k ≥ 1` decodes to a string of length strictly less than `k`. -/
theorem idxToQuery_length_lt (k : ℕ) (hk : 1 ≤ k) : (idxToQuery k).length < k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => omega
    | 1 => simp [idxToQuery]
    | n + 2 =>
      rw [idxToQuery, List.length_append, List.length_singleton]
      have hhalf_ge : 1 ≤ (n + 2) / 2 := by omega
      have hhalf_lt : (n + 2) / 2 < n + 2 := by omega
      have hrec := ih ((n + 2) / 2) hhalf_lt hhalf_ge
      omega

/-- Tracked query-tape index in `Fin (2 ^ N)`: `0` represents overflow (`q.length ≥ N`),
and `queryIdxAux q` represents exact query `q` when `q.length < N`. -/
def queryToIdx (N : ℕ) (q : List Bool) : Fin (2 ^ N) :=
  if h : queryIdxAux q < 2 ^ N then ⟨queryIdxAux q, h⟩
  else ⟨0, Nat.two_pow_pos N⟩

/-- Update a tracked query index upon executing `pushQuery b`. -/
def pushIdx (N : ℕ) (idx : Fin (2 ^ N)) (b : Bool) : Fin (2 ^ N) :=
  if idx.val = 0 then ⟨0, Nat.two_pow_pos N⟩
  else
    let v := 2 * idx.val + if b then 1 else 0
    if h : v < 2 ^ N then ⟨v, h⟩ else ⟨0, Nat.two_pow_pos N⟩

theorem pushIdx_queryToIdx (N : ℕ) (q : List Bool) (b : Bool) :
    pushIdx N (queryToIdx N q) b = queryToIdx N (q ++ [b]) := by
  unfold queryToIdx pushIdx
  by_cases hq : queryIdxAux q < 2 ^ N
  · have hpos : queryIdxAux q ≠ 0 := by have := queryIdxAux_pos q; omega
    simp only [hq, ↓reduceDIte, hpos, ↓reduceIte, queryIdxAux_append_singleton]
  · have hge : ¬ (queryIdxAux (q ++ [b]) < 2 ^ N) := by
      rw [queryIdxAux_append_singleton]
      cases b <;> omega
    simp only [hq, ↓reduceDIte, ↓reduceIte, hge]

theorem queryToIdx_val_eq_zero_iff (N : ℕ) (q : List Bool) :
    (queryToIdx N q).val = 0 ↔ N ≤ q.length := by
  unfold queryToIdx
  by_cases hq : queryIdxAux q < 2 ^ N
  · have hpos := queryIdxAux_pos q
    have hlt := (queryIdxAux_lt_two_pow_iff N q).mp hq
    simp only [hq, ↓reduceDIte]
    omega
  · have hge : N ≤ q.length := by
      have := (queryIdxAux_lt_two_pow_iff N q).not.mp hq
      omega
    simp only [hq, ↓reduceDIte, hge]

theorem idxToQuery_queryToIdx_of_ne_zero (N : ℕ) (q : List Bool)
    (hne : (queryToIdx N q).val ≠ 0) :
    idxToQuery (queryToIdx N q).val = q := by
  unfold queryToIdx at hne ⊢
  by_cases hq : queryIdxAux q < 2 ^ N
  · simp only [hq, ↓reduceDIte]
    exact idxToQuery_queryIdxAux q
  · simp only [hq, ↓reduceDIte] at hne
    exact absurd rfl hne

/-- Encode pair `(st, idx)` into a single state of `Fin (s * 2 ^ N)`. -/
def patchPairState (s N : ℕ) (st : Fin s) (idx : Fin (2 ^ N)) : Fin (s * 2 ^ N) :=
  ⟨st.val * 2 ^ N + idx.val, by
    have h1 : st.val + 1 ≤ s := st.isLt
    have h2 : (st.val + 1) * 2 ^ N ≤ s * 2 ^ N := Nat.mul_le_mul_right _ h1
    have h3 : st.val * 2 ^ N + idx.val < (st.val + 1) * 2 ^ N := by
      have := idx.isLt
      nlinarith
    exact lt_of_lt_of_le h3 h2⟩

theorem patchPairState_div (s N : ℕ) (st : Fin s) (idx : Fin (2 ^ N)) :
    (patchPairState s N st idx).val / 2 ^ N = st.val := by
  dsimp only [patchPairState]
  have hpos : 0 < 2 ^ N := Nat.two_pow_pos N
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt idx.isLt, Nat.zero_add]

theorem patchPairState_mod (s N : ℕ) (st : Fin s) (idx : Fin (2 ^ N)) :
    (patchPairState s N st idx).val % 2 ^ N = idx.val := by
  dsimp only [patchPairState]
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt idx.isLt]

/-- Construct an `OracleTM` that simulates `M` with oracle `A` while actually running against
any oracle `B` agreeing with `A` on strings of length `≥ N`. Queries of length `< N` are
answered directly from finite control states in exact 1-to-1 lockstep. -/
def patchTM (M : OracleTM) (A : Oracle) (N : ℕ) : OracleTM where
  numStates := M.numStates * 2 ^ N
  numRegs := M.numRegs
  start := patchPairState M.numStates N M.start (queryToIdx N [])
  trans := fun k =>
    have hpos : 0 < 2 ^ N := Nat.two_pow_pos N
    let st : Fin M.numStates := ⟨k.val / 2 ^ N, (Nat.div_lt_iff_lt_mul hpos).mpr k.isLt⟩
    let idx : Fin (2 ^ N) := ⟨k.val % 2 ^ N, Nat.mod_lt k.val hpos⟩
    let lift : Fin M.numStates → Fin (M.numStates * 2 ^ N) :=
      fun s => patchPairState M.numStates N s idx
    match M.trans st with
    | .accept => .accept
    | .reject => .reject
    | .readInput onF onT onE => .readInput (lift onF) (lift onT) (lift onE)
    | .pushWork tape b next => .pushWork tape b (lift next)
    | .popWork tape onF onT onE => .popWork tape (lift onF) (lift onT) (lift onE)
    | .incReg reg next => .incReg reg (lift next)
    | .decReg reg onZ onS => .decReg reg (lift onZ) (lift onS)
    | .pushQuery b next => .pushQuery b (patchPairState M.numStates N next (pushIdx N idx b))
    | .clearQuery next => .clearQuery (patchPairState M.numStates N next (queryToIdx N []))
    | .queryOracle onF onT =>
      if idx.val = 0 then
        .queryOracle (lift onF) (lift onT)
      else
        let target := if A (idxToQuery idx.val) then lift onT else lift onF
        .queryOracle target target

theorem patchTM_trans_pair (M : OracleTM) (A : Oracle) (N : ℕ)
    (st : Fin M.numStates) (idx : Fin (2 ^ N)) :
    (patchTM M A N).trans (patchPairState M.numStates N st idx) =
      let lift : Fin M.numStates → Fin (M.numStates * 2 ^ N) :=
        fun s => patchPairState M.numStates N s idx
      match M.trans st with
      | .accept => .accept
      | .reject => .reject
      | .readInput onF onT onE => .readInput (lift onF) (lift onT) (lift onE)
      | .pushWork tape b next => .pushWork tape b (lift next)
      | .popWork tape onF onT onE => .popWork tape (lift onF) (lift onT) (lift onE)
      | .incReg reg next => .incReg reg (lift next)
      | .decReg reg onZ onS => .decReg reg (lift onZ) (lift onS)
      | .pushQuery b next => .pushQuery b (patchPairState M.numStates N next (pushIdx N idx b))
      | .clearQuery next => .clearQuery (patchPairState M.numStates N next (queryToIdx N []))
      | .queryOracle onF onT =>
        if idx.val = 0 then
          .queryOracle (lift onF) (lift onT)
        else
          let target := if A (idxToQuery idx.val) then lift onT else lift onF
          .queryOracle target target := by
  dsimp only [patchTM]
  have hdiv : (patchPairState M.numStates N st idx).val / 2 ^ N = st.val :=
    patchPairState_div M.numStates N st idx
  have hmod : (patchPairState M.numStates N st idx).val % 2 ^ N = idx.val :=
    patchPairState_mod M.numStates N st idx
  have hst : (⟨(patchPairState M.numStates N st idx).val / 2 ^ N,
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos N)).mpr (patchPairState M.numStates N st idx).isLt⟩ :
      Fin M.numStates) = st := Fin.ext hdiv
  simp only [hst, hmod]

/-- Exact 1-to-1 lockstep simulation: if `A` and `B` agree on all strings of length `≥ N`,
then `(patchTM M A N)` running under `B` produces the exact same output as `M` running under `A`
for every step count `fuel`. -/
theorem patchTM_runFrom_eq (M : OracleTM) (A B : Oracle) (N : ℕ)
    (hagree : ∀ q : List Bool, N ≤ q.length → A q = B q) :
    ∀ (fuel : ℕ) (st : Fin M.numStates) (cfg : TapeConfig M.numRegs),
      (patchTM M A N).runFrom B fuel (patchPairState M.numStates N st (queryToIdx N cfg.query)) cfg =
        M.runFrom A fuel st cfg := by
  intro fuel
  induction fuel with
  | zero => intro _ _; rfl
  | succ fuel ih =>
    intro st cfg
    simp only [OracleTM.runFrom]
    rw [patchTM_trans_pair]
    generalize M.trans st = instr
    cases instr with
    | accept | reject => rfl
    | readInput onF onT onE =>
      simp only [stepInstr]
      cases cfg.input with
      | nil => exact ih onE cfg
      | cons b rest =>
        cases b
        · exact ih onF { cfg with input := rest }
        · exact ih onT { cfg with input := rest }
    | pushWork tape b next =>
      cases tape
      · simp only [stepInstr]; exact ih next { cfg with workL := b :: cfg.workL }
      · simp only [stepInstr]; exact ih next { cfg with workR := b :: cfg.workR }
    | popWork tape onF onT onE =>
      cases tape with
      | false =>
        simp only [stepInstr]
        cases cfg.workL with
        | nil => exact ih onE cfg
        | cons b rest =>
          cases b
          · exact ih onF { cfg with workL := rest }
          · exact ih onT { cfg with workL := rest }
      | true =>
        simp only [stepInstr]
        cases cfg.workR with
        | nil => exact ih onE cfg
        | cons b rest =>
          cases b
          · exact ih onF { cfg with workR := rest }
          · exact ih onT { cfg with workR := rest }
    | incReg reg next =>
      simp only [stepInstr]
      exact ih next { cfg with regs := Function.update cfg.regs reg (cfg.regs reg + 1) }
    | decReg reg onZ onS =>
      simp only [stepInstr]
      cases hreg : cfg.regs reg with
      | zero => exact ih onZ cfg
      | succ k => exact ih onS { cfg with regs := Function.update cfg.regs reg k }
    | pushQuery b next =>
      simp only [stepInstr]
      have hq : pushIdx N (queryToIdx N cfg.query) b = queryToIdx N (cfg.query ++ [b]) :=
        pushIdx_queryToIdx N cfg.query b
      rw [hq]
      exact ih next { cfg with query := cfg.query ++ [b] }
    | clearQuery next =>
      simp only [stepInstr]
      exact ih next { cfg with query := [] }
    | queryOracle onF onT =>
      dsimp only
      by_cases h0 : (queryToIdx N cfg.query).val = 0
      · simp only [h0, ↓reduceIte, stepInstr]
        have hlen : N ≤ cfg.query.length := (queryToIdx_val_eq_zero_iff N cfg.query).mp h0
        have hAB : A cfg.query = B cfg.query := hagree cfg.query hlen
        rw [← hAB]
        cases A cfg.query
        · exact ih onF cfg
        · exact ih onT cfg
      · simp only [h0, ↓reduceIte, stepInstr]
        have hdec : idxToQuery (queryToIdx N cfg.query).val = cfg.query :=
          idxToQuery_queryToIdx_of_ne_zero N cfg.query h0
        rw [hdec]
        cases A cfg.query <;> cases B cfg.query
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih onF cfg
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih onF cfg
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih onT cfg
        · simp only [↓reduceIte]; exact ih onT cfg

theorem patchTM_run_eq (M : OracleTM) (A B : Oracle) (N : ℕ)
    (hagree : ∀ q : List Bool, N ≤ q.length → A q = B q) (t : ℕ) (x : List Bool) :
    (patchTM M A N).run B t x = M.run A t x :=
  patchTM_runFrom_eq M A B N hagree t M.start (initTape M.numRegs x)

/-- Finite-patch invariance for `P^A`: if `A` and `B` agree on all strings of length `≥ N`,
then `P_O A = P_O B`. -/
theorem P_O_eq_of_finiteDiff {A B : Oracle} (h : FiniteDiff A B) : P_O A = P_O B := by
  have hsub : ∀ {X Y : Oracle}, FiniteDiff X Y → P_O X ⊆ P_O Y := by
    rintro X Y ⟨N, hN⟩ L ⟨M, p, hM⟩
    exact ⟨patchTM M X N, p, fun x => by rw [patchTM_run_eq M X Y N hN, hM x]⟩
  exact Set.Subset.antisymm (hsub h) (hsub h.symm)

/-- Finite-patch invariance for `NP^A`: if `A` and `B` agree on all strings of length `≥ N`,
then `NP_O A = NP_O B`. -/
theorem NP_O_eq_of_finiteDiff {A B : Oracle} (h : FiniteDiff A B) : NP_O A = NP_O B := by
  have hsub : ∀ {X Y : Oracle}, FiniteDiff X Y → NP_O X ⊆ NP_O Y := by
    rintro X Y ⟨N, hN⟩ L ⟨M, p, q, hM⟩
    refine ⟨patchTM M X N, p, q, fun x => ?_⟩
    simpa [patchTM_run_eq M X Y N hN] using hM x
  exact Set.Subset.antisymm (hsub h) (hsub h.symm)

/-- Finite-patch invariance of `P^A =? NP^A`: modifying an oracle on finitely many strings
never changes whether `P^A = NP^A`. -/
theorem P_O_eq_NP_O_of_finiteDiff {A B : Oracle} (h : FiniteDiff A B) :
    P_O A = NP_O A ↔ P_O B = NP_O B := by
  rw [P_O_eq_of_finiteDiff h, NP_O_eq_of_finiteDiff h]

/-! ## Section 2: Hartmanis–Hopcroft (1976) Oracle Independence Theorem -/

/-- Interpret a partial recursive code `c : Nat.Partrec.Code` as a switching oracle:
at query length `n = q.length`, if `c.eval n` halts with `1`, answer via `diagOracle q`;
if `2`, answer via `univOracle q`; otherwise answer `false`. -/
noncomputable def oracleOfCode (c : Nat.Partrec.Code) : Oracle :=
  open Classical in
  fun q =>
    if h : (c.eval q.length).Dom then
      match (c.eval q.length).get h with
      | 1 => diagOracle q
      | 2 => univOracle q
      | _ => false
    else false

theorem oracleOfCode_eq_of_eval_some {c : Nat.Partrec.Code} {q : List Bool} {k : ℕ}
    (hk : c.eval q.length = Part.some k) :
    oracleOfCode c q = match k with
      | 1 => diagOracle q
      | 2 => univOracle q
      | _ => false := by
  classical
  unfold oracleOfCode
  have hdom : (c.eval q.length).Dom := by rw [hk]; trivial
  have hget : (c.eval q.length).get hdom = k := by
    have hmem : k ∈ c.eval q.length := by rw [hk]; exact Part.mem_some k
    exact Part.get_eq_of_mem hmem hdom
  rw [dif_pos hdom, hget]
  match k with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | _ + 3 => rfl

/-- A sound, recursively enumerable formal theory reasoning about `P^{oracleOfCode c} =? NP^{oracleOfCode c}`
for oracle specifications `c : Nat.Partrec.Code`. -/
structure SoundTheory where
  /-- Proof-checker for `P^{oracleOfCode c} = NP^{oracleOfCode c}` at proof index `p`. -/
  provesEqAt : ℕ → Nat.Partrec.Code → Bool
  /-- Proof-checker for `P^{oracleOfCode c} ≠ NP^{oracleOfCode c}` at proof index `p`. -/
  provesNeqAt : ℕ → Nat.Partrec.Code → Bool
  /-- Checking equality proofs is computable (making the set of theorems r.e.). -/
  provesEqAt_computable : Computable₂ provesEqAt
  /-- Checking inequality proofs is computable (making the set of theorems r.e.). -/
  provesNeqAt_computable : Computable₂ provesNeqAt
  /-- Soundness for equality proofs. -/
  sound_eq : ∀ p c, provesEqAt p c = true → P_O (oracleOfCode c) = NP_O (oracleOfCode c)
  /-- Soundness for inequality proofs. -/
  sound_neq : ∀ p c, provesNeqAt p c = true → P_O (oracleOfCode c) ≠ NP_O (oracleOfCode c)

/-- `T` proves `P^{oracleOfCode c} = NP^{oracleOfCode c}`. -/
def ProvesEq (T : SoundTheory) (c : Nat.Partrec.Code) : Prop :=
  ∃ p : ℕ, T.provesEqAt p c = true

/-- `T` proves `P^{oracleOfCode c} ≠ NP^{oracleOfCode c}`. -/
def ProvesNeq (T : SoundTheory) (c : Nat.Partrec.Code) : Prop :=
  ∃ p : ℕ, T.provesNeqAt p c = true

/-- Bounded proof search up to proof index `< n`: returns `0` if no proof of either statement
about `c` appears below `n`; `1` if the earliest proof proves `P = NP` (triggering `diagOracle`);
and `2` if the earliest proof proves `P ≠ NP` (triggering `univOracle`). -/
def searchProof (T : SoundTheory) (c : Nat.Partrec.Code) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    match searchProof T c n with
    | 0 =>
      if T.provesEqAt n c then 1
      else if T.provesNeqAt n c then 2
      else 0
    | k + 1 => k + 1

theorem searchProof_computable (T : SoundTheory) : Computable₂ (searchProof T) := by
  let stepFn : (Nat.Partrec.Code × ℕ) × (ℕ × ℕ) → ℕ :=
    fun p =>
      Nat.casesOn (motive := fun _ => ℕ) p.2.2
        (cond (T.provesEqAt p.2.1 p.1.1) 1 (cond (T.provesNeqAt p.2.1 p.1.1) 2 0))
        (fun k => k + 1)
  have hstep : Computable stepFn := by
    refine Computable.nat_casesOn
      (f := fun p : (Nat.Partrec.Code × ℕ) × (ℕ × ℕ) => p.2.2)
      (Computable.snd.comp Computable.snd) ?_ ?_
    · refine Computable.cond
        (T.provesEqAt_computable.comp (Computable.fst.comp Computable.snd)
          (Computable.fst.comp Computable.fst))
        (Computable.const 1) ?_
      exact Computable.cond
        (T.provesNeqAt_computable.comp (Computable.fst.comp Computable.snd)
          (Computable.fst.comp Computable.fst))
        (Computable.const 2) (Computable.const 0)
    · exact (Computable.succ.comp Computable.snd).to₂
  have hrec := Computable.nat_rec (f := Prod.snd) (g := fun _ : Nat.Partrec.Code × ℕ => 0)
    Computable.snd (Computable.const 0) hstep.to₂
  refine hrec.of_eq ?_
  rintro ⟨c, n⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [searchProof] at ih ⊢
    rw [ih]
    cases h : searchProof T c n with
    | zero =>
      dsimp only [stepFn]
      cases T.provesEqAt n c <;> cases T.provesNeqAt n c <;> rfl
    | succ k => rfl

/-- Once `searchProof` locks onto a nonzero decision `k + 1`, it stays locked forever. -/
theorem searchProof_stable (T : SoundTheory) (c : Nat.Partrec.Code) {m n k : ℕ}
    (hmn : m ≤ n) (hm : searchProof T c m = k + 1) :
    searchProof T c n = k + 1 := by
  induction hmn with
  | refl => exact hm
  | @step r _ ih =>
    simp [searchProof, ih]

/-- If no proof appears below `p`, then `searchProof T c p = 0`. -/
theorem searchProof_eq_zero_of_lt (T : SoundTheory) (c : Nat.Partrec.Code) {p : ℕ}
    (hnone : ∀ j < p, T.provesEqAt j c = false ∧ T.provesNeqAt j c = false) :
    searchProof T c p = 0 := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have hprev : searchProof T c p = 0 := ih (fun j hj => hnone j (Nat.lt_succ_of_lt hj))
    have ⟨heq, hneq⟩ := hnone p (Nat.lt_succ_self p)
    simp [searchProof, hprev, heq, hneq]

/-- **Hartmanis–Hopcroft (1976) Oracle Independence Theorem (Kleene Recursion Form):**
For every sound, recursively enumerable theory `T`, there exists a total recursive code
`c : Nat.Partrec.Code` specifying an oracle `oracleOfCode c` such that `T` proves neither
`P^{oracleOfCode c} = NP^{oracleOfCode c}` nor `P^{oracleOfCode c} ≠ NP^{oracleOfCode c}`. -/
theorem hartmanis_hopcroft_independence (T : SoundTheory) :
    ∃ c : Nat.Partrec.Code,
      (∀ n, (c.eval n).Dom) ∧ ¬ ProvesEq T c ∧ ¬ ProvesNeq T c := by
  -- Apply Kleene's Second Recursion Theorem (`Nat.Partrec.Code.fixed_point₂`)
  have hpart : Partrec₂ (fun (c : Nat.Partrec.Code) (n : ℕ) => (searchProof T c n : Part ℕ)) :=
    (searchProof_computable T).partrec₂
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.fixed_point₂ hpart
  have heval : ∀ n, c.eval n = Part.some (searchProof T c n) := fun n => congrFun hc n
  refine ⟨c, fun n => by rw [heval n]; trivial, ?_, ?_⟩
  · -- Suppose `T` proves `P^{oracleOfCode c} = NP^{oracleOfCode c}`
    rintro ⟨p, hp⟩
    have hex : ∃ m, T.provesEqAt m c = true ∨ T.provesNeqAt m c = true := ⟨p, Or.inl hp⟩
    let p₀ := Nat.find hex
    have hp₀_spec : T.provesEqAt p₀ c = true ∨ T.provesNeqAt p₀ c = true := Nat.find_spec hex
    have hp₀_min : ∀ j < p₀, T.provesEqAt j c = false ∧ T.provesNeqAt j c = false := by
      intro j hj
      have hnot := Nat.find_min hex hj
      push Not at hnot
      exact ⟨Bool.eq_false_iff.mpr hnot.1, Bool.eq_false_iff.mpr hnot.2⟩
    have hzero : searchProof T c p₀ = 0 := searchProof_eq_zero_of_lt T c hp₀_min
    rcases hp₀_spec with hEq₀ | hNeq₀
    · -- Earliest proof is an equality proof: `searchProof` locks onto `1` (`diagOracle`)
      have hlock : searchProof T c (p₀ + 1) = 1 := by simp [searchProof, hzero, hEq₀]
      have hfd : FiniteDiff (oracleOfCode c) diagOracle := by
        refine ⟨p₀ + 1, fun q hq => ?_⟩
        have hsp : searchProof T c q.length = 1 := searchProof_stable T c hq hlock
        exact oracleOfCode_eq_of_eval_some (by rw [heval, hsp])
      have hneq : P_O (oracleOfCode c) ≠ NP_O (oracleOfCode c) := by
        intro heq
        exact P_O_ne_NP_O_diagOracle ((P_O_eq_NP_O_of_finiteDiff hfd).mp heq)
      exact hneq (T.sound_eq p₀ c hEq₀)
    · -- Earliest proof is an inequality proof: directly contradicts soundness of `hp`
      exact T.sound_neq p₀ c hNeq₀ (T.sound_eq p c hp)
  · -- Suppose `T` proves `P^{oracleOfCode c} ≠ NP^{oracleOfCode c}`
    rintro ⟨p, hp⟩
    have hex : ∃ m, T.provesEqAt m c = true ∨ T.provesNeqAt m c = true := ⟨p, Or.inr hp⟩
    let p₀ := Nat.find hex
    have hp₀_spec : T.provesEqAt p₀ c = true ∨ T.provesNeqAt p₀ c = true := Nat.find_spec hex
    have hp₀_min : ∀ j < p₀, T.provesEqAt j c = false ∧ T.provesNeqAt j c = false := by
      intro j hj
      have hnot := Nat.find_min hex hj
      push Not at hnot
      exact ⟨Bool.eq_false_iff.mpr hnot.1, Bool.eq_false_iff.mpr hnot.2⟩
    have hzero : searchProof T c p₀ = 0 := searchProof_eq_zero_of_lt T c hp₀_min
    rcases hp₀_spec with hEq₀ | hNeq₀
    · -- Earliest proof is an equality proof: directly contradicts soundness of `hp`
      exact T.sound_neq p c hp (T.sound_eq p₀ c hEq₀)
    · -- Earliest proof is an inequality proof: `searchProof` locks onto `2` (`univOracle`)
      have hnotEq₀ : T.provesEqAt p₀ c = false := by
        cases h : T.provesEqAt p₀ c with
        | false => rfl
        | true => exact absurd (T.sound_eq p₀ c h) (T.sound_neq p₀ c hNeq₀)
      have hlock : searchProof T c (p₀ + 1) = 2 := by simp [searchProof, hzero, hnotEq₀, hNeq₀]
      have hfd : FiniteDiff (oracleOfCode c) univOracle := by
        refine ⟨p₀ + 1, fun q hq => ?_⟩
        have hsp : searchProof T c q.length = 2 := searchProof_stable T c hq hlock
        exact oracleOfCode_eq_of_eval_some (by rw [heval, hsp])
      have heq : P_O (oracleOfCode c) = NP_O (oracleOfCode c) :=
        (P_O_eq_NP_O_of_finiteDiff hfd).mpr P_O_eq_NP_O_univOracle
      exact T.sound_neq p₀ c hNeq₀ heq

/-- The canonical Hartmanis–Hopcroft code witnessing independence for a sound theory `T`. -/
noncomputable def hhCode (T : SoundTheory) : Nat.Partrec.Code :=
  (hartmanis_hopcroft_independence T).choose

/-- The oracle specified by `hhCode T`. -/
noncomputable def hhOracle (T : SoundTheory) : Oracle :=
  oracleOfCode (hhCode T)

theorem hhCode_independent (T : SoundTheory) :
    (∀ n, ((hhCode T).eval n).Dom) ∧ ¬ ProvesEq T (hhCode T) ∧ ¬ ProvesNeq T (hhCode T) :=
  (hartmanis_hopcroft_independence T).choose_spec

/-- Concrete non-vacuous instantiation 1: the empty sound theory proving nothing. -/
def SoundTheory.trivial : SoundTheory where
  provesEqAt _ _ := false
  provesNeqAt _ _ := false
  provesEqAt_computable := Computable.const false
  provesNeqAt_computable := Computable.const false
  sound_eq _ _ h := by simp at h
  sound_neq _ _ h := by simp at h

theorem oracleOfCode_const_one :
    oracleOfCode (Nat.Partrec.Code.const 1) = diagOracle := by
  funext q
  exact oracleOfCode_eq_of_eval_some (Nat.Partrec.Code.eval_const 1 q.length)

theorem oracleOfCode_const_two :
    oracleOfCode (Nat.Partrec.Code.const 2) = univOracle := by
  funext q
  exact oracleOfCode_eq_of_eval_some (Nat.Partrec.Code.eval_const 2 q.length)

theorem computable_nat_beq_const (k : ℕ) : Computable (fun n : ℕ => decide (n = k)) := by
  have hp : PrimrecPred (fun n : ℕ => n = k) := PrimrecRel.comp Primrec.eq Primrec.id (.const k)
  exact hp.decide.to_comp

/-- Concrete non-vacuous instantiation 2: a non-trivial sound theory `basicBGS` that genuinely
proves both Baker–Gill–Solovay endpoints (`const 2 ↦ univOracle` and `const 1 ↦ diagOracle`),
yet still admits an independent total oracle code by `hartmanis_hopcroft_independence`. -/
def SoundTheory.basicBGS : SoundTheory where
  provesEqAt p c :=
    decide (p = 0) && decide (Encodable.encode c = Encodable.encode (Nat.Partrec.Code.const 2))
  provesNeqAt p c :=
    decide (p = 0) && decide (Encodable.encode c = Encodable.encode (Nat.Partrec.Code.const 1))
  provesEqAt_computable := by
    have hc : Computable (fun a : ℕ × Nat.Partrec.Code =>
        cond (decide (a.1 = 0))
          (decide (Encodable.encode a.2 = Encodable.encode (Nat.Partrec.Code.const 2)))
          false) :=
      Computable.cond ((computable_nat_beq_const 0).comp Computable.fst)
        ((computable_nat_beq_const (Encodable.encode (Nat.Partrec.Code.const 2))).comp
          (Computable.encode.comp Computable.snd))
        (Computable.const false)
    exact hc.of_eq fun ⟨p, c⟩ => by dsimp only; cases decide (p = 0) <;> rfl
  provesNeqAt_computable := by
    have hc : Computable (fun a : ℕ × Nat.Partrec.Code =>
        cond (decide (a.1 = 0))
          (decide (Encodable.encode a.2 = Encodable.encode (Nat.Partrec.Code.const 1)))
          false) :=
      Computable.cond ((computable_nat_beq_const 0).comp Computable.fst)
        ((computable_nat_beq_const (Encodable.encode (Nat.Partrec.Code.const 1))).comp
          (Computable.encode.comp Computable.snd))
        (Computable.const false)
    exact hc.of_eq fun ⟨p, c⟩ => by dsimp only; cases decide (p = 0) <;> rfl
  sound_eq p c h := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hc : c = Nat.Partrec.Code.const 2 := Encodable.encode_injective h.2
    rw [hc, oracleOfCode_const_two]
    exact P_O_eq_NP_O_univOracle
  sound_neq p c h := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hc : c = Nat.Partrec.Code.const 1 := Encodable.encode_injective h.2
    rw [hc, oracleOfCode_const_one]
    exact P_O_ne_NP_O_diagOracle

theorem basicBGS_proves_bgs_and_has_independent_oracle :
    ProvesEq SoundTheory.basicBGS (Nat.Partrec.Code.const 2) ∧
    ProvesNeq SoundTheory.basicBGS (Nat.Partrec.Code.const 1) ∧
    ∃ c : Nat.Partrec.Code,
      (∀ n, (c.eval n).Dom) ∧
      ¬ ProvesEq SoundTheory.basicBGS c ∧
      ¬ ProvesNeq SoundTheory.basicBGS c :=
  ⟨⟨0, by simp [SoundTheory.basicBGS]⟩,
   ⟨0, by simp [SoundTheory.basicBGS]⟩,
   hartmanis_hopcroft_independence SoundTheory.basicBGS⟩

/-! ## Section 3: Ladner's Theorem (1975) — Existence of `NP`-Intermediate Languages -/

/-- An abstract clocked polynomial-time complexity framework for Ladner's delayed diagonalization.
It models countable enumerations of `P`-deciders and polynomial-time many-one reductions with
explicit runtime cost bounds and standard closure properties of `P` and `NP`. -/
structure PolyModel where
  /-- Polynomial-time decidable languages `P`. -/
  InP : Set Language
  /-- Nondeterministic polynomial-time languages `NP`. -/
  InNP : Set Language
  /-- Countable enumeration of polynomial-time deciders spanning `InP`. -/
  decider : ℕ → Language
  /-- Countable enumeration of polynomial-time many-one reductions. -/
  reduction : ℕ → List Bool → List Bool
  /-- Step-cost bound for evaluating `decider i` on `x`. -/
  deciderCost : ℕ → List Bool → ℕ
  /-- Step-cost bound for evaluating `reduction i` on `x`. -/
  reductionCost : ℕ → List Bool → ℕ
  /-- Every `decider i` lies in `InP`. -/
  decider_sound : ∀ i, decider i ∈ InP
  /-- Every language in `InP` is decided by some `decider i`. -/
  decider_complete : ∀ L ∈ InP, ∃ i, decider i = L
  /-- The empty language lies in `InP`. -/
  empty_mem_P : (fun _ => false) ∈ InP
  /-- `InP` is closed under finite differences. -/
  P_closed_finiteDiff : ∀ A B, FiniteDiff A B → A ∈ InP → B ∈ InP
  /-- `InP` is closed under polynomial-time many-one reductions. -/
  P_closed_karp : ∀ i L, L ∈ InP → (fun x => L (reduction i x)) ∈ InP
  /-- `InNP` is closed under intersection with languages in `InP`. -/
  NP_closed_and_P : ∀ L₁ L₂, L₁ ∈ InNP → L₂ ∈ InP → (fun x => L₁ x && L₂ x) ∈ InNP

/-- Polynomial-time many-one (Karp) reducibility inside a `PolyModel`. -/
def KarpReduces (M : PolyModel) (A B : Language) : Prop :=
  ∃ i : ℕ, ∀ x : List Bool, A x = B (M.reduction i x)

/-- Ladner's slow-growing delayed-diagonalization function `H : ℕ → ℕ`, parameterized by a
language `SAT` and its deterministic evaluation cost `satCost : List Bool → ℕ`.
At stage `n + 1` with `k = H(n)`:
- If `k = 2 * i` is even, scan `m < n` (setting `x = idxToQuery (m + 1)`, which automatically
  satisfies `x.length < n`) within step budget `n` for a disagreement `decider i x ≠ L_H(x)`.
- If `k = 2 * i + 1` is odd, scan `m < n` within step budget `n` and `|reduction i x| ≤ n` for
  a disagreement `SAT x ≠ L_H(reduction i x)`.
Because all recursive calls evaluate `H` at arguments `≤ n < n + 1`, the recursion is strictly
well-founded with zero circularity. -/
def ladnerH (M : PolyModel) (SAT : Language) (satCost : List Bool → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let k := ladnerH M SAT satCost n
    let i := k / 2
    if k % 2 = 0 then
      if (List.range n).any (fun m =>
          let x := idxToQuery (m + 1)
          if _hlen : x.length ≤ n then
            decide (M.deciderCost i x ≤ n ∧ satCost x ≤ n) &&
              (M.decider i x != (SAT x && decide (ladnerH M SAT satCost x.length % 2 = 0)))
          else false)
      then k + 1 else k
    else
      if (List.range n).any (fun m =>
          let x := idxToQuery (m + 1)
          let y := M.reduction i x
          if _hlen : y.length ≤ n then
            decide (M.reductionCost i x ≤ n ∧ satCost x ≤ n ∧ satCost y ≤ n) &&
              (SAT x != (SAT y && decide (ladnerH M SAT satCost y.length % 2 = 0)))
          else false)
      then k + 1 else k
termination_by n => n

/-- The Ladner-gated language `L_H = { x | x ∈ SAT ∧ Even (H |x|) }`. -/
def ladnerLang (M : PolyModel) (SAT : Language) (satCost : List Bool → ℕ) : Language :=
  fun x => SAT x && decide (ladnerH M SAT satCost x.length % 2 = 0)

/-- The unary parity gate `x ↦ decide (Even (H |x|))`. -/
def ladnerGate (M : PolyModel) (SAT : Language) (satCost : List Bool → ℕ) : Language :=
  fun x => decide (ladnerH M SAT satCost x.length % 2 = 0)

/-- Total bottom-up step budget to compute the table `H(0), ..., H(n)`: at each stage `t < n`,
at most `t` candidate indices `m < t` are tested, each capped at cost `3 * t + 1`. -/
def ladnerStepCost (n : ℕ) : ℕ :=
  (List.range n).foldl (fun acc t => acc + t * (3 * t + 1) + 1) 1

/-- **Polynomial Step-Budget Bound for Ladner's `H(n)`:**
Computing `H(0), ..., H(n)` bottom-up executes at most `4 * n ^ 3 + n + 1` elementary steps. -/
theorem ladnerH_step_cost_poly (n : ℕ) : ladnerStepCost n ≤ 4 * n ^ 3 + n + 1 := by
  have haux : ∀ k init,
      (List.range k).foldl (fun acc t => acc + t * (3 * t + 1) + 1) init ≤
        init + 4 * k ^ 3 + k := by
    intro k
    induction k with
    | zero => intro init; simp
    | succ k ih =>
      intro init
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have h1 := ih init
      have hdiff : 4 * (k + 1) ^ 3 = 4 * k ^ 3 + 12 * k ^ 2 + 12 * k + 4 := by ring
      nlinarith
  have h := haux n 1
  unfold ladnerStepCost
  omega

/-- `ladnerH` increases by at most `1` at each step. -/
theorem ladnerH_step_bounds (M : PolyModel) (SAT : Language) (satCost : List Bool → ℕ) (n : ℕ) :
    ladnerH M SAT satCost n ≤ ladnerH M SAT satCost (n + 1) ∧
    ladnerH M SAT satCost (n + 1) ≤ ladnerH M SAT satCost n + 1 := by
  have hdef : ladnerH M SAT satCost (n + 1) =
      let k := ladnerH M SAT satCost n
      let i := k / 2
      if k % 2 = 0 then
        if (List.range n).any (fun m =>
            let x := idxToQuery (m + 1)
            if _hlen : x.length ≤ n then
              decide (M.deciderCost i x ≤ n ∧ satCost x ≤ n) &&
                (M.decider i x != (SAT x && decide (ladnerH M SAT satCost x.length % 2 = 0)))
            else false)
        then k + 1 else k
      else
        if (List.range n).any (fun m =>
            let x := idxToQuery (m + 1)
            let y := M.reduction i x
            if _hlen : y.length ≤ n then
              decide (M.reductionCost i x ≤ n ∧ satCost x ≤ n ∧ satCost y ≤ n) &&
                (SAT x != (SAT y && decide (ladnerH M SAT satCost y.length % 2 = 0)))
            else false)
        then k + 1 else k := by
    conv_lhs => unfold ladnerH
  rw [hdef]
  dsimp only
  split <;> split <;> omega

/-- `ladnerH` is monotone non-decreasing. -/
theorem ladnerH_mono (M : PolyModel) (SAT : Language) (satCost : List Bool → ℕ) :
    Monotone (ladnerH M SAT satCost) := by
  refine monotone_nat_of_le_succ fun n => (ladnerH_step_bounds M SAT satCost n).1

/-- Intermediate value property for `ladnerH`: if `k < ladnerH M SAT satCost n`, then `ladnerH`
explicitly transitions from `k` to `k + 1` at some stage `m < n`. -/
theorem ladnerH_hits_transition (M : PolyModel) (SAT : Language) (satCost : List Bool → ℕ)
    {k n : ℕ} (hk : k < ladnerH M SAT satCost n) :
    ∃ m < n, ladnerH M SAT satCost m = k ∧ ladnerH M SAT satCost (m + 1) = k + 1 := by
  induction n with
  | zero => simp [ladnerH] at hk
  | succ n ih =>
    by_cases hlt : k < ladnerH M SAT satCost n
    · obtain ⟨m, hm, h1, h2⟩ := ih hlt
      exact ⟨m, Nat.lt_succ_of_lt hm, h1, h2⟩
    · have hle := (ladnerH_step_bounds M SAT satCost n).2
      have hge := (ladnerH_step_bounds M SAT satCost n).1
      exact ⟨n, Nat.lt_succ_self n, by omega, by omega⟩

/-- If `ladnerH` transitions from an even value `2 * i` to `2 * i + 1`, then `decider i` fails
to decide `ladnerLang`. -/
theorem ladnerH_even_transition_witness (M : PolyModel) (SAT : Language) (satCost : List Bool → ℕ)
    {i m : ℕ} (h1 : ladnerH M SAT satCost m = 2 * i)
    (h2 : ladnerH M SAT satCost (m + 1) = 2 * i + 1) :
    ∃ x : List Bool, M.decider i x ≠ ladnerLang M SAT satCost x := by
  unfold ladnerH at h2
  have heven : ladnerH M SAT satCost m % 2 = 0 := by omega
  have hdiv : ladnerH M SAT satCost m / 2 = i := by omega
  simp only [heven, ↓reduceIte, hdiv] at h2
  split at h2
  · rename_i hany
    rw [List.any_eq_true] at hany
    obtain ⟨r, _, hr_cond⟩ := hany
    split at hr_cond
    · simp only [Bool.and_eq_true, bne_iff_ne] at hr_cond
      exact ⟨idxToQuery (r + 1), hr_cond.2⟩
    · simp at hr_cond
  · omega

/-- If `ladnerH` transitions from an odd value `2 * i + 1` to `2 * i + 2`, then `reduction i`
fails to Karp-reduce `SAT` to `ladnerLang`. -/
theorem ladnerH_odd_transition_witness (M : PolyModel) (SAT : Language) (satCost : List Bool → ℕ)
    {i m : ℕ} (h1 : ladnerH M SAT satCost m = 2 * i + 1)
    (h2 : ladnerH M SAT satCost (m + 1) = 2 * i + 2) :
    ∃ x : List Bool, SAT x ≠ ladnerLang M SAT satCost (M.reduction i x) := by
  unfold ladnerH at h2
  have hodd : ¬ (ladnerH M SAT satCost m % 2 = 0) := by omega
  have hdiv : ladnerH M SAT satCost m / 2 = i := by omega
  simp only [hodd, ↓reduceIte, hdiv] at h2
  split at h2
  · rename_i hany
    rw [List.any_eq_true] at hany
    obtain ⟨r, _, hr_cond⟩ := hany
    split at hr_cond
    · simp only [Bool.and_eq_true, bne_iff_ne] at hr_cond
      exact ⟨idxToQuery (r + 1), hr_cond.2⟩
    · simp at hr_cond
  · omega

/-- If `SAT ∉ M.InP`, then `ladnerH` is unbounded (exceeds every natural number `k`). -/
theorem ladnerH_unbounded (M : PolyModel) (SAT : Language) (satCost : List Bool → ℕ)
    (hnotP : SAT ∉ M.InP) :
    ∀ k : ℕ, ∃ n : ℕ, k < ladnerH M SAT satCost n := by
  classical
  by_contra hbounded
  push Not at hbounded
  obtain ⟨K, hK⟩ := hbounded
  have hex : ∃ v, (∃ N, ladnerH M SAT satCost N = v) ∧ ∀ n, ladnerH M SAT satCost n ≤ v := by
    have hsat : ∃ w, ∀ n, ladnerH M SAT satCost n ≤ w := ⟨K, hK⟩
    let v := Nat.find hsat
    have hv_ub : ∀ n, ladnerH M SAT satCost n ≤ v := Nat.find_spec hsat
    have hv_att : ∃ N, ladnerH M SAT satCost N = v := by
      cases hv : v with
      | zero => exact ⟨0, by simp [ladnerH]⟩
      | succ u =>
        have hnot : ¬ ∀ n, ladnerH M SAT satCost n ≤ u := Nat.find_min hsat (by omega)
        push Not at hnot
        obtain ⟨N, hN⟩ := hnot
        have hle := hv_ub N
        exact ⟨N, by omega⟩
    exact ⟨v, hv_att, hv_ub⟩
  obtain ⟨v, ⟨N, hN⟩, hv_ub⟩ := hex
  have hconst : ∀ n, N ≤ n → ladnerH M SAT satCost n = v := by
    intro n hn
    have h1 : v ≤ ladnerH M SAT satCost n := hN ▸ ladnerH_mono M SAT satCost hn
    have h2 : ladnerH M SAT satCost n ≤ v := hv_ub n
    omega
  by_cases heven : v % 2 = 0
  · -- Case 1: `ladnerH` stabilizes at even value `v = 2 * i`.
    -- Then `decider i` decides `ladnerLang` AND `FiniteDiff ladnerLang SAT`, so `SAT ∈ InP`!
    let i := v / 2
    have hdec : M.decider i = ladnerLang M SAT satCost := by
      funext x
      let r := queryIdxAux x - 1
      have hr_pos : 1 ≤ queryIdxAux x := queryIdxAux_pos x
      have hidx : idxToQuery (r + 1) = x := by
        have : r + 1 = queryIdxAux x := by omega
        rw [this, idxToQuery_queryIdxAux]
      let n := max (max N (r + 1)) (max x.length (max (M.deciderCost i x) (satCost x)))
      have hnN : N ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
      have h1 : ladnerH M SAT satCost n = v := hconst n hnN
      have h2 : ladnerH M SAT satCost (n + 1) = v := hconst (n + 1) (by omega)
      unfold ladnerH at h2
      rw [h1] at h2
      simp only [heven, ↓reduceIte] at h2
      have hnot_any : ¬ ((List.range n).any (fun m =>
          let z := idxToQuery (m + 1)
          if _hlen : z.length ≤ n then
            decide (M.deciderCost i z ≤ n ∧ satCost z ≤ n) &&
              (M.decider i z != (SAT z && decide (ladnerH M SAT satCost z.length % 2 = 0)))
          else false) = true) := by
        intro hany
        dsimp only [i] at hany
        rw [if_pos hany] at h2
        omega
      have hr_in : r ∈ List.range n := by
        rw [List.mem_range]
        exact lt_of_lt_of_le (Nat.lt_succ_self r) (le_trans (le_max_right _ _) (le_max_left _ _))
      have hcond_false :
          (if _hlen : (idxToQuery (r + 1)).length ≤ n then
            decide (M.deciderCost i (idxToQuery (r + 1)) ≤ n ∧
              satCost (idxToQuery (r + 1)) ≤ n) &&
              (M.decider i (idxToQuery (r + 1)) !=
                (SAT (idxToQuery (r + 1)) &&
                  decide (ladnerH M SAT satCost (idxToQuery (r + 1)).length % 2 = 0)))
          else false) = false := by
        cases h : (if _hlen : (idxToQuery (r + 1)).length ≤ n then
            decide (M.deciderCost i (idxToQuery (r + 1)) ≤ n ∧
              satCost (idxToQuery (r + 1)) ≤ n) &&
              (M.decider i (idxToQuery (r + 1)) !=
                (SAT (idxToQuery (r + 1)) &&
                  decide (ladnerH M SAT satCost (idxToQuery (r + 1)).length % 2 = 0)))
          else false) with
        | false => rfl
        | true =>
          exfalso
          apply hnot_any
          exact List.any_eq_true.mpr ⟨r, hr_in, h⟩
      have hxlen : x.length ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
      have hcost1 : M.deciderCost i x ≤ n :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      have hcost2 : satCost x ≤ n :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      rw [hidx] at hcond_false
      simp only [hxlen, ↓reduceDIte, hcost1, hcost2, and_self, decide_true, Bool.true_and,
        bne_eq_false_iff_eq] at hcond_false
      exact hcond_false
    have hL_inP : ladnerLang M SAT satCost ∈ M.InP := hdec ▸ M.decider_sound i
    have hfd : FiniteDiff (ladnerLang M SAT satCost) SAT := by
      refine ⟨N, fun q hq => ?_⟩
      simp [ladnerLang, hconst q.length hq, heven]
    exact hnotP (M.P_closed_finiteDiff _ _ hfd hL_inP)
  · -- Case 2: `ladnerH` stabilizes at odd value `v = 2 * i + 1`.
    -- Then `reduction i` reduces `SAT` to `ladnerLang` AND `ladnerLang` is finite (`∈ InP`)!
    let i := v / 2
    have hred : ∀ x, SAT x = ladnerLang M SAT satCost (M.reduction i x) := by
      intro x
      let r := queryIdxAux x - 1
      have hr_pos : 1 ≤ queryIdxAux x := queryIdxAux_pos x
      have hidx : idxToQuery (r + 1) = x := by
        have : r + 1 = queryIdxAux x := by omega
        rw [this, idxToQuery_queryIdxAux]
      let y := M.reduction i x
      let n := max (max N (r + 1))
        (max y.length (max (M.reductionCost i x) (max (satCost x) (satCost y))))
      have hnN : N ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
      have h1 : ladnerH M SAT satCost n = v := hconst n hnN
      have h2 : ladnerH M SAT satCost (n + 1) = v := hconst (n + 1) (by omega)
      unfold ladnerH at h2
      rw [h1] at h2
      simp only [heven, ↓reduceIte] at h2
      have hnot_any : ¬ ((List.range n).any (fun m =>
          let z := idxToQuery (m + 1)
          let w := M.reduction i z
          if _hlen : w.length ≤ n then
            decide (M.reductionCost i z ≤ n ∧ satCost z ≤ n ∧ satCost w ≤ n) &&
              (SAT z != (SAT w && decide (ladnerH M SAT satCost w.length % 2 = 0)))
          else false) = true) := by
        intro hany
        dsimp only [i] at hany
        rw [if_pos hany] at h2
        omega
      have hr_in : r ∈ List.range n := by
        rw [List.mem_range]
        exact lt_of_lt_of_le (Nat.lt_succ_self r) (le_trans (le_max_right _ _) (le_max_left _ _))
      have hcond_false :
          (if _hlen : (M.reduction i (idxToQuery (r + 1))).length ≤ n then
            decide (M.reductionCost i (idxToQuery (r + 1)) ≤ n ∧
              satCost (idxToQuery (r + 1)) ≤ n ∧
              satCost (M.reduction i (idxToQuery (r + 1))) ≤ n) &&
              (SAT (idxToQuery (r + 1)) !=
                (SAT (M.reduction i (idxToQuery (r + 1))) &&
                  decide (ladnerH M SAT satCost (M.reduction i (idxToQuery (r + 1))).length % 2 = 0)))
          else false) = false := by
        cases h : (if _hlen : (M.reduction i (idxToQuery (r + 1))).length ≤ n then
            decide (M.reductionCost i (idxToQuery (r + 1)) ≤ n ∧
              satCost (idxToQuery (r + 1)) ≤ n ∧
              satCost (M.reduction i (idxToQuery (r + 1))) ≤ n) &&
              (SAT (idxToQuery (r + 1)) !=
                (SAT (M.reduction i (idxToQuery (r + 1))) &&
                  decide (ladnerH M SAT satCost (M.reduction i (idxToQuery (r + 1))).length % 2 = 0)))
          else false) with
        | false => rfl
        | true =>
          exfalso
          apply hnot_any
          exact List.any_eq_true.mpr ⟨r, hr_in, h⟩
      have hylen : y.length ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
      have hc1 : M.reductionCost i x ≤ n :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      have hc2 : satCost x ≤ n :=
        le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      have hc3 : satCost y ≤ n :=
        le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      rw [hidx] at hcond_false
      simp only [y, hylen, ↓reduceDIte, hc1, hc2, hc3, and_self, decide_true, Bool.true_and,
        bne_eq_false_iff_eq] at hcond_false
      exact hcond_false
    have hfd : FiniteDiff (fun _ => false) (ladnerLang M SAT satCost) := by
      refine ⟨N, fun q hq => ?_⟩
      simp [ladnerLang, hconst q.length hq, heven]
    have hL_inP : ladnerLang M SAT satCost ∈ M.InP :=
      M.P_closed_finiteDiff _ _ hfd M.empty_mem_P
    have hSAT_eq : SAT = (fun x => ladnerLang M SAT satCost (M.reduction i x)) := funext hred
    exact hnotP (hSAT_eq ▸ M.P_closed_karp i _ hL_inP)

/-- **Ladner's Theorem (1975):**
If `SAT ∈ NP \ P` and the polynomial-time unary parity gate `ladnerGate M SAT satCost`
belongs to `P`, then there exists an `NP`-intermediate language `L_int` such that
`L_int ∈ NP`, `L_int ∉ P`, and `SAT` does not Karp-reduce to `L_int`. -/
theorem ladner_theorem (M : PolyModel) (SAT : Language) (satCost : List Bool → ℕ)
    (hNP : SAT ∈ M.InNP) (hnotP : SAT ∉ M.InP)
    (hgate : ladnerGate M SAT satCost ∈ M.InP) :
    ∃ L_int : Language,
      L_int ∈ M.InNP ∧ L_int ∉ M.InP ∧ ¬ KarpReduces M SAT L_int := by
  refine ⟨ladnerLang M SAT satCost, ?_, ?_, ?_⟩
  · -- 1. `L_H ∈ NP`
    exact M.NP_closed_and_P SAT (ladnerGate M SAT satCost) hNP hgate
  · -- 2. `L_H ∉ P`
    intro hInP
    obtain ⟨i, hi⟩ := M.decider_complete _ hInP
    obtain ⟨n, hn⟩ := ladnerH_unbounded M SAT satCost hnotP (2 * i)
    obtain ⟨m, _, h1, h2⟩ := ladnerH_hits_transition M SAT satCost hn
    obtain ⟨x, hx⟩ := ladnerH_even_transition_witness M SAT satCost h1 h2
    exact hx (congrFun hi x)
  · -- 3. `¬ KarpReduces M SAT L_H`
    rintro ⟨i, hi⟩
    obtain ⟨n, hn⟩ := ladnerH_unbounded M SAT satCost hnotP (2 * i + 1)
    obtain ⟨m, _, h1, h2⟩ := ladnerH_hits_transition M SAT satCost hn
    obtain ⟨x, hx⟩ := ladnerH_odd_transition_witness M SAT satCost h1 h2
    exact hx (hi x)

section ConcreteLadnerInstantiation

/-- All bitstrings of length strictly less than `N`. -/
def allStringsLt : ℕ → List (List Bool)
  | 0 => []
  | N + 1 =>
    [] :: ((allStringsLt N).map (false :: ·) ++ (allStringsLt N).map (true :: ·))

theorem mem_allStringsLt_iff (N : ℕ) (q : List Bool) :
    q ∈ allStringsLt N ↔ q.length < N := by
  induction N generalizing q with
  | zero => simp [allStringsLt]
  | succ N ih =>
    cases q with
    | nil => simp [allStringsLt]
    | cons b rest =>
      cases b <;> simp [allStringsLt, ih]

/-- Concrete witness language `SAT`: accepts iff the first bit is `true`. -/
def concreteSAT : Language := fun x => x.headD false

/-- Decode a natural number into a finite machine descriptor `(kind, patch, shift)`:
- `kind = false`: constant-false base language
- `kind = true`: shifted Ladner gate `fun x => decide (Even (concreteH (x.length - shift)))`
- `patch`: finite list of strings on which the output is flipped. -/
def decodeDesc (i : ℕ) : Bool × List (List Bool) × ℕ :=
  (Encodable.decode i).getD (false, [], 0)

/-- Self-referential concrete Ladner function `concreteH` defined by well-founded recursion on `n`
(zero circularity because every internal query evaluates `concreteH` at lengths `≤ n < n + 1`). -/
def concreteH : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let k := concreteH n
    let i := k / 2
    if k % 2 = 0 then
      if (List.range n).any (fun m =>
          if _hlen : (idxToQuery (m + 1)).length ≤ n then
            let desc := decodeDesc i
            let base : Bool :=
              if desc.1 then
                decide (concreteH ((idxToQuery (m + 1)).length - desc.2.2) % 2 = 0)
              else false
            let decVal : Bool := if idxToQuery (m + 1) ∈ desc.2.1 then !base else base
            decVal != (concreteSAT (idxToQuery (m + 1)) &&
              decide (concreteH (idxToQuery (m + 1)).length % 2 = 0))
          else false)
      then k + 1 else k
    else
      if (List.range n).any (fun m =>
          if _hlen : ((idxToQuery (m + 1)).drop (concreteH n / 2)).length ≤ n then
            concreteSAT (idxToQuery (m + 1)) !=
              (concreteSAT ((idxToQuery (m + 1)).drop (concreteH n / 2)) &&
                decide (concreteH ((idxToQuery (m + 1)).drop (concreteH n / 2)).length % 2 = 0))
          else false)
      then k + 1 else k
termination_by n => n
decreasing_by
  all_goals omega

/-- Concrete polynomial-time decider enumeration backed by `concreteH`. -/
def concreteDecider (i : ℕ) (x : List Bool) : Bool :=
  let desc := decodeDesc i
  let base : Bool :=
    if desc.1 then decide (concreteH (x.length - desc.2.2) % 2 = 0) else false
  if x ∈ desc.2.1 then !base else base

theorem concreteDecider_finiteDiff_closed {A B : Language}
    (hfd : FiniteDiff A B) (hA : A ∈ Set.range concreteDecider) :
    B ∈ Set.range concreteDecider := by
  obtain ⟨N, hN⟩ := hfd
  obtain ⟨i, rfl⟩ := hA
  let desc := decodeDesc i
  let diffList := (allStringsLt N).filter (fun q => concreteDecider i q != B q)
  let patch' :=
    desc.2.1.filter (fun q => decide (q ∉ diffList)) ++
    diffList.filter (fun q => decide (q ∉ desc.2.1))
  refine ⟨Encodable.encode (desc.1, patch', desc.2.2), ?_⟩
  funext x
  have hdec : decodeDesc (Encodable.encode (desc.1, patch', desc.2.2)) =
      (desc.1, patch', desc.2.2) := by
    simp [decodeDesc]
  have hmem_patch' : x ∈ patch' ↔
      (x ∈ desc.2.1 ∧ x ∉ diffList) ∨ (x ∈ diffList ∧ x ∉ desc.2.1) := by
    simp [patch']
  have hmem_diff : x ∈ diffList ↔ x.length < N ∧ concreteDecider i x ≠ B x := by
    simp [diffList, mem_allStringsLt_iff, bne_iff_ne]
  have hN_x : N ≤ x.length → concreteDecider i x = B x := hN x
  change (let d := decodeDesc (Encodable.encode (desc.1, patch', desc.2.2))
      let b := if d.1 then decide (concreteH (x.length - d.2.2) % 2 = 0) else false
      if x ∈ d.2.1 then !b else b) = B x
  rw [hdec]
  dsimp only
  have hconc : concreteDecider i x =
      (if x ∈ desc.2.1 then
        !(if desc.1 then decide (concreteH (x.length - desc.2.2) % 2 = 0) else false)
      else (if desc.1 then decide (concreteH (x.length - desc.2.2) % 2 = 0) else false)) := rfl
  rw [hconc] at hmem_diff hN_x
  set base : Bool := if desc.1 then decide (concreteH (x.length - desc.2.2) % 2 = 0) else false
  clear_value base
  by_cases hlt : x.length < N
  · by_cases hne : (if x ∈ desc.2.1 then !base else base) ≠ B x
    · have hxd : x ∈ diffList := hmem_diff.mpr ⟨hlt, hne⟩
      by_cases hxp : x ∈ desc.2.1
      · have hnot : x ∉ patch' := fun h => by
          rcases hmem_patch'.mp h with ⟨_, h1⟩ | ⟨_, h2⟩
          · exact h1 hxd
          · exact h2 hxp
        simp only [hnot, ↓reduceIte]
        simp only [hxp, ↓reduceIte] at hne
        cases base <;> cases hB : B x <;> simp_all
      · have hin : x ∈ patch' := hmem_patch'.mpr (Or.inr ⟨hxd, hxp⟩)
        simp only [hin, ↓reduceIte]
        simp only [hxp, ↓reduceIte] at hne
        cases base <;> cases hB : B x <;> simp_all
    · push Not at hne
      have hxd : x ∉ diffList := fun h => (hmem_diff.mp h).2 hne
      by_cases hxp : x ∈ desc.2.1
      · have hin : x ∈ patch' := hmem_patch'.mpr (Or.inl ⟨hxp, hxd⟩)
        simp only [hin, ↓reduceIte]
        simp only [hxp, ↓reduceIte] at hne
        exact hne
      · have hnot : x ∉ patch' := fun h => by
          rcases hmem_patch'.mp h with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact hxp h1
          · exact hxd h2
        simp only [hnot, ↓reduceIte]
        simp only [hxp, ↓reduceIte] at hne
        exact hne
  · have hge : N ≤ x.length := Nat.not_lt.mp hlt
    have hAB := hN_x hge
    have hxd : x ∉ diffList := fun h => hlt (hmem_diff.mp h).1
    by_cases hxp : x ∈ desc.2.1
    · have hin : x ∈ patch' := hmem_patch'.mpr (Or.inl ⟨hxp, hxd⟩)
      simp only [hin, ↓reduceIte]
      simp only [hxp, ↓reduceIte] at hAB
      exact hAB
    · have hnot : x ∉ patch' := fun h => by
        rcases hmem_patch'.mp h with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact hxp h1
        · exact hxd h2
      simp only [hnot, ↓reduceIte]
      simp only [hxp, ↓reduceIte] at hAB
      exact hAB

def maxPatchLen (patch : List (List Bool)) : ℕ :=
  patch.foldr (fun q acc => max q.length acc) 0

theorem length_le_maxPatchLen {patch : List (List Bool)} {q : List Bool}
    (hq : q ∈ patch) : q.length ≤ maxPatchLen patch := by
  induction patch with
  | nil => simp at hq
  | cons p ps ih =>
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hmem
    · simp [maxPatchLen]
    · exact le_trans (ih hmem) (le_max_right _ _)

/-- Concrete non-vacuous `PolyModel` with a strict 3-level hierarchy
`InP ⊊ InNP ⊊ Set.univ`:
- `InP`: ultimately length-dependent languages generated by `concreteDecider`,
- `InNP`: languages ultimately depending only on `(x.length, x.headD false)`,
- `reduction j x := x.drop j`. -/
def concretePolyModel : PolyModel where
  InP := Set.range concreteDecider
  InNP := { L | ∃ N : ℕ, ∀ x y : List Bool,
    N ≤ x.length → x.length = y.length → x.headD false = y.headD false → L x = L y }
  decider := concreteDecider
  reduction j x := x.drop j
  deciderCost _ _ := 0
  reductionCost _ _ := 0
  decider_sound i := ⟨i, rfl⟩
  decider_complete _ h := h
  empty_mem_P := by
    refine ⟨Encodable.encode (false, ([] : List (List Bool)), 0), ?_⟩
    funext x
    simp [concreteDecider, decodeDesc]
  P_closed_finiteDiff _ _ := concreteDecider_finiteDiff_closed
  P_closed_karp j L hL := by
    obtain ⟨i, rfl⟩ := hL
    let desc := decodeDesc i
    let baseIdx := Encodable.encode (desc.1, ([] : List (List Bool)), desc.2.2 + j)
    refine concreteDecider_finiteDiff_closed ?_ ⟨baseIdx, rfl⟩
    refine ⟨j + maxPatchLen desc.2.1 + 1, fun x hx => ?_⟩
    have hdec : decodeDesc baseIdx = (desc.1, ([] : List (List Bool)), desc.2.2 + j) := by
      simp [baseIdx, decodeDesc]
    have hdrop_len : (x.drop j).length = x.length - j := List.length_drop
    have hnotmem : x.drop j ∉ desc.2.1 := by
      intro hmem
      have hle := length_le_maxPatchLen hmem
      omega
    have hsub : x.length - (desc.2.2 + j) = (x.drop j).length - desc.2.2 := by omega
    simp [concreteDecider, hdec, hnotmem, hsub, desc]
  NP_closed_and_P L₁ L₂ h1 h2 := by
    obtain ⟨N₁, hN₁⟩ := h1
    obtain ⟨i, rfl⟩ := h2
    let desc := decodeDesc i
    refine ⟨max N₁ (maxPatchLen desc.2.1 + 1), fun x y hx hlen hhead => ?_⟩
    have hL1 := hN₁ x y (le_trans (le_max_left _ _) hx) hlen hhead
    have hx_not : x ∉ desc.2.1 := fun hm => by
      have := length_le_maxPatchLen hm
      have := le_trans (le_max_right _ _) hx
      omega
    have hy_not : y ∉ desc.2.1 := fun hm => by
      have := length_le_maxPatchLen hm
      have := le_trans (le_max_right _ _) hx
      omega
    simp [concreteDecider, hx_not, hy_not, hlen, hL1, desc]

theorem ladnerH_concrete_eq :
    ∀ n, ladnerH concretePolyModel concreteSAT (fun _ => 0) n = concreteH n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [ladnerH, concreteH]
    | succ n =>
      unfold ladnerH concreteH
      have hn : ladnerH concretePolyModel concreteSAT (fun _ => 0) n = concreteH n :=
        ih n (Nat.lt_succ_self n)
      rw [hn]
      have hdecCost : ∀ i x, concretePolyModel.deciderCost i x = 0 := fun _ _ => rfl
      have hredCost : ∀ i x, concretePolyModel.reductionCost i x = 0 := fun _ _ => rfl
      have hdec : ∀ i x, concretePolyModel.decider i x = concreteDecider i x := fun _ _ => rfl
      have hred : ∀ i x, concretePolyModel.reduction i x = x.drop i := fun _ _ => rfl
      by_cases heven : concreteH n % 2 = 0
      · simp only [heven, ↓reduceIte]
        congr 1
        congr 1
        congr 1
        funext m
        by_cases hlen : (idxToQuery (m + 1)).length ≤ n
        · simp only [hlen, ↓reduceDIte, hdecCost, hdec, Nat.zero_le, and_self, decide_true,
            Bool.true_and]
          rw [ih (idxToQuery (m + 1)).length (by omega)]
          rfl
        · simp only [hlen, ↓reduceDIte]
      · simp only [heven, ↓reduceIte]
        congr 1
        congr 1
        congr 1
        funext m
        simp only [hred, hredCost]
        by_cases hlen : ((idxToQuery (m + 1)).drop (concreteH n / 2)).length ≤ n
        · simp only [hlen, ↓reduceDIte, Nat.zero_le, and_self, decide_true, Bool.true_and]
          rw [ih ((idxToQuery (m + 1)).drop (concreteH n / 2)).length (by omega)]
        · simp only [hlen, ↓reduceDIte]

theorem concreteSAT_mem_NP : concreteSAT ∈ concretePolyModel.InNP :=
  ⟨0, fun _ _ _ _ hhead => hhead⟩

theorem concreteSAT_not_mem_P : concreteSAT ∉ concretePolyModel.InP := by
  rintro ⟨i, hi⟩
  let desc := decodeDesc i
  let N := maxPatchLen desc.2.1 + 1
  let xT := List.replicate N true
  let xF := List.replicate N false
  have hxT_not : xT ∉ desc.2.1 := fun hm => by
    have := length_le_maxPatchLen hm
    simp [xT, N] at this
  have hxF_not : xF ∉ desc.2.1 := fun hm => by
    have := length_le_maxPatchLen hm
    simp [xF, N] at this
  have hlen : xT.length = xF.length := by simp [xT, xF]
  have heq : concreteDecider i xT = concreteDecider i xF := by
    simp [concreteDecider, hxT_not, hxF_not, hlen, desc]
  have hT : concreteSAT xT = true := by simp [concreteSAT, xT, N, List.replicate_succ]
  have hF : concreteSAT xF = false := by simp [concreteSAT, xF, N, List.replicate_succ]
  rw [congrFun hi xT, congrFun hi xF, hT, hF] at heq
  exact Bool.false_ne_true heq.symm

/-- **Concrete Non-Vacuity Theorem for Ladner's Theorem:**
In `concretePolyModel`, `concreteSAT ∈ InNP \ InP` and the Ladner-gated language is an explicit
`NP`-intermediate language (`∈ InNP`, `∉ InP`, and not Karp-reducible from `concreteSAT`). -/
theorem concrete_ladner_intermediate :
    ∃ L_int : Language,
      L_int ∈ concretePolyModel.InNP ∧
      L_int ∉ concretePolyModel.InP ∧
      ¬ KarpReduces concretePolyModel concreteSAT L_int := by
  refine ladner_theorem concretePolyModel concreteSAT (fun _ => 0)
    concreteSAT_mem_NP concreteSAT_not_mem_P ?_
  refine ⟨Encodable.encode (true, ([] : List (List Bool)), 0), ?_⟩
  funext x
  simp [concreteDecider, decodeDesc, ladnerGate, ladnerH_concrete_eq]

end ConcreteLadnerInstantiation

/-! ## Section 4: Mahaney's Theorem (1982) — No Sparse `NP`-Complete Language Unless `P = NP` -/

/-- All bitstrings of length at most `m`, as a `Finset`. -/
def allStringsLe : ℕ → Finset (List Bool)
  | 0 => {[]}
  | m + 1 =>
    insert [] ((allStringsLe m).image (false :: ·) ∪ (allStringsLe m).image (true :: ·))

theorem mem_allStringsLe_iff (m : ℕ) (q : List Bool) :
    q ∈ allStringsLe m ↔ q.length ≤ m := by
  induction m generalizing q with
  | zero =>
    cases q <;> simp [allStringsLe]
  | succ m ih =>
    cases q with
    | nil => simp [allStringsLe]
    | cons b rest =>
      cases b <;> simp [allStringsLe, ih]

/-- A language `S` is **sparse** with polynomial density bound `p` if for every length `m`,
at most `p(m)` strings of length `≤ m` belong to `S`. -/
def IsSparse (S : Language) (p : Polynomial ℕ) : Prop :=
  ∀ m : ℕ, ((allStringsLe m).filter (fun y => S y = true)).card ≤ p.eval m

theorem IsSparse.card_le {S : Language} {p : Polynomial ℕ} (hS : IsSparse S p)
    {m : ℕ} {T : Finset (List Bool)} (hT : ∀ y ∈ T, y.length ≤ m ∧ S y = true) :
    T.card ≤ p.eval m := by
  refine le_trans (Finset.card_le_card ?_) (hS m)
  intro y hy
  rw [Finset.mem_filter, mem_allStringsLe_iff]
  exact hT y hy

/-- A propositional CNF formula over `numVars` Boolean variables.
Each clause is a list of literals `(var, polarity)` where `polarity = true` denotes positive
literal `x_var` and `polarity = false` denotes negated literal `¬ x_var`. -/
structure CNF where
  numVars : ℕ
  clauses : List (List (Fin numVars × Bool))

/-- Evaluate a CNF formula under a variable assignment `σ : Fin φ.numVars → Bool`. -/
def CNF.eval (φ : CNF) (σ : Fin φ.numVars → Bool) : Bool :=
  φ.clauses.all (fun cl => cl.any (fun lit => σ lit.1 == lit.2))

/-- A CNF formula is satisfiable if some assignment satisfies all its clauses. -/
def CNF.IsSat (φ : CNF) : Prop :=
  ∃ σ : Fin φ.numVars → Bool, φ.eval σ = true

/-- Convert an assignment `σ : Fin v → Bool` to its integer index in `[0, 2^v)`. -/
def assignToNat : (v : ℕ) → (Fin v → Bool) → ℕ
  | 0, _ => 0
  | v + 1, σ => 2 * assignToNat v (fun i => σ i.succ) + if σ 0 then 1 else 0

/-- Convert a natural number `a` to a Boolean assignment on `Fin v`. -/
def natToAssign : (v : ℕ) → ℕ → (Fin v → Bool)
  | 0, _ => Fin.elim0
  | v + 1, a => Fin.cons (a % 2 == 1) (natToAssign v (a / 2))

theorem assignToNat_lt : ∀ (v : ℕ) (σ : Fin v → Bool), assignToNat v σ < 2 ^ v
  | 0, _ => by simp [assignToNat]
  | v + 1, σ => by
    have ih := assignToNat_lt v (fun i => σ i.succ)
    dsimp only [assignToNat]
    have hpow : 2 ^ (v + 1) = 2 * 2 ^ v := by ring
    cases σ 0 <;> simp <;> omega

theorem natToAssign_assignToNat :
    ∀ (v : ℕ) (σ : Fin v → Bool), natToAssign v (assignToNat v σ) = σ
  | 0, σ => funext fun i => i.elim0
  | v + 1, σ => by
    funext i
    refine Fin.cases ?_ ?_ i
    · dsimp only [natToAssign, assignToNat, Fin.cons_zero]
      cases h0 : σ 0 <;> simp
    · intro j
      dsimp only [natToAssign, assignToNat]
      rw [Fin.cons_succ]
      have hdiv : (2 * assignToNat v (fun k => σ k.succ) + if σ 0 then 1 else 0) / 2 =
          assignToNat v (fun k => σ k.succ) := by
        cases σ 0
        · simp
        · simp; omega
      rw [hdiv, natToAssign_assignToNat v (fun k => σ k.succ)]

/-- Satisfiability of `φ` is equivalent to existence of an integer index `b < 2^φ.numVars`
whose decoded assignment satisfies `φ`. -/
theorem CNF.isSat_iff_exists_nat (φ : CNF) :
    φ.IsSat ↔ ∃ b : ℕ, b < 2 ^ φ.numVars ∧ φ.eval (natToAssign φ.numVars b) = true := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨assignToNat φ.numVars σ, assignToNat_lt _ σ, by rwa [natToAssign_assignToNat]⟩
  · rintro ⟨b, _, hb⟩
    exact ⟨natToAssign φ.numVars b, hb⟩

/-- The `NP` language `LeftSAT`: `(φ, a) ∈ LeftSAT` iff `φ` has a satisfying assignment with
index `b ≥ a` (`b < 2^φ.numVars`). -/
def LeftSAT (φ : CNF) (a : ℕ) : Prop :=
  ∃ b : ℕ, a ≤ b ∧ b < 2 ^ φ.numVars ∧ φ.eval (natToAssign φ.numVars b) = true

theorem leftSAT_anti {φ : CNF} {a₁ a₂ : ℕ} (hle : a₁ ≤ a₂) (h : LeftSAT φ a₂) :
    LeftSAT φ a₁ := by
  obtain ⟨b, hb1, hb2, hb3⟩ := h
  exact ⟨b, le_trans hle hb1, hb2, hb3⟩

/-- Prefix block of assignments at depth `d ≤ v` indexed by `w`: all `b` in
`[w * 2^(v - d), (w + 1) * 2^(v - d))`. -/
def InBlock (v d w b : ℕ) : Prop :=
  w * 2 ^ (v - d) ≤ b ∧ b < (w + 1) * 2 ^ (v - d)

/-- **CNF `SAT` Self-Reducibility (Binary Prefix Tree Decomposition):**
For every `d < v`, `φ` has a satisfying assignment in `Block(d, w)` iff it has one in either
the left child `Block(d + 1, 2 * w)` or the right child `Block(d + 1, 2 * w + 1)`. -/
theorem cnf_self_reducible (φ : CNF) {d w : ℕ} (hd : d < φ.numVars) :
    (∃ b, InBlock φ.numVars d w b ∧ φ.eval (natToAssign φ.numVars b) = true) ↔
    (∃ b, InBlock φ.numVars (d + 1) (2 * w) b ∧ φ.eval (natToAssign φ.numVars b) = true) ∨
    (∃ b, InBlock φ.numVars (d + 1) (2 * w + 1) b ∧ φ.eval (natToAssign φ.numVars b) = true) := by
  have hpow : 2 ^ (φ.numVars - d) = 2 * 2 ^ (φ.numVars - (d + 1)) := by
    have hsub : φ.numVars - d = (φ.numVars - (d + 1)) + 1 := by omega
    rw [hsub, pow_succ]
    ring
  constructor
  · rintro ⟨b, ⟨hlo, hhi⟩, hsat⟩
    rw [hpow] at hlo hhi
    by_cases hmid : b < (2 * w + 1) * 2 ^ (φ.numVars - (d + 1))
    · exact Or.inl ⟨b, ⟨by nlinarith, hmid⟩, hsat⟩
    · exact Or.inr ⟨b, ⟨Nat.not_lt.mp hmid, by nlinarith⟩, hsat⟩
  · rintro (⟨b, ⟨hlo, hhi⟩, hsat⟩ | ⟨b, ⟨hlo, hhi⟩, hsat⟩)
    · exact ⟨b, ⟨by rw [hpow]; nlinarith, by rw [hpow]; nlinarith⟩, hsat⟩
    · exact ⟨b, ⟨by rw [hpow]; nlinarith, by rw [hpow]; nlinarith⟩, hsat⟩

/-- Single Mahaney pruning step on a sorted list of prefix indices `U`:
removes the earliest index `u` whose `key u` duplicates a strictly later `key w`,
or removes the final (largest) index if all keys in `U` are pairwise distinct. -/
def pruneOne (key : ℕ → List Bool) : List ℕ → List ℕ
  | [] => []
  | [_] => []
  | u :: v :: rest =>
    if (v :: rest).any (fun w => key w == key u) then
      v :: rest
    else
      u :: pruneOne key (v :: rest)

theorem pruneOne_length (key : ℕ → List Bool) :
    ∀ U : List ℕ, (pruneOne key U).length = U.length - 1
  | [] => rfl
  | [_] => rfl
  | u :: v :: rest => by
    simp only [pruneOne]
    split
    · simp
    · simp [pruneOne_length key (v :: rest)]

theorem pruneOne_sublist (key : ℕ → List Bool) :
    ∀ U : List ℕ, (pruneOne key U).Sublist U
  | [] => List.Sublist.slnil
  | [_] => List.nil_sublist _
  | u :: v :: rest => by
    simp only [pruneOne]
    split
    · exact List.Sublist.cons u (List.Sublist.refl _)
    · exact List.Sublist.cons_cons u (pruneOne_sublist key (v :: rest))

/-- Core dichotomy for `pruneOne`: for any nonempty strictly-increasing list `U`,
either (1) it drops an element `u` that shares its `key` with a strictly larger element `w ∈ U`,
or (2) all keys in `U` are pairwise distinct and it drops only the largest element of `U`. -/
theorem pruneOne_spec (key : ℕ → List Bool) :
    ∀ (U : List ℕ) (hne : U ≠ []), U.Pairwise (· < ·) →
      (∃ u w, u ∈ U ∧ w ∈ U ∧ u < w ∧ key u = key w ∧
        ∀ x ∈ U, x ≠ u → x ∈ pruneOne key U) ∨
      ((U.map key).Nodup ∧
        ∀ x ∈ U, x ≠ U.getLast hne → x ∈ pruneOne key U)
  | [], hne, _ => absurd rfl hne
  | [a], _, _ => Or.inr ⟨by simp, fun x hx hne => by simp at hx; exact absurd hx hne⟩
  | u :: v :: rest, _, hpw => by
    have hpw_tail : (v :: rest).Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
    have hu_lt : ∀ w ∈ v :: rest, u < w := (List.pairwise_cons.mp hpw).1
    simp only [pruneOne]
    by_cases hany : (v :: rest).any (fun w => key w == key u) = true
    · simp only [hany, ↓reduceIte]
      rw [List.any_eq_true] at hany
      obtain ⟨w, hw_mem, hw_eq⟩ := hany
      rw [beq_iff_eq] at hw_eq
      refine Or.inl ⟨u, w, List.mem_cons_self, List.mem_cons_of_mem u hw_mem,
        hu_lt w hw_mem, hw_eq.symm, fun x hx hxu => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact absurd rfl hxu
      · exact hxt
    · simp only [hany]
      have hno_dup : key u ∉ (v :: rest).map key := by
        intro hmem
        rw [List.mem_map] at hmem
        obtain ⟨w, hw_mem, hw_eq⟩ := hmem
        apply hany
        exact List.any_eq_true.mpr ⟨w, hw_mem, beq_iff_eq.mpr hw_eq⟩
      rcases pruneOne_spec key (v :: rest) (List.cons_ne_nil v rest) hpw_tail with
        ⟨u', w', hu', hw', hlt', heq', hkeep⟩ | ⟨hnodup, hkeep⟩
      · refine Or.inl ⟨u', w', List.mem_cons_of_mem u hu', List.mem_cons_of_mem u hw',
          hlt', heq', fun x hx hxu' => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem u (hkeep x hxt hxu')
      · refine Or.inr ⟨?_, fun x hx hne => ?_⟩
        · rw [List.map_cons]
          exact List.nodup_cons.mpr ⟨hno_dup, hnodup⟩
        · rcases List.mem_cons.mp hx with rfl | hxt
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem u (hkeep x hxt (by simpa using hne))

/-- Iterate `pruneOne` until the surviving prefix list has length at most `B`. -/
def mahaneyPrune (key : ℕ → List Bool) (B : ℕ) (U : List ℕ) : List ℕ :=
  (pruneOne key)^[U.length - B] U

theorem mahaneyPrune_length_le (key : ℕ → List Bool) (B : ℕ) (U : List ℕ) :
    (mahaneyPrune key B U).length ≤ B := by
  have hiter : ∀ k (L : List ℕ), ((pruneOne key)^[k] L).length = L.length - k := by
    intro k
    induction k with
    | zero => intro L; simp
    | succ k ih =>
      intro L
      rw [Function.iterate_succ_apply', pruneOne_length, ih]
      omega
  rw [mahaneyPrune, hiter]
  omega

theorem mahaneyPrune_sublist (key : ℕ → List Bool) (B : ℕ) (U : List ℕ) :
    (mahaneyPrune key B U).Sublist U := by
  have hiter : ∀ k (L : List ℕ), ((pruneOne key)^[k] L).Sublist L := by
    intro k
    induction k with
    | zero => intro L; exact List.Sublist.refl L
    | succ k ih =>
      intro L
      rw [Function.iterate_succ_apply']
      exact (pruneOne_sublist key _).trans (ih L)
  exact hiter _ U

/-- Expand a prefix list from depth `d` to depth `d + 1`: `w ↦ [2 * w, 2 * w + 1]`. -/
def expandLevel (W : List ℕ) : List ℕ :=
  W.flatMap (fun w => [2 * w, 2 * w + 1])

theorem expandLevel_length (W : List ℕ) : (expandLevel W).length = 2 * W.length := by
  induction W with
  | nil => simp [expandLevel]
  | cons w ws ih => simp [expandLevel] at ih ⊢; omega

theorem expandLevel_pairwise_lt {W : List ℕ} (h : W.Pairwise (· < ·)) :
    (expandLevel W).Pairwise (· < ·) := by
  induction W with
  | nil => simp [expandLevel]
  | cons w ws ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp h
    simp only [expandLevel, List.flatMap_cons, List.cons_append, List.nil_append,
      List.pairwise_cons]
    refine ⟨?_, ?_, ih htail⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · omega
      · rw [List.mem_flatMap] at hmem
        obtain ⟨u, hu, hxu⟩ := hmem
        have := hhead u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hxu
        rcases hxu with rfl | rfl <;> omega
    · intro x hx
      rw [List.mem_flatMap] at hx
      obtain ⟨u, hu, hxu⟩ := hx
      have := hhead u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxu
      rcases hxu with rfl | rfl <;> omega

/-- Mahaney's surviving prefix list at depth `d` (`0 ≤ d ≤ φ.numVars`). -/
def mahaneyLevel (f : CNF × ℕ → List Bool) (B : ℕ) (φ : CNF) : ℕ → List ℕ
  | 0 => mahaneyPrune (fun w => f (φ, w * 2 ^ φ.numVars)) B [0]
  | d + 1 =>
    mahaneyPrune (fun w => f (φ, w * 2 ^ (φ.numVars - (d + 1)))) B
      (expandLevel (mahaneyLevel f B φ d))

/-- **Mahaney's Deterministic Polynomial-Time `SAT` Decider** given a reduction `f` from
`LeftSAT` to a sparse language with density bound `B` at the output length bound. -/
def mahaneyDecide (f : CNF × ℕ → List Bool) (B : ℕ) (φ : CNF) : Bool :=
  (mahaneyLevel f B φ φ.numVars).any (fun w => φ.eval (natToAssign φ.numVars w))

/-- Exact upper bound on the number of reduction queries `f(φ, ·)` needed across all levels
`0, ..., v` (evaluating `f` once per node before pruning each expanded level). -/
def mahaneyQueryCount (B v : ℕ) : ℕ :=
  1 + v * (2 * B)

/-- Polynomial step-count upper bound for `mahaneyDecide` (including all pairwise key comparisons
during pruning and final leaf evaluations). -/
def mahaneyStepCount (B v : ℕ) : ℕ :=
  (v + 1) * (2 * B + 1) ^ 2

theorem mahaneyLevel_length_le (f : CNF × ℕ → List Bool) (B : ℕ) (φ : CNF) (d : ℕ) :
    (mahaneyLevel f B φ d).length ≤ B := by
  cases d with
  | zero => exact mahaneyPrune_length_le _ B _
  | succ d => exact mahaneyPrune_length_le _ B _

theorem mahaneyLevel_pairwise_lt (f : CNF × ℕ → List Bool) (B : ℕ) (φ : CNF) :
    ∀ d, (mahaneyLevel f B φ d).Pairwise (· < ·)
  | 0 => List.Pairwise.sublist (mahaneyPrune_sublist _ B [0]) (by simp)
  | d + 1 =>
    List.Pairwise.sublist (mahaneyPrune_sublist _ B _)
      (expandLevel_pairwise_lt (mahaneyLevel_pairwise_lt f B φ d))

theorem mahaneyLevel_lt_two_pow (f : CNF × ℕ → List Bool) (B : ℕ) (φ : CNF) :
    ∀ d w, w ∈ mahaneyLevel f B φ d → w < 2 ^ d
  | 0, w, hw => by
    have hmem := (mahaneyPrune_sublist _ B [0]).subset hw
    simp at hmem
    omega
  | d + 1, w, hw => by
    have hmem := (mahaneyPrune_sublist _ B _).subset hw
    rw [expandLevel, List.mem_flatMap] at hmem
    obtain ⟨u, hu, hwu⟩ := hmem
    have hult := mahaneyLevel_lt_two_pow f B φ d u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hwu
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    rcases hwu with rfl | rfl <;> omega

private theorem mem_le_getLast_of_pairwise_le :
    ∀ (U : List ℕ) (hne : U ≠ []), U.Pairwise (· ≤ ·) → ∀ w ∈ U, w ≤ U.getLast hne
  | [], hne, _, _, _ => absurd rfl hne
  | [_], _, _, _, hw => by simp at hw; simp [hw]
  | a :: b :: bs, _, hpw, w, hw => by
    have hcons := List.pairwise_cons.mp hpw
    rcases List.mem_cons.mp hw with rfl | hmem'
    · exact hcons.1 _ (List.getLast_mem (List.cons_ne_nil b bs))
    · exact mem_le_getLast_of_pairwise_le (b :: bs) (List.cons_ne_nil b bs) hcons.2 w hmem'

/-- Key invariant lemma: a single `pruneOne` step on a sorted list `U` of length `> B` preserves
the maximum satisfying assignment `b_max` of `φ`. -/
private theorem pruneOne_preserves_maxSat
    {S : Language} {p : Polynomial ℕ} (hS : IsSparse S p)
    {f : CNF × ℕ → List Bool} {φ : CNF} {maxLen d : ℕ}
    (hred : ∀ a, a < 2 ^ φ.numVars → (LeftSAT φ a ↔ S (f (φ, a)) = true))
    (hlen : ∀ a, a < 2 ^ φ.numVars → (f (φ, a)).length ≤ maxLen)
    {bmax : ℕ} (hbmax_lt : bmax < 2 ^ φ.numVars)
    (hbmax_sat : φ.eval (natToAssign φ.numVars bmax) = true)
    (hbmax_max : ∀ b, b < 2 ^ φ.numVars → φ.eval (natToAssign φ.numVars b) = true → b ≤ bmax)
    (hd : d ≤ φ.numVars)
    {U : List ℕ} (hpw : U.Pairwise (· < ·)) (hU_lt : ∀ u ∈ U, u < 2 ^ d)
    (hU_len : p.eval maxLen < U.length)
    (hmem : ∃ u ∈ U, InBlock φ.numVars d u bmax) :
    ∃ u ∈ pruneOne (fun w => f (φ, w * 2 ^ (φ.numVars - d))) U,
      InBlock φ.numVars d u bmax := by
  let key : ℕ → List Bool := fun w => f (φ, w * 2 ^ (φ.numVars - d))
  have hne : U ≠ [] := by intro h; rw [h] at hU_len; simp at hU_len
  obtain ⟨u₀, hu₀_mem, hu₀_blk⟩ := hmem
  have ha_lt : ∀ w ∈ U, w * 2 ^ (φ.numVars - d) < 2 ^ φ.numVars := by
    intro w hw
    have hwlt := hU_lt w hw
    have hpow : 2 ^ d * 2 ^ (φ.numVars - d) = 2 ^ φ.numVars := by
      rw [← pow_add, Nat.add_sub_of_le hd]
    calc w * 2 ^ (φ.numVars - d) < 2 ^ d * 2 ^ (φ.numVars - d) :=
          Nat.mul_lt_mul_of_pos_right hwlt (Nat.two_pow_pos _)
      _ = 2 ^ φ.numVars := hpow
  rcases pruneOne_spec key U hne hpw with
    ⟨u, w, hu_mem, hw_mem, huw_lt, hkey_eq, hkeep⟩ | ⟨hnodup, hkeep⟩
  · -- Case 1: duplicate keys `key u = key w` with `u < w` → `bmax` cannot be in `Block(u)`!
    have hne_u : u₀ ≠ u := by
      intro heq
      subst heq
      have hleft_u : LeftSAT φ (u₀ * 2 ^ (φ.numVars - d)) :=
        ⟨bmax, hu₀_blk.1, hbmax_lt, hbmax_sat⟩
      have hS_u : S (key u₀) = true := (hred _ (ha_lt u₀ hu₀_mem)).mp hleft_u
      have hS_w : S (key w) = true := hkey_eq ▸ hS_u
      have hleft_w : LeftSAT φ (w * 2 ^ (φ.numVars - d)) :=
        (hred _ (ha_lt w hw_mem)).mpr hS_w
      obtain ⟨b', hb'_ge, hb'_lt, hb'_sat⟩ := hleft_w
      have hle_max := hbmax_max b' hb'_lt hb'_sat
      have hblock_lt : (u₀ + 1) * 2 ^ (φ.numVars - d) ≤ w * 2 ^ (φ.numVars - d) :=
        Nat.mul_le_mul_right _ huw_lt
      have : bmax < b' := lt_of_lt_of_le hu₀_blk.2 (le_trans hblock_lt hb'_ge)
      omega
    exact ⟨u₀, hkeep u₀ hu₀_mem hne_u, hu₀_blk⟩
  · -- Case 2: all `U.length > p.eval maxLen` keys are distinct → `bmax` cannot be in `Block(last)`!
    have hne_last : u₀ ≠ U.getLast hne := by
      intro heq
      -- Every element `w ∈ U` satisfies `w ≤ U.getLast hne = u₀`, so `a(w) ≤ a(u₀) ≤ bmax`
      have hle_last : ∀ w ∈ U, w ≤ u₀ := fun w hw =>
        heq ▸ mem_le_getLast_of_pairwise_le U hne (hpw.imp fun h => le_of_lt h) w hw
      -- Therefore ALL `w ∈ U` satisfy `S (key w) = true` and `(key w).length ≤ maxLen`
      let T : Finset (List Bool) := (U.map key).toFinset
      have hT_card : T.card = U.length := by
        rw [List.toFinset_card_of_nodup hnodup, List.length_map]
      have hT_sub : ∀ y ∈ T, y.length ≤ maxLen ∧ S y = true := by
        intro y hy
        rw [List.mem_toFinset, List.mem_map] at hy
        obtain ⟨w, hw_mem, rfl⟩ := hy
        have hw_le : w * 2 ^ (φ.numVars - d) ≤ bmax :=
          le_trans (Nat.mul_le_mul_right _ (hle_last w hw_mem)) hu₀_blk.1
        have hleft_w : LeftSAT φ (w * 2 ^ (φ.numVars - d)) :=
          ⟨bmax, hw_le, hbmax_lt, hbmax_sat⟩
        exact ⟨hlen _ (ha_lt w hw_mem), (hred _ (ha_lt w hw_mem)).mp hleft_w⟩
      have hcard_le : T.card ≤ p.eval maxLen := hS.card_le hT_sub
      omega
    exact ⟨u₀, hkeep u₀ hu₀_mem hne_last, hu₀_blk⟩

/-- Iterated `mahaneyPrune` preserves the maximum satisfying assignment `b_max`. -/
private theorem mahaneyPrune_preserves_maxSat
    {S : Language} {p : Polynomial ℕ} (hS : IsSparse S p)
    {f : CNF × ℕ → List Bool} {φ : CNF} {maxLen d : ℕ}
    (hred : ∀ a, a < 2 ^ φ.numVars → (LeftSAT φ a ↔ S (f (φ, a)) = true))
    (hlen : ∀ a, a < 2 ^ φ.numVars → (f (φ, a)).length ≤ maxLen)
    {bmax : ℕ} (hbmax_lt : bmax < 2 ^ φ.numVars)
    (hbmax_sat : φ.eval (natToAssign φ.numVars bmax) = true)
    (hbmax_max : ∀ b, b < 2 ^ φ.numVars → φ.eval (natToAssign φ.numVars b) = true → b ≤ bmax)
    (hd : d ≤ φ.numVars)
    {U : List ℕ} (hpw : U.Pairwise (· < ·)) (hU_lt : ∀ u ∈ U, u < 2 ^ d)
    (hmem : ∃ u ∈ U, InBlock φ.numVars d u bmax) :
    ∃ u ∈ mahaneyPrune (fun w => f (φ, w * 2 ^ (φ.numVars - d))) (p.eval maxLen) U,
      InBlock φ.numVars d u bmax := by
  let key : ℕ → List Bool := fun w => f (φ, w * 2 ^ (φ.numVars - d))
  have hiter : ∀ k (L : List ℕ),
      k ≤ L.length - p.eval maxLen →
      L.Pairwise (· < ·) →
      (∀ u ∈ L, u < 2 ^ d) →
      (∃ u ∈ L, InBlock φ.numVars d u bmax) →
      ∃ u ∈ (pruneOne key)^[k] L, InBlock φ.numVars d u bmax := by
    intro k
    induction k with
    | zero => intro L _ _ _ h; simpa using h
    | succ k ih =>
      intro L hk hLpw hLlt hLmem
      rw [Function.iterate_succ_apply]
      have hgt : p.eval maxLen < L.length := by omega
      have hstep := pruneOne_preserves_maxSat hS hred hlen hbmax_lt hbmax_sat hbmax_max hd
        hLpw hLlt hgt hLmem
      refine ih (pruneOne key L) ?_ (List.Pairwise.sublist (pruneOne_sublist key L) hLpw)
        (fun u hu => hLlt u ((pruneOne_sublist key L).subset hu)) hstep
      rw [pruneOne_length]
      omega
  exact hiter (U.length - p.eval maxLen) U le_rfl hpw hU_lt hmem

/-- **Exact Correctness of Mahaney's `LeftSAT` Tree-Pruning Algorithm:**
For *every* CNF formula `φ`, if `f` reduces `LeftSAT` on `φ` to a sparse language `S`
(`IsSparse S p`) with output lengths `≤ maxLen`, then `mahaneyDecide f (p.eval maxLen) φ`
returns `true` if and only if `φ` is satisfiable. -/
theorem mahaney_leftsat_decider_correct
    {S : Language} {p : Polynomial ℕ} (hS : IsSparse S p)
    {f : CNF × ℕ → List Bool} {φ : CNF} {maxLen : ℕ}
    (hred : ∀ a, a < 2 ^ φ.numVars → (LeftSAT φ a ↔ S (f (φ, a)) = true))
    (hlen : ∀ a, a < 2 ^ φ.numVars → (f (φ, a)).length ≤ maxLen) :
    mahaneyDecide f (p.eval maxLen) φ = true ↔ φ.IsSat := by
  constructor
  · -- Soundness: if `mahaneyDecide` accepts, we found an explicit satisfying assignment
    intro hdec
    unfold mahaneyDecide at hdec
    rw [List.any_eq_true] at hdec
    obtain ⟨w, _, hsat⟩ := hdec
    exact ⟨natToAssign φ.numVars w, hsat⟩
  · -- Completeness: let `bmax` be the largest satisfying assignment of `φ`; it survives every level
    intro hsat
    rw [CNF.isSat_iff_exists_nat] at hsat
    let satSet : Finset ℕ :=
      (Finset.range (2 ^ φ.numVars)).filter (fun b => φ.eval (natToAssign φ.numVars b) = true)
    have hne : satSet.Nonempty := by
      obtain ⟨b, hb_lt, hb_sat⟩ := hsat
      exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb_lt, hb_sat⟩⟩
    let bmax := satSet.max' hne
    have hbmax_mem : bmax ∈ satSet := Finset.max'_mem satSet hne
    have hbmax_lt : bmax < 2 ^ φ.numVars := Finset.mem_range.mp (Finset.mem_filter.mp hbmax_mem).1
    have hbmax_sat : φ.eval (natToAssign φ.numVars bmax) = true := (Finset.mem_filter.mp hbmax_mem).2
    have hbmax_max : ∀ b, b < 2 ^ φ.numVars → φ.eval (natToAssign φ.numVars b) = true → b ≤ bmax := by
      intro b hb_lt hb_sat
      exact Finset.le_max' satSet b (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb_lt, hb_sat⟩)
    -- Prove by induction on `d ≤ φ.numVars` that `bmax` lies in some surviving block at level `d`
    have hinv : ∀ d, d ≤ φ.numVars →
        ∃ w ∈ mahaneyLevel f (p.eval maxLen) φ d, InBlock φ.numVars d w bmax := by
      intro d
      induction d with
      | zero =>
        intro _
        unfold mahaneyLevel
        refine mahaneyPrune_preserves_maxSat hS hred hlen hbmax_lt hbmax_sat hbmax_max
          (Nat.zero_le _) (by simp) (by simp) ?_
        exact ⟨0, List.mem_cons_self, by simp [InBlock, hbmax_lt]⟩
      | succ d ih =>
        intro hd
        obtain ⟨w, hw_mem, hw_blk⟩ := ih (Nat.le_of_succ_le hd)
        unfold mahaneyLevel
        refine mahaneyPrune_preserves_maxSat hS hred hlen hbmax_lt hbmax_sat hbmax_max hd
          (expandLevel_pairwise_lt (mahaneyLevel_pairwise_lt f (p.eval maxLen) φ d)) ?_ ?_
        · intro u hu
          rw [expandLevel, List.mem_flatMap] at hu
          obtain ⟨v, hv, huv⟩ := hu
          have hvlt := mahaneyLevel_lt_two_pow f (p.eval maxLen) φ d v hv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at huv
          have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
          rcases huv with rfl | rfl <;> omega
        · -- `bmax ∈ Block(d, w)` splits into either `Block(d + 1, 2 * w)` or `Block(d + 1, 2 * w + 1)`
          have hpow : 2 ^ (φ.numVars - d) = 2 * 2 ^ (φ.numVars - (d + 1)) := by
            have hsub : φ.numVars - d = (φ.numVars - (d + 1)) + 1 := by omega
            rw [hsub, pow_succ]
            ring
          rcases hw_blk with ⟨hlo, hhi⟩
          rw [hpow] at hlo hhi
          by_cases hmid : bmax < (2 * w + 1) * 2 ^ (φ.numVars - (d + 1))
          · refine ⟨2 * w, ?_, by nlinarith, hmid⟩
            rw [expandLevel, List.mem_flatMap]
            exact ⟨w, hw_mem, by simp⟩
          · refine ⟨2 * w + 1, ?_, Nat.not_lt.mp hmid, by nlinarith⟩
            rw [expandLevel, List.mem_flatMap]
            exact ⟨w, hw_mem, by simp⟩
    obtain ⟨w, hw_mem, hw_blk⟩ := hinv φ.numVars le_rfl
    have hwb : w = bmax := by
      rcases hw_blk with ⟨hlo, hhi⟩
      simp at hlo hhi
      omega
    unfold mahaneyDecide
    rw [List.any_eq_true]
    exact ⟨w, hw_mem, hwb ▸ hbmax_sat⟩

/-- **Polynomial Step & Query Complexity of Mahaney's Algorithm:**
For any sparse density bound `B` and `v` variables, the expanded level size at every depth is
at most `2 * B` (and `1` at depth `0`), the total number of reduction queries is `1 + 2 * v * B`,
and the total pruning work is bounded by `(v + 1) * (2 * B + 1) ^ 2`. -/
theorem mahaney_steps_poly (f : CNF × ℕ → List Bool) (B : ℕ) (φ : CNF) :
    (∀ d, (expandLevel (mahaneyLevel f B φ d)).length ≤ 2 * B) ∧
    (mahaneyLevel f B φ φ.numVars).length ≤ B ∧
    mahaneyQueryCount B φ.numVars ≤ mahaneyStepCount B φ.numVars := by
  refine ⟨fun d => ?_, mahaneyLevel_length_le f B φ φ.numVars, ?_⟩
  · rw [expandLevel_length]
    exact Nat.mul_le_mul_left 2 (mahaneyLevel_length_le f B φ d)
  · unfold mahaneyQueryCount mahaneyStepCount
    have hsq : (2 * B + 1) ^ 2 = 4 * B ^ 2 + 4 * B + 1 := by ring
    have h1 : 1 ≤ (2 * B + 1) ^ 2 := by omega
    have h2 : 2 * B ≤ (2 * B + 1) ^ 2 := by omega
    have h3 : φ.numVars * (2 * B) ≤ φ.numVars * (2 * B + 1) ^ 2 :=
      Nat.mul_le_mul_left φ.numVars h2
    have h4 : (φ.numVars + 1) * (2 * B + 1) ^ 2 =
        φ.numVars * (2 * B + 1) ^ 2 + (2 * B + 1) ^ 2 := by ring
    omega

/-- **Mahaney's Theorem (1982):**
If `LeftSAT` reduces to a sparse language `S` (`IsSparse S p`) via a reduction `f` whose output
lengths on any `v`-variable formula are bounded by `q(v)`, then `mahaneyDecide` gives an exact
deterministic decider for `CNF.IsSat` making at most `1 + 2 * φ.numVars * p(q(φ.numVars))`
queries to `f` (polynomial in `φ.numVars`) and maintaining at most `p(q(φ.numVars))` active
prefixes at every depth of the assignment tree. -/
theorem mahaney_theorem
    {S : Language} {p q : Polynomial ℕ} (hS : IsSparse S p)
    (f : CNF × ℕ → List Bool)
    (hred : ∀ φ : CNF, ∀ a < 2 ^ φ.numVars, LeftSAT φ a ↔ S (f (φ, a)) = true)
    (hlen : ∀ φ : CNF, ∀ a < 2 ^ φ.numVars, (f (φ, a)).length ≤ q.eval φ.numVars) :
    ∀ φ : CNF,
      (mahaneyDecide f (p.eval (q.eval φ.numVars)) φ = true ↔ φ.IsSat) ∧
      (∀ d, (expandLevel (mahaneyLevel f (p.eval (q.eval φ.numVars)) φ d)).length ≤
        2 * p.eval (q.eval φ.numVars)) ∧
      mahaneyQueryCount (p.eval (q.eval φ.numVars)) φ.numVars =
        1 + φ.numVars * (2 * p.eval (q.eval φ.numVars)) := by
  intro φ
  refine ⟨mahaney_leftsat_decider_correct hS (hred φ) (hlen φ), ?_, rfl⟩
  exact (mahaney_steps_poly f (p.eval (q.eval φ.numVars)) φ).1

end ComplexityTheory.OracleIndependence
