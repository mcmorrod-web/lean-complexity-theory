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

public import LeanComplexity.ExtendedFormulations
public import LeanComplexity.PolynomialHierarchy
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kannan's Theorem (`Σ₂ᵖ ⊈ SIZE(n^k)`) & Asymmetric Extended Formulation Lower Bounds

This module formalizes two foundational unconditional lower-bound theorems in complexity theory
and polyhedral combinatorics:

## Part A: Kannan's (1982) Fixed-Polynomial Circuit Lower Bound (`Σ₂ᵖ ⊈ SIZE(n^k)`)

Building directly on `LeanComplexity.PolynomialHierarchy` (`PHCircuit`, `HasPolyCircuits`,
`PolyPredClass`, `SigmaP`, `PiP`, `PH`, `karp_lipton_ph_collapse`, `karp_lipton_of_sat_in_ppoly`),
we prove unconditionally that for every fixed polynomial bound `s(n) = n^k + k` (and indeed every
fixed polynomial `p : Polynomial ℕ`), `Σ₂ᵖ` contains a language outside `SIZE(s)`:

1. **Fixed-polynomial circuit size classes (`InCircuitSize`, `InSizePolyPow`)**:
   Defined via concrete straight-line circuits `PHCircuit`, with size monotonicity
   (`inCircuitSize_mono`) and inclusion `InSizePolyPow k ⊆ HasPolyCircuits`.
2. **Interleaved 1-hot tuple encoding & exact Shannon counting**:
   For `d = k + 2`, we encode valid `d`-tuples `(i₀, …, i_{d-1})` injectively into `N`-bit strings
   with `(N / d) ^ d` distinct inputs, prove the exact circuit-count upper bound
   `card_phCircuit_le`, and establish that for large `N` there exists a polynomial-length hard
   truth table `T : Fin (N ^ d) → Bool` not computed by any `(N^k + k)`-gate circuit.
3. **Lexicographically first hard truth table & diagonal language (`kannanDiagLang k`)**:
   Using a `ℕ`-valued lexicographic rank `vecToNat`, we show the unique lexicographically first
   hard truth table exists whenever hard truth tables exist, prove unconditionally that
   `kannanDiagLang k ∉ InSizePolyPow k`, and prove `kannanDiagLang k ∈ SigmaP C 3` (hence `∈ PH C`)
   for **every** `C : PolyPredClass` using pure `PolyPredClass` primitives.
4. **Kannan's Theorem (`kannan_sigma2_not_in_size_nk`, `kannan_theorem`)**:
   Combining `kannanDiagLang k ∈ SigmaP C 3 ⊆ PH C` with the Karp–Lipton collapse
   `NP ⊆ P/poly → PH = Σ₂ᵖ`, we conclude that for every `k : ℕ`, `∃ L ∈ SigmaP C 2`,
   `L ∉ InSizePolyPow k`, as well as `kannan_sigma2_superpoly_fixed` for every fixed polynomial `p`.

## Part B: Closing Woeginger's Asymmetric LP Loophole (Fiorini et al. 2012, Kaibel–Weltge 2015, Rothvoß 2012)

Building directly on `LeanComplexity.ExtendedFormulations` (`ExtendedFormulation`, `slackMatrix`,
`nonnegRank`, `extensionComplexity`, `yannakakis_factorization_iff`, `corrSlackMatrix`), we prove
unconditional exponential lower bounds for **completely asymmetric** linear extended formulations:

1. **Face monotonicity & affine equivalence invariance**:
   - `extensionComplexity_face_le` & `extensionComplexity_affine_face_le`: any face (or affine
     image of a face) `F` of a polytope `P` satisfies `xc(F) ≤ xc(P)`.
   - `extensionComplexity_affine_equiv`: invertible affine transformations preserve
     `extensionComplexity` identically.
2. **Deza–Laurent covariance bijection `COR(n) ≃ CUT(n + 1)` & Kaibel–Weltge exponential bound**:
   - Explicit linear bijection between the correlation polytope `COR(n)` and the cut polytope
     `CUT(n + 1)` (`cor_cut_covariance_bijection`), preserving slack matrices identically
     (`cut_slack_eq_cor_slack`).
   - Full elementary proof of the **Kaibel–Weltge (2015)** rectangle bound: every monochromatic
     positive rectangle of `corrSlackMatrix K n` contains at most `2 ^ n` disjoint pairs, while
     `3 ^ n` disjoint pairs exist, proving `3 ^ n ≤ 2 ^ n * nonnegRank (corrSlackMatrix K n)`.
   - Deduces exponential asymmetric extension complexity `≥ (3 / 2) ^ n` for `COR(n)`, `CUT(n + 1)`,
     and every polytope containing `COR(n)` or `CUT(n + 1)` as a face (such as `STAB` and `TSP`).
3. **Rothvoß / Shannon counting lower bound for nonnegative rank & asymmetric LPs**:
   - At most `2 ^ (2 * N * r)` of the `2 ^ (N * N)` binary `N × N` matrices have nonnegative rank
     `≤ r` (`card_binary_nonnegRank_le`), yielding `nonnegRank_counting_lower_bound`,
     `nonnegRank_majority_hard`, and `rothvoss_counting_polytope_lower_bound`.

## References

- R. Kannan, *Circuit-size lower bounds and non-reducibility to sparse sets*, Information and
  Control 55(1–3) (1982), 40–56.
- S. Fiorini, S. Massar, S. Pokutta, H. R. Tiwary, R. de Wolf, *Exponential lower bounds for
  polytopes in combinatorial optimization*, STOC 2012 / JACM 62(2) (2015), Article 17.
- T. Rothvoß, *Some 0/1 polytopes need exponential size extended formulations*, Mathematical
  Programming 142 (2013), 255–268 (arXiv:1105.0036).
- V. Kaibel, S. Weltge, *A short proof that the extension complexity of the correlation polytope
  grows exponentially*, Discrete & Computational Geometry 53(2) (2015), 397–401.
-/

@[expose] public section

namespace ComplexityTheory.KannanAndAsymmetricLP

open ComplexityTheory.PolynomialHierarchy
open ComplexityTheory.ExtendedFormulations

/-!
================================================================================
## Part A: Kannan's (1982) Fixed-Polynomial Circuit Lower Bound (`Σ₂ᵖ ⊈ SIZE(n^k)`)
================================================================================
-/

section PartA_CircuitSize

/-! ### Section A.1: Fixed-Polynomial Circuit Size Classes (`SIZE(s)`, `SIZE(n^k + k)`) -/

/-- A bitstring language `L : List Bool → Bool` belongs to `InCircuitSize s` (`SIZE(s)`) if for
every input length `n`, there exists a straight-line Boolean circuit `PHCircuit n (s n)` computing
`L` on all `n`-bit inputs. -/
def InCircuitSize (s : ℕ → ℕ) (L : List Bool → Bool) : Prop :=
  ∀ n : ℕ, ∃ c : PHCircuit n (s n), ∀ x : Fin n → Bool, c.eval x = L (List.ofFn x)

/-- Fixed-polynomial circuit class `SIZE(n^k + k)`. -/
def InSizePolyPow (k : ℕ) : Set (List Bool → Bool) :=
  { L | InCircuitSize (fun n => n ^ k + k) L }

/-- Pad a circuit `c : PHCircuit n s₁` to size `s₂ ≥ s₁` by appending dummy constant gates. -/
def padCircuit {n s₁ s₂ : ℕ} (h : s₁ ≤ s₂) (c : PHCircuit n s₁) : PHCircuit n s₂ where
  gates k :=
    if hk : k.1 < s₁ then
      c.gates ⟨k.1, hk⟩
    else
      .const false
  out := ⟨c.out.1, by omega⟩

theorem padCircuit_eval {n s₁ s₂ : ℕ} (h : s₁ ≤ s₂) (c : PHCircuit n s₁) (x : Fin n → Bool) :
    (padCircuit h c).eval x = c.eval x := by
  dsimp only [PHCircuit.eval, padCircuit]
  have hLt := evalWires_lt
    (fun k : Fin s₂ => if hk : k.1 < s₁ then c.gates ⟨k.1, hk⟩ else .const false)
    x h le_rfl c.out
  rw [hLt]
  have hCong := evalWires_congr
    (fun k : Fin s₂ => if hk : k.1 < s₁ then c.gates ⟨k.1, hk⟩ else .const false)
    c.gates x s₁ h le_rfl (fun k hk => by simp [hk])
  rw [hCong]

/-- Cast the gate-size index of a `PHCircuit` along an equality `s₁ = s₂`. -/
def castCircuitSize {n s₁ s₂ : ℕ} (h : s₁ = s₂) (c : PHCircuit n s₁) : PHCircuit n s₂ :=
  h ▸ c

theorem castCircuitSize_eval {n s₁ s₂ : ℕ} (h : s₁ = s₂) (c : PHCircuit n s₁)
    (x : Fin n → Bool) : (castCircuitSize h c).eval x = c.eval x := by
  subst h
  rfl

/-- Monotonicity of `InCircuitSize`: larger size bounds capture supersets of languages. -/
theorem inCircuitSize_mono {s₁ s₂ : ℕ → ℕ} {L : List Bool → Bool}
    (hle : ∀ n, s₁ n ≤ s₂ n) (hL : InCircuitSize s₁ L) : InCircuitSize s₂ L := by
  intro n
  obtain ⟨c, hc⟩ := hL n
  exact ⟨padCircuit (hle n) c, fun x => by rw [padCircuit_eval, hc]⟩

/-- Every fixed-polynomial circuit class `InSizePolyPow k` is contained in `HasPolyCircuits`
(`P/poly`). -/
theorem inSizePolyPow_subset_hasPolyCircuits (k : ℕ) :
    InSizePolyPow k ⊆ HasPolyCircuits := by
  intro L hL
  refine ⟨Polynomial.X ^ k + Polynomial.C k, fun n => ?_⟩
  obtain ⟨c, hc⟩ := hL n
  have hEval : n ^ k + k ≤ (Polynomial.X ^ k + Polynomial.C k : Polynomial ℕ).eval n := by
    simp
  refine ⟨padCircuit hEval c, fun x => ?_⟩
  rw [padCircuit_eval, hc]

/-- Lift a circuit on `n` inputs to a circuit on `n + 1` inputs that ignores the final bit. -/
def liftCircuitInput {n s : ℕ} (c : PHCircuit n s) : PHCircuit (n + 1) s :=
  let proj : PHMultiCircuit (n + 1) 0 n :=
    { gates := fun k => Fin.elim0 k
      outs := fun i => ⟨i.1, by omega⟩ }
  castCircuitSize (Nat.zero_add s) (c.compMulti proj)

/-- Append a trailing `false` bit to an `n`-bit vector, yielding an `(n + 1)`-bit vector. -/
def appendFalse {n : ℕ} (v : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun i => if hi : i.1 < n then v ⟨i.1, hi⟩ else false

theorem appendFalse_eq_listToVec {n : ℕ} (v : Fin n → Bool) :
    appendFalse v = listToVec (n + 1) (List.ofFn v) := by
  funext i
  simp only [appendFalse, listToVec, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split_ifs with hi
  · rfl
  · rfl

theorem liftCircuitInput_eval {n s : ℕ} (c : PHCircuit n s) (v : Fin n → Bool) :
    (liftCircuitInput c).eval (appendFalse v) = c.eval v := by
  dsimp only [liftCircuitInput]
  rw [castCircuitSize_eval, PHCircuit.eval_compMulti]
  congr 1
  funext i
  simp [PHMultiCircuit.evalMulti, evalWires, appendFalse, i.2]

/-- Every polynomial `p : Polynomial ℕ` is bounded everywhere by `n ^ k + k` for some `k : ℕ`. -/
theorem exists_pow_add_ge_poly (p : Polynomial ℕ) :
    ∃ k : ℕ, ∀ n : ℕ, p.eval n ≤ n ^ k + k := by
  let S : ℕ := p.sum fun _ a => a
  let d : ℕ := p.natDegree
  refine ⟨S + d + 1, fun n => ?_⟩
  have hEvalBound : p.eval n ≤ S * (max n 1) ^ d := by
    rw [Polynomial.eval_eq_sum]
    calc
      p.sum (fun e a => a * n ^ e)
          ≤ p.sum (fun _ a => a * (max n 1) ^ d) := by
            refine Finset.sum_le_sum fun e he => ?_
            have hed : e ≤ d := Polynomial.le_natDegree_of_mem_supp e he
            have h1 : n ^ e ≤ (max n 1) ^ e := Nat.pow_le_pow_left (le_max_left n 1) e
            have h2 : (max n 1) ^ e ≤ (max n 1) ^ d :=
              Nat.pow_le_pow_right (le_max_right n 1) hed
            exact Nat.mul_le_mul_left _ (le_trans h1 h2)
      _ = S * (max n 1) ^ d := by
            dsimp only [S, Polynomial.sum]
            rw [← Finset.sum_mul]
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · have hmax : max n 1 = 1 := by omega
    rw [hmax, one_pow, mul_one] at hEvalBound
    omega
  · have hmax : max n 1 = n := by omega
    rw [hmax] at hEvalBound
    have hS : S ≤ n ^ S := by
      calc
        S ≤ 2 ^ S := Nat.lt_two_pow_self.le
        _ ≤ n ^ S := Nat.pow_le_pow_left hn2 S
    have hMul : S * n ^ d ≤ n ^ (S + d) := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ hS
    have hPow : n ^ (S + d) ≤ n ^ (S + d + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
    omega

end PartA_CircuitSize

/-! ### Section A.2: Exact Circuit Counting & Interleaved 1-Hot Tuple Encoding -/

section PartA_Counting

/-- Equivalence classifying `PHGate w` as a finite disjoint union of constructors. -/
def phGateEquivSum (w : ℕ) :
    PHGate w ≃ Bool ⊕ Fin w ⊕ (Fin w × Fin w) ⊕ (Fin w × Fin w) where
  toFun
    | .const b => .inl b
    | .not i => .inr (.inl i)
    | .and i j => .inr (.inr (.inl (i, j)))
    | .or i j => .inr (.inr (.inr (i, j)))
  invFun
    | .inl b => .const b
    | .inr (.inl i) => .not i
    | .inr (.inr (.inl (i, j))) => .and i j
    | .inr (.inr (.inr (i, j))) => .or i j
  left_inv g := by cases g <;> rfl
  right_inv x := by rcases x with b | i | ⟨i, j⟩ | ⟨i, j⟩ <;> rfl

instance instFintypePHGate (w : ℕ) : Fintype (PHGate w) :=
  Fintype.ofEquiv _ (phGateEquivSum w).symm

theorem card_phGate (w : ℕ) : Fintype.card (PHGate w) = 2 + w + 2 * w * w := by
  rw [Fintype.card_congr (phGateEquivSum w)]
  simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_fin, Fintype.card_prod]
  ring

/-- Equivalence identifying `PHCircuit n s` with its dependent tuple of gates and output wire. -/
def phCircuitEquiv (n s : ℕ) :
    PHCircuit n s ≃ ((k : Fin s) → PHGate (n + k.1)) × Fin (n + s) where
  toFun c := (c.gates, c.out)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypePHCircuit (n s : ℕ) : Fintype (PHCircuit n s) :=
  Fintype.ofEquiv _ (phCircuitEquiv n s).symm

/-- Exact Shannon upper bound on the number of `PHCircuit n s` circuits. -/
theorem card_phCircuit_le (n s : ℕ) :
    Fintype.card (PHCircuit n s) ≤ (4 * (n + s + 1) ^ 2) ^ (s + 1) := by
  rw [Fintype.card_congr (phCircuitEquiv n s), Fintype.card_prod, Fintype.card_pi, Fintype.card_fin]
  have hGateLe : ∀ k : Fin s, Fintype.card (PHGate (n + k.1)) ≤ 4 * (n + s + 1) ^ 2 := by
    intro k
    rw [card_phGate]
    have hwk : n + k.1 ≤ n + s := by omega
    have hExpand : 4 * (n + s + 1) ^ 2 = 4 * (n + s) * (n + s) + 8 * (n + s) + 4 := by ring
    rw [hExpand]
    nlinarith
  have hProd : (∏ k : Fin s, Fintype.card (PHGate (n + k.1))) ≤ (4 * (n + s + 1) ^ 2) ^ s := by
    calc ∏ k : Fin s, Fintype.card (PHGate (n + k.1))
        ≤ ∏ _k : Fin s, (4 * (n + s + 1) ^ 2) := Finset.prod_le_prod' fun k _ => hGateLe k
      _ = (4 * (n + s + 1) ^ 2) ^ s := by simp
  have hOut : n + s ≤ 4 * (n + s + 1) ^ 2 := by
    have hExpand : 4 * (n + s + 1) ^ 2 = 4 * (n + s) * (n + s) + 8 * (n + s) + 4 := by ring
    rw [hExpand]
    nlinarith
  calc (∏ k : Fin s, Fintype.card (PHGate (n + k.1))) * (n + s)
      ≤ (4 * (n + s + 1) ^ 2) ^ s * (4 * (n + s + 1) ^ 2) := Nat.mul_le_mul hProd hOut
    _ = (4 * (n + s + 1) ^ 2) ^ (s + 1) := (pow_succ _ s).symm

/-- Mixed-radix index of a `d`-tuple `f : Fin d → ℕ` in base `N`. -/
def tupleIndex : (d : ℕ) → (N : ℕ) → (Fin d → ℕ) → ℕ
  | 0, _, _ => 0
  | d' + 1, N, f => f 0 * N ^ d' + tupleIndex d' N (fun r => f r.succ)

theorem tupleIndex_lt : ∀ (d N : ℕ) (f : Fin d → ℕ),
    (∀ r : Fin d, f r < N) → tupleIndex d N f < N ^ d
  | 0, _, _, _ => by simp [tupleIndex]
  | d' + 1, N, f, hf => by
    have hTail := tupleIndex_lt d' N (fun r => f r.succ) (fun r => hf r.succ)
    have h0 : f 0 + 1 ≤ N := hf 0
    simp only [tupleIndex]
    calc f 0 * N ^ d' + tupleIndex d' N (fun r => f r.succ)
        < f 0 * N ^ d' + N ^ d' := Nat.add_lt_add_left hTail _
      _ = (f 0 + 1) * N ^ d' := by ring
      _ ≤ N * N ^ d' := Nat.mul_le_mul_right _ h0
      _ = N ^ (d' + 1) := by rw [pow_succ, mul_comm]

theorem tupleIndex_injective : ∀ (d N : ℕ) (f g : Fin d → ℕ),
    (∀ r : Fin d, f r < N) → (∀ r : Fin d, g r < N) →
    tupleIndex d N f = tupleIndex d N g → f = g
  | 0, _, _, _, _, _, _ => by funext r; exact Fin.elim0 r
  | d' + 1, N, f, g, hf, hg, hEq => by
    have hNpos : 0 < N := Nat.pos_of_ne_zero (fun h0 => by have := hf 0; omega)
    have hPowPos : 0 < N ^ d' := by positivity
    have hTailF := tupleIndex_lt d' N (fun r => f r.succ) (fun r => hf r.succ)
    have hTailG := tupleIndex_lt d' N (fun r => g r.succ) (fun r => hg r.succ)
    simp only [tupleIndex] at hEq
    have hDiv : (f 0 * N ^ d' + tupleIndex d' N (fun r => f r.succ)) / N ^ d' =
        (g 0 * N ^ d' + tupleIndex d' N (fun r => g r.succ)) / N ^ d' :=
      congrArg (· / N ^ d') hEq
    rw [mul_comm (f 0), Nat.mul_add_div hPowPos, Nat.div_eq_of_lt hTailF, add_zero,
        mul_comm (g 0), Nat.mul_add_div hPowPos, Nat.div_eq_of_lt hTailG, add_zero] at hDiv
    have hTailEq : tupleIndex d' N (fun r => f r.succ) =
        tupleIndex d' N (fun r => g r.succ) := by
      rw [hDiv] at hEq
      omega
    have hSucc := tupleIndex_injective d' N (fun r => f r.succ) (fun r => g r.succ)
      (fun r => hf r.succ) (fun r => hg r.succ) hTailEq
    funext r
    refine Fin.cases hDiv (fun r' => congrFun hSucc r') r

/-- Index `Fin (N ^ d)` corresponding to a `d`-tuple `f : Fin d → Fin N`. -/
def tupleIndexFin (d N : ℕ) (f : Fin d → Fin N) : Fin (N ^ d) :=
  ⟨tupleIndex d N (fun r => (f r).1), tupleIndex_lt d N _ (fun r => (f r).2)⟩

/-- Validity condition ensuring all interleaved 1-hot positions `d * (f r) + r` lie strictly below
`N`. -/
def ValidTuple (d N : ℕ) (f : Fin d → Fin N) : Prop :=
  ∀ r : Fin d, d * ((f r).1 + 1) ≤ N

instance instDecidableValidTuple (d N : ℕ) (f : Fin d → Fin N) :
    Decidable (ValidTuple d N f) := by
  unfold ValidTuple
  infer_instance

/-- Interleaved 1-hot `N`-bit vector associated to a `d`-tuple `f : Fin d → Fin N`:
bit `p` is `true` iff `p = d * (f r) + r` for some `r : Fin d`. -/
def vecOfTuple (d N : ℕ) (f : Fin d → Fin N) : Fin N → Bool :=
  fun p => decide (∃ r : Fin d, p.1 = d * (f r).1 + r.1)

/-- `vecOfTuple` is injective on valid tuples `ValidTuple d N`. -/
theorem vecOfTuple_injective {d N : ℕ} {f g : Fin d → Fin N}
    (hf : ValidTuple d N f) (hEq : vecOfTuple d N f = vecOfTuple d N g) : f = g := by
  funext r
  have hd : 0 < d := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 r)
  have hPosLt : d * (f r).1 + r.1 < N := by
    have hfr := hf r
    have hr := r.2
    nlinarith
  have hAt := congrFun hEq ⟨d * (f r).1 + r.1, hPosLt⟩
  simp only [vecOfTuple, decide_eq_decide] at hAt
  have hL : ∃ r' : Fin d, d * (f r).1 + r.1 = d * (f r').1 + r'.1 := ⟨r, rfl⟩
  obtain ⟨r', hr'⟩ := hAt.mp hL
  have hMod : (d * (f r).1 + r.1) % d = (d * (g r').1 + r'.1) % d := congrArg (· % d) hr'
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.2, Nat.mul_add_mod, Nat.mod_eq_of_lt r'.2] at hMod
  have hrEq : r = r' := Fin.ext hMod
  subst hrEq
  have hDiv : (f r).1 = (g r).1 := by
    have h1 : d * (f r).1 = d * (g r).1 := by omega
    exact Nat.eq_of_mul_eq_mul_left hd h1
  exact Fin.ext hDiv

/-- Embed a bounded tuple `f : Fin d → Fin (N / d)` into `Fin d → Fin N`. -/
def embedValidTuple (d N : ℕ) (_hd : 0 < d) (f : Fin d → Fin (N / d)) : Fin d → Fin N :=
  fun r => ⟨(f r).1, by
    have h1 : (f r).1 < N / d := (f r).2
    have h2 : N / d ≤ N := Nat.div_le_self N d
    omega⟩

theorem validTuple_embedValidTuple (d N : ℕ) (hd : 0 < d) (f : Fin d → Fin (N / d)) :
    ValidTuple d N (embedValidTuple d N hd f) := by
  intro r
  dsimp only [embedValidTuple]
  have h1 : (f r).1 + 1 ≤ N / d := (f r).2
  calc d * ((f r).1 + 1) ≤ d * (N / d) := Nat.mul_le_mul_left d h1
    _ ≤ N := Nat.mul_div_le N d

/-- Elementary quadratic-vs-exponential bound: `r ^ 2 < 2 ^ r` for all `r ≥ 5`. -/
private lemma sq_lt_two_pow_of_ge_five (r : ℕ) (hr : 5 ≤ r) : r ^ 2 < 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h1 : 2 * m + 1 < m ^ 2 := by nlinarith
    have hSq : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
    have hPow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; ring
    omega

/-- For any constants `A, M, B₀ : ℕ`, there exists `B ≥ B₀` such that `A * B ^ M ≤ 2 ^ B`. -/
private lemma exists_poly_le_two_pow (A M B₀ : ℕ) : ∃ B : ℕ, B₀ ≤ B ∧ A * B ^ M ≤ 2 ^ B := by
  let r : ℕ := max (max (A + M) 5) B₀
  have hr5 : 5 ≤ r := le_trans (le_max_right _ _) (le_max_left _ _)
  have hrAM : A + M ≤ r := le_trans (le_max_left _ _) (le_max_left _ _)
  have hrB0 : B₀ ≤ r := le_max_right _ _
  refine ⟨2 ^ r, le_trans hrB0 Nat.lt_two_pow_self.le, ?_⟩
  have hA : A ≤ 2 ^ A := Nat.lt_two_pow_self.le
  have hExp : A + M * r ≤ 2 ^ r := by
    have hSq := sq_lt_two_pow_of_ge_five r hr5
    have h1 : A + M * r ≤ (A + M) * r := by
      have hr1 : 1 ≤ r := by omega
      nlinarith
    have h2 : (A + M) * r ≤ r ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_right r hrAM
    omega
  calc A * (2 ^ r) ^ M
      ≤ 2 ^ A * (2 ^ r) ^ M := Nat.mul_le_mul_right _ hA
    _ = 2 ^ A * 2 ^ (M * r) := by rw [← pow_mul, mul_comm r M]
    _ = 2 ^ (A + M * r) := by rw [← pow_add]
    _ ≤ 2 ^ (2 ^ r) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hExp

/-- **Exact Shannon Counting Lemma for Fixed-Polynomial Circuits**:
For every `k : ℕ` (with `d = k + 2`), there exists an explicit input length `N` (with `0 < N`)
such that the total number of `PHCircuit (N + 1) (N ^ k + k)` circuits is strictly less than
`2 ^ ((N / d) ^ d)`. -/
theorem exists_shannon_input_length (k : ℕ) :
    ∃ N : ℕ, 0 < N ∧
      Fintype.card (PHCircuit (N + 1) (N ^ k + k)) < 2 ^ ((N / (k + 2)) ^ (k + 2)) := by
  let d : ℕ := k + 2
  let A : ℕ := 4 * (d + d ^ k + k + 2) ^ 2
  let M : ℕ := 2 * k + 2
  let B₀ : ℕ := d ^ k + k + 2
  obtain ⟨B, hB0, hExpB⟩ := exists_poly_le_two_pow A M B₀
  have hB1 : 1 ≤ B := by
    have : 2 ≤ B₀ := by dsimp only [B₀]; omega
    omega
  let N : ℕ := d * B
  have hNd : N / d = B := Nat.mul_div_right B (by dsimp only [d]; omega)
  have hNpos : 0 < N := by
    dsimp only [N, d]
    positivity
  refine ⟨N, hNpos, ?_⟩
  rw [hNd]
  let s : ℕ := N ^ k + k
  have hBaseLe : 4 * ((N + 1) + s + 1) ^ 2 ≤ 2 ^ B := by
    have hInner : (N + 1) + s + 1 ≤ (d + d ^ k + k + 2) * B ^ (k + 1) := by
      have hBk : B ^ k ≤ B ^ (k + 1) := Nat.pow_le_pow_right hB1 (Nat.le_succ k)
      have hB1p : B ≤ B ^ (k + 1) := by
        calc B = B ^ 1 := (pow_one B).symm
          _ ≤ B ^ (k + 1) := Nat.pow_le_pow_right hB1 (by omega)
      have h1p : 1 ≤ B ^ (k + 1) := Nat.one_le_pow (k + 1) B hB1
      dsimp only [s, N]
      rw [mul_pow]
      calc d * B + 1 + (d ^ k * B ^ k + k) + 1
          = d * B + d ^ k * B ^ k + (k + 2) * 1 := by ring
        _ ≤ d * B ^ (k + 1) + d ^ k * B ^ (k + 1) + (k + 2) * B ^ (k + 1) := by
            have t1 := Nat.mul_le_mul_left d hB1p
            have t2 := Nat.mul_le_mul_left (d ^ k) hBk
            have t3 := Nat.mul_le_mul_left (k + 2) h1p
            omega
        _ = (d + d ^ k + k + 2) * B ^ (k + 1) := by ring
    calc 4 * ((N + 1) + s + 1) ^ 2
        ≤ 4 * ((d + d ^ k + k + 2) * B ^ (k + 1)) ^ 2 :=
          Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hInner 2)
      _ = A * B ^ M := by
          dsimp only [A, M]
          rw [mul_pow, ← pow_mul]
          ring
      _ ≤ 2 ^ B := hExpB
  have hExpLt : (s + 1) * B < B ^ (k + 2) := by
    have hSLt : s + 1 < B ^ (k + 1) := by
      have hNk : N ^ k = d ^ k * B ^ k := by dsimp only [N]; rw [mul_pow]
      have h1k : 1 ≤ B ^ k := Nat.one_le_pow k B hB1
      have hSum : d ^ k * B ^ k + (k + 1) * 1 < (d ^ k + k + 2) * B ^ k := by nlinarith
      calc s + 1 = d ^ k * B ^ k + (k + 1) * 1 := by dsimp only [s]; rw [hNk]; ring
        _ < (d ^ k + k + 2) * B ^ k := hSum
        _ ≤ B * B ^ k := Nat.mul_le_mul_right _ hB0
        _ = B ^ (k + 1) := by rw [pow_succ, mul_comm]
    calc (s + 1) * B < B ^ (k + 1) * B := Nat.mul_lt_mul_of_pos_right hSLt (by omega)
      _ = B ^ (k + 2) := (pow_succ B (k + 1)).symm
  calc Fintype.card (PHCircuit (N + 1) s)
      ≤ (4 * ((N + 1) + s + 1) ^ 2) ^ (s + 1) := card_phCircuit_le (N + 1) s
    _ ≤ (2 ^ B) ^ (s + 1) := Nat.pow_le_pow_left hBaseLe (s + 1)
    _ = 2 ^ ((s + 1) * B) := by rw [← pow_mul, mul_comm]
    _ < 2 ^ (B ^ (k + 2)) := Nat.pow_lt_pow_right (by decide : 1 < 2) hExpLt

end PartA_Counting

/-! ### Section A.3: Lexicographically First Hard Truth Table & `kannanDiagLang` -/

section PartA_HardTruthTable

/-- Lexicographic strict order on `Fin L → Bool`: `u < v` iff at the first coordinate where `u`
and `v` differ, `u` is `false` and `v` is `true`. -/
def lexLtVec {L : ℕ} (u v : Fin L → Bool) : Prop :=
  ∃ j : Fin L, (∀ a : Fin L, a.1 < j.1 → u a = v a) ∧ u j = false ∧ v j = true

instance instDecidableLexLtVec {L : ℕ} (u v : Fin L → Bool) : Decidable (lexLtVec u v) := by
  unfold lexLtVec
  infer_instance

/-- Big-endian binary integer value of a vector `u : Fin L → Bool`. -/
def vecToNat {L : ℕ} (u : Fin L → Bool) : ℕ :=
  ∑ j : Fin L, if u j then 2 ^ (L - 1 - j.1) else 0

private lemma sum_two_pow_tail_lt (L j : ℕ) (hj : j < L) :
    (∑ a ∈ (Finset.univ : Finset (Fin L)).filter (fun a => j < a.1), 2 ^ (L - 1 - a.1)) <
      2 ^ (L - 1 - j) := by
  cases L with
  | zero => omega
  | succ L =>
    have hInj :
        (∑ a ∈ (Finset.univ : Finset (Fin (L + 1))).filter (fun a => j < a.1), 2 ^ (L - a.1)) =
        ∑ m ∈ Finset.range (L - j), 2 ^ m := by
      refine Finset.sum_nbij (fun a => L - a.1) ?_ ?_ ?_ ?_
      · intro a ha
        have hja : j < a.1 := (Finset.mem_filter.mp ha).2
        have haL : a.1 ≤ L := Nat.le_of_lt_succ a.2
        exact Finset.mem_range.mpr (by omega)
      · intro a₁ _ a₂ _ hEq
        dsimp only at hEq
        have ha₁L : a₁.1 ≤ L := Nat.le_of_lt_succ a₁.2
        have ha₂L : a₂.1 ≤ L := Nat.le_of_lt_succ a₂.2
        exact Fin.ext (by omega)
      · intro m hm
        have hmLt : m < L - j := Finset.mem_range.mp hm
        refine ⟨⟨L - m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · dsimp only; omega
        · dsimp only; omega
      · intro _ _; rfl
    have hGeo : ∀ t : ℕ, (∑ m ∈ Finset.range t, 2 ^ m) + 1 = 2 ^ t := by
      intro t
      induction t with
      | zero => simp
      | succ t iht =>
        rw [Finset.sum_range_succ, pow_succ]
        omega
    simp only [Nat.add_sub_cancel] at hInj ⊢
    rw [hInj]
    have hG := hGeo (L - j)
    omega

/-- Exact correspondence between lexicographic order on `Fin L → Bool` and `<` on `vecToNat`. -/
theorem lexLtVec_iff_vecToNat_lt {L : ℕ} (u v : Fin L → Bool) :
    lexLtVec u v ↔ vecToNat u < vecToNat v := by
  have hImp : ∀ (a b : Fin L → Bool), lexLtVec a b → vecToNat a < vecToNat b := by
    rintro a b ⟨j, hPref, haj, hbj⟩
    let S_lt : Finset (Fin L) := Finset.univ.filter fun i => i.1 < j.1
    let S_gt : Finset (Fin L) := Finset.univ.filter fun i => j.1 < i.1
    have hSplit : ∀ w : Fin L → Bool,
        vecToNat w = (∑ i ∈ S_lt, if w i then 2 ^ (L - 1 - i.1) else 0) +
          (if w j then 2 ^ (L - 1 - j.1) else 0) +
          (∑ i ∈ S_gt, if w i then 2 ^ (L - 1 - i.1) else 0) := by
      intro w
      unfold vecToNat
      have hPart : (Finset.univ : Finset (Fin L)) = insert j (S_lt ∪ S_gt) := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, S_lt, S_gt,
          Finset.mem_filter, true_and, true_iff]
        rcases lt_trichotomy i.1 j.1 with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inr h)
      have hjNot : j ∉ S_lt ∪ S_gt := by
        simp [S_lt, S_gt]
      have hDisj : Disjoint S_lt S_gt := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
        omega
      rw [hPart, Finset.sum_insert hjNot, Finset.sum_union hDisj]
      ring
    rw [hSplit a, hSplit b, haj, hbj]
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    have hPrefSum :
        (∑ i ∈ S_lt, if a i then 2 ^ (L - 1 - i.1) else 0) =
        (∑ i ∈ S_lt, if b i then 2 ^ (L - 1 - i.1) else 0) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hPref i (Finset.mem_filter.mp hi).2]
    have hTailBound :
        (∑ i ∈ S_gt, if a i then 2 ^ (L - 1 - i.1) else 0) < 2 ^ (L - 1 - j.1) := by
      calc (∑ i ∈ S_gt, if a i then 2 ^ (L - 1 - i.1) else 0)
          ≤ ∑ i ∈ S_gt, 2 ^ (L - 1 - i.1) := by
            refine Finset.sum_le_sum fun i _ => ?_
            split_ifs
            · exact le_rfl
            · exact Nat.zero_le _
        _ < 2 ^ (L - 1 - j.1) := sum_two_pow_tail_lt L j.1 j.2
    rw [hPrefSum]
    omega
  constructor
  · exact hImp u v
  · intro hLt
    have hNe : u ≠ v := fun h => by subst h; omega
    have hDiff : ∃ i : Fin L, u i ≠ v i := by
      by_contra hAll
      push Not at hAll
      exact hNe (funext hAll)
    let diffSet : Finset (Fin L) := Finset.univ.filter fun i => u i ≠ v i
    have hNonempty : diffSet.Nonempty := by
      obtain ⟨i, hi⟩ := hDiff
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    obtain ⟨j, hjMem, hjMin⟩ := Finset.exists_min_image diffSet (fun i => i.1) hNonempty
    have hjDiff : u j ≠ v j := (Finset.mem_filter.mp hjMem).2
    have hPref : ∀ a : Fin L, a.1 < j.1 → u a = v a := by
      intro a ha
      by_contra hne
      have haMem : a ∈ diffSet := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne⟩
      have hle := hjMin a haMem
      omega
    cases hu : u j <;> cases hv : v j
    · exact absurd (hu.trans hv.symm) hjDiff
    · exact ⟨j, hPref, hu, hv⟩
    · exfalso
      have hGt : vecToNat v < vecToNat u :=
        hImp v u ⟨j, fun a ha => (hPref a ha).symm, hv, hu⟩
      omega
    · exact absurd (hu.trans hv.symm) hjDiff

theorem vecToNat_injective {L : ℕ} : Function.Injective (@vecToNat L) := by
  intro u v hEq
  by_contra hNe
  have hDiff : ∃ i : Fin L, u i ≠ v i := by
    by_contra hAll
    push Not at hAll
    exact hNe (funext hAll)
  let diffSet : Finset (Fin L) := Finset.univ.filter fun i => u i ≠ v i
  have hNonempty : diffSet.Nonempty := by
    obtain ⟨i, hi⟩ := hDiff
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨j, hjMem, hjMin⟩ := Finset.exists_min_image diffSet (fun i => i.1) hNonempty
  have hjDiff : u j ≠ v j := (Finset.mem_filter.mp hjMem).2
  have hPref : ∀ a : Fin L, a.1 < j.1 → u a = v a := by
    intro a ha
    by_contra hne
    have haMem : a ∈ diffSet := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne⟩
    have hle := hjMin a haMem
    omega
  cases hu : u j <;> cases hv : v j
  · exact absurd (hu.trans hv.symm) hjDiff
  · have hLt := (lexLtVec_iff_vecToNat_lt u v).mp ⟨j, hPref, hu, hv⟩
    omega
  · have hLt := (lexLtVec_iff_vecToNat_lt v u).mp ⟨j, fun a ha => (hPref a ha).symm, hv, hu⟩
    omega
  · exact absurd (hu.trans hv.symm) hjDiff

/-- A polynomial-length truth table `T : Fin (N ^ (k + 2)) → Bool` is **hard** at `(k, N)` if
every `(N^k + k)`-gate circuit on `N + 1` inputs disagrees with `T` on some valid `(k + 2)`-tuple
input `appendFalse (vecOfTuple (k + 2) N f)`. -/
def IsHardTT (k N : ℕ) (T : Fin (N ^ (k + 2)) → Bool) : Prop :=
  ∀ c : PHCircuit (N + 1) (N ^ k + k),
    ∃ f : Fin (k + 2) → Fin N,
      ValidTuple (k + 2) N f ∧
      c.eval (appendFalse (vecOfTuple (k + 2) N f)) ≠ T (tupleIndexFin (k + 2) N f)

instance instDecidableIsHardTT (k N : ℕ) (T : Fin (N ^ (k + 2)) → Bool) :
    Decidable (IsHardTT k N T) := by
  unfold IsHardTT
  infer_instance

/-- **Existence of a Hard Polynomial-Length Truth Table**:
Whenever `Fintype.card (PHCircuit (N + 1) (N ^ k + k)) < 2 ^ ((N / (k + 2)) ^ (k + 2))`,
there exists a truth table `T : Fin (N ^ (k + 2)) → Bool` satisfying `IsHardTT k N T`. -/
theorem exists_hardTT_of_card_lt {k N : ℕ}
    (hCard : Fintype.card (PHCircuit (N + 1) (N ^ k + k)) < 2 ^ ((N / (k + 2)) ^ (k + 2))) :
    ∃ T : Fin (N ^ (k + 2)) → Bool, IsHardTT k N T := by
  let d : ℕ := k + 2
  have hd : 0 < d := by dsimp only [d]; omega
  let evalOnValid : PHCircuit (N + 1) (N ^ k + k) → ((Fin d → Fin (N / d)) → Bool) :=
    fun c f => c.eval (appendFalse (vecOfTuple d N (embedValidTuple d N hd f)))
  have hCardTarget : Fintype.card ((Fin d → Fin (N / d)) → Bool) = 2 ^ ((N / d) ^ d) := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have hNotSurj : ¬ Function.Surjective evalOnValid := by
    intro hSurj
    have hLe := Fintype.card_le_of_surjective evalOnValid hSurj
    rw [hCardTarget] at hLe
    dsimp only [d] at hLe
    omega
  rw [Function.Surjective] at hNotSurj
  push Not at hNotSurj
  obtain ⟨g, hg⟩ := hNotSurj
  let T : Fin (N ^ d) → Bool := fun idx =>
    if h : ∃ f : Fin d → Fin (N / d), tupleIndexFin d N (embedValidTuple d N hd f) = idx then
      g (Classical.choose h)
    else
      false
  have hT_on_valid : ∀ f : Fin d → Fin (N / d),
      T (tupleIndexFin d N (embedValidTuple d N hd f)) = g f := by
    intro f
    have hEx : ∃ f' : Fin d → Fin (N / d),
        tupleIndexFin d N (embedValidTuple d N hd f') =
        tupleIndexFin d N (embedValidTuple d N hd f) := ⟨f, rfl⟩
    simp only [T, dif_pos hEx]
    have hEq := Classical.choose_spec hEx
    have hIdxEq : tupleIndex d N (fun r => (embedValidTuple d N hd (Classical.choose hEx) r).1) =
        tupleIndex d N (fun r => (embedValidTuple d N hd f r).1) := congrArg Fin.val hEq
    have hFunEq := tupleIndex_injective d N _ _
      (fun r => (embedValidTuple d N hd _ r).2) (fun r => (embedValidTuple d N hd f r).2) hIdxEq
    have hfEq : Classical.choose hEx = f := by
      funext r
      exact Fin.ext (congrFun hFunEq r)
    rw [hfEq]
  refine ⟨T, fun c => ?_⟩
  have hNe : evalOnValid c ≠ g := hg c
  have hExists : ∃ f : Fin d → Fin (N / d), evalOnValid c f ≠ g f := by
    by_contra hAll
    push Not at hAll
    exact hNe (funext hAll)
  obtain ⟨f, hf⟩ := hExists
  refine ⟨embedValidTuple d N hd f, validTuple_embedValidTuple d N hd f, ?_⟩
  rw [hT_on_valid f]
  exact hf

/-- **Existence and uniqueness of the lexicographically first hard truth table**:
Whenever any hard truth table exists at `(k, N)`, there is a unique hard truth table `T` such that
every `T' <_{lex} T` is computed by some `(N^k + k)`-gate circuit. -/
theorem exists_unique_lexFirstHardTT {k N : ℕ}
    (hEx : ∃ T : Fin (N ^ (k + 2)) → Bool, IsHardTT k N T) :
    ∃! T : Fin (N ^ (k + 2)) → Bool,
      IsHardTT k N T ∧ ∀ T' : Fin (N ^ (k + 2)) → Bool, lexLtVec T' T → ¬ IsHardTT k N T' := by
  let S : Finset (Fin (N ^ (k + 2)) → Bool) := Finset.univ.filter (IsHardTT k N)
  have hS : S.Nonempty := by
    obtain ⟨T, hT⟩ := hEx
    exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩⟩
  obtain ⟨T, hTMem, hTMin⟩ := Finset.exists_min_image S vecToNat hS
  have hTHard : IsHardTT k N T := (Finset.mem_filter.mp hTMem).2
  refine ⟨T, ⟨hTHard, fun T' hLt hT'Hard => ?_⟩, fun T₂ ⟨hT₂Hard, hT₂Min⟩ => ?_⟩
  · have hT'Mem : T' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ T', hT'Hard⟩
    have hLe := hTMin T' hT'Mem
    have hNatLt := (lexLtVec_iff_vecToNat_lt T' T).mp hLt
    omega
  · by_contra hNe
    have hNatNe : vecToNat T₂ ≠ vecToNat T := fun h => hNe (vecToNat_injective h)
    rcases lt_or_gt_of_ne hNatNe with hLt | hGt
    · have hT₂Mem : T₂ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ T₂, hT₂Hard⟩
      have hLe := hTMin T₂ hT₂Mem
      omega
    · exact hT₂Min T ((lexLtVec_iff_vecToNat_lt T T₂).mpr hGt) hTHard

/-- **Kannan's Diagonalizing Language `kannanDiagLang k`**:
On input `x` of length `N`, accepts iff there exists a lexicographically first hard truth table
`T : Fin (N ^ (k + 2)) → Bool` (against `PHCircuit (N + 1) (N ^ k + k)`) and `x` is the
interleaved 1-hot encoding of a valid tuple `f` with `T(f) = true`. -/
def kannanDiagLang (k : ℕ) (x : List Bool) : Bool :=
  let d := k + 2
  let N := x.length
  decide (∃ T : Fin (N ^ d) → Bool,
    IsHardTT k N T ∧
    (∀ T' : Fin (N ^ d) → Bool, lexLtVec T' T → ¬ IsHardTT k N T') ∧
    (∃ f : Fin d → Fin N,
      ValidTuple d N f ∧
      List.ofFn (vecOfTuple d N f) = x ∧
      T (tupleIndexFin d N f) = true))

/-- **Unconditional Fixed-Polynomial Lower Bound for `kannanDiagLang k`**:
For EVERY `k : ℕ`, `kannanDiagLang k ∉ InSizePolyPow k`. -/
theorem kannanDiagLang_not_in_sizePolyPow (k : ℕ) :
    kannanDiagLang k ∉ InSizePolyPow k := by
  intro hIn
  obtain ⟨N, _, hCard⟩ := exists_shannon_input_length k
  obtain ⟨T, ⟨hTHard, hTMin⟩, hTUniq⟩ :=
    exists_unique_lexFirstHardTT (exists_hardTT_of_card_lt hCard)
  obtain ⟨c, hc⟩ := hIn N
  let cLift : PHCircuit (N + 1) (N ^ k + k) := liftCircuitInput c
  obtain ⟨f, hfValid, hfNe⟩ := hTHard cLift
  apply hfNe
  have hEvalC : cLift.eval (appendFalse (vecOfTuple (k + 2) N f)) =
      kannanDiagLang k (List.ofFn (vecOfTuple (k + 2) N f)) := by
    dsimp only [cLift]
    rw [liftCircuitInput_eval, hc]
  rw [hEvalC]
  have hLen : (List.ofFn (vecOfTuple (k + 2) N f)).length = N := List.length_ofFn
  apply Bool.eq_iff_iff.mpr
  simp only [kannanDiagLang, decide_eq_true_eq]
  generalize hM : (List.ofFn (vecOfTuple (k + 2) N f)).length = M
  have hMN : M = N := hM.symm.trans hLen
  subst hMN
  constructor
  · rintro ⟨T', hT'Hard, hT'Min, f', hf'Valid, hf'Eq, hT'True⟩
    have hEqT : T' = T := hTUniq T' ⟨hT'Hard, hT'Min⟩
    subst hEqT
    have hVecEq : vecOfTuple (k + 2) M f' = vecOfTuple (k + 2) M f := by
      have h := congrArg (listToVec M) hf'Eq
      simpa using h
    have hfEq : f' = f := vecOfTuple_injective hf'Valid hVecEq
    subst hfEq
    exact hT'True
  · intro hTTrue
    exact ⟨T, hTHard, hTMin, f, hfValid, rfl, hTTrue⟩

end PartA_HardTruthTable

/-! ### Section A.4: `kannanDiagLang k ∈ SigmaP C 3` in Pure `PolyPredClass` & Kannan's Theorem -/

section PartA_Sigma3AndKannan

/-- Derived closure of `PolyPredClass` under bounded universal quantification over `Fin`. -/
theorem bounded_forall_mem (C : PolyPredClass)
    {P : List Bool → Bool} {g : List Bool → List Bool} (q : Polynomial ℕ)
    (hP : P ∈ C.langs) (hg : g ∈ C.funs) :
    (fun u => decide (∀ i : Fin (q.eval (g u).length),
      P (pairBits u (List.replicate i.1 false)) = true)) ∈ C.langs := by
  have hEx := C.bounded_exists_mem q (C.not_mem hP) hg
  have hNot := C.not_mem hEx
  have hEq :
      (fun u => decide (∀ i : Fin (q.eval (g u).length),
        P (pairBits u (List.replicate i.1 false)) = true)) =
      complLang (fun u => decide (∃ i : Fin (q.eval (g u).length),
        complLang P (pairBits u (List.replicate i.1 false)) = true)) := by
    funext u
    simp only [complLang_apply]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_exists,
      Bool.not_eq_false]
  rw [hEq]
  exact hNot

/-- Derived closure of `PolyPredClass` under Boolean biconditional `a == b`. -/
theorem beq_mem (C : PolyPredClass) {L₁ L₂ : List Bool → Bool}
    (h₁ : L₁ ∈ C.langs) (h₂ : L₂ ∈ C.langs) :
    (fun x => L₁ x == L₂ x) ∈ C.langs := by
  have hEq : (fun x => L₁ x == L₂ x) =
      fun x => (L₁ x && L₂ x) || (complLang L₁ x && complLang L₂ x) := by
    funext x
    simp only [complLang_apply]
    cases L₁ x <;> cases L₂ x <;> rfl
  rw [hEq]
  exact C.or_mem (C.and_mem h₁ h₂) (C.and_mem (C.not_mem h₁) (C.not_mem h₂))

/-- Derived closure of `PolyPredClass` under Boolean implication `!a || b`. -/
theorem imp_mem (C : PolyPredClass) {L₁ L₂ : List Bool → Bool}
    (h₁ : L₁ ∈ C.langs) (h₂ : L₂ ∈ C.langs) :
    (fun x => !(L₁ x) || L₂ x) ∈ C.langs :=
  C.or_mem (C.not_mem h₁) h₂

/-- Derived closure of `PolyPredClass` under strict length comparison `(f z).length < (g z).length`. -/
theorem len_lt_mem (C : PolyPredClass) {f g : List Bool → List Bool}
    (hf : f ∈ C.funs) (hg : g ∈ C.funs) :
    (fun z => decide ((f z).length < (g z).length)) ∈ C.langs := by
  have hLe := C.len_le_poly_mem Polynomial.X hg hf
  have hNot := C.not_mem hLe
  have hEq : (fun z => decide ((f z).length < (g z).length)) =
      complLang (fun z => decide ((g z).length ≤ Polynomial.X.eval (f z).length)) := by
    funext z
    simp only [complLang_apply, Polynomial.eval_X]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_le]
  rw [hEq]
  exact hNot

/-- Extract the `idx.length`-th contiguous block of length `p.eval x.length` from `arr`,
built directly from `lautemannXorSlice` in `PolyPredClass`. -/
def sliceBlock (p : Polynomial ℕ) (x arr idx : List Bool) : List Bool :=
  (unpairBits (lautemannXorSlice p (pairBits (pairBits (pairBits (pairBits x []) arr) []) idx))).2

theorem sliceBlock_eq (p : Polynomial ℕ) (x arr idx : List Bool) :
    sliceBlock p x arr idx =
      List.ofFn fun a : Fin (p.eval x.length) =>
        arr.getD (idx.length * p.eval x.length + a.1) false := by
  unfold sliceBlock lautemannXorSlice
  simp only [unpairBits_pairBits]
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    simp only [List.getElem_ofFn, List.getD_nil, Bool.xor_false, Fin.val_cast]

theorem sliceBlock_mem_funs (C : PolyPredClass) (p : Polynomial ℕ)
    {fX fArr fIdx : List Bool → List Bool}
    (hfX : fX ∈ C.funs) (hfArr : fArr ∈ C.funs) (hfIdx : fIdx ∈ C.funs) :
    (fun u => sliceBlock p (fX u) (fArr u) (fIdx u)) ∈ C.funs := by
  let g1 : List Bool → List Bool := fun u => pairBits (fX u) []
  let g2 : List Bool → List Bool := fun u => pairBits (g1 u) (fArr u)
  let g3 : List Bool → List Bool := fun u => pairBits (g2 u) []
  let g4 : List Bool → List Bool := fun u => pairBits (g3 u) (fIdx u)
  have hg1 : g1 ∈ C.funs := C.pair_fun hfX (C.const_fun [])
  have hg2 : g2 ∈ C.funs := C.pair_fun hg1 hfArr
  have hg3 : g3 ∈ C.funs := C.pair_fun hg2 (C.const_fun [])
  have hg4 : g4 ∈ C.funs := C.pair_fun hg3 hfIdx
  have hg5 : (lautemannXorSlice p ∘ g4) ∈ C.funs := C.comp_fun (C.lautemannXorSlice_fun p) hg4
  have hg6 : ((fun z => (unpairBits z).2) ∘ (lautemannXorSlice p ∘ g4)) ∈ C.funs :=
    C.comp_fun C.snd_unpair_fun hg5
  have hEq : (fun u => sliceBlock p (fX u) (fArr u) (fIdx u)) =
      ((fun z => (unpairBits z).2) ∘ (lautemannXorSlice p ∘ g4)) := by
    funext u
    rfl
  rw [hEq]
  exact hg6

/-- Trivial 0-gate identity circuit on 1 input bit, used to extract `l.getD 0 false` via `cvpEval`. -/
private def idCircuit1 : PHCircuit 1 0 where
  gates k := Fin.elim0 k
  out := ⟨0, by omega⟩

private lemma idCircuit1_eval (v : Fin 1 → Bool) : idCircuit1.eval v = v 0 := by
  simp [PHCircuit.eval, idCircuit1, evalWires]

/-- Reading the first bit `l.getD 0 false` of a bitstring is in `C.langs` for every `C : PolyPredClass`. -/
theorem headBit_mem (C : PolyPredClass) {f : List Bool → List Bool}
    (hf : f ∈ C.funs) : (fun u => (f u).getD 0 false) ∈ C.langs := by
  have hm : ∀ n : ℕ, 0 < (Polynomial.C 1 : Polynomial ℕ).eval n := by simp
  have hCvp := C.cvp_mem (Polynomial.C 1) 0 hm
  have hIn : (fun u => pairBits (pairBits (encodeCircuit idCircuit1) (f u)) []) ∈ C.funs :=
    C.pair_fun (C.pair_fun (C.const_fun (encodeCircuit idCircuit1)) hf) (C.const_fun [])
  have hComp := C.comp_lang hCvp hIn
  have hEq : (fun u => (f u).getD 0 false) =
      (cvpEval (Polynomial.C 1) 0 hm ∘
        fun u => pairBits (pairBits (encodeCircuit idCircuit1) (f u)) []) := by
    funext u
    dsimp only [Function.comp_apply, cvpEval]
    rw [unpairBits_pairBits]; dsimp only
    rw [unpairBits_pairBits]; dsimp only
    have hM1 : (Polynomial.C 1 : Polynomial ℕ).eval ([] : List Bool).length = 1 := by simp
    have hS0 : (0 : Polynomial ℕ).eval ([] : List Bool).length = 0 := by simp
    generalize_proofs hPos
    revert hPos
    rw [hM1, hS0]
    intro hPos
    rw [decodeCircuit_encodeCircuit hPos idCircuit1, idCircuit1_eval]
    rfl
  rw [hEq]
  exact hComp

/-- Reading the `idx.length`-th bit `arr.getD idx.length false` is in `C.langs`. -/
theorem getBit_mem (C : PolyPredClass)
    {fArr fIdx : List Bool → List Bool}
    (hfArr : fArr ∈ C.funs) (hfIdx : fIdx ∈ C.funs) :
    (fun u => (fArr u).getD (fIdx u).length false) ∈ C.langs := by
  have hSlice := sliceBlock_mem_funs C (Polynomial.C 1) (C.const_fun []) hfArr hfIdx
  have hHead := headBit_mem C hSlice
  have hEq : (fun u => (fArr u).getD (fIdx u).length false) =
      fun u => (sliceBlock (Polynomial.C 1) [] (fArr u) (fIdx u)).getD 0 false := by
    funext u
    rw [sliceBlock_eq]
    simp [List.getD_eq_getElem?_getD]
  rw [hEq]
  exact hHead

/-- Read bit `tupleIndex d x.length (fun r => (idxs r).length)` from a flat bitstring `arr`
of length `x.length ^ d`, by iterating `sliceBlock` `d` times. -/
noncomputable def readMultiDim : (d : ℕ) → List Bool → List Bool → (Fin d → List Bool) → Bool
  | 0, _, arr, _ => arr.getD 0 false
  | d' + 1, x, arr, idxs =>
      readMultiDim d' x (sliceBlock (Polynomial.X ^ d') x arr (idxs 0)) (fun r => idxs r.succ)

theorem readMultiDim_eq : ∀ (d : ℕ) (x arr : List Bool) (idxs : Fin d → List Bool),
    (∀ r : Fin d, (idxs r).length < x.length) →
    readMultiDim d x arr idxs = arr.getD (tupleIndex d x.length (fun r => (idxs r).length)) false
  | 0, _, _, _, _ => rfl
  | d' + 1, x, arr, idxs, hLt => by
    simp only [readMultiDim, tupleIndex]
    rw [readMultiDim_eq d' x _ (fun r => idxs r.succ) (fun r => hLt r.succ)]
    rw [sliceBlock_eq]
    have hPosLt : tupleIndex d' x.length (fun r => (idxs r.succ).length) < x.length ^ d' :=
      tupleIndex_lt d' x.length (fun r => (idxs r.succ).length) (fun r => hLt r.succ)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, Polynomial.eval_pow, Polynomial.eval_X,
      dif_pos hPosLt, Option.getD_some, Fin.val_cast]

theorem readMultiDim_mem_langs (C : PolyPredClass) :
    ∀ (d : ℕ) {fX fArr : List Bool → List Bool} {fIdxs : Fin d → List Bool → List Bool},
      fX ∈ C.funs → fArr ∈ C.funs → (∀ r : Fin d, fIdxs r ∈ C.funs) →
      (fun u => readMultiDim d (fX u) (fArr u) (fun r => fIdxs r u)) ∈ C.langs
  | 0, _, _, _, _, hfArr, _ => headBit_mem C hfArr
  | d' + 1, fX, fArr, fIdxs, hfX, hfArr, hfIdxs => by
    simp only [readMultiDim]
    have hBlk := sliceBlock_mem_funs C (Polynomial.X ^ d') hfX hfArr (hfIdxs 0)
    exact readMultiDim_mem_langs C d' hfX hBlk (fun r => hfIdxs r.succ)

/-- Helper: finite disjunction over `Fin d` of `C.langs` predicates stays in `C.langs`. -/
theorem fin_exists_mem (C : PolyPredClass) :
    ∀ (d : ℕ) (P : Fin d → List Bool → Bool),
      (∀ r : Fin d, P r ∈ C.langs) →
      (fun u => decide (∃ r : Fin d, P r u = true)) ∈ C.langs
  | 0, _, _ => by
    simpa using C.const_mem false
  | d' + 1, P, hP => by
    have hTail := fin_exists_mem C d' (fun r => P r.succ) (fun r => hP r.succ)
    have hOr := C.or_mem (hP 0) hTail
    have hEq : (fun u => decide (∃ r : Fin (d' + 1), P r u = true)) =
        fun u => P 0 u || decide (∃ r : Fin d', P r.succ u = true) := by
      funext u
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, Bool.or_eq_true, Fin.exists_fin_succ]
    rw [hEq]
    exact hOr

/-- Helper: finite conjunction over `Fin d` of `C.langs` predicates stays in `C.langs`. -/
theorem fin_forall_mem (C : PolyPredClass) (d : ℕ) (P : Fin d → List Bool → Bool)
    (hP : ∀ r : Fin d, P r ∈ C.langs) :
    (fun u => decide (∀ r : Fin d, P r u = true)) ∈ C.langs := by
  have hEx := fin_exists_mem C d (fun r => complLang (P r)) (fun r => C.not_mem (hP r))
  have hEq : (fun u => decide (∀ r : Fin d, P r u = true)) =
      complLang (fun u => decide (∃ r : Fin d, complLang (P r) u = true)) := by
    funext u
    simp only [complLang_apply]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_exists,
      Bool.not_eq_false]
  rw [hEq]
  exact C.not_mem hEx

/-- Helper: `bitLoop` builds `List.ofFn f` whenever `stepBit` depends only on `acc.length`. -/
private lemma bitLoop_eq_ofFn (stepBit : List Bool → Bool) (f : ℕ → Bool) (u : List Bool)
    (hStep : ∀ acc : List Bool, stepBit (pairBits u acc) = f acc.length) :
    ∀ m : ℕ, bitLoop stepBit m u = List.ofFn fun p : Fin m => f p.1
  | 0 => rfl
  | m + 1 => by
    simp only [bitLoop]
    rw [bitLoop_eq_ofFn stepBit f u hStep m, hStep]
    simp only [List.length_ofFn]
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      by_cases hi : i < m
      · rw [List.getElem_append_left (by simp [hi])]
        simp only [List.getElem_ofFn]
      · have hEq : i = m := by simp at hi₂; omega
        subst hEq
        rw [List.getElem_append_right (by simp)]
        simp only [List.length_ofFn, Nat.sub_self, List.getElem_cons_zero, List.getElem_ofFn]

/-- Build the interleaved 1-hot `x.length`-bit vector for `idxs : Fin d → List Bool` inside `C.funs`. -/
theorem vecOfTuple_mem_funs (C : PolyPredClass) (d : ℕ)
    {fX : List Bool → List Bool} {fIdxs : Fin d → List Bool → List Bool}
    (hfX : fX ∈ C.funs) (hfIdxs : ∀ r : Fin d, fIdxs r ∈ C.funs) :
    (fun u => List.ofFn fun p : Fin (fX u).length =>
      decide (∃ r : Fin d, p.1 = d * (fIdxs r u).length + r.1)) ∈ C.funs := by
  let stepBit : List Bool → Bool := fun w =>
    decide (∃ r : Fin d, (unpairBits w).2.length =
      (Polynomial.C d * Polynomial.X + Polynomial.C r.1).eval (fIdxs r (unpairBits w).1).length)
  have hStep : stepBit ∈ C.langs := by
    have hF := fin_exists_mem C d (fun r w =>
      decide ((unpairBits w).2.length =
        (Polynomial.C d * Polynomial.X + Polynomial.C r.1).eval (fIdxs r (unpairBits w).1).length))
      (fun r => C.len_eq_poly_mem (Polynomial.C d * Polynomial.X + Polynomial.C r.1)
        C.snd_unpair_fun (C.comp_fun (hfIdxs r) C.fst_unpair_fun))
    have hEqS : stepBit = (fun u => decide (∃ r : Fin d,
        decide ((unpairBits u).2.length =
          (Polynomial.C d * Polynomial.X + Polynomial.C r.1).eval
            (fIdxs r (unpairBits u).1).length) = true)) := by
      funext u
      simp [stepBit]
    rw [hEqS]
    exact hF
  have hLoop := C.bitLoop_fun Polynomial.X hStep hfX
  have hEq :
      (fun u => List.ofFn fun p : Fin (fX u).length =>
        decide (∃ r : Fin d, p.1 = d * (fIdxs r u).length + r.1)) =
      (fun u => bitLoop stepBit (Polynomial.X.eval (fX u).length) u) := by
    funext u
    simp only [Polynomial.eval_X]
    symm
    refine bitLoop_eq_ofFn stepBit
      (fun p => decide (∃ r : Fin d, p = d * (fIdxs r u).length + r.1)) u ?_ (fX u).length
    intro acc
    simp [stepBit, unpairBits_pairBits]
  rw [hEq]
  exact hLoop

private lemma forall_fin_congr {a b : ℕ} (h : a = b) (P : ℕ → Prop) :
    (∀ i : Fin a, P i.1) ↔ (∀ i : Fin b, P i.1) := by
  subst h; rfl

private lemma exists_fin_congr_nat {a b : ℕ} (h : a = b) (P : ℕ → Prop) :
    (∃ i : Fin a, P i.1) ↔ (∃ i : Fin b, P i.1) := by
  subst h; rfl

private lemma exists_fin_fun_congr {d a b : ℕ} (h : a = b) (P : (Fin d → ℕ) → Prop) :
    (∃ f : Fin d → Fin a, P (fun r => (f r).1)) ↔
    (∃ f : Fin d → Fin b, P (fun r => (f r).1)) := by
  subst h; rfl

private lemma lexLtVec_listToVec_congr {a b : ℕ} (h : a = b) (u v : List Bool) :
    lexLtVec (listToVec a u) (listToVec a v) ↔ lexLtVec (listToVec b u) (listToVec b v) := by
  subst h; rfl

/-- Equality of two lists of length `(fX u).length` is in `C.langs`. -/
theorem list_eq_of_len_mem_langs (C : PolyPredClass)
    {fX fA fB : List Bool → List Bool}
    (hfX : fX ∈ C.funs) (hfA : fA ∈ C.funs) (hfB : fB ∈ C.funs)
    (hLenA : ∀ u, (fA u).length = (fX u).length)
    (hLenB : ∀ u, (fB u).length = (fX u).length) :
    (fun u => decide (fA u = fB u)) ∈ C.langs := by
  have hBitA := getBit_mem C (C.comp_fun hfA C.fst_unpair_fun) C.snd_unpair_fun
  have hBitB := getBit_mem C (C.comp_fun hfB C.fst_unpair_fun) C.snd_unpair_fun
  have hBeq := beq_mem C hBitA hBitB
  have hAll := bounded_forall_mem C Polynomial.X hBeq hfX
  have hEq : (fun u => decide (fA u = fB u)) =
      (fun u => decide (∀ i : Fin (Polynomial.X.eval (fX u).length),
        ((fA (unpairBits (pairBits u (List.replicate i.1 false))).1).getD
          (unpairBits (pairBits u (List.replicate i.1 false))).2.length false ==
         (fB (unpairBits (pairBits u (List.replicate i.1 false))).1).getD
          (unpairBits (pairBits u (List.replicate i.1 false))).2.length false) = true)) := by
    funext u
    simp only [unpairBits_pairBits, List.length_replicate, beq_iff_eq]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [forall_fin_congr (by simp : Polynomial.X.eval (fX u).length = (fX u).length)
      (fun k => (fA u).getD k false = (fB u).getD k false)]
    constructor
    · intro h i
      rw [h]
    · intro h
      apply List.ext_getElem
      · rw [hLenA u, hLenB u]
      · intro i hi₁ hi₂
        have hi := h ⟨i, by rw [← hLenA u]; exact hi₁⟩
        simpa [List.getD_eq_getElem?_getD, hi₁, hi₂] using hi
  rw [hEq]
  exact hAll

/-- `d`-fold nested bounded existential quantification over `Fin d → Fin (fX u).length` preserves
membership in `C.langs`. -/
theorem nested_exists_mem (C : PolyPredClass) :
    ∀ (d : ℕ) (fX : List Bool → List Bool)
      (P : List Bool → (Fin d → List Bool) → Bool),
      fX ∈ C.funs →
      (∀ (gBase : List Bool → List Bool) (gIdxs : Fin d → List Bool → List Bool),
        gBase ∈ C.funs → (∀ r : Fin d, gIdxs r ∈ C.funs) →
        (fun w => P (gBase w) (fun r => gIdxs r w)) ∈ C.langs) →
      (fun u => decide (∃ f : Fin d → Fin (fX u).length,
        P u (fun r => List.replicate (f r).1 false) = true)) ∈ C.langs
  | 0, fX, P, _, hP => by
    have h0 := hP id (fun r => Fin.elim0 r) C.id_fun (fun r => Fin.elim0 r)
    have hEq : (fun u => decide (∃ f : Fin 0 → Fin (fX u).length,
        P u (fun r => List.replicate (f r).1 false) = true)) =
        (fun w => P (id w) fun r => (Fin.elim0 r : List Bool → List Bool) w) := by
      funext u
      simp only [id_eq]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨f, hf⟩
        have hFun : (fun r : Fin 0 => List.replicate (f r).1 false) =
            fun r => (Fin.elim0 r : List Bool → List Bool) u := by
          funext r; exact Fin.elim0 r
        rwa [← hFun]
      · intro h
        refine ⟨fun r => Fin.elim0 r, ?_⟩
        have hFun : (fun r : Fin 0 => List.replicate ((Fin.elim0 r : Fin (fX u).length).1) false) =
            fun r => (Fin.elim0 r : List Bool → List Bool) u := by
          funext r; exact Fin.elim0 r
        rwa [hFun]
    rw [hEq]
    exact h0
  | d' + 1, fX, P, hfX, hP => by
    let fX' : List Bool → List Bool := fun w => fX (unpairBits w).1
    have hfX' : fX' ∈ C.funs := C.comp_fun hfX C.fst_unpair_fun
    let P' : List Bool → (Fin d' → List Bool) → Bool :=
      fun w tailIdxs => P (unpairBits w).1 (Fin.cons (unpairBits w).2 tailIdxs)
    have hP' : ∀ (gBase : List Bool → List Bool) (gIdxs : Fin d' → List Bool → List Bool),
        gBase ∈ C.funs → (∀ r : Fin d', gIdxs r ∈ C.funs) →
        (fun w => P' (gBase w) (fun r => gIdxs r w)) ∈ C.langs := by
      intro gBase gIdxs hgBase hgIdxs
      let gIdxsAll : Fin (d' + 1) → List Bool → List Bool :=
        Fin.cons (fun w => (unpairBits (gBase w)).2) gIdxs
      have hgAll : ∀ r : Fin (d' + 1), gIdxsAll r ∈ C.funs := by
        intro r
        refine Fin.cases ?_ ?_ r
        · have hSnd : (fun w => (unpairBits (gBase w)).2) ∈ C.funs :=
            C.comp_fun C.snd_unpair_fun hgBase
          simpa only [gIdxsAll, Fin.cons_zero] using hSnd
        · intro r'
          simpa only [gIdxsAll, Fin.cons_succ] using hgIdxs r'
      have hRes := hP (fun w => (unpairBits (gBase w)).1) gIdxsAll
        (C.comp_fun C.fst_unpair_fun hgBase) hgAll
      have hFunEq : (fun w => P' (gBase w) (fun r => gIdxs r w)) =
          (fun w => P (unpairBits (gBase w)).1 (fun r => gIdxsAll r w)) := by
        funext w
        dsimp only [P', gIdxsAll]
        congr 1
        funext r
        refine Fin.cases rfl (fun _ => rfl) r
      rw [hFunEq]
      exact hRes
    have hInner := nested_exists_mem C d' fX' P' hfX' hP'
    have hOuter := C.bounded_exists_mem Polynomial.X hInner hfX
    have hEq :
        (fun u => decide (∃ f : Fin (d' + 1) → Fin (fX u).length,
          P u (fun r => List.replicate (f r).1 false) = true)) =
        (fun u => decide (∃ i : Fin (Polynomial.X.eval (fX u).length),
          decide (∃ tail : Fin d' → Fin (fX' (pairBits u (List.replicate i.1 false))).length,
            P' (pairBits u (List.replicate i.1 false))
              (fun r => List.replicate (tail r).1 false) = true) = true)) := by
      funext u
      simp only [fX', P', unpairBits_pairBits]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      rw [exists_fin_congr_nat (by simp : Polynomial.X.eval (fX u).length = (fX u).length)
        (fun iNat => ∃ tail : Fin d' → Fin (fX (unpairBits (pairBits u (List.replicate iNat false))).1).length,
          P u (Fin.cons (List.replicate iNat false) (fun r => List.replicate (tail r).1 false)) = true)]
      constructor
      · rintro ⟨f, hf⟩
        refine ⟨f 0, ?_⟩
        rw [exists_fin_fun_congr (by simp : (fX (unpairBits (pairBits u (List.replicate (f 0).1 false))).1).length = (fX u).length)
          (fun t => P u (Fin.cons (List.replicate (f 0).1 false) (fun r => List.replicate (t r) false)) = true)]
        refine ⟨fun r => f r.succ, ?_⟩
        have hCons : Fin.cons (List.replicate (f 0).1 false)
            (fun r : Fin d' => List.replicate (f r.succ).1 false) =
            (fun r : Fin (d' + 1) => List.replicate (f r).1 false) := by
          funext r
          refine Fin.cases rfl (fun _ => rfl) r
        rwa [hCons]
      · rintro ⟨i, hTailEx⟩
        rw [exists_fin_fun_congr (by simp : (fX (unpairBits (pairBits u (List.replicate i.1 false))).1).length = (fX u).length)
          (fun t => P u (Fin.cons (List.replicate i.1 false) (fun r => List.replicate (t r) false)) = true)] at hTailEx
        obtain ⟨tail, hTail⟩ := hTailEx
        let fAll : Fin (d' + 1) → Fin (fX u).length := Fin.cons i tail
        refine ⟨fAll, ?_⟩
        have hCons : (fun r : Fin (d' + 1) => List.replicate (fAll r).1 false) =
            Fin.cons (List.replicate i.1 false) (fun r : Fin d' => List.replicate (tail r).1 false) := by
          funext r
          refine Fin.cases rfl (fun _ => rfl) r
        rwa [hCons]
    rw [hEq]
    exact hOuter

/-- `d`-fold nested bounded universal quantification over `Fin d → Fin (fX u).length` preserves
membership in `C.langs`. -/
theorem nested_forall_mem (C : PolyPredClass) (d : ℕ)
    (fX : List Bool → List Bool) (P : List Bool → (Fin d → List Bool) → Bool)
    (hfX : fX ∈ C.funs)
    (hP : ∀ (gBase : List Bool → List Bool) (gIdxs : Fin d → List Bool → List Bool),
      gBase ∈ C.funs → (∀ r : Fin d, gIdxs r ∈ C.funs) →
      (fun w => P (gBase w) (fun r => gIdxs r w)) ∈ C.langs) :
    (fun u => decide (∀ f : Fin d → Fin (fX u).length,
      P u (fun r => List.replicate (f r).1 false) = true)) ∈ C.langs := by
  have hEx := nested_exists_mem C d fX (fun u idxs => !(P u idxs)) hfX (fun gB gI hgB hgI =>
    C.not_mem (hP gB gI hgB hgI))
  have hEq :
      (fun u => decide (∀ f : Fin d → Fin (fX u).length,
        P u (fun r => List.replicate (f r).1 false) = true)) =
      complLang (fun u => decide (∃ f : Fin d → Fin (fX u).length,
        (!(P u (fun r => List.replicate (f r).1 false))) = true)) := by
    funext u
    simp only [complLang_apply]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_exists,
      Bool.not_eq_false]
  rw [hEq]
  exact C.not_mem hEx

/-- Lexicographic strict comparison on bitstrings of length `q.eval (fX u).length` is in `C.langs`. -/
theorem lexLt_mem_langs (C : PolyPredClass) (q : Polynomial ℕ)
    {fX fU fV : List Bool → List Bool}
    (hfX : fX ∈ C.funs) (hfU : fU ∈ C.funs) (hfV : fV ∈ C.funs) :
    (fun z => decide (lexLtVec
      (listToVec (q.eval (fX z).length) (fU z))
      (listToVec (q.eval (fX z).length) (fV z)))) ∈ C.langs := by
  let wZ : List Bool → List Bool := fun w => (unpairBits (unpairBits w).1).1
  let wJ : List Bool → List Bool := fun w => (unpairBits (unpairBits w).1).2
  let wA : List Bool → List Bool := fun w => (unpairBits w).2
  have hwZ : wZ ∈ C.funs := C.comp_fun C.fst_unpair_fun C.fst_unpair_fun
  have hwJ : wJ ∈ C.funs := C.comp_fun C.snd_unpair_fun C.fst_unpair_fun
  have hwA : wA ∈ C.funs := C.snd_unpair_fun
  have hInner : (fun w => !(decide ((wA w).length < (wJ w).length)) ||
      ((fU (wZ w)).getD (wA w).length false == (fV (wZ w)).getD (wA w).length false)) ∈ C.langs :=
    imp_mem C (len_lt_mem C hwA hwJ)
      (beq_mem C (getBit_mem C (C.comp_fun hfU hwZ) hwA)
                 (getBit_mem C (C.comp_fun hfV hwZ) hwA))
  let vZ : List Bool → List Bool := fun v => (unpairBits v).1
  let vJ : List Bool → List Bool := fun v => (unpairBits v).2
  have hvZ : vZ ∈ C.funs := C.fst_unpair_fun
  have hvJ : vJ ∈ C.funs := C.snd_unpair_fun
  have hPrefAll := bounded_forall_mem C q hInner (C.comp_fun hfX hvZ)
  have hUjFalse := C.not_mem (getBit_mem C (C.comp_fun hfU hvZ) hvJ)
  have hVjTrue := getBit_mem C (C.comp_fun hfV hvZ) hvJ
  have hBody := C.and_mem hPrefAll (C.and_mem hUjFalse hVjTrue)
  have hOuter := C.bounded_exists_mem q hBody hfX
  have hEq :
      (fun z => decide (lexLtVec
        (listToVec (q.eval (fX z).length) (fU z))
        (listToVec (q.eval (fX z).length) (fV z)))) =
      (fun z => decide (∃ j : Fin (q.eval (fX z).length),
        (decide (∀ a : Fin (q.eval (fX (vZ (pairBits z (List.replicate j.1 false)))).length),
          (!(decide ((wA (pairBits (pairBits z (List.replicate j.1 false)) (List.replicate a.1 false))).length <
             (wJ (pairBits (pairBits z (List.replicate j.1 false)) (List.replicate a.1 false))).length)) ||
           ((fU (wZ (pairBits (pairBits z (List.replicate j.1 false)) (List.replicate a.1 false)))).getD
              (wA (pairBits (pairBits z (List.replicate j.1 false)) (List.replicate a.1 false))).length false ==
            (fV (wZ (pairBits (pairBits z (List.replicate j.1 false)) (List.replicate a.1 false)))).getD
              (wA (pairBits (pairBits z (List.replicate j.1 false)) (List.replicate a.1 false))).length false)) = true) &&
        (complLang (fun v => (fU (vZ v)).getD (vJ v).length false) (pairBits z (List.replicate j.1 false)) &&
         (fV (vZ (pairBits z (List.replicate j.1 false)))).getD
           (vJ (pairBits z (List.replicate j.1 false))).length false)) = true)) := by
    funext z
    simp only [vZ, vJ, wZ, wJ, wA, unpairBits_pairBits, List.length_replicate, complLang_apply]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, decide_eq_true_eq]
    simp only [lexLtVec, listToVec, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not, not_lt, beq_iff_eq]
    refine exists_congr fun j => ?_
    rw [forall_fin_congr
      (by simp : q.eval (fX (unpairBits (pairBits z (List.replicate j.1 false))).1).length = q.eval (fX z).length)
      (fun aNat => j.1 ≤ aNat ∨ (fU z).getD aNat false = (fV z).getD aNat false)]
    constructor
    · rintro ⟨hPref, hUj, hVj⟩
      refine ⟨fun a => ?_, hUj, hVj⟩
      by_cases ha : a.1 < j.1
      · exact Or.inr (hPref a ha)
      · exact Or.inl (Nat.le_of_not_lt ha)
    · rintro ⟨hPref, hUj, hVj⟩
      refine ⟨fun a ha => ?_, hUj, hVj⟩
      rcases hPref a with hLe | hEqA
      · omega
      · exact hEqA
  rw [hEq]
  exact hOuter

/-- Circuit size polynomial `s(n) = n ^ k + k`. -/
noncomputable def kannanSizePoly (k : ℕ) : Polynomial ℕ :=
  Polynomial.X ^ k + Polynomial.C k

/-- Circuit input-width polynomial `n + 1` (strictly positive everywhere for `cvpEval`). -/
noncomputable def kannanWidthPoly : Polynomial ℕ :=
  Polynomial.X + Polynomial.C 1

theorem kannanWidthPoly_pos (n : ℕ) : 0 < kannanWidthPoly.eval n := by
  simp [kannanWidthPoly]

theorem kannanWidthPoly_eval (n : ℕ) : kannanWidthPoly.eval n = n + 1 := by
  simp [kannanWidthPoly]

theorem kannanSizePoly_eval (k n : ℕ) : (kannanSizePoly k).eval n = n ^ k + k := by
  simp [kannanSizePoly]

private lemma cvpEval_kannan (k : ℕ) (encC inp x : List Bool) :
    cvpEval kannanWidthPoly (kannanSizePoly k) kannanWidthPoly_pos
      (pairBits (pairBits encC inp) x) =
    (decodeCircuit (n := x.length + 1) (s := x.length ^ k + k) (by omega) encC).eval
      (listToVec (x.length + 1) inp) := by
  dsimp only [cvpEval]
  rw [unpairBits_pairBits]; dsimp only
  rw [unpairBits_pairBits]; dsimp only
  have hM : kannanWidthPoly.eval x.length = x.length + 1 := kannanWidthPoly_eval x.length
  have hS : (kannanSizePoly k).eval x.length = x.length ^ k + k := kannanSizePoly_eval k x.length
  generalize_proofs hPos
  revert hPos
  rw [hM, hS]
  intro _
  rfl

/-- Polynomial upper bound on `circuitEncLen (n + 1) (n ^ k + k)`. -/
noncomputable def kannanCircEncPoly (k : ℕ) : Polynomial ℕ :=
  kannanSizePoly k * (Polynomial.C 3 + Polynomial.C 2 * (kannanWidthPoly + kannanSizePoly k)) +
    (kannanWidthPoly + kannanSizePoly k)

theorem kannanCircEncPoly_eval (k n : ℕ) :
    (kannanCircEncPoly k).eval n = circuitEncLen (n + 1) (n ^ k + k) := by
  simp [kannanCircEncPoly, kannanSizePoly, kannanWidthPoly, circuitEncLen, gateEncLen]

/-- Helper: validity of a `d`-tuple of unary indices with respect to `gX` is in `C.langs`. -/
private lemma validTuple_mem_langs (C : PolyPredClass) (d : ℕ)
    {gX : List Bool → List Bool} {gIdxs : Fin d → List Bool → List Bool}
    (hgX : gX ∈ C.funs) (hgIdxs : ∀ r : Fin d, gIdxs r ∈ C.funs) :
    (fun w => decide (∀ r : Fin d, d * ((gIdxs r w).length + 1) ≤ (gX w).length)) ∈ C.langs := by
  have hF := fin_forall_mem C d (fun r w =>
    decide (d * ((gIdxs r w).length + 1) ≤ (gX w).length)) (fun r => by
    have hNotGt := C.not_mem (C.len_le_poly_mem
      (Polynomial.C d * (Polynomial.X + Polynomial.C 1))
      (C.append_fun (C.const_fun [false]) hgX) (hgIdxs r))
    have hEq : (fun w => decide (d * ((gIdxs r w).length + 1) ≤ (gX w).length)) =
        complLang (fun w => decide (([false] ++ gX w).length ≤
          (Polynomial.C d * (Polynomial.X + Polynomial.C 1)).eval (gIdxs r w).length)) := by
      funext w
      simp only [complLang_apply, List.length_append, List.length_singleton,
        Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
      omega
    rw [hEq]
    exact hNotGt)
  simpa only [decide_eq_true_eq] using hF

/-- Base predicate checking whether decoded circuit `encC` disagrees with truth table `T` on some
valid `(k + 2)`-tuple input of length `x.length`. -/
private noncomputable def kannanDisagreeTuple (k : ℕ) (u : List Bool)
    (idxs : Fin (k + 2) → List Bool) : Bool :=
  let d := k + 2
  let x := (unpairBits (unpairBits u).1).1
  let T := (unpairBits (unpairBits u).1).2
  let encC := (unpairBits u).2
  let valid := decide (∀ r : Fin d, d * ((idxs r).length + 1) ≤ x.length)
  let inp := List.ofFn fun p : Fin x.length =>
    decide (∃ r : Fin d, p.1 = d * (idxs r).length + r.1)
  let cVal := cvpEval kannanWidthPoly (kannanSizePoly k) kannanWidthPoly_pos
    (pairBits (pairBits encC inp) x)
  let tVal := readMultiDim d x T idxs
  valid && !(cVal == tVal)

private noncomputable def kannanDisagreeCheck (k : ℕ) (u : List Bool) : Bool :=
  decide (∃ f : Fin (k + 2) → Fin (unpairBits (unpairBits u).1).1.length,
    kannanDisagreeTuple k u (fun r => List.replicate (f r).1 false) = true)

private lemma kannanDisagreeCheck_mem (C : PolyPredClass) (k : ℕ) :
    kannanDisagreeCheck k ∈ C.langs := by
  let d := k + 2
  have huX3 : (fun u => (unpairBits (unpairBits u).1).1) ∈ C.funs :=
    C.comp_fun C.fst_unpair_fun C.fst_unpair_fun
  refine nested_exists_mem C d (fun u => (unpairBits (unpairBits u).1).1)
    (kannanDisagreeTuple k) huX3 (fun gBase gIdxs hgBase hgIdxs => ?_)
  let gX : List Bool → List Bool := fun w => (unpairBits (unpairBits (gBase w)).1).1
  let gT : List Bool → List Bool := fun w => (unpairBits (unpairBits (gBase w)).1).2
  let gEnc : List Bool → List Bool := fun w => (unpairBits (gBase w)).2
  have hgX : gX ∈ C.funs := C.comp_fun C.fst_unpair_fun (C.comp_fun C.fst_unpair_fun hgBase)
  have hgT : gT ∈ C.funs := C.comp_fun C.snd_unpair_fun (C.comp_fun C.fst_unpair_fun hgBase)
  have hgEnc : gEnc ∈ C.funs := C.comp_fun C.snd_unpair_fun hgBase
  have hValid := validTuple_mem_langs C d hgX hgIdxs
  have hInp := vecOfTuple_mem_funs C d hgX hgIdxs
  have hCVal := C.comp_lang (C.cvp_mem kannanWidthPoly (kannanSizePoly k) kannanWidthPoly_pos)
    (C.pair_fun (C.pair_fun hgEnc hInp) hgX)
  have hTVal := readMultiDim_mem_langs C d hgX hgT hgIdxs
  exact C.and_mem hValid (C.not_mem (beq_mem C hCVal hTVal))

private lemma kannanDisagreeCheck_spec (k : ℕ) (x T encC : List Bool) :
    kannanDisagreeCheck k (pairBits (pairBits x T) encC) = true ↔
      ∃ f : Fin (k + 2) → Fin x.length,
        ValidTuple (k + 2) x.length f ∧
        (decodeCircuit (n := x.length + 1) (s := x.length ^ k + k) (by omega) encC).eval
          (appendFalse (vecOfTuple (k + 2) x.length f)) ≠
        (listToVec (x.length ^ (k + 2)) T) (tupleIndexFin (k + 2) x.length f) := by
  let d := k + 2
  simp only [kannanDisagreeCheck, kannanDisagreeTuple, unpairBits_pairBits, decide_eq_true_eq,
    Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, Fin.val_cast]
  rw [exists_fin_fun_congr
    (by simp : (unpairBits (unpairBits (pairBits (pairBits x T) encC)).1).1.length = x.length)
    (fun g => (∀ r : Fin d, d * ((List.replicate (g r) false).length + 1) ≤ x.length) ∧
      cvpEval kannanWidthPoly (kannanSizePoly k) kannanWidthPoly_pos
        (pairBits (pairBits encC (List.ofFn fun p : Fin x.length =>
          decide (∃ r : Fin d, p.1 = d * (List.replicate (g r) false).length + r.1))) x) ≠
      readMultiDim d x T (fun r => List.replicate (g r) false))]
  refine exists_congr fun f => ?_
  have hValidIff : (∀ r : Fin d, d * ((List.replicate (f r).1 false).length + 1) ≤ x.length) ↔
      ValidTuple d x.length f := by
    simp [ValidTuple]
  have hInpEq : (List.ofFn fun p : Fin x.length =>
      decide (∃ r : Fin d, p.1 = d * (List.replicate (f r).1 false).length + r.1)) =
      List.ofFn (vecOfTuple d x.length f) := by
    congr 1; funext p; simp [vecOfTuple]
  have hCvpEq :
      cvpEval kannanWidthPoly (kannanSizePoly k) kannanWidthPoly_pos
        (pairBits (pairBits encC (List.ofFn (vecOfTuple d x.length f))) x) =
      (decodeCircuit (n := x.length + 1) (s := x.length ^ k + k) (by omega) encC).eval
        (appendFalse (vecOfTuple d x.length f)) := by
    rw [cvpEval_kannan k encC (List.ofFn (vecOfTuple d x.length f)) x, appendFalse_eq_listToVec]
  have hReadEq : readMultiDim d x T (fun r => List.replicate (f r).1 false) =
      (listToVec (x.length ^ d) T) (tupleIndexFin d x.length f) := by
    rw [readMultiDim_eq d x T _ (fun r => by simp [(f r).2])]
    simp [listToVec, tupleIndexFin]
  rw [hValidIff, hInpEq, hCvpEq, hReadEq]

/-- Base predicate checking whether `x` is the 1-hot encoding of a valid tuple `f` with `T[f] = true`. -/
private noncomputable def kannanMatchTuple (k : ℕ) (z : List Bool)
    (idxs : Fin (k + 2) → List Bool) : Bool :=
  let d := k + 2
  let x := (unpairBits z).1
  let T := (unpairBits z).2
  let valid := decide (∀ r : Fin d, d * ((idxs r).length + 1) ≤ x.length)
  let inp := List.ofFn fun p : Fin x.length =>
    decide (∃ r : Fin d, p.1 = d * (idxs r).length + r.1)
  valid && decide (inp = x) && readMultiDim d x T idxs

private noncomputable def kannanMatchesX (k : ℕ) (z : List Bool) : Bool :=
  decide (∃ f : Fin (k + 2) → Fin (unpairBits z).1.length,
    kannanMatchTuple k z (fun r => List.replicate (f r).1 false) = true)

private lemma kannanMatchesX_mem (C : PolyPredClass) (k : ℕ) :
    kannanMatchesX k ∈ C.langs := by
  let d := k + 2
  refine nested_exists_mem C d (fun z => (unpairBits z).1)
    (kannanMatchTuple k) C.fst_unpair_fun (fun gBase gIdxs hgBase hgIdxs => ?_)
  let gX : List Bool → List Bool := fun w => (unpairBits (gBase w)).1
  let gT : List Bool → List Bool := fun w => (unpairBits (gBase w)).2
  have hgX : gX ∈ C.funs := C.comp_fun C.fst_unpair_fun hgBase
  have hgT : gT ∈ C.funs := C.comp_fun C.snd_unpair_fun hgBase
  have hValid := validTuple_mem_langs C d hgX hgIdxs
  have hInp := vecOfTuple_mem_funs C d hgX hgIdxs
  have hEqX := list_eq_of_len_mem_langs C hgX hInp hgX (fun _ => List.length_ofFn) (fun _ => rfl)
  have hTVal := readMultiDim_mem_langs C d hgX hgT hgIdxs
  exact C.and_mem (C.and_mem hValid hEqX) hTVal

private lemma kannanMatchesX_spec (k : ℕ) (x T : List Bool) :
    kannanMatchesX k (pairBits x T) = true ↔
      ∃ f : Fin (k + 2) → Fin x.length,
        ValidTuple (k + 2) x.length f ∧
        List.ofFn (vecOfTuple (k + 2) x.length f) = x ∧
        (listToVec (x.length ^ (k + 2)) T) (tupleIndexFin (k + 2) x.length f) = true := by
  let d := k + 2
  simp only [kannanMatchesX, kannanMatchTuple, unpairBits_pairBits, decide_eq_true_eq,
    Bool.and_eq_true, Fin.val_cast]
  rw [exists_fin_fun_congr
    (by simp : (unpairBits (pairBits x T)).1.length = x.length)
    (fun g => ((∀ r : Fin d, d * ((List.replicate (g r) false).length + 1) ≤ x.length) ∧
      (List.ofFn fun p : Fin x.length =>
        decide (∃ r : Fin d, p.1 = d * (List.replicate (g r) false).length + r.1)) = x) ∧
      readMultiDim d x T (fun r => List.replicate (g r) false) = true)]
  refine exists_congr fun f => ?_
  have hValidIff : (∀ r : Fin d, d * ((List.replicate (f r).1 false).length + 1) ≤ x.length) ↔
      ValidTuple d x.length f := by
    simp [ValidTuple]
  have hInpEq : (List.ofFn fun p : Fin x.length =>
      decide (∃ r : Fin d, p.1 = d * (List.replicate (f r).1 false).length + r.1)) =
      List.ofFn (vecOfTuple d x.length f) := by
    congr 1; funext p; simp [vecOfTuple]
  have hReadEq : readMultiDim d x T (fun r => List.replicate (f r).1 false) =
      (listToVec (x.length ^ d) T) (tupleIndexFin d x.length f) := by
    rw [readMultiDim_eq d x T _ (fun r => by simp [(f r).2])]
    simp [listToVec, tupleIndexFin]
  rw [hValidIff, hInpEq, hReadEq, and_assoc]

/-- Base `P`-time verifier `V` for the `Σ₃ᵖ` characterization of `kannanDiagLang k`. -/
private noncomputable def kannanVerifierV (k : ℕ) (q : List Bool) : Bool :=
  let ttPoly : Polynomial ℕ := Polynomial.X ^ (k + 2)
  let encPoly : Polynomial ℕ := kannanCircEncPoly k
  let qBase := (unpairBits q).1
  let qEnc' := (unpairBits q).2
  let qZ := (unpairBits qBase).1
  let qW := (unpairBits qBase).2
  let qX := (unpairBits qZ).1
  let qT := (unpairBits qZ).2
  let qEnc := (unpairBits qW).1
  let qT' := (unpairBits qW).2
  (!(decide (qEnc.length ≤ encPoly.eval qX.length)) ||
    kannanDisagreeCheck k (pairBits (pairBits qX qT) qEnc)) &&
  (!(decide (qT'.length = ttPoly.eval qX.length) &&
     decide (lexLtVec
       (listToVec (ttPoly.eval qX.length) qT')
       (listToVec (ttPoly.eval qX.length) qT))) ||
    complLang (kannanDisagreeCheck k) (pairBits (pairBits qX qT') qEnc'))

private lemma kannanVerifierV_mem (C : PolyPredClass) (k : ℕ) :
    kannanVerifierV k ∈ C.langs := by
  let ttPoly : Polynomial ℕ := Polynomial.X ^ (k + 2)
  let encPoly : Polynomial ℕ := kannanCircEncPoly k
  let qBase : List Bool → List Bool := fun q => (unpairBits q).1
  let qEnc' : List Bool → List Bool := fun q => (unpairBits q).2
  let qZ : List Bool → List Bool := fun q => (unpairBits (qBase q)).1
  let qW : List Bool → List Bool := fun q => (unpairBits (qBase q)).2
  let qX : List Bool → List Bool := fun q => (unpairBits (qZ q)).1
  let qT : List Bool → List Bool := fun q => (unpairBits (qZ q)).2
  let qEnc : List Bool → List Bool := fun q => (unpairBits (qW q)).1
  let qT' : List Bool → List Bool := fun q => (unpairBits (qW q)).2
  have hqBase : qBase ∈ C.funs := C.fst_unpair_fun
  have hqEnc' : qEnc' ∈ C.funs := C.snd_unpair_fun
  have hqZ : qZ ∈ C.funs := C.comp_fun C.fst_unpair_fun hqBase
  have hqW : qW ∈ C.funs := C.comp_fun C.snd_unpair_fun hqBase
  have hqX : qX ∈ C.funs := C.comp_fun C.fst_unpair_fun hqZ
  have hqT : qT ∈ C.funs := C.comp_fun C.snd_unpair_fun hqZ
  have hqEnc : qEnc ∈ C.funs := C.comp_fun C.fst_unpair_fun hqW
  have hqT' : qT' ∈ C.funs := C.comp_fun C.snd_unpair_fun hqW
  have hDis := kannanDisagreeCheck_mem C k
  have hCheck1 : (fun q =>
      !(decide ((qEnc q).length ≤ encPoly.eval (qX q).length)) ||
      kannanDisagreeCheck k (pairBits (pairBits (qX q) (qT q)) (qEnc q))) ∈ C.langs :=
    imp_mem C (C.len_le_poly_mem encPoly hqEnc hqX)
      (C.comp_lang hDis (C.pair_fun (C.pair_fun hqX hqT) hqEnc))
  have hT'Len : (fun q => decide ((qT' q).length = ttPoly.eval (qX q).length)) ∈ C.langs :=
    C.len_eq_poly_mem ttPoly hqT' hqX
  have hT'Lt : (fun q => decide (lexLtVec
      (listToVec (ttPoly.eval (qX q).length) (qT' q))
      (listToVec (ttPoly.eval (qX q).length) (qT q)))) ∈ C.langs :=
    lexLt_mem_langs C ttPoly hqX hqT' hqT
  have hAgree' : (fun q =>
      complLang (kannanDisagreeCheck k) (pairBits (pairBits (qX q) (qT' q)) (qEnc' q))) ∈ C.langs :=
    C.comp_lang (C.not_mem hDis) (C.pair_fun (C.pair_fun hqX hqT') hqEnc')
  have hCheck2 : (fun q =>
      !(decide ((qT' q).length = ttPoly.eval (qX q).length) &&
        decide (lexLtVec
          (listToVec (ttPoly.eval (qX q).length) (qT' q))
          (listToVec (ttPoly.eval (qX q).length) (qT q)))) ||
      complLang (kannanDisagreeCheck k) (pairBits (pairBits (qX q) (qT' q)) (qEnc' q))) ∈ C.langs :=
    imp_mem C (C.and_mem hT'Len hT'Lt) hAgree'
  exact C.and_mem hCheck1 hCheck2

private lemma kannanVerifierV_spec (k : ℕ) (x T w encC' : List Bool) :
    kannanVerifierV k (pairBits (pairBits (pairBits x T) w) encC') = true ↔
      ((unpairBits w).1.length ≤ (kannanCircEncPoly k).eval x.length →
        kannanDisagreeCheck k (pairBits (pairBits x T) (unpairBits w).1) = true) ∧
      (((unpairBits w).2.length = x.length ^ (k + 2) ∧
        lexLtVec (listToVec (x.length ^ (k + 2)) (unpairBits w).2)
          (listToVec (x.length ^ (k + 2)) T)) →
        kannanDisagreeCheck k (pairBits (pairBits x (unpairBits w).2) encC') = false) := by
  have hTT : (Polynomial.X ^ (k + 2) : Polynomial ℕ).eval x.length = x.length ^ (k + 2) := by simp
  dsimp only [kannanVerifierV]
  rw [unpairBits_pairBits]; dsimp only
  rw [unpairBits_pairBits]; dsimp only
  rw [unpairBits_pairBits]; dsimp only
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, complLang_apply]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun hLen => ?_, fun ⟨hL, hLt⟩ => ?_⟩
    · rcases h1 with hNot | hDis
      · exact False.elim (hNot hLen)
      · exact hDis
    · rcases h2 with (hNotL | hNotLt) | hDisFalse
      · exact False.elim (hNotL (by rw [hTT]; exact hL))
      · exact False.elim (hNotLt ((lexLtVec_listToVec_congr hTT _ _).mpr hLt))
      · exact hDisFalse
  · rintro ⟨h1, h2⟩
    constructor
    · by_cases hLen : (unpairBits w).1.length ≤ (kannanCircEncPoly k).eval x.length
      · exact Or.inr (h1 hLen)
      · exact Or.inl hLen
    · by_cases hL : (unpairBits w).2.length = x.length ^ (k + 2)
      · by_cases hLt : lexLtVec (listToVec (x.length ^ (k + 2)) (unpairBits w).2)
            (listToVec (x.length ^ (k + 2)) T)
        · exact Or.inr (h2 ⟨hL, hLt⟩)
        · exact Or.inl (Or.inr fun h => hLt ((lexLtVec_listToVec_congr hTT _ _).mp h))
      · exact Or.inl (Or.inl (by rw [hTT]; exact hL))

/-- **Core Complexity-Class Inclusion (`kannanDiagLang k ∈ SigmaP C 3`)**:
For **every** `C : PolyPredClass` and every `k : ℕ`, Kannan's diagonal language `kannanDiagLang k`
belongs to `SigmaP C 3` (and hence to `PH C`). -/
theorem kannanDiagLang_mem_sigmaP3 (C : PolyPredClass) (k : ℕ) :
    kannanDiagLang k ∈ SigmaP C 3 := by
  classical
  let d : ℕ := k + 2
  let ttPoly : Polynomial ℕ := Polynomial.X ^ d
  let encPoly : Polynomial ℕ := kannanCircEncPoly k
  let S₁ : List Bool → Bool := fun u =>
    decide (∃ encC' : List Bool, encC'.length ≤ encPoly.eval u.length ∧
      kannanVerifierV k (pairBits u encC') = true)
  have hS₁ : S₁ ∈ SigmaP C 1 := by
    refine ⟨encPoly, kannanVerifierV k, kannanVerifierV_mem C k, fun u => ?_⟩
    simp [S₁]
  let wPoly : Polynomial ℕ := Polynomial.C 2 * encPoly + Polynomial.C 2 + ttPoly
  let P₂ : List Bool → Bool := fun z =>
    decide (∀ w : List Bool, w.length ≤ wPoly.eval z.length → S₁ (pairBits z w) = true)
  have hP₂ : P₂ ∈ PiP C 2 := by
    refine ⟨wPoly, S₁, hS₁, fun z => ?_⟩
    simp [P₂]
  have hTLen : (fun z => decide ((unpairBits z).2.length = ttPoly.eval (unpairBits z).1.length)) ∈
      C.langs := C.len_eq_poly_mem ttPoly C.snd_unpair_fun C.fst_unpair_fun
  let R : List Bool → Bool := fun z =>
    decide ((unpairBits z).2.length = ttPoly.eval (unpairBits z).1.length) &&
    (kannanMatchesX k z && P₂ z)
  have hR : R ∈ PiP C 2 :=
    phLevel_and_mem C false 2 hTLen (phLevel_and_mem C false 2 (kannanMatchesX_mem C k) hP₂)
  refine ⟨ttPoly, R, hR, fun x => ?_⟩
  simp only [kannanDiagLang, R, P₂, S₁, unpairBits_pairBits, decide_eq_true_eq, Bool.and_eq_true]
  have hTTVal : ttPoly.eval x.length = x.length ^ d := by simp [ttPoly]
  rw [hTTVal]
  constructor
  · rintro ⟨T, hTHard, hTMin, f, hfValid, hfEq, hTTrue⟩
    refine ⟨List.ofFn T, by simp [d], by simp [d], ?_, ?_⟩
    · rw [kannanMatchesX_spec]
      refine ⟨f, hfValid, hfEq, ?_⟩
      simpa [listToVec_ofFn] using hTTrue
    · intro w _
      let encC := (unpairBits w).1
      let T' := (unpairBits w).2
      have hDisagree1 : encC.length ≤ encPoly.eval x.length →
          kannanDisagreeCheck k (pairBits (pairBits x (List.ofFn T)) encC) = true := by
        intro _
        rw [kannanDisagreeCheck_spec]
        simpa [listToVec_ofFn] using
          hTHard (decodeCircuit (n := x.length + 1) (s := x.length ^ k + k) (by omega) encC)
      by_cases hCond : T'.length = x.length ^ d ∧ lexLtVec (listToVec (x.length ^ d) T') T
      · have hNotHard : ¬ IsHardTT k x.length (listToVec (x.length ^ d) T') :=
          hTMin (listToVec (x.length ^ d) T') hCond.2
        unfold IsHardTT at hNotHard
        push Not at hNotHard
        obtain ⟨c', hc'⟩ := hNotHard
        refine ⟨encodeCircuit c', ?_, ?_⟩
        · rw [encodeCircuit_length, ← kannanCircEncPoly_eval]
          have hxLe1 : x.length ≤ (pairBits x (List.ofFn T)).length := by
            rw [pairBits_length x (List.ofFn T)]; omega
          have hxLe2 : (pairBits x (List.ofFn T)).length ≤
              (pairBits (pairBits x (List.ofFn T)) w).length := by
            rw [pairBits_length (pairBits x (List.ofFn T)) w]; omega
          exact poly_eval_mono encPoly (le_trans hxLe1 hxLe2)
        · rw [kannanVerifierV_spec]
          refine ⟨hDisagree1, fun _ => ?_⟩
          rw [Bool.eq_false_iff]
          intro hDis
          rw [kannanDisagreeCheck_spec, decodeCircuit_encodeCircuit (by omega) c'] at hDis
          obtain ⟨f', hf'Valid, hf'Ne⟩ := hDis
          exact hf'Ne (hc' f' hf'Valid)
      · refine ⟨[], by simp, ?_⟩
        rw [kannanVerifierV_spec]
        refine ⟨hDisagree1, fun ⟨hL, hLt⟩ => ?_⟩
        exfalso
        rw [listToVec_ofFn] at hLt
        exact hCond ⟨hL, hLt⟩
  · rintro ⟨T, _, hTLenEq, hMatch, hAllW⟩
    let TVec : Fin (x.length ^ d) → Bool := listToVec (x.length ^ d) T
    have hxLeZ : x.length ≤ (pairBits x T).length := by
      rw [pairBits_length]; omega
    have hHard : IsHardTT k x.length TVec := by
      intro c
      let w := pairBits (encodeCircuit c) []
      have hwLen : w.length ≤ wPoly.eval (pairBits x T).length := by
        have hEncLen : (encodeCircuit c).length = encPoly.eval x.length := by
          rw [encodeCircuit_length, kannanCircEncPoly_eval]
        have hMono := poly_eval_mono encPoly hxLeZ
        have hW : w.length = 2 * (encodeCircuit c).length + 2 := by
          simp [w, pairBits_length]
        have hPoly : wPoly.eval (pairBits x T).length =
            2 * encPoly.eval (pairBits x T).length + 2 + ttPoly.eval (pairBits x T).length := by
          simp [wPoly]
        omega
      obtain ⟨encC', _, hVTrue⟩ := hAllW w hwLen
      rw [kannanVerifierV_spec] at hVTrue
      have hDis := hVTrue.1 (by
        simp only [w, unpairBits_pairBits, encodeCircuit_length, kannanCircEncPoly_eval]
        exact le_rfl)
      simp only [w, unpairBits_pairBits] at hDis
      rw [kannanDisagreeCheck_spec, decodeCircuit_encodeCircuit (by omega) c] at hDis
      exact hDis
    have hMin : ∀ T' : Fin (x.length ^ d) → Bool, lexLtVec T' TVec → ¬ IsHardTT k x.length T' := by
      intro T' hLt hT'Hard
      let w := pairBits [] (List.ofFn T')
      have hwLen : w.length ≤ wPoly.eval (pairBits x T).length := by
        have hMono := poly_eval_mono ttPoly hxLeZ
        rw [hTTVal] at hMono
        have hW : w.length = 2 + x.length ^ d := by
          simp [w, pairBits_length]
        have hPoly : wPoly.eval (pairBits x T).length =
            2 * encPoly.eval (pairBits x T).length + 2 + ttPoly.eval (pairBits x T).length := by
          simp [wPoly]
        omega
      obtain ⟨encC', _, hVTrue⟩ := hAllW w hwLen
      rw [kannanVerifierV_spec] at hVTrue
      have hNotDis := hVTrue.2 ⟨by simp [w, d], by simpa [w, listToVec_ofFn] using hLt⟩
      simp only [w, unpairBits_pairBits] at hNotDis
      have hC := hT'Hard (decodeCircuit (n := x.length + 1) (s := x.length ^ k + k) (by omega) encC')
      have hDis : kannanDisagreeCheck k (pairBits (pairBits x (List.ofFn T')) encC') = true := by
        rw [kannanDisagreeCheck_spec]
        simpa [listToVec_ofFn] using hC
      rw [hDis] at hNotDis
      exact Bool.noConfusion hNotDis
    rw [kannanMatchesX_spec] at hMatch
    exact ⟨TVec, hHard, hMin, hMatch⟩

/-- Corollary: `kannanDiagLang k` lies in `SigmaP C 4` and in `PH C`. -/
theorem kannanDiagLang_mem_sigmaP4 (C : PolyPredClass) (k : ℕ) :
    kannanDiagLang k ∈ SigmaP C 4 :=
  sigmaP_subset_sigmaP_succ C 3 (kannanDiagLang_mem_sigmaP3 C k)

theorem kannanDiagLang_mem_ph (C : PolyPredClass) (k : ℕ) :
    kannanDiagLang k ∈ PH C :=
  sigmaP_subset_ph C 3 (kannanDiagLang_mem_sigmaP3 C k)

/-- **Kannan's Theorem (1982) — Unconditional `Σ₂ᵖ` Fixed-Polynomial Lower Bound**:
For EVERY `PolyPredClass` `C` and EVERY `k : ℕ`, there exists a language `L ∈ SigmaP C 2`
such that `L ∉ InSizePolyPow k` (i.e., `L ∉ SIZE(n^k + k)`).

Proof via Karp–Lipton case split:
- **Case 1**: `¬ (SigmaP C 1 ⊆ HasPolyCircuits)` (`NP ⊈ P/poly`) — then some `L ∈ NP = Σ₁ᵖ ⊆ Σ₂ᵖ`
  lacks polynomial-size circuits altogether, hence `L ∉ SIZE(n^k + k)`.
- **Case 2**: `SigmaP C 1 ⊆ HasPolyCircuits` (`NP ⊆ P/poly`) — by Karp–Lipton
  (`karp_lipton_ph_collapse`), `PH C = SigmaP C 2`, so `kannanDiagLang k ∈ Σ₃ᵖ ⊆ PH = Σ₂ᵖ`
  while `kannanDiagLang k ∉ SIZE(n^k + k)`. -/
theorem kannan_sigma2_not_in_size_nk (C : PolyPredClass) (k : ℕ) :
    ∃ L ∈ SigmaP C 2, L ∉ InSizePolyPow k := by
  by_cases hNP : SigmaP C 1 ⊆ HasPolyCircuits
  · have hCollapse : PH C = SigmaP C 2 := (karp_lipton_ph_collapse C hNP).2
    refine ⟨kannanDiagLang k, ?_, kannanDiagLang_not_in_sizePolyPow k⟩
    rw [← hCollapse]
    exact kannanDiagLang_mem_ph C k
  · have hEx : ∃ L ∈ SigmaP C 1, ¬ HasPolyCircuits L := by
      by_contra hAll
      push Not at hAll
      exact hNP fun L hL => hAll L hL
    obtain ⟨L, hL_NP, hL_notPPoly⟩ := hEx
    refine ⟨L, sigmaP_subset_sigmaP_succ C 1 hL_NP, fun hIn => ?_⟩
    exact hL_notPPoly (inSizePolyPow_subset_hasPolyCircuits k hIn)

/-- **Kannan's Theorem (1982) — Classic SAT Case-Split Formulation**:
Given `SATLang ∈ SigmaP C 1` and `IsCircuitNPComplete C SATLang`, for EVERY `k : ℕ` either
`SATLang` itself or `kannanDiagLang k` witnesses a language in `SigmaP C 2` outside
`InSizePolyPow k`, via `karp_lipton_of_sat_in_ppoly`. -/
theorem kannan_theorem (C : PolyPredClass)
    (hSAT_NP : SATLang ∈ SigmaP C 1)
    (hSAT_Comp : IsCircuitNPComplete C SATLang) (k : ℕ) :
    ∃ L ∈ SigmaP C 2, L ∉ InSizePolyPow k := by
  by_cases hSAT : HasPolyCircuits SATLang
  · have hCollapse : PH C = SigmaP C 2 := (karp_lipton_of_sat_in_ppoly C hSAT_Comp hSAT).2
    refine ⟨kannanDiagLang k, ?_, kannanDiagLang_not_in_sizePolyPow k⟩
    rw [← hCollapse]
    exact kannanDiagLang_mem_ph C k
  · refine ⟨SATLang, sigmaP_subset_sigmaP_succ C 1 hSAT_NP, fun hIn => ?_⟩
    exact hSAT (inSizePolyPow_subset_hasPolyCircuits k hIn)

/-- Corollary: `Σ₂ᵖ ⊈ SIZE(n^k + k)` unconditionally for every `k : ℕ`. -/
theorem sigma2_not_subset_size_nk (C : PolyPredClass) (k : ℕ) :
    ¬ (SigmaP C 2 ⊆ InSizePolyPow k) := by
  intro hSub
  obtain ⟨L, hL2, hLNot⟩ := kannan_sigma2_not_in_size_nk C k
  exact hLNot (hSub hL2)

/-- Corollary: `PH ⊈ SIZE(n^k + k)` unconditionally for every `k : ℕ`. -/
theorem ph_not_subset_size_nk (C : PolyPredClass) (k : ℕ) :
    ¬ (PH C ⊆ InSizePolyPow k) := by
  intro hSub
  exact kannanDiagLang_not_in_sizePolyPow k (hSub (kannanDiagLang_mem_ph C k))

/-- **Kannan's Theorem for Arbitrary Fixed Polynomials**:
For EVERY polynomial `p : Polynomial ℕ`, there exists `L ∈ SigmaP C 2` not computable by circuits
of size `p.eval n`, so `¬ (SigmaP C 2 ⊆ { L | InCircuitSize (fun n => p.eval n) L })`. -/
theorem kannan_sigma2_superpoly_fixed (C : PolyPredClass) (p : Polynomial ℕ) :
    ∃ L ∈ SigmaP C 2, ¬ InCircuitSize (fun n => p.eval n) L := by
  obtain ⟨k, hk⟩ := exists_pow_add_ge_poly p
  obtain ⟨L, hL2, hLNot⟩ := kannan_sigma2_not_in_size_nk C k
  refine ⟨L, hL2, fun hIn => ?_⟩
  exact hLNot (inCircuitSize_mono hk hIn)

end PartA_Sigma3AndKannan

/-!
================================================================================
## Part B: Closing Woeginger's Asymmetric LP Loophole
(Fiorini–Massar–Pokutta–Tiwary–de Wolf 2012, Kaibel–Weltge 2015, Rothvoß 2012)
================================================================================
-/

section PartB_FaceAndAffine

open Matrix

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Section B.1: Face Monotonicity & Affine Equivalence for Asymmetric Extended Formulations -/

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Selecting a subset/reindexing `f` of vertices and `g` of facet inequalities restricts the
slack matrix to the corresponding submatrix. -/
theorem slackMatrix_submatrix_face {d : ℕ} {ι κ ι' κ' : Type*}
    (A : Matrix κ (Fin d) K) (b : κ → K) (v : ι → Fin d → K)
    (f : ι' → ι) (g : κ' → κ) :
    slackMatrix (A.submatrix g id) (b ∘ g) (v ∘ f) = (slackMatrix A b v).submatrix f g := by
  ext i j
  simp [slackMatrix_apply, Function.comp_apply, Matrix.submatrix_apply]

/-- Every extended formulation of size `r` for a polytope `(A, b, v)` induces an extended
formulation of size `r` for any face/sub-description `(A.submatrix g id, b ∘ g, v ∘ f)`. -/
theorem hasExtendedFormulation_face {d r : ℕ} {ι κ ι' κ' : Type*} [Fintype κ']
    {A : Matrix κ (Fin d) K} {b : κ → K} {v : ι → Fin d → K}
    (f : ι' → ι) (g : κ' → κ) (hef : HasExtendedFormulation A b v r) :
    HasExtendedFormulation (A.submatrix g id) (b ∘ g) (v ∘ f) r := by
  apply yannakakis_converse
  rw [slackMatrix_submatrix_face]
  exact hasNonnegFact_submatrix (yannakakis_forward hef) f g

/-- **Polytope Face Monotonicity (`extensionComplexity_face_le`)**:
For arbitrary (completely asymmetric!) extended formulations, passing to a face or sub-description
`(A.submatrix g id, b ∘ g, v ∘ f)` cannot increase extension complexity. -/
theorem extensionComplexity_face_le {d : ℕ} {ι κ ι' κ' : Type*} [Fintype κ] [Fintype κ']
    {A : Matrix κ (Fin d) K} {b : κ → K} {v : ι → Fin d → K}
    (hv : ∀ i j, (A *ᵥ v i) j ≤ b j) (f : ι' → ι) (g : κ' → κ) :
    extensionComplexity (A.submatrix g id) (b ∘ g) (v ∘ f) ≤ extensionComplexity A b v := by
  rw [extensionComplexity_eq_nonnegRank, extensionComplexity_eq_nonnegRank,
    slackMatrix_submatrix_face]
  exact nonnegRank_submatrix_le f g
    ⟨Fintype.card κ, hasNonnegFact_card_cols (isNonneg_slackMatrix hv)⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Slack Matrix Identity for Affine Images of Faces**:
If `v' i' = M *ᵥ v (f i') + t` and facet inequalities pull back via `Mᵀ *ᵥ A' j' = A (g j')` and
`b' j' - dotProduct (A' j') t = b (g j')`, then `slackMatrix A' b' v'` is identically the
`(f, g)`-submatrix of `slackMatrix A b v`. -/
theorem slackMatrix_affine_face_eq {d d' : ℕ} {ι κ ι' κ' : Type*}
    {A : Matrix κ (Fin d) K} {b : κ → K} {v : ι → Fin d → K}
    {A' : Matrix κ' (Fin d') K} {b' : κ' → K} {v' : ι' → Fin d' → K}
    (M : Matrix (Fin d') (Fin d) K) (t : Fin d' → K)
    (f : ι' → ι) (g : κ' → κ)
    (hv' : ∀ i', M *ᵥ v (f i') + t = v' i')
    (hA' : ∀ j', Mᵀ *ᵥ A' j' = A (g j'))
    (hb' : ∀ j', b' j' - dotProduct (A' j') t = b (g j')) :
    slackMatrix A' b' v' = (slackMatrix A b v).submatrix f g := by
  ext i' j'
  simp only [slackMatrix, Matrix.of_apply, Matrix.submatrix_apply]
  rw [← hv' i', Matrix.mulVec_add]
  have h1 : (A' *ᵥ (M *ᵥ v (f i')) + A' *ᵥ t) j' =
      dotProduct (A' j') (M *ᵥ v (f i')) + dotProduct (A' j') t := rfl
  rw [h1, dotProduct_mulVec, ← mulVec_transpose, hA' j']
  have h2 : (A *ᵥ v (f i')) (g j') = dotProduct (A (g j')) (v (f i')) := rfl
  rw [h2, ← hb' j']
  ring

/-- **Linear-Projection / Affine-Face Monotonicity (`extensionComplexity_affine_face_le`)**:
If a polytope `(A', b', v')` is an affine image of a face of `(A, b, v)`, then every asymmetric
extended formulation of `(A, b, v)` yields one of at most the same size for `(A', b', v')`, hence
`extensionComplexity A' b' v' ≤ extensionComplexity A b v`. -/
theorem extensionComplexity_affine_face_le {d d' : ℕ} {ι κ ι' κ' : Type*}
    [Fintype κ] [Fintype κ']
    {A : Matrix κ (Fin d) K} {b : κ → K} {v : ι → Fin d → K}
    {A' : Matrix κ' (Fin d') K} {b' : κ' → K} {v' : ι' → Fin d' → K}
    (hv : ∀ i j, (A *ᵥ v i) j ≤ b j)
    (M : Matrix (Fin d') (Fin d) K) (t : Fin d' → K)
    (f : ι' → ι) (g : κ' → κ)
    (hv' : ∀ i', M *ᵥ v (f i') + t = v' i')
    (hA' : ∀ j', Mᵀ *ᵥ A' j' = A (g j'))
    (hb' : ∀ j', b' j' - dotProduct (A' j') t = b (g j')) :
    extensionComplexity A' b' v' ≤ extensionComplexity A b v := by
  rw [extensionComplexity_eq_nonnegRank, extensionComplexity_eq_nonnegRank,
    slackMatrix_affine_face_eq M t f g hv' hA' hb']
  exact nonnegRank_submatrix_le f g
    ⟨Fintype.card κ, hasNonnegFact_card_cols (isNonneg_slackMatrix hv)⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Slack Matrix Invariance Under Invertible Affine Transformations**:
Transforming vertices by `x ↦ L *ᵥ x + t` (with `L * L_inv = 1`, `L_inv * L = 1`) and facets by
`(A, b) ↦ (A * L_inv, b + (A * L_inv) *ᵥ t)` leaves the slack matrix identically unchanged. -/
theorem slackMatrix_affine_image_eq {d : ℕ} {ι κ : Type*}
    (A : Matrix κ (Fin d) K) (b : κ → K) (v : ι → Fin d → K)
    (L L_inv : Matrix (Fin d) (Fin d) K) (hLinv : L_inv * L = 1) (t : Fin d → K) :
    slackMatrix (A * L_inv) (fun j => b j + ((A * L_inv) *ᵥ t) j) (fun i => L *ᵥ v i + t) =
      slackMatrix A b v := by
  ext i j
  simp only [slackMatrix, Matrix.of_apply]
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc, hLinv, Matrix.mul_one]
  simp only [Pi.add_apply]
  ring

/-- **Affine Equivalence Preserves Extended Formulations (`hasExtendedFormulation_affine_equiv`)**:
Invertible affine bijections preserve existence of size-`r` extended formulations identically. -/
theorem hasExtendedFormulation_affine_equiv {d r : ℕ} {ι κ : Type*} [Fintype κ]
    (A : Matrix κ (Fin d) K) (b : κ → K) (v : ι → Fin d → K)
    (L L_inv : Matrix (Fin d) (Fin d) K) (hLinv : L_inv * L = 1) (t : Fin d → K) :
    HasExtendedFormulation (A * L_inv) (fun j => b j + ((A * L_inv) *ᵥ t) j)
      (fun i => L *ᵥ v i + t) r ↔ HasExtendedFormulation A b v r := by
  rw [yannakakis_factorization_iff, yannakakis_factorization_iff,
    slackMatrix_affine_image_eq A b v L L_inv hLinv t]

/-- **Affine Equivalence Invariance (`extensionComplexity_affine_equiv`)**:
Invertible affine bijections preserve `extensionComplexity` identically. -/
theorem extensionComplexity_affine_equiv {d : ℕ} {ι κ : Type*} [Fintype κ]
    (A : Matrix κ (Fin d) K) (b : κ → K) (v : ι → Fin d → K)
    (L L_inv : Matrix (Fin d) (Fin d) K) (hLinv : L_inv * L = 1) (t : Fin d → K) :
    extensionComplexity (A * L_inv) (fun j => b j + ((A * L_inv) *ᵥ t) j)
      (fun i => L *ᵥ v i + t) = extensionComplexity A b v := by
  rw [extensionComplexity_eq_nonnegRank, extensionComplexity_eq_nonnegRank,
    slackMatrix_affine_image_eq A b v L L_inv hLinv t]

end PartB_FaceAndAffine

/-! ### Section B.2: Deza–Laurent Covariance Bijection `COR(n) ≃ CUT(n + 1)` & Kaibel–Weltge Exponential Bound -/

section PartB_CorCutAndKaibelWeltge

open Matrix

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Cut side indicator on `Fin (n + 1)` with vertex `0` normalized to `false` (`0 ∉ S`) and
`i.succ ∈ S ↔ x i = true`. -/
def cutIndicator (n : ℕ) (x : Fin n → Bool) (u : Fin (n + 1)) : Bool :=
  Fin.cases false x u

/-- The `2 ^ n` vertices of the **Cut Polytope `CUT(n + 1)`** on the complete graph `K_{n+1}`:
entry `(u, v)` is `1` iff the cut `S_x` separates `u` from `v`, and `0` otherwise. -/
def cutVertex (K : Type*) [Zero K] [One K] (n : ℕ) (x : Fin n → Bool) :
    Fin ((n + 1) * (n + 1)) → K :=
  fun t =>
    let p := finProdFinEquiv.symm t
    if cutIndicator n x p.1 != cutIndicator n x p.2 then 1 else 0

/-- Forward **Deza–Laurent covariance map** `COR(n) → CUT(n + 1)`:
`Y_{0, 0} = 0`, `Y_{0, i.succ} = Y_{i.succ, 0} = X_{i, i}`,
`Y_{i.succ, j.succ} = X_{i, i} + X_{j, j} - 2 X_{i, j}`. -/
def covMap (K : Type*) [Ring K] (n : ℕ) (X : Fin (n * n) → K) :
    Fin ((n + 1) * (n + 1)) → K :=
  fun t =>
    let p := finProdFinEquiv.symm t
    Fin.cases
      (Fin.cases 0 (fun j => X (finProdFinEquiv (j, j))) p.2)
      (fun i => Fin.cases (X (finProdFinEquiv (i, i)))
        (fun j => X (finProdFinEquiv (i, i)) + X (finProdFinEquiv (j, j)) -
          2 * X (finProdFinEquiv (i, j))) p.2)
      p.1

/-- Inverse **Deza–Laurent covariance map** `CUT(n + 1) → COR(n)`:
`X_{i, j} = (Y_{0, i.succ} + Y_{0, j.succ} - Y_{i.succ, j.succ}) / 2`. -/
def covInv (K : Type*) [Field K] (n : ℕ) (Y : Fin ((n + 1) * (n + 1)) → K) :
    Fin (n * n) → K :=
  fun t =>
    let p := finProdFinEquiv.symm t
    (Y (finProdFinEquiv (0, p.1.succ)) + Y (finProdFinEquiv (0, p.2.succ)) -
      Y (finProdFinEquiv (p.1.succ, p.2.succ))) / 2

/-- Explicit linear matrix `covInvMat K n` representing `covInv K n`. -/
def covInvMat (K : Type*) [Field K] (n : ℕ) :
    Matrix (Fin (n * n)) (Fin ((n + 1) * (n + 1))) K :=
  Matrix.of fun t_cor t_cut =>
    let p := finProdFinEquiv.symm t_cor
    (if t_cut = finProdFinEquiv (0, p.1.succ) then (1 / 2 : K) else 0) +
    (if t_cut = finProdFinEquiv (0, p.2.succ) then (1 / 2 : K) else 0) -
    (if t_cut = finProdFinEquiv (p.1.succ, p.2.succ) then (1 / 2 : K) else 0)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem covInvMat_mulVec (n : ℕ) (Y : Fin ((n + 1) * (n + 1)) → K) :
    covInvMat K n *ᵥ Y = covInv K n Y := by
  ext t_cor
  simp only [Matrix.mulVec, dotProduct, covInvMat, covInv, Matrix.of_apply]
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `covMap` maps every vertex `corrVertex K n x` of `COR(n)` to the corresponding cut vertex
`cutVertex K n x` of `CUT(n + 1)`. -/
theorem covMap_corrVertex (n : ℕ) (x : Fin n → Bool) :
    covMap K n (corrVertex K n x) = cutVertex K n x := by
  funext t
  simp only [covMap, cutVertex, cutIndicator]
  rcases hP : finProdFinEquiv.symm t with ⟨u, v⟩
  refine Fin.cases ?_ (fun i => ?_) u <;> refine Fin.cases ?_ (fun j => ?_) v
  · simp
  · simp only [Fin.cases_zero, Fin.cases_succ, corrVertex, Equiv.symm_apply_apply]
    rcases Bool.eq_false_or_eq_true (x j) with hj | hj <;> simp [hj]
  · simp only [Fin.cases_zero, Fin.cases_succ, corrVertex, Equiv.symm_apply_apply]
    rcases Bool.eq_false_or_eq_true (x i) with hi | hi <;> simp [hi]
  · simp only [Fin.cases_succ, corrVertex, Equiv.symm_apply_apply]
    rcases Bool.eq_false_or_eq_true (x i) with hi | hi <;>
      rcases Bool.eq_false_or_eq_true (x j) with hj | hj
    · simp [hi, hj]; norm_num
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]

/-- `covInv` is a left inverse to `covMap` on the **entire** ambient space `K^{n²}`. -/
theorem covInv_covMap (n : ℕ) (X : Fin (n * n) → K) :
    covInv K n (covMap K n X) = X := by
  funext t
  simp only [covInv, covMap, Equiv.symm_apply_apply, Fin.cases_zero, Fin.cases_succ]
  have hTwo : (2 : K) ≠ 0 := by norm_num
  have hEq :
      (X (finProdFinEquiv ((finProdFinEquiv.symm t).1, (finProdFinEquiv.symm t).1)) +
        X (finProdFinEquiv ((finProdFinEquiv.symm t).2, (finProdFinEquiv.symm t).2)) -
        (X (finProdFinEquiv ((finProdFinEquiv.symm t).1, (finProdFinEquiv.symm t).1)) +
         X (finProdFinEquiv ((finProdFinEquiv.symm t).2, (finProdFinEquiv.symm t).2)) -
         2 * X (finProdFinEquiv ((finProdFinEquiv.symm t).1, (finProdFinEquiv.symm t).2)))) / 2 =
      X (finProdFinEquiv ((finProdFinEquiv.symm t).1, (finProdFinEquiv.symm t).2)) := by
    field_simp [hTwo]
    ring
  rw [hEq, Prod.mk.eta, Equiv.apply_symm_apply]

/-- `covInv` maps every vertex `cutVertex K n x` of `CUT(n + 1)` back to `corrVertex K n x`. -/
theorem covInv_cutVertex (n : ℕ) (x : Fin n → Bool) :
    covInv K n (cutVertex K n x) = corrVertex K n x := by
  rw [← covMap_corrVertex (K := K) n x, covInv_covMap]

/-- The affine/linear cut subspace of `K^{(n+1)²}`: zero diagonal and symmetric star edges. -/
def InCutSubspace (K : Type*) [Zero K] (n : ℕ) (Y : Fin ((n + 1) * (n + 1)) → K) : Prop :=
  Y (finProdFinEquiv (0, 0)) = 0 ∧
  (∀ i : Fin n, Y (finProdFinEquiv (i.succ, 0)) = Y (finProdFinEquiv (0, i.succ))) ∧
  (∀ i : Fin n, Y (finProdFinEquiv (i.succ, i.succ)) = 0)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem cutVertex_inCutSubspace (n : ℕ) (x : Fin n → Bool) :
    InCutSubspace K n (cutVertex K n x) := by
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · simp [cutVertex, cutIndicator]
  · simp only [cutVertex, cutIndicator, Equiv.symm_apply_apply, Fin.cases_zero, Fin.cases_succ]
    cases x i <;> simp
  · simp [cutVertex, cutIndicator]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem covMap_inCutSubspace (n : ℕ) (X : Fin (n * n) → K) :
    InCutSubspace K n (covMap K n X) := by
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · simp [covMap]
  · simp [covMap]
  · simp only [covMap, Equiv.symm_apply_apply, Fin.cases_succ]
    ring

/-- On the cut subspace, `covMap` is a right inverse to `covInv`. -/
theorem covMap_covInv_of_inCutSubspace (n : ℕ) {Y : Fin ((n + 1) * (n + 1)) → K}
    (hY : InCutSubspace K n Y) : covMap K n (covInv K n Y) = Y := by
  rcases hY with ⟨h00, hSym, hDiag⟩
  have hTwo : (2 : K) ≠ 0 := by norm_num
  funext t
  conv_rhs => rw [← finProdFinEquiv.apply_symm_apply t]
  simp only [covMap, covInv]
  rcases hP : finProdFinEquiv.symm t with ⟨u, v⟩
  refine Fin.cases ?_ (fun i => ?_) u <;> refine Fin.cases ?_ (fun j => ?_) v
  · simp [h00]
  · simp only [Fin.cases_zero, Fin.cases_succ, Equiv.symm_apply_apply, hDiag j, sub_zero]
    field_simp [hTwo]
    ring
  · simp only [Fin.cases_zero, Fin.cases_succ, Equiv.symm_apply_apply, hDiag i, sub_zero, hSym i]
    field_simp [hTwo]
    ring
  · simp only [Fin.cases_succ, Equiv.symm_apply_apply, hDiag i, hDiag j, sub_zero]
    field_simp [hTwo]
    ring

/-- **Deza–Laurent Covariance Bijection (`cor_cut_covariance_bijection`)**:
Exact bijection between `K^{n²}` (ambient space of `COR(n)`) and the cut subspace
`{Y // InCutSubspace K n Y}` (ambient space of `CUT(n + 1)`), mapping `corrVertex K n x`
bijectively onto `cutVertex K n x` for every `x : Fin n → Bool`. -/
def cor_cut_covariance_bijection (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n : ℕ) : (Fin (n * n) → K) ≃ { Y : Fin ((n + 1) * (n + 1)) → K // InCutSubspace K n Y } where
  toFun X := ⟨covMap K n X, covMap_inCutSubspace n X⟩
  invFun Y := covInv K n Y.1
  left_inv X := covInv_covMap n X
  right_inv Y := Subtype.ext (covMap_covInv_of_inCutSubspace n Y.2)

theorem cor_cut_covariance_bijection_vertex (n : ℕ) (x : Fin n → Bool) :
    (cor_cut_covariance_bijection K n (corrVertex K n x)).1 = cutVertex K n x :=
  covMap_corrVertex n x

/-- Valid facet normal matrix for `CUT(n + 1)` obtained by pulling back `corrFacetA K n` along
the Deza–Laurent covariance inverse `covInvMat K n`. -/
def cutFacetA (K : Type*) [Field K] (n : ℕ) :
    Matrix (Fin n → Bool) (Fin ((n + 1) * (n + 1))) K :=
  corrFacetA K n * covInvMat K n

/-- Right-hand side vector `b_y = 1` for the `CUT(n + 1)` inequalities. -/
def cutFacetB (K : Type*) [One K] (n : ℕ) : (Fin n → Bool) → K :=
  corrFacetB K n

/-- **Exact Slack Matrix Identity (`cut_slack_eq_cor_slack`)**:
The slack matrix of `CUT(n + 1)` under `(cutFacetA, cutFacetB, cutVertex)` is **identically**
`corrSlackMatrix K n` (the slack matrix of `COR(n)`). -/
theorem cut_slack_eq_cor_slack (n : ℕ) :
    slackMatrix (cutFacetA K n) (cutFacetB K n) (cutVertex K n) = corrSlackMatrix K n := by
  rw [← slackMatrix_corrPolytope_eq (K := K) n]
  ext x y
  simp only [slackMatrix, Matrix.of_apply, cutFacetA, cutFacetB]
  rw [← Matrix.mulVec_mulVec, covInvMat_mulVec, covInv_cutVertex]

theorem cut_polytope_valid (n : ℕ) (x y : Fin n → Bool) :
    (cutFacetA K n *ᵥ cutVertex K n x) y ≤ cutFacetB K n y := by
  have h := congr_fun (congr_fun (cut_slack_eq_cor_slack (K := K) n) x) y
  rw [slackMatrix, Matrix.of_apply] at h
  rw [← sub_nonneg, h]
  exact isNonneg_corrSlackMatrix n x y

/-- **Exact Extension Complexity Equivalence (`cut_extensionComplexity_eq_cor`)**:
`CUT(n + 1)` and `COR(n)` have identical asymmetric extension complexity. -/
theorem cut_extensionComplexity_eq_cor (n : ℕ) :
    extensionComplexity (cutFacetA K n) (cutFacetB K n) (cutVertex K n) =
      extensionComplexity (corrFacetA K n) (corrFacetB K n) (corrVertex K n) := by
  rw [extensionComplexity_eq_nonnegRank, extensionComplexity_eq_nonnegRank,
    cut_slack_eq_cor_slack, slackMatrix_corrPolytope_eq]

/-! #### Kaibel–Weltge (2015) Exponential Lower Bound for `COR(n)` & `CUT(n + 1)` -/

/-- Number of coordinates where both `x` and `y` are `true` (the inner product `⟨x, y⟩`). -/
def interCard {n : ℕ} (x y : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i && y i).card

/-- Number of disjoint pairs `(x, y) ∈ A × B` (i.e., `⟨x, y⟩ = 0`). -/
def disjPairCount {n : ℕ} (A B : Finset (Fin n → Bool)) : ℕ :=
  ((A ×ˢ B).filter fun p => ∀ i : Fin n, !(p.1 i && p.2 i)).card

private lemma corrSlackMatrix_pos_iff {n : ℕ} (x y : Fin n → Bool) :
    0 < corrSlackMatrix K n x y ↔ interCard x y ≠ 1 := by
  have hSum : (∑ i : Fin n, if x i && y i then (1 : K) else 0) = (interCard x y : K) := by
    simp [interCard, Finset.sum_boole]
  rw [corrSlackMatrix, Matrix.of_apply, hSum]
  constructor
  · intro hPos hEq
    rw [hEq] at hPos
    norm_num at hPos
  · intro hNe
    have hSubNe : (1 : K) - (interCard x y : K) ≠ 0 := by
      intro h0
      have hCast : (interCard x y : K) = (1 : ℕ) := by
        simp only [Nat.cast_one]
        linarith
      exact hNe (Nat.cast_injective hCast)
    exact sq_pos_of_ne_zero hSubNe

/-- Helper: drop the last coordinate of a vector `Fin (n + 1) → Bool`. -/
private def initVec {n : ℕ} (v : Fin (n + 1) → Bool) : Fin n → Bool :=
  fun i => v i.castSucc

/-- Helper: append a single bit `b` at coordinate `Fin.last n`. -/
private def snocVec {n : ℕ} (v : Fin n → Bool) (b : Bool) : Fin (n + 1) → Bool :=
  Fin.snoc v b

private lemma initVec_snocVec {n : ℕ} (v : Fin n → Bool) (b : Bool) :
    initVec (snocVec v b) = v := by
  funext i
  simp [initVec, snocVec]

private lemma snocVec_last {n : ℕ} (v : Fin n → Bool) (b : Bool) :
    snocVec v b (Fin.last n) = b := by
  simp [snocVec]

private lemma snocVec_initVec_last {n : ℕ} (v : Fin (n + 1) → Bool) :
    snocVec (initVec v) (v (Fin.last n)) = v := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [snocVec]
  · simp [snocVec, initVec]

private lemma interCard_snoc {n : ℕ} (x y : Fin n → Bool) (bx by_ : Bool) :
    interCard (snocVec x bx) (snocVec y by_) =
      interCard x y + (if bx && by_ then 1 else 0) := by
  unfold interCard
  have hCard :
      (Finset.univ.filter fun i : Fin (n + 1) => snocVec x bx i && snocVec y by_ i).card =
      ∑ i : Fin (n + 1), if snocVec x bx i && snocVec y by_ i then 1 else 0 := by
    simp [Finset.sum_boole]
  have hCardN :
      (Finset.univ.filter fun i : Fin n => x i && y i).card =
      ∑ i : Fin n, if x i && y i then 1 else 0 := by
    simp [Finset.sum_boole]
  rw [hCard, hCardN, Fin.sum_univ_castSucc]
  simp [snocVec]

/-- **Kaibel–Weltge (2015) Rectangle Bound (`kaibel_weltge_rectangle_bound`)**:
Every rectangle `A × B ⊆ {0, 1}^n × {0, 1}^n` avoiding inner product `1`
(`∀ x ∈ A, ∀ y ∈ B, ⟨x, y⟩ ≠ 1`) contains at most `2 ^ n` disjoint pairs! -/
theorem kaibel_weltge_rectangle_bound :
    ∀ (n : ℕ) (A B : Finset (Fin n → Bool)),
      (∀ x ∈ A, ∀ y ∈ B, interCard x y ≠ 1) → disjPairCount A B ≤ 2 ^ n
  | 0, A, B, _ => by
    unfold disjPairCount
    calc ((A ×ˢ B).filter fun p => ∀ i : Fin 0, !(p.1 i && p.2 i)).card
        ≤ (Finset.univ : Finset ((Fin 0 → Bool) × (Fin 0 → Bool))).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = 1 := by simp
      _ = 2 ^ 0 := by norm_num
  | n + 1, A, B, hAvoid => by
    let A₀ : Finset (Fin n → Bool) := (A.filter fun x => x (Fin.last n) = false).image initVec
    let A₁ : Finset (Fin n → Bool) := (A.filter fun x => x (Fin.last n) = true).image initVec
    let B₀ : Finset (Fin n → Bool) := (B.filter fun y => y (Fin.last n) = false).image initVec
    let B₁ : Finset (Fin n → Bool) := (B.filter fun y => y (Fin.last n) = true).image initVec
    have hMemA₀ : ∀ x', x' ∈ A₀ ↔ snocVec x' false ∈ A := by
      intro x'
      simp only [A₀, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨hxA, hxLast⟩, rfl⟩
        have hEq : snocVec (initVec x) false = x := by
          rw [← hxLast, snocVec_initVec_last]
        rwa [hEq]
      · intro h
        exact ⟨snocVec x' false, ⟨h, snocVec_last x' false⟩, initVec_snocVec x' false⟩
    have hMemA₁ : ∀ x', x' ∈ A₁ ↔ snocVec x' true ∈ A := by
      intro x'
      simp only [A₁, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨hxA, hxLast⟩, rfl⟩
        have hEq : snocVec (initVec x) true = x := by
          rw [← hxLast, snocVec_initVec_last]
        rwa [hEq]
      · intro h
        exact ⟨snocVec x' true, ⟨h, snocVec_last x' true⟩, initVec_snocVec x' true⟩
    have hMemB₀ : ∀ y', y' ∈ B₀ ↔ snocVec y' false ∈ B := by
      intro y'
      simp only [B₀, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨y, ⟨hyB, hyLast⟩, rfl⟩
        have hEq : snocVec (initVec y) false = y := by
          rw [← hyLast, snocVec_initVec_last]
        rwa [hEq]
      · intro h
        exact ⟨snocVec y' false, ⟨h, snocVec_last y' false⟩, initVec_snocVec y' false⟩
    have hMemB₁ : ∀ y', y' ∈ B₁ ↔ snocVec y' true ∈ B := by
      intro y'
      simp only [B₁, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨y, ⟨hyB, hyLast⟩, rfl⟩
        have hEq : snocVec (initVec y) true = y := by
          rw [← hyLast, snocVec_initVec_last]
        rwa [hEq]
      · intro h
        exact ⟨snocVec y' true, ⟨h, snocVec_last y' true⟩, initVec_snocVec y' true⟩
    -- IH on `(A₀ ∪ A₁, B₀)`:
    have hIH1 : disjPairCount (A₀ ∪ A₁) B₀ ≤ 2 ^ n := by
      apply kaibel_weltge_rectangle_bound n (A₀ ∪ A₁) B₀
      intro x' hx' y' hy'
      rw [hMemB₀] at hy'
      rcases Finset.mem_union.mp hx' with hx0 | hx1
      · rw [hMemA₀] at hx0
        have h := hAvoid _ hx0 _ hy'
        simpa [interCard_snoc] using h
      · rw [hMemA₁] at hx1
        have h := hAvoid _ hx1 _ hy'
        simpa [interCard_snoc] using h
    -- IH on `(A₀, B₀ ∪ B₁)`:
    have hIH2 : disjPairCount A₀ (B₀ ∪ B₁) ≤ 2 ^ n := by
      apply kaibel_weltge_rectangle_bound n A₀ (B₀ ∪ B₁)
      intro x' hx' y' hy'
      rw [hMemA₀] at hx'
      rcases Finset.mem_union.mp hy' with hy0 | hy1
      · rw [hMemB₀] at hy0
        have h := hAvoid _ hx' _ hy0
        simpa [interCard_snoc] using h
      · rw [hMemB₁] at hy1
        have h := hAvoid _ hx' _ hy1
        simpa [interCard_snoc] using h
    -- Key exclusion: no disjoint pair can lie in `A₁ × B₁` (since appending `(true, true)` yields `interCard = 1`)!
    have hNoA1B1 : ∀ x' y', (∀ i : Fin n, !(x' i && y' i)) → ¬ (x' ∈ A₁ ∧ y' ∈ B₁) := by
      rintro x' y' hDisj ⟨hx1, hy1⟩
      rw [hMemA₁] at hx1
      rw [hMemB₁] at hy1
      have h0 : interCard x' y' = 0 := by
        unfold interCard
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _
        have hi := hDisj i
        cases hx : x' i <;> cases hy : y' i <;> simp [hx, hy] at hi ⊢
      have h := hAvoid _ hx1 _ hy1
      rw [interCard_snoc, h0] at h
      simp at h
    -- Express `disjPairCount A B` as a sum over all disjoint pairs `(x', y')` on `Fin n`:
    let D_all : Finset ((Fin n → Bool) × (Fin n → Bool)) :=
      Finset.univ.filter fun p => ∀ i : Fin n, !(p.1 i && p.2 i)
    have hCountEq : ∀ (X Y : Finset (Fin n → Bool)),
        disjPairCount X Y = ∑ p ∈ D_all, if p.1 ∈ X ∧ p.2 ∈ Y then 1 else 0 := by
      intro X Y
      unfold disjPairCount
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext p
      simp [D_all, and_comm]
    -- Partition disjoint pairs of `A × B` by last bits `(0,0), (1,0), (0,1)`:
    have hSplit :
        disjPairCount A B = disjPairCount A₀ B₀ + disjPairCount A₁ B₀ + disjPairCount A₀ B₁ := by
      let S := (A ×ˢ B).filter fun p => ∀ i : Fin (n + 1), !(p.1 i && p.2 i)
      let S00 := S.filter fun p => p.1 (Fin.last n) = false ∧ p.2 (Fin.last n) = false
      let S10 := S.filter fun p => p.1 (Fin.last n) = true ∧ p.2 (Fin.last n) = false
      let S01 := S.filter fun p => p.1 (Fin.last n) = false ∧ p.2 (Fin.last n) = true
      have hUnion : S = (S00 ∪ S10) ∪ S01 := by
        ext p
        simp only [Finset.mem_union, S00, S10, S01, Finset.mem_filter]
        constructor
        · intro hp
          have hLast := (Finset.mem_filter.mp hp).2 (Fin.last n)
          cases h1 : p.1 (Fin.last n) <;> cases h2 : p.2 (Fin.last n)
          · exact Or.inl (Or.inl ⟨hp, rfl, rfl⟩)
          · exact Or.inr ⟨hp, rfl, rfl⟩
          · exact Or.inl (Or.inr ⟨hp, rfl, rfl⟩)
          · simp [h1, h2] at hLast
        · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
      have hDisj1 : Disjoint S00 S10 := by
        rw [Finset.disjoint_left]
        intro p h1 h2
        simp only [S00, S10, Finset.mem_filter] at h1 h2
        rw [h1.2.1] at h2
        exact Bool.false_ne_true h2.2.1
      have hDisj2 : Disjoint (S00 ∪ S10) S01 := by
        rw [Finset.disjoint_left]
        intro p h1 h2
        simp only [Finset.mem_union, S00, S10, S01, Finset.mem_filter] at h1 h2
        rcases h1 with ⟨_, _, hf⟩ | ⟨_, _, hf⟩ <;> rw [hf] at h2 <;> exact Bool.false_ne_true h2.2.2
      have hBij : ∀ (b₁ b₂ : Bool) (_hb : !(b₁ && b₂) = true)
          (X Y : Finset (Fin n → Bool))
          (hX : ∀ x', x' ∈ X ↔ snocVec x' b₁ ∈ A)
          (hY : ∀ y', y' ∈ Y ↔ snocVec y' b₂ ∈ B),
          (S.filter fun p => p.1 (Fin.last n) = b₁ ∧ p.2 (Fin.last n) = b₂).card =
            disjPairCount X Y := by
        intro b₁ b₂ hb X Y hX hY
        refine Finset.card_bij (fun p _ => (initVec p.1, initVec p.2)) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, S, Finset.mem_product] at hp
          rcases hp with ⟨⟨⟨hA, hB⟩, hDisj⟩, hb1, hb2⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, fun i => hDisj i.castSucc⟩
          · rw [hX, ← hb1, snocVec_initVec_last]; exact hA
          · rw [hY, ← hb2, snocVec_initVec_last]; exact hB
        · intro p₁ hp₁ p₂ hp₂ hEq
          simp only [Finset.mem_filter] at hp₁ hp₂
          have h1 : initVec p₁.1 = initVec p₂.1 := congrArg Prod.fst hEq
          have h2 : initVec p₁.2 = initVec p₂.2 := congrArg Prod.snd hEq
          apply Prod.ext
          · rw [← snocVec_initVec_last p₁.1, ← snocVec_initVec_last p₂.1, h1, hp₁.2.1, hp₂.2.1]
          · rw [← snocVec_initVec_last p₁.2, ← snocVec_initVec_last p₂.2, h2, hp₁.2.2, hp₂.2.2]
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_product] at hq
          rcases hq with ⟨⟨hqX, hqY⟩, hDisj⟩
          refine ⟨(snocVec q.1 b₁, snocVec q.2 b₂), ?_, by simp [initVec_snocVec]⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨(hX q.1).mp hqX, (hY q.2).mp hqY⟩, fun i => ?_⟩,
            snocVec_last q.1 b₁, snocVec_last q.2 b₂⟩
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simpa [snocVec] using hb
          · simpa [snocVec] using hDisj j
      change S.card = _
      rw [hUnion, Finset.card_union_of_disjoint hDisj2, Finset.card_union_of_disjoint hDisj1,
        hBij false false rfl A₀ B₀ hMemA₀ hMemB₀,
        hBij true false rfl A₁ B₀ hMemA₁ hMemB₀,
        hBij false true rfl A₀ B₁ hMemA₀ hMemB₁]
    -- Pointwise inequality over all `p ∈ D_all`:
    have hPointwise :
        disjPairCount A₀ B₀ + disjPairCount A₁ B₀ + disjPairCount A₀ B₁ ≤
          disjPairCount (A₀ ∪ A₁) B₀ + disjPairCount A₀ (B₀ ∪ B₁) := by
      rw [hCountEq A₀ B₀, hCountEq A₁ B₀, hCountEq A₀ B₁,
        hCountEq (A₀ ∪ A₁) B₀, hCountEq A₀ (B₀ ∪ B₁),
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p hp => ?_
      have hDisjP : ∀ i : Fin n, !(p.1 i && p.2 i) := (Finset.mem_filter.mp hp).2
      have hExcl := hNoA1B1 p.1 p.2 hDisjP
      by_cases ha0 : p.1 ∈ A₀ <;> by_cases ha1 : p.1 ∈ A₁ <;>
        by_cases hb0 : p.2 ∈ B₀ <;> by_cases hb1 : p.2 ∈ B₁ <;>
        simp [ha0, ha1, hb0, hb1] at hExcl ⊢
    calc disjPairCount A B
        = disjPairCount A₀ B₀ + disjPairCount A₁ B₀ + disjPairCount A₀ B₁ := hSplit
      _ ≤ disjPairCount (A₀ ∪ A₁) B₀ + disjPairCount A₀ (B₀ ∪ B₁) := hPointwise
      _ ≤ 2 ^ n + 2 ^ n := Nat.add_le_add hIH1 hIH2
      _ = 2 ^ (n + 1) := by rw [pow_succ]; ring

/-- There are **exactly `3 ^ n`** disjoint pairs `(x, y) ∈ {0, 1}^n × {0, 1}^n`. -/
theorem card_all_disjoint_pairs (n : ℕ) :
    disjPairCount (Finset.univ : Finset (Fin n → Bool)) Finset.univ = 3 ^ n := by
  unfold disjPairCount
  have hUnivProd :
      (Finset.univ : Finset (Fin n → Bool)) ×ˢ (Finset.univ : Finset (Fin n → Bool)) =
        Finset.univ := by
    ext p; simp
  rw [hUnivProd]
  let enc : ((Fin n → Bool) × (Fin n → Bool)) → (Fin n → Fin 3) := fun p i =>
    if p.1 i then ⟨2, by decide⟩
    else if p.2 i then ⟨1, by decide⟩
    else ⟨0, by decide⟩
  have hCard : (Finset.univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) =>
      ∀ i : Fin n, !(p.1 i && p.2 i)).card = (Finset.univ : Finset (Fin n → Fin 3)).card := by
    refine Finset.card_bij (fun p _ => enc p) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro p hp q hq hEq
      have hpD := (Finset.mem_filter.mp hp).2
      have hqD := (Finset.mem_filter.mp hq).2
      apply Prod.ext <;> funext i
      · have hi := congrFun hEq i
        have hpI := hpD i
        have hqI := hqD i
        dsimp only [enc] at hi
        cases h1 : p.1 i <;> cases h2 : p.2 i <;> cases h3 : q.1 i <;> cases h4 : q.2 i <;>
          simp [h1, h2, h3, h4] at hi hpI hqI ⊢
      · have hi := congrFun hEq i
        have hpI := hpD i
        have hqI := hqD i
        dsimp only [enc] at hi
        cases h1 : p.1 i <;> cases h2 : p.2 i <;> cases h3 : q.1 i <;> cases h4 : q.2 i <;>
          simp [h1, h2, h3, h4] at hi hpI hqI ⊢
    · intro f _
      let x : Fin n → Bool := fun i => decide ((f i).1 = 2)
      let y : Fin n → Bool := fun i => decide ((f i).1 = 1)
      refine ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩, ?_⟩
      · dsimp only [x, y]
        by_cases h2 : (f i).1 = 2 <;> by_cases h1 : (f i).1 = 1 <;> simp [h2, h1]
      · funext i
        apply Fin.ext
        dsimp only [enc, x, y]
        have hi := (f i).2
        by_cases h2 : (f i).1 = 2
        · simp [h2]
        · by_cases h1 : (f i).1 = 1
          · simp [h1]
          · simp [h2, h1]; omega
  rw [hCard, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- **Exponential Rectangle-Cover Lower Bound for `COR(n)`**:
Every rectangle cover of `corrSlackMatrix K n` has size `r` satisfying `3 ^ n ≤ 2 ^ n * r`
(i.e., `r ≥ (3 / 2) ^ n`). -/
theorem corrSlackMatrix_rectangleCover_exp_lower_bound (n r : ℕ)
    (hcov : HasRectangleCover (corrSlackMatrix K n) r) : 3 ^ n ≤ 2 ^ n * r := by
  classical
  rcases hcov with ⟨R, C, hRect, hCover⟩
  let Rf : Fin r → Finset (Fin n → Bool) := fun k => Finset.univ.filter fun x => x ∈ R k
  let Cf : Fin r → Finset (Fin n → Bool) := fun k => Finset.univ.filter fun y => y ∈ C k
  let AllDisj : Finset ((Fin n → Bool) × (Fin n → Bool)) :=
    ((Finset.univ : Finset (Fin n → Bool)) ×ˢ Finset.univ).filter
      fun p => ∀ i : Fin n, !(p.1 i && p.2 i)
  have hSub : AllDisj ⊆ Finset.univ.biUnion (fun k : Fin r =>
      ((Rf k ×ˢ Cf k).filter fun p => ∀ i : Fin n, !(p.1 i && p.2 i))) := by
    intro p hp
    have hDisj : ∀ i : Fin n, !(p.1 i && p.2 i) := (Finset.mem_filter.mp hp).2
    have hPos : 0 < corrSlackMatrix K n p.1 p.2 := by
      rw [corrSlackMatrix_pos_iff]
      have h0 : interCard p.1 p.2 = 0 := by
        unfold interCard
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _
        have hi := hDisj i
        cases hx : p.1 i <;> cases hy : p.2 i <;> simp [hx, hy] at hi ⊢
      omega
    obtain ⟨k, hkR, hkC⟩ := hCover p.1 p.2 hPos
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkR⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkC⟩⟩, hDisj⟩⟩
  have hBoundK : ∀ k : Fin r, disjPairCount (Rf k) (Cf k) ≤ 2 ^ n := by
    intro k
    apply kaibel_weltge_rectangle_bound
    intro x hx y hy
    have hxR : x ∈ R k := (Finset.mem_filter.mp hx).2
    have hyC : y ∈ C k := (Finset.mem_filter.mp hy).2
    exact (corrSlackMatrix_pos_iff (K := K) x y).mp (hRect k x hxR y hyC)
  calc 3 ^ n
      = AllDisj.card := (card_all_disjoint_pairs n).symm
    _ ≤ (Finset.univ.biUnion (fun k : Fin r =>
          ((Rf k ×ˢ Cf k).filter fun p => ∀ i : Fin n, !(p.1 i && p.2 i)))).card :=
        Finset.card_le_card hSub
    _ ≤ ∑ k : Fin r, disjPairCount (Rf k) (Cf k) := Finset.card_biUnion_le
    _ ≤ ∑ _k : Fin r, 2 ^ n := Finset.sum_le_sum fun k _ => hBoundK k
    _ = 2 ^ n * r := by simp [mul_comm]

/-- **Exponential Nonnegative-Rank Lower Bound for `COR(n)` (Fiorini et al. 2012 / Kaibel–Weltge 2015)**:
`3 ^ n ≤ 2 ^ n * nonnegRank (corrSlackMatrix K n)`, i.e., `nonnegRank (corrSlackMatrix K n) ≥ (3 / 2) ^ n`! -/
theorem corrSlackMatrix_nonnegRank_exp_lower_bound (n : ℕ) :
    3 ^ n ≤ 2 ^ n * nonnegRank (corrSlackMatrix K n) := by
  have hFact := hasNonnegFact_nonnegRank_of_isNonneg (isNonneg_corrSlackMatrix (K := K) n)
  exact corrSlackMatrix_rectangleCover_exp_lower_bound (K := K) n _
    (hasRectangleCover_of_hasNonnegFact hFact)

/-- **Exponential Asymmetric Extended Formulation Lower Bound for `COR(n)`**:
Every (completely asymmetric!) extended formulation of `COR(n)` requires size at least `(3 / 2) ^ n`:
`3 ^ n ≤ 2 ^ n * extensionComplexity (corrFacetA K n) (corrFacetB K n) (corrVertex K n)`. -/
theorem cor_polytope_asymmetric_lower_bound (n : ℕ) :
    3 ^ n ≤ 2 ^ n * extensionComplexity (corrFacetA K n) (corrFacetB K n) (corrVertex K n) := by
  rw [extensionComplexity_eq_nonnegRank, slackMatrix_corrPolytope_eq]
  exact corrSlackMatrix_nonnegRank_exp_lower_bound (K := K) n

/-- **Exponential Asymmetric Extended Formulation Lower Bound for `CUT(n + 1)`**:
Every (completely asymmetric!) extended formulation of the cut polytope `CUT(n + 1)` requires
size at least `(3 / 2) ^ n`:
`3 ^ n ≤ 2 ^ n * extensionComplexity (cutFacetA K n) (cutFacetB K n) (cutVertex K n)`. -/
theorem cut_polytope_asymmetric_lower_bound (n : ℕ) :
    3 ^ n ≤ 2 ^ n * extensionComplexity (cutFacetA K n) (cutFacetB K n) (cutVertex K n) := by
  rw [cut_extensionComplexity_eq_cor]
  exact cor_polytope_asymmetric_lower_bound (K := K) n

/-- **Closing Woeginger's Asymmetric LP Loophole for Polytopes Containing `COR(n)` / `CUT(n + 1)` as a Face**:
If ANY polytope `(A, b, v)` (such as `STAB` or `TSP` via Fiorini–Massar–Pokutta–Tiwary–de Wolf 2012)
contains `COR(n)` or `CUT(n + 1)` as an affine image of a face (equivalently, contains
`corrSlackMatrix K n` as a submatrix of its slack matrix), then **every** asymmetric extended
formulation of `(A, b, v)` has size `r` satisfying `3 ^ n ≤ 2 ^ n * r` (`r ≥ (3 / 2) ^ n`). -/
theorem polytope_containing_cor_or_cut_face_exp_lower_bound {d n r : ℕ} {ι κ : Type*}
    {A : Matrix κ (Fin d) K} {b : κ → K} {v : ι → Fin d → K}
    (f : (Fin n → Bool) → ι) (g : (Fin n → Bool) → κ)
    (hSub : (slackMatrix A b v).submatrix f g = corrSlackMatrix K n)
    (hef : HasExtendedFormulation A b v r) : 3 ^ n ≤ 2 ^ n * r := by
  have hFact : HasNonnegFact (corrSlackMatrix K n) r := by
    rw [← hSub]
    exact hasNonnegFact_submatrix (yannakakis_forward hef) f g
  exact corrSlackMatrix_rectangleCover_exp_lower_bound (K := K) n r
    (hasRectangleCover_of_hasNonnegFact hFact)

theorem extensionComplexity_ge_exp_of_cor_submatrix {d n : ℕ} {ι κ : Type*} [Fintype κ]
    {A : Matrix κ (Fin d) K} {b : κ → K} {v : ι → Fin d → K}
    (hv : ∀ i j, (A *ᵥ v i) j ≤ b j)
    (f : (Fin n → Bool) → ι) (g : (Fin n → Bool) → κ)
    (hSub : (slackMatrix A b v).submatrix f g = corrSlackMatrix K n) :
    3 ^ n ≤ 2 ^ n * extensionComplexity A b v := by
  have hEx : HasExtendedFormulation A b v (extensionComplexity A b v) :=
    yannakakis_converse (by
      rw [extensionComplexity_eq_nonnegRank]
      exact hasNonnegFact_nonnegRank
        ⟨Fintype.card κ, hasNonnegFact_card_cols (isNonneg_slackMatrix hv)⟩)
  exact polytope_containing_cor_or_cut_face_exp_lower_bound (K := K) f g hSub hEx

end PartB_CorCutAndKaibelWeltge

/-! ### Section B.3: Rothvoß (2012) / Shannon Counting Lower Bound for Asymmetric Nonnegative Rank -/

section PartB_RothvossCounting

open Matrix

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Realize a Boolean matrix `M : Matrix (Fin N) (Fin N) Bool` as a `{0, 1}`-matrix over `K`. -/
def boolToFieldMatrix (K : Type*) [Zero K] [One K] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) Bool) : Matrix (Fin N) (Fin N) K :=
  Matrix.of fun i j => if M i j then 1 else 0

theorem isNonneg_boolToFieldMatrix {N : ℕ} (M : Matrix (Fin N) (Fin N) Bool) :
    IsNonneg (boolToFieldMatrix K M) := by
  intro i j
  simp only [boolToFieldMatrix, Matrix.of_apply]
  split_ifs <;> simp

/-- Reconstruct a Boolean `N × N` matrix as the union of `r` combinatorial rectangles. -/
def reconstructFromRects {N r : ℕ}
    (rc : Fin r → Finset (Fin N) × Finset (Fin N)) : Matrix (Fin N) (Fin N) Bool :=
  Matrix.of fun i j => decide (∃ k : Fin r, i ∈ (rc k).1 ∧ j ∈ (rc k).2)

/-- Every `{0, 1}`-matrix `M` with `HasNonnegFact (boolToFieldMatrix K M) r` is exactly
reconstructed from a tuple of `r` combinatorial rectangles. -/
theorem exists_rectCover_reconstruct {N r : ℕ} (M : Matrix (Fin N) (Fin N) Bool)
    (hFact : HasNonnegFact (boolToFieldMatrix K M) r) :
    ∃ rc : Fin r → Finset (Fin N) × Finset (Fin N), reconstructFromRects rc = M := by
  classical
  obtain ⟨R, C, hRect, hCover⟩ := hasRectangleCover_of_hasNonnegFact hFact
  refine ⟨fun k => (Finset.univ.filter fun i => i ∈ R k, Finset.univ.filter fun j => j ∈ C k), ?_⟩
  ext i j
  simp only [reconstructFromRects, Matrix.of_apply, Finset.mem_filter, Finset.mem_univ, true_and]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨k, hi, hj⟩
    have hPos := hRect k i hi j hj
    simp only [boolToFieldMatrix, Matrix.of_apply] at hPos
    cases hM : M i j
    · simp [hM] at hPos
    · rfl
  · intro hM
    have hPos : 0 < boolToFieldMatrix K M i j := by
      simp [boolToFieldMatrix, hM]
    exact hCover i j hPos

/-- **Exact Support-Counting Upper Bound (`card_binary_nonnegRank_le`)**:
Among all `2 ^ (N * N)` binary `N × N` matrices, at most `2 ^ (2 * N * r)` have
`nonnegRank (boolToFieldMatrix K M) ≤ r` (over ANY ordered field `K`). -/
theorem card_binary_nonnegRank_le (N r : ℕ) :
    (Finset.univ.filter fun M : Matrix (Fin N) (Fin N) Bool =>
      nonnegRank (boolToFieldMatrix K M) ≤ r).card ≤ 2 ^ (2 * N * r) := by
  classical
  let dom : Finset (Fin r → Finset (Fin N) × Finset (Fin N)) := Finset.univ
  have hSub :
      (Finset.univ.filter fun M : Matrix (Fin N) (Fin N) Bool =>
        nonnegRank (boolToFieldMatrix K M) ≤ r) ⊆ dom.image reconstructFromRects := by
    intro M hM
    have hLe : nonnegRank (boolToFieldMatrix K M) ≤ r := (Finset.mem_filter.mp hM).2
    have hFact : HasNonnegFact (boolToFieldMatrix K M) r :=
      (nonnegRank_le_iff (isNonneg_boolToFieldMatrix (K := K) M)).mp hLe
    obtain ⟨rc, hrc⟩ := exists_rectCover_reconstruct (K := K) M hFact
    exact Finset.mem_image.mpr ⟨rc, Finset.mem_univ rc, hrc⟩
  have hCardDom : dom.card = 2 ^ (2 * N * r) := by
    simp only [dom, Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_finset,
      Fintype.card_fin]
    rw [← pow_add, ← pow_mul]
    congr 1
    ring
  calc (Finset.univ.filter fun M : Matrix (Fin N) (Fin N) Bool =>
          nonnegRank (boolToFieldMatrix K M) ≤ r).card
      ≤ (dom.image reconstructFromRects).card := Finset.card_le_card hSub
    _ ≤ dom.card := Finset.card_image_le
    _ = 2 ^ (2 * N * r) := hCardDom

private lemma card_boolMatrix (N : ℕ) :
    (Finset.univ : Finset (Matrix (Fin N) (Fin N) Bool)).card = 2 ^ (N * N) := by
  rw [Finset.card_univ]
  change Fintype.card (Fin N → Fin N → Bool) = 2 ^ (N * N)
  simp [Fintype.card_bool, Fintype.card_fin, ← pow_mul]

/-- **Rothvoß / Shannon Counting Lower Bound for Nonnegative Rank (`nonnegRank_counting_lower_bound`)**:
Whenever `2 * r < N` (and `0 < N`), there exists a binary `N × N` matrix `M` whose nonnegative
rank over `K` is strictly greater than `r`. -/
theorem nonnegRank_counting_lower_bound (N r : ℕ) (hN : 0 < N) (hr : 2 * r < N) :
    ∃ M : Matrix (Fin N) (Fin N) Bool, r < nonnegRank (boolToFieldMatrix K M) := by
  classical
  let low : Finset (Matrix (Fin N) (Fin N) Bool) :=
    Finset.univ.filter fun M => nonnegRank (boolToFieldMatrix K M) ≤ r
  have hExp : 2 * N * r < N * N := by nlinarith
  have hLt : low.card < (Finset.univ : Finset (Matrix (Fin N) (Fin N) Bool)).card := by
    rw [card_boolMatrix]
    exact lt_of_le_of_lt (card_binary_nonnegRank_le (K := K) N r)
      (Nat.pow_lt_pow_right (by decide : 1 < 2) hExp)
  obtain ⟨M, _, hNotLow⟩ := Finset.exists_mem_notMem_of_card_lt_card hLt
  refine ⟨M, ?_⟩
  have hNotLe : ¬ nonnegRank (boolToFieldMatrix K M) ≤ r := by
    intro hLe
    exact hNotLow (Finset.mem_filter.mpr ⟨Finset.mem_univ M, hLe⟩)
  omega

/-- **Almost-All / Majority Counting Theorem (`nonnegRank_majority_hard`)**:
Whenever `2 * N * r + 1 ≤ N * N` (for example, `r < N / 2` and `N ≥ 2`), strictly more than half
of all `2 ^ (N * N)` binary `N × N` matrices have nonnegative rank strictly exceeding `r`. -/
theorem nonnegRank_majority_hard (N r : ℕ) (hBound : 2 * N * r + 1 < N * N) :
    2 ^ (N * N) <
      2 * (Finset.univ.filter fun M : Matrix (Fin N) (Fin N) Bool =>
        r < nonnegRank (boolToFieldMatrix K M)).card := by
  classical
  let low := Finset.univ.filter fun M : Matrix (Fin N) (Fin N) Bool =>
    nonnegRank (boolToFieldMatrix K M) ≤ r
  let high := Finset.univ.filter fun M : Matrix (Fin N) (Fin N) Bool =>
    r < nonnegRank (boolToFieldMatrix K M)
  have hPart : low.card + high.card = 2 ^ (N * N) := by
    have hEq : high = Finset.univ.filter fun M : Matrix (Fin N) (Fin N) Bool =>
        ¬ nonnegRank (boolToFieldMatrix K M) ≤ r := by
      ext M; simp [high]
    rw [hEq, Finset.card_filter_add_card_filter_not, card_boolMatrix]
  have hLow : 2 * low.card < 2 ^ (N * N) := by
    calc 2 * low.card
        ≤ 2 * 2 ^ (2 * N * r) := Nat.mul_le_mul_left 2 (card_binary_nonnegRank_le (K := K) N r)
      _ = 2 ^ (2 * N * r + 1) := by rw [pow_succ, mul_comm]
      _ < 2 ^ (N * N) := Nat.pow_lt_pow_right (by decide : 1 < 2) hBound
  change 2 ^ (N * N) < 2 * high.card
  omega

/-- Realize any binary `N × N` matrix `M` as the exact slack matrix of a polytope in `K ^ N`
whose vertices are the `N` standard basis vectors `e_i` and whose facets are `(1 - M_j) · x ≤ 1`. -/
def binarySlackPolytopeA (K : Type*) [Zero K] [One K] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) Bool) : Matrix (Fin N) (Fin N) K :=
  Matrix.of fun j i => if M i j then 0 else 1

def binarySlackPolytopeB (K : Type*) [One K] (N : ℕ) : Fin N → K :=
  fun _ => 1

def binarySlackPolytopeV (K : Type*) [Zero K] [One K] (N : ℕ) : Fin N → Fin N → K :=
  fun i => Pi.single i 1

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem slackMatrix_binarySlackPolytope_eq {N : ℕ} (M : Matrix (Fin N) (Fin N) Bool) :
    slackMatrix (binarySlackPolytopeA K M) (binarySlackPolytopeB K N)
      (binarySlackPolytopeV K N) = boolToFieldMatrix K M := by
  ext i j
  rw [slackMatrix_apply, binarySlackPolytopeB, binarySlackPolytopeA, binarySlackPolytopeV,
    boolToFieldMatrix, Matrix.of_apply]
  simp only [Matrix.of_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  cases M i j <;> simp

/-- **Rothvoß-Style Exponential Counting Lower Bound for Asymmetric Extended Formulations
(`rothvoss_counting_polytope_lower_bound`)**:
For every `d ≥ 1`, there exists an explicit polytope `(A, b, v)` with `2 ^ d` vertices and
`2 ^ d` facets (`0/1` slack matrix `boolToFieldMatrix K M`) whose **asymmetric** extension
complexity is at least `2 ^ (d - 1)`. -/
theorem rothvoss_counting_polytope_lower_bound (d : ℕ) (hd : 1 ≤ d) :
    ∃ M : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) Bool,
      2 ^ (d - 1) ≤
        extensionComplexity (binarySlackPolytopeA K M) (binarySlackPolytopeB K (2 ^ d))
          (binarySlackPolytopeV K (2 ^ d)) := by
  have h2d : 2 ^ d = 2 * 2 ^ (d - 1) := by
    cases d with
    | zero => omega
    | succ d' => simp [pow_succ, mul_comm]
  have hPos : 0 < 2 ^ d := by positivity
  have hLt : 2 * (2 ^ (d - 1) - 1) < 2 ^ d := by
    have h1 : 1 ≤ 2 ^ (d - 1) := Nat.one_le_pow _ 2 (by decide)
    omega
  obtain ⟨M, hM⟩ := nonnegRank_counting_lower_bound (K := K) (2 ^ d) (2 ^ (d - 1) - 1) hPos hLt
  refine ⟨M, ?_⟩
  rw [extensionComplexity_eq_nonnegRank, slackMatrix_binarySlackPolytope_eq]
  have h1 : 1 ≤ 2 ^ (d - 1) := Nat.one_le_pow _ 2 (by decide)
  omega

end PartB_RothvossCounting

end ComplexityTheory.KannanAndAsymmetricLP
